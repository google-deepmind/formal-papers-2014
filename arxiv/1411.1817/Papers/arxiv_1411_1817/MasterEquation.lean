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

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Free-Space Master Equation, Interaction Domain, and Confinement

This module formalizes Sections 2 and 3 of Nathanial Burch, Marta D'Elia, and R. B. Lehoucq,
*The exit-time problem for a Markov jump process* (`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top.
223, 3257–3271, 2014), covering the free-space master operator, its flux form, symmetric
reduction to `TauCeti.PDE.nonlocalOperator`, finite-range jump kernels, the interaction domain
$\Omega_{\mathcal{I}}$, confinement of translation-invariant Lévy kernels, and the confined
master operator.

## Main declarations

* `Papers.arxiv_1411_1817.freeSpaceMasterOp`, `Papers.arxiv_1411_1817.fluxMasterOp`:
  free-space master operator $\int_E (u(y)\gamma(y, x) - u(x)\gamma(x, y))\,d\mu(y)$ and its
  general flux form $\int_E (h(y, x) - h(x, y))\,d\mu(y)$, together with linearity,
  total-integral cancellation via Fubini, and identification with
  `-TauCeti.PDE.nonlocalOperator` for symmetric jump kernels.
* `Papers.arxiv_1411_1817.IsFiniteRangeKernel`: finite-range predicate $\lambda > 0$ and
  $\gamma(x, y) = 0$ for $\mathrm{dist}(x, y) \ge \lambda$, restricting the free-space master
  operator to $B_\lambda(x)$.
* `Papers.arxiv_1411_1817.interactionDomain`: interaction domain
  $\Omega_{\mathcal{I}} = (\bigcup_{x \in \Omega} B_\lambda(x)) \setminus \Omega$, with
  membership characterization, disjointness, union identity for $\lambda > 0$, measurability,
  boundedness preservation, and explicit computation on real intervals $(a, b)$.
* `Papers.arxiv_1411_1817.confinedLevyKernel`, `Papers.arxiv_1411_1817.confinedMasterOp`:
  indicator-confined Lévy kernel and set-restricted master operator, together with
  `eq_zero_of_notMem_union_interactionDomain`, `freeSpaceMasterOp_eq_confinedMasterOp`,
  `integral_confinedMasterOp_eq_zero`, and `freeSpaceMasterOp_confinedLevyKernel_eq`.
* `Papers.arxiv_1411_1817.not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display`,
  `Papers.arxiv_1411_1817.not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display_mem_domain`,
  `Papers.arxiv_1411_1817.exists_witness_confinedMasterOp_real`: compiling counterexamples on
  $\mathbb{R}$ documenting the typographical discrepancies in the unnumbered confined-Lévy display
  of Section 3, alongside a non-degenerate witness on $\Omega = (0, 1)$.

## Source correspondence

* Section 2, Eq. (1) and unnumbered flux equation:
  `freeSpaceMasterOp`, `fluxMasterOp`, `freeSpaceMasterOp_eq_fluxMasterOp`,
  `freeSpaceMasterOp_symm_eq_neg_nonlocalOperator`.
* Section 2, Eq. (2): `IsFiniteRangeKernel`,
  `freeSpaceMasterOp_eq_setIntegral_ball`.
* Section 3, unnumbered $\Omega_{\mathcal{I}}$ definition:
  `interactionDomain`, `mem_interactionDomain_iff`, `disjoint_interactionDomain`,
  `union_interactionDomain_eq_biUnion`, `measurableSet_interactionDomain`,
  `isBounded_interactionDomain`, `isBounded_union_interactionDomain`.
* Section 3, Eqs. (3), (4), (5a), (5b):
  `confinedLevyKernel`, `eq_zero_of_notMem_union_interactionDomain`,
  `confinedMasterOp`, `freeSpaceMasterOp_eq_confinedMasterOp`, `integral_confinedMasterOp_eq_zero`,
  `freeSpaceMasterOp_confinedLevyKernel_eq`.

## Formalization notes

* Section 3 of `rblehou-bcmg14-paper.tex` (`arXiv:1411.1817v1`),
  unnumbered display immediately following Eq. (4) (line 164): substituting the confined Lévy kernel
  Eq. (3) into Eq. (1) is printed as
  $\int_{\Omega \cup \Omega_{\mathcal{I}}} (u(y,t)\nu(y) - u(x,t)\nu(x))\,dy$ for
  $x \in \mathbb{R}^n$. Two discrepancies arise: (1) the kernel factors must be $\nu(y - x)$ and
  $\nu(x - y)$ rather than $\nu(y)$ and $\nu(x)$, and (2) outside $\Omega \cup \Omega_{\mathcal{I}}$
  the free-space master operator vanishes identically rather than equaling the unscaled integral.
  Both are refuted in `not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display` ($x = 3$) and
  `not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display_mem_domain` ($x = 1/2 \in \Omega$),
  and the exact identity is proved in `freeSpaceMasterOp_confinedLevyKernel_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.MeasureTheory Set

/-! ### Section 2: Free-space master operator, flux form, and finite-range kernels -/

section FreeSpaceMaster

variable {E : Type*}

/-- Pointwise free-space master equation right-hand side on $(E, \mu)$ with jump-rate kernel
$\gamma : E \to E \to \mathbb{R}$ and density $u : E \to \mathbb{R}$:
$(M_{\mu,\gamma} u)(x) = \int_E (u(y)\gamma(y, x) - u(x)\gamma(x, y))\,d\mu(y)$. -/
def freeSpaceMasterOp [MeasurableSpace E] (μ : Measure E) (γ : E → E → ℝ)
    (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, (u y * γ y x - u x * γ x y) ∂μ

/-- Unfolding equality for `freeSpaceMasterOp`. -/
theorem freeSpaceMasterOp_def [MeasurableSpace E] (μ : Measure E) (γ : E → E → ℝ)
    (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x = ∫ y, (u y * γ y x - u x * γ x y) ∂μ := by rfl

/-- Evaluation formula for `freeSpaceMasterOp`. -/
@[simp, grind =]
theorem freeSpaceMasterOp_apply [MeasurableSpace E] (μ : Measure E) (γ : E → E → ℝ)
    (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x = ∫ y, (u y * γ y x - u x * γ x y) ∂μ := by rfl

/-- General flux-difference operator
$(F_\mu h)(x) = \int_E (h(y, x) - h(x, y))\,d\mu(y)$ on $(E, \mu)$. -/
def fluxMasterOp [MeasurableSpace E] (μ : Measure E) (h : E → E → ℝ) (x : E) : ℝ :=
  ∫ y, (h y x - h x y) ∂μ

/-- Unfolding equality for `fluxMasterOp`. -/
theorem fluxMasterOp_def [MeasurableSpace E] (μ : Measure E) (h : E → E → ℝ) (x : E) :
    fluxMasterOp μ h x = ∫ y, (h y x - h x y) ∂μ := by rfl

/-- Evaluation formula for `fluxMasterOp`. -/
@[simp, grind =]
theorem fluxMasterOp_apply [MeasurableSpace E] (μ : Measure E) (h : E → E → ℝ) (x : E) :
    fluxMasterOp μ h x = ∫ y, (h y x - h x y) ∂μ := by rfl

/-- The flux operator vanishes identically on the zero flux field. -/
theorem fluxMasterOp_zero [MeasurableSpace E] (μ : Measure E) (x : E) :
    fluxMasterOp μ 0 x = 0 := by
  simp

/-- Negation pulls out of `fluxMasterOp`. -/
theorem fluxMasterOp_neg [MeasurableSpace E] (μ : Measure E) (h : E → E → ℝ) (x : E) :
    fluxMasterOp μ (-h) x = -fluxMasterOp μ h x := by
  simp only [fluxMasterOp_apply, Pi.neg_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Scalar multiplication pulls out of `fluxMasterOp`. -/
theorem fluxMasterOp_smul [MeasurableSpace E] (μ : Measure E) (c : ℝ)
    (h : E → E → ℝ) (x : E) :
    fluxMasterOp μ (fun a b ↦ c * h a b) x = c * fluxMasterOp μ h x := by
  simp only [fluxMasterOp_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Additivity of `fluxMasterOp` under integrability of both flux differences. -/
theorem fluxMasterOp_add [MeasurableSpace E] {μ : Measure E} {h₁ h₂ : E → E → ℝ} {x : E}
    (h₁_int : Integrable (fun y ↦ h₁ y x - h₁ x y) μ)
    (h₂_int : Integrable (fun y ↦ h₂ y x - h₂ x y) μ) :
    fluxMasterOp μ (h₁ + h₂) x = fluxMasterOp μ h₁ x + fluxMasterOp μ h₂ x := by
  simp only [fluxMasterOp_apply, Pi.add_apply]
  have heq : (fun y ↦ h₁ y x + h₂ y x - (h₁ x y + h₂ x y)) =
      fun y ↦ (h₁ y x - h₁ x y) + (h₂ y x - h₂ x y) := funext fun _ ↦ by ring
  rw [heq, integral_add h₁_int h₂_int]

/-- A symmetric flux $h(x, y) = h(y, x)$ has identically zero flux-difference integral. -/
theorem fluxMasterOp_symm [MeasurableSpace E] (μ : Measure E) {h : E → E → ℝ}
    (hsymm : ∀ x y, h x y = h y x) (x : E) :
    fluxMasterOp μ h x = 0 := by
  simp [fluxMasterOp_apply, hsymm]

/-- Identification of the free-space master operator with the flux operator for
$h(x, y) = u(x)\gamma(x, y)$. -/
theorem freeSpaceMasterOp_eq_fluxMasterOp [MeasurableSpace E] (μ : Measure E)
    (γ : E → E → ℝ) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x = fluxMasterOp μ (fun a b ↦ u a * γ a b) x := by rfl

/-- The free-space master operator vanishes on the zero density. -/
theorem freeSpaceMasterOp_zero [MeasurableSpace E] (μ : Measure E)
    (γ : E → E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ 0 x = 0 := by
  simp

/-- Negation of the density negates `freeSpaceMasterOp`. -/
theorem freeSpaceMasterOp_neg [MeasurableSpace E] (μ : Measure E)
    (γ : E → E → ℝ) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ (-u) x = -freeSpaceMasterOp μ γ u x := by
  simp only [freeSpaceMasterOp_apply, Pi.neg_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Scalar homogeneity of `freeSpaceMasterOp` in the density $u$. -/
theorem freeSpaceMasterOp_smul [MeasurableSpace E] (μ : Measure E) (γ : E → E → ℝ)
    (c : ℝ) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ (c • u) x = c * freeSpaceMasterOp μ γ u x := by
  simp only [freeSpaceMasterOp_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Additivity of `freeSpaceMasterOp` in the density under integrability of both
pointwise difference integrands. -/
theorem freeSpaceMasterOp_add [MeasurableSpace E] {μ : Measure E} {γ : E → E → ℝ}
    {u v : E → ℝ} {x : E}
    (hu : Integrable (fun y ↦ u y * γ y x - u x * γ x y) μ)
    (hv : Integrable (fun y ↦ v y * γ y x - v x * γ x y) μ) :
    freeSpaceMasterOp μ γ (u + v) x =
      freeSpaceMasterOp μ γ u x + freeSpaceMasterOp μ γ v x := by
  simp only [freeSpaceMasterOp_apply, Pi.add_apply]
  have heq : (fun y ↦ (u y + v y) * γ y x - (u x + v x) * γ x y) =
      fun y ↦ (u y * γ y x - u x * γ x y) + (v y * γ y x - v x * γ x y) :=
    funext fun _ ↦ by ring
  rw [heq, integral_add hu hv]

/-- Additivity of `freeSpaceMasterOp` under separate integrability of the incoming and
outgoing jump rates. -/
theorem freeSpaceMasterOp_add_of_integrable [MeasurableSpace E] {μ : Measure E}
    {γ : E → E → ℝ} {u v : E → ℝ} {x : E}
    (hu_in : Integrable (fun y ↦ u y * γ y x) μ)
    (hv_in : Integrable (fun y ↦ v y * γ y x) μ)
    (h_out : Integrable (fun y ↦ γ x y) μ) :
    freeSpaceMasterOp μ γ (u + v) x =
      freeSpaceMasterOp μ γ u x + freeSpaceMasterOp μ γ v x :=
  freeSpaceMasterOp_add (hu_in.sub (h_out.const_mul (u x)))
    (hv_in.sub (h_out.const_mul (v x)))

/-- Subtraction linearity of `freeSpaceMasterOp` in the density. -/
theorem freeSpaceMasterOp_sub [MeasurableSpace E] {μ : Measure E} {γ : E → E → ℝ}
    {u v : E → ℝ} {x : E}
    (hu : Integrable (fun y ↦ u y * γ y x - u x * γ x y) μ)
    (hv : Integrable (fun y ↦ v y * γ y x - v x * γ x y) μ) :
    freeSpaceMasterOp μ γ (u - v) x =
      freeSpaceMasterOp μ γ u x - freeSpaceMasterOp μ γ v x := by
  have hv' : Integrable (fun y ↦ (-v) y * γ y x - (-v) x * γ x y) μ := by
    refine hv.neg.congr (.of_forall fun y ↦ ?_)
    dsimp only
    simp only [Pi.neg_apply]
    ring
  rw [sub_eq_add_neg, freeSpaceMasterOp_add hu hv', freeSpaceMasterOp_neg, sub_eq_add_neg]

/-- For a symmetric jump kernel $\gamma(x, y) = \gamma(y, x)$, `freeSpaceMasterOp` annihilates
every constant density. -/
theorem freeSpaceMasterOp_const_of_symm [MeasurableSpace E] (μ : Measure E)
    {γ : E → E → ℝ} (hγ : ∀ x y, γ x y = γ y x) (c : ℝ) (x : E) :
    freeSpaceMasterOp μ γ (fun _ ↦ c) x = 0 := by
  simp [freeSpaceMasterOp_apply, hγ x]

/-- When the jump-rate kernel is symmetric ($\gamma(x, y) = \gamma(y, x)$), the free-space
master operator equals `-TauCeti.PDE.nonlocalOperator μ γ u x`. -/
theorem freeSpaceMasterOp_symm_eq_neg_nonlocalOperator [MeasurableSpace E] (μ : Measure E)
    {γ : E → E → ℝ} (hγ : ∀ x y, γ x y = γ y x) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x = -TauCeti.PDE.nonlocalOperator μ γ u x := by
  rw [freeSpaceMasterOp_apply, TauCeti.PDE.nonlocalOperator_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [hγ y x]
  ring

/-- Total-integral conservation in free space: on an $s$-finite measure space, if the
master integrand $(x, y) \mapsto u(y)\gamma(y, x) - u(x)\gamma(x, y)$ is product-integrable,
then $\int_E (M_{\mu,\gamma} u)(x)\,d\mu(x) = 0$. -/
theorem integral_freeSpaceMasterOp_eq_zero [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {γ : E → E → ℝ} {u : E → ℝ}
    (hint : Integrable (Function.uncurry fun x y ↦ u y * γ y x - u x * γ x y) (μ.prod μ)) :
    ∫ x, freeSpaceMasterOp μ γ u x ∂μ = 0 := by
  simp only [freeSpaceMasterOp_apply]
  have hswap := integral_integral_swap hint
  have hneg : (∫ y, ∫ x, (u y * γ y x - u x * γ x y) ∂μ ∂μ) =
      -∫ x, ∫ y, (u y * γ y x - u x * γ x y) ∂μ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    ring
  linarith

/-- A jump-rate kernel $\gamma : E \to E \to \mathbb{R}$ is of finite range $\lambda > 0$
if $\gamma(x, y) = 0$ whenever $\mathrm{dist}(x, y) \ge \lambda$. -/
def IsFiniteRangeKernel [PseudoMetricSpace E] (γ : E → E → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ x y, lam ≤ dist x y → γ x y = 0

/-- Unfolding equality for `IsFiniteRangeKernel`. -/
theorem isFiniteRangeKernel_def [PseudoMetricSpace E] (γ : E → E → ℝ) (lam : ℝ) :
    IsFiniteRangeKernel γ lam = (0 < lam ∧ ∀ x y, lam ≤ dist x y → γ x y = 0) := by rfl

/-- Characterization of `IsFiniteRangeKernel`. -/
@[grind =]
theorem isFiniteRangeKernel_iff [PseudoMetricSpace E] {γ : E → E → ℝ} {lam : ℝ} :
    IsFiniteRangeKernel γ lam ↔ 0 < lam ∧ ∀ x y, lam ≤ dist x y → γ x y = 0 := by rfl

/-- Positivity of the range parameter $\lambda$ in `IsFiniteRangeKernel`. -/
theorem IsFiniteRangeKernel.pos [PseudoMetricSpace E] {γ : E → E → ℝ} {lam : ℝ}
    (hγ : IsFiniteRangeKernel γ lam) : 0 < lam := hγ.1

/-- Vanishing of a finite-range kernel when $\mathrm{dist}(x, y) \ge \lambda$. -/
theorem IsFiniteRangeKernel.eq_zero_of_le_dist [PseudoMetricSpace E] {γ : E → E → ℝ}
    {lam : ℝ} (hγ : IsFiniteRangeKernel γ lam) {x y : E} (hd : lam ≤ dist x y) :
    γ x y = 0 := hγ.2 x y hd

/-- Vanishing of a finite-range kernel outside the open ball $B_\lambda(x)$. -/
theorem IsFiniteRangeKernel.eq_zero_of_notMem_ball [PseudoMetricSpace E] {γ : E → E → ℝ}
    {lam : ℝ} (hγ : IsFiniteRangeKernel γ lam) {x y : E} (hy : y ∉ Metric.ball x lam) :
    γ x y = 0 := by
  apply hγ.eq_zero_of_le_dist
  rw [dist_comm]
  exact not_lt.mp hy

/-- The zero kernel is of finite range for every $\lambda > 0$. -/
theorem isFiniteRangeKernel_zero [PseudoMetricSpace E] {lam : ℝ} (hlam : 0 < lam) :
    IsFiniteRangeKernel (0 : E → E → ℝ) lam :=
  ⟨hlam, fun _ _ _ ↦ rfl⟩

/-- The sum of two kernels of range $\lambda$ has range $\lambda$. -/
theorem IsFiniteRangeKernel.add [PseudoMetricSpace E] {γ₁ γ₂ : E → E → ℝ} {lam : ℝ}
    (h₁ : IsFiniteRangeKernel γ₁ lam) (h₂ : IsFiniteRangeKernel γ₂ lam) :
    IsFiniteRangeKernel (fun x y ↦ γ₁ x y + γ₂ x y) lam :=
  ⟨h₁.pos, fun _ _ hd ↦ by
    dsimp only
    rw [h₁.eq_zero_of_le_dist hd, h₂.eq_zero_of_le_dist hd, add_zero]⟩

/-- Scalar multiples of a finite-range kernel preserve the finite-range radius $\lambda$. -/
theorem IsFiniteRangeKernel.smul [PseudoMetricSpace E] {γ : E → E → ℝ} {lam : ℝ}
    (hγ : IsFiniteRangeKernel γ lam) (c : ℝ) :
    IsFiniteRangeKernel (fun x y ↦ c * γ x y) lam :=
  ⟨hγ.pos, fun _ _ hd ↦ by
    dsimp only
    rw [hγ.eq_zero_of_le_dist hd, mul_zero]⟩

/-- Enlarging the range radius $\lambda_1 \le \lambda_2$ preserves `IsFiniteRangeKernel`. -/
theorem IsFiniteRangeKernel.mono [PseudoMetricSpace E] {γ : E → E → ℝ} {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) (hγ : IsFiniteRangeKernel γ lam₁) :
    IsFiniteRangeKernel γ lam₂ :=
  ⟨lt_of_lt_of_le hγ.pos hle, fun _ _ hd ↦ hγ.eq_zero_of_le_dist (hle.trans hd)⟩

/-- A translation-invariant kernel $\gamma(x, y) = \nu(x - y)$ on a normed group is of finite
range $\lambda > 0$ whenever $\nu(z) = 0$ for $\|z\| \ge \lambda$. -/
theorem isFiniteRangeKernel_sub_of_norm_ge {G : Type*} [NormedAddCommGroup G]
    {ν : G → ℝ} {lam : ℝ} (hlam : 0 < lam) (hν : ∀ z, lam ≤ ‖z‖ → ν z = 0) :
    IsFiniteRangeKernel (fun x y ↦ ν (x - y)) lam :=
  ⟨hlam, fun x y hd ↦ hν (x - y) (by rwa [← dist_eq_norm])⟩

/-- For a finite-range kernel $\gamma$ of radius $\lambda$, the free-space master integral
at $x$ localizes to the open ball $B_\lambda(x)$. -/
theorem freeSpaceMasterOp_eq_setIntegral_ball [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {γ : E → E → ℝ} {lam : ℝ}
    (hγ : IsFiniteRangeKernel γ lam) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x =
      ∫ y in Metric.ball x lam, (u y * γ y x - u x * γ x y) ∂μ := by
  rw [freeSpaceMasterOp_apply, ← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.ball x lam
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hxy : γ x y = 0 := hγ.eq_zero_of_notMem_ball hy
    have hyx : γ y x = 0 := hγ.eq_zero_of_le_dist (not_lt.mp hy)
    rw [hxy, hyx, mul_zero, mul_zero, sub_self]

end FreeSpaceMaster

/-! ### Section 3: Interaction domain $\Omega_{\mathcal{I}}$ -/

section InteractionDomain

variable {E : Type*}

/-- Interaction domain $\Omega_{\mathcal{I}} = (\bigcup_{x \in \Omega} B_\lambda(x)) \setminus
\Omega$ of a domain $\Omega \subseteq E$ for interaction radius $\lambda \in \mathbb{R}$. -/
def interactionDomain [PseudoMetricSpace E] (Ω : Set E) (lam : ℝ) : Set E :=
  (⋃ x ∈ Ω, Metric.ball x lam) \ Ω

/-- Unfolding equality for `interactionDomain`. -/
theorem interactionDomain_def [PseudoMetricSpace E] (Ω : Set E) (lam : ℝ) :
    interactionDomain Ω lam = (⋃ x ∈ Ω, Metric.ball x lam) \ Ω := by rfl

/-- Membership characterization of `interactionDomain`: $y \in \Omega_{\mathcal{I}}$ if and only
if $y \in B_\lambda(x)$ for some $x \in \Omega$ and $y \notin \Omega$. -/
theorem mem_interactionDomain_iff [PseudoMetricSpace E] {Ω : Set E} {lam : ℝ} {y : E} :
    y ∈ interactionDomain Ω lam ↔ (∃ x ∈ Ω, y ∈ Metric.ball x lam) ∧ y ∉ Ω := by
  simp [interactionDomain]

/-- Distance-form membership characterization of `interactionDomain`. -/
theorem mem_interactionDomain_iff_dist [PseudoMetricSpace E] {Ω : Set E} {lam : ℝ} {y : E} :
    y ∈ interactionDomain Ω lam ↔ (∃ x ∈ Ω, dist y x < lam) ∧ y ∉ Ω := by
  simp [interactionDomain, Metric.mem_ball]

/-- The interaction domain $\Omega_{\mathcal{I}}$ is disjoint from $\Omega$. -/
theorem disjoint_interactionDomain [PseudoMetricSpace E] (Ω : Set E) (lam : ℝ) :
    Disjoint Ω (interactionDomain Ω lam) :=
  disjoint_sdiff_self_right

/-- The interaction domain $\Omega_{\mathcal{I}}$ is contained in $\Omega^c$. -/
theorem interactionDomain_subset_compl [PseudoMetricSpace E] (Ω : Set E) (lam : ℝ) :
    interactionDomain Ω lam ⊆ Ωᶜ :=
  fun _ hy ↦ hy.2

/-- The interaction domain of the empty set is empty. -/
theorem interactionDomain_empty [PseudoMetricSpace E] (lam : ℝ) :
    interactionDomain (∅ : Set E) lam = ∅ := by
  simp [interactionDomain]

/-- For nonpositive radius $\lambda \le 0$, the interaction domain is empty. -/
theorem interactionDomain_of_nonpos [PseudoMetricSpace E] (Ω : Set E) {lam : ℝ}
    (hlam : lam ≤ 0) :
    interactionDomain Ω lam = ∅ := by
  ext y
  simp [interactionDomain, Metric.ball_eq_empty.mpr hlam]

/-- Monotonicity of `interactionDomain` in the radius $\lambda$. -/
theorem interactionDomain_mono_radius [PseudoMetricSpace E] (Ω : Set E)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    interactionDomain Ω lam₁ ⊆ interactionDomain Ω lam₂ := by
  intro y hy
  rcases mem_interactionDomain_iff.mp hy with ⟨⟨x, hx, hball⟩, hy_not⟩
  exact mem_interactionDomain_iff.mpr ⟨⟨x, hx, Metric.ball_subset_ball hle hball⟩, hy_not⟩

/-- For $\lambda > 0$, $\Omega \cup \Omega_{\mathcal{I}} = \bigcup_{x \in \Omega} B_\lambda(x)$.
-/
theorem union_interactionDomain_eq_biUnion [PseudoMetricSpace E] (Ω : Set E)
    {lam : ℝ} (hlam : 0 < lam) :
    Ω ∪ interactionDomain Ω lam = ⋃ x ∈ Ω, Metric.ball x lam := by
  have hsub : Ω ⊆ ⋃ x ∈ Ω, Metric.ball x lam := fun x hx ↦
    mem_biUnion hx (Metric.mem_ball_self hlam)
  rw [interactionDomain_def, union_sdiff_cancel hsub]

/-- For every $\lambda$, $\bigcup_{x \in \Omega} B_\lambda(x) \subseteq \Omega \cup
\Omega_{\mathcal{I}}$. -/
theorem biUnion_ball_subset_union_interactionDomain [PseudoMetricSpace E] (Ω : Set E)
    (lam : ℝ) :
    (⋃ x ∈ Ω, Metric.ball x lam) ⊆ Ω ∪ interactionDomain Ω lam := by
  intro y hy
  by_cases hyΩ : y ∈ Ω
  · exact Or.inl hyΩ
  · exact Or.inr ⟨hy, hyΩ⟩

/-- The union of balls $\bigcup_{x \in \Omega} B_\lambda(x)$ is open for any set $\Omega$. -/
theorem isOpen_biUnion_ball [PseudoMetricSpace E] (Ω : Set E) (lam : ℝ) :
    IsOpen (⋃ x ∈ Ω, Metric.ball x lam) :=
  isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- For $\lambda > 0$, $\Omega \cup \Omega_{\mathcal{I}}$ is open in $E$. -/
theorem isOpen_union_interactionDomain [PseudoMetricSpace E] (Ω : Set E)
    {lam : ℝ} (hlam : 0 < lam) :
    IsOpen (Ω ∪ interactionDomain Ω lam) := by
  rw [union_interactionDomain_eq_biUnion Ω hlam]
  exact isOpen_biUnion_ball Ω lam

/-- Measurability of the interaction domain $\Omega_{\mathcal{I}}$ whenever $\Omega$ is
measurable in an `OpensMeasurableSpace`. -/
theorem measurableSet_interactionDomain [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω) (lam : ℝ) :
    MeasurableSet (interactionDomain Ω lam) :=
  (isOpen_biUnion_ball Ω lam).measurableSet.diff hΩ

/-- Measurability of $\Omega \cup \Omega_{\mathcal{I}}$ whenever $\Omega$ is measurable in an
`OpensMeasurableSpace`. -/
theorem measurableSet_union_interactionDomain [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω) (lam : ℝ) :
    MeasurableSet (Ω ∪ interactionDomain Ω lam) :=
  hΩ.union (measurableSet_interactionDomain hΩ lam)

/-- For $\lambda > 0$, $\Omega \cup \Omega_{\mathcal{I}}$ is measurable in any
`OpensMeasurableSpace` without assuming measurability of $\Omega$. -/
theorem measurableSet_union_interactionDomain_of_pos [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (Ω : Set E) {lam : ℝ} (hlam : 0 < lam) :
    MeasurableSet (Ω ∪ interactionDomain Ω lam) :=
  (isOpen_union_interactionDomain Ω hlam).measurableSet

/-- Boundedness of $\Omega$ implies boundedness of $\bigcup_{x \in \Omega} B_\lambda(x)$. -/
theorem isBounded_biUnion_ball [PseudoMetricSpace E] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) (lam : ℝ) :
    Bornology.IsBounded (⋃ x ∈ Ω, Metric.ball x lam) := by
  rcases Metric.isBounded_iff.mp hΩ with ⟨C, hC⟩
  refine Metric.isBounded_iff.mpr ⟨C + 2 * max lam 0, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rcases mem_iUnion₂.mp hy₁ with ⟨x₁, hx₁, hy₁_ball⟩
  rcases mem_iUnion₂.mp hy₂ with ⟨x₂, hx₂, hy₂_ball⟩
  have hd₁ : dist y₁ x₁ ≤ max lam 0 :=
    le_trans (Metric.mem_ball.mp hy₁_ball).le (le_max_left lam 0)
  have hd₂ : dist x₂ y₂ ≤ max lam 0 := by
    rw [dist_comm]
    exact le_trans (Metric.mem_ball.mp hy₂_ball).le (le_max_left lam 0)
  have hx : dist x₁ x₂ ≤ C := hC hx₁ hx₂
  calc dist y₁ y₂ ≤ dist y₁ x₁ + dist x₁ y₂ := dist_triangle y₁ x₁ y₂
    _ ≤ dist y₁ x₁ + (dist x₁ x₂ + dist x₂ y₂) :=
        add_le_add le_rfl (dist_triangle x₁ x₂ y₂)
    _ ≤ max lam 0 + (C + max lam 0) := add_le_add hd₁ (add_le_add hx hd₂)
    _ = C + 2 * max lam 0 := by ring

/-- Boundedness of $\Omega$ implies boundedness of its interaction domain
$\Omega_{\mathcal{I}}$. -/
theorem isBounded_interactionDomain [PseudoMetricSpace E] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) (lam : ℝ) :
    Bornology.IsBounded (interactionDomain Ω lam) :=
  (isBounded_biUnion_ball hΩ lam).subset sdiff_subset

/-- Boundedness of $\Omega$ implies boundedness of $\Omega \cup \Omega_{\mathcal{I}}$. -/
theorem isBounded_union_interactionDomain [PseudoMetricSpace E] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) (lam : ℝ) :
    Bornology.IsBounded (Ω ∪ interactionDomain Ω lam) :=
  hΩ.union (isBounded_interactionDomain hΩ lam)

/-- On $\mathbb{R}$, for a nonempty open interval $(a, b)$ and $\lambda > 0$,
$(a, b) \cup \Omega_{\mathcal{I}} = (a - \lambda, b + \lambda)$. -/
theorem union_interactionDomain_Ioo {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam) :
    Ioo a b ∪ interactionDomain (Ioo a b) lam = Ioo (a - lam) (b + lam) := by
  rw [union_interactionDomain_eq_biUnion (Ioo a b) hlam]
  ext y
  simp only [mem_iUnion, exists_prop, Metric.mem_ball, Real.dist_eq, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, hyx⟩
    rcases abs_lt.mp hyx with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hay, hyb⟩
    let l : ℝ := max a (y - lam)
    let r : ℝ := min b (y + lam)
    have hlr : l < r :=
      lt_min (max_lt hab (by linarith)) (max_lt (by linarith) (by linarith))
    have hl₁ : a ≤ l := le_max_left a (y - lam)
    have hl₂ : y - lam ≤ l := le_max_right a (y - lam)
    have hr₁ : r ≤ b := min_le_left b (y + lam)
    have hr₂ : r ≤ y + lam := min_le_right b (y + lam)
    refine ⟨(l + r) / 2, ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- On $\mathbb{R}$, for a nonempty open interval $(a, b)$ and $\lambda > 0$,
$\Omega_{\mathcal{I}} = (a - \lambda, b + \lambda) \setminus (a, b)$. -/
theorem interactionDomain_Ioo {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam) :
    interactionDomain (Ioo a b) lam = Ioo (a - lam) (b + lam) \ Ioo a b := by
  rw [← union_interactionDomain_Ioo hab hlam]
  exact ((disjoint_interactionDomain (Ioo a b) lam).symm.sdiff_eq_left).symm.trans
    (union_sdiff_left).symm

end InteractionDomain

/-! ### Section 3: Confinement and the confined master equation -/

section ConfinedMaster

variable {E : Type*}

/-- If $\gamma$ is of finite range $\lambda$, $x \in \Omega$, and
$y \notin \Omega \cup \Omega_{\mathcal{I}}$, then $\gamma(x, y) = 0$. -/
theorem eq_zero_of_notMem_union_interactionDomain [PseudoMetricSpace E]
    {γ : E → E → ℝ} {lam : ℝ} (hγ : IsFiniteRangeKernel γ lam)
    {Ω : Set E} {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω ∪ interactionDomain Ω lam) :
    γ x y = 0 := by
  apply hγ.eq_zero_of_notMem_ball
  intro hy_ball
  exact hy (biUnion_ball_subset_union_interactionDomain Ω lam (mem_biUnion hx hy_ball))

/-- Reverse-direction vanishing under finite range: if $x \in \Omega$ and
$y \notin \Omega \cup \Omega_{\mathcal{I}}$, then $\gamma(y, x) = 0$. -/
theorem eq_zero_of_notMem_union_interactionDomain' [PseudoMetricSpace E]
    {γ : E → E → ℝ} {lam : ℝ} (hγ : IsFiniteRangeKernel γ lam)
    {Ω : Set E} {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω ∪ interactionDomain Ω lam) :
    γ y x = 0 := by
  apply hγ.eq_zero_of_le_dist
  by_contra hlt
  rw [not_le] at hlt
  have hy_ball : y ∈ Metric.ball x lam := hlt
  exact hy (biUnion_ball_subset_union_interactionDomain Ω lam (mem_biUnion hx hy_ball))

/-- Indicator-confined Lévy jump-rate kernel
$\gamma_{\mathrm{conf}}(x, y) = \mathbf{1}_{\Omega \cup \Omega_{\mathcal{I}}}(x)\,
\mathbf{1}_{\Omega \cup \Omega_{\mathcal{I}}}(y)\,\nu(x - y)$. -/
def confinedLevyKernel [PseudoMetricSpace E] [Sub E] (Ω : Set E) (lam : ℝ)
    (ν : E → ℝ) (x y : E) : ℝ :=
  (Ω ∪ interactionDomain Ω lam).indicator 1 x *
    (Ω ∪ interactionDomain Ω lam).indicator 1 y * ν (x - y)

/-- Unfolding equality for `confinedLevyKernel`. -/
theorem confinedLevyKernel_def [PseudoMetricSpace E] [Sub E] (Ω : Set E) (lam : ℝ)
    (ν : E → ℝ) (x y : E) :
    confinedLevyKernel Ω lam ν x y =
      (Ω ∪ interactionDomain Ω lam).indicator 1 x *
        (Ω ∪ interactionDomain Ω lam).indicator 1 y * ν (x - y) := by rfl

/-- Evaluation formula for `confinedLevyKernel`. -/
@[simp, grind =]
theorem confinedLevyKernel_apply [PseudoMetricSpace E] [Sub E] (Ω : Set E) (lam : ℝ)
    (ν : E → ℝ) (x y : E) :
    confinedLevyKernel Ω lam ν x y =
      (Ω ∪ interactionDomain Ω lam).indicator 1 x *
        (Ω ∪ interactionDomain Ω lam).indicator 1 y * ν (x - y) := by rfl

/-- For $x, y \in \Omega \cup \Omega_{\mathcal{I}}$,
`confinedLevyKernel Ω lam ν x y = ν (x - y)`. -/
theorem confinedLevyKernel_of_mem [PseudoMetricSpace E] [Sub E] {Ω : Set E} {lam : ℝ}
    {ν : E → ℝ} {x y : E} (hx : x ∈ Ω ∪ interactionDomain Ω lam)
    (hy : y ∈ Ω ∪ interactionDomain Ω lam) :
    confinedLevyKernel Ω lam ν x y = ν (x - y) := by
  simp [confinedLevyKernel_apply, hx, hy]

/-- Outside $(\Omega \cup \Omega_{\mathcal{I}}) \times (\Omega \cup \Omega_{\mathcal{I}})$,
`confinedLevyKernel` vanishes identically. -/
theorem confinedLevyKernel_eq_zero_of_notMem [PseudoMetricSpace E] [Sub E] {Ω : Set E}
    {lam : ℝ} (ν : E → ℝ) (x y : E)
    (hxy : (x, y) ∉ (Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam)) :
    confinedLevyKernel Ω lam ν x y = 0 := by
  simp only [mem_prod, not_and_or] at hxy
  rcases hxy with hx | hy
  · simp [confinedLevyKernel_apply, hx]
  · simp [confinedLevyKernel_apply, hy]

/-- If $\nu(z) = 0$ for $\|z\| \ge \lambda > 0$, then `confinedLevyKernel Ω lam ν` is of
finite range $\lambda$. -/
theorem isFiniteRangeKernel_confinedLevyKernel {G : Type*} [NormedAddCommGroup G]
    (Ω : Set G) {lam : ℝ} (hlam : 0 < lam) {ν : G → ℝ}
    (hν : ∀ z, lam ≤ ‖z‖ → ν z = 0) :
    IsFiniteRangeKernel (confinedLevyKernel Ω lam ν) lam := by
  refine ⟨hlam, fun x y hd ↦ ?_⟩
  rw [confinedLevyKernel_apply, hν (x - y) (by rwa [← dist_eq_norm]), mul_zero]

/-- If $\nu$ is even ($\nu(-z) = \nu(z)$), then `confinedLevyKernel Ω lam ν` is symmetric. -/
theorem confinedLevyKernel_symm {G : Type*} [PseudoMetricSpace G] [AddCommGroup G]
    (Ω : Set G) (lam : ℝ) {ν : G → ℝ} (hν : ∀ z, ν (-z) = ν z) (x y : G) :
    confinedLevyKernel Ω lam ν x y = confinedLevyKernel Ω lam ν y x := by
  simp only [confinedLevyKernel_apply]
  have hsub : x - y = -(y - x) := by abel
  rw [hsub, hν]
  ring

/-- Set-confined master equation right-hand side on $S \subseteq E$:
$(M_{\mu, S, \gamma} u)(x) = \int_S (u(y)\gamma(y, x) - u(x)\gamma(x, y))\,d\mu(y)$. -/
def confinedMasterOp [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (u : E → ℝ) (x : E) : ℝ :=
  ∫ y in S, (u y * γ y x - u x * γ x y) ∂μ

/-- Unfolding equality for `confinedMasterOp`. -/
theorem confinedMasterOp_def [MeasurableSpace E] (μ : Measure E) (S : Set E)
    (γ : E → E → ℝ) (u : E → ℝ) (x : E) :
    confinedMasterOp μ S γ u x = ∫ y in S, (u y * γ y x - u x * γ x y) ∂μ := by rfl

/-- Evaluation formula for `confinedMasterOp`. -/
@[simp, grind =]
theorem confinedMasterOp_apply [MeasurableSpace E] (μ : Measure E) (S : Set E)
    (γ : E → E → ℝ) (u : E → ℝ) (x : E) :
    confinedMasterOp μ S γ u x = ∫ y in S, (u y * γ y x - u x * γ x y) ∂μ := by rfl

/-- The confined master operator vanishes on the zero density. -/
theorem confinedMasterOp_zero [MeasurableSpace E] (μ : Measure E) (S : Set E)
    (γ : E → E → ℝ) (x : E) :
    confinedMasterOp μ S γ 0 x = 0 := by
  simp

/-- Negation linearity of `confinedMasterOp`. -/
theorem confinedMasterOp_neg [MeasurableSpace E] (μ : Measure E) (S : Set E)
    (γ : E → E → ℝ) (u : E → ℝ) (x : E) :
    confinedMasterOp μ S γ (-u) x = -confinedMasterOp μ S γ u x :=
  freeSpaceMasterOp_neg (μ.restrict S) γ u x

/-- Scalar homogeneity of `confinedMasterOp`. -/
theorem confinedMasterOp_smul [MeasurableSpace E] (μ : Measure E) (S : Set E)
    (γ : E → E → ℝ) (c : ℝ) (u : E → ℝ) (x : E) :
    confinedMasterOp μ S γ (c • u) x = c * confinedMasterOp μ S γ u x :=
  freeSpaceMasterOp_smul (μ.restrict S) γ c u x

/-- Additivity of `confinedMasterOp` on $S$ under integrability on $S$. -/
theorem confinedMasterOp_add [MeasurableSpace E] {μ : Measure E} {S : Set E}
    {γ : E → E → ℝ} {u v : E → ℝ} {x : E}
    (hu : IntegrableOn (fun y ↦ u y * γ y x - u x * γ x y) S μ)
    (hv : IntegrableOn (fun y ↦ v y * γ y x - v x * γ x y) S μ) :
    confinedMasterOp μ S γ (u + v) x =
      confinedMasterOp μ S γ u x + confinedMasterOp μ S γ v x :=
  freeSpaceMasterOp_add hu hv

/-- Subtraction linearity of `confinedMasterOp` on $S$ under integrability on $S$. -/
theorem confinedMasterOp_sub [MeasurableSpace E] {μ : Measure E} {S : Set E}
    {γ : E → E → ℝ} {u v : E → ℝ} {x : E}
    (hu : IntegrableOn (fun y ↦ u y * γ y x - u x * γ x y) S μ)
    (hv : IntegrableOn (fun y ↦ v y * γ y x - v x * γ x y) S μ) :
    confinedMasterOp μ S γ (u - v) x =
      confinedMasterOp μ S γ u x - confinedMasterOp μ S γ v x :=
  freeSpaceMasterOp_sub hu hv

/-- For a symmetric kernel $\gamma(x, y) = \gamma(y, x)$, `confinedMasterOp` equals
`-TauCeti.PDE.nonlocalOperator (μ.restrict S) γ u x`. -/
theorem confinedMasterOp_symm_eq_neg_nonlocalOperator [MeasurableSpace E]
    (μ : Measure E) (S : Set E) {γ : E → E → ℝ} (hγ : ∀ x y, γ x y = γ y x)
    (u : E → ℝ) (x : E) :
    confinedMasterOp μ S γ u x = -TauCeti.PDE.nonlocalOperator (μ.restrict S) γ u x :=
  freeSpaceMasterOp_symm_eq_neg_nonlocalOperator (μ.restrict S) hγ u x

/-- If $S$ is measurable and $\gamma$ vanishes outside $S \times S$, then the free-space
master operator coincides with the confined master operator on $S$ for every $x \in E$. -/
theorem freeSpaceMasterOp_eq_confinedMasterOp [MeasurableSpace E] (μ : Measure E)
    {S : Set E} (hS : MeasurableSet S) {γ : E → E → ℝ}
    (hγ : ∀ a b, (a, b) ∉ S ×ˢ S → γ a b = 0) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x = confinedMasterOp μ S γ u x := by
  rw [freeSpaceMasterOp_apply, confinedMasterOp_apply, ← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hxy : γ x y = 0 := hγ x y (fun hmem ↦ hy hmem.2)
    have hyx : γ y x = 0 := hγ y x (fun hmem ↦ hy hmem.1)
    rw [hxy, hyx, mul_zero, mul_zero, sub_self]

/-- Under the same hypotheses as `freeSpaceMasterOp_eq_confinedMasterOp`, for all $x \in E$,
the free-space master operator equals the indicator of `confinedMasterOp` on $S$. -/
theorem freeSpaceMasterOp_eq_indicator_confinedMasterOp [MeasurableSpace E] (μ : Measure E)
    {S : Set E} (hS : MeasurableSet S) {γ : E → E → ℝ}
    (hγ : ∀ a b, (a, b) ∉ S ×ˢ S → γ a b = 0) (u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ γ u x = S.indicator (confinedMasterOp μ S γ u) x := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, freeSpaceMasterOp_eq_confinedMasterOp μ hS hγ u x]
  · rw [indicator_of_notMem hx, freeSpaceMasterOp_apply]
    have hzero : (fun y ↦ u y * γ y x - u x * γ x y) = fun _ ↦ 0 := funext fun y ↦ by
      have hxy : γ x y = 0 := hγ x y (fun hmem ↦ hx hmem.1)
      have hyx : γ y x = 0 := hγ y x (fun hmem ↦ hx hmem.2)
      rw [hxy, hyx, mul_zero, mul_zero, sub_self]
    rw [hzero, integral_zero]

/-- For a general finite-range kernel $\gamma$ of radius $\lambda$ (not necessarily vanishing
outside $(\Omega \cup \Omega_{\mathcal{I}})^2$), at every $x \in \Omega$ the free-space
master operator restricts to $\Omega \cup \Omega_{\mathcal{I}}$. -/
theorem freeSpaceMasterOp_eq_confinedMasterOp_of_mem_domain [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) {γ : E → E → ℝ}
    {lam : ℝ} (hγ : IsFiniteRangeKernel γ lam) (Ω : Set E)
    (u : E → ℝ) {x : E} (hx : x ∈ Ω) :
    freeSpaceMasterOp μ γ u x =
      confinedMasterOp μ (Ω ∪ interactionDomain Ω lam) γ u x := by
  have hS : MeasurableSet (Ω ∪ interactionDomain Ω lam) :=
    measurableSet_union_interactionDomain_of_pos Ω hγ.pos
  rw [freeSpaceMasterOp_apply, confinedMasterOp_apply, ← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Ω ∪ interactionDomain Ω lam
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hxy : γ x y = 0 := eq_zero_of_notMem_union_interactionDomain hγ hx hy
    have hyx : γ y x = 0 := eq_zero_of_notMem_union_interactionDomain' hγ hx hy
    rw [hxy, hyx, mul_zero, mul_zero, sub_self]

/-- Conservation of the total confined integral: on an $s$-finite measure space, if
$(x, y) \mapsto u(y)\gamma(y, x) - u(x)\gamma(x, y)$ is integrable on $S \times S$, then
$\int_S (M_{\mu, S, \gamma} u)(x)\,d\mu(x) = 0$. -/
theorem integral_confinedMasterOp_eq_zero [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {S : Set E} {γ : E → E → ℝ} {u : E → ℝ}
    (hint : IntegrableOn (Function.uncurry fun x y ↦ u y * γ y x - u x * γ x y)
      (S ×ˢ S) (μ.prod μ)) :
    ∫ x in S, confinedMasterOp μ S γ u x ∂μ = 0 := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  exact integral_freeSpaceMasterOp_eq_zero hint

/-- Exact evaluation of `freeSpaceMasterOp` for `confinedLevyKernel` when
$\Omega \cup \Omega_{\mathcal{I}}$ is measurable. -/
theorem freeSpaceMasterOp_confinedLevyKernel_eq_of_measurableSet [PseudoMetricSpace E]
    [Sub E] [MeasurableSpace E] (μ : Measure E) {Ω : Set E} {lam : ℝ}
    (hS : MeasurableSet (Ω ∪ interactionDomain Ω lam)) (ν u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ (confinedLevyKernel Ω lam ν) u x =
      (Ω ∪ interactionDomain Ω lam).indicator
        (fun x ↦ ∫ y in Ω ∪ interactionDomain Ω lam,
          (u y * ν (y - x) - u x * ν (x - y)) ∂μ) x := by
  rw [freeSpaceMasterOp_eq_indicator_confinedMasterOp μ hS
    (confinedLevyKernel_eq_zero_of_notMem ν) u x]
  by_cases hx : x ∈ Ω ∪ interactionDomain Ω lam
  · simp only [indicator_of_mem hx, confinedMasterOp_apply]
    refine setIntegral_congr_fun hS fun y hy ↦ ?_
    rw [confinedLevyKernel_of_mem hy hx, confinedLevyKernel_of_mem hx hy]
  · simp [hx]

/-- Exact evaluation of `freeSpaceMasterOp` for `confinedLevyKernel` whenever $\lambda > 0$
in an `OpensMeasurableSpace`. -/
theorem freeSpaceMasterOp_confinedLevyKernel_eq [PseudoMetricSpace E] [Sub E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (Ω : Set E) {lam : ℝ}
    (hlam : 0 < lam) (ν u : E → ℝ) (x : E) :
    freeSpaceMasterOp μ (confinedLevyKernel Ω lam ν) u x =
      (Ω ∪ interactionDomain Ω lam).indicator
        (fun x ↦ ∫ y in Ω ∪ interactionDomain Ω lam,
          (u y * ν (y - x) - u x * ν (x - y)) ∂μ) x :=
  freeSpaceMasterOp_confinedLevyKernel_eq_of_measurableSet μ
    (measurableSet_union_interactionDomain_of_pos Ω hlam) ν u x

/-- On $\Omega \cup \Omega_{\mathcal{I}}$ (for $\lambda > 0$), `freeSpaceMasterOp` for
`confinedLevyKernel` equals $\int_{\Omega \cup \Omega_{\mathcal{I}}}
(u(y)\nu(y - x) - u(x)\nu(x - y))\,d\mu(y)$. -/
theorem freeSpaceMasterOp_confinedLevyKernel_eq_of_mem [PseudoMetricSpace E] [Sub E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) {Ω : Set E} {lam : ℝ}
    (hlam : 0 < lam) (ν u : E → ℝ) {x : E} (hx : x ∈ Ω ∪ interactionDomain Ω lam) :
    freeSpaceMasterOp μ (confinedLevyKernel Ω lam ν) u x =
      ∫ y in Ω ∪ interactionDomain Ω lam, (u y * ν (y - x) - u x * ν (x - y)) ∂μ := by
  rw [freeSpaceMasterOp_confinedLevyKernel_eq μ Ω hlam ν u x, indicator_of_mem hx]

end ConfinedMaster

/-! ### Formalization note counterexamples and non-degenerate real witness -/

section CounterexamplesAndWitness

private theorem integrableOn_Ioo_one (a b : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo a b) volume := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) volume :=
    continuousOn_const.integrableOn_Icc
  exact h1.mono_set Ioo_subset_Icc_self

private theorem integrable_indicator_Ioo_one (a b : ℝ) :
    Integrable ((Ioo a b).indicator (fun _ ↦ (1 : ℝ))) volume :=
  (integrableOn_Ioo_one a b).integrable_indicator measurableSet_Ioo

private theorem setIntegral_Ioo_indicator_one (S : Set ℝ) (a b : ℝ) (hab : a ≤ b)
    (hsub : Ioo a b ⊆ S) :
    ∫ y in S, (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = b - a := by
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- **Counterexample (outside the confined domain).** On $\mathbb{R}$ with Lebesgue measure,
$\Omega = (0, 1)$, $\lambda = 1$, uniform finite-range jump kernel
$\nu = \mathbf{1}_{(-1, 1)}$, and density $u = \mathbf{1}_{(-1, 2)}$, all standing assumptions
hold, yet at $x = 3 \notin \Omega \cup \Omega_{\mathcal{I}}$ the true free-space master
operator of `confinedLevyKernel Ω lam ν` is $0$ while the unshifted display
$\int_{\Omega \cup \Omega_{\mathcal{I}}} (u(y)\nu(y) - u(x)\nu(x))\,dy$ evaluates to $2$. -/
theorem not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display :
    let Ω : Set ℝ := Ioo 0 1
    let lam : ℝ := 1
    let ν : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1)
    let u : ℝ → ℝ := (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ 1)
    0 < lam ∧ MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      IsFiniteRangeKernel (fun a b ↦ ν (a - b)) lam ∧
      (∀ z, 0 ≤ ν z) ∧ (∀ z, ν (-z) = ν z) ∧ Integrable ν volume ∧
      (∀ z, 0 ≤ u z) ∧ Integrable u volume ∧
      freeSpaceMasterOp volume (confinedLevyKernel Ω lam ν) u 3 = 0 ∧
      ∫ y in Ω ∪ interactionDomain Ω lam, (u y * ν y - u 3 * ν 3) ∂volume = 2 ∧
      freeSpaceMasterOp volume (confinedLevyKernel Ω lam ν) u 3 ≠
        ∫ y in Ω ∪ interactionDomain Ω lam, (u y * ν y - u 3 * ν 3) ∂volume := by
  dsimp only
  have hS : Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1 = Ioo (-1 : ℝ) 2 := by
    have h := union_interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hfr : IsFiniteRangeKernel
      (fun a b : ℝ ↦ (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (a - b)) 1 := by
    refine isFiniteRangeKernel_sub_of_norm_ge one_pos fun z hz ↦ ?_
    refine indicator_of_notMem (fun hmem ↦ ?_) _
    rw [Real.norm_eq_abs] at hz
    have habs : |z| < 1 := abs_lt.mpr hmem
    linarith
  have hν_nonneg : ∀ z : ℝ, 0 ≤ (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hν_even : ∀ z : ℝ,
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (-z) =
        (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · have hnz : -z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [indicator_of_mem hnz, indicator_of_mem hz]
    · have hnz : -z ∉ Ioo (-1 : ℝ) 1 := fun hmem ↦
        hz ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [indicator_of_notMem hnz, indicator_of_notMem hz]
  have hu_nonneg : ∀ z : ℝ, 0 ≤ (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hLHS : freeSpaceMasterOp volume
      (confinedLevyKernel (Ioo 0 1) 1 ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1)))
      ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ 1)) 3 = 0 := by
    rw [freeSpaceMasterOp_confinedLevyKernel_eq volume (Ioo 0 1) one_pos, hS]
    refine indicator_of_notMem (fun hmem ↦ ?_) _
    linarith [hmem.2]
  have hRHS : ∫ y in Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1,
      ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y *
          (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y -
        (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) 3 *
          (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) 3) ∂volume = 2 := by
    rw [hS]
    have h3 : (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) 3 = 0 :=
      indicator_of_notMem (fun hmem ↦ by linarith [hmem.2]) _
    have hcongr : ∫ y in Ioo (-1 : ℝ) 2,
        ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y *
            (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y -
          (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) 3 *
            (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) 3) ∂volume =
        ∫ y in Ioo (-1 : ℝ) 2,
          (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [h3, zero_mul, sub_zero, indicator_of_mem hy, one_mul]
    rw [hcongr, setIntegral_Ioo_indicator_one (Ioo (-1 : ℝ) 2) (-1) 1 (by norm_num)
      (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)]
    norm_num
  refine ⟨one_pos, measurableSet_Ioo, Metric.isBounded_Ioo 0 1, hfr, hν_nonneg, hν_even,
    integrable_indicator_Ioo_one (-1) 1, hu_nonneg, integrable_indicator_Ioo_one (-1) 2,
    hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

/-- **Counterexample (inside the domain $\Omega$).** With the same parameters as
`not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display`, at $x = 1/2 \in \Omega$ the exact
free-space master operator of `confinedLevyKernel Ω lam ν` is $0$ (by symmetry of $\nu$ and
constancy of $u$ on $\Omega \cup \Omega_{\mathcal{I}}$), whereas the unshifted display
$\int_{\Omega \cup \Omega_{\mathcal{I}}} (u(y)\nu(y) - u(x)\nu(x))\,dy$ evaluates to $-1$. -/
theorem not_freeSpaceMasterOp_confinedLevyKernel_eq_paper_display_mem_domain :
    let Ω : Set ℝ := Ioo 0 1
    let lam : ℝ := 1
    let ν : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1)
    let u : ℝ → ℝ := (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ 1)
    let x : ℝ := 1 / 2
    x ∈ Ω ∧
      freeSpaceMasterOp volume (confinedLevyKernel Ω lam ν) u x = 0 ∧
      ∫ y in Ω ∪ interactionDomain Ω lam, (u y * ν y - u x * ν x) ∂volume = -1 ∧
      freeSpaceMasterOp volume (confinedLevyKernel Ω lam ν) u x ≠
        ∫ y in Ω ∪ interactionDomain Ω lam, (u y * ν y - u x * ν x) ∂volume := by
  dsimp only
  have hxΩ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hS : Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1 = Ioo (-1 : ℝ) 2 := by
    have h := union_interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hxS : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1 := Or.inl hxΩ
  have hν_even : ∀ z : ℝ,
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (-z) =
        (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · have hnz : -z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [indicator_of_mem hnz, indicator_of_mem hz]
    · have hnz : -z ∉ Ioo (-1 : ℝ) 1 := fun hmem ↦
        hz ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [indicator_of_notMem hnz, indicator_of_notMem hz]
  have hLHS : freeSpaceMasterOp volume
      (confinedLevyKernel (Ioo 0 1) 1 ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1)))
      ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ 1)) (1 / 2) = 0 := by
    rw [freeSpaceMasterOp_confinedLevyKernel_eq_of_mem volume one_pos _ _ hxS, hS]
    have hcongr : ∫ y in Ioo (-1 : ℝ) 2,
        ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y *
            (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (y - 1 / 2) -
          (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) (1 / 2) *
            (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (1 / 2 - y)) ∂volume =
        ∫ _ in Ioo (-1 : ℝ) 2, (0 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hx_mem : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
      rw [indicator_of_mem hy, indicator_of_mem hx_mem, one_mul, one_mul]
      have hneg : y - 1 / 2 = -(1 / 2 - y) := by ring
      rw [hneg, hν_even, sub_self]
    rw [hcongr, integral_zero]
  have hRHS : ∫ y in Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1,
      ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y *
          (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y -
        (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) (1 / 2) *
          (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (1 / 2)) ∂volume = -1 := by
    rw [hS]
    have hx_mem₂ : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
    have hx_mem₁ : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hcongr : ∫ y in Ioo (-1 : ℝ) 2,
        ((Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y *
            (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y -
          (Ioo (-1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) (1 / 2) *
            (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (1 / 2)) ∂volume =
        ∫ y in Ioo (-1 : ℝ) 2,
          ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y - 1) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [indicator_of_mem hy, indicator_of_mem hx_mem₂, indicator_of_mem hx_mem₁, one_mul,
        one_mul]
    rw [hcongr, integral_sub (integrable_indicator_Ioo_one (-1) 1).integrableOn
      (integrableOn_Ioo_one (-1) 2)]
    have h1 : ∫ y in Ioo (-1 : ℝ) 2,
        (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = 2 := by
      rw [setIntegral_Ioo_indicator_one (Ioo (-1 : ℝ) 2) (-1) 1 (by norm_num)
        (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)]
      norm_num
    have h2 : ∫ _ in Ioo (-1 : ℝ) 2, (1 : ℝ) ∂volume = 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [h1, h2]
    norm_num
  refine ⟨hxΩ, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

/-- **Non-degenerate real witness** for the finite-range interaction domain, kernel confinement,
free-space-to-confined equivalence, and total-integral conservation on $\Omega = (0, 1)$,
$\lambda = 1$, $\nu = \mathbf{1}_{(-1, 1)}$, $u = \mathbf{1}_{(0, 1)}$, and $x = 1/2 \in \Omega$,
where the master operator takes the nonzero value $-1$. -/
theorem exists_witness_confinedMasterOp_real :
    ∃ (Ω : Set ℝ) (lam : ℝ) (γ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ),
      Ω = Ioo 0 1 ∧
      lam = 1 ∧
      x ∈ Ω ∧
      IsFiniteRangeKernel γ lam ∧
      interactionDomain Ω lam = Ioo (-1) 2 \ Ioo 0 1 ∧
      MeasurableSet (Ω ∪ interactionDomain Ω lam) ∧
      (∀ a b, (a, b) ∉ (Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam) →
        γ a b = 0) ∧
      freeSpaceMasterOp volume γ u x =
        confinedMasterOp volume (Ω ∪ interactionDomain Ω lam) γ u x ∧
      confinedMasterOp volume (Ω ∪ interactionDomain Ω lam) γ u x ≠ 0 ∧
      IntegrableOn (Function.uncurry fun a b ↦ u b * γ b a - u a * γ a b)
        ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam))
        (volume.prod volume) ∧
      ∫ a in Ω ∪ interactionDomain Ω lam,
        confinedMasterOp volume (Ω ∪ interactionDomain Ω lam) γ u a ∂volume = 0 := by
  let Ω : Set ℝ := Ioo 0 1
  let lam : ℝ := 1
  let ν : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ 1)
  let γ : ℝ → ℝ → ℝ := confinedLevyKernel Ω lam ν
  let u : ℝ → ℝ := (Ioo 0 1).indicator (fun _ ↦ 1)
  let x : ℝ := 1 / 2
  have hS : Ω ∪ interactionDomain Ω lam = Ioo (-1 : ℝ) 2 := by
    have h := union_interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hΩI : interactionDomain Ω lam = Ioo (-1 : ℝ) 2 \ Ioo 0 1 := by
    have h := interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hS_meas : MeasurableSet (Ω ∪ interactionDomain Ω lam) := by
    rw [hS]
    exact measurableSet_Ioo
  have hfr : IsFiniteRangeKernel γ lam := by
    refine isFiniteRangeKernel_confinedLevyKernel Ω one_pos fun z hz ↦ ?_
    refine indicator_of_notMem (fun hmem ↦ ?_) _
    rw [Real.norm_eq_abs] at hz
    have habs : |z| < 1 := abs_lt.mpr hmem
    linarith
  have hxΩ : x ∈ Ω := by norm_num [x, Ω]
  have hxS : x ∈ Ω ∪ interactionDomain Ω lam := Or.inl hxΩ
  have hvanish :
      ∀ a b, (a, b) ∉ (Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam) →
        γ a b = 0 :=
    confinedLevyKernel_eq_zero_of_notMem ν
  have heq_op : freeSpaceMasterOp volume γ u x =
      confinedMasterOp volume (Ω ∪ interactionDomain Ω lam) γ u x :=
    freeSpaceMasterOp_eq_confinedMasterOp volume hS_meas hvanish u x
  have hval : confinedMasterOp volume (Ω ∪ interactionDomain Ω lam) γ u x = -1 := by
    rw [confinedMasterOp_apply, hS]
    have hcongr : ∫ y in Ioo (-1 : ℝ) 2, (u y * γ y x - u x * γ x y) ∂volume =
        ∫ y in Ioo (-1 : ℝ) 2,
          ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y -
            (Ioo (-1 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) y) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [γ]
      have hyS : y ∈ Ω ∪ interactionDomain Ω lam := hS ▸ hy
      rw [confinedLevyKernel_of_mem hyS hxS, confinedLevyKernel_of_mem hxS hyS]
      have hux : u x = 1 := indicator_of_mem hxΩ _
      dsimp only [x]
      have h1 : u y * ν (y - 1 / 2) = (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y := by
        by_cases hy0 : y ∈ Ioo (0 : ℝ) 1
        · have hyx : y - 1 / 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
          dsimp only [u, ν]
          rw [indicator_of_mem hy0, indicator_of_mem hyx, one_mul]
        · dsimp only [u]
          rw [indicator_of_notMem hy0, zero_mul]
      have h2 : ν (1 / 2 - y) = (Ioo (-1 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) y := by
        by_cases hyh : y ∈ Ioo (-1 / 2 : ℝ) (3 / 2)
        · have hxy : 1 / 2 - y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hyh.2], by linarith [hyh.1]⟩
          dsimp only [ν]
          rw [indicator_of_mem hxy, indicator_of_mem hyh]
        · have hxy : 1 / 2 - y ∉ Ioo (-1 : ℝ) 1 := fun hmem ↦
            hyh ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          dsimp only [ν]
          rw [indicator_of_notMem hxy, indicator_of_notMem hyh]
      rw [hux, one_mul, h1, h2]
    rw [hcongr, integral_sub (integrable_indicator_Ioo_one 0 1).integrableOn
      (integrable_indicator_Ioo_one (-1 / 2) (3 / 2)).integrableOn]
    have hi1 : ∫ y in Ioo (-1 : ℝ) 2,
        (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = 1 := by
      rw [setIntegral_Ioo_indicator_one (Ioo (-1 : ℝ) 2) 0 1 (by norm_num)
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
      norm_num
    have hi2 : ∫ y in Ioo (-1 : ℝ) 2,
        (Ioo (-1 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = 2 := by
      rw [setIntegral_Ioo_indicator_one (Ioo (-1 : ℝ) 2) (-1 / 2) (3 / 2) (by norm_num)
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
      norm_num
    rw [hi1, hi2]
    norm_num
  have hne : confinedMasterOp volume (Ω ∪ interactionDomain Ω lam) γ u x ≠ 0 := by
    rw [hval]
    norm_num
  have hint_prod : IntegrableOn (Function.uncurry fun a b ↦ u b * γ b a - u a * γ a b)
      ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam))
      (volume.prod volume) := by
    have hu_meas : Measurable u := measurable_const.indicator measurableSet_Ioo
    have hS_ind_meas : Measurable ((Ω ∪ interactionDomain Ω lam).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hS_meas
    have hν_meas : Measurable ν := measurable_const.indicator measurableSet_Ioo
    have hγ_meas : Measurable (Function.uncurry γ) := by
      refine ((hS_ind_meas.comp measurable_fst).mul (hS_ind_meas.comp measurable_snd)).mul ?_
      exact hν_meas.comp (measurable_fst.sub measurable_snd)
    have hf_meas : Measurable (Function.uncurry fun a b ↦ u b * γ b a - u a * γ a b) :=
      ((hu_meas.comp measurable_snd).mul (hγ_meas.comp measurable_swap)).sub
        ((hu_meas.comp measurable_fst).mul hγ_meas)
    have hvol_lt : (volume.prod volume)
        ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam)) < ⊤ := by
      rw [Measure.prod_prod, hS, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hconst : IntegrableOn (fun _ : ℝ × ℝ ↦ (2 : ℝ))
        ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam))
        (volume.prod volume) :=
      integrableOn_const hvol_lt.ne
    refine hconst.mono' hf_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hind_le : ∀ (T : Set ℝ) (z : ℝ), |T.indicator (fun _ ↦ (1 : ℝ)) z| ≤ 1 := fun T z ↦ by
      by_cases hz : z ∈ T
      · simp [hz]
      · simp [hz]
    have hγ_le : ∀ a b, |γ a b| ≤ 1 := fun a b ↦ by
      simp only [γ, confinedLevyKernel_apply, abs_mul]
      calc |(Ω ∪ interactionDomain Ω lam).indicator 1 a| *
            |(Ω ∪ interactionDomain Ω lam).indicator 1 b| * |ν (a - b)|
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hind_le _ a) (hind_le _ b)
            (abs_nonneg _) zero_le_one) (hind_le _ (a - b)) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hu_le : ∀ z, |u z| ≤ 1 := fun z ↦ hind_le _ z
    rw [Real.norm_eq_abs]
    calc |u p.2 * γ p.2 p.1 - u p.1 * γ p.1 p.2|
        ≤ |u p.2 * γ p.2 p.1| + |u p.1 * γ p.1 p.2| := abs_sub _ _
      _ = |u p.2| * |γ p.2 p.1| + |u p.1| * |γ p.1 p.2| := by simp [abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := add_le_add
          (mul_le_mul (hu_le p.2) (hγ_le p.2 p.1) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hu_le p.1) (hγ_le p.1 p.2) (abs_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  refine ⟨Ω, lam, γ, u, x, rfl, rfl, hxΩ, hfr, hΩI, hS_meas, hvanish, heq_op, hne,
    hint_prod, integral_confinedMasterOp_eq_zero hint_prod⟩

end CounterexamplesAndWitness

end Papers.arxiv_1411_1817
