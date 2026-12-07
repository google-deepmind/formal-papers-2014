module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Bierkens,
   "Non-reversible Metropolis-Hastings", arXiv:1401.8087 (arXiv:1401.8087v4),
   https://arxiv.org/abs/1401.8087 (Stat. Comput. 26, 1213-1228, 2016,
   DOI: 10.1007/s11222-015-9598-x). Original paper copyright (c) 2014 Joris Bierkens,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1401_8087.GeneralStateSpace

import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Non-Reversible Metropolis–Hastings in Euclidean State Spaces

This module formalizes the continuous-state-space Euclidean Lebesgue-density theory and dominance
scaling results from Sections 4.1 and 5 of Joris Bierkens, *Non-reversible Metropolis–Hastings*
(`arXiv:1401.8087v4`):

1. **Section 4.1 — Euclidean Lebesgue-density NRMH**: compatible vorticity densities
   `Papers.«arxiv-1401.8087».IsCompatibleEuclideanVorticity` on `EuclideanSpace ℝ (Fin n)`,
   pointwise flux bounds and joint Lebesgue integrability of $\gamma$, the Euclidean Hastings ratio
   `Papers.«arxiv-1401.8087».euclideanNRMHRatio`, acceptance probability
   `Papers.«arxiv-1401.8087».euclideanNRMHAcceptProb`, and transition kernel
   `Papers.«arxiv-1401.8087».euclideanNRMHKernel` with its Bochner set-integral representation,
   invariant density theorem (via
   `Papers.«arxiv-1401.8087».invariant_and_vorticityMeasureOf_generalNRMHKernel`), and
   non-reversibility criterion when $\gamma$ does not vanish Lebesgue-almost everywhere.
2. **Section 5 — Target-density lower-bound scaling**: transfer of compatible Euclidean vorticity
   densities from a strictly positive reference density $\pi_0$ to any integrable target density
   $\pi \ge k\,\pi_0$ ($k > 0$) by rescaling $\widetilde{\gamma} = k\,\gamma$, together with an
   explicit non-reversible continuous witness on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Papers.«arxiv-1401.8087».IsCompatibleEuclideanVorticity`,
  `Papers.«arxiv-1401.8087».vorticity_bounds_of_euclidean_conditions`,
  `Papers.«arxiv-1401.8087».integrable_uncurry_of_euclideanVorticity_bounds`.
* `Papers.«arxiv-1401.8087».euclideanNRMHRatio`, `Papers.«arxiv-1401.8087».euclideanNRMHAcceptProb`,
  `Papers.«arxiv-1401.8087».euclideanNRMHKernel`,
  `Papers.«arxiv-1401.8087».isMarkovKernel_euclideanNRMHKernel`,
  `Papers.«arxiv-1401.8087».euclideanNRMHKernel_real_apply`.
* `Papers.«arxiv-1401.8087».invariant_and_vorticityMeasureOf_euclideanNRMHKernel`,
  `Papers.«arxiv-1401.8087».invariant_euclideanNRMHKernel`,
  `Papers.«arxiv-1401.8087».vorticityMeasureOf_euclideanNRMHKernel`,
  `Papers.«arxiv-1401.8087».not_isReversible_euclideanNRMHKernel`,
  `Papers.«arxiv-1401.8087».exists_setIntegral_ne_of_not_ae_eq_zero_vorticity`.
* `Papers.«arxiv-1401.8087».isCompatibleEuclideanVorticity_const_mul_of_le`,
  `Papers.«arxiv-1401.8087».invariant_euclideanNRMHKernel_const_mul_of_le`,
  `Papers.«arxiv-1401.8087».exists_nonreversible_euclideanNRMHKernel`.

## Source correspondence

* Section 4.1:
  * Eqs. (11)–(15):
    `Papers.«arxiv-1401.8087».IsCompatibleEuclideanVorticity`,
    `Papers.«arxiv-1401.8087».vorticity_bounds_of_euclidean_conditions`,
    `Papers.«arxiv-1401.8087».integrable_uncurry_of_euclideanVorticity_bounds`.
  * Eq. (16) and kernel:
    `Papers.«arxiv-1401.8087».euclideanNRMHRatio`,
    `Papers.«arxiv-1401.8087».euclideanNRMHAcceptProb`,
    `Papers.«arxiv-1401.8087».euclideanNRMHKernel`,
    `Papers.«arxiv-1401.8087».euclideanNRMHKernel_real_apply`.
  * Theorem 4.1 and non-reversibility:
    `Papers.«arxiv-1401.8087».isMarkovKernel_euclideanNRMHKernel`,
    `Papers.«arxiv-1401.8087».invariant_and_vorticityMeasureOf_euclideanNRMHKernel`,
    `Papers.«arxiv-1401.8087».invariant_euclideanNRMHKernel`,
    `Papers.«arxiv-1401.8087».vorticityMeasureOf_euclideanNRMHKernel`,
    `Papers.«arxiv-1401.8087».not_isReversible_euclideanNRMHKernel`,
    `Papers.«arxiv-1401.8087».exists_setIntegral_ne_of_not_ae_eq_zero_vorticity`.
* Section 5:
  * Dominance scaling: `Papers.«arxiv-1401.8087».isCompatibleEuclideanVorticity_const_mul_of_le`,
    `Papers.«arxiv-1401.8087».invariant_euclideanNRMHKernel_const_mul_of_le`.
-/

@[expose] public section

namespace Papers.arxiv_1401_8087

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

section EuclideanNRMH

/-- Euclidean compatibility conditions (skew-symmetry, vanishing first marginal, support
containment, symmetric flux support, and flux nonnegativity) for $(\pi, q, \gamma)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def IsCompatibleEuclideanVorticity {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x y, γ x y = -γ y x) ∧
  (∀ ⦃A : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet A →
    ∫ p in A ×ˢ univ, γ p.1 p.2 ∂(volume.prod volume) = 0) ∧
  (∀ x y, π x * q x y = 0 → γ x y = 0) ∧
  (∀ x y, π x * q x y = 0 ↔ π y * q y x = 0) ∧
  (∀ x y, π x * q x y ≠ 0 → 0 ≤ γ x y + π y * q y x)

theorem isCompatibleEuclideanVorticity_def {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCompatibleEuclideanVorticity π q γ =
      ((∀ x y, γ x y = -γ y x) ∧
      (∀ ⦃A : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet A →
        ∫ p in A ×ˢ univ, γ p.1 p.2 ∂(volume.prod volume) = 0) ∧
      (∀ x y, π x * q x y = 0 → γ x y = 0) ∧
      (∀ x y, π x * q x y = 0 ↔ π y * q y x = 0) ∧
      (∀ x y, π x * q x y ≠ 0 → 0 ≤ γ x y + π y * q y x)) := rfl

@[simp, grind =]
theorem isCompatibleEuclideanVorticity_iff {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCompatibleEuclideanVorticity π q γ ↔
      (∀ x y, γ x y = -γ y x) ∧
      (∀ ⦃A : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet A →
        ∫ p in A ×ˢ univ, γ p.1 p.2 ∂(volume.prod volume) = 0) ∧
      (∀ x y, π x * q x y = 0 → γ x y = 0) ∧
      (∀ x y, π x * q x y = 0 ↔ π y * q y x = 0) ∧
      (∀ x y, π x * q x y ≠ 0 → 0 ≤ γ x y + π y * q y x) := Iff.rfl

/-- Pointwise bounds $-\pi(y)\,q(y, x) \le \gamma(x, y) \le \pi(x)\,q(x, y)$ everywhere on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem vorticity_bounds_of_euclidean_conditions {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hskew : ∀ x y, γ x y = -γ y x)
    (hzero : ∀ x y, π x * q x y = 0 → γ x y = 0)
    (hsym0 : ∀ x y, π x * q x y = 0 ↔ π y * q y x = 0)
    (hnonneg : ∀ x y, π x * q x y ≠ 0 → 0 ≤ γ x y + π y * q y x)
    (x y : EuclideanSpace ℝ (Fin n)) :
    -(π y * q y x) ≤ γ x y ∧ γ x y ≤ π x * q x y := by
  refine ⟨?_, ?_⟩
  · by_cases hxy : π x * q x y = 0
    · rw [hzero x y hxy, (hsym0 x y).mp hxy, neg_zero]
    · linarith [hnonneg x y hxy]
  · by_cases hyx : π y * q y x = 0
    · have hxy := (hsym0 x y).mpr hyx; rw [hzero x y hxy, hxy]
    · linarith [hnonneg y x hyx, hskew x y]

/-- Joint Lebesgue integrability of $\gamma$ on $\mathbb{R}^n \times \mathbb{R}^n$, ensuring that
all Bochner set integrals of $\gamma$ are genuine. -/
theorem integrable_uncurry_of_euclideanVorticity_bounds {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hskew : ∀ x y, γ x y = -γ y x)
    (hzero : ∀ x y, π x * q x y = 0 → γ x y = 0)
    (hsym0 : ∀ x y, π x * q x y = 0 ↔ π y * q y x = 0)
    (hnonneg : ∀ x y, π x * q x y ≠ 0 → 0 ≤ γ x y + π y * q y x) :
    Integrable (Function.uncurry γ) (volume.prod volume) := by
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ π p.1 * q p.1 p.2
  have hf_ae_meas : AEMeasurable f (volume.prod volume) :=
    (hπ_int.aestronglyMeasurable.comp_fst).aemeasurable.mul hq_meas.aemeasurable
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg (hπ_nonneg p.1) (hq_nonneg p.1 p.2)
  have hq_int : ∀ x, Integrable (q x) volume := fun x ↦ by
    by_contra hnot; linarith [integral_undef hnot, hq_prob x]
  have hf_lintegral : ∫⁻ p, ENNReal.ofReal (f p) ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod _ hf_ae_meas.ennreal_ofReal]
    have hinner : ∀ x,
        (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂volume) = ENNReal.ofReal (π x) := fun x ↦ by
      have hint_x : Integrable (fun y ↦ π x * q x y) volume := (hq_int x).const_mul (π x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun y ↦ hf_nonneg (x, y)), integral_const_mul, hq_prob x, mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hπ_int (ae_of_all _ hπ_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hf_int : Integrable f (volume.prod volume) :=
    ⟨hf_ae_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg)).mpr hf_lintegral⟩
  have hbound : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖Function.uncurry γ p‖ ≤ f p + f p.swap := fun p ↦ by
    have hbd := vorticity_bounds_of_euclidean_conditions hskew hzero hsym0 hnonneg p.1 p.2
    have h1 : 0 ≤ π p.1 * q p.1 p.2 := hf_nonneg p
    have h2 : 0 ≤ π p.2 * q p.2 p.1 := hf_nonneg p.swap
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by change -(π p.1 * q p.1 p.2 + π p.2 * q p.2 p.1) ≤ γ p.1 p.2; linarith [hbd.1],
      by change γ p.1 p.2 ≤ π p.1 * q p.1 p.2 + π p.2 * q p.2 p.1; linarith [hbd.2]⟩
  exact (hf_int.add hf_int.swap).mono' hγ_meas.aestronglyMeasurable (ae_of_all _ hbound)

/-- Euclidean non-reversible Hastings ratio
$R(x, y) = \frac{\gamma(x, y) + \pi(y)\,q(y, x)}{\pi(x)\,q(x, y)}$ when $\pi(x)\,q(x, y) \neq 0$,
and $1$ otherwise. -/
noncomputable def euclideanNRMHRatio {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if π x * q x y = 0 then 1 else (γ x y + π y * q y x) / (π x * q x y)

theorem euclideanNRMHRatio_def {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanNRMHRatio π q γ x y =
      if π x * q x y = 0 then 1 else (γ x y + π y * q y x) / (π x * q x y) := rfl

@[simp, grind =]
theorem euclideanNRMHRatio_of_mul_eq_zero {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (h0 : π x * q x y = 0) :
    euclideanNRMHRatio π q γ x y = 1 := by rw [euclideanNRMHRatio_def, ite_eq_left h0]

/-- Formula for `euclideanNRMHRatio` on the positive-density support $\pi(x)\,q(x, y) \neq 0$. -/
theorem euclideanNRMHRatio_of_mul_ne_zero {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (h0 : π x * q x y ≠ 0) :
    euclideanNRMHRatio π q γ x y = (γ x y + π y * q y x) / (π x * q x y) := by
  rw [euclideanNRMHRatio_def, ite_eq_right h0]

/-- Joint measurability of `euclideanNRMHRatio`. -/
theorem measurable_uncurry_euclideanNRMHRatio {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : Measurable π) (hq : Measurable (Function.uncurry q))
    (hγ : Measurable (Function.uncurry γ)) :
    Measurable (Function.uncurry (euclideanNRMHRatio π q γ)) := by
  have hfwd := (hπ.comp measurable_fst).mul hq
  have hrev := (hπ.comp measurable_snd).mul (hq.comp measurable_swap)
  exact Measurable.ite (hfwd (measurableSet_singleton 0)) measurable_const
    ((hγ.add hrev).div hfwd)

/-- Euclidean NRMH acceptance probability $A(x, y) = \min(1, R(x, y))$. -/
noncomputable def euclideanNRMHAcceptProb {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min 1 (euclideanNRMHRatio π q γ x y)

theorem euclideanNRMHAcceptProb_def {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanNRMHAcceptProb π q γ x y = min 1 (euclideanNRMHRatio π q γ x y) := rfl

@[simp, grind =]
theorem euclideanNRMHAcceptProb_apply {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanNRMHAcceptProb π q γ x y = min 1 (euclideanNRMHRatio π q γ x y) := rfl

/-- The Euclidean NRMH acceptance probability is bounded above by $1$ everywhere. -/
theorem euclideanNRMHAcceptProb_le_one {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : euclideanNRMHAcceptProb π q γ x y ≤ 1 :=
  min_le_left 1 _

/-- Joint measurability of `euclideanNRMHAcceptProb`. -/
theorem measurable_uncurry_euclideanNRMHAcceptProb {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : Measurable π) (hq : Measurable (Function.uncurry q))
    (hγ : Measurable (Function.uncurry γ)) :
    Measurable (Function.uncurry (euclideanNRMHAcceptProb π q γ)) :=
  measurable_const.min (measurable_uncurry_euclideanNRMHRatio hπ hq hγ)

/-- Euclidean NRMH transition kernel on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanNRMHKernel {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  acceptRejectKernel (proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (q x y)))
    (fun x y ↦ ENNReal.ofReal (euclideanNRMHAcceptProb π q γ x y))

theorem euclideanNRMHKernel_def {n : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    euclideanNRMHKernel π q γ =
      acceptRejectKernel (proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (q x y)))
        (fun x y ↦ ENNReal.ofReal (euclideanNRMHAcceptProb π q γ x y)) := rfl

private lemma measurable_uncurry_ofReal_q {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (q x y)) := hq.ennreal_ofReal

private lemma lintegral_ofReal_q_eq_one {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (q x y) ∂volume = 1 := by
  have hq_int : Integrable (q x) volume := by
    by_contra hnot; linarith [integral_undef hnot, hq_prob x]
  rw [← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ (hq_nonneg x)), hq_prob x,
    ENNReal.ofReal_one]

/-- When $q$ is jointly measurable, nonnegative, and integrates to $1$ for every $x$, and $\pi,
\gamma$ are measurable, `euclideanNRMHKernel π q γ` is a Markov kernel. -/
theorem isMarkovKernel_euclideanNRMHKernel {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ)) :
    IsMarkovKernel (euclideanNRMHKernel π q γ) := by
  have _ : IsMarkovKernel (proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (q x y))) :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_ofReal_q hq_meas)
      (lintegral_ofReal_q_eq_one hq_nonneg hq_prob)
  rw [euclideanNRMHKernel_def]
  exact isMarkovKernel_acceptRejectKernel _
    ((measurable_uncurry_euclideanNRMHAcceptProb hπ_meas hq_meas hγ_meas).ennreal_ofReal)
    fun x y ↦ ENNReal.ofReal_le_one.mpr (euclideanNRMHAcceptProb_le_one π q γ x y)

/-- Explicit Bochner set-integral formula for `euclideanNRMHKernel`:
$P(x, B) = \int_B A(x, y)\,q(x, y)\,\mathrm{d}y +
\bigl(1 - \int_{\mathbb{R}^n} A(x, y)\,q(x, y)\,\mathrm{d}y\bigr)\,\mathbf{1}_B(x)$. -/
theorem euclideanNRMHKernel_real_apply {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hnonneg : ∀ x y, π x * q x y ≠ 0 → 0 ≤ γ x y + π y * q y x)
    (x : EuclideanSpace ℝ (Fin n)) {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    (euclideanNRMHKernel π q γ x).real B =
      (∫ y in B, euclideanNRMHAcceptProb π q γ x y * q x y) +
        (1 - ∫ y, euclideanNRMHAcceptProb π q γ x y * q x y) * B.indicator 1 x := by
  let Q := proposalDensityKernel volume (fun u v ↦ ENNReal.ofReal (q u v))
  let α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun u v ↦ ENNReal.ofReal (euclideanNRMHAcceptProb π q γ u v)
  have _ : IsMarkovKernel Q :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_ofReal_q hq_meas)
      (lintegral_ofReal_q_eq_one hq_nonneg hq_prob)
  have hα : Measurable (Function.uncurry α) :=
    (measurable_uncurry_euclideanNRMHAcceptProb hπ_meas hq_meas hγ_meas).ennreal_ofReal
  have hA_nonneg : ∀ u v, 0 ≤ euclideanNRMHAcceptProb π q γ u v := fun u v ↦ by
    rw [euclideanNRMHAcceptProb_apply]
    refine le_min zero_le_one ?_
    by_cases h0 : π u * q u v = 0
    · rw [euclideanNRMHRatio_of_mul_eq_zero h0]; exact zero_le_one
    · rw [euclideanNRMHRatio_of_mul_ne_zero h0]
      exact div_nonneg (hnonneg u v h0)
        (lt_of_le_of_ne (mul_nonneg (hπ_nonneg u) (hq_nonneg u v)) (Ne.symm h0)).le
  have hq_int : Integrable (q x) volume := by
    by_contra hnot; linarith [integral_undef hnot, hq_prob x]
  have hAq_int : Integrable (fun y ↦ euclideanNRMHAcceptProb π q γ x y * q x y) volume := by
    refine hq_int.mono'
      (((measurable_uncurry_euclideanNRMHAcceptProb hπ_meas hq_meas hγ_meas).of_uncurry_left.mul
        hq_meas.of_uncurry_left).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA_nonneg x y) (hq_nonneg x y))]
    exact mul_le_of_le_one_left (hq_nonneg x y) (euclideanNRMHAcceptProb_le_one π q γ x y)
  have hset_int : ∀ (S : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet S →
      (∫⁻ y in S, α x y ∂(Q x)).toReal =
        ∫ y in S, euclideanNRMHAcceptProb π q γ x y * q x y := fun S hS ↦ by
    rw [proposalDensityKernel_apply volume (measurable_uncurry_ofReal_q hq_meas) x,
      setLIntegral_withDensity_eq_setLIntegral_mul volume
        (measurable_uncurry_ofReal_q hq_meas).of_uncurry_left hα.of_uncurry_left hS]
    have hnn : ∀ y, 0 ≤ euclideanNRMHAcceptProb π q γ x y * q x y :=
      fun y ↦ mul_nonneg (hA_nonneg x y) (hq_nonneg x y)
    have hl : (∫⁻ y in S, ((fun z ↦ ENNReal.ofReal (q x z)) * α x) y ∂volume) =
        ∫⁻ y in S, ENNReal.ofReal (euclideanNRMHAcceptProb π q γ x y * q x y) ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (q x y)), ← ENNReal.ofReal_mul (hA_nonneg x y)]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hAq_int.integrableOn (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun y _ ↦ hnn y)]
  have hle : ∀ z, α x z ≤ 1 :=
    fun z ↦ ENNReal.ofReal_le_one.mpr (euclideanNRMHAcceptProb_le_one π q γ x z)
  have hacc_B_lt : (∫⁻ y in B, α x y ∂(Q x)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (Q x) B)
      ((lintegral_mono fun z ↦ hle z).trans_eq (by simp))
  have hacc_univ_le : (∫⁻ z, α x z ∂(Q x)) ≤ 1 :=
    (lintegral_mono fun z ↦ hle z).trans_eq (by simp)
  have hrej_lt : B.indicator 1 x * (1 - ∫⁻ z, α x z ∂(Q x)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by by_cases hx : x ∈ B <;> simp [hx])
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  rw [Measure.real, euclideanNRMHKernel_def, acceptRejectKernel_apply' Q hα x hB,
    ← acceptRejectRejectionProb_apply, acceptRejectRejectionProb_eq_one_sub Q hα x hle,
    ENNReal.toReal_add hacc_B_lt hrej_lt, hset_int B hB, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hacc_univ_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ← setLIntegral_univ, hset_int univ MeasurableSet.univ, setIntegral_univ]
  congr 1; by_cases hx : x ∈ B <;> simp [hx]

private lemma ae_euclideanNRMH_generalNRMHRatio {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hcomp : IsCompatibleEuclideanVorticity π q γ) :
    let πμ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
    let Q := proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (q x y))
    let Γ : SignedMeasure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      (volume.prod volume).withDensityᵥ (Function.uncurry γ)
    forwardMeasure πμ Q ≪ backwardMeasure πμ Q ∧
      backwardMeasure πμ Q ≪ forwardMeasure πμ Q ∧
      IsVorticityMeasure Γ ∧
      IsSignedAbsContinuous Γ (forwardMeasure πμ Q) ∧
      (∀ᵐ p ∂forwardMeasure πμ Q,
        generalNRMHRatio πμ Q Γ p = euclideanNRMHRatio π q γ p.1 p.2) := by
  intro πμ Q Γ
  have _ : IsFiniteMeasure πμ := isFiniteMeasure_withDensity_ofReal hπ_int.2
  have _ : IsMarkovKernel Q :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_ofReal_q hq_meas)
      (lintegral_ofReal_q_eq_one hq_nonneg hq_prob)
  have _ : IsSFiniteKernel
      (Kernel.withDensity (Kernel.const (EuclideanSpace ℝ (Fin n)) volume)
        (fun x y ↦ ENNReal.ofReal (q x y))) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  rcases hcomp with ⟨hskew, hmarg, hzero, hsym0, hnonneg⟩
  have hγ_int : Integrable (Function.uncurry γ) (volume.prod volume) :=
    integrable_uncurry_of_euclideanVorticity_bounds hπ_nonneg hπ_int hq_meas hq_nonneg hq_prob
      hγ_meas hskew hzero hsym0 hnonneg
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ π p.1 * q p.1 p.2
  have hf_meas : Measurable f := (hπ_meas.comp measurable_fst).mul hq_meas
  have hswap_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (f p.swap)) := (hf_meas.comp measurable_swap).ennreal_ofReal
  have hF_wd : forwardMeasure πμ Q =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)) := by
    have hQ : Q = Kernel.withDensity (Kernel.const (EuclideanSpace ℝ (Fin n)) volume)
        (fun x y ↦ ENNReal.ofReal (q x y)) := proposalDensityKernel_def _ _
    have hπμ : πμ = volume.withDensity (fun x ↦ ENNReal.ofReal (π x)) := rfl
    rw [forwardMeasure_def, hπμ, hQ, Measure.withDensity_compProd_withDensity hπ_meas.ennreal_ofReal
      (measurable_uncurry_ofReal_q hq_meas)]
    simp only [Measure.compProd_const]
    exact withDensity_congr_ae (ae_of_all _ fun p ↦ (ENNReal.ofReal_mul (hπ_nonneg p.1)).symm)
  have hB_wd : backwardMeasure πμ Q =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p.swap)) := by
    rw [backwardMeasure_def, ← forwardMeasure_def, hF_wd]
    ext E hE
    rw [Measure.map_apply measurable_swap hE,
      withDensity_apply _ (measurable_swap hE), withDensity_apply _ hE]
    simpa [Prod.swap_swap] using
      Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))).setLIntegral_comp_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding (fun p ↦ ENNReal.ofReal (f p.swap)) E
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg (hπ_nonneg p.1) (hq_nonneg p.1 p.2)
  have hFB : forwardMeasure πμ Q ≪ backwardMeasure πμ Q := by
    rw [hF_wd, hB_wd]
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_
    rw [withDensity_apply _ hE, setLIntegral_eq_zero_iff hE hswap_meas] at hE0
    rw [withDensity_apply _ hE, setLIntegral_eq_zero_iff hE hf_meas.ennreal_ofReal]
    filter_upwards [hE0] with p hp hmem
    have hp0 : f p = 0 :=
      (hsym0 p.1 p.2).mpr (le_antisymm (ENNReal.ofReal_eq_zero.mp (hp hmem)) (hf_nonneg p.swap))
    rw [hp0, ENNReal.ofReal_zero]
  have hBF : backwardMeasure πμ Q ≪ forwardMeasure πμ Q := by
    rw [hF_wd, hB_wd]
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_
    rw [withDensity_apply _ hE, setLIntegral_eq_zero_iff hE hf_meas.ennreal_ofReal] at hE0
    rw [withDensity_apply _ hE, setLIntegral_eq_zero_iff hE hswap_meas]
    filter_upwards [hE0] with p hp hmem
    have hsw : f p.swap = 0 :=
      (hsym0 p.1 p.2).mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (hp hmem)) (hf_nonneg p))
    rw [hsw, ENNReal.ofReal_zero]
  have hΓvort : IsVorticityMeasure Γ := by
    refine ⟨fun A B hA hB ↦ ?_, fun A hA ↦ ?_⟩
    · rw [withDensityᵥ_apply hγ_int (hA.prod hB), withDensityᵥ_apply hγ_int (hB.prod hA),
        ← setIntegral_prod_swap A B (Function.uncurry γ), ← integral_neg]
      exact setIntegral_congr_fun (hB.prod hA) fun p _ ↦ hskew p.2 p.1
    · rw [withDensityᵥ_apply hγ_int (hA.prod .univ)]; exact hmarg hA
  have hΓ_le_F : IsSignedAbsContinuous Γ (forwardMeasure πμ Q) := by
    rw [isSignedAbsContinuous_iff_absolutelyContinuous]
    refine VectorMeasure.AbsolutelyContinuous.mk fun E hE hEF ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hE, hF_wd, withDensity_apply _ hE,
      setLIntegral_eq_zero_iff hE hf_meas.ennreal_ofReal] at hEF
    rw [withDensityᵥ_apply hγ_int hE]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hEF] with p hp hmem
    exact hzero p.1 p.2 (le_antisymm (ENNReal.ofReal_eq_zero.mp (hp hmem)) (hf_nonneg p))
  have hvol_F : ∀ᵐ p ∂forwardMeasure πμ Q, 0 < f p := by
    rw [hF_wd, ae_withDensity_iff hf_meas.ennreal_ofReal]
    exact ae_of_all _ fun _ hp ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hp)
  have hratio_meas : Measurable (fun p ↦ ENNReal.ofReal (f p.swap / f p)) :=
    ((hf_meas.comp measurable_swap).div hf_meas).ennreal_ofReal
  have hrn_B : (backwardMeasure πμ Q).rnDeriv (forwardMeasure πμ Q) =ᵐ[forwardMeasure πμ Q]
      fun p ↦ ENNReal.ofReal (f p.swap / f p) := by
    have hB_eq : backwardMeasure πμ Q =
        (forwardMeasure πμ Q).withDensity (fun p ↦ ENNReal.ofReal (f p.swap / f p)) := by
      rw [hF_wd, hB_wd, ← withDensity_mul₀ hf_meas.ennreal_ofReal.aemeasurable
        hratio_meas.aemeasurable]
      refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
      by_cases hp0 : f p = 0
      · have hsw : f p.swap = 0 := (hsym0 p.1 p.2).mp hp0
        simp [hp0, hsw]
      · rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf_nonneg p), mul_div_cancel₀ _ hp0]
    conv_lhs => rw [hB_eq]
    exact Measure.rnDeriv_withDensity (forwardMeasure πμ Q) hratio_meas
  have hrn_Γ : Γ.rnDeriv (forwardMeasure πμ Q) =ᵐ[forwardMeasure πμ Q]
      fun p ↦ Function.uncurry γ p / f p := by
    have hpt : ∀ p, (ENNReal.ofReal (f p)).toReal • (Function.uncurry γ p / f p) =
        Function.uncurry γ p := fun p ↦ by
      rw [ENNReal.toReal_ofReal (hf_nonneg p), smul_eq_mul]
      by_cases hp0 : f p = 0
      · have hγ0 : Function.uncurry γ p = 0 := hzero p.1 p.2 hp0
        rw [hp0, zero_mul, hγ0]
      · exact mul_div_cancel₀ _ hp0
    have h_int_ratio : Integrable (fun p ↦ Function.uncurry γ p / f p) (forwardMeasure πμ Q) := by
      rw [hF_wd, integrable_withDensity_iff_integrable_smul' hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simpa only [funext hpt] using hγ_int
    have hΓ_eq : Γ = (forwardMeasure πμ Q).withDensityᵥ (fun p ↦ Function.uncurry γ p / f p) := by
      ext E hE
      rw [withDensityᵥ_apply hγ_int hE, withDensityᵥ_apply h_int_ratio hE, hF_wd,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hE]
      exact setIntegral_congr_fun hE fun p _ ↦ (hpt p).symm
    exact (SignedMeasure.eq_rnDeriv (0 : SignedMeasure _) (fun p ↦ Function.uncurry γ p / f p)
      h_int_ratio VectorMeasure.MutuallySingular.zero_left (by rw [zero_add]; exact hΓ_eq)).symm
  refine ⟨hFB, hBF, hΓvort, hΓ_le_F, ?_⟩
  filter_upwards [hvol_F, hrn_B, hrn_Γ] with p hp_pos hB_rn hΓ_rn
  rw [generalNRMHRatio_apply, hΓ_rn, hB_rn,
    ENNReal.toReal_ofReal (div_nonneg (hf_nonneg p.swap) hp_pos.le),
    euclideanNRMHRatio_of_mul_ne_zero hp_pos.ne']
  change γ p.1 p.2 / f p + f p.swap / f p = (γ p.1 p.2 + f p.swap) / f p
  ring

/-- Main continuous-state-space NRMH theorem on `EuclideanSpace ℝ (Fin n)`: under
`IsCompatibleEuclideanVorticity`, `euclideanNRMHKernel π q γ` is a Markov kernel leaving
`volume.withDensity (ENNReal.ofReal ∘ π)` invariant, with vorticity signed measure
`(volume.prod volume).withDensityᵥ (Function.uncurry γ)`. -/
theorem invariant_and_vorticityMeasureOf_euclideanNRMHKernel {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hcomp : IsCompatibleEuclideanVorticity π q γ) :
    let πμ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
    have : IsFiniteMeasure πμ := isFiniteMeasure_withDensity_ofReal hπ_int.2
    have : IsMarkovKernel (euclideanNRMHKernel π q γ) :=
      isMarkovKernel_euclideanNRMHKernel hπ_meas hq_meas hq_nonneg hq_prob hγ_meas
    IsMarkovKernel (euclideanNRMHKernel π q γ) ∧
      (euclideanNRMHKernel π q γ).Invariant πμ ∧
      vorticityMeasureOf πμ (euclideanNRMHKernel π q γ) =
        (volume.prod volume).withDensityᵥ (Function.uncurry γ) := by
  intro πμ _ _
  let Q := proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (q x y))
  let Γ : SignedMeasure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (volume.prod volume).withDensityᵥ (Function.uncurry γ)
  have _ : IsMarkovKernel Q :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_ofReal_q hq_meas)
      (lintegral_ofReal_q_eq_one hq_nonneg hq_prob)
  have hP_mk : IsMarkovKernel (euclideanNRMHKernel π q γ) := ‹_›
  obtain ⟨hFB, hBF, hΓvort, hΓac, hR_ae⟩ :=
    ae_euclideanNRMH_generalNRMHRatio hπ_meas hπ_nonneg hπ_int hq_meas hq_nonneg hq_prob
      hγ_meas hcomp
  rcases hcomp with ⟨_, _, _, _, hnonneg⟩
  have hR_nonneg : 0 ≤ᵐ[forwardMeasure πμ Q] generalNRMHRatio πμ Q Γ := by
    filter_upwards [hR_ae] with p hp
    rw [Pi.zero_apply, hp]
    by_cases h0 : π p.1 * q p.1 p.2 = 0
    · rw [euclideanNRMHRatio_of_mul_eq_zero h0]; exact zero_le_one
    · rw [euclideanNRMHRatio_of_mul_ne_zero h0]
      exact div_nonneg (hnonneg p.1 p.2 h0)
        (lt_of_le_of_ne (mul_nonneg (hπ_nonneg p.1) (hq_nonneg p.1 p.2)) (Ne.symm h0)).le
  have hcongr_F : ∀ᵐ x ∂πμ,
      generalNRMHKernel πμ Q Γ x = euclideanNRMHKernel π q γ x := by
    have hR_ae' : ∀ᵐ p ∂(πμ ⊗ₘ Q),
        generalNRMHRatio πμ Q Γ p = euclideanNRMHRatio π q γ p.1 p.2 := by
      simpa only [← forwardMeasure_def] using hR_ae
    filter_upwards [Measure.ae_ae_of_ae_compProd hR_ae'] with x hx
    ext B hB
    rw [generalNRMHKernel_def, euclideanNRMHKernel_def]
    have hα_gen : Measurable (Function.uncurry
        fun x y ↦ ENNReal.ofReal (generalNRMHAcceptProb πμ Q Γ x y)) :=
      (measurable_uncurry_generalNRMHAcceptProb πμ Q Γ).ennreal_ofReal
    have hα_euc : Measurable (Function.uncurry
        fun x y ↦ ENNReal.ofReal (euclideanNRMHAcceptProb π q γ x y)) :=
      (measurable_uncurry_euclideanNRMHAcceptProb hπ_meas hq_meas hγ_meas).ennreal_ofReal
    rw [acceptRejectKernel_apply' Q hα_gen x hB, acceptRejectKernel_apply' Q hα_euc x hB]
    congr 1
    · refine setLIntegral_congr_fun_ae hB (hx.mono fun y hy _ ↦ ?_)
      simp only [generalNRMHAcceptProb_apply, euclideanNRMHAcceptProb_apply, hy]
    · congr 1; refine lintegral_congr_ae (hx.mono fun y hy ↦ ?_)
      simp only [generalNRMHAcceptProb_apply, euclideanNRMHAcceptProb_apply, hy]
  have hgen := invariant_and_vorticityMeasureOf_generalNRMHKernel hFB hBF hΓvort hΓac hR_nonneg
  refine ⟨hP_mk, ?_, ?_⟩
  · rw [Kernel.Invariant]
    exact (Measure.bind_congr_right (hcongr_F.mono fun _ h ↦ h.symm)).trans hgen.1.def
  · have hF_eq : forwardMeasure πμ (generalNRMHKernel πμ Q Γ) =
        forwardMeasure πμ (euclideanNRMHKernel π q γ) := by
      rw [forwardMeasure_def, forwardMeasure_def]; exact Measure.compProd_congr hcongr_F
    have hB_eq : backwardMeasure πμ (generalNRMHKernel πμ Q Γ) =
        backwardMeasure πμ (euclideanNRMHKernel π q γ) := by
      rw [backwardMeasure_def, backwardMeasure_def, ← forwardMeasure_def, ← forwardMeasure_def,
        hF_eq]
    refine signedMeasure_ext_prod fun A B hA hB ↦ ?_
    have h1 := vorticityMeasureOf_apply πμ (euclideanNRMHKernel π q γ) (hA.prod hB)
    have h2 := vorticityMeasureOf_apply πμ (generalNRMHKernel πμ Q Γ) (hA.prod hB)
    have h3 : vorticityMeasureOf πμ (generalNRMHKernel πμ Q Γ) (A ×ˢ B) = Γ (A ×ˢ B) :=
      congrArg (fun s : SignedMeasure _ ↦ s (A ×ˢ B)) hgen.2
    rw [h1, ← hF_eq, ← hB_eq, ← h2, h3]

/-- Stationarity of `volume.withDensity (ENNReal.ofReal ∘ π)` under `euclideanNRMHKernel`. -/
theorem invariant_euclideanNRMHKernel {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hcomp : IsCompatibleEuclideanVorticity π q γ) :
    (euclideanNRMHKernel π q γ).Invariant (volume.withDensity fun x ↦ ENNReal.ofReal (π x)) :=
  (invariant_and_vorticityMeasureOf_euclideanNRMHKernel hπ_meas hπ_nonneg hπ_int
    hq_meas hq_nonneg hq_prob hγ_meas hcomp).2.1

/-- Vorticity identification for `euclideanNRMHKernel` with respect to
`volume.withDensity (ENNReal.ofReal ∘ π)`. -/
theorem vorticityMeasureOf_euclideanNRMHKernel {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hcomp : IsCompatibleEuclideanVorticity π q γ) :
    let πμ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
    have : IsFiniteMeasure πμ := isFiniteMeasure_withDensity_ofReal hπ_int.2
    have : IsMarkovKernel (euclideanNRMHKernel π q γ) :=
      isMarkovKernel_euclideanNRMHKernel hπ_meas hq_meas hq_nonneg hq_prob hγ_meas
    vorticityMeasureOf πμ (euclideanNRMHKernel π q γ) =
      (volume.prod volume).withDensityᵥ (Function.uncurry γ) :=
  (invariant_and_vorticityMeasureOf_euclideanNRMHKernel hπ_meas hπ_nonneg hπ_int
    hq_meas hq_nonneg hq_prob hγ_meas hcomp).2.2

/-- Non-reversibility criterion: when $\gamma$ is not Lebesgue-almost everywhere zero,
`euclideanNRMHKernel π q γ` is not reversible with respect to
`volume.withDensity (ENNReal.ofReal ∘ π)`. -/
theorem not_isReversible_euclideanNRMHKernel {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hcomp : IsCompatibleEuclideanVorticity π q γ)
    (hne : ¬ (Function.uncurry γ =ᵐ[volume.prod volume] 0)) :
    ¬ (euclideanNRMHKernel π q γ).IsReversible
        (volume.withDensity fun x ↦ ENNReal.ofReal (π x)) := by
  let πμ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
  have _ : IsFiniteMeasure πμ := isFiniteMeasure_withDensity_ofReal hπ_int.2
  have _ : IsMarkovKernel (euclideanNRMHKernel π q γ) :=
    isMarkovKernel_euclideanNRMHKernel hπ_meas hq_meas hq_nonneg hq_prob hγ_meas
  rcases hcomp with ⟨hskew, hmarg, hzero, hsym0, hnonneg⟩
  have hγ_int := integrable_uncurry_of_euclideanVorticity_bounds hπ_nonneg hπ_int hq_meas
    hq_nonneg hq_prob hγ_meas hskew hzero hsym0 hnonneg
  have hvort := vorticityMeasureOf_euclideanNRMHKernel hπ_meas hπ_nonneg hπ_int
    hq_meas hq_nonneg hq_prob hγ_meas ⟨hskew, hmarg, hzero, hsym0, hnonneg⟩
  intro hrev
  rw [isReversible_iff_vorticityMeasureOf_eq_zero, hvort] at hrev
  exact hne ((Integrable.withDensityᵥ_eq_iff hγ_int (integrable_zero _ _ _)).mp
    (by rwa [withDensityᵥ_zero]))

/-- Explicit set-integral witness of non-reversibility: when $\gamma$ is not a.e. zero, there
exist measurable $B_1, B_2 \subseteq \mathbb{R}^n$ with
$\int_{B_1} \pi(x)\,P(x, B_2)\,\mathrm{d}x \neq \int_{B_2} \pi(x)\,P(x, B_1)\,\mathrm{d}x$. -/
theorem exists_setIntegral_ne_of_not_ae_eq_zero_vorticity {n : ℕ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_nonneg : ∀ x y, 0 ≤ q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hcomp : IsCompatibleEuclideanVorticity π q γ)
    (hne : ¬ (Function.uncurry γ =ᵐ[volume.prod volume] 0)) :
    ∃ (B₁ B₂ : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
        ∫ x in B₁, π x * (euclideanNRMHKernel π q γ x).real B₂ ≠
          ∫ x in B₂, π x * (euclideanNRMHKernel π q γ x).real B₁ := by
  let πμ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
  have _ : IsFiniteMeasure πμ := isFiniteMeasure_withDensity_ofReal hπ_int.2
  have _ : IsMarkovKernel (euclideanNRMHKernel π q γ) :=
    isMarkovKernel_euclideanNRMHKernel hπ_meas hq_meas hq_nonneg hq_prob hγ_meas
  have hnot_rev := not_isReversible_euclideanNRMHKernel hπ_meas hπ_nonneg hπ_int hq_meas
    hq_nonneg hq_prob hγ_meas hcomp hne
  have hex : ∃ (B₁ B₂ : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
        ∫⁻ x in B₁, euclideanNRMHKernel π q γ x B₂ ∂πμ ≠
          ∫⁻ x in B₂, euclideanNRMHKernel π q γ x B₁ ∂πμ := by
    by_contra h_all; push Not at h_all
    exact hnot_rev fun B₁ B₂ hB₁ hB₂ ↦ h_all B₁ B₂ hB₁ hB₂
  rcases hex with ⟨B₁, B₂, hB₁, hB₂, hne_lint⟩
  refine ⟨B₁, B₂, hB₁, hB₂, ?_⟩
  have hflux_real : ∀ (U V : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet U → MeasurableSet V →
      (∫⁻ x in U, euclideanNRMHKernel π q γ x V ∂πμ).toReal =
        ∫ x in U, π x * (euclideanNRMHKernel π q γ x).real V := fun U V hU hV ↦ by
    have hmeas_V : Measurable (fun x ↦ euclideanNRMHKernel π q γ x V) := Kernel.measurable_coe _ hV
    have hlt1 : ∀ x, euclideanNRMHKernel π q γ x V ≤ 1 :=
      fun x ↦ (measure_mono (subset_univ V)).trans_eq measure_univ
    have hnn : ∀ x, 0 ≤ π x * (euclideanNRMHKernel π q γ x).real V :=
      fun x ↦ mul_nonneg (hπ_nonneg x) ENNReal.toReal_nonneg
    have h_int : Integrable (fun x ↦ π x * (euclideanNRMHKernel π q γ x).real V) volume := by
      refine hπ_int.mono' (hπ_meas.mul hmeas_V.ennreal_toReal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hr_le : (euclideanNRMHKernel π q γ x).real V ≤ 1 := by
        rw [Measure.real]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hlt1 x)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      exact mul_le_of_le_one_right (hπ_nonneg x) hr_le
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hπ_meas.ennreal_ofReal hmeas_V hU]
    have hl : (∫⁻ x in U, ((fun z ↦ ENNReal.ofReal (π z)) *
          fun z ↦ euclideanNRMHKernel π q γ z V) x ∂volume) =
        ∫⁻ x in U, ENNReal.ofReal (π x * (euclideanNRMHKernel π q γ x).real V) ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      rw [Pi.mul_apply, ENNReal.ofReal_mul (hπ_nonneg x), Measure.real,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hlt1 x))]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal h_int.integrableOn (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hU fun x _ ↦ hnn x)]
  have hfin : ∀ (U V : Set (EuclideanSpace ℝ (Fin n))),
      (∫⁻ x in U, euclideanNRMHKernel π q γ x V ∂πμ) ≠ ⊤ := fun U V ↦
    ne_top_of_le_ne_top (measure_ne_top πμ U)
      ((lintegral_mono fun _ ↦ (measure_mono (subset_univ V)).trans_eq measure_univ).trans_eq
        (by simp))
  intro heq_real; apply hne_lint
  rw [← ENNReal.toReal_eq_toReal_iff' (hfin B₁ B₂) (hfin B₂ B₁),
    hflux_real B₁ B₂ hB₁ hB₂, hflux_real B₂ B₁ hB₂ hB₁, heq_real]

/-- Target-density dominance scaling: if $\pi_0 > 0$, $q > 0$, and $\gamma$ satisfy
`IsCompatibleEuclideanVorticity`, and $\pi \ge k\,\pi_0$ ($k > 0$), then $(\pi, q, k\,\gamma)$
satisfies `IsCompatibleEuclideanVorticity`. -/
theorem isCompatibleEuclideanVorticity_const_mul_of_le {n : ℕ}
    {π₀ π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℝ} (hk : 0 < k)
    (hπ₀_pos : ∀ x, 0 < π₀ x) (hq_pos : ∀ x y, 0 < q x y)
    (hle : ∀ x, k * π₀ x ≤ π x)
    (hcomp : IsCompatibleEuclideanVorticity π₀ q γ) :
    IsCompatibleEuclideanVorticity π q (fun x y ↦ k * γ x y) := by
  rcases hcomp with ⟨hskew, hmarg, _, _, hnonneg⟩
  have hπ_pos : ∀ x, 0 < π x := fun x ↦ lt_of_lt_of_le (mul_pos hk (hπ₀_pos x)) (hle x)
  refine ⟨fun x y ↦ ?_, fun A hA ↦ ?_, fun x y h0 ↦ ?_, fun x y ↦ ?_, fun x y _ ↦ ?_⟩
  · dsimp only; rw [hskew x y, mul_neg]
  · simp_rw [integral_const_mul, hmarg hA, mul_zero]
  · exact absurd h0 (mul_pos (hπ_pos x) (hq_pos x y)).ne'
  · simp [(mul_pos (hπ_pos x) (hq_pos x y)).ne', (mul_pos (hπ_pos y) (hq_pos y x)).ne']
  · have h0 := hnonneg x y (mul_pos (hπ₀_pos x) (hq_pos x y)).ne'
    have hmul_le : k * (π₀ y * q y x) ≤ π y * q y x := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle y) (hq_pos y x).le
    linarith [mul_nonneg hk.le h0]

/-- Under $\pi \ge k\,\pi_0$ ($k > 0$), `euclideanNRMHKernel π q (fun x y ↦ k * γ x y)` is a
Markov kernel leaving `volume.withDensity (ENNReal.ofReal ∘ π)` invariant. -/
theorem invariant_euclideanNRMHKernel_const_mul_of_le {n : ℕ}
    {π₀ π : EuclideanSpace ℝ (Fin n) → ℝ}
    {q γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℝ} (hk : 0 < k)
    (hπ₀_pos : ∀ x, 0 < π₀ x)
    (hπ_meas : Measurable π) (hπ_int : Integrable π volume)
    (hq_meas : Measurable (Function.uncurry q))
    (hq_pos : ∀ x y, 0 < q x y) (hq_prob : ∀ x, ∫ y, q x y = 1)
    (hγ_meas : Measurable (Function.uncurry γ))
    (hle : ∀ x, k * π₀ x ≤ π x)
    (hcomp : IsCompatibleEuclideanVorticity π₀ q γ) :
    let πμ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
    IsMarkovKernel (euclideanNRMHKernel π q (fun x y ↦ k * γ x y)) ∧
      (euclideanNRMHKernel π q (fun x y ↦ k * γ x y)).Invariant πμ := by
  have hπ_nonneg : ∀ x, 0 ≤ π x := fun x ↦ (mul_pos hk (hπ₀_pos x)).le.trans (hle x)
  have hcomp' := isCompatibleEuclideanVorticity_const_mul_of_le hk hπ₀_pos hq_pos hle hcomp
  have hγ'_meas : Measurable (Function.uncurry fun x y ↦ k * γ x y) :=
    measurable_const.mul hγ_meas
  exact ⟨isMarkovKernel_euclideanNRMHKernel hπ_meas hq_meas (fun x y ↦ (hq_pos x y).le)
      hq_prob hγ'_meas,
    invariant_euclideanNRMHKernel hπ_meas hπ_nonneg hπ_int hq_meas
      (fun x y ↦ (hq_pos x y).le) hq_prob hγ'_meas hcomp'⟩

end EuclideanNRMH

section NonVacuityWitness

private noncomputable def witnessEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma witnessEquiv_mp : MeasurePreserving witnessEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private noncomputable def witnessPi (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Ico (0 : ℝ) 3).indicator (fun _ ↦ (1 / 3 : ℝ)) (witnessEquiv x)

private noncomputable def witnessQ (_ y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Ico (0 : ℝ) 3).indicator (fun _ ↦ (1 / 3 : ℝ)) (witnessEquiv y)

private def witnessEdgeSet : Set (ℝ × ℝ) :=
  (Ico 0 1 ×ˢ Ico 1 2) ∪ (Ico 1 2 ×ˢ Ico 2 3) ∪ (Ico 2 3 ×ˢ Ico 0 1)

private noncomputable def witnessFlux (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  witnessEdgeSet.indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv x, witnessEquiv y)

private noncomputable def witnessGamma (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  witnessFlux x y - witnessFlux y x

private lemma measurableSet_witnessEdgeSet : MeasurableSet witnessEdgeSet :=
  ((measurableSet_Ico.prod measurableSet_Ico).union
    (measurableSet_Ico.prod measurableSet_Ico)).union
    (measurableSet_Ico.prod measurableSet_Ico)

private lemma measurable_witnessPi : Measurable witnessPi :=
  (measurable_const.indicator measurableSet_Ico).comp witnessEquiv.measurable

private lemma measurable_witnessQ : Measurable (Function.uncurry witnessQ) :=
  (measurable_const.indicator measurableSet_Ico).comp (witnessEquiv.measurable.comp measurable_snd)

private lemma measurable_witnessFlux : Measurable (Function.uncurry witnessFlux) :=
  (measurable_const.indicator measurableSet_witnessEdgeSet).comp
    ((witnessEquiv.measurable.comp measurable_fst).prodMk
      (witnessEquiv.measurable.comp measurable_snd))

private lemma measurable_witnessGamma : Measurable (Function.uncurry witnessGamma) :=
  measurable_witnessFlux.sub (measurable_witnessFlux.comp measurable_swap)

private lemma integrable_witness_const_indicator {a b c : ℝ} :
    Integrable (fun t : ℝ ↦ (Ico a b).indicator (fun _ ↦ c) t) volume := by
  have hle : volume (Ico a b) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (C := c) (hs := hle) (hC := eNorm_ne_top))

private lemma integral_witness_const_indicator {a b c : ℝ} (hab : a ≤ b) :
    ∫ y : EuclideanSpace ℝ (Fin 1),
      (Ico a b).indicator (fun _ ↦ c) (witnessEquiv y) = c * (b - a) := by
  rw [witnessEquiv_mp.integral_comp' (fun t : ℝ ↦ (Ico a b).indicator (fun _ ↦ c) t),
    integral_indicator measurableSet_Ico, setIntegral_const, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

/-- Non-vacuity witness for continuous Euclidean NRMH on `EuclideanSpace ℝ (Fin 1)`: there
exist measurable densities $\pi, q, \gamma$ satisfying all hypotheses of the continuous-state-space
NRMH theorem such that `euclideanNRMHKernel` is a Markov kernel leaving
`volume.withDensity (ENNReal.ofReal ∘ π)` invariant and is strictly non-reversible. -/
theorem exists_nonreversible_euclideanNRMHKernel :
    ∃ (π : EuclideanSpace ℝ (Fin 1) → ℝ)
      (q γ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ),
      Measurable π ∧ (∀ x, 0 ≤ π x) ∧ Integrable π volume ∧
      Measurable (Function.uncurry q) ∧ (∀ x y, 0 ≤ q x y) ∧ (∀ x, ∫ y, q x y = 1) ∧
      Measurable (Function.uncurry γ) ∧ IsCompatibleEuclideanVorticity π q γ ∧
      IsMarkovKernel (euclideanNRMHKernel π q γ) ∧
      (euclideanNRMHKernel π q γ).Invariant (volume.withDensity fun x ↦ ENNReal.ofReal (π x)) ∧
      ¬ (euclideanNRMHKernel π q γ).IsReversible
          (volume.withDensity fun x ↦ ENNReal.ofReal (π x)) := by
  have hπ_nonneg : ∀ x, 0 ≤ witnessPi x := fun x ↦
    indicator_nonneg (fun _ _ ↦ by norm_num) (witnessEquiv x)
  have hπ_int : Integrable witnessPi volume :=
    (witnessEquiv_mp.integrable_comp_emb witnessEquiv.measurableEmbedding).mpr
      integrable_witness_const_indicator
  have hq_nonneg : ∀ x y, 0 ≤ witnessQ x y := fun _ y ↦
    indicator_nonneg (fun _ _ ↦ by norm_num) (witnessEquiv y)
  have hq_prob : ∀ x, ∫ y, witnessQ x y = 1 := fun x ↦ by
    change ∫ y, (Ico (0 : ℝ) 3).indicator (fun _ ↦ (1 / 3 : ℝ)) (witnessEquiv y) = 1
    rw [integral_witness_const_indicator (by norm_num)]; norm_num
  have hflux_le : ∀ x y, 0 ≤ witnessFlux x y ∧ witnessFlux x y ≤ witnessPi x * witnessQ x y := by
    intro x y
    refine ⟨indicator_nonneg (fun _ _ ↦ by norm_num) _, ?_⟩
    by_cases hmem : (witnessEquiv x, witnessEquiv y) ∈ witnessEdgeSet
    · have hx3 : witnessEquiv x ∈ Ico (0 : ℝ) 3 := by
        simp only [witnessEdgeSet, mem_union, mem_prod, mem_Ico] at hmem
        rcases hmem with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> constructor <;> linarith
      have hy3 : witnessEquiv y ∈ Ico (0 : ℝ) 3 := by
        simp only [witnessEdgeSet, mem_union, mem_prod, mem_Ico] at hmem
        rcases hmem with (⟨_, hy⟩ | ⟨_, hy⟩) | ⟨_, hy⟩ <;> constructor <;> linarith
      simp only [witnessFlux, witnessPi, witnessQ, indicator_of_mem hmem,
        indicator_of_mem hx3, indicator_of_mem hy3]; norm_num
    · simp only [witnessFlux, indicator_of_notMem hmem]
      exact mul_nonneg (hπ_nonneg x) (hq_nonneg x y)
  have hskew : ∀ x y, witnessGamma x y = -witnessGamma y x := fun x y ↦ by
    dsimp [witnessGamma]; ring
  have hsym0 : ∀ x y, witnessPi x * witnessQ x y = 0 ↔ witnessPi y * witnessQ y x = 0 := by
    intro x y; dsimp [witnessPi, witnessQ]
    by_cases hx : witnessEquiv x ∈ Ico (0 : ℝ) 3 <;>
      by_cases hy : witnessEquiv y ∈ Ico (0 : ℝ) 3 <;> simp [hx, hy]
  have hzero : ∀ x y, witnessPi x * witnessQ x y = 0 → witnessGamma x y = 0 := by
    intro x y h0
    have hf1 := le_antisymm ((hflux_le x y).2.trans_eq h0) (hflux_le x y).1
    have hf2 := le_antisymm ((hflux_le y x).2.trans_eq ((hsym0 x y).mp h0)) (hflux_le y x).1
    dsimp [witnessGamma]; rw [hf1, hf2, sub_zero]
  have hnonneg : ∀ x y, witnessPi x * witnessQ x y ≠ 0 →
      0 ≤ witnessGamma x y + witnessPi y * witnessQ y x := fun x y _ ↦ by
    dsimp [witnessGamma]; linarith [(hflux_le x y).1, (hflux_le y x).2]
  have hγ_int := integrable_uncurry_of_euclideanVorticity_bounds hπ_nonneg hπ_int
    measurable_witnessQ hq_nonneg hq_prob measurable_witnessGamma hskew hzero hsym0 hnonneg
  have hmarg : ∀ ⦃A : Set (EuclideanSpace ℝ (Fin 1))⦄, MeasurableSet A →
      ∫ p in A ×ˢ univ, witnessGamma p.1 p.2 ∂(volume.prod volume) = 0 := fun A _ ↦ by
    change ∫ p in A ×ˢ univ, Function.uncurry witnessGamma p ∂(volume.prod volume) = 0
    rw [setIntegral_prod _ hγ_int.integrableOn]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [setIntegral_univ]
    change ∫ y, witnessGamma x y = 0
    have hrow : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
        (∀ y, witnessFlux x y = (Ico a b).indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv y)) →
        (∀ y, witnessFlux y x = (Ico c d).indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv y)) →
        b - a = d - c → ∫ y, witnessGamma x y = 0 := by
      intro a b c d hab hcd h1 h2 hlen
      have heq : witnessGamma x = fun y ↦
          (Ico a b).indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv y) -
            (Ico c d).indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv y) := by
        ext y; exact congrArg₂ Sub.sub (h1 y) (h2 y)
      have hi1 : Integrable (fun y ↦
          (Ico a b).indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv y)) volume :=
        (witnessEquiv_mp.integrable_comp_emb witnessEquiv.measurableEmbedding).mpr
          (integrable_witness_const_indicator (a := a) (b := b) (c := 1 / 9))
      have hi2 : Integrable (fun y ↦
          (Ico c d).indicator (fun _ ↦ (1 / 9 : ℝ)) (witnessEquiv y)) volume :=
        (witnessEquiv_mp.integrable_comp_emb witnessEquiv.measurableEmbedding).mpr
          (integrable_witness_const_indicator (a := c) (b := d) (c := 1 / 9))
      rw [heq, integral_sub hi1 hi2, integral_witness_const_indicator hab,
        integral_witness_const_indicator hcd, hlen, sub_self]
    by_cases h01 : witnessEquiv x ∈ Ico (0 : ℝ) 1
    · have hx12 : witnessEquiv x ∉ Ico (1 : ℝ) 2 := fun h ↦ by linarith [h01.2, h.1]
      have hx23 : witnessEquiv x ∉ Ico (2 : ℝ) 3 := fun h ↦ by linarith [h01.2, h.1]
      refine hrow 1 2 2 3 (by norm_num) (by norm_num) (fun y ↦ ?_) (fun y ↦ ?_) (by norm_num)
      · dsimp [witnessFlux, witnessEdgeSet]
        by_cases hy : witnessEquiv y ∈ Ico (1 : ℝ) 2 <;> simp [Set.indicator, h01, hx12, hx23, hy]
      · dsimp [witnessFlux, witnessEdgeSet]
        by_cases hy : witnessEquiv y ∈ Ico (2 : ℝ) 3 <;> simp [Set.indicator, h01, hx12, hx23, hy]
    · by_cases h12 : witnessEquiv x ∈ Ico (1 : ℝ) 2
      · have hx23 : witnessEquiv x ∉ Ico (2 : ℝ) 3 := fun h ↦ by linarith [h12.2, h.1]
        refine hrow 2 3 0 1 (by norm_num) (by norm_num) (fun y ↦ ?_) (fun y ↦ ?_) (by norm_num)
        · dsimp [witnessFlux, witnessEdgeSet]
          by_cases hy : witnessEquiv y ∈ Ico (2 : ℝ) 3 <;>
            simp [Set.indicator, h01, h12, hx23, hy]
        · dsimp [witnessFlux, witnessEdgeSet]
          by_cases hy : witnessEquiv y ∈ Ico (0 : ℝ) 1 <;>
            simp [Set.indicator, h01, h12, hx23, hy]
      · by_cases h23 : witnessEquiv x ∈ Ico (2 : ℝ) 3
        · refine hrow 0 1 1 2 (by norm_num) (by norm_num) (fun y ↦ ?_) (fun y ↦ ?_) (by norm_num)
          · dsimp [witnessFlux, witnessEdgeSet]
            by_cases hy : witnessEquiv y ∈ Ico (0 : ℝ) 1 <;>
              simp [Set.indicator, h01, h12, h23, hy]
          · dsimp [witnessFlux, witnessEdgeSet]
            by_cases hy : witnessEquiv y ∈ Ico (1 : ℝ) 2 <;>
              simp [Set.indicator, h01, h12, h23, hy]
        · have hz : ∀ y, witnessGamma x y = 0 := fun y ↦ by
            dsimp [witnessGamma, witnessFlux, witnessEdgeSet]
            simp [Set.indicator, h01, h12, h23]
          simp [hz]
  have hcomp : IsCompatibleEuclideanVorticity witnessPi witnessQ witnessGamma :=
    ⟨hskew, hmarg, hzero, hsym0, hnonneg⟩
  have hmain := invariant_and_vorticityMeasureOf_euclideanNRMHKernel measurable_witnessPi
    hπ_nonneg hπ_int measurable_witnessQ hq_nonneg hq_prob measurable_witnessGamma hcomp
  have hne : ¬ (Function.uncurry witnessGamma =ᵐ[volume.prod volume] 0) := by
    intro h0
    let A : Set (EuclideanSpace ℝ (Fin 1)) := witnessEquiv ⁻¹' Ico 0 1
    let B : Set (EuclideanSpace ℝ (Fin 1)) := witnessEquiv ⁻¹' Ico 1 2
    have hA_pos : 0 < volume A := by
      rw [witnessEquiv_mp.measure_preimage measurableSet_Ico.nullMeasurableSet,
        Real.volume_Ico, ENNReal.ofReal_pos]; norm_num
    have hB_pos : 0 < volume B := by
      rw [witnessEquiv_mp.measure_preimage measurableSet_Ico.nullMeasurableSet,
        Real.volume_Ico, ENNReal.ofReal_pos]; norm_num
    have hS_pos : 0 < (volume.prod volume) (A ×ˢ B) := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
    have hSub : A ×ˢ B ⊆ {p | Function.uncurry witnessGamma p ≠ 0} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change witnessFlux x y - witnessFlux y x ≠ 0
      have h1 : (witnessEquiv x, witnessEquiv y) ∈ witnessEdgeSet := Or.inl (Or.inl ⟨hx, hy⟩)
      have h2 : (witnessEquiv y, witnessEquiv x) ∉ witnessEdgeSet := by
        simp only [witnessEdgeSet, mem_union, mem_prod, mem_Ico]
        rintro ((⟨hy', _⟩ | ⟨_, hx'⟩) | ⟨hy', _⟩) <;> linarith [hx.1, hx.2, hy.1, hy.2]
      simp only [witnessFlux, indicator_of_mem h1, indicator_of_notMem h2]; norm_num
    exact hS_pos.ne' (measure_mono_null hSub (ae_iff.mp h0))
  exact ⟨witnessPi, witnessQ, witnessGamma, measurable_witnessPi, hπ_nonneg, hπ_int,
    measurable_witnessQ, hq_nonneg, hq_prob, measurable_witnessGamma, hcomp, hmain.1, hmain.2.1,
    not_isReversible_euclideanNRMHKernel measurable_witnessPi hπ_nonneg hπ_int
      measurable_witnessQ hq_nonneg hq_prob measurable_witnessGamma hcomp hne⟩

end NonVacuityWitness

end Papers.arxiv_1401_8087
