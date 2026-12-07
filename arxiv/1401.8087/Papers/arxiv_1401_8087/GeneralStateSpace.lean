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

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs

import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Non-Reversible Metropolis–Hastings in General Measurable State Spaces

This module formalizes the general-state-space measure-theoretic framework of non-reversible
Metropolis–Hastings (NRMH) Markov chains from Appendix A of Joris Bierkens,
*Non-reversible Metropolis–Hastings* (`arXiv:1401.8087v4`):

* Forward and backward joint measures `Papers.«arxiv-1401.8087».forwardMeasure` ($F_P$) and
  `Papers.«arxiv-1401.8087».backwardMeasure` ($B_P$), their rectangle evaluations, marginals, and
  swap duality.
* The vorticity signed measure `Papers.«arxiv-1401.8087».vorticityMeasureOf` of $(P, \pi)$ and
  abstract vorticity signed measures `Papers.«arxiv-1401.8087».IsVorticityMeasure`, including global
  coordinate-swap antisymmetry and Jordan-decomposition swap duality.
* Signed-measure absolute continuity `Papers.«arxiv-1401.8087».IsSignedAbsContinuous` and
  Radon–Nikodym reconstruction.
* The general non-reversible Hastings ratio `Papers.«arxiv-1401.8087».generalNRMHRatio`, acceptance
  probability `Papers.«arxiv-1401.8087».generalNRMHAcceptProb`, and transition kernel
  `Papers.«arxiv-1401.8087».generalNRMHKernel`, together with the Radon–Nikodym swap symmetry of
  the Hastings ratio, vorticity realization, and stationarity.

## Main declarations

* `Papers.«arxiv-1401.8087».forwardMeasure`, `Papers.«arxiv-1401.8087».backwardMeasure`,
  `Papers.«arxiv-1401.8087».vorticityMeasureOf`, `Papers.«arxiv-1401.8087».IsVorticityMeasure`,
  `Papers.«arxiv-1401.8087».IsSignedAbsContinuous`.
* `Papers.«arxiv-1401.8087».generalNRMHRatio`, `Papers.«arxiv-1401.8087».generalNRMHAcceptProb`,
  `Papers.«arxiv-1401.8087».generalNRMHKernel`,
  `Papers.«arxiv-1401.8087».ae_generalNRMHRatio_swap_sub_one`,
  `Papers.«arxiv-1401.8087».ae_generalNRMHRatio_swap_ge_one_iff`,
  `Papers.«arxiv-1401.8087».ae_nonneg_and_swap_ge_one_iff_generalNRMHRatio`,
  `Papers.«arxiv-1401.8087».vorticityMeasureOf_generalNRMHKernel`,
  `Papers.«arxiv-1401.8087».invariant_and_vorticityMeasureOf_generalNRMHKernel`,
  `Papers.«arxiv-1401.8087».invariant_generalNRMHKernel`.

## Source correspondence

* Appendix A:
  * Joint measures: `Papers.«arxiv-1401.8087».forwardMeasure`,
    `Papers.«arxiv-1401.8087».backwardMeasure`,
    `Papers.«arxiv-1401.8087».forwardMeasure_prod`,
    `Papers.«arxiv-1401.8087».backwardMeasure_prod`,
    `Papers.«arxiv-1401.8087».forwardMeasure_map_fst`,
    `Papers.«arxiv-1401.8087».backwardMeasure_map_snd`,
    `Papers.«arxiv-1401.8087».forwardMeasure_map_snd_of_invariant`,
    `Papers.«arxiv-1401.8087».backwardMeasure_map_fst_of_invariant`.
  * Eqs. (29)–(31): `Papers.«arxiv-1401.8087».vorticityMeasureOf`,
    `Papers.«arxiv-1401.8087».vorticityMeasureOf_prod_swap`,
    `Papers.«arxiv-1401.8087».invariant_iff_vorticityMeasureOf_prod_univ`,
    `Papers.«arxiv-1401.8087».isReversible_iff_vorticityMeasureOf_eq_zero`,
    `Papers.«arxiv-1401.8087».IsVorticityMeasure`,
    `Papers.«arxiv-1401.8087».isVorticityMeasure_vorticityMeasureOf`,
    `Papers.«arxiv-1401.8087».IsVorticityMeasure.preimage_swap`,
    `Papers.«arxiv-1401.8087».IsVorticityMeasure.map_swap_posPart`,
    `Papers.«arxiv-1401.8087».IsVorticityMeasure.map_swap_negPart`.
  * Definition A.1: `Papers.«arxiv-1401.8087».IsSignedAbsContinuous`,
    `Papers.«arxiv-1401.8087».isSignedAbsContinuous_iff_totalVariation`,
    `Papers.«arxiv-1401.8087».isSignedAbsContinuous_iff_variation`,
    `Papers.«arxiv-1401.8087».IsSignedAbsContinuous.withDensityᵥ_rnDeriv_eq`.
  * Eqs. (32), (33), (35), and (36):
    `Papers.«arxiv-1401.8087».generalNRMHRatio`,
    `Papers.«arxiv-1401.8087».generalNRMHAcceptProb`,
    `Papers.«arxiv-1401.8087».generalNRMHKernel`,
    `Papers.«arxiv-1401.8087».isMarkovKernel_generalNRMHKernel`,
    `Papers.«arxiv-1401.8087».generalNRMHKernel_apply'`.
  * Lemma A.2:
    `Papers.«arxiv-1401.8087».ae_generalNRMHRatio_swap_sub_one`,
    `Papers.«arxiv-1401.8087».ae_generalNRMHRatio_swap_ge_one_iff`,
    `Papers.«arxiv-1401.8087».ae_nonneg_and_swap_ge_one_iff_generalNRMHRatio`.
  * Lemma A.3:
    `Papers.«arxiv-1401.8087».vorticityMeasureOf_generalNRMHKernel`.
  * Theorem A.4:
    `Papers.«arxiv-1401.8087».invariant_and_vorticityMeasureOf_generalNRMHKernel`,
    `Papers.«arxiv-1401.8087».invariant_generalNRMHKernel`.
-/

@[expose] public section

namespace Papers.arxiv_1401_8087

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

section ForwardBackwardMeasures

variable {S : Type*} [MeasurableSpace S]

/-- Forward joint measure $F_P(\mathrm{d}x, \mathrm{d}y) = \pi(\mathrm{d}x)\,P(x, \mathrm{d}y)$
on $S \times S$, defined as the composition-product $\pi \otimes_m P$. -/
noncomputable def forwardMeasure (π : Measure S) (P : Kernel S S) : Measure (S × S) :=
  π ⊗ₘ P

theorem forwardMeasure_def (π : Measure S) (P : Kernel S S) :
    forwardMeasure π P = π ⊗ₘ P := rfl

/-- Backward joint measure $B_P(\mathrm{d}x, \mathrm{d}y) = \pi(\mathrm{d}y)\,P(y, \mathrm{d}x)$
on $S \times S$, defined as the pushforward of $\pi \otimes_m P$ under coordinate swap. -/
noncomputable def backwardMeasure (π : Measure S) (P : Kernel S S) : Measure (S × S) :=
  (π ⊗ₘ P).map Prod.swap

theorem backwardMeasure_def (π : Measure S) (P : Kernel S S) :
    backwardMeasure π P = (π ⊗ₘ P).map Prod.swap := rfl

@[simp, grind =]
theorem forwardMeasure_map_swap (π : Measure S) (P : Kernel S S) :
    (forwardMeasure π P).map Prod.swap = backwardMeasure π P := rfl

@[simp, grind =]
theorem backwardMeasure_map_swap (π : Measure S) (P : Kernel S S) :
    (backwardMeasure π P).map Prod.swap = forwardMeasure π P := by
  rw [backwardMeasure_def, forwardMeasure_def, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id]

/-- Evaluation of `forwardMeasure` on a measurable rectangle $A \times B$. -/
@[simp, grind =]
theorem forwardMeasure_prod (π : Measure S) [SFinite π] (P : Kernel S S) [IsSFiniteKernel P]
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    forwardMeasure π P (A ×ˢ B) = ∫⁻ x in A, P x B ∂π := by
  rw [forwardMeasure_def, Measure.compProd_apply_prod hA hB]

/-- Evaluation of `backwardMeasure` on a measurable rectangle $A \times B$. -/
@[simp, grind =]
theorem backwardMeasure_prod (π : Measure S) [SFinite π] (P : Kernel S S) [IsSFiniteKernel P]
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    backwardMeasure π P (A ×ˢ B) = ∫⁻ y in B, P y A ∂π := by
  rw [backwardMeasure_def, Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
    Measure.compProd_apply_prod hB hA]

/-- `forwardMeasure` is s-finite for every measure $\pi$ and kernel $P$. -/
instance instSFiniteForwardMeasure (π : Measure S) (P : Kernel S S) :
    SFinite (forwardMeasure π P) := by rw [forwardMeasure_def]; infer_instance

/-- `backwardMeasure` is s-finite for every measure $\pi$ and kernel $P$. -/
instance instSFiniteBackwardMeasure (π : Measure S) (P : Kernel S S) :
    SFinite (backwardMeasure π P) := by rw [backwardMeasure_def]; infer_instance

/-- `forwardMeasure` is finite when $\pi$ and $P$ are finite. -/
instance instIsFiniteMeasureForwardMeasure (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] : IsFiniteMeasure (forwardMeasure π P) := by
  rw [forwardMeasure_def]; infer_instance

/-- `backwardMeasure` is finite when $\pi$ and $P$ are finite. -/
instance instIsFiniteMeasureBackwardMeasure (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] : IsFiniteMeasure (backwardMeasure π P) := by
  rw [backwardMeasure_def]; infer_instance

/-- `forwardMeasure` is a probability measure when $\pi$ is a probability
measure and $P$ is a Markov kernel. -/
instance instIsProbabilityMeasureForwardMeasure (π : Measure S) [IsProbabilityMeasure π]
    (P : Kernel S S) [IsMarkovKernel P] : IsProbabilityMeasure (forwardMeasure π P) := by
  rw [forwardMeasure_def]; infer_instance

/-- `backwardMeasure` is a probability measure when $\pi$ is a probability
measure and $P$ is a Markov kernel. -/
instance instIsProbabilityMeasureBackwardMeasure (π : Measure S) [IsProbabilityMeasure π]
    (P : Kernel S S) [IsMarkovKernel P] : IsProbabilityMeasure (backwardMeasure π P) := by
  rw [backwardMeasure_def]; infer_instance

/-- First-coordinate marginal of `forwardMeasure` for an s-finite measure $\pi$
and Markov kernel $P$. -/
@[simp]
theorem forwardMeasure_map_fst (π : Measure S) [SFinite π] (P : Kernel S S) [IsMarkovKernel P] :
    (forwardMeasure π P).map Prod.fst = π := by
  rw [forwardMeasure_def, ← Measure.fst, Measure.fst_compProd]

/-- Second-coordinate marginal of `backwardMeasure` for an s-finite measure
$\pi$ and Markov kernel $P$. -/
@[simp]
theorem backwardMeasure_map_snd (π : Measure S) [SFinite π] (P : Kernel S S) [IsMarkovKernel P] :
    (backwardMeasure π P).map Prod.snd = π := by
  rw [← forwardMeasure_map_swap, Measure.map_map measurable_snd measurable_swap]
  exact forwardMeasure_map_fst π P

/-- Second-coordinate marginal of `forwardMeasure` equals $\pi.\mathrm{bind}\,P$. -/
theorem forwardMeasure_map_snd (π : Measure S) [SFinite π] (P : Kernel S S) [IsSFiniteKernel P] :
    (forwardMeasure π P).map Prod.snd = π.bind P := by
  ext B hB
  have hpre : Prod.snd ⁻¹' B = (univ : Set S) ×ˢ B := by ext p; simp
  rw [Measure.map_apply measurable_snd hB, hpre, forwardMeasure_prod π P .univ hB,
    Measure.restrict_univ, Measure.bind_apply hB (Kernel.aemeasurable P)]

/-- First-coordinate marginal of `backwardMeasure` equals $\pi.\mathrm{bind}\,P$. -/
theorem backwardMeasure_map_fst (π : Measure S) [SFinite π] (P : Kernel S S) [IsSFiniteKernel P] :
    (backwardMeasure π P).map Prod.fst = π.bind P := by
  rw [← forwardMeasure_map_swap, Measure.map_map measurable_fst measurable_swap]
  exact forwardMeasure_map_snd π P

/-- When $\pi$ is invariant for $P$, the second marginal of `forwardMeasure` is $\pi$. -/
theorem forwardMeasure_map_snd_of_invariant {π : Measure S} [SFinite π]
    {P : Kernel S S} [IsSFiniteKernel P] (hinv : P.Invariant π) :
    (forwardMeasure π P).map Prod.snd = π := by rw [forwardMeasure_map_snd, hinv.def]

/-- When $\pi$ is invariant for $P$, the first marginal of `backwardMeasure` is $\pi$. -/
theorem backwardMeasure_map_fst_of_invariant {π : Measure S} [SFinite π]
    {P : Kernel S S} [IsSFiniteKernel P] (hinv : P.Invariant π) :
    (backwardMeasure π P).map Prod.fst = π := by rw [backwardMeasure_map_fst, hinv.def]

end ForwardBackwardMeasures

section VorticityMeasures

variable {S : Type*} [MeasurableSpace S]

/-- Rectangle extensionality for signed measures on a product space $S \times S$. -/
lemma signedMeasure_ext_prod {s₁ s₂ : SignedMeasure (S × S)}
    (h : ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → s₁ (A ×ˢ B) = s₂ (A ×ˢ B)) :
    s₁ = s₂ := by
  let p₁ := s₁.toJordanDecomposition.posPart
  let n₁ := s₁.toJordanDecomposition.negPart
  let p₂ := s₂.toJordanDecomposition.posPart
  let n₂ := s₂.toJordanDecomposition.negPart
  have heq : p₁ + n₂ = p₂ + n₁ := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have hAB := h hA hB
    rw [s₁.apply_eq_posPart_real_sub_negPart_real (hA.prod hB),
      s₂.apply_eq_posPart_real_sub_negPart_real (hA.prod hB)] at hAB
    have hreal : (p₁ + n₂).real (A ×ˢ B) = (p₂ + n₁).real (A ×ˢ B) := by
      rw [measureReal_add_apply, measureReal_add_apply]; linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  ext E hE
  have hE_eq : (p₁ + n₂).real E = (p₂ + n₁).real E :=
    congrArg (fun μ : Measure (S × S) ↦ μ.real E) heq
  rw [measureReal_add_apply, measureReal_add_apply] at hE_eq
  rw [s₁.apply_eq_posPart_real_sub_negPart_real hE, s₂.apply_eq_posPart_real_sub_negPart_real hE]
  change p₁.real E - n₁.real E = p₂.real E - n₂.real E
  linarith

/-- Vorticity signed measure $\Gamma_{P, \pi} = F_P - B_P$ of $(P, \pi)$ on $S \times S$. -/
noncomputable def vorticityMeasureOf (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] : SignedMeasure (S × S) :=
  (forwardMeasure π P).toSignedMeasure - (backwardMeasure π P).toSignedMeasure

theorem vorticityMeasureOf_def (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] :
    vorticityMeasureOf π P =
      (forwardMeasure π P).toSignedMeasure - (backwardMeasure π P).toSignedMeasure := rfl

@[simp, grind =]
theorem vorticityMeasureOf_apply (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] {E : Set (S × S)} (hE : MeasurableSet E) :
    vorticityMeasureOf π P E = (forwardMeasure π P).real E - (backwardMeasure π P).real E := by
  rw [vorticityMeasureOf_def, Measure.toSignedMeasure_sub_apply hE]

@[simp, grind =]
theorem vorticityMeasureOf_prod (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    vorticityMeasureOf π P (A ×ˢ B) =
      (∫⁻ x in A, P x B ∂π).toReal - (∫⁻ y in B, P y A ∂π).toReal := by
  rw [vorticityMeasureOf_apply π P (hA.prod hB), Measure.real, Measure.real,
    forwardMeasure_prod π P hA hB, backwardMeasure_prod π P hA hB]

/-- Rectangle antisymmetry $\Gamma_{P, \pi}(A \times B) = -\Gamma_{P, \pi}(B \times A)$. -/
theorem vorticityMeasureOf_prod_swap (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    vorticityMeasureOf π P (A ×ˢ B) = -vorticityMeasureOf π P (B ×ˢ A) := by
  rw [vorticityMeasureOf_prod π P hA hB, vorticityMeasureOf_prod π P hB hA, neg_sub]

/-- Stationarity of $\pi$ for a Markov kernel $P$ is equivalent to vanishing first marginal
$\Gamma_{P, \pi}(A \times S) = 0$ on all measurable sets $A \subseteq S$. -/
theorem invariant_iff_vorticityMeasureOf_prod_univ (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsMarkovKernel P] :
    P.Invariant π ↔ ∀ ⦃A : Set S⦄, MeasurableSet A → vorticityMeasureOf π P (A ×ˢ univ) = 0 := by
  have hbind_fin : IsFiniteMeasure (π.bind P) := ⟨by
    rw [Measure.bind_apply .univ (Kernel.aemeasurable P)]; simp [measure_lt_top π univ]⟩
  refine ⟨fun hinv A hA ↦ ?_, fun hzero ↦ ?_⟩
  · rw [vorticityMeasureOf_prod π P hA .univ, show ∫⁻ x in A, P x univ ∂π = π A by simp,
      Measure.restrict_univ, ← Measure.bind_apply hA (Kernel.aemeasurable P), hinv.def, sub_self]
  · ext A hA
    have hA0 := hzero hA
    have h2 : ∫⁻ y in univ, P y A ∂π = (π.bind P) A := by
      rw [Measure.restrict_univ, Measure.bind_apply hA (Kernel.aemeasurable P)]
    rw [vorticityMeasureOf_prod π P hA .univ, show ∫⁻ x in A, P x univ ∂π = π A by simp,
      h2, sub_eq_zero] at hA0
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top π A)
      (measure_ne_top (π.bind P) A)).mp hA0).symm

/-- Detailed balance (`IsReversible`) holds if and only if `vorticityMeasureOf` vanishes. -/
theorem isReversible_iff_vorticityMeasureOf_eq_zero (π : Measure S) [IsFiniteMeasure π]
    (P : Kernel S S) [IsFiniteKernel P] :
    P.IsReversible π ↔ vorticityMeasureOf π P = 0 := by
  rw [isReversible_iff_map_swap_compProd, vorticityMeasureOf_def, sub_eq_zero,
    Measure.toSignedMeasure_eq_toSignedMeasure_iff, forwardMeasure_def, backwardMeasure_def,
    eq_comm]

/-- A signed measure $\Gamma$ on $S \times S$ is a *vorticity measure* if it is antisymmetric on
measurable rectangles and has zero first-coordinate marginal. -/
def IsVorticityMeasure (Γ : SignedMeasure (S × S)) : Prop :=
  (∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Γ (A ×ˢ B) = -Γ (B ×ˢ A)) ∧
    (∀ ⦃A : Set S⦄, MeasurableSet A → Γ (A ×ˢ univ) = 0)

theorem isVorticityMeasure_def (Γ : SignedMeasure (S × S)) :
    IsVorticityMeasure Γ =
      ((∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Γ (A ×ˢ B) = -Γ (B ×ˢ A)) ∧
        (∀ ⦃A : Set S⦄, MeasurableSet A → Γ (A ×ˢ univ) = 0)) := rfl

@[simp, grind =]
theorem isVorticityMeasure_iff (Γ : SignedMeasure (S × S)) :
    IsVorticityMeasure Γ ↔
      (∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Γ (A ×ˢ B) = -Γ (B ×ˢ A)) ∧
        (∀ ⦃A : Set S⦄, MeasurableSet A → Γ (A ×ˢ univ) = 0) := Iff.rfl

/-- Rectangle antisymmetry of a vorticity signed measure. -/
theorem IsVorticityMeasure.prod_swap {Γ : SignedMeasure (S × S)} (hΓ : IsVorticityMeasure Γ)
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Γ (A ×ˢ B) = -Γ (B ×ˢ A) := hΓ.1 hA hB

/-- Vanishing first-coordinate marginal $\Gamma(A \times S) = 0$ of a vorticity signed measure. -/
theorem IsVorticityMeasure.prod_univ {Γ : SignedMeasure (S × S)} (hΓ : IsVorticityMeasure Γ)
    {A : Set S} (hA : MeasurableSet A) : Γ (A ×ˢ univ) = 0 := hΓ.2 hA

/-- Vanishing second-coordinate marginal $\Gamma(S \times B) = 0$ of a vorticity signed measure. -/
theorem IsVorticityMeasure.univ_prod {Γ : SignedMeasure (S × S)} (hΓ : IsVorticityMeasure Γ)
    {B : Set S} (hB : MeasurableSet B) : Γ (univ ×ˢ B) = 0 := by
  rw [hΓ.prod_swap .univ hB, hΓ.prod_univ hB, neg_zero]

/-- Diagonal rectangles $A \times A$ have zero measure under a vorticity signed measure. -/
theorem IsVorticityMeasure.prod_self {Γ : SignedMeasure (S × S)} (hΓ : IsVorticityMeasure Γ)
    {A : Set S} (hA : MeasurableSet A) : Γ (A ×ˢ A) = 0 := by
  have h := hΓ.prod_swap hA hA; linarith

/-- When $\pi$ is invariant for a Markov kernel $P$, `vorticityMeasureOf π P` is a vorticity
signed measure. -/
theorem isVorticityMeasure_vorticityMeasureOf {π : Measure S} [IsFiniteMeasure π]
    {P : Kernel S S} [IsMarkovKernel P] (hinv : P.Invariant π) :
    IsVorticityMeasure (vorticityMeasureOf π P) :=
  ⟨fun _ _ hA hB ↦ vorticityMeasureOf_prod_swap π P hA hB,
    (invariant_iff_vorticityMeasureOf_prod_univ π P).mp hinv⟩

/-- The zero signed measure is a vorticity signed measure. -/
theorem isVorticityMeasure_zero : IsVorticityMeasure (0 : SignedMeasure (S × S)) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private noncomputable def swapJordanDecomposition (j : JordanDecomposition (S × S)) :
    JordanDecomposition (S × S) where
  posPart := j.posPart.map Prod.swap
  negPart := j.negPart.map Prod.swap
  posPart_finite := inferInstance
  negPart_finite := inferInstance
  mutuallySingular :=
    MeasurableEquiv.prodComm.measurableEmbedding.mutuallySingular_map j.mutuallySingular

private lemma swapJordanDecomposition_toSignedMeasure_apply (Γ : SignedMeasure (S × S))
    {E : Set (S × S)} (hE : MeasurableSet E) :
    (swapJordanDecomposition Γ.toJordanDecomposition).toSignedMeasure E = Γ (Prod.swap ⁻¹' E) := by
  rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hE,
    swapJordanDecomposition, measureReal_def, measureReal_def,
    Measure.map_apply measurable_swap hE, Measure.map_apply measurable_swap hE,
    ← measureReal_def, ← measureReal_def,
    Γ.apply_eq_posPart_real_sub_negPart_real (measurable_swap hE)]

private lemma swapJordanDecomposition_eq_neg {Γ : SignedMeasure (S × S)}
    (hΓ : IsVorticityMeasure Γ) :
    swapJordanDecomposition Γ.toJordanDecomposition = -Γ.toJordanDecomposition := by
  have hsm : (swapJordanDecomposition Γ.toJordanDecomposition).toSignedMeasure = -Γ := by
    refine signedMeasure_ext_prod fun A B hA hB ↦ ?_
    rw [swapJordanDecomposition_toSignedMeasure_apply Γ (hA.prod hB), preimage_swap_prod,
      neg_apply, hΓ.prod_swap hB hA]
  rw [← SignedMeasure.toJordanDecomposition_neg]
  exact (SignedMeasure.toJordanDecomposition_eq hsm.symm).symm

/-- Global coordinate-swap antisymmetry $\Gamma(\mathrm{swap}^{-1}(E)) = -\Gamma(E)$ for any
measurable set $E \subseteq S \times S$. -/
theorem IsVorticityMeasure.preimage_swap {Γ : SignedMeasure (S × S)} (hΓ : IsVorticityMeasure Γ)
    {E : Set (S × S)} (hE : MeasurableSet E) : Γ (Prod.swap ⁻¹' E) = -Γ E := by
  rw [← swapJordanDecomposition_toSignedMeasure_apply Γ hE, swapJordanDecomposition_eq_neg hΓ,
    JordanDecomposition.toSignedMeasure_neg, SignedMeasure.toSignedMeasure_toJordanDecomposition,
    neg_apply]

/-- Coordinate-swap pushforward sends $\Gamma^+$ to $\Gamma^-$ for a vorticity signed measure. -/
theorem IsVorticityMeasure.map_swap_posPart {Γ : SignedMeasure (S × S)}
    (hΓ : IsVorticityMeasure Γ) :
    Γ.toJordanDecomposition.posPart.map Prod.swap = Γ.toJordanDecomposition.negPart :=
  congrArg JordanDecomposition.posPart (swapJordanDecomposition_eq_neg hΓ)

/-- Coordinate-swap pushforward sends $\Gamma^-$ to $\Gamma^+$ for a vorticity signed measure. -/
theorem IsVorticityMeasure.map_swap_negPart {Γ : SignedMeasure (S × S)}
    (hΓ : IsVorticityMeasure Γ) :
    Γ.toJordanDecomposition.negPart.map Prod.swap = Γ.toJordanDecomposition.posPart :=
  congrArg JordanDecomposition.negPart (swapJordanDecomposition_eq_neg hΓ)

/-- Coordinate-swap invariance of total variation $|\Gamma|$ for a vorticity signed measure. -/
theorem IsVorticityMeasure.map_swap_totalVariation {Γ : SignedMeasure (S × S)}
    (hΓ : IsVorticityMeasure Γ) :
    Γ.totalVariation.map Prod.swap = Γ.totalVariation := by
  rw [SignedMeasure.totalVariation, Measure.map_add _ _ measurable_swap,
    hΓ.map_swap_posPart, hΓ.map_swap_negPart, add_comm]

end VorticityMeasures

section SignedAbsoluteContinuity

variable {X : Type*} [MeasurableSpace X]

/-- Signed-measure absolute continuity $\Gamma \ll M$, requiring both Jordan parts $\Gamma^+$ and
$\Gamma^-$ to be absolutely continuous with respect to $M$. -/
def IsSignedAbsContinuous (Γ : SignedMeasure X) (M : Measure X) : Prop :=
  Γ.toJordanDecomposition.posPart ≪ M ∧ Γ.toJordanDecomposition.negPart ≪ M

theorem isSignedAbsContinuous_def (Γ : SignedMeasure X) (M : Measure X) :
    IsSignedAbsContinuous Γ M =
      (Γ.toJordanDecomposition.posPart ≪ M ∧ Γ.toJordanDecomposition.negPart ≪ M) := rfl

@[simp, grind =]
theorem isSignedAbsContinuous_iff (Γ : SignedMeasure X) (M : Measure X) :
    IsSignedAbsContinuous Γ M ↔
      Γ.toJordanDecomposition.posPart ≪ M ∧ Γ.toJordanDecomposition.negPart ≪ M := Iff.rfl

/-- `IsSignedAbsContinuous` is equivalent to `Γ.totalVariation ≪ M`. -/
theorem isSignedAbsContinuous_iff_totalVariation (Γ : SignedMeasure X) (M : Measure X) :
    IsSignedAbsContinuous Γ M ↔ Γ.totalVariation ≪ M :=
  (SignedMeasure.totalVariation_absolutelyContinuous_iff Γ M).symm

/-- `IsSignedAbsContinuous` is equivalent to `Γ.variation ≪ M`. -/
theorem isSignedAbsContinuous_iff_variation (Γ : SignedMeasure X) (M : Measure X) :
    IsSignedAbsContinuous Γ M ↔ Γ.variation ≪ M := by
  rw [isSignedAbsContinuous_iff_totalVariation, SignedMeasure.totalVariation_eq_variation]

/-- `IsSignedAbsContinuous` is equivalent to vector-measure absolute continuity $\Gamma \ll_v M$.
-/
theorem isSignedAbsContinuous_iff_absolutelyContinuous (Γ : SignedMeasure X) (M : Measure X) :
    IsSignedAbsContinuous Γ M ↔ Γ ≪ᵥ M.toENNRealVectorMeasure := by
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
    isSignedAbsContinuous_iff_totalVariation]

/-- Radon–Nikodym reconstruction $M.\mathrm{withDensity}_v(\mathrm{rnDeriv}\,\Gamma\,M) = \Gamma$
for $\sigma$-finite $M$. -/
theorem IsSignedAbsContinuous.withDensityᵥ_rnDeriv_eq {Γ : SignedMeasure X} {M : Measure X}
    [SigmaFinite M] (hΓ : IsSignedAbsContinuous Γ M) :
    M.withDensityᵥ (Γ.rnDeriv M) = Γ :=
  SignedMeasure.withDensityᵥ_rnDeriv_eq Γ M
    ((isSignedAbsContinuous_iff_absolutelyContinuous Γ M).mp hΓ)

/-- Set-integral representation $\int_E \frac{\mathrm{d}\Gamma}{\mathrm{d}M}\,\mathrm{d}M =
\Gamma(E)$ for measurable $E$. -/
theorem IsSignedAbsContinuous.setIntegral_rnDeriv {Γ : SignedMeasure X} {M : Measure X}
    [SigmaFinite M] (hΓ : IsSignedAbsContinuous Γ M) {E : Set X} (hE : MeasurableSet E) :
    ∫ p in E, Γ.rnDeriv M p ∂M = Γ E := by
  rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv Γ M) hE, hΓ.withDensityᵥ_rnDeriv_eq]

/-- Every signed density measure $M.\mathrm{withDensity}_v(f)$ satisfies `IsSignedAbsContinuous`.
-/
theorem isSignedAbsContinuous_withDensityᵥ (M : Measure X) (f : X → ℝ) :
    IsSignedAbsContinuous (M.withDensityᵥ f) M :=
  (isSignedAbsContinuous_iff_absolutelyContinuous _ _).mpr
    (Measure.withDensityᵥ_absolutelyContinuous M f)

end SignedAbsoluteContinuity

section GeneralStateSpaceNRMH

variable {S : Type*} [MeasurableSpace S]

/-- General non-reversible Hastings ratio
$R(x, y) = \frac{\mathrm{d}\Gamma}{\mathrm{d}F_Q}(x, y) +
\frac{\mathrm{d}B_Q}{\mathrm{d}F_Q}(x, y)$ on $S \times S$. -/
noncomputable def generalNRMHRatio (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) (p : S × S) : ℝ :=
  Γ.rnDeriv (forwardMeasure π Q) p +
    ((backwardMeasure π Q).rnDeriv (forwardMeasure π Q) p).toReal

theorem generalNRMHRatio_def (π : Measure S) (Q : Kernel S S) (Γ : SignedMeasure (S × S)) :
    generalNRMHRatio π Q Γ =
      fun p ↦ Γ.rnDeriv (forwardMeasure π Q) p +
        ((backwardMeasure π Q).rnDeriv (forwardMeasure π Q) p).toReal := rfl

@[simp, grind =]
theorem generalNRMHRatio_apply (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) (p : S × S) :
    generalNRMHRatio π Q Γ p =
      Γ.rnDeriv (forwardMeasure π Q) p +
        ((backwardMeasure π Q).rnDeriv (forwardMeasure π Q) p).toReal := rfl

/-- Joint measurability of `generalNRMHRatio`. -/
@[fun_prop]
theorem measurable_generalNRMHRatio (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) : Measurable (generalNRMHRatio π Q Γ) := by
  rw [generalNRMHRatio_def]
  exact (SignedMeasure.measurable_rnDeriv _ _).add
    (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- General NRMH acceptance probability $A(x, y) = \min(1, R(x, y))$. -/
noncomputable def generalNRMHAcceptProb (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) (x y : S) : ℝ :=
  min 1 (generalNRMHRatio π Q Γ (x, y))

theorem generalNRMHAcceptProb_def (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) (x y : S) :
    generalNRMHAcceptProb π Q Γ x y = min 1 (generalNRMHRatio π Q Γ (x, y)) := rfl

@[simp, grind =]
theorem generalNRMHAcceptProb_apply (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) (x y : S) :
    generalNRMHAcceptProb π Q Γ x y = min 1 (generalNRMHRatio π Q Γ (x, y)) := rfl

/-- The general NRMH acceptance probability is bounded above by $1$ everywhere. -/
theorem generalNRMHAcceptProb_le_one (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) (x y : S) : generalNRMHAcceptProb π Q Γ x y ≤ 1 :=
  min_le_left 1 _

/-- Joint measurability of `generalNRMHAcceptProb`. -/
theorem measurable_uncurry_generalNRMHAcceptProb (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) :
    Measurable (Function.uncurry (generalNRMHAcceptProb π Q Γ)) :=
  measurable_const.min (measurable_generalNRMHRatio π Q Γ)

/-- General NRMH transition kernel built via `ProbabilityTheory.acceptRejectKernel`. -/
noncomputable def generalNRMHKernel (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) : Kernel S S :=
  acceptRejectKernel Q (fun x y ↦ ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x y))

theorem generalNRMHKernel_def (π : Measure S) (Q : Kernel S S) (Γ : SignedMeasure (S × S)) :
    generalNRMHKernel π Q Γ =
      acceptRejectKernel Q (fun x y ↦ ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x y)) := rfl

private lemma measurable_uncurry_ofReal_generalNRMHAcceptProb (π : Measure S) (Q : Kernel S S)
    (Γ : SignedMeasure (S × S)) :
    Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x y)) :=
  (measurable_uncurry_generalNRMHAcceptProb π Q Γ).ennreal_ofReal

/-- For any Markov proposal kernel $Q$, `generalNRMHKernel` is a Markov kernel. -/
theorem isMarkovKernel_generalNRMHKernel (π : Measure S) (Q : Kernel S S) [IsMarkovKernel Q]
    (Γ : SignedMeasure (S × S)) : IsMarkovKernel (generalNRMHKernel π Q Γ) := by
  rw [generalNRMHKernel_def]
  exact isMarkovKernel_acceptRejectKernel Q
    (measurable_uncurry_ofReal_generalNRMHAcceptProb π Q Γ)
    fun x y ↦ ENNReal.ofReal_le_one.mpr (generalNRMHAcceptProb_le_one π Q Γ x y)

/-- Markov kernel instance for `generalNRMHKernel`. -/
instance instIsMarkovKernelGeneralNRMHKernel (π : Measure S) (Q : Kernel S S) [IsMarkovKernel Q]
    (Γ : SignedMeasure (S × S)) : IsMarkovKernel (generalNRMHKernel π Q Γ) :=
  isMarkovKernel_generalNRMHKernel π Q Γ

/-- Setwise evaluation of `generalNRMHKernel` for a Markov proposal kernel $Q$. -/
theorem generalNRMHKernel_apply' (π : Measure S) (Q : Kernel S S) [IsMarkovKernel Q]
    (Γ : SignedMeasure (S × S)) (x : S) {B : Set S} (hB : MeasurableSet B) :
    generalNRMHKernel π Q Γ x B =
      (∫⁻ y in B, ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x y) ∂(Q x)) +
        B.indicator 1 x *
          (1 - ∫⁻ z, ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x z) ∂(Q x)) := by
  have hα := measurable_uncurry_ofReal_generalNRMHAcceptProb π Q Γ
  have hle : ∀ z, ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x z) ≤ 1 :=
    fun z ↦ ENNReal.ofReal_le_one.mpr (generalNRMHAcceptProb_le_one π Q Γ x z)
  rw [generalNRMHKernel_def, acceptRejectKernel_apply' Q hα x hB]
  congr 2; exact acceptRejectRejectionProb_eq_one_sub Q hα x hle

/-- Radon–Nikodym swap identity $\frac{\mathrm{d}B_Q}{\mathrm{d}F_Q}(p)\,(R(p.\mathrm{swap}) - 1)
= 1 - R(p)$ $F_Q$-almost everywhere. -/
theorem ae_generalNRMHRatio_swap_sub_one {π : Measure S} [IsFiniteMeasure π]
    {Q : Kernel S S} [IsFiniteKernel Q] {Γ : SignedMeasure (S × S)}
    (hFB : forwardMeasure π Q ≪ backwardMeasure π Q)
    (hBF : backwardMeasure π Q ≪ forwardMeasure π Q)
    (hΓ : IsVorticityMeasure Γ)
    (hΓac : IsSignedAbsContinuous Γ (forwardMeasure π Q)) :
    ∀ᵐ p ∂forwardMeasure π Q,
      ((backwardMeasure π Q).rnDeriv (forwardMeasure π Q) p).toReal *
          (generalNRMHRatio π Q Γ p.swap - 1) =
        1 - generalNRMHRatio π Q Γ p := by
  let F := forwardMeasure π Q
  let B := backwardMeasure π Q
  let μpos := Γ.toJordanDecomposition.posPart
  let μneg := Γ.toJordanDecomposition.negPart
  have he : MeasurableEmbedding (Prod.swap : S × S → S × S) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hswapB : B.map Prod.swap = F := backwardMeasure_map_swap π Q
  have hswapF : F.map Prod.swap = B := forwardMeasure_map_swap π Q
  have hmap_pos : (fun p ↦ μpos.rnDeriv F p.swap) =ᵐ[F] μneg.rnDeriv B := by
    have h0 := he.rnDeriv_map μneg B
    rw [hΓ.map_swap_negPart, hswapB] at h0; exact hFB.ae_le h0
  have hmap_neg : (fun p ↦ μneg.rnDeriv F p.swap) =ᵐ[F] μpos.rnDeriv B := by
    have h0 := he.rnDeriv_map μpos B
    rw [hΓ.map_swap_posPart, hswapB] at h0; exact hFB.ae_le h0
  have hmap_BF : (fun p ↦ B.rnDeriv F p.swap) =ᵐ[F] F.rnDeriv B := by
    have h0 := he.rnDeriv_map F B
    rw [hswapF, hswapB] at h0; exact hFB.ae_le h0
  have hmul_pos : μpos.rnDeriv B * B.rnDeriv F =ᵐ[F] μpos.rnDeriv F :=
    Measure.rnDeriv_mul_rnDeriv (hΓac.1.trans hFB)
  have hmul_neg : μneg.rnDeriv B * B.rnDeriv F =ᵐ[F] μneg.rnDeriv F :=
    Measure.rnDeriv_mul_rnDeriv (hΓac.2.trans hFB)
  have hinv_FB : (F.rnDeriv B)⁻¹ =ᵐ[F] B.rnDeriv F := Measure.inv_rnDeriv hFB
  have hpos_FB : ∀ᵐ p ∂F, 0 < F.rnDeriv B p := Measure.rnDeriv_pos hFB
  have htop_FB : ∀ᵐ p ∂F, F.rnDeriv B p < ⊤ := hFB.ae_le (Measure.rnDeriv_lt_top F B)
  have hpos_BF : ∀ᵐ p ∂F, 0 < B.rnDeriv F p := hFB.ae_le (Measure.rnDeriv_pos hBF)
  filter_upwards [hmap_pos, hmap_neg, hmap_BF, hmul_pos, hmul_neg, hinv_FB, hpos_FB,
    htop_FB, hpos_BF] with p hp_pos hp_neg hp_BF hm_pos hm_neg hinv hpos hlt_FB _
  have hr_mul : (B.rnDeriv F p).toReal * (F.rnDeriv B p).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ← hinv, Pi.inv_apply,
      ENNReal.inv_mul_cancel hpos.ne' hlt_FB.ne, ENNReal.toReal_one]
  have h_pos_real :
      (B.rnDeriv F p).toReal * (μneg.rnDeriv F p.swap).toReal = (μpos.rnDeriv F p).toReal := by
    rw [hp_neg, mul_comm, ← ENNReal.toReal_mul, ← Pi.mul_apply, hm_pos]
  have h_neg_real :
      (B.rnDeriv F p).toReal * (μpos.rnDeriv F p.swap).toReal = (μneg.rnDeriv F p).toReal := by
    rw [hp_pos, mul_comm, ← ENNReal.toReal_mul, ← Pi.mul_apply, hm_neg]
  have h_bf_real : (B.rnDeriv F p).toReal * (B.rnDeriv F p.swap).toReal = 1 := by
    rw [hp_BF, hr_mul]
  rw [generalNRMHRatio_apply, generalNRMHRatio_apply]
  have hrn1 : Γ.rnDeriv F p = (μpos.rnDeriv F p).toReal - (μneg.rnDeriv F p).toReal := rfl
  have hrn2 : Γ.rnDeriv F p.swap =
      (μpos.rnDeriv F p.swap).toReal - (μneg.rnDeriv F p.swap).toReal := rfl
  rw [hrn1, hrn2]
  linear_combination -h_pos_real + h_neg_real + h_bf_real

/-- Almost-everywhere swap symmetry of the general NRMH Hastings ratio:
$1 \le R(y, x) \iff R(x, y) \le 1$ and $R(x, y) < 1 \iff 1 < R(y, x)$ for $F_Q$-a.e. $(x, y)$. -/
theorem ae_generalNRMHRatio_swap_ge_one_iff {π : Measure S} [IsFiniteMeasure π]
    {Q : Kernel S S} [IsFiniteKernel Q] {Γ : SignedMeasure (S × S)}
    (hFB : forwardMeasure π Q ≪ backwardMeasure π Q)
    (hBF : backwardMeasure π Q ≪ forwardMeasure π Q)
    (hΓ : IsVorticityMeasure Γ)
    (hΓac : IsSignedAbsContinuous Γ (forwardMeasure π Q)) :
    ∀ᵐ p ∂forwardMeasure π Q,
      (1 ≤ generalNRMHRatio π Q Γ p.swap ↔ generalNRMHRatio π Q Γ p ≤ 1) ∧
        (generalNRMHRatio π Q Γ p < 1 ↔ 1 < generalNRMHRatio π Q Γ p.swap) := by
  let F := forwardMeasure π Q
  let B := backwardMeasure π Q
  have hpos_BF : ∀ᵐ p ∂F, 0 < (B.rnDeriv F p).toReal := by
    filter_upwards [hFB.ae_le (Measure.rnDeriv_pos hBF), Measure.rnDeriv_lt_top B F]
      with p hpos hlt
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  filter_upwards [ae_generalNRMHRatio_swap_sub_one hFB hBF hΓ hΓac, hpos_BF] with p hid hpos
  refine ⟨⟨fun hge ↦ ?_, fun hle ↦ ?_⟩, ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩⟩
  · have hnonneg := mul_nonneg hpos.le (sub_nonneg.mpr hge); linarith
  · have hnonneg : 0 ≤ (B.rnDeriv F p).toReal * (generalNRMHRatio π Q Γ p.swap - 1) := by linarith
    have hsub := nonneg_of_mul_nonneg_right hnonneg hpos; linarith
  · have hmul : 0 < (B.rnDeriv F p).toReal * (generalNRMHRatio π Q Γ p.swap - 1) := by linarith
    have hsub := pos_of_mul_pos_right hmul hpos.le; linarith
  · have hmul := mul_pos hpos (sub_pos.mpr hgt); linarith

/-- Under all compatibility hypotheses of general-state-space NRMH (including $R \ge 0$ $F_Q$-a.e.),
$R(p.\mathrm{swap}) \ge 0$ and $1 \le R(p.\mathrm{swap}) \iff R(p) \le 1$ hold $F_Q$-almost
everywhere. -/
theorem ae_nonneg_and_swap_ge_one_iff_generalNRMHRatio {π : Measure S} [IsFiniteMeasure π]
    {Q : Kernel S S} [IsFiniteKernel Q] {Γ : SignedMeasure (S × S)}
    (hFB : forwardMeasure π Q ≪ backwardMeasure π Q)
    (hBF : backwardMeasure π Q ≪ forwardMeasure π Q)
    (hΓ : IsVorticityMeasure Γ)
    (hΓac : IsSignedAbsContinuous Γ (forwardMeasure π Q))
    (hnonneg : 0 ≤ᵐ[forwardMeasure π Q] generalNRMHRatio π Q Γ) :
    ∀ᵐ p ∂forwardMeasure π Q,
      0 ≤ generalNRMHRatio π Q Γ p.swap ∧
        (1 ≤ generalNRMHRatio π Q Γ p.swap ↔ generalNRMHRatio π Q Γ p ≤ 1) ∧
        (generalNRMHRatio π Q Γ p < 1 ↔ 1 < generalNRMHRatio π Q Γ p.swap) := by
  have hnonneg_swap : ∀ᵐ p ∂forwardMeasure π Q, 0 ≤ generalNRMHRatio π Q Γ p.swap := by
    have hB : ∀ᵐ q ∂backwardMeasure π Q, 0 ≤ generalNRMHRatio π Q Γ q := hBF.ae_le hnonneg
    rw [← forwardMeasure_map_swap] at hB
    exact (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_le measurable_const (measurable_generalNRMHRatio π Q Γ))).mp hB
  filter_upwards [hnonneg_swap, ae_generalNRMHRatio_swap_ge_one_iff hFB hBF hΓ hΓac]
    with p hp0 hiff
  exact ⟨hp0, hiff⟩

/-- Vorticity realization: under equivalence of $F_Q$ and $B_Q$, vorticity of $\Gamma$,
$\Gamma \ll F_Q$, and $F_Q$-a.e. nonnegativity of $R$, the vorticity signed measure of
`(generalNRMHKernel π Q Γ, π)` equals $\Gamma$. -/
theorem vorticityMeasureOf_generalNRMHKernel {π : Measure S} [IsFiniteMeasure π]
    {Q : Kernel S S} [IsMarkovKernel Q] {Γ : SignedMeasure (S × S)}
    (hFB : forwardMeasure π Q ≪ backwardMeasure π Q)
    (hBF : backwardMeasure π Q ≪ forwardMeasure π Q)
    (hΓ : IsVorticityMeasure Γ)
    (hΓac : IsSignedAbsContinuous Γ (forwardMeasure π Q))
    (hnonneg : 0 ≤ᵐ[forwardMeasure π Q] generalNRMHRatio π Q Γ) :
    vorticityMeasureOf π (generalNRMHKernel π Q Γ) = Γ := by
  let F := forwardMeasure π Q
  let B := backwardMeasure π Q
  let Afun : S × S → ℝ := Function.uncurry (generalNRMHAcceptProb π Q Γ)
  let α : S → S → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (generalNRMHAcceptProb π Q Γ x y)
  have hα : Measurable (Function.uncurry α) :=
    measurable_uncurry_ofReal_generalNRMHAcceptProb π Q Γ
  have hA_meas : Measurable Afun := measurable_uncurry_generalNRMHAcceptProb π Q Γ
  have hA_int_F : Integrable Afun F := by
    refine Integrable.of_mem_Icc 0 1 hA_meas.aemeasurable ?_
    filter_upwards [hnonneg] with p hp
    exact ⟨le_min zero_le_one hp, generalNRMHAcceptProb_le_one π Q Γ p.1 p.2⟩
  have hflux_ae : ∀ᵐ p ∂F,
      Afun p - (B.rnDeriv F p).toReal * Afun p.swap = Γ.rnDeriv F p := by
    filter_upwards [ae_generalNRMHRatio_swap_sub_one hFB hBF hΓ hΓac,
      ae_generalNRMHRatio_swap_ge_one_iff hFB hBF hΓ hΓac] with p hid hiff
    have hR : generalNRMHRatio π Q Γ p - (B.rnDeriv F p).toReal = Γ.rnDeriv F p := by
      rw [generalNRMHRatio_apply]; ring
    by_cases hle : generalNRMHRatio π Q Γ p ≤ 1
    · rw [show Afun p = generalNRMHRatio π Q Γ p from min_eq_right hle,
        show Afun p.swap = 1 from min_eq_left (hiff.1.mpr hle), mul_one, hR]
    · push Not at hle
      have hlt_swap : generalNRMHRatio π Q Γ p.swap < 1 :=
        lt_of_not_ge fun hge ↦ not_le_of_gt hle (hiff.1.mp hge)
      rw [show Afun p = 1 from min_eq_left hle.le,
        show Afun p.swap = generalNRMHRatio π Q Γ p.swap from min_eq_right hlt_swap.le]
      linarith
  refine signedMeasure_ext_prod fun E₁ E₂ hE₁ hE₂ ↦ ?_
  have hprod_eval : ∀ (U V : Set S), MeasurableSet U → MeasurableSet V →
      ∫⁻ x in U, generalNRMHKernel π Q Γ x V ∂π =
        (∫⁻ p in U ×ˢ V, α p.1 p.2 ∂F) +
          ∫⁻ x in U ∩ V, acceptRejectRejectionProb Q α x ∂π := by
    intro U V hU hV
    have hpt : ∀ x, generalNRMHKernel π Q Γ x V =
        (∫⁻ y in V, α x y ∂(Q x)) +
          V.indicator (fun x ↦ acceptRejectRejectionProb Q α x) x := fun x ↦ by
      rw [generalNRMHKernel_def, acceptRejectKernel_apply' Q hα x hV,
        ← acceptRejectRejectionProb_apply]
      congr 1; by_cases hx : x ∈ V <;> simp [hx]
    simp_rw [hpt]
    have hcomp : (∫⁻ a in U, ∫⁻ b in V, α a b ∂(Q a) ∂π) = ∫⁻ p in U ×ˢ V, α p.1 p.2 ∂F :=
      (Measure.setLIntegral_compProd (κ := Q) (μ := π) hα hU hV).symm
    rw [lintegral_add_left (hα.setLIntegral_kernel_prod_right hV), hcomp,
      lintegral_indicator hV, Measure.restrict_restrict hV, inter_comm]
  have hrej_lt_top : (∫⁻ x in E₁ ∩ E₂, acceptRejectRejectionProb Q α x ∂π) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top π (E₁ ∩ E₂)) ?_
    calc ∫⁻ x in E₁ ∩ E₂, acceptRejectRejectionProb Q α x ∂π
      _ ≤ ∫⁻ _ in E₁ ∩ E₂, (1 : ℝ≥0∞) ∂π := lintegral_mono fun x ↦ by
          rw [acceptRejectRejectionProb_apply]
          exact (lintegral_mono fun _ ↦ tsub_le_self).trans_eq (by simp)
      _ = π (E₁ ∩ E₂) := by simp
  have hacc_lt_top : ∀ (U V : Set S), (∫⁻ p in U ×ˢ V, α p.1 p.2 ∂F) ≠ ⊤ := fun U V ↦ by
    refine ne_top_of_le_ne_top (measure_ne_top F (U ×ˢ V)) ?_
    calc ∫⁻ p in U ×ˢ V, α p.1 p.2 ∂F
      _ ≤ ∫⁻ _ in U ×ˢ V, (1 : ℝ≥0∞) ∂F := lintegral_mono fun p ↦
          ENNReal.ofReal_le_one.mpr (generalNRMHAcceptProb_le_one π Q Γ p.1 p.2)
      _ = F (U ×ˢ V) := by simp
  rw [vorticityMeasureOf_prod π _ hE₁ hE₂, hprod_eval E₁ E₂ hE₁ hE₂,
    hprod_eval E₂ E₁ hE₂ hE₁, inter_comm E₂ E₁,
    ENNReal.toReal_add (hacc_lt_top E₁ E₂) hrej_lt_top,
    ENNReal.toReal_add (hacc_lt_top E₂ E₁) hrej_lt_top, add_sub_add_right_eq_sub]
  have htoReal_F : ∀ (W : Set (S × S)),
      (∫⁻ p in W, α p.1 p.2 ∂F).toReal = ∫ p in W, Afun p ∂F := fun W ↦
    (integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae (hnonneg.mono fun _ hp ↦ le_min zero_le_one hp))
      hA_meas.aestronglyMeasurable.restrict).symm
  rw [htoReal_F (E₁ ×ˢ E₂), htoReal_F (E₂ ×ˢ E₁)]
  have hswap_int : ∫ q in E₂ ×ˢ E₁, Afun q ∂F =
      ∫ p in E₁ ×ˢ E₂, (B.rnDeriv F p).toReal * Afun p.swap ∂F := by
    have h1 : ∫ q in E₂ ×ˢ E₁, Afun q ∂F = ∫ p in E₁ ×ˢ E₂, Afun p.swap ∂B := by
      have hF_eq : F = B.map Prod.swap := (backwardMeasure_map_swap π Q).symm
      rw [hF_eq, setIntegral_map (hE₂.prod hE₁) hA_meas.aestronglyMeasurable
        measurable_swap.aemeasurable, preimage_swap_prod]
    rw [h1, ← setIntegral_toReal_rnDeriv_mul hBF (hE₁.prod hE₂)]
  have hB_mul_int : Integrable (fun p ↦ (B.rnDeriv F p).toReal * Afun p.swap) F := by
    rw [integrable_toReal_rnDeriv_mul_iff hBF]
    have hB_eq : B = F.map Prod.swap := (forwardMeasure_map_swap π Q).symm
    change Integrable (Afun ∘ Prod.swap) B
    rw [hB_eq, integrable_map_measure (hA_meas.comp measurable_swap).aestronglyMeasurable
      measurable_swap.aemeasurable]
    simpa [Function.comp_def, Prod.swap_swap] using hA_int_F
  rw [hswap_int, ← integral_sub hA_int_F.integrableOn hB_mul_int.integrableOn,
    setIntegral_congr_ae (hE₁.prod hE₂) (hflux_ae.mono fun _ hp _ ↦ hp),
    hΓac.setIntegral_rnDeriv (hE₁.prod hE₂)]

/-- Main general-state-space NRMH theorem: under equivalence of $F_Q$ and $B_Q$, vorticity of
$\Gamma$, $\Gamma \ll F_Q$, and $F_Q$-a.e. nonnegativity of $R$, `generalNRMHKernel π Q Γ` has
$\pi$ as an invariant measure and $\Gamma$ as its vorticity signed measure. -/
theorem invariant_and_vorticityMeasureOf_generalNRMHKernel {π : Measure S} [IsFiniteMeasure π]
    {Q : Kernel S S} [IsMarkovKernel Q] {Γ : SignedMeasure (S × S)}
    (hFB : forwardMeasure π Q ≪ backwardMeasure π Q)
    (hBF : backwardMeasure π Q ≪ forwardMeasure π Q)
    (hΓ : IsVorticityMeasure Γ)
    (hΓac : IsSignedAbsContinuous Γ (forwardMeasure π Q))
    (hnonneg : 0 ≤ᵐ[forwardMeasure π Q] generalNRMHRatio π Q Γ) :
    (generalNRMHKernel π Q Γ).Invariant π ∧
      vorticityMeasureOf π (generalNRMHKernel π Q Γ) = Γ := by
  have hvort := vorticityMeasureOf_generalNRMHKernel hFB hBF hΓ hΓac hnonneg
  refine ⟨?_, hvort⟩
  rw [invariant_iff_vorticityMeasureOf_prod_univ, hvort]
  exact fun _ hA ↦ hΓ.prod_univ hA

/-- Stationarity of $\pi$ under `generalNRMHKernel`. -/
theorem invariant_generalNRMHKernel {π : Measure S} [IsFiniteMeasure π]
    {Q : Kernel S S} [IsMarkovKernel Q] {Γ : SignedMeasure (S × S)}
    (hFB : forwardMeasure π Q ≪ backwardMeasure π Q)
    (hBF : backwardMeasure π Q ≪ forwardMeasure π Q)
    (hΓ : IsVorticityMeasure Γ)
    (hΓac : IsSignedAbsContinuous Γ (forwardMeasure π Q))
    (hnonneg : 0 ≤ᵐ[forwardMeasure π Q] generalNRMHRatio π Q Γ) :
    (generalNRMHKernel π Q Γ).Invariant π :=
  (invariant_and_vorticityMeasureOf_generalNRMHKernel hFB hBF hΓ hΓac hnonneg).1

end GeneralStateSpaceNRMH

end Papers.arxiv_1401_8087
