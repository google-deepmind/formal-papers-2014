module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu and Yangrong Li, "Sufficient
   Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with
   Deterministic Non-autonomous Terms", arXiv:1404.0488 (v1), https://arxiv.org/abs/1404.0488.
   Original paper copyright (c) 2014 Anhui Gu and Yangrong Li, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Random.RandomAttractor.TemperedLattice
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Abstract Pullback Attractors and Kolmogorov $\varepsilon$-Entropy in $\ell^2(\mathbb{Z})$

Formalizes Sections 2, 3, and 4 of Gu and Li (`arXiv:1404.0488v1`), establishing existence,
uniqueness, random $\omega$-limit structure, and Kolmogorov $\varepsilon$-entropy upper bounds for
two-parametric continuous cocycles on Polish spaces and on $\ell^2(\mathbb{Z}, \mathbb{R})$
(`lp (fun _ : ℤ ↦ ℝ) 2`), together with deterministic shift specialization on $\Omega_1 =
\mathbb{R}$ and concrete counterexamples for the two statement discrepancies in Sections 3 and 4.

## Main declarations

- **Section 2 (`Preliminaries`)**:
  - `Papers.arxiv_1404_0488.detShift`, `Papers.arxiv_1404_0488.detShift_def`,
    `Papers.arxiv_1404_0488.detShift_apply`, `Papers.arxiv_1404_0488.detShift_neg`,
    `Papers.arxiv_1404_0488.isParametricFlow_detShift`: deterministic shift flow
    $\theta_{1, t}(\tau) = \tau + t$ on $\mathbb{R}$.
  - `Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_prelim`: unique existence and
    $\omega$-limit intersection representation of $\mathcal{D}(X)$-pullback attractors on Polish
    spaces for inclusion-closed universes of nonempty families.
- **Section 3 (`Pullback attractors for cocycles in ℓ²`)**:
  - `Papers.arxiv_1404_0488.mem_temperedUniverse_lp_iff`: characterization of the tempered
    universe $\mathcal{D}(\ell^2)$ via nonempty bounded fibers and subexponential backward growth
    $e^{-\gamma s} \|D(\theta_{1, -s}\omega_1, \theta_{2, -s}\omega_2)\|^2 \to 0$.
  - `Papers.arxiv_1404_0488.isAsymptoticallyNull_lp_iff_sq`: equivalence between
    `Dynamics.IsAsymptoticallyNull` on $\mathcal{D}(\ell^2)$ and the squared-tolerance tail bound
    $\sum_{|i| > I} |(\Phi(t, \theta_{1, -t}\omega_1, \theta_{2, -t}\omega_2, u))_i|^2 \le
    \varepsilon^2$.
  - `Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_lp_and_entropy`: unique existence,
    truncated $\omega$-limit representation over $\tau \ge T_K(\omega_1, \omega_2)$, and Kolmogorov
    $\varepsilon$-entropy upper bound under fiberwise pullback absorption and asymptotic nullity on
    $K$ (at tail threshold $(\varepsilon / 2)^2$).
- **Section 4 (`Pullback attractors for lattice differential equations in ℓ²`)**:
  - `Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy`:
    specialization to $\Omega_1 = \mathbb{R}$ with `detShift` and backward shift $\tau - t$.
- **Statement-discrepancy counterexamples**:
  - `Papers.arxiv_1404_0488.aeCounterexampleCocycle`,
    `Papers.arxiv_1404_0488.ae_absorbing_not_exists_pullbackAttractor`: continuous cocycle over
    `detShift` and `ProbabilityTheory.gaussianReal 0 1` satisfying pullback absorption and
    asymptotic nullity for almost every $\omega \in \mathbb{R}$ (all $\omega \neq 0$) yet admitting
    no $\mathcal{D}(\ell^2)$-pullback attractor.
  - `Papers.arxiv_1404_0488.fourBoxProj`, `Papers.arxiv_1404_0488.clampUnit`,
    `Papers.arxiv_1404_0488.shrinkExp`, `Papers.arxiv_1404_0488.fourDimCounterCocycle`,
    `Papers.arxiv_1404_0488.entropy_formula_false_under_eps_sq_tail`: continuous cocycle on
    $\ell^2(\mathbb{Z}, \mathbb{R})$ satisfying every fiberwise hypothesis of Sections 3 and 4 whose
    unique pullback attractor is the closed unit ball of $\mathrm{ran}\, P_{\{1,2,3,4\}}$, showing
    that at $\varepsilon = 1$ and $I_0 = 0$ the unhalved $\le \varepsilon^2$ tail cutoff violates
    the stated Kolmogorov $\varepsilon$-entropy bound $\ln 3$.

## Source correspondence

- **Section 2**: Definitions 2.1–2.4 (`PaperLib.Dynamics.Random.RandomAttractor.Basic`),
  Proposition 2.5 (`Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_prelim`), Equation `(2.1)`
  (`Metric.epsilonCoverNumber`, `Metric.kolmogorovEpsilonEntropy`).
- **Section 3**: Equation `(3.1)` (`Papers.arxiv_1404_0488.mem_temperedUniverse_lp_iff`),
  Definition 3.1 (`Papers.arxiv_1404_0488.isAsymptoticallyNull_lp_iff_sq`), Theorem 3.2
  (`Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_lp_and_entropy`).
- **Section 4**: Equation `(4.1)` (`Papers.arxiv_1404_0488.detShift`,
  `Papers.arxiv_1404_0488.isParametricFlow_detShift`), Theorem 4.1
  (`Papers.arxiv_1404_0488.existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy`).

## Formalization Notes

1. **Fiberwise vs. almost-everywhere hypotheses in Sections 3 and 4**: Definition 2.4 requires a
   $\mathcal{D}(X)$-pullback attractor $\mathcal{A}(\omega_1, \omega_2)$ to be compact and pullback
   attracting for *every* $(\omega_1, \omega_2) \in \Omega_1 \times \Omega_2$, and Proposition 2.5
   assumes pullback absorption and asymptotic compactness at all $(\omega_1, \omega_2)$ on an
   inclusion-closed universe $\mathcal{D}(X)$. Theorems 3.2 and 4.1 write `"for a.e. \omega_1,
   \omega_2"` ($\Omega_1$ carries no measure in Section 3) in `(a)` and `(b)` while concluding
   attractor existence `(i)` for *each* $(\omega_1, \omega_2)$. (In Section 5 all pathwise estimates
   hold for every $(\tau, \omega)$, so the application is unaffected.)
   `Papers.arxiv_1404_0488.ae_absorbing_not_exists_pullbackAttractor` shows that `P`-a.e. `(a)`
   and `(b)` over $(\mathbb{R}, \mathcal{N}(0, 1))$ do not imply existence of a fiberwise pullback
   attractor; Theorems 3.2 and 4.1 are therefore formalized under fiberwise `(a)` and `(b)`.
2. **Tail threshold $(\varepsilon / 2)^2$ vs. $\varepsilon^2$ in the Kolmogorov
   $\varepsilon$-entropy bound**: Statement `(b)` / `(4.2)` defines $I_0$ via tail squared energy
   $\le \varepsilon^2$, whereas the proof of Theorem 3.2 (after line 564) chooses $I_0$ with tail
   norm $\le \varepsilon / 2$ (tail squared energy $\le (\varepsilon / 2)^2$) and combines it with
   an $(\varepsilon / 2)$-grid cover of $[-I_0, I_0]$.
   `Papers.arxiv_1404_0488.entropy_formula_false_under_eps_sq_tail` shows that under the
   unhalved $\le \varepsilon^2$ bound at $\varepsilon = 1, I_0 = 0$, the formula gives $\ln 3$ while
   the $4$-dimensional Euclidean unit ball attractor has Kolmogorov $1$-entropy strictly above
   $\ln 3$. Clause `(ii)` is therefore stated for cutoffs $(T_0, I_0)$ witnessing tail squared
   energy $\le (\varepsilon / 2)^2$.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_1404_0488

/-! ### 1. Preliminaries: Deterministic Time-Shift and Polish Pullback Attractors -/

section Preliminaries

/-- **Equation (4.1)** (`Noncompact_DCDS_arXiv_.tex:L703-705`): deterministic non-autonomous
time-shift operator `detShift t τ = τ + t` on `ℝ`. -/
@[expose] def detShift (t τ : ℝ) : ℝ := τ + t

/-- Definitional expansion of `Papers.arxiv_1404_0488.detShift`. -/
theorem detShift_def : detShift = fun (t τ : ℝ) ↦ τ + t := rfl

@[simp, grind =]
theorem detShift_apply (t τ : ℝ) : detShift t τ = τ + t := rfl

/-- Backward shift evaluation `detShift (-t) τ = τ - t`. -/
theorem detShift_neg (t τ : ℝ) : detShift (-t) τ = τ - t :=
  (sub_eq_add_neg τ t).symm

/-- `Papers.arxiv_1404_0488.detShift` is a parametric flow on `ℝ`. -/
theorem isParametricFlow_detShift : Dynamics.IsParametricFlow detShift :=
  Dynamics.isParametricFlow_add_right

/-- **Proposition 2.5** (`Noncompact_DCDS_arXiv_.tex:L402-420`): on a complete separable metric
space `X` equipped with its Borel $\sigma$-algebra, if `Φ` is a continuous cocycle over a
deterministic parametric flow `θ₁` on `Ω₁` and a measurable measure-preserving flow `θ₂` on
`(Ω₂, P)`, `𝒟` is an inclusion-closed collection of nonempty subset families, `K` is a
`P`-completion measurable closed `𝒟`-pullback absorbing set, and `Φ` is `𝒟`-pullback
asymptotically compact, then `Φ` possesses a unique `𝒟`-pullback attractor `A`, given fiberwise
by the pullback random $\omega$-limit intersection of `K`. -/
theorem existsUnique_pullbackAttractor_prelim {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₂]
    {P : Measure Ω₂} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X} {𝒟 : Set (Ω₁ → Ω₂ → Set X)} {K : Ω₁ → Ω₂ → Set X}
    (hθ₁ : Dynamics.IsParametricFlow θ₁) (hθ₂ : Dynamics.IsMeasurableParametricFlow θ₂ P)
    (hΦ : Dynamics.IsContinuousCocycle θ₁ θ₂ Φ) (h𝒟_closed : Dynamics.IsInclusionClosed 𝒟)
    (h𝒟_ne : ∀ D ∈ 𝒟, Dynamics.IsNonemptyFamily D)
    (hK_abs : Dynamics.IsPullbackAbsorbing θ₁ θ₂ Φ 𝒟 K)
    (hK_meas : Dynamics.IsNullMeasurableRandomSet P K)
    (h𝒟_ac : Dynamics.IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ 𝒟) :
    (∃! A : Ω₁ → Ω₂ → Set X, Dynamics.IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 A) ∧
      Dynamics.IsPullbackAttractor P θ₁ θ₂ Φ 𝒟 (Dynamics.pullbackRandomOmegaLimit θ₁ θ₂ Φ K) ∧
      ∀ ω₁ ω₂, Dynamics.pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ =
        ⋂ τ : ℝ≥0, closure (⋃ (t : ℝ≥0) (_ : τ ≤ t),
          Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
            K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂)) :=
  ⟨Dynamics.existsUnique_isPullbackAttractor hθ₁ hθ₂ hΦ h𝒟_closed h𝒟_ne hK_abs hK_meas h𝒟_ac,
    Dynamics.isPullbackAttractor_pullbackRandomOmegaLimit hθ₁ hθ₂ hΦ h𝒟_closed h𝒟_ne hK_abs
      hK_meas h𝒟_ac,
    fun ω₁ ω₂ ↦ Dynamics.pullbackRandomOmegaLimit_def θ₁ θ₂ Φ K ω₁ ω₂⟩

end Preliminaries

/-! ### 2. Pullback Attractors and Kolmogorov $\varepsilon$-Entropy for Cocycles in $\ell^2$ -/

section PullbackAttractorsLp

/-- **Equation (3.1)** (`Noncompact_DCDS_arXiv_.tex:L452-455`): membership in the tempered
attraction universe `Dynamics.temperedUniverse θ₁ θ₂` on `ℓ²(ℤ, ℝ)` is equivalent to having
nonempty bounded fibers whose squared fiber norm grows subexponentially along backward trajectories
`(θ₁ (-s) ω₁, θ₂ (-s) ω₂)` as `s → +∞`. -/
theorem mem_temperedUniverse_lp_iff {Ω₁ Ω₂ : Type*} {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {D : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    D ∈ Dynamics.temperedUniverse θ₁ θ₂ ↔
      (∀ ω₁ ω₂, (D ω₁ ω₂).Nonempty) ∧
        (∀ ω₁ ω₂, Bornology.IsBounded (D ω₁ ω₂)) ∧
        ∀ (γ : ℝ) (_ : 0 < γ) (ω₁ : Ω₁) (ω₂ : Ω₂),
          Tendsto (fun s : ℝ ↦ Real.exp (-γ * s) *
            Dynamics.familyNorm D (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2) atTop (𝓝 0) := by
  rw [Dynamics.mem_temperedUniverse_iff, Dynamics.isNonemptyFamily_iff]

/-- **Definition 3.1** (`Noncompact_DCDS_arXiv_.tex:L466-483`): equivalence between
`Dynamics.IsAsymptoticallyNull` on `Dynamics.temperedUniverse θ₁ θ₂` in `ℓ²(ℤ, ℝ)` and the
positive-time squared-tolerance tail bound `tailSqEnergy I (...) ≤ ε ^ 2` for every tempered family
`B` and `ε > 0`. -/
theorem isAsymptoticallyNull_lp_iff_sq {Ω₁ Ω₂ : Type*} {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2} :
    Dynamics.IsAsymptoticallyNull θ₁ θ₂ Φ (Dynamics.temperedUniverse θ₁ θ₂) ↔
      ∀ B ∈ Dynamics.temperedUniverse θ₁ θ₂, ∀ (ω₁ : Ω₁) (ω₂ : Ω₂) {ε : ℝ}, 0 < ε →
        ∃ (T : ℝ≥0) (_ : 0 < T) (I : ℕ), ∀ ⦃t : ℝ≥0⦄, T ≤ t →
          ∀ u ∈ B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
            Dynamics.tailSqEnergy I (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤ ε ^ 2 := by
  rw [Dynamics.isAsymptoticallyNull_iff]
  exact forall₂_congr fun _ _ ↦ Dynamics.isAsymptoticallyNullOn_iff_sq

/-- **Theorem 3.2** (`Noncompact_DCDS_arXiv_.tex:L485-536`): unique existence, truncated
$\omega$-limit formula, and Kolmogorov $\varepsilon$-entropy bound for cocycles in
$\ell^2(\mathbb{Z}, \mathbb{R})$: if `K` is a `P`-completion measurable closed
`temperedUniverse`-pullback absorbing set and `Φ` is asymptotically null on `K`, then:
1. `Φ` possesses a unique `temperedUniverse`-pullback attractor `A = pullbackRandomOmegaLimit`,
   which at every `(ω₁, ω₂)` and every cutoff `T_K` equals the truncated intersection over
   `τ ≥ T_K` (in particular for any self-absorption time `T_K > 0` of `K` at `(ω₁, ω₂)`);
2. for every `(ω₁, ω₂)` and `ε > 0`, there exist `T₀ > 0` and `I₀ : ℕ` with pullback tail squared
   energy on `K` bounded by `(ε / 2) ^ 2` for `t ≥ T₀`, and for every such pair `(T₀, I₀)` the
   Kolmogorov `ε`-entropy of `A ω₁ ω₂` is bounded above by
   `(2 * I₀ + 1) * log (⌊2 * familyNorm K ω₁ ω₂ * √(2 * I₀ + 1) / ε⌋₊ + 1)`. -/
theorem existsUnique_pullbackAttractor_lp_and_entropy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₂]
    {P : Measure Ω₂} {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hθ₁ : Dynamics.IsParametricFlow θ₁) (hθ₂ : Dynamics.IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      Dynamics.IsContinuousCocycle θ₁ θ₂ Φ)
    (hK_abs : Dynamics.IsPullbackAbsorbing θ₁ θ₂ Φ (Dynamics.temperedUniverse θ₁ θ₂) K)
    (hK_meas : Dynamics.IsNullMeasurableRandomSet P K)
    (hK_null : Dynamics.IsAsymptoticallyNullOn θ₁ θ₂ Φ K) :
    let A := Dynamics.pullbackRandomOmegaLimit θ₁ θ₂ Φ K
    Dynamics.IsPullbackAttractor P θ₁ θ₂ Φ (Dynamics.temperedUniverse θ₁ θ₂) A ∧
      (∀ A', Dynamics.IsPullbackAttractor P θ₁ θ₂ Φ (Dynamics.temperedUniverse θ₁ θ₂) A' →
        A' = A) ∧
      (∀ (ω₁ : Ω₁) (ω₂ : Ω₂) (T_K : ℝ≥0), A ω₁ ω₂ =
        ⋂ (τ : ℝ≥0) (_ : T_K ≤ τ), closure (⋃ (t : ℝ≥0) (_ : τ ≤ t),
          Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
            K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂))) ∧
      (∀ (ω₁ : Ω₁) (ω₂ : Ω₂) {ε : ℝ}, 0 < ε →
        (∃ (T₀ : ℝ≥0) (_ : 0 < T₀) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T₀ ≤ t →
          ∀ u ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
            Dynamics.tailSqEnergy I₀ (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤
              (ε / 2) ^ 2) ∧
        ∀ (T₀ : ℝ≥0) (I₀ : ℕ),
          (∀ ⦃t : ℝ≥0⦄, T₀ ≤ t → ∀ u ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
            Dynamics.tailSqEnergy I₀ (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤
              (ε / 2) ^ 2) →
          Metric.kolmogorovEpsilonEntropy ε (A ω₁ ω₂) ≤
            ENNReal.ofReal ((2 * (I₀ : ℝ) + 1) * Real.log
              ((⌊2 * Dynamics.familyNorm K ω₁ ω₂ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1 : ℕ) : ℝ))) :=
by
  have hA := Dynamics.isPullbackAttractor_pullbackRandomOmegaLimit_of_isAsymptoticallyNullOn
    hθ₁ hθ₂ hΦ hK_abs hK_meas hK_null
  refine ⟨hA, fun A' hA' ↦ hA'.eq_of_isPullbackAttractor hθ₁ hθ₂.isParametricFlow hA,
    fun ω₁ ω₂ T_K ↦ Dynamics.pullbackRandomOmegaLimit_eq_iInter_ge θ₁ θ₂ Φ K ω₁ ω₂ T_K,
    fun ω₁ ω₂ ε hε ↦ ⟨Dynamics.isAsymptoticallyNullOn_iff_sq.mp hK_null ω₁ ω₂ (half_pos hε),
      fun T₀ I₀ htail ↦ Dynamics.kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_le hθ₁ hθ₂ hΦ
        hK_abs hK_meas hK_null ω₁ ω₂ hε T₀ I₀ htail⟩⟩

end PullbackAttractorsLp

/-! ### 3. Non-autonomous Pullback Attractors over Deterministic Shifts on $\mathbb{R}$ -/

section NonautonomousPullbackAttractorsLp

/-- **Theorem 4.1** (Eqs. `(4.2)`–`(4.3)`, `Noncompact_DCDS_arXiv_.tex:L713-759`): specializing
the two-parametric cocycle theorem to `detShift t τ = τ + t` over `Ω₁ = ℝ` yields unique existence
of the tempered pullback attractor `A`, the backward-shifted representation using `τ - t` for
`s ≥ T_K`, and the Kolmogorov $\varepsilon$-entropy upper bound at every `(τ, ω)`. -/
theorem existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy {Ω₂ : Type*}
    [MeasurableSpace Ω₂] {P : Measure Ω₂} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → ℝ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : ℝ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hθ₂ : Dynamics.IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      Dynamics.IsContinuousCocycle detShift θ₂ Φ)
    (hK_abs : Dynamics.IsPullbackAbsorbing detShift θ₂ Φ (Dynamics.temperedUniverse detShift θ₂) K)
    (hK_meas : Dynamics.IsNullMeasurableRandomSet P K)
    (hK_null : Dynamics.IsAsymptoticallyNullOn detShift θ₂ Φ K) :
    let A := Dynamics.pullbackRandomOmegaLimit detShift θ₂ Φ K
    Dynamics.IsPullbackAttractor P detShift θ₂ Φ (Dynamics.temperedUniverse detShift θ₂) A ∧
      (∀ A', Dynamics.IsPullbackAttractor P detShift θ₂ Φ
        (Dynamics.temperedUniverse detShift θ₂) A' → A' = A) ∧
      (∀ (τ : ℝ) (ω : Ω₂) (T_K : ℝ≥0), A τ ω =
        ⋂ (s : ℝ≥0) (_ : T_K ≤ s), closure (⋃ (t : ℝ≥0) (_ : s ≤ t),
          Φ t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) '' K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω))) ∧
      (∀ (τ : ℝ) (ω : Ω₂) {ε : ℝ}, 0 < ε →
        (∃ (T₀ : ℝ≥0) (_ : 0 < T₀) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T₀ ≤ t →
          ∀ u ∈ K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω),
            Dynamics.tailSqEnergy I₀ (Φ t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) u) ≤ (ε / 2) ^ 2) ∧
        ∀ (T₀ : ℝ≥0) (I₀ : ℕ),
          (∀ ⦃t : ℝ≥0⦄, T₀ ≤ t → ∀ u ∈ K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω),
            Dynamics.tailSqEnergy I₀ (Φ t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) u) ≤ (ε / 2) ^ 2) →
          Metric.kolmogorovEpsilonEntropy ε (A τ ω) ≤
            ENNReal.ofReal ((2 * (I₀ : ℝ) + 1) * Real.log
              ((⌊2 * Dynamics.familyNorm K τ ω * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1 : ℕ) : ℝ))) :=
by
  obtain ⟨hA, hA_uniq, hA_inter, hA_ent⟩ := existsUnique_pullbackAttractor_lp_and_entropy
    isParametricFlow_detShift hθ₂ hΦ hK_abs hK_meas hK_null
  refine ⟨hA, hA_uniq, fun τ ω T_K ↦ by simpa only [detShift_neg] using hA_inter τ ω T_K,
    fun τ ω ε hε ↦ ?_⟩
  obtain ⟨hex, hbound⟩ := hA_ent τ ω hε
  exact ⟨by simpa only [detShift_neg] using hex,
    fun T₀ I₀ htail ↦ hbound T₀ I₀ (by simpa only [detShift_neg] using htail)⟩

end NonautonomousPullbackAttractorsLp

/-! ### 4. Statement-Discrepancy Counterexamples on Genuine Carriers -/

section DiscrepancyCounterexamples

/-! #### Counterexample 1A: Almost-everywhere absorption vs. fiberwise pullback attractor -/

/-- Continuous cocycle on `ℓ²(ℤ, ℝ)` over `(ℝ, detShift)` and `(ℝ, id)` that acts as the identity
on the measure-zero fiber `ω = 0` and contracts exponentially `exp (-t) • u` for all `ω ≠ 0`. -/
@[expose] noncomputable def aeCounterexampleCocycle (t : ℝ≥0) (_τ : ℝ) (ω : ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  if ω = 0 then u else Real.exp (-(t : ℝ)) • u

@[simp, grind =]
theorem aeCounterexampleCocycle_apply (t : ℝ≥0) (τ ω : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    aeCounterexampleCocycle t τ ω u = if ω = 0 then u else Real.exp (-(t : ℝ)) • u := rfl

private lemma not_isCompact_closedUnitBall_lp :
    ¬ IsCompact (Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) 1) := by
  intro hcpt
  let e : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 := fun n ↦ lp.single (E := fun _ : ℤ ↦ ℝ) 2 (n : ℤ) 1
  have he_mem : ∀ n : ℕ, e n ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [e]; rw [lp.norm_single (p := 2) (by norm_num)]; norm_num
  obtain ⟨a, _, φ, hφ, ha⟩ := hcpt.isSeqCompact he_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq 1 zero_lt_one
  have hne : (φ N : ℤ) ≠ (φ (N + 1) : ℤ) := Int.ofNat_inj.ne.mpr (hφ (Nat.lt_succ_self N)).ne
  have hdist_sq : dist (e (φ N)) (e (φ (N + 1))) ^ 2 = (2 : ℝ) := by
    have h_rw : e (φ N) - e (φ (N + 1)) =
        ∑ i ∈ ({(φ N : ℤ), (φ (N + 1) : ℤ)} : Finset ℤ),
          lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (if i = (φ N : ℤ) then (1 : ℝ) else -1) := by
      rw [Finset.sum_pair hne, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), sub_eq_add_neg]
      exact congrArg _ (lp.single_neg (E := fun _ : ℤ ↦ ℝ) 2 (φ (N + 1) : ℤ) (1 : ℝ)).symm
    rw [dist_eq_norm, h_rw, lp.norm_sum_single_sq, Finset.sum_pair hne]
    simp only [↓reduceIte, hne.symm, norm_one, norm_neg]; norm_num
  have hlt : dist (e (φ N)) (e (φ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hsq_lt := pow_lt_pow_left₀ hlt dist_nonneg (by norm_num : 2 ≠ 0)
  linarith

private lemma isNullMeasurable_const_closedUnitBall (P : Measure ℝ) :
    Dynamics.IsNullMeasurableRandomSet P
      (fun (_ _ : ℝ) ↦ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) 1) :=
  Dynamics.isNullMeasurableRandomSet_iff.mpr
    ⟨fun _ _ ↦ ⟨Metric.isClosed_closedBall, ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩,
      fun x _ ↦ (measurable_const (a := Metric.infDist x (Metric.closedBall 0 1))).nullMeasurable⟩

/-- **Counterexample to almost-everywhere pullback absorption and asymptotic nullity**: on
`Ω₁ = ℝ` with `detShift` and `Ω₂ = ℝ` with standard Gaussian probability measure
`P = ProbabilityTheory.gaussianReal 0 1` and stationary flow `θ₂ t ω = ω`, the continuous cocycle
`aeCounterexampleCocycle` and closed unit ball `K _ _ = Metric.closedBall 0 1` satisfy:
1. `P` is a probability measure and `θ₂` is a measurable `P`-preserving parametric flow;
2. `aeCounterexampleCocycle` is a continuous cocycle;
3. `K` belongs to `Dynamics.temperedUniverse` and is `P`-null-measurable closed nonempty;
4. for `P`-almost every `ω` (every `ω ≠ 0`) and all `τ : ℝ`, `K` pullback-absorbs every tempered
   family `B` and `aeCounterexampleCocycle` satisfies the squared-tolerance tail bound on `K`;
5. yet no family `A` is a `Dynamics.temperedUniverse`-pullback attractor for
   `aeCounterexampleCocycle`. -/
theorem ae_absorbing_not_exists_pullbackAttractor :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let θ₂ : ℝ → ℝ → ℝ := fun _ ω ↦ ω
    let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
    let K : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ Metric.closedBall 0 1
    IsProbabilityMeasure P ∧
      Dynamics.IsMeasurableParametricFlow θ₂ P ∧
      Dynamics.IsContinuousCocycle detShift θ₂ aeCounterexampleCocycle ∧
      K ∈ 𝒟 ∧
      Dynamics.IsNullMeasurableRandomSet P K ∧
      (∀ᵐ ω ∂P, ∀ τ : ℝ,
        (∀ B ∈ 𝒟, ∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t →
          aeCounterexampleCocycle t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) ''
            B (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) ⊆ K τ ω) ∧
        (∀ {ε : ℝ}, 0 < ε → ∃ (T : ℝ≥0) (_ : 0 < T) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T ≤ t →
          ∀ u ∈ K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω),
            Dynamics.tailSqEnergy I₀
              (aeCounterexampleCocycle t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) u) ≤ ε ^ 2)) ∧
      ¬ ∃ A : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2),
        Dynamics.IsPullbackAttractor P detShift θ₂ aeCounterexampleCocycle 𝒟 A := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let θ₂ : ℝ → ℝ → ℝ := fun _ ω ↦ ω
  let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
  let K : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ Metric.closedBall 0 1
  have hθ₂ : Dynamics.IsMeasurableParametricFlow θ₂ P :=
    Dynamics.isMeasurableParametricFlow_iff.mpr
      ⟨Dynamics.isParametricFlow_id ℝ, measurable_snd, fun _ ↦ MeasurePreserving.id P⟩
  have hΦ : Dynamics.IsContinuousCocycle detShift θ₂ aeCounterexampleCocycle := by
    rw [Dynamics.isContinuousCocycle_iff]
    refine ⟨fun _ ↦ ?_, fun _ ω u ↦ by simp [aeCounterexampleCocycle_apply],
      fun t τ _ ω u ↦ ?_, fun t τ ω ↦ ?_⟩
    · have hpred : MeasurableSet {p : ℝ≥0 × ℝ × lp (fun _ : ℤ ↦ ℝ) 2 | p.2.1 = 0} :=
        (measurable_fst.comp measurable_snd) (measurableSet_singleton 0)
      have h_else : Continuous (fun p : ℝ≥0 × ℝ × lp (fun _ : ℤ ↦ ℝ) 2 ↦
          Real.exp (-(p.1 : ℝ)) • p.2.2) :=
        (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst).neg).smul
          (continuous_snd.comp continuous_snd)
      exact Measurable.ite hpred (measurable_snd.comp measurable_snd) h_else.measurable
    · dsimp [θ₂]
      by_cases hω : ω = 0
      · simp [hω]
      · simp only [ite_eq_right hω, smul_smul]
        congr 1; rw [neg_add, Real.exp_add]
    · by_cases hω : ω = 0
      · have heq : aeCounterexampleCocycle t τ ω = id := by ext u; simp [hω]
        rw [heq]; exact continuous_id
      · have heq : aeCounterexampleCocycle t τ ω =
            fun u : lp (fun _ : ℤ ↦ ℝ) 2 ↦ Real.exp (-(t : ℝ)) • u := by
          ext u; simp [hω]
        rw [heq]; exact continuous_id.const_smul (Real.exp (-(t : ℝ)))
  have hK_mem : K ∈ 𝒟 := Dynamics.const_closedBall_mem_temperedUniverse zero_le_one
  have h_null : NullSingletonClass P :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hae_ne : ∀ᵐ ω ∂P, ω ≠ (0 : ℝ) := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using measure_singleton (0 : ℝ)
  refine ⟨inferInstance, hθ₂, hΦ, hK_mem, isNullMeasurable_const_closedUnitBall P,
    hae_ne.mono fun ω hω τ ↦ ⟨?_, ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨_, hB_bdd, hB_temp⟩ := Dynamics.mem_temperedUniverse_iff.mp hB
    obtain ⟨T, hT⟩ := eventually_atTop.mp (((hB_temp 2 (by norm_num) τ ω).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)).eventually (eventually_le_nhds zero_lt_one))
    refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht _ ⟨u, hu, h_eq⟩ ↦ ?_⟩
    rw [← h_eq, aeCounterexampleCocycle_apply, ite_eq_right hω, Metric.mem_closedBall,
      dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    let R := Dynamics.familyNorm B (detShift (-(t : ℝ)) τ) (θ₂ (-(t : ℝ)) ω)
    have hu_mem : u ∈ B (detShift (-(t : ℝ)) τ) (θ₂ (-(t : ℝ)) ω) := by rwa [detShift_neg]
    have hu_le : ‖u‖ ≤ R := Dynamics.norm_le_familyNorm (hB_bdd _ _) hu_mem
    have hsq : (Real.exp (-(t : ℝ)) * R) ^ 2 ≤ 1 := by
      have hid : (Real.exp (-(t : ℝ)) * R) ^ 2 = Real.exp (-2 * (t : ℝ)) * R ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * -(t : ℝ) = -2 * (t : ℝ) by push_cast; ring]
      exact hid ▸ hT t ((le_max_left T 1).trans ht)
    exact (mul_le_mul_of_nonneg_left hu_le (Real.exp_pos _).le).trans (by nlinarith)
  · intro ε hε
    have hlim : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * (t : ℝ))) atTop (𝓝 0) := by
      have h_pos : Tendsto (fun t : ℝ≥0 ↦ (2 : ℝ) * (t : ℝ)) atTop atTop :=
        (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have h_bot : Tendsto (fun t : ℝ≥0 ↦ -2 * (t : ℝ)) atTop atBot := by
        simpa only [Function.comp_def, id_eq, neg_mul] using tendsto_neg_atBot_iff.mpr h_pos
      exact Real.tendsto_exp_atBot.comp h_bot
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds (sq_pos_of_pos hε)))
    refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), 0, fun t ht u hu ↦ ?_⟩
    rw [aeCounterexampleCocycle_apply, ite_eq_right hω, Dynamics.tailSqEnergy_smul]
    have hexp_sq : Real.exp (-(t : ℝ)) ^ 2 = Real.exp (-2 * (t : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hu_norm : ‖u‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
    have hu_tail : Dynamics.tailSqEnergy 0 u ≤ 1 :=
      (Dynamics.tailSqEnergy_le_norm_sq 0 u).trans (by nlinarith [norm_nonneg u])
    calc Real.exp (-(t : ℝ)) ^ 2 * Dynamics.tailSqEnergy 0 u
      _ = Real.exp (-2 * (t : ℝ)) * Dynamics.tailSqEnergy 0 u := by rw [hexp_sq]
      _ ≤ Real.exp (-2 * (t : ℝ)) := mul_le_of_le_one_right (Real.exp_pos _).le hu_tail
      _ ≤ ε ^ 2 := hT t ((le_max_left T 1).trans ht)
  · rintro ⟨A, hA⟩
    obtain ⟨_, hA_meas, hA_cpt, _, hA_attr⟩ := Dynamics.isPullbackAttractor_iff.mp hA
    have h_const : (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
        (aeCounterexampleCocycle t (detShift (-(t : ℝ)) 0) (θ₂ (-(t : ℝ)) 0) ''
          K (detShift (-(t : ℝ)) 0) (θ₂ (-(t : ℝ)) 0)) (A 0 0)) =
        fun _ : ℝ≥0 ↦ Metric.hausdorffESemidist (Metric.closedBall 0 1) (A 0 0) := by
      funext t; dsimp only [K, θ₂]; congr 1; ext y; simp [aeCounterexampleCocycle_apply]
    have h0 : Metric.hausdorffESemidist (Metric.closedBall 0 1) (A 0 0) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (h_const ▸ hA_attr K hK_mem 0 0)
    have hA_cl : IsClosed (A 0 0) := ((Dynamics.isNullMeasurableRandomSet_iff.mp hA_meas).1 0 0).1
    exact not_isCompact_closedUnitBall_lp ((hA_cpt 0 0).of_isClosed_subset
      Metric.isClosed_closedBall (hA_cl.hausdorffESemidist_eq_zero_iff.mp h0))

/-! #### Counterexample 1B: Unhalved $\le \varepsilon^2$ tail cutoff vs. $(\varepsilon / 2)^2$ -/

/-- Continuous linear coordinate projection onto `{1, 2, 3, 4} ⊆ ℤ` in `ℓ²(ℤ, ℝ)`. -/
noncomputable def fourBoxProj : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  ∑ i ∈ ({1, 2, 3, 4} : Finset ℤ),
    (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 i).comp
      (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i)

theorem fourBoxProj_apply (u : lp (fun _ : ℤ ↦ ℝ) 2) (j : ℤ) :
    fourBoxProj u j = if j ∈ ({1, 2, 3, 4} : Finset ℤ) then u j else 0 := by
  simp only [fourBoxProj, sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, lp.evalCLM_apply, lp.singleContinuousLinearMap_apply, lp.coeFn_sum,
    Finset.sum_apply]
  by_cases hj : j ∈ ({1, 2, 3, 4} : Finset ℤ)
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp [lp.single_apply]
    · intro i _ hij; simp [lp.single_apply, Pi.single_eq_of_ne hij.symm]
    · intro hnot; exact absurd hj hnot
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [lp.single_apply, Pi.single_eq_of_ne (fun heq : j = i ↦ hj (heq ▸ hi))]

private lemma fourBoxProj_idem (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    fourBoxProj (fourBoxProj u) = fourBoxProj u := by
  ext j; rw [fourBoxProj_apply, fourBoxProj_apply]; split_ifs <;> rfl

private lemma fourBoxProj_sub_self (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    fourBoxProj (u - fourBoxProj u) = 0 := by
  rw [map_sub, fourBoxProj_idem, sub_self]

private lemma norm_sq_fourBoxProj_add_compl (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖fourBoxProj u‖ ^ 2 + ‖u - fourBoxProj u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsum : ∀ w : lp (fun _ : ℤ ↦ ℝ) 2, Summable (fun i : ℤ ↦ (w i) ^ 2) := fun w ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.2
  have hnsq : ∀ w : lp (fun _ : ℤ ↦ ℝ) 2, ‖w‖ ^ 2 = ∑' i : ℤ, (w i) ^ 2 := fun w ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
  rw [hnsq, hnsq, hnsq, ← (hsum (fourBoxProj u)).tsum_add (hsum (u - fourBoxProj u))]
  congr 1; ext i; simp only [lp.coeFn_sub, Pi.sub_apply, fourBoxProj_apply]; split_ifs <;> ring

private lemma norm_fourBoxProj_le (u : lp (fun _ : ℤ ↦ ℝ) 2) : ‖fourBoxProj u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_fourBoxProj_add_compl u, sq_nonneg ‖u - fourBoxProj u‖,
    norm_nonneg (fourBoxProj u), norm_nonneg u]

private lemma norm_sub_fourBoxProj_le (u : lp (fun _ : ℤ ↦ ℝ) 2) : ‖u - fourBoxProj u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_fourBoxProj_add_compl u, sq_nonneg ‖fourBoxProj u‖,
    norm_nonneg (u - fourBoxProj u), norm_nonneg u]

/-- Exponential radial unit-ball clamping map
`(max 1 (exp (-t) * ‖w‖) / max 1 ‖w‖) • w` on `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def clampUnit (t : ℝ≥0) (w : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  (max 1 (Real.exp (-(t : ℝ)) * ‖w‖) / max 1 ‖w‖) • w

@[simp, grind =]
theorem clampUnit_apply (t : ℝ≥0) (w : lp (fun _ : ℤ ↦ ℝ) 2) :
    clampUnit t w = (max 1 (Real.exp (-(t : ℝ)) * ‖w‖) / max 1 ‖w‖) • w := rfl

private lemma clampUnit_of_norm_le_one (t : ℝ≥0) {w : lp (fun _ : ℤ ↦ ℝ) 2} (hw : ‖w‖ ≤ 1) :
    clampUnit t w = w := by
  have hexp : Real.exp (-(t : ℝ)) * ‖w‖ ≤ 1 := by
    have hexp1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    nlinarith [norm_nonneg w]
  rw [clampUnit_apply, max_eq_left hexp, max_eq_left hw, div_one, one_smul]

private lemma norm_clampUnit (t : ℝ≥0) (w : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖clampUnit t w‖ = if ‖w‖ ≤ 1 then ‖w‖ else max 1 (Real.exp (-(t : ℝ)) * ‖w‖) := by
  rw [clampUnit_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  split_ifs with hw
  · have hexp : Real.exp (-(t : ℝ)) * ‖w‖ ≤ 1 := by
      have hexp1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
      nlinarith [norm_nonneg w]
    rw [max_eq_left hexp, max_eq_left hw, div_one, one_mul]
  · rw [max_eq_right (not_le.mp hw).le, div_mul_cancel₀ _ (by linarith [not_le.mp hw])]

private lemma clampUnit_add (t s : ℝ≥0) (w : lp (fun _ : ℤ ↦ ℝ) 2) :
    clampUnit (t + s) w = clampUnit t (clampUnit s w) := by
  by_cases hw : ‖w‖ ≤ 1
  · rw [clampUnit_of_norm_le_one (t + s) hw, clampUnit_of_norm_le_one s hw,
      clampUnit_of_norm_le_one t hw]
  · have hw1 : 1 ≤ ‖w‖ := (not_le.mp hw).le
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
    have hws_norm : ‖clampUnit s w‖ = max 1 (Real.exp (-(s : ℝ)) * ‖w‖) := by
      rw [norm_clampUnit, ite_eq_right hw]
    have hws1 : 1 ≤ ‖clampUnit s w‖ := hws_norm ▸ le_max_left _ _
    have hws_pos : 0 < max 1 (Real.exp (-(s : ℝ)) * ‖w‖) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmax : max 1 (Real.exp (-(t : ℝ)) * max 1 (Real.exp (-(s : ℝ)) * ‖w‖)) =
        max 1 (Real.exp (-((t + s : ℝ≥0) : ℝ)) * ‖w‖) := by
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← max_assoc,
        max_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)), ← mul_assoc,
        ← Real.exp_add, NNReal.coe_add, neg_add]
    rw [clampUnit_apply (t + s), clampUnit_apply t, max_eq_right hw1, max_eq_right hws1, hws_norm,
      clampUnit_apply s, max_eq_right hw1, smul_smul, hmax]
    congr 1; field_simp [hw_pos.ne', hws_pos.ne']

private lemma continuous_clampUnit_uncurry :
    Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ clampUnit p.1 p.2) := by
  have hnum : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦
      max (1 : ℝ) (Real.exp (-(p.1 : ℝ)) * ‖p.2‖)) :=
    continuous_const.max ((Real.continuous_exp.comp
      (NNReal.continuous_coe.comp continuous_fst).neg).mul continuous_snd.norm)
  have hden : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ max (1 : ℝ) ‖p.2‖) :=
    continuous_const.max continuous_snd.norm
  exact (hnum.div hden fun p ↦ (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖p.2‖)).ne').smul
    continuous_snd

/-- Exponential finite-time radial extinction map
`if ‖v‖ = 0 then 0 else (max 0 (exp (-t) * (‖v‖ + 1) - 1) / ‖v‖) • v` solving `dr/dt = -r - 1` on
`r > 0` in `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def shrinkExp (t : ℝ≥0) (v : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  if ‖v‖ = 0 then 0 else (max 0 (Real.exp (-(t : ℝ)) * (‖v‖ + 1) - 1) / ‖v‖) • v

@[simp, grind =]
theorem shrinkExp_apply (t : ℝ≥0) (v : lp (fun _ : ℤ ↦ ℝ) 2) :
    shrinkExp t v =
      if ‖v‖ = 0 then 0 else (max 0 (Real.exp (-(t : ℝ)) * (‖v‖ + 1) - 1) / ‖v‖) • v := rfl

private lemma norm_shrinkExp (t : ℝ≥0) (v : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖shrinkExp t v‖ = max 0 (Real.exp (-(t : ℝ)) * (‖v‖ + 1) - 1) := by
  rw [shrinkExp_apply]
  split_ifs with hv
  · have hexp1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    rw [hv, norm_zero, zero_add, mul_one, max_eq_left (by linarith)]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv]

private lemma shrinkExp_eq_zero_of_le (t : ℝ≥0) {v : lp (fun _ : ℤ ↦ ℝ) 2}
    (hle : Real.exp (-(t : ℝ)) * (‖v‖ + 1) ≤ 1) : shrinkExp t v = 0 := by
  rw [← norm_eq_zero, norm_shrinkExp]; exact max_eq_left (by linarith)

private lemma shrinkExp_add (t s : ℝ≥0) (v : lp (fun _ : ℤ ↦ ℝ) 2) :
    shrinkExp (t + s) v = shrinkExp t (shrinkExp s v) := by
  by_cases hle : Real.exp (-((t + s : ℝ≥0) : ℝ)) * (‖v‖ + 1) ≤ 1
  · rw [shrinkExp_eq_zero_of_le (t + s) hle]; symm; refine shrinkExp_eq_zero_of_le t ?_
    rw [norm_shrinkExp]
    have h1 : Real.exp (-(t : ℝ)) * (0 + 1) ≤ 1 := by
      rw [zero_add, mul_one]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    have h2 : Real.exp (-(t : ℝ)) * ((Real.exp (-(s : ℝ)) * (‖v‖ + 1) - 1) + 1) ≤ 1 := by
      have heq : -(t : ℝ) + -(s : ℝ) = -((t + s : ℝ≥0) : ℝ) := by rw [NNReal.coe_add]; ring
      rwa [sub_add_cancel, ← mul_assoc, ← Real.exp_add, heq]
    rcases le_total 0 (Real.exp (-(s : ℝ)) * (‖v‖ + 1) - 1) with hpos | hneg <;>
      [rwa [max_eq_right hpos]; rwa [max_eq_left hneg]]
  · have hgt : 1 < Real.exp (-((t + s : ℝ≥0) : ℝ)) * (‖v‖ + 1) := not_le.mp hle
    have hexp_t_le : Real.exp (-(t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    have hexp_ts_le : Real.exp (-((t + s : ℝ≥0) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (t + s).coe_nonneg)
    have hv_pos : 0 < ‖v‖ := by nlinarith [Real.exp_pos (-((t + s : ℝ≥0) : ℝ))]
    have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
    have hgs_gt : 1 < Real.exp (-(s : ℝ)) * (‖v‖ + 1) := by
      by_contra h_le_s; push Not at h_le_s
      have hprod : Real.exp (-(t : ℝ)) * (Real.exp (-(s : ℝ)) * (‖v‖ + 1)) ≤ 1 :=
        (mul_le_of_le_one_right (Real.exp_pos _).le h_le_s).trans hexp_t_le
      have h_eq : Real.exp (-((t + s : ℝ≥0) : ℝ)) * (‖v‖ + 1) =
          Real.exp (-(t : ℝ)) * (Real.exp (-(s : ℝ)) * (‖v‖ + 1)) := by
        rw [← mul_assoc, ← Real.exp_add, NNReal.coe_add, neg_add]
      linarith
    have hvs_pos : 0 < Real.exp (-(s : ℝ)) * (‖v‖ + 1) - 1 := by linarith
    have hvs_norm : ‖shrinkExp s v‖ = Real.exp (-(s : ℝ)) * (‖v‖ + 1) - 1 := by
      rw [norm_shrinkExp, max_eq_right hvs_pos.le]
    have hvs_ne : ‖shrinkExp s v‖ ≠ 0 := (hvs_norm ▸ hvs_pos).ne'
    have hvt_pos : 0 ≤ Real.exp (-((t + s : ℝ≥0) : ℝ)) * (‖v‖ + 1) - 1 := by linarith
    have hvst_eq : Real.exp (-(t : ℝ)) * ((Real.exp (-(s : ℝ)) * (‖v‖ + 1) - 1) + 1) - 1 =
        Real.exp (-((t + s : ℝ≥0) : ℝ)) * (‖v‖ + 1) - 1 := by
      rw [sub_add_cancel, ← mul_assoc, ← Real.exp_add, NNReal.coe_add, neg_add]
    rw [shrinkExp_apply (t + s), ite_eq_right hv_ne, max_eq_right hvt_pos,
      shrinkExp_apply t, ite_eq_right hvs_ne, hvs_norm, hvst_eq, max_eq_right hvt_pos,
      shrinkExp_apply s, ite_eq_right hv_ne, max_eq_right hvs_pos.le, smul_smul]
    congr 1
    rw [div_mul_div_comm, mul_comm (Real.exp (-(s : ℝ)) * (‖v‖ + 1) - 1) ‖v‖,
      mul_div_mul_right _ _ hvs_pos.ne']

private lemma continuous_shrinkExp_uncurry :
    Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ shrinkExp p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, v₀⟩
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    have h0 : shrinkExp t₀ (0 : lp (fun _ : ℤ ↦ ℝ) 2) = 0 := by simp [shrinkExp_apply]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (by simpa using continuous_snd.norm.tendsto (t₀, (0 : lp (fun _ : ℤ ↦ ℝ) 2)))
    rw [norm_shrinkExp]
    have hexp_le : Real.exp (-(p.1 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.1.coe_nonneg)
    exact max_le (norm_nonneg p.2) (by nlinarith [norm_nonneg p.2])
  · have hopen : IsOpen {p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 | p.2 ≠ 0} :=
      isOpen_compl_singleton.preimage continuous_snd
    have hcont_on : ContinuousOn (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦
        (max 0 (Real.exp (-(p.1 : ℝ)) * (‖p.2‖ + 1) - 1) / ‖p.2‖) • p.2) {p | p.2 ≠ 0} := by
      have hnum : ContinuousOn (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦
          max 0 (Real.exp (-(p.1 : ℝ)) * (‖p.2‖ + 1) - 1)) {p | p.2 ≠ 0} :=
        (continuous_const.max (((Real.continuous_exp.comp
          (NNReal.continuous_coe.comp continuous_fst).neg).mul
          (continuous_snd.norm.add continuous_const)).sub continuous_const)).continuousOn
      exact (hnum.div continuous_snd.norm.continuousOn fun p hp ↦ norm_ne_zero_iff.mpr hp).smul
        continuous_snd.continuousOn
    refine (hcont_on.congr fun p hp ↦ ?_).continuousAt (hopen.mem_nhds hv₀)
    rw [shrinkExp_apply, ite_eq_right (norm_ne_zero_iff.mpr hp)]

/-- Continuous cocycle on `ℓ²(ℤ, ℝ)` that clamps `ran fourBoxProj` radially onto its closed unit
ball while driving `ker fourBoxProj` to `0` in finite time for every tempered initial family. -/
@[expose] noncomputable def fourDimCounterCocycle (t : ℝ≥0) (_τ : ℝ) (_ω : ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  clampUnit t (fourBoxProj u) + shrinkExp t (u - fourBoxProj u)

@[simp, grind =]
theorem fourDimCounterCocycle_apply (t : ℝ≥0) (τ ω : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    fourDimCounterCocycle t τ ω u =
      clampUnit t (fourBoxProj u) + shrinkExp t (u - fourBoxProj u) := rfl

private lemma two_le_exp_of_one_le {t : ℝ≥0} (ht : (1 : ℝ≥0) ≤ t) : (2 : ℝ) ≤ Real.exp (t : ℝ) :=
  (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1 : (2 : ℝ) ≤ Real.exp 1).trans
    (Real.exp_le_exp.mpr (by exact_mod_cast ht))

private lemma fourDimCounterCocycle_eq_proj_of_norm_le_one {t : ℝ≥0} (ht : (1 : ℝ≥0) ≤ t)
    (τ ω : ℝ) {u : lp (fun _ : ℤ ↦ ℝ) 2} (hu : ‖u‖ ≤ 1) :
    fourDimCounterCocycle t τ ω u = fourBoxProj u := by
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (t : ℝ) := two_le_exp_of_one_le ht
  have hsh_le1 : Real.exp (-(t : ℝ)) * (‖u - fourBoxProj u‖ + 1) ≤ 1 := by
    have hrem_le : ‖u - fourBoxProj u‖ ≤ 1 := (norm_sub_fourBoxProj_le u).trans hu
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; linarith
  rw [fourDimCounterCocycle_apply, clampUnit_of_norm_le_one t ((norm_fourBoxProj_le u).trans hu),
    shrinkExp_eq_zero_of_le t hsh_le1, add_zero]

private lemma continuous_fourDimCounterCocycle_pair :
    Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ fourDimCounterCocycle p.1 0 0 p.2) := by
  have hp1 : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ (p.1, fourBoxProj p.2)) :=
    continuous_fst.prodMk (fourBoxProj.continuous.comp continuous_snd)
  have hp2 : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ (p.1, p.2 - fourBoxProj p.2)) :=
    continuous_fst.prodMk (continuous_snd.sub (fourBoxProj.continuous.comp continuous_snd))
  exact (continuous_clampUnit_uncurry.comp hp1).add (continuous_shrinkExp_uncurry.comp hp2)

private lemma continuous_fourDimCounterCocycle_fiber (t : ℝ≥0) (τ ω : ℝ) :
    Continuous (fourDimCounterCocycle t τ ω) := by
  have hpair : Continuous (fun u : lp (fun _ : ℤ ↦ ℝ) 2 ↦ (t, u)) :=
    continuous_const.prodMk continuous_id
  exact continuous_fourDimCounterCocycle_pair.comp hpair

private lemma map_add_fourDimCounterCocycle (t s : ℝ≥0) (τ ω : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    fourDimCounterCocycle (t + s) τ ω u =
      fourDimCounterCocycle t (detShift (s : ℝ) τ) ω (fourDimCounterCocycle s τ ω u) := by
  have hproj_cl : fourBoxProj (clampUnit s (fourBoxProj u)) = clampUnit s (fourBoxProj u) := by
    rw [clampUnit_apply, map_smul, fourBoxProj_idem]
  have hproj_sh : fourBoxProj (shrinkExp s (u - fourBoxProj u)) = 0 := by
    rw [shrinkExp_apply]; split_ifs with hv
    · simp
    · rw [map_smul, fourBoxProj_sub_self, smul_zero]
  have hproj_sum : fourBoxProj (fourDimCounterCocycle s τ ω u) = clampUnit s (fourBoxProj u) := by
    rw [fourDimCounterCocycle_apply, map_add, hproj_cl, hproj_sh, add_zero]
  have hrem_sum : fourDimCounterCocycle s τ ω u - clampUnit s (fourBoxProj u) =
      shrinkExp s (u - fourBoxProj u) := by
    rw [fourDimCounterCocycle_apply, add_sub_cancel_left]
  rw [fourDimCounterCocycle_apply (t + s), fourDimCounterCocycle_apply t, hproj_sum, hrem_sum,
    clampUnit_add, shrinkExp_add]

private lemma isContinuousCocycle_fourDimCounterCocycle :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Dynamics.IsContinuousCocycle detShift (fun (_ ω : ℝ) ↦ ω) fourDimCounterCocycle := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  rw [Dynamics.isContinuousCocycle_iff]
  refine ⟨fun _ ↦ ?_, fun _ _ u ↦ ?_, map_add_fourDimCounterCocycle,
    continuous_fourDimCounterCocycle_fiber⟩
  · have hproj_cont : Continuous (fun p : ℝ≥0 × ℝ × lp (fun _ : ℤ ↦ ℝ) 2 ↦ (p.1, p.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (continuous_fourDimCounterCocycle_pair.comp hproj_cont).measurable
  · have hcl0 : clampUnit 0 (fourBoxProj u) = fourBoxProj u := by
      rw [clampUnit_apply, NNReal.coe_zero, neg_zero, Real.exp_zero, one_mul,
        div_self (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).ne', one_smul]
    have hsh0 : shrinkExp 0 (u - fourBoxProj u) = u - fourBoxProj u := by
      rw [shrinkExp_apply]; split_ifs with hv
      · exact (norm_eq_zero.mp hv).symm
      · rw [NNReal.coe_zero, neg_zero, Real.exp_zero, one_mul, add_sub_cancel_right,
          max_eq_right (norm_nonneg _), div_self hv, one_smul]
    rw [fourDimCounterCocycle_apply, hcl0, hsh0, add_sub_cancel]

private lemma isPullbackAbsorbing_fourDimCounterCocycle :
    Dynamics.IsPullbackAbsorbing detShift (fun (_ ω : ℝ) ↦ ω) fourDimCounterCocycle
      (Dynamics.temperedUniverse detShift (fun (_ ω : ℝ) ↦ ω))
      (fun _ _ ↦ Metric.closedBall 0 1) := by
  rw [Dynamics.isPullbackAbsorbing_iff]
  refine ⟨Dynamics.const_closedBall_mem_temperedUniverse zero_le_one, fun τ ω B hB ↦ ?_⟩
  obtain ⟨_, hB_bdd, hB_temp⟩ := Dynamics.mem_temperedUniverse_iff.mp hB
  obtain ⟨T, hT⟩ := eventually_atTop.mp (((hB_temp 2 (by norm_num) τ ω).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht _ ⟨u, hu, h_eq⟩ ↦ ?_⟩
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (t : ℝ) := two_le_exp_of_one_le ((le_max_right T 1).trans ht)
  have hexp_neg_le_half : Real.exp (-(t : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  let R : ℝ := Dynamics.familyNorm B (detShift (-(t : ℝ)) τ) ω
  have hsq : (Real.exp (-(t : ℝ)) * R) ^ 2 ≤ 1 / 4 := by
    have hid : (Real.exp (-(t : ℝ)) * R) ^ 2 = Real.exp (-2 * (t : ℝ)) * R ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * -(t : ℝ) = -2 * (t : ℝ) by push_cast; ring]
    exact hid ▸ hT t ((le_max_left T 1).trans ht)
  have hexp_u_le : Real.exp (-(t : ℝ)) * ‖u‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Dynamics.norm_le_familyNorm (hB_bdd _ _) hu)
      (Real.exp_pos _).le).trans (by nlinarith)
  have hsh_zero : shrinkExp t (u - fourBoxProj u) = 0 := by
    refine shrinkExp_eq_zero_of_le t ?_
    have h1 : Real.exp (-(t : ℝ)) * ‖u - fourBoxProj u‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (norm_sub_fourBoxProj_le u) (Real.exp_pos _).le).trans hexp_u_le
    linarith
  rw [← h_eq, Metric.mem_closedBall, dist_zero_right, fourDimCounterCocycle_apply, hsh_zero,
    add_zero, norm_clampUnit]
  split_ifs with hw
  · exact hw
  · exact max_le le_rfl (((mul_le_mul_of_nonneg_left (norm_fourBoxProj_le u)
      (Real.exp_pos _).le).trans hexp_u_le).trans (by norm_num))

private lemma isAsymptoticallyNullOn_fourDimCounterCocycle :
    Dynamics.IsAsymptoticallyNullOn detShift (fun (_ ω : ℝ) ↦ ω) fourDimCounterCocycle
      (fun _ _ ↦ Metric.closedBall 0 1) := by
  rw [Dynamics.isAsymptoticallyNullOn_iff]; intro τ ω ε hε; refine ⟨1, 4, fun t ht u hu ↦ ?_⟩
  have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  rw [fourDimCounterCocycle_eq_proj_of_norm_le_one ht _ _ hu_norm]
  have hdec := Dynamics.sum_Icc_sq_add_tailSqEnergy 4 (fourBoxProj u)
  have hnsq : ‖fourBoxProj u‖ ^ 2 = ∑ i ∈ Finset.Icc (-(4 : ℕ) : ℤ) (4 : ℕ),
      (fourBoxProj u i) ^ 2 := by
    have hns : ‖fourBoxProj u‖ ^ 2 = ∑' i : ℤ, (fourBoxProj u i) ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (fourBoxProj u)
    rw [hns]
    refine tsum_eq_sum fun i hi ↦ ?_
    have hnot : i ∉ ({1, 2, 3, 4} : Finset ℤ) := by
      intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> exact hi (by decide)
    rw [fourBoxProj_apply, ite_eq_right hnot, zero_pow two_ne_zero]
  linarith

private lemma no_three_ball_cover_four_unit_ball :
    ¬ Metric.kolmogorovEpsilonEntropy 1
        {u : lp (fun _ : ℤ ↦ ℝ) 2 | fourBoxProj u = u ∧ ‖u‖ ≤ 1} ≤
      ENNReal.ofReal (Real.log 3) := by
  classical
  let S : Set (lp (fun _ : ℤ ↦ ℝ) 2) := {u | fourBoxProj u = u ∧ ‖u‖ ≤ 1}
  intro hent; rw [Metric.kolmogorovEpsilonEntropy_def] at hent
  split_ifs at hent with htop
  · exact absurd (top_le_iff.mp hent) ENNReal.ofReal_ne_top
  · let n : ℕ := (Metric.epsilonCoverNumber 1 S).toNat
    have hcoe : (n : ℕ∞) = Metric.epsilonCoverNumber 1 S := ENat.natCast_toNat htop
    have hn1 : 1 ≤ n := by exact_mod_cast hcoe.symm ▸ Metric.one_le_epsilonCoverNumber 1 S
    have hlog_le : Real.log (n : ℝ) ≤ Real.log 3 :=
      (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by norm_num))).mp hent
    have hn3 : n ≤ 3 := by
      exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hn1) (by norm_num)).mp hlog_le
    have hex_cov : ∃ m : ℕ, m ≤ 3 ∧ ∃ c : Fin m → lp (fun _ : ℤ ↦ ℝ) 2,
        S ⊆ ⋃ i, Metric.ball (c i) 1 := by
      by_contra hno; push Not at hno
      have hge4 : (4 : ℕ∞) ≤ Metric.epsilonCoverNumber 1 S := by
        rw [Metric.epsilonCoverNumber_def]; refine le_iInf₂ fun m ⟨_, c, hcov⟩ ↦ ?_
        by_contra hlt; push Not at hlt
        have hm4 : m < 4 := by exact_mod_cast hlt
        exact hno m (by omega) c hcov
      have hn4 : 4 ≤ n := by exact_mod_cast hcoe ▸ hge4
      omega
    obtain ⟨m, hm3, c, hcov⟩ := hex_cov
    let c3 : Fin 3 → lp (fun _ : ℤ ↦ ℝ) 2 := fun r ↦ if hr : r.1 < m then c ⟨r.1, hr⟩ else 0
    let idx : Fin 4 ↪ ℤ :=
      ⟨fun k ↦ (k.1 : ℤ) + 1, fun k₁ k₂ h ↦
        Fin.ext (Int.ofNat_inj.mp (add_right_cancel h))⟩
    let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun x r ↦ ∑ k : Fin 4, x k * c3 r (idx k)
        map_add' := fun x y ↦ by ext r; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ by
          ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] }
    have hker_ne : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx_ne
    have hsum_pos : 0 < ∑ k : Fin 4, (x k) ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg (x k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    let s : ℝ := Real.sqrt (∑ k : Fin 4, (x k) ^ 2)
    let w : lp (fun _ : ℤ ↦ ℝ) 2 :=
      ∑ k : Fin 4, lp.single (E := fun _ : ℤ ↦ ℝ) 2 (idx k) (x k / s)
    have hw_apply_idx : ∀ k : Fin 4, w (idx k) = x k / s := fun k ↦ by
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [lp.single_apply]
      · intro k' _ hk'; simp [lp.single_apply, Pi.single_eq_of_ne (idx.injective.ne hk'.symm)]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    have hw_proj : fourBoxProj w = w := by
      ext j; rw [fourBoxProj_apply]; split_ifs with hj
      · rfl
      · symm; rw [lp.coeFn_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk_mem : idx k ∈ ({1, 2, 3, 4} : Finset ℤ) := by fin_cases k <;> decide
        simp [lp.single_apply, Pi.single_eq_of_ne (fun heq : j = idx k ↦ hj (heq ▸ hk_mem))]
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      have hmap : w = ∑ i ∈ Finset.univ.map idx,
          lp.single (E := fun _ : ℤ ↦ ℝ) 2 i
            (if hi : ∃ k : Fin 4, idx k = i then x hi.choose / s else 0) := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hex : ∃ k' : Fin 4, idx k' = idx k := ⟨k, rfl⟩
        rw [dite_eq_left hex, idx.injective hex.choose_spec]
      rw [hmap, lp.norm_sum_single_sq, Finset.sum_map]
      have hsq_sum : (∑ k : Fin 4,
          ‖(if hi : ∃ k' : Fin 4, idx k' = idx k then x hi.choose / s else 0)‖ ^ 2) =
          (∑ k : Fin 4, (x k) ^ 2) / s ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hex : ∃ k' : Fin 4, idx k' = idx k := ⟨k, rfl⟩
        rw [dite_eq_left hex, idx.injective hex.choose_spec, Real.norm_eq_abs, sq_abs, div_pow]
      rw [hsq_sum, Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
    have hw_mem : w ∈ S := ⟨hw_proj, by nlinarith [norm_nonneg w]⟩
    rcases mem_iUnion.mp (hcov hw_mem) with ⟨i, hi_ball⟩
    let r : Fin 3 := ⟨i.1, lt_of_lt_of_le i.2 hm3⟩
    have hc3_eq : c3 r = c i := dite_eq_left i.2
    have hdist_lt : dist w (c3 r) < 1 := hc3_eq.symm ▸ Metric.mem_ball.mp hi_ball
    have horth : ∑ k : Fin 4, w (idx k) * c3 r (idx k) = 0 := by
      have hLr : L x r = 0 := congr_fun (LinearMap.mem_ker.mp hx_ker) r
      have h_eq : (∑ k : Fin 4, w (idx k) * c3 r (idx k)) = L x r / s := by
        dsimp [L]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_apply_idx k]; ring
      rw [h_eq, hLr, zero_div]
    have hsum_w_sq : ∑ k : Fin 4, (w (idx k)) ^ 2 = 1 := by
      have h_eq : (∑ k : Fin 4, (w (idx k)) ^ 2) = (∑ k : Fin 4, (x k) ^ 2) / s ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_apply_idx k, div_pow]
      rw [h_eq, Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
    have hdist_ge : 1 ≤ dist w (c3 r) ^ 2 := by
      rw [dist_eq_norm]
      have hfin_le : ∑ j ∈ Finset.univ.map idx, ((w - c3 r) j) ^ 2 ≤ ‖w - c3 r‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (w - c3 r) (Finset.univ.map idx)
      rw [Finset.sum_map] at hfin_le
      have hexpand : (∑ k : Fin 4, ((w - c3 r) (idx k)) ^ 2) =
          (∑ k : Fin 4, (w (idx k)) ^ 2) - 2 * (∑ k : Fin 4, w (idx k) * c3 r (idx k)) +
            ∑ k : Fin 4, (c3 r (idx k)) ^ 2 := by
        simp only [lp.coeFn_sub, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (c3 r (idx k))]
    linarith [pow_lt_pow_left₀ hdist_lt dist_nonneg (by norm_num : 2 ≠ 0)]

private lemma entropy_bound_eval_zero_one :
    ENNReal.ofReal (((2 * (0 : ℕ) + 1 : ℝ)) * Real.log
      ((⌊2 * (1 : ℝ) * Real.sqrt (2 * (0 : ℕ) + 1) / (1 : ℝ)⌋₊ + 1 : ℕ) : ℝ)) =
      ENNReal.ofReal (Real.log 3) := by
  congr 1; norm_num

/-- **Counterexample to the Kolmogorov $\varepsilon$-entropy formula under unhalved $\varepsilon^2$
tail tolerance**: on `Ω₁ = ℝ` (`detShift`) and `Ω₂ = ℝ` with standard Gaussian probability measure
`P = ProbabilityTheory.gaussianReal 0 1` and stationary flow `θ₂ t ω = ω`, the cocycle
`fourDimCounterCocycle` and closed unit ball `K _ _ = Metric.closedBall 0 1` satisfy **every**
fiberwise hypothesis of Sections 3 and 4 (`IsContinuousCocycle`, `IsPullbackAbsorbing`,
`IsNullMeasurableRandomSet`, `IsAsymptoticallyNullOn`), and possess the unique pullback attractor
`A _ _ = {u | fourBoxProj u = u ∧ ‖u‖ ≤ 1}` with `familyNorm K 0 0 = 1`. At `ε = 1` and `I₀ = 0`,
the unhalved tail bound `tailSqEnergy 0 (fourDimCounterCocycle t (0 - t) ω u) ≤ 1 ^ 2` holds for
all `t ≥ 1` and `u ∈ K (0 - t) ω`, where the entropy formula evaluates to `ENNReal.ofReal (log 3)`,
yet `Metric.kolmogorovEpsilonEntropy 1 (A 0 0) > ENNReal.ofReal (log 3)`. -/
theorem entropy_formula_false_under_eps_sq_tail :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let θ₂ : ℝ → ℝ → ℝ := fun _ ω ↦ ω
    let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
    let K : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ Metric.closedBall 0 1
    let A : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2) :=
      fun _ _ ↦ {u | fourBoxProj u = u ∧ ‖u‖ ≤ 1}
    IsProbabilityMeasure P ∧
      Dynamics.IsMeasurableParametricFlow θ₂ P ∧
      Dynamics.IsContinuousCocycle detShift θ₂ fourDimCounterCocycle ∧
      Dynamics.IsPullbackAbsorbing detShift θ₂ fourDimCounterCocycle 𝒟 K ∧
      Dynamics.IsNullMeasurableRandomSet P K ∧
      Dynamics.IsAsymptoticallyNullOn detShift θ₂ fourDimCounterCocycle K ∧
      Dynamics.IsPullbackAttractor P detShift θ₂ fourDimCounterCocycle 𝒟 A ∧
      Dynamics.familyNorm K 0 0 = 1 ∧
      (∀ ⦃t : ℝ≥0⦄, (1 : ℝ≥0) ≤ t → ∀ u ∈ K (0 - (t : ℝ)) (θ₂ (-(t : ℝ)) 0),
        Dynamics.tailSqEnergy 0 (fourDimCounterCocycle t (0 - (t : ℝ)) (θ₂ (-(t : ℝ)) 0) u) ≤
          (1 : ℝ) ^ 2) ∧
      ENNReal.ofReal (((2 * (0 : ℕ) + 1 : ℝ)) * Real.log
        ((⌊2 * Dynamics.familyNorm K 0 0 * Real.sqrt (2 * (0 : ℕ) + 1) / (1 : ℝ)⌋₊ + 1 : ℕ) : ℝ)) <
        Metric.kolmogorovEpsilonEntropy 1 (A 0 0) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let θ₂ : ℝ → ℝ → ℝ := fun _ ω ↦ ω
  let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
  let K : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ Metric.closedBall 0 1
  let S : Set (lp (fun _ : ℤ ↦ ℝ) 2) := {u | fourBoxProj u = u ∧ ‖u‖ ≤ 1}
  let A : ℝ → ℝ → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ S
  have hθ₂ : Dynamics.IsMeasurableParametricFlow θ₂ P :=
    Dynamics.isMeasurableParametricFlow_iff.mpr
      ⟨Dynamics.isParametricFlow_id ℝ, measurable_snd, fun _ ↦ MeasurePreserving.id P⟩
  have hΦ := isContinuousCocycle_fourDimCounterCocycle
  have hK_abs := isPullbackAbsorbing_fourDimCounterCocycle
  have hK_meas := isNullMeasurable_const_closedUnitBall P
  have hK_null := isAsymptoticallyNullOn_fourDimCounterCocycle
  obtain ⟨hOmega_attr, _, hOmega_inter, _⟩ :=
    existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy hθ₂ hΦ hK_abs hK_meas hK_null
  have hOmega_eq_A : Dynamics.pullbackRandomOmegaLimit detShift θ₂ fourDimCounterCocycle K = A := by
    funext τ ω; rw [hOmega_inter τ ω 1]; refine Subset.antisymm ?_ ?_
    · have hS_closed : IsClosed S :=
        (isClosed_eq fourBoxProj.continuous continuous_id).inter
          (isClosed_le continuous_norm continuous_const)
      refine (iInter₂_subset (1 : ℝ≥0) le_rfl).trans (closure_minimal ?_ hS_closed)
      refine iUnion₂_subset fun t ht ↦ ?_; rintro _ ⟨u, hu, rfl⟩
      have hu_norm : ‖u‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
      rw [fourDimCounterCocycle_eq_proj_of_norm_le_one ht _ _ hu_norm]
      exact ⟨fourBoxProj_idem u, (norm_fourBoxProj_le u).trans hu_norm⟩
    · intro w ⟨hw_proj, hw_norm⟩
      refine mem_iInter₂.mpr fun s _ ↦ subset_closure (mem_iUnion₂.mpr ⟨s, le_rfl, w,
        by simpa [K, Metric.mem_closedBall, dist_zero_right] using hw_norm, ?_⟩)
      rw [fourDimCounterCocycle_apply, hw_proj, clampUnit_of_norm_le_one s hw_norm, sub_self,
        shrinkExp_apply, norm_zero, ite_eq_left rfl, add_zero]
  have hA_attr : Dynamics.IsPullbackAttractor P detShift θ₂ fourDimCounterCocycle 𝒟 A := by
    rwa [hOmega_eq_A] at hOmega_attr
  have h_r0 : Dynamics.familyNorm K 0 0 = 1 := by
    refine le_antisymm (Dynamics.familyNorm_closedBall_zero zero_le_one 0 0) ?_
    let e1 : lp (fun _ : ℤ ↦ ℝ) 2 := lp.single (E := fun _ : ℤ ↦ ℝ) 2 1 1
    have he1_norm : ‖e1‖ = 1 := by dsimp [e1]; rw [lp.norm_single (p := 2) (by norm_num)]; norm_num
    have he1_mem : e1 ∈ K 0 0 := by
      dsimp [K]; rw [Metric.mem_closedBall, dist_zero_right, he1_norm]
    exact he1_norm ▸ Dynamics.norm_le_familyNorm Metric.isBounded_closedBall he1_mem
  have h_tail0 : ∀ ⦃t : ℝ≥0⦄, (1 : ℝ≥0) ≤ t → ∀ u ∈ K (0 - (t : ℝ)) (θ₂ (-(t : ℝ)) 0),
      Dynamics.tailSqEnergy 0 (fourDimCounterCocycle t (0 - (t : ℝ)) (θ₂ (-(t : ℝ)) 0) u) ≤
        (1 : ℝ) ^ 2 := fun t ht u hu ↦ by
    have hu_norm : ‖u‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
    rw [fourDimCounterCocycle_eq_proj_of_norm_le_one ht _ _ hu_norm]
    have hp_le : ‖fourBoxProj u‖ ≤ 1 := (norm_fourBoxProj_le u).trans hu_norm
    exact (Dynamics.tailSqEnergy_le_norm_sq 0 (fourBoxProj u)).trans
      (by nlinarith [norm_nonneg (fourBoxProj u)])
  have h_gt : ENNReal.ofReal (((2 * (0 : ℕ) + 1 : ℝ)) * Real.log
      ((⌊2 * Dynamics.familyNorm K 0 0 * Real.sqrt (2 * (0 : ℕ) + 1) / (1 : ℝ)⌋₊ + 1 : ℕ) : ℝ)) <
      Metric.kolmogorovEpsilonEntropy 1 (A 0 0) := by
    rw [h_r0, entropy_bound_eval_zero_one]
    exact not_le.mp no_three_ball_cover_four_unit_ball
  exact ⟨inferInstance, hθ₂, hΦ, hK_abs, hK_meas, hK_null, hA_attr, h_r0, h_tail0, h_gt⟩

end DiscrepancyCounterexamples

end Papers.arxiv_1404_0488
