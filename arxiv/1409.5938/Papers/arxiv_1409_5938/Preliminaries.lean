module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, Yangrong Li, Jia Li, "A random
   attractor for stochastic porous media equations on infinite lattices", arXiv:1409.5938v2,
   https://arxiv.org/abs/1409.5938. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.InfiniteDimensional.RandomAttractor
public import Papers.arxiv_1409_5938.LatticeOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Random Dynamical Systems and Random Attractor Preliminaries

Paper-specific instantiation and verification of Section 2 of `arXiv:1409.5938v2` on canonical
`PaperLib.Dynamics.InfiniteDimensional` carriers, covering continuous RDS, random sets,
tempered random sets and random variables, absorbing sets, global random attractors, the
Bates–Lisei–Lu existence theorem (Proposition 2.5), the Han–Shen–Zhou `ℓ²`
random asymptotic nullity criterion (Proposition 2.6), and a compiling
counterexample for the literal `sup_{t ∈ ℝ}` quantifier in Definition 2.2(iv), under standard
Lean axioms.

## Main declarations

* `isContinuousRDS_iff_paper`: equivalence with the measurable/continuous/cocycle axioms of
  Definition 2.1.
* `isTemperedRandomSet_iff_radius`: characterization of tempered random sets via
  `realSetNormRadius` (`d(B)`).
* `isGlobalRandomAttractor_iff_hausdorffSemidist`: equivalence with the Hausdorff semi-metric
  attraction definition of Definition 2.4 for nonempty absorbing/compact attractors.
* `prop_2_5_attractor`, `prop_2_5_attractor_strict`: Bates–Lisei–Lu existence and `μ`-a.e.
  uniqueness theorem (Proposition 2.5).
* `prop_2_6_condition`, `prop_2_6_condition_strict`: Han–Shen–Zhou `ℓ²(ℤ, ℝ)` global random
  attractor theorem via random asymptotic nullity (Proposition 2.6).
* `errata_def_tempered_rv_bound_t`: counterexample showing that the literal
  `lim_{t → +∞} sup_{t ∈ ℝ} e^{-γ t} r(θ_{-t} ω) = 0` wording in Definition 2.2(iv) fails even
  for the constant random variable `r ≡ 1`.

## Source correspondence

* Definitions 2.1–2.4 (`Porous_Media_lattice_v2-arxiv.tex`, lines 239–323).
* Proposition 2.5 (`Porous_Media_lattice_v2-arxiv.tex`, lines 326–340).
* Proposition 2.6 and Eq. (2.1) (`Porous_Media_lattice_v2-arxiv.tex`,
  lines 347–372).

## Formalization Notes

* In Definition 2.2(iv), the printed formula
  `lim_{t → +∞} sup_{t ∈ ℝ} e^{-γ t} r(θ_{-t} ω) = 0` binds `t` inside
  `sup_{t ∈ ℝ}` (`errata_def_tempered_rv_bound_t`).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1409_5938

section Section2Preliminaries

variable {Ω H : Type*} [MeasurableSpace Ω]

/-- Equivalence between `Dynamics.Random.IsContinuousRDS` and the explicit Definition 2.1 axioms
(measurability, spatial continuity, identity at `t = 0`, and the cocycle property). -/
theorem isContinuousRDS_iff_paper [TopologicalSpace H] [MeasurableSpace H]
    (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) :
    Dynamics.Random.IsContinuousRDS θ φ ↔
      Measurable (fun p : ℝ≥0 × Ω × H ↦ φ p.1 p.2.1 p.2.2) ∧
        (∀ (t : ℝ≥0) (ω : Ω), Continuous (φ t ω)) ∧
        (∀ (ω : Ω) (x : H), φ 0 ω x = x) ∧
        (∀ (s t : ℝ≥0) (ω : Ω) (x : H),
          φ (s + t) ω x = φ t (θ (s : ℝ) ω) (φ s ω x)) :=
  Dynamics.Random.isContinuousRDS_iff

/-- Characterization of a tempered random set `B : Ω → Set H` in terms of measurability of
distances, boundedness, and subexponential decay of `d(B(θ_{-t} ω)) = realSetNormRadius`. -/
theorem isTemperedRandomSet_iff_radius [SeminormedAddCommGroup H]
    (θ : ℝ → Ω → Ω) (μ : Measure Ω) (B : Ω → Set H) :
    Dynamics.Random.IsTemperedRandomSet θ μ B ↔
      (∀ x : H, Measurable fun ω ↦ Metric.infEDist x (B ω)) ∧
        (∃ (x₀ : H) (r : Ω → ℝ), Measurable r ∧ (∀ ω, 0 < r ω) ∧
          ∀ ω, B ω ⊆ Metric.closedBall x₀ (r ω)) ∧
        ∀ᵐ ω ∂μ, ∀ γ : ℝ, 0 < γ →
          Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * Dynamics.Random.realSetNormRadius (B (θ (-t) ω)))
            atTop (𝓝 0) := by
  simp only [Dynamics.Random.isTemperedRandomSet_iff, Dynamics.Random.isRandomSet_iff,
    Dynamics.Random.isBoundedRandomSet_iff]

/-- Equivalence between `IsGlobalRandomAttractor` and the Hausdorff semi-metric pullback
attraction criterion when `A ω` is a.e. nonempty and tempered images remain bounded. -/
theorem isGlobalRandomAttractor_iff_hausdorffSemidist
    [NormedAddCommGroup H]
    (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H) {A : Ω → Set H}
    (hA_ne : ∀ᵐ ω ∂μ, (A ω).Nonempty)
    (hbdd : ∀ B : Ω → Set H, Dynamics.Random.IsTemperedRandomSet θ μ B →
      ∀ᵐ ω ∂μ, ∀ᶠ t : ℝ in atTop,
        Bornology.IsBounded (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω))) :
    Dynamics.Random.IsGlobalRandomAttractor θ μ φ A ↔
      Dynamics.Random.IsAECompactRandomSet A μ ∧
        (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
        ∀ B : Ω → Set H, Dynamics.Random.IsTemperedRandomSet θ μ B →
          ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ ↦ Metric.hausdorffSemidist
            (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω)) atTop (𝓝 0) := by
  rw [Dynamics.Random.isGlobalRandomAttractor_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun B hB ↦ ?_
  exact Dynamics.Random.pullbackAttractsRandom_iff_tendsto_hausdorffSemidist hA_ne (hbdd B hB)

/-- **Bates–Lisei–Lu random attractor existence and uniqueness theorem** (Proposition 2.5):
on a separable Banach Borel space `H` (in particular, a separable Hilbert
space), if `K` is a closed pullback-absorbing set for a continuous RDS `φ` over a metric dynamical
system `(θ, μ)` and `K` is pullback asymptotically compact `μ`-a.e., then `φ` admits a unique (up
to `μ`-null sets) global random attractor, equal `μ`-a.e. to `randomOmegaLimit θ φ K`. -/
theorem prop_2_5_attractor [NormedAddCommGroup H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    (hmds : Dynamics.Random.IsMetricDynamicalSystem θ μ)
    (hφ : Dynamics.Random.IsContinuousRDS θ φ)
    {K : Ω → Set H} (hK_abs : Dynamics.Random.IsPullbackAbsorbing θ μ φ K)
    (hK_closed : ∀ ω, IsClosed (K ω))
    (hK_ac : ∀ᵐ ω ∂μ, Dynamics.Random.IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    ∃ A : Ω → Set H,
      Dynamics.Random.IsStrictGlobalRandomAttractor θ μ φ A ∧
        Dynamics.Random.IsGlobalRandomAttractor θ μ φ A ∧
        A =ᵐ[μ] Dynamics.Random.randomOmegaLimit θ φ K ∧
        ∀ A' : Ω → Set H, Dynamics.Random.IsGlobalRandomAttractor θ μ φ A' → A' =ᵐ[μ] A :=
  Dynamics.Random.exists_isGlobalRandomAttractor_of_asymptoticallyCompact
    hmds hφ hK_abs hK_closed hK_ac

/-- Strict pointwise version of Proposition 2.5: when `K` is nonempty everywhere, absorbs itself
everywhere, and is pullback asymptotically compact everywhere, `randomOmegaLimit θ φ K` itself
is a strict global random attractor (compact and strictly invariant for every `ω : Ω`). -/
theorem prop_2_5_attractor_strict [NormedAddCommGroup H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    (hmds : Dynamics.Random.IsMetricDynamicalSystem θ μ)
    (hφ : Dynamics.Random.IsContinuousRDS θ φ)
    {K : Ω → Set H} (hK_abs : Dynamics.Random.IsPullbackAbsorbing θ μ φ K)
    (hK_closed : ∀ ω, IsClosed (K ω)) (hK_ne : ∀ ω, (K ω).Nonempty)
    (hK_self : ∀ ω, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ K ω)
    (hK_ac : ∀ ω, Dynamics.Random.IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    Dynamics.Random.IsStrictGlobalRandomAttractor θ μ φ
        (Dynamics.Random.randomOmegaLimit θ φ K) ∧
      ∀ A' : Ω → Set H, Dynamics.Random.IsGlobalRandomAttractor θ μ φ A' →
        A' =ᵐ[μ] Dynamics.Random.randomOmegaLimit θ φ K := by
  have h_strict := Dynamics.Random.isStrictGlobalRandomAttractor_randomOmegaLimit
    hmds.isMeasurableFlow hmds.isFamilyMeasurePreserving hφ hK_abs hK_closed hK_ne hK_self hK_ac
  refine ⟨h_strict, fun A' hA' ↦ ?_⟩
  exact hA'.ae_eq hmds hφ h_strict.isGlobalRandomAttractor

/-- **Han–Shen–Zhou `ℓ²` random attractor theorem** (Proposition 2.6): if
`K` is a pullback-absorbing random set in `L2Z = ℓ²(ℤ, ℝ)` for a continuous RDS `φ` over `(θ, μ)`
and `φ` is random asymptotically null on `K`, then `φ` has a unique (up to `μ`-null sets) global
random attractor, equal `μ`-a.e. to `randomOmegaLimit θ φ K`. -/
theorem prop_2_6_condition {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → L2Z → L2Z}
    (hmds : Dynamics.Random.IsMetricDynamicalSystem θ μ)
    (hφ : let : MeasurableSpace L2Z := borel L2Z
      Dynamics.Random.IsContinuousRDS θ φ)
    {K : Ω → Set L2Z}
    (hK_abs : let : MeasurableSpace L2Z := borel L2Z
      Dynamics.Random.IsPullbackAbsorbing θ μ φ K)
    (hK_null : Dynamics.Random.IsRandomAsymptoticallyNull θ μ φ K) :
    let : MeasurableSpace L2Z := borel L2Z
    ∃ A : Ω → Set L2Z,
      Dynamics.Random.IsStrictGlobalRandomAttractor θ μ φ A ∧
        Dynamics.Random.IsGlobalRandomAttractor θ μ φ A ∧
        A =ᵐ[μ] Dynamics.Random.randomOmegaLimit θ φ K ∧
        ∀ A' : Ω → Set L2Z, Dynamics.Random.IsGlobalRandomAttractor θ μ φ A' → A' =ᵐ[μ] A := by
  let : MeasurableSpace L2Z := borel L2Z
  exact Dynamics.Random.exists_isGlobalRandomAttractor_lp_of_asymptoticallyNull
    hmds hφ hK_abs hK_null

/-- Strict pointwise version of Proposition 2.6 in `L2Z`: when `K` is nonempty everywhere, absorbs
itself into `closure (K ω)` everywhere, and satisfies `IsRandomAsymptoticallyNullAt` everywhere,
`randomOmegaLimit θ φ K` itself is the unique strict global random attractor. -/
theorem prop_2_6_condition_strict {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → L2Z → L2Z}
    (hmds : Dynamics.Random.IsMetricDynamicalSystem θ μ)
    (hφ : let : MeasurableSpace L2Z := borel L2Z
      Dynamics.Random.IsContinuousRDS θ φ)
    {K : Ω → Set L2Z}
    (hK_abs : let : MeasurableSpace L2Z := borel L2Z
      Dynamics.Random.IsPullbackAbsorbing θ μ φ K)
    (hK_ne : ∀ ω, (K ω).Nonempty)
    (hK_self : ∀ ω, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ closure (K ω))
    (hK_null : ∀ ω, Dynamics.Random.IsRandomAsymptoticallyNullAt θ φ K ω) :
    let : MeasurableSpace L2Z := borel L2Z
    Dynamics.Random.IsStrictGlobalRandomAttractor θ μ φ
        (Dynamics.Random.randomOmegaLimit θ φ K) ∧
      ∀ A' : Ω → Set L2Z, Dynamics.Random.IsGlobalRandomAttractor θ μ φ A' →
        A' =ᵐ[μ] Dynamics.Random.randomOmegaLimit θ φ K := by
  let : MeasurableSpace L2Z := borel L2Z
  have : BorelSpace L2Z := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace L2Z :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h_strict := Dynamics.Random.isStrictGlobalRandomAttractor_randomOmegaLimit_lp
    hmds.isMeasurableFlow hmds.isFamilyMeasurePreserving hφ hK_abs hK_ne hK_self hK_null
  refine ⟨h_strict, fun A' hA' ↦ ?_⟩
  exact hA'.ae_eq hmds hφ h_strict.isGlobalRandomAttractor

end Section2Preliminaries

section Errata

/-- Counterexample refuting the literal `lim_{t → +∞} sup_{t ∈ ℝ} e^{-γ t} r(θ_{-t} ω) = 0`
wording of Definition 2.2(iv) on the constant random variable `r ≡ 1`: the true temperedness
predicate `IsTemperedRV` holds, whereas the `s ∈ ℝ` supremum is unbounded above and even the
`s ≥ 0` supremum equals `1` and fails to tend to `0`. -/
theorem errata_def_tempered_rv_bound_t {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ → Ω → Ω) (μ : Measure Ω) :
    Dynamics.Random.IsTemperedRV θ μ (fun _ : Ω ↦ (1 : ℝ)) ∧
      ∀ γ : ℝ, 0 < γ →
        (¬ BddAbove (Set.range fun s : ℝ ↦ Real.exp (-γ * s) * (1 : ℝ))) ∧
          ¬ Tendsto (fun _ : ℝ ↦ sSup ((fun s : ℝ ↦ Real.exp (-γ * s) * (1 : ℝ)) '' Set.Ici 0))
            atTop (𝓝 0) := by
  refine ⟨Dynamics.Random.isTemperedRV_const θ μ 1, fun γ hγ ↦ ⟨?_, ?_⟩⟩
  · intro ⟨C, hC⟩
    have hlt : max C 1 < Real.exp (-γ * (-Real.log (max C 1 + 1) / γ)) * 1 := by
      have harg : -γ * (-Real.log (max C 1 + 1) / γ) = Real.log (max C 1 + 1) := by
        field_simp [hγ.ne']
      have hpos : 0 < max C 1 + 1 := by positivity [le_max_right C 1]
      rw [harg, Real.exp_log hpos, mul_one]
      linarith
    have hle := hC ⟨-Real.log (max C 1 + 1) / γ, rfl⟩
    linarith [le_max_left C 1]
  · have hsup : sSup ((fun s : ℝ ↦ Real.exp (-γ * s) * (1 : ℝ)) '' Set.Ici 0) = 1 := by
      refine le_antisymm (csSup_le ⟨1, 0, le_rfl, by simp⟩ ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩
        dsimp only
        rw [mul_one, Real.exp_le_one_iff]
        nlinarith [Set.mem_Ici.mp hs]
      · exact le_csSup ⟨1, fun y hy ↦ by
          rcases hy with ⟨s, hs, rfl⟩
          dsimp only
          rw [mul_one, Real.exp_le_one_iff]
          nlinarith [Set.mem_Ici.mp hs]⟩
          ⟨0, le_rfl, by simp⟩
    rw [hsup]
    intro ht
    exact one_ne_zero (tendsto_nhds_unique (f := fun _ : ℝ ↦ (1 : ℝ)) tendsto_const_nhds ht)

end Errata

end Papers.arxiv_1409_5938
