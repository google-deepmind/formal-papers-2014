module

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Papers.arxiv_1411_0155.CumVar

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Partial Variation Measure of a Function Along a Trajectory

Formalizes the first half of Section 4 of R. B. Vinter, *Multifunctions of Bounded Variation*
(`arXiv:1411.0155`, `CC0 1.0`): the construction, existence, uniqueness, and total-variation bound
for the partial variation measure of a function `m : ℝ → E → ℝ^r` of bounded variation along a
continuous reference trajectory `x̄ : ℝ → E` on `[S, T]`:

1. Vector-valued signed Radon measures `Fin r → MeasureTheory.RadonSignedMeasure (Icc S T)`
   with vector evaluation `evalVecMeasure`, continuous pairing `pairVecMeasure`, Jordan
   integration `integralVecMeasure`, and discrete step approximations `discretePartialMeasure`.
2. Sub-partition extraction (`subPartition`) and refinement telescoping lemmas used both for the
   weak-* Cauchy argument and for the subinterval discrepancy bounds in
   `PartialVariationEstimate.lean`.
3. Weak-* Cauchy property, existence, norm bound, and uniqueness of the weak-* limit measure
   (`exists_partialVarMeasure_weakStar`) via sequential Banach–Alaoglu and the compact signed
   Riesz–Markov–Kakutani isomorphism.
4. The canonical partial variation measure `partialVarMeasure`, universal weak-* convergence
   `tendsto_pairVecMeasure_partialVarMeasure`, uniqueness `partialVarMeasure_unique`, and
   total-variation bound `norm_partialVarMeasure_le`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».evalVecMeasure`
- `Papers.«arxiv-1411.0155».pairVecMeasure`
- `Papers.«arxiv-1411.0155».integralVecMeasure`
- `Papers.«arxiv-1411.0155».discretePartialMeasure`
- `Papers.«arxiv-1411.0155».exists_partialVarMeasure_weakStar`
- `Papers.«arxiv-1411.0155».weakStar_partialVarMeasure_unique`
- `Papers.«arxiv-1411.0155».partialVarMeasure`
- `Papers.«arxiv-1411.0155».tendsto_pairVecMeasure_partialVarMeasure`
- `Papers.«arxiv-1411.0155».partialVarMeasure_unique`
- `Papers.«arxiv-1411.0155».norm_partialVarMeasure_le`

## Source correspondence

- `main.tex` (Section 4, lines 901–1208):
  - Discrete Dirac partial-variation measures and pairing: `discretePartialMeasure`,
    `pairVecMeasure_discretePartialMeasure`.
  - Proposition (`\label{4.1}`) and Definition (lines 1186–1206), uniqueness, and total-variation
    bound: `exists_partialVarMeasure_weakStar`, `weakStar_partialVarMeasure_unique`,
    `partialVarMeasure`, `tendsto_pairVecMeasure_partialVarMeasure`,
    `partialVarMeasure_unique`, `norm_partialVarMeasure_le`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1411_0155

/-! ### 1. Vector-valued Radon signed measures and discrete approximations -/

section VectorMeasures

variable {S T : ℝ} {r : ℕ}

/-- Evaluate a coordinate tuple of signed Borel measures on `Icc S T` as a vector in
`EuclideanSpace ℝ (Fin r)`. -/
def evalVecMeasure (μ : Fin r → RadonSignedMeasure (Icc S T)) (B : Set (Icc S T)) :
    EuclideanSpace ℝ (Fin r) :=
  (WithLp.equiv 2 (Fin r → ℝ)).symm fun k ↦ μ k B

/-- Unapplied definitional equation for `evalVecMeasure`. -/
theorem evalVecMeasure_def :
    @evalVecMeasure S T r = fun μ B ↦ (WithLp.equiv 2 (Fin r → ℝ)).symm fun k ↦ μ k B := by
  funext μ B; rw [evalVecMeasure]

/-- Coordinate evaluation of `evalVecMeasure`. -/
@[simp]
theorem evalVecMeasure_apply (μ : Fin r → RadonSignedMeasure (Icc S T)) (B : Set (Icc S T))
    (k : Fin r) : evalVecMeasure μ B k = μ k B := by
  rw [evalVecMeasure_def]; rfl

/-- Evaluating the zero vector measure gives `0`. -/
@[simp]
theorem evalVecMeasure_zero (B : Set (Icc S T)) :
    evalVecMeasure (0 : Fin r → RadonSignedMeasure (Icc S T)) B = 0 := by
  ext k; simp

/-- Pair a vector-valued signed Radon measure on `Icc S T` with a continuous vector-valued
test function via coordinatewise Riesz–Markov dual functionals. -/
def pairVecMeasure (μ : Fin r → RadonSignedMeasure (Icc S T))
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) : ℝ :=
  ∑ k : Fin r, (signedRieszMarkovEquiv (K := Icc S T)).symm (μ k)
    (ContinuousMap.mk (fun t ↦ g t k)
      ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).comp g.continuous))

/-- Unapplied definitional equation for `pairVecMeasure`. -/
theorem pairVecMeasure_def :
    @pairVecMeasure S T r = fun μ g ↦
      ∑ k : Fin r, (signedRieszMarkovEquiv (K := Icc S T)).symm (μ k)
        (ContinuousMap.mk (fun t ↦ g t k)
          ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).comp g.continuous)) := by
  funext μ g; rw [pairVecMeasure]

/-- Evaluation formula for `pairVecMeasure`. -/
@[simp]
theorem pairVecMeasure_apply (μ : Fin r → RadonSignedMeasure (Icc S T))
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) :
    pairVecMeasure μ g =
      ∑ k : Fin r, (signedRieszMarkovEquiv (K := Icc S T)).symm (μ k)
        (ContinuousMap.mk (fun t ↦ g t k)
          ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).comp g.continuous)) := by
  rw [pairVecMeasure_def]

/-- Integrate a vector-valued function `Icc S T → EuclideanSpace ℝ (Fin r)` against the
Jordan positive and negative parts of each coordinate signed measure. -/
def integralVecMeasure (μ : Fin r → RadonSignedMeasure (Icc S T))
    (f : Icc S T → EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ k : Fin r,
    ((∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.posPart) -
      (∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.negPart))

/-- Unapplied definitional equation for `integralVecMeasure`. -/
theorem integralVecMeasure_def :
    @integralVecMeasure S T r = fun μ f ↦
      ∑ k : Fin r,
        ((∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.posPart) -
          (∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.negPart)) := by
  funext μ f; rw [integralVecMeasure]

/-- Evaluation formula for `integralVecMeasure`. -/
@[simp]
theorem integralVecMeasure_apply (μ : Fin r → RadonSignedMeasure (Icc S T))
    (f : Icc S T → EuclideanSpace ℝ (Fin r)) :
    integralVecMeasure μ f =
      ∑ k : Fin r,
        ((∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.posPart) -
          (∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.negPart)) := by
  rw [integralVecMeasure_def]

/-- For continuous vector-valued test functions, `integralVecMeasure` agrees with
`pairVecMeasure`. -/
theorem integralVecMeasure_continuous (μ : Fin r → RadonSignedMeasure (Icc S T))
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) :
    integralVecMeasure μ g = pairVecMeasure μ g := by
  rw [integralVecMeasure_apply, pairVecMeasure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [signedRieszMarkovEquiv_symm_apply_apply]; rfl

/-- Integrating a constant vector supported on a Borel set `B ⊆ Icc S T` yields the inner
product with `evalVecMeasure μ B`. -/
theorem integralVecMeasure_indicator_const (μ : Fin r → RadonSignedMeasure (Icc S T))
    {B : Set (Icc S T)} (hB : MeasurableSet B) (c : EuclideanSpace ℝ (Fin r)) :
    integralVecMeasure μ (B.indicator fun _ ↦ c) = inner ℝ c (evalVecMeasure μ B) := by
  classical
  rw [integralVecMeasure_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hind : (fun t : Icc S T ↦ (B.indicator (fun _ ↦ c) t) k) =
      B.indicator (fun _ ↦ c k) := by
    ext t; by_cases ht : t ∈ B <;> simp [ht]
  rw [hind, integral_indicator hB, integral_indicator hB, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, ← sub_mul,
    ← (μ k).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hB,
    RadonSignedMeasure.coe_toSignedMeasure, ← evalVecMeasure_apply μ B k]
  change μ k B * c k = inner ℝ (c k) (evalVecMeasure μ B k)
  rw [evalVecMeasure_apply, RCLike.inner_apply, conj_trivial]

/-- Linearity of `integralVecMeasure` for bounded measurable vector-valued functions on
`Icc S T`. -/
theorem integralVecMeasure_add (μ : Fin r → RadonSignedMeasure (Icc S T))
    {f g : Icc S T → EuclideanSpace ℝ (Fin r)}
    (hf_meas : ∀ k, Measurable (fun t ↦ f t k)) (hf_bdd : ∃ C₁, ∀ t, ‖f t‖ ≤ C₁)
    (hg_meas : ∀ k, Measurable (fun t ↦ g t k)) (hg_bdd : ∃ C₂, ∀ t, ‖g t‖ ≤ C₂) :
    integralVecMeasure μ (f + g) = integralVecMeasure μ f + integralVecMeasure μ g := by
  obtain ⟨C₁, hfC⟩ := hf_bdd; obtain ⟨C₂, hgC⟩ := hg_bdd
  have hint : ∀ (h : Icc S T → EuclideanSpace ℝ (Fin r)), (∀ k, Measurable (fun t ↦ h t k)) →
      (∃ C, ∀ t, ‖h t‖ ≤ C) → ∀ (k : Fin r) (ρ : Measure (Icc S T)) [IsFiniteMeasure ρ],
      Integrable (fun t ↦ h t k) ρ := fun h hm ⟨C, hC⟩ k ρ _ ↦
    Integrable.of_bound (hm k).aestronglyMeasurable C (Eventually.of_forall fun t ↦
      (Real.norm_eq_abs _).trans_le ((PiLp.norm_apply_le (h t) k).trans (hC t)))
  rw [integralVecMeasure_apply, integralVecMeasure_apply, integralVecMeasure_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp := integral_add
    (hint f hf_meas ⟨C₁, hfC⟩ k (μ k).toSignedMeasure.toJordanDecomposition.posPart)
    (hint g hg_meas ⟨C₂, hgC⟩ k (μ k).toSignedMeasure.toJordanDecomposition.posPart)
  have hn := integral_add
    (hint f hf_meas ⟨C₁, hfC⟩ k (μ k).toSignedMeasure.toJordanDecomposition.negPart)
    (hint g hg_meas ⟨C₂, hgC⟩ k (μ k).toSignedMeasure.toJordanDecomposition.negPart)
  simp only [Pi.add_apply, PiLp.add_apply] at hp hn ⊢
  linarith

/-- Uniform bound on `|integralVecMeasure μ f|` in terms of coordinate total-variation norms. -/
theorem abs_integralVecMeasure_le (μ : Fin r → RadonSignedMeasure (Icc S T))
    (f : Icc S T → EuclideanSpace ℝ (Fin r)) {C : ℝ} (hf : ∀ t : Icc S T, ‖f t‖ ≤ C) :
    |integralVecMeasure μ f| ≤ ∑ k : Fin r, ‖μ k‖ * C := by
  classical
  by_cases hne : Nonempty (Icc S T)
  · obtain ⟨t₀⟩ := hne
    have hC : 0 ≤ C := (norm_nonneg (f t₀)).trans (hf t₀)
    have hcomp : ∀ (k : Fin r) (ρ : Measure (Icc S T)) [IsFiniteMeasure ρ],
        |∫ t, f t k ∂ρ| ≤ ρ.real Set.univ * C := fun k ρ _ ↦ by
      by_cases hi : Integrable (fun t ↦ f t k) ρ
      · simpa [Real.norm_eq_abs, mul_comm] using norm_integral_le_of_norm_le_const
          (.of_forall fun t ↦ (PiLp.norm_apply_le (f t) k).trans (hf t))
      · rw [integral_undef hi, abs_zero]; exact mul_nonneg measureReal_nonneg hC
    rw [integralVecMeasure_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hnorm : ‖μ k‖ = (μ k).toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
        (μ k).toSignedMeasure.toJordanDecomposition.negPart.real Set.univ := by
      rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def,
        SignedMeasure.totalVariation, measureReal_add_apply]
    calc |∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.posPart -
            ∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.negPart|
        ≤ |∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.posPart| +
            |∫ t, f t k ∂(μ k).toSignedMeasure.toJordanDecomposition.negPart| := abs_sub _ _
      _ ≤ _ := add_le_add (hcomp k _) (hcomp k _)
      _ = ‖μ k‖ * C := by rw [← add_mul, hnorm]
  · rw [not_nonempty_iff] at hne
    simp [integralVecMeasure_apply, RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def,
      SignedMeasure.totalVariation, Subsingleton.eq_zero]

/-- Discrete vector-valued Dirac approximation associated with a partition `P` of `[S, T]` and
sample points `ξ : Fin P.n → E`. -/
def discretePartialMeasure {E : Type*} (m : ℝ → E → EuclideanSpace ℝ (Fin r))
    (P : IntervalPartition S T) (ξ : Fin P.n → E) : Fin r → RadonSignedMeasure (Icc S T) :=
  fun k ↦ ∑ i : Fin P.n, (m (P.pts i.succ) (ξ i) k - m (P.pts i.castSucc) (ξ i) k) •
    RadonSignedMeasure.dirac ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩

/-- Unapplied definitional equation for `discretePartialMeasure`. -/
theorem discretePartialMeasure_def {E : Type*} :
    @discretePartialMeasure S T r E = fun m P ξ k ↦
      ∑ i : Fin P.n, (m (P.pts i.succ) (ξ i) k - m (P.pts i.castSucc) (ξ i) k) •
        RadonSignedMeasure.dirac ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩ := by
  funext m P ξ k; rw [discretePartialMeasure]

/-- Coordinate evaluation of `discretePartialMeasure`. -/
@[simp]
theorem discretePartialMeasure_apply {E : Type*} (m : ℝ → E → EuclideanSpace ℝ (Fin r))
    (P : IntervalPartition S T) (ξ : Fin P.n → E) (k : Fin r) :
    discretePartialMeasure m P ξ k =
      ∑ i : Fin P.n, (m (P.pts i.succ) (ξ i) k - m (P.pts i.castSucc) (ξ i) k) •
        RadonSignedMeasure.dirac ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩ := by
  rw [discretePartialMeasure_def]

/-- Pairing a discrete partial variation measure with a continuous test function evaluates the
Riemann-type inner-product sum over the partition subintervals. -/
theorem pairVecMeasure_discretePartialMeasure {E : Type*}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (P : IntervalPartition S T) (ξ : Fin P.n → E)
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) :
    pairVecMeasure (discretePartialMeasure m P ξ) g =
      ∑ i : Fin P.n, inner ℝ (m (P.pts i.succ) (ξ i) - m (P.pts i.castSucc) (ξ i))
        (g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩) := by
  rw [pairVecMeasure_apply]
  simp_rw [discretePartialMeasure_apply, ← LinearIsometryEquiv.coe_toLinearEquiv, map_sum,
    map_smul, LinearIsometryEquiv.coe_toLinearEquiv, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, signedRieszMarkovEquiv_symm_dirac]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [ContinuousMap.coe_mk, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma pairVecMeasure_coord_single
    (μ : Fin r → RadonSignedMeasure (Icc S T)) (k : Fin r) (f : C(Icc S T, ℝ)) :
    (signedRieszMarkovEquiv (K := Icc S T)).symm (μ k) f =
      pairVecMeasure μ
        ⟨fun t ↦ f t • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin r)),
          f.continuous.smul continuous_const⟩ := by
  rw [pairVecMeasure_apply]
  change _ = ∑ j : Fin r, (signedRieszMarkovEquiv (K := Icc S T)).symm (μ j) _
  rw [Finset.sum_eq_single k]
  · congr 1; ext t; simp [EuclideanSpace.single]
  · intro j _ hj
    refine Eq.trans (congrArg ((signedRieszMarkovEquiv (K := Icc S T)).symm (μ j)) ?_)
      (map_zero _)
    ext t; simp [EuclideanSpace.single, hj]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- A single subinterval supremum term is bounded above by the full partition variation sum. -/
theorem iSup_hausdorffEDist_le_partVarSum {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (δ : ℝ) {S' T' : ℝ} (Q : IntervalPartition S' T') (j : Fin Q.n) :
    (⨆ y ∈ trajectoryTube xBar (Q.pts j.castSucc) (Q.pts j.succ) δ,
      ⨆ a ∈ A, Metric.hausdorffEDist (F (Q.pts j.succ) y a) (F (Q.pts j.castSucc) y a)) ≤
      partVarSum F xBar A δ Q := by
  rw [partVarSum_def]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin Q.n)), (0 : ℝ≥0∞) ≤
      ⨆ y ∈ trajectoryTube xBar (Q.pts i.castSucc) (Q.pts i.succ) δ,
        ⨆ a ∈ A, Metric.hausdorffEDist (F (Q.pts i.succ) y a) (F (Q.pts i.castSucc) y a) :=
    fun _ _ ↦ zero_le
  exact Finset.single_le_sum hnn (Finset.mem_univ j)

/-- A finite real sum dominated termwise by the partition Hausdorff variation terms is bounded by
`(partVarSum F xBar A δ Q).toReal`. -/
theorem sum_le_toReal_partVarSum {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    {S' T' δ : ℝ} (Q : IntervalPartition S' T') (hpart_lt : partVarSum F xBar A δ Q < ⊤)
    (g : Fin Q.n → ℝ) (hg_nn : ∀ i, 0 ≤ g i)
    (hg_le : ∀ i, ENNReal.ofReal (g i) ≤
      ⨆ y ∈ trajectoryTube xBar (Q.pts i.castSucc) (Q.pts i.succ) δ,
        ⨆ a ∈ A, Metric.hausdorffEDist (F (Q.pts i.succ) y a) (F (Q.pts i.castSucc) y a)) :
    ∑ i : Fin Q.n, g i ≤ (partVarSum F xBar A δ Q).toReal := by
  have hle : ENNReal.ofReal (∑ i : Fin Q.n, g i) ≤ partVarSum F xBar A δ Q := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hg_nn i), partVarSum_def]
    exact Finset.sum_le_sum fun i _ ↦ hg_le i
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hg_nn i)] using
    ENNReal.toReal_mono hpart_lt.ne hle

private lemma norm_discretePartialMeasure_le {E : Type*} [NormedAddCommGroup E]
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (P : IntervalPartition S T) (ξ : Fin P.n → E) {δ ε : ℝ} (hmesh : P.mesh ≤ ε)
    (hξ : ∀ i : Fin P.n, ξ i ∈ trajectoryTube xBar (P.pts i.castSucc) (P.pts i.succ) δ)
    (hfin : cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ ε T < ⊤) (k : Fin r) :
    ‖discretePartialMeasure m P ξ k‖ ≤
      (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ ε T).toReal := by
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun t x _ ↦ {m t x}
  rw [discretePartialMeasure_apply]
  have hpart_lt := (partVarSum_le_cumVarEpsDelta P hmesh).trans_lt hfin
  have hsum_le := sum_le_toReal_partVarSum mMF xBar univ P hpart_lt
    (fun i ↦ ‖(m (P.pts i.succ) (ξ i) k - m (P.pts i.castSucc) (ξ i) k) •
      RadonSignedMeasure.dirac (⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩ : Icc S T)‖)
    (fun _ ↦ norm_nonneg _) fun i ↦ by
      rw [norm_smul, RadonSignedMeasure.norm_dirac, mul_one, Real.norm_eq_abs]
      refine le_iSup₂_of_le (ξ i) (hξ i) (le_iSup₂_of_le () (mem_univ ()) ?_)
      simp only [mMF, Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← PiLp.sub_apply]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (m (P.pts i.succ) (ξ i) - m (P.pts i.castSucc) (ξ i)) k
  exact (norm_sum_le _ _).trans
    (hsum_le.trans (ENNReal.toReal_mono hfin.ne (partVarSum_le_cumVarEpsDelta P hmesh)))

end VectorMeasures

/-! ### 2. Sub-partitions and refinement telescoping helpers -/

section SubPartitions

/-- Restrict a partition `P` of `[S, T]` to the subinterval `[P.pts i₀, P.pts i₁]` determined by
indices `i₀ ≤ i₁`. -/
def subPartition {S T : ℝ} (P : IntervalPartition S T)
    (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) : IntervalPartition (P.pts i₀) (P.pts i₁) where
  n := i₁.1 - i₀.1
  pts k := P.pts ⟨i₀.1 + k.1, by have := k.isLt; have := i₁.isLt; omega⟩
  strictMono' a b hab := P.strictMono (Fin.mk_lt_mk.mpr (by
    simp only [Fin.lt_def] at hab; omega))
  left_eq' := congrArg P.pts (Fin.ext (by simp))
  right_eq' := congrArg P.pts (Fin.ext (by have : i₀.1 ≤ i₁.1 := hi; simp; omega))

/-- Number of subintervals in `subPartition P i₀ i₁ hi`. -/
@[simp]
theorem subPartition_n {S T : ℝ} (P : IntervalPartition S T)
    (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) :
    (subPartition P i₀ i₁ hi).n = i₁.1 - i₀.1 := by
  rw [subPartition]

/-- Grid points of `subPartition P i₀ i₁ hi`. -/
@[simp]
theorem subPartition_pts {S T : ℝ} (P : IntervalPartition S T)
    (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) (k : Fin ((subPartition P i₀ i₁ hi).n + 1)) :
    (subPartition P i₀ i₁ hi).pts k =
      P.pts ⟨i₀.1 + k.1, by
        have hk : (k : ℕ) < (subPartition P i₀ i₁ hi).n + 1 := k.isLt
        have hn := subPartition_n P i₀ i₁ hi
        have := i₁.isLt; omega⟩ := by
  cases P; simp [subPartition]

/-- The mesh of a sub-partition is at most the mesh of the ambient partition. -/
theorem mesh_subPartition_le {S T : ℝ} (P : IntervalPartition S T)
    (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) : (subPartition P i₀ i₁ hi).mesh ≤ P.mesh := by
  rw [IntervalPartition.mesh_le_iff P.mesh_nonneg]; intro k
  have hk : k.1 < i₁.1 - i₀.1 := by simpa only [subPartition_n] using k.isLt
  let j : Fin P.n := ⟨i₀.1 + k.1, by have := Nat.le_of_lt_succ i₁.isLt; omega⟩
  have h1 : (subPartition P i₀ i₁ hi).pts k.castSucc = P.pts j.castSucc := by
    rw [subPartition_pts]; exact congrArg P.pts (Fin.ext (by simp [j]))
  have h2 : (subPartition P i₀ i₁ hi).pts k.succ = P.pts j.succ := by
    rw [subPartition_pts]; exact congrArg P.pts (Fin.ext (by simp [j, Fin.val_succ, add_assoc]))
  rw [h1, h2]
  exact P.step_le_mesh j

/-- Telescoping sum of increments of `f` along all subintervals of a partition `P`. -/
theorem sum_pts_sub {S T : ℝ} {V : Type*} [AddCommGroup V]
    (P : IntervalPartition S T) (f : ℝ → V) :
    ∑ i : Fin P.n, (f (P.pts i.succ) - f (P.pts i.castSucc)) = f T - f S := by
  let g : ℕ → V := fun m ↦ if hm : m < P.n + 1 then f (P.pts ⟨m, hm⟩) else 0
  have hc : ∀ i : Fin P.n, f (P.pts i.succ) - f (P.pts i.castSucc) = g (i.1 + 1) - g i.1 :=
    fun i ↦ by simp only [g, dite_eq_left (Nat.lt_succ_of_lt i.isLt),
      dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl
  simp_rw [hc, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) P.n,
    Finset.sum_range_sub g P.n]
  simp only [g, dite_eq_left (Nat.lt_succ_self P.n), dite_eq_left (Nat.zero_lt_succ P.n)]
  rw [show (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n from rfl,
    show (⟨0, Nat.zero_lt_succ P.n⟩ : Fin (P.n + 1)) = 0 from rfl, P.pts_last, P.pts_zero]

/-- Telescoping sum of increments of `f` along a sub-partition `subPartition P i₀ i₁ hi`. -/
theorem sum_subPartition_sub {S T : ℝ} {V : Type*} [AddCommGroup V]
    (P : IntervalPartition S T) (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) (f : ℝ → V) :
    ∑ k : Fin (subPartition P i₀ i₁ hi).n, (f ((subPartition P i₀ i₁ hi).pts k.succ) -
      f ((subPartition P i₀ i₁ hi).pts k.castSucc)) = f (P.pts i₁) - f (P.pts i₀) :=
  sum_pts_sub (subPartition P i₀ i₁ hi) f

/-- The sum of subinterval lengths of a partition of `[S, T]` equals `T - S`. -/
theorem sum_step_eq_sub {S T : ℝ} (P : IntervalPartition S T) :
    ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = T - S := sum_pts_sub P id

/-- Re-indexing a `Finset.Ico i₀.1 i₁.1` guarded partition sum over
`Fin (subPartition P i₀ i₁ hi).n`. -/
theorem sum_Ico_dite_eq_sum_subPartition {S T : ℝ} {M : Type*} [AddCommMonoid M]
    (P : IntervalPartition S T) (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) (Φ : ℝ → ℝ → M) :
    (∑ idx ∈ Finset.Ico i₀.1 i₁.1, if hidx : idx < P.n then
        Φ (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩) (P.pts ⟨idx + 1, Nat.succ_lt_succ hidx⟩) else 0) =
      ∑ l : Fin (subPartition P i₀ i₁ hi).n,
        Φ ((subPartition P i₀ i₁ hi).pts l.castSucc) ((subPartition P i₀ i₁ hi).pts l.succ) :=
  Finset.sum_bij'
    (fun idx hidx ↦ ⟨idx - i₀.1, by
      rw [Finset.mem_Ico] at hidx; rw [subPartition_n]; omega⟩)
    (fun l _ ↦ i₀.1 + l.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun l _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
      have hl : (l : ℕ) < (subPartition P i₀ i₁ hi).n := l.isLt
      have hn := subPartition_n P i₀ i₁ hi
      have h01 : i₀.1 ≤ i₁.1 := hi
      omega⟩)
    (fun idx hidx ↦ by rw [Finset.mem_Ico] at hidx; dsimp only; omega)
    (fun _ _ ↦ Fin.ext (by simp)) (fun idx hidx ↦ by
      rw [Finset.mem_Ico] at hidx
      have hlt : idx < P.n := hidx.2.trans_le (Nat.le_of_lt_succ i₁.isLt)
      rw [dite_eq_left hlt, subPartition_pts, subPartition_pts]
      congr 1
      · exact congrArg P.pts (Fin.ext (by simp; omega))
      · exact congrArg P.pts (Fin.ext (by simp; omega)))

/-- The variation sum of a sub-partition is bounded by the increment of `cumVarEpsDelta`. -/
theorem partVarSum_subPartition_le_sub {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    {S T δ ε : ℝ} (Q : IntervalPartition S T) (hmesh : Q.mesh ≤ ε)
    (hfin : cumVarEpsDelta F xBar A S δ ε T < ⊤) (i₀ i₁ : Fin (Q.n + 1)) (hi : i₀ ≤ i₁) :
    (partVarSum F xBar A δ (subPartition Q i₀ i₁ hi)).toReal ≤
      (cumVarEpsDelta F xBar A S δ ε (Q.pts i₁)).toReal -
        (cumVarEpsDelta F xBar A S δ ε (Q.pts i₀)).toReal := by
  have h1 := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A) (δ := δ)
    (subPartition Q i₀ i₁ hi) ((mesh_subPartition_le Q i₀ i₁ hi).trans hmesh)
  have hcomb : cumVarEpsDelta F xBar A S δ ε (Q.pts i₀) +
      partVarSum F xBar A δ (subPartition Q i₀ i₁ hi) ≤
      cumVarEpsDelta F xBar A S δ ε (Q.pts i₁) :=
    (add_le_add le_rfl h1).trans (cumVarEpsDelta_add_le F xBar A δ ε
      (Q.pts_mem_Icc i₀).1 (Q.monotone hi))
  have hfin1 : cumVarEpsDelta F xBar A S δ ε (Q.pts i₁) < ⊤ :=
    (cumVarEpsDelta_monotoneOn (V := V) F xBar A S δ ε (Q.pts_mem_Icc i₁).1
      Q.le (Q.pts_mem_Icc i₁).2).trans_lt hfin
  have hfin0 : cumVarEpsDelta F xBar A S δ ε (Q.pts i₀) < ⊤ :=
    (cumVarEpsDelta_monotoneOn (V := V) F xBar A S δ ε (Q.pts_mem_Icc i₀).1
      (Q.pts_mem_Icc i₁).1 (Q.monotone hi)).trans_lt hfin1
  have hpfin := (le_add_self.trans hcomb).trans_lt hfin1
  have hreal := ENNReal.toReal_mono hfin1.ne hcomb
  rw [ENNReal.toReal_add hfin0.ne hpfin.ne] at hreal; linarith

private lemma exists_idx_of_toFinset_subset {S T : ℝ}
    (P Q : IntervalPartition S T) (hsub : P.toFinset ⊆ Q.toFinset) :
    ∃ (idx : Fin (P.n + 1) → Fin (Q.n + 1)),
      (∀ i, Q.pts (idx i) = P.pts i) ∧ StrictMono idx := by
  choose idx hidx_eq using fun i : Fin (P.n + 1) ↦
    IntervalPartition.mem_toFinset.mp (hsub (IntervalPartition.mem_toFinset.mpr ⟨i, rfl⟩))
  exact ⟨idx, hidx_eq, fun a b hab ↦ by
    rw [← Q.strictMono.lt_iff_lt, hidx_eq a, hidx_eq b]; exact P.strictMono hab⟩

private lemma sum_fin_eq_sum_subPartition_of_idx {S T : ℝ} {M : Type*} [AddCommMonoid M]
    (P Q : IntervalPartition S T) (idx : Fin (P.n + 1) → Fin (Q.n + 1))
    (hidx_eq : ∀ i, Q.pts (idx i) = P.pts i) (hidx_mono : StrictMono idx) (Φ : Fin Q.n → M) :
    ∑ j : Fin Q.n, Φ j =
      ∑ i : Fin P.n, ∑ k : Fin (subPartition Q (idx i.castSucc) (idx i.succ)
        (hidx_mono.monotone (Fin.castSucc_le_succ i))).n,
        Φ ⟨(idx i.castSucc).1 + k.1, by
          have hk : (k : ℕ) < _ := k.isLt
          have hn := subPartition_n Q (idx i.castSucc) (idx i.succ)
            (hidx_mono.monotone (Fin.castSucc_le_succ i))
          have := Nat.le_of_lt_succ (idx i.succ).isLt; omega⟩ := by
  have h0 : idx 0 = 0 := Q.strictMono.injective (by rw [hidx_eq 0, P.pts_zero, Q.pts_zero])
  have hlast : idx (Fin.last P.n) = Fin.last Q.n :=
    Q.strictMono.injective (by rw [hidx_eq (Fin.last P.n), P.pts_last, Q.pts_last])
  let f : ℕ → M := fun n ↦ if hn : n < Q.n then Φ ⟨n, hn⟩ else 0
  have hL : ∑ j : Fin Q.n, Φ j = ∑ n ∈ Finset.range Q.n, f n :=
    Finset.sum_bij' (fun j _ ↦ j.1) (fun n hn ↦ ⟨n, Finset.mem_range.mp hn⟩)
      (fun j _ ↦ Finset.mem_range.mpr j.isLt) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun j _ ↦ by simp [f, j.isLt])
  have hP : ∀ i : Fin P.n,
      (∑ k : Fin (subPartition Q (idx i.castSucc) (idx i.succ)
        (hidx_mono.monotone (Fin.castSucc_le_succ i))).n,
        Φ ⟨(idx i.castSucc).1 + k.1, by
          have hk : (k : ℕ) < _ := k.isLt
          have hn := subPartition_n Q (idx i.castSucc) (idx i.succ)
            (hidx_mono.monotone (Fin.castSucc_le_succ i))
          have := Nat.le_of_lt_succ (idx i.succ).isLt; omega⟩) =
      ∑ n ∈ Finset.Ico (idx i.castSucc).1 (idx i.succ).1, f n := fun i ↦
    Finset.sum_bij' (fun k _ ↦ (idx i.castSucc).1 + k.1)
      (fun n hn ↦ ⟨n - (idx i.castSucc).1, by
        rw [Finset.mem_Ico] at hn; rw [subPartition_n]; omega⟩)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
        have hk : (k : ℕ) < _ := k.isLt
        have hn := subPartition_n Q (idx i.castSucc) (idx i.succ)
          (hidx_mono.monotone (Fin.castSucc_le_succ i)); omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun k _ ↦ Fin.ext (by dsimp only; omega))
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn; dsimp only; omega) (fun k _ ↦ by
        have hk : (k : ℕ) < _ := k.isLt
        have hn := subPartition_n Q (idx i.castSucc) (idx i.succ)
          (hidx_mono.monotone (Fin.castSucc_le_succ i))
        have hi_lt := Nat.le_of_lt_succ (idx i.succ).isLt
        have hlt : (idx i.castSucc).1 + k.1 < Q.n := by omega
        simp only [f, dite_eq_left hlt])
  rw [hL]; simp_rw [hP]
  let g : ℕ → ℕ := fun m ↦ if hm : m < P.n + 1 then (idx ⟨m, hm⟩).1 else 0
  have hrec : ∀ m ≤ P.n, ∑ n ∈ Finset.range (g m), f n =
      ∑ i : Fin m, ∑ n ∈ Finset.Ico (g i.1) (g (i.1 + 1)), f n := fun m hm ↦ by
    induction m with
    | zero => simp [g, h0]
    | succ m ih =>
      have hgm : g m ≤ g (m + 1) := by
        simp only [g, dite_eq_left (by omega : m < P.n + 1), dite_eq_left (Nat.succ_lt_succ hm)]
        exact hidx_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [← ih (Nat.le_of_succ_le hm)]
      exact (Finset.sum_range_add_sum_Ico f hgm).symm
  have hfinal := hrec P.n le_rfl
  have hgP : g P.n = Q.n := by
    simp [g, show (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n from rfl, hlast]
  rw [hgP] at hfinal; rw [hfinal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [g, dite_eq_left (Nat.lt_succ_of_lt i.isLt),
    dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl

end SubPartitions

/-! ### 3. Cauchy property, weak-* existence, uniqueness, and canonical measure -/

section WeakStarExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

private lemma differentiableAt_of_contDiffOn_ball
    {m : ℝ → E → EuclideanSpace ℝ (Fin r)} {xBar : ℝ → E} {S T δ' t : ℝ} (ht : t ∈ Icc S T)
    (hm_c1 : ∀ s ∈ Icc S T, ContDiffOn ℝ 1 (m s) (Metric.ball (xBar s) δ'))
    {x : E} (hx : x ∈ Metric.ball (xBar t) δ') : DifferentiableAt ℝ (m t) x :=
  ((hm_c1 t ht).differentiableOn one_ne_zero x hx).differentiableAt
    (Metric.isOpen_ball.mem_nhds hx)

/-- Mean-value estimate for the double difference `(m t₂ x₁ - m t₁ x₁) - (m t₂ x₂ - m t₁ x₂)`
along a line segment contained in the trajectory tube and the `C¹` balls at `t₁` and `t₂`. -/
theorem norm_diff_sub_diff_le_of_segment
    {m : ℝ → E → EuclideanSpace ℝ (Fin r)} {xBar : ℝ → E} {S T δ' δ : ℝ}
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc S T) (ht₂ : t₂ ∈ Icc S T) {x₁ x₂ : E}
    (hx_b1 : x₁ ∈ Metric.ball (xBar t₁) δ' ∧ x₂ ∈ Metric.ball (xBar t₁) δ')
    (hx_b2 : x₁ ∈ Metric.ball (xBar t₂) δ' ∧ x₂ ∈ Metric.ball (xBar t₂) δ')
    (hx_tube : segment ℝ x₂ x₁ ⊆ trajectoryTube xBar t₁ t₂ δ)
    {T_val : ℝ≥0∞} (hT_lt : T_val < ⊤)
    (hT_ge : ∀ x ∈ trajectoryTube xBar t₁ t₂ δ,
      Metric.hausdorffEDist ({fderiv ℝ (m t₂) x} : Set (E →L[ℝ] EuclideanSpace ℝ (Fin r)))
        ({fderiv ℝ (m t₁) x} : Set (E →L[ℝ] EuclideanSpace ℝ (Fin r))) ≤ T_val) :
    ‖(m t₂ x₁ - m t₁ x₁) - (m t₂ x₂ - m t₁ x₂)‖ ≤ T_val.toReal * ‖x₁ - x₂‖ := by
  let s := segment ℝ x₂ x₁
  have hs1 : s ⊆ Metric.ball (xBar t₁) δ' :=
    (convex_ball (xBar t₁) δ').segment_subset hx_b1.2 hx_b1.1
  have hs2 : s ⊆ Metric.ball (xBar t₂) δ' :=
    (convex_ball (xBar t₂) δ').segment_subset hx_b2.2 hx_b2.1
  refine (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le (f := fun x ↦ m t₂ x - m t₁ x)
    (fun x hx ↦ (differentiableAt_of_contDiffOn_ball ht₂ hm_c1 (hs2 hx)).sub
      (differentiableAt_of_contDiffOn_ball ht₁ hm_c1 (hs1 hx)))
    (fun x hx ↦ ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [fderiv_fun_sub (differentiableAt_of_contDiffOn_ball ht₂ hm_c1 (hs2 hx))
    (differentiableAt_of_contDiffOn_ball ht₁ hm_c1 (hs1 hx))]
  have hed : ENNReal.ofReal ‖fderiv ℝ (m t₂) x - fderiv ℝ (m t₁) x‖ ≤ T_val := by
    simpa only [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm] using
      hT_ge x (hx_tube hx)
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hT_lt.ne hed

private lemma cauchy_bound_of_subset
    {m : ℝ → E → EuclideanSpace ℝ (Fin r)} {xBar : ℝ → E} {S T δ' : ℝ}
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    {δBar epsBar : ℝ} (hδBar_lt : δBar < δ')
    (hm_fin : cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δBar epsBar T < ⊤)
    (hDm_fin :
      cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δBar epsBar T < ⊤)
    {P Q : IntervalPartition S T} (hsub : P.toFinset ⊆ Q.toFinset)
    {ξ : Fin P.n → E} {ζ : Fin Q.n → E} {ρP ρQ εx ηg : ℝ}
    (hρP_nn : 0 ≤ ρP) (hρQ_nn : 0 ≤ ρQ)
    (hρP : ρP ≤ δBar / 4) (hρQ : ρQ ≤ δBar / 4) (hQmesh : Q.mesh ≤ epsBar)
    (hξ : ∀ i, ξ i ∈ trajectoryTube xBar (P.pts i.castSucc) (P.pts i.succ) ρP)
    (hζ : ∀ j, ζ j ∈ trajectoryTube xBar (Q.pts j.castSucc) (Q.pts j.succ) ρQ)
    (hεx_le : εx ≤ δBar / 4)
    (hxMod : ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, |u - v| ≤ P.mesh → dist (xBar u) (xBar v) ≤ εx)
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r)))
    (hgMod : ∀ (u : ℝ) (hu : u ∈ Icc S T) (v : ℝ) (hv : v ∈ Icc S T),
      |u - v| ≤ P.mesh → ‖g ⟨u, hu⟩ - g ⟨v, hv⟩‖ ≤ ηg)
    {Cg : ℝ} (hCg : ∀ t : Icc S T, ‖g t‖ ≤ Cg) :
    |pairVecMeasure (discretePartialMeasure m P ξ) g -
        pairVecMeasure (discretePartialMeasure m Q ζ) g| ≤
      ηg * (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δBar epsBar T).toReal +
        Cg * (ρP + εx + ρQ) *
          (cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x})
            xBar univ S δBar epsBar T).toReal := by
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun t x _ ↦ {m t x}
  let DmMF : ℝ → E → Unit → Set (E →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    fun t x _ ↦ {fderiv ℝ (m t) x}
  rw [pairVecMeasure_discretePartialMeasure, pairVecMeasure_discretePartialMeasure]
  obtain ⟨idx, hidx_eq, hidx_mono⟩ := exists_idx_of_toFinset_subset P Q hsub
  rw [sum_fin_eq_sum_subPartition_of_idx P Q idx hidx_eq hidx_mono
    (fun j ↦ inner ℝ (m (Q.pts j.succ) (ζ j) - m (Q.pts j.castSucc) (ζ j))
      (g ⟨Q.pts j.castSucc, Q.pts_mem_Icc j.castSucc⟩)), ← Finset.sum_sub_distrib]
  let idxSub (i : Fin P.n) :=
    subPartition Q (idx i.castSucc) (idx i.succ) (hidx_mono.monotone (Fin.castSucc_le_succ i))
  let jIdx (i : Fin P.n) (k : Fin (idxSub i).n) : Fin Q.n :=
    ⟨(idx i.castSucc).1 + k.1, by
      have hk : (k : ℕ) < (idxSub i).n := k.isLt
      have hn : (idxSub i).n = (idx i.succ).1 - (idx i.castSucc).1 :=
        subPartition_n Q (idx i.castSucc) (idx i.succ)
          (hidx_mono.monotone (Fin.castSucc_le_succ i))
      have := Nat.le_of_lt_succ (idx i.succ).isLt; omega⟩
  let gp (i : Fin P.n) := g ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩
  let gq (j : Fin Q.n) := g ⟨Q.pts j.castSucc, Q.pts_mem_Icc j.castSucc⟩
  have hsum_congr : (∑ i : Fin P.n, (inner ℝ (m (P.pts i.succ) (ξ i) -
      m (P.pts i.castSucc) (ξ i)) (gp i) - ∑ k : Fin (idxSub i).n, inner ℝ
      (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) - m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k)))
      (gq (jIdx i k)))) = ∑ i : Fin P.n, ∑ k : Fin (idxSub i).n,
      (inner ℝ ((m (Q.pts (jIdx i k).succ) (ξ i) - m (Q.pts (jIdx i k).castSucc) (ξ i)) -
        (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) - m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k))))
        (gp i) + inner ℝ (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) -
        m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k))) (gp i - gq (jIdx i k))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htele := sum_subPartition_sub Q (idx i.castSucc) (idx i.succ)
      (hidx_mono.monotone (Fin.castSucc_le_succ i)) (fun t ↦ m t (ξ i))
    have hm_eq : m (P.pts i.succ) (ξ i) - m (P.pts i.castSucc) (ξ i) =
        ∑ k : Fin (idxSub i).n,
          (m (Q.pts (jIdx i k).succ) (ξ i) - m (Q.pts (jIdx i k).castSucc) (ξ i)) := by
      rw [← hidx_eq i.succ, ← hidx_eq i.castSucc, ← htele]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsucc : Q.pts (jIdx i k).succ = (idxSub i).pts k.succ := by
        dsimp only [idxSub]; rw [subPartition_pts]
        exact congrArg Q.pts (Fin.ext (by simp [jIdx, Fin.val_succ, add_assoc]))
      have hcast : Q.pts (jIdx i k).castSucc = (idxSub i).pts k.castSucc := by
        dsimp only [idxSub]; rw [subPartition_pts]
        exact congrArg Q.pts (Fin.ext (by simp [jIdx]))
      rw [hsucc, hcast]
    rw [hm_eq, sum_inner, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [inner_sub_left, inner_sub_right]; ring
  rw [hsum_congr]; simp_rw [Finset.sum_add_distrib]
  have hpm : partVarSum mMF xBar univ δBar Q < ⊤ :=
    (partVarSum_le_cumVarEpsDelta Q hQmesh).trans_lt hm_fin
  have hpDm : partVarSum DmMF xBar univ δBar Q < ⊤ :=
    (partVarSum_le_cumVarEpsDelta Q hQmesh).trans_lt hDm_fin
  have hεx_nn : 0 ≤ εx := dist_nonneg.trans
    (hxMod S (left_mem_Icc.mpr P.le) S (left_mem_Icc.mpr P.le) (by simpa using P.mesh_nonneg))
  have hρ_nn : 0 ≤ ρP + εx + ρQ := by linarith
  have hj_mem : ∀ (i : Fin P.n) (k : Fin (idxSub i).n),
      Q.pts (jIdx i k).castSucc ∈ Icc (P.pts i.castSucc) (P.pts i.succ) ∧
      Q.pts (jIdx i k).succ ∈ Icc (P.pts i.castSucc) (P.pts i.succ) := fun i k ↦ by
    have hk : (k : ℕ) < (idxSub i).n := k.isLt
    have hn : (idxSub i).n = (idx i.succ).1 - (idx i.castSucc).1 :=
      subPartition_n Q (idx i.castSucc) (idx i.succ) (hidx_mono.monotone (Fin.castSucc_le_succ i))
    rw [← hidx_eq i.castSucc, ← hidx_eq i.succ]
    refine ⟨⟨Q.monotone ?_, Q.monotone ?_⟩, ⟨Q.monotone ?_, Q.monotone ?_⟩⟩ <;>
      · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, jIdx]; omega
  let Φ : Fin Q.n → ℝ := fun j ↦
    (⨆ y ∈ trajectoryTube xBar (Q.pts j.castSucc) (Q.pts j.succ) δBar,
      ⨆ a ∈ (univ : Set Unit),
        Metric.hausdorffEDist (DmMF (Q.pts j.succ) y a) (DmMF (Q.pts j.castSucc) y a)).toReal
  have hA : |∑ i : Fin P.n, ∑ k : Fin (idxSub i).n,
      inner ℝ ((m (Q.pts (jIdx i k).succ) (ξ i) - m (Q.pts (jIdx i k).castSucc) (ξ i)) -
        (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) -
          m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k)))) (gp i)| ≤
      Cg * (ρP + εx + ρQ) * (cumVarEpsDelta DmMF xBar univ S δBar epsBar T).toReal := by
    have hterm : ∀ (i : Fin P.n) (k : Fin (idxSub i).n),
        |inner ℝ ((m (Q.pts (jIdx i k).succ) (ξ i) - m (Q.pts (jIdx i k).castSucc) (ξ i)) -
            (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) -
              m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k)))) (gp i)| ≤
          Cg * (ρP + εx + ρQ) * Φ (jIdx i k) := fun i k ↦ by
      let j := jIdx i k; let t₁ := Q.pts j.castSucc; let t₂ := Q.pts j.succ
      obtain ⟨ht₁, ht₂⟩ := hj_mem i k
      obtain ⟨τi, hτi, hτi_d⟩ := mem_trajectoryTube.mp (hξ i)
      obtain ⟨τj, hτj, hτj_d⟩ := mem_trajectoryTube.mp (hζ j)
      have hτjP : τj ∈ Icc (P.pts i.castSucc) (P.pts i.succ) :=
        ⟨ht₁.1.trans hτj.1, hτj.2.trans ht₂.2⟩
      have hPi := P.pts_mem_Icc i.castSucc; have hPs := P.pts_mem_Icc i.succ
      have hτiST : τi ∈ Icc S T := ⟨hPi.1.trans hτi.1, hτi.2.trans hPs.2⟩
      have hτjST : τj ∈ Icc S T := ⟨hPi.1.trans hτjP.1, hτjP.2.trans hPs.2⟩
      have hcb : ∀ u ∈ Icc (P.pts i.castSucc) (P.pts i.succ),
          ξ i ∈ Metric.closedBall (xBar u) (δBar / 2) ∧
          ζ j ∈ Metric.closedBall (xBar u) (δBar / 2) := fun u hu ↦ by
        have huST : u ∈ Icc S T := ⟨hPi.1.trans hu.1, hu.2.trans hPs.2⟩
        have hdi : |τi - u| ≤ P.mesh := abs_le.mpr
          ⟨by linarith [hτi.1, hu.2, P.step_le_mesh i],
           by linarith [hτi.2, hu.1, P.step_le_mesh i]⟩
        have hdj : |τj - u| ≤ P.mesh := abs_le.mpr
          ⟨by linarith [hτjP.1, hu.2, P.step_le_mesh i],
           by linarith [hτjP.2, hu.1, P.step_le_mesh i]⟩
        refine ⟨Metric.mem_closedBall.mpr ((dist_triangle _ (xBar τi) _).trans (by
            linarith [Metric.mem_closedBall.mp hτi_d, hxMod τi hτiST u huST hdi])),
          Metric.mem_closedBall.mpr ((dist_triangle _ (xBar τj) _).trans (by
            linarith [Metric.mem_closedBall.mp hτj_d, hxMod τj hτjST u huST hdj]))⟩
      have hcb₁ := hcb t₁ ht₁; have hcb₂ := hcb t₂ ht₂; have hh : δBar / 2 < δ' := by linarith
      let Tj := ⨆ y ∈ trajectoryTube xBar t₁ t₂ δBar, ⨆ a ∈ (univ : Set Unit),
        Metric.hausdorffEDist (DmMF t₂ y a) (DmMF t₁ y a)
      have hmvt := norm_diff_sub_diff_le_of_segment hm_c1 (Q.pts_mem_Icc j.castSucc)
        (Q.pts_mem_Icc j.succ)
        ⟨Metric.closedBall_subset_ball hh hcb₁.1, Metric.closedBall_subset_ball hh hcb₁.2⟩
        ⟨Metric.closedBall_subset_ball hh hcb₂.1, Metric.closedBall_subset_ball hh hcb₂.2⟩
        (fun x hx ↦ mem_trajectoryTube.mpr ⟨t₁, ⟨le_rfl, (Q.step_lt j).le⟩,
          Metric.closedBall_subset_closedBall (by linarith)
            ((convex_closedBall (xBar t₁) (δBar / 2)).segment_subset hcb₁.2 hcb₁.1 hx)⟩)
        (lt_of_le_of_lt (iSup_hausdorffEDist_le_partVarSum DmMF xBar univ δBar Q j) hpDm)
        (fun x hx ↦ le_iSup₂_of_le x hx (le_iSup₂_of_le () (mem_univ ()) le_rfl))
      have hdξζ : ‖ξ i - ζ j‖ ≤ ρP + εx + ρQ := by
        rw [← dist_eq_norm]
        have hdt : |τi - τj| ≤ P.mesh := abs_le.mpr
          ⟨by linarith [hτi.1, hτjP.2, P.step_le_mesh i],
           by linarith [hτi.2, hτjP.1, P.step_le_mesh i]⟩
        calc dist (ξ i) (ζ j)
            ≤ dist (ξ i) (xBar τi) + (dist (xBar τi) (xBar τj) + dist (xBar τj) (ζ j)) :=
              (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
          _ ≤ ρP + (εx + ρQ) := add_le_add (Metric.mem_closedBall.mp hτi_d)
              (add_le_add (hxMod τi hτiST τj hτjST hdt)
                (dist_comm (xBar τj) (ζ j) ▸ Metric.mem_closedBall.mp hτj_d))
          _ = ρP + εx + ρQ := by ring
      calc |inner ℝ ((m t₂ (ξ i) - m t₁ (ξ i)) - (m t₂ (ζ j) - m t₁ (ζ j))) (gp i)|
          ≤ ‖(m t₂ (ξ i) - m t₁ (ξ i)) - (m t₂ (ζ j) - m t₁ (ζ j))‖ * ‖gp i‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (Tj.toReal * (ρP + εx + ρQ)) * Cg := mul_le_mul
            (hmvt.trans (mul_le_mul_of_nonneg_left hdξζ ENNReal.toReal_nonneg)) (hCg _)
            (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg hρ_nn)
        _ = Cg * (ρP + εx + ρQ) * Φ j := by dsimp [Φ, Tj, j, t₁, t₂]; ring
    have hΦ_le : ∑ j : Fin Q.n, Φ j ≤ (cumVarEpsDelta DmMF xBar univ S δBar epsBar T).toReal :=
      (sum_le_toReal_partVarSum DmMF xBar univ Q hpDm Φ (fun _ ↦ ENNReal.toReal_nonneg)
        fun _ ↦ ENNReal.ofReal_toReal_le).trans
        (ENNReal.toReal_mono hDm_fin.ne (partVarSum_le_cumVarEpsDelta Q hQmesh))
    have hCg_nn : 0 ≤ Cg := (norm_nonneg _).trans (hCg ⟨P.pts 0, P.pts_mem_Icc 0⟩)
    calc |∑ i : Fin P.n, ∑ k : Fin (idxSub i).n, _|
        ≤ ∑ i : Fin P.n, ∑ k : Fin (idxSub i).n, Cg * (ρP + εx + ρQ) * Φ (jIdx i k) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm i k))
      _ = Cg * (ρP + εx + ρQ) * ∑ j : Fin Q.n, Φ j := by
          simp_rw [← Finset.mul_sum]; congr 1
          exact (sum_fin_eq_sum_subPartition_of_idx P Q idx hidx_eq hidx_mono Φ).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hΦ_le (mul_nonneg hCg_nn hρ_nn)
  let Ψ : Fin Q.n → ℝ := fun j ↦ ‖m (Q.pts j.succ) (ζ j) - m (Q.pts j.castSucc) (ζ j)‖
  have hE : |∑ i : Fin P.n, ∑ k : Fin (idxSub i).n,
      inner ℝ (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) -
        m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k))) (gp i - gq (jIdx i k))| ≤
      ηg * (cumVarEpsDelta mMF xBar univ S δBar epsBar T).toReal := by
    have hterm : ∀ (i : Fin P.n) (k : Fin (idxSub i).n),
        |inner ℝ (m (Q.pts (jIdx i k).succ) (ζ (jIdx i k)) -
              m (Q.pts (jIdx i k).castSucc) (ζ (jIdx i k))) (gp i - gq (jIdx i k))| ≤
          ηg * Ψ (jIdx i k) := fun i k ↦ by
      have hdiff : |P.pts i.castSucc - Q.pts (jIdx i k).castSucc| ≤ P.mesh := abs_le.mpr
        ⟨by linarith [(hj_mem i k).1.2, P.step_le_mesh i],
         by linarith [(hj_mem i k).1.1, P.mesh_nonneg]⟩
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (hgMod (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc) (Q.pts (jIdx i k).castSucc)
          (Q.pts_mem_Icc (jIdx i k).castSucc) hdiff)
        (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hΨ_le : ∑ j : Fin Q.n, Ψ j ≤ (cumVarEpsDelta mMF xBar univ S δBar epsBar T).toReal :=
      (sum_le_toReal_partVarSum mMF xBar univ Q hpm Ψ (fun _ ↦ norm_nonneg _) fun j ↦
        le_iSup₂_of_le (ζ j) (trajectoryTube_mono_radius xBar _ _ (by linarith) (hζ j))
          (le_iSup₂_of_le () (mem_univ ()) (by
            dsimp [Ψ, mMF]; rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm]))).trans
        (ENNReal.toReal_mono hm_fin.ne (partVarSum_le_cumVarEpsDelta Q hQmesh))
    have hη_nn : 0 ≤ ηg := by
      simpa using (norm_nonneg _).trans (hgMod (P.pts 0) (P.pts_mem_Icc 0) (P.pts 0)
        (P.pts_mem_Icc 0) (by simpa using P.mesh_nonneg))
    calc |∑ i : Fin P.n, ∑ k : Fin (idxSub i).n, _|
        ≤ ∑ i : Fin P.n, ∑ k : Fin (idxSub i).n, ηg * Ψ (jIdx i k) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm i k))
      _ = ηg * ∑ j : Fin Q.n, Ψ j := by
          simp_rw [← Finset.mul_sum]; congr 1
          exact (sum_fin_eq_sum_subPartition_of_idx P Q idx hidx_eq hidx_mono Ψ).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hΨ_le hη_nn
  exact (abs_add_le _ _).trans ((add_le_add hA hE).trans_eq (add_comm _ _))

private lemma exists_small_mesh_rho_bound {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (hST : S ≤ T) (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) {ε : ℝ} (hε : 0 < ε) :
    ∃ mMax > 0, ∃ ρMax > 0, ∀ (P₁ P₂ : IntervalPartition S T)
      (ξ₁ : Fin P₁.n → E) (ξ₂ : Fin P₂.n → E) (ρ₁ ρ₂ : ℝ),
      0 ≤ ρ₁ → 0 ≤ ρ₂ → P₁.mesh < mMax → P₂.mesh < mMax → ρ₁ < ρMax → ρ₂ < ρMax →
      (∀ i, ξ₁ i ∈ trajectoryTube xBar (P₁.pts i.castSucc) (P₁.pts i.succ) ρ₁) →
      (∀ i, ξ₂ i ∈ trajectoryTube xBar (P₂.pts i.castSucc) (P₂.pts i.succ) ρ₂) →
      |pairVecMeasure (discretePartialMeasure m P₁ ξ₁) g -
        pairVecMeasure (discretePartialMeasure m P₂ ξ₂) g| < ε := by
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, hfin₁⟩ := hm_bv.exists_delta_eps_lt_top
  obtain ⟨δ₂, hδ₂, ε₂, hε₂, hfin₂⟩ := hDm_bv.exists_delta_eps_lt_top
  let δBar := min (min δ₁ δ₂) (δ' / 2); let epsBar := min ε₁ ε₂
  have hm_fin := HasBoundedVariationAlong.cumVarEpsDelta_lt_top (δ := δBar) (ε := epsBar) hfin₁
    ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left _ _) ⟨hST, le_rfl⟩
  have hDm_fin := HasBoundedVariationAlong.cumVarEpsDelta_lt_top (δ := δBar) (ε := epsBar) hfin₂
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) ⟨hST, le_rfl⟩
  let M :=
    (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δBar epsBar T).toReal + 1
  let D :=
    (cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x})
      xBar univ S δBar epsBar T).toReal + 1
  let Cg : ℝ := ‖g‖ + 1
  have hM_pos : 0 < M := by positivity
  have hD_pos : 0 < D := by positivity
  have hCg_pos : 0 < Cg := by linarith [norm_nonneg g]
  have hCg : ∀ t : Icc S T, ‖g t‖ ≤ Cg := fun t ↦ (g.norm_coe_le_norm t).trans (by linarith)
  let ηg : ℝ := ε / (4 * M); let εx : ℝ := min (δBar / 4) (ε / (12 * Cg * D))
  have hδBar_pos : 0 < δBar := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hηg_pos : 0 < ηg := div_pos hε (by positivity)
  have hεx_pos : 0 < εx := lt_min (by linarith) (div_pos hε (by positivity))
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hxBar) εx hεx_pos
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ηg hηg_pos
  refine ⟨min epsBar ((min δx δg) / 2), lt_min (lt_min hε₁ hε₂) (half_pos (lt_min hδx_pos hδg_pos)),
    min (δBar / 4) (ε / (12 * Cg * D)), lt_min (by linarith) (div_pos hε (by positivity)), ?_⟩
  intro P₁ P₂ ξ₁ ξ₂ ρ₁ ρ₂ hρ₁_nn hρ₂_nn hm1 hm2 hr1 hr2 hξ₁ hξ₂
  let Q := P₁.commonRefinement P₂; let ζ : Fin Q.n → E := fun k ↦ xBar (Q.pts k.castSucc)
  have hζ : ∀ k, ζ k ∈ trajectoryTube xBar (Q.pts k.castSucc) (Q.pts k.succ) 0 := fun k ↦
    mem_trajectoryTube.mpr ⟨Q.pts k.castSucc, ⟨le_rfl, (Q.step_lt k).le⟩, by simp [ζ]⟩
  have hQm : Q.mesh ≤ epsBar :=
    (IntervalPartition.mesh_commonRefinement_le_left _ _).trans (hm1.le.trans (min_le_left _ _))
  have hxM : ∀ {P : IntervalPartition S T}, P.mesh < min epsBar ((min δx δg) / 2) →
      ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, |u - v| ≤ P.mesh → dist (xBar u) (xBar v) ≤ εx :=
    fun {P} hm u hu v hv huv ↦ (hδx u hu v hv (by
      rw [Real.dist_eq]; exact huv.trans_lt (hm.trans_le ((min_le_right _ _).trans
        ((half_le_self (lt_min hδx_pos hδg_pos).le).trans (min_le_left _ _)))))).le
  have hgM : ∀ {P : IntervalPartition S T}, P.mesh < min epsBar ((min δx δg) / 2) →
      ∀ (u : ℝ) (hu : u ∈ Icc S T) (v : ℝ) (hv : v ∈ Icc S T),
        |u - v| ≤ P.mesh → ‖g ⟨u, hu⟩ - g ⟨v, hv⟩‖ ≤ ηg := fun {P} hm u hu v hv huv ↦ by
    rw [← dist_eq_norm]; refine (hδg (?_ : dist (⟨u, hu⟩ : Icc S T) ⟨v, hv⟩ < δg)).le
    change dist u v < δg; rw [Real.dist_eq]; exact huv.trans_lt (hm.trans_le
      ((min_le_right _ _).trans
        ((half_le_self (lt_min hδx_pos hδg_pos).le).trans (min_le_right _ _))))
  have hbd1 := cauchy_bound_of_subset hm_c1 ((min_le_right _ _).trans_lt (by linarith)) hm_fin
    hDm_fin (by rw [IntervalPartition.toFinset_commonRefinement]; exact Finset.subset_union_left)
    hρ₁_nn le_rfl (hr1.le.trans (min_le_left _ _)) (by positivity) hQm hξ₁ hζ (min_le_left _ _)
    (hxM hm1) g (hgM hm1) hCg
  have hbd2 := cauchy_bound_of_subset hm_c1 ((min_le_right _ _).trans_lt (by linarith)) hm_fin
    hDm_fin (by rw [IntervalPartition.toFinset_commonRefinement]; exact Finset.subset_union_right)
    hρ₂_nn le_rfl (hr2.le.trans (min_le_left _ _)) (by positivity) hQm hξ₂ hζ (min_le_left _ _)
    (hxM hm2) g (hgM hm2) hCg
  have hη_bd : ηg * (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x})
      xBar univ S δBar epsBar T).toReal ≤ ε / 4 := by
    calc ηg * (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δBar epsBar T).toReal
        ≤ ηg * M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hηg_pos.le
      _ = ε / 4 := by dsimp [ηg]; field_simp
  have hD_bd : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < min (δBar / 4) (ε / (12 * Cg * D)) →
      Cg * (ρ + εx + 0) * (cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x})
        xBar univ S δBar epsBar T).toReal < ε / 4 := fun {ρ} hρ_nn hr ↦ by
    have hsum_lt : ρ + εx + 0 < ε / (6 * Cg * D) := by
      have : ε / (12 * Cg * D) + ε / (12 * Cg * D) = ε / (6 * Cg * D) := by field_simp; norm_num
      linarith [hr.trans_le (min_le_right _ _), min_le_right (δBar / 4) (ε / (12 * Cg * D))]
    calc Cg * (ρ + εx + 0) * (cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x})
          xBar univ S δBar epsBar T).toReal
        ≤ Cg * (ρ + εx + 0) * D := mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hCg_pos.le (by linarith))
      _ < Cg * (ε / (6 * Cg * D)) * D :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsum_lt hCg_pos) hD_pos
      _ = ε / 6 := by field_simp
      _ < ε / 4 := by linarith
  have htri : |pairVecMeasure (discretePartialMeasure m P₁ ξ₁) g -
        pairVecMeasure (discretePartialMeasure m P₂ ξ₂) g| ≤
      |pairVecMeasure (discretePartialMeasure m P₁ ξ₁) g -
          pairVecMeasure (discretePartialMeasure m Q ζ) g| +
        |pairVecMeasure (discretePartialMeasure m P₂ ξ₂) g -
          pairVecMeasure (discretePartialMeasure m Q ζ) g| := by
    rw [abs_sub_comm (pairVecMeasure (discretePartialMeasure m P₂ ξ₂) g)]; exact abs_sub_le _ _ _
  linarith [htri, hbd1, hbd2, hη_bd, hD_bd hρ₁_nn hr1, hD_bd hρ₂_nn hr2]

private lemma tendsto_pairVecMeasure_sub_eq_zero {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (P₁ P₂ : ℕ → IntervalPartition S T) (hP₁ : Tendsto (fun j ↦ (P₁ j).mesh) atTop (𝓝 0))
    (hP₂ : Tendsto (fun j ↦ (P₂ j).mesh) atTop (𝓝 0))
    (ρ₁ ρ₂ : ℕ → ℝ) (hρ₁_nn : ∀ j, 0 ≤ ρ₁ j) (hρ₂_nn : ∀ j, 0 ≤ ρ₂ j)
    (hρ₁ : Tendsto ρ₁ atTop (𝓝 0)) (hρ₂ : Tendsto ρ₂ atTop (𝓝 0))
    (ξ₁ : ∀ j, Fin (P₁ j).n → E) (ξ₂ : ∀ j, Fin (P₂ j).n → E)
    (hξ₁ : ∀ j i, ξ₁ j i ∈ trajectoryTube xBar ((P₁ j).pts i.castSucc) ((P₁ j).pts i.succ) (ρ₁ j))
    (hξ₂ : ∀ j i, ξ₂ j i ∈ trajectoryTube xBar ((P₂ j).pts i.castSucc) ((P₂ j).pts i.succ) (ρ₂ j))
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) :
    Tendsto (fun j ↦ pairVecMeasure (discretePartialMeasure m (P₁ j) (ξ₁ j)) g -
      pairVecMeasure (discretePartialMeasure m (P₂ j) (ξ₂ j)) g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨mMax, hmMax, ρMax, hρMax, hbound⟩ := exists_small_mesh_rho_bound m xBar hxBar hδ'
    hm_c1 hm_bv hDm_bv (P₁ 0).le g hε
  rw [Metric.tendsto_atTop] at hP₁ hP₂ hρ₁ hρ₂
  obtain ⟨J₁, hJ₁⟩ := hP₁ mMax hmMax; obtain ⟨J₂, hJ₂⟩ := hP₂ mMax hmMax
  obtain ⟨J₃, hJ₃⟩ := hρ₁ ρMax hρMax; obtain ⟨J₄, hJ₄⟩ := hρ₂ ρMax hρMax
  refine ⟨max (max J₁ J₂) (max J₃ J₄), fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hbound (P₁ j) (P₂ j) (ξ₁ j) (ξ₂ j) (ρ₁ j) (ρ₂ j) (hρ₁_nn j) (hρ₂_nn j)
    (by simpa [Real.dist_eq, abs_of_nonneg (P₁ j).mesh_nonneg] using
      hJ₁ j ((le_max_left J₁ J₂).trans (le_max_left _ _) |>.trans hj))
    (by simpa [Real.dist_eq, abs_of_nonneg (P₂ j).mesh_nonneg] using
      hJ₂ j ((le_max_right J₁ J₂).trans (le_max_left _ _) |>.trans hj))
    (by simpa [Real.dist_eq, abs_of_nonneg (hρ₁_nn j)] using
      hJ₃ j ((le_max_left J₃ J₄).trans (le_max_right _ _) |>.trans hj))
    (by simpa [Real.dist_eq, abs_of_nonneg (hρ₂_nn j)] using
      hJ₄ j ((le_max_right J₃ J₄).trans (le_max_right _ _) |>.trans hj))
    (hξ₁ j) (hξ₂ j)

private lemma cauchySeq_pairVecMeasure {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (P : ℕ → IntervalPartition S T) (hP : Tendsto (fun j ↦ (P j).mesh) atTop (𝓝 0))
    (ρ : ℕ → ℝ) (hρ_nn : ∀ j, 0 ≤ ρ j) (hρ : Tendsto ρ atTop (𝓝 0))
    (ξ : ∀ j, Fin (P j).n → E)
    (hξ : ∀ j i, ξ j i ∈ trajectoryTube xBar ((P j).pts i.castSucc) ((P j).pts i.succ) (ρ j))
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) :
    CauchySeq fun j ↦ pairVecMeasure (discretePartialMeasure m (P j) (ξ j)) g := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨mMax, hmMax, ρMax, hρMax, hbound⟩ := exists_small_mesh_rho_bound m xBar hxBar hδ'
    hm_c1 hm_bv hDm_bv (P 0).le g hε
  rw [Metric.tendsto_atTop] at hP hρ
  obtain ⟨J₁, hJ₁⟩ := hP mMax hmMax; obtain ⟨J₂, hJ₂⟩ := hρ ρMax hρMax
  refine ⟨max J₁ J₂, fun i hi j hj ↦ ?_⟩
  rw [Real.dist_eq]
  exact hbound (P i) (P j) (ξ i) (ξ j) (ρ i) (ρ j) (hρ_nn i) (hρ_nn j)
    (by simpa [Real.dist_eq, abs_of_nonneg (P i).mesh_nonneg] using
      hJ₁ i ((le_max_left J₁ J₂).trans hi))
    (by simpa [Real.dist_eq, abs_of_nonneg (P j).mesh_nonneg] using
      hJ₁ j ((le_max_left J₁ J₂).trans hj))
    (by simpa [Real.dist_eq, abs_of_nonneg (hρ_nn i)] using
      hJ₂ i ((le_max_right J₁ J₂).trans hi))
    (by simpa [Real.dist_eq, abs_of_nonneg (hρ_nn j)] using
      hJ₂ j ((le_max_right J₁ J₂).trans hj))
    (hξ i) (hξ j)

private lemma tendsto_fin_sum_add {α : Type*} {n : ℕ} {l : Filter α}
    {f : Fin n → α → ℝ} {L : Fin n → ℝ} (hf : ∀ k, Tendsto (f k) l (𝓝 (L k))) :
    Tendsto (fun x ↦ ∑ k : Fin n, f k x) l (𝓝 (∑ k : Fin n, L k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun k ↦ hf k.castSucc).add (hf (Fin.last n))

/-- Weak-* existence and total-variation bound for the partial variation measure: for any
sequence of partitions of `[S, T]` with vanishing mesh and sample vectors converging into
the reference trajectory `x̄`, the discrete step measures converge weak-* to a vector-valued
signed Radon measure bounded in total variation by the cumulative variation of `m`. -/
theorem exists_partialVarMeasure_weakStar {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (P : ℕ → IntervalPartition S T) (hP : Tendsto (fun j ↦ (P j).mesh) atTop (𝓝 0))
    (ρ : ℕ → ℝ) (hρ_nn : ∀ j, 0 ≤ ρ j) (hρ : Tendsto ρ atTop (𝓝 0))
    (ξ : ∀ j, Fin (P j).n → E)
    (hξ : ∀ j i, ξ j i ∈ trajectoryTube xBar ((P j).pts i.castSucc) ((P j).pts i.succ) (ρ j)) :
    ∃ μ : Fin r → RadonSignedMeasure (Icc S T),
      (∀ g : C(Icc S T, EuclideanSpace ℝ (Fin r)),
        Tendsto (fun j ↦ pairVecMeasure (discretePartialMeasure m (P j) (ξ j)) g)
          atTop (𝓝 (pairVecMeasure μ g))) ∧
      (∀ k : Fin r, ‖μ k‖ ≤ (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T).toReal) := by
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun t x _ ↦ {m t x}
  obtain ⟨δBar, hδBar_pos, epsBar, hepsBar_pos, hm_fin⟩ := hm_bv.exists_delta_eps_lt_top
  let M : ℝ := (cumVarEpsDelta mMF xBar univ S δBar epsBar T).toReal
  have hcoord_ex : ∀ k : Fin r, ∃ μk : RadonSignedMeasure (Icc S T), ∀ f : C(Icc S T, ℝ),
      Tendsto (fun j ↦ (signedRieszMarkovEquiv (K := Icc S T)).symm
        (discretePartialMeasure m (P j) (ξ j) k) f)
        atTop (𝓝 ((signedRieszMarkovEquiv (K := Icc S T)).symm μk f)) := fun k ↦ by
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hP epsBar hepsBar_pos
    obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hρ δBar hδBar_pos
    let J := max J₁ J₂
    let seq : ℕ → WeakDual ℝ C(Icc S T, ℝ) := fun n ↦ StrongDual.toWeakDual
      ((signedRieszMarkovEquiv (K := Icc S T)).symm
        (discretePartialMeasure m (P (n + J)) (ξ (n + J)) k))
    have hseq_mem : ∀ n : ℕ, seq n ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ C(Icc S T, ℝ)) M := fun n ↦ by
      rw [mem_preimage]
      refine (mem_closedBall_iff_norm (E := StrongDual ℝ C(Icc S T, ℝ))).mpr ?_
      dsimp only [seq]
      rw [sub_zero, StrongDual.toStrongDual_toWeakDual,
        (signedRieszMarkovEquiv (K := Icc S T)).symm.norm_map]
      exact norm_discretePartialMeasure_le m xBar (P (n + J)) (ξ (n + J))
        (by simpa [Real.dist_eq, abs_of_nonneg (P (n + J)).mesh_nonneg] using
          (hJ₁ (n + J) (le_trans (le_max_left J₁ J₂) (Nat.le_add_left J n))).le)
        (fun i ↦ trajectoryTube_mono_radius xBar _ _ (by
          simpa [Real.dist_eq, abs_of_nonneg (hρ_nn (n + J))] using
            (hJ₂ (n + J) (le_trans (le_max_right J₁ J₂) (Nat.le_add_left J n))).le)
          (hξ (n + J) i))
        hm_fin k
    obtain ⟨ψ, _, φ, hφ_mono, hφ_tend⟩ :=
      WeakDual.isSeqCompact_closedBall ℝ C(Icc S T, ℝ) 0 M hseq_mem
    refine ⟨signedRieszMarkovEquiv ψ.toStrongDual, fun f ↦ ?_⟩
    rw [(signedRieszMarkovEquiv (K := Icc S T)).symm_apply_apply]
    have h_cauchy : CauchySeq (fun j ↦ (signedRieszMarkovEquiv (K := Icc S T)).symm
        (discretePartialMeasure m (P j) (ξ j) k) f) := by
      simp_rw [pairVecMeasure_coord_single]
      exact cauchySeq_pairVecMeasure m xBar hxBar hδ' hm_c1 hm_bv hDm_bv P hP ρ hρ_nn hρ ξ hξ
        ⟨fun t ↦ f t • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin r)),
          f.continuous.smul continuous_const⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_cauchy
    have hsub1 : Tendsto (fun i ↦ (signedRieszMarkovEquiv (K := Icc S T)).symm
        (discretePartialMeasure m (P (φ i + J)) (ξ (φ i + J)) k) f) atTop (𝓝 L) :=
      hL.comp ((tendsto_add_atTop_nat J).comp hφ_mono.tendsto_atTop)
    have hsub2 : Tendsto (fun i ↦ (signedRieszMarkovEquiv (K := Icc S T)).symm
        (discretePartialMeasure m (P (φ i + J)) (ξ (φ i + J)) k) f) atTop (𝓝 (ψ f)) :=
      (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hφ_tend) f
    change Tendsto _ atTop (𝓝 (ψ f))
    rwa [tendsto_nhds_unique hsub1 hsub2] at hL
  choose μ hμ_tend using hcoord_ex
  refine ⟨μ, fun g ↦ ?_, fun k ↦ ?_⟩
  · rw [pairVecMeasure_apply]; simp_rw [pairVecMeasure_apply]
    exact tendsto_fin_sum_add fun k ↦ hμ_tend k _
  · have h_ev_bound : ∀ δ ∈ Ioo (0 : ℝ) δBar, ∀ ε ∈ Ioo (0 : ℝ) epsBar,
        ‖μ k‖ ≤ (cumVarEpsDelta mMF xBar univ S δ ε T).toReal := fun δ hδ ε hε ↦ by
      have hfin_δε := HasBoundedVariationAlong.cumVarEpsDelta_lt_top hm_fin hδ.2.le hε.2.le
        ⟨(P 0).le, le_rfl⟩
      rw [← (signedRieszMarkovEquiv (K := Icc S T)).symm.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
      obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hP ε hε.1
      obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hρ δ hδ.1
      have h_le : ∀ j ≥ max J₁ J₂, |(signedRieszMarkovEquiv (K := Icc S T)).symm
          (discretePartialMeasure m (P j) (ξ j) k) f| ≤
          (cumVarEpsDelta mMF xBar univ S δ ε T).toReal * ‖f‖ := fun j hj ↦ by
        have hnorm_j := norm_discretePartialMeasure_le m xBar (P j) (ξ j)
          (by simpa [Real.dist_eq, abs_of_nonneg (P j).mesh_nonneg] using
            (hJ₁ j ((le_max_left J₁ J₂).trans hj)).le)
          (fun i ↦ trajectoryTube_mono_radius xBar _ _ (by
            simpa [Real.dist_eq, abs_of_nonneg (hρ_nn j)] using
              (hJ₂ j ((le_max_right J₁ J₂).trans hj)).le) (hξ j i)) hfin_δε k
        rw [← (signedRieszMarkovEquiv (K := Icc S T)).symm.norm_map] at hnorm_j
        exact (ContinuousLinearMap.le_opNorm _ f).trans
          (mul_le_mul_of_nonneg_right hnorm_j (norm_nonneg f))
      simpa only [Real.norm_eq_abs] using le_of_tendsto
        ((continuous_abs.continuousAt.tendsto).comp (hμ_tend k f))
        (eventually_atTop.mpr ⟨max J₁ J₂, h_le⟩)
    have h_delta_bound : ∀ δ ∈ Ioo (0 : ℝ) δBar,
        ‖μ k‖ ≤ (cumVarDelta mMF xBar univ S δ T).toReal :=
      fun δ hδ ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_toReal_cumVarEpsDelta hepsBar_pos
          (HasBoundedVariationAlong.cumVarEpsDelta_lt_top hm_fin hδ.2.le le_rfl
            ⟨(P 0).le, le_rfl⟩))
        (by filter_upwards [Ioo_mem_nhdsGT hepsBar_pos] with ε hε; exact h_ev_bound δ hδ ε hε)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_toReal_cumVarDelta hδBar_pos
      ((cumVarDelta_le_cumVarEpsDelta mMF xBar univ S δBar hepsBar_pos T).trans_lt hm_fin)) ?_
    filter_upwards [Ioo_mem_nhdsGT hδBar_pos] with δ hδ; exact h_delta_bound δ hδ

/-- Uniqueness of the weak-* limit of discrete partial variation approximations across any two
admissible partition-and-sample sequences. -/
theorem weakStar_partialVarMeasure_unique {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (P₁ P₂ : ℕ → IntervalPartition S T) (hP₁ : Tendsto (fun j ↦ (P₁ j).mesh) atTop (𝓝 0))
    (hP₂ : Tendsto (fun j ↦ (P₂ j).mesh) atTop (𝓝 0))
    (ρ₁ ρ₂ : ℕ → ℝ) (hρ₁_nn : ∀ j, 0 ≤ ρ₁ j) (hρ₂_nn : ∀ j, 0 ≤ ρ₂ j)
    (hρ₁ : Tendsto ρ₁ atTop (𝓝 0)) (hρ₂ : Tendsto ρ₂ atTop (𝓝 0))
    (ξ₁ : ∀ j, Fin (P₁ j).n → E) (ξ₂ : ∀ j, Fin (P₂ j).n → E)
    (hξ₁ : ∀ j i, ξ₁ j i ∈ trajectoryTube xBar ((P₁ j).pts i.castSucc) ((P₁ j).pts i.succ) (ρ₁ j))
    (hξ₂ : ∀ j i, ξ₂ j i ∈ trajectoryTube xBar ((P₂ j).pts i.castSucc) ((P₂ j).pts i.succ) (ρ₂ j))
    {μ₁ μ₂ : Fin r → RadonSignedMeasure (Icc S T)}
    (hμ₁ : ∀ g : C(Icc S T, EuclideanSpace ℝ (Fin r)),
      Tendsto (fun j ↦ pairVecMeasure (discretePartialMeasure m (P₁ j) (ξ₁ j)) g)
        atTop (𝓝 (pairVecMeasure μ₁ g)))
    (hμ₂ : ∀ g : C(Icc S T, EuclideanSpace ℝ (Fin r)),
      Tendsto (fun j ↦ pairVecMeasure (discretePartialMeasure m (P₂ j) (ξ₂ j)) g)
        atTop (𝓝 (pairVecMeasure μ₂ g))) : μ₁ = μ₂ := by
  ext k : 1; apply (signedRieszMarkovEquiv (K := Icc S T)).symm.injective; ext f
  let g : C(Icc S T, EuclideanSpace ℝ (Fin r)) :=
    ⟨fun t ↦ f t • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin r)),
      f.continuous.smul continuous_const⟩
  rw [pairVecMeasure_coord_single μ₁ k f, pairVecMeasure_coord_single μ₂ k f, ← sub_eq_zero]
  exact tendsto_nhds_unique ((hμ₁ g).sub (hμ₂ g))
    (tendsto_pairVecMeasure_sub_eq_zero m xBar hxBar hδ'
      hm_c1 hm_bv hDm_bv P₁ P₂ hP₁ hP₂ ρ₁ ρ₂ hρ₁_nn hρ₂_nn hρ₁ hρ₂ ξ₁ ξ₂ hξ₁ hξ₂ g)

/-- The mesh of the uniform `(j + 1)`-step partition of `[S, T]` tends to `0` as `j → ∞`. -/
theorem tendsto_mesh_uniform {S T : ℝ} (hST : S < T) :
    Tendsto
      (fun j : ℕ ↦ (IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).mesh)
      atTop (𝓝 0) := by
  rw [show (fun j : ℕ ↦ (IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).mesh) =
      fun j : ℕ ↦ (T - S) * (1 / ((j : ℝ) + 1)) from funext fun j ↦ by
    rw [IntervalPartition.mesh_uniform hST (Nat.succ_pos j), Nat.cast_succ,
      div_eq_mul_inv, one_div]]
  simpa only [mul_zero] using (tendsto_const_nhds (x := T - S)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma canonical_uniform_exists {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (hST : S < T) :
    ∃ μ : Fin r → RadonSignedMeasure (Icc S T),
      (∀ g : C(Icc S T, EuclideanSpace ℝ (Fin r)), Tendsto (fun j ↦ pairVecMeasure
        (discretePartialMeasure m (IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j))
          (fun i ↦ xBar
            ((IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).pts i.castSucc)))
        g) atTop (𝓝 (pairVecMeasure μ g))) ∧
      (∀ k : Fin r, ‖μ k‖ ≤ (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T).toReal) :=
  exists_partialVarMeasure_weakStar m xBar hxBar hδ' hm_c1 hm_bv hDm_bv
    (fun j ↦ IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)) (tendsto_mesh_uniform hST)
    (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds
    (fun j i ↦ xBar ((IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).pts i.castSucc))
    (fun j i ↦ mem_trajectoryTube.mpr ⟨(IntervalPartition.uniform hST (j + 1)
      (Nat.succ_pos j)).pts i.castSucc, ⟨le_rfl,
      ((IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).step_lt i).le⟩, by simp⟩)

/-- The canonical partial variation measure on `[S, T]`, defined as the unique weak-* limit of
discrete Dirac step approximations when `S < T` under continuous differentiability and bounded
variation along `x̄`, and `0` otherwise. -/
noncomputable def partialVarMeasure
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E) (S T : ℝ) :
    Fin r → RadonSignedMeasure (Icc S T) := by
  classical
  exact if h : ContinuousOn xBar (Icc S T) ∧
      (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ')) ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T ∧
      S < T then
    Classical.choose (canonical_uniform_exists m xBar h.1 h.2.1.choose_spec.1
      h.2.1.choose_spec.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

/-- When `T ≤ S`, `partialVarMeasure` vanishes identically. -/
theorem partialVarMeasure_eq_zero_of_le
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E) {S T : ℝ} (hTS : T ≤ S) :
    partialVarMeasure m xBar S T = 0 := by
  classical
  rw [partialVarMeasure, dite_eq_right_iff]
  rintro ⟨_, _, _, _, hST⟩; exact (hTS.not_gt hST).elim

/-- When the continuity, `C¹`, bounded-variation, or non-degeneracy hypotheses fail,
`partialVarMeasure` vanishes identically. -/
theorem partialVarMeasure_eq_zero_of_not
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E) (S T : ℝ)
    (hnot : ¬ (ContinuousOn xBar (Icc S T) ∧
      (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ')) ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T ∧
      S < T)) :
    partialVarMeasure m xBar S T = 0 := by
  classical
  rw [partialVarMeasure, dite_eq_right_iff]
  exact fun h ↦ absurd h hnot

/-- Universal weak-* convergence to `partialVarMeasure` along every sequence of partitions of
`[S, T]` with vanishing mesh and sample points converging into the reference trajectory `x̄`. -/
theorem tendsto_pairVecMeasure_partialVarMeasure {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (P : ℕ → IntervalPartition S T) (hP : Tendsto (fun j ↦ (P j).mesh) atTop (𝓝 0))
    (ρ : ℕ → ℝ) (hρ_nn : ∀ j, 0 ≤ ρ j) (hρ : Tendsto ρ atTop (𝓝 0))
    (ξ : ∀ j, Fin (P j).n → E)
    (hξ : ∀ j i, ξ j i ∈ trajectoryTube xBar ((P j).pts i.castSucc) ((P j).pts i.succ) (ρ j))
    (g : C(Icc S T, EuclideanSpace ℝ (Fin r))) :
    Tendsto (fun j ↦ pairVecMeasure (discretePartialMeasure m (P j) (ξ j)) g)
      atTop (𝓝 (pairVecMeasure (partialVarMeasure m xBar S T) g)) := by
  classical
  rcases (P 0).le.eq_or_lt with hST_eq | hST
  · subst hST_eq
    have hn : ∀ j, (P j).n = 0 := fun j ↦ by
      by_contra hpos
      have hlt := (P j).strictMono (show (0 : Fin ((P j).n + 1)) < Fin.last (P j).n by
        simp [Fin.lt_def, Nat.pos_of_ne_zero hpos])
      rw [(P j).pts_zero, (P j).pts_last] at hlt; exact lt_irrefl _ hlt
    have hzd : ∀ j, discretePartialMeasure m (P j) (ξ j) = 0 := fun j ↦ by ext k; simp [hn j]
    rw [partialVarMeasure_eq_zero_of_le m xBar le_rfl]; simp_rw [hzd]; exact tendsto_const_nhds
  · have hcond : ContinuousOn xBar (Icc S T) ∧ (∃ δ' > 0, ∀ t ∈ Icc S T,
        ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ')) ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T ∧
        S < T := ⟨hxBar, ⟨δ', hδ', hm_c1⟩, hm_bv, hDm_bv, hST⟩
    have hspec := Classical.choose_spec (canonical_uniform_exists m xBar hcond.1
      hcond.2.1.choose_spec.1 hcond.2.1.choose_spec.2 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2)
    have hμ₀ : partialVarMeasure m xBar S T = Classical.choose (canonical_uniform_exists m xBar
        hcond.1 hcond.2.1.choose_spec.1 hcond.2.1.choose_spec.2 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2) := by rw [partialVarMeasure, dite_eq_left hcond]
    obtain ⟨μ, hμ_tend, _⟩ :=
      exists_partialVarMeasure_weakStar m xBar hxBar hδ' hm_c1 hm_bv hDm_bv P hP ρ hρ_nn hρ ξ hξ
    let Pu : ℕ → IntervalPartition S T :=
      fun j ↦ IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)
    have huniq := weakStar_partialVarMeasure_unique m xBar hxBar hδ' hm_c1 hm_bv hDm_bv P Pu hP
      (tendsto_mesh_uniform hST) ρ (fun _ ↦ 0) hρ_nn (fun _ ↦ le_rfl) hρ tendsto_const_nhds ξ
      (fun j i ↦ xBar ((Pu j).pts i.castSucc)) hξ (fun j i ↦ mem_trajectoryTube.mpr
        ⟨(Pu j).pts i.castSucc, ⟨le_rfl, ((Pu j).step_lt i).le⟩, by simp⟩) hμ_tend hspec.1
    rw [hμ₀, ← huniq]; exact hμ_tend g

/-- Any vector-valued signed Radon measure obtained as a weak-* limit of discrete step
approximations agrees with `partialVarMeasure`. -/
theorem partialVarMeasure_unique {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (P : ℕ → IntervalPartition S T) (hP : Tendsto (fun j ↦ (P j).mesh) atTop (𝓝 0))
    (ρ : ℕ → ℝ) (hρ_nn : ∀ j, 0 ≤ ρ j) (hρ : Tendsto ρ atTop (𝓝 0))
    (ξ : ∀ j, Fin (P j).n → E)
    (hξ : ∀ j i, ξ j i ∈ trajectoryTube xBar ((P j).pts i.castSucc) ((P j).pts i.succ) (ρ j))
    {μ : Fin r → RadonSignedMeasure (Icc S T)}
    (hμ : ∀ g : C(Icc S T, EuclideanSpace ℝ (Fin r)),
      Tendsto (fun j ↦ pairVecMeasure (discretePartialMeasure m (P j) (ξ j)) g)
        atTop (𝓝 (pairVecMeasure μ g))) : μ = partialVarMeasure m xBar S T :=
  weakStar_partialVarMeasure_unique m xBar hxBar hδ' hm_c1 hm_bv hDm_bv P P hP hP ρ ρ hρ_nn hρ_nn
    hρ hρ ξ ξ hξ hξ hμ (tendsto_pairVecMeasure_partialVarMeasure m xBar hxBar hδ' hm_c1 hm_bv
      hDm_bv P hP ρ hρ_nn hρ ξ hξ)

/-- Total-variation bound on each coordinate of `partialVarMeasure` by the cumulative variation
of `m` along `x̄`. -/
theorem norm_partialVarMeasure_le {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (k : Fin r) :
    ‖partialVarMeasure m xBar S T k‖ ≤
      (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T).toReal := by
  classical
  by_cases hST : S < T
  · have hcond : ContinuousOn xBar (Icc S T) ∧ (∃ δ' > 0, ∀ t ∈ Icc S T,
        ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ')) ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T ∧
        S < T := ⟨hxBar, ⟨δ', hδ', hm_c1⟩, hm_bv, hDm_bv, hST⟩
    have hspec := Classical.choose_spec (canonical_uniform_exists m xBar hcond.1
      hcond.2.1.choose_spec.1 hcond.2.1.choose_spec.2 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2)
    rw [partialVarMeasure, dite_eq_left hcond]; exact hspec.2 k
  · rw [partialVarMeasure_eq_zero_of_le m xBar (not_lt.mp hST), Pi.zero_apply, norm_zero]
    exact ENNReal.toReal_nonneg

end WeakStarExistence

end Papers.arxiv_1411_0155

end
