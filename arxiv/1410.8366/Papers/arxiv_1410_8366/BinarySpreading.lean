module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ralf Müller, Farokh
   Marvasti, "On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA",
   arXiv:1410.8366 (v1), https://arxiv.org/abs/1410.8366. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8366.AnalyticBounds
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Binary Antipodal Random Spreading (Section II-A, Appendix A, Lemmas 1–4, Theorems 1–2)

This module formalizes Section II (union bound and Hamming-weight decomposition), Section II-A
(Lemmas 1, 2, 3, and 4, Theorems 1 and 2, and the lower-bound corollary Eq. (45)), and Appendix A
(law invariance of `H x` across equal-weight ternary error vectors for i.i.d. symmetric spreading,
Eq. (84)) of Sedaghat, Müller, and Marvasti (`arXiv:1410.8366v1`).

## Main declarations

* `measurePreserving_curry_pi_generic`, `hasLaw_mulVec_eq_pi_rowSum`,
  `map_mulVec_eq_of_isIIDSymmetricSpreading`: Appendix A product-law formula (Eq. (84)) showing
  `P.map (fun ω ↦ (H ω).mulVec x)` depends only on `errorWeight x`.
* `lemma_3`, `lemma_3_symmetric_pdf`: Lemma 3 (Section II-A and Appendix A).
* `one_le_errorEnergy_of_odd_weight`, `lemma_1`: Lemma 1 (Section II-A, Eqs. (6)–(7)).
* `four_mul_errorWeight_div_le_errorEnergy_of_even_weight`, `lemma_2`, `lemma_4`:
  Lemma 2 (Eqs. (8)–(10)) and Lemma 4 (Section II-A).
* `theorem_2`: Theorem 2 (Section II-A, Eqs. (37)–(44)), almost-sure lower bound `η > γ` when
  `ζ < (4 - γ) / 8`.
* `binary_efficiency_lower_bound_cor`: Eq. (45) corollary, `η > 4 (1 - 2 ζ)` almost surely.
* `theorem_1`: Theorem 1 (Section II-A, Eqs. (11)–(36)), almost-sure convergence `η → 1` (and
  eventual exact stabilization `η = 1`) when `ζ < 3 / 8`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8366

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Generic product-measure currying and Appendix A / Lemma 3 -/

/-- Currying `(Fin N × Fin m → α) → (Fin N → Fin m → α)` preserves i.i.d. product probability
measures. -/
theorem measurePreserving_curry_pi_generic {α : Type*} [MeasurableSpace α]
    (N m : ℕ) (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (M : Fin N × Fin m → α) (ℓ : Fin N) (r : Fin m) ↦ M (ℓ, r))
      (Measure.pi fun _ : Fin N × Fin m ↦ μ)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦ μ) := by
  let f : (Fin N × Fin m → α) → (Fin N → Fin m → α) := fun M ℓ r ↦ M (ℓ, r)
  let g : (Fin N → Fin m → α) → (Fin N × Fin m → α) := fun Y p ↦ Y p.1 p.2
  have hf : Measurable f :=
    Measurable.of_eval fun ℓ ↦ Measurable.of_eval fun r ↦ measurable_pi_apply (ℓ, r)
  have hg : Measurable g :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hf, ?_⟩
  suffices hback :
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦ μ).map g =
        Measure.pi fun _ : Fin N × Fin m ↦ μ by
    rw [← hback, Measure.map_map hf hg]
    have hcomp : f ∘ g = id := rfl
    rw [hcomp, Measure.map_id]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
  have hpre :
      g ⁻¹' Set.univ.pi s =
        Set.univ.pi fun ℓ : Fin N ↦ Set.univ.pi fun r : Fin m ↦ s (ℓ, r) := by
    ext Y
    simp only [g, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h ℓ r ↦ h (ℓ, r), fun h ⟨ℓ, r⟩ ↦ h ℓ r⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Appendix A: Under `IsIIDSymmetricSpreading P H μ` (with `[IsProbabilityMeasure μ]`), for any
`x ∈ ternaryVectorsOfWeight K m`, `(H ·).mulVec x` is measurable and has law equal to the `N`-fold
product of the `m`-fold sum law of `μ`. -/
theorem hasLaw_mulVec_eq_pi_rowSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K m : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hH : IsIIDSymmetricSpreading P H μ)
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOfWeight K m) :
    HasLaw (fun ω ↦ (H ω).mulVec x)
      (Measure.pi fun _ : Fin N ↦
        (Measure.pi fun _ : Fin m ↦ μ).map (fun row : Fin m → ℝ ↦ ∑ r : Fin m, row r)) P := by
  have _ : IsProbabilityMeasure P := hH.1.isProbabilityMeasure
  rcases mem_ternaryVectorsOfWeight.mp hx with ⟨hx_ter, hx_wt⟩
  let S : Finset (Fin K) :=
    @Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ
  have hScard : S.card = m := by simpa [S, errorWeight_def] using hx_wt
  let e : Fin m ≃ S := (S.equivFinOfCardEq hScard).symm
  let φ : Fin N × Fin m → Fin N × Fin K := fun q ↦ (q.1, (e q.2).1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨ℓ₁, r₁⟩ ⟨ℓ₂, r₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.1 (e.injective (Subtype.ext h.2))
  have hind_sub : iIndepFun (fun q : Fin N × Fin m ↦ fun ω ↦ H ω (φ q).1 (φ q).2) P :=
    hH.1.precomp hφ_inj
  let g : Fin N × Fin m → ℝ → ℝ := fun q z ↦ x (e q.2).1 * z
  have hind_Z :
      iIndepFun (fun q : Fin N × Fin m ↦ fun ω ↦ g q (H ω (φ q).1 (φ q).2)) P :=
    hind_sub.comp g fun _ ↦ measurable_const_mul _
  have hZ_law :
      ∀ q : Fin N × Fin m,
        HasLaw (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) μ P := by
    intro q
    have hmem : (e q.2).1 ∈ S := (e q.2).2
    have hne0 : x (e q.2).1 ≠ 0 := by
      let _ : DecidablePred (fun k : Fin K ↦ x k ≠ 0) := Classical.decPred _
      exact (Finset.mem_filter.mp hmem).2
    have hbase := hH.2.2 (φ q).1 (φ q).2
    rcases hx_ter (e q.2).1 with hsign | hsign | hsign
    · refine ⟨(measurable_const_mul _).comp_aemeasurable hbase.aemeasurable, ?_⟩
      have hfun :
          (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) =
            (fun z : ℝ ↦ -z) ∘ (fun ω ↦ H ω (φ q).1 (φ q).2) := by
        ext ω
        dsimp [g]
        rw [hsign]
        ring
      rw [hfun,
        ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hbase.aemeasurable,
        hbase.map_eq, hH.2.1]
    · exact False.elim (hne0 hsign)
    · refine ⟨(measurable_const_mul _).comp_aemeasurable hbase.aemeasurable, ?_⟩
      have hfun : (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) = fun ω ↦ H ω (φ q).1 (φ q).2 := by
        ext ω
        dsimp [g]
        rw [hsign, one_mul]
      rw [hfun, hbase.map_eq]
  have hZ_aemeas : ∀ q : Fin N × Fin m, AEMeasurable (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) P :=
    fun q ↦ (hZ_law q).aemeasurable
  have hmap_flat :
      P.map (fun ω (q : Fin N × Fin m) ↦ g q (H ω (φ q).1 (φ q).2)) =
        Measure.pi fun _ : Fin N × Fin m ↦ μ := by
    rw [hind_Z.map_fun_eq_pi_map hZ_aemeas]
    simp_rw [(hZ_law _).map_eq]
  let sumMap : (Fin N → Fin m → ℝ) → (Fin N → ℝ) := fun Y ℓ ↦ ∑ r : Fin m, Y ℓ r
  have hsum_meas : Measurable sumMap := by
    refine Measurable.of_eval fun ℓ ↦ ?_
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (measurable_pi_apply r).comp (measurable_pi_apply ℓ)
  let curryMap : (Fin N × Fin m → ℝ) → (Fin N → Fin m → ℝ) := fun M ℓ r ↦ M (ℓ, r)
  have hcurry_mp := measurePreserving_curry_pi_generic N m μ
  have hmulVec_eq :
      (fun ω ↦ (H ω).mulVec x) =
        (sumMap ∘ curryMap) ∘ (fun ω (q : Fin N × Fin m) ↦ g q (H ω (φ q).1 (φ q).2)) := by
    ext ω ℓ
    change ∑ k : Fin K, H ω ℓ k * x k = ∑ r : Fin m, x (e r).1 * H ω ℓ (e r).1
    let _ : DecidablePred (fun k : Fin K ↦ x k ≠ 0) := Classical.decPred _
    have hfilter_sum :
        ∑ k : Fin K, H ω ℓ k * x k = ∑ k ∈ S, H ω ℓ k * x k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
      have hk0 : x k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hk0, mul_zero]
    rw [hfilter_sum, ← Finset.sum_attach S, ← Finset.univ_eq_attach,
      ← e.sum_comp (fun a : S ↦ H ω ℓ a.1 * x a.1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have htuple_aemeas :
      AEMeasurable (fun ω (q : Fin N × Fin m) ↦ g q (H ω (φ q).1 (φ q).2)) P :=
    AEMeasurable.of_eval hZ_aemeas
  refine ⟨?_, ?_⟩
  · rw [hmulVec_eq]
    exact (hsum_meas.comp hcurry_mp.measurable).comp_aemeasurable htuple_aemeas
  · rw [hmulVec_eq,
      ← AEMeasurable.map_map_of_aemeasurable (hsum_meas.comp hcurry_mp.measurable).aemeasurable
        htuple_aemeas,
      hmap_flat, ← Measure.map_map hsum_meas hcurry_mp.measurable, hcurry_mp.map_eq]
    have hpi_map := Measure.pi_map_pi
      (μ := fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦ μ)
      (f := fun _ (row : Fin m → ℝ) ↦ ∑ r : Fin m, row r)
      (fun _ ↦ (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).aemeasurable)
    simpa [sumMap] using hpi_map

/-- Appendix A: Equality of `P.map (fun ω ↦ (H ω).mulVec x)` for equal-weight ternary error
vectors without requiring a separate `[IsProbabilityMeasure μ]` hypothesis. -/
theorem map_mulVec_eq_of_isIIDSymmetricSpreading {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ} {μ : Measure ℝ}
    (hH : IsIIDSymmetricSpreading P H μ)
    {x y : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hy : y ∈ ternaryErrorVectors K)
    (hwt : errorWeight x = errorWeight y) :
    P.map (fun ω ↦ (H ω).mulVec x) = P.map (fun ω ↦ (H ω).mulVec y) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hsub : (fun ω ↦ (H ω).mulVec x) = (fun ω ↦ (H ω).mulVec y) := by
      ext ω i
      exact Fin.elim0 i
    rw [hsub]
  rcases Nat.eq_zero_or_pos (errorWeight x) with hw0 | hw_pos
  · have hx0 : x = 0 := (errorWeight_eq_zero_iff x).mp hw0
    have hy0 : y = 0 := (errorWeight_eq_zero_iff y).mp (hwt.symm.trans hw0)
    subst hx0 hy0
    rfl
  · have hK_pos : 1 ≤ K := le_trans hw_pos (errorWeight_le x)
    have _ : IsProbabilityMeasure P := hH.1.isProbabilityMeasure
    have hlaw0 := hH.2.2 ⟨0, hN_pos⟩ ⟨0, hK_pos⟩
    have hprob_μ : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [← hlaw0.map_eq, Measure.map_apply_of_aemeasurable hlaw0.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    have hxm : x ∈ ternaryVectorsOfWeight K (errorWeight x) :=
      mem_ternaryVectorsOfWeight.mpr ⟨mem_ternaryErrorVectors.mp hx, rfl⟩
    have hym : y ∈ ternaryVectorsOfWeight K (errorWeight x) :=
      mem_ternaryVectorsOfWeight.mpr ⟨mem_ternaryErrorVectors.mp hy, hwt.symm⟩
    rw [(hasLaw_mulVec_eq_pi_rowSum hH hxm).map_eq, (hasLaw_mulVec_eq_pi_rowSum hH hym).map_eq]

/-- General threshold form of Lemma 3: `P(xᵀ R x < γ)` depends only on `errorWeight x`. -/
theorem prob_errorEnergy_lt_eq_of_same_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ} {μ : Measure ℝ}
    (hH : IsIIDSymmetricSpreading P H μ)
    {x y : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hy : y ∈ ternaryErrorVectors K)
    (hwt : errorWeight x = errorWeight y) (γ : ℝ) :
    P {ω | errorEnergy (H ω) x < γ} = P {ω | errorEnergy (H ω) y < γ} := by
  have haemeas_vec : ∀ z : Fin K → ℝ, AEMeasurable (fun ω ↦ (H ω).mulVec z) P := by
    intro z
    refine AEMeasurable.of_eval fun ℓ ↦ ?_
    have hfn :
        (fun ω ↦ (H ω).mulVec z ℓ) = ∑ k : Fin K, fun ω ↦ H ω ℓ k * z k := by
      ext ω
      change ∑ k : Fin K, H ω ℓ k * z k = (∑ k : Fin K, fun ω ↦ H ω ℓ k * z k) ω
      simp
    rw [hfn]
    exact Finset.aemeasurable_sum Finset.univ fun k _ ↦
      (hH.2.2 ℓ k).aemeasurable.mul_const (z k)
  let sqSum : (Fin N → ℝ) → ℝ := fun u ↦ ∑ ℓ : Fin N, (u ℓ) ^ 2
  have hsq_meas : Measurable sqSum :=
    Finset.measurable_sum Finset.univ fun ℓ _ ↦ (measurable_pi_apply ℓ).pow_const 2
  have hmap_eq := map_mulVec_eq_of_isIIDSymmetricSpreading hH hx hy hwt
  have hset : ∀ z : Fin K → ℝ,
      {ω | errorEnergy (H ω) z < γ} = (fun ω ↦ (H ω).mulVec z) ⁻¹' (sqSum ⁻¹' Set.Iio γ) := by
    intro z
    ext ω
    simp [sqSum, errorEnergy_eq_sum_sq]
  rw [hset x, hset y,
    ← Measure.map_apply_of_aemeasurable (haemeas_vec x) (hsq_meas measurableSet_Iio),
    ← Measure.map_apply_of_aemeasurable (haemeas_vec y) (hsq_meas measurableSet_Iio),
    hmap_eq]

/-- Lemma 3: For an i.i.d. spreading matrix `H` with symmetric entry law,
`P(xᵀ R x < 1)` is equal for all ternary error vectors `x, y ∈ {-1, 0, 1}^K` of the same weight. -/
theorem lemma_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ} {μ : Measure ℝ}
    (hH : IsIIDSymmetricSpreading P H μ)
    {x y : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hy : y ∈ ternaryErrorVectors K)
    (hwt : errorWeight x = errorWeight y) :
    P {ω | errorEnergy (H ω) x < 1} = P {ω | errorEnergy (H ω) y < 1} :=
  prob_errorEnergy_lt_eq_of_same_weight hH hx hy hwt 1

/-- Lemma 3 stated explicitly in terms of a symmetric probability density
function `f : ℝ → ℝ` (`∀ α, f α = f (-α)`). -/
theorem lemma_3_symmetric_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_sym : ∀ α : ℝ, f α = f (-α))
    (hindep : iIndepFun (fun (p : Fin N × Fin K) (ω : Ω) ↦ H ω p.1 p.2) P)
    (hlaw : ∀ (i : Fin N) (j : Fin K),
      HasLaw (fun ω ↦ H ω i j) (volume.withDensity fun z ↦ ENNReal.ofReal (f z)) P)
    {x y : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hy : y ∈ ternaryErrorVectors K)
    (hwt : errorWeight x = errorWeight y) :
    P {ω | errorEnergy (H ω) x < 1} = P {ω | errorEnergy (H ω) y < 1} := by
  let μ : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (f z)
  have hsym : μ.map (fun z : ℝ ↦ -z) = μ := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hvol : (volume : Measure ℝ).map (fun z : ℝ ↦ -z) = volume :=
      Measure.map_neg_eq_self volume
    conv_rhs => rw [← hvol]
    rw [setLIntegral_map hs hf_meas.ennreal_ofReal measurable_neg]
    refine lintegral_congr fun z ↦ ?_
    rw [← hf_sym z]
  exact lemma_3 ⟨hindep, hsym, hlaw⟩ hx hy hwt

/-! ### Union bound Eqs. (4)–(5) and Hamming-weight decomposition -/

theorem efficiency_lt_event_eq_biUnion {Ω : Type*} {N K : ℕ} (hK : 1 ≤ K)
    (H : Ω → Matrix (Fin N) (Fin K) ℝ) (γ : ℝ) :
    {ω | optAsymptoticMultiuserEfficiency (H ω) < γ} =
      ⋃ x ∈ nonzeroTernaryErrorVectors K, {ω | errorEnergy (H ω) x < γ} := by
  ext ω
  simp [optAsymptoticMultiuserEfficiency_lt_iff hK]

/-- Union bound Eq. (5):
`P(η < γ) ≤ ∑_{x ∈ {-1, 0, 1}^K \ {0}} P(xᵀ R x < γ)`. -/
theorem measure_efficiency_lt_le_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N K : ℕ} (hK : 1 ≤ K) (H : Ω → Matrix (Fin N) (Fin K) ℝ) (γ : ℝ) :
    P {ω | optAsymptoticMultiuserEfficiency (H ω) < γ} ≤
      ∑ x ∈ nonzeroTernaryErrorVectors K, P {ω | errorEnergy (H ω) x < γ} := by
  rw [efficiency_lt_event_eq_biUnion hK]
  exact measure_biUnion_finset_le (nonzeroTernaryErrorVectors K) _

theorem nonzeroTernaryErrorVectors_eq_biUnion_Icc (K : ℕ) :
    nonzeroTernaryErrorVectors K =
      (Finset.Icc 1 K).biUnion (fun m ↦ ternaryVectorsOfWeight K m) := by
  ext x
  simp only [mem_nonzeroTernaryErrorVectors, Finset.mem_biUnion, Finset.mem_Icc,
    mem_ternaryVectorsOfWeight]
  constructor
  · rintro ⟨hx, hne⟩
    have hw_ne : errorWeight x ≠ 0 := mt (errorWeight_eq_zero_iff x).mp hne
    have hw_le : errorWeight x ≤ K := errorWeight_le x
    exact ⟨errorWeight x, ⟨by omega, hw_le⟩, hx, rfl⟩
  · rintro ⟨m, ⟨hm1, _⟩, hx, rfl⟩
    refine ⟨hx, fun h0 ↦ ?_⟩
    rw [(errorWeight_eq_zero_iff x).mpr h0] at hm1
    omega

/-! ### Lemmas 1, 2, and 4 for binary antipodal spreading -/

/-- Almost-sure `{± 1 / √N}` entry property for `IsIIDBinaryAntipodalSpreading`. -/
theorem ae_isBinaryAntipodalMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDBinaryAntipodalSpreading P H) :
    ∀ᵐ ω ∂P, IsBinaryAntipodalMatrix (H ω) := by
  simp_rw [isBinaryAntipodalMatrix_iff]
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  have hlaw := hH.2 i j
  rw [ae_iff]
  let bad : Set ℝ := {z : ℝ | ¬(z = 1 / Real.sqrt N ∨ z = -(1 / Real.sqrt N))}
  have hbad_meas : MeasurableSet bad := by
    have hcl : IsClosed ({1 / Real.sqrt N, -(1 / Real.sqrt N)} : Set ℝ) :=
      (Set.toFinite _).isClosed
    exact hcl.measurableSet.compl
  change P ((fun ω ↦ H ω i j) ⁻¹' bad) = 0
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hbad_meas, hlaw.map_eq,
    Measure.map_apply (by fun_prop) hbad_meas, TauCeti.Probability.rademacherMeasure_eq]
  simp [bad, neg_div]

private theorem exists_int_sum_mulVec_of_isBinaryAntipodal {N K : ℕ} (hN : 1 ≤ N)
    {H : Matrix (Fin N) (Fin K) ℝ} (hH : IsBinaryAntipodalMatrix H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (ℓ : Fin N) :
    ∃ z : ℤ,
      Real.sqrt N * H.mulVec x ℓ = (z : ℝ) ∧
        z % 2 = (errorWeight x : ℤ) % 2 := by
  let S : Finset (Fin K) :=
    @Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ
  let _ : DecidablePred (fun k : Fin K ↦ x k ≠ 0) := Classical.decPred _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsn : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hterm :
      ∀ k ∈ S,
        Real.sqrt N * (H ℓ k * x k) = 1 ∨ Real.sqrt N * (H ℓ k * x k) = -1 := by
    intro k hk
    have hne0 : x k ≠ 0 := (Finset.mem_filter.mp hk).2
    rcases (mem_ternaryErrorVectors.mp hx) k with hxk | hxk | hxk
    · rcases hH ℓ k with hHk | hHk
      · right; rw [hHk, hxk]; field_simp [hsn]
      · left; rw [hHk, hxk]; field_simp [hsn]
    · exact False.elim (hne0 hxk)
    · rcases hH ℓ k with hHk | hHk
      · left; rw [hHk, hxk]; field_simp [hsn]
      · right; rw [hHk, hxk]; field_simp [hsn]
  let zf : Fin K → ℤ := fun k ↦
    if Real.sqrt N * (H ℓ k * x k) = 1 then 1 else -1
  refine ⟨∑ k ∈ S, zf k, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    have hsum_S : ∑ k : Fin K, H ℓ k * x k = ∑ k ∈ S, H ℓ k * x k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
      have hk0 : x k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hk0, mul_zero]
    rw [hsum_S, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [zf]
    rcases hterm k hk with h1 | hm1
    · simp [h1]
    · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hm1, hne1]
  · have hmod_sum :
        ∀ T : Finset (Fin K),
          (∀ k ∈ T, zf k % 2 = 1) → (∑ k ∈ T, zf k) % 2 = (T.card : ℤ) % 2 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        intro hT
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        have ha1 : zf a % 2 = 1 := hT a (Finset.mem_insert_self a T)
        have hrec : (∑ k ∈ T, zf k) % 2 = (T.card : ℤ) % 2 :=
          ih fun k hk ↦ hT k (Finset.mem_insert_of_mem hk)
        omega
    have hmod1 : ∀ k ∈ S, zf k % 2 = 1 := by
      intro k _
      dsimp [zf]
      split_ifs <;> decide
    exact hmod_sum S hmod1

/-- Deterministic core of Lemma 1 (Eqs. (6)–(7)): if `H` has entries in `{± 1 / √N}`
(`1 ≤ N`) and `x ∈ {-1, 0, 1}^K` has odd weight, then `xᵀ R x ≥ 1`. -/
theorem one_le_errorEnergy_of_odd_weight {N K : ℕ} (hN : 1 ≤ N)
    {H : Matrix (Fin N) (Fin K) ℝ} (hH : IsBinaryAntipodalMatrix H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hodd : Odd (errorWeight x)) :
    1 ≤ errorEnergy H x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hchip : ∀ ℓ : Fin N, 1 / (N : ℝ) ≤ (H.mulVec x ℓ) ^ 2 := by
    intro ℓ
    obtain ⟨z, hz_eq, hz_mod⟩ := exists_int_sum_mulVec_of_isBinaryAntipodal hN hH hx ℓ
    rcases hodd with ⟨m, hm⟩
    rw [hm] at hz_mod
    push_cast at hz_mod
    have hz_ne : z ≠ 0 := by omega
    have hz_sq_int : (1 : ℤ) ≤ z ^ 2 := by
      have habs : 1 ≤ |z| := Int.one_le_abs hz_ne
      nlinarith [sq_abs z]
    have hz_sq_real : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hz_sq_int
    rw [← hz_eq, mul_pow, Real.sq_sqrt hNpos.le] at hz_sq_real
    rwa [div_le_iff₀ hNpos, mul_comm]
  rw [errorEnergy_eq_sum_sq]
  calc
    (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := (mul_one_div_cancel hNpos.ne').symm
    _ = ∑ _ℓ : Fin N, 1 / (N : ℝ) := by
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ ℓ : Fin N, (H.mulVec x ℓ) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ hchip ℓ

/-- Lemma 1: Let `H_{i,j} ∈ {± 1 / √N}` almost surely (`1 ≤ N`). For every
error vector `x ∈ {-1, 0, 1}^K` with odd weight, `P(xᵀ R x < 1) = 0`. -/
theorem lemma_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : ∀ᵐ ω ∂P, IsBinaryAntipodalMatrix (H ω))
    {x : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hodd : Odd (errorWeight x)) :
    P {ω | errorEnergy (H ω) x < 1} = 0 := by
  refine measure_mono_null (fun ω hlt ↦ ?_) (ae_iff.mp hH)
  intro (hmat : IsBinaryAntipodalMatrix (H ω))
  exact not_le_of_gt hlt (one_le_errorEnergy_of_odd_weight hN hmat hx hodd)

/-- Deterministic core of Lemmas 2 and 4 (Eq. (8)): if `H` has entries in `{± 1 / √N}`
(`1 ≤ N`) and `x ∈ {-1, 0, 1}^K` has even weight, then
`4 * errorWeight (H x) / N ≤ errorEnergy H x`. -/
theorem four_mul_errorWeight_div_le_errorEnergy_of_even_weight {N K : ℕ} (hN : 1 ≤ N)
    {H : Matrix (Fin N) (Fin K) ℝ} (hH : IsBinaryAntipodalMatrix H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (heven : Even (errorWeight x)) :
    (errorWeight (H.mulVec x) : ℝ) * 4 / (N : ℝ) ≤ errorEnergy H x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let _ : DecidablePred (fun ℓ : Fin N ↦ H.mulVec x ℓ ≠ 0) := Classical.decPred _
  let suppU : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun ℓ ↦ H.mulVec x ℓ ≠ 0) (Classical.decPred _) Finset.univ
  have hchip : ∀ ℓ ∈ suppU, 4 / (N : ℝ) ≤ (H.mulVec x ℓ) ^ 2 := by
    intro ℓ hℓ
    have hu_ne : H.mulVec x ℓ ≠ 0 := (Finset.mem_filter.mp hℓ).2
    obtain ⟨z, hz_eq, hz_mod⟩ := exists_int_sum_mulVec_of_isBinaryAntipodal hN hH hx ℓ
    rcases heven with ⟨j, hj⟩
    rw [hj] at hz_mod
    push_cast at hz_mod
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero] at hz_eq
      have hsn : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      exact hu_ne ((mul_eq_zero.mp hz_eq).resolve_left hsn)
    have hz_two : z ≤ -2 ∨ 2 ≤ z := by omega
    have hz_sq_int : (4 : ℤ) ≤ z ^ 2 := by
      rcases hz_two with h | h <;> nlinarith
    have hz_sq_real : (4 : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hz_sq_int
    rw [← hz_eq, mul_pow, Real.sq_sqrt hNpos.le] at hz_sq_real
    rwa [div_le_iff₀ hNpos, mul_comm]
  rw [errorEnergy_eq_sum_sq, errorWeight_def]
  calc
    (suppU.card : ℝ) * 4 / (N : ℝ) = ∑ _ℓ ∈ suppU, 4 / (N : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ∑ ℓ ∈ suppU, (H.mulVec x ℓ) ^ 2 := Finset.sum_le_sum hchip
    _ ≤ ∑ ℓ : Fin N, (H.mulVec x ℓ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Lemma 4: For `1 ≤ N`, `x ∈ {-1, 0, 1}^K` of even weight `2j`, and any
`γ : ℝ` (in particular `γ ∈ (0, 1)`), if `H` has entries in `{± 1 / √N}` almost surely, then
`P(xᵀ R x < γ) ≤ P(errorWeight(H x) < N γ / 4)`. -/
theorem lemma_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K j : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : ∀ᵐ ω ∂P, IsBinaryAntipodalMatrix (H ω))
    {x : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hwt : errorWeight x = 2 * j) (γ : ℝ) :
    P {ω | errorEnergy (H ω) x < γ} ≤
      P {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4} := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have heven : Even (errorWeight x) := ⟨j, by omega⟩
  have hsub :
      {ω | errorEnergy (H ω) x < γ} ⊆
        {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4} ∪
          {ω | ¬IsBinaryAntipodalMatrix (H ω)} := by
    intro ω hlt
    by_cases hmat : IsBinaryAntipodalMatrix (H ω)
    · left
      change (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4
      have hlt' : errorEnergy (H ω) x < γ := hlt
      have hle := four_mul_errorWeight_div_le_errorEnergy_of_even_weight hN hmat hx heven
      have hlt2 : (errorWeight ((H ω).mulVec x) : ℝ) * 4 / (N : ℝ) < γ :=
        lt_of_le_of_lt hle hlt'
      have hmul := (div_lt_iff₀ hNpos).mp hlt2
      linarith
    · exact Or.inr hmat
  calc
    P {ω | errorEnergy (H ω) x < γ} ≤
        P ({ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4} ∪
          {ω | ¬IsBinaryAntipodalMatrix (H ω)}) := measure_mono hsub
    _ ≤ P {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4} +
          P {ω | ¬IsBinaryAntipodalMatrix (H ω)} := measure_union_le _ _
    _ = P {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4} := by
      rw [ae_iff.mp hH, add_zero]

/-- Lemma 2 (Eqs. (8)–(10)): Specialization of Lemma 4 to `γ = 1` for even weight `2j > 0`,
giving `P(x_jᵀ R x_j < 1) ≤ P(errorWeight(H x_j) < N / 4)`. -/
theorem lemma_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K j : ℕ} (hN : 1 ≤ N) (_hj : 0 < 2 * j) {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : ∀ᵐ ω ∂P, IsBinaryAntipodalMatrix (H ω))
    {x : Fin K → ℝ} (hx : x ∈ ternaryErrorVectors K) (hwt : errorWeight x = 2 * j) :
    P {ω | errorEnergy (H ω) x < 1} ≤
      P {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) / 4} := by
  simpa using lemma_4 hN hH hx hwt 1

/-! ### Exact Binomial law Eqs. (13)–(14) for `errorWeight ((H ω).mulVec x)` -/

private noncomputable def boolFair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private local instance : IsProbabilityMeasure boolFair := by
  refine ⟨?_⟩
  simp only [boolFair, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem map_boolFair_eq_rademacher :
    boolFair.map (fun b : Bool ↦ if b then (1 : ℝ) else -1) =
      TauCeti.Probability.rademacherMeasure := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, TauCeti.Probability.rademacherMeasure_eq]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s <;>
    simp [boolFair, Measure.dirac_apply' _ hs, h1, hm1, smul_eq_mul, add_comm]

/-- Eq. (14): For `1 ≤ N`, the single-chip zero probability `P(u_ℓ(x_j) = 0)` for a ternary
vector of weight `2j` under i.i.d. binary antipodal spreading equals `centralBinomProb j`. -/
theorem binary_row_sum_zero_prob {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    ((Measure.pi fun _ : Fin (2 * j) ↦
        TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)).map
      (fun row : Fin (2 * j) → ℝ ↦ ∑ r : Fin (2 * j), row r)) {0} =
      ENNReal.ofReal (centralBinomProb j) := by
  let signN : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) / Real.sqrt N
  have hsign_map :
      boolFair.map signN =
        TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N) := by
    rw [← map_boolFair_eq_rademacher, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let _ : IsProbabilityMeasure (boolFair.map signN) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi_eq :
      (Measure.pi fun _ : Fin (2 * j) ↦ boolFair).map (fun w r ↦ signN (w r)) =
        Measure.pi fun _ : Fin (2 * j) ↦
          TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N) := by
    have hmp := Measure.pi_map_pi
      (μ := fun _ : Fin (2 * j) ↦ boolFair)
      (f := fun _ ↦ signN)
      (fun _ ↦ (by fun_prop : Measurable signN).aemeasurable)
    change (Measure.pi fun _ : Fin (2 * j) ↦ boolFair).map (fun w r ↦ signN (w r)) = _ at hmp
    rw [hmp]
    simp_rw [hsign_map]
  have hmeas_sum : Measurable (fun row : Fin (2 * j) → ℝ ↦ ∑ r : Fin (2 * j), row r) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r
  have hmeas_map : Measurable (fun (w : Fin (2 * j) → Bool) (r : Fin (2 * j)) ↦ signN (w r)) :=
    Measurable.of_eval fun r ↦ (by fun_prop : Measurable signN).comp (measurable_pi_apply r)
  rw [← hpi_eq, Measure.map_map hmeas_sum hmeas_map,
    Measure.map_apply (hmeas_sum.comp hmeas_map) (measurableSet_singleton 0)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsn : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  let balanced : Finset (Fin (2 * j) → Bool) :=
    Finset.univ.filter fun w : Fin (2 * j) → Bool ↦
      (Finset.univ.filter fun r : Fin (2 * j) ↦ w r = true).card = j
  have hpre :
      ((fun row : Fin (2 * j) → ℝ ↦ ∑ r : Fin (2 * j), row r) ∘
          fun w r ↦ signN (w r)) ⁻¹' ({0} : Set ℝ) =
        (balanced : Set (Fin (2 * j) → Bool)) := by
    ext w
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Finset.mem_coe,
      balanced, Finset.mem_filter, Finset.mem_univ, true_and, signN]
    rw [← Finset.sum_div, div_eq_zero_iff, or_iff_left hsn]
    have hsplit :
        (∑ r : Fin (2 * j), if w r = true then (1 : ℝ) else -1) =
          2 * ((Finset.univ.filter fun r : Fin (2 * j) ↦ w r = true).card : ℝ) -
            (2 * (j : ℝ)) := by
      have h1 :
          ∀ r : Fin (2 * j),
            (if w r = true then (1 : ℝ) else -1) =
              2 * (if w r = true then (1 : ℝ) else 0) - 1 := by
        intro r
        cases w r <;> norm_num
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_mul, Nat.cast_ofNat]
    rw [hsplit]
    constructor
    · intro h0
      have hc : ((Finset.univ.filter fun r : Fin (2 * j) ↦ w r = true).card : ℝ) = j := by
        linarith
      exact_mod_cast hc
    · intro hcard
      rw [hcard]
      ring
  have hcard_bal : balanced.card = (2 * j).choose j := by
    let eqv : {w : Fin (2 * j) → Bool // w ∈ balanced} ≃
        {T : Finset (Fin (2 * j)) // T ∈ Finset.powersetCard j Finset.univ} :=
      { toFun := fun w ↦
          ⟨Finset.univ.filter fun r ↦ w.1 r = true,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp w.2).2⟩⟩
        invFun := fun T ↦
          ⟨fun r ↦ decide (r ∈ T.1), by
            simp only [balanced, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            have hT : (Finset.univ.filter fun r : Fin (2 * j) ↦ r ∈ T.1) = T.1 := by
              ext r; simp
            rw [hT]
            exact (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun w ↦ by
          ext r
          simp
        right_inv := fun T ↦ by
          ext r
          simp }
    rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbool_sing : ∀ b : Bool, boolFair {b} = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    cases b <;> simp [boolFair]
  have hpi_sing :
      ∀ w : Fin (2 * j) → Bool,
        (Measure.pi fun _ : Fin (2 * j) ↦ boolFair) {w} = ((2 : ℝ≥0∞)⁻¹) ^ (2 * j) := by
    intro w
    rw [Measure.pi_singleton (fun _ : Fin (2 * j) ↦ boolFair) w]
    simp [hbool_sing]
  rw [hpre, ← MeasureTheory.sum_measure_singleton]
  simp_rw [hpi_sing, Finset.sum_const, hcard_bal, nsmul_eq_mul]
  rw [centralBinomProb_def, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    div_eq_mul_inv, ENNReal.inv_pow]

/-- Eq. (13): Exact Binomial tail formula for `P.real (errorWeight(H x) < N γ / 4)` when
`x ∈ ternaryVectorsOfWeight K (2j)` and `H` has i.i.d. binary antipodal entries. -/
theorem binary_errorWeight_lt_prob_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K j : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDBinaryAntipodalSpreading P H)
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOfWeight K (2 * j)) (γ : ℝ) :
    (P {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4}).toReal =
      ∑ i ∈ (Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4),
        (N.choose i : ℝ) * (centralBinomProb j) ^ (N - i) * (1 - centralBinomProb j) ^ i := by
  let _ : IsProbabilityMeasure P := hH.1.isProbabilityMeasure
  let chip : Measure ℝ :=
    TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)
  have _ : IsProbabilityMeasure chip :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  let rowLaw : Measure ℝ :=
    (Measure.pi fun _ : Fin (2 * j) ↦ chip).map (fun row : Fin (2 * j) → ℝ ↦ ∑ r, row r)
  have _ : IsProbabilityMeasure rowLaw :=
    ⟨by rw [Measure.map_apply (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r)
      MeasurableSet.univ]; simp⟩
  have hlaw_u := hasLaw_mulVec_eq_pi_rowSum hH.isIIDSymmetricSpreading hx
  let evtU : Set (Fin N → ℝ) := {u : Fin N → ℝ | (errorWeight u : ℝ) < (N : ℝ) * γ / 4}
  let _ : DecidablePred (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4) := Classical.decPred _
  let suppSet : Finset (Fin N) → Set (Fin N → ℝ) := fun T ↦
    Set.univ.pi fun ℓ : Fin N ↦ if ℓ ∈ T then ({0} : Set ℝ)ᶜ else ({0} : Set ℝ)
  have hsupp_meas : ∀ T : Finset (Fin N), MeasurableSet (suppSet T) := by
    intro T
    refine MeasurableSet.univ_pi fun ℓ ↦ ?_
    split_ifs
    · exact (measurableSet_singleton 0).compl
    · exact measurableSet_singleton 0
  let goodPow : Finset (Finset (Fin N)) :=
    Finset.univ.powerset.filter fun T : Finset (Fin N) ↦ (T.card : ℝ) < (N : ℝ) * γ / 4
  have hevt_eq : evtU = ⋃ T ∈ goodPow, suppSet T := by
    ext u
    simp only [evtU, Set.mem_ofPred, Set.mem_iUnion, goodPow, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and, suppSet, Set.mem_pi, Set.mem_univ,
      true_implies]
    constructor
    · intro hu
      refine ⟨@Finset.filter (Fin N) (fun ℓ ↦ u ℓ ≠ 0) (Classical.decPred _) Finset.univ,
        by simpa [errorWeight_def] using hu, fun ℓ ↦ ?_⟩
      let _ : DecidablePred (fun ℓ : Fin N ↦ u ℓ ≠ 0) := Classical.decPred _
      by_cases h0 : u ℓ ≠ 0
      · have hm : ℓ ∈ Finset.univ.filter (fun i : Fin N ↦ u i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h0⟩
        simp [hm, h0]
      · push Not at h0
        have hm : ℓ ∉ Finset.univ.filter (fun i : Fin N ↦ u i ≠ 0) := by simp [h0]
        simp [hm, h0]
    · rintro ⟨T, hTlt, huT⟩
      have hflt :
          @Finset.filter (Fin N) (fun ℓ ↦ u ℓ ≠ 0) (Classical.decPred _) Finset.univ = T := by
        let _ : DecidablePred (fun ℓ : Fin N ↦ u ℓ ≠ 0) := Classical.decPred _
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hℓ := huT ℓ
        by_cases hm : ℓ ∈ T
        · simpa [hm] using hℓ
        · simpa [hm] using hℓ
      rw [errorWeight_def, hflt]
      exact hTlt
  have hdisj : Set.PairwiseDisjoint (goodPow : Set (Finset (Fin N))) suppSet := by
    intro T₁ _ T₂ _ hne
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    ext ℓ
    have h1 := hu₁ ℓ trivial
    have h2 := hu₂ ℓ trivial
    by_cases hm1 : ℓ ∈ T₁ <;> by_cases hm2 : ℓ ∈ T₂
    · simp [hm1, hm2]
    · exfalso
      have hn1 : u ℓ ≠ 0 := by simpa [suppSet, hm1] using h1
      have hz2 : u ℓ = 0 := by simpa [suppSet, hm2] using h2
      exact hn1 hz2
    · exfalso
      have hz1 : u ℓ = 0 := by simpa [suppSet, hm1] using h1
      have hn2 : u ℓ ≠ 0 := by simpa [suppSet, hm2] using h2
      exact hn2 hz1
    · simp [hm1, hm2]
  have hevt_meas : MeasurableSet evtU := by
    rw [hevt_eq]
    exact MeasurableSet.biUnion goodPow.countable_toSet fun T _ ↦ hsupp_meas T
  have hp0_val : rowLaw {0} = ENNReal.ofReal (centralBinomProb j) :=
    binary_row_sum_zero_prob hN j
  have hp_le1 : centralBinomProb j ≤ 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp
    · linarith [centralBinomProb_le_half hj_pos]
  have hp_nn : 0 ≤ centralBinomProb j := (centralBinomProb_pos j).le
  have hp1_val : rowLaw ({0} : Set ℝ)ᶜ = ENNReal.ofReal (1 - centralBinomProb j) := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hp0_val,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hp_nn]
  have hsupp_prob :
      ∀ T : Finset (Fin N),
        (Measure.pi fun _ : Fin N ↦ rowLaw) (suppSet T) =
          ENNReal.ofReal
            ((centralBinomProb j) ^ (N - T.card) * (1 - centralBinomProb j) ^ T.card) := by
    intro T
    rw [Measure.pi_pi]
    have hfac :
        ∀ ℓ : Fin N,
          rowLaw (if ℓ ∈ T then ({0} : Set ℝ)ᶜ else ({0} : Set ℝ)) =
            if ℓ ∈ T then ENNReal.ofReal (1 - centralBinomProb j)
            else ENNReal.ofReal (centralBinomProb j) := by
      intro ℓ
      split_ifs <;> simp [hp0_val, hp1_val]
    simp_rw [hfac, Finset.prod_ite, Finset.prod_const]
    have hflt1 : (Finset.univ.filter fun ℓ : Fin N ↦ ℓ ∈ T) = T := by ext ℓ; simp
    have hflt2 : (Finset.univ.filter fun ℓ : Fin N ↦ ℓ ∉ T) = Tᶜ := by ext ℓ; simp
    rw [hflt1, hflt2, Finset.card_compl, Fintype.card_fin,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hp_le1), ← ENNReal.ofReal_pow hp_nn,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp_le1) _), mul_comm]
  have hmap_pre :
      P {ω | (errorWeight ((H ω).mulVec x) : ℝ) < (N : ℝ) * γ / 4} =
        (Measure.pi fun _ : Fin N ↦ rowLaw) evtU := by
    change P ((fun ω ↦ (H ω).mulVec x) ⁻¹' evtU) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw_u.aemeasurable hevt_meas, hlaw_u.map_eq]
  rw [hmap_pre, hevt_eq, measure_biUnion_finset hdisj (fun T _ ↦ hsupp_meas T)]
  simp_rw [hsupp_prob]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  have htoReal :
      ∀ T ∈ goodPow,
        (ENNReal.ofReal
            ((centralBinomProb j) ^ (N - T.card) * (1 - centralBinomProb j) ^ T.card)).toReal =
          (centralBinomProb j) ^ (N - T.card) * (1 - centralBinomProb j) ^ T.card := by
    intro T _
    exact ENNReal.toReal_ofReal
      (mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg (sub_nonneg.mpr hp_le1) _))
  rw [Finset.sum_congr rfl htoReal]
  have hpart :
      goodPow =
        ((Finset.range (N + 1)).filter (fun i : ℕ ↦ (i : ℝ) < (N : ℝ) * γ / 4)).biUnion
          (fun i ↦ Finset.powersetCard i (Finset.univ : Finset (Fin N))) := by
    ext T
    simp only [goodPow, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hlt
      exact ⟨T.card, ⟨Nat.lt_succ_of_le (T.card_le_univ.trans (by simp)), hlt⟩, rfl⟩
    · rintro ⟨i, ⟨_, hlt⟩, rfl⟩
      exact hlt
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst :
        ∀ T ∈ Finset.powersetCard i (Finset.univ : Finset (Fin N)),
          (centralBinomProb j) ^ (N - T.card) * (1 - centralBinomProb j) ^ T.card =
            (centralBinomProb j) ^ (N - i) * (1 - centralBinomProb j) ^ i := by
      intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ hne ?_
    rw [← (Finset.mem_powersetCard.mp hT₁).2, (Finset.mem_powersetCard.mp hT₂).2]

/-! ### Theorems 1 and 2 and Corollary Eq. (45) -/

/-- Summability of `P(η(H_K) < γ)` for any `γ ∈ (0, 1]` whenever `Tendsto N atTop atTop` and
`limsup loadingFactorLog3 K (N K) < (4 - γ) / 8` (Eqs. (36) and (44)). -/
theorem summable_prob_efficiency_lt_binary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDBinaryAntipodalSpreading P (H K))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hζ : ∃ ζ₀ < (4 - γ) / 8, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    (∑' K : ℕ, P {ω | optAsymptoticMultiuserEfficiency (H K ω) < γ}) ≠ ⊤ := by
  have _ : IsProbabilityMeasure P := (hH 0).1.isProbabilityMeasure
  let U : ℕ → ℝ := fun K ↦ (P {ω | optAsymptoticMultiuserEfficiency (H K ω) < γ}).toReal
  have hU0 : ∀ K, 0 ≤ U K := fun _ ↦ ENNReal.toReal_nonneg
  let ρ₂ : ℝ := (2 : ℝ) ^ (binEntropyBits (γ / 4) - 1)
  have hρ₂0 : 0 ≤ ρ₂ := by positivity
  have hρ₂1 : ρ₂ < 1 := by
    have hlt1 : binEntropyBits (γ / 4) < 1 :=
      binEntropyBits_lt_one_of_ne_half (by linarith)
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C₂ : ℝ := (2 : ℝ) ^ binEntropyBits (γ / 4) * (Real.exp 1 / Real.pi) ^ ((4 - γ) / 4)
  have hC₂ : 0 < C₂ := by positivity
  have hN1 : ∀ᶠ K in atTop, 1 ≤ N K := hN.eventually (eventually_ge_atTop 1)
  have hU_ev :
      ∀ᶠ K in atTop,
        U K ≤ 0 * (K : ℝ) * (0 : ℝ) ^ (N K) +
          ∑ m ∈ Finset.Icc 2 K,
            (K.choose m : ℝ) * (2 : ℝ) ^ m * 1 *
              min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K)) := by
    filter_upwards [eventually_ge_atTop 1, hN1] with K hK1 hNK1
    simp only [zero_mul, zero_add, mul_one]
    have hmat_ae := ae_isBinaryAntipodalMatrix (hH K)
    have hub_enn := measure_efficiency_lt_le_sum P hK1 (H K) γ
    have hub_real :
        U K ≤ ∑ x ∈ nonzeroTernaryErrorVectors K,
          (P {ω | errorEnergy (H K ω) x < γ}).toReal := by
      calc
        U K ≤ (∑ x ∈ nonzeroTernaryErrorVectors K,
            P {ω | errorEnergy (H K ω) x < γ}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hub_enn
        _ = ∑ x ∈ nonzeroTernaryErrorVectors K,
            (P {ω | errorEnergy (H K ω) x < γ}).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    rw [nonzeroTernaryErrorVectors_eq_biUnion_Icc K, Finset.sum_biUnion] at hub_real
    · have hm_bound :
          ∀ m ∈ Finset.Icc 1 K,
            (∑ x ∈ ternaryVectorsOfWeight K m, (P {ω | errorEnergy (H K ω) x < γ}).toReal) ≤
              if m = 1 then 0
              else (K.choose m : ℝ) * (2 : ℝ) ^ m *
                min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K)) := by
        intro m hm
        rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · have hj1 : 1 ≤ j := by
            have hm1 := (Finset.mem_Icc.mp hm).1
            omega
          have hm_ne1 : 2 * j ≠ 1 := by omega
          simp only [hm_ne1, ↓reduceIte]
          have hsingle :
              ∀ x ∈ ternaryVectorsOfWeight K (2 * j),
                (P {ω | errorEnergy (H K ω) x < γ}).toReal ≤
                  min (ρ₂ ^ (N K))
                    ((C₂ * ((2 * j : ℕ) : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K)) := by
            intro x hx
            rcases mem_ternaryVectorsOfWeight.mp hx with ⟨hx_ter, hx_wt⟩
            have hl4 := lemma_4 hNK1 hmat_ae (mem_ternaryErrorVectors.mpr hx_ter) hx_wt γ
            have htoR :
                (P {ω | errorEnergy (H K ω) x < γ}).toReal ≤
                  (P {ω | (errorWeight ((H K ω).mulVec x) : ℝ) < (N K : ℝ) * γ / 4}).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) hl4
            rw [binary_errorWeight_lt_prob_eq_sum hNK1 (hH K) hx γ] at htoR
            have hp0 := centralBinomProb_pos j
            have hp12 := centralBinomProb_le_half hj1
            have h1mp_pos : 0 < 1 - centralBinomProb j := by linarith
            have hcher := binomial_lower_tail_le (N K) hp0 hp12 hγ0 hγ1
            have hbase_eq :
                ((2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (centralBinomProb j) ^ (4 - γ) *
                    (1 - centralBinomProb j) ^ γ) ^ ((N K : ℝ) / 4) =
                  (((2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (centralBinomProb j) ^ (4 - γ) *
                    (1 - centralBinomProb j) ^ γ) ^ ((1 : ℝ) / 4)) ^ (N K) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              ring_nf
            have hcher2 := htoR.trans (hcher.trans (le_of_eq hbase_eq))
            refine hcher2.trans (le_min ?_ ?_)
            · apply pow_le_pow_left₀ (by positivity)
              have h16 := rpow_four_sub_mul_one_sub_rpow_le hp0.le hp12 hγ0 hγ1
              have hmul :
                  (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (centralBinomProb j) ^ (4 - γ) *
                      (1 - centralBinomProb j) ^ γ ≤
                    (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (1 / 16 : ℝ) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h16 (by positivity)
              have hrp := Real.rpow_le_rpow (z := 1 / 4) (by positivity) hmul (by norm_num)
              refine hrp.trans (le_of_eq ?_)
              have h16_eq : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by norm_num
              rw [h16_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              dsimp [ρ₂]
              congr 1
              ring
            · apply pow_le_pow_left₀ (by positivity)
              have hp_st := centralBinomProb_le_exp_div_pi_sqrt hj1
              have h1mp : (1 - centralBinomProb j) ^ γ ≤ 1 :=
                Real.rpow_le_one h1mp_pos.le (by linarith) hγ0.le
              have hp_rpow :
                  (centralBinomProb j) ^ (4 - γ) ≤
                    (Real.exp 1 / (Real.pi * Real.sqrt (2 * (j : ℝ)))) ^ (4 - γ) :=
                Real.rpow_le_rpow hp0.le hp_st (by linarith)
              have hmul :
                  (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (centralBinomProb j) ^ (4 - γ) *
                      (1 - centralBinomProb j) ^ γ ≤
                    (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) *
                      (Real.exp 1 / (Real.pi * Real.sqrt (2 * (j : ℝ)))) ^ (4 - γ) := by
                calc
                  (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (centralBinomProb j) ^ (4 - γ) *
                      (1 - centralBinomProb j) ^ γ ≤
                      (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) * (centralBinomProb j) ^ (4 - γ) * 1 :=
                    mul_le_mul_of_nonneg_left h1mp (by positivity)
                  _ ≤ (2 : ℝ) ^ (4 * binEntropyBits (γ / 4)) *
                      (Real.exp 1 / (Real.pi * Real.sqrt (2 * (j : ℝ)))) ^ (4 - γ) := by
                    rw [mul_one]
                    exact mul_le_mul_of_nonneg_left hp_rpow (by positivity)
              have hrp := Real.rpow_le_rpow (z := 1 / 4) (by positivity) hmul (by norm_num)
              refine hrp.trans (le_of_eq ?_)
              have hj_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_mul (by positivity)]
              have h4b : 4 * binEntropyBits (γ / 4) * (1 / 4 : ℝ) = binEntropyBits (γ / 4) := by
                ring
              have h4g : (4 - γ) * (1 / 4 : ℝ) = (4 - γ) / 4 := by ring
              rw [h4b, h4g]
              have hdiv_s :
                  Real.exp 1 / (Real.pi * Real.sqrt (2 * (j : ℝ))) =
                    (Real.exp 1 / Real.pi) * ((2 * (j : ℝ)) ^ (-(1 / 2 : ℝ))) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_neg hj_pos.le]
                field_simp [Real.pi_ne_zero]
              rw [hdiv_s, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hj_pos.le]
              dsimp [C₂]
              push_cast
              ring_nf
          calc
            (∑ x ∈ ternaryVectorsOfWeight K (2 * j), (P {ω | errorEnergy (H K ω) x < γ}).toReal) ≤
                ∑ _x ∈ ternaryVectorsOfWeight K (2 * j),
                  min (ρ₂ ^ (N K))
                    ((C₂ * ((2 * j : ℕ) : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K)) :=
              Finset.sum_le_sum hsingle
            _ = (K.choose (2 * j) : ℝ) * (2 : ℝ) ^ (2 * j) *
                min (ρ₂ ^ (N K))
                  ((C₂ * ((2 * j : ℕ) : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K)) := by
              rw [Finset.sum_const, card_ternaryVectorsOfWeight, nsmul_eq_mul]
              push_cast
              ring
        · have hzero :
              ∀ x ∈ ternaryVectorsOfWeight K (2 * j + 1),
                (P {ω | errorEnergy (H K ω) x < γ}).toReal = 0 := by
            intro x hx
            rcases mem_ternaryVectorsOfWeight.mp hx with ⟨hx_ter, hx_wt⟩
            have hodd : Odd (errorWeight x) := ⟨j, hx_wt⟩
            have hl1 := lemma_1 hNK1 hmat_ae (mem_ternaryErrorVectors.mpr hx_ter) hodd
            have hsub : P {ω | errorEnergy (H K ω) x < γ} = 0 :=
              measure_mono_null (fun ω hlt ↦ lt_of_lt_of_le hlt hγ1) hl1
            simp [hsub]
          rw [Finset.sum_eq_zero hzero]
          split_ifs
          · rfl
          · exact mul_nonneg (by positivity)
              (le_min (pow_nonneg hρ₂0 _) (by positivity))
      have hsum_le := Finset.sum_le_sum hm_bound
      have hIcc_split :
          ∑ m ∈ Finset.Icc 1 K,
              (if m = 1 then (0 : ℝ)
               else (K.choose m : ℝ) * (2 : ℝ) ^ m *
                min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K))) =
            ∑ m ∈ Finset.Icc 2 K,
              (K.choose m : ℝ) * (2 : ℝ) ^ m *
                min (ρ₂ ^ (N K)) ((C₂ * (m : ℝ) ^ (-(((4 - γ) / 4) / 2))) ^ (N K)) := by
        have hins : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hins, Finset.sum_insert (by simp)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm2 := (Finset.mem_Icc.mp hm).1
        have hne1 : m ≠ 1 := by omega
        simp [hne1]
      exact hub_real.trans (hsum_le.trans (le_of_eq hIcc_split))
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rw [← (mem_ternaryVectorsOfWeight.mp hx₁).2, (mem_ternaryVectorsOfWeight.mp hx₂).2]
  have hζ' : ∃ ζ₀ < ((4 - γ) / 4) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀ := by
    rcases hζ with ⟨ζ₀, hlt, hev⟩
    exact ⟨ζ₀, by linarith, hev⟩
  have hsum_real := summable_two_range_union_bound hN hζ' hU0
    le_rfl le_rfl zero_lt_one zero_le_one hρ₂0 hρ₂1 hC₂ hU_ev
  have heq_enn :
      (fun K : ℕ ↦ P {ω | optAsymptoticMultiuserEfficiency (H K ω) < γ}) =
        fun K : ℕ ↦ ENNReal.ofReal (U K) := by
    ext K
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq_enn, ← ENNReal.ofReal_tsum_of_nonneg hU0 hsum_real]
  exact ENNReal.ofReal_ne_top

/-- Theorem 2: Under i.i.d. binary antipodal random spreading, for any
`γ ∈ (0, 1)`, the optimum asymptotic multiuser efficiency is strictly greater than `γ` eventually
almost surely as `K, N(K) → ∞` while `ζ = K / (N(K) log_3 K)` is kept bounded away from
`(4 - γ) / 8`. -/
theorem theorem_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDBinaryAntipodalSpreading P (H K))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hζ : ∃ ζ₀ < (4 - γ) / 8, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ K in atTop, γ < optAsymptoticMultiuserEfficiency (H K ω) := by
  rcases hζ with ⟨ζ₀, hζ₀_lt, hζ₀_ev⟩
  let γ' : ℝ := (γ + min 1 (4 - 8 * ζ₀)) / 2
  have hγ'_gt : γ < γ' := by
    dsimp [γ']
    have hm : γ < min 1 (4 - 8 * ζ₀) := lt_min hγ1 (by linarith)
    linarith
  have hγ'_le1 : γ' ≤ 1 := by
    dsimp [γ']
    have hm : min 1 (4 - 8 * ζ₀) ≤ 1 := min_le_left _ _
    linarith
  have hζ' : ∃ ζ₁ < (4 - γ') / 8, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₁ := by
    refine ⟨ζ₀, ?_, hζ₀_ev⟩
    dsimp [γ']
    have hm : min 1 (4 - 8 * ζ₀) ≤ 4 - 8 * ζ₀ := min_le_right _ _
    have hgt : γ < 4 - 8 * ζ₀ := by linarith
    rcases le_total 1 (4 - 8 * ζ₀) with h1 | h2
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h2]; linarith
  have htsum := summable_prob_efficiency_lt_binary hN hH (lt_trans hγ0 hγ'_gt) hγ'_le1 hζ'
  have hbc := MeasureTheory.ae_eventually_notMem htsum
  filter_upwards [hbc] with ω hω
  filter_upwards [hω] with K hK
  exact lt_of_lt_of_le hγ'_gt (not_lt.mp hK)

/-- Corollary Eq. (45): Under i.i.d. binary antipodal spreading with `ζ ∈ (3 / 8, 1 / 2)`, if
`loadingFactorLog3 K (N K)` stays bounded strictly below `ζ`, then `η > 4 * (1 - 2 * ζ)`
eventually almost surely. -/
theorem binary_efficiency_lower_bound_cor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDBinaryAntipodalSpreading P (H K))
    {ζ : ℝ} (hζ_low : 3 / 8 < ζ) (hζ_high : ζ < 1 / 2)
    (hload : ∃ ζ₀ < ζ, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ K in atTop, 4 * (1 - 2 * ζ) < optAsymptoticMultiuserEfficiency (H K ω) := by
  let γ : ℝ := 4 * (1 - 2 * ζ)
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hζ_eq : (4 - γ) / 8 = ζ := by dsimp [γ]; ring
  rw [← hζ_eq] at hload
  exact theorem_2 hN hH hγ0 hγ1 hload

/-- Theorem 1: Under i.i.d. binary antipodal random spreading, as
`K, N(K) → ∞` while `ζ = K / (N(K) log_3 K)` is kept bounded away from `3 / 8`, the optimum
asymptotic multiuser efficiency stabilizes at `1` eventually almost surely and hence converges to
`1` almost surely. -/
theorem theorem_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDBinaryAntipodalSpreading P (H K))
    (hζ : ∃ ζ₀ < 3 / 8, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    (∀ᵐ ω ∂P, ∀ᶠ K in atTop, optAsymptoticMultiuserEfficiency (H K ω) = 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun K ↦ optAsymptoticMultiuserEfficiency (H K ω)) atTop (nhds 1)) := by
  have hζ1 : ∃ ζ₀ < (4 - (1 : ℝ)) / 8, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀ := by
    rcases hζ with ⟨ζ₀, hlt, hev⟩
    exact ⟨ζ₀, by linarith, hev⟩
  have htsum := summable_prob_efficiency_lt_binary hN hH zero_lt_one le_rfl hζ1
  have hbc := MeasureTheory.ae_eventually_notMem htsum
  have hae_all : ∀ᵐ ω ∂P, ∀ K : ℕ, IsBinaryAntipodalMatrix (H K ω) :=
    ae_all_iff.mpr fun K ↦ ae_isBinaryAntipodalMatrix (hH K)
  have hN1 : ∀ᶠ K in atTop, 1 ≤ N K := hN.eventually (eventually_ge_atTop 1)
  have hev_eq1 : ∀ᵐ ω ∂P, ∀ᶠ K in atTop, optAsymptoticMultiuserEfficiency (H K ω) = 1 := by
    filter_upwards [hbc, hae_all] with ω hω hmat
    filter_upwards [hω, eventually_ge_atTop 1, hN1] with K hge1 hK1 hNK1
    apply le_antisymm
    · apply optAsymptoticMultiuserEfficiency_le_one_of_col_norm_sq_le_one hK1
      exact (col_norm_sq_eq_one_of_isBinaryAntipodalMatrix hNK1 (hmat K) ⟨0, hK1⟩).le
    · exact not_lt.mp hge1
  refine ⟨hev_eq1, ?_⟩
  filter_upwards [hev_eq1] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h ↦ h.symm)

end Papers.arxiv_1410_8366
