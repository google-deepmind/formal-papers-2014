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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_1411_1817.ConvectionDiffusion

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Nonlocal Energy Hilbert Space and $L^2(\Omega)$ Identification

This module formalizes the volume-constrained nonlocal energy Hilbert space $V$ and its
$L^2(\Omega)$ identification from Section 9 ("Analysis and approximation of nonlocal diffusion
equation") of Nathanial Burch, Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a Markov
jump process* (`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard
Lean axioms.

## Main declarations

* **Nonlocal energy Hilbert space**: `NonlocalEnergyAmbient`, `nonlocalEnergySubmodule`,
  `mem_nonlocalEnergySubmodule_iff`, `NonlocalEnergySpace`, `isClosed_nonlocalEnergySubmodule`,
  `completeSpace_nonlocalEnergySpace`, `nonlocalEnergySpaceMk`, `nonlocalEnergySpaceInner_eq`,
  `nonlocalEnergySpaceInner_mk_eq`, `nonlocalEnergySpaceToLpS`, `nonlocalEnergySpaceNorm_sq_eq`,
  `nonlocalEnergySpaceToLpOmega`, and `norm_nonlocalEnergySpaceToLpOmega_le`.
* **$L^2(\Omega)$ identification**: `memLp_indicator_restrict_union`,
  `memLp_nonlocalGrad_of_degree_bound`, `nonlocalEnergySpaceFromLpFun`,
  `nonlocalEnergySpaceFromLpOmega`, `nonlocalEnergySpaceEquivLp`,
  `nonlocalEnergySpaceEquivLpOfIsAntisymKernel`, and `nonlocalEnergySpaceEquivLpOfBound`.

## Source correspondence

* Section 9 (Analysis and approximation of nonlocal diffusion equation): definition and completeness
  of the energy Hilbert space $V$, inner product and norm decomposition, restriction to
  $L^2(\Omega)$ with bound $\|u\|_{L^2(\Omega)} \le \mu(\Omega \cup \Omega_I)^{-1/2} \|u\|_V$,
  and equivalence $V \cong L^2(\Omega)$ for square-integrable degree kernels.
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory Set PDE
open scoped ENNReal InnerProductSpace Topology

/-! ### Part 1: Nonlocal energy Hilbert space $V$ -/

section EnergySpace

variable {X : Type*} [MeasurableSpace X]

/-- Ambient `L²` product space `L²(S × S; ℝ) ×₂ L²(S × S; H)` with `S = Ω ∪ Ω_I`. -/
abbrev NonlocalEnergyAmbient (Ω Ω_I : Set X) (μ : Measure X) (H : Type*)
    [NormedAddCommGroup H] : Type _ :=
  WithLp 2
    (Lp ℝ 2 ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))) ×
      Lp H 2 ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Volume-constrained nonlocal energy submodule `V` on `Ω ∪ Ω_I` consisting of pairs `(U, G)`
represented by a measurable function `u : X → ℝ` vanishing `μ|_{Ω_I}`-almost everywhere such that
`U(x, y) = u(x)` and `G(x, y) = nonlocalGrad α u x y` `(μ|_S ⊗ μ|_S)`-almost everywhere. -/
def nonlocalEnergySubmodule (Ω Ω_I : Set X) (μ : Measure X) (α : X → X → H) :
    Submodule ℝ (NonlocalEnergyAmbient Ω Ω_I μ H) where
  carrier := {p | ∃ u : X → ℝ,
    (∀ᵐ x ∂μ.restrict Ω_I, u x = 0) ∧
    ((p.fst : X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ u z.1) ∧
    ((p.snd : X × X → H) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α u z.1 z.2)}
  zero_mem' := ⟨0, .of_forall fun _ ↦ rfl,
    (Lp.coeFn_zero ℝ 2 _).trans (.of_forall fun _ ↦ rfl),
    (Lp.coeFn_zero H 2 _).trans (.of_forall fun _ ↦ (nonlocalGrad_zero α _ _).symm)⟩
  add_mem' := by
    rintro p q ⟨u, hu0, huU, huG⟩ ⟨v, hv0, hvU, hvG⟩
    refine ⟨u + v, ?_, ?_, ?_⟩
    · filter_upwards [hu0, hv0] with x hx1 hx2
      simp [hx1, hx2]
    · filter_upwards [Lp.coeFn_add p.fst q.fst, huU, hvU] with z hadd hU hV
      change (p.fst + q.fst) z = (u + v) z.1
      rw [hadd, Pi.add_apply, hU, hV, Pi.add_apply]
    · filter_upwards [Lp.coeFn_add p.snd q.snd, huG, hvG] with z hadd hU hV
      change (p.snd + q.snd) z = nonlocalGrad α (u + v) z.1 z.2
      rw [hadd, Pi.add_apply, hU, hV, nonlocalGrad_add]
  smul_mem' := by
    rintro c p ⟨u, hu0, huU, huG⟩
    refine ⟨c • u, ?_, ?_, ?_⟩
    · filter_upwards [hu0] with x hx
      simp [hx]
    · filter_upwards [Lp.coeFn_smul c p.fst, huU] with z hsmul hU
      change (c • p.fst) z = (c • u) z.1
      rw [hsmul, Pi.smul_apply, hU, Pi.smul_apply]
    · filter_upwards [Lp.coeFn_smul c p.snd, huG] with z hsmul hG
      change (c • p.snd) z = nonlocalGrad α (c • u) z.1 z.2
      rw [hsmul, Pi.smul_apply, hG, nonlocalGrad_smul]

/-- Unfolding equality for `nonlocalEnergySubmodule`. -/
theorem mem_nonlocalEnergySubmodule_iff {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    {p : NonlocalEnergyAmbient Ω Ω_I μ H} :
    p ∈ nonlocalEnergySubmodule Ω Ω_I μ α ↔
      ∃ u : X → ℝ,
        (∀ᵐ x ∂μ.restrict Ω_I, u x = 0) ∧
        ((p.fst : X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
          fun z ↦ u z.1) ∧
        ((p.snd : X × X → H) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
          fun z ↦ nonlocalGrad α u z.1 z.2) := by rfl

/-- The nonlocal energy Hilbert space `V` on `Ω` with interaction domain `Ω_I`. -/
abbrev NonlocalEnergySpace (Ω Ω_I : Set X) (μ : Measure X) (α : X → X → H) : Type _ :=
  ↥(nonlocalEnergySubmodule Ω Ω_I μ α)

private lemma isFiniteMeasure_restrict_of_lt_top {μ : Measure X} {S : Set X} (hS : μ S < ⊤) :
    IsFiniteMeasure (μ.restrict S) :=
  isFiniteMeasure_restrict.2 hS.ne

private lemma ae_neBot_restrict_of_pos {μ : Measure X} {S : Set X} (hS : 0 < μ S) :
    (ae (μ.restrict S)).NeBot := by
  refine ae_neBot.2 fun h0 ↦ ?_
  have huniv : (μ.restrict S) Set.univ = 0 := by simp [h0]
  rw [Measure.restrict_apply_univ] at huniv
  exact hS.ne' huniv

/-- `nonlocalEnergySubmodule` is a closed subspace of `NonlocalEnergyAmbient` whenever
`0 < μ (Ω ∪ Ω_I) < ∞`. -/
theorem isClosed_nonlocalEnergySubmodule {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) :
    IsClosed (nonlocalEnergySubmodule Ω Ω_I μ α : Set (NonlocalEnergyAmbient Ω Ω_I μ H)) := by
  classical
  set S := Ω ∪ Ω_I
  set ν := μ.restrict S
  set ν2 := ν.prod ν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_lt_top hS_lt
  have : (ae ν).NeBot := ae_neBot_restrict_of_pos hS_pos
  rw [← isSeqClosed_iff_isClosed]
  intro p p_lim hp hp_lim
  have hfst : Tendsto (fun n ↦ (p n).fst) atTop (𝓝 p_lim.fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 ν2) (Lp H 2 ν2)).continuous.fst.tendsto
      p_lim |>.comp hp_lim
  have hsnd : Tendsto (fun n ↦ (p n).snd) atTop (𝓝 p_lim.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 ν2) (Lp H 2 ν2)).continuous.snd.tendsto
      p_lim |>.comp hp_lim
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hfst).exists_seq_tendsto_ae
  have hsnd_sub : Tendsto (fun k ↦ (p (φ k)).snd) atTop (𝓝 p_lim.snd) :=
    hsnd.comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hsnd_sub).exists_seq_tendsto_ae
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_fst : ∀ᵐ z ∂ν2, Tendsto (fun k ↦ (p (η k)).fst z) atTop (𝓝 (p_lim.fst z)) := by
    filter_upwards [hφ_ae] with z hz
    exact hz.comp hψ_mono.tendsto_atTop
  have hη_snd : ∀ᵐ z ∂ν2, Tendsto (fun k ↦ (p (η k)).snd z) atTop (𝓝 (p_lim.snd z)) := hψ_ae
  choose u hu0 huU huG using fun k ↦ mem_nonlocalEnergySubmodule_iff.mp (hp (η k))
  let u_lim : X → ℝ := fun x ↦ limUnder atTop (fun k ↦ u k x)
  have huU_all : ∀ᵐ z ∂ν2, ∀ k, (p (η k)).fst z = u k z.1 := ae_all_iff.mpr huU
  have huG_all : ∀ᵐ z ∂ν2, ∀ k, (p (η k)).snd z = nonlocalGrad α (u k) z.1 z.2 :=
    ae_all_iff.mpr huG
  have hten_fst : ∀ᵐ z ∂ν2, Tendsto (fun k ↦ u k z.1) atTop (𝓝 (p_lim.fst z)) := by
    filter_upwards [hη_fst, huU_all] with z hz hU
    simpa only [hU] using hz
  have hten_x : ∀ᵐ x ∂ν, Tendsto (fun k ↦ u k x) atTop (𝓝 (u_lim x)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hten_fst] with x hx
    obtain ⟨y, hy⟩ := hx.exists
    change Tendsto (fun k ↦ u k x) atTop (𝓝 (limUnder atTop (fun k ↦ u k x)))
    rwa [hy.limUnder_eq]
  have hten_z1 : ∀ᵐ z ∂ν2, Tendsto (fun k ↦ u k z.1) atTop (𝓝 (u_lim z.1)) :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hten_x
  have hten_z2 : ∀ᵐ z ∂ν2, Tendsto (fun k ↦ u k z.2) atTop (𝓝 (u_lim z.2)) :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hten_x
  refine mem_nonlocalEnergySubmodule_iff.mpr ⟨u_lim, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hu0] with x hx
    exact (tendsto_const_nhds (x := (0 : ℝ)) |>.congr fun k ↦ (hx k).symm).limUnder_eq
  · filter_upwards [hten_fst] with z hz
    exact hz.limUnder_eq.symm
  · filter_upwards [hη_snd, huG_all, hten_z1, hten_z2] with z hG hGeq hz1 hz2
    have hgrad_ten : Tendsto (fun k ↦ nonlocalGrad α (u k) z.1 z.2) atTop
        (𝓝 (nonlocalGrad α u_lim z.1 z.2)) := by
      simp only [nonlocalGrad_apply]
      exact ((hz2.sub hz1).smul_const (α z.1 z.2)).neg
    have hG_ten : Tendsto (fun k ↦ nonlocalGrad α (u k) z.1 z.2) atTop (𝓝 (p_lim.snd z)) := by
      simpa only [hGeq] using hG
    exact tendsto_nhds_unique hG_ten hgrad_ten

/-- Completeness of `NonlocalEnergySpace Ω Ω_I μ α` whenever `H` is complete and
`0 < μ (Ω ∪ Ω_I) < ∞`. -/
theorem completeSpace_nonlocalEnergySpace [CompleteSpace H] {Ω Ω_I : Set X} {μ : Measure X}
    {α : X → X → H} (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) :
    CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
  (isClosed_nonlocalEnergySubmodule hS_pos hS_lt).completeSpace_coe

/-- Product Tonelli identity for the squared enorm of `(x, y) ↦ u x` on `(μ|_S) ⊗ (μ|_S)`. -/
theorem lintegral_enorm_sq_comp_fst {μ : Measure X} {S : Set X} (hS : μ S < ⊤)
    {u : X → ℝ} (hu : AEStronglyMeasurable u (μ.restrict S)) :
    ∫⁻ z : X × X, ‖u z.1‖ₑ ^ (2 : ℝ) ∂((μ.restrict S).prod (μ.restrict S)) =
      μ S * ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict_of_lt_top hS
  have hm : AEMeasurable (fun z : X × X ↦ ‖u z.1‖ₑ ^ (2 : ℝ))
      ((μ.restrict S).prod (μ.restrict S)) :=
    (hu.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ.restrict S) (ν := μ.restrict S))).eNorm.pow_const
      2
  rw [lintegral_prod _ hm]
  have hin : ∀ x : X,
      ∫⁻ _ : X, ‖u x‖ₑ ^ (2 : ℝ) ∂(μ.restrict S) = ‖u x‖ₑ ^ (2 : ℝ) * μ S := fun x ↦ by
    rw [lintegral_const, Measure.restrict_apply_univ]
  simp_rw [hin]
  rw [lintegral_mul_const'' _ (hu.eNorm.pow_const 2), mul_comm]

/-- Lifting `MemLp u 2 (μ.restrict S)` to `(x, y) ↦ u x` on `(μ|_S) ⊗ (μ|_S)` when `μ S < ∞`. -/
theorem memLp_comp_fst_of_memLp {μ : Measure X} {S : Set X} (hS : μ S < ⊤) {u : X → ℝ}
    (hu : MemLp u 2 (μ.restrict S)) :
    MemLp (fun z : X × X ↦ u z.1) 2 ((μ.restrict S).prod (μ.restrict S)) := by
  have hmeas : AEStronglyMeasurable (fun z : X × X ↦ u z.1)
      ((μ.restrict S).prod (μ.restrict S)) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ.restrict S) (ν := μ.restrict S))
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hmeas, ENNReal.toReal_ofNat,
    lintegral_enorm_sq_comp_fst hS hu.aestronglyMeasurable]
  have hfin_u : ∫⁻ x in S, ‖u x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have hlt := hu.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hu.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top hS hfin_u).ne

/-- Construct an element of `NonlocalEnergySpace Ω Ω_I μ α` from a function `u : X → ℝ` in
`L²(Ω ∪ Ω_I)` vanishing `μ|_{Ω_I}`-a.e. with square-integrable nonlocal gradient. -/
def nonlocalEnergySpaceMk {Ω Ω_I : Set X} {μ : Measure X} (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {α : X → X → H} (u : X → ℝ) (hu_mem : MemLp u 2 (μ.restrict (Ω ∪ Ω_I)))
    (hu_0 : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hgrad_mem : MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    NonlocalEnergySpace Ω Ω_I μ α :=
  ⟨WithLp.toLp 2 ((memLp_comp_fst_of_memLp hS_lt hu_mem).toLp (fun z : X × X ↦ u z.1),
      hgrad_mem.toLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2)),
    ⟨u, hu_0, (memLp_comp_fst_of_memLp hS_lt hu_mem).coeFn_toLp, hgrad_mem.coeFn_toLp⟩⟩

/-- First component a.e. equality for `nonlocalEnergySpaceMk`. -/
theorem nonlocalEnergySpaceMk_fst_ae {Ω Ω_I : Set X} {μ : Measure X} (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {α : X → X → H} (u : X → ℝ) (hu_mem : MemLp u 2 (μ.restrict (Ω ∪ Ω_I)))
    (hu_0 : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hgrad_mem : MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    ((nonlocalEnergySpaceMk hS_lt u hu_mem hu_0 hgrad_mem).1.fst : X × X → ℝ) =ᵐ[
        (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ u z.1 :=
  (memLp_comp_fst_of_memLp hS_lt hu_mem).coeFn_toLp

/-- Second component a.e. equality for `nonlocalEnergySpaceMk`. -/
theorem nonlocalEnergySpaceMk_snd_ae {Ω Ω_I : Set X} {μ : Measure X} (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {α : X → X → H} (u : X → ℝ) (hu_mem : MemLp u 2 (μ.restrict (Ω ∪ Ω_I)))
    (hu_0 : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hgrad_mem : MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    ((nonlocalEnergySpaceMk hS_lt u hu_mem hu_0 hgrad_mem).1.snd : X × X → H) =ᵐ[
        (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α u z.1 z.2 :=
  hgrad_mem.coeFn_toLp

/-- Inner product formula on `NonlocalEnergySpace`, matching the double integral over
`(Ω ∪ Ω_I) × (Ω ∪ Ω_I)` of `u(x) v(x) + ⟪D^*_α u(x, y), D^*_α v(x, y)⟫`. -/
theorem nonlocalEnergySpaceInner_eq {Ω Ω_I : Set X} {μ : Measure X}
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤) {α : X → X → H}
    {p q : NonlocalEnergySpace Ω Ω_I μ α} {u v : X → ℝ}
    (hpU : (p.1.fst : X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ u z.1)
    (hpG : (p.1.snd : X × X → H) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α u z.1 z.2)
    (hqU : (q.1.fst : X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ v z.1)
    (hqG : (q.1.snd : X × X → H) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α v z.1 z.2) :
    ⟪p, q⟫_ℝ = ∫ x in Ω ∪ Ω_I, ∫ y in Ω ∪ Ω_I,
      (u x * v x + ⟪nonlocalGrad α u x y, nonlocalGrad α v x y⟫_ℝ) ∂μ ∂μ := by
  set S := Ω ∪ Ω_I
  set ν := μ.restrict S
  set ν2 := ν.prod ν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_lt_top hS_lt
  have h1 : Integrable (fun z : X × X ↦ ⟪p.1.fst z, q.1.fst z⟫_ℝ) ν2 :=
    L2.integrable_inner p.1.fst q.1.fst
  have h2 : Integrable (fun z : X × X ↦ ⟪p.1.snd z, q.1.snd z⟫_ℝ) ν2 :=
    L2.integrable_inner p.1.snd q.1.snd
  have hsum : Integrable (fun z : X × X ↦
      u z.1 * v z.1 + ⟪nonlocalGrad α u z.1 z.2, nonlocalGrad α v z.1 z.2⟫_ℝ) ν2 := by
    refine (h1.add h2).congr ?_
    filter_upwards [hpU, hqU, hpG, hqG] with z hpu hqu hpg hqg
    dsimp only [Pi.add_apply]
    rw [hpu, hqu, hpg, hqg]
    simp [RCLike.inner_apply, mul_comm]
  rw [Submodule.coe_inner, WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
  change (∫ a, ⟪p.1.fst a, q.1.fst a⟫_ℝ ∂ν2) + (∫ a, ⟪p.1.snd a, q.1.snd a⟫_ℝ ∂ν2) =
    ∫ x, ∫ y, (u x * v x + ⟪nonlocalGrad α u x y, nonlocalGrad α v x y⟫_ℝ) ∂ν ∂ν
  rw [← integral_add h1 h2, ← integral_prod _ hsum]
  refine integral_congr_ae ?_
  filter_upwards [hpU, hqU, hpG, hqG] with z hpu hqu hpg hqg
  rw [hpu, hqu, hpg, hqg]
  simp [RCLike.inner_apply, mul_comm]

/-- Inner product of two elements constructed by `nonlocalEnergySpaceMk`. -/
theorem nonlocalEnergySpaceInner_mk_eq {Ω Ω_I : Set X} {μ : Measure X}
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤) {α : X → X → H} (u v : X → ℝ)
    (hu_mem : MemLp u 2 (μ.restrict (Ω ∪ Ω_I))) (hu_0 : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hu_grad : MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hv_mem : MemLp v 2 (μ.restrict (Ω ∪ Ω_I))) (hv_0 : ∀ᵐ x ∂μ.restrict Ω_I, v x = 0)
    (hv_grad : MemLp (fun z : X × X ↦ nonlocalGrad α v z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    ⟪nonlocalEnergySpaceMk hS_lt u hu_mem hu_0 hu_grad,
      nonlocalEnergySpaceMk hS_lt v hv_mem hv_0 hv_grad⟫_ℝ =
      ∫ x in Ω ∪ Ω_I, ∫ y in Ω ∪ Ω_I,
        (u x * v x + ⟪nonlocalGrad α u x y, nonlocalGrad α v x y⟫_ℝ) ∂μ ∂μ :=
  nonlocalEnergySpaceInner_eq hS_lt
    (nonlocalEnergySpaceMk_fst_ae hS_lt u hu_mem hu_0 hu_grad)
    (nonlocalEnergySpaceMk_snd_ae hS_lt u hu_mem hu_0 hu_grad)
    (nonlocalEnergySpaceMk_fst_ae hS_lt v hv_mem hv_0 hv_grad)
    (nonlocalEnergySpaceMk_snd_ae hS_lt v hv_mem hv_0 hv_grad)

/-- Extracting `MemLp u 2 (μ.restrict S)` from a product `L²` representation `U(x, y) = u(x)`
whenever `0 < μ S < ∞`. -/
theorem memLp_witness_of_fst_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) {u : X → ℝ}
    (hpU : (p.1.fst : X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ u z.1) :
    MemLp u 2 (μ.restrict (Ω ∪ Ω_I)) := by
  set ν := μ.restrict (Ω ∪ Ω_I)
  set ν2 := ν.prod ν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_lt_top hS_lt
  have : (ae ν).NeBot := ae_neBot_restrict_of_pos hS_pos
  have hmeas_prod : AEStronglyMeasurable (fun z : X × X ↦ u z.1) ν2 :=
    (Lp.aestronglyMeasurable p.1.fst).congr hpU
  let f := hmeas_prod.mk (fun z : X × X ↦ u z.1)
  have hf_meas : StronglyMeasurable f := hmeas_prod.stronglyMeasurable_mk
  have hf_ae : (fun z : X × X ↦ f z) =ᵐ[ν2] fun z ↦ u z.1 := hmeas_prod.ae_eq_mk.symm
  have hswap : ∀ᵐ z ∂ν2, f z.swap = u z.2 :=
    (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hf_ae
  have hslice : ∀ᵐ y ∂ν, ∀ᵐ x ∂ν, f (x, y) = u x :=
    Measure.ae_ae_of_ae_prod hswap
  obtain ⟨y₀, hy₀⟩ := hslice.exists
  have hu_meas : AEStronglyMeasurable u ν :=
    (hf_meas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
      hy₀
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hfst_lt : ∫⁻ z : X × X, ‖u z.1‖ₑ ^ (2 : ℝ) ∂ν2 < ⊤ := by
    have hp_lt := (Lp.memLp p.1.fst).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top (Lp.aestronglyMeasurable p.1.fst),
      ENNReal.toReal_ofNat] at hp_lt
    have heq : ∫⁻ z : X × X, ‖u z.1‖ₑ ^ (2 : ℝ) ∂ν2 =
        ∫⁻ z : X × X, ‖p.1.fst z‖ₑ ^ (2 : ℝ) ∂ν2 :=
      lintegral_congr_ae (hpU.symm.mono fun z hz ↦ by
        dsimp only at hz ⊢
        rw [hz])
    rw [heq]
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hp_lt
  rw [lintegral_enorm_sq_comp_fst hS_lt hu_meas] at hfst_lt
  have hlt_x : ∫⁻ x in Ω ∪ Ω_I, ‖u x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    by_contra hnot
    have htop : ∫⁻ x in Ω ∪ Ω_I, ‖u x‖ₑ ^ (2 : ℝ) ∂μ = ⊤ := eq_top_iff.mpr (not_lt.mp hnot)
    rw [htop, ENNReal.mul_top hS_pos.ne'] at hfst_lt
    exact lt_irrefl ⊤ hfst_lt
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hu_meas, ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_x.ne

private lemma ae_eq_of_fst_ae_eq {μ : Measure X} {S : Set X} (hS_pos : 0 < μ S)
    (hS_lt : μ S < ⊤) {u v : X → ℝ}
    (h : (fun z : X × X ↦ u z.1) =ᵐ[(μ.restrict S).prod (μ.restrict S)] fun z ↦ v z.1) :
    u =ᵐ[μ.restrict S] v := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict_of_lt_top hS_lt
  have : (ae (μ.restrict S)).NeBot := ae_neBot_restrict_of_pos hS_pos
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact hx.exists.choose_spec

private lemma toLpS_norm_sq_eq {μ : Measure X} {S : Set X} (hS_lt : μ S < ⊤)
    {u : X → ℝ} (hu : MemLp u 2 (μ.restrict S)) {U : Lp ℝ 2 ((μ.restrict S).prod (μ.restrict S))}
    (hU : (U : X × X → ℝ) =ᵐ[(μ.restrict S).prod (μ.restrict S)] fun z ↦ u z.1) :
    μ.real S * ‖hu.toLp u‖ ^ 2 = ‖U‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hU_enorm : ‖U‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (μ.real S) * ‖hu.toLp u‖ₑ ^ (2 : ℝ) := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top (Lp.aestronglyMeasurable U),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    have hcongr : ∫⁻ z, ‖U z‖ₑ ^ (2 : ℝ) ∂((μ.restrict S).prod (μ.restrict S)) =
        ∫⁻ z, ‖u z.1‖ₑ ^ (2 : ℝ) ∂((μ.restrict S).prod (μ.restrict S)) :=
      lintegral_congr_ae (hU.mono fun z hz ↦ by change ‖U z‖ₑ ^ (2 : ℝ) = _; rw [hz])
    rw [hcongr, lintegral_enorm_sq_comp_fst hS_lt hu.aestronglyMeasurable,
      Measure.real_def, ENNReal.ofReal_toReal hS_lt.ne]
    congr 1
    rw [Lp.eNorm_def, eLpNorm_congr_ae hu.coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hu.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  have hreal := congrArg ENNReal.toReal hU_enorm
  simp only [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), Measure.real_def,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.rpow_two] at hreal
  exact hreal.symm

/-- Canonical continuous linear map projecting `NonlocalEnergySpace Ω Ω_I μ α` onto
`L²(Ω ∪ Ω_I)`. -/
def nonlocalEnergySpaceToLpS {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) :
    NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] Lp ℝ 2 (μ.restrict (Ω ∪ Ω_I)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦
        (memLp_witness_of_fst_ae hS_pos hS_lt p p.2.choose_spec.2.1).toLp p.2.choose
      map_add' := fun p q ↦ by
        apply Lp.ext
        have hp_ae := (memLp_witness_of_fst_ae hS_pos hS_lt p p.2.choose_spec.2.1).coeFn_toLp
        have hq_ae := (memLp_witness_of_fst_ae hS_pos hS_lt q q.2.choose_spec.2.1).coeFn_toLp
        have hpq_ae :=
          (memLp_witness_of_fst_ae hS_pos hS_lt (p + q) (p + q).2.choose_spec.2.1).coeFn_toLp
        have hadd_fst : (fun z : X × X ↦ ((p + q).2.choose) z.1) =ᵐ[
            (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
            fun z ↦ (p.2.choose + q.2.choose) z.1 := by
          filter_upwards [(p + q).2.choose_spec.2.1, Lp.coeFn_add p.1.fst q.1.fst,
            p.2.choose_spec.2.1, q.2.choose_spec.2.1] with z h1 h2 h3 h4
          change (p + q).1.fst z = (p + q).2.choose z.1 at h1
          have hadd : (p + q).1.fst z = p.1.fst z + q.1.fst z := h2
          simp only [Pi.add_apply, ← h1, hadd, h3, h4]
        have hsum_ae := ae_eq_of_fst_ae_eq hS_pos hS_lt hadd_fst
        exact (hpq_ae.trans hsum_ae).trans
          (hp_ae.symm.add hq_ae.symm |>.trans (Lp.coeFn_add _ _).symm)
      map_smul' := fun c p ↦ by
        apply Lp.ext
        have hp_ae := (memLp_witness_of_fst_ae hS_pos hS_lt p p.2.choose_spec.2.1).coeFn_toLp
        have hcp_ae :=
          (memLp_witness_of_fst_ae hS_pos hS_lt (c • p) (c • p).2.choose_spec.2.1).coeFn_toLp
        have hsmul_fst : (fun z : X × X ↦ ((c • p).2.choose) z.1) =ᵐ[
            (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
            fun z ↦ (c • p.2.choose) z.1 := by
          filter_upwards [(c • p).2.choose_spec.2.1, Lp.coeFn_smul c p.1.fst,
            p.2.choose_spec.2.1] with z h1 h2 h3
          change (c • p).1.fst z = (c • p).2.choose z.1 at h1
          have hsm : (c • p).1.fst z = c • p.1.fst z := h2
          simp only [Pi.smul_apply, smul_eq_mul, ← h1, hsm, h3]
        have hsm_ae := ae_eq_of_fst_ae_eq hS_pos hS_lt hsmul_fst
        exact (hcp_ae.trans hsm_ae).trans
          ((hp_ae.symm.const_smul c).trans (Lp.coeFn_smul _ _).symm) }
    ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ))
    (fun p ↦ by
      have hS_real_pos : 0 < μ.real (Ω ∪ Ω_I) :=
        ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
      have hu_mem := memLp_witness_of_fst_ae hS_pos hS_lt p p.2.choose_spec.2.1
      have hsq := toLpS_norm_sq_eq hS_lt hu_mem p.2.choose_spec.2.1
      have hfst_le : ‖p.1.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        change ‖p.1.fst‖ ^ 2 ≤ ‖(p : NonlocalEnergyAmbient Ω Ω_I μ H)‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hnorm_sq : ‖hu_mem.toLp p.2.choose‖ ^ 2 ≤
          ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖p‖) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hS_real_pos.le, show (-1 / 2 : ℝ) * ↑(2 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one]
        calc ‖hu_mem.toLp p.2.choose‖ ^ 2
            = (μ.real (Ω ∪ Ω_I))⁻¹ * (μ.real (Ω ∪ Ω_I) * ‖hu_mem.toLp p.2.choose‖ ^ 2) := by
              field_simp [hS_real_pos.ne']
          _ = (μ.real (Ω ∪ Ω_I))⁻¹ * ‖p.1.fst‖ ^ 2 := by rw [hsq]
          _ ≤ (μ.real (Ω ∪ Ω_I))⁻¹ * ‖p‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hfst_le (inv_nonneg.mpr hS_real_pos.le)
      have hnonneg : 0 ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖p‖ :=
        mul_nonneg (Real.rpow_nonneg hS_real_pos.le _) (norm_nonneg p)
      exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hnorm_sq)

/-- The first component `p.1.fst` agrees a.e. with `(x, y) ↦ (nonlocalEnergySpaceToLpS p) x`. -/
theorem nonlocalEnergySpaceToLpS_fst_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    (p.1.fst : X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ (nonlocalEnergySpaceToLpS hS_pos hS_lt p) z.1 := by
  have h1 := p.2.choose_spec.2.1
  have h2 := (memLp_witness_of_fst_ae hS_pos hS_lt p h1).coeFn_toLp
  have h2_fst := (Measure.quasiMeasurePreserving_fst
    (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae h2
  filter_upwards [h1, h2_fst] with z hz1 hz2
  exact hz1.trans hz2.symm

/-- The second component `p.1.snd` agrees a.e. with `nonlocalGrad α (nonlocalEnergySpaceToLpS p)`.
-/
theorem nonlocalEnergySpaceToLpS_snd_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    (p.1.snd : X × X → H) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α (nonlocalEnergySpaceToLpS hS_pos hS_lt p) z.1 z.2 := by
  have h1 := p.2.choose_spec.2.2
  have hcoe := (memLp_witness_of_fst_ae hS_pos hS_lt p p.2.choose_spec.2.1).coeFn_toLp
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hcoe
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hcoe
  filter_upwards [h1, hfst, hsnd] with z hz1 hz2 hz3
  rw [hz1, nonlocalGrad_apply, nonlocalGrad_apply]
  rw [show (nonlocalEnergySpaceToLpS hS_pos hS_lt p) z.2 = p.2.choose z.2 from hz3,
    show (nonlocalEnergySpaceToLpS hS_pos hS_lt p) z.1 = p.2.choose z.1 from hz2]

/-- `nonlocalEnergySpaceToLpS p` vanishes `μ|_{Ω_I}`-almost everywhere. -/
theorem nonlocalEnergySpaceToLpS_ae_zero_interaction {Ω Ω_I : Set X} {μ : Measure X}
    {α : X → X → H} (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    ∀ᵐ x ∂μ.restrict Ω_I, (nonlocalEnergySpaceToLpS hS_pos hS_lt p) x = 0 := by
  have hcoe := (memLp_witness_of_fst_ae hS_pos hS_lt p p.2.choose_spec.2.1).coeFn_toLp
  have hmono : μ.restrict Ω_I ≤ μ.restrict (Ω ∪ Ω_I) :=
    Measure.restrict_mono subset_union_right le_rfl
  filter_upwards [ae_mono hmono hcoe, p.2.choose_spec.1] with x h1 h2
  exact h1.trans h2

/-- Applying `nonlocalEnergySpaceToLpS` to `nonlocalEnergySpaceMk` recovers `u` a.e. on `S`. -/
theorem nonlocalEnergySpaceToLpS_mk_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (u : X → ℝ)
    (hu_mem : MemLp u 2 (μ.restrict (Ω ∪ Ω_I))) (hu_0 : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hgrad_mem : MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    (nonlocalEnergySpaceToLpS hS_pos hS_lt
      (nonlocalEnergySpaceMk hS_lt u hu_mem hu_0 hgrad_mem) : X → ℝ) =ᵐ[μ.restrict (Ω ∪ Ω_I)] u :=
  ae_eq_of_fst_ae_eq hS_pos hS_lt
    ((nonlocalEnergySpaceToLpS_fst_ae hS_pos hS_lt _).symm.trans
      (nonlocalEnergySpaceMk_fst_ae hS_lt u hu_mem hu_0 hgrad_mem))

/-- Norm bound `‖nonlocalEnergySpaceToLpS p‖ ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2) * ‖p‖`. -/
theorem norm_nonlocalEnergySpaceToLpS_le {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    ‖nonlocalEnergySpaceToLpS hS_pos hS_lt p‖ ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖p‖ := by
  have h1 := (nonlocalEnergySpaceToLpS hS_pos hS_lt (α := α)).le_opNorm p
  have h2 : ‖nonlocalEnergySpaceToLpS hS_pos hS_lt (α := α)‖ ≤
      (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) :=
    LinearMap.mkContinuous_norm_le _
      (Real.rpow_nonneg (ENNReal.toReal_pos hS_pos.ne' hS_lt.ne).le _) _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg p))

/-- Exact Hilbert norm decomposition `‖p‖ ^ 2 = μ.real S * ‖toLpS p‖ ^ 2 + ‖p.1.snd‖ ^ 2`. -/
theorem nonlocalEnergySpaceNorm_sq_eq {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    ‖p‖ ^ 2 = μ.real (Ω ∪ Ω_I) * ‖nonlocalEnergySpaceToLpS hS_pos hS_lt p‖ ^ 2 + ‖p.1.snd‖ ^ 2 := by
  change ‖(p : NonlocalEnergyAmbient Ω Ω_I μ H)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h1 := toLpS_norm_sq_eq hS_lt
    (Lp.memLp (nonlocalEnergySpaceToLpS hS_pos hS_lt p))
    (nonlocalEnergySpaceToLpS_fst_ae hS_pos hS_lt p)
  have hto : (Lp.memLp (nonlocalEnergySpaceToLpS hS_pos hS_lt p)).toLp
      (nonlocalEnergySpaceToLpS hS_pos hS_lt p) = nonlocalEnergySpaceToLpS hS_pos hS_lt p := by
    apply Lp.ext
    exact (Lp.memLp _).coeFn_toLp
  rw [hto] at h1
  rw [h1]

/-- Canonical restriction map `NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] Lp ℝ 2 (μ.restrict Ω)`. -/
def nonlocalEnergySpaceToLpOmega {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) :
    NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      (by simpa using Measure.restrict_mono subset_union_left le_rfl)).comp
    (nonlocalEnergySpaceToLpS hS_pos hS_lt)

/-- `nonlocalEnergySpaceToLpOmega p` agrees `μ|_Ω`-a.e. with `nonlocalEnergySpaceToLpS p`. -/
theorem nonlocalEnergySpaceToLpOmega_ae_eq_toLpS {Ω Ω_I : Set X} {μ : Measure X}
    {α : X → X → H} (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    (nonlocalEnergySpaceToLpOmega hS_pos hS_lt p : X → ℝ) =ᵐ[μ.restrict Ω]
      nonlocalEnergySpaceToLpS hS_pos hS_lt p :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ _

/-- Applying `nonlocalEnergySpaceToLpOmega` to `nonlocalEnergySpaceMk` recovers `u` a.e. on `Ω`. -/
theorem nonlocalEnergySpaceToLpOmega_mk_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (u : X → ℝ)
    (hu_mem : MemLp u 2 (μ.restrict (Ω ∪ Ω_I))) (hu_0 : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hgrad_mem : MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    (nonlocalEnergySpaceToLpOmega hS_pos hS_lt
      (nonlocalEnergySpaceMk hS_lt u hu_mem hu_0 hgrad_mem) : X → ℝ) =ᵐ[μ.restrict Ω] u :=
  (nonlocalEnergySpaceToLpOmega_ae_eq_toLpS hS_pos hS_lt _).trans
    (ae_mono (Measure.restrict_mono subset_union_left le_rfl)
      (nonlocalEnergySpaceToLpS_mk_ae hS_pos hS_lt u hu_mem hu_0 hgrad_mem))

/-- Norm bound `‖nonlocalEnergySpaceToLpOmega p‖ ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2) * ‖p‖`. -/
theorem norm_nonlocalEnergySpaceToLpOmega_le {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt p‖ ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖p‖ := by
  have h1 := (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa using Measure.restrict_mono subset_union_left le_rfl)).le_opNorm
    (nonlocalEnergySpaceToLpS hS_pos hS_lt p)
  have h2 := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (c := (1 : ℝ≥0∞))
    ENNReal.one_ne_top (μ := μ.restrict Ω) (ν := μ.restrict (Ω ∪ Ω_I))
    (by simpa using Measure.restrict_mono subset_union_left le_rfl)
  simp only [ENNReal.toReal_one, Real.one_rpow] at h2
  exact h1.trans (by
    calc ‖(Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ :
          Lp ℝ 2 (μ.restrict (Ω ∪ Ω_I)) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))‖ *
          ‖nonlocalEnergySpaceToLpS hS_pos hS_lt p‖
        ≤ 1 * ‖nonlocalEnergySpaceToLpS hS_pos hS_lt p‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖nonlocalEnergySpaceToLpS hS_pos hS_lt p‖ := one_mul _
      _ ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖p‖ :=
          norm_nonlocalEnergySpaceToLpS_le hS_pos hS_lt p)

end EnergySpace

/-! ### Part 2: $L^2(\Omega)$ and Fractional Sobolev `MemWspZero` identifications -/

section SpaceIdentifications

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extending an `L²(Ω)` function by zero outside `Ω` produces an element of `L²(Ω ∪ Ω_I)`. -/
theorem memLp_indicator_restrict_union {Ω Ω_I : Set X} {μ : Measure X}
    (hΩ : MeasurableSet Ω) (u : Lp ℝ 2 (μ.restrict Ω)) :
    MemLp (Ω.indicator u) 2 (μ.restrict (Ω ∪ Ω_I)) := by
  have hu_all : MemLp (Ω.indicator u) 2 μ :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)
  exact hu_all.mono_measure Measure.restrict_le_self

omit [MeasurableSpace X] in
private lemma enorm_nonlocalGrad_sq_le {α : X → X → H} (u : X → ℝ) (x y : X) :
    ‖nonlocalGrad α u x y‖ₑ ^ (2 : ℝ) ≤
      (2 : ℝ≥0∞) * (‖u x‖ₑ ^ (2 : ℝ) + ‖u y‖ₑ ^ (2 : ℝ)) * ‖α x y‖ₑ ^ (2 : ℝ) := by
  have hnorm : ‖nonlocalGrad α u x y‖ₑ = ‖u y - u x‖ₑ * ‖α x y‖ₑ := by
    rw [nonlocalGrad_apply, eNorm_neg, eNorm_smul]
  rw [hnorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  gcongr
  have hreal : |u y - u x| ^ (2 : ℕ) ≤ 2 * (|u x| ^ (2 : ℕ) + |u y| ^ (2 : ℕ)) := by
    rw [sq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (u x + u y)]
  have hsub : ‖u y - u x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|u y - u x| ^ (2 : ℕ)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
  have hx : ‖u x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|u x| ^ (2 : ℕ)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
  have hy : ‖u y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|u y| ^ (2 : ℕ)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hsub, hx, hy, ← ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) 2)
      (pow_nonneg (abs_nonneg _) 2), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Square-integrability of `nonlocalGrad α u` on `S × S` under bounded $L^2$-degree of `α`. -/
theorem memLp_nonlocalGrad_of_degree_bound {Ω Ω_I : Set X} {μ : Measure X}
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤) {α : X → X → H}
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ}
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    {u : X → ℝ} (hu : MemLp u 2 (μ.restrict (Ω ∪ Ω_I))) :
    MemLp (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))) := by
  set S := Ω ∪ Ω_I
  set ν := μ.restrict S
  set ν2 := ν.prod ν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_lt_top hS_lt
  have hu1 : AEStronglyMeasurable (fun z : X × X ↦ u z.1) ν2 :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))
  have hu2 : AEStronglyMeasurable (fun z : X × X ↦ u z.2) ν2 :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))
  have hmeas : AEStronglyMeasurable (fun z : X × X ↦ nonlocalGrad α u z.1 z.2) ν2 :=
    ((hu2.sub hu1).smul hα_meas).neg
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hmeas, ENNReal.toReal_ofNat]
  have hm1 : AEMeasurable (fun z : X × X ↦ ‖u z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ)) ν2 :=
    (hu1.eNorm.pow_const 2).mul (hα_meas.eNorm.pow_const 2)
  have hm2 : AEMeasurable (fun z : X × X ↦ ‖u z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ)) ν2 :=
    (hu2.eNorm.pow_const 2).mul (hα_meas.eNorm.pow_const 2)
  have hI1 : ∫⁻ z : X × X, ‖u z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 ≤
      ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [lintegral_prod _ hm1]
    have hrow : ∀ᵐ x ∂ν,
        ∫⁻ y, ‖u x‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) ∂ν ≤
          ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal C := by
      filter_upwards [hdeg1] with x hx
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)]
      gcongr
    calc ∫⁻ x, ∫⁻ y, ‖u x‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) ∂ν ∂ν
        ≤ ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal C ∂ν := lintegral_mono_ae hrow
      _ = ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν := by
          rw [lintegral_mul_const'' _ (hu.aestronglyMeasurable.eNorm.pow_const 2), mul_comm]
  have hI2 : ∫⁻ z : X × X, ‖u z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 ≤
      ENNReal.ofReal C * ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [lintegral_prod_symm _ hm2]
    have hcol : ∀ᵐ y ∂ν,
        ∫⁻ x, ‖u y‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) ∂ν ≤
          ‖u y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal C := by
      filter_upwards [hdeg2] with y hy
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)]
      gcongr
    calc ∫⁻ y, ∫⁻ x, ‖u y‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) ∂ν ∂ν
        ≤ ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal C ∂ν := lintegral_mono_ae hcol
      _ = ENNReal.ofReal C * ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν := by
          rw [lintegral_mul_const'' _ (hu.aestronglyMeasurable.eNorm.pow_const 2), mul_comm]
  have hle : ∫⁻ z : X × X, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 ≤
      4 * ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν := by
    calc ∫⁻ z : X × X, ‖nonlocalGrad α u z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2
        ≤ ∫⁻ z : X × X, ((2 : ℝ≥0∞) * (‖u z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ)) +
            (2 : ℝ≥0∞) * (‖u z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ))) ∂ν2 := by
          refine lintegral_mono fun z ↦ (enorm_nonlocalGrad_sq_le u z.1 z.2).trans_eq ?_
          ring
      _ = (2 : ℝ≥0∞) * (∫⁻ z : X × X, ‖u z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) +
            (2 : ℝ≥0∞) * (∫⁻ z : X × X, ‖u z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) := by
          rw [lintegral_add_left' (hm1.const_mul 2), lintegral_const_mul'' _ hm1,
            lintegral_const_mul'' _ hm2]
      _ ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν) +
            (2 : ℝ≥0∞) * (ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν) := by gcongr
      _ = 4 * ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν := by ring
  have hfin_u : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    have hlt := hu.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hu.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
  have hfin_rhs : 4 * ENNReal.ofReal C * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hfin_u
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt hle hfin_rhs).ne

private lemma indicator_ae_eq_of_restrict {Ω : Set X} {μ : Measure X} (hΩ : MeasurableSet Ω)
    {f g : X → ℝ} (h : f =ᵐ[μ.restrict Ω] g) :
    Ω.indicator f =ᵐ[μ] Ω.indicator g := by
  filter_upwards [(ae_restrict_iff' hΩ).mp h] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ, hx hxΩ]
  · simp [hxΩ]

/-- Extending any function by zero outside `Ω` vanishes `μ|_{Ω_I}`-a.e. when `Disjoint Ω Ω_I`. -/
theorem ae_zero_interaction_of_indicator {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (u : X → ℝ) :
    ∀ᵐ x ∂μ.restrict Ω_I, Ω.indicator u x = 0 := by
  refine ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl) ?_
  filter_upwards [ae_restrict_mem hΩ.compl] with x hx
  exact Set.indicator_of_notMem hx u

/-- Underlying `NonlocalEnergySpace` representative of `Ω.indicator u` for `u ∈ L²(Ω)`. -/
def nonlocalEnergySpaceFromLpFun {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ}
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    NonlocalEnergySpace Ω Ω_I μ α :=
  nonlocalEnergySpaceMk hS_lt (Ω.indicator u) (memLp_indicator_restrict_union hΩ u)
    (ae_zero_interaction_of_indicator hdisj hΩ u)
    (memLp_nonlocalGrad_of_degree_bound hS_lt hα_meas hdeg1 hdeg2
      (memLp_indicator_restrict_union hΩ u))

/-- First component a.e. equality for `nonlocalEnergySpaceFromLpFun`. -/
theorem nonlocalEnergySpaceFromLpFun_fst_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ}
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    ((nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.fst : X × X → ℝ) =ᵐ[
        (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ Ω.indicator u z.1 :=
  nonlocalEnergySpaceMk_fst_ae hS_lt (Ω.indicator u) (memLp_indicator_restrict_union hΩ u)
    (ae_zero_interaction_of_indicator hdisj hΩ u)
    (memLp_nonlocalGrad_of_degree_bound hS_lt hα_meas hdeg1 hdeg2
      (memLp_indicator_restrict_union hΩ u))

/-- Second component a.e. equality for `nonlocalEnergySpaceFromLpFun`. -/
theorem nonlocalEnergySpaceFromLpFun_snd_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ}
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    ((nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.snd : X × X → H) =ᵐ[
        (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α (Ω.indicator u) z.1 z.2 :=
  nonlocalEnergySpaceMk_snd_ae hS_lt (Ω.indicator u) (memLp_indicator_restrict_union hΩ u)
    (ae_zero_interaction_of_indicator hdisj hΩ u)
    (memLp_nonlocalGrad_of_degree_bound hS_lt hα_meas hdeg1 hdeg2
      (memLp_indicator_restrict_union hΩ u))

private lemma norm_nonlocalEnergySpaceFromLpFun_le {Ω Ω_I : Set X} {μ : Measure X}
    {α : X → X → H} (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    ‖nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u‖ ≤
      Real.sqrt (μ.real (Ω ∪ Ω_I) + 4 * C) * ‖u‖ := by
  set S := Ω ∪ Ω_I
  set ν := μ.restrict S
  set ν2 := ν.prod ν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_lt_top hS_lt
  let u_ext := Ω.indicator (u : X → ℝ)
  have hu_mem := memLp_indicator_restrict_union (Ω_I := Ω_I) hΩ u
  have hgrad_mem := memLp_nonlocalGrad_of_degree_bound hS_lt hα_meas hdeg1 hdeg2 hu_mem
  let p := nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hu_enorm_eq : ∫⁻ x, ‖u_ext x‖ₑ ^ (2 : ℝ) ∂ν = ‖u‖ₑ ^ (2 : ℝ) := by
    have hind : (fun x : X ↦ ‖u_ext x‖ₑ ^ (2 : ℝ)) =
        Ω.indicator (fun x : X ↦ ‖u x‖ₑ ^ (2 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Ω <;> simp [u_ext, hx]
    rw [hind, lintegral_indicator hΩ, Lp.eNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top (Lp.aestronglyMeasurable u),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one]
    have hinter : Ω ∩ S = Ω := inter_eq_self_of_subset_left subset_union_left
    rw [Measure.restrict_restrict hΩ, hinter]
  have hp_fst_enorm : ‖p.1.fst‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (μ.real S) * ‖u‖ₑ ^ (2 : ℝ) := by
    rw [Lp.eNorm_def,
      eLpNorm_congr_ae (nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1
        hdeg2 u),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top
        (memLp_comp_fst_of_memLp hS_lt hu_mem).aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one, lintegral_enorm_sq_comp_fst hS_lt hu_mem.aestronglyMeasurable,
      hu_enorm_eq, Measure.real_def, ENNReal.ofReal_toReal hS_lt.ne]
  have hp_snd_enorm : ‖p.1.snd‖ₑ ^ (2 : ℝ) ≤ 4 * ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ) := by
    rw [Lp.eNorm_def,
      eLpNorm_congr_ae (nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1
        hdeg2 u),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top hgrad_mem.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one]
    have hm1 : AEMeasurable (fun z : X × X ↦ ‖u_ext z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ))
        ν2 :=
      ((hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))).eNorm.pow_const 2).mul
        (hα_meas.eNorm.pow_const 2)
    have hm2 : AEMeasurable (fun z : X × X ↦ ‖u_ext z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ))
        ν2 :=
      ((hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))).eNorm.pow_const 2).mul
        (hα_meas.eNorm.pow_const 2)
    have hI1 : ∫⁻ z : X × X, ‖u_ext z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 ≤
        ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ) := by
      rw [lintegral_prod _ hm1, ← hu_enorm_eq]
      calc ∫⁻ x, ∫⁻ y, ‖u_ext x‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) ∂ν ∂ν
          ≤ ∫⁻ x, ‖u_ext x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal C ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [hdeg1] with x hx
            rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)]
            gcongr
        _ = ENNReal.ofReal C * ∫⁻ x, ‖u_ext x‖ₑ ^ (2 : ℝ) ∂ν := by
            rw [lintegral_mul_const'' _
              (hu_mem.aestronglyMeasurable.eNorm.pow_const 2), mul_comm]
    have hI2 : ∫⁻ z : X × X, ‖u_ext z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2 ≤
        ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ) := by
      rw [lintegral_prod_symm _ hm2, ← hu_enorm_eq]
      calc ∫⁻ y, ∫⁻ x, ‖u_ext y‖ₑ ^ (2 : ℝ) * ‖α x y‖ₑ ^ (2 : ℝ) ∂ν ∂ν
          ≤ ∫⁻ y, ‖u_ext y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal C ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [hdeg2] with y hy
            rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)]
            gcongr
        _ = ENNReal.ofReal C * ∫⁻ y, ‖u_ext y‖ₑ ^ (2 : ℝ) ∂ν := by
            rw [lintegral_mul_const'' _
              (hu_mem.aestronglyMeasurable.eNorm.pow_const 2), mul_comm]
    calc ∫⁻ z : X × X, ‖nonlocalGrad α u_ext z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2
        ≤ ∫⁻ z : X × X, ((2 : ℝ≥0∞) * (‖u_ext z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ)) +
            (2 : ℝ≥0∞) * (‖u_ext z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ))) ∂ν2 := by
          refine lintegral_mono fun z ↦ (enorm_nonlocalGrad_sq_le u_ext z.1 z.2).trans_eq ?_
          ring
      _ = (2 : ℝ≥0∞) * (∫⁻ z : X × X, ‖u_ext z.1‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) +
            (2 : ℝ≥0∞) *
              (∫⁻ z : X × X, ‖u_ext z.2‖ₑ ^ (2 : ℝ) * ‖α z.1 z.2‖ₑ ^ (2 : ℝ) ∂ν2) := by
          rw [lintegral_add_left' (hm1.const_mul 2), lintegral_const_mul'' _ hm1,
            lintegral_const_mul'' _ hm2]
      _ ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ)) +
            (2 : ℝ≥0∞) * (ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ)) := by gcongr
      _ = 4 * ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ) := by ring
  have hfst_real : ‖p.1.fst‖ ^ 2 = μ.real S * ‖u‖ ^ 2 := by
    have h := congrArg ENNReal.toReal hp_fst_enorm
    simp only [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), Measure.real_def,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.rpow_two] at h
    exact h
  have hsnd_real : ‖p.1.snd‖ ^ 2 ≤ 4 * C * ‖u‖ ^ 2 := by
    have hfin : 4 * ENNReal.ofReal C * ‖u‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_lt_top.ne)
    have h := ENNReal.toReal_mono hfin hp_snd_enorm
    simp only [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hC, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two] at h
    exact h
  have hp_sq : ‖p‖ ^ 2 ≤ (Real.sqrt (μ.real S + 4 * C) * ‖u‖) ^ 2 := by
    change ‖(p : NonlocalEnergyAmbient Ω Ω_I μ H)‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2, hfst_real, mul_pow,
      Real.sq_sqrt (by positivity)]
    linarith
  exact (sq_le_sq₀ (norm_nonneg p) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp hp_sq

/-- Continuous linear embedding `Lp ℝ 2 (μ.restrict Ω) →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α`
extending by zero outside `Ω` under bounded $L^2$-degree of `α`. -/
def nonlocalEnergySpaceFromLpOmega {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C) :
    Lp ℝ 2 (μ.restrict Ω) →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α :=
  LinearMap.mkContinuous
    { toFun := nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
      map_add' := fun u v ↦ by
        have hadd_all : Ω.indicator ⇑(u + v) =ᵐ[μ.restrict (Ω ∪ Ω_I)]
            fun x ↦ Ω.indicator u x + Ω.indicator v x := by
          refine ae_mono Measure.restrict_le_self ?_
          filter_upwards [indicator_ae_eq_of_restrict hΩ (Lp.coeFn_add u v)] with x hx
          rw [hx]
          by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
        apply Subtype.ext; apply WithLp.ofLp_injective; apply Prod.ext
        · change (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 (u + v)).1.fst =
            (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.fst +
            (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v).1.fst
          apply Lp.ext
          have hae_add := (Measure.quasiMeasurePreserving_fst
            (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hadd_all
          have hfst_uv := nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
            (u + v)
          have hfst_u := nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u
          have hfst_v := nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v
          have hsum_ae : (fun z : X × X ↦ Ω.indicator u z.1 + Ω.indicator v z.1) =ᵐ[
              (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
              ↑↑((nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.fst +
                (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v).1.fst) := by
            filter_upwards [hfst_u, hfst_v, Lp.coeFn_add
              (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.fst
              (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v).1.fst]
              with z h1 h2 h3
            rw [h3, Pi.add_apply, h1, h2]
          exact hfst_uv.trans (Filter.EventuallyEq.trans hae_add hsum_ae)
        · change (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 (u + v)).1.snd =
            (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.snd +
            (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v).1.snd
          apply Lp.ext
          have hf := (Measure.quasiMeasurePreserving_fst
            (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hadd_all
          have hs := (Measure.quasiMeasurePreserving_snd
            (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hadd_all
          have hsnd_uv := nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
            (u + v)
          have hsnd_u := nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u
          have hsnd_v := nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v
          have hsum_ae : (fun z : X × X ↦ nonlocalGrad α (Ω.indicator ⇑(u + v)) z.1 z.2) =ᵐ[
              (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
              ↑↑((nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.snd +
                (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v).1.snd) := by
            filter_upwards [hf, hs, hsnd_u, hsnd_v, Lp.coeFn_add
              (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.snd
              (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 v).1.snd]
              with z hzf hzs h1 h2 h3
            rw [h3, Pi.add_apply, h1, h2, ← nonlocalGrad_add, nonlocalGrad_apply,
              nonlocalGrad_apply, hzf, hzs]
            simp only [Pi.add_apply]
          exact hsnd_uv.trans hsum_ae
      map_smul' := fun c u ↦ by
        have hsm_all : Ω.indicator ⇑(c • u) =ᵐ[μ.restrict (Ω ∪ Ω_I)]
            fun x ↦ c * Ω.indicator u x := by
          refine ae_mono Measure.restrict_le_self ?_
          filter_upwards [indicator_ae_eq_of_restrict hΩ (Lp.coeFn_smul c u)] with x hx
          rw [hx]
          by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
        apply Subtype.ext; apply WithLp.ofLp_injective; apply Prod.ext
        · change (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 (c • u)).1.fst =
            c • (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.fst
          apply Lp.ext
          have hsm := (Measure.quasiMeasurePreserving_fst
            (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hsm_all
          have hfst_cu := nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
            (c • u)
          have hfst_u := nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u
          have hsm_ae : (fun z : X × X ↦ Ω.indicator ⇑(c • u) z.1) =ᵐ[
              (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
              ↑↑(c • (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
                u).1.fst) := by
            filter_upwards [hsm, hfst_u, Lp.coeFn_smul c
              (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.fst]
              with z hz h1 h2
            rw [h2, Pi.smul_apply, h1, hz, smul_eq_mul]
          exact hfst_cu.trans hsm_ae
        · change (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 (c • u)).1.snd =
            c • (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.snd
          apply Lp.ext
          have hf := (Measure.quasiMeasurePreserving_fst
            (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hsm_all
          have hs := (Measure.quasiMeasurePreserving_snd
            (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hsm_all
          have hsnd_cu := nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
            (c • u)
          have hsnd_u := nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u
          have hsm_ae : (fun z : X × X ↦ nonlocalGrad α (Ω.indicator ⇑(c • u)) z.1 z.2) =ᵐ[
              (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
              ↑↑(c • (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2
                u).1.snd) := by
            filter_upwards [hf, hs, hsnd_u, Lp.coeFn_smul c
              (nonlocalEnergySpaceFromLpFun hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u).1.snd]
              with z hzf hzs h1 h2
            rw [h2, Pi.smul_apply, h1, ← nonlocalGrad_smul, nonlocalGrad_apply,
              nonlocalGrad_apply, hzf, hzs]
            simp only [Pi.smul_apply, smul_eq_mul]
          exact hsnd_cu.trans hsm_ae }
    (Real.sqrt (μ.real (Ω ∪ Ω_I) + 4 * C))
    (norm_nonlocalEnergySpaceFromLpFun_le hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2)

/-- First component a.e. equality for `nonlocalEnergySpaceFromLpOmega`. -/
theorem nonlocalEnergySpaceFromLpOmega_fst_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    ((nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u).1.fst :
        X × X → ℝ) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ Ω.indicator u z.1 :=
  nonlocalEnergySpaceFromLpFun_fst_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u

/-- Second component a.e. equality for `nonlocalEnergySpaceFromLpOmega`. -/
theorem nonlocalEnergySpaceFromLpOmega_snd_ae {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    ((nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u).1.snd :
        X × X → H) =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
      fun z ↦ nonlocalGrad α (Ω.indicator u) z.1 z.2 :=
  nonlocalEnergySpaceFromLpFun_snd_ae hdisj hΩ hS_lt hα_meas hdeg1 hdeg2 u

/-- Applying `nonlocalEnergySpaceToLpOmega` after `nonlocalEnergySpaceFromLpOmega` is the
identity on `L²(Ω)`. -/
theorem nonlocalEnergySpaceToLpOmega_fromLpOmega {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_pos : 0 < μ (Ω ∪ Ω_I))
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (u : Lp ℝ 2 (μ.restrict Ω)) :
    nonlocalEnergySpaceToLpOmega hS_pos hS_lt
      (nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u) = u := by
  apply Lp.ext
  have h1 := nonlocalEnergySpaceToLpOmega_ae_eq_toLpS hS_pos hS_lt
    (nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u)
  have h2_prod : (fun z : X × X ↦
      (nonlocalEnergySpaceToLpS hS_pos hS_lt
        (nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u) : X → ℝ) z.1)
      =ᵐ[(μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))] fun z ↦ Ω.indicator u z.1 :=
    (nonlocalEnergySpaceToLpS_fst_ae hS_pos hS_lt _).symm.trans
      (nonlocalEnergySpaceFromLpOmega_fst_ae hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u)
  have h2 : (nonlocalEnergySpaceToLpS hS_pos hS_lt
      (nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2 u) : X → ℝ)
      =ᵐ[μ.restrict Ω] Ω.indicator u :=
    ae_mono (Measure.restrict_mono subset_union_left le_rfl)
      (ae_eq_of_fst_ae_eq hS_pos hS_lt h2_prod)
  have h3 : Ω.indicator (u : X → ℝ) =ᵐ[μ.restrict Ω] u := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact Set.indicator_of_mem hx u
  exact h1.trans (h2.trans h3)

/-- Identification of `NonlocalEnergySpace Ω Ω_I μ α` with `L²(Ω)` whenever `α` has bounded
$L^2$-degree on `S × S`, `Ω` is measurable, `Disjoint Ω Ω_I`, and `0 < μ (Ω ∪ Ω_I) < ∞`. -/
def nonlocalEnergySpaceEquivLp {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_pos : 0 < μ (Ω ∪ Ω_I))
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C) :
    NonlocalEnergySpace Ω Ω_I μ α ≃L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  let toF := nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt
  let invF := nonlocalEnergySpaceFromLpOmega hdisj hΩ hS_lt hα_meas hC hdeg1 hdeg2
  { toLinearEquiv :=
      { toFun := toF
        invFun := invF
        map_add' := toF.map_add
        map_smul' := toF.map_smul
        left_inv := fun p ↦ by
          have h_omega : (toF p : X → ℝ) =ᵐ[μ.restrict Ω]
              nonlocalEnergySpaceToLpS hS_pos hS_lt p :=
            nonlocalEnergySpaceToLpOmega_ae_eq_toLpS hS_pos hS_lt p
          have h_on_Ω : Ω.indicator (toF p : X → ℝ) =ᵐ[μ.restrict Ω]
              nonlocalEnergySpaceToLpS hS_pos hS_lt p := by
            filter_upwards [ae_restrict_mem hΩ, h_omega] with x hxΩ hx
            rw [Set.indicator_of_mem hxΩ, hx]
          have h_on_I : Ω.indicator (toF p : X → ℝ) =ᵐ[μ.restrict Ω_I]
              nonlocalEnergySpaceToLpS hS_pos hS_lt p := by
            have hI0 := nonlocalEnergySpaceToLpS_ae_zero_interaction hS_pos hS_lt p
            filter_upwards [ae_mono (Measure.restrict_mono hdisj.subset_compl_left le_rfl)
              (ae_restrict_mem hΩ.compl), hI0] with x hxΩc hx0
            rw [Set.indicator_of_notMem hxΩc, hx0]
          have h_on_S : Ω.indicator (toF p : X → ℝ) =ᵐ[μ.restrict (Ω ∪ Ω_I)]
              nonlocalEnergySpaceToLpS hS_pos hS_lt p := by
            rw [Filter.EventuallyEq, ae_iff]
            have hle := Measure.restrict_union_le (μ := μ) Ω Ω_I
            have h1 : (μ.restrict Ω) {x | ¬ Ω.indicator (toF p : X → ℝ) x =
                nonlocalEnergySpaceToLpS hS_pos hS_lt p x} = 0 := ae_iff.mp h_on_Ω
            have h2 : (μ.restrict Ω_I) {x | ¬ Ω.indicator (toF p : X → ℝ) x =
                nonlocalEnergySpaceToLpS hS_pos hS_lt p x} = 0 := ae_iff.mp h_on_I
            exact le_antisymm ((hle _).trans (by simp [h1, h2])) bot_le
          apply Subtype.ext; apply WithLp.ofLp_injective; apply Prod.ext
          · apply Lp.ext
            have h_fst1 := nonlocalEnergySpaceFromLpOmega_fst_ae hdisj hΩ hS_lt hα_meas hC
              hdeg1 hdeg2 (toF p)
            have h_fst2 : (fun z : X × X ↦ Ω.indicator (toF p : X → ℝ) z.1) =ᵐ[
                (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
                fun z ↦ (nonlocalEnergySpaceToLpS hS_pos hS_lt p) z.1 :=
              (Measure.quasiMeasurePreserving_fst
                (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae h_on_S
            have h_fst3 := (nonlocalEnergySpaceToLpS_fst_ae hS_pos hS_lt p).symm
            exact h_fst1.trans (h_fst2.trans h_fst3)
          · apply Lp.ext
            have h_snd1 := nonlocalEnergySpaceFromLpOmega_snd_ae hdisj hΩ hS_lt hα_meas hC
              hdeg1 hdeg2 (toF p)
            have h1 := (Measure.quasiMeasurePreserving_fst
              (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae h_on_S
            have h2 := (Measure.quasiMeasurePreserving_snd
              (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae h_on_S
            have h_snd2 : (fun z : X × X ↦ nonlocalGrad α (Ω.indicator ⇑(toF p)) z.1 z.2) =ᵐ[
                (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))]
                fun z ↦ nonlocalGrad α (nonlocalEnergySpaceToLpS hS_pos hS_lt p) z.1 z.2 := by
              filter_upwards [h1, h2] with z hz1 hz2
              rw [nonlocalGrad_apply, nonlocalGrad_apply, hz1, hz2]
            have h_snd3 := (nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt p).symm
            exact h_snd1.trans (h_snd2.trans h_snd3)
        right_inv := nonlocalEnergySpaceToLpOmega_fromLpOmega hdisj hΩ hS_pos hS_lt hα_meas hC
          hdeg1 hdeg2 }
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

/-- Forward map of `nonlocalEnergySpaceEquivLp` is `nonlocalEnergySpaceToLpOmega`. -/
theorem nonlocalEnergySpaceEquivLp_apply {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_pos : 0 < μ (Ω ∪ Ω_I))
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    nonlocalEnergySpaceEquivLp hdisj hΩ hS_pos hS_lt hα_meas hC hdeg1 hdeg2 p =
      nonlocalEnergySpaceToLpOmega hS_pos hS_lt p := by rfl

/-- Antisymmetric-kernel specialization of `nonlocalEnergySpaceEquivLp` requiring only the single
degree bound `∫_S ‖α(x, y)‖² dμ(y) ≤ C`. -/
def nonlocalEnergySpaceEquivLpOfIsAntisymKernel {Ω Ω_I : Set X} {μ : Measure X}
    {α : X → X → H} (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (hα : IsAntisymKernel α)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C) :
    NonlocalEnergySpace Ω Ω_I μ α ≃L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  nonlocalEnergySpaceEquivLp hdisj hΩ hS_pos hS_lt hα_meas hC hdeg
    (hdeg.mono fun y hy ↦ by
      simpa only [hα _ y, eNorm_neg] using hy)

/-- Uniformly-bounded-kernel specialization of `nonlocalEnergySpaceEquivLp`. -/
def nonlocalEnergySpaceEquivLpOfBound {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_pos : 0 < μ (Ω ∪ Ω_I))
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (hS_meas : MeasurableSet (Ω ∪ Ω_I))
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M : ℝ} (hM : 0 ≤ M) (hα_bdd : ∀ x ∈ Ω ∪ Ω_I, ∀ y ∈ Ω ∪ Ω_I, ‖α x y‖ ≤ M) :
    NonlocalEnergySpace Ω Ω_I μ α ≃L[ℝ] Lp ℝ 2 (μ.restrict Ω) := by
  have hbound : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (M ^ 2 * μ.real (Ω ∪ Ω_I)) := by
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    have hle : ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤
        ∫⁻ _ in Ω ∪ Ω_I, ENNReal.ofReal M ^ (2 : ℝ) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hS_meas] with y hy
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hα_bdd x hx y hy)
    refine hle.trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow hM 2, Measure.real_def, ENNReal.ofReal_mul (pow_nonneg hM 2),
      ENNReal.ofReal_toReal hS_lt.ne]
  have hbound2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (M ^ 2 * μ.real (Ω ∪ Ω_I)) := by
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hle : ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤
        ∫⁻ _ in Ω ∪ Ω_I, ENNReal.ofReal M ^ (2 : ℝ) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hα_bdd x hx y hy)
    refine hle.trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow hM 2, Measure.real_def, ENNReal.ofReal_mul (pow_nonneg hM 2),
      ENNReal.ofReal_toReal hS_lt.ne]
  exact nonlocalEnergySpaceEquivLp hdisj hΩ hS_pos hS_lt hα_meas
    (mul_nonneg (sq_nonneg M) ENNReal.toReal_nonneg) hbound hbound2

/-- Forward map of `nonlocalEnergySpaceEquivLpOfBound` is `nonlocalEnergySpaceToLpOmega`. -/
theorem nonlocalEnergySpaceEquivLpOfBound_apply {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω) (hS_pos : 0 < μ (Ω ∪ Ω_I))
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (hS_meas : MeasurableSet (Ω ∪ Ω_I))
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M : ℝ} (hM : 0 ≤ M) (hα_bdd : ∀ x ∈ Ω ∪ Ω_I, ∀ y ∈ Ω ∪ Ω_I, ‖α x y‖ ≤ M)
    (p : NonlocalEnergySpace Ω Ω_I μ α) :
    nonlocalEnergySpaceEquivLpOfBound hdisj hΩ hS_pos hS_lt hS_meas hα_meas hM hα_bdd p =
      nonlocalEnergySpaceToLpOmega hS_pos hS_lt p := by
  unfold nonlocalEnergySpaceEquivLpOfBound
  exact nonlocalEnergySpaceEquivLp_apply hdisj hΩ hS_pos hS_lt hα_meas _ _ _ p

end SpaceIdentifications

end Papers.arxiv_1411_1817

end
