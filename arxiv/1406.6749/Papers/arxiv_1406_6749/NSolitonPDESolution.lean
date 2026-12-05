module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyi Zhu, Yonghui Kuang, "Cusp solitons to
   the long-short waves equation and the $\bar\partial$-dressing method", arXiv:1406.6749,
   https://arxiv.org/abs/1406.6749, DOI: https://doi.org/10.1016/S0034-4877(15)30003-3. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_6749.MatrixSplitting
public import Papers.arxiv_1406_6749.NSolitonLinearSystem
public import Papers.arxiv_1406_6749.NSolitonLaxPair
public import Papers.arxiv_1406_6749.OneAndTwoSolitons
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Bounded

import Papers.arxiv_1406_6749.DbarDressing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# End-to-End Verification of the $N$-Soliton PDE Solution and Second $\mathcal{B}$-Symmetry

Formalizes Sections 2–4 of Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves
equation and the $\bar\partial$-dressing method* (`arXiv:1406.6749`), proving under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) the asymptotic normalization, coupled and
Hermitian-reduced LSW PDE solutions, one- and two-soliton specializations, and second
$\mathcal{B}$-symmetry.

## Main declarations

- **Asymptotic behavior and PDE verification**: `tendsto_solitonWave_cobounded`,
  `exists_spectral_param_isUnit_solitonWave`, `isCoupledLSWSolutionOn_solitonField`,
  `isLongShortWaveSolutionOn_soliton`, `oneSoliton_isLongShortWaveSolution`,
  `twoSoliton_isLongShortWaveSolutionOn`.
- **Second Hermitian $\mathcal{B}$-symmetry**: `solitonPsi_mul_metricMatrix_mul_conjTranspose`,
  `solitonPsi_conjTranspose_mul_metricMatrix_mul`.

## Source correspondence

- `\label{c13}`, `\label{c14}`: `isCoupledLSWSolutionOn_solitonField`,
  `solitonPsi_mul_metricMatrix_mul_conjTranspose`,
  `solitonPsi_conjTranspose_mul_metricMatrix_mul`.
- `\label{a1}`, `\label{d9}`–`\label{d17}`: `isLongShortWaveSolutionOn_soliton`,
  `oneSoliton_isLongShortWaveSolution`, `twoSoliton_isLongShortWaveSolutionOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1406_6749

open Bornology Filter Matrix Topology

/-! ### 4. End-to-end PDE solutions and second $\mathcal{B}$-symmetry -/

section PDESolutionsAndSymmetry

variable {N : ℕ}
local notation "cj" => starRingEnd ℂ

private lemma flipMatrix_conj_entry (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (flipMatrix * M * flipMatrix) i j = M i.rev j.rev := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.rev]

private lemma flipMatrix_conj_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) : flipMatrix * (A * B) *
    flipMatrix = (flipMatrix * A * flipMatrix) * (flipMatrix * B * flipMatrix) := by
  calc flipMatrix * (A * B) * flipMatrix = flipMatrix * A * 1 * B * flipMatrix := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← flipMatrix_mul_self]; simp only [Matrix.mul_assoc]

private lemma pole_ne_zero {k l : Fin N → ℂ} {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    (∀ m, l m - z ≠ 0) ∧ (∀ m, l m + z ≠ 0) ∧ (∀ n, k n - z ≠ 0) ∧ (∀ n, k n + z ≠ 0) :=
  ⟨fun m ↦ sub_ne_zero.mpr (hz m).2.2.1.symm,
   fun m h ↦ (hz m).2.2.2 (eq_neg_of_add_eq_zero_right h),
   fun n ↦ sub_ne_zero.mpr (hz n).1.symm, fun n h ↦ (hz n).2.1 (eq_neg_of_add_eq_zero_right h)⟩

private lemma hz_neg {k l : Fin N → ℂ} {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    ∀ m, -z ≠ k m ∧ -z ≠ -k m ∧ -z ≠ l m ∧ -z ≠ -l m := fun m ↦
  ⟨fun h ↦ (hz m).2.1 (neg_eq_iff_eq_neg.mp h), fun h ↦ (hz m).1 (neg_inj.mp h),
   fun h ↦ (hz m).2.2.2 (neg_eq_iff_eq_neg.mp h), fun h ↦ (hz m).2.2.1 (neg_inj.mp h)⟩

private lemma tendsto_div_lin_cobounded (c a s : ℂ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun z : ℂ ↦ c / (a + s * z)) (cobounded ℂ) (𝓝 0) := by
  have hns : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  refine Tendsto.congr' ?_ (by
    convert ((tendsto_const_nhds (x := c)).mul tendsto_inv₀_cobounded).div (((tendsto_const_nhds
      (x := a)).mul tendsto_inv₀_cobounded).add (tendsto_const_nhds (x := s)))
      (by simpa using fun h ↦ by simp [h] at hns); simp)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max ‖a‖ 1)] with z hz
  have hz0 : z ≠ 0 := fun h0 ↦ by simp only [h0, norm_zero] at hz; linarith [le_max_right ‖a‖ 1]
  have hden : a + s * z ≠ 0 := fun h0 ↦ by
    have : ‖a‖ = ‖z‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_mul, hns, one_mul]
    linarith [le_max_left ‖a‖ (1 : ℝ)]
  simp only [Pi.div_apply]; field_simp
private lemma tendsto_solitonPsi_cobounded (k l g h : Fin N → ℂ) :
    Tendsto (fun z ↦ solitonPsi k l g h z) (cobounded ℂ) (𝓝 1) := by
  refine ((continuous_matrix fun i j ↦ (continuous_apply j).comp
    (continuous_apply i)).tendsto _).comp
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_)
  have hs (w a : Fin N → ℂ) : Tendsto (fun z ↦ ∑ m, w m / (a m - z)) (cobounded ℂ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, sub_eq_add_neg, neg_one_mul] using tendsto_finsetSum
      Finset.univ fun m _ ↦ tendsto_div_lin_cobounded (w m) (a m) (-1) (.inr rfl)
  have ha (w a : Fin N → ℂ) : Tendsto (fun z ↦ ∑ m, w m / (a m + z)) (cobounded ℂ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, one_mul] using tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_div_lin_cobounded (w m) (a m) 1 (.inl rfl)
  have h0 {c : ℂ} (hc : c = 0) {f : ℂ → ℂ} (hf : Tendsto f (cobounded ℂ) (𝓝 c)) {g₀ : ℂ → ℂ}
      (hg : ∀ z, g₀ z = f z) : Tendsto g₀ (cobounded ℂ) (𝓝 0) := (hc ▸ hf).congr fun z ↦ (hg z).symm
  have h1 {c : ℂ} (hc : c = 0) {f : ℂ → ℂ} (hf : Tendsto f (cobounded ℂ) (𝓝 c)) {g₀ : ℂ → ℂ}
      (hg : ∀ z, g₀ z = 1 - f z) : Tendsto g₀ (cobounded ℂ) (𝓝 1) := by
    have hsub : Tendsto (fun z ↦ 1 - f z) (cobounded ℂ) (𝓝 ((1 : ℂ) - 0)) :=
      tendsto_const_nhds.sub (hc ▸ hf)
    rw [sub_zero] at hsub; exact hsub.congr fun z ↦ (hg z).symm
  have hE z := solitonPsi_entries k l g h z
  have m1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl; have m2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, m1, m2, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  exacts [h1 rfl (hs _ l) fun z ↦ (hE z).1,
    h0 (by simp) ((hs _ k).add (ha _ k)).neg fun z ↦ (hE z).2.1,
    h0 neg_zero (ha _ l).neg fun z ↦ (hE z).2.2.1,
    h0 neg_zero (hs _ l).neg fun z ↦ (hE z).2.2.2.1,
    h1 (add_zero 0) ((hs _ k).add (ha _ k)) fun z ↦ (hE z).2.2.2.2.1,
    h0 neg_zero (ha _ l).neg fun z ↦ (hE z).2.2.2.2.2.1,
    h0 neg_zero (hs _ l).neg fun z ↦ (hE z).2.2.2.2.2.2.1,
    h0 (by simp) ((ha _ k).add (hs _ k)).neg fun z ↦ (hE z).2.2.2.2.2.2.2.1,
    h1 rfl (ha _ l) fun z ↦ (hE z).2.2.2.2.2.2.2.2]
/-- For fixed `(x, t)`, `solitonWave k l ξ η x t z → 1` along `cobounded ℂ`. -/
theorem tendsto_solitonWave_cobounded (k l ξ η : Fin N → ℂ) (x t : ℝ) :
    Tendsto (fun z ↦ solitonWave k l ξ η x t z) (cobounded ℂ) (𝓝 1) := by
  simpa only [solitonWave_def] using
    tendsto_solitonPsi_cobounded k l (solitonPhaseG k ξ x t) (solitonPhaseH l η x t)
/-- At every `(x, t)`, there exists `z : ℂ` avoiding `{±k_j, ±l_j}` such that
`solitonWave k l ξ η x t z` is a unit matrix. -/
theorem exists_spectral_param_isUnit_solitonWave (k l ξ η : Fin N → ℂ) (x t : ℝ) :
    ∃ z : ℂ, (∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) ∧
      IsUnit (solitonWave k l ξ η x t z) := by
  have hdet : Tendsto (fun z ↦ (solitonWave k l ξ η x t z).det) (cobounded ℂ) (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using ((continuous_id (X := Matrix
      (Fin 3) (Fin 3) ℂ)).matrix_det.tendsto 1).comp (tendsto_solitonWave_cobounded k l ξ η x t)
  obtain ⟨z, hz_det, hz_norm⟩ := ((hdet.eventually_ne one_ne_zero).and
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop (∑ j : Fin N, (‖k j‖ + ‖l j‖)))).exists
  refine ⟨z, fun j ↦ ?_, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz_det)⟩
  have hle := Finset.single_le_sum (fun m _ ↦ add_nonneg (norm_nonneg (k m)) (norm_nonneg (l m)))
    (Finset.mem_univ j)
  have hk : ‖k j‖ < ‖z‖ := by linarith [norm_nonneg (l j)]
  have hl : ‖l j‖ < ‖z‖ := by linarith [norm_nonneg (k j)]
  exact ⟨by rintro rfl; exact hk.false, fun h ↦ hk.ne (by rw [h, norm_neg]),
    by rintro rfl; exact hl.false, fun h ↦ hl.ne (by rw [h, norm_neg])⟩
private lemma slice_congr_open {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f₁ f₂ : ℝ → ℝ → α}
    (hf : ∀ x t, (x, t) ∈ Ω → f₁ x t = f₂ x t) {x t : ℝ} (hxt : (x, t) ∈ Ω) :
    (fun t' ↦ f₁ x t') =ᶠ[𝓝 t] (fun t' ↦ f₂ x t') ∧
      (fun x' ↦ f₁ x' t) =ᶠ[𝓝 x] (fun x' ↦ f₂ x' t) ∧
      (fun x' ↦ deriv (fun x'' ↦ f₁ x'' t) x') =ᶠ[𝓝 x]
        (fun x' ↦ deriv (fun x'' ↦ f₂ x'' t) x') := by
  have hevT : ∀ᶠ t' in 𝓝 t, (x, t') ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hxt)
  have hUx : IsOpen {x' : ℝ | (x', t) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hevX : ∀ᶠ x' in 𝓝 x, (x', t) ∈ Ω := hUx.mem_nhds hxt
  refine ⟨hevT.mono fun _ h ↦ hf _ _ h, hevX.mono fun _ h ↦ hf _ _ h, hevX.mono fun _ hx' ↦
    Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (hUx.mem_nhds hx') fun _ h ↦ hf _ _ h)⟩
private lemma isCoupledLSWSolutionOn_congr {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ → ℝ → ℂ} (hu : ∀ x t, (x, t) ∈ Ω → u₁ x t = u₂ x t)
    (hv : ∀ x t, (x, t) ∈ Ω → v₁ x t = v₂ x t) (hw : ∀ x t, (x, t) ∈ Ω → w₁ x t = w₂ x t)
    (hsol : IsCoupledLSWSolutionOn Ω u₁ v₁ w₁) : IsCoupledLSWSolutionOn Ω u₂ v₂ w₂ := by
  rw [isCoupledLSWSolutionOn_def] at hsol ⊢; intro x t hp
  obtain ⟨hut1, hux1, huxx1, hwt1, hwx1, hwxx1, hvt1, hvx1, heqU, heqW, heqV⟩ := hsol x t hp
  obtain ⟨hut, hux, huxx⟩ := slice_congr_open hΩ hu hp
  obtain ⟨hvt, hvx, _⟩ := slice_congr_open hΩ hv hp
  obtain ⟨hwt, hwx, hwxx⟩ := slice_congr_open hΩ hw hp
  have huw : (fun x' ↦ u₁ x' t * w₁ x' t) =ᶠ[𝓝 x] (fun x' ↦ u₂ x' t * w₂ x' t) := hux.mul hwx
  refine ⟨hut.differentiableAt_iff.mp hut1, hux.differentiableAt_iff.mp hux1,
    huxx.differentiableAt_iff.mp huxx1, hwt.differentiableAt_iff.mp hwt1,
    hwx.differentiableAt_iff.mp hwx1, hwxx.differentiableAt_iff.mp hwxx1,
    hvt.differentiableAt_iff.mp hvt1, hvx.differentiableAt_iff.mp hvx1, ?_, ?_, ?_⟩
  · rwa [← hut.deriv_eq, ← huxx.deriv_eq, ← hvx.deriv_eq, ← hu x t hp, ← hv x t hp, ← hw x t hp]
  · rwa [← hwt.deriv_eq, ← hwxx.deriv_eq, ← hvx.deriv_eq, ← hu x t hp, ← hv x t hp, ← hw x t hp]
  · rwa [← hvt.deriv_eq, ← huw.deriv_eq]
private lemma isLongShortWaveSolutionOn_congr {σ : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u₁ u₂ : ℝ → ℝ → ℂ} {v₁ v₂ : ℝ → ℝ → ℝ} (hu : ∀ x t, (x, t) ∈ Ω → u₁ x t = u₂ x t)
    (hv : ∀ x t, (x, t) ∈ Ω → v₁ x t = v₂ x t) (hsol : IsLongShortWaveSolutionOn σ Ω u₁ v₁) :
    IsLongShortWaveSolutionOn σ Ω u₂ v₂ := by
  rw [isLongShortWaveSolutionOn_def] at hsol ⊢; intro x t hp
  obtain ⟨hut1, hux1, huxx1, hvt1, hvx1, heqU, heqV⟩ := hsol x t hp
  obtain ⟨hut, hux, huxx⟩ := slice_congr_open hΩ hu hp
  obtain ⟨hvt, hvx, _⟩ := slice_congr_open hΩ hv hp
  have hvc : (fun x' ↦ (v₁ x' t : ℂ)) =ᶠ[𝓝 x] (fun x' ↦ (v₂ x' t : ℂ)) :=
    hvx.mono fun _ h ↦ congrArg Complex.ofReal h
  have hns : (fun x' ↦ ‖u₁ x' t‖ ^ 2) =ᶠ[𝓝 x] (fun x' ↦ ‖u₂ x' t‖ ^ 2) :=
    hux.mono fun _ h ↦ by simp only [h]
  refine ⟨hut.differentiableAt_iff.mp hut1, hux.differentiableAt_iff.mp hux1,
    huxx.differentiableAt_iff.mp huxx1, hvt.differentiableAt_iff.mp hvt1,
    hvx.differentiableAt_iff.mp hvx1, ?_, ?_⟩
  · rwa [← hut.deriv_eq, ← huxx.deriv_eq, ← hvc.deriv_eq, ← hu x t hp, ← hv x t hp]
  · rwa [← hvt.deriv_eq, ← hns.deriv_eq]
/-- The `N`-soliton fields `(solitonFieldU, solitonFieldV, solitonFieldW)` solve the coupled
LSW PDE system on `solitonRegularLocus`. -/
theorem isCoupledLSWSolutionOn_solitonField {k l : Fin N → ℂ} (ξ η : Fin N → ℂ)
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0) :
    IsCoupledLSWSolutionOn (solitonRegularLocus k l ξ η)
      (solitonFieldU k l ξ η) (solitonFieldV k l ξ η) (solitonFieldW k l ξ η) := by
  rw [isCoupledLSWSolutionOn_def]; intro x t hxt
  obtain ⟨z, hz, hz_unit⟩ := exists_spectral_param_isUnit_solitonWave k l ξ η x t
  let Ω := solitonRegularLocus k l ξ η
  let U := Ω ∩ (fun p : ℝ × ℝ ↦ (solitonWave k l ξ η p.1 p.2 z).det) ⁻¹' {0}ᶜ
  have hdet_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (solitonWave k l ξ η p.1 p.2 z).det) Ω :=
    continuousOn_iff_continuous_domRestrict.mpr <| Continuous.matrix_det <|
      continuous_matrix fun i j ↦
        continuousOn_iff_continuous_domRestrict.mp
          (contDiffOn_solitonWave k l ξ η z i j).continuousOn
  have hU : IsOpen U := hdet_cont.isOpen_inter_preimage (isOpen_solitonRegularLocus k l ξ η)
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl
  have hm {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ⊤ f Ω) : ContDiffOn ℝ 2 f U :=
    (hf.mono Set.inter_subset_left).of_le le_top
  have hsolU := laxPair_xt_eq_tx_implies_zeroCurvature hU (hm (contDiffOn_solitonFieldU k l ξ η))
    (hm (contDiffOn_solitonFieldV k l ξ η)) (hm (contDiffOn_solitonFieldW k l ξ η))
    (fun i j ↦ hm (contDiffOn_solitonWave k l ξ η z i j))
    (fun _ _ hp ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.2))
    (fun _ _ hp ↦ solitonWave_derivX ξ η hsub hadd hp.1 hz)
    (fun _ _ hp ↦ solitonWave_derivT ξ η hsub hadd hp.1 hz)
  rw [isCoupledLSWSolutionOn_def] at hsolU
  exact hsolU x t ⟨hxt, ((Matrix.isUnit_iff_isUnit_det _).mp hz_unit).ne_zero⟩
/-- Under the Hermitian reduction `l_j = conj k_j` and `h_j = σ * conj g_j` (`σ = ±1`),
the explicit `N`-soliton fields `(solitonU, (solitonV).re)` solve the long-short waves equation
on `lswSolitonRegularLocus`. -/
theorem isLongShortWaveSolutionOn_soliton {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k ξ : Fin N → ℂ)
    (hsub : ∀ n m, k n - starRingEnd ℂ (k m) ≠ 0)
    (hadd : ∀ n m, k n + starRingEnd ℂ (k m) ≠ 0) :
    IsLongShortWaveSolutionOn σ (lswSolitonRegularLocus σ k ξ)
      (fun x t ↦ solitonU k (star ∘ k) (solitonPhaseG k ξ x t)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ x t j)))
      (fun x t ↦ (solitonV k (star ∘ k) (solitonPhaseG k ξ x t)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ x t j))).re) := by
  let l : Fin N → ℂ := star ∘ k; have hl j : l j = cj (k j) := rfl
  let η : Fin N → ℂ := fun j ↦ cj (ξ j) + if σ = 1 then 0 else (Real.pi : ℂ)
  have hh_phase x t : solitonPhaseH l η x t = fun j ↦ (σ : ℂ) * cj (solitonPhaseG k ξ x t j) := by
    ext j; have hb := solitonPhaseH_eq_star_solitonPhaseG
      (k := k) (ξ := ξ) (l := l) (η := fun m ↦ cj (ξ m)) (j := j) rfl rfl x t
    rcases hσ with rfl | rfl
    · simpa [η] using hb
    · have harg : -Complex.I * (l j * x - l j ^ 2 * t + η j) =
          -Complex.I * (l j * x - l j ^ 2 * t + cj (ξ j)) + -((Real.pi : ℂ) * Complex.I) := by
        simp only [η]; split_ifs with h1 <;> [norm_num at h1; ring]
      rw [solitonPhaseH_apply, harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      simpa [solitonPhaseH_apply] using congrArg (· * (-1 : ℂ)) hb
  have hh x t j := congrFun (hh_phase x t) j
  have hMt' (p : ℝ × ℝ) (hp : p ∈ lswSolitonRegularLocus σ k ξ) : (1 + solitonMtilde k l
      (solitonPhaseG k ξ p.1 p.2) (solitonPhaseH l η p.1 p.2)).det ≠ 0 := by
    simpa only [hh_phase, mem_lswSolitonRegularLocus_iff] using hp
  have hcongr : IsCoupledLSWSolutionOn (lswSolitonRegularLocus σ k ξ) (solitonFieldU k l ξ η)
      (fun x t ↦ ((solitonFieldV k l ξ η x t).re : ℂ))
      (fun x t ↦ (σ : ℂ) * cj (solitonFieldU k l ξ η x t)) := by
    refine isCoupledLSWSolutionOn_congr (isOpen_lswSolitonRegularLocus σ k ξ) (fun _ _ _ ↦ rfl)
      (fun x t hxt ↦ ?_) (fun x t hxt ↦ by
        simp only [solitonFieldW_apply, solitonFieldU_apply]
        exact (solitonW_eq_sigma_star_solitonU hl (hh x t) hsub hadd (hMt' (x, t) hxt)).2)
      ((isCoupledLSWSolutionOn_solitonField (l := l) ξ η hsub hadd).mono
        fun p hp ↦ (mem_solitonRegularLocus_iff k l ξ η p).2 ⟨hMt' p hp,
          (solitonW_eq_sigma_star_solitonU hl (hh p.1 p.2) hsub hadd (hMt' p hp)).1⟩)
    apply Complex.ext <;> simp [solitonFieldV_apply, (solitonV_eq_two_re hl (hh x t) hsub hadd (by
      rw [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]; exact hMt' (x, t) hxt)).2]
  simpa only [solitonFieldU_def, solitonFieldV_def, hh_phase] using
    (isCoupledLSWSolutionOn_iff_isLongShortWaveSolutionOn hσ (lswSolitonRegularLocus σ k ξ)
      (solitonFieldU k l ξ η) (fun x t ↦ (solitonFieldV k l ξ η x t).re)).mp hcongr
/-- Global one-soliton solution (`N = 1`, `\label{d13}`–`\label{d14}`) for `k₁.re ≠ 0`,
`k₁.im ≠ 0`, and `σ = ±1`, stated for both `(solitonU, (solitonV).re)` and the closed-form
rational formulas. -/
theorem oneSoliton_isLongShortWaveSolution {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ξ₁ : ℂ) :
    let g₁ (x t : ℝ) := solitonPhaseG ![k₁] ![ξ₁] x t 0
    let Δ (x t : ℝ) := 1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁ x t‖ : ℂ) ^ 2 /
      ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
    IsLongShortWaveSolution σ
      (fun x t ↦ solitonU ![k₁] ![starRingEnd ℂ k₁] (solitonPhaseG ![k₁] ![ξ₁] x t)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![ξ₁] x t j)))
      (fun x t ↦ (solitonV ![k₁] ![starRingEnd ℂ k₁] (solitonPhaseG ![k₁] ![ξ₁] x t)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![ξ₁] x t j))).re) ∧
    IsLongShortWaveSolution σ
      (fun x t ↦ -Complex.I * g₁ x t * (Δ x t)⁻¹)
      (fun x t ↦ -(2 * σ * ‖g₁ x t‖ ^ 2 / (2 * k₁.re)) * (‖Δ x t‖ ^ 2)⁻¹) := by
  dsimp only; have h1_eq (f : Fin 1 → ℂ) : f = ![f 0] := by ext j; fin_cases j; rfl
  have hl_eq : (star ∘ (![k₁] : Fin 1 → ℂ)) = ![cj k₁] := h1_eq _
  have hg_eq x t := h1_eq (solitonPhaseG ![k₁] ![ξ₁] x t)
  have hh_eq x t := h1_eq (fun j ↦ (σ : ℂ) * cj (solitonPhaseG ![k₁] ![ξ₁] x t j))
  have hsub (n m : Fin 1) : (![k₁] : Fin 1 → ℂ) n - cj (![k₁] m) ≠ 0 := fun h ↦ him <| by
    fin_cases n; fin_cases m; have := congrArg Complex.im h; simp at this; linarith
  have hadd (n m : Fin 1) : (![k₁] : Fin 1 → ℂ) n + cj (![k₁] m) ≠ 0 := fun h ↦ hre <| by
    fin_cases n; fin_cases m; have := congrArg Complex.re h; simp at this; linarith
  have hlocus : lswSolitonRegularLocus σ ![k₁] ![ξ₁] = Set.univ := by
    ext ⟨x, t⟩; simp only [mem_lswSolitonRegularLocus_iff, Set.mem_univ, iff_true]
    rw [hl_eq, hh_eq, hg_eq]; exact (oneSoliton_det_ne_zero hre him hσ _).1
  have hsol_on : IsLongShortWaveSolutionOn σ Set.univ
      (fun x t ↦ solitonU ![k₁] ![cj k₁] (solitonPhaseG ![k₁] ![ξ₁] x t)
        (fun j ↦ (σ : ℂ) * cj (solitonPhaseG ![k₁] ![ξ₁] x t j)))
      (fun x t ↦ (solitonV ![k₁] ![cj k₁] (solitonPhaseG ![k₁] ![ξ₁] x t)
        (fun j ↦ (σ : ℂ) * cj (solitonPhaseG ![k₁] ![ξ₁] x t j))).re) := by
    simpa only [← hlocus, hl_eq] using isLongShortWaveSolutionOn_soliton hσ ![k₁] ![ξ₁] hsub hadd
  refine ⟨(isLongShortWaveSolution_iff _ _ _).mpr hsol_on,
    (isLongShortWaveSolution_iff _ _ _).mpr (isLongShortWaveSolutionOn_congr isOpen_univ
      (fun x t _ ↦ by rw [hh_eq, hg_eq]; exact oneSoliton_u_eq hre him hσ _)
      (fun x t _ ↦ by rw [hh_eq, hg_eq]; exact (oneSoliton_v_eq hre him hσ _).2) hsol_on)⟩
/-- Explicit two-soliton solution (`N = 2`, `\label{d15}`–`\label{d17}`) on `{p | twoSolitonD
p ≠ 0}`, stated for both `(solitonU, (solitonV).re)` and the closed-form rational formulas. -/
theorem twoSoliton_isLongShortWaveSolutionOn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k₁ k₂ : ℂ} (ξ₁ ξ₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0) :
    let k : Fin 2 → ℂ := ![k₁, k₂]; let ξ : Fin 2 → ℂ := ![ξ₁, ξ₂]
    let g₁ (x t : ℝ) := solitonPhaseG k ξ x t 0; let g₂ (x t : ℝ) := solitonPhaseG k ξ x t 1
    let Ω : Set (ℝ × ℝ) := {p | twoSolitonD σ k₁ k₂ (g₁ p.1 p.2) (g₂ p.1 p.2) ≠ 0}
    IsOpen Ω ∧
    IsLongShortWaveSolutionOn σ Ω
      (fun x t ↦ solitonU k (star ∘ k) (solitonPhaseG k ξ x t)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ x t j)))
      (fun x t ↦ (solitonV k (star ∘ k) (solitonPhaseG k ξ x t)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG k ξ x t j))).re) ∧
    IsLongShortWaveSolutionOn σ Ω
      (fun x t ↦ -Complex.I *
        (twoSolitonOmega σ k₁ k₂ (g₁ x t) (g₂ x t) / twoSolitonD σ k₁ k₂ (g₁ x t) (g₂ x t)))
      (fun x t ↦ 2 *
        (twoSolitonOmega1 σ k₁ k₂ (g₁ x t) (g₂ x t) /
          twoSolitonD σ k₁ k₂ (g₁ x t) (g₂ x t)).re) := by
  dsimp only; let k : Fin 2 → ℂ := ![k₁, k₂]; let ξ : Fin 2 → ℂ := ![ξ₁, ξ₂]
  let g₁ (x t : ℝ) := solitonPhaseG k ξ x t 0; let g₂ (x t : ℝ) := solitonPhaseG k ξ x t 1
  let Ω : Set (ℝ × ℝ) := {p | twoSolitonD σ k₁ k₂ (g₁ p.1 p.2) (g₂ p.1 p.2) ≠ 0}
  have h2_eq (f : Fin 2 → ℂ) : f = ![f 0, f 1] := by ext j; fin_cases j <;> rfl
  have hl_eq : star ∘ k = ![cj k₁, cj k₂] := h2_eq _
  have hg_eq x t : solitonPhaseG k ξ x t = ![g₁ x t, g₂ x t] := h2_eq _
  have hh_eq x t : (fun j ↦ (σ : ℂ) * cj (solitonPhaseG k ξ x t j)) =
      ![(σ : ℂ) * cj (g₁ x t), (σ : ℂ) * cj (g₂ x t)] := h2_eq _
  have hΩ_eq : Ω = lswSolitonRegularLocus σ k ξ := by
    ext ⟨x, t⟩; simp only [Ω, Set.mem_ofPred_eq, mem_lswSolitonRegularLocus_iff]
    rw [hl_eq, hh_eq, hg_eq, twoSoliton_det_one_add_Mtilde_eq hσ (g₁ x t) (g₂ x t) hsub hadd]
  have hΩ_open : IsOpen Ω := hΩ_eq ▸ isOpen_lswSolitonRegularLocus σ k ξ
  have hsub' (n m : Fin 2) : k n - cj (k m) ≠ 0 := by have := hsub n m; fin_cases m <;> exact this
  have hadd' (n m : Fin 2) : k n + cj (k m) ≠ 0 := by have := hadd n m; fin_cases m <;> exact this
  have hsol : IsLongShortWaveSolutionOn σ Ω
      (fun x t ↦ solitonU k (star ∘ k) (solitonPhaseG k ξ x t)
        (fun j ↦ (σ : ℂ) * cj (solitonPhaseG k ξ x t j)))
      (fun x t ↦ (solitonV k (star ∘ k) (solitonPhaseG k ξ x t)
        (fun j ↦ (σ : ℂ) * cj (solitonPhaseG k ξ x t j))).re) :=
    hΩ_eq ▸ isLongShortWaveSolutionOn_soliton hσ k ξ hsub' hadd'
  refine ⟨hΩ_open, hsol, isLongShortWaveSolutionOn_congr hΩ_open
    (fun x t hxt ↦ by rw [hl_eq, hh_eq, hg_eq]; exact twoSoliton_u_eq hσ _ _ hsub hadd hxt)
    (fun x t hxt ↦ by
      rw [hl_eq, hh_eq, hg_eq]; exact (twoSoliton_v_eq hσ _ _ hsub hadd hxt).2.1) hsol⟩
private lemma sum_div_mul_sum_div (u v a b : Fin N → ℂ) {s z₁ z₂ : ℂ}
    (hs : (s = 1 ∧ z₂ = z₁) ∨ (s = -1 ∧ z₂ = -z₁))
    (h1 : ∀ m, a m - z₁ ≠ 0) (h2 : ∀ n, b n - z₂ ≠ 0)
    (h3 : ∀ m n, b n - s * a m ≠ 0) (h4 : ∀ m n, a m - s * b n ≠ 0) :
    (∑ m : Fin N, u m / (a m - z₁)) * (∑ n : Fin N, v n / (b n - z₂)) =
      ∑ m : Fin N, u m * (∑ n : Fin N, v n / (b n - s * a m)) / (a m - z₁) +
        ∑ n : Fin N, (∑ m : Fin N, u m / (a m - s * b n)) * v n / (b n - z₂) := by
  rw [Finset.sum_mul_sum]
  have hterm (m n : Fin N) : u m / (a m - z₁) * (v n / (b n - z₂)) =
      u m * (v n / (b n - s * a m)) / (a m - z₁) +
        (u m / (a m - s * b n)) * v n / (b n - z₂) := by
    have h1m := h1 m; have h2n := h2 n; have h3mn := h3 m n; have h4mn := h4 m n
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [one_mul, neg_one_mul, sub_neg_eq_add] at h1m h2n h3mn h4mn ⊢ <;>
        field_simp <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_div, ← Finset.mul_sum]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_div, ← Finset.sum_mul]
private lemma sum_mul_const_sub_div (c : ℂ) (u f d : Fin N → ℂ) :
    ∑ i, u i * (c - f i) / d i = c * ∑ i, u i / d i - ∑ i, u i * f i / d i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_const_sub_mul_div (c : ℂ) (f w d : Fin N → ℂ) :
    ∑ i, (c - f i) * w i / d i = c * ∑ i, w i / d i - ∑ i, f i * w i / d i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_one_frac_mul (cA cB : ℂ) (u a v b : Fin N → ℂ) (w : ℂ)
    (h1 : ∀ m, a m - w ≠ 0) (h2 : ∀ n, b n - w ≠ 0) (hsub : ∀ m n, a m - b n ≠ 0) :
    (cA - ∑ m, u m / (a m - w)) * (cB - ∑ n, v n / (b n - w)) = cA * cB -
      ∑ m, u m * (cB - ∑ n, v n / (b n - a m)) / (a m - w) -
      ∑ n, (cA - ∑ m, u m / (a m - b n)) * v n / (b n - w) := by
  have hsub' m n : b n - a m ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub m n)).symm
  have h := sum_div_mul_sum_div u v a b (.inl ⟨rfl, rfl⟩) h1 h2
    (by simpa using hsub') (by simpa using hsub)
  simp only [one_mul] at h
  rw [sum_mul_const_sub_div, sum_const_sub_mul_div]; linear_combination h
private lemma sum_lin_frac_mul (cA cB : ℂ) (a₁ a₂ a b₁ b₂ b : Fin N → ℂ) (z : ℂ)
    (h1 : ∀ m, a m - z ≠ 0) (h2 : ∀ m, a m + z ≠ 0) (h3 : ∀ n, b n - z ≠ 0)
    (h4 : ∀ n, b n + z ≠ 0) (hsub : ∀ m n, a m - b n ≠ 0) (hadd : ∀ m n, a m + b n ≠ 0) :
    (cA - (∑ m, a₁ m / (a m - z) + ∑ m, a₂ m / (a m + z))) *
      (cB - (∑ n, b₁ n / (b n - z) + ∑ n, b₂ n / (b n + z))) = cA * cB -
      ∑ m, a₁ m * (cB - (∑ n, b₁ n / (b n - a m) + ∑ n, b₂ n / (b n + a m))) / (a m - z) -
      ∑ m, a₂ m * (cB - (∑ n, b₁ n / (b n - -a m) + ∑ n, b₂ n / (b n + -a m))) / (a m + z) -
      ∑ n, (cA - (∑ m, a₁ m / (a m - b n) + ∑ m, a₂ m / (a m + b n))) * b₁ n / (b n - z) -
      ∑ n, (cA - (∑ m, a₁ m / (a m - -b n) + ∑ m, a₂ m / (a m + -b n))) * b₂ n / (b n + z) := by
  have hsub' m n : b n - a m ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub m n)).symm
  have hadd' m n : b n + a m ≠ 0 := add_comm (b n) (a m) ▸ hadd m n
  have h2' m : a m - (-z) ≠ 0 := by simpa [sub_neg_eq_add] using h2 m
  have h4' n : b n - (-z) ≠ 0 := by simpa [sub_neg_eq_add] using h4 n
  have hmm := sum_div_mul_sum_div a₁ b₁ a b (.inl ⟨rfl, rfl⟩) h1 h3 (by simpa using hsub')
    (by simpa using hsub)
  have hmp := sum_div_mul_sum_div a₁ b₂ a b (.inr ⟨rfl, rfl⟩) h1 h4'
    (by simpa [sub_neg_eq_add] using hadd') (by simpa [sub_neg_eq_add] using hadd)
  have hpm := sum_div_mul_sum_div a₂ b₁ a b (.inr ⟨rfl, (neg_neg z).symm⟩) h2' h3
    (by simpa [sub_neg_eq_add] using hadd') (by simpa [sub_neg_eq_add] using hadd)
  have hpp := sum_div_mul_sum_div a₂ b₂ a b (.inl ⟨rfl, rfl⟩) h2' h4' (by simpa using hsub')
    (by simpa using hsub)
  simp only [neg_one_mul, one_mul, sub_neg_eq_add] at hmm hmp hpm hpp ⊢
  simp only [sum_mul_const_sub_div, sum_const_sub_mul_div, mul_add, add_mul, add_div,
    Finset.sum_add_distrib]
  linear_combination hmm + hmp + hpm + hpp
private lemma mat_mul_metric_mul_entry (A B : Matrix (Fin 3) (Fin 3) ℂ) (σ : ℝ) (i j : Fin 3) :
    (A * metricMatrix σ * B) i j = A i 0 * B 0 j - (σ : ℂ) * (A i 1 * B 1 j) + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, metricMatrix_apply]; ring
private lemma solitonPsi_mul_metric_entry {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    (solitonPsi k l g h z * metricMatrix σ * (solitonPsi k l g h (star z))ᴴ) 0 0 = 1 ∧
    (solitonPsi k l g h z * metricMatrix σ * (solitonPsi k l g h (star z))ᴴ) 0 1 = 0 ∧
    (solitonPsi k l g h z * metricMatrix σ * (solitonPsi k l g h (star z))ᴴ) 0 2 = 0 ∧
    (solitonPsi k l g h z * metricMatrix σ * (solitonPsi k l g h (star z))ᴴ) 1 1 = -(σ : ℂ) := by
  have hN := (solitonW_eq_sigma_star_solitonU hl hh (fun n j ↦ by simpa [hl j] using hsub n j)
    (fun n j ↦ by simpa [hl j] using hadd n j) hMt).1
  have hsub' m n : l m - k n ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hsub n m)).symm
  have hadd' m n : l m + k n ≠ 0 := add_comm (l m) (k n) ▸ hadd n m
  obtain ⟨hlm_s, hlm_a, hkn_s, hkn_a⟩ := pole_ne_zero hz
  have hh_star n : cj (h n) = (σ : ℂ) * g n := by simp [hh n]
  let ψ (w : ℂ) (i j : Fin 3) : ℂ := solitonPsi k l g h w i j
  let φ (w : ℂ) (r s : Fin 3) : ℂ := cj (solitonPsi k l g h (star w) s r)
  have hE (w : ℂ) :
      ψ w 0 0 = 1 - ∑ m, h m * ψ (l m) 0 1 / (l m - w) ∧
      ψ w 0 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n - w) + ∑ n, g n * ψ (-k n) 0 2 / (k n + w)) ∧
      ψ w 0 2 = -∑ m, h m * ψ (-l m) 0 1 / (l m + w) ∧
      ψ w 1 0 = -∑ m, h m * ψ (l m) 1 1 / (l m - w) ∧
      ψ w 1 1 = 1 - (∑ n, g n * ψ (k n) 1 0 / (k n - w) + ∑ n, g n * ψ (k n) 1 0 / (k n + w)) ∧
      ψ w 1 2 = -∑ m, h m * ψ (l m) 1 1 / (l m + w) ∧
      ψ w 2 0 = -∑ m, h m * ψ (-l m) 0 1 / (l m - w) ∧
      ψ w 2 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n + w) + ∑ n, g n * ψ (-k n) 0 2 / (k n - w)) ∧
      ψ w 2 2 = 1 - ∑ m, h m * ψ (l m) 0 1 / (l m + w) := solitonPsi_at_eval hMt hN w
  have e00 w := (hE w).1; have e01 w := (hE w).2.1; have e02 w := (hE w).2.2.1
  have e10 w := (hE w).2.2.2.1; have e11 w := (hE w).2.2.2.2.1
  have e12 w := (hE w).2.2.2.2.2.1; have e20 w := (hE w).2.2.2.2.2.2.1
  have e01_neg m : ψ (-l m) 0 1 = -(∑ n, g n * ψ (k n) 0 0 / (k n + l m) +
      ∑ n, g n * ψ (-k n) 0 2 / (k n - l m)) := by
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using e01 (-l m)
  have e11_neg m : ψ (-l m) 1 1 = 1 - (∑ n, g n * ψ (k n) 1 0 / (k n + l m) +
      ∑ n, g n * ψ (k n) 1 0 / (k n - l m)) := by
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using e11 (-l m)
  have hflip w (i j : Fin 3) : ψ (-w) i j = ψ w i.rev j.rev := by
    have h0 := congrArg (· i j) (flipMatrix_mul_solitonPsi_mul_flipMatrix k l g h w)
    rw [flipMatrix_conj_entry] at h0; exact h0.symm
  have hM_entry (i j : Fin 3) :
      (solitonPsi k l g h z * metricMatrix σ * (solitonPsi k l g h (star z))ᴴ) i j =
        ψ z i 0 * φ z 0 j - (σ : ℂ) * (ψ z i 1 * φ z 1 j) + ψ z i 2 * φ z 2 j :=
    mat_mul_metric_mul_entry (solitonPsi k l g h z) (solitonPsi k l g h (star z))ᴴ σ i j
  have hφ_def w (r s : Fin 3) : φ w r s = cj (ψ (star w) s r) := rfl
  have hsl m : cj (l m) = k m := by rw [hl m, starRingEnd_self_apply]
  have hsk n : cj (k n) = l n := (hl n).symm
  have hφ00 w : φ w 0 0 = 1 - ∑ n, cj (h n * ψ (l n) 0 1) / (k n - w) := by simp [hφ_def, e00, hsl]
  have hφ01 w : φ w 0 1 = -∑ n, cj (h n * ψ (l n) 1 1) / (k n - w) := by simp [hφ_def, e10, hsl]
  have hφ02 w : φ w 0 2 = -∑ n, cj (h n * ψ (-l n) 0 1) / (k n - w) := by simp [hφ_def, e20, hsl]
  have hφ10 w : φ w 1 0 = -(∑ m, cj (g m * ψ (k m) 0 0) / (l m - w) +
      ∑ m, cj (g m * ψ (-k m) 0 2) / (l m + w)) := by simp [hφ_def, e01, hsk]
  have hφ10_neg n : φ (-k n) 1 0 = -(∑ m, cj (g m * ψ (k m) 0 0) / (l m + k n) +
      ∑ m, cj (g m * ψ (-k m) 0 2) / (l m - k n)) := by
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hφ10 (-k n)
  have hφ11 w : φ w 1 1 = 1 - (∑ m, cj (g m * ψ (k m) 1 0) / (l m - w) +
      ∑ m, cj (g m * ψ (k m) 1 0) / (l m + w)) := by simp [hφ_def, e11, hsk]
  have hφ11_neg n : φ (-k n) 1 1 = 1 - (∑ m, cj (g m * ψ (k m) 1 0) / (l m + k n) +
      ∑ m, cj (g m * ψ (k m) 1 0) / (l m - k n)) := by
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hφ11 (-k n)
  have hφ12 w : φ w 1 2 = -(∑ m, cj (g m * ψ (-k m) 0 2) / (l m - w) +
      ∑ m, cj (g m * ψ (k m) 0 0) / (l m + w)) := by
    simp [hφ_def, (hE _).2.2.2.2.2.2.2.1, hsk, add_comm]
  have hφ12_neg n : φ (-k n) 1 2 = -(∑ m, cj (g m * ψ (-k m) 0 2) / (l m + k n) +
      ∑ m, cj (g m * ψ (k m) 0 0) / (l m - k n)) := by
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hφ12 (-k n)
  have hφ20 w : φ w 2 0 = -∑ n, cj (h n * ψ (-l n) 0 1) / (k n + w) := by simp [hφ_def, e02, hsl]
  have hφ21 w : φ w 2 1 = -∑ n, cj (h n * ψ (l n) 1 1) / (k n + w) := by simp [hφ_def, e12, hsl]
  have hφ22 w : φ w 2 2 = 1 - ∑ n, cj (h n * ψ (l n) 0 1) / (k n + w) := by
    simp [hφ_def, (hE _).2.2.2.2.2.2.2.2, hsl]
  have hφl m r s : φ (l m) r s = cj (ψ (k m) s r) := by simp [hφ_def, hl]
  have hφk n r s : φ (k n) r s = cj (ψ (l n) s r) := by simp [hφ_def, hl]
  have hφnk n r s : φ (-k n) r s = cj (ψ (-l n) s r) := by simp [hφ_def, hl]
  have hψ11_nl m : ψ (-l m) 1 1 = ψ (l m) 1 1 := by rw [hflip (l m) 1 1]; rfl
  have hψ20_k n : ψ (k n) 2 0 = ψ (-k n) 0 2 := by simpa using hflip (-k n) 2 0
  have hψ21_l n : ψ (l n) 2 1 = ψ (-l n) 0 1 := by simpa using hflip (-l n) 2 1
  have hψ21_nl n : ψ (-l n) 2 1 = ψ (l n) 0 1 := by rw [hflip (l n) 2 1]; rfl
  have hL {u v d : Fin N → ℂ} :
      ∑ m, h m * u m * cj (v m) / d m = (σ : ℂ) * ∑ m, u m * cj (g m * v m) / d m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hh, map_mul]; ring
  have hR {u v d : Fin N → ℂ} :
      ∑ n, u n * cj (h n * v n) / d n = (σ : ℂ) * ∑ n, g n * u n * cj (v n) / d n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, hh_star]; ring
  have hr0 (cA cB : ℂ) (u v : Fin N → ℂ) := sum_one_frac_mul cA cB u l v k z hlm_s hkn_s hsub'
  have hr2 (cA cB : ℂ) (u v : Fin N → ℂ) :
      (cA - ∑ m, u m / (l m + z)) * (cB - ∑ n, v n / (k n + z)) = cA * cB -
      ∑ m, u m * (cB - ∑ n, v n / (k n - l m)) / (l m + z) -
      ∑ n, (cA - ∑ m, u m / (l m - k n)) * v n / (k n + z) := by
    simpa only [sub_neg_eq_add] using sum_one_frac_mul cA cB u l v k (-z)
      (by simpa [sub_neg_eq_add] using hlm_a) (by simpa [sub_neg_eq_add] using hkn_a) hsub'
  have hkl (cA cB : ℂ) (a₁ a₂ b₁ b₂ : Fin N → ℂ) :=
    sum_lin_frac_mul cA cB a₁ a₂ k b₁ b₂ l z hkn_s hkn_a hlm_s hlm_a hsub hadd
  have hnn (A B : ℂ) : (-A) * (-B) = (0 - A) * (0 - B) := by simp
  have hpn (A B : ℂ) : A * (-B) = A * (0 - B) := by simp
  have hnp (A B : ℂ) : (-A) * B = (0 - A) * B := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM_entry 0 0, e00 z, hφ00 z, e01 z, hφ10 z, e02 z, hφ20 z, hr0 1 1 _ _,
      hnn, hkl 0 0 _ _ _ _, hnn, hr2 0 0 _ _]
    simp only [zero_sub, sub_neg_eq_add, ← sub_eq_add_neg]
    simp only [← e00, ← hφ00, ← e01, ← e01_neg, ← hφ10, ← hφ10_neg, ← e20, ← hφ02,
      hφl, hφk, hφnk, hψ20_k, hL, hR]; ring
  · rw [hM_entry 0 1, e00 z, hφ01 z, e01 z, hφ11 z, e02 z, hφ21 z,
      hpn, hr0 1 0 _ _, hnp, hkl 0 1 _ _ _ _, hnn, hr2 0 0 _ _]
    simp only [zero_sub, sub_neg_eq_add, ← sub_eq_add_neg]
    simp only [← e00, ← hφ01, ← e01, ← e01_neg, ← hφ11, ← hφ11_neg, ← e20,
      hφl, hφk, hφnk, hψ11_nl, hψ20_k, hL, hR]; ring
  · rw [hM_entry 0 2, e00 z, hφ02 z, e01 z, hφ12 z, e02 z, hφ22 z,
      hpn, hr0 1 0 _ _, hnn, hkl 0 0 _ _ _ _, hnp, hr2 0 1 _ _]
    simp only [zero_sub, sub_neg_eq_add, ← sub_eq_add_neg]
    simp only [← e00, ← hφ02, ← e01, ← e01_neg, ← hφ12, ← hφ12_neg, ← e20, ← hφ00,
      hφl, hφk, hφnk, hψ20_k, hψ21_l, hψ21_nl, hL, hR]; ring
  · rw [hM_entry 1 1, e10 z, hφ01 z, e11 z, hφ11 z, e12 z, hφ21 z,
      hnn, hr0 0 0 _ _, hkl 1 1 _ _ _ _, hnn, hr2 0 0 _ _]
    simp only [zero_sub, sub_neg_eq_add, ← sub_eq_add_neg]
    simp only [← e10, ← hφ01, ← e11, ← e11_neg, ← hφ11, ← hφ11_neg,
      hφl, hφk, hφnk, hψ11_nl, hL, hR]; ring
/-- Second Hermitian symmetry `\psi(z) \mathcal{B} \psi(\bar{z})^\dagger = \mathcal{B}`. -/
theorem solitonPsi_mul_metricMatrix_mul_conjTranspose {σ : ℝ} {k l g h : Fin N → ℂ}
    (hl : ∀ j, l j = starRingEnd ℂ (k j)) (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    solitonPsi k l g h z * metricMatrix σ * (solitonPsi k l g h (star z))ᴴ = metricMatrix σ := by
  let M (w : ℂ) := solitonPsi k l g h w * metricMatrix σ * (solitonPsi k l g h (star w))ᴴ
  have hz_star j : star z ≠ k j ∧ star z ≠ -k j ∧ star z ≠ l j ∧ star z ≠ -l j :=
    ⟨fun e ↦ (hz j).2.2.1 (by simpa [hl j] using congrArg star e),
     fun e ↦ (hz j).2.2.2 (by simpa [hl j] using congrArg star e),
     fun e ↦ (hz j).1 (by simpa [hl j] using congrArg star e),
     fun e ↦ (hz j).2.1 (by simpa [hl j] using congrArg star e)⟩
  have hBh : (metricMatrix σ)ᴴ = metricMatrix σ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hfH : (flipMatrix : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = flipMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.rev]
  have hBf : flipMatrix * metricMatrix σ * flipMatrix = metricMatrix σ := by
    ext i j; rw [flipMatrix_conj_entry]; fin_cases i <;> fin_cases j <;> simp [Fin.rev]
  have hMc (w : ℂ) : (M w)ᴴ = M (star w) := by simp [M, conjTranspose_mul, hBh, Matrix.mul_assoc]
  have hMf (w : ℂ) : flipMatrix * M w * flipMatrix = M (-w) := by
    have h2 : flipMatrix * (solitonPsi k l g h (star w))ᴴ * flipMatrix =
        (solitonPsi k l g h (-star w))ᴴ := by
      rw [← flipMatrix_mul_solitonPsi_mul_flipMatrix k l g h (star w), conjTranspose_mul,
        conjTranspose_mul, hfH, Matrix.mul_assoc]
    dsimp only [M]; rw [flipMatrix_conj_mul, flipMatrix_conj_mul,
      flipMatrix_mul_solitonPsi_mul_flipMatrix, hBf, h2, ← star_neg]
  have hMz := solitonPsi_mul_metric_entry hl hh hsub hadd hMt hz
  have hMzs := solitonPsi_mul_metric_entry hl hh hsub hadd hMt hz_star
  have hMzn := solitonPsi_mul_metric_entry hl hh hsub hadd hMt (hz_neg hz)
  have hMzs_n := solitonPsi_mul_metric_entry hl hh hsub hadd hMt (hz_neg hz_star)
  have hMcE w (i j : Fin 3) : M w i j = star (M (star w) j i) := by
    have := congrArg (· i j) (hMc (star w)); rwa [star_star, conjTranspose_apply, eq_comm] at this
  have hMfE w (i j : Fin 3) : M w i.rev j.rev = M (-w) i j := by
    have := congrArg (· i j) (hMf w); rwa [flipMatrix_conj_entry] at this
  have m1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl; have m2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, m1, m2, metricMatrix_apply,
    Fin.reduceEq, ↓reduceIte, cons_val_zero, cons_val_one, cons_val_two]
  exacts [hMz.1, hMz.2.1, hMz.2.2.1,
    by change M z 1 0 = 0; rw [hMcE z 1 0]; dsimp only [M]; rw [hMzs.2.1, star_zero], hMz.2.2.2,
    by change M z (Fin.rev 1) (Fin.rev 0) = 0; rw [hMfE z 1 0, hMcE (-z) 1 0, star_neg]
       dsimp only [M]; rw [hMzs_n.2.1, star_zero],
    (hMfE z 0 2).trans hMzn.2.2.1, (hMfE z 0 1).trans hMzn.2.1, (hMfE z 0 0).trans hMzn.1]
/-- Invertibility, left-right second Hermitian symmetry
`\psi(\bar{z})^\dagger \mathcal{B} \psi(z) = \mathcal{B}`, and inverse formula
`\psi(\bar{z})^\dagger = \mathcal{B} \psi(z)^{-1} \mathcal{B}`. -/
theorem solitonPsi_conjTranspose_mul_metricMatrix_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k l g h : Fin N → ℂ} (hl : ∀ j, l j = starRingEnd ℂ (k j))
    (hh : ∀ j, h j = (σ : ℂ) * starRingEnd ℂ (g j))
    (hsub : ∀ n m, k n - l m ≠ 0) (hadd : ∀ n m, k n + l m ≠ 0)
    (hMt : (1 + solitonMtilde k l g h).det ≠ 0) {z : ℂ}
    (hz : ∀ j, z ≠ k j ∧ z ≠ -k j ∧ z ≠ l j ∧ z ≠ -l j) :
    IsUnit (solitonPsi k l g h z) ∧
      (solitonPsi k l g h (star z))ᴴ * metricMatrix σ * solitonPsi k l g h z = metricMatrix σ ∧
      (solitonPsi k l g h (star z))ᴴ =
        metricMatrix σ * (solitonPsi k l g h z)⁻¹ * metricMatrix σ := by
  have hmain := solitonPsi_mul_metricMatrix_mul_conjTranspose hl hh hsub hadd hMt hz
  have hB2 := metricMatrix_mul_self hσ
  have hright : solitonPsi k l g h z *
      (metricMatrix σ * (solitonPsi k l g h (star z))ᴴ * metricMatrix σ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmain, hB2]
  have hunit : IsUnit (solitonPsi k l g h z) := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr <| left_ne_zero_of_mul_eq_one <| by
      rw [← Matrix.det_mul, hright, Matrix.det_one]
  have hconj : (solitonPsi k l g h (star z))ᴴ =
      metricMatrix σ * (solitonPsi k l g h z)⁻¹ * metricMatrix σ := by
    rw [Matrix.inv_eq_right_inv hright]; simp only [Matrix.mul_assoc, hB2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hB2, Matrix.one_mul]
  refine ⟨hunit, ?_, hconj⟩
  rw [hconj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (metricMatrix σ) (metricMatrix σ), hB2, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.mul_one]

end PDESolutionsAndSymmetry

end Papers.arxiv_1406_6749

end
