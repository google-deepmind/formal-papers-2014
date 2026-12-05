module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_3838.Defs
public import Papers.arxiv_1404_3838.MeijerGMoments

import Papers.arxiv_1404_3838.CoherentStates
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Positivity of the Meijer `G` Resolution-of-Identity Weight (`arXiv:1404.3838v1`)

This module proves strict positivity of the repaired Meijer `G` resolution-of-identity weight
`Kᵣ(|z|)` (`Text.TEX:346-350`, Eq. 18) for all `1 ≤ n`, `1 ≤ r`, and `x > 0`, together with the
strict negativity counterexample for the literal printed Eq. (18) weight
(`literalEq18Weight 1 2 2 < 0`).
-/

namespace Papers.arxiv_1404_3838

open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

public section

private lemma prod_rpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ (hs_pos i hi).le
    rw [Finset.prod_insert ha, Real.mul_rpow ha_pos.le hprod_nn, ih hs_pos, Finset.prod_insert ha]

private lemma prod_cpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (w : ℂ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) ^ w = ∏ i ∈ s, ((f i : ℂ) ^ w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ (hs_pos i hi).le
    rw [Finset.prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg ha_pos.le hprod_nn, ih hs_pos, Finset.prod_insert ha]

private lemma abs_deriv_smul_beta_pullback_m (m : ℕ) (u : ℂ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |((1 - v) ^ 2)⁻¹| •
      (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1) * (((1 + v / (1 - v)) ^ (-((m : ℝ))) : ℝ) : ℂ)) =
        (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((m : ℂ) - u - 1) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h1v_eq : (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) := by push_cast; rfl
  have h1v_ne : (1 - (v : ℂ)) ≠ 0 := h1v_eq ▸ Complex.ofReal_ne_zero.mpr h1v.ne'
  have hpow_re : (1 + v / (1 - v)) ^ (-(m : ℝ)) = (1 - v) ^ (m : ℝ) := by
    rw [show 1 + v / (1 - v) = (1 - v)⁻¹ by field_simp; ring,
      Real.inv_rpow h1v.le, ← Real.rpow_neg h1v.le, neg_neg]
  have hdiv_c : (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1)) =
      (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ (-(u - 1)) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hv.1.le (inv_nonneg.mpr h1v.le), Complex.ofReal_inv,
      ← h1v_eq, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦ absurd
        (by rw [h1v_eq, Complex.arg_ofReal_of_nonneg h1v.le] at harg; exact harg)
        Real.pi_ne_zero.symm, ← Complex.cpow_neg]
  rw [Complex.real_smul, abs_of_nonneg (by positivity), hpow_re, Complex.ofReal_cpow h1v.le,
    ← h1v_eq, Complex.ofReal_inv, Complex.ofReal_pow, h1v_eq, ← h1v_eq,
    show ((1 - (v : ℂ)) ^ 2)⁻¹ = (1 - (v : ℂ)) ^ (-2 : ℂ) by
      rw [← Complex.cpow_ofNat, ← Complex.cpow_neg],
    hdiv_c, mul_left_comm ((1 - (v : ℂ)) ^ (-2 : ℂ)), mul_assoc,
    ← Complex.cpow_add _ _ h1v_ne, ← Complex.cpow_add _ _ h1v_ne]
  congr 2; push_cast; ring

private lemma measurable_ofReal_cpow_wp (w : ℂ) : Measurable (fun x : ℝ ↦ (x : ℂ) ^ w) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
    measurable_const (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))

private lemma integral_rpow_div_add_pow {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu1 : 0 < u.re) (hum : u.re < m) :
    IntegrableOn (fun x : ℝ ↦
        (x : ℂ) ^ (u - 1) * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (m - 1) / ((a : ℂ) + x) ^ m))
      (Ioi 0) volume ∧
    (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (u - 1) * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (m - 1) / ((a : ℂ) + x) ^ m)) =
      (a : ℂ) ^ (u - 1) * (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u)) := by
  have hum' : 0 < ((m : ℂ) - u).re := by simp [Complex.sub_re]; linarith
  have h1d_int : IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-(m : ℝ)) : ℝ) : ℂ)) (Ioi 0) volume := by
    refine (TauCeti.integrableOn_rpow_mul_one_add_rpow hu1 (show 0 < (m : ℝ) -
      u.re by linarith)).mono'
      ?_ ?_
    · exact ((measurable_ofReal_cpow_wp (u - 1)).mul (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.add continuous_id).measurable.pow_const
          (-(m : ℝ))))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        show -(u.re + ((m : ℝ) - u.re)) = -(m : ℝ) by ring]
  have h1d_val : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-(m : ℝ)) : ℝ) : ℂ)) =
      Complex.Gamma u * Complex.Gamma ((m : ℂ) - u) / ((m - 1).factorial : ℂ) := by
    have hchart : (fun v : ℝ ↦ v / (1 - v)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
      rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
    have hbeta : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((m : ℂ) - u - 1) =
        Complex.betaIntegral u ((m : ℂ) - u) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun v hv ↦ (TauCeti.hasDerivAt_div_one_sub hv.2.ne).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
      setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ abs_deriv_smul_beta_pullback_m m u hv),
      hbeta]
    have hmul := Complex.Gamma_mul_Gamma_eq_betaIntegral hu1 hum'
    have hm_succ : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (show m = (m - 1) + 1 by omega)
    have hgam_m : Complex.Gamma (u + ((m : ℂ) - u)) = (((m - 1).factorial : ℕ) : ℂ) := by
      rw [add_sub_cancel, hm_succ, Complex.Gamma_nat_eq_factorial]
    rw [hgam_m] at hmul
    have hfac_ne : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hmul, mul_comm, mul_div_cancel_right₀ _ hfac_ne]
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hfac_ne : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hscaling : ∀ x : ℝ, 0 < x →
      (x : ℂ) ^ (u - 1) * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (m - 1) / ((a : ℂ) + x) ^ m) =
        (a : ℂ)⁻¹ * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (u - 1)) *
          ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) * (((1 + a⁻¹ * x) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
    intro x hx
    have h1x : 0 < 1 + a⁻¹ * x := by positivity
    have hxa : 0 < a⁻¹ * x := mul_pos (inv_pos.mpr ha) hx
    have hax_eq : (a : ℂ) + (x : ℂ) = (a : ℂ) * ((1 + a⁻¹ * x : ℝ) : ℂ) := by
      push_cast; field_simp [ha.ne']
    have hxc : (x : ℂ) = (a : ℂ) * ((a⁻¹ * x : ℝ) : ℂ) := by push_cast; field_simp [ha.ne']
    have hrpowm : (((1 + a⁻¹ * x) ^ (-(m : ℝ)) : ℝ) : ℂ) = (((1 + a⁻¹ * x : ℝ) : ℂ) ^ m)⁻¹ := by
      rw [Real.rpow_neg h1x.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]
    rw [hax_eq, hrpowm]
    conv_lhs => rw [hxc, Complex.mul_cpow_ofReal_nonneg ha.le hxa.le]
    rw [div_eq_mul_inv, mul_pow, mul_inv]
    have hpow_a : (a : ℂ) ^ (m - 1) * ((a : ℂ) ^ m)⁻¹ = (a : ℂ)⁻¹ := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Nat.succ_sub_one, pow_succ, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero m' ha_c)]
    calc (a : ℂ) ^ (u - 1) * ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) *
          (((m - 1).factorial : ℂ) * (a : ℂ) ^ (m - 1) *
            (((a : ℂ) ^ m)⁻¹ * (((1 + a⁻¹ * x : ℝ) : ℂ) ^ m)⁻¹))
        = ((a : ℂ) ^ (m - 1) * ((a : ℂ) ^ m)⁻¹) * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (u - 1)) *
            ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) * (((1 + a⁻¹ * x : ℝ) : ℂ) ^ m)⁻¹ := by ring
      _ = _ := by rw [hpow_a]
  have h_comp_int : IntegrableOn (fun x : ℝ ↦
        (a : ℂ)⁻¹ * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (u - 1)) *
          ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) * (((1 + a⁻¹ * x) ^ (-(m : ℝ)) : ℝ) : ℂ))
      (Ioi 0) volume := by
    have h1 := ((integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-(m : ℝ)) : ℝ) : ℂ)) 0
      (inv_pos.mpr ha)).mpr (by simpa [mul_zero] using h1d_int)).const_mul
      ((a : ℂ)⁻¹ * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (u - 1)))
    exact h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by dsimp only; ring)
  refine ⟨h_comp_int.congr_fun (fun x hx ↦ (hscaling x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hscaling x hx]
  simp_rw [mul_assoc ((a : ℂ)⁻¹ * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (u - 1)))]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-(m : ℝ)) : ℝ) : ℂ)) 0 (inv_pos.mpr ha),
    mul_zero, inv_inv, Complex.real_smul, h1d_val]
  calc (a : ℂ)⁻¹ * (((m - 1).factorial : ℂ) * (a : ℂ) ^ (u - 1)) *
        ((a : ℂ) * (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u) / ((m - 1).factorial : ℂ)))
      = ((a : ℂ) * (a : ℂ)⁻¹) * (((m - 1).factorial : ℂ) / ((m - 1).factorial : ℂ)) *
          ((a : ℂ) ^ (u - 1) * (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha_c, div_self hfac_ne, one_mul, one_mul]

private lemma continuous_finset_prod_wp {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma meijerG_weight_pos_core {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    0 < Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x := by
  let k : ℕ := 2 * (r - 1)
  let m : ℕ := n + 2
  let bs : Fin k → ℕ := fun j ↦ n + j.1 / 2 - 1
  have hbs_eq : ∀ j : Fin k, (bs j : ℝ) = weightBParams n r ⟨j.1 + 1, by omega⟩ := fun j ↦ by
    simp [bs, weightBParams_def]
  let S : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Ioi (0 : ℝ)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  let Φ : ℝ → (Fin k → ℝ) → ℝ := fun y p ↦
    (∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)) *
      (((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) / ((∏ j : Fin k, p j) + y) ^ m)
  let h : ℝ → ℝ := fun y ↦ ∫ p in S, Φ y p
  have hΦ_pos : ∀ y : ℝ, 0 < y → ∀ p ∈ S, 0 < Φ y p := fun y hy p hp ↦ by
    have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
    have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
    dsimp [Φ]
    refine mul_pos (Finset.prod_pos fun j _ ↦ mul_pos (pow_pos (hp_pos j) _)
      (Real.exp_pos _)) (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (pow_pos hP_pos _)) (pow_pos (by linarith) _))
  have h_gam_int : ∀ (j : Fin k) (s : ℝ), 0 < s →
      IntegrableOn (fun t : ℝ ↦ t ^ ((bs j : ℝ) + s - 1) * Real.exp (-t)) (Ioi 0) volume :=
    fun j s hs ↦ by
      have hs' : 0 < (bs j : ℝ) + s := by positivity
      refine (Real.GammaIntegral_convergent hs').congr_fun (fun t _ ↦ by dsimp only; ring)
        measurableSet_Ioi
  have hmeas_pi : (volume : Measure (Fin k → ℝ)).restrict S =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
    rw [MeasureTheory.volume_pi, ← Measure.restrict_pi_pi]
  have h_dom : IntegrableOn
      (fun p : Fin k → ℝ ↦
        ((m - 1).factorial : ℝ) * (x / 2)⁻¹ * ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j))
      S volume := by
    have h1d : ∀ j : Fin k, Integrable (fun t : ℝ ↦ t ^ bs j * Real.exp (-t))
        (volume.restrict (Ioi 0)) := fun j ↦ by
      refine (h_gam_int j 1 zero_lt_one).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have hpi : Integrable (fun p : Fin k → ℝ ↦ ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j))
        (Measure.pi fun _ : Fin k ↦ volume.restrict (Ioi (0 : ℝ))) :=
      Integrable.fintype_prod (f := fun j (t : ℝ) ↦ t ^ bs j * Real.exp (-t)) h1d
    rw [IntegrableOn, hmeas_pi]
    exact hpi.const_mul (((m - 1).factorial : ℝ) * (x / 2)⁻¹)
  have h_prod_cont : Continuous (fun p : Fin k → ℝ ↦ ∏ j : Fin k, p j) :=
    continuous_finset_prod_wp Finset.univ (fun j (p : Fin k → ℝ) ↦ p j)
      fun j _ ↦ continuous_apply j
  have h_term_cont : Continuous (fun p : Fin k → ℝ ↦ ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)) :=
    continuous_finset_prod_wp Finset.univ (fun j (p : Fin k → ℝ) ↦ (p j) ^ bs j * Real.exp (-p j))
      fun j _ ↦
        (continuous_apply j).pow (bs j) |>.mul (Real.continuous_exp.comp (continuous_apply j).neg)
  have hΦ_meas : ∀ y : ℝ, 0 < y → AEStronglyMeasurable (Φ y) (volume.restrict S) := by
    intro y hy
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) hS_meas
    have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
    have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
    have hden : ((∏ j : Fin k, p j) + y) ^ m ≠ 0 := pow_ne_zero m (by positivity)
    dsimp [Φ]
    exact (h_term_cont.continuousAt.mul (ContinuousAt.div
      (continuousAt_const.mul (h_prod_cont.continuousAt.pow (m - 1)))
      ((h_prod_cont.continuousAt.add continuousAt_const).pow m) hden)).continuousWithinAt
  have hcont : ContinuousAt h x := by
    have hδ1 : x / 2 < x := half_lt_self hx
    have hδ2 : x < 2 * x := lt_two_mul_self hx
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun p : Fin k → ℝ ↦
        ((m - 1).factorial : ℝ) * (x / 2)⁻¹ * ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j))
      ?_ ?_ h_dom ?_
    · refine Filter.eventually_of_mem (Ioo_mem_nhds hδ1 hδ2) fun y hy ↦
        hΦ_meas y ((half_pos hx).trans hy.1)
    · refine Filter.eventually_of_mem (Ioo_mem_nhds hδ1 hδ2) fun y hy ↦ ?_
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      have hy0 : 0 < y := (half_pos hx).trans hy.1
      have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
      have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
      rw [Real.norm_of_nonneg (hΦ_pos y hy0 p hp).le]; dsimp [Φ]
      have hprod_pos : 0 ≤ ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j) :=
        Finset.prod_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (hp_pos j).le _) (Real.exp_nonneg _)
      have hrat_le : ((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
          ((∏ j : Fin k, p j) + y) ^ m ≤ ((m - 1).factorial : ℝ) * (x / 2)⁻¹ := by
        have hP_le : (∏ j : Fin k, p j) ^ (m - 1) ≤ ((∏ j : Fin k, p j) + y) ^ (m - 1) :=
          pow_le_pow_left₀ hP_pos.le (by linarith) _
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, pow_succ]
        calc ((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
              (((∏ j : Fin k, p j) + y) ^ (m - 1) * ((∏ j : Fin k, p j) + y))
            ≤ ((m - 1).factorial : ℝ) * ((∏ j : Fin k, p j) + y) ^ (m - 1) /
                (((∏ j : Fin k, p j) + y) ^ (m - 1) * (x / 2)) := by
              gcongr; linarith [hy.1]
          _ = ((m - 1).factorial : ℝ) * (x / 2)⁻¹ := by
              field_simp [(half_pos hx).ne',
                (pow_pos (show 0 < (∏ j : Fin k, p j) + y by linarith) (m - 1)).ne']
      calc (∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)) *
            (((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) / ((∏ j : Fin k, p j) + y) ^ m)
          ≤ (∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)) *
              (((m - 1).factorial : ℝ) * (x / 2)⁻¹) := mul_le_mul_of_nonneg_left hrat_le hprod_pos
        _ = ((m - 1).factorial : ℝ) * (x / 2)⁻¹ * ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j) := by
            ring
    · filter_upwards [ae_restrict_mem hS_meas] with p hp
      have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
      have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
      dsimp [Φ]
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const ?_
        (pow_ne_zero m (by linarith)))
      exact (continuousAt_const.add continuousAt_id).pow m
  have hsep := weightMeijerGSeparated n r
  set σ : ℝ := Real.meijerGAbscissa (2 * r - 1) 1 (weightAParam n) (weightBParams n r)
  have hvalid := Real.meijerGValidAbscissa_iff.mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
  have hσ1 : 0 < σ := by simpa [weightBParams_def] using hvalid.2.2.1 ⟨0, by omega⟩ (by omega)
  have hσm : σ < m := by
    have h0 := hvalid.2.2.2 0 Nat.zero_lt_one
    have ha0 : weightAParam n 0 = -((n : ℝ) + 1) := by simp [weightAParam_def]
    rw [ha0] at h0
    dsimp [m]; push_cast; linarith
  have hmellin_strip : ∀ u : ℂ, 0 < u.re → u.re < m →
      MellinConvergent (fun y ↦ (h y : ℂ)) u ∧
        mellin (fun y ↦ (h y : ℂ)) u = weightMeijerKernel n r u := by
    intro u hu1 hum
    let Ψ : ℝ × (Fin k → ℝ) → ℂ := fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((Φ q.1 q.2 : ℝ) : ℂ)
    have hΨ_meas : Measurable Ψ :=
      ((measurable_ofReal_cpow_wp (u - 1)).comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp (by dsimp [Φ]; fun_prop))
    have hΨ_int : IntegrableOn Ψ (Ioi (0 : ℝ) ×ˢ S) volume := by
      refine ⟨hΨ_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, Measure.volume_eq_prod,
        MeasureTheory.setLIntegral_prod_symm _ hΨ_meas.eNorm.aemeasurable]
      have h_inner_fin : ∀ p ∈ S,
          (∫⁻ y in Ioi (0 : ℝ), ‖Ψ (y, p)‖ₑ) =
            ENNReal.ofReal ((∏ j : Fin k, (p j) ^ ((bs j : ℝ) + u.re - 1) * Real.exp (-p j)) *
              (Real.Gamma u.re * Real.Gamma ((m : ℝ) - u.re))) := by
        intro p hp
        have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
        have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
        have hreal := integral_rpow_div_add_pow (by omega : 1 ≤ m) hP_pos (u := (u.re : ℂ))
          (by simpa using hu1) (by simpa using hum)
        let pref : ℝ := ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)
        have hpref_nn : 0 ≤ pref :=
          Finset.prod_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (hp_pos j).le _) (Real.exp_nonneg _)
        have h1d_re : IntegrableOn (fun y : ℝ ↦ pref * (y ^ (u.re - 1) *
            (((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
              ((∏ j : Fin k, p j) + y) ^ m))) (Ioi 0) volume := by
          refine (hreal.1.norm.const_mul pref).congr
            (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
          have hy0 : 0 < y := hy
          have hnorm_sum : ‖(((∏ j : Fin k, p j : ℝ) : ℂ) + (y : ℂ))‖ =
              (∏ j : Fin k, p j) + y := by
            rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          dsimp only
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.norm_div, Complex.norm_mul, Complex.norm_natCast,
            Complex.norm_pow, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hP_pos.le,
            hnorm_sum]
        have h_lint_eq : (∫⁻ y in Ioi (0 : ℝ), ‖Ψ (y, p)‖ₑ) =
            ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (pref * (y ^ (u.re - 1) *
              (((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
                ((∏ j : Fin k, p j) + y) ^ m))) :=
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            have hy0 : 0 < y := hy
            rw [← ofReal_norm]
            congr 1; dsimp [Ψ, Φ, pref]
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re,
              Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            ring
        rw [h_lint_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h1d_re
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
            have hy0 : 0 < y := hy; positivity)]
        congr 1
        rw [MeasureTheory.integral_const_mul]
        have h_re_c : ((∫ y in Ioi (0 : ℝ), y ^ (u.re - 1) *
            (((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
              ((∏ j : Fin k, p j) + y) ^ m) : ℝ) : ℂ) =
            ∫ y in Ioi (0 : ℝ), ((y : ℝ) : ℂ) ^ ((u.re : ℂ) - 1) *
              (((m - 1).factorial : ℂ) * (((∏ j : Fin k, p j : ℝ) : ℂ) ^ (m - 1)) /
                (((∏ j : Fin k, p j : ℝ) : ℂ) + y) ^ m) := by
          rw [← integral_complex_ofReal]
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          have hy0 : 0 < y := hy
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hy0.le]
          push_cast; ring
        have hre := congrArg Complex.re (h_re_c.trans hreal.2)
        rw [Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow hP_pos.le, Complex.Gamma_ofReal,
          show ((m : ℂ) - (u.re : ℂ)) = (((m : ℝ) - u.re : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            Complex.ofReal_re] at hre
        rw [hre]
        have hP_rpow : (∏ j : Fin k, p j) ^ (u.re - 1) =
            ∏ j : Fin k, (p j) ^ (u.re - 1) :=
          prod_rpow_of_pos Finset.univ p (fun j _ ↦ hp_pos j) (u.re - 1)
        dsimp only [pref]
        rw [hP_rpow, ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_natCast (p j) (bs j), mul_right_comm, ← Real.rpow_add (hp_pos j)]
        congr 1; ring
      rw [setLIntegral_congr_fun hS_meas h_inner_fin]
      have hS_int : IntegrableOn (fun p : Fin k → ℝ ↦
          (∏ j : Fin k, (p j) ^ ((bs j : ℝ) + u.re - 1) * Real.exp (-p j)) *
            (Real.Gamma u.re * Real.Gamma ((m : ℝ) - u.re))) S volume := by
        have h1d : ∀ j : Fin k, Integrable (fun t : ℝ ↦ t ^ ((bs j : ℝ) + u.re - 1) * Real.exp (-t))
            (volume.restrict (Ioi 0)) := fun j ↦ h_gam_int j u.re hu1
        have hpi : Integrable
            (fun p : Fin k → ℝ ↦ ∏ j : Fin k, (p j) ^ ((bs j : ℝ) + u.re - 1) * Real.exp (-p j))
            (Measure.pi fun _ : Fin k ↦ volume.restrict (Ioi (0 : ℝ))) :=
          Integrable.fintype_prod
            (f := fun j (t : ℝ) ↦ t ^ ((bs j : ℝ) + u.re - 1) * Real.exp (-t)) h1d
        rw [IntegrableOn, hmeas_pi]
        exact hpi.mul_const (Real.Gamma u.re * Real.Gamma ((m : ℝ) - u.re))
      have hS_nn : 0 ≤ᵐ[volume.restrict S] fun p : Fin k → ℝ ↦
          (∏ j : Fin k, (p j) ^ ((bs j : ℝ) + u.re - 1) * Real.exp (-p j)) *
            (Real.Gamma u.re * Real.Gamma ((m : ℝ) - u.re)) := by
        filter_upwards [ae_restrict_mem hS_meas] with p hp
        have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
        have hg1 : 0 < Real.Gamma u.re := Real.Gamma_pos_of_pos hu1
        have hg2 : 0 < Real.Gamma ((m : ℝ) - u.re) := Real.Gamma_pos_of_pos (by linarith)
        exact mul_nonneg (Finset.prod_nonneg fun j _ ↦
          mul_nonneg (Real.rpow_nonneg (hp_pos j).le _) (Real.exp_nonneg _))
          (mul_pos hg1 hg2).le
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hS_int hS_nn]
      exact ENNReal.ofReal_lt_top
    have hΨ_prod : Integrable (fun q : ℝ × (Fin k → ℝ) ↦ Ψ q)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict S)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hΨ_int
    have h_inner_y : ∀ y : ℝ, (∫ p in S, Ψ (y, p)) = (y : ℂ) ^ (u - 1) * (h y : ℂ) := fun y ↦ by
      dsimp [Ψ, h]; rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
    refine ⟨hΨ_prod.integral_prod_left.congr (Eventually.of_forall fun y ↦ by
      dsimp only; rw [h_inner_y y, smul_eq_mul]), ?_⟩
    rw [mellin]
    have h_swap : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (u - 1) • (h y : ℂ)) =
        ∫ p in S, ∫ y in Ioi (0 : ℝ), Ψ (y, p) :=
      (setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [smul_eq_mul, h_inner_y y]).trans
        (MeasureTheory.integral_integral_swap hΨ_prod)
    have h_inner_p : ∀ p ∈ S, (∫ y in Ioi (0 : ℝ), Ψ (y, p)) =
        (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u)) *
          ∏ j : Fin k, ((p j : ℂ) ^ ((bs j : ℂ) + u - 1) * ((Real.exp (-p j) : ℝ) : ℂ)) := by
      intro p hp
      have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
      have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
      have hΨ_eq : ∀ y ∈ Ioi (0 : ℝ), Ψ (y, p) =
          (((∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j) : ℝ) : ℂ)) *
            ((y : ℂ) ^ (u - 1) * (((m - 1).factorial : ℂ) *
              (((∏ j : Fin k, p j : ℝ) : ℂ) ^ (m - 1)) /
                (((∏ j : Fin k, p j : ℝ) : ℂ) + y) ^ m)) := fun y _ ↦ by
        dsimp [Ψ, Φ]; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hΨ_eq, MeasureTheory.integral_const_mul,
        (integral_rpow_div_add_pow (by omega : 1 ≤ m) hP_pos hu1 hum).2]
      have hP_cpow : (((∏ j : Fin k, p j : ℝ) : ℂ) ^ (u - 1)) =
          ∏ j : Fin k, ((p j : ℂ) ^ (u - 1)) :=
        prod_cpow_of_pos Finset.univ p (fun j _ ↦ hp_pos j) (u - 1)
      have h_prod_eq : (∏ j : Fin k, ((p j : ℂ) ^ u * (p j : ℂ) ^ (-1 : ℂ))) *
          (∏ j : Fin k, ((p j : ℂ) ^ bs j * ((Real.exp (-p j) : ℝ) : ℂ))) =
          ∏ j : Fin k, ((p j : ℂ) ^ ((bs j : ℂ) + u - 1) * ((Real.exp (-p j) : ℝ) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hpj_ne : (p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos j).ne'
        rw [← Complex.cpow_natCast (p j : ℂ) (bs j)]
        calc ((p j : ℂ) ^ u * (p j : ℂ) ^ (-1 : ℂ)) *
              ((p j : ℂ) ^ (bs j : ℂ) * ((Real.exp (-p j) : ℝ) : ℂ))
            = ((p j : ℂ) ^ (bs j : ℂ) * (p j : ℂ) ^ u * (p j : ℂ) ^ (-1 : ℂ)) *
                ((Real.exp (-p j) : ℝ) : ℂ) := by ring
          _ = (p j : ℂ) ^ ((bs j : ℂ) + u - 1) * ((Real.exp (-p j) : ℝ) : ℂ) := by
              rw [← Complex.cpow_add _ _ hpj_ne, ← Complex.cpow_add _ _ hpj_ne,
                show (bs j : ℂ) + u + (-1 : ℂ) = (bs j : ℂ) + u - 1 by ring]
      have hP_cpow' : ∏ j : Fin k, ((p j : ℂ) ^ (u - 1)) =
          ∏ j : Fin k, ((p j : ℂ) ^ u * (p j : ℂ) ^ (-1 : ℂ)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hp_pos j).ne')]
      rw [hP_cpow, hP_cpow', Complex.ofReal_prod]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_pow]
      calc (∏ j : Fin k, ((p j : ℂ) ^ bs j * ((Real.exp (-p j) : ℝ) : ℂ))) *
            ((∏ j : Fin k, ((p j : ℂ) ^ u * (p j : ℂ) ^ (-1 : ℂ))) *
              (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u)))
          = (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u)) *
              ((∏ j : Fin k, ((p j : ℂ) ^ u * (p j : ℂ) ^ (-1 : ℂ))) *
                (∏ j : Fin k, ((p j : ℂ) ^ bs j * ((Real.exp (-p j) : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [h_prod_eq]
    rw [h_swap, setIntegral_congr_fun hS_meas h_inner_p, MeasureTheory.integral_const_mul]
    have hprod_int : (∫ p in S, ∏ j : Fin k,
        ((p j : ℂ) ^ ((bs j : ℂ) + u - 1) * ((Real.exp (-p j) : ℝ) : ℂ))) =
        ∏ j : Fin k, Complex.Gamma ((bs j : ℂ) + u) := by
      rw [hmeas_pi, MeasureTheory.integral_fintype_prod_eq_prod
        (fun j (t : ℝ) ↦ (t : ℂ) ^ ((bs j : ℂ) + u - 1) * ((Real.exp (-t) : ℝ) : ℂ))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hju : 0 < ((bs j : ℂ) + u).re := by
        rw [Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) (bs j)]
      rw [Complex.Gamma_eq_integral hju, Complex.GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    rw [hprod_int]
    have hK_eq : weightMeijerKernel n r u =
        (Complex.Gamma u * Complex.Gamma ((m : ℂ) - u)) *
          ∏ j : Fin k, Complex.Gamma ((bs j : ℂ) + u) := by
      rw [weightMeijerKernel_def, Complex.meijerGKernel_def, Fin.prod_univ_one]
      simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, weightAParam_def, Matrix.cons_val_zero]
      have hlen : 2 * r - 1 = k + 1 := by omega
      have hq1 : (∏ j : Fin (2 * r - 1), if j.1 < 2 * r - 1 then
          Complex.Gamma ((weightBParams n r j : ℂ) + u)
          else (Complex.Gamma (1 - (weightBParams n r j : ℂ) - u))⁻¹) =
          Complex.Gamma u * ∏ j : Fin k, Complex.Gamma ((bs j : ℂ) + u) := by
        have hsimp : (∏ j : Fin (2 * r - 1), if j.1 < 2 * r - 1 then
            Complex.Gamma ((weightBParams n r j : ℂ) + u)
            else (Complex.Gamma (1 - (weightBParams n r j : ℂ) - u))⁻¹) =
            ∏ j : Fin (2 * r - 1), Complex.Gamma ((weightBParams n r j : ℂ) + u) :=
          Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.2 h
        rw [hsimp, Fintype.prod_equiv (finCongr hlen)
            (fun j ↦ Complex.Gamma ((weightBParams n r j : ℂ) + u))
            (fun j ↦ Complex.Gamma ((weightBParams n r (Fin.cast hlen.symm j) : ℂ) + u))
            (fun _ ↦ rfl), Fin.prod_univ_succ]
        have hj0 : Complex.Gamma ((weightBParams n r (Fin.cast hlen.symm 0) : ℂ) + u) =
            Complex.Gamma u := by
          simp [weightBParams_def]
        rw [hj0]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hcast_eq : (Fin.cast hlen.symm j.succ : Fin (2 * r - 1)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext rfl
        rw [hcast_eq, ← hbs_eq j, Complex.ofReal_natCast]
      have ha0 : (1 : ℂ) - ((-((n : ℝ) + 1) : ℝ) : ℂ) - u = (m : ℂ) - u := by
        dsimp [m]; push_cast; ring
      rw [hq1, ha0]; ring
    rw [hK_eq]
  have hvert : Complex.VerticalIntegrable (Complex.meijerGKernel (2 * r - 1) 1
      (fun j ↦ (weightAParam n j : ℂ)) (fun k ↦ (weightBParams n r k : ℂ))) σ := by
    have hσ2 : σ < (n : ℝ) + 2 := by dsimp [m] at hσm; push_cast at hσm; exact hσm
    obtain ⟨C, _, hbound⟩ := norm_weightMeijerKernel_vertical_le hn hr hσ1 hσ2
    refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Eventually.of_forall fun t ↦ by
      simpa [weightMeijerKernel_def] using hbound t)
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hre1 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ1]
    have hre2 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < (n : ℝ) + 2 := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact hσ2
    have hK := differentiableAt_weightMeijerKernel hn hr hre1 hre2
    have hL : DifferentiableAt ℂ (fun y : ℂ ↦ (σ : ℂ) + y * Complex.I) (t : ℂ) :=
      (differentiableAt_id.mul (differentiableAt_const _)).const_add _
    have hcont_t : ContinuousAt
        (fun t' : ℝ ↦ weightMeijerKernel n r ((σ : ℂ) + (t' : ℂ) * Complex.I)) t :=
      ((hK.comp (t : ℂ) hL).hasDerivAt.comp_ofReal).continuousAt
    exact hcont_t.congr (Eventually.of_forall fun t' ↦
      weightMeijerKernel_def n r ((σ : ℂ) + (t' : ℂ) * Complex.I))
  have h_eq_h : Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x = h x :=
    Real.meijerG_eq_of_mellin hx hsep hcont (hmellin_strip σ hσ1 hσm).1
      (fun t ↦ (hmellin_strip ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ1])
        (by simp [hσm])).2.trans (weightMeijerKernel_def n r _)) hvert
  rw [h_eq_h]
  have hint_pos : 0 < ∫ p in S, Φ x p := by
    have h_int_x : IntegrableOn (Φ x) S volume := by
      refine h_dom.mono' (hΦ_meas x hx) ?_
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ hp j (Set.mem_univ j)
      have hP_pos : 0 < ∏ j : Fin k, p j := Finset.prod_pos fun j _ ↦ hp_pos j
      rw [Real.norm_of_nonneg (hΦ_pos x hx p hp).le]; dsimp [Φ]
      have hprod_pos : 0 ≤ ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j) :=
        Finset.prod_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (hp_pos j).le _) (Real.exp_nonneg _)
      have hrat_le : ((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
          ((∏ j : Fin k, p j) + x) ^ m ≤ ((m - 1).factorial : ℝ) * (x / 2)⁻¹ := by
        have hP_le : (∏ j : Fin k, p j) ^ (m - 1) ≤ ((∏ j : Fin k, p j) + x) ^ (m - 1) :=
          pow_le_pow_left₀ hP_pos.le (by linarith) _
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, pow_succ]
        calc ((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
              (((∏ j : Fin k, p j) + x) ^ (m - 1) * ((∏ j : Fin k, p j) + x))
            ≤ ((m - 1).factorial : ℝ) * ((∏ j : Fin k, p j) + x) ^ (m - 1) /
                (((∏ j : Fin k, p j) + x) ^ (m - 1) * (x / 2)) := by
              gcongr; linarith
          _ = ((m - 1).factorial : ℝ) * (x / 2)⁻¹ := by
              field_simp [(half_pos hx).ne',
                (pow_pos (show 0 < (∏ j : Fin k, p j) + x by linarith) (m - 1)).ne']
      calc (∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)) *
            (((m - 1).factorial : ℝ) * (∏ j : Fin k, p j) ^ (m - 1) /
              ((∏ j : Fin k, p j) + x) ^ m)
          ≤ (∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j)) *
              (((m - 1).factorial : ℝ) * (x / 2)⁻¹) := mul_le_mul_of_nonneg_left hrat_le hprod_pos
        _ = ((m - 1).factorial : ℝ) * (x / 2)⁻¹ *
              ∏ j : Fin k, (p j) ^ bs j * Real.exp (-p j) := by ring
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hS_meas fun p hp ↦ (hΦ_pos x hx p hp).le) h_int_x).mpr ?_
    have hsup : Function.support (Φ x) ∩ S = S :=
      Set.ext fun p ↦ ⟨fun h ↦ h.2, fun hp ↦ ⟨(hΦ_pos x hx p hp).ne', hp⟩⟩
    rw [hsup, MeasureTheory.volume_pi,
      MeasureTheory.Measure.pi_pi (fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Ioi (0 : ℝ))]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    simp [Real.volume_Ioi]
  exact hint_pos

/-- Strict positivity of the Meijer `G` kernel factor `G^{2r-1, 1}_{1, 2r-1}(x | -(n+1) ; b)`
for all `1 ≤ n`, `1 ≤ r`, and `x > 0`. -/
theorem meijerG_weight_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    0 < Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x :=
  meijerG_weight_pos_core hn hr hx

/-- Strict positivity of the repaired resolution-of-identity weight `Kᵣ(|z|)` for all `1 ≤ n`,
`1 ≤ r`, and `x > 0` (`Text.TEX:346-350`, Eq. 18). -/
theorem weightMeijerG_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    0 < weightMeijerG n r x := by
  have hM_pos : 0 < normConstM n r x := normConstM_pos hn hr hx.le
  have hM_eq := normConstM_eq_generalizedHypergeometric hn hr x
  have hG_pos : 0 < Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x :=
    meijerG_weight_pos hn hr hx
  have hprod_pos : 0 < ∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun l hl ↦
      Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hl).1; omega))
  have hwa : (![-((n : ℝ) + 1)] : Fin 1 → ℝ) = weightAParam n := (weightAParam_def n).symm
  have hwb : (fun j : Fin (2 * r - 1) ↦
      if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)) = weightBParams n r :=
    funext fun j ↦ (weightBParams_def n r j).symm
  rw [weightMeijerG_def, hwa, hwb, ← hM_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- Strict negativity witness for the literal printed Eq. (18) weight
(`literalEq18Weight 1 2 2 < 0`). -/
theorem literalEq18Weight_neg_example : literalEq18Weight 1 2 2 < 0 := by
  have h1F2 : Hypergeometric.generalized ![-(1 : ℝ)] (lowerParamsM 1 2) 2 = -1 := by
    have hterm := Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (a := ![-(1 : ℝ)])
      (i₀ := 0) (lowerParamsM 1 2) (2 : ℝ) (by simp)
    rw [← hterm, Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ,
      Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero,
      Hypergeometric.generalizedCoeff_def]
    simp only [Nat.factorial_one, Nat.cast_one, Fin.prod_univ_one, Matrix.cons_val_zero,
      ascPochhammer_one, Polynomial.eval_X, pow_one, one_mul]
    have hprod_l : (∏ j : Fin (2 * (2 - 1)), lowerParamsM 1 2 j) = 1 := by
      rw [Fin.prod_univ_two]; simp [lowerParamsM_def]
    rw [hprod_l]; norm_num
  have hG_pos : 0 < Real.meijerG 3 1 (weightAParam 1) (weightBParams 1 2) 2 :=
    meijerG_weight_pos (n := 1) (r := 2) (by decide) (by decide) zero_lt_two
  have hpref_neg : 2 * Hypergeometric.generalized ![-(1 : ℝ)] (lowerParamsM 1 2) 2 /
        (Real.pi * (∏ l ∈ Finset.Icc 1 (2 - 1), Real.Gamma ((1 + l - 1 : ℕ) : ℝ)) ^ 2) < 0 := by
    rw [h1F2, show (∏ l ∈ Finset.Icc 1 (2 - 1), Real.Gamma ((1 + l - 1 : ℕ) : ℝ)) = 1 by
      (simp [Real.Gamma_one])]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hwa : (![-(((1 : ℕ) : ℝ) + 1)] : Fin 1 → ℝ) = weightAParam 1 :=
    (weightAParam_def 1).symm
  have hwb : (fun j : Fin (2 * 2 - 1) ↦
      if j.1 = 0 then 0 else ((1 + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)) = weightBParams 1 2 :=
    funext fun j ↦ (weightBParams_def 1 2 j).symm
  rw [literalEq18Weight_def, hwa, hwb]
  have h1 : (2 * Hypergeometric.generalized ![-(1 : ℝ)] (lowerParamsM 1 2) 2 /
        (Real.pi * (∏ l ∈ Finset.Icc 1 (2 - 1), Real.Gamma ((1 + l - 1 : ℕ) : ℝ)) ^ 2) : ℝ) <
      0 := hpref_neg
  exact mul_neg_of_neg_of_pos (by norm_num at h1 ⊢; exact h1) hG_pos

end
end
end Papers.arxiv_1404_3838
