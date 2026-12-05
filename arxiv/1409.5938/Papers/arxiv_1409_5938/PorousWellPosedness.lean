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

public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_1409_5938.DeterministicFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Global Well-Posedness and Flow Operator for Non-Autonomous Lattice Porous Media Equations

Global existence, pathwise uniqueness, joint path-and-state continuity on `C([0, T], ℓ²)`, and
the forward translation-cocycle flow `porousFlow` for the non-autonomous porous media lattice ODE
(Eq. (3.7)) on `L2Z = ℓ²(ℤ, ℝ)` (`arXiv:1409.5938v2`, Section 3), together with compiling
counterexamples for the site-varying `α_i` identity Eq. (3.9) and the unshifted Grönwall
kernel in Eq. (3.11), under standard Lean axioms.

## Main declarations

* `radialRetract`: `2`-Lipschitz radial ball retraction on `L2Z`.
* `exists_isPorousSolutionOn`, `existsUnique_porousSolutionMap`, `porousSolutionMap`: global
  existence and uniqueness of `C([0, T], ℓ²)` solutions on every horizon `0 < T`.
* `continuous_porousSolutionMap`, `continuous_porousSolutionMap_right`: joint continuity in
  `(ζ, v₀) ∈ C([0, T], ℝ) × L2Z` and continuity in the initial state `v₀`.
* `porousFlow`, `isPorousSolutionOn_porousFlow`, `continuous_porousFlow_right`, `porousFlow_add`:
  global forward flow on `ℝ≥0` and its non-autonomous translation cocycle identity.
* `errata_site_varying_alpha_est11`: counterexample refuting Eq. (3.9) when `α_i` varies
  across lattice sites `i ∈ ℤ`.
* `errata_literal_auxi_est_false`: counterexample refuting the literal unshifted `e^{-λ s}`
  dissipation kernel printed in Eqs. (3.11), (4.1), and (4.9).

## Source correspondence

* Theorem 3.1 proof (`Porous_Media_lattice_v2-arxiv.tex`, lines 495–662).
* Non-autonomous flow ingredient of Theorem 3.2 (`Porous_Media_lattice_v2-arxiv.tex`,
  lines 664–683).

## Formalization Notes

* Equations (1.1), (3.1), and (3.4) introduce `α = (α_i)_{i ∈ ℤ}`, whereas Eqs. (3.7)
  and (3.9) treat `α` as a spatially constant scalar; `errata_site_varying_alpha_est11`
  proves that Eq. (3.9) fails for site-varying `α_i > 0`.
* Equations (3.11), (4.1), and (4.9) print `e^{-λ s + 2 α ∫_0^s z}` in
  place of the integrating-factor kernel `e^{-λ (t - s) + 2 α ∫_s^t z}` and carry full `λ` instead
  of `λ / 2` after Young's inequality; `errata_literal_auxi_est_false` refutes the literal display
  on a genuine `Φ = powSign 2` solution.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_1409_5938

/-! ### Private Continuity and Interval Integral Helpers -/

private lemma continuous_comp_projIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 T)) :
    Continuous (fun s ↦ f (Set.projIcc 0 T hT s : ℝ)) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun s ↦ (Set.projIcc 0 T hT s).2

private lemma integral_sub_eq_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    (∫ r in (0 : ℝ)..t, f r) - ∫ r in (0 : ℝ)..s, f r = ∫ r in s..t, f r := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hf.mono (Set.Icc_subset_Icc_right (hst.trans ht))).intervalIntegrable_of_Icc hs)
    ((hf.mono (Set.Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst)
  rw [← hadj, add_sub_cancel_left]

private lemma integral_nonneg_mono_Icc {f : ℝ → ℝ} {t T : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hnn : ∀ s ∈ Set.Icc 0 T, 0 ≤ f s) :
    (∫ s in (0 : ℝ)..t, f s) ≤ ∫ s in (0 : ℝ)..T, f s := by
  have hsub := integral_sub_eq_of_Icc ht.1 ht.2 le_rfl hf
  have hrem : 0 ≤ ∫ s in t..T, f s :=
    intervalIntegral.integral_nonneg ht.2 fun s hs ↦ hnn s ⟨ht.1.trans hs.1, hs.2⟩
  linarith

private lemma abs_integral_le_mul_of_le {T Z t : ℝ} (ht : t ∈ Set.Icc 0 T) (hZ : 0 ≤ Z)
    {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Set.Icc 0 T)) (hζ_abs : ∀ s ∈ Set.Icc 0 T, |ζ s| ≤ Z) :
    |∫ s in (0 : ℝ)..t, ζ s| ≤ T * Z := by
  have hm := intervalIntegral.integral_mono_on ht.1
    ((hζ.abs.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    fun s hs ↦ hζ_abs s ⟨hs.1, hs.2.trans ht.2⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (hm.trans (mul_le_mul_of_nonneg_right ht.2 hZ))

/-! ### Radial Ball Retraction and Banach Fixed-Point Solver -/

/-- Radial ball retraction `radialRetract R v = v` if `‖v‖ ≤ R`, else `(R / ‖v‖) • v`. -/
def radialRetract (R : ℝ) (v : L2Z) : L2Z :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

theorem radialRetract_def :
    radialRetract = fun (R : ℝ) (v : L2Z) ↦ if ‖v‖ ≤ R then v else (R / ‖v‖) • v := by
  rfl

@[simp, grind =]
theorem radialRetract_apply (R : ℝ) (v : L2Z) :
    radialRetract R v = if ‖v‖ ≤ R then v else (R / ‖v‖) • v := by
  rfl

/-- Inside `Metric.closedBall 0 R`, `radialRetract R` is the identity. -/
theorem radialRetract_of_norm_le {R : ℝ} {v : L2Z} (hv : ‖v‖ ≤ R) :
    radialRetract R v = v := by
  rw [radialRetract_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

/-- For `0 < R`, `radialRetract R` maps all of `L2Z` into the ball of radius `R`. -/
theorem norm_radialRetract_le {R : ℝ} (hR : 0 < R) (v : L2Z) :
    ‖radialRetract R v‖ ≤ R := by
  rw [radialRetract_apply]
  split_ifs with h
  · exact h
  · push Not at h
    have hv_pos : 0 < ‖v‖ := hR.trans h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hv_pos), div_mul_cancel₀ _ hv_pos.ne']

/-- Global `2`-Lipschitz bound for `radialRetract R` on `L2Z` when `0 < R`. -/
theorem norm_radialRetract_sub_le {R : ℝ} (hR : 0 < R) (u v : L2Z) :
    ‖radialRetract R u - radialRetract R v‖ ≤ 2 * ‖u - v‖ := by
  have hcase : ∀ x y : L2Z, ‖x‖ ≤ R → R < ‖y‖ → ‖x - (R / ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
    intro x y hx hy
    have hy_pos : 0 < ‖y‖ := hR.trans hy
    have hsplit : x - (R / ‖y‖) • y = (x - y) + ((‖y‖ - R) / ‖y‖) • y := by
      have h1 : (1 - R / ‖y‖) = (‖y‖ - R) / ‖y‖ := by field_simp
      rw [← h1, sub_smul, one_smul]; abel
    have hrem : ‖((‖y‖ - R) / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (sub_pos.mpr hy) hy_pos),
        div_mul_cancel₀ _ hy_pos.ne']
      linarith [show ‖y‖ - ‖x‖ ≤ ‖x - y‖ by rw [norm_sub_rev]; exact norm_sub_norm_le y x]
    rw [hsplit]; linarith [norm_add_le (x - y) (((‖y‖ - R) / ‖y‖) • y)]
  rw [radialRetract_apply, radialRetract_apply]
  split_ifs with hu hv hv
  · linarith [norm_nonneg (u - v)]
  · push Not at hv; exact hcase u v hu hv
  · push Not at hu; rw [norm_sub_rev, norm_sub_rev u v]; exact hcase v u hv hu
  · push Not at hu hv
    have hu_pos : 0 < ‖u‖ := hR.trans hu; have hv_pos : 0 < ‖v‖ := hR.trans hv
    have hru : R / ‖u‖ ≤ 1 := (div_le_one hu_pos).mpr hu.le
    have hsplit : (R / ‖u‖) • u - (R / ‖v‖) • v =
        (R / ‖u‖) • (u - v) + (R / ‖u‖ - R / ‖v‖) • v := by rw [smul_sub, sub_smul]; abel
    have h1 : ‖(R / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hu_pos)]
      exact mul_le_of_le_one_left (norm_nonneg _) hru
    have h2 : ‖(R / ‖u‖ - R / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      have h1' : ‖u‖ ≠ 0 := hu_pos.ne'; have h2' : ‖v‖ ≠ 0 := hv_pos.ne'
      have hdiff : R / ‖u‖ - R / ‖v‖ = R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by field_simp
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR,
        abs_of_pos (mul_pos hu_pos hv_pos),
        show R * |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖ = (R / ‖u‖) * |‖u‖ - ‖v‖| by
          rw [abs_sub_comm]; field_simp]
      exact (mul_le_mul_of_nonneg_right hru (abs_nonneg _)).trans
        ((one_mul _).trans_le (abs_norm_sub_norm_le u v))
    rw [hsplit]; linarith [norm_add_le ((R / ‖u‖) • (u - v)) ((R / ‖u‖ - R / ‖v‖) • v)]

private lemma exists_global_lip_ode_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T L : ℝ} (hT : 0 < T) (hL : 0 < L) {F : ℝ → E → E}
    (hF_cont : Continuous (fun p : ℝ × E ↦ F p.1 p.2))
    (hF_lip : ∀ t u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖) (v₀ : E) :
    ∃ v : ℝ → E, Continuous v ∧ v 0 = v₀ ∧
      ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, F s (v s) := by
  let cl : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  have hcl_cont : Continuous cl := continuous_projIcc
  let raw : C(Set.Icc (0 : ℝ) T, E) → ℝ → E := fun w t ↦
    Real.exp (-2 * L * t) • (v₀ + ∫ s in (0 : ℝ)..t, F s (Real.exp (2 * L * s) • w (cl s)))
  have h_int_cont : ∀ w : C(Set.Icc (0 : ℝ) T, E),
      Continuous (fun s ↦ F s (Real.exp (2 * L * s) • w (cl s))) := fun w ↦
    hF_cont.comp (continuous_id.prodMk
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (w.continuous.comp hcl_cont)))
  have hraw_cont : ∀ w : C(Set.Icc (0 : ℝ) T, E), Continuous (raw w) := fun w ↦ by
    have hprim : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, F s (Real.exp (2 * L * s) • w (cl s))) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (((h_int_cont w).integral_hasStrictDerivAt 0 t).hasDerivAt).continuousAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_const.add hprim)
  let 𝒯 : C(Set.Icc (0 : ℝ) T, E) → C(Set.Icc (0 : ℝ) T, E) := fun w ↦
    ⟨fun x ↦ raw w x, (hraw_cont w).comp continuous_subtype_val⟩
  have h𝒯 : ContractingWith (1 / 2 : ℝ≥0) 𝒯 := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hsub_x : (𝒯 w₁ - 𝒯 w₂) x = Real.exp (-2 * L * (x : ℝ)) •
        ∫ s in (0 : ℝ)..(x : ℝ), (F s (Real.exp (2 * L * s) • w₁ (cl s)) -
          F s (Real.exp (2 * L * s) • w₂ (cl s))) := by
      change raw w₁ x - raw w₂ x = _
      dsimp only [raw]
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((h_int_cont w₁).intervalIntegrable 0 x) ((h_int_cont w₂).intervalIntegrable 0 x)]
    rw [hsub_x, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnorm_int : ‖∫ s in (0 : ℝ)..(x : ℝ), (F s (Real.exp (2 * L * s) • w₁ (cl s)) -
          F s (Real.exp (2 * L * s) • w₂ (cl s)))‖ ≤
        ∫ s in (0 : ℝ)..(x : ℝ), L * Real.exp (2 * L * s) * ‖w₁ - w₂‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le x.2.1
        (Filter.Eventually.of_forall fun s _ ↦ ?_)
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable 0 x)
      calc ‖F s (Real.exp (2 * L * s) • w₁ (cl s)) - F s (Real.exp (2 * L * s) • w₂ (cl s))‖
          ≤ L * ‖Real.exp (2 * L * s) • w₁ (cl s) - Real.exp (2 * L * s) • w₂ (cl s)‖ :=
            hF_lip s _ _
        _ = L * (Real.exp (2 * L * s) * ‖(w₁ - w₂) (cl s)‖) := by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; rfl
        _ ≤ L * (Real.exp (2 * L * s) * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((w₁ - w₂).norm_coe_le_norm (cl s)) (Real.exp_pos _).le) hL.le
        _ = L * Real.exp (2 * L * s) * ‖w₁ - w₂‖ := by ring
    have hexp_int : ∫ s in (0 : ℝ)..(x : ℝ), L * Real.exp (2 * L * s) * ‖w₁ - w₂‖ =
        (1 / 2) * (Real.exp (2 * L * (x : ℝ)) - 1) * ‖w₁ - w₂‖ := by
      have hG : ∀ s ∈ Set.uIcc 0 (x : ℝ),
          HasDerivAt (fun r ↦ (1 / 2) * Real.exp (2 * L * r) * ‖w₁ - w₂‖)
            (L * Real.exp (2 * L * s) * ‖w₁ - w₂‖) s := fun s _ ↦
        (((hasDerivAt_id s).const_mul (2 * L)).exp.const_mul (1 / 2 : ℝ)).mul_const
          ‖w₁ - w₂‖ |>.congr_deriv (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable 0 x)]
      simp only [mul_zero, Real.exp_zero]; ring
    calc Real.exp (-2 * L * (x : ℝ)) * ‖∫ s in (0 : ℝ)..(x : ℝ),
            (F s (Real.exp (2 * L * s) • w₁ (cl s)) - F s (Real.exp (2 * L * s) • w₂ (cl s)))‖
        ≤ Real.exp (-2 * L * (x : ℝ)) *
            ((1 / 2) * (Real.exp (2 * L * (x : ℝ)) - 1) * ‖w₁ - w₂‖) :=
          hexp_int ▸ mul_le_mul_of_nonneg_left hnorm_int (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * L * (x : ℝ)) * ((1 / 2) * Real.exp (2 * L * (x : ℝ)) * ‖w₁ - w₂‖) := by
          gcongr; linarith
      _ = 1 / 2 * ‖w₁ - w₂‖ := by
          have hexp_cancel : Real.exp (-2 * L * (x : ℝ)) * Real.exp (2 * L * (x : ℝ)) = 1 := by
            rw [← Real.exp_add, show -2 * L * (x : ℝ) + 2 * L * (x : ℝ) = 0 by ring,
              Real.exp_zero]
          calc Real.exp (-2 * L * (x : ℝ)) *
                  ((1 / 2) * Real.exp (2 * L * (x : ℝ)) * ‖w₁ - w₂‖)
              = (1 / 2) * (Real.exp (-2 * L * (x : ℝ)) * Real.exp (2 * L * (x : ℝ))) *
                  ‖w₁ - w₂‖ := by ring
            _ = 1 / 2 * ‖w₁ - w₂‖ := by rw [hexp_cancel, mul_one]
  let w := ContractingWith.fixedPoint 𝒯 h𝒯
  have hw_fix : 𝒯 w = w := ContractingWith.fixedPoint_isFixedPt h𝒯
  let v : ℝ → E := fun t ↦ Real.exp (2 * L * t) • raw w t
  have hv_eq : ∀ t : ℝ, v t = v₀ + ∫ s in (0 : ℝ)..t, F s (Real.exp (2 * L * s) • w (cl s)) :=
    fun t ↦ by
      dsimp only [v, raw]; rw [smul_smul, ← Real.exp_add,
        show 2 * L * t + -2 * L * t = 0 by ring, Real.exp_zero, one_smul]
  refine ⟨v, (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (hraw_cont w),
    by simp [hv_eq 0], fun t ht ↦ ?_⟩
  rw [hv_eq t]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hws : w (cl s) = raw w s := by
    have hcl_s : cl s = ⟨s, hs.1, hs.2.trans ht.2⟩ :=
      Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcl_s]
    exact congrArg (fun f : C(Set.Icc (0 : ℝ) T, E) ↦ f ⟨s, hs.1, hs.2.trans ht.2⟩) hw_fix.symm
  rw [hws]

/-! ### Global Existence, Solution Map, and Forward Flow -/

/-- Global existence of a `C([0, T], ℓ²)` solution to `IsPorousSolutionOn` when `0 < lam`. -/
theorem exists_isPorousSolutionOn {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} (v₀ : L2Z) {T : ℝ}
    (hT : 0 < T) (hζ : ContinuousOn ζ (Set.Icc 0 T)) :
    ∃ v : ℝ → L2Z, IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v := by
  obtain ⟨Z, hZ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ
  let Z₀ := max 0 Z
  have hZ₀ : 0 ≤ Z₀ := le_max_left _ _
  have hζ_bd : ∀ t ∈ Set.Icc 0 T, |ζ t| ≤ Z₀ := fun t ht ↦
    (Real.norm_eq_abs (ζ t) ▸ hZ_raw t ht).trans (le_max_right 0 Z)
  have hη_nn : 0 ≤ porousEta lam α g 0 ζ T :=
    porousEta_nonneg hlam α g (fun _ ↦ le_rfl) hT.le hζ
  have hint_abs_nn : 0 ≤ ∫ s in (0 : ℝ)..T, |ζ s| :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ abs_nonneg (ζ s)
  let B₀ : ℝ := Real.sqrt (‖v₀‖ ^ 2 * Real.exp (2 * |α| * ∫ s in (0 : ℝ)..T, |ζ s|) +
    porousEta lam α g 0 ζ T)
  have hB₀_sq : B₀ ^ 2 = ‖v₀‖ ^ 2 * Real.exp (2 * |α| * ∫ s in (0 : ℝ)..T, |ζ s|) +
      porousEta lam α g 0 ζ T := Real.sq_sqrt (by positivity)
  have hv₀_le_B₀ : ‖v₀‖ ≤ B₀ := by
    have hexp_ge : 1 ≤ Real.exp (2 * |α| * ∫ s in (0 : ℝ)..T, |ζ s|) :=
      Real.one_le_exp (by positivity)
    have hsq : ‖v₀‖ ^ 2 ≤ B₀ ^ 2 := by rw [hB₀_sq]; nlinarith [sq_nonneg ‖v₀‖]
    exact (Real.sqrt_sq (norm_nonneg v₀)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
  let Rstar : ℝ := B₀ + 1
  have hRstar_pos : 0 < Rstar := by dsimp only [Rstar, B₀]; positivity
  let L : ℝ := max 1 (2 * porousLipConst p c₁ lam α Z₀ Rstar)
  let F : ℝ → L2Z → L2Z := fun s u ↦
    porousDrift Φ hΦ lam α g (ζ (Set.projIcc 0 T hT.le s : ℝ)) (radialRetract Rstar u)
  have hF_cont : Continuous (fun q : ℝ × L2Z ↦ F q.1 q.2) := by
    have hret : Continuous (radialRetract Rstar) :=
      (LipschitzWith.of_dist_le_mul (K := 2) fun u v ↦ by
        simpa [dist_eq_norm] using norm_radialRetract_sub_le hRstar_pos u v).continuous
    exact ((continuous_porousDrift Φ hΦ lam α g).comp
      (((continuous_comp_projIcc hT.le hζ).comp continuous_fst).prodMk
        (hret.comp continuous_snd))).congr fun _ ↦ congrArg₂ (porousDrift Φ hΦ lam α g) rfl rfl
  have hF_lip : ∀ s u v, ‖F s u - F s v‖ ≤ L * ‖u - v‖ := fun s u v ↦ by
    have h1 := norm_porousDrift_sub_on_closedBall_le Φ hΦ lam α g
      (hζ_bd _ (Set.projIcc 0 T hT.le s).2)
      (by simpa using norm_radialRetract_le hRstar_pos u)
      (by simpa using norm_radialRetract_le hRstar_pos v)
    have h2 := mul_le_mul_of_nonneg_left (norm_radialRetract_sub_le hRstar_pos u v)
      (porousLipConst_nonneg hΦ.one_lt_p hΦ.c₁_pos lam α hZ₀ hRstar_pos.le)
    have h3 : (2 * porousLipConst p c₁ lam α Z₀ Rstar) * ‖u - v‖ ≤ L * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    calc ‖F s u - F s v‖
        ≤ porousLipConst p c₁ lam α Z₀ Rstar *
            ‖radialRetract Rstar u - radialRetract Rstar v‖ := h1
      _ ≤ porousLipConst p c₁ lam α Z₀ Rstar * (2 * ‖u - v‖) := h2
      _ = (2 * porousLipConst p c₁ lam α Z₀ Rstar) * ‖u - v‖ := by ring
      _ ≤ L * ‖u - v‖ := h3
  obtain ⟨v, hv_cont, hv0, hv_int⟩ := exists_global_lip_ode_on_Icc (E := L2Z) hT
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hF_cont hF_lip v₀
  have hv_le_Rstar : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ Rstar := by
    by_contra! hbad; rcases hbad with ⟨t_bad, ht_bad_mem, ht_bad_gt⟩
    let S : Set ℝ := {t ∈ Set.Icc 0 T | Rstar ≤ ‖v t‖}
    have hS_ne : S.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem := (isClosed_Icc.inter (isClosed_le continuous_const hv_cont.norm)).csInf_mem
      hS_ne hS_bdd
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
      · exfalso
        have ht0_ge : Rstar ≤ ‖v 0‖ := by simpa [← h0] using ht₁_mem.2
        rw [hv0] at ht0_ge
        dsimp only [Rstar] at ht0_ge
        linarith
      · exact hpos
    have ht₁_le : ‖v t₁‖ ≤ Rstar := by
      by_contra! hgt
      rcases Metric.eventually_nhds_iff.mp
        ((hv_cont.norm.continuousAt).eventually (Ioi_mem_nhds hgt)) with ⟨ε, hε_pos, hε⟩
      let s := t₁ - min (t₁ / 2) (ε / 2)
      have hs_lt : s < t₁ := sub_lt_self t₁ (lt_min (half_pos ht₁_pos) (half_pos hε_pos))
      have hs_dist : dist s t₁ < ε := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt),
          show -(s - t₁) = min (t₁ / 2) (ε / 2) by dsimp only [s]; ring]
        exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
      have hs_Icc : s ∈ Set.Icc 0 T :=
        ⟨by have := min_le_left (t₁ / 2) (ε / 2); dsimp only [s]; linarith,
         hs_lt.le.trans ht₁_mem.1.2⟩
      exact absurd (csInf_le hS_bdd ⟨hs_Icc, (hε hs_dist).le⟩) (not_le.mpr hs_lt)
    have h_on_t₁ : ∀ s ∈ Set.Icc 0 t₁, ‖v s‖ ≤ Rstar := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact ht₁_le
      · by_contra! hgt
        exact absurd (csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans ht₁_mem.1.2⟩, hgt.le⟩) (not_le.mpr hslt)
    have hsol_t₁ : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ t₁ v := by
      rw [isPorousSolutionOn_iff_integral Φ hΦ lam α g v₀ ht₁_pos
        (hζ.mono (Set.Icc_subset_Icc_right ht₁_mem.1.2))]
      refine ⟨hv_cont.continuousOn, fun t ht ↦ ?_⟩
      rw [hv_int t ⟨ht.1, ht.2.trans ht₁_mem.1.2⟩]
      refine congrArg (v₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le ht.1] at hs
      have hs_t₁ : s ∈ Set.Icc 0 t₁ := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [F]
      rw [Set.projIcc_of_mem hT.le ⟨hs.1, hs_t₁.2.trans ht₁_mem.1.2⟩,
        radialRetract_of_norm_le (h_on_t₁ s hs_t₁)]
    have hapriori := norm_sq_le_exp_mul_add_porousEta Φ hΦ hΦ.hasCond1_zero hlam α g ht₁_pos
      (hζ.mono (Set.Icc_subset_Icc_right ht₁_mem.1.2)) hsol_t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hint_mono := integral_nonneg_mono_Icc ht₁_mem.1 hζ.abs fun _ _ ↦ abs_nonneg _
    have heta_mono := porousEta_mono hlam α g (fun _ ↦ le_rfl) ht₁_pos.le ht₁_mem.1.2 hζ
    have hsq_le : ‖v t₁‖ ^ 2 ≤ B₀ ^ 2 := by
      rw [hB₀_sq]
      exact hapriori.trans (add_le_add (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint_mono (by positivity))) (sq_nonneg _))
        heta_mono)
    have hnorm_le_B₀ : ‖v t₁‖ ≤ B₀ := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
    have ht₁_ge : Rstar ≤ ‖v t₁‖ := ht₁_mem.2
    dsimp only [Rstar] at ht₁_ge
    linarith
  refine ⟨v,
    (isPorousSolutionOn_iff_integral Φ hΦ lam α g v₀ hT hζ v).mpr ⟨hv_cont.continuousOn, ?_⟩⟩
  intro t ht
  rw [hv_int t ht]
  refine congrArg (v₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [Set.uIcc_of_le ht.1] at hs
  have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  dsimp only [F]
  rw [Set.projIcc_of_mem hT.le hs_T, radialRetract_of_norm_le (hv_le_Rstar s hs_T)]

/-- Existence and pathwise uniqueness on `[0, T]` for `IsPorousSolutionOn` in `C(Set.Icc 0 T, L2Z)`.
-/
theorem existsUnique_porousSolutionMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {T : ℝ} (hT : 0 < T)
    (ζ : C(Set.Icc 0 T, ℝ)) (v₀ : L2Z) :
    ∃! w : C(Set.Icc 0 T, L2Z),
      IsPorousSolutionOn Φ hΦ lam α g
        (Set.IccExtend hT.le ζ) v₀ T (Set.IccExtend hT.le w) := by
  let ζ_ext : ℝ → ℝ := Set.IccExtend hT.le ζ
  have hζ_cont : Continuous ζ_ext := ζ.continuous.Icc_extend'
  obtain ⟨v, hv⟩ := exists_isPorousSolutionOn Φ hΦ hlam α g v₀ hT hζ_cont.continuousOn
  have hv' : ContinuousOn v (Set.Icc 0 T) ∧ v 0 = v₀ ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt v (porousDrift Φ hΦ lam α g (ζ_ext t) (v t)) (Set.Icc 0 T) t :=
    (isPorousSolutionOn_iff Φ hΦ lam α g ζ_ext v₀ T v).mp hv
  rcases hv' with ⟨hv_cont, hv0, hv_deriv⟩
  let w : C(Set.Icc 0 T, L2Z) :=
    ⟨fun x ↦ v x, hv_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  have heq : ∀ s ∈ Set.Icc 0 T, Set.IccExtend hT.le w s = v s :=
    fun s hs ↦ by rw [Set.IccExtend_of_mem hT.le w hs]; rfl
  have hw_sol : IsPorousSolutionOn Φ hΦ lam α g ζ_ext v₀ T (Set.IccExtend hT.le w) := by
    rw [isPorousSolutionOn_iff]
    refine ⟨w.continuous.Icc_extend'.continuousOn,
      by rw [heq 0 ⟨le_rfl, hT.le⟩, hv0], fun t ht ↦ ?_⟩
    rw [heq t ht]
    exact (hv_deriv t ht).congr (fun s hs ↦ heq s hs) (heq t ht)
  refine ⟨w, hw_sol, fun w' hw' ↦ ?_⟩
  ext x i
  have huniq := isPorousSolutionOn_unique Φ hΦ lam α g hT hζ_cont.continuousOn hw' hw_sol x.1 x.2
  simpa [Set.IccExtend_val] using congrArg (fun u : L2Z ↦ u i) huniq

/-- Solution operator `(ζ, v₀) ↦ v ∈ C(Set.Icc 0 T, L2Z)` for the lattice porous media ODE. -/
def porousSolutionMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) {T : ℝ} (hT : 0 < T)
    (ζ : C(Set.Icc 0 T, ℝ)) (v₀ : L2Z) : C(Set.Icc 0 T, L2Z) :=
  Classical.choose (existsUnique_porousSolutionMap Φ hΦ hlam α g hT ζ v₀)

theorem porousSolutionMap_def {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) {T : ℝ} (hT : 0 < T) :
    porousSolutionMap Φ hΦ lam α hlam g hT = fun ζ v₀ ↦
      Classical.choose (existsUnique_porousSolutionMap Φ hΦ hlam α g hT ζ v₀) := by
  rfl

/-- Extending `porousSolutionMap` by `Set.IccExtend` satisfies `IsPorousSolutionOn` for any
`ζ_raw` agreeing with `ζ` on `Set.Icc 0 T`. -/
theorem isPorousSolutionOn_porousSolutionMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) {T : ℝ} (hT : 0 < T)
    (ζ : C(Set.Icc 0 T, ℝ)) (v₀ : L2Z) {ζ_raw : ℝ → ℝ}
    (hζ_eq : ∀ x : Set.Icc 0 T, ζ_raw x = ζ x) :
    IsPorousSolutionOn Φ hΦ lam α g ζ_raw v₀ T
      (Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀)) := by
  have hspec := (isPorousSolutionOn_iff Φ hΦ lam α g (Set.IccExtend hT.le ζ) v₀ T
    (Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀))).mp
    (Classical.choose_spec (existsUnique_porousSolutionMap Φ hΦ hlam α g hT ζ v₀)).1
  rw [isPorousSolutionOn_iff]
  refine ⟨hspec.1, hspec.2.1, fun t ht ↦ ?_⟩
  have hzt : Set.IccExtend hT.le ζ t = ζ_raw t := by
    rw [Set.IccExtend_of_mem hT.le ζ ht, hζ_eq ⟨t, ht⟩]
  have hd := hspec.2.2 t ht
  rwa [hzt] at hd

/-- Any `IsPorousSolutionOn` trajectory coincides with `porousSolutionMap` on `Set.Icc 0 T`. -/
theorem eq_porousSolutionMap_of_isPorousSolutionOn {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) {T : ℝ} (hT : 0 < T)
    {ζ_raw : ℝ → ℝ} (hζ : ContinuousOn ζ_raw (Set.Icc 0 T)) {v₀ : L2Z} {v : ℝ → L2Z}
    (hv : IsPorousSolutionOn Φ hΦ lam α g ζ_raw v₀ T v) (x : Set.Icc 0 T) :
    v x = porousSolutionMap Φ hΦ lam α hlam g hT
      ⟨fun y ↦ ζ_raw y, hζ.comp_continuous continuous_subtype_val Subtype.prop⟩ v₀ x := by
  let ζC : C(Set.Icc 0 T, ℝ) :=
    ⟨fun y ↦ ζ_raw y, hζ.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hsol := isPorousSolutionOn_porousSolutionMap Φ hΦ lam α hlam g hT ζC v₀ (fun _ ↦ rfl)
  simpa [Set.IccExtend_val] using isPorousSolutionOn_unique Φ hΦ lam α g hT hζ hv hsol x.1 x.2

/-- Joint continuity of `(ζ, v₀) ↦ porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀` on
`C(Set.Icc 0 T, ℝ) × L2Z`. -/
theorem continuous_porousSolutionMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) {T : ℝ} (hT : 0 < T) :
    Continuous (fun q : C(Set.Icc 0 T, ℝ) × L2Z ↦
      porousSolutionMap Φ hΦ lam α hlam g hT q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨ζ₀, u₀⟩
  let Z : ℝ := ‖ζ₀‖ + 1; let B : ℝ := ‖u₀‖ + 1
  have hZ_pos : 0 < Z := by dsimp only [Z]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let C_f : ℝ := 8 * ‖g‖ ^ 2 / lam
  let R : ℝ := Real.sqrt (B ^ 2 * Real.exp (2 * |α| * (T * Z)) + C_f *
    (Real.exp (2 * |α| * (T * Z)) * (T * Real.exp (2 * |α| * Z + lam * T + 2 * |α| * (T * Z)))))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have h_ball : ∀ (ζ : C(Set.Icc 0 T, ℝ)) (v₀ : L2Z), ‖ζ - ζ₀‖ ≤ 1 → ‖v₀ - u₀‖ ≤ 1 →
      ∀ x : Set.Icc 0 T, ‖porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀ x‖ ≤ R := by
    intro ζ v₀ hζ_near hv₀_near x
    have hζ_norm : ‖ζ‖ ≤ Z := by have := norm_sub_norm_le ζ ζ₀; dsimp only [Z]; linarith
    have hv₀_norm : ‖v₀‖ ≤ B := by have := norm_sub_norm_le v₀ u₀; dsimp only [B]; linarith
    let ζ_ext : ℝ → ℝ := Set.IccExtend hT.le ζ
    let V : ℝ → L2Z := Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀)
    have hζ_cont : ContinuousOn ζ_ext (Set.Icc 0 T) := ζ.continuous.Icc_extend'.continuousOn
    have hsol : IsPorousSolutionOn Φ hΦ lam α g ζ_ext v₀ T V :=
      isPorousSolutionOn_porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀
        fun y ↦ Set.IccExtend_val hT.le ζ y
    have hbd := norm_sq_le_exp_mul_add_porousEta Φ hΦ hΦ.hasCond1_zero hlam α g hT hζ_cont hsol x.2
    rw [show V x.1 = porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀ x from
      Set.IccExtend_val hT.le _ x] at hbd
    have hζ_abs : ∀ s ∈ Set.Icc 0 T, |ζ_ext s| ≤ Z := fun s _ ↦
      (Real.norm_eq_abs _ ▸ ζ.norm_coe_le_norm _).trans hζ_norm
    have hint_Z : (∫ s in (0 : ℝ)..T, |ζ_ext s|) ≤ T * Z := by
      have hm := intervalIntegral.integral_mono_on hT.le
        (hζ_cont.abs.intervalIntegrable_of_Icc hT.le)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        fun s hs ↦ hζ_abs s hs
      simpa using hm
    have habs_int : ∀ {u : ℝ}, u ∈ Set.Icc 0 T → |∫ s in (0 : ℝ)..u, ζ_ext s| ≤ T * Z :=
      fun hu ↦ abs_integral_le_mul_of_le hu hZ_pos.le hζ_cont hζ_abs
    have heta_le : porousEta lam α g 0 ζ_ext T ≤ C_f * (Real.exp (2 * |α| * (T * Z)) *
        (T * Real.exp (2 * |α| * Z + lam * T + 2 * |α| * (T * Z)))) := by
      rw [porousEta_apply]; simp only [Pi.zero_apply, tsum_zero, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left
        (csSup_le ⟨0, 0, ⟨le_rfl, hT.le⟩, by simp⟩ ?_) (by positivity)
      rintro _ ⟨t, ht, rfl⟩
      have he1 : Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ_ext s) ≤
          Real.exp (2 * |α| * (T * Z)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -lam * t ≤ 0 := by nlinarith [ht.1]
        have h2 : 2 * α * ∫ s in (0 : ℝ)..t, ζ_ext s ≤ 2 * |α| * (T * Z) :=
          (le_abs_self _).trans ((by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two] :
            |2 * α * ∫ s in (0 : ℝ)..t, ζ_ext s| =
              2 * |α| * |∫ s in (0 : ℝ)..t, ζ_ext s|).trans_le
            (mul_le_mul_of_nonneg_left (habs_int ht) (by positivity)))
        linarith
      have h_int_cont : ContinuousOn (fun s ↦ Real.exp (-2 * α * ζ_ext s + lam * s -
          2 * α * ∫ r in (0 : ℝ)..s, ζ_ext r)) (Set.Icc 0 t) :=
        (Real.continuous_exp.comp (((continuous_const.mul ζ.continuous.Icc_extend').add
          (continuous_const.mul continuous_id)).sub (continuous_const.mul
          (continuous_iff_continuousAt.mpr fun s ↦
            ((ζ.continuous.Icc_extend'.integral_hasStrictDerivAt
              0 s).hasDerivAt).continuousAt)))).continuousOn
      have hm := intervalIntegral.integral_mono_on ht.1
        (h_int_cont.intervalIntegrable_of_Icc ht.1)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        fun s hs ↦ Real.exp_le_exp.mpr (by
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hz1 : -2 * α * ζ_ext s ≤ 2 * |α| * Z := (le_abs_self _).trans
            ((by rw [show -2 * α * ζ_ext s = -(2 * α) * ζ_ext s by ring, abs_mul, abs_neg,
                abs_mul, abs_of_pos zero_lt_two] :
              |-2 * α * ζ_ext s| = 2 * |α| * |ζ_ext s|).trans_le
              (mul_le_mul_of_nonneg_left (hζ_abs s hsT) (by positivity)))
          have hz2 : lam * s ≤ lam * T := mul_le_mul_of_nonneg_left hsT.2 hlam.le
          have hz3 : -(2 * α * ∫ r in (0 : ℝ)..s, ζ_ext r) ≤ 2 * |α| * (T * Z) :=
            (le_abs_self _).trans ((by rw [abs_neg, abs_mul, abs_mul, abs_of_pos zero_lt_two] :
              |-(2 * α * ∫ r in (0 : ℝ)..s, ζ_ext r)| =
                2 * |α| * |∫ r in (0 : ℝ)..s, ζ_ext r|).trans_le
              (mul_le_mul_of_nonneg_left (habs_int hsT) (by positivity)))
          change -2 * α * ζ_ext s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ_ext r ≤
            2 * |α| * Z + lam * T + 2 * |α| * (T * Z)
          linarith)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact mul_le_mul he1 (hm.trans (mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos _).le))
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
    have hsq_R : ‖porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀ x‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact hbd.trans (add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv₀_norm 2)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint_Z (by positivity)))
        (Real.exp_pos _).le (sq_nonneg _)) heta_le)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_R).trans_eq (Real.sqrt_sq hR_nn))
  obtain ⟨K, C, hK_pos, hC_nn, hpert⟩ := norm_sub_sq_le_gronwall_perturbation Φ hΦ lam α g hT
    hZ_pos.le hR_nn
  let M : ℝ := Real.exp (K * T) + C * (Real.exp (K * T) / K) + 1
  have hM1_nn : 0 ≤ M - 1 := by
    change 0 ≤ Real.exp (K * T) + C * (Real.exp (K * T) / K) + 1 - 1
    have hCdiv := mul_nonneg hC_nn (div_nonneg (Real.exp_pos (K * T)).le hK_pos.le)
    linarith [Real.exp_pos (K * T)]
  have hM_pos : 0 < M := by linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / Real.sqrt M), lt_min zero_lt_one (div_pos hε (Real.sqrt_pos.mpr hM_pos)), ?_⟩
  rintro ⟨ζ, v₀⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  rcases hdist with ⟨hdζ, hdv₀⟩
  rw [dist_eq_norm] at hdζ hdv₀ ⊢
  let ζ_ext : ℝ → ℝ := Set.IccExtend hT.le ζ
  let ζ₀_ext : ℝ → ℝ := Set.IccExtend hT.le ζ₀
  let V₁ : ℝ → L2Z := Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀)
  let V₀ : ℝ → L2Z := Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζ₀ u₀)
  have hsol₁ := isPorousSolutionOn_porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀
    fun y ↦ Set.IccExtend_val hT.le ζ y
  have hsol₀ := isPorousSolutionOn_porousSolutionMap Φ hΦ lam α hlam g hT ζ₀ u₀
    fun y ↦ Set.IccExtend_val hT.le ζ₀ y
  have hζ_Z : ∀ s ∈ Set.Icc 0 T, |ζ_ext s| ≤ Z := fun s hs ↦ by
    dsimp only [ζ_ext]; rw [Set.IccExtend_of_mem hT.le ζ hs]
    exact (Real.norm_eq_abs _ ▸ ζ.norm_coe_le_norm _).trans
      (by have := norm_sub_norm_le ζ ζ₀; dsimp only [Z]; linarith [hdζ.le.trans (min_le_left _ _)])
  have hζ₀_Z : ∀ s ∈ Set.Icc 0 T, |ζ₀_ext s| ≤ Z := fun s hs ↦ by
    dsimp only [ζ₀_ext]; rw [Set.IccExtend_of_mem hT.le ζ₀ hs]
    exact (Real.norm_eq_abs _ ▸ ζ₀.norm_coe_le_norm _).trans (by dsimp only [Z]; linarith)
  have hbd₁ : ∀ s ∈ Set.Icc 0 T, ‖V₁ s‖ ≤ R := fun s hs ↦ by
    dsimp only [V₁]; rw [Set.IccExtend_of_mem hT.le _ hs]
    exact h_ball ζ v₀ (hdζ.le.trans (min_le_left _ _)) (hdv₀.le.trans (min_le_left _ _)) ⟨s, hs⟩
  have hbd₀ : ∀ s ∈ Set.Icc 0 T, ‖V₀ s‖ ≤ R := fun s hs ↦ by
    dsimp only [V₀]; rw [Set.IccExtend_of_mem hT.le _ hs]
    exact h_ball ζ₀ u₀ (by simp) (by simp) ⟨s, hs⟩
  have hζ_diff : ∀ s ∈ Set.Icc 0 T, |ζ_ext s - ζ₀_ext s| ≤ ‖ζ - ζ₀‖ := fun s hs ↦ by
    dsimp only [ζ_ext, ζ₀_ext]
    rw [Set.IccExtend_of_mem hT.le ζ hs, Set.IccExtend_of_mem hT.le ζ₀ hs]
    exact Real.norm_eq_abs _ ▸ (ζ - ζ₀).norm_coe_le_norm ⟨s, hs⟩
  let r : ℝ := max ‖ζ - ζ₀‖ ‖v₀ - u₀‖
  have hr_lt : r < ε / Real.sqrt M :=
    max_lt (hdζ.trans_le (min_le_right _ _)) (hdv₀.trans_le (min_le_right _ _))
  have hr_nn : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hsup : ‖porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀ -
        porousSolutionMap Φ hΦ lam α hlam g hT ζ₀ u₀‖ ≤ Real.sqrt (M - 1) * r := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hgr_T := hpert hζ_Z hζ₀_Z hsol₁ hsol₀ hbd₁ hbd₀ hζ_diff (norm_nonneg _) x.1 x.2
    have hVx : ‖V₁ x.1 - V₀ x.1‖ ^ 2 = ‖(porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀ -
        porousSolutionMap Φ hΦ lam α hlam g hT ζ₀ u₀) x‖ ^ 2 := by
      simp [V₁, V₀, Set.IccExtend_val]
    rw [hVx, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgr_T
    have hr1 : ‖v₀ - u₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
    have hr2 : ‖ζ - ζ₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
    have ht1 : ‖v₀ - u₀‖ ^ 2 * Real.exp (K * T) ≤ Real.exp (K * T) * r ^ 2 := by
      nlinarith [Real.exp_pos (K * T)]
    have ht2 : C * ‖ζ - ζ₀‖ ^ 2 / K * (Real.exp (K * T) - 1) ≤
        C * (Real.exp (K * T) / K) * r ^ 2 := by
      have h0 : 0 ≤ Real.exp (K * T) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le hT.le))
      have h1 := mul_le_mul_of_nonneg_left hr2 (div_nonneg hC_nn hK_pos.le)
      calc C * ‖ζ - ζ₀‖ ^ 2 / K * (Real.exp (K * T) - 1)
          = (C / K) * ‖ζ - ζ₀‖ ^ 2 * (Real.exp (K * T) - 1) := by ring
        _ ≤ (C / K) * r ^ 2 * Real.exp (K * T) :=
            (mul_le_mul_of_nonneg_right h1 h0).trans
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = C * (Real.exp (K * T) / K) * r ^ 2 := by ring
    have hsq : ‖(porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀ -
          porousSolutionMap Φ hΦ lam α hlam g hT ζ₀ u₀) x‖ ^ 2 ≤ (M - 1) * r ^ 2 :=
      hgr_T.trans (by dsimp only [M]; linarith)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul hM1_nn, Real.sqrt_sq hr_nn]))
  exact hsup.trans_lt ((mul_le_mul_of_nonneg_left hr_lt.le (Real.sqrt_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hM1_nn (by linarith))
      (div_pos hε (Real.sqrt_pos.mpr hM_pos))).trans_eq
      (mul_div_cancel₀ ε (Real.sqrt_pos.mpr hM_pos).ne')))

/-- Continuity of `v₀ ↦ porousSolutionMap Φ hΦ lam α hlam g hT ζ v₀` in `C(Set.Icc 0 T, L2Z)`. -/
theorem continuous_porousSolutionMap_right {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) {T : ℝ} (hT : 0 < T) (ζ : C(Set.Icc 0 T, ℝ)) :
    Continuous (porousSolutionMap Φ hΦ lam α hlam g hT ζ) :=
  (continuous_porousSolutionMap Φ hΦ lam α hlam g hT).comp (continuous_const.prodMk continuous_id)

/-- Global forward porous-medium flow `porousFlow ... v₀ t : L2Z` for `t : ℝ≥0`. -/
def porousFlow {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ)
    (v₀ : L2Z) (t : ℝ≥0) : L2Z :=
  if ht : (0 : ℝ) < (t : ℝ) then
    porousSolutionMap Φ hΦ lam α hlam g ht
      ⟨fun x ↦ ζ x, hζ.comp continuous_subtype_val⟩ v₀ ⟨t, ht.le, le_rfl⟩
  else v₀

theorem porousFlow_def {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ) :
    porousFlow Φ hΦ lam α hlam g ζ hζ = fun v₀ (t : ℝ≥0) ↦
      if ht : (0 : ℝ) < (t : ℝ) then
        porousSolutionMap Φ hΦ lam α hlam g ht
          ⟨fun x ↦ ζ x, hζ.comp continuous_subtype_val⟩ v₀ ⟨t, ht.le, le_rfl⟩
      else v₀ := by
  rfl

@[simp, grind =]
theorem porousFlow_zero {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ) (v₀ : L2Z) :
    porousFlow Φ hΦ lam α hlam g ζ hζ v₀ 0 = v₀ := by
  simp [porousFlow]

/-- Consistency of `porousFlow` with `porousSolutionMap` on any horizon `0 < T`. -/
theorem porousFlow_eq_porousSolutionMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ) (v₀ : L2Z)
    {T : ℝ} (hT : 0 < T) (t : ℝ≥0) (htT : (t : ℝ) ≤ T) :
    porousFlow Φ hΦ lam α hlam g ζ hζ v₀ t =
      porousSolutionMap Φ hΦ lam α hlam g hT
        ⟨fun x ↦ ζ x, hζ.comp continuous_subtype_val⟩ v₀ ⟨t, t.2, htT⟩ := by
  let ζT : C(Set.Icc 0 T, ℝ) := ⟨fun x ↦ ζ x, hζ.comp continuous_subtype_val⟩
  have hsolT := isPorousSolutionOn_porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀ (fun _ ↦ rfl)
  rw [porousFlow]
  split_ifs with ht
  · have hsol_t := hsolT.mono htT
    have heq := eq_porousSolutionMap_of_isPorousSolutionOn Φ hΦ lam α hlam g ht
      hζ.continuousOn hsol_t ⟨t, ht.le, le_rfl⟩
    have hleft :
        Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀) (t : ℝ) =
          porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀ ⟨t, t.2, htT⟩ :=
      Set.IccExtend_of_mem hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀) ⟨t.2, htT⟩
    rw [hleft] at heq
    exact heq.symm
  · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.2)
    subst ht0
    have h0 := (isPorousSolutionOn_iff Φ hΦ lam α g ζ v₀ T
      (Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀))).mp hsolT
    simpa [Set.IccExtend_of_mem hT.le _ ⟨le_rfl, hT.le⟩] using h0.2.1.symm

/-- On every interval `Set.Icc 0 T` (`0 < T`), `t ↦ porousFlow ... t.toNNReal` solves
`IsPorousSolutionOn`. -/
theorem isPorousSolutionOn_porousFlow {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ) (v₀ : L2Z)
    {T : ℝ} (hT : 0 < T) :
    IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T
      (fun t ↦ porousFlow Φ hΦ lam α hlam g ζ hζ v₀ t.toNNReal) := by
  let ζT : C(Set.Icc 0 T, ℝ) := ⟨fun x ↦ ζ x, hζ.comp continuous_subtype_val⟩
  let V : ℝ → L2Z := Set.IccExtend hT.le (porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀)
  have hsolV :=
    (isPorousSolutionOn_iff Φ hΦ lam α g ζ v₀ T V).mp
      (isPorousSolutionOn_porousSolutionMap Φ hΦ lam α hlam g hT ζT v₀ (fun _ ↦ rfl))
  have heq : ∀ s ∈ Set.Icc 0 T, porousFlow Φ hΦ lam α hlam g ζ hζ v₀ s.toNNReal = V s := by
    intro s hs
    have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have h1 := porousFlow_eq_porousSolutionMap Φ hΦ lam α hlam g ζ hζ v₀ hT s.toNNReal
      (hs_nn.trans_le hs.2)
    rw [h1]
    dsimp only [V]
    rw [Set.IccExtend_of_mem hT.le _ hs]
    congr 1; exact Subtype.ext hs_nn
  rw [isPorousSolutionOn_iff]
  refine ⟨hsolV.1.congr heq, ?_, fun t ht ↦ ?_⟩
  · rw [Real.toNNReal_zero, porousFlow_zero]
  · rw [heq t ht]
    exact (hsolV.2.2 t ht).congr heq (heq t ht)

/-- Continuity of `v₀ ↦ porousFlow Φ hΦ lam α hlam g ζ hζ v₀ t` for each `t : ℝ≥0`. -/
theorem continuous_porousFlow_right {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ) (t : ℝ≥0) :
    Continuous (fun v₀ ↦ porousFlow Φ hΦ lam α hlam g ζ hζ v₀ t) := by
  have hT : 0 < (t : ℝ) + 1 := by positivity
  have heq : (fun v₀ ↦ porousFlow Φ hΦ lam α hlam g ζ hζ v₀ t) =
      fun v₀ ↦ (porousSolutionMap Φ hΦ lam α hlam g hT
        ⟨fun x ↦ ζ x, hζ.comp continuous_subtype_val⟩ v₀) ⟨t, t.2, by linarith⟩ :=
    funext fun v₀ ↦ porousFlow_eq_porousSolutionMap Φ hΦ lam α hlam g ζ hζ v₀ hT t (by linarith)
  rw [heq]
  exact (continuous_eval_const _).comp (continuous_porousSolutionMap_right Φ hΦ lam α hlam g hT _)

/-- Non-autonomous translation cocycle property of `porousFlow`. -/
theorem porousFlow_add {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (hlam : 0 < lam) (g : L2Z) (ζ : ℝ → ℝ) (hζ : Continuous ζ)
    (v₀ : L2Z) (s t : ℝ≥0) :
    porousFlow Φ hΦ lam α hlam g ζ hζ v₀ (s + t) =
      porousFlow Φ hΦ lam α hlam g (fun r ↦ ζ ((s : ℝ) + r))
        (hζ.comp (continuous_const.add continuous_id))
        (porousFlow Φ hΦ lam α hlam g ζ hζ v₀ s) t := by
  by_cases ht : (0 : ℝ) < (t : ℝ)
  · have hst_pos : (0 : ℝ) < ((s + t : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add]; exact add_pos_of_nonneg_of_pos s.2 ht
    let V : ℝ → L2Z := fun u ↦ porousFlow Φ hΦ lam α hlam g ζ hζ v₀ u.toNNReal
    have hsol_st := isPorousSolutionOn_porousFlow Φ hΦ lam α hlam g ζ hζ v₀ hst_pos
    have hint_st := (isPorousSolutionOn_iff_integral Φ hΦ lam α g v₀ hst_pos
      hζ.continuousOn V).mp hsol_st
    let W : ℝ → L2Z := fun r ↦ V ((s : ℝ) + r)
    have hmap_Icc : Set.MapsTo (fun r ↦ (s : ℝ) + r) (Set.Icc 0 (t : ℝ))
        (Set.Icc 0 ((s + t : ℝ≥0) : ℝ)) := fun r hr ↦ by
      rw [NNReal.coe_add]; exact ⟨add_nonneg s.2 hr.1, add_le_add_right hr.2 (s : ℝ)⟩
    have hsol_W : IsPorousSolutionOn Φ hΦ lam α g (fun r ↦ ζ ((s : ℝ) + r))
        (porousFlow Φ hΦ lam α hlam g ζ hζ v₀ s) (t : ℝ) W := by
      have hζs_cont : Continuous (fun r : ℝ ↦ ζ ((s : ℝ) + r)) :=
        hζ.comp (continuous_const.add continuous_id)
      rw [isPorousSolutionOn_iff_integral Φ hΦ lam α g _ ht hζs_cont.continuousOn]
      refine ⟨hint_st.1.comp (continuous_const.add continuous_id).continuousOn hmap_Icc,
        fun r hr ↦ ?_⟩
      have hsr_mem : (s : ℝ) + r ∈ Set.Icc 0 ((s + t : ℝ≥0) : ℝ) := hmap_Icc hr
      have hs_mem : (s : ℝ) ∈ Set.Icc 0 ((s + t : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_add]; exact ⟨s.2, le_add_of_nonneg_right ht.le⟩
      have hF_cont := continuousOn_porousDrift_comp Φ hΦ lam α g hζ.continuousOn hint_st.1
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((hF_cont.mono (Set.Icc_subset_Icc_right hs_mem.2)).intervalIntegrable_of_Icc s.2)
        ((hF_cont.mono (Set.Icc_subset_Icc s.2 hsr_mem.2)).intervalIntegrable_of_Icc
          (le_add_of_nonneg_right hr.1))
      have hshift : (∫ u in (0 : ℝ)..r, porousDrift Φ hΦ lam α g (ζ ((s : ℝ) + u)) (W u)) =
          ∫ u in (s : ℝ)..((s : ℝ) + r), porousDrift Φ hΦ lam α g (ζ u) (V u) := by
        simpa [W, add_zero] using intervalIntegral.integral_comp_add_left
          (fun u ↦ porousDrift Φ hΦ lam α g (ζ u) (V u)) (s : ℝ) (a := 0) (b := r)
      have hVs : V (s : ℝ) = porousFlow Φ hΦ lam α hlam g ζ hζ v₀ s := by simp [V]
      have hW_sr : W r = v₀ + ∫ u in (0 : ℝ)..((s : ℝ) + r),
          porousDrift Φ hΦ lam α g (ζ u) (V u) := hint_st.2 ((s : ℝ) + r) hsr_mem
      have hV_s : V (s : ℝ) = v₀ + ∫ u in (0 : ℝ)..(s : ℝ),
          porousDrift Φ hΦ lam α g (ζ u) (V u) := hint_st.2 (s : ℝ) hs_mem
      have hadj' :
          (∫ u in (0 : ℝ)..((s : ℝ) + r), porousDrift Φ hΦ lam α g (ζ u) (V u)) =
            (∫ u in (0 : ℝ)..(s : ℝ), porousDrift Φ hΦ lam α g (ζ u) (V u)) +
              ∫ u in (s : ℝ)..((s : ℝ) + r), porousDrift Φ hΦ lam α g (ζ u) (V u) :=
        hadj.symm
      rw [hW_sr, hadj', ← add_assoc, ← hV_s, hVs, hshift]
    have hsol_rhs := isPorousSolutionOn_porousFlow Φ hΦ lam α hlam g (fun r ↦ ζ ((s : ℝ) + r))
      (hζ.comp (continuous_const.add continuous_id)) (porousFlow Φ hΦ lam α hlam g ζ hζ v₀ s) ht
    have huniq := isPorousSolutionOn_unique Φ hΦ lam α g ht
      (hζ.comp (continuous_const.add continuous_id)).continuousOn hsol_W hsol_rhs (t : ℝ)
      ⟨ht.le, le_rfl⟩
    have hWt : W (t : ℝ) = porousFlow Φ hΦ lam α hlam g ζ hζ v₀ (s + t) := by
      dsimp only [W, V]
      rw [← NNReal.coe_add, Real.toNNReal_coe]
    simpa [hWt] using huniq
  · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.2)
    subst ht0
    simp

/-! ### Formalization Notes Counterexamples -/

section Errata

/-- Counterexample refuting Eq. (3.9) when `α_i > 0` varies across lattice sites `i ∈ ℤ`:
for `Φ = powSign 2`, `z = 1`, `α_0 = Real.log 2 > 0`, `α_i = Real.log 8 > 0` (`i ≠ 0`), and
`v = 2 e_0 + e_1 ∈ L2Z`, the inner product `⟪(e^{-α_i z}) A(Φ(e^{α_i z} v)), v⟫` equals
`(1 / 2) * (-32) * 2 + (1 / 8) * 112 * 1 = -18 < 0`, violating the monotonicity lower bound `≥ 0`
(`a ≡ 0`) of Eq. (3.9). -/
theorem errata_site_varying_alpha_est11 :
    ∃ (αseq : ℤ → ℝ) (hbd_neg : ∃ C : ℝ, ∀ i, |Real.exp (-αseq i)| ≤ C)
      (hbd_pos : ∃ C : ℝ, ∀ i, |Real.exp (αseq i)| ≤ C) (v : L2Z),
      (∀ i : ℤ, 0 < αseq i) ∧
        ⟪cutoffMul (fun i ↦ Real.exp (-αseq i)) hbd_neg
            (opA (phiMap (powSign 2) (hasCond0_powSign (by norm_num : (1 : ℝ) < 2))
              (cutoffMul (fun i ↦ Real.exp (αseq i)) hbd_pos v))), v⟫_ℝ < 0 := by
  let αseq : ℤ → ℝ := fun i ↦ if i = 0 then Real.log 2 else Real.log 8
  have hα_pos : ∀ i : ℤ, 0 < αseq i := fun i ↦ by
    dsimp only [αseq]
    split_ifs <;> exact Real.log_pos (by norm_num)
  have hexp_pos : ∀ i : ℤ, Real.exp (αseq i) = if i = 0 then 2 else 8 := fun i ↦ by
    dsimp only [αseq]
    split_ifs <;> rw [Real.exp_log (by norm_num)]
  have hexp_neg : ∀ i : ℤ, Real.exp (-αseq i) = if i = 0 then 1 / 2 else 1 / 8 := fun i ↦ by
    rw [Real.exp_neg, hexp_pos i]
    split_ifs <;> norm_num
  have hbd_neg : ∃ C : ℝ, ∀ i, |Real.exp (-αseq i)| ≤ C := ⟨1, fun i ↦ by
    rw [hexp_neg i]; split_ifs <;> norm_num⟩
  have hbd_pos : ∃ C : ℝ, ∀ i, |Real.exp (αseq i)| ≤ C := ⟨8, fun i ↦ by
    rw [hexp_pos i]; split_ifs <;> norm_num⟩
  let v : L2Z := (2 : ℝ) • lp.single 2 (0 : ℤ) (1 : ℝ) + lp.single 2 (1 : ℤ) (1 : ℝ)
  refine ⟨αseq, hbd_neg, hbd_pos, v, hα_pos, ?_⟩
  have hv_apply : ∀ i : ℤ, v i = (if i = 0 then 2 else 0) + (if i = 1 then 1 else 0) := fun i ↦ by
    dsimp only [v]
    rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, lp.single_apply]
    simp [Pi.single_apply]
  let lhsVec : L2Z := cutoffMul (fun i ↦ Real.exp (-αseq i)) hbd_neg
    (opA (phiMap (powSign 2) (hasCond0_powSign (by norm_num : (1 : ℝ) < 2))
      (cutoffMul (fun i ↦ Real.exp (αseq i)) hbd_pos v)))
  rw [inner_eq_tsum]
  have hsupp : ∀ i : ℤ, i ∉ ({0, 1} : Finset ℤ) → lhsVec i * v i = 0 := fun i hi ↦ by
    have h0 : i ≠ 0 := fun h ↦ hi (by simp [h])
    have h1 : i ≠ 1 := fun h ↦ hi (by simp [h])
    rw [hv_apply i]
    simp [h0, h1]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  have hps : ∀ x : ℝ, powSign 2 x = |x| * x := fun x ↦ by
    rw [powSign_apply, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  change lhsVec 0 * v 0 + lhsVec 1 * v 1 < 0
  have hlhs_apply : ∀ i : ℤ, lhsVec i =
      Real.exp (-αseq i) * (-powSign 2 (Real.exp (αseq (i - 1)) * v (i - 1)) +
        2 * powSign 2 (Real.exp (αseq i) * v i) -
        powSign 2 (Real.exp (αseq (i + 1)) * v (i + 1))) := fun i ↦ by
    simp [lhsVec, cutoffMul_apply, opA_apply, phiMap_apply]
  rw [hlhs_apply 0, hlhs_apply 1]
  simp only [hexp_neg, hexp_pos, hv_apply, hps]
  norm_num [show (0 : ℤ) - 1 = -1 by decide, show (0 : ℤ) + 1 = 1 by decide,
    show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) + 1 = 2 by decide]

/-- Counterexample refuting the literal unshifted `e^{-λ s}` dissipation display in
Eqs. (3.11), (4.1), and (4.9): for `Φ = powSign 2`, `λ = 1`, `α = 1`,
`g = 0`, `a = 0`, `ζ = 0`, horizon `T = 7`, and initial state `v₀ = e_0` (`‖v₀‖ = 1`), the unique
solution `v` of `IsPorousSolutionOn` on `[0, 7]` violates
`‖v 7‖^2 + ∫_0^7 e^{-s} ‖v s‖^2 + 2 ∫_0^7 e^{-s} ‖v s‖_3^3 ≤ e^{-7} ‖v₀‖^2`. -/
theorem errata_literal_auxi_est_false :
    let hΦ := hasCond0_powSign (by norm_num : (1 : ℝ) < 2)
    ∃ v : ℝ → L2Z,
      IsPorousSolutionOn (powSign 2) hΦ 1 1 0 (fun _ ↦ 0) (lp.single 2 (0 : ℤ) (1 : ℝ)) 7 v ∧
        ¬ (‖v 7‖ ^ 2 + (∫ s in (0 : ℝ)..7, Real.exp (-s) * ‖v s‖ ^ 2) +
            2 * (∫ s in (0 : ℝ)..7, Real.exp (-s) * ∑' i : ℤ, |v s i| ^ ((2 : ℝ) + 1)) ≤
          Real.exp (-7) * ‖(lp.single 2 (0 : ℤ) (1 : ℝ) : L2Z)‖ ^ 2) := by
  intro hΦ
  let v₀ : L2Z := lp.single 2 (0 : ℤ) (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  obtain ⟨v, hv⟩ := exists_isPorousSolutionOn (powSign 2) hΦ zero_lt_one 1 0 v₀
    (by norm_num : (0 : ℝ) < 7) continuousOn_const
  have hv_spec : ContinuousOn v (Set.Icc 0 7) ∧ v 0 = v₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 7,
        HasDerivWithinAt v (porousDrift (powSign 2) hΦ 1 1 0 0 (v t)) (Set.Icc 0 7) t :=
    (isPorousSolutionOn_iff (powSign 2) hΦ 1 1 0 (fun _ ↦ 0) v₀ 7 v).mp hv
  have hv_cont : ContinuousOn v (Set.Icc 0 7) := hv_spec.1
  have hv_init : v 0 = v₀ := hv_spec.2.1
  refine ⟨v, hv, ?_⟩
  intro hlit
  have hv_le1 : ∀ s ∈ Set.Icc (0 : ℝ) 7, ‖v s‖ ≤ 1 := fun s hs ↦ by
    have hap := norm_sq_le_exp_mul_add_porousEta (powSign 2) hΦ hΦ.hasCond1_zero zero_lt_one 1 0
      (by norm_num : (0 : ℝ) < 7) continuousOn_const hv hs
    have heta0 : porousEta 1 1 0 0 (fun _ ↦ 0) 7 = 0 := by simp [porousEta_apply]
    simp only [hv₀_norm, one_pow, abs_zero, intervalIntegral.integral_zero, mul_zero,
      Real.exp_zero, mul_one, heta0, add_zero] at hap
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hap).trans_eq (by simp))
  have hderiv_ge : ∀ s ∈ Set.Icc (0 : ℝ) 7,
      HasDerivWithinAt (fun r ↦ ‖v r‖ ^ 2) (2 * ⟪porousDrift (powSign 2) hΦ 1 1 0 0 (v s), v s⟫_ℝ)
        (Set.Icc 0 7) s ∧
      -36 * ‖v s‖ ^ 2 ≤ 2 * ⟪porousDrift (powSign 2) hΦ 1 1 0 0 (v s), v s⟫_ℝ := by
    intro s hs
    refine ⟨hasDerivWithinAt_norm_sq_of_isPorousSolutionOn (powSign 2) hΦ 1 1 0 hv hs, ?_⟩
    rw [inner_porousDrift_self]
    simp only [mul_zero, Real.exp_zero, one_mul, zero_sub, inner_zero_left]
    have hA_le : ⟪opA (phiMap (powSign 2) hΦ (v s)), v s⟫_ℝ ≤ 16 * ‖v s‖ ^ 2 := by
      have hphi : ‖phiMap (powSign 2) hΦ (v s)‖ ≤ 4 * ‖v s‖ := by
        have h := norm_phiMap_sub_le (powSign 2) hΦ (v s) 0
        have h0 : phiMap (powSign 2) hΦ 0 = 0 := by ext i; simp [phiMap_apply, powSign_apply]
        rw [h0, sub_zero, sub_zero, norm_zero, add_zero] at h
        have hp1 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [hp1, Real.rpow_one] at h
        have hvs := hv_le1 s hs
        nlinarith [norm_nonneg (v s)]
      calc ⟪opA (phiMap (powSign 2) hΦ (v s)), v s⟫_ℝ
          ≤ ‖opA (phiMap (powSign 2) hΦ (v s))‖ * ‖v s‖ := real_inner_le_norm _ _
        _ ≤ (4 * ‖phiMap (powSign 2) hΦ (v s)‖) * ‖v s‖ :=
            mul_le_mul_of_nonneg_right
              ((opA.le_opNorm _).trans
                (mul_le_mul_of_nonneg_right norm_opA_le (norm_nonneg _)))
              (norm_nonneg _)
        _ ≤ (4 * (4 * ‖v s‖)) * ‖v s‖ := by gcongr
        _ = 16 * ‖v s‖ ^ 2 := by ring
    have hp3_le : (∑' i : ℤ, |v s i| ^ ((2 : ℝ) + 1)) ≤ ‖v s‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      refine (summable_abs_rpow_of_le (by norm_num) (v s)).tsum_le_tsum (fun i ↦ ?_)
        (summable_sq (v s))
      have hi1 : |v s i| ≤ 1 := (abs_apply_le_norm (v s) i).trans (hv_le1 s hs)
      rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, pow_succ]
      exact (mul_le_mul_of_nonneg_left hi1 (sq_nonneg _)).trans_eq (by rw [mul_one, sq_abs])
    have hbd : -36 * ‖v s‖ ^ 2 ≤
        -2 * 1 * ⟪opA (phiMap (powSign 2) hΦ ((1 : ℝ) • v s)), v s⟫_ℝ +
          2 * -1 * ‖v s‖ ^ 2 - 2 * 1 * 1 * (∑' i : ℤ, |v s i| ^ ((2 : ℝ) + 1)) := by
      rw [one_smul]
      calc -36 * ‖v s‖ ^ 2
          = -2 * 1 * (16 * ‖v s‖ ^ 2) + 2 * -1 * ‖v s‖ ^ 2 - 2 * 1 * 1 * ‖v s‖ ^ 2 := by ring
        _ ≤ -2 * 1 * ⟪opA (phiMap (powSign 2) hΦ (v s)), v s⟫_ℝ + 2 * -1 * ‖v s‖ ^ 2 -
              2 * 1 * 1 * (∑' i : ℤ, |v s i| ^ ((2 : ℝ) + 1)) := by
            have h1 := mul_le_mul_of_nonpos_left hA_le (by norm_num : (-2 * 1 : ℝ) ≤ 0)
            have h2 := mul_le_mul_of_nonneg_left hp3_le (by norm_num : (0 : ℝ) ≤ 2 * 1 * 1)
            exact sub_le_sub (add_le_add_left h1 (2 * -1 * ‖v s‖ ^ 2)) h2
    exact hbd.trans_eq (by ring)
  have hv_lb : ∀ s ∈ Set.Icc (0 : ℝ) 7, Real.exp (-36 * s) ≤ ‖v s‖ ^ 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [hv_init, hv₀_norm]
    let g_neg : ℝ → ℝ := fun r ↦ -(Real.exp (36 * r) * ‖v r‖ ^ 2)
    have hg_cont : ContinuousOn g_neg (Set.Icc 0 s) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hv_cont.norm.pow 2)).neg).mono (Set.Icc_subset_Icc_right hs.2)
    have hg_deriv : ∀ r ∈ Set.Ioo 0 s,
        HasDerivWithinAt g_neg
          (-(Real.exp (36 * r) *
            (36 * ‖v r‖ ^ 2 + 2 * ⟪porousDrift (powSign 2) hΦ 1 1 0 0 (v r), v r⟫_ℝ)))
          (Set.Ioi r) r := by
      intro r hr
      have hr7 : r ∈ Set.Icc (0 : ℝ) 7 := ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hd_at := (hderiv_ge r hr7).1.hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
      have hexp_at : HasDerivAt (fun u ↦ Real.exp (36 * u)) (36 * Real.exp (36 * r)) r :=
        (((hasDerivAt_id r).const_mul 36).exp).congr_deriv (by dsimp only [id_eq]; ring)
      exact ((hexp_at.mul hd_at).neg).hasDerivWithinAt.congr_deriv (by ring)
    have hg_le : ∀ r ∈ Set.Ioo 0 s,
        -(Real.exp (36 * r) *
          (36 * ‖v r‖ ^ 2 + 2 * ⟪porousDrift (powSign 2) hΦ 1 1 0 0 (v r), v r⟫_ℝ)) ≤ 0 := by
      intro r hr
      have hge := (hderiv_ge r ⟨hr.1.le, hr.2.le.trans hs.2⟩).2
      have hpos : 0 ≤ Real.exp (36 * r) *
          (36 * ‖v r‖ ^ 2 + 2 * ⟪porousDrift (powSign 2) hΦ 1 1 0 0 (v r), v r⟫_ℝ) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      linarith
    have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs_pos.le hg_cont
      hg_deriv (continuousOn_const (c := (0 : ℝ))).integrableOn_Icc hg_le
    simp only [g_neg, mul_zero, Real.exp_zero, one_mul, hv_init, hv₀_norm,
      intervalIntegral.integral_zero] at hftc
    have h1 : 1 ≤ Real.exp (36 * s) * ‖v s‖ ^ 2 := by norm_num at hftc; linarith
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-36 * s)).le
    rwa [mul_one, ← mul_assoc, ← Real.exp_add, show -36 * s + 36 * s = 0 by ring,
      Real.exp_zero, one_mul] at hm
  have hint_lb : (1 - Real.exp (-37 * 7)) / 37 ≤ ∫ s in (0 : ℝ)..7, Real.exp (-s) * ‖v s‖ ^ 2 := by
    have hf_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-s) * ‖v s‖ ^ 2) (Set.Icc 0 7) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul (hv_cont.norm.pow 2)
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 7)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        (s := Set.Icc 0 7)).intervalIntegrable_of_Icc (by norm_num))
      (hf_cont.intervalIntegrable_of_Icc (by norm_num))
      fun s hs ↦ by
        have h := mul_le_mul_of_nonneg_left (hv_lb s hs) (Real.exp_pos (-s)).le
        rwa [← Real.exp_add, show -s + -36 * s = -37 * s by ring] at h
    have hexp_int : (∫ s in (0 : ℝ)..7, Real.exp (-37 * s)) = (1 - Real.exp (-37 * 7)) / 37 := by
      have hG : ∀ s ∈ Set.uIcc (0 : ℝ) 7,
          HasDerivAt (fun r ↦ -Real.exp (-37 * r) / 37) (Real.exp (-37 * s)) s := fun s _ ↦
        ((((hasDerivAt_id s).const_mul (-37)).exp).neg.div_const 37).congr_deriv
          (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
          (μ := MeasureTheory.volume) 0 7)]
      simp only [mul_zero, Real.exp_zero]; ring
    exact hexp_int.symm.trans_le hm
  have hI2_nn : 0 ≤ ∫ s in (0 : ℝ)..7, Real.exp (-s) * ∑' i : ℤ, |v s i| ^ ((2 : ℝ) + 1) :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hexp_neg37 : Real.exp (-37 * 7) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (37 * 7) := by
      have := Real.add_one_le_exp (37 * 7); linarith
    rw [show -37 * (7 : ℝ) = -(37 * 7) by ring, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) zero_lt_two).mpr h1 |>.trans_eq (by norm_num)
  have hexp_neg7 : Real.exp (-7) < 1 / 74 := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h128 : (128 : ℝ) ≤ Real.exp 7 := by
      calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) h2_le 7
        _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 7).symm
        _ = Real.exp 7 := by norm_num
    rw [Real.exp_neg]
    exact ((inv_le_inv₀ (Real.exp_pos 7) (by norm_num)).mpr h128).trans_lt (by norm_num)
  rw [hv₀_norm, one_pow, mul_one] at hlit
  linarith [sq_nonneg ‖v 7‖]

end Errata

end Papers.arxiv_1409_5938
