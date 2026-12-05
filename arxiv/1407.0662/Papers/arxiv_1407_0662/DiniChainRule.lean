module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.PartitionCones
public import PaperLib.Analysis.Real.DiniDeriv

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Section III.B: Dini Derivative Chain Rule (`\eqref{dini1}`) and Danskin Equality

Formalizes Lipschitz regularity of continuous PWL rate functions, the reaction-rate trajectory
derivative (`hasDerivWithinAt_rate_comp`), the upper-right Dini chain rule (`\eqref{dini1}`),
Danskin's equality for convex PWLR functions, and forward monotonicity of PWLR Lyapunov functions
along CRN trajectories (`antitoneOn_pwlr_along_solution`, `antitoneOn_cvxPWL_along_solution`).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

/-- Global Lipschitz constant for any continuous PWL rate function over an
`OrderedConicPartition`. -/
lemma lipschitzWith_of_isContinuousPWL {P R K : Type*} [Finite P] [Fintype R] [Finite K]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) : ∃ L : ℝ≥0, LipschitzWith L Vtilde := by
  classical have : Fintype K := Fintype.ofFinite K
  obtain ⟨hVc, hVcone⟩ := (isContinuousPWL_def Part C Vtilde).mp hV
  let L : ℝ≥0 := Finset.univ.sup fun q : K ⊕ K ↦ ‖(fullCoeff C q : R → ℝ)‖₊ * (Fintype.card R : ℝ≥0)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_⟩
  let γ : ℝ → R → ℝ := fun s ↦ (1 - s) • r₁ + s • r₂
  let f : ℝ → ℝ := fun s ↦ Vtilde (γ s)
  have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul
    continuous_const).add (continuous_id.smul continuous_const)
  have hdot_bd : ∀ q : K ⊕ K, ∀ u : R → ℝ, |fullCoeff C q ⬝ᵥ u| ≤ (L : ℝ) * ‖u‖ := fun q u ↦ by
    calc |fullCoeff C q ⬝ᵥ u|
        ≤ ∑ i : R, |fullCoeff C q i * u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : R, ‖fullCoeff C q‖ * ‖u‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (by simpa using norm_le_pi_norm (fullCoeff C q) i)
            (by simpa using norm_le_pi_norm u i) (abs_nonneg _) (norm_nonneg _)
      _ = (‖fullCoeff C q‖ * (Fintype.card R : ℝ)) * ‖u‖ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_right
          (mod_cast Finset.le_sup (f := fun q' : K ⊕ K ↦
            ‖(fullCoeff C q' : R → ℝ)‖₊ * (Fintype.card R : ℝ≥0)) (Finset.mem_univ q))
          (norm_nonneg u)
  have hdini : ∀ s₀ : ℝ, -((L * ‖r₂ - r₁‖₊ : ℝ≥0) : EReal) ≤ Real.upperRightDini f s₀ ∧
      Real.lowerRightDini f s₀ ≤ ((L * ‖r₂ - r₁‖₊ : ℝ≥0) : EReal) := fun s₀ ↦ by
    have hfreq : ∃ q : K ⊕ K, ∃ᶠ t in 𝓝[>] s₀, γ t ∈ Part.cone q := by
      by_contra! hnone
      obtain ⟨t, ht⟩ := (eventually_all.mpr hnone).exists
      obtain ⟨q, hq⟩ := Part.exists_mem_cone (γ t); exact ht q hq
    obtain ⟨q, hq_freq⟩ := hfreq
    have hγ₀ : γ s₀ ∈ Part.cone q := by
      by_contra hnot; exact hq_freq (nhdsWithin_le_nhds
        (((Part.isClosed_cone q).isOpen_compl.preimage hγ_cont).mem_nhds hnot))
    have hslope_eq : ∃ᶠ t in 𝓝[>] s₀, slope f s₀ t = fullCoeff C q ⬝ᵥ (r₂ - r₁) := by
      refine (hq_freq.and_eventually self_mem_nhdsWithin).mono fun t ⟨htq, hgt⟩ ↦ ?_
      rw [slope_def_field, show f t - f s₀ = fullCoeff C q ⬝ᵥ ((t - s₀) • (r₂ - r₁)) by
        simp only [f, hVcone q _ htq, hVcone q _ hγ₀, ← dotProduct_sub]
        congr 1; ext i; simp [γ]; ring,
        dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hgt.ne')]
    have hbd := abs_le.mp (hdot_bd q (r₂ - r₁))
    refine ⟨Filter.le_limsup_of_frequently_le (hslope_eq.mono fun t ht ↦ ?_) (by isBoundedDefault),
      Filter.liminf_le_of_frequently_le (hslope_eq.mono fun t ht ↦ ?_) (by isBoundedDefault)⟩
    · rw [ht, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg]; exact_mod_cast hbd.1
    · rw [ht, EReal.coe_nnreal_eq_coe_real]; exact_mod_cast hbd.2
  have hLip_f := (Real.lipschitzOnWith_iff_dini_off_countable convex_univ
    (hVc.comp hγ_cont).continuousOn (K := L * ‖r₂ - r₁‖₊)).mpr
      ⟨∅, countable_empty, fun s _ ↦ hdini s⟩
  simpa [f, γ, dist_eq_norm, Real.dist_eq, norm_sub_rev r₂ r₁] using
    hLip_f.dist_le_mul 0 (mem_univ _) 1 (mem_univ _)

/-- Derivative of reaction rates along a CRN trajectory: $\frac{d}{dt} R(x(t)) = \dot{R}(x(t))$.
-/
lemma hasDerivWithinAt_rate_comp {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {R_rate : (S → ℝ) → (R → ℝ)} (hR : IsAdmissibleKinetics N R_rate)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ R_rate (x s)) (rateTimeDeriv N R_rate (x t)) (Ici 0) t := by
  rw [N.isCRNSolution_def] at hx
  have hdiff : DifferentiableWithinAt ℝ R_rate (nonnegOrthant S) (x t) :=
    hR.contDiffOn.differentiableOn_one (x t) (hx.1 t ht)
  refine (hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t (hx.2 t ht)
    fun s hs ↦ hx.1 s (mem_Ici.mp hs)).congr_deriv ?_
  ext j; rw [rateTimeDeriv_def, Matrix.mulVec, dotProduct]
  have hfeq := ((ContinuousLinearMap.proj j : (R → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    _ hdiff.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_nonnegOrthant S (x t) (hx.1 t ht))
  calc (fderivWithin ℝ R_rate (nonnegOrthant S) (x t)) (N.drift R_rate (x t)) j
      = ((ContinuousLinearMap.proj j).comp
          (fderivWithin ℝ R_rate (nonnegOrthant S) (x t))) (N.drift R_rate (x t)) := rfl
    _ = fderivWithin ℝ (fun y ↦ R_rate y j) (nonnegOrthant S) (x t)
          (∑ i : S, (N.drift R_rate (x t) i) • Pi.single i (1 : ℝ)) := by
          rw [← hfeq, ← pi_eq_sum_univ' (N.drift R_rate (x t))]; rfl
    _ = ∑ i : S, rateJacobian R_rate (x t) j i * N.drift R_rate (x t) i := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm, rateJacobian_apply]

private lemma upperRightDini_lip_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Vtilde : E → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    {g : ℝ → E} {v : E} {t b : ℝ} (hg : HasDerivWithinAt g v (Ici 0) t) (ht : 0 ≤ t)
    (hev : ∀ᶠ s in 𝓝[>] t, (Vtilde (g t + (s - t) • v) - Vtilde (g t)) / (s - t) ≤ b) :
    Real.upperRightDini (fun s ↦ Vtilde (g s)) t ≤ (b : EReal) := by
  have hslope_g : Tendsto (fun s ↦ slope g t s) (𝓝[>] t) (𝓝 v) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioi t ↦ lt_irrefl t h)).mp
      (hg.mono fun _ h ↦ ht.trans h.le)
  have herr_tend : Tendsto (fun s ↦ (L : ℝ) * ‖slope g t s - v‖) (𝓝[>] t) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hslope_g.sub_const v).norm)
  have hle_eps : ∀ ε > 0, Real.upperRightDini (fun s ↦ Vtilde (g s)) t ≤ ((b + ε : ℝ) : EReal) := by
    intro ε hε; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev, self_mem_nhdsWithin, herr_tend.eventually (Iio_mem_nhds hε)] with
      s hs hgt herr
    have hpos : 0 < s - t := sub_pos.mpr hgt
    have hdiff : |(Vtilde (g s) - Vtilde (g t + (s - t) • v)) / (s - t)| ≤
        (L : ℝ) * ‖slope g t s - v‖ := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← Real.dist_eq]
      calc dist (Vtilde (g s)) (Vtilde (g t + (s - t) • v))
          ≤ (L : ℝ) * dist (g s) (g t + (s - t) • v) := hLip.dist_le_mul _ _
        _ = (L : ℝ) * (‖s - t‖ * ‖(s - t)⁻¹ • (g s - g t) - v‖) := by
            rw [dist_eq_norm, show g s - (g t + (s - t) • v) =
                (s - t) • ((s - t)⁻¹ • (g s - g t) - v) by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel, norm_smul]
        _ = (L : ℝ) * ‖slope g t s - v‖ * (s - t) := by
            rw [Real.norm_eq_abs, abs_of_pos hpos, slope_def_module]; ring
    exact EReal.coe_le_coe_iff.mpr <| by
      rw [slope_def_field]; linarith [(abs_le.mp hdiff).2,
        show (Vtilde (g s) - Vtilde (g t)) / (s - t) = (Vtilde (g t + (s - t) • v) - Vtilde (g t)) /
          (s - t) + (Vtilde (g s) - Vtilde (g t + (s - t) • v)) / (s - t) by ring]
  rcases h : Real.upperRightDini (fun s ↦ Vtilde (g s)) t with _ | _ | r
  · exact bot_le
  · exfalso; have h1 := hle_eps 1 zero_lt_one; rw [h] at h1
    exact not_le_of_gt (EReal.coe_lt_top _) h1
  · exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦ by
      have h' := hle_eps ε hε; rw [h] at h'; exact EReal.coe_le_coe_iff.mp h'

/-- **Dini Chain Rule** (`\eqref{dini1}`, Proof L974--976): along any CRN solution $x(t)$,
$D^+ V(x(t)) \le \dot{V}(x(t))$ for any partition-based PWLR function. -/
theorem upperRightDini_pwlr_le_pwlrDot {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hV : IsContinuousPWL Part C Vtilde) (hR : IsAdmissibleKinetics N R_rate)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) {t : ℝ} (ht : 0 ≤ t) :
    Real.upperRightDini (fun s ↦ Vtilde (R_rate (x s))) t ≤
      (pwlrDot Part C N R_rate (x t) : EReal) := by
  classical obtain ⟨L, hLip⟩ := lipschitzWith_of_isContinuousPWL hV
  obtain ⟨-, hVcone⟩ := (isContinuousPWL_def Part C Vtilde).mp hV
  set r := R_rate (x t); set v := rateTimeDeriv N R_rate (x t)
  let U_off : Set (R → ℝ) := ⋂ q : K ⊕ K, ⋂ (_ : r ∉ Part.cone q), (Part.cone q)ᶜ
  have hU_open : IsOpen U_off := isOpen_iInter_of_finite fun q ↦
    isOpen_iInter_of_finite fun _ ↦ (Part.isClosed_cone q).isOpen_compl
  have hr_U : r ∈ U_off := mem_iInter₂.mpr fun _ hnot ↦ hnot
  have hev_U : ∀ᶠ s in 𝓝[>] t, r + (s - t) • v ∈ U_off := by
    have hcont : Continuous fun s : ℝ ↦ r + (s - t) • v :=
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    exact nhdsWithin_le_nhds ((hU_open.preimage hcont).mem_nhds (by simpa using hr_U))
  refine upperRightDini_lip_comp_le hLip (hasDerivWithinAt_rate_comp N hR hx ht) ht ?_
  filter_upwards [hev_U, self_mem_nhdsWithin] with s hsU hgt
  obtain ⟨q, hq⟩ := Part.exists_mem_cone (r + (s - t) • v)
  have hrq : r ∈ Part.cone q := by by_contra hnot; exact (mem_iInter₂.mp hsU q hnot) hq
  rw [hVcone q _ hq, hVcone q _ hrq, ← dotProduct_sub, add_sub_cancel_left, dotProduct_smul,
    smul_eq_mul, mul_div_cancel_left₀ _ (sub_pos.mpr hgt).ne']
  exact le_pwlrDot_of_mem Part C N R_rate (x t) hrq

/-- **Danskin Equality** (`\eqref{dini1}`, L981): along any CRN solution $x(t)$,
$D^+ V(x(t)) = \dot{V}(x(t))$ for the convex PWLR function $V(x) = \|C R(x)\|_\infty$. -/
theorem upperRightDini_cvxPWL_eq_cvxPwlrDot {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.upperRightDini (fun s ↦ cvxPWL C (R_rate (x s))) t =
      (cvxPwlrDot C N R_rate (x t) : EReal) := by
  let Cclm : (R → ℝ) →L[ℝ] (K → ℝ) := C.mulVecLin.toContinuousLinearMap
  have hLip : LipschitzWith ‖Cclm‖₊ (cvxPWL C) := LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
    rw [cvxPWL_def, cvxPWL_def, Real.dist_eq, dist_eq_norm]
    exact (abs_norm_sub_norm_le _ _).trans
      (by simpa [Cclm, ← Matrix.mulVec_sub] using Cclm.le_opNorm (r₁ - r₂))
  set r := R_rate (x t); set v := rateTimeDeriv N R_rate (x t)
  have hg := hasDerivWithinAt_rate_comp N hR hx ht
  have hle : Real.upperRightDini (fun s ↦ cvxPWL C (R_rate (x s))) t ≤
      (cvxPwlrDot C N R_rate (x t) : EReal) := by
    let U_off : Set (R → ℝ) := ⋂ q : K ⊕ K, ⋂ (_ : fullCoeff C q ⬝ᵥ r ≠ cvxPWL C r),
      {y : R → ℝ | fullCoeff C q ⬝ᵥ y < cvxPWL C y}
    have hU_open : IsOpen U_off := isOpen_iInter_of_finite fun q ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt ((continuous_apply q).comp
        (Matrix.of (fullCoeff C)).mulVecLin.continuous_of_finiteDimensional) hLip.continuous
    have hr_U : r ∈ U_off := mem_iInter₂.mpr fun q hne ↦
      (fullCoeff_dotProduct_le_cvxPWL C q r).lt_of_ne hne
    have hev_U : ∀ᶠ s in 𝓝[>] t, r + (s - t) • v ∈ U_off := by
      have hcont : Continuous fun s : ℝ ↦ r + (s - t) • v :=
        continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      exact nhdsWithin_le_nhds ((hU_open.preimage hcont).mem_nhds (by simpa using hr_U))
    refine upperRightDini_lip_comp_le hLip hg ht ?_
    filter_upwards [hev_U, self_mem_nhdsWithin] with s hsU hgt
    obtain ⟨q, hq⟩ := exists_fullCoeff_dotProduct_eq_cvxPWL C (r + (s - t) • v)
    have hrq : fullCoeff C q ⬝ᵥ r = cvxPWL C r := by
      by_contra hne; exact absurd hq (mem_iInter₂.mp hsU q hne).ne
    rw [← hq, ← hrq, ← dotProduct_sub, add_sub_cancel_left, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_left₀ _ (sub_pos.mpr hgt).ne']
    exact le_cvxPwlrDot_of_eq C N R_rate (x t) hrq
  have hge : (cvxPwlrDot C N R_rate (x t) : EReal) ≤
      Real.upperRightDini (fun s ↦ cvxPWL C (R_rate (x s))) t := by
    have hneg := upperRightDini_lip_comp_le hLip.neg hg ht (b := -cvxPwlrDot C N R_rate (x t)) (by
      obtain ⟨q, hqr, hqv⟩ := exists_eq_cvxPWL_and_eq_cvxPwlrDot C N R_rate (x t)
      filter_upwards [self_mem_nhdsWithin] with s (hgt : t < s)
      have hlow : (s - t) * cvxPwlrDot C N R_rate (x t) ≤
          cvxPWL C (r + (s - t) • v) - cvxPWL C r := by
        calc (s - t) * cvxPwlrDot C N R_rate (x t)
            = fullCoeff C q ⬝ᵥ (r + (s - t) • v) - fullCoeff C q ⬝ᵥ r := by
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hqv]; ring
          _ ≤ cvxPWL C (r + (s - t) • v) - cvxPWL C r := by
                linarith [fullCoeff_dotProduct_le_cvxPWL C q (r + (s - t) • v), hqr]
      change (-cvxPWL C (r + (s - t) • v) - -cvxPWL C r) / (s - t) ≤ -cvxPwlrDot C N R_rate (x t)
      rw [neg_sub_neg, div_le_iff₀ (sub_pos.mpr hgt)]; linarith)
    change Real.upperRightDini (fun s ↦ -(cvxPWL C (R_rate (x s)))) t ≤
      (-cvxPwlrDot C N R_rate (x t) : EReal) at hneg
    rw [Real.upperRightDini_neg, ← EReal.coe_neg, EReal.coe_neg, EReal.neg_le_neg_iff] at hneg
    exact hneg.trans (Real.lowerRightDini_le_upperRightDini _ _)
  exact le_antisymm hle hge

private lemma antitoneOn_of_dini_le_zero {S : Type*} {V Vdot : (S → ℝ) → ℝ} {x : ℝ → S → ℝ}
    (hcont : ContinuousOn (fun t ↦ V (x t)) (Ici 0))
    (hdini : ∀ t ≥ 0, Real.upperRightDini (fun s ↦ V (x s)) t ≤ (Vdot (x t) : EReal))
    (hle : ∀ t ≥ 0, Vdot (x t) ≤ 0) : AntitoneOn (fun t ↦ V (x t)) (Ici 0) := by
  have hmono : MonotoneOn (fun t ↦ -V (x t)) (Ici 0) := by
    refine Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ici 0) hcont.neg
      countable_empty fun t ht ↦ ?_
    rw [Real.upperRightDini_neg, EReal.neg_nonneg]
    exact (Real.lowerRightDini_le_upperRightDini _ _).trans
      ((hdini t ht.1).trans (EReal.coe_nonpos.mpr (hle t ht.1)))
  exact fun _ ha _ hb hab ↦ neg_le_neg_iff.mp (hmono ha hb hab)

/-- Monotonicity of a partition PWLR Lyapunov function along CRN solutions. -/
theorem antitoneOn_pwlr_along_solution {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) :
    AntitoneOn (fun t ↦ Vtilde (R_rate (x t))) (Ici 0) :=
  antitoneOn_of_dini_le_zero (V := fun z ↦ Vtilde (R_rate z)) (Vdot := pwlrDot Part C N R_rate)
    (((isContinuousPWL_def Part C Vtilde).mp hL.continuousPWL).1.comp_continuousOn fun _ ht ↦
      (hasDerivWithinAt_rate_comp N hR hx ht).continuousWithinAt)
    (fun _ ht ↦ upperRightDini_pwlr_le_pwlrDot N Part C Vtilde hL.continuousPWL hR hx ht)
    fun t ht ↦ hL.nonincreasing (x t) (((N.isCRNSolution_def R_rate x).mp hx).1 t ht)

/-- Monotonicity of a convex PWLR Lyapunov function along CRN solutions. -/
theorem antitoneOn_cvxPWL_along_solution {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) :
    AntitoneOn (fun t ↦ cvxPWL C (R_rate (x t))) (Ici 0) :=
  antitoneOn_of_dini_le_zero (V := fun z ↦ cvxPWL C (R_rate z)) (Vdot := cvxPwlrDot C N R_rate)
    (by
      have heq : (fun t ↦ cvxPWL C (R_rate (x t))) = fun t ↦ ‖C.mulVecLin.toContinuousLinearMap
          (R_rate (x t))‖ := funext fun t ↦ cvxPWL_def _ _
      exact heq ▸ C.mulVecLin.toContinuousLinearMap.continuous.norm.comp_continuousOn fun t ht ↦
        (hasDerivWithinAt_rate_comp N hR hx ht).continuousWithinAt)
    (fun _ ht ↦ (upperRightDini_cvxPWL_eq_cvxPwlrDot N C hR hx ht).le)
    fun t ht ↦ hL.nonincreasing (x t) (((N.isCRNSolution_def R_rate x).mp hx).1 t ht)

end Papers.arxiv_1407_0662
