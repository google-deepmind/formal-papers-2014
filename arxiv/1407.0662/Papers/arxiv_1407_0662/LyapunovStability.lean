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

public import Papers.arxiv_1407_0662.CRNTrajectories
public import Papers.arxiv_1407_0662.DiniChainRule
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Dynamics.Flow.PoincareSection

/-!
# Section III.B: Lyapunov's Second Method (`\ref{th.lyap}`) and Global Stability (`\ref{cor1}`)

Formalizes Section III.B of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`, L371--397,
Appendix proofs L969--986): pointwise and set-wise Lyapunov stability, Krasovskii--LaSalle
convergence to $E_{x_0}$, isolated equilibrium stability (`Theorem \ref{th.lyap}`), and global
asymptotic stability on $\mathscr{C}_{x_0}$ (`Corollary \ref{cor1}`).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

private structure LyapData (S R : Type*) [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) where
  V : (S → ℝ) → ℝ
  Vdot : (S → ℝ) → ℝ
  hV_cont : ContinuousOn V (nonnegOrthant S)
  hV_nn : ∀ x ∈ nonnegOrthant S, 0 ≤ V x
  hV_zero : ∀ x ∈ nonnegOrthant S, V x = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0
  hVdot_le : ∀ x ∈ nonnegOrthant S, Vdot x ≤ 0
  hV_dini : ∀ {x : ℝ → S → ℝ}, N.IsCRNSolution R_rate x → ∀ {t : ℝ}, 0 ≤ t →
    Real.upperRightDini (fun s ↦ V (x s)) t ≤ (Vdot (x t) : EReal)
  hV_anti : ∀ {x : ℝ → S → ℝ}, N.IsCRNSolution R_rate x → AntitoneOn (fun t ↦ V (x t)) (Ici 0)

private noncomputable def mkPWLRData {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate) :
    LyapData S R N R_rate where
  V x := Vtilde (R_rate x)
  Vdot := pwlrDot Part C N R_rate
  hV_cont := ((isContinuousPWL_def Part C Vtilde).mp hL.continuousPWL).1.comp_continuousOn
    hR.contDiffOn.continuousOn
  hV_nn := hL.nonneg
  hV_zero := hL.posDef
  hVdot_le := hL.nonincreasing
  hV_dini {_} hx {_} ht :=
    upperRightDini_pwlr_le_pwlrDot N Part C Vtilde hL.continuousPWL hR hx ht
  hV_anti hx := antitoneOn_pwlr_along_solution N Part C Vtilde hL hR hx

private lemma mkPWLRData_Vdot {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate) :
    (mkPWLRData N Part C Vtilde hL hR).Vdot = pwlrDot Part C N R_rate := rfl

private noncomputable def mkCvxData {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate) :
    LyapData S R N R_rate where
  V x := cvxPWL C (R_rate x)
  Vdot := cvxPwlrDot C N R_rate
  hV_cont :=
    (show (fun x ↦ cvxPWL C (R_rate x)) =
        (fun y ↦ ‖C.mulVecLin.toContinuousLinearMap y‖) ∘ R_rate from
      funext fun x ↦ cvxPWL_def C (R_rate x)) ▸
    C.mulVecLin.toContinuousLinearMap.continuous.norm.comp_continuousOn hR.contDiffOn.continuousOn
  hV_nn _ _ := cvxPWL_nonneg _ _
  hV_zero := hL.posDef
  hVdot_le := hL.nonincreasing
  hV_dini {_} hx {_} ht := (upperRightDini_cvxPWL_eq_cvxPwlrDot N C hR hx ht).le
  hV_anti hx := antitoneOn_cvxPWL_along_solution N C hL hR hx

private lemma mkCvxData_Vdot {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate) :
    (mkCvxData N C hL hR).Vdot = cvxPwlrDot C N R_rate := rfl

private lemma lyap_V_pos_of_mem_stoichClass {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)}
    (d : LyapData S R N R_rate) {x₀ x : S → ℝ}
    (hx : x ∈ N.stoichClass x₀) (hxE : x ∉ N.equilibriumSet R_rate x₀) : 0 < d.V x := by
  have hx_nn := ((N.mem_stoichClass_iff).mp hx).1
  refine (d.hV_nn x hx_nn).lt_of_ne' fun h0 ↦ hxE ((N.mem_equilibriumSet_iff).mpr ⟨hx, ?_⟩)
  exact N.drift_def R_rate x ▸ (d.hV_zero x hx_nn).mp h0

private lemma lyap_pointStable {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)}
    (d : LyapData S R N R_rate) {x₀ xStar : S → ℝ}
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    IsPointLyapunovStable N R_rate x₀ xStar := by
  obtain ⟨hxStar_eq, r, hr_pos, hr_iso⟩ := (isIsolatedEquilibrium_def _ _ _ _).mp hIso
  refine (isPointLyapunovStable_def _ _ _ _).mpr ⟨hxStar_eq, fun ε hε ↦ ?_⟩
  set ε' : ℝ := min (ε / 2) (r / 2); have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hr_pos)
  let S_sph : Set (S → ℝ) := {w ∈ N.stoichClass x₀ | dist w xStar = ε'}
  have hS_comp : IsCompact S_sph :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_stoichClass N x₀).inter (isClosed_eq (continuous_id.dist continuous_const)
        continuous_const))
      ((Metric.isBounded_sphere (x := xStar) (r := ε')).subset fun _ hw ↦ hw.2)
  have hV_sph : ContinuousOn d.V S_sph :=
    d.hV_cont.mono fun _ hw ↦ ((N.mem_stoichClass_iff).mp hw.1).1
  have hS_pos : ∀ w ∈ S_sph, 0 < d.V w := fun w hw ↦
    lyap_V_pos_of_mem_stoichClass d hw.1 fun hE ↦ by
      have hweq : w = xStar :=
        hr_iso w hE (hw.2.symm ▸ (min_le_right (ε / 2) (r / 2)).trans_lt (half_lt_self hr_pos))
      exact hε'_pos.ne' (hw.2.symm.trans (by rw [hweq, dist_self]))
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ w ∈ S_sph, m ≤ d.V w := by
    by_cases h : S_sph.Nonempty
    · obtain ⟨w₀, hw₀, hw₀_min⟩ := hS_comp.exists_isMinOn h hV_sph
      exact ⟨d.V w₀, hS_pos w₀ hw₀, fun w hw ↦ hw₀_min hw⟩
    · exact ⟨1, zero_lt_one, fun w hw ↦ absurd ⟨w, hw⟩ h⟩
  have hcont_at : ContinuousWithinAt d.V (N.stoichClass x₀) xStar :=
    (d.hV_cont xStar ((N.mem_stoichClass_iff).mp ((N.mem_equilibriumSet_iff).mp
      hxStar_eq).1).1).mono fun _ h ↦ ((N.mem_stoichClass_iff).mp h).1
  have hxStar_V0 : d.V xStar = 0 := (d.hV_zero xStar ((N.mem_stoichClass_iff).mp
    ((N.mem_equilibriumSet_iff).mp hxStar_eq).1).1).mpr
    (N.drift_def R_rate xStar ▸ ((N.mem_equilibriumSet_iff).mp hxStar_eq).2)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.mp hcont_at m hm_pos
  refine ⟨min δ₀ ε', lt_min hδ₀_pos hε'_pos, fun y hy hy0 hlt t ht ↦ ?_⟩
  have hy_sc : ∀ s ≥ 0, y s ∈ N.stoichClass x₀ := stoichClass_invariant N hy hy0
  have hVy_lt : d.V (y t) < m := by
    have hV0_lt : d.V (y 0) < m := by
      have h := hδ₀ hy0 (hlt.trans_le (min_le_left _ _))
      rwa [hxStar_V0, Real.dist_eq, sub_zero, abs_of_nonneg
        (d.hV_nn (y 0) ((N.mem_stoichClass_iff).mp hy0).1)] at h
    exact (d.hV_anti hy (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans_lt hV0_lt
  suffices hlt_ε' : dist (y t) xStar < ε' from
    hlt_ε'.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)
  by_contra! hge
  have hy_cont : ContinuousOn y (Icc 0 t) := fun s hs ↦
    (((N.isCRNSolution_def R_rate y).mp hy).2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have h0_lt : dist (y 0) xStar < ε' := hlt.trans_le (min_le_right _ _)
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht
    (fun u hu ↦ (hy_cont u hu).dist continuousWithinAt_const) ⟨h0_lt.le, hge⟩
  have hs_sph : y s ∈ S_sph := ⟨hy_sc s hs.1, hs_eq⟩
  have hms : m ≤ d.V (y s) := hm_le (y s) hs_sph
  have hys_lt : d.V (y s) < m :=
    (d.hV_anti hy (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1) hs.1).trans_lt <| by
      have h := hδ₀ hy0 (hlt.trans_le (min_le_left _ _))
      rwa [hxStar_V0, Real.dist_eq, sub_zero, abs_of_nonneg
        (d.hV_nn (y 0) ((N.mem_stoichClass_iff).mp hy0).1)] at h
  linarith

private lemma lyap_setStable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)} (hR : IsAdmissibleKinetics N R_rate)
    (d : LyapData S R N R_rate) {x₀ : S → ℝ}
    (hE_ne : (N.equilibriumSet R_rate x₀).Nonempty)
    (hE_bdd : Bornology.IsBounded (N.equilibriumSet R_rate x₀)) :
    IsSetLyapunovStable N R_rate x₀ := by
  refine (isSetLyapunovStable_def _ _ _).mpr ⟨hE_ne, fun ε hε ↦ ?_⟩
  set E := N.equilibriumSet R_rate x₀
  have hE_comp : IsCompact E :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_equilibriumSet N hR x₀) hE_bdd
  obtain ⟨M_E, hM_E⟩ := hE_bdd.exists_norm_le
  let S_sph : Set (S → ℝ) := {w ∈ N.stoichClass x₀ | Metric.infDist w E = ε / 2}
  have hS_comp : IsCompact S_sph := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_stoichClass N x₀).inter
      (isClosed_eq (Metric.continuous_infDist_pt E) continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨M_E + ε, fun w hw ↦ by
      obtain ⟨e, heE, he_dist⟩ := hE_comp.exists_infDist_eq_dist hE_ne w
      calc ‖w‖ ≤ ‖w - e‖ + ‖e‖ := norm_le_norm_sub_add w e
        _ = Metric.infDist w E + ‖e‖ := by rw [← dist_eq_norm, ← he_dist]
        _ ≤ ε / 2 + M_E := add_le_add hw.2.le (hM_E e heE)
        _ ≤ M_E + ε := by linarith⟩)
  have hV_sph : ContinuousOn d.V S_sph :=
    d.hV_cont.mono fun _ hw ↦ ((N.mem_stoichClass_iff).mp hw.1).1
  have hS_pos : ∀ w ∈ S_sph, 0 < d.V w := fun w hw ↦ lyap_V_pos_of_mem_stoichClass d hw.1
    fun hwE ↦ (half_pos hε).ne' (hw.2.symm.trans (Metric.infDist_zero_of_mem hwE))
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ w ∈ S_sph, m ≤ d.V w := by
    by_cases h : S_sph.Nonempty
    · obtain ⟨w₀, hw₀, hw₀_min⟩ := hS_comp.exists_isMinOn h hV_sph
      exact ⟨d.V w₀, hS_pos w₀ hw₀, fun w hw ↦ hw₀_min hw⟩
    · exact ⟨1, zero_lt_one, fun w hw ↦ absurd ⟨w, hw⟩ h⟩
  have hnh : ∀ e : E, ∃ r > 0, ∀ w ∈ N.stoichClass x₀, dist w e.1 < r → d.V w < m := by
    intro e
    have he_nn := ((N.mem_stoichClass_iff).mp ((N.mem_equilibriumSet_iff).mp e.2).1).1
    have he_V0 : d.V e.1 = 0 := (d.hV_zero e.1 he_nn).mpr
      (N.drift_def R_rate e.1 ▸ ((N.mem_equilibriumSet_iff).mp e.2).2)
    have hcont : ContinuousWithinAt d.V (N.stoichClass x₀) e.1 :=
      (d.hV_cont e.1 he_nn).mono fun _ h ↦ ((N.mem_stoichClass_iff).mp h).1
    obtain ⟨r, hr_pos, hr_lt⟩ := Metric.continuousWithinAt_iff.mp hcont m hm_pos
    exact ⟨r, hr_pos, fun w hw hdw ↦ by
      have h := hr_lt hw hdw
      rwa [he_V0, Real.dist_eq, sub_zero,
        abs_of_nonneg (d.hV_nn w ((N.mem_stoichClass_iff).mp hw).1)] at h⟩
  choose r hr_pos hr_lt using hnh
  obtain ⟨pts, hcov⟩ := hE_comp.elim_finite_subcover
    (fun e : E ↦ Metric.ball e.1 (r e / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  have hpts_ne : pts.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hE_ne
    obtain ⟨e₁, he₁, _⟩ := mem_iUnion₂.mp (hcov he₀)
    exact ⟨e₁, he₁⟩
  let δ₀ : ℝ := pts.inf' hpts_ne fun e ↦ r e / 2
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hpts_ne).mpr fun e _ ↦ half_pos (hr_pos e)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀_pos (half_pos hε), fun y hy hy0 hdist t ht ↦ ?_⟩
  have hy_sc : ∀ s ≥ 0, y s ∈ N.stoichClass x₀ := stoichClass_invariant N hy hy0
  have hVy_lt : ∀ s ≥ 0, d.V (y s) < m := fun s hs ↦ by
    refine (d.hV_anti hy (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs).trans_lt ?_
    obtain ⟨e, heE, he_eq⟩ := hE_comp.exists_infDist_eq_dist hE_ne (y 0)
    obtain ⟨e', he'_pts, hde'⟩ := mem_iUnion₂.mp (hcov heE)
    have hδ_le : δ₀ ≤ r e' / 2 := Finset.inf'_le (fun e'' : E ↦ r e'' / 2) he'_pts
    have htri : dist (y 0) e'.1 < r e' := by
      have h1 : dist (y 0) e < δ₀ := he_eq ▸ hdist.trans_le (min_le_left _ _)
      have h2 : dist e e'.1 < r e' / 2 := Metric.mem_ball.mp hde'
      linarith [dist_triangle (y 0) e e'.1]
    exact hr_lt e' (y 0) hy0 htri
  by_contra! hge
  have hy_cont : ContinuousOn y (Icc 0 t) := fun s hs ↦
    (((N.isCRNSolution_def R_rate y).mp hy).2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have h0_lt : Metric.infDist (y 0) E < ε / 2 := hdist.trans_le (min_le_right _ _)
  have hε2_le : ε / 2 ≤ Metric.infDist (y t) E := by linarith
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht
    ((Metric.continuous_infDist_pt E).comp_continuousOn hy_cont) ⟨h0_lt.le, hε2_le⟩
  have hs_sph : y s ∈ S_sph := ⟨hy_sc s hs.1, hs_eq⟩
  have hms : m ≤ d.V (y s) := hm_le (y s) hs_sph
  linarith [hVy_lt s hs.1]

private lemma exists_shiftedLimitCurve_at_mem_omegaLimitSet {S R : Type*} [Fintype S]
    [DecidableEq S] [Fintype R] {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) {x : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate x) {K : Set (S → ℝ)} (hK : IsCompact K)
    (hxK : ∀ t ≥ 0, x t ∈ K) (hK_nn : K ⊆ nonnegOrthant S) {z_bar : S → ℝ}
    (hzΩ : z_bar ∈ ODE.omegaLimitSet x) :
    ∃ (xtilde : ℝ → S → ℝ) (τ : ℕ → ℝ), (∀ k, 0 ≤ τ k) ∧ Tendsto τ atTop atTop ∧
      xtilde 0 = z_bar ∧ (∀ t ≥ 0, xtilde t ∈ K) ∧
      (∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (xtilde t))) ∧
      N.IsCRNSolution R_rate xtilde := by
  obtain ⟨τ, hτ0, hτ_top, hτ_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hzΩ
  have hF_cont : ContinuousOn (N.drift R_rate) K := (continuousOn_drift N hR).mono hK_nn
  obtain ⟨M, hFK⟩ := (hK.image_of_continuousOn hF_cont).isBounded.exists_norm_le
  have hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ ((N.isCRNSolution_def R_rate x).mp hx).2 r hr)
        (fun r hr ↦ hFK _ ⟨x r, hxK r hr, rfl⟩) hs ht
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨x (τ k + (q : ℝ)), hxK _ (add_nonneg (hτ0 k) q.2)⟩ : K))
  let τ' : ℕ → ℝ := τ ∘ φ
  have hτ'0 : ∀ k, 0 ≤ τ' k := fun k ↦ hτ0 (φ k)
  have hτ'_top : Tendsto τ' atTop atTop := hτ_top.comp hφ.tendsto_atTop
  have hrat : ∀ q : {q : ℚ // 0 ≤ (q : ℝ)},
      Tendsto (fun k ↦ x (τ' k + (q : ℝ))) atTop (𝓝 (L q : S → ℝ)) :=
    fun q ↦ continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)
  have hM'pos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1)
  have hshift_lip : ∀ k, ∀ s ≥ 0, ∀ t ≥ 0, ‖x (τ' k + t) - x (τ' k + s)‖ ≤ M * |t - s| :=
    fun k s hs t ht ↦ by
      simpa only [add_sub_add_left_eq_sub] using
        hxLip (τ' k + s) (add_nonneg (hτ'0 k) hs) (τ' k + t) (add_nonneg (hτ'0 k) ht)
  have hconv : ∀ t ≥ 0, ∃ y ∈ K, Tendsto (fun k ↦ x (τ' k + t)) atTop (𝓝 y) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete (fun k ↦ hxK _ (add_nonneg (hτ'0 k) ht))
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn
      (lt_add_of_pos_right t (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hM'pos)))
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hstep : ∀ k, dist (x (τ' k + t)) (x (τ' k + (q : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖x (τ' k + t) - x (τ' k + (q : ℝ))‖
          ≤ M * |t - (q : ℝ)| := hshift_lip k q hq0 t ht
        _ ≤ max M 1 * |t - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp (hrat ⟨q, hq0⟩).cauchySeq (ε / 3) (by positivity)
    refine ⟨M₀, fun m hm n hn ↦ ?_⟩
    have hsymm : dist (x (τ' n + (q : ℝ))) (x (τ' n + t)) < ε / 3 := by
      rw [dist_comm]; exact hstep n
    linarith [dist_triangle4 (x (τ' m + t)) (x (τ' m + (q : ℝ)))
      (x (τ' n + (q : ℝ))) (x (τ' n + t)), hstep m, hM₀ m hm n hn, hsymm]
  let xtilde : ℝ → S → ℝ := Dynamics.shiftedLimitCurve x τ' (N.drift R_rate z_bar)
  have hz_bar_lim : Tendsto (fun k ↦ x (τ' k)) atTop (𝓝 z_bar) :=
    (hτ_lim.comp hφ.tendsto_atTop)
  have hxt_0 : xtilde 0 = z_bar :=
    Dynamics.shiftedLimitCurve_zero_eq_of_tendsto (N.drift R_rate z_bar) hz_bar_lim
  have hxt_lim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ' k + t)) atTop (𝓝 (xtilde t)) := fun t ht ↦ by
    obtain ⟨y, _, hy⟩ := hconv t ht
    simpa only [xtilde, Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (N.drift R_rate z_bar) ht
      hy] using hy
  have hxt_K : ∀ t ≥ 0, xtilde t ∈ K := fun t ht ↦ hK.isClosed.mem_of_tendsto (hxt_lim t ht)
    (Eventually.of_forall fun k ↦ hxK _ (add_nonneg (hτ'0 k) ht))
  have hxt_sol : N.IsCRNSolution R_rate xtilde := (N.isCRNSolution_def R_rate xtilde).mpr
    ⟨fun t ht ↦ hK_nn (hxt_K t ht), fun t ht ↦
      (Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous hK hxK hτ'0 hF_cont
        ((N.isCRNSolution_def R_rate x).mp hx).2 hxt_0 hxt_lim ht).hasDerivWithinAt⟩
  exact ⟨xtilde, τ', hτ'0, hτ'_top, hxt_0, hxt_K, hxt_lim, hxt_sol⟩

private lemma lyap_lasalle_convergence {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)} (hR : IsAdmissibleKinetics N R_rate)
    (d : LyapData S R N R_rate) {x₀ : S → ℝ}
    (hLaSalle : SatisfiesLaSalleOn N d.Vdot R_rate x₀)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) (hx0 : x 0 ∈ N.stoichClass x₀)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    (N.equilibriumSet R_rate x₀).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (N.equilibriumSet R_rate x₀)) atTop (𝓝 0) := by
  have hx_sc : ∀ t ≥ 0, x t ∈ N.stoichClass x₀ := stoichClass_invariant N hx hx0
  let K : Set (S → ℝ) := closure (x '' Ici 0)
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hK_sc : K ⊆ N.stoichClass x₀ :=
    closure_minimal (fun _ ⟨t, ht, ht_eq⟩ ↦ ht_eq ▸ hx_sc t ht) (isClosed_stoichClass N x₀)
  have hK_nn : K ⊆ nonnegOrthant S := fun _ hw ↦ ((N.mem_stoichClass_iff).mp (hK_sc hw)).1
  have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦ subset_closure ⟨t, ht, rfl⟩
  have hΩ_ne : (ODE.omegaLimitSet x).Nonempty :=
    ODE.nonempty_omegaLimitSet_of_isCompact_closure hK_comp
  have hΩ_sub : ODE.omegaLimitSet x ⊆ N.equilibriumSet R_rate x₀ := fun z_bar hzΩ ↦ by
    obtain ⟨xtilde, τ, hτ0, hτ_top, hxt0, hxtK, hxt_lim, hxt_sol⟩ :=
      exists_shiftedLimitCurve_at_mem_omegaLimitSet hR hx hK_comp hxK hK_nn hzΩ
    have hconst : ∀ t ≥ 0, d.V (xtilde t) = d.V (xtilde 0) := fun t ht ↦
      Dynamics.lasalle_constancy_of_antitoneOn hxK hxtK hτ0 hτ_top hxt_lim
        (d.hV_cont.mono hK_nn) (d.hV_anti hx) ht
    have hVdot0 : ∀ t ≥ 0, d.Vdot (xtilde t) = 0 := fun t ht ↦ by
      have h0 : Real.upperRightDini (fun s ↦ d.V (xtilde s)) t = 0 := by
        rw [← Real.upperRightDini_const (d.V (xtilde 0)) t]
        exact Real.upperRightDini_congr (Eventually.mono self_mem_nhdsWithin fun s hs ↦
          hconst s (ht.trans hs.le)) (hconst t ht)
      have hge0 : (0 : EReal) ≤ (d.Vdot (xtilde t) : EReal) := h0 ▸ d.hV_dini hxt_sol ht
      exact le_antisymm (d.hVdot_le (xtilde t) (hK_nn (hxtK t ht))) (EReal.coe_nonneg.mp hge0)
    exact hxt0 ▸ ((satisfiesLaSalleOn_def N d.Vdot R_rate x₀).mp hLaSalle) xtilde hxt_sol
      (fun t ht ↦ ⟨hVdot0 t ht, hK_sc (hxtK t ht)⟩) 0 le_rfl
  have ⟨z₀, hz₀⟩ := hΩ_ne
  refine ⟨⟨z₀, hΩ_sub hz₀⟩, squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_)
    (ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hK_comp)⟩
  exact Metric.infDist_le_infDist_of_subset hΩ_sub hΩ_ne

private lemma lyap_isolated_asymptoticallyStable {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)}
    (hR : IsAdmissibleKinetics N R_rate) (d : LyapData S R N R_rate) {x₀ xStar : S → ℝ}
    (hLaSalle : SatisfiesLaSalleOn N d.Vdot R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar)
    (hloc_bdd : ∃ r₀ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < r₀ → Bornology.IsBounded (y '' Ici 0)) :
    IsAsymptoticallyStable N R_rate x₀ xStar := by
  have hPStab := lyap_pointStable d hIso
  obtain ⟨_, r, hr_pos, hr_iso⟩ := (isIsolatedEquilibrium_def _ _ _ _).mp hIso
  obtain ⟨r₀, hr₀_pos, hr₀_bdd⟩ := hloc_bdd
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    ((isPointLyapunovStable_def _ _ _ _).mp hPStab).2 (r / 2) (half_pos hr_pos)
  refine (isAsymptoticallyStable_def _ _ _ _).mpr ⟨hPStab, min δ r₀, lt_min hδ_pos hr₀_pos,
    fun y hy hy0 hlt ↦ ?_⟩
  have hbd : Bornology.IsBounded (y '' Ici 0) := hr₀_bdd y hy hy0 (hlt.trans_le (min_le_right _ _))
  have hclose : ∀ t ≥ 0, dist (y t) xStar < r / 2 :=
    fun t ht ↦ hδ y hy hy0 (hlt.trans_le (min_le_left _ _)) t ht
  have hinf := (lyap_lasalle_convergence hR d hLaSalle hy hy0 hbd).2
  rw [Metric.tendsto_atTop] at hinf ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hinf (min ε (r / 2)) (lt_min hε (half_pos hr_pos))
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T 0).trans ht
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hinf_lt : Metric.infDist (y t) (N.equilibriumSet R_rate x₀) < min ε (r / 2) := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hT t htT
  obtain ⟨e, heE, hde⟩ := (Metric.infDist_lt_iff
    ((lyap_lasalle_convergence hR d hLaSalle hy hy0 hbd).1)).mp hinf_lt
  have he_eq : e = xStar := hr_iso e heE <| by
    have := hclose t ht0; have := hde.trans_le (min_le_right ε (r / 2))
    linarith [dist_triangle e (y t) xStar, dist_comm e (y t)]
  exact he_eq ▸ hde.trans_le (min_le_left ε (r / 2))

private lemma lyap_global_stability {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {R_rate : (S → ℝ) → (R → ℝ)} (hR : IsAdmissibleKinetics N R_rate)
    (d : LyapData S R N R_rate) {x₀ xStar : S → ℝ}
    (hLaSalle : SatisfiesLaSalleOn N d.Vdot R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar)
    (hall : ∀ y₀ ∈ N.stoichClass x₀,
      ∃ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y ∧ y 0 = y₀ ∧ Bornology.IsBounded (y '' Ici 0)) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar := by
  have hIso' := (isIsolatedEquilibrium_def _ _ _ _).mp hIso
  obtain ⟨hxStar_eq, r, hr_pos, hr_iso⟩ := hIso'
  have hAsym := lyap_isolated_asymptoticallyStable hR d hLaSalle hIso
    ⟨1, zero_lt_one, fun y hy hy0 _ ↦ by
      obtain ⟨y', hy', hy'0, hbd'⟩ := hall (y 0) hy0
      have heq : EqOn y y' (Ici 0) := fun t ht ↦ isCRNSolution_unique N hR hy hy' hy'0.symm t ht
      simpa only [Set.image_congr heq] using hbd'⟩
  obtain ⟨hPStab, δ_asym, hδ_asym_pos, hδ_asym⟩ := (isAsymptoticallyStable_def _ _ _ _).mp hAsym
  let B_star : Set (S → ℝ) := {y₀ ∈ N.stoichClass x₀ |
    ∃ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y ∧ y 0 = y₀ ∧ Tendsto y atTop (𝓝 xStar)}
  let B_comp : Set (S → ℝ) := N.stoichClass x₀ \ B_star
  have hU_star : ∀ y₀ ∈ B_star, ∃ η > 0, ∀ z₀ ∈ N.stoichClass x₀, dist z₀ y₀ < η → z₀ ∈ B_star := by
    rintro y₀ ⟨hy₀_sc, y, hy, rfl, hy_lim⟩
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hy_lim (δ_asym / 2) (half_pos hδ_asym_pos)
    have hT0 : 0 ≤ max T 0 := le_max_right T 0
    obtain ⟨η, hη_pos, hη⟩ := continuous_dependence_isCRNSolution N hR hy hT0
      (half_pos hδ_asym_pos)
    refine ⟨η, hη_pos, fun z₀ hz₀_sc hz₀_dist ↦ ⟨hz₀_sc, ?_⟩⟩
    obtain ⟨z, hz, hz0, _⟩ := hall z₀ hz₀_sc
    refine ⟨z, hz, hz0, ?_⟩
    have hzT_dist : dist (z (max T 0)) xStar < δ_asym := by
      have h1 := hη z hz (hz0.symm ▸ hz₀_dist) (max T 0) (right_mem_Icc.mpr hT0)
      have h2 := hT (max T 0) (le_max_left T 0)
      linarith [dist_triangle (z (max T 0)) (y (max T 0)) xStar]
    have hshift_lim := hδ_asym (fun s ↦ z (max T 0 + s)) (isCRNSolution_shift N hz hT0)
      (by simpa only [add_zero] using
        stoichClass_invariant N hz (hz0.symm ▸ hz₀_sc) (max T 0) hT0)
      (by simpa only [add_zero] using hzT_dist)
    rw [Metric.tendsto_atTop] at hshift_lim ⊢
    intro ε hε; obtain ⟨S₁, hS₁⟩ := hshift_lim ε hε
    refine ⟨max T 0 + max S₁ 0, fun t ht ↦ ?_⟩
    have hs : max S₁ 0 ≤ t - max T 0 := by linarith
    simpa only [add_sub_cancel] using hS₁ (t - max T 0) ((le_max_left S₁ 0).trans hs)
  have hU_comp : ∀ y₀ ∈ B_comp, ∃ η > 0, ∀ z₀ ∈ N.stoichClass x₀, dist z₀ y₀ < η → z₀ ∈ B_comp := by
    rintro y₀ ⟨hy₀_sc, hy₀_not⟩
    obtain ⟨y, hy, rfl, hbdd⟩ := hall y₀ hy₀_sc
    have hK_comp : IsCompact (closure (y '' Ici 0)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    have hΩ_ne : (ODE.omegaLimitSet y).Nonempty :=
      ODE.nonempty_omegaLimitSet_of_isCompact_closure hK_comp
    have hΩ_sub : ODE.omegaLimitSet y ⊆ N.equilibriumSet R_rate x₀ := fun z hzΩ ↦ by
      obtain ⟨xtilde, τ, hτ0, hτ_top, hxt0, hxtK, hxt_lim, hxt_sol⟩ :=
        exists_shiftedLimitCurve_at_mem_omegaLimitSet hR hy hK_comp
          (fun t ht ↦ subset_closure ⟨t, ht, rfl⟩)
          (closure_minimal (fun _ ⟨t, ht, ht_eq⟩ ↦ ht_eq ▸ ((N.mem_stoichClass_iff).mp
            (stoichClass_invariant N hy hy₀_sc t ht)).1) (isClosed_nonnegOrthant S)) hzΩ
      have hK_sc : closure (y '' Ici 0) ⊆ N.stoichClass x₀ := closure_minimal
        (fun _ ⟨t, ht, ht_eq⟩ ↦ ht_eq ▸ stoichClass_invariant N hy hy₀_sc t ht)
        (isClosed_stoichClass N x₀)
      have hyK : ∀ s ≥ 0, y s ∈ closure (y '' Ici 0) := fun s hs ↦ subset_closure ⟨s, hs, rfl⟩
      have hconst : ∀ t ≥ 0, d.V (xtilde t) = d.V (xtilde 0) := fun t ht ↦
        Dynamics.lasalle_constancy_of_antitoneOn hyK
          hxtK hτ0 hτ_top hxt_lim
          (d.hV_cont.mono fun _ h ↦ ((N.mem_stoichClass_iff).mp (hK_sc h)).1)
          (d.hV_anti hy) ht
      have hVdot0 : ∀ t ≥ 0, d.Vdot (xtilde t) = 0 := fun t ht ↦ by
        have h0 : Real.upperRightDini (fun s ↦ d.V (xtilde s)) t = 0 := by
          rw [← Real.upperRightDini_const (d.V (xtilde 0)) t]
          exact Real.upperRightDini_congr (Eventually.mono self_mem_nhdsWithin fun s hs ↦
            hconst s (ht.trans hs.le)) (hconst t ht)
        exact le_antisymm (d.hVdot_le (xtilde t) ((N.mem_stoichClass_iff).mp (hK_sc (hxtK t ht))).1)
          (EReal.coe_nonneg.mp (h0 ▸ d.hV_dini hxt_sol ht))
      exact hxt0 ▸ ((satisfiesLaSalleOn_def N d.Vdot R_rate x₀).mp hLaSalle) xtilde hxt_sol
        (fun t ht ↦ ⟨hVdot0 t ht, hK_sc (hxtK t ht)⟩) 0 le_rfl
    have hxStar_not_Ω : xStar ∉ ODE.omegaLimitSet y := fun hxΩ ↦ by
      have hconn := ODE.isConnected_omegaLimitSet_of_isCompact_closure
        (fun t ht ↦ (((N.isCRNSolution_def R_rate y).mp hy).2 t ht).continuousWithinAt) hK_comp
      have hsub_eq : ODE.omegaLimitSet y = {xStar} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr hxΩ)
        have hcov : ODE.omegaLimitSet y ⊆
            Metric.ball xStar r ∪ (Metric.closedBall xStar (r / 2))ᶜ :=
          fun w _ ↦ by
            by_cases hd : dist w xStar < r
            · exact Or.inl hd
            · exact Or.inr (by simp [Metric.mem_closedBall]; linarith [half_lt_self hr_pos])
        have hopen_or := hconn.isPreconnected (Metric.ball xStar r)
          (Metric.closedBall xStar (r / 2))ᶜ
          Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hcov
        by_contra hnot
        obtain ⟨w, hwΩ, hwn⟩ := not_subset.mp hnot
        have hw_out : w ∈ (Metric.closedBall xStar (r / 2))ᶜ := by
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le]
          by_contra! hle; exact hwn (hr_iso w (hΩ_sub hwΩ) (hle.trans_lt (half_lt_self hr_pos)))
        obtain ⟨z, hzΩ, hz1, hz2⟩ := hopen_or ⟨xStar, hxΩ, Metric.mem_ball_self hr_pos⟩
          ⟨w, hwΩ, hw_out⟩
        exact hz2 ((hr_iso z (hΩ_sub hzΩ) hz1).symm ▸
          Metric.mem_closedBall_self (half_pos hr_pos).le)
      have hlim := ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hK_comp
      rw [hsub_eq] at hlim
      exact hy₀_not ⟨hy₀_sc, y, hy, rfl, by
        simpa [Metric.infDist_singleton, tendsto_iff_dist_tendsto_zero] using hlim⟩
    obtain ⟨zStar, hzStar_Ω⟩ := hΩ_ne
    have hzStar_dist : r ≤ dist zStar xStar := by
      by_contra! hlt; exact hxStar_not_Ω (hr_iso zStar (hΩ_sub hzStar_Ω) hlt ▸ hzStar_Ω)
    let A : Set (S → ℝ) := {w ∈ N.stoichClass x₀ | r / 3 ≤ dist w xStar ∧ dist w xStar ≤ 2 * r / 3}
    have hA_comp : IsCompact A := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_stoichClass N x₀).inter ((isClosed_le continuous_const
        (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)))
      (Metric.isBounded_closedBall.subset fun _ hw ↦ hw.2.2)
    have hV_A : ContinuousOn d.V A := d.hV_cont.mono fun _ hw ↦ ((N.mem_stoichClass_iff).mp hw.1).1
    have hA_pos : ∀ w ∈ A, 0 < d.V w := fun w hw ↦ lyap_V_pos_of_mem_stoichClass d hw.1 fun hE ↦ by
      have hweq := hr_iso w hE (hw.2.2.trans_lt (by linarith))
      have hdist0 : dist w xStar = 0 := by rw [hweq, dist_self]
      linarith [hw.2.1]
    obtain ⟨m_A, hm_A_pos, hm_A_le⟩ : ∃ m_A > 0, ∀ w ∈ A, m_A ≤ d.V w := by
      by_cases h : A.Nonempty
      · obtain ⟨w₀, hw₀, hw₀_min⟩ := hA_comp.exists_isMinOn h hV_A
        exact ⟨d.V w₀, hA_pos w₀ hw₀, fun w hw ↦ hw₀_min hw⟩
      · exact ⟨1, zero_lt_one, fun w hw ↦ absurd ⟨w, hw⟩ h⟩
    have hzStar_V0 : d.V zStar = 0 := (d.hV_zero zStar ((N.mem_stoichClass_iff).mp
      ((N.mem_equilibriumSet_iff).mp (hΩ_sub hzStar_Ω)).1).1).mpr
      (N.drift_def R_rate zStar ▸ ((N.mem_equilibriumSet_iff).mp (hΩ_sub hzStar_Ω)).2)
    have hV_cont_at : ContinuousWithinAt d.V (N.stoichClass x₀) zStar :=
      (d.hV_cont zStar ((N.mem_stoichClass_iff).mp ((N.mem_equilibriumSet_iff).mp
        (hΩ_sub hzStar_Ω)).1).1).mono fun _ h ↦ ((N.mem_stoichClass_iff).mp h).1
    obtain ⟨δ_z, hδ_z_pos, hδ_z⟩ := Metric.continuousWithinAt_iff.mp hV_cont_at (m_A / 2)
      (half_pos hm_A_pos)
    obtain ⟨T, hT0, hT_dist⟩ : ∃ T ≥ 0, dist (y T) zStar < min (r / 6) δ_z := by
      obtain ⟨t, ht0, _, ht_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hzStar_Ω
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht_lim (min (r / 6) δ_z)
        (lt_min (by positivity) hδ_z_pos)
      exact ⟨t k, ht0 k, hk k le_rfl⟩
    have hyT_dist : 5 * r / 6 < dist (y T) xStar := by
      have := hT_dist.trans_le (min_le_left _ _)
      linarith [dist_triangle zStar (y T) xStar, dist_comm zStar (y T)]
    have hyT_V : d.V (y T) < m_A / 2 := by
      have h := hδ_z (stoichClass_invariant N hy hy₀_sc T hT0) (hT_dist.trans_le (min_le_right _ _))
      rwa [hzStar_V0, Real.dist_eq, sub_zero,
        abs_of_nonneg (d.hV_nn (y T) ((N.mem_stoichClass_iff).mp
          (stoichClass_invariant N hy hy₀_sc T hT0)).1)] at h
    have hV_yT_cont : ContinuousWithinAt d.V (N.stoichClass x₀) (y T) :=
      (d.hV_cont (y T) ((N.mem_stoichClass_iff).mp
        (stoichClass_invariant N hy hy₀_sc T hT0)).1).mono fun _ h ↦
        ((N.mem_stoichClass_iff).mp h).1
    obtain ⟨δ_T, hδ_T_pos, hδ_T⟩ := Metric.continuousWithinAt_iff.mp hV_yT_cont (m_A / 2)
      (half_pos hm_A_pos)
    obtain ⟨η, hη_pos, hη⟩ := continuous_dependence_isCRNSolution N hR hy hT0
      (lt_min (by positivity : (0 : ℝ) < r / 6) hδ_T_pos)
    refine ⟨η, hη_pos, fun z₀ hz₀_sc hz₀_dist ↦ ⟨hz₀_sc, ?_⟩⟩
    rintro ⟨-, z, hz, rfl, hz_lim⟩
    have hzT_sc := stoichClass_invariant N hz hz₀_sc T hT0
    have hzT_close := hη z hz hz₀_dist T (right_mem_Icc.mpr hT0)
    have hzT_dist : 2 * r / 3 < dist (z T) xStar := by
      have := hzT_close.trans_le (min_le_left _ _)
      linarith [dist_triangle (y T) (z T) xStar, dist_comm (y T) (z T)]
    have hzT_V : d.V (z T) < m_A := by
      have h := hδ_T hzT_sc (hzT_close.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hz_lim (r / 3) (by positivity)
    let t' : ℝ := max N₀ (T + 1)
    have ht'_gt : T < t' := by dsimp [t']; linarith [le_max_right N₀ (T + 1)]
    have ht' : dist (z t') xStar < r / 3 := hN₀ t' (le_max_left N₀ (T + 1))
    have hz_cont : ContinuousOn z (Icc T t') := fun s hs ↦
      (((N.isCRNSolution_def R_rate z).mp hz).2 s (hT0.trans hs.1)).continuousWithinAt.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))
    have ⟨s, hs, hs_eq⟩ : ∃ s ∈ Icc T t', dist (z s) xStar = r / 2 :=
      intermediate_value_Icc' ht'_gt.le
        (fun u hu ↦ (hz_cont u hu).dist continuousWithinAt_const) ⟨by linarith, by linarith⟩
    have hsA : z s ∈ A := ⟨stoichClass_invariant N hz hz₀_sc s (hT0.trans hs.1),
      by linarith [hs_eq], by linarith [hs_eq]⟩
    have hms : m_A ≤ d.V (z s) := hm_A_le (z s) hsA
    have hzs_lt : d.V (z s) < m_A :=
      (d.hV_anti hz (mem_Ici.mpr hT0) (mem_Ici.mpr (hT0.trans hs.1)) hs.1).trans_lt hzT_V
    linarith
  have hxStar_B : xStar ∈ B_star := ⟨((N.mem_equilibriumSet_iff).mp hxStar_eq).1,
    fun _ ↦ xStar, isCRNSolution_const_of_mem_equilibriumSet N hxStar_eq, rfl, tendsto_const_nhds⟩
  have hB_open : IsOpen (Subtype.val ⁻¹' B_star : Set (N.stoichClass x₀)) :=
    Metric.isOpen_iff.mpr fun ⟨y₀, hy₀⟩ hy₀B ↦ by
      obtain ⟨η, hη_pos, hη⟩ := hU_star y₀ hy₀B
      exact ⟨η, hη_pos, fun ⟨z₀, hz₀⟩ hdz ↦ hη z₀ hz₀ hdz⟩
  have hBc_open : IsOpen (Subtype.val ⁻¹' B_star : Set (N.stoichClass x₀))ᶜ :=
    Metric.isOpen_iff.mpr fun ⟨y₀, hy₀⟩ hy₀Bc ↦ by
      obtain ⟨η, hη_pos, hη⟩ := hU_comp y₀ ⟨hy₀, hy₀Bc⟩
      exact ⟨η, hη_pos, fun ⟨z₀, hz₀⟩ hdz hbad ↦ (hη z₀ hz₀ hdz).2 hbad⟩
  have hconn_sc : PreconnectedSpace (N.stoichClass x₀) :=
    Subtype.preconnectedSpace (convex_stoichClass N x₀).isPreconnected
  have hclopen : IsClopen (Subtype.val ⁻¹' B_star : Set (N.stoichClass x₀)) :=
    ⟨isOpen_compl_iff.mp hBc_open, hB_open⟩
  have hU_eq : (Subtype.val ⁻¹' B_star : Set (N.stoichClass x₀)) = Set.univ :=
    hclopen.eq_univ ⟨⟨xStar, ((N.mem_equilibriumSet_iff).mp hxStar_eq).1⟩, hxStar_B⟩
  have hall_B : ∀ y₀ ∈ N.stoichClass x₀, y₀ ∈ B_star := fun y₀ hy₀ ↦
    (Set.ext_iff.mp hU_eq ⟨y₀, hy₀⟩).mpr trivial
  refine ⟨Set.ext fun e ↦ ⟨fun he ↦ by
    obtain ⟨-, y, hy, hy0, hy_lim⟩ := hall_B e ((N.mem_equilibriumSet_iff).mp he).1
    have hconst := isCRNSolution_unique N hR hy (isCRNSolution_const_of_mem_equilibriumSet N he) hy0
    have he_lim : Tendsto (fun _ : ℝ ↦ e) atTop (𝓝 xStar) :=
      hy_lim.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ hconst t ht)
    exact tendsto_nhds_unique tendsto_const_nhds he_lim, fun he ↦ by
      rw [mem_singleton_iff.mp he]; exact hxStar_eq⟩,
    (isGloballyAsymptoticallyStableOn_def _ _ _ _ _).mpr ⟨hPStab, fun y hy hy0 ↦ by
      obtain ⟨-, y', hy', hy'0, hy'_lim⟩ := hall_B (y 0) hy0
      exact hy'_lim.congr' ((eventually_ge_atTop 0).mono fun t ht ↦
        (isCRNSolution_unique N hR hy hy' hy'0.symm t ht).symm)⟩⟩

/-- **Theorem 2(1), pointwise (`\ref{th.lyap}`)**: under a partition PWLR Lyapunov function, every
isolated equilibrium relative to $\mathscr{C}_{x_0}$ is pointwise Lyapunov stable. -/
theorem isPointLyapunovStable_of_isIsolatedEquilibrium {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    IsPointLyapunovStable N R_rate x₀ xStar :=
  lyap_pointStable (mkPWLRData N Part C Vtilde hL hR) hIso

/-- **Theorem 2(1), pointwise (`\ref{th.lyap}`)**: under a convex PWLR Lyapunov function, every
isolated equilibrium relative to $\mathscr{C}_{x_0}$ is pointwise Lyapunov stable. -/
theorem isPointLyapunovStable_cvx_of_isIsolatedEquilibrium {S R K : Type*} [Fintype S]
    [DecidableEq S] [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    IsPointLyapunovStable N R_rate x₀ xStar :=
  lyap_pointStable (mkCvxData N C hL hR) hIso

/-- **Theorem 2(1), set-wise (`\ref{th.lyap}`)**: under a partition PWLR Lyapunov function, any
nonempty bounded equilibrium set $E_{x_0}$ is Lyapunov stable relative to $\mathscr{C}_{x_0}$. -/
theorem isSetLyapunovStable_of_nonempty_isBounded {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hE_ne : (N.equilibriumSet R_rate x₀).Nonempty)
    (hE_bdd : Bornology.IsBounded (N.equilibriumSet R_rate x₀)) :
    IsSetLyapunovStable N R_rate x₀ :=
  lyap_setStable hR (mkPWLRData N Part C Vtilde hL hR) hE_ne hE_bdd

/-- **Theorem 2(1), bounded class (`\ref{th.lyap}`)**: when $\mathscr{C}_{x_0}$ is bounded, a
partition PWLR Lyapunov function automatically guarantees set-wise Lyapunov stability of
$E_{x_0}$. -/
theorem isSetLyapunovStable_of_isBounded_stoichClass {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hx₀ : x₀ ∈ nonnegOrthant S) (hbdd : Bornology.IsBounded (N.stoichClass x₀)) :
    IsSetLyapunovStable N R_rate x₀ :=
  isSetLyapunovStable_of_nonempty_isBounded N Part C Vtilde hL hR
    (nonempty_equilibriumSet_of_isBounded_stoichClass N hR hx₀ hbdd)
    (hbdd.subset fun _ h ↦ ((N.mem_equilibriumSet_iff).mp h).1)

/-- **Theorem 2(1), set-wise (`\ref{th.lyap}`)**: under a convex PWLR Lyapunov function, any
nonempty bounded equilibrium set $E_{x_0}$ is Lyapunov stable relative to $\mathscr{C}_{x_0}$. -/
theorem isSetLyapunovStable_cvx_of_nonempty_isBounded {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hE_ne : (N.equilibriumSet R_rate x₀).Nonempty)
    (hE_bdd : Bornology.IsBounded (N.equilibriumSet R_rate x₀)) :
    IsSetLyapunovStable N R_rate x₀ :=
  lyap_setStable hR (mkCvxData N C hL hR) hE_ne hE_bdd

/-- **Theorem 2(1), bounded class (`\ref{th.lyap}`)**: when $\mathscr{C}_{x_0}$ is bounded, a
convex PWLR Lyapunov function automatically guarantees set-wise Lyapunov stability of $E_{x_0}$. -/
theorem isSetLyapunovStable_cvx_of_isBounded_stoichClass {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hx₀ : x₀ ∈ nonnegOrthant S) (hbdd : Bornology.IsBounded (N.stoichClass x₀)) :
    IsSetLyapunovStable N R_rate x₀ :=
  isSetLyapunovStable_cvx_of_nonempty_isBounded N C hL hR
    (nonempty_equilibriumSet_of_isBounded_stoichClass N hR hx₀ hbdd)
    (hbdd.subset fun _ h ↦ ((N.mem_equilibriumSet_iff).mp h).1)

/-- **Theorem 2(2), LaSalle convergence (`\ref{th.lyap}`)**: under a partition PWLR Lyapunov
function satisfying LaSalle's condition, every bounded trajectory in $\mathscr{C}_{x_0}$ satisfies
$\mathrm{dist}(x(t), E_{x_0}) \to 0$. -/
theorem theorem2_lasalle_convergence {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hLaSalle : SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) (hx0 : x 0 ∈ N.stoichClass x₀)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    (N.equilibriumSet R_rate x₀).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (N.equilibriumSet R_rate x₀)) atTop (𝓝 0) :=
  lyap_lasalle_convergence hR (mkPWLRData N Part C Vtilde hL hR)
    ((mkPWLRData_Vdot N Part C Vtilde hL hR).symm ▸ hLaSalle) hx hx0 hbdd

/-- **Theorem 2(2), LaSalle convergence (`\ref{th.lyap}`)**: under a convex PWLR Lyapunov function
satisfying LaSalle's condition, every bounded trajectory in $\mathscr{C}_{x_0}$ satisfies
$\mathrm{dist}(x(t), E_{x_0}) \to 0$. -/
theorem theorem2_lasalle_convergence_cvx {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hLaSalle : SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀)
    {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) (hx0 : x 0 ∈ N.stoichClass x₀)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    (N.equilibriumSet R_rate x₀).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (N.equilibriumSet R_rate x₀)) atTop (𝓝 0) :=
  lyap_lasalle_convergence hR (mkCvxData N C hL hR)
    ((mkCvxData_Vdot N C hL hR).symm ▸ hLaSalle) hx hx0 hbdd

/-- **Theorem 2(2), local asymptotic stability (`\ref{th.lyap}`)**: under a partition PWLR Lyapunov
function satisfying LaSalle's condition and local boundedness, any isolated equilibrium relative to
$\mathscr{C}_{x_0}$ is asymptotically stable. -/
theorem theorem2_isolated_asymptoticallyStable {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hLaSalle : SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar)
    (hloc_bdd : ∃ r₀ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < r₀ → Bornology.IsBounded (y '' Ici 0)) :
    IsAsymptoticallyStable N R_rate x₀ xStar :=
  lyap_isolated_asymptoticallyStable hR (mkPWLRData N Part C Vtilde hL hR)
    ((mkPWLRData_Vdot N Part C Vtilde hL hR).symm ▸ hLaSalle) hIso hloc_bdd

/-- **Theorem 2(2), local asymptotic stability (`\ref{th.lyap}`)**: under a convex PWLR Lyapunov
function satisfying LaSalle's condition and local boundedness, any isolated equilibrium relative to
$\mathscr{C}_{x_0}$ is asymptotically stable. -/
theorem theorem2_isolated_asymptoticallyStable_cvx {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hLaSalle : SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar)
    (hloc_bdd : ∃ r₀ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < r₀ → Bornology.IsBounded (y '' Ici 0)) :
    IsAsymptoticallyStable N R_rate x₀ xStar :=
  lyap_isolated_asymptoticallyStable hR (mkCvxData N C hL hR)
    ((mkCvxData_Vdot N C hL hR).symm ▸ hLaSalle) hIso hloc_bdd

/-- **Theorem 2 (`\ref{th.lyap}`)**: combined statement of Lyapunov's Second Method for partition
PWLR Lyapunov functions (parts 1 and 2). -/
theorem theorem2_lyap {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} (hx₀ : x₀ ∈ nonnegOrthant S) (hbdd : Bornology.IsBounded (N.stoichClass x₀)) :
    IsSetLyapunovStable N R_rate x₀ ∧
      (SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀ →
        (∀ x : ℝ → S → ℝ, N.IsCRNSolution R_rate x → x 0 ∈ N.stoichClass x₀ →
          Tendsto (fun t ↦ Metric.infDist (x t) (N.equilibriumSet R_rate x₀)) atTop (𝓝 0)) ∧
        ∀ xStar : S → ℝ, IsIsolatedEquilibrium N R_rate x₀ xStar →
          IsAsymptoticallyStable N R_rate x₀ xStar) := by
  refine ⟨isSetLyapunovStable_of_isBounded_stoichClass N Part C Vtilde hL hR hx₀ hbdd,
    fun hLaSalle ↦ ⟨fun x hx hx0 ↦ (theorem2_lasalle_convergence N Part C Vtilde hL hR hLaSalle
      hx hx0 (hbdd.subset (by
        rintro _ ⟨t, ht, rfl⟩; exact stoichClass_invariant N hx hx0 t ht))).2,
      fun xStar hIso ↦ theorem2_isolated_asymptoticallyStable N Part C Vtilde hL hR hLaSalle hIso
        ⟨1, zero_lt_one, fun y hy hy0 _ ↦ hbdd.subset
          (by rintro _ ⟨t, ht, rfl⟩; exact stoichClass_invariant N hy hy0 t ht)⟩⟩⟩

/-- **Corollary 3 (`\ref{cor1}`)**: under a partition PWLR Lyapunov function satisfying LaSalle's
condition and boundedness of all trajectories in $\mathscr{C}_{x_0}$, any isolated equilibrium $x^*
\in E_{x_0}$ is unique ($E_{x_0} = \{x^*\}$) and globally asymptotically stable relative to
$\mathscr{C}_{x_0}$. -/
theorem corollary3_global_stability {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hLaSalle : SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar)
    (hall : ∀ y₀ ∈ N.stoichClass x₀,
      ∃ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y ∧ y 0 = y₀ ∧ Bornology.IsBounded (y '' Ici 0)) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar :=
  lyap_global_stability hR (mkPWLRData N Part C Vtilde hL hR)
    ((mkPWLRData_Vdot N Part C Vtilde hL hR).symm ▸ hLaSalle) hIso hall

/-- **Corollary 3 (`\ref{cor1}`)**: under a convex PWLR Lyapunov function satisfying LaSalle's
condition and boundedness of all trajectories in $\mathscr{C}_{x_0}$, any isolated equilibrium $x^*
\in E_{x_0}$ is unique ($E_{x_0} = \{x^*\}$) and globally asymptotically stable relative to
$\mathscr{C}_{x_0}$. -/
theorem corollary3_global_stability_cvx {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hLaSalle : SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar)
    (hall : ∀ y₀ ∈ N.stoichClass x₀,
      ∃ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y ∧ y 0 = y₀ ∧ Bornology.IsBounded (y '' Ici 0)) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar :=
  lyap_global_stability hR (mkCvxData N C hL hR)
    ((mkCvxData_Vdot N C hL hR).symm ▸ hLaSalle) hIso hall

/-- **Corollary 3 on bounded $\mathscr{C}_{x_0}$**: global ODE existence and boundedness are
automatic, so any isolated equilibrium is unique and globally asymptotically stable on
$\mathscr{C}_{x_0}$. -/
theorem corollary3_of_isBounded_stoichClass {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hbdd : Bornology.IsBounded (N.stoichClass x₀))
    (hLaSalle : SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar :=
  corollary3_global_stability N Part C Vtilde hL hR hLaSalle hIso fun y₀ hy₀ ↦ by
    obtain ⟨y, hy, hy0⟩ := exists_isCRNSolution_of_isBounded_stoichClass N hR hbdd hy₀
    exact ⟨y, hy, hy0, hbdd.subset (by
      rintro _ ⟨t, ht, rfl⟩; exact stoichClass_invariant N hy (hy0 ▸ hy₀) t ht)⟩

/-- **Corollary 3 on bounded $\mathscr{C}_{x_0}$ (convex PWLR)**: any isolated equilibrium is
unique and globally asymptotically stable on $\mathscr{C}_{x_0}$. -/
theorem corollary3_cvx_of_isBounded_stoichClass {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    {x₀ xStar : S → ℝ} (hbdd : Bornology.IsBounded (N.stoichClass x₀))
    (hLaSalle : SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar :=
  corollary3_global_stability_cvx N C hL hR hLaSalle hIso fun y₀ hy₀ ↦ by
    obtain ⟨y, hy, hy0⟩ := exists_isCRNSolution_of_isBounded_stoichClass N hR hbdd hy₀
    exact ⟨y, hy, hy0, hbdd.subset (by
      rintro _ ⟨t, ht, rfl⟩; exact stoichClass_invariant N hy (hy0 ▸ hy₀) t ht)⟩

/-- **Corollary 3 for conservative networks**: global asymptotic stability on $\mathscr{C}_{x_0}$
is automatic from `N.IsConservative`. -/
theorem corollary3_of_isConservative {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Finite P] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (Vtilde : (R → ℝ) → ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsPWLRLyapunovOn N Part C Vtilde R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hcons : N.IsConservative) {x₀ xStar : S → ℝ}
    (hLaSalle : SatisfiesLaSalleOn N (pwlrDot Part C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar :=
  corollary3_of_isBounded_stoichClass N Part C Vtilde hL hR
    (isBounded_stoichClass_of_isConservative N hcons x₀) hLaSalle hIso

/-- **Corollary 3 for conservative networks (convex PWLR)**: global asymptotic stability on
$\mathscr{C}_{x_0}$ is automatic from `N.IsConservative`. -/
theorem corollary3_cvx_of_isConservative {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) {R_rate : (S → ℝ) → (R → ℝ)}
    (hL : IsCvxPWLRLyapunovOn N C R_rate) (hR : IsAdmissibleKinetics N R_rate)
    (hcons : N.IsConservative) {x₀ xStar : S → ℝ}
    (hLaSalle : SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀)
    (hIso : IsIsolatedEquilibrium N R_rate x₀ xStar) :
    N.equilibriumSet R_rate x₀ = {xStar} ∧
      IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar :=
  corollary3_cvx_of_isBounded_stoichClass N C hL hR
    (isBounded_stoichClass_of_isConservative N hcons x₀) hLaSalle hIso

end Papers.arxiv_1407_0662
