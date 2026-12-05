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

public import Papers.arxiv_1407_0662.LyapunovStability
public import Papers.arxiv_1407_0662.LaSalleProposition

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Section V.C: Max--Min PWLR Lyapunov Functions (Theorems 13 and 14)

Formalizes Section V.C of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`, L652--679,
Appendix proofs L1115--1149):
- **Theorem 13 (`\ref{th.maxmin}`)**: max--min convex PWLR Lyapunov function (`maxMinMatrix`),
  monotonicity of scaled extremal rates, LaSalle's interior condition under common ancestors,
  and for conservative networks: no critical siphons, automatic common ancestors, persistence,
  full LaSalle invariance, and uniqueness/GAS of isolated equilibria.
- **Theorem 14 (`\ref{th2}`)**: reversible extension (`addReverseReactions`) on
  `uniqueInputProductReactions` with net-flux Lyapunov function (`netFluxMatrix`), plus an
  explicit counterexample (`theorem14_column_condition_counterexample`) to the column-count slip
  in L673.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

/-! ## Shared Dini Monotonicity, Baire Category, and Shifted-Limit Helpers -/
private lemma sup'_neg_eq_neg_inf' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -f j) =
      -(Finset.univ.inf' Finset.univ_nonempty f) := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ neg_le_neg (Finset.inf'_le f (Finset.mem_univ j))) ?_
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [hs]; exact Finset.le_sup' (f := fun j ↦ -f j) (Finset.mem_univ s)
private lemma upperRightDini_lip1_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hLip : LipschitzWith 1 φ) {g : ℝ → E} {v : E} {t : ℝ}
    (hg : HasDerivWithinAt g v (Ici 0) t) (ht : 0 ≤ t)
    (hev : ∀ᶠ s in 𝓝[>] t, (φ (g t + (s - t) • v) - φ (g t)) / (s - t) ≤ 0) :
    Real.upperRightDini (fun s ↦ φ (g s)) t ≤ (0 : EReal) := by
  have herr : Tendsto (fun s ↦ ‖slope g t s - v‖) (𝓝[>] t) (𝓝 0) := by
    simpa using (((hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioi t ↦ lt_irrefl t h)).mp
      (hg.mono fun _ h ↦ ht.trans h.le)).sub_const v).norm
  have hle_eps : ∀ ε : ℝ, 0 < ε → Real.upperRightDini (fun s ↦ φ (g s)) t ≤ (ε : EReal) :=
    fun ε hε ↦ Filter.limsup_le_of_le (by isBoundedDefault) <| by
      filter_upwards [hev, self_mem_nhdsWithin, herr.eventually (Iio_mem_nhds hε)] with
        s hs hgt hs_err
      have hpos : 0 < s - t := sub_pos.mpr hgt
      have hvec : g s - (g t + (s - t) • v) = (s - t) • (slope g t s - v) := by
        rw [slope_def_module, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
      have hd := hLip.dist_le_mul (g s) (g t + (s - t) • v)
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, hvec, norm_smul,
        Real.norm_eq_abs, abs_of_pos hpos, mul_comm] at hd
      have h3 : (φ (g s) - φ (g t + (s - t) • v)) / (s - t) ≤ ‖slope g t s - v‖ :=
        (div_le_iff₀ hpos).mpr ((le_abs_self _).trans hd)
      refine EReal.coe_le_coe_iff.mpr ?_; rw [slope_def_field]
      calc (φ (g s) - φ (g t)) / (s - t)
          = (φ (g t + (s - t) • v) - φ (g t)) / (s - t) +
              (φ (g s) - φ (g t + (s - t) • v)) / (s - t) := by rw [← add_div, sub_add_sub_cancel']
        _ ≤ 0 + ‖slope g t s - v‖ := add_le_add hs h3
        _ ≤ ε := by linarith only [show ‖slope g t s - v‖ < ε from hs_err]
  rcases h : Real.upperRightDini (fun s ↦ φ (g s)) t with _ | _ | r
  · exact bot_le
  · exfalso; have h1 := hle_eps 1 zero_lt_one; rw [h] at h1
    exact not_le_of_gt (EReal.coe_lt_top _) h1
  · exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦ by
      have h' := hle_eps ε hε; rw [h] at h'
      have h'' : r ≤ ε := EReal.coe_le_coe_iff.mp h'; linarith only [h'']
/-- Danskin monotonicity criterion for $\max_j f_j(t)$ along a differentiable curve $f$. -/
theorem antitoneOn_finset_sup_of_hasDerivWithinAt {R : Type*} [Fintype R] [Nonempty R]
    {f f' : ℝ → R → ℝ} (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hle : ∀ t ≥ 0, ∀ k : R,
      f t k = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j) → f' t k ≤ 0) :
    AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j)) (Ici 0) := by
  let φ : (R → ℝ) → ℝ := fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
  have hLip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    have hsub : ∀ x y : R → ℝ, φ x - φ y ≤ ‖x - y‖ := fun x y ↦ by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      have h1 : x j - y j ≤ ‖x - y‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j)
      have h2 : y j ≤ φ y := Finset.le_sup' y (Finset.mem_univ j)
      have h3 : x j = φ x := hj.symm
      linarith only [h1, h2, h3]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    have h2 := hsub u₂ u₁; rw [norm_sub_rev] at h2; exact ⟨by linarith only [h2], hsub u₁ u₂⟩
  have hdini : ∀ t ≥ 0, Real.upperRightDini (fun s ↦ φ (f s)) t ≤ (0 : EReal) := fun t ht ↦ by
    let U_off : Set (R → ℝ) := ⋂ j : R, ⋂ (_ : f t j ≠ φ (f t)), {u : R → ℝ | u j < φ u}
    have hU_open : IsOpen U_off := isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply j) hLip.continuous
    have hev_U : ∀ᶠ s in 𝓝[>] t, f t + (s - t) • f' t ∈ U_off := nhdsWithin_le_nhds
      ((hU_open.preimage (continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const))).mem_nhds (by
          change f t + (t - t) • f' t ∈ U_off; rw [sub_self, zero_smul, add_zero]
          exact mem_iInter₂.mpr fun j hne ↦
            (Finset.le_sup' (f t) (Finset.mem_univ j)).lt_of_ne hne))
    refine upperRightDini_lip1_comp_le hLip (hf t ht) ht ?_
    filter_upwards [hev_U, self_mem_nhdsWithin] with s hsU hgt
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f t + (s - t) • f' t)
    have hjt : f t j = φ (f t) :=
      by_contra fun hne ↦ absurd hj (mem_iInter₂.mp hsU j hne).ne'
    have hnum : φ (f t + (s - t) • f' t) - φ (f t) = (s - t) * f' t j := by
      have hj' : φ (f t + (s - t) • f' t) = f t j + (s - t) * f' t j := hj
      linarith only [hj', hjt]
    rw [hnum, mul_div_cancel_left₀ _ (sub_pos.mpr hgt).ne']; exact hle t ht j hjt
  have hmono : MonotoneOn (fun t ↦ -φ (f t)) (Ici 0) :=
    Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ici 0)
      (hLip.continuous.comp_continuousOn fun t ht ↦ (hf t ht).continuousWithinAt).neg
      countable_empty fun t ht ↦ by
        rw [Real.upperRightDini_neg, EReal.neg_nonneg]
        exact (Real.lowerRightDini_le_upperRightDini _ _).trans (hdini t ht.1)
  exact fun _ ha _ hb hab ↦ neg_le_neg_iff.mp (hmono ha hb hab)
/-- Dual Danskin monotonicity criterion for $\min_j f_j(t)$ along a differentiable curve $f$. -/
theorem monotoneOn_finset_inf_of_hasDerivWithinAt {R : Type*} [Fintype R] [Nonempty R]
    {f f' : ℝ → R → ℝ} (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hge : ∀ t ≥ 0, ∀ k : R,
      f t k = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j) → 0 ≤ f' t k) :
    MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j)) (Ici 0) := by
  have hanti := antitoneOn_finset_sup_of_hasDerivWithinAt (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
    (fun t ht ↦ (hf t ht).neg) fun t ht k hk ↦ by
      have hk' : -f t k = -(Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j)) :=
        hk.trans (sup'_neg_eq_neg_inf' (f t))
      exact neg_nonpos.mpr (hge t ht k (neg_inj.mp hk'))
  intro t₁ ht₁ t₂ ht₂ hle
  have h := hanti ht₁ ht₂ hle
  change Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -f t₂ j) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -f t₁ j) at h
  rw [sup'_neg_eq_neg_inf', sup'_neg_eq_neg_inf', neg_le_neg_iff] at h
  exact h
private lemma continuousOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} {S : Set ℝ} (hg : ∀ j ∈ s, ContinuousOn (g j) S) :
    ContinuousOn (fun t ↦ s.sup' hs (fun j ↦ g j t)) S := by
  classical induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
      rw [show (fun x ↦ (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩ (fun j ↦ g j x)) =
          fun x ↦ g a x ⊔ t.sup' ht (fun j ↦ g j x) from funext fun x ↦ Finset.sup'_cons ht _]
      exact (hg a (Finset.mem_cons_self a t)).sup
        (ih fun j hj ↦ hg j (Finset.mem_cons.mpr (Or.inr hj)))
/-- Baire-category helper: on a nonempty open interval $(a, b) \subseteq (0, \infty)$, fixed
indices $q, s \in R$ achieve the maximum and minimum of a continuous curve $f$. -/
theorem exists_maxMin_on_open_interval {R : Type*} [Fintype R] [Nonempty R]
    {f : ℝ → R → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ∃ (q s : R) (a b : ℝ), 0 < a ∧ a < b ∧
      ∀ t ∈ Ioo a b, f t q = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j) ∧
        f t s = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j) := by
  let M : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j)
  let m : ℝ → ℝ := fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j)
  have hcj : ∀ j : R, ContinuousOn (fun t ↦ f t j) (Ioi 0) :=
    fun j ↦ (continuous_apply j).comp_continuousOn (hf.mono Ioi_subset_Ici_self)
  have hcM := continuousOn_finset_sup' Finset.univ_nonempty fun j _ ↦ hcj j
  have hcm : ContinuousOn m (Ioi 0) :=
    (show m = fun t ↦ -(Finset.univ.sup' Finset.univ_nonempty fun j ↦ -f t j) from
      funext fun t ↦ by rw [sup'_neg_eq_neg_inf', neg_neg]) ▸
      (continuousOn_finset_sup' Finset.univ_nonempty fun j _ ↦ (hcj j).neg).neg
  let F : R × R → Set (Ioi (0 : ℝ)) := fun p ↦ {t | f t.1 p.1 = M t.1 ∧ f t.1 p.2 = m t.1}
  have hF_cl : ∀ p : R × R, IsClosed (F p) := fun p ↦
    (isClosed_eq ((hcj p.1).comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hcM.comp_continuous continuous_subtype_val fun t ↦ t.2)).inter
    (isClosed_eq ((hcj p.2).comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hcm.comp_continuous continuous_subtype_val fun t ↦ t.2))
  have hcov : (⋃ p : R × R, F p) = Set.univ := Set.eq_univ_iff_forall.mpr fun t ↦ by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ f t.1 j)
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ f t.1 j)
    exact Set.mem_iUnion.mpr ⟨(q, s), hq.symm, hs.symm⟩
  have : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  obtain ⟨⟨q, s⟩, ⟨t₀, ht₀⟩, ht₀_int⟩ : ∃ p : R × R, (interior (F p)).Nonempty := by
    by_contra hno; push Not at hno
    have hdense : Dense (⋂ p : R × R, (F p)ᶜ) := dense_iInter_of_isOpen
      (fun p ↦ (hF_cl p).isOpen_compl) fun p ↦ by
        rw [dense_iff_closure_eq, closure_compl, hno p, compl_empty]
    have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩; obtain ⟨t, ht⟩ := hdense.nonempty
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ t); exact (Set.mem_iInter.mp ht p) hp
  obtain ⟨U, hU_open, hU_sub⟩ :=
    isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (F (q, s))))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open.inter isOpen_Ioi) t₀
    ⟨show (⟨t₀, ht₀⟩ : Ioi (0 : ℝ)) ∈ Subtype.val ⁻¹' U from hU_sub.symm ▸ ht₀_int, ht₀⟩
  refine ⟨q, s, t₀ - ε / 2, t₀ + ε / 2, (hball (a := t₀ - ε / 2)
      (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).2, by linarith,
    fun t ht ↦ ?_⟩
  have ht_sub := hball (a := t)
    (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  exact interior_subset (show (⟨t, ht_sub.2⟩ : Ioi (0 : ℝ)) ∈ interior (F (q, s)) from
    hU_sub ▸ ht_sub.1)
/-- Shifted-limit curve through $\bar{z} \in \omega(x)$ at $t = 1$ for an autonomous ODE
$\dot{x} = F(x)$ remaining in a compact set $K$. -/
theorem exists_shiftedLimitCurve_at_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {F : E → E} (hF : ContinuousOn F K)
    {x : ℝ → E} (hxK : ∀ t ≥ 0, x t ∈ K) (hxDeriv : ∀ t ≥ 0, HasDerivWithinAt x (F (x t)) (Ici 0) t)
    {z_bar : E} (hzΩ : z_bar ∈ ODE.omegaLimitSet x) :
    ∃ (y : ℝ → E) (τ : ℕ → ℝ), (∀ k, 0 ≤ τ k) ∧ Tendsto τ atTop atTop ∧ y 1 = z_bar ∧
      (∀ t ≥ 0, y t ∈ K) ∧ (∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (y t))) ∧
      (∀ t ≥ 0, HasDerivWithinAt y (F (y t)) (Ici 0) t) := by
  obtain ⟨τ₀, hτ₀_ge, hτ₀_top, hτ₀_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 1).mp hzΩ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨w_bar, ψ, hψ_mono, hψ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ (⟨x (τ₀ k - 1), hxK _ (by linarith [hτ₀_ge k])⟩ : K))
  let τ₁ : ℕ → ℝ := fun k ↦ τ₀ (ψ k) - 1
  have hτ₁_0 : ∀ k, 0 ≤ τ₁ k := fun k ↦ by dsimp [τ₁]; linarith [hτ₀_ge (ψ k)]
  have hτ₁_top : Tendsto τ₁ atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1) (hτ₀_top.comp hψ_mono.tendsto_atTop)).congr
      fun k ↦ by simp [τ₁, sub_eq_add_neg]
  have hw_lim : Tendsto (fun k ↦ x (τ₁ k)) atTop (𝓝 (w_bar : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hψ_lim
  have hz_lim : Tendsto (fun k ↦ x (τ₁ k + 1)) atTop (𝓝 z_bar) := by
    simpa only [Function.comp_def, τ₁, sub_add_cancel] using hτ₀_lim.comp hψ_mono.tendsto_atTop
  obtain ⟨M, hFK⟩ := (hK.image_of_continuousOn hF).isBounded.exists_norm_le
  have hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hxDeriv (fun r hr ↦ hFK _ ⟨x r, hxK r hr, rfl⟩) hs ht
  obtain ⟨L, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨x (τ₁ k + (q : ℝ)), hxK _ (add_nonneg (hτ₁_0 k) q.2)⟩ : K))
  let τ : ℕ → ℝ := τ₁ ∘ φ; have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hτ₁_0 (φ k)
  have hrat : ∀ q : {q : ℚ // 0 ≤ (q : ℝ)},
      Tendsto (fun k ↦ x (τ k + (q : ℝ))) atTop (𝓝 (L q : E)) :=
    fun q ↦ continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)
  have hM'pos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1)
  have hconv : ∀ t ≥ 0, ∃ u ∈ K, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 u) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete (fun k ↦ hxK _ (add_nonneg (hτ0 k) ht))
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn
      (lt_add_of_pos_right t (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hM'pos)))
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hstep : ∀ k, dist (x (τ k + t)) (x (τ k + (q : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖x (τ k + t) - x (τ k + (q : ℝ))‖
        _ ≤ M * |t - (q : ℝ)| := by
            simpa only [add_sub_add_left_eq_sub] using
              hxLip (τ k + q) (add_nonneg (hτ0 k) hq0) (τ k + t) (add_nonneg (hτ0 k) ht)
        _ ≤ max M 1 * |t - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp (hrat ⟨q, hq0⟩).cauchySeq (ε / 3) (by positivity)
    exact ⟨M₀, fun m hm n hn ↦ by
      linarith [dist_triangle4 (x (τ m + t)) (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) (x (τ n + t)),
        hstep m, hM₀ m hm n hn, (dist_comm (x (τ n + (q : ℝ))) (x (τ n + t))) ▸ hstep n]⟩
  let y : ℝ → E := Dynamics.shiftedLimitCurve x τ (F (w_bar : E))
  have hy0 := Dynamics.shiftedLimitCurve_zero_eq_of_tendsto (F (w_bar : E))
    (hw_lim.comp hφ_mono.tendsto_atTop)
  have hy_lim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (y t)) := fun t ht ↦ by
    obtain ⟨u, _, hu⟩ := hconv t ht
    simpa only [y, Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (F (w_bar : E)) ht hu]
      using hu
  exact ⟨y, τ, hτ0, hτ₁_top.comp hφ_mono.tendsto_atTop,
    tendsto_nhds_unique (hy_lim 1 zero_le_one) (hz_lim.comp hφ_mono.tendsto_atTop),
    fun t ht ↦ hK.isClosed.mem_of_tendsto (hy_lim t ht)
      (Eventually.of_forall fun k ↦ hxK _ (add_nonneg (hτ0 k) ht)), hy_lim, fun t ht ↦
      (Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous hK hxK hτ0 hF hxDeriv
        hy0 hy_lim ht).hasDerivWithinAt⟩

/-! ## Section V.C: Theorem 13 (`\ref{th.maxmin}`) -/
/-- Pairwise difference matrix $C_v \in \mathbb{R}^{(R \times R) \times R}$ with row $(q, s)$
equal to $v_q^{-1} e_q - v_s^{-1} e_s$ (`\eqref{e.maxmin}`). -/
noncomputable def maxMinMatrix {R : Type*} [DecidableEq R] (v : R → ℝ) : Matrix (R × R) R ℝ :=
  Matrix.of fun p ↦ (v p.1)⁻¹ • Pi.single p.1 (1 : ℝ) - (v p.2)⁻¹ • Pi.single p.2 (1 : ℝ)
lemma maxMinMatrix_def {R : Type*} [DecidableEq R] (v : R → ℝ) :
    maxMinMatrix v = Matrix.of fun p ↦
      (v p.1)⁻¹ • Pi.single p.1 (1 : ℝ) - (v p.2)⁻¹ • Pi.single p.2 (1 : ℝ) := by rfl
@[simp]
lemma maxMinMatrix_apply {R : Type*} [DecidableEq R] (v : R → ℝ) (q s j : R) :
    maxMinMatrix v (q, s) j =
      (if j = q then (v q)⁻¹ else 0) - (if j = s then (v s)⁻¹ else 0) := by
  rw [maxMinMatrix_def]
  simp only [Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring
@[simp]
lemma maxMinMatrix_mulVec_apply {R : Type*} [Fintype R] [DecidableEq R] (v r : R → ℝ) (q s : R) :
    (maxMinMatrix v *ᵥ r) (q, s) = (v q)⁻¹ * r q - (v s)⁻¹ * r s := by
  simp only [Matrix.mulVec, dotProduct, maxMinMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
lemma cvxPWL_maxMinMatrix {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] (v r : R → ℝ) :
    cvxPWL (maxMinMatrix v) r =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * r j) -
        (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * r j) := by
  let f : R → ℝ := fun j ↦ (v j)⁻¹ * r j
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hle : Finset.univ.inf' Finset.univ_nonempty f ≤ Finset.univ.sup' Finset.univ_nonempty f :=
    (Finset.inf'_le f (Finset.mem_univ q₀)).trans hq₀.symm.le
  rw [cvxPWL_def]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hle)).mpr fun ⟨q, s⟩ ↦ ?_) ?_
  · rw [Real.norm_eq_abs, maxMinMatrix_mulVec_apply, abs_le]
    constructor <;> linarith [Finset.le_sup' f (Finset.mem_univ q),
      Finset.inf'_le f (Finset.mem_univ q), Finset.le_sup' f (Finset.mem_univ s),
      Finset.inf'_le f (Finset.mem_univ s)]
  · have h1 := norm_le_pi_norm (maxMinMatrix v *ᵥ r) (q₀, s₀)
    rw [Real.norm_eq_abs, maxMinMatrix_mulVec_apply,
      show (v q₀)⁻¹ * r q₀ = Finset.univ.sup' Finset.univ_nonempty f from hq₀.symm,
      show (v s₀)⁻¹ * r s₀ = Finset.univ.inf' Finset.univ_nonempty f from hs₀.symm,
      abs_of_nonneg (sub_nonneg.mpr hle)] at h1; exact h1
/-- Structural hypothesis of Theorem 13(2): every species has a unique output reaction (L656). -/
def HasUniqueOutputReaction {S R : Type*} (N : ReactionNetwork S R) : Prop :=
  ∀ i : S, ∃! j : R, 0 < N.alpha i j
lemma hasUniqueOutputReaction_def {S R : Type*} (N : ReactionNetwork S R) :
    HasUniqueOutputReaction N ↔ ∀ i : S, ∃! j : R, 0 < N.alpha i j := by rfl
/-- Common-ancestor condition of Theorem 13(2): $\mathscr{A}(\mathbf{R}_j) \cap
\mathscr{A}(\mathbf{R}_\ell) \ne \emptyset$ for all $j, \ell \in R$ (L665). -/
def HasCommonAncestor {S R : Type*} (N : ReactionNetwork S R) : Prop :=
  ∀ j ℓ : R, (N.ancestors j ∩ N.ancestors ℓ).Nonempty
lemma hasCommonAncestor_def {S R : Type*} (N : ReactionNetwork S R) :
    HasCommonAncestor N ↔ ∀ j ℓ : R, (N.ancestors j ∩ N.ancestors ℓ).Nonempty := by rfl
private lemma fullCoeff_maxMinMatrix_dot {R : Type*} [Fintype R] [DecidableEq R]
    (v : R → ℝ) (p : (R × R) ⊕ (R × R)) (r : R → ℝ) :
    fullCoeff (maxMinMatrix v) p ⬝ᵥ r = match p with
      | Sum.inl (q, s) => (v q)⁻¹ * r q - (v s)⁻¹ * r s
      | Sum.inr (q, s) => (v s)⁻¹ * r s - (v q)⁻¹ * r q := by
  cases p with
  | inl qs => rcases qs with ⟨q, s⟩; rw [fullCoeff_inl]; exact maxMinMatrix_mulVec_apply v r q s
  | inr qs =>
      rcases qs with ⟨q, s⟩; rw [fullCoeff_inr, neg_dotProduct]
      change -(maxMinMatrix v *ᵥ r) (q, s) = _; rw [maxMinMatrix_mulVec_apply]; ring
private lemma stoichMatrix_mulVec_eq_sum_erase_of_uniqueOutput {S R : Type*} [Fintype R]
    [DecidableEq R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {i : S} {q : R} (hα : 0 < N.alpha i q) (r : R → ℝ) :
    (N.stoichMatrix *ᵥ r) i =
      ∑ j ∈ Finset.univ.erase q, (N.beta i j : ℝ) * v j * ((v j)⁻¹ * r j - (v q)⁻¹ * r q) := by
  have hβq : N.beta i q = 0 :=
    (Nat.mul_eq_zero.mp ((N.noAutocatalysis_def.mp hNoAuto) i q)).resolve_left hα.ne'
  have hα_ne : ∀ j : R, j ≠ q → N.alpha i j = 0 := fun j hne ↦ by
    obtain ⟨_, _, huniq⟩ := hUniq i
    by_contra h0; exact hne ((huniq j (Nat.pos_of_ne_zero h0)).trans (huniq q hα).symm)
  have hrow : ∀ u : R → ℝ, (N.stoichMatrix *ᵥ u) i =
      -(N.alpha i q : ℝ) * u q + ∑ j ∈ Finset.univ.erase q, (N.beta i j : ℝ) * u j := fun u ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      N.stoichMatrix_apply, hβq, Nat.cast_zero, zero_sub]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [N.stoichMatrix_apply, hα_ne j (Finset.ne_of_mem_erase hj), Nat.cast_zero, sub_zero]
  have hbal : (N.alpha i q : ℝ) * v q = ∑ j ∈ Finset.univ.erase q, (N.beta i j : ℝ) * v j := by
    have hv0 : (N.stoichMatrix *ᵥ v) i = 0 := congrFun hv_ker i; rw [hrow v] at hv0; linarith
  rw [hrow r]
  have hrhs : ∑ j ∈ Finset.univ.erase q, (N.beta i j : ℝ) * v j *
        ((v j)⁻¹ * r j - (v q)⁻¹ * r q) =
      (∑ j ∈ Finset.univ.erase q, (N.beta i j : ℝ) * r j) -
        ((v q)⁻¹ * r q) * (∑ j ∈ Finset.univ.erase q, (N.beta i j : ℝ) * v j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by have hvj := (hv j).ne'; field_simp [hvj]
  rw [hrhs, ← hbal]; have hvq := (hv q).ne'; field_simp [hvq]; ring
private lemma stoichMatrix_mulVec_nonpos_of_isMax {S R : Type*} [Fintype R]
    {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis) (hUniq : HasUniqueOutputReaction N)
    {v : R → ℝ} (hv : v ∈ posOrthant R) (hv_ker : N.stoichMatrix *ᵥ v = 0)
    {r : R → ℝ} {q : R} (hq_max : ∀ j : R, (v j)⁻¹ * r j ≤ (v q)⁻¹ * r q)
    {i : S} (hα : 0 < N.alpha i q) : (N.stoichMatrix *ᵥ r) i ≤ 0 := by
  classical rw [stoichMatrix_mulVec_eq_sum_erase_of_uniqueOutput hNoAuto hUniq hv hv_ker hα r]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Nat.cast_nonneg _) (hv j).le) (sub_nonpos.mpr (hq_max j))
private lemma rateTimeDeriv_signed_nonpos {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis) (hUniq : HasUniqueOutputReaction N)
    {v : R → ℝ} (hv : v ∈ posOrthant R) (hv_ker : N.stoichMatrix *ᵥ v = 0)
    {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate) {x : S → ℝ}
    (hx : x ∈ nonnegOrthant S) {σ : ℝ} {q : R}
    (hq_ext : ∀ j : R, (v j)⁻¹ * (σ • R_rate x) j ≤ (v q)⁻¹ * (σ • R_rate x) q) :
    σ * rateTimeDeriv N R_rate x q ≤ 0 := by
  rw [rateTimeDeriv_def, N.drift_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [show σ * (rateJacobian R_rate x q i * (N.stoichMatrix *ᵥ R_rate x) i) =
      rateJacobian R_rate x q i * (N.stoichMatrix *ᵥ (σ • R_rate x)) i by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring]
  rcases Nat.eq_zero_or_pos (N.alpha i q) with ha0 | hapos
  · rw [(hR.monotone_reactants x hx i q).2 ha0, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos ((hR.monotone_reactants x hx i q).1 hapos)
      (stoichMatrix_mulVec_nonpos_of_isMax hNoAuto hUniq hv hv_ker hq_ext hapos)
private lemma ker_stoichMatrix_eq_span {S R : Type*} [Fintype R] [Nonempty R]
    {N : ReactionNetwork S R}
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    {v : R → ℝ} (hv : v ∈ posOrthant R) (hv_ker : N.stoichMatrix *ᵥ v = 0) (r : R → ℝ) :
    N.stoichMatrix *ᵥ r = 0 ↔ ∃ c : ℝ, r = c • v := by
  refine ⟨fun hr ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [hc, Matrix.mulVec_smul, hv_ker, smul_zero]⟩
  have hv_mem : v ∈ LinearMap.ker N.stoichMatrix.mulVecLin := by
    simpa [LinearMap.mem_ker] using hv_ker
  have hr_mem : r ∈ LinearMap.ker N.stoichMatrix.mulVecLin := by
    simpa [LinearMap.mem_ker] using hr
  have hv_ne : (⟨v, hv_mem⟩ : LinearMap.ker N.stoichMatrix.mulVecLin) ≠ 0 := fun h0 ↦ by
    obtain ⟨j₀⟩ := ‹Nonempty R›; exact (hv j₀).ne' (congrFun (congrArg Subtype.val h0) j₀)
  have hspan : Submodule.span ℝ ({⟨v, hv_mem⟩} :
      Set (LinearMap.ker N.stoichMatrix.mulVecLin)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv_ne).trans hdim.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ (Submodule.mem_top : (⟨r, hr_mem⟩ : LinearMap.ker N.stoichMatrix.mulVecLin) ∈ ⊤))
  exact ⟨c, (congrArg Subtype.val hc).symm⟩
private lemma cvxPWL_maxMinMatrix_eq_zero_iff {S R : Type*} [Fintype R] [DecidableEq R]
    [Nonempty R] {N : ReactionNetwork S R}
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    {v : R → ℝ} (hv : v ∈ posOrthant R) (hv_ker : N.stoichMatrix *ᵥ v = 0) (r : R → ℝ) :
    cvxPWL (maxMinMatrix v) r = 0 ↔ N.stoichMatrix *ᵥ r = 0 := by
  rw [cvxPWL_def, norm_eq_zero, ker_stoichMatrix_eq_span hdim hv hv_ker]
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ by
    subst hc; ext ⟨q, s⟩; rw [maxMinMatrix_mulVec_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have := (hv q).ne'; have := (hv s).ne'; field_simp; ring⟩
  obtain ⟨j₀⟩ := ‹Nonempty R›; refine ⟨(v j₀)⁻¹ * r j₀, funext fun j ↦ ?_⟩
  have h1 : (v j)⁻¹ * r j = (v j₀)⁻¹ * r j₀ := sub_eq_zero.mp (by simpa using congrFun h0 (j, j₀))
  have hvj := (hv j).ne'; simp only [Pi.smul_apply, smul_eq_mul]
  calc r j = v j * ((v j)⁻¹ * r j) := by field_simp [hvj]
    _ = (v j₀)⁻¹ * r j₀ * v j := by rw [h1]; ring
private lemma maxMin_pair_nonpos_of_signed {R : Type*} [Fintype R] [Nonempty R] {v r dr : R → ℝ}
    (hv : v ∈ posOrthant R)
    (hsgn : ∀ (σ : ℝ) (q : R), (∀ j, (v j)⁻¹ * (σ • r) j ≤ (v q)⁻¹ * (σ • r) q) → σ * dr q ≤ 0)
    {q s : R} (hqs : (v q)⁻¹ * r q - (v s)⁻¹ * r s =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * r j) -
        (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * r j)) :
    (v q)⁻¹ * dr q - (v s)⁻¹ * dr s ≤ 0 := by
  let f : R → ℝ := fun j ↦ (v j)⁻¹ * r j
  have hq_eq : f q = Finset.univ.sup' Finset.univ_nonempty f := by
    linarith [Finset.le_sup' f (Finset.mem_univ q), Finset.inf'_le f (Finset.mem_univ s)]
  have hs_eq : f s = Finset.univ.inf' Finset.univ_nonempty f := by linarith
  have h1 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hv q).le) <| by
    simpa using hsgn 1 q fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, one_mul]
      change f j ≤ f q; rw [hq_eq]; exact Finset.le_sup' f (Finset.mem_univ j)
  have h2 := mul_nonneg (inv_nonneg.mpr (hv s).le) <| by
    have h := hsgn (-1) s fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_le_neg_iff]
      change f s ≤ f j; rw [hs_eq]; exact Finset.inf'_le f (Finset.mem_univ j)
    linarith
  linarith
/-- **Theorem 13, Part 1 (`\ref{th.maxmin}`(1))**: under $\dim(\ker \Gamma) = 1$ and unique output
reactions per species, `\eqref{e.maxmin}` is a convex PWLR Lyapunov function for
$\mathscr{N}_\Gamma$. -/
theorem theorem13_part1_lyap {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    [Nonempty R] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) : IsCvxPWLRLyapunovForFamily N (maxMinMatrix v) := by
  have hNoAuto := (N.isWellPosedNetwork_def.mp hN).1
  have hCv : maxMinMatrix v *ᵥ v = 0 := by
    ext ⟨q, s⟩; rw [maxMinMatrix_mulVec_apply, Pi.zero_apply, inv_mul_cancel₀ (hv q).ne',
      inv_mul_cancel₀ (hv s).ne', sub_self]
  refine (isCvxPWLRLyapunovForFamily_def N (maxMinMatrix v)).mpr ⟨inferInstance, ⟨v, hv, hCv⟩,
    fun R_rate hR ↦ ⟨inferInstance, ⟨v, hv, hCv⟩,
      fun x _ ↦ cvxPWL_maxMinMatrix_eq_zero_iff hdim hv hv_ker (R_rate x), fun x hx ↦ ?_⟩⟩
  refine (cvxPwlrDot_le_iff (maxMinMatrix v) N R_rate x 0).mpr fun p hp ↦ ?_
  rw [cvxPWL_maxMinMatrix] at hp
  rcases p with ⟨q, s⟩ | ⟨q, s⟩ <;>
    (rw [fullCoeff_maxMinMatrix_dot] at hp ⊢; dsimp only at hp ⊢
     exact maxMin_pair_nonpos_of_signed hv (fun σ _ hq ↦
       rateTimeDeriv_signed_nonpos hNoAuto hUniq hv hv_ker hR hx hq) hp)
private lemma scaled_sup_inf_monotone {R : Type*} [Fintype R] [Nonempty R] {v : R → ℝ}
    (hv : v ∈ posOrthant R) {r r' : ℝ → R → ℝ}
    (hr : ∀ t ≥ 0, HasDerivWithinAt r (r' t) (Ici 0) t)
    (hsgn : ∀ t ≥ 0, ∀ (σ : ℝ) (q : R),
      (∀ j, (v j)⁻¹ * (σ • r t) j ≤ (v q)⁻¹ * (σ • r t) q) → σ * r' t q ≤ 0) :
    AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (v j)⁻¹ * r t j)) (Ici 0) ∧
    MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (v j)⁻¹ * r t j))
      (Ici 0) := by
  let S_lin : (R → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun u j ↦ (v j)⁻¹ * u j
      map_add' := fun u w ↦ funext fun j ↦ mul_add _ _ _
      map_smul' := fun c u ↦ funext fun j ↦ by simp; ring }
  have hf : ∀ t ≥ 0, HasDerivWithinAt (fun s j ↦ (v j)⁻¹ * r s j) (fun j ↦ (v j)⁻¹ * r' t j)
      (Ici 0) t := fun t ht ↦
    S_lin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hr t ht)
  refine ⟨antitoneOn_finset_sup_of_hasDerivWithinAt hf fun t ht q hq ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hv q).le) <| by
        simpa using hsgn t ht 1 q fun j ↦ by
          simpa using hq ▸ Finset.le_sup' (f := fun k ↦ (v k)⁻¹ * r t k) (Finset.mem_univ j),
    monotoneOn_finset_inf_of_hasDerivWithinAt hf fun t ht s hs ↦
      mul_nonneg (inv_nonneg.mpr (hv s).le) <| by
        have h := hsgn t ht (-1) s fun j ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg]
          exact neg_le_neg (hs ▸ Finset.inf'_le (f := fun k ↦ (v k)⁻¹ * r t k) (Finset.mem_univ j))
        linarith⟩
/-- Along any CRN solution under Theorem 13's hypotheses, $t \mapsto \max_j v_j^{-1} R_j(x(t))$
is nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_max_scaledRate_along_solution {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Nonempty R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) :
    AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ (v j)⁻¹ * R_rate (x t) j)) (Ici 0) :=
  (scaled_sup_inf_monotone hv (fun _ ht ↦ hasDerivWithinAt_rate_comp N hR hx ht) fun t ht _ _ hq ↦
    rateTimeDeriv_signed_nonpos hNoAuto hUniq hv hv_ker hR
      (((N.isCRNSolution_def R_rate x).mp hx).1 t ht) hq).1
/-- Along any CRN solution under Theorem 13's hypotheses, $t \mapsto \min_j v_j^{-1} R_j(x(t))$
is nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_min_scaledRate_along_solution {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Nonempty R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) :
    MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ (v j)⁻¹ * R_rate (x t) j)) (Ici 0) :=
  (scaled_sup_inf_monotone hv (fun _ ht ↦ hasDerivWithinAt_rate_comp N hR hx ht) fun t ht _ _ hq ↦
    rateTimeDeriv_signed_nonpos hNoAuto hUniq hv hv_ker hR
      (((N.isCRNSolution_def R_rate x).mp hx).1 t ht) hq).2
private lemma deriv_eq_zero_of_const_on_Ioo {R : Type*} [Finite R] {v : R → ℝ}
    (hv : v ∈ posOrthant R) {r : ℝ → R → ℝ} {dr : R → ℝ} {a b t : ℝ} (ha : 0 < a)
    (ht : t ∈ Ioo a b) {k : R} (hr : HasDerivWithinAt r dr (Ici 0) t)
    (hconst : ∀ s ∈ Ioo a b, ∀ u ∈ Ioo a b, (v k)⁻¹ * r s k = (v k)⁻¹ * r u k) : dr k = 0 := by
  let _ := Fintype.ofFinite R
  have hder : HasDerivAt (fun s ↦ (v k)⁻¹ * r s k) ((v k)⁻¹ * dr k) t :=
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R ↦ ℝ) k).hasFDerivAt.comp_hasDerivWithinAt
      t hr).const_mul (v k)⁻¹).hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
        fun s hs ↦ show 0 ≤ s from (ha.trans hs.1).le))
  have h0 := (hasDerivAt_const t _).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hconst s hs t ht)
  exact (mul_eq_zero.mp (hder.unique h0)).resolve_left (inv_ne_zero (hv k).ne')
private lemma scaled_eq_of_jac_dot_stoich_eq_zero {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis) (hUniq : HasUniqueOutputReaction N)
    {v : R → ℝ} (hv : v ∈ posOrthant R) (hv_ker : N.stoichMatrix *ᵥ v = 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {jac : S → ℝ} {r : R → ℝ} {k j : R} {i : S}
    (hα : 0 < N.alpha i k) (hβ : 0 < N.beta i j)
    (hjac_nn : ∀ m, 0 < N.alpha m k → 0 ≤ jac m)
    (hjac_zero : ∀ m, N.alpha m k = 0 → jac m = 0) (hjac_pos : 0 < jac i)
    (hk_ext : ∀ ℓ : R, (v ℓ)⁻¹ * (σ • r) ℓ ≤ (v k)⁻¹ * (σ • r) k)
    (hsum0 : ∑ m : S, jac m * (N.stoichMatrix *ᵥ r) m = 0) :
    (v j)⁻¹ * r j = (v k)⁻¹ * r k := by
  classical
  have hsum_σ : ∑ m : S, jac m * (N.stoichMatrix *ᵥ (σ • r)) m = 0 := by
    have : ∑ m : S, jac m * (N.stoichMatrix *ᵥ (σ • r)) m =
        σ * ∑ m : S, jac m * (N.stoichMatrix *ᵥ r) m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hsum0, mul_zero]
  have hi0 := (Finset.sum_eq_zero_iff_of_nonpos fun m _ ↦ by
    rcases Nat.eq_zero_or_pos (N.alpha m k) with ha0 | hapos
    · rw [hjac_zero m ha0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hjac_nn m hapos)
        (stoichMatrix_mulVec_nonpos_of_isMax hNoAuto hUniq hv hv_ker hk_ext hapos)).mp
    hsum_σ i (Finset.mem_univ i)
  have hdrift0 : (N.stoichMatrix *ᵥ (σ • r)) i = 0 := (mul_eq_zero.mp hi0).resolve_left hjac_pos.ne'
  rw [stoichMatrix_mulVec_eq_sum_erase_of_uniqueOutput hNoAuto hUniq hv hv_ker hα] at hdrift0
  have hne : j ≠ k := fun heq ↦ by
    subst heq; exact absurd ((N.noAutocatalysis_def.mp hNoAuto) i j) (Nat.mul_pos hα hβ).ne'
  have hj0 := (Finset.sum_eq_zero_iff_of_nonpos fun ℓ _ ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (hv ℓ).le)
      (sub_nonpos.mpr (hk_ext ℓ))).mp hdrift0 j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  have heq_σ : (v j)⁻¹ * (σ * r j) = (v k)⁻¹ * (σ * r k) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left (mul_pos (Nat.cast_pos.mpr hβ) (hv j)).ne')
  rcases hσ with rfl | rfl <;> linarith
/-- Unified Baire + constancy + signed ancestor propagation for Theorems 13 and 14. -/
private lemma maxMin_zero_of_signed_step {S R : Type*} [Fintype R] [Nonempty R]
    {N : ReactionNetwork S R} (hAnc : HasCommonAncestor N)
    {f : ℝ → R → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hM_anti : AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j)) (Ici 0))
    (hm_mono : MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j)) (Ici 0))
    (hV_const : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0,
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t₁ j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t₁ j) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t₂ j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t₂ j))
    (hstep : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ {a b : ℝ}, 0 < a → a < b →
      ∀ k j : R, N.IsReactionStep j k →
      (∀ t ∈ Ioo a b, ∀ ℓ : R, σ * f t ℓ ≤ σ * f t k) →
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, f s k = f t k) →
      ∀ t ∈ Ioo a b, f t j = f t k) :
    ∀ t ≥ 0, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j) -
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j) = 0 := by
  have hM_const : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0,
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ f t₁ u) =
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ f t₂ u) := fun t₁ ht₁ t₂ ht₂ ↦ by
    rcases le_total t₁ t₂ with h | h
    · linarith [hV_const t₁ ht₁ t₂ ht₂, hM_anti ht₁ ht₂ h, hm_mono ht₁ ht₂ h]
    · linarith [hV_const t₁ ht₁ t₂ ht₂, hM_anti ht₂ ht₁ h, hm_mono ht₂ ht₁ h]
  have hm_const : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0,
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ f t₁ u) =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ f t₂ u) := fun t₁ ht₁ t₂ ht₂ ↦ by
    linarith [hV_const t₁ ht₁ t₂ ht₂, hM_const t₁ ht₁ t₂ ht₂]
  obtain ⟨qStar, sStar, a, b, ha_pos, hab, hqs⟩ := exists_maxMin_on_open_interval hf_cont
  have hprop : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ (r₀ : R),
      (∀ t ∈ Ioo a b, ∀ ℓ : R, σ * f t ℓ ≤ σ * f t r₀) →
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, f s r₀ = f t r₀) →
      ∀ j : R, Relation.TransGen N.IsReactionStep j r₀ → ∀ t ∈ Ioo a b, f t j = f t r₀ := by
    intro σ hσ r₀ hmax₀ hconst₀ j htr
    induction htr using Relation.TransGen.head_induction_on with
    | single h => exact hstep σ hσ ha_pos hab r₀ _ h hmax₀ hconst₀
    | head h _ ih =>
        intro t ht
        exact (hstep σ hσ ha_pos hab _ _ h
          (fun s hs ℓ ↦ by rw [ih s hs]; exact hmax₀ s hs ℓ)
          (fun s hs u hu ↦ by rw [ih s hs, ih u hu]; exact hconst₀ s hs u hu) t ht).trans (ih t ht)
  obtain ⟨j₀, hj₀_q, hj₀_s⟩ := hAnc qStar sStar
  let t₀ : ℝ := (a + b) / 2
  have ht₀_mem : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hq0 := hprop 1 (Or.inl rfl) qStar
    (fun s hs ℓ ↦ by
      rw [one_mul, one_mul, (hqs s hs).1]
      exact Finset.le_sup' (f := fun u ↦ f s u) (Finset.mem_univ ℓ))
    (fun s hs u hu ↦ (hqs s hs).1.trans ((hM_const s (ha_pos.trans hs.1).le u
      (ha_pos.trans hu.1).le).trans (hqs u hu).1.symm)) j₀ ((N.mem_ancestors_iff).mp hj₀_q)
    t₀ ht₀_mem
  have hs0 := hprop (-1) (Or.inr rfl) sStar
    (fun s hs ℓ ↦ by
      rw [neg_one_mul, neg_one_mul, neg_le_neg_iff, (hqs s hs).2]
      exact Finset.inf'_le (f := fun u ↦ f s u) (Finset.mem_univ ℓ))
    (fun s hs u hu ↦ (hqs s hs).2.trans ((hm_const s (ha_pos.trans hs.1).le u
      (ha_pos.trans hu.1).le).trans (hqs u hu).2.symm)) j₀ ((N.mem_ancestors_iff).mp hj₀_s)
    t₀ ht₀_mem
  exact fun t ht ↦ (hV_const t ht t₀ (ha_pos.trans ht₀_mem.1).le).trans <| by
    linarith [hq0, hs0, (hqs t₀ ht₀_mem).1, (hqs t₀ ht₀_mem).2]
private lemma cvxPWL_const_of_cvxPwlrDot_eq_zero {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {R_rate : (S → ℝ) → R → ℝ} (hL : IsCvxPWLRLyapunovOn N C R_rate)
    (hR : IsAdmissibleKinetics N R_rate) {xtilde : ℝ → S → ℝ}
    (hx : N.IsCRNSolution R_rate xtilde)
    (hker : ∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0) :
    ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, cvxPWL C (R_rate (xtilde t₁)) = cvxPWL C (R_rate (xtilde t₂)) := by
  have hV_anti := antitoneOn_cvxPWL_along_solution N C hL hR hx
  have hV_cont : ContinuousOn (fun t ↦ cvxPWL C (R_rate (xtilde t))) (Ici 0) :=
    (show (fun t ↦ cvxPWL C (R_rate (xtilde t))) =
        fun t ↦ ‖C.mulVecLin.toContinuousLinearMap (R_rate (xtilde t))‖ from
      funext fun t ↦ cvxPWL_def _ _) ▸
    C.mulVecLin.toContinuousLinearMap.continuous.norm.comp_continuousOn fun t ht ↦
      (hasDerivWithinAt_rate_comp N hR hx ht).continuousWithinAt
  have hV_mono : MonotoneOn (fun t ↦ cvxPWL C (R_rate (xtilde t))) (Ici 0) :=
    Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ici 0) hV_cont countable_empty
      fun t ht ↦ by rw [upperRightDini_cvxPWL_eq_cvxPwlrDot N C hR hx ht.1, hker t ht.1]; rfl
  intro t₁ ht₁ t₂ ht₂; rcases le_total t₁ t₂ with h | h
  · exact le_antisymm (hV_mono ht₁ ht₂ h) (hV_anti ht₁ ht₂ h)
  · exact le_antisymm (hV_anti ht₂ ht₁ h) (hV_mono ht₂ ht₁ h)
/-- **Theorem 13, Part 2 (`\ref{th.maxmin}`(2))**: LaSalle's interior condition holds whenever
every pair of reactions shares a common ancestor (`HasCommonAncestor N`). -/
theorem theorem13_part2_lasalle_interior {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] [Nonempty R] {N : ReactionNetwork S R}
    (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) (hAnc : HasCommonAncestor N)
    {R_rate : (S → ℝ) → R → ℝ} (hR : IsAdmissibleKinetics N R_rate)
    {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate xtilde)
    (hx_pos0 : xtilde 0 ∈ posOrthant S)
    (hker : ∀ t ≥ 0, cvxPwlrDot (maxMinMatrix v) N R_rate (xtilde t) = 0 ∧
      xtilde t ∈ N.stoichClass x₀) :
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ := by
  have hNoAuto := (N.isWellPosedNetwork_def.mp hN).1
  have hL := ((isCvxPWLRLyapunovForFamily_def N (maxMinMatrix v)).mp
    (theorem13_part1_lyap hN hdim hUniq hv hv_ker)).2.2 R_rate hR
  have hx_pos : ∀ t ≥ 0, xtilde t ∈ posOrthant S := fun t ht i ↦
    x_pos_of_pos_le hR hx le_rfl ht (hx_pos0 i)
  have hzero := maxMin_zero_of_signed_step hAnc (f := fun t j ↦ (v j)⁻¹ * R_rate (xtilde t) j)
    (continuousOn_pi.mpr fun j ↦ continuousOn_const.mul ((continuous_apply j).comp_continuousOn
      fun t ht ↦ (hasDerivWithinAt_rate_comp N hR hx ht).continuousWithinAt))
    (antitoneOn_max_scaledRate_along_solution hNoAuto hUniq hv hv_ker hR hx)
    (monotoneOn_min_scaledRate_along_solution hNoAuto hUniq hv hv_ker hR hx)
    (fun t₁ ht₁ t₂ ht₂ ↦ by
      simpa only [cvxPWL_maxMinMatrix] using
        cvxPWL_const_of_cvxPwlrDot_eq_zero hL hR hx (fun t ht ↦ (hker t ht).1) t₁ ht₁ t₂ ht₂)
    (fun σ hσ {a b} ha_pos _ k j hjk hk_ext hconst t ht ↦ by
      have ht_pos := ha_pos.trans ht.1
      have hdot0 := deriv_eq_zero_of_const_on_Ioo hv ha_pos ht
        (hasDerivWithinAt_rate_comp N hR hx ht_pos.le) hconst
      obtain ⟨i, hβ, hα⟩ := (N.isReactionStep_def j k).mp hjk
      rw [rateTimeDeriv_def, N.drift_def, Matrix.mulVec, dotProduct] at hdot0
      exact scaled_eq_of_jac_dot_stoich_eq_zero hNoAuto hUniq hv hv_ker hσ hα hβ
        (fun m hm ↦ (hR.monotone_reactants _ (posOrthant_subset_nonnegOrthant S
          (hx_pos t ht_pos.le)) m k).1 hm)
        (fun m hm ↦ (hR.monotone_reactants _ (posOrthant_subset_nonnegOrthant S
          (hx_pos t ht_pos.le)) m k).2 hm)
        (hR.strict_pos_interior (xtilde t) (hx_pos t ht_pos.le) i k hα)
        (fun ℓ ↦ by simpa [mul_left_comm] using hk_ext t ht ℓ) hdot0)
  intro t ht; refine (N.mem_equilibriumSet_iff).mpr ⟨(hker t ht).2, ?_⟩
  rw [N.drift_def]
  exact (cvxPWL_maxMinMatrix_eq_zero_iff hdim hv hv_ker (R_rate (xtilde t))).mp
    ((cvxPWL_maxMinMatrix v (R_rate (xtilde t))).trans (hzero t ht))
/-- Direct absence of critical deadlocks under Theorem 13's hypotheses. -/
theorem not_isCriticalDeadlock_of_hasUniqueOutputReaction {S R : Type*} [Fintype S] [Fintype R]
    [Nonempty R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) (P : Set S) : ¬ N.IsCriticalDeadlock P := by
  classical
  intro hP_cd
  have hP_out := ((N.isDeadlock_def P).mp ((N.isCriticalDeadlock_def P).mp hP_cd).1).2
  have hex_pos : ∃ r : R → ℝ, ∀ i ∈ P, 0 < (N.stoichMatrix *ᵥ r) i := by
    let Psub := {i : S // i ∈ P}; let D : Matrix Psub R ℝ := Matrix.of fun i ↦ -N.stoichMatrix i.1
    by_contra hno; push Not at hno
    have hno_le : ¬ ∃ r : R → ℝ, D *ᵥ r ≤ fun _ ↦ -1 := fun ⟨r, hr⟩ ↦ by
      obtain ⟨i, hiP, hle⟩ := hno r; have hri := hr ⟨i, hiP⟩
      change (-N.stoichMatrix i) ⬝ᵥ r ≤ -1 at hri; rw [neg_dotProduct] at hri
      change -((N.stoichMatrix *ᵥ r) i) ≤ -1 at hri; linarith
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual, not_not] at hno_le
    obtain ⟨w, hw_nn, hDw, hwd⟩ := hno_le
    let c : S → ℝ := fun i ↦ if hi : i ∈ P then w ⟨i, hi⟩ else 0
    have hsum_pos : 0 < ∑ i : Psub, w i := by
      have hwd' : ∑ i : Psub, w i * (-1) < 0 := hwd
      simpa [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib] using hwd'
    obtain ⟨⟨i₀, hi₀⟩, hwi₀⟩ : ∃ i : Psub, 0 < w i := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_nonpos (s := (Finset.univ : Finset Psub)) fun i _ ↦ h0 i]
    have hc_vecMul : c ᵥ* N.stoichMatrix = 0 := by
      ext j; have hDwj : (Dᵀ *ᵥ w) j = 0 := congrFun hDw j
      have h1 : ∑ i : S, c i * N.stoichMatrix i j = ∑ i : Psub, w i * N.stoichMatrix i.1 j := by
        rw [show ∑ i : S, c i * N.stoichMatrix i j =
            ∑ i ∈ Finset.univ.filter (· ∈ P), c i * N.stoichMatrix i j by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; split_ifs <;> simp,
          ← Finset.sum_coe_sort (Finset.univ.filter (· ∈ P))]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun i ↦ by
          dsimp only [c]; split_ifs with h; exacts [rfl, absurd (Finset.mem_filter.mp i.2).2 h]
      have hD_eq : (Dᵀ *ᵥ w) j = -(c ᵥ* N.stoichMatrix) j := by
        change ∑ i : Psub, (-N.stoichMatrix i.1 j) * w i = -(∑ i : S, c i * N.stoichMatrix i j)
        rw [h1, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Pi.zero_apply]; linarith
    exact ((N.isCriticalSpeciesSet_def P).mp ((N.isCriticalDeadlock_def P).mp hP_cd).2)
      ⟨c, (N.isConservationLaw_def c).mpr ⟨(isSemipositive_def c).mpr
        ⟨fun i ↦ by dsimp [c]; split_ifs with hi; exacts [hw_nn ⟨i, hi⟩, le_rfl],
          i₀, by dsimp [c]; simp [hi₀, hwi₀]⟩, hc_vecMul⟩, fun i hi ↦ by
        rw [mem_vecSupport_iff] at hi; by_contra hnot; exact hi (by dsimp [c]; simp [hnot])⟩
  obtain ⟨r, hr_pos⟩ := hex_pos
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : R ↦ (v j)⁻¹ * r j
  obtain ⟨i, hiP, hα⟩ := (N.mem_outputReactions_iff).mp (hP_out.symm ▸ Set.mem_univ q)
  linarith [hr_pos i hiP, stoichMatrix_mulVec_nonpos_of_isMax hNoAuto hUniq hv hv_ker
    (fun j ↦ hq ▸ Finset.le_sup' (f := fun k ↦ (v k)⁻¹ * r k) (Finset.mem_univ j)) hα]
/-- **Theorem 13, Part 3(a)**: a conservative network satisfying Theorem 13's hypotheses has no
critical siphons. -/
theorem theorem13_no_criticalSiphon {S R : Type*} [Fintype S] [Fintype R] [Nonempty R]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) (hcons : N.IsConservative) :
    ∀ P : Set S, ¬ N.IsCriticalSiphon P := by
  classical
  have hNoAuto := (N.isWellPosedNetwork_def.mp hN).1; intro P hP_crit
  obtain ⟨hP_siph, hP_cs⟩ := (N.isCriticalSiphon_def P).mp hP_crit
  obtain ⟨hP_ne, hP_io⟩ := (N.isSiphon_def P).mp hP_siph
  let x₀ : S → ℝ := fun i ↦ if i ∈ P then 0 else 1
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ by dsimp [x₀]; split_ifs <;> norm_num
  have hx₀_mem : x₀ ∈ N.siphonFace x₀ P := (N.mem_siphonFace_iff).mpr
    ⟨(N.mem_stoichClass_iff).mpr ⟨hx₀_nn, 0, by simp⟩, fun i hi ↦ by simp [x₀, hi]⟩
  have hR := isAdmissibleKinetics_massActionKinetics N (k := fun _ ↦ 1) fun _ ↦ zero_lt_one
  obtain ⟨xStar, hxStar_face, hxStar_eq⟩ := exists_equilibrium_on_siphonFace_of_isBounded N hR hP_io
    ⟨x₀, hx₀_mem⟩ ((isBounded_stoichClass_of_isConservative N hcons x₀).subset
      fun _ hx ↦ ((N.mem_siphonFace_iff).mp hx).1)
  obtain ⟨hxStar_sc, hxStar_P⟩ := (N.mem_siphonFace_iff).mp hxStar_face
  have hxStar_nn := ((N.mem_stoichClass_iff).mp hxStar_sc).1
  obtain ⟨t, ht_eq⟩ := (ker_stoichMatrix_eq_span hdim hv hv_ker
    (N.massActionKinetics (fun _ ↦ 1) xStar)).mp (N.drift_def _ xStar ▸ hxStar_eq)
  have ht_nn : 0 ≤ t := by
    obtain ⟨j₀⟩ := ‹Nonempty R›; have h1 := hR.mapsTo_nonneg xStar hxStar_nn j₀
    rw [ht_eq, Pi.smul_apply, smul_eq_mul] at h1; exact nonneg_of_mul_nonneg_left h1 (hv j₀)
  rcases ht_nn.eq_or_lt with rfl | ht_pos
  · let Ptilde : Set S := {i : S | xStar i = 0}
    have hPt_out : N.outputReactions Ptilde = Set.univ := Set.eq_univ_iff_forall.mpr fun j ↦ by
      have hRj : N.massActionKinetics (fun _ ↦ 1) xStar j = 0 := by rw [ht_eq]; simp
      simp only [ReactionNetwork.massActionKinetics_apply, one_mul] at hRj
      obtain ⟨i, -, hi_pow⟩ := Finset.prod_eq_zero_iff.mp hRj
      have hα_pos : 0 < N.alpha i j := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hi_pow; norm_num at hi_pow
      exact (N.mem_outputReactions_iff).mpr ⟨i, eq_zero_of_pow_eq_zero hi_pow, hα_pos⟩
    refine not_isCriticalDeadlock_of_hasUniqueOutputReaction hNoAuto hUniq hv hv_ker Ptilde
      ((N.isCriticalDeadlock_def Ptilde).mpr ⟨(N.isDeadlock_def Ptilde).mpr
        ⟨(N.isSiphon_def Ptilde).mpr ⟨hP_ne.mono fun i hi ↦ hxStar_P i hi,
          hPt_out.symm ▸ Set.subset_univ _⟩, hPt_out⟩,
        (N.isCriticalSpeciesSet_def Ptilde).mpr fun ⟨d, hd_orig, hsupp⟩ ↦ ?_⟩)
    have hd := (N.isConservationLaw_def d).mp hd_orig
    have hd_semi := (isSemipositive_def d).mp hd.1
    obtain ⟨-, w, hw⟩ := (N.mem_stoichClass_iff).mp hxStar_sc
    have hdxStar : d ⬝ᵥ xStar = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ Ptilde
      · rw [show xStar i = 0 from hi, mul_zero]
      · rw [by_contra fun hne ↦ hi (hsupp ((mem_vecSupport_iff).mpr hne)), zero_mul]
    have hdx₀ : d ⬝ᵥ x₀ = 0 := by
      rw [hw, dotProduct_add, dotProduct_mulVec, hd.2, zero_dotProduct, add_zero] at hdxStar
      exact hdxStar
    refine (N.isCriticalSpeciesSet_def P).mp hP_cs ⟨d, hd_orig, fun i hi ↦ ?_⟩; by_contra hiP
    have hdi_pos := lt_of_le_of_ne (hd_semi.1 i) (Ne.symm ((mem_vecSupport_iff).mp hi))
    have hle := Finset.single_le_sum (fun m _ ↦ mul_nonneg (hd_semi.1 m) (hx₀_nn m))
      (Finset.mem_univ i)
    rw [dotProduct] at hdx₀; linarith [show d i * x₀ i = d i by simp [x₀, hiP]]
  · obtain ⟨i₀, hi₀P⟩ := hP_ne; obtain ⟨j₀, hα₀, -⟩ := hUniq i₀
    have hRj0 := hR.zero_of_reactant_zero xStar hxStar_nn i₀ j₀ hα₀ (hxStar_P i₀ hi₀P)
    rw [ht_eq, Pi.smul_apply, smul_eq_mul] at hRj0; exact (mul_pos ht_pos (hv j₀)).ne' hRj0
/-- In a conservative network with no trivial zero reactions, there are no inflow reactions. -/
theorem inflowReactions_eq_empty_of_isConservative {S R : Type*} [Fintype S]
    {N : ReactionNetwork S R} (hcons : N.IsConservative)
    (hno_zero : ∀ j : R, (∃ i : S, 0 < N.alpha i j) ∨ (∃ i : S, 0 < N.beta i j)) :
    N.inflowReactions = ∅ := by
  obtain ⟨d, hd_pos, hd_ker⟩ := (N.isConservative_def).mp hcons
  rw [Set.eq_empty_iff_forall_notMem]; intro j hj
  have hα0 : ∀ i : S, N.alpha i j = 0 := fun i ↦ by
    by_contra hne
    have hmem : i ∈ N.reactantsOf j := (N.mem_reactantsOf_iff).mpr (Nat.pos_of_ne_zero hne)
    rw [(N.mem_inflowReactions_iff).mp hj] at hmem; exact Set.notMem_empty i hmem
  have hsum0 : ∑ i : S, d i * (N.beta i j : ℝ) = 0 := by
    simpa [Matrix.vecMul, dotProduct, N.stoichMatrix_apply, hα0] using congrFun hd_ker j
  have hβ0 : ∀ i : S, N.beta i j = 0 := fun i ↦ Nat.cast_eq_zero.mp <|
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (hd_pos m).le (Nat.cast_nonneg _)).mp hsum0 i (Finset.mem_univ i))).resolve_left
      (hd_pos i).ne'
  rcases hno_zero j with ⟨i, hi⟩ | ⟨i, hi⟩ <;> [exact hi.ne' (hα0 i); exact hi.ne' (hβ0 i)]
/-- **Theorem 13, Part 3(b)**: conservativity plus no trivial zero reactions implies
`HasCommonAncestor N`. -/
theorem theorem13_hasCommonAncestor_of_isConservative {S R : Type*} [Fintype S] [Fintype R]
    [Nonempty R] {N : ReactionNetwork S R}
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) (hcons : N.IsConservative)
    (hno_zero : ∀ j : R, (∃ i : S, 0 < N.alpha i j) ∨ (∃ i : S, 0 < N.beta i j)) :
    HasCommonAncestor N := by
  classical
  obtain ⟨d, hd_pos, hd_ker⟩ := (N.isConservative_def).mp hcons
  have hno_in := inflowReactions_eq_empty_of_isConservative hcons hno_zero
  have hreach : ∀ j₀ k : R, Relation.ReflTransGen N.IsReactionStep k j₀ := fun j₀ ↦ by
    let A : Set R := {k | Relation.ReflTransGen N.IsReactionStep k j₀}
    let w : R → ℝ := fun k ↦ if k ∈ A then v k else 0
    have hw_nn : ∀ i : S, 0 ≤ (N.stoichMatrix *ᵥ w) i := fun i ↦ by
      obtain ⟨q, hαq, hq_uniq⟩ := hUniq i
      by_cases hqA : q ∈ A
      · have heq : (N.stoichMatrix *ᵥ w) i = (N.stoichMatrix *ᵥ v) i :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hkA : k ∈ A
            · simp [w, hkA]
            · have hαk : N.alpha i k = 0 := by
                by_contra h0; exact hkA ((hq_uniq k (Nat.pos_of_ne_zero h0)) ▸ hqA)
              have hβk : N.beta i k = 0 := by
                by_contra h0; exact hkA (Relation.ReflTransGen.head
                  ((N.isReactionStep_def k q).mpr ⟨i, Nat.pos_of_ne_zero h0, hαq⟩) hqA)
              simp [hαk, hβk]
        rw [heq, hv_ker, Pi.zero_apply]
      · simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_nonneg fun k _ ↦ ?_
        by_cases hkq : k = q
        · subst hkq; simp [w, hqA]
        · have hαk : N.alpha i k = 0 := by
            by_contra h0; exact hkq (hq_uniq k (Nat.pos_of_ne_zero h0))
          rw [N.stoichMatrix_apply, hαk, Nat.cast_zero, sub_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (by dsimp [w]; split_ifs; exacts [(hv k).le, le_rfl])
    have hw_ker : N.stoichMatrix *ᵥ w = 0 := by
      have hdot0 : d ⬝ᵥ (N.stoichMatrix *ᵥ w) = 0 := by
        rw [dotProduct_mulVec, hd_ker, zero_dotProduct]
      ext i; rw [Pi.zero_apply]
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (hd_pos m).le (hw_nn m)).mp hdot0 i (Finset.mem_univ i))).resolve_left
        (hd_pos i).ne'
    obtain ⟨c, hc⟩ := (ker_stoichMatrix_eq_span hdim hv hv_ker w).mp hw_ker
    have hc1 : c = 1 := by
      have h0 := congrFun hc j₀; have hj₀A : j₀ ∈ A := Relation.ReflTransGen.refl
      simp only [w, hj₀A, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h0
      exact mul_right_cancel₀ (hv j₀).ne' (by linarith)
    intro k; have hk := congrFun hc k; rw [hc1, one_smul] at hk; by_contra hkA
    exact (hv k).ne' (hk.symm.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hkA))
  have hstep_in : ∀ j : R, ∃ k : R, N.IsReactionStep k j := fun j ↦ by
    obtain ⟨i, hα⟩ : ∃ i : S, 0 < N.alpha i j := by
      by_contra hno; push Not at hno
      exact (hno_in ▸ Set.notMem_empty j) ((N.mem_inflowReactions_iff).mpr (by
        ext i; simp [Nat.eq_zero_of_le_zero (hno i)]))
    have hsum_pos : 0 < ∑ k : R, (N.beta i k : ℝ) * v k := by
      have hv0 : (N.stoichMatrix *ᵥ v) i = 0 := congrFun hv_ker i
      have h1 : (N.stoichMatrix *ᵥ v) i =
          (∑ k : R, (N.beta i k : ℝ) * v k) - ∑ k : R, (N.alpha i k : ℝ) * v k := by
        simp only [Matrix.mulVec, dotProduct, N.stoichMatrix_apply, sub_mul, Finset.sum_sub_distrib]
      have h2 := Finset.single_le_sum (f := fun k : R ↦ (N.alpha i k : ℝ) * v k)
        (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hv k).le) (Finset.mem_univ j)
      linarith [mul_pos (Nat.cast_pos.mpr hα) (hv j)]
    obtain ⟨k, hk_pos⟩ : ∃ k : R, 0 < (N.beta i k : ℝ) * v k := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_nonpos (s := (Finset.univ : Finset R)) fun k _ ↦ h0 k]
    exact ⟨k, (N.isReactionStep_def k j).mpr
      ⟨i, Nat.cast_pos.mp (pos_of_mul_pos_left hk_pos (hv k).le), hα⟩⟩
  intro j ℓ; obtain ⟨k₁, hk₁⟩ := hstep_in j; obtain ⟨k₂, hk₂⟩ := hstep_in ℓ
  obtain ⟨r₀⟩ := ‹Nonempty R›
  exact ⟨r₀, (N.mem_ancestors_iff).mpr (Relation.TransGen.tail' (hreach k₁ r₀) hk₁),
    (N.mem_ancestors_iff).mpr (Relation.TransGen.tail' (hreach k₂ r₀) hk₂)⟩

/-- General persistence criterion for conservative networks without critical siphons. -/
theorem omegaLimitSet_subset_posOrthant_of_noCriticalSiphons {S R : Type*} [Fintype S]
    [DecidableEq S] [Fintype R] {N : ReactionNetwork S R} (hcons : N.IsConservative)
    (hno_crit : ∀ P : Set S, ¬ N.IsCriticalSiphon P) {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) (hIn : IsPositiveInflows N R_rate) {x₀ : S → ℝ}
    (hx₀ : x₀ ∈ posOrthant S) {x : ℝ → S → ℝ} (hx : N.IsCRNSolution R_rate x) (hx0 : x 0 = x₀) :
    ODE.omegaLimitSet x ⊆ posOrthant S ∧
      Disjoint (ODE.omegaLimitSet x) (frontier (nonnegOrthant S)) := by
  have hx_sc : ∀ t ≥ 0, x t ∈ N.stoichClass x₀ := stoichClass_invariant N hx
    (hx0.symm ▸ (N.mem_stoichClass_iff).mpr ⟨posOrthant_subset_nonnegOrthant S hx₀, 0, by simp⟩)
  have hK_nn : N.stoichClass x₀ ⊆ nonnegOrthant S := fun _ hz ↦ ((N.mem_stoichClass_iff).mp hz).1
  have hsub : ODE.omegaLimitSet x ⊆ posOrthant S := fun z_bar hzΩ ↦ by
    obtain ⟨y, _, _, _, hy1, hyK, _, hyDeriv⟩ := exists_shiftedLimitCurve_at_one
      (isCompact_stoichClass_of_isConservative N hcons x₀)
      ((continuousOn_drift N hR).mono hK_nn) hx_sc ((N.isCRNSolution_def R_rate x).mp hx).2 hzΩ
    obtain ⟨P, hP_siph, hy_zero, hy_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn
      ((N.isCRNSolution_def R_rate y).mpr ⟨fun t ht ↦ hK_nn (hyK t ht), hyDeriv⟩)
    have hP0 : P = ∅ := hP_siph.elim id fun hS ↦
      absurd (siphon_critical_of_mem_stoichClass_posOrthant hx₀ (hyK 0 le_rfl) hS
        (hy_zero 0 le_rfl)) (hno_crit P)
    intro i; rw [← hy1]; exact hy_pos 1 zero_lt_one i (hP0 ▸ Set.notMem_empty i)
  exact ⟨hsub, Set.disjoint_left.mpr fun z hzΩ hzF ↦ hzF.2 (interior_maximal
    (posOrthant_subset_nonnegOrthant S) (isOpen_posOrthant S) (hsub hzΩ))⟩
private lemma lasalle_of_interior_and_noCriticalSiphons {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ} {R_rate : (S → ℝ) → R → ℝ}
    (hR : IsAdmissibleKinetics N R_rate) (hIn : IsPositiveInflows N R_rate)
    (hno_crit : ∀ P : Set S, ¬ N.IsCriticalSiphon P) {x₀ : S → ℝ} (hx₀ : x₀ ∈ posOrthant S)
    (hint : ∀ xtilde : ℝ → S → ℝ, N.IsCRNSolution R_rate xtilde → xtilde 0 ∈ posOrthant S →
      (∀ t ≥ 0, cvxPwlrDot C N R_rate (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) →
      ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀) :
    SatisfiesLaSalleOn N (cvxPwlrDot C N R_rate) R_rate x₀ := by
  rw [satisfiesLaSalleOn_def]; intro xtilde hx hker
  obtain ⟨P, hP_siph, hx_zero, hx_pos⟩ := siphon_persistence_along_isCRNSolution hR hIn hx
  have hP0 : P = ∅ := hP_siph.elim id fun hS ↦
    absurd (siphon_critical_of_mem_stoichClass_posOrthant hx₀ (hker 0 le_rfl).2 hS
      (hx_zero 0 le_rfl)) (hno_crit P)
  have hshift_eq : ∀ ε > 0, xtilde ε ∈ N.equilibriumSet R_rate x₀ := fun ε hε ↦ by
    simpa using hint (fun s ↦ xtilde (ε + s)) (isCRNSolution_shift N hx hε.le)
      (fun i ↦ by simpa using hx_pos ε hε i (hP0 ▸ Set.notMem_empty i))
      (fun s hs ↦ hker (ε + s) (by linarith)) 0 le_rfl
  intro t ht; rcases ht.eq_or_lt with rfl | ht_pos
  · exact (isClosed_equilibriumSet N hR x₀).mem_of_tendsto
      ((((N.isCRNSolution_def R_rate xtilde).mp hx).2 0 le_rfl).continuousWithinAt.mono
        Ioi_subset_Ici_self) (Eventually.mono self_mem_nhdsWithin fun s hs ↦ hshift_eq s hs)
  · exact hshift_eq t ht_pos

/-- **Theorem 13, Part 3 (`\ref{th.maxmin}`(3))**: conservative case (no critical siphons,
common ancestors, persistence, LaSalle invariance, and uniqueness/GAS of isolated equilibria). -/
theorem theorem13_part3_conservative {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [DecidableEq R] [Nonempty R] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) (hcons : N.IsConservative)
    (hno_zero : ∀ j : R, (∃ i : S, 0 < N.alpha i j) ∨ (∃ i : S, 0 < N.beta i j)) :
    (∀ P : Set S, ¬ N.IsCriticalSiphon P) ∧ HasCommonAncestor N ∧
    (∀ {R_rate : (S → ℝ) → R → ℝ}, IsAdmissibleKinetics N R_rate →
      ∀ {x₀ : S → ℝ}, x₀ ∈ posOrthant S →
        (∀ {x : ℝ → S → ℝ}, N.IsCRNSolution R_rate x → x 0 = x₀ →
          ODE.omegaLimitSet x ⊆ posOrthant S ∧
            Disjoint (ODE.omegaLimitSet x) (frontier (nonnegOrthant S))) ∧
        SatisfiesLaSalleOn N (cvxPwlrDot (maxMinMatrix v) N R_rate) R_rate x₀ ∧
        (∀ {xStar : S → ℝ}, IsIsolatedEquilibrium N R_rate x₀ xStar →
          N.equilibriumSet R_rate x₀ = {xStar} ∧
            IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar)) := by
  have hno_crit := theorem13_no_criticalSiphon hN hdim hUniq hv hv_ker hcons
  have hAnc := theorem13_hasCommonAncestor_of_isConservative hdim hUniq hv hv_ker hcons hno_zero
  have hno_in := inflowReactions_eq_empty_of_isConservative hcons hno_zero
  refine ⟨hno_crit, hAnc, fun {R_rate} hR {x₀} hx₀ ↦ ?_⟩
  have hIn := isPositiveInflows_of_inflowReactions_eq_empty N R_rate hno_in
  have hL := ((isCvxPWLRLyapunovForFamily_def N (maxMinMatrix v)).mp
    (theorem13_part1_lyap hN hdim hUniq hv hv_ker)).2.2 R_rate hR
  have hLaSalle := lasalle_of_interior_and_noCriticalSiphons hR hIn hno_crit hx₀
    fun _ hx hx0 hker ↦ theorem13_part2_lasalle_interior hN hdim hUniq hv hv_ker hAnc hR hx hx0 hker
  exact ⟨fun hx hx0 ↦ omegaLimitSet_subset_posOrthant_of_noCriticalSiphons hcons hno_crit hR hIn
      hx₀ hx hx0, hLaSalle,
    fun hIso ↦ corollary3_cvx_of_isConservative N (maxMinMatrix v) hL hR hcons hLaSalle hIso⟩

/-- **Theorem 13 (`\ref{th.maxmin}`)**: full statement combining Parts 1, 2, and 3. -/
theorem theorem13_maxmin {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    [Nonempty R] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) :
    IsCvxPWLRLyapunovForFamily N (maxMinMatrix v) ∧
    (HasCommonAncestor N → ∀ {R_rate : (S → ℝ) → R → ℝ}, IsAdmissibleKinetics N R_rate →
      ∀ {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}, N.IsCRNSolution R_rate xtilde →
        xtilde 0 ∈ posOrthant S →
        (∀ t ≥ 0, cvxPwlrDot (maxMinMatrix v) N R_rate (xtilde t) = 0 ∧
          xtilde t ∈ N.stoichClass x₀) →
        ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀) ∧
    (N.IsConservative →
      (∀ j : R, (∃ i : S, 0 < N.alpha i j) ∨ (∃ i : S, 0 < N.beta i j)) →
      (∀ P : Set S, ¬ N.IsCriticalSiphon P) ∧ HasCommonAncestor N ∧
      (∀ {R_rate : (S → ℝ) → R → ℝ}, IsAdmissibleKinetics N R_rate →
        ∀ {x₀ : S → ℝ}, x₀ ∈ posOrthant S →
          (∀ {x : ℝ → S → ℝ}, N.IsCRNSolution R_rate x → x 0 = x₀ →
            ODE.omegaLimitSet x ⊆ posOrthant S ∧
              Disjoint (ODE.omegaLimitSet x) (frontier (nonnegOrthant S))) ∧
          SatisfiesLaSalleOn N (cvxPwlrDot (maxMinMatrix v) N R_rate) R_rate x₀ ∧
          (∀ {xStar : S → ℝ}, IsIsolatedEquilibrium N R_rate x₀ xStar →
            N.equilibriumSet R_rate x₀ = {xStar} ∧
              IsGloballyAsymptoticallyStableOn N R_rate (N.stoichClass x₀) x₀ xStar))) :=
  ⟨theorem13_part1_lyap hN hdim hUniq hv hv_ker,
    fun hAnc {_} hR {_} {_} hx hx0 hker ↦
      theorem13_part2_lasalle_interior hN hdim hUniq hv hv_ker hAnc hR hx hx0 hker,
    fun hcons hno_zero ↦ theorem13_part3_conservative hN hdim hUniq hv hv_ker hcons hno_zero⟩

/-! ## Section V.C: Theorem 14 (`\ref{th2}`) — Reversible Extension -/

/-- Set $\mathbf{V}_{R'} \subseteq R$ of reactions that are the unique input reaction for every
species they produce (Theorem 14, L673 true graphical condition). -/
def uniqueInputProductReactions {S R : Type*} (N : ReactionNetwork S R) : Set R :=
  {j : R | ∀ i : S, 0 < N.beta i j → ∀ k : R, 0 < N.beta i k → k = j}
lemma uniqueInputProductReactions_def {S R : Type*} (N : ReactionNetwork S R) :
    uniqueInputProductReactions N =
      {j : R | ∀ i : S, 0 < N.beta i j → ∀ k : R, 0 < N.beta i k → k = j} := by rfl
@[simp]
lemma mem_uniqueInputProductReactions_iff {S R : Type*} {N : ReactionNetwork S R} {j : R} :
    j ∈ uniqueInputProductReactions N ↔
      ∀ i : S, 0 < N.beta i j → ∀ k : R, 0 < N.beta i k → k = j := by rfl

/-- Extended network $(\mathscr{S}, \tilde{\mathscr{R}})$ adjoining the reverse of each reaction
in $V'$ (Theorem 14, L673--674). -/
def addReverseReactions {S R : Type*} (N : ReactionNetwork S R) (V' : Set R) :
    ReactionNetwork S (R ⊕ {j : R // j ∈ V'}) where
  alpha i | Sum.inl j => N.alpha i j | Sum.inr j => N.beta i j.1
  beta i | Sum.inl j => N.beta i j | Sum.inr j => N.alpha i j.1
@[simp] lemma addReverseReactions_alpha_inl {S R : Type*} (N : ReactionNetwork S R) (V' : Set R)
    (i : S) (j : R) : (addReverseReactions N V').alpha i (Sum.inl j) = N.alpha i j := by rfl
@[simp] lemma addReverseReactions_alpha_inr {S R : Type*} (N : ReactionNetwork S R) (V' : Set R)
    (i : S) (j : {j : R // j ∈ V'}) :
    (addReverseReactions N V').alpha i (Sum.inr j) = N.beta i j.1 := by rfl
@[simp] lemma addReverseReactions_beta_inl {S R : Type*} (N : ReactionNetwork S R) (V' : Set R)
    (i : S) (j : R) : (addReverseReactions N V').beta i (Sum.inl j) = N.beta i j := by rfl
@[simp] lemma addReverseReactions_beta_inr {S R : Type*} (N : ReactionNetwork S R) (V' : Set R)
    (i : S) (j : {j : R // j ∈ V'}) :
    (addReverseReactions N V').beta i (Sum.inr j) = N.alpha i j.1 := by rfl
lemma addReverseReactions_stoichMatrix_inl {S R : Type*} (N : ReactionNetwork S R)
    (V' : Set R) (i : S) (j : R) :
    (addReverseReactions N V').stoichMatrix i (Sum.inl j) = N.stoichMatrix i j := by
  simp [ReactionNetwork.stoichMatrix_apply]
lemma addReverseReactions_stoichMatrix_inr {S R : Type*} (N : ReactionNetwork S R)
    (V' : Set R) (i : S) (j : {j : R // j ∈ V'}) :
    (addReverseReactions N V').stoichMatrix i (Sum.inr j) = -N.stoichMatrix i j.1 := by
  simp [ReactionNetwork.stoichMatrix_apply]

/-- Net reaction flux vector $\tilde{r}_j = r_j - \chi_j r_{-j}$ (`\eqref{e.lyap_r}`). -/
noncomputable def netFlux {R : Type*} (V' : Set R)
    (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) (j : R) : ℝ :=
  by classical exact r (Sum.inl j) - if h : j ∈ V' then r (Sum.inr ⟨j, h⟩) else 0
lemma netFlux_def {R : Type*} (V' : Set R) (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) :
    netFlux V' r = fun j ↦ by
      classical exact r (Sum.inl j) - if h : j ∈ V' then r (Sum.inr ⟨j, h⟩) else 0 := by rfl
lemma netFlux_apply_of_mem {R : Type*} {V' : Set R} (r : (R ⊕ {j : R // j ∈ V'}) → ℝ)
    {j : R} (hj : j ∈ V') : netFlux V' r j = r (Sum.inl j) - r (Sum.inr ⟨j, hj⟩) := by
  classical simp [netFlux, hj]
lemma netFlux_apply_of_not_mem {R : Type*} {V' : Set R} (r : (R ⊕ {j : R // j ∈ V'}) → ℝ)
    {j : R} (hj : j ∉ V') : netFlux V' r j = r (Sum.inl j) := by
  classical simp [netFlux, hj]
private lemma sum_addReverse_eq_dot_netFlux {R : Type*} [Fintype R] (V' : Set R)
    [Fintype {j : R // j ∈ V'}] (w : R → ℝ) (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) :
    (∑ j : R, w j * r (Sum.inl j)) + ∑ j : {j : R // j ∈ V'}, (-w j.1) * r (Sum.inr j) =
      w ⬝ᵥ netFlux V' r := by
  classical
  have hsub : ∑ j : {j : R // j ∈ V'}, w j.1 * r (Sum.inr j) =
      ∑ j : R, if h : j ∈ V' then w j * r (Sum.inr ⟨j, h⟩) else 0 := by
    have h1 : (∑ j : R, if h : j ∈ V' then w j * r (Sum.inr ⟨j, h⟩) else 0) =
        ∑ j ∈ Finset.univ.filter (· ∈ V'), if h : j ∈ V' then w j * r (Sum.inr ⟨j, h⟩) else 0 := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
    rw [h1, ← Finset.sum_coe_sort (Finset.univ.filter (· ∈ V'))]
    exact (Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun j ↦ by
      have hj : j.1 ∈ V' := (Finset.mem_filter.mp j.2).2; simp only [hj, ↓reduceDIte]; rfl).symm
  simp_rw [neg_mul, Finset.sum_neg_distrib, hsub, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j ∈ V'
  · rw [netFlux_apply_of_mem r h]; simp [h]; ring
  · rw [netFlux_apply_of_not_mem r h]; simp [h]
lemma addReverseReactions_stoichMatrix_mulVec {S R : Type*} [Fintype R]
    (N : ReactionNetwork S R) (V' : Set R) [Fintype {j : R // j ∈ V'}]
    (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) :
    (addReverseReactions N V').stoichMatrix *ᵥ r = N.stoichMatrix *ᵥ netFlux V' r := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    addReverseReactions_stoichMatrix_inl, addReverseReactions_stoichMatrix_inr]
  exact sum_addReverse_eq_dot_netFlux V' (N.stoichMatrix i) r

/-- Convex PWLR matrix for `\eqref{e.lyap_r}` of Theorem 14. -/
noncomputable def netFluxMatrix {R : Type*} [DecidableEq R] (v : R → ℝ) (V' : Set R) :
    Matrix (R × R) (R ⊕ {j : R // j ∈ V'}) ℝ :=
  Matrix.of fun p u ↦ match u with
    | Sum.inl j => maxMinMatrix v p j | Sum.inr j => -maxMinMatrix v p j.1
lemma netFluxMatrix_def {R : Type*} [DecidableEq R] (v : R → ℝ) (V' : Set R) :
    netFluxMatrix v V' = Matrix.of fun p u ↦ match u with
      | Sum.inl j => maxMinMatrix v p j | Sum.inr j => -maxMinMatrix v p j.1 := by rfl
@[simp]
lemma netFluxMatrix_mulVec_apply {R : Type*} [Fintype R] [DecidableEq R]
    (v : R → ℝ) (V' : Set R) [Fintype {j : R // j ∈ V'}]
    (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) (q s : R) :
    (netFluxMatrix v V' *ᵥ r) (q, s) = (v q)⁻¹ * netFlux V' r q - (v s)⁻¹ * netFlux V' r s := by
  rw [← maxMinMatrix_mulVec_apply v (netFlux V' r) q s]
  simpa [netFluxMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
    sum_addReverse_eq_dot_netFlux V' (maxMinMatrix v (q, s)) r
lemma cvxPWL_netFluxMatrix {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (v : R → ℝ) (V' : Set R) [Fintype {j : R // j ∈ V'}] (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) :
    cvxPWL (netFluxMatrix v V') r =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * netFlux V' r j) -
        (Finset.univ.inf' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * netFlux V' r j) := by
  have heq : netFluxMatrix v V' *ᵥ r = maxMinMatrix v *ᵥ netFlux V' r := by ext ⟨q, s⟩; simp
  rw [cvxPWL_def, heq, ← cvxPWL_def, cvxPWL_maxMinMatrix]
private lemma fullCoeff_netFluxMatrix_dot {R : Type*} [Fintype R] [DecidableEq R]
    (v : R → ℝ) (V' : Set R) [Fintype {j : R // j ∈ V'}]
    (p : (R × R) ⊕ (R × R)) (r : (R ⊕ {j : R // j ∈ V'}) → ℝ) :
    fullCoeff (netFluxMatrix v V') p ⬝ᵥ r = match p with
      | Sum.inl (q, s) => (v q)⁻¹ * netFlux V' r q - (v s)⁻¹ * netFlux V' r s
      | Sum.inr (q, s) => (v s)⁻¹ * netFlux V' r s - (v q)⁻¹ * netFlux V' r q := by
  rcases p with ⟨q, s⟩ | ⟨q, s⟩
  · rw [fullCoeff_inl]; exact netFluxMatrix_mulVec_apply v V' r q s
  · rw [fullCoeff_inr, neg_dotProduct]; change -(netFluxMatrix v V' *ᵥ r) (q, s) = _
    rw [netFluxMatrix_mulVec_apply]; ring
private lemma stoichMatrix_mulVec_eq_single_of_uniqueInput {S R : Type*} [Fintype R]
    {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis) (hUniq : HasUniqueOutputReaction N)
    {v : R → ℝ} (hv : v ∈ posOrthant R) (hv_ker : N.stoichMatrix *ᵥ v = 0)
    {q : R} (hq : q ∈ uniqueInputProductReactions N) {i : S} (hβ : 0 < N.beta i q) (r : R → ℝ) :
    ∃ ℓ : R, (N.stoichMatrix *ᵥ r) i =
      (N.beta i q : ℝ) * v q * ((v q)⁻¹ * r q - (v ℓ)⁻¹ * r ℓ) := by
  classical
  obtain ⟨ℓ, hαℓ, hℓ_uniq⟩ := hUniq i; refine ⟨ℓ, ?_⟩
  have hq_ne_ℓ : q ≠ ℓ := fun heq ↦ by
    subst heq; exact absurd ((N.noAutocatalysis_def.mp hNoAuto) i q) (Nat.mul_pos hαℓ hβ).ne'
  have hrow : ∀ u : R → ℝ, (N.stoichMatrix *ᵥ u) i =
      (N.beta i q : ℝ) * u q - (N.alpha i ℓ : ℝ) * u ℓ := fun u ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    have hαq : N.alpha i q = 0 :=
      (Nat.mul_eq_zero.mp ((N.noAutocatalysis_def.mp hNoAuto) i q)).resolve_right hβ.ne'
    have hβℓ : N.beta i ℓ = 0 := by
      by_contra h0; exact hq_ne_ℓ (hq i hβ ℓ (Nat.pos_of_ne_zero h0)).symm
    rw [N.stoichMatrix_apply, hαq, Nat.cast_zero, sub_zero,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq_ne_ℓ.symm, Finset.mem_univ ℓ⟩),
      N.stoichMatrix_apply, hβℓ, Nat.cast_zero, zero_sub, neg_mul]
    have hrest : ∑ k ∈ (Finset.univ.erase q).erase ℓ, N.stoichMatrix i k * u k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hαk : N.alpha i k = 0 := by
          by_contra h0; exact Finset.ne_of_mem_erase hk (hℓ_uniq k (Nat.pos_of_ne_zero h0))
        have hβk : N.beta i k = 0 := by
          by_contra h0; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            (hq i hβ k (Nat.pos_of_ne_zero h0))
        simp [hαk, hβk]
    rw [hrest, add_zero, ← sub_eq_add_neg]
  have hbal : (N.alpha i ℓ : ℝ) * v ℓ = (N.beta i q : ℝ) * v q := by
    have hv0 : (N.stoichMatrix *ᵥ v) i = 0 := congrFun hv_ker i; rw [hrow v] at hv0; linarith
  rw [hrow r]; have hvq := (hv q).ne'; have hvℓ := (hv ℓ).ne'
  calc (N.beta i q : ℝ) * r q - (N.alpha i ℓ : ℝ) * r ℓ
      = (N.beta i q : ℝ) * v q * ((v q)⁻¹ * r q) -
          (N.alpha i ℓ : ℝ) * v ℓ * ((v ℓ)⁻¹ * r ℓ) := by field_simp [hvq, hvℓ]
    _ = (N.beta i q : ℝ) * v q * ((v q)⁻¹ * r q - (v ℓ)⁻¹ * r ℓ) := by rw [hbal]; ring
private lemma netFlux_rateTimeDeriv_terms_of_isExt {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {V' : Set R} [Fintype {j : R // j ∈ V'}]
    (hV' : V' ⊆ uniqueInputProductReactions N)
    {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ}
    (hR : IsAdmissibleKinetics (addReverseReactions N V') R_rate) {x : S → ℝ}
    (hx : x ∈ nonnegOrthant S) {σ : ℝ} {q : R}
    (hq_ext : ∀ j : R, (v j)⁻¹ * (σ • netFlux V' (R_rate x)) j ≤
      (v q)⁻¹ * (σ • netFlux V' (R_rate x)) q) :
    σ * rateTimeDeriv (addReverseReactions N V') R_rate x (Sum.inl q) ≤ 0 ∧
    (∀ hq : q ∈ V', 0 ≤ σ * rateTimeDeriv (addReverseReactions N V') R_rate x (Sum.inr ⟨q, hq⟩)) ∧
    σ * netFlux V' (rateTimeDeriv (addReverseReactions N V') R_rate x) q ≤ 0 := by
  have hmul_smul : ∀ (a : ℝ) (i : S), σ * (a * (N.stoichMatrix *ᵥ netFlux V' (R_rate x)) i) =
      a * (N.stoichMatrix *ᵥ (σ • netFlux V' (R_rate x))) i := fun a i ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hfwd : σ * rateTimeDeriv (addReverseReactions N V') R_rate x (Sum.inl q) ≤ 0 := by
    rw [rateTimeDeriv_def, ReactionNetwork.drift_def, addReverseReactions_stoichMatrix_mulVec,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_; rw [hmul_smul]
    rcases Nat.eq_zero_or_pos (N.alpha i q) with ha0 | hapos
    · rw [(hR.monotone_reactants x hx i (Sum.inl q)).2 ha0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos ((hR.monotone_reactants x hx i (Sum.inl q)).1 hapos)
        (stoichMatrix_mulVec_nonpos_of_isMax hNoAuto hUniq hv hv_ker hq_ext hapos)
  have hrev : ∀ hq : q ∈ V',
      0 ≤ σ * rateTimeDeriv (addReverseReactions N V') R_rate x (Sum.inr ⟨q, hq⟩) := fun hq ↦ by
    rw [rateTimeDeriv_def, ReactionNetwork.drift_def, addReverseReactions_stoichMatrix_mulVec,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_; rw [hmul_smul]
    rcases Nat.eq_zero_or_pos (N.beta i q) with hb0 | hbpos
    · rw [(hR.monotone_reactants x hx i (Sum.inr ⟨q, hq⟩)).2 hb0, zero_mul]
    · obtain ⟨ℓ, hℓ⟩ := stoichMatrix_mulVec_eq_single_of_uniqueInput hNoAuto hUniq hv hv_ker
        (hV' hq) hbpos (σ • netFlux V' (R_rate x))
      refine mul_nonneg ((hR.monotone_reactants x hx i (Sum.inr ⟨q, hq⟩)).1 hbpos) ?_; rw [hℓ]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv q).le) (sub_nonneg.mpr (hq_ext ℓ))
  refine ⟨hfwd, hrev, ?_⟩
  by_cases hq : q ∈ V'
  · rw [netFlux_apply_of_mem _ hq, mul_sub]; linarith [hrev hq]
  · rw [netFlux_apply_of_not_mem _ hq]; exact hfwd

/-- **Theorem 14, Part 1 (`\ref{th2}`)**: under Theorem 13's hypotheses and
$V' \subseteq \mathbf{V}_{R'}$, `\eqref{e.lyap_r}` is a convex PWLR Lyapunov function for
`addReverseReactions N V'`. -/
theorem theorem14_part1_lyap {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    [Nonempty R] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {V' : Set R} [Fintype {j : R // j ∈ V'}]
    (hV' : V' ⊆ uniqueInputProductReactions N) :
    IsCvxPWLRLyapunovForFamily (addReverseReactions N V') (netFluxMatrix v V') := by
  classical
  have hNoAuto := (N.isWellPosedNetwork_def.mp hN).1
  let vExt : (R ⊕ {j : R // j ∈ V'}) → ℝ := fun u ↦
    match u with | Sum.inl j => if j ∈ V' then 2 * v j else v j | Sum.inr j => v j.1
  have hvExt_pos : vExt ∈ posOrthant (R ⊕ {j : R // j ∈ V'}) := fun u ↦ by
    cases u with
    | inl j => dsimp [vExt]; split_ifs; exacts [mul_pos two_pos (hv j), hv j]
    | inr j => exact hv j.1
  have hvExt_net : netFlux V' vExt = v := funext fun j ↦ by
    by_cases hj : j ∈ V'
    · rw [netFlux_apply_of_mem vExt hj]; simp [vExt, hj]; ring
    · rw [netFlux_apply_of_not_mem vExt hj]; simp [vExt, hj]
  have hvExt_ker : netFluxMatrix v V' *ᵥ vExt = 0 := by
    ext ⟨q, s⟩; rw [netFluxMatrix_mulVec_apply, hvExt_net, Pi.zero_apply,
      inv_mul_cancel₀ (hv q).ne', inv_mul_cancel₀ (hv s).ne', sub_self]
  refine (isCvxPWLRLyapunovForFamily_def _ _).mpr ⟨inferInstance, ⟨vExt, hvExt_pos, hvExt_ker⟩,
    fun R_rate hR ↦ ⟨inferInstance, ⟨vExt, hvExt_pos, hvExt_ker⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [addReverseReactions_stoichMatrix_mulVec,
      ← cvxPWL_maxMinMatrix_eq_zero_iff hdim hv hv_ker (netFlux V' (R_rate x)),
      cvxPWL_netFluxMatrix, cvxPWL_maxMinMatrix]
  · refine (cvxPwlrDot_le_iff (netFluxMatrix v V') (addReverseReactions N V') R_rate x 0).mpr
      fun p hp ↦ ?_; rw [cvxPWL_netFluxMatrix] at hp
    rcases p with ⟨q, s⟩ | ⟨q, s⟩ <;>
      (rw [fullCoeff_netFluxMatrix_dot] at hp ⊢; dsimp only at hp ⊢
       exact maxMin_pair_nonpos_of_signed hv (fun σ _ hq ↦
         (netFlux_rateTimeDeriv_terms_of_isExt hNoAuto hUniq hv hv_ker hV' hR hx hq).2.2) hp)
private lemma hasDerivWithinAt_netFlux_comp {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {V' : Set R} [Fintype {j : R // j ∈ V'}]
    {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ}
    (hR : IsAdmissibleKinetics (addReverseReactions N V') R_rate)
    {x : ℝ → S → ℝ} (hx : (addReverseReactions N V').IsCRNSolution R_rate x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ netFlux V' (R_rate (x s)))
      (netFlux V' (rateTimeDeriv (addReverseReactions N V') R_rate (x t))) (Ici 0) t := by
  let L : ((R ⊕ {j : R // j ∈ V'}) → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := netFlux V'
      map_add' := fun u w ↦ funext fun j ↦ by
        by_cases hj : j ∈ V' <;> simp [netFlux_apply_of_mem, netFlux_apply_of_not_mem, hj]; ring
      map_smul' := fun c u ↦ funext fun j ↦ by
        by_cases hj : j ∈ V' <;> simp [netFlux_apply_of_mem, netFlux_apply_of_not_mem, hj]; ring }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_rate_comp (addReverseReactions N V') hR hx ht)

/-- Along any CRN solution of `addReverseReactions N V'`, the maximum scaled net flux is
nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_max_scaledNetFlux_along_solution {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Nonempty R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {V' : Set R} [Fintype {j : R // j ∈ V'}]
    (hV' : V' ⊆ uniqueInputProductReactions N) {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ}
    (hR : IsAdmissibleKinetics (addReverseReactions N V') R_rate) {x : ℝ → S → ℝ}
    (hx : (addReverseReactions N V').IsCRNSolution R_rate x) :
    AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ (v j)⁻¹ * netFlux V' (R_rate (x t)) j)) (Ici 0) :=
  (scaled_sup_inf_monotone hv (fun _ ht ↦ hasDerivWithinAt_netFlux_comp hR hx ht) fun t ht _ _ hq ↦
    (netFlux_rateTimeDeriv_terms_of_isExt hNoAuto hUniq hv hv_ker hV' hR
      (((addReverseReactions N V').isCRNSolution_def R_rate x).mp hx |>.1 t ht) hq).2.2).1

/-- Along any CRN solution of `addReverseReactions N V'`, the minimum scaled net flux is
nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_min_scaledNetFlux_along_solution {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Nonempty R] {N : ReactionNetwork S R} (hNoAuto : N.NoAutocatalysis)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {V' : Set R} [Fintype {j : R // j ∈ V'}]
    (hV' : V' ⊆ uniqueInputProductReactions N) {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ}
    (hR : IsAdmissibleKinetics (addReverseReactions N V') R_rate) {x : ℝ → S → ℝ}
    (hx : (addReverseReactions N V').IsCRNSolution R_rate x) :
    MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ (v j)⁻¹ * netFlux V' (R_rate (x t)) j)) (Ici 0) :=
  (scaled_sup_inf_monotone hv (fun _ ht ↦ hasDerivWithinAt_netFlux_comp hR hx ht) fun t ht _ _ hq ↦
    (netFlux_rateTimeDeriv_terms_of_isExt hNoAuto hUniq hv hv_ker hV' hR
      (((addReverseReactions N V').isCRNSolution_def R_rate x).mp hx |>.1 t ht) hq).2.2).2
private lemma addReverseReactions_vecMul_zero {S R : Type*} [Fintype S] (N : ReactionNetwork S R)
    (V' : Set R) {d : S → ℝ} (hd : d ᵥ* N.stoichMatrix = 0) :
    d ᵥ* (addReverseReactions N V').stoichMatrix = 0 := by
  ext u; cases u with
  | inl j => simpa [Matrix.vecMul, dotProduct] using congrFun hd j
  | inr j =>
      have hj := congrFun hd j.1
      simp only [Matrix.vecMul, dotProduct, addReverseReactions_stoichMatrix_inr, mul_neg,
        Finset.sum_neg_distrib, Pi.zero_apply] at hj ⊢; linarith
private lemma addReverseReactions_isCriticalSiphon_imp {S R : Type*} [Fintype S]
    (N : ReactionNetwork S R) (V' : Set R) {P : Set S}
    (hP : (addReverseReactions N V').IsCriticalSiphon P) : N.IsCriticalSiphon P := by
  obtain ⟨hP_siph, hP_cs⟩ := ((addReverseReactions N V').isCriticalSiphon_def P).mp hP
  obtain ⟨hP_ne, hP_io⟩ := ((addReverseReactions N V').isSiphon_def P).mp hP_siph
  refine (N.isCriticalSiphon_def P).mpr ⟨(N.isSiphon_def P).mpr ⟨hP_ne, fun j hj ↦ ?_⟩,
    (N.isCriticalSpeciesSet_def P).mpr fun ⟨d, hd, hsupp⟩ ↦
      ((addReverseReactions N V').isCriticalSpeciesSet_def P).mp hP_cs
        ⟨d, ((addReverseReactions N V').isConservationLaw_def d).mpr
          ⟨((N.isConservationLaw_def d).mp hd).1,
            addReverseReactions_vecMul_zero N V' ((N.isConservationLaw_def d).mp hd).2⟩, hsupp⟩⟩
  obtain ⟨i, hiP, hβ⟩ := (N.mem_inputReactions_iff).mp hj
  obtain ⟨i', hi'P, hα⟩ := ((addReverseReactions N V').mem_outputReactions_iff).mp
    (hP_io (((addReverseReactions N V').mem_inputReactions_iff (j := Sum.inl j)).mpr ⟨i, hiP, hβ⟩))
  exact (N.mem_outputReactions_iff).mpr ⟨i', hi'P, hα⟩

/-- **Theorem 14 (`\ref{th2}`)**: full statement for `addReverseReactions N V'` under
$V' \subseteq \mathbf{V}_{R'}$ (`uniqueInputProductReactions N`). -/
theorem theorem14_reversible_maxmin {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [DecidableEq R] [Nonempty R] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    (hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1)
    (hUniq : HasUniqueOutputReaction N) {v : R → ℝ} (hv : v ∈ posOrthant R)
    (hv_ker : N.stoichMatrix *ᵥ v = 0) {V' : Set R} [Fintype {j : R // j ∈ V'}]
    (hV' : V' ⊆ uniqueInputProductReactions N) :
    IsCvxPWLRLyapunovForFamily (addReverseReactions N V') (netFluxMatrix v V') ∧
    (HasCommonAncestor N → ∀ {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ},
      IsAdmissibleKinetics (addReverseReactions N V') R_rate →
      ∀ {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ},
        (addReverseReactions N V').IsCRNSolution R_rate xtilde → xtilde 0 ∈ posOrthant S →
        (∀ t ≥ 0, cvxPwlrDot (netFluxMatrix v V') (addReverseReactions N V') R_rate
            (xtilde t) = 0 ∧ xtilde t ∈ (addReverseReactions N V').stoichClass x₀) →
        ∀ t ≥ 0, xtilde t ∈ (addReverseReactions N V').equilibriumSet R_rate x₀) ∧
    (N.IsConservative →
      (∀ j : R, (∃ i : S, 0 < N.alpha i j) ∨ (∃ i : S, 0 < N.beta i j)) →
      (∀ P : Set S, ¬ (addReverseReactions N V').IsCriticalSiphon P) ∧
      (∀ {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ},
        IsAdmissibleKinetics (addReverseReactions N V') R_rate →
        ∀ {x₀ : S → ℝ}, x₀ ∈ posOrthant S →
          (∀ {x : ℝ → S → ℝ}, (addReverseReactions N V').IsCRNSolution R_rate x → x 0 = x₀ →
            ODE.omegaLimitSet x ⊆ posOrthant S ∧
              Disjoint (ODE.omegaLimitSet x) (frontier (nonnegOrthant S))) ∧
          SatisfiesLaSalleOn (addReverseReactions N V')
            (cvxPwlrDot (netFluxMatrix v V') (addReverseReactions N V') R_rate) R_rate x₀ ∧
          (∀ {xStar : S → ℝ}, IsIsolatedEquilibrium (addReverseReactions N V') R_rate x₀ xStar →
            (addReverseReactions N V').equilibriumSet R_rate x₀ = {xStar} ∧
              IsGloballyAsymptoticallyStableOn (addReverseReactions N V') R_rate
                ((addReverseReactions N V').stoichClass x₀) x₀ xStar))) := by
  have hNoAuto := (N.isWellPosedNetwork_def.mp hN).1; set Ntilde := addReverseReactions N V'
  have hpart1 := theorem14_part1_lyap hN hdim hUniq hv hv_ker hV'
  have hpart2 (hAnc : HasCommonAncestor N) {R_rate : (S → ℝ) → (R ⊕ {j : R // j ∈ V'}) → ℝ}
      (hR : IsAdmissibleKinetics Ntilde R_rate) {x₀ : S → ℝ} {xtilde : ℝ → S → ℝ}
      (hx : Ntilde.IsCRNSolution R_rate xtilde) (hx_pos0 : xtilde 0 ∈ posOrthant S)
      (hker : ∀ t ≥ 0, cvxPwlrDot (netFluxMatrix v V') Ntilde R_rate (xtilde t) = 0 ∧
        xtilde t ∈ Ntilde.stoichClass x₀) :
      ∀ t ≥ 0, xtilde t ∈ Ntilde.equilibriumSet R_rate x₀ := by
    have hL := ((isCvxPWLRLyapunovForFamily_def Ntilde (netFluxMatrix v V')).mp hpart1).2.2 _ hR
    have hx_pos : ∀ t ≥ 0, xtilde t ∈ posOrthant S := fun t ht i ↦
      x_pos_of_pos_le hR hx le_rfl ht (hx_pos0 i)
    have hzero := maxMin_zero_of_signed_step hAnc
      (f := fun t j ↦ (v j)⁻¹ * netFlux V' (R_rate (xtilde t)) j)
      (continuousOn_pi.mpr fun j ↦ continuousOn_const.mul ((continuous_apply j).comp_continuousOn
        fun t ht ↦ (hasDerivWithinAt_netFlux_comp hR hx ht).continuousWithinAt))
      (antitoneOn_max_scaledNetFlux_along_solution hNoAuto hUniq hv hv_ker hV' hR hx)
      (monotoneOn_min_scaledNetFlux_along_solution hNoAuto hUniq hv hv_ker hV' hR hx)
      (fun t₁ ht₁ t₂ ht₂ ↦ by simpa only [cvxPWL_netFluxMatrix] using
        cvxPWL_const_of_cvxPwlrDot_eq_zero hL hR hx (fun t ht ↦ (hker t ht).1) t₁ ht₁ t₂ ht₂)
      (fun σ hσ {a b} ha_pos _ k j hjk hk_ext hconst t ht ↦ by
        have ht_pos := ha_pos.trans ht.1
        have hnet0 := deriv_eq_zero_of_const_on_Ioo hv ha_pos ht
          (hasDerivWithinAt_netFlux_comp hR hx ht_pos.le) hconst
        have hk_ext' : ∀ ℓ : R, (v ℓ)⁻¹ * (σ • netFlux V' (R_rate (xtilde t))) ℓ ≤
            (v k)⁻¹ * (σ • netFlux V' (R_rate (xtilde t))) k :=
          fun ℓ ↦ by simpa [mul_left_comm] using hk_ext t ht ℓ
        have hterms := netFlux_rateTimeDeriv_terms_of_isExt hNoAuto hUniq hv hv_ker hV' hR
          (posOrthant_subset_nonnegOrthant S (hx_pos t ht_pos.le)) hk_ext'
        have hfwd0 : rateTimeDeriv Ntilde R_rate (xtilde t) (Sum.inl k) = 0 := by
          by_cases hkV : k ∈ V'
          · have hσ_mul : σ * rateTimeDeriv Ntilde R_rate (xtilde t) (Sum.inl k) = 0 := by
              have := congrArg (σ * ·) (netFlux_apply_of_mem _ hkV ▸ hnet0)
              rw [mul_sub, mul_zero] at this; linarith [hterms.1, hterms.2.1 hkV]
            rcases hσ with rfl | rfl <;> linarith
          · rw [netFlux_apply_of_not_mem _ hkV] at hnet0; exact hnet0
        obtain ⟨i, hβ, hα⟩ := (N.isReactionStep_def j k).mp hjk
        rw [rateTimeDeriv_def, ReactionNetwork.drift_def, addReverseReactions_stoichMatrix_mulVec,
          Matrix.mulVec, dotProduct] at hfwd0
        exact scaled_eq_of_jac_dot_stoich_eq_zero hNoAuto hUniq hv hv_ker hσ hα hβ
          (fun m hm ↦ (hR.monotone_reactants _ (posOrthant_subset_nonnegOrthant S
            (hx_pos t ht_pos.le)) m (Sum.inl k)).1 hm)
          (fun m hm ↦ (hR.monotone_reactants _ (posOrthant_subset_nonnegOrthant S
            (hx_pos t ht_pos.le)) m (Sum.inl k)).2 hm)
          (hR.strict_pos_interior (xtilde t) (hx_pos t ht_pos.le) i (Sum.inl k) hα) hk_ext' hfwd0)
    intro t ht; refine (Ntilde.mem_equilibriumSet_iff).mpr ⟨(hker t ht).2, ?_⟩
    rw [Ntilde.drift_def]
    exact (hL.posDef (xtilde t) (posOrthant_subset_nonnegOrthant S (hx_pos t ht))).mp
      ((cvxPWL_netFluxMatrix v V' (R_rate (xtilde t))).trans (hzero t ht))
  refine ⟨hpart1, fun hAnc {_} hR {_} {_} hx hx0 hker ↦ hpart2 hAnc hR hx hx0 hker,
    fun hcons hno_zero ↦ ?_⟩
  have hno_crit : ∀ P : Set S, ¬ Ntilde.IsCriticalSiphon P := fun P hP ↦
    theorem13_no_criticalSiphon hN hdim hUniq hv hv_ker hcons P
      (addReverseReactions_isCriticalSiphon_imp N V' hP)
  have hAnc := theorem13_hasCommonAncestor_of_isConservative hdim hUniq hv hv_ker hcons hno_zero
  obtain ⟨d, hd_pos, hd_ker⟩ := (N.isConservative_def).mp hcons
  have hcons_tilde : Ntilde.IsConservative :=
    (Ntilde.isConservative_def).mpr ⟨d, hd_pos, addReverseReactions_vecMul_zero N V' hd_ker⟩
  have hno_in_tilde := inflowReactions_eq_empty_of_isConservative hcons_tilde fun u ↦ by
    cases u with | inl j => exact hno_zero j | inr j => exact (hno_zero j.1).symm
  refine ⟨hno_crit, fun {R_rate} hR {x₀} hx₀ ↦ ?_⟩
  have hIn := isPositiveInflows_of_inflowReactions_eq_empty Ntilde R_rate hno_in_tilde
  have hL := ((isCvxPWLRLyapunovForFamily_def Ntilde (netFluxMatrix v V')).mp hpart1).2.2 R_rate hR
  have hLaSalle := lasalle_of_interior_and_noCriticalSiphons hR hIn hno_crit hx₀
    fun _ hx hx0 hker ↦ hpart2 hAnc hR hx hx0 hker
  exact ⟨fun hx hx0 ↦ omegaLimitSet_subset_posOrthant_of_noCriticalSiphons hcons_tilde hno_crit hR
      hIn hx₀ hx hx0, hLaSalle, fun hIso ↦
      corollary3_cvx_of_isConservative Ntilde (netFluxMatrix v V') hL hR hcons_tilde hLaSalle hIso⟩

/-! ## Erratum Counterexample to the Column-Count Rephrasing in Theorem 14 (L673) -/

/-- Three-species, three-reaction CRN $X_0 \to X_1$, $X_2 \to X_1$, $2 X_1 \to X_0 + X_2$
refuting the parenthetical column-count rephrasing in Theorem 14 (L673). -/
def theorem14CounterexampleCRN : ReactionNetwork (Fin 3) (Fin 3) where
  alpha := !![1, 0, 0; 0, 0, 2; 0, 1, 0]
  beta := !![0, 0, 1; 1, 1, 0; 0, 0, 1]

/-- **Erratum Counterexample to Theorem 14 (L673 column-count slip)**:
`theorem14CounterexampleCRN` satisfies every hypothesis of Theorem 13 and is conservative. Column
$0$ of $\Gamma$ has only one positive entry, yet $X_1$ has two input reactions ($R_0, R_1$), so
$0 \notin \mathbf{V}_{R'}$. Adjoining $R_{-0} \colon X_1 \to X_0$ yields admissible mass-action
kinetics with $\dot{V}(x) > 0$ at $x = (1, 1, 1)$. -/
theorem theorem14_column_condition_counterexample :
    let N := theorem14CounterexampleCRN; let v : Fin 3 → ℝ := fun _ ↦ 1; let V' : Set (Fin 3) := {0}
    N.IsWellPosedNetwork ∧ N.IsConservative ∧
    Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1 ∧
    HasUniqueOutputReaction N ∧ v ∈ posOrthant (Fin 3) ∧ N.stoichMatrix *ᵥ v = 0 ∧
    (Finset.univ.filter (fun i : Fin 3 ↦ 0 < N.stoichMatrix i 0)).card = 1 ∧
    (0 : Fin 3) ∉ uniqueInputProductReactions N ∧
    (∃ (R_rate : (Fin 3 → ℝ) → (Fin 3 ⊕ {j : Fin 3 // j ∈ V'}) → ℝ) (x : Fin 3 → ℝ),
      IsAdmissibleKinetics (addReverseReactions N V') R_rate ∧ x ∈ posOrthant (Fin 3) ∧
      0 < cvxPwlrDot (netFluxMatrix v V') (addReverseReactions N V') R_rate x) ∧
    ¬ IsCvxPWLRLyapunovForFamily (addReverseReactions N V') (netFluxMatrix v V') := by
  classical
  dsimp only; let N := theorem14CounterexampleCRN; let v : Fin 3 → ℝ := fun _ ↦ 1
  let V' : Set (Fin 3) := {0}
  have hv_pos : v ∈ posOrthant (Fin 3) := fun _ ↦ zero_lt_one
  have hv_ker : N.stoichMatrix *ᵥ v = 0 := by
    ext i; fin_cases i <;>
      simp [N, theorem14CounterexampleCRN, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hN : N.IsWellPosedNetwork := (N.isWellPosedNetwork_def).mpr
    ⟨(N.noAutocatalysis_def).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [N, theorem14CounterexampleCRN],
      (N.hasPositiveFluxInKer_def).mpr ⟨v, hv_pos, hv_ker⟩⟩
  have hcons : N.IsConservative := (N.isConservative_def).mpr ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
    ext j; fin_cases j <;> simp [N, theorem14CounterexampleCRN, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three]; norm_num⟩
  have hdim : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1 := by
    let K := LinearMap.ker N.stoichMatrix.mulVecLin
    have hvM : v ∈ K := LinearMap.mem_ker.mpr hv_ker
    have htop : Submodule.span ℝ ({⟨v, hvM⟩} : Set K) = ⊤ := eq_top_iff.mpr fun ⟨w, hw⟩ _ ↦ by
        have hw0 : N.stoichMatrix *ᵥ w = 0 := LinearMap.mem_ker.mp hw
        have h0 := congrFun hw0 0; have h2 := congrFun hw0 2
        simp only [N, theorem14CounterexampleCRN, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          ReactionNetwork.stoichMatrix_apply] at h0 h2
        norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two] at h0 h2
        exact Submodule.mem_span_singleton.mpr ⟨w 2, Subtype.ext (funext fun i ↦ by
          fin_cases i <;> simp [v] <;> linarith)⟩
    rw [← finrank_top, ← htop, finrank_span_singleton fun h0 ↦
      one_ne_zero (congrFun (congrArg Subtype.val h0) 0)]
  have hUniq : HasUniqueOutputReaction N := fun i ↦ by
    fin_cases i
    · refine ⟨0, by simp [N, theorem14CounterexampleCRN], fun j hj ↦ by
        fin_cases j <;> simp [N, theorem14CounterexampleCRN] at hj ⊢⟩
    · refine ⟨2, by simp [N, theorem14CounterexampleCRN], fun j hj ↦ by
        fin_cases j <;> simp [N, theorem14CounterexampleCRN] at hj ⊢⟩
    · refine ⟨1, by simp [N, theorem14CounterexampleCRN], fun j hj ↦ by
        fin_cases j <;> simp [N, theorem14CounterexampleCRN] at hj ⊢⟩
  have hcol : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < N.stoichMatrix i 0)).card = 1 := by
    rw [show Finset.univ.filter (fun i : Fin 3 ↦ 0 < N.stoichMatrix i 0) = {1} by
      ext i; fin_cases i <;> simp [N, theorem14CounterexampleCRN], Finset.card_singleton]
  have hnot_uniq : (0 : Fin 3) ∉ uniqueInputProductReactions N := fun h0 ↦ absurd
    (h0 1 (by simp [N, theorem14CounterexampleCRN]) 1 (by simp [N, theorem14CounterexampleCRN]))
    (by decide)
  let Ntilde := addReverseReactions N V'; let k : (Fin 3 ⊕ {j : Fin 3 // j ∈ V'}) → ℝ := fun u ↦
    match u with | Sum.inl 0 => 15 | Sum.inl 1 => 1 | Sum.inl 2 => 4 | Sum.inr _ => 10
  have hR := isAdmissibleKinetics_massActionKinetics Ntilde (k := k) fun u ↦ by
    cases u with | inl j => fin_cases j <;> norm_num [k] | inr _ => norm_num [k]
  let R_rate := Ntilde.massActionKinetics k; let x : Fin 3 → ℝ := fun _ ↦ 1
  have hx_pos : x ∈ posOrthant (Fin 3) := fun _ ↦ zero_lt_one
  have hx_nn := posOrthant_subset_nonnegOrthant _ hx_pos
  have h0_mem : (0 : Fin 3) ∈ V' := Set.mem_singleton 0
  have hR_val : ∀ u, R_rate x u = k u := fun u ↦ by
    simp [R_rate, ReactionNetwork.massActionKinetics_apply, x]
  have hnet_val : netFlux V' (R_rate x) = ![5, 1, 4] := by
    ext j; fin_cases j
    · change netFlux V' (R_rate x) 0 = 5; rw [netFlux_apply_of_mem _ h0_mem, hR_val, hR_val]
      norm_num [k]
    · change netFlux V' (R_rate x) 1 = 1; rw [netFlux_apply_of_not_mem _ (by simp [V']), hR_val]
    · change netFlux V' (R_rate x) 2 = 4; rw [netFlux_apply_of_not_mem _ (by simp [V']), hR_val]
  have hcvx_val : cvxPWL (netFluxMatrix v V') (R_rate x) = 4 := by
    let f : Fin 3 → ℝ := fun j ↦ (v j)⁻¹ * (![(5 : ℝ), 1, 4] j)
    rw [cvxPWL_netFluxMatrix, hnet_val]
    have hsup : Finset.univ.sup' Finset.univ_nonempty f = 5 := le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [f, v])
      (le_trans (by norm_num [f, v]) (Finset.le_sup' f (Finset.mem_univ (0 : Fin 3))))
    have hinf : Finset.univ.inf' Finset.univ_nonempty f = 1 := le_antisymm
      ((Finset.inf'_le f (Finset.mem_univ (1 : Fin 3))).trans (by norm_num [f, v]))
      (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> norm_num [f, v])
    change Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f = 4
    rw [hsup, hinf]; norm_num
  have hdrift_val : Ntilde.drift R_rate x = ![-1, -2, 3] := by
    rw [Ntilde.drift_def, addReverseReactions_stoichMatrix_mulVec, hnet_val]; ext i; fin_cases i <;>
      simp [N, theorem14CounterexampleCRN, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hdot_pos : 0 < cvxPwlrDot (netFluxMatrix v V') Ntilde R_rate x := by
    have hle := le_cvxPwlrDot_of_eq (netFluxMatrix v V') Ntilde R_rate x (q := Sum.inl (0, 1)) (by
      rw [fullCoeff_netFluxMatrix_dot, hnet_val, hcvx_val]; norm_num [v])
    rw [fullCoeff_netFluxMatrix_dot] at hle; dsimp only at hle
    have hjac : ∀ u i, rateJacobian R_rate x u i = k u * (Ntilde.alpha i u : ℝ) := fun u i ↦ by
      dsimp only [R_rate]; rw [rateJacobian_massActionKinetics_apply Ntilde k hx_nn]
      split_ifs with h0 <;> simp [x, h0]
    have htd : ∀ u, rateTimeDeriv Ntilde R_rate x u =
        k u * (-(Ntilde.alpha 0 u : ℝ) - 2 * (Ntilde.alpha 1 u : ℝ) +
          3 * (Ntilde.alpha 2 u : ℝ)) := fun u ↦ by
      rw [rateTimeDeriv_def, hdrift_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp_rw [hjac]; norm_num; ring
    have hlhs : (v 0)⁻¹ * netFlux V' (rateTimeDeriv Ntilde R_rate x) 0 -
        (v 1)⁻¹ * netFlux V' (rateTimeDeriv Ntilde R_rate x) 1 = 2 := by
      rw [netFlux_apply_of_mem _ h0_mem, netFlux_apply_of_not_mem _ (by simp [V']), htd, htd, htd]
      simp only [Ntilde, N, addReverseReactions_alpha_inl, addReverseReactions_alpha_inr,
        theorem14CounterexampleCRN, k, v]
      norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    linarith
  exact ⟨hN, hcons, hdim, hUniq, hv_pos, hv_ker, hcol, hnot_uniq, ⟨R_rate, x, hR, hx_pos, hdot_pos⟩,
    fun hFam ↦ by linarith [(((isCvxPWLRLyapunovForFamily_def Ntilde (netFluxMatrix v V')).mp
      hFam).2.2 R_rate hR).nonincreasing x hx_nn]⟩

end Papers.arxiv_1407_0662
