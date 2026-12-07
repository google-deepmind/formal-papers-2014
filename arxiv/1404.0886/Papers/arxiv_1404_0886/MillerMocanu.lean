module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halit Orhan,
   "(\alpha,\beta,\lambda,\delta,m,\Omega)_p-Neighborhood for some families of analytic
   and multivalent functions", arXiv:1404.0886 (v2), https://arxiv.org/abs/1404.0886.
   Original paper copyright (c) 2014 Halit Orhan, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original author is implied. See README.md. -/

public import Papers.arxiv_1404_0886.Defs

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Complex.AbsMax

/-!
# Order-n Jack–Miller–Mocanu Lemma and Differential Subordination Bounds for Neighborhoods

This module formalizes the second half of Section 2 (lines 565–699) of Halit Orhan,
*$(\alpha,\beta,\lambda,\delta,m,\Omega)_p$-Neighborhood for some families of analytic and
multivalent functions* (`arXiv:1404.0886v2`). Using the order-$n$ form of Jack's / Miller–Mocanu's
maximum-modulus boundary derivative lemma on `Metric.ball (0 : ℂ) 1`, we prove that a strict
uniform bound on the phase-shifted derivative quotient of `salageanComboOp` implies a
corresponding strict uniform bound on the phase-shifted function quotient, placing `f` inside
`funcNeighborhood`.

Because `norm_exp_mul_I_sub_exp_mul_I` holds for arbitrary real angles `α, β : ℝ` and
evaluating the strict derivative-quotient inequality at `z = 0 ∈ Metric.ball (0 : ℂ) 1` already
forces `0 < δ * (p + n - m)` (hence `0 < δ`), both the angle-interval restriction
`-\pi ≤ α - β ≤ \pi` and the explicit lower threshold on `δ` are redundant and omitted from the
theorem binders.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1404.0886»`:

- `jacks_lemma_order`: order-`n` Jack / Miller–Mocanu lemma on `Metric.ball (0 : ℂ) 1` for
  holomorphic functions whose first `n` Taylor coefficients at the origin vanish.
- `norm_phaseDiff_salageanComboOp_lt_of_deriv_lt`: upper bound on the phase-shifted
  `iteratedDslope (p - m)` quotient of `salageanComboOp` deduced from a strict bound on
  the phase-shifted `iteratedDslope (p - m - 1)` derivative quotient.
- `mem_funcNeighborhood_of_deriv_salageanComboOp_lt`: corresponding membership criterion
  for `funcNeighborhood`.
- `exists_norm_phaseDiff_salageanComboOp_lt_witness`: concrete non-degenerate multivalent
  witness pair (`f ≠ g` in $\mathcal{A}_2(1)$ with geometric `2`-valence on the open unit disk)
  satisfying all hypotheses simultaneously.
- `norm_phaseDiff_salageanComboOp_zero_lt_of_deriv_lt`: `m = 0` specialization with angles
  `(φ, α)` matching the cited corollary of Sağsöz and Kamali (2013).
- `erratum_cor2_12_printed_mixed_angles_counterexample`: concrete counterexample on `f = id`
  and `g = id` refuting the literal mixed-angle misprint in the printed corollary.

## Source correspondence

In `main.tex` (`arXiv:1404.0886v2`, Section 2, lines 565–699):

- Lines 568–581 (Lemma 2.1): `jacks_lemma_order`.
- Lines 584–674, Eq. (2.6) (Theorem 2.11):
  `norm_phaseDiff_salageanComboOp_lt_of_deriv_lt`,
  `mem_funcNeighborhood_of_deriv_salageanComboOp_lt`,
  `exists_norm_phaseDiff_salageanComboOp_lt_witness`.
- Lines 675–695 (Corollary 2.12):
  `norm_phaseDiff_salageanComboOp_zero_lt_of_deriv_lt`,
  `erratum_cor2_12_printed_mixed_angles_counterexample`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_1404_0886

/-! ### Order-`n` Jack / Miller–Mocanu maximum-modulus lemma -/

private lemma mul_deriv_pow_mul {k : ℕ} {ω : ℂ → ℂ} {z₀ : ℂ} (hω : DifferentiableAt ℂ ω z₀) :
    z₀ * deriv (fun z : ℂ ↦ z ^ k * ω z) z₀ =
      (k : ℂ) * (z₀ ^ k * ω z₀) + z₀ ^ k * (z₀ * deriv ω z₀) := by
  cases k with
  | zero =>
    rw [show (fun z : ℂ ↦ z ^ 0 * ω z) = ω from funext fun _ ↦ by simp]
    simp
  | succ m =>
    have hd := (hasDerivAt_pow (m + 1) z₀).fun_mul hω.hasDerivAt
    rw [hd.deriv, Nat.add_sub_cancel, pow_succ z₀ m]
    push_cast
    ring

/-- **Order-`n` Jack / Miller–Mocanu Lemma**: if `w : ℂ → ℂ` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `taylorCoeffZero w j = 0` for all `j < n` (`1 ≤ n`), and `z ↦ ‖w z‖`
attains its maximum on `Metric.closedBall (0 : ℂ) r₀` (`r₀ < 1`) at `z₀` with `‖z₀‖ = r₀`, then
there exists a real number `q` satisfying `(n : ℝ) ≤ q`, `1 ≤ q`, and
`z₀ * deriv w z₀ = (q : ℂ) * w z₀`. -/
theorem jacks_lemma_order {n : ℕ} (hn : 1 ≤ n) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w (Metric.ball 0 1))
    (hzero : ∀ j < n, taylorCoeffZero w j = 0)
    {r₀ : ℝ} {z₀ : ℂ} (hr₀ : r₀ < 1) (hz₀ : ‖z₀‖ = r₀)
    (hmax : IsMaxOn (fun z ↦ ‖w z‖) (Metric.closedBall 0 r₀) z₀) :
    ∃ q : ℝ, (n : ℝ) ≤ q ∧ 1 ≤ q ∧ z₀ * deriv w z₀ = (q : ℂ) * w z₀ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le (hz₀ ▸ norm_nonneg z₀) with hr₀_zero | hr₀_pos
  · have hz₀_eq : z₀ = 0 := norm_eq_zero.mp (hz₀.trans hr₀_zero.symm)
    have hw0 : w 0 = 0 := (taylorCoeffZero_zero w).symm.trans (hzero 0 (by omega))
    exact ⟨(n : ℝ), le_rfl, hn1, by simp [hz₀_eq, hw0]⟩
  · have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz₀ ▸ hr₀)
    by_cases hwz₀ : w z₀ = 0
    · have hball_zero : Set.EqOn w 0 (Metric.ball 0 r₀) := fun z hz ↦ by
        have hle : ‖w z‖ ≤ ‖w z₀‖ := hmax (ball_subset_closedBall hz)
        rw [hwz₀, norm_zero] at hle
        exact norm_le_zero_iff.mp hle
      have heq_unit : Set.EqOn w (0 : ℂ → ℂ) (Metric.ball 0 1) :=
        (hw.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀_pos) hball_zero)
      have hderiv0 : deriv w z₀ = 0 :=
        ((heq_unit.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_ball)).deriv_eq).trans
          (deriv_const z₀ (0 : ℂ))
      exact ⟨(n : ℝ), le_rfl, hn1, by simp [hwz₀, hderiv0]⟩
    · let k₀ : ℕ := n - 1
      let ω : ℂ → ℂ := iteratedDslope k₀ w
      have hzero_k₀ : ∀ j < k₀, taylorCoeffZero w j = 0 := fun j hj ↦ hzero j (by omega)
      have hfac : ∀ z : ℂ, w z = z ^ k₀ * ω z := eq_pow_mul_iteratedDslope hw hzero_k₀
      have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := differentiableOn_iteratedDslope k₀ hw
      have hω0 : ω 0 = 0 :=
        (iteratedDslope_apply_zero hw hzero_k₀).trans (hzero k₀ (by omega))
      have hωz₀ : ω z₀ ≠ 0 := fun h0 ↦ hwz₀ (by rw [hfac z₀, h0, mul_zero])
      have hsphere_le : ∀ u ∈ Metric.sphere (0 : ℂ) r₀, ‖ω u‖ ≤ ‖ω z₀‖ := fun u hu ↦ by
        have hunorm : ‖u‖ = r₀ := by simpa using hu
        have hle_w : ‖w u‖ ≤ ‖w z₀‖ := hmax (mem_closedBall_zero_iff.mpr hunorm.le)
        rw [hfac u, hfac z₀, norm_mul, norm_mul, norm_pow, norm_pow, hunorm, hz₀] at hle_w
        exact le_of_mul_le_mul_left hle_w (pow_pos hr₀_pos k₀)
      have hd : DiffContOnCl ℂ ω (Metric.ball (0 : ℂ) r₀) :=
        (hω_diff.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₀))).diffContOnCl
      have hfr := frontier_ball (0 : ℂ) hr₀_pos.ne'
      have hcl := closure_ball (0 : ℂ) hr₀_pos.ne'
      have hω_max : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r₀) z₀ := fun z hz ↦
        norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
          (fun u hu ↦ hsphere_le u (hfr ▸ hu)) (hcl.symm ▸ hz)
      obtain ⟨k, hk1, hk_eq⟩ := jacks_lemma hr₀_pos hr₀ hω_diff hω0 hz₀ hω_max hωz₀
      have hk_mul : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hωz₀).mp hk_eq
      have hω_at := hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)
      have hderiv_w : z₀ * deriv w z₀ = (((k₀ : ℝ) + k : ℝ) : ℂ) * w z₀ := by
        rw [funext hfac, mul_deriv_pow_mul hω_at, hk_mul]; push_cast; ring
      have hn_eq : (k₀ : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      exact ⟨(k₀ : ℝ) + k, by linarith, by linarith, hderiv_w⟩

/-! ### Differential subordination bound for `salageanComboOp` neighborhoods -/

private def natAddSubtypeGeEquiv (n : ℕ) : ℕ ≃ {k : ℕ // n ≤ k} where
  toFun r := ⟨r + n, Nat.le_add_left n r⟩
  invFun k := (k : ℕ) - n
  left_inv r := Nat.add_sub_cancel r n
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

private lemma hasSum_nat_of_hasSum_subtype_ge {n : ℕ} {u : ℕ → ℂ} {S : ℂ}
    (hzero : ∀ j < n, u j = 0)
    (hsub : HasSum (fun k : {k : ℕ // n ≤ k} ↦ u (k : ℕ)) S) :
    HasSum u S := by
  have hshift : HasSum (fun r : ℕ ↦ u (r + n)) S :=
    ((natAddSubtypeGeEquiv n).hasSum_iff.mpr hsub).congr_fun fun _ ↦ rfl
  have hfin : ∑ j ∈ Finset.range n, u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hzero j (Finset.mem_range.mp hj)
  exact (hasSum_nat_add_iff' n).mp (by rw [hfin, sub_zero]; exact hshift)

private lemma norm_factorial_div_mul_phase_sub (p q : ℕ) (α β : ℝ) :
    ‖((p.factorial : ℂ) / (q.factorial : ℂ)) * (exp (α * I) - exp (β * I))‖ =
      (p.factorial : ℝ) / (q.factorial : ℝ) * Real.sqrt (2 * (1 - Real.cos (α - β))) := by
  have hcast : ((p.factorial : ℂ) / (q.factorial : ℂ)) =
      (((p.factorial : ℝ) / (q.factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_exp_mul_I_sub_exp_mul_I]

private noncomputable def salageanPhaseAuxW (p m Ω : ℕ) (lam α β δ : ℝ) (f g : ℂ → ℂ) (z : ℂ) :
    ℂ :=
  (δ : ℂ)⁻¹ *
    (exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
      exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z -
      ((p.factorial : ℂ) / ((p - m).factorial : ℂ)) * (exp (α * I) - exp (β * I)))

private lemma salageanPhaseAuxW_bundle {p n m Ω : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    {lam α β δ : ℝ} (hδ : 0 < δ) {f g : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) (hg : IsMultivalentNormalized p n g) :
    DifferentiableOn ℂ (salageanPhaseAuxW p m Ω lam α β δ f g) (Metric.ball 0 1) ∧
      (∀ j < n, taylorCoeffZero (salageanPhaseAuxW p m Ω lam α β δ f g) j = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
          exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z =
          ((p.factorial : ℂ) / ((p - m - 1).factorial : ℂ)) * (exp (α * I) - exp (β * I)) +
            (δ : ℂ) * (((p - m : ℕ) : ℂ) * salageanPhaseAuxW p m Ω lam α β δ f g z +
              z * deriv (salageanPhaseAuxW p m Ω lam α β δ f g) z) := by
  let w := salageanPhaseAuxW p m Ω lam α β δ f g
  have hδc : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  have hQf := differentiableOn_iteratedDslope (p - m)
    (differentiableOn_salageanComboOp p m Ω lam hf.differentiableOn)
  have hQg := differentiableOn_iteratedDslope (p - m)
    (differentiableOn_salageanComboOp p m Ω lam hg.differentiableOn)
  have hw_diff : DifferentiableOn ℂ w (Metric.ball 0 1) :=
    (differentiableOn_const (δ : ℂ)⁻¹).mul
      ((((differentiableOn_const (exp (α * I))).mul hQf).sub
        ((differentiableOn_const (exp (β * I))).mul hQg)).sub (differentiableOn_const _))
  let d : ℕ → ℂ := fun j ↦
    exp (α * I) * taylorCoeffZero f (j + p) - exp (β * I) * taylorCoeffZero g (j + p)
  let c : ℕ → ℂ := fun j ↦ if n ≤ j then (salageanFuncWeight p m Ω lam j : ℂ) * d j else 0
  have hw_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ ((δ : ℂ)⁻¹ * c j) * z ^ j) (w z) := fun z hz ↦ by
    refine hasSum_nat_of_hasSum_subtype_ge (fun j hj ↦ by simp [c, not_le.mpr hj])
      (((hasSum_phaseDiff_iteratedDslope_salageanComboOp hn hmp Ω lam α β hf hg hz).mul_left
        (δ : ℂ)⁻¹).congr_fun fun k ↦ ?_)
    simp only [c, k.2, ↓reduceIte, d]; ring
  have htc_w : ∀ j : ℕ, taylorCoeffZero w j = (δ : ℂ)⁻¹ * c j :=
    fun j ↦ taylorCoeffZero_eq_of_hasSum_on_ball hw_sum j
  have hw_zero : ∀ j < n, taylorCoeffZero w j = 0 := fun j hj ↦ by simp [htc_w j, c, not_le.mpr hj]
  have htc_dw : ∀ r : ℕ,
      taylorCoeffZero (deriv w) r = ((r + 1 : ℕ) : ℂ) * ((δ : ℂ)⁻¹ * c (r + 1)) := fun r ↦ by
    have h1 := taylorCoeffZero_iteratedDeriv hw_diff 1 r
    rw [iteratedDeriv_one, Nat.factorial_succ, Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), htc_w (r + 1)] at h1
    exact h1
  refine ⟨hw_diff, hw_zero, fun z hz ↦ ?_⟩
  let term : ℕ → ℂ := fun j ↦ ((j : ℂ) * ((δ : ℂ)⁻¹ * c j)) * z ^ j
  have hd_shift : HasSum (fun r : ℕ ↦ term (r + 1)) (z * deriv w z) :=
    ((hasSum_taylorCoeffZero_mul_pow (hw_diff.deriv isOpen_ball) hz).mul_left z).congr_fun
      fun r ↦ by simp only [term, htc_dw r, pow_succ]; push_cast; ring
  have hzdw_sum : HasSum term (z * deriv w z) := by
    simpa [term] using (hasSum_nat_add_iff (f := term) 1).mp hd_shift
  have hcombo_sum : HasSum (fun j : ℕ ↦ (((p - m : ℕ) : ℂ) + (j : ℂ)) * c j * z ^ j)
      ((δ : ℂ) * (((p - m : ℕ) : ℂ) * w z + z * deriv w z)) := by
    refine ((((hw_sum z hz).mul_left ((p - m : ℕ) : ℂ)).add hzdw_sum).mul_left (δ : ℂ)).congr_fun
      fun j ↦ ?_
    simp only [term]
    linear_combination -((((p - m : ℕ) : ℂ) + (j : ℂ)) * c j * z ^ j) * mul_inv_cancel₀ hδc
  let c' : ℕ → ℂ := fun j ↦ if n ≤ j then (salageanDerivWeight p m Ω lam j : ℂ) * d j else 0
  have hN_sum : HasSum (fun j : ℕ ↦ c' j * z ^ j)
      (exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
        exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z -
        ((p.factorial : ℂ) / ((p - m - 1).factorial : ℂ)) * (exp (α * I) - exp (β * I))) :=
    hasSum_nat_of_hasSum_subtype_ge (fun j hj ↦ by simp [c', not_le.mpr hj])
      ((hasSum_phaseDiff_iteratedDslope_deriv_salageanComboOp hn hmp Ω lam α β hf hg hz).congr_fun
        fun k ↦ by simp [c', k.2, d])
  have hterm_eq : ∀ j : ℕ, c' j * z ^ j = (((p - m : ℕ) : ℂ) + (j : ℂ)) * c j * z ^ j :=
    fun j ↦ by
      by_cases hnj : n ≤ j
      · have hnat : ((j + p - m : ℕ) : ℂ) = ((p - m : ℕ) : ℂ) + (j : ℂ) := by
          exact_mod_cast (show j + p - m = (p - m) + j by omega)
        simp only [c', c, hnj, ↓reduceIte, salageanDerivWeight_eq_mul_salageanFuncWeight,
          ofReal_mul, ofReal_natCast, hnat]; ring
      · simp [c', c, hnj]
  linear_combination hN_sum.unique (hcombo_sum.congr_fun hterm_eq)

/-- **Differential subordination bound for `salageanComboOp` quotients**: if `1 ≤ n`,
`m < p`, and `f, g ∈ IsMultivalentNormalized p n` satisfy the strict derivative-quotient bound
`‖e^{iα} \mathcal{F}'(f^{(m)})(z) / z^{p-m-1} - e^{iβ} \mathcal{F}'(g^{(m)})(z) / z^{p-m-1}‖ <
δ (p + n - m) - (p! / (p - m - 1)!) √(2 (1 - cos (α - β)))` throughout `Metric.ball (0 : ℂ) 1`
(expressed via the analytic extension `iteratedDslope`), then
`‖e^{iα} \mathcal{F}(f^{(m)})(z) / z^{p-m} - e^{iβ} \mathcal{F}(g^{(m)})(z) / z^{p-m}‖ <
δ + (p! / (p - m)!) √(2 (1 - cos (α - β)))` for every `z ∈ Metric.ball (0 : ℂ) 1`.

Evaluating `hbound` at `z = 0` automatically forces `0 < δ`, and
`norm_exp_mul_I_sub_exp_mul_I` holds for all `α, β : ℝ` without restricting `α - β` to
`[-π, π]`. -/
theorem norm_phaseDiff_salageanComboOp_lt_of_deriv_lt {p n m Ω : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    {lam α β δ : ℝ} {f g : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) (hg : IsMultivalentNormalized p n g)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
        exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z‖ <
        δ * ((p + n - m : ℕ) : ℝ) -
          (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
            Real.sqrt (2 * (1 - Real.cos (α - β)))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
        exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z‖ <
        δ + (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
          Real.sqrt (2 * (1 - Real.cos (α - β))) := by
  have hδ_pos : 0 < δ := by
    have h0 := hbound 0 (mem_ball_self one_pos)
    rw [hf.iteratedDslope_deriv_salageanComboOp_zero hmp Ω lam,
      hg.iteratedDslope_deriv_salageanComboOp_zero hmp Ω lam, ← mul_sub_right_distrib,
      mul_comm (exp (α * I) - exp (β * I)), norm_factorial_div_mul_phase_sub] at h0
    have hnonneg : 0 ≤ (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β))) := by positivity
    have hpnm_pos : (0 : ℝ) < ((p + n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact pos_of_mul_pos_left (by linarith) hpnm_pos.le
  let w := salageanPhaseAuxW p m Ω lam α β δ f g
  obtain ⟨hw_diff, hw_zero, hrel⟩ := salageanPhaseAuxW_bundle hn hmp hδ_pos hf hg
  have hw_lt_one : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ‖w z₁‖ < 1 := by
    intro z₁ hz₁
    by_contra hge
    push Not at hge
    have hR₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) ‖z₁‖).exists_isMaxOn
      ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl⟩
      ((hw_diff.mono (closedBall_subset_ball hR₁_lt)).continuousOn.norm)
    have hw_z₀_ge : 1 ≤ ‖w z₀‖ := hge.trans (hz₀_max (mem_closedBall_zero_iff.mpr le_rfl))
    have hr₀_le : ‖z₀‖ ≤ ‖z₁‖ := mem_closedBall_zero_iff.mp hz₀_mem
    have hr₀_lt : ‖z₀‖ < 1 := hr₀_le.trans_lt hR₁_lt
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr₀_lt
    obtain ⟨q, hnq, h1q, hq_eq⟩ := jacks_lemma_order hn hw_diff hw_zero hr₀_lt rfl
      (hz₀_max.of_subset (closedBall_subset_closedBall hr₀_le))
    let A : ℂ := ((p.factorial : ℂ) / ((p - m - 1).factorial : ℂ)) * (exp (α * I) - exp (β * I))
    let B : ℂ := (((δ * (((p - m : ℕ) : ℝ) + q) : ℝ) : ℂ)) * w z₀
    have hQN_eq :
        exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z₀ -
          exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z₀ =
          A + B := by
      rw [hrel z₀ hz₀_ball, hq_eq]
      simp only [A, B, w]; push_cast; ring
    have htri : ‖B‖ - ‖A‖ ≤ ‖A + B‖ := by
      have h := norm_add_le (-A) (A + B)
      rw [neg_add_cancel_left, norm_neg] at h
      linarith
    have hscalar_nonneg : 0 ≤ δ * (((p - m : ℕ) : ℝ) + q) :=
      mul_nonneg hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (p - m)])
    have hB_norm : ‖B‖ = δ * (((p - m : ℕ) : ℝ) + q) * ‖w z₀‖ := by
      simp only [B, norm_mul, norm_real, Real.norm_of_nonneg hscalar_nonneg]
    have hpnm_eq : ((p - m : ℕ) : ℝ) + (n : ℝ) = ((p + n - m : ℕ) : ℝ) := by
      exact_mod_cast (show (p - m) + n = p + n - m by omega)
    have hB_ge : δ * ((p + n - m : ℕ) : ℝ) ≤ ‖B‖ := by rw [hB_norm, ← hpnm_eq]; nlinarith
    have hA_norm := norm_factorial_div_mul_phase_sub p (p - m - 1) α β
    have hbad := hbound z₀ hz₀_ball
    rw [hQN_eq] at hbad
    linarith
  intro z hz
  have hδc : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ_pos.ne'
  let A₀ : ℂ := ((p.factorial : ℂ) / ((p - m).factorial : ℂ)) * (exp (α * I) - exp (β * I))
  have hQM_eq : exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
      exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z =
      A₀ + (δ : ℂ) * w z := by
    simp only [w, salageanPhaseAuxW, A₀]
    linear_combination (exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
      exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z - A₀) *
      (mul_inv_cancel₀ hδc).symm
  have htri0 := norm_add_le A₀ ((δ : ℂ) * w z)
  rw [← hQM_eq, norm_factorial_div_mul_phase_sub, norm_mul, norm_real,
    Real.norm_of_nonneg hδ_pos.le] at htri0
  nlinarith [hw_lt_one z hz]

/-- Neighborhood-membership form of `norm_phaseDiff_salageanComboOp_lt_of_deriv_lt`: if
`1 ≤ n`, `m < p`, and `f, g ∈ IsMultivalentNormalized p n` satisfy the strict derivative-quotient
bound on `Metric.ball (0 : ℂ) 1`, then `f` belongs to `funcNeighborhood` of `g` with radius
`δ + (p! / (p - m)!) √(2 (1 - cos (α - β)))`. -/
theorem mem_funcNeighborhood_of_deriv_salageanComboOp_lt {p n m Ω : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    {lam α β δ : ℝ} {f g : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) (hg : IsMultivalentNormalized p n g)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
        exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z‖ <
        δ * ((p + n - m : ℕ) : ℝ) -
          (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
            Real.sqrt (2 * (1 - Real.cos (α - β)))) :
    f ∈ funcNeighborhood p n m Ω lam α β
      (δ + (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β)))) g :=
  mem_funcNeighborhood_iff.mpr
    ⟨hf, norm_phaseDiff_salageanComboOp_lt_of_deriv_lt hn hmp hf hg hbound⟩

/-! ### Non-degenerate intended-domain witness -/

private noncomputable def quadCubicWitness (z : ℂ) : ℂ :=
  z ^ 2 + (1 / 20 : ℂ) * z ^ 3

private lemma quadCubicWitness_multivalent :
    IsMultivalentNormalized 2 1 quadCubicWitness ∧
      IsMultivalentOn 2 (Metric.ball 0 1) quadCubicWitness ∧
      ∀ k ≥ 1, taylorCoeffZero quadCubicWitness (k + 2) =
        if k = 1 then (1 / 20 : ℂ) else 0 := by
  let a : ℕ → ℂ := fun j ↦ if j = 3 then (1 / 20 : ℂ) else 0
  let k1 : {k : ℕ // 1 ≤ k} := ⟨1, le_rfl⟩
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : {k : ℕ // 1 ≤ k} ↦ a ((k : ℕ) + 2) * z ^ ((k : ℕ) + 2))
        (quadCubicWitness z - z ^ 2) := fun z _ ↦ by
    have hsingle := hasSum_single k1
      (f := fun k : {k : ℕ // 1 ≤ k} ↦ a ((k : ℕ) + 2) * z ^ ((k : ℕ) + 2)) fun k hk ↦ by
        have hkne : (k : ℕ) ≠ 1 := fun h1 ↦ hk (Subtype.ext h1)
        simp [a, show (k : ℕ) + 2 ≠ 3 by omega]
    have hval : a ((k1 : ℕ) + 2) * z ^ ((k1 : ℕ) + 2) = quadCubicWitness z - z ^ 2 := by
      simp only [a, k1, quadCubicWitness, Nat.reduceAdd, ↓reduceIte]; ring
    rwa [hval] at hsingle
  obtain ⟨hf_norm, htc⟩ := isMultivalentNormalized_of_hasSum (le_refl 1) hsum
  refine ⟨hf_norm, isMultivalentOn_iff.mpr ⟨hf_norm.differentiableOn, fun w S hSU hSw ↦ ?_⟩,
    fun k hk ↦ ?_⟩
  · by_contra hlt
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    obtain ⟨z₁, z₂, z₃, hz₁₂, hz₁₃, hz₂₃, rfl⟩ := Finset.card_eq_three.mp hTcard
    have ⟨hz₁S, hz₂S, hz₃S⟩ : z₁ ∈ S ∧ z₂ ∈ S ∧ z₃ ∈ S :=
      ⟨hTS (by simp), hTS (by simp), hTS (by simp)⟩
    have halg : (z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁) * (20 + z₁ + z₂ + z₃) =
        -20 * ((z₂ - z₃) * (quadCubicWitness z₁ - w) +
          (z₃ - z₁) * (quadCubicWitness z₂ - w) +
          (z₁ - z₂) * (quadCubicWitness z₃ - w)) := by simp only [quadCubicWitness]; ring
    simp only [hSw z₁ hz₁S, hSw z₂ hz₂S, hSw z₃ hz₃S, sub_self, mul_zero, add_zero] at halg
    have hprod_ne : (z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz₁₂) (sub_ne_zero.mpr hz₂₃))
        (sub_ne_zero.mpr hz₁₃.symm)
    have hsum_eq : z₁ + z₂ + z₃ = -20 := by
      linear_combination (mul_eq_zero.mp halg).resolve_left hprod_ne
    have hnorm20 : (20 : ℝ) = ‖z₁ + z₂ + z₃‖ := by rw [hsum_eq]; norm_num
    linarith [(norm_add_le (z₁ + z₂) z₃).trans (add_le_add (norm_add_le z₁ z₂) le_rfl),
      mem_ball_zero_iff.mp (hSU hz₁S), mem_ball_zero_iff.mp (hSU hz₂S),
      mem_ball_zero_iff.mp (hSU hz₃S)]
  · rw [htc k hk]
    by_cases hk1 : k = 1
    · simp [a, hk1]
    · simp [a, hk1, show k + 2 ≠ 3 by omega]

/-- Non-degenerate intended-domain witness for
`norm_phaseDiff_salageanComboOp_lt_of_deriv_lt`: for `p = 2`, `n = 1`, `m = 0`, `Ω = 1`,
`lam = 1 / 2`, `α = π / 3`, `β = 0`, and `δ = 3`, there exist distinct normalized geometrically
`2`-valent functions `f, g` on `Metric.ball (0 : ℂ) 1` (`f z = z ^ 2 + (1 / 20) * z ^ 3` and
`g z = z ^ 2`) satisfying all standing parameter bounds and the strict derivative-quotient
hypothesis, hence also `f ∈ funcNeighborhood 2 1 0 1 (1 / 2) (π / 3) 0 4 g`. -/
theorem exists_norm_phaseDiff_salageanComboOp_lt_witness :
    ∃ f g : ℂ → ℂ,
      ¬ Set.EqOn f g (Metric.ball 0 1) ∧
      (IsMultivalentNormalized 2 1 f ∧ IsMultivalentOn 2 (Metric.ball 0 1) f) ∧
      (IsMultivalentNormalized 2 1 g ∧ IsMultivalentOn 2 (Metric.ball 0 1) g) ∧
      (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
      (-Real.pi ≤ Real.pi / 3 - (0 : ℝ) ∧ Real.pi / 3 - (0 : ℝ) ≤ Real.pi) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp ((Real.pi / 3 : ℝ) * I) *
            iteratedDslope (2 - 0 - 1) (deriv (salageanComboOp 2 0 1 (1 / 2) f)) z -
          exp ((0 : ℝ) * I) *
            iteratedDslope (2 - 0 - 1) (deriv (salageanComboOp 2 0 1 (1 / 2) g)) z‖ <
          (3 : ℝ) * ((2 + 1 - 0 : ℕ) : ℝ) -
            ((2 : ℕ).factorial : ℝ) / ((2 - 0 - 1).factorial : ℝ) *
              Real.sqrt (2 * (1 - Real.cos (Real.pi / 3 - (0 : ℝ))))) ∧
      f ∈ funcNeighborhood 2 1 0 1 (1 / 2) (Real.pi / 3) 0
        ((3 : ℝ) + ((2 : ℕ).factorial : ℝ) / ((2 - 0).factorial : ℝ) *
          Real.sqrt (2 * (1 - Real.cos (Real.pi / 3 - (0 : ℝ))))) g := by
  let g : ℂ → ℂ := fun z ↦ z ^ 2
  obtain ⟨hf_norm, hf_val, htc_f⟩ := quadCubicWitness_multivalent
  have hg_norm : IsMultivalentNormalized 2 1 g := isMultivalentNormalized_pow 2 1
  have hg_val : IsMultivalentOn 2 (Metric.ball 0 1) g := isMultivalentOn_pow (by norm_num)
  have htc_g : ∀ k ≥ 1, taylorCoeffZero g (k + 2) = 0 :=
    (isMultivalentNormalized_of_hasSum (le_refl 1) (f := g) (a := fun _ ↦ 0) fun z _ ↦ by
      simp [g]).2
  have hneq : ¬ Set.EqOn quadCubicWitness g (Metric.ball 0 1) := fun heq ↦ by
    have hval := heq (show (1 / 2 : ℂ) ∈ Metric.ball 0 1 by rw [mem_ball_zero_iff]; norm_num)
    simp only [quadCubicWitness, g] at hval; norm_num at hval
  have hsqrt : Real.sqrt (2 * (1 - Real.cos (Real.pi / 3 - (0 : ℝ)))) = 1 := by
    rw [sub_zero, Real.cos_pi_div_three]; norm_num
  have hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp ((Real.pi / 3 : ℝ) * I) *
          iteratedDslope (2 - 0 - 1)
            (deriv (salageanComboOp 2 0 1 (1 / 2) quadCubicWitness)) z -
        exp ((0 : ℝ) * I) *
          iteratedDslope (2 - 0 - 1) (deriv (salageanComboOp 2 0 1 (1 / 2) g)) z‖ <
        (3 : ℝ) * ((2 + 1 - 0 : ℕ) : ℝ) -
          ((2 : ℕ).factorial : ℝ) / ((2 - 0 - 1).factorial : ℝ) *
            Real.sqrt (2 * (1 - Real.cos (Real.pi / 3 - (0 : ℝ)))) := by
    intro z hz
    let k1 : {k : ℕ // 1 ≤ k} := ⟨1, le_rfl⟩
    have hN := hasSum_phaseDiff_iteratedDslope_deriv_salageanComboOp (le_refl 1)
      (by norm_num : 0 < 2) 1 (1 / 2) (Real.pi / 3) 0 hf_norm hg_norm hz
    have hs := hasSum_single k1 (f := fun k : {k : ℕ // 1 ≤ k} ↦
      (salageanDerivWeight 2 0 1 (1 / 2) (k : ℕ) : ℂ) *
        (exp ((Real.pi / 3 : ℝ) * I) * taylorCoeffZero quadCubicWitness ((k : ℕ) + 2) -
          exp ((0 : ℝ) * I) * taylorCoeffZero g ((k : ℕ) + 2)) * z ^ (k : ℕ)) fun k hk ↦ by
      have hk1 : (k : ℕ) ≠ 1 := fun h1 ↦ hk (Subtype.ext h1)
      rw [htc_f (k : ℕ) k.2, htc_g (k : ℕ) k.2]; simp [hk1]
    have hw1 : salageanDerivWeight 2 0 1 (1 / 2) 1 = 45 / 8 := by
      rw [salageanDerivWeight_apply]; norm_num [Nat.factorial]
    have hval : (salageanDerivWeight 2 0 1 (1 / 2) (k1 : ℕ) : ℂ) *
        (exp ((Real.pi / 3 : ℝ) * I) * taylorCoeffZero quadCubicWitness ((k1 : ℕ) + 2) -
          exp ((0 : ℝ) * I) * taylorCoeffZero g ((k1 : ℕ) + 2)) * z ^ (k1 : ℕ) =
        (9 / 32 : ℂ) * exp ((Real.pi / 3 : ℝ) * I) * z := by
      change (salageanDerivWeight 2 0 1 (1 / 2) 1 : ℂ) *
          (exp ((Real.pi / 3 : ℝ) * I) * taylorCoeffZero quadCubicWitness (1 + 2) -
            exp ((0 : ℝ) * I) * taylorCoeffZero g (1 + 2)) * z ^ 1 = _
      rw [hw1, htc_f 1 le_rfl, htc_g 1 le_rfl]
      simp only [↓reduceIte, mul_zero, sub_zero, pow_one]; push_cast; ring
    rw [hval] at hs
    have hQN :
        exp ((Real.pi / 3 : ℝ) * I) *
            iteratedDslope (2 - 0 - 1)
              (deriv (salageanComboOp 2 0 1 (1 / 2) quadCubicWitness)) z -
          exp ((0 : ℝ) * I) *
            iteratedDslope (2 - 0 - 1) (deriv (salageanComboOp 2 0 1 (1 / 2) g)) z =
          (((2 : ℕ).factorial : ℂ) / ((2 - 0 - 1).factorial : ℂ)) *
            (exp ((Real.pi / 3 : ℝ) * I) - exp ((0 : ℝ) * I)) +
            (9 / 32 : ℂ) * exp ((Real.pi / 3 : ℝ) * I) * z := by linear_combination hN.unique hs
    have hterm1 : ‖(((2 : ℕ).factorial : ℂ) / ((2 - 0 - 1).factorial : ℂ)) *
        (exp ((Real.pi / 3 : ℝ) * I) - exp ((0 : ℝ) * I))‖ = 2 := by
      rw [norm_factorial_div_mul_phase_sub, hsqrt]; norm_num [Nat.factorial]
    have hterm2 : ‖(9 / 32 : ℂ) * exp ((Real.pi / 3 : ℝ) * I) * z‖ < 9 / 32 := by
      rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one,
        show ‖(9 / 32 : ℂ)‖ = 9 / 32 by norm_num]
      linarith [mem_ball_zero_iff.mp hz]
    have hrhs : (3 : ℝ) * ((2 + 1 - 0 : ℕ) : ℝ) -
        ((2 : ℕ).factorial : ℝ) / (((2 - 0 - 1 : ℕ).factorial : ℝ)) *
          Real.sqrt (2 * (1 - Real.cos (Real.pi / 3 - (0 : ℝ)))) = 7 := by
      rw [hsqrt]; norm_num [Nat.factorial]
    rw [hQN, hrhs]
    linarith [norm_add_le ((((2 : ℕ).factorial : ℂ) / ((2 - 0 - 1).factorial : ℂ)) *
      (exp ((Real.pi / 3 : ℝ) * I) - exp ((0 : ℝ) * I)))
      ((9 / 32 : ℂ) * exp ((Real.pi / 3 : ℝ) * I) * z)]
  exact ⟨quadCubicWitness, g, hneq, ⟨hf_norm, hf_val⟩, ⟨hg_norm, hg_val⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hbound,
    mem_funcNeighborhood_of_deriv_salageanComboOp_lt (le_refl 1) (by norm_num) hf_norm hg_norm
      hbound⟩

/-! ### `m = 0` specialization and mixed-angle erratum counterexample -/

/-- **`m = 0` specialization of the differential subordination bound**: if `1 ≤ n`, `1 ≤ p`, and
`f, g ∈ IsMultivalentNormalized p n` satisfy
`‖e^{iφ} \mathcal{F}'(f)(z) / z^{p-1} - e^{iα} \mathcal{F}'(g)(z) / z^{p-1}‖ <
δ (p + n) - p √(2 (1 - cos (φ - α)))` throughout `Metric.ball (0 : ℂ) 1` (expressed via
`iteratedDslope`), then
`‖e^{iφ} \mathcal{F}(f)(z) / z^p - e^{iα} \mathcal{F}(g)(z) / z^p‖ <
δ + √(2 (1 - cos (φ - α)))` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_phaseDiff_salageanComboOp_zero_lt_of_deriv_lt {p n Ω : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {lam φ α δ : ℝ} {f g : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) (hg : IsMultivalentNormalized p n g)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (φ * I) * iteratedDslope (p - 1) (deriv (salageanComboOp p 0 Ω lam f)) z -
        exp (α * I) * iteratedDslope (p - 1) (deriv (salageanComboOp p 0 Ω lam g)) z‖ <
        δ * ((p + n : ℕ) : ℝ) -
          (p : ℝ) * Real.sqrt (2 * (1 - Real.cos (φ - α)))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (φ * I) * iteratedDslope p (salageanComboOp p 0 Ω lam f) z -
        exp (α * I) * iteratedDslope p (salageanComboOp p 0 Ω lam g) z‖ <
        δ + Real.sqrt (2 * (1 - Real.cos (φ - α))) := by
  have hp0 : 0 < p := by omega
  have hfac_pred : (p.factorial : ℝ) / ((p - 1).factorial : ℝ) = (p : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : p ≠ 0), Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hfac_self : (p.factorial : ℝ) / (p.factorial : ℝ) = 1 :=
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  have hmain := norm_phaseDiff_salageanComboOp_lt_of_deriv_lt (m := 0) hn hp0
    (lam := lam) (α := φ) (β := α) (δ := δ) hf hg
    (fun z hz ↦ by simpa [Nat.sub_zero, hfac_pred] using hbound z hz)
  exact fun z hz ↦ by simpa [Nat.sub_zero, hfac_self] using hmain z hz

/-- **Counterexample to the mixed-angle misprint in the printed `m = 0` corollary**: for `p = 1`,
`n = 1`, `Ω = 0`, `lam = 0`, `α = π`, `β = 0`, `φ = π`, `δ = 8 / 5`, and `f = g = id`, both `f`
and `g` belong to `IsMultivalentNormalized 1 1` and are geometrically univalent on
`Metric.ball (0 : ℂ) 1`, the angle bound `-π ≤ α - β ≤ π` and threshold bound
`(1 / 2) √(2 (1 - cos (α - β))) < δ` hold, and the printed mixed-angle derivative inequality holds
uniformly on `Metric.ball (0 : ℂ) 1` (`2 < 16 / 5`), yet the printed mixed-angle conclusion fails
at `z = 0` (`2 < 8 / 5` is false). -/
theorem erratum_cor2_12_printed_mixed_angles_counterexample :
    let α : ℝ := Real.pi
    let β : ℝ := 0
    let φ : ℝ := Real.pi
    let δ : ℝ := 8 / 5
    let f : ℂ → ℂ := id
    let g : ℂ → ℂ := id
    (IsMultivalentNormalized 1 1 f ∧ IsMultivalentOn 1 (Metric.ball 0 1) f) ∧
      (IsMultivalentNormalized 1 1 g ∧ IsMultivalentOn 1 (Metric.ball 0 1) g) ∧
      (-Real.pi ≤ α - β ∧ α - β ≤ Real.pi) ∧
      ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) * Real.sqrt (2 * (1 - Real.cos (α - β))) < δ ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp (α * I) * iteratedDslope (1 - 1) (deriv (salageanComboOp 1 0 0 0 f)) z -
          exp (β * I) * iteratedDslope (1 - 1) (deriv (salageanComboOp 1 0 0 0 g)) z‖ <
          δ * ((1 + 1 : ℕ) : ℝ) -
            (1 : ℝ) * Real.sqrt (2 * (1 - Real.cos (φ - α)))) ∧
      ¬ (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp (α * I) * iteratedDslope 1 (salageanComboOp 1 0 0 0 f) z -
          exp (β * I) * iteratedDslope 1 (salageanComboOp 1 0 0 0 g) z‖ <
          δ + Real.sqrt (2 * (1 - Real.cos (φ - α)))) := by
  have hid_eq : (id : ℂ → ℂ) = fun z : ℂ ↦ z ^ 1 := funext fun z ↦ (pow_one z).symm
  have hid_norm : IsMultivalentNormalized 1 1 id := hid_eq ▸ isMultivalentNormalized_pow 1 1
  have hid_val : IsMultivalentOn 1 (Metric.ball 0 1) id :=
    hid_eq ▸ isMultivalentOn_pow (le_refl 1)
  have hcombo_id : salageanComboOp 1 0 0 0 id = id := by
    ext z; simp [salageanComboOp_apply]
  have hnorm_diff : ‖exp ((Real.pi : ℝ) * I) - exp ((0 : ℝ) * I)‖ = 2 := by
    rw [ofReal_zero, zero_mul, exp_zero, exp_pi_mul_I]; norm_num
  refine ⟨⟨hid_norm, hid_val⟩, ⟨hid_norm, hid_val⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_, ?_⟩
  · rw [sub_zero, Real.cos_pi, show (2 * (1 - (-1 : ℝ))) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · intro z _
    rw [Nat.sub_self, iteratedDslope_zero, hcombo_id, deriv_id, mul_one, mul_one, hnorm_diff,
      sub_self, Real.cos_zero, sub_self, mul_zero, Real.sqrt_zero, mul_zero, sub_zero]
    norm_num
  · intro hall
    have h0 := hall 0 (mem_ball_self one_pos)
    rw [hid_norm.iteratedDslope_salageanComboOp_zero (by norm_num : 0 < 1) 0 0] at h0
    simp only [Nat.sub_zero, Nat.factorial_one, Nat.cast_one, div_one, mul_one, hnorm_diff,
      sub_self, Real.cos_zero, mul_zero, Real.sqrt_zero, add_zero] at h0
    norm_num at h0

end Papers.arxiv_1404_0886
