module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1412_0598.ThresholdOmega

/-!
# Puiseux Series Expansion of the Resolvent and Fredholm Determinant

This module establishes the inner Morse-ball expansion Eq. (2.20) of $\Omega_1(p, z)$ and
Lemma 2.8 (Eq. (2.19)): on any local non-degenerate maximum branch, the
Fredholm determinant $\Delta(\mu, p; z)$ admits a convergent Puiseux expansion in half-integer
powers of $z - M(p) > 0$ with leading square-root coefficient $\mu \frac{\pi \tau_0(p)}{2}$,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.omegaInner_puiseux_of_max`: inner Morse-ball Puiseux expansion
  Eq. (2.20) of $\Omega_1(p, z)$ together with the real-analytic regular part
  $\tilde{F}(p, z)$ and outer integral $\Omega_2(p, z)$ whose sum equals $\Omega(p)$ at $M(p)$.
* `Papers.arxiv_1412_0598.puiseux_representation_of_max`: pointwise convergent Puiseux series
  Eq. (2.19) for $\Omega(p; z)$ and $\Delta(\mu, p; z)$ near any local non-degenerate maximum
  $p$, with $\mu$- and $z$-independent coefficients $c_n$ and explicit parity formulas.
* `Papers.arxiv_1412_0598.lemma_representation_of_branch`,
  `Papers.arxiv_1412_0598.lemma_representation`: Lemma 2.8 (Eq. (2.19))
  across any local non-degenerate maximum branch neighborhood $U_\delta(p_0)$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 2, Lemma 2.8 (lines 809–849,
  Eqs. (2.19)–(2.20)).

## Formalization notes

Eq. (2.10) and Lemma 2.8 (`LDD_JMAA.tex` lines 684, 820) write
$\tau_0(p) = \varphi^2(\mathbf{q}_0(p)) J(\mathbf{q}_0(p))$ without the surface area factor
$\mathrm{Area}(S^2) = 4\pi$ from Eq. (2.9); here $\tau_0(p)$ carries the exact factor $4\pi$
and Jacobian $\det D_y\psi(0, p)$ at $y = 0$.
See `Papers/arxiv_1412_0598/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold

/-! ### Private even/odd series and singular-term helpers -/

private lemma hasSum_even_add_odd {f : ℕ → ℝ} {sEven sOdd : ℝ}
    (hEven : HasSum (fun m : ℕ ↦ f (2 * m)) sEven)
    (hOdd : HasSum (fun k : ℕ ↦ f (2 * k + 1)) sOdd) :
    HasSum f (sEven + sOdd) := by
  let fe : ℕ → ℝ := fun n ↦ if n % 2 = 0 then f n else 0
  let fo : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 0 else f n
  have hfe : HasSum fe sEven := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun m₁ m₂ h ↦ by
      dsimp only at h
      omega
    have hzero : ∀ n ∉ Set.range (fun m : ℕ ↦ 2 * m), fe n = 0 := by
      intro n hn
      dsimp only [fe]
      split_ifs with hmod
      · exact False.elim (hn ⟨n / 2, by dsimp only; omega⟩)
      · rfl
    refine (Function.Injective.hasSum_iff hinj hzero).mp ?_
    have heq : fe ∘ (fun m : ℕ ↦ 2 * m) = fun m : ℕ ↦ f (2 * m) := by
      ext m
      simp [fe]
    rwa [heq]
  have hfo : HasSum fo sOdd := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun k₁ k₂ h ↦ by
      dsimp only at h
      omega
    have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), fo n = 0 := by
      intro n hn
      dsimp only [fo]
      split_ifs with hmod
      · rfl
      · exact False.elim (hn ⟨n / 2, by dsimp only; omega⟩)
    refine (Function.Injective.hasSum_iff hinj hzero).mp ?_
    have heq : fo ∘ (fun k : ℕ ↦ 2 * k + 1) = fun k : ℕ ↦ f (2 * k + 1) := by
      ext k
      simp only [Function.comp_apply, fo]
      split_ifs
      · omega
      · rfl
    rwa [heq]
  have hsum : (fun n ↦ fe n + fo n) = f := by
    ext n
    dsimp only [fe, fo]
    split_ifs <;> ring
  rw [← hsum]
  exact hfe.add hfo

private lemma singular_term_eq (cTilde τ : ℕ → ℝ)
    (hcTilde : ∀ n : ℕ, cTilde n = ((-1 : ℝ) ^ (n + 1) * Real.pi * τ n) / 2)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    τ n * ((Real.pi / 2) * ((-x) ^ (n + 1) / Real.sqrt x)) =
      cTilde n * (x ^ n * Real.sqrt x) := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hdiv : x / Real.sqrt x = Real.sqrt x := by
    rw [div_eq_iff hs_ne, ← sq, hsq]
  have hpow : (-x) ^ (n + 1) / Real.sqrt x =
      (-1 : ℝ) ^ (n + 1) * (x ^ n * Real.sqrt x) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ x n, mul_div_assoc, mul_div_assoc, hdiv]
  rw [hpow, hcTilde n]
  ring

private lemma summable_singular_of_tau_bd {τ : ℕ → ℝ} {M_τ R x : ℝ} (hR : 0 < R)
    (hτ_bd : ∀ n : ℕ, |τ n| ≤ M_τ * R⁻¹ ^ (2 * n)) (hx0 : 0 ≤ x) (hxR : x < R ^ 2) :
    Summable (fun n : ℕ ↦
      (((-1 : ℝ) ^ (n + 1) * Real.pi * τ n) / 2) * (x ^ n * Real.sqrt x)) := by
  let ρ : ℝ := x / R ^ 2
  have hρ_nn : 0 ≤ ρ := div_nonneg hx0 (sq_nonneg R)
  have hρ_lt : ρ < 1 := (div_lt_one (sq_pos_of_pos hR)).mpr hxR
  have hM_nn : 0 ≤ M_τ := by
    have h0 := hτ_bd 0
    simp only [mul_zero, pow_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left
      (Real.pi / 2 * M_τ * Real.sqrt x)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_nonneg hx0,
    abs_of_nonneg (Real.sqrt_nonneg x)]
  calc (Real.pi * |τ n| / 2) * (x ^ n * Real.sqrt x)
      ≤ (Real.pi * (M_τ * R⁻¹ ^ (2 * n)) / 2) * (x ^ n * Real.sqrt x) := by
        gcongr
        exact hτ_bd n
    _ = (Real.pi / 2 * M_τ * Real.sqrt x) * ρ ^ n := by
        dsimp only [ρ]
        rw [div_pow, ← pow_mul, inv_pow, pow_mul]
        ring

/-! ### Inner Morse-ball Puiseux expansion (Eq. (2.20)) -/

/-- Inner Morse-ball Puiseux expansion (Eq. (2.20), label: `22`): near any `p : Torus3` where
$w_p(\cdot)$ has a unique non-degenerate global maximum, there exists a Morse neighborhood
$U \subseteq \mathbb{T}^3$ of $\mathbf{q}_0(p)$, a radius $\eta > 0$, Pizzetti coefficients
$\tau_n$, singular coefficients $\tilde{c}_n = (-1)^{n+1} \pi \tau_n / 2$, and functions
$\tilde{F}, \Omega_2$ real-analytic at $M(p)$ such that for every $z \in (M(p), M(p) + \eta)$ the
Morse-ball resolvent integral expands as $-\frac{\pi \tau_0}{2}\sqrt{z - M(p)} +
\sum_{n=1}^\infty \tilde{c}_n (z - M(p))^{n+1/2} + \tilde{F}(z)$, with
$\tilde{F}(M(p)) + \Omega_2(M(p)) = \Omega(p)$. -/
theorem omegaInner_puiseux_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    ∃ (U : Set Torus3) (u : E3) (γ : ℝ) (ψLift : E3 × E3 → E3)
        (η τ₀ : ℝ) (τ cTilde : ℕ → ℝ) (tildeF Ω₂_fn : ℝ → ℝ),
      0 < γ ∧ 0 < η ∧ torusCoverE u = p ∧
      U = torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ) ∧
      IsOpen U ∧ canonicalMaxPoint w p ∈ U ∧
      torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w p ∧
      (∀ y ∈ Metric.ball 0 γ,
        w (p, torusCoverE (ψLift (u, y))) = spectralMax w p - ‖y‖ ^ 2) ∧
      0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
      τ 0 = τ₀ ∧
      τ₀ = 4 * Real.pi * (φ (canonicalMaxPoint w p)) ^ 2 *
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
      (∀ n : ℕ, cTilde n = ((-1 : ℝ) ^ (n + 1) * Real.pi * τ n) / 2) ∧
      (∀ r ∈ Set.Icc (-γ) γ,
        HasSum (fun n ↦ τ n * r ^ (2 * n)) (sphereAvg φ ψLift u r)) ∧
      AnalyticAt ℝ tildeF (spectralMax w p) ∧
      AnalyticAt ℝ Ω₂_fn (spectralMax w p) ∧
      AnalyticAt ℝ (fun z ↦ tildeF z + Ω₂_fn z) (spectralMax w p) ∧
      tildeF (spectralMax w p) + Ω₂_fn (spectralMax w p) = thresholdOmega φ w p ∧
      ∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
        Summable (fun n : ℕ ↦
          cTilde (n + 1) * ((z - spectralMax w p) ^ (n + 1) *
            Real.sqrt (z - spectralMax w p))) ∧
        HasSum (fun n : ℕ ↦
          cTilde (n + 1) * ((z - spectralMax w p) ^ (n + 1) *
            Real.sqrt (z - spectralMax w p)))
          ((∫ s in U, (φ s) ^ 2 / (z - w (p, s))) +
            (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) - tildeF z) ∧
        ∫ s in U, (φ s) ^ 2 / (z - w (p, s)) =
          -(Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) +
            (∑' n : ℕ, cTilde (n + 1) *
              ((z - spectralMax w p) ^ (n + 1) * Real.sqrt (z - spectralMax w p))) +
            tildeF z ∧
        Ω₂_fn z = ∫ s in Uᶜ, (φ s) ^ 2 / (z - w (p, s)) ∧
        omegaReal φ w p z = (∫ s in U, (φ s) ^ 2 / (z - w (p, s))) + Ω₂_fn z := by
  obtain ⟨u, rfl⟩ := torusCoverE_surjective p
  have hH_orig := hH
  rw [hypothesis1_iff] at hH
  obtain ⟨hφ_an, -, hw_an, -, -⟩ := hH
  obtain ⟨r₀, hr₀_pos, γ, hγ_pos, R, hγ_R, ρ_z, hρ_z_pos, M_τ, _,
    ψLift, Ω₂, τ_fn, F_reg, _, _, hΩ₂_an, hF_reg_an, _, hψ_props,
    hτ_bd, hτ0, hseries_sph, hF_reg_series, _, hΩ₂_compl, homega_series, hthreshold⟩ :=
    exists_pizzetti_resolvent_data hH_orig (δ := dist (torusCoverE u) p₀ + 1)
      (Metric.mem_ball.mpr (lt_add_one _)) hmax_p hhess_p
  have hu : u ∈ Metric.ball u r₀ := Metric.mem_ball_self hr₀_pos
  obtain ⟨hψ0, _, _, hψ_open, hψ_quad, hψ_det, _, _⟩ := hψ_props u hu
  let M_p : ℝ := spectralMax w (torusCoverE u)
  let U : Set Torus3 := torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ)
  let η : ℝ := min (γ ^ 2 / 2) ρ_z
  have hη_pos : 0 < η := lt_min (half_pos (sq_pos_of_pos hγ_pos)) hρ_z_pos
  let τ : ℕ → ℝ := fun n ↦ τ_fn n u
  let τ₀ : ℝ := τ 0
  let cTilde : ℕ → ℝ := fun n ↦ ((-1 : ℝ) ^ (n + 1) * Real.pi * τ n) / 2
  let tildeF : ℝ → ℝ := fun z ↦ F_reg (u, M_p - z)
  let Ω₂_fn : ℝ → ℝ := fun z ↦ Ω₂ (u, z)
  have hU_open : IsOpen U := isOpen_image_torusCoverE hψ_open
  have hU_mem : canonicalMaxPoint w (torusCoverE u) ∈ U :=
    ⟨ψLift (u, 0), ⟨0, Metric.mem_ball_self hγ_pos, rfl⟩, hψ0⟩
  have hdet0 : 0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det :=
    (hψ_det 0 (Metric.mem_ball_self hγ_pos)).2
  have htildeF_an : AnalyticAt ℝ tildeF M_p := by
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (γ ^ 2 / 2) :=
      Metric.mem_ball_self (half_pos (sq_pos_of_pos hγ_pos))
    have hcomp : AnalyticAt ℝ (fun z : ℝ ↦ (u, M_p - z)) M_p :=
      analyticAt_const.prod (analyticAt_const.sub analyticAt_id)
    exact (hF_reg_an (u, 0) ⟨hu, h0_mem⟩).comp_of_eq hcomp (by simp)
  have hΩ₂_fn_an : AnalyticAt ℝ Ω₂_fn M_p :=
    (hΩ₂_an (u, M_p) ⟨hu, Metric.mem_ball_self hρ_z_pos⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hF_val : tildeF M_p + Ω₂_fn M_p = thresholdOmega φ w (torusCoverE u) := by
    simpa [tildeF, Ω₂_fn, M_p] using (hthreshold u hu).2.symm
  refine ⟨U, u, γ, ψLift, η, τ₀, τ, cTilde, tildeF, Ω₂_fn,
    hγ_pos, hη_pos, rfl, rfl, hU_open, hU_mem, hψ0, hψ_quad, hdet0, rfl,
    hτ0 u hu, fun _ ↦ rfl, (hseries_sph u hu).2, htildeF_an, hΩ₂_fn_an,
    htildeF_an.add hΩ₂_fn_an, hF_val, fun z hz ↦ ?_⟩
  have hz_gt : M_p < z := hz.1
  have hz_lt : z - M_p < η := by linarith [hz.2]
  have hz_rho : z ∈ Metric.ball M_p ρ_z := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
    exact hz_lt.trans_le (min_le_right _ _)
  have hζ_neg : M_p - z < 0 := sub_neg.mpr hz_gt
  have hζ_ball : M_p - z ∈ Metric.ball (0 : ℝ) (γ ^ 2 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hζ_neg, neg_sub]
    exact hz_lt.trans_le (min_le_left _ _)
  have hζ_abs : |M_p - z| < γ ^ 2 := by
    have h1 : |M_p - z| < γ ^ 2 / 2 := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hζ_ball
    linarith [sq_pos_of_pos hγ_pos]
  have hw_slice : Continuous (dispersionSlice w (torusCoverE u)) := by
    rw [dispersionSlice_def]
    exact hw_an.continuous.comp (continuous_const.prodMk continuous_id)
  have hnot_Icc : z ∉ Set.Icc (spectralMin w (torusCoverE u)) M_p :=
    fun h ↦ not_lt_of_ge h.2 hz_gt
  have hint_all : Integrable (fun s : Torus3 ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s))) volume :=
    integrable_omegaReal_of_notMem_Icc hφ_an.continuous hw_slice hnot_Icc
  have hsplit : omegaReal φ w (torusCoverE u) z =
      (∫ s in U, (φ s) ^ 2 / (z - w (torusCoverE u, s))) + Ω₂_fn z := by
    dsimp only [Ω₂_fn]
    rw [omegaReal_def, ← integral_add_compl hU_open.measurableSet hint_all,
      (hΩ₂_compl u hu z hz_rho hz_gt.le).2]
  have hseries_all := homega_series u hu z hz_rho hz_gt
  have hinner_eq : ∫ s in U, (φ s) ^ 2 / (z - w (torusCoverE u, s)) =
      ∑' n : ℕ, τ n * radialIntegral γ (n + 1) (M_p - z) := by
    have h2 : (∫ s in U, (φ s) ^ 2 / (z - w (torusCoverE u, s))) + Ω₂_fn z =
        (∑' n : ℕ, τ n * radialIntegral γ (n + 1) (M_p - z)) + Ω₂_fn z :=
      hsplit.symm.trans hseries_all.2
    exact add_right_cancel h2
  have hreg_pair := hF_reg_series u hu (M_p - z) hζ_ball
  have hR_pos : 0 < R := hγ_pos.trans hγ_R
  have hxR : z - M_p < R ^ 2 := by
    have hlt1 : z - M_p < γ ^ 2 / 2 := by
      have := hz_lt.trans_le (min_le_left _ _)
      exact this
    have hlt2 : γ ^ 2 < R ^ 2 := by nlinarith
    linarith [sq_pos_of_pos hγ_pos]
  have hsumm_sing :
      Summable (fun n : ℕ ↦ cTilde n * ((z - M_p) ^ n * Real.sqrt (z - M_p))) :=
    summable_singular_of_tau_bd hR_pos (hτ_bd u hu) (sub_nonneg.mpr hz_gt.le) hxR
  have hsumm_shift :
      Summable (fun n : ℕ ↦ cTilde (n + 1) * ((z - M_p) ^ (n + 1) * Real.sqrt (z - M_p))) :=
    (summable_nat_add_iff 1).mpr hsumm_sing
  have hterm_rw : (fun n : ℕ ↦ τ n * radialIntegral γ (n + 1) (M_p - z)) =
      fun n : ℕ ↦ cTilde n * ((z - M_p) ^ n * Real.sqrt (z - M_p)) +
        τ n * radialRegularPart γ (n + 1) (M_p - z) := by
    ext n
    rw [radialIntegral_eq_of_neg_of_abs_lt hγ_pos (n + 1) hζ_neg hζ_abs, mul_add]
    have hneg_sub : -(M_p - z) = z - M_p := by ring
    have hsing := singular_term_eq cTilde τ (fun _ ↦ rfl) (sub_pos.mpr hz_gt) n
    rw [show -(z - M_p) = M_p - z by ring] at hsing
    rw [hneg_sub, hsing]
  have hinner_split : ∫ s in U, (φ s) ^ 2 / (z - w (torusCoverE u, s)) =
      -(Real.pi * τ₀ / 2) * Real.sqrt (z - M_p) +
        (∑' n : ℕ, cTilde (n + 1) * ((z - M_p) ^ (n + 1) * Real.sqrt (z - M_p))) +
        tildeF z := by
    rw [hinner_eq, hterm_rw, hsumm_sing.tsum_add hreg_pair.1, ← hreg_pair.2,
      hsumm_sing.tsum_eq_zero_add]
    have h0 : cTilde 0 * ((z - M_p) ^ 0 * Real.sqrt (z - M_p)) =
        -(Real.pi * τ₀ / 2) * Real.sqrt (z - M_p) := by
      dsimp only [cTilde, τ₀]
      simp only [zero_add, pow_one, pow_zero, one_mul]
      ring
    rw [h0]
  have hhas_shift :
      HasSum (fun n : ℕ ↦ cTilde (n + 1) * ((z - M_p) ^ (n + 1) * Real.sqrt (z - M_p)))
        ((∫ s in U, (φ s) ^ 2 / (z - w (torusCoverE u, s))) +
          (Real.pi * τ₀ / 2) * Real.sqrt (z - M_p) - tildeF z) := by
    have hsum_eq : ∑' n : ℕ,
        cTilde (n + 1) * ((z - M_p) ^ (n + 1) * Real.sqrt (z - M_p)) =
        (∫ s in U, (φ s) ^ 2 / (z - w (torusCoverE u, s))) +
          (Real.pi * τ₀ / 2) * Real.sqrt (z - M_p) - tildeF z := by
      linarith [hinner_split]
    rw [← hsum_eq]
    exact hsumm_shift.hasSum
  exact ⟨hsumm_shift, hhas_shift, hinner_split, (hΩ₂_compl u hu z hz_rho hz_gt.le).2, hsplit⟩

/-! ### Lemma 2.8 / Eq. (2.19) -/

/-- Pointwise Puiseux series expansion (**Lemma 2.8** label: `representation`,
Eq. (2.19) label: `30`) at any point `p : Torus3` where $w_p(\cdot)$ has a unique non-degenerate
global maximum. The threshold radius $\eta > 0$, leading coefficient $\tau_0$, and Puiseux
coefficients $c_n$ are independent of $\mu$ and $z$, with explicit even/odd Taylor and Pizzetti
formulas. -/
theorem puiseux_representation_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    ∃ η > 0, ∃ τ₀ : ℝ, ∃ c : ℕ → ℝ,
      ∃ (u : E3) (γ : ℝ) (ψLift : E3 × E3 → E3) (τ : ℕ → ℝ) (F : ℝ → ℝ),
        0 < γ ∧ torusCoverE u = p ∧
        torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w p ∧
        (∀ y ∈ Metric.ball 0 γ,
          w (p, torusCoverE (ψLift (u, y))) = spectralMax w p - ‖y‖ ^ 2) ∧
        0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
        τ 0 = τ₀ ∧
        τ₀ = 4 * Real.pi * (φ (canonicalMaxPoint w p)) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
        0 ≤ τ₀ ∧
        (φ (canonicalMaxPoint w p) ≠ 0 → 0 < τ₀) ∧
        (φ (canonicalMaxPoint w p) = 0 → τ₀ = 0) ∧
        (∀ r ∈ Set.Icc (-γ) γ,
          HasSum (fun n ↦ τ n * r ^ (2 * n)) (sphereAvg φ ψLift u r)) ∧
        AnalyticAt ℝ F (spectralMax w p) ∧
        F (spectralMax w p) = thresholdOmega φ w p ∧
        c 0 = 0 ∧ c 1 = 0 ∧
        (∀ k : ℕ, 1 ≤ k → c (2 * k + 1) = ((-1 : ℝ) ^ (k + 1) * Real.pi * τ k) / 2) ∧
        (∀ m : ℕ,
          c (2 * m + 2) =
            iteratedDeriv (m + 1) F (spectralMax w p) / ((Nat.factorial (m + 1) : ℝ))) ∧
        (∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
          Summable (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) ∧
          HasSum (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2))
            (omegaReal φ w p z - thresholdOmega φ w p +
              (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p)) ∧
          omegaReal φ w p z = thresholdOmega φ w p -
            (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) +
            ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) ∧
        (∀ μ : ℝ, ∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
          fredholmDetReal φ w μ p z =
            1 - μ * thresholdOmega φ w p +
              μ * (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) -
              μ * ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) := by
  obtain ⟨U, u, γ, ψLift, η₁, τ₀, τ, cTilde, tildeF, Ω₂_fn,
    hγ_pos, hη₁_pos, hu_cov, _, _, _, hψ0, hψ_quad, hdet0,
    hτ_zero, hτ₀_eq, hcTilde, hsph, _, _, hF_an, hF_val, hinner⟩ :=
    omegaInner_puiseux_of_max hH hmax_p hhess_p
  let M_p : ℝ := spectralMax w p
  let F : ℝ → ℝ := fun z ↦ tildeF z + Ω₂_fn z
  have hfps := hF_an.hasFPowerSeriesAt
  rw [hasFPowerSeriesAt_iff'] at hfps
  obtain ⟨r_F, hr_F_pos, hball_F⟩ := Metric.mem_nhds_iff.mp hfps
  let η : ℝ := min η₁ r_F
  have hη_pos : 0 < η := lt_min hη₁_pos hr_F_pos
  let c : ℕ → ℝ := fun n ↦
    if n < 2 then 0
    else if n % 2 = 0 then iteratedDeriv (n / 2) F M_p / ((Nat.factorial (n / 2) : ℝ))
    else cTilde ((n - 1) / 2)
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hc_odd : ∀ k : ℕ, 1 ≤ k → c (2 * k + 1) = ((-1 : ℝ) ^ (k + 1) * Real.pi * τ k) / 2 := by
    intro k hk
    dsimp only [c]
    split_ifs
    · omega
    · omega
    · rw [show (2 * k + 1 - 1) / 2 = k by omega]
      exact hcTilde k
  have hc_even : ∀ m : ℕ,
      c (2 * m + 2) = iteratedDeriv (m + 1) F M_p / ((Nat.factorial (m + 1) : ℝ)) := by
    intro m
    dsimp only [c]
    split_ifs
    · omega
    · rw [show (2 * m + 2) / 2 = m + 1 by omega]
    · omega
  have hτ₀_nn : 0 ≤ τ₀ := by
    rw [hτ₀_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (sq_nonneg _))
      hdet0.le
  have hτ₀_pos : φ (canonicalMaxPoint w p) ≠ 0 → 0 < τ₀ := by
    intro hφ_ne
    rw [hτ₀_eq]
    exact mul_pos (mul_pos (mul_pos (by positivity) Real.pi_pos) (sq_pos_of_ne_zero hφ_ne)) hdet0
  have hτ₀_vanish : φ (canonicalMaxPoint w p) = 0 → τ₀ = 0 := by
    intro hφ0
    rw [hτ₀_eq, hφ0]
    ring
  have homega_part : ∀ z ∈ Set.Ioo M_p (M_p + η),
      Summable (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - M_p)) ^ (n + 2)) ∧
      HasSum (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - M_p)) ^ (n + 2))
        (omegaReal φ w p z - thresholdOmega φ w p + (Real.pi * τ₀ / 2) * Real.sqrt (z - M_p)) ∧
      omegaReal φ w p z = thresholdOmega φ w p -
        (Real.pi * τ₀ / 2) * Real.sqrt (z - M_p) +
        ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - M_p)) ^ (n + 2) := by
    intro z hz
    have hz_gt : M_p < z := hz.1
    have hz_ltF : z - M_p < r_F := (sub_lt_iff_lt_add'.mpr hz.2).trans_le (min_le_right _ _)
    have hz_Ioo1 : z ∈ Set.Ioo M_p (M_p + η₁) :=
      ⟨hz_gt, lt_of_lt_of_le hz.2 (by linarith [min_le_left η₁ r_F])⟩
    have hz_ballF : z ∈ Metric.ball M_p r_F := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
      exact hz_ltF
    obtain ⟨_, hhas_odd_raw, _, _, hsplit_om⟩ := hinner z hz_Ioo1
    have hF_sum :
        HasSum (fun m : ℕ ↦ (iteratedDeriv m F M_p / (Nat.factorial m : ℝ)) * (z - M_p) ^ m)
          (F z) := by
      have hterm :
          (fun m : ℕ ↦ (z - M_p) ^ m •
            (FormalMultilinearSeries.ofScalars ℝ
              (fun k ↦ iteratedDeriv k F M_p / (Nat.factorial k : ℝ))).coeff m) =
          fun m : ℕ ↦ (iteratedDeriv m F M_p / (Nat.factorial m : ℝ)) * (z - M_p) ^ m := by
        ext m
        rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      have hz_raw : HasSum (fun m : ℕ ↦ (z - M_p) ^ m •
            (FormalMultilinearSeries.ofScalars ℝ
              (fun k ↦ iteratedDeriv k F M_p / (Nat.factorial k : ℝ))).coeff m)
          (F z) := hball_F hz_ballF
      rwa [hterm] at hz_raw
    have hF_term0 :
        (iteratedDeriv 0 F M_p / (Nat.factorial 0 : ℝ)) * (z - M_p) ^ 0 =
          thresholdOmega φ w p := by
      simpa [iteratedDeriv_zero, F] using hF_val
    have hF_shifted :
        HasSum (fun m : ℕ ↦
            (iteratedDeriv (m + 1) F M_p / (Nat.factorial (m + 1) : ℝ)) * (z - M_p) ^ (m + 1))
          (F z - thresholdOmega φ w p) := by
      refine (hasSum_nat_add_iff (f := fun m : ℕ ↦
        (iteratedDeriv m F M_p / (Nat.factorial m : ℝ)) * (z - M_p) ^ m) 1).mpr ?_
      rw [Finset.sum_range_one, hF_term0, sub_add_cancel]
      exact hF_sum
    let s : ℝ := Real.sqrt (z - M_p)
    have hs_sq : s ^ 2 = z - M_p := Real.sq_sqrt (sub_nonneg.mpr hz_gt.le)
    let g : ℕ → ℝ := fun n ↦ c (n + 2) * s ^ (n + 2)
    have hg_even_eq : (fun m : ℕ ↦ g (2 * m)) =
        fun m : ℕ ↦
          (iteratedDeriv (m + 1) F M_p / (Nat.factorial (m + 1) : ℝ)) * (z - M_p) ^ (m + 1) := by
      ext m
      dsimp only [g]
      rw [hc_even m, show (2 * m + 2 : ℕ) = 2 * (m + 1) by ring, pow_mul, hs_sq]
    have hg_even : HasSum (fun m : ℕ ↦ g (2 * m)) (F z - thresholdOmega φ w p) := by
      rw [hg_even_eq]
      exact hF_shifted
    have hg_odd_eq : (fun k : ℕ ↦ g (2 * k + 1)) =
        fun k : ℕ ↦ cTilde (k + 1) * ((z - M_p) ^ (k + 1) * s) := by
      ext k
      dsimp only [g]
      rw [show (2 * k + 1 + 2 : ℕ) = 2 * (k + 1) + 1 by ring, hc_odd (k + 1) (by omega),
        ← hcTilde (k + 1), pow_succ s (2 * (k + 1)), pow_mul, hs_sq]
    have hg_odd :
        HasSum (fun k : ℕ ↦ g (2 * k + 1))
          ((∫ s' in U, (φ s') ^ 2 / (z - w (p, s'))) +
            (Real.pi * τ₀ / 2) * s - tildeF z) := by
      rw [hg_odd_eq]
      exact hhas_odd_raw
    have hg_all :
        HasSum g (omegaReal φ w p z - thresholdOmega φ w p + (Real.pi * τ₀ / 2) * s) := by
      have hcomb := hasSum_even_add_odd hg_even hg_odd
      have hsum_eq :
          (F z - thresholdOmega φ w p) +
              ((∫ s' in U, (φ s') ^ 2 / (z - w (p, s'))) +
                (Real.pi * τ₀ / 2) * s - tildeF z) =
            omegaReal φ w p z - thresholdOmega φ w p + (Real.pi * τ₀ / 2) * s := by
        dsimp only [F]
        linarith [hsplit_om]
      rwa [hsum_eq] at hcomb
    refine ⟨hg_all.summable, hg_all, ?_⟩
    linarith [hg_all.tsum_eq]
  refine ⟨η, hη_pos, τ₀, c, u, γ, ψLift, τ, F,
    hγ_pos, hu_cov, hψ0, hψ_quad, hdet0, hτ_zero, hτ₀_eq, hτ₀_nn, hτ₀_pos, hτ₀_vanish,
    hsph, hF_an, hF_val, hc0, hc1, hc_odd, hc_even, homega_part, fun μ z hz ↦ ?_⟩
  rw [fredholmDetReal_def, (homega_part z hz).2.2]
  ring

/-- **Lemma 2.8** (label: `representation`, Eq. (2.19) label: `30`) on any local
non-degenerate maximum branch neighborhood $U_\delta(p_0)$: for every $p \in U_\delta(p_0)$, the
Fredholm determinant $\Delta(\mu, p; z)$ admits a convergent Puiseux expansion in
$(z - M(p))^{1/2}$ with coefficients independent of $\mu$ and $z$. -/
theorem lemma_representation_of_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)) :
    ∀ p ∈ Metric.ball p₀ δ,
      ∃ η > 0, ∃ τ₀ : ℝ, ∃ c : ℕ → ℝ,
        ∃ (u : E3) (γ : ℝ) (ψLift : E3 × E3 → E3) (τ : ℕ → ℝ) (F : ℝ → ℝ),
          0 < γ ∧ torusCoverE u = p ∧
          torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w p ∧
          (∀ y ∈ Metric.ball 0 γ,
            w (p, torusCoverE (ψLift (u, y))) = spectralMax w p - ‖y‖ ^ 2) ∧
          0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
          τ 0 = τ₀ ∧
          τ₀ = 4 * Real.pi * (φ (canonicalMaxPoint w p)) ^ 2 *
            (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
          0 ≤ τ₀ ∧
          (φ (canonicalMaxPoint w p) ≠ 0 → 0 < τ₀) ∧
          (φ (canonicalMaxPoint w p) = 0 → τ₀ = 0) ∧
          (∀ r ∈ Set.Icc (-γ) γ,
            HasSum (fun n ↦ τ n * r ^ (2 * n)) (sphereAvg φ ψLift u r)) ∧
          AnalyticAt ℝ F (spectralMax w p) ∧
          F (spectralMax w p) = thresholdOmega φ w p ∧
          c 0 = 0 ∧ c 1 = 0 ∧
          (∀ k : ℕ, 1 ≤ k → c (2 * k + 1) = ((-1 : ℝ) ^ (k + 1) * Real.pi * τ k) / 2) ∧
          (∀ m : ℕ,
            c (2 * m + 2) =
              iteratedDeriv (m + 1) F (spectralMax w p) / ((Nat.factorial (m + 1) : ℝ))) ∧
          (∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
            Summable (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) ∧
            HasSum (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2))
              (omegaReal φ w p z - thresholdOmega φ w p +
                (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p)) ∧
            omegaReal φ w p z = thresholdOmega φ w p -
              (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) +
              ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) ∧
          (∀ μ : ℝ, ∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
            fredholmDetReal φ w μ p z =
              1 - μ * thresholdOmega φ w p +
                μ * (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) -
                μ * ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) :=
  fun p hp ↦ puiseux_representation_of_max hH (hbranch p hp).1 (hbranch p hp).2

/-- **Lemma 2.8** (label: `representation`, Eq. (2.19) label: `30`) combined with Lemma 2.1
and Lemma 2.4: under `Hypothesis1 φ w p₀ q₀`, there exists $\delta > 0$ such that on
$U_\delta(p_0)$, $\mathbf{q}_0(p)$, $M(p)$, $\Omega(p)$, and $\mu(p)$ are real-analytic and
positive, and at every $p \in U_\delta(p_0)$, $\Delta(\mu, p; z)$ admits the convergent Puiseux
expansion Eq. (2.19) (label: `30`) in powers of $(z - M(p))^{1/2}$ with coefficients
independent of $\mu$ and $z$. -/
theorem lemma_representation {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0,
      canonicalMaxPoint w p₀ = q₀ ∧
      ContMDiffOn torusModel torusModel ω (canonicalMaxPoint w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (spectralMax w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (thresholdOmega φ w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (couplingThreshold φ w) (Metric.ball p₀ δ) ∧
      ∀ p ∈ Metric.ball p₀ δ,
        0 < thresholdOmega φ w p ∧
        0 < couplingThreshold φ w p ∧
        ∃ η > 0, ∃ τ₀ : ℝ, ∃ c : ℕ → ℝ,
          ∃ (u : E3) (γ : ℝ) (ψLift : E3 × E3 → E3) (τ : ℕ → ℝ) (F : ℝ → ℝ),
            0 < γ ∧ torusCoverE u = p ∧
            torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w p ∧
            (∀ y ∈ Metric.ball 0 γ,
              w (p, torusCoverE (ψLift (u, y))) = spectralMax w p - ‖y‖ ^ 2) ∧
            0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
            τ 0 = τ₀ ∧
            τ₀ = 4 * Real.pi * (φ (canonicalMaxPoint w p)) ^ 2 *
              (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
            0 ≤ τ₀ ∧
            (φ (canonicalMaxPoint w p) ≠ 0 → 0 < τ₀) ∧
            (φ (canonicalMaxPoint w p) = 0 → τ₀ = 0) ∧
            (∀ r ∈ Set.Icc (-γ) γ,
              HasSum (fun n ↦ τ n * r ^ (2 * n)) (sphereAvg φ ψLift u r)) ∧
            AnalyticAt ℝ F (spectralMax w p) ∧
            F (spectralMax w p) = thresholdOmega φ w p ∧
            c 0 = 0 ∧ c 1 = 0 ∧
            (∀ k : ℕ, 1 ≤ k → c (2 * k + 1) = ((-1 : ℝ) ^ (k + 1) * Real.pi * τ k) / 2) ∧
            (∀ m : ℕ,
              c (2 * m + 2) =
                iteratedDeriv (m + 1) F (spectralMax w p) / ((Nat.factorial (m + 1) : ℝ))) ∧
            (∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
              Summable (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) ∧
              HasSum (fun n : ℕ ↦ c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2))
                (omegaReal φ w p z - thresholdOmega φ w p +
                  (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p)) ∧
              omegaReal φ w p z = thresholdOmega φ w p -
                (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) +
                ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) ∧
            (∀ μ : ℝ, ∀ z ∈ Set.Ioo (spectralMax w p) (spectralMax w p + η),
              fredholmDetReal φ w μ p z =
                1 - μ * thresholdOmega φ w p +
                  μ * (Real.pi * τ₀ / 2) * Real.sqrt (z - spectralMax w p) -
                  μ * ∑' n : ℕ, c (n + 2) * (Real.sqrt (z - spectralMax w p)) ^ (n + 2)) := by
  obtain ⟨δ, hδ_pos, hq₀, hq_cm, hM_cm, hΩ_cm, hμ_cm, hprop⟩ := lemma_integral hH
  refine ⟨δ, hδ_pos, hq₀, hq_cm, hM_cm, hΩ_cm, hμ_cm, fun p hp ↦ ?_⟩
  obtain ⟨_, hmax_p, _, hhess_p, _, hΩ_pos, hμ_pos, _⟩ := hprop p hp
  exact ⟨hΩ_pos, hμ_pos, puiseux_representation_of_max hH hmax_p hhess_p⟩

end Papers.arxiv_1412_0598

end
