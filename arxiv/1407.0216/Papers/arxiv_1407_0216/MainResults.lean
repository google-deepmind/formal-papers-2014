module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.VelievCriterion
public import Papers.arxiv_1407_0216.Oscillatory

import Papers.arxiv_1407_0216.FourierAsymptotics

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Main Results

Complete formalization under standard Lean axioms of the main theorems of Alp Arslan Kıraç,
*On the Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems*
(`arXiv:1407.0216v1`, https://arxiv.org/abs/1407.0216, Section 3, lines 338–553).

## Main declarations

* `Papers.«arxiv-1407.0216».SturmLiouville.riemannLebesgue_uniform_unit`: uniform Riemann–Lebesgue
  lemma on $[0, 1]$ (Lemma 1, line 338).
* `Papers.«arxiv-1407.0216».SturmLiouville.eigenvalue_asymptotics_oscillatoryModulus`: sharp
  eigenvalue asymptotics $\lambda_{m, j} = ((2m + \nu)\pi)^2 + q_0 + O(\rho(2m + \nu))$
  (Lemma 2, line 343).
* `Papers.«arxiv-1407.0216».SturmLiouville.second_order_iteration_oscillatoryModulus`: sharp
  second-order Fourier iteration bounds $b_2, b'_2 = O(\rho(2m + \nu) m^{-2})$ and
  $R_2, R'_2 = O(\rho(2m + \nu) m^{-1})$ (Lemma 3, line 440).
* `Papers.«arxiv-1407.0216».SturmLiouville.rieszBasis_iff_asympSim_fourierCoeff`: unified
  periodic ($\nu = 0$) and antiperiodic ($\nu = 1$) Riesz-basis characterization under
  $\rho(m) / (m q_{\pm(2m+\nu)}) \to 0$.
* `Papers.«arxiv-1407.0216».SturmLiouville.periodic_rieszBasis_iff`: **Theorem 1**
  (lines 165–176, 491–533) — a normal system of root functions of the periodic Sturm–Liouville
  operator forms a Riesz basis of $L^2([0, 1]; \mathbb{C})$ if and only if $q_{2m} \sim q_{-2m}$.
* `Papers.«arxiv-1407.0216».SturmLiouville.antiperiodic_rieszBasis_iff`:
  **Theorem 3** (lines 536–544) — a normal system of root functions of the
  antiperiodic Sturm–Liouville operator forms a Riesz basis of $L^2([0, 1]; \mathbb{C})$ if and
  only if $q_{2m+1} \sim q_{-2m-1}$.
* `Papers.«arxiv-1407.0216».SturmLiouville.periodic_rieszBasis_iff_of_asympSim_rho`,
  `Papers.«arxiv-1407.0216».SturmLiouville.antiperiodic_rieszBasis_iff_of_asympSim_rho`,
  `Papers.«arxiv-1407.0216».SturmLiouville.eventually_isSimplePairAt_of_asympSim`,
  `Papers.«arxiv-1407.0216».SturmLiouville.periodic_eventually_isSimplePairAt`,
  `Papers.«arxiv-1407.0216».SturmLiouville.antiperiodic_eventually_isSimplePairAt`:
  **Remark 1** (lines 545–553) — sufficient conditions $\rho(m) \sim q_{\pm(2m+\nu)}$ and
  asymptotic simplicity of all large periodic and antiperiodic eigenvalues.

## Source correspondence

* Lemma 1 (line 338):
  `Papers.«arxiv-1407.0216».SturmLiouville.riemannLebesgue_uniform_unit`.
* Lemma 2 (line 343):
  `Papers.«arxiv-1407.0216».SturmLiouville.eigenvalue_asymptotics_oscillatoryModulus`.
* Lemma 3 (line 440):
  `Papers.«arxiv-1407.0216».SturmLiouville.second_order_iteration_oscillatoryModulus`.
* Theorem 1 (lines 165–176, 491–533):
  `Papers.«arxiv-1407.0216».SturmLiouville.rieszBasis_iff_asympSim_fourierCoeff`,
  `Papers.«arxiv-1407.0216».SturmLiouville.periodic_rieszBasis_iff`.
* Theorem 3 (lines 536–544):
  `Papers.«arxiv-1407.0216».SturmLiouville.antiperiodic_rieszBasis_iff`.
* Remark 1 (lines 545–553):
  `Papers.«arxiv-1407.0216».SturmLiouville.periodic_rieszBasis_iff_of_asympSim_rho`,
  `Papers.«arxiv-1407.0216».SturmLiouville.antiperiodic_rieszBasis_iff_of_asympSim_rho`,
  `Papers.«arxiv-1407.0216».SturmLiouville.eventually_isSimplePairAt_of_asympSim`,
  `Papers.«arxiv-1407.0216».SturmLiouville.periodic_eventually_isSimplePairAt`,
  `Papers.«arxiv-1407.0216».SturmLiouville.antiperiodic_eventually_isSimplePairAt`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Preliminary Lemmas 1, 2, and 3 -/

/-- **Uniform Riemann–Lebesgue lemma (`arXiv:1407.0216v1`, Lemma 1, line 338)**: for
$q \in L^1([0, 1]; \mathbb{C})$, $\int_0^x q(t) e^{i 2 n \pi t}\,dt \to 0$ as $|n| \to \infty$
uniformly in $x \in [0, 1]$. -/
theorem riemannLebesgue_uniform_unit {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    TendstoUniformlyOn (fun n : ℤ ↦ oscillatoryIntegral q n) 0
      (Filter.cocompact ℤ) (Set.Icc (0 : ℝ) 1) :=
  tendstoUniformlyOn_oscillatoryIntegral hq

/-- **Sharp eigenvalue asymptotics (`arXiv:1407.0216v1`, Lemma 2, line 343)**: for
every $q \in L^1([0, 1]; \mathbb{C})$ and $\nu \in \mathbb{N}$, any eigenpair $(z, \Psi)$ with
$|z - \mu_{m,\nu}| \le R$ satisfies $|z - (\mu_{m,\nu} + q_0)| \le C \cdot \rho(2m + \nu)$ for all
sufficiently large $m$. -/
theorem eigenvalue_asymptotics_oscillatoryModulus (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖z - (unperturbedEigenvalue ν (m : ℤ) + potentialFourierCoeff q 0)‖ ≤
          C * oscillatoryModulus q (2 * m + ν) :=
  exists_norm_eigenvalue_sub_le_oscillatoryModulus ν hq R

/-- **Second-order Fourier iteration bounds (`arXiv:1407.0216v1`, Lemma 3, line 440)**:
for mean-zero $q \in L^1([0, 1]; \mathbb{C})$, $b_2, b'_2 = O(\rho(2m + \nu) m^{-2})$ and
$R_2, R'_2 = O(\rho(2m + \nu) m^{-1})$ for all sufficiently large $m$. -/
theorem second_order_iteration_oscillatoryModulus (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖b2Sum ν q z m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ^ 2 ∧
          ‖b2PrimeSum ν q z m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ^ 2 ∧
          ‖r2Rem ν z Ψ m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ∧
          ‖r2PrimeRem ν z Ψ m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) :=
  exists_norm_second_order_iteration_le ν hq hq₀ R

/-! ### Exclusion of geometric multiplicity 2 for large $m$ under
$\rho(m) / (m q_{\pm(2m+\nu)}) \to 0$ -/

private lemma norm_osc_div_nat_mul (r : ℝ) (hr : 0 ≤ r) {m : ℕ} {z : ℂ} :
    ‖(r : ℂ) / ((m : ℂ) * z)‖ = r / ((m : ℝ) * ‖z‖) := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hr]

private lemma div_sq_le_quarter_of_four_mul_le {C x : ℝ} (h1 : 1 ≤ x)
    (hx : 4 * C ≤ x) : C / x ^ 2 ≤ 1 / 4 := by
  have hx2 : x ≤ x ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma quarter_eq_two_eighth (a b : ℝ) : a / (4 * b) = 2 * (a / (8 * b)) := by
  field_simp; ring

private lemma lower_bound_of_norm_sub_le {a b c₁ c₂ d : ℝ}
    (ha : c₁ / (4 * (c₂ + 1)) ≤ a)
    (htri : a ≤ b + d) (hd : d ≤ c₁ / (8 * (c₂ + 1))) :
    c₁ / (8 * (c₂ + 1)) ≤ b := by
  have h2x := quarter_eq_two_eighth c₁ (c₂ + 1)
  linarith

private lemma smul_sub_eigen_comm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s c₁ c₀ lam : ℂ) (x₀ x₁ : V) :
    s • (c₁ • (lam • x₀) - c₀ • (lam • x₁)) =
      lam • (s • (c₁ • x₀ - c₀ • x₁)) := by
  simp only [smul_sub, smul_smul]
  exact congrArg₂ (· - ·)
    (congrArg (· • x₀) (by ring))
    (congrArg (· • x₁) (by ring))

private lemma mul_quarter_succ_lt_quarter {c : ℝ} (hc : 0 < c) :
    c * (1 / (4 * (c + 1))) < 1 / 4 := by
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma contra_sq_sum_ge_three_quarters {u2 v2 c₂ r : ℝ} (hc₂ : 0 < c₂)
    (hsum : 3 / 4 ≤ u2 + v2) (hu : u2 < 1 / (4 * (c₂ + 1)))
    (hv_tri : v2 ≤ c₂ * (1 / (4 * (c₂ + 1))) + r) (hr : r ≤ 1 / 4) : False := by
  have h1 : c₂ * (1 / (4 * (c₂ + 1))) < 1 / 4 := mul_quarter_succ_lt_quarter hc₂
  have h2 : 1 / (4 * (c₂ + 1)) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith

private lemma eventually_not_geometricMultTwo_of_decay {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hdecay :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))))) :
    ∀ᶠ m in Filter.atTop, ¬ ∃ (lam : ℂ) (Ψ₀ Ψ₁ : (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      Ψ₀.1 ∈ LinearMap.range (pairProjection ν q m).toLinearMap ∧
      Ψ₁.1 ∈ LinearMap.range (pairProjection ν q m).toLinearMap ∧
      ‖(Ψ₀ : HillSpace)‖ = 1 ∧ ‖(Ψ₁ : HillSpace)‖ = 1 ∧
      ⟪(Ψ₀ : HillSpace), (Ψ₁ : HillSpace)⟫_ℂ = 0 ∧
      hillOperator q ((-1 : ℂ) ^ ν) Ψ₀ = lam • (Ψ₀ : HillSpace) ∧
      hillOperator q ((-1 : ℂ) ^ ν) Ψ₁ = lam • (Ψ₁ : HillSpace) := by
  obtain ⟨N_dec, C_dec, hC_dec, hN_dec, hdec⟩ :=
    exists_eigenfunction_mode_decomposition ν hq (localizationRadius q)
  obtain ⟨N_q, C_q, hC_q, hN_q, hquad⟩ :=
    exists_norm_fourier_quadratic_rel_le ν hq (localizationRadius q)
  have hmode_kill : ∀ (k : ℤ) (Ψ₀ Ψ₁ : (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      ‖(Ψ₀ : HillSpace)‖ = 1 → ‖(Ψ₁ : HillSpace)‖ = 1 →
      ⟪(Ψ₀ : HillSpace), (Ψ₁ : HillSpace)⟫_ℂ = 0 →
      ∀ (lam : ℂ),
        hillOperator q ((-1 : ℂ) ^ ν) Ψ₀ = lam • (Ψ₀ : HillSpace) →
        hillOperator q ((-1 : ℂ) ^ ν) Ψ₁ = lam • (Ψ₁ : HillSpace) →
        ∃ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
          ‖(Ψ : HillSpace)‖ = 1 ∧
          hillOperator q ((-1 : ℂ) ^ ν) Ψ = lam • (Ψ : HillSpace) ∧
          ⟪hillMode ν k, (Ψ : HillSpace)⟫_ℂ = 0 := by
    intro k Ψ₀ Ψ₁ h0 h1 horth lam he0 he1
    let c₀ : ℂ := ⟪hillMode ν k, (Ψ₀ : HillSpace)⟫_ℂ
    let c₁ : ℂ := ⟪hillMode ν k, (Ψ₁ : HillSpace)⟫_ℂ
    by_cases hc : c₀ = 0 ∧ c₁ = 0
    · exact ⟨Ψ₀, h0, he0, hc.1⟩
    · let Ψ_raw : (hillOperator q ((-1 : ℂ) ^ ν)).domain := c₁ • Ψ₀ - c₀ • Ψ₁
      have hsq_raw : ‖(Ψ_raw : HillSpace)‖ ^ 2 = ‖c₁‖ ^ 2 + ‖c₀‖ ^ 2 := by
        change ‖c₁ • (Ψ₀ : HillSpace) - c₀ • (Ψ₁ : HillSpace)‖ ^ 2 = _
        rw [sub_eq_add_neg]
        have horth' : ⟪c₁ • (Ψ₀ : HillSpace), -(c₀ • (Ψ₁ : HillSpace))⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_neg_right, inner_smul_right, horth, mul_zero, neg_zero,
            mul_zero]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
        rw [norm_neg, norm_smul, norm_smul, h0, h1, mul_one, mul_one] at hpyth
        simpa only [sq] using hpyth
      have hpos_sq : 0 < ‖(Ψ_raw : HillSpace)‖ ^ 2 := by
        rw [hsq_raw]
        by_contra! hle
        have hc1_0 : c₁ = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg c₀, norm_nonneg c₁])
        have hc0_0 : c₀ = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg c₀, norm_nonneg c₁])
        exact hc ⟨hc0_0, hc1_0⟩
      have hnorm_pos : 0 < ‖(Ψ_raw : HillSpace)‖ := by
        nlinarith [norm_nonneg (Ψ_raw : HillSpace)]
      let s : ℂ := (‖(Ψ_raw : HillSpace)‖ : ℂ)⁻¹
      let Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain := s • Ψ_raw
      refine ⟨Ψ, ?_, ?_, ?_⟩
      · change ‖s • (Ψ_raw : HillSpace)‖ = 1
        simp only [s, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
      · change (hillOperator q ((-1 : ℂ) ^ ν)).toFun (s • (c₁ • Ψ₀ - c₀ • Ψ₁)) =
          lam • (s • (c₁ • (Ψ₀ : HillSpace) - c₀ • (Ψ₁ : HillSpace)))
        rw [map_smul, map_sub, map_smul, map_smul]
        change s • (c₁ • hillOperator q ((-1 : ℂ) ^ ν) Ψ₀ -
          c₀ • hillOperator q ((-1 : ℂ) ^ ν) Ψ₁) = _
        rw [he0, he1]
        exact smul_sub_eigen_comm s c₁ c₀ lam (Ψ₀ : HillSpace) (Ψ₁ : HillSpace)
      · change ⟪hillMode ν k, s • (c₁ • (Ψ₀ : HillSpace) - c₀ • (Ψ₁ : HillSpace))⟫_ℂ = 0
        rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
        dsimp only [c₀, c₁]; ring
  rcases hdecay with hdec_pos | hdec_neg
  · obtain ⟨N_ne, hN_ne⟩ := Filter.eventually_atTop.mp hdec_pos.eventually_ne_zero
    obtain ⟨N_lim, hN_lim⟩ := Metric.tendsto_atTop.mp hdec_pos.tendsto
      (1 / (2 * C_q)) (by positivity)
    let N_all : ℕ := max (spectralThreshold ν q)
      (max N_dec (max N_q (max N_ne (max N_lim (Nat.ceil (4 * C_dec) + 4)))))
    rw [Filter.eventually_atTop]
    refine ⟨N_all, fun m hm ⟨lam, Ψ₀, Ψ₁, hΨ₀_mem, _, h0, h1, horth, he0, he1⟩ ↦ ?_⟩
    dsimp only [N_all] at hm
    have hm_thresh : spectralThreshold ν q ≤ m := by omega
    have hm_dec : N_dec ≤ m := by omega
    have hm_q : N_q ≤ m := by omega
    have hm_ne : N_ne ≤ m := by omega
    have hm_lim : N_lim ≤ m := by omega
    have hm_ceil : Nat.ceil (4 * C_dec) + 4 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let v₀ : LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
      ⟨Ψ₀.1, by rwa [← pairProjection_def]⟩
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      have := congrArg (fun x : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap ↦
        ‖(x : HillSpace)‖) h
      dsimp only [v₀] at this
      rw [h0, ZeroMemClass.coe_zero, norm_zero] at this
      exact one_ne_zero this
    have hlam_rad : ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q :=
      norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v₀)
          ⟨Module.End.mem_eigenspace_iff.mpr
            ((pairOperator_apply_eq_smul_iff hν hq hm_thresh v₀ lam).mpr he0), hv₀_ne⟩)
    obtain ⟨Ψ, hΨ_norm, hΨ_eig, hu_zero⟩ := hmode_kill (m : ℤ) Ψ₀ Ψ₁ h0 h1 horth lam he0 he1
    obtain ⟨_, _, _, hsq_diff⟩ := hdec m hm_dec lam hlam_rad.le Ψ hΨ_eig hΨ_norm
    rw [hu_zero] at hsq_diff
    let v : ℂ := ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ
    have hv_sq : 1 / 2 ≤ ‖v‖ ^ 2 := by
      have h1 := (abs_le.mp hsq_diff).1
      have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 :=
        div_sq_le_quarter_of_four_mul_le hm_one
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        at h1
      linarith
    have hquad_m := hquad m hm_q lam hlam_rad.le Ψ hΨ_eig hΨ_norm
    rw [hu_zero] at hquad_m
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      norm_mul, norm_pow] at hquad_m
    have hq_pos : 0 < ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖ :=
      norm_pos_iff.mpr (hN_ne m hm_ne)
    have hlim_m : ‖(oscillatoryModulus q (2 * m + ν) : ℂ) /
        ((m : ℂ) * potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)))‖ < 1 / (2 * C_q) := by
      have h := hN_lim m hm_lim
      rw [dist_zero_right] at h
      exact h
    rw [norm_osc_div_nat_mul _ (oscillatoryModulus_nonneg q _)] at hlim_m
    have hq_le : ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖ ≤
        2 * C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
      have h1 : ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖ * (1 / 2) ≤
          ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hv_sq hq_pos.le
      dsimp only [v] at h1
      have h2 : 2 * (C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) =
          2 * C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by ring
      linarith [h1.trans hquad_m, h2]
    have hosc_pos : 0 < oscillatoryModulus q (2 * m + ν) := by
      by_contra! hle
      have h0 : oscillatoryModulus q (2 * m + ν) = 0 :=
        le_antisymm hle (oscillatoryModulus_nonneg q _)
      rw [h0, mul_zero, zero_div] at hq_le
      exact not_lt_of_ge hq_le hq_pos
    rw [div_lt_iff₀ (mul_pos hm_pos hq_pos)] at hlim_m
    rw [le_div_iff₀ hm_pos] at hq_le
    have hmul1 : oscillatoryModulus q (2 * m + ν) * (2 * C_q) <
        (1 / (2 * C_q) * ((m : ℝ) * ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖)) *
          (2 * C_q) :=
      mul_lt_mul_of_pos_right hlim_m (by positivity)
    have hmul2 :
        (1 / (2 * C_q) * ((m : ℝ) * ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖)) *
          (2 * C_q) = ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))‖ * (m : ℝ) := by
      field_simp [hC_q.ne']
    rw [mul_comm] at hmul1
    linarith
  · obtain ⟨N_ne, hN_ne⟩ := Filter.eventually_atTop.mp hdec_neg.eventually_ne_zero
    obtain ⟨N_lim, hN_lim⟩ := Metric.tendsto_atTop.mp hdec_neg.tendsto
      (1 / (2 * C_q)) (by positivity)
    let N_all : ℕ := max (spectralThreshold ν q)
      (max N_dec (max N_q (max N_ne (max N_lim (Nat.ceil (4 * C_dec) + 4)))))
    rw [Filter.eventually_atTop]
    refine ⟨N_all, fun m hm ⟨lam, Ψ₀, Ψ₁, hΨ₀_mem, _, h0, h1, horth, he0, he1⟩ ↦ ?_⟩
    dsimp only [N_all] at hm
    have hm_thresh : spectralThreshold ν q ≤ m := by omega
    have hm_dec : N_dec ≤ m := by omega
    have hm_q : N_q ≤ m := by omega
    have hm_ne : N_ne ≤ m := by omega
    have hm_lim : N_lim ≤ m := by omega
    have hm_ceil : Nat.ceil (4 * C_dec) + 4 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let v₀ : LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
      ⟨Ψ₀.1, by rwa [← pairProjection_def]⟩
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      have := congrArg (fun x : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap ↦
        ‖(x : HillSpace)‖) h
      dsimp only [v₀] at this
      rw [h0, ZeroMemClass.coe_zero, norm_zero] at this
      exact one_ne_zero this
    have hlam_rad : ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q :=
      norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v₀)
          ⟨Module.End.mem_eigenspace_iff.mpr
            ((pairOperator_apply_eq_smul_iff hν hq hm_thresh v₀ lam).mpr he0), hv₀_ne⟩)
    obtain ⟨Ψ, hΨ_norm, hΨ_eig, hv_zero⟩ :=
      hmode_kill (-(m : ℤ) - (ν : ℤ)) Ψ₀ Ψ₁ h0 h1 horth lam he0 he1
    obtain ⟨_, _, _, hsq_diff⟩ := hdec m hm_dec lam hlam_rad.le Ψ hΨ_eig hΨ_norm
    rw [hv_zero] at hsq_diff
    let u : ℂ := ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ
    have hu_sq : 1 / 2 ≤ ‖u‖ ^ 2 := by
      have h1 := (abs_le.mp hsq_diff).1
      have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 :=
        div_sq_le_quarter_of_four_mul_le hm_one
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        at h1
      linarith
    have hquad_m := hquad m hm_q lam hlam_rad.le Ψ hΨ_eig hΨ_norm
    rw [hv_zero] at hquad_m
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
      norm_neg, norm_mul, norm_pow] at hquad_m
    have hq_pos : 0 < ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖ :=
      norm_pos_iff.mpr (hN_ne m hm_ne)
    have hlim_m : ‖(oscillatoryModulus q (2 * m + ν) : ℂ) /
        ((m : ℂ) * potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))))‖ < 1 / (2 * C_q) := by
      have h := hN_lim m hm_lim
      rw [dist_zero_right] at h
      exact h
    rw [norm_osc_div_nat_mul _ (oscillatoryModulus_nonneg q _)] at hlim_m
    have hq_le : ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖ ≤
        2 * C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
      have h1 : ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖ * (1 / 2) ≤
          ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖ * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hu_sq hq_pos.le
      dsimp only [u] at h1
      have h2 : 2 * (C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) =
          2 * C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by ring
      linarith [h1.trans hquad_m, h2]
    have hosc_pos : 0 < oscillatoryModulus q (2 * m + ν) := by
      by_contra! hle
      have h0 : oscillatoryModulus q (2 * m + ν) = 0 :=
        le_antisymm hle (oscillatoryModulus_nonneg q _)
      rw [h0, mul_zero, zero_div] at hq_le
      exact not_lt_of_ge hq_le hq_pos
    rw [div_lt_iff₀ (mul_pos hm_pos hq_pos)] at hlim_m
    rw [le_div_iff₀ hm_pos] at hq_le
    have hmul1 : oscillatoryModulus q (2 * m + ν) * (2 * C_q) <
        (1 / (2 * C_q) * ((m : ℝ) * ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖)) *
          (2 * C_q) :=
      mul_lt_mul_of_pos_right hlim_m (by positivity)
    have hmul2 :
        (1 / (2 * C_q) * ((m : ℝ) * ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖)) *
          (2 * C_q) = ‖potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))‖ * (m : ℝ) := by
      field_simp [hC_q.ne']
    rw [mul_comm] at hmul1
    linarith

private lemma exists_normalPairVec_zero_eig {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) (m : ℕ) (hm_cut : normalCutoff hΦ < m) :
    ∃ (lam : ℂ) (hd₀ : normalPairVec hΦ 0 m ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      ‖normalPairVec hΦ 0 m‖ = 1 ∧
      ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨normalPairVec hΦ 0 m, hd₀⟩ = lam • normalPairVec hΦ 0 m := by
  have hm_thresh : spectralThreshold ν q ≤ m :=
    (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
  have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
  rw [isPairNormalBasis_def] at hpair
  have hmem₀ : normalPairVec hΦ 0 m ∈ LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap := by
    have h1 : normalPairVec hΦ 0 m ∈
        Submodule.span ℂ ({normalPairVec hΦ 0 m, normalPairVec hΦ 1 m} : Set HillSpace) :=
      Submodule.subset_span (Set.mem_insert _ _)
    rw [hpair.2.1, pairProjection_def] at h1
    exact h1
  rcases hpair.2.2 with ⟨lam₀, _, hd₀, _, _, h0_norm, _, heig₀, _⟩ |
      ⟨lam, hd₀, _, h0_norm, _, _, heig₀, _⟩ |
      ⟨lam, hd₀, _, h0_norm, _, heig₀, _⟩
  · let v_e : LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
      ⟨normalPairVec hΦ 0 m, hmem₀⟩
    have hv_ne : v_e ≠ 0 := fun h ↦ by
      have := congrArg (fun x : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap ↦
        ‖(x : HillSpace)‖) h
      dsimp only [v_e] at this
      rw [h0_norm, ZeroMemClass.coe_zero, norm_zero] at this
      exact one_ne_zero this
    exact ⟨lam₀, hd₀, h0_norm,
      norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e)
          ⟨Module.End.mem_eigenspace_iff.mpr
            ((pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam₀).mpr heig₀),
            hv_ne⟩), heig₀⟩
  · let v_e : LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
      ⟨normalPairVec hΦ 0 m, hmem₀⟩
    have hv_ne : v_e ≠ 0 := fun h ↦ by
      have := congrArg (fun x : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap ↦
        ‖(x : HillSpace)‖) h
      dsimp only [v_e] at this
      rw [h0_norm, ZeroMemClass.coe_zero, norm_zero] at this
      exact one_ne_zero this
    exact ⟨lam, hd₀, h0_norm,
      norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e)
          ⟨Module.End.mem_eigenspace_iff.mpr
            ((pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam).mpr heig₀),
            hv_ne⟩), heig₀⟩
  · let v_e : LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
      ⟨normalPairVec hΦ 0 m, hmem₀⟩
    have hv_ne : v_e ≠ 0 := fun h ↦ by
      have := congrArg (fun x : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap ↦
        ‖(x : HillSpace)‖) h
      dsimp only [v_e] at this
      rw [h0_norm, ZeroMemClass.coe_zero, norm_zero] at this
      exact one_ne_zero this
    exact ⟨lam, hd₀, h0_norm,
      norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e)
          ⟨Module.End.mem_eigenspace_iff.mpr
            ((pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam).mpr heig₀),
            hv_ne⟩), heig₀⟩

private lemma eventually_norm_modeCoeff_ge_of_asympSim {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ)
    (hdecay :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))))
    (hasymp_q : AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)))
      (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))))) :
    ∃ δ₁ > 0, ∀ᶠ m : ℕ in Filter.atTop,
      δ₁ ≤ ‖⟪hillMode ν (m : ℤ), normalPairVec hΦ 0 m⟫_ℂ‖ ∧
      δ₁ ≤ ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ 0 m⟫_ℂ‖ := by
  obtain ⟨N_dec, C_dec, hC_dec, _, hdec⟩ :=
    exists_eigenfunction_mode_decomposition ν hq (localizationRadius q)
  obtain ⟨N_q, C_q, hC_q, _, hquad⟩ :=
    exists_norm_fourier_quadratic_rel_le ν hq (localizationRadius q)
  let u₀ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ 0 m⟫_ℂ
  let v₀ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ 0 m⟫_ℂ
  let q_pos : ℕ → ℂ := fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))
  let q_neg : ℕ → ℂ := fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))
  rcases hdecay with hdec_pos | hdec_neg
  · have hasymp_symm := hasymp_q.symm
    rw [asympSim_def] at hasymp_symm
    obtain ⟨c₁, c₂, hc₁, hc₁₂, hq_sim⟩ := hasymp_symm
    have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
    obtain ⟨N_ne, hN_ne⟩ := Filter.eventually_atTop.mp hdec_pos.eventually_ne_zero
    let eps_r : ℝ := min (1 / 4) (c₁ / (8 * (c₂ + 1))) / C_q
    obtain ⟨N_lim, hN_lim⟩ := Metric.tendsto_atTop.mp hdec_pos.tendsto eps_r (by positivity)
    rw [Filter.eventually_atTop] at hq_sim
    obtain ⟨N_qs, hN_qs⟩ := hq_sim
    let δ₁ : ℝ := Real.sqrt (min (1 / (4 * (c₂ + 1))) (c₁ / (8 * (c₂ + 1))))
    have hδ₁_pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
    let N_all : ℕ := max (normalCutoff hΦ + 1)
      (max N_dec (max N_q (max N_ne (max N_lim (max N_qs (Nat.ceil (4 * C_dec) + 4))))))
    refine ⟨δ₁, hδ₁_pos, Filter.eventually_atTop.mpr ⟨N_all, fun m hm ↦ ?_⟩⟩
    dsimp only [N_all] at hm
    have hm_cut : normalCutoff hΦ < m := by omega
    have hm_dec : N_dec ≤ m := by omega
    have hm_q : N_q ≤ m := by omega
    have hm_ne : N_ne ≤ m := by omega
    have hm_lim : N_lim ≤ m := by omega
    have hm_qs : N_qs ≤ m := by omega
    have hm_ceil : Nat.ceil (4 * C_dec) + 4 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    obtain ⟨lam, hd₀, h0_norm, hlam_rad, heig₀⟩ :=
      exists_normalPairVec_zero_eig hν hq hΦ m hm_cut
    obtain ⟨_, _, _, hsq_diff⟩ := hdec m hm_dec lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
    have hquad_m := hquad m hm_q lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
    have hsq_ge : 3 / 4 ≤ ‖u₀ m‖ ^ 2 + ‖v₀ m‖ ^ 2 := by
      have h1 := (abs_le.mp hsq_diff).1
      have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 :=
        div_sq_le_quarter_of_four_mul_le hm_one
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      linarith
    obtain ⟨hκ_low, hκ_high⟩ := hN_qs m hm_qs
    rw [norm_div] at hκ_low hκ_high
    have hq_ne : q_pos m ≠ 0 := hN_ne m hm_ne
    have hlim_m : ‖(oscillatoryModulus q (2 * m + ν) : ℂ) /
        ((m : ℂ) * q_pos m)‖ < eps_r := by
      have h := hN_lim m hm_lim; rw [dist_zero_right] at h; exact h
    rw [norm_osc_div_nat_mul _ (oscillatoryModulus_nonneg q _)] at hlim_m
    let κ : ℂ := q_neg m / q_pos m
    have hκ_norm_high : ‖κ‖ ≤ c₂ := by
      dsimp only [κ, q_neg, q_pos]; rw [norm_div]; exact hκ_high.le
    have hκ_norm_low : c₁ ≤ ‖κ‖ := by
      dsimp only [κ, q_neg, q_pos]; rw [norm_div]; exact hκ_low.le
    have hrel_lt : ‖(v₀ m) ^ 2 - κ * (u₀ m) ^ 2‖ < min (1 / 4) (c₁ / (8 * (c₂ + 1))) := by
      have hid : (v₀ m) ^ 2 - κ * (u₀ m) ^ 2 =
          (q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2) / q_pos m := by
        dsimp only [κ]; field_simp [hq_ne]
      rw [hid, norm_div]
      calc
        ‖q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2‖ / ‖q_pos m‖
            ≤ (C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) / ‖q_pos m‖ :=
              div_le_div_of_nonneg_right hquad_m (norm_nonneg _)
        _ = C_q * (oscillatoryModulus q (2 * m + ν) / ((m : ℝ) * ‖q_pos m‖)) := by ring
        _ < C_q * eps_r := mul_lt_mul_of_pos_left hlim_m hC_q
        _ = min (1 / 4) (c₁ / (8 * (c₂ + 1))) := by
              dsimp only [eps_r]; exact mul_div_cancel₀ _ hC_q.ne'
    have hu_sq_ge : 1 / (4 * (c₂ + 1)) ≤ ‖u₀ m‖ ^ 2 := by
      by_contra! hlt
      have hκu : ‖κ * (u₀ m) ^ 2‖ ≤ c₂ * (1 / (4 * (c₂ + 1))) := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul hκ_norm_high hlt.le (sq_nonneg _) hc₂.le
      have htri : ‖(v₀ m) ^ 2‖ ≤ ‖κ * (u₀ m) ^ 2‖ + ‖(v₀ m) ^ 2 - κ * (u₀ m) ^ 2‖ :=
        norm_le_insert' _ _
      rw [norm_pow] at htri
      exact contra_sq_sum_ge_three_quarters hc₂ hsq_ge hlt (htri.trans (add_le_add_left hκu _))
        (hrel_lt.le.trans (min_le_left (1 / 4) (c₁ / (8 * (c₂ + 1)))))
    have hv_sq_ge : c₁ / (8 * (c₂ + 1)) ≤ ‖v₀ m‖ ^ 2 := by
      have hκu_ge : c₁ / (4 * (c₂ + 1)) ≤ ‖κ * (u₀ m) ^ 2‖ := by
        rw [norm_mul, norm_pow]
        calc
          c₁ / (4 * (c₂ + 1)) = c₁ * (1 / (4 * (c₂ + 1))) := by ring
          _ ≤ ‖κ‖ * ‖u₀ m‖ ^ 2 :=
              mul_le_mul hκ_norm_low hu_sq_ge (by positivity) (norm_nonneg _)
      have htri : ‖κ * (u₀ m) ^ 2‖ ≤ ‖(v₀ m) ^ 2‖ + ‖(v₀ m) ^ 2 - κ * (u₀ m) ^ 2‖ :=
        norm_le_insert _ _
      rw [norm_pow] at htri
      exact lower_bound_of_norm_sub_le hκu_ge htri
        (hrel_lt.le.trans (min_le_right (1 / 4) (c₁ / (8 * (c₂ + 1)))))
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg (u₀ m))]
      exact Real.sqrt_le_sqrt ((min_le_left _ _).trans hu_sq_ge)
    · rw [← Real.sqrt_sq (norm_nonneg (v₀ m))]
      exact Real.sqrt_le_sqrt ((min_le_right _ _).trans hv_sq_ge)
  · rw [asympSim_def] at hasymp_q
    obtain ⟨c₁, c₂, hc₁, hc₁₂, hq_sim⟩ := hasymp_q
    have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
    obtain ⟨N_ne, hN_ne⟩ := Filter.eventually_atTop.mp hdec_neg.eventually_ne_zero
    let eps_r : ℝ := min (1 / 4) (c₁ / (8 * (c₂ + 1))) / C_q
    obtain ⟨N_lim, hN_lim⟩ := Metric.tendsto_atTop.mp hdec_neg.tendsto eps_r (by positivity)
    rw [Filter.eventually_atTop] at hq_sim
    obtain ⟨N_qs, hN_qs⟩ := hq_sim
    let δ₁ : ℝ := Real.sqrt (min (1 / (4 * (c₂ + 1))) (c₁ / (8 * (c₂ + 1))))
    have hδ₁_pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
    let N_all : ℕ := max (normalCutoff hΦ + 1)
      (max N_dec (max N_q (max N_ne (max N_lim (max N_qs (Nat.ceil (4 * C_dec) + 4))))))
    refine ⟨δ₁, hδ₁_pos, Filter.eventually_atTop.mpr ⟨N_all, fun m hm ↦ ?_⟩⟩
    dsimp only [N_all] at hm
    have hm_cut : normalCutoff hΦ < m := by omega
    have hm_dec : N_dec ≤ m := by omega
    have hm_q : N_q ≤ m := by omega
    have hm_ne : N_ne ≤ m := by omega
    have hm_lim : N_lim ≤ m := by omega
    have hm_qs : N_qs ≤ m := by omega
    have hm_ceil : Nat.ceil (4 * C_dec) + 4 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    obtain ⟨lam, hd₀, h0_norm, hlam_rad, heig₀⟩ :=
      exists_normalPairVec_zero_eig hν hq hΦ m hm_cut
    obtain ⟨_, _, _, hsq_diff⟩ := hdec m hm_dec lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
    have hquad_m := hquad m hm_q lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
    have hsq_ge : 3 / 4 ≤ ‖u₀ m‖ ^ 2 + ‖v₀ m‖ ^ 2 := by
      have h1 := (abs_le.mp hsq_diff).1
      have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 :=
        div_sq_le_quarter_of_four_mul_le hm_one
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      linarith
    obtain ⟨hκ_low, hκ_high⟩ := hN_qs m hm_qs
    rw [norm_div] at hκ_low hκ_high
    have hq_ne : q_neg m ≠ 0 := hN_ne m hm_ne
    have hlim_m : ‖(oscillatoryModulus q (2 * m + ν) : ℂ) /
        ((m : ℂ) * q_neg m)‖ < eps_r := by
      have h := hN_lim m hm_lim; rw [dist_zero_right] at h; exact h
    rw [norm_osc_div_nat_mul _ (oscillatoryModulus_nonneg q _)] at hlim_m
    let κ' : ℂ := q_pos m / q_neg m
    have hκ'_norm_high : ‖κ'‖ ≤ c₂ := by
      dsimp only [κ', q_pos, q_neg]; rw [norm_div]; exact hκ_high.le
    have hκ'_norm_low : c₁ ≤ ‖κ'‖ := by
      dsimp only [κ', q_pos, q_neg]; rw [norm_div]; exact hκ_low.le
    have hrel_lt : ‖(u₀ m) ^ 2 - κ' * (v₀ m) ^ 2‖ < min (1 / 4) (c₁ / (8 * (c₂ + 1))) := by
      have hid : (u₀ m) ^ 2 - κ' * (v₀ m) ^ 2 =
          -(q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2) / q_neg m := by
        dsimp only [κ']; field_simp [hq_ne]; ring
      rw [hid, norm_div, norm_neg]
      calc
        ‖q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2‖ / ‖q_neg m‖
            ≤ (C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) / ‖q_neg m‖ :=
              div_le_div_of_nonneg_right hquad_m (norm_nonneg _)
        _ = C_q * (oscillatoryModulus q (2 * m + ν) / ((m : ℝ) * ‖q_neg m‖)) := by ring
        _ < C_q * eps_r := mul_lt_mul_of_pos_left hlim_m hC_q
        _ = min (1 / 4) (c₁ / (8 * (c₂ + 1))) := by
              dsimp only [eps_r]; exact mul_div_cancel₀ _ hC_q.ne'
    have hv_sq_ge : 1 / (4 * (c₂ + 1)) ≤ ‖v₀ m‖ ^ 2 := by
      by_contra! hlt
      have hκv : ‖κ' * (v₀ m) ^ 2‖ ≤ c₂ * (1 / (4 * (c₂ + 1))) := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul hκ'_norm_high hlt.le (sq_nonneg _) hc₂.le
      have htri : ‖(u₀ m) ^ 2‖ ≤ ‖κ' * (v₀ m) ^ 2‖ + ‖(u₀ m) ^ 2 - κ' * (v₀ m) ^ 2‖ :=
        norm_le_insert' _ _
      rw [norm_pow] at htri
      exact contra_sq_sum_ge_three_quarters hc₂ (by rw [add_comm]; exact hsq_ge) hlt
        (htri.trans (add_le_add_left hκv _))
        (hrel_lt.le.trans (min_le_left (1 / 4) (c₁ / (8 * (c₂ + 1)))))
    have hu_sq_ge : c₁ / (8 * (c₂ + 1)) ≤ ‖u₀ m‖ ^ 2 := by
      have hκv_ge : c₁ / (4 * (c₂ + 1)) ≤ ‖κ' * (v₀ m) ^ 2‖ := by
        rw [norm_mul, norm_pow]
        calc
          c₁ / (4 * (c₂ + 1)) = c₁ * (1 / (4 * (c₂ + 1))) := by ring
          _ ≤ ‖κ'‖ * ‖v₀ m‖ ^ 2 :=
              mul_le_mul hκ'_norm_low hv_sq_ge (by positivity) (norm_nonneg _)
      have htri : ‖κ' * (v₀ m) ^ 2‖ ≤ ‖(u₀ m) ^ 2‖ + ‖(u₀ m) ^ 2 - κ' * (v₀ m) ^ 2‖ :=
        norm_le_insert _ _
      rw [norm_pow] at htri
      exact lower_bound_of_norm_sub_le hκv_ge htri
        (hrel_lt.le.trans (min_le_right (1 / 4) (c₁ / (8 * (c₂ + 1)))))
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg (u₀ m))]
      exact Real.sqrt_le_sqrt ((min_le_right _ _).trans hu_sq_ge)
    · rw [← Real.sqrt_sq (norm_nonneg (v₀ m))]
      exact Real.sqrt_le_sqrt ((min_le_left _ _).trans hv_sq_ge)

/-! ### Unified Riesz-basis equivalence (Theorems 1 and 3) -/

/-- **Unified periodic/antiperiodic Riesz-basis criterion (`arXiv:1407.0216v1`, Theorems 1 and 3)**:
for $q \in L^1([0, 1]; \mathbb{C})$ and
$\nu \in \{0, 1\}$, suppose at least one of $\rho(m) / (m q_{2m+\nu}) \to 0$ or
$\rho(m) / (m q_{-(2m+\nu)}) \to 0$ holds as $m \to \infty$, where
$\rho(m) = \mathrm{oscillatoryModulus}\,q\,(2m + \nu)$. Then any normal system of root functions
$\Phi$ of $L_{q, (-1)^\nu}$ forms a Riesz basis of $L^2([0, 1]; \mathbb{C})$ if and only if
$q_{2m+\nu} \sim q_{-(2m+\nu)}$. -/
theorem rieszBasis_iff_asympSim_fourierCoeff {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ)
    (hdecay :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))))) :
    (∃ A B : ℝ, IsRieszBasis ℂ Φ A B) ↔
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))) := by
  obtain ⟨N_dec, C_dec, hC_dec, hN_dec, hdec⟩ :=
    exists_eigenfunction_mode_decomposition ν hq (localizationRadius q)
  obtain ⟨N_q, C_q, hC_q, hN_q, hquad⟩ :=
    exists_norm_fourier_quadratic_rel_le ν hq (localizationRadius q)
  have hno_g2 := eventually_not_geometricMultTwo_of_decay hν hq hdecay
  let u₀ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ 0 m⟫_ℂ
  let v₀ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ 0 m⟫_ℂ
  let q_pos : ℕ → ℂ := fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))
  let q_neg : ℕ → ℂ := fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))
  have hε_sq : ((-1 : ℂ) ^ ν) ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hfirst_eig := exists_normalPairVec_zero_eig hν hq hΦ
  constructor
  · -- Direction (⇒): Riesz basis implies `q_{2m+ν} ~ q_{-(2m+ν)}`
    rintro ⟨A, B, hriesz⟩
    obtain ⟨hfinJ, hall_sim⟩ := (veliev_rieszBasis_iff hν hq hΦ).mp ⟨A, B, hriesz⟩
    have hnoJ_ev := hasFiniteJordanChains_iff_eventually.mp hfinJ
    have hall_sim₀ := hall_sim 0
    rw [asympSimOn_def] at hall_sim₀
    obtain ⟨c₁, c₂, hc₁, hc₁₂, hsim₀⟩ := hall_sim₀
    have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
    let δ_uv : ℝ := min (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))
    have hδ_pos : 0 < δ_uv := by positivity
    rw [Filter.eventually_atTop] at hno_g2 hnoJ_ev hsim₀
    obtain ⟨N_g2, hN_g2⟩ := hno_g2
    obtain ⟨N_j, hN_j⟩ := hnoJ_ev
    obtain ⟨N_s, hN_s⟩ := hsim₀
    have huv_bounds : ∀ m : ℕ,
        max (normalCutoff hΦ + 1)
          (max N_dec (max N_g2 (max N_j (max N_s (Nat.ceil (4 * C_dec) + 4))))) ≤ m →
        δ_uv ≤ ‖u₀ m‖ ∧ ‖u₀ m‖ ≤ 1 ∧ δ_uv ≤ ‖v₀ m‖ ∧ ‖v₀ m‖ ≤ 1 := by
      intro m hm
      have hm_cut : normalCutoff hΦ < m := by
        have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm; omega
      have hm_thresh : spectralThreshold ν q ≤ m :=
        (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
      have hm_dec : N_dec ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
      have hm_g2 : N_g2 ≤ m :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
      have hm_j : N_j ≤ m :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hm
      have hm_s : N_s ≤ m :=
        (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hm
      have hm_ceil : Nat.ceil (4 * C_dec) + 4 ≤ m :=
        (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hm
      have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
      have hm_simp : IsSimplePairAt ν q m := by
        rw [(hpair.hasJordanChainAt_iff_branch3 hν hq hm_thresh).2]
        rw [isPairNormalBasis_def] at hpair
        rcases hpair.2.2 with hb1 | ⟨lam, hd₀, hd₁, h0_n, h1_n, horth, he0, he1⟩ | hb3
        · exact hb1
        · exfalso
          apply hN_g2 m hm_g2
          have hmem₀ :
              normalPairVec hΦ 0 m ∈ LinearMap.range (pairProjection ν q m).toLinearMap := by
            rw [← hpair.2.1]; exact Submodule.subset_span (Set.mem_insert _ _)
          have hmem₁ :
              normalPairVec hΦ 1 m ∈ LinearMap.range (pairProjection ν q m).toLinearMap := by
            rw [← hpair.2.1]
            exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          exact ⟨lam, ⟨_, hd₀⟩, ⟨_, hd₁⟩, hmem₀, hmem₁, h0_n, h1_n, horth, he0, he1⟩
        · exfalso
          have hpair' := isPairNormalBasis_normalPairVec hΦ hm_cut
          exact hN_j m hm_j (((hpair'.hasJordanChainAt_iff_branch3 hν hq hm_thresh).1).mpr hb3)
      obtain ⟨hr_low, hr_high⟩ := hN_s m hm_s hm_simp
      rw [norm_div] at hr_low hr_high
      obtain ⟨lam, hd₀, h0_norm, hlam_rad, heig₀⟩ := hfirst_eig m hm_cut
      obtain ⟨_, _, _, hsq_diff⟩ := hdec m hm_dec lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
      have hu_le : ‖u₀ m‖ ≤ 1 :=
        (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, h0_norm, mul_one])
      have hv_le : ‖v₀ m‖ ≤ 1 :=
        (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, h0_norm, mul_one])
      have hsq_ge : 3 / 4 ≤ ‖u₀ m‖ ^ 2 + ‖v₀ m‖ ^ 2 := by
        have h1 := (abs_le.mp hsq_diff).1
        have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 := by
          have hm_ge : 4 * C_dec ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hv_ne : v₀ m ≠ 0 := fun h0 ↦ by
        dsimp only [v₀] at h0
        rw [h0, norm_zero, div_zero] at hr_low
        linarith
      have hu_ge : δ_uv ≤ ‖u₀ m‖ := by
        by_cases hv_half : 1 / 2 ≤ ‖v₀ m‖
        · have h1 : c₁ * ‖v₀ m‖ ≤ ‖u₀ m‖ := (lt_div_iff₀ (norm_pos_iff.mpr hv_ne)).mp hr_low |>.le
          have h2 : δ_uv ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          nlinarith
        · push Not at hv_half
          have hu_sq : 1 / 2 ≤ ‖u₀ m‖ ^ 2 := by nlinarith [norm_nonneg (v₀ m)]
          have hu_half : 1 / 2 ≤ ‖u₀ m‖ := by nlinarith [norm_nonneg (u₀ m)]
          exact (min_le_left _ _).trans hu_half
      have hv_ge : δ_uv ≤ ‖v₀ m‖ := by
        by_cases hv_half : 1 / 2 ≤ ‖v₀ m‖
        · exact (min_le_left _ _).trans hv_half
        · push Not at hv_half
          have hu_sq : 1 / 2 ≤ ‖u₀ m‖ ^ 2 := by nlinarith [norm_nonneg (v₀ m)]
          have hu_half : 1 / 2 ≤ ‖u₀ m‖ := by nlinarith [norm_nonneg (u₀ m)]
          have h1 : ‖u₀ m‖ ≤ c₂ * ‖v₀ m‖ := (div_lt_iff₀ (norm_pos_iff.mpr hv_ne)).mp hr_high |>.le
          have h2 : δ_uv ≤ 1 / (2 * c₂) := (min_le_right _ _).trans (min_le_right _ _)
          have h3 : 1 ≤ 2 * c₂ * ‖v₀ m‖ := by linarith
          have h4 : 1 / (2 * c₂) ≤ ‖v₀ m‖ := (div_le_iff₀' (by positivity)).mpr h3
          exact h2.trans h4
      exact ⟨hu_ge, hu_le, hv_ge, hv_le⟩
    let N_base : ℕ := max (normalCutoff hΦ + 1)
      (max N_dec (max N_g2 (max N_j (max N_s (Nat.ceil (4 * C_dec) + 4)))))
    let eps_q : ℝ := δ_uv ^ 4 / (2 * C_q)
    rcases hdecay with hdec_pos | hdec_neg
    · obtain ⟨N_ne, hN_ne⟩ := Filter.eventually_atTop.mp hdec_pos.eventually_ne_zero
      obtain ⟨N_lim, hN_lim⟩ := Metric.tendsto_atTop.mp hdec_pos.tendsto eps_q (by positivity)
      let N_all : ℕ := max N_base (max N_q (max N_ne N_lim))
      suffices hsym : AsympSim q_neg q_pos from hsym.symm
      rw [asympSim_def]
      refine ⟨δ_uv ^ 2 / 2, 1 / δ_uv ^ 2 + 1, by positivity, ?_,
        Filter.eventually_atTop.mpr ⟨N_all, fun m hm ↦ ?_⟩⟩
      · have h1 : δ_uv ^ 2 / 2 ≤ 1 / 8 := by
          nlinarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
        have h2 : (4 : ℝ) ≤ 1 / δ_uv ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
          nlinarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
        linarith
      · have hm_base : N_base ≤ m := (le_max_left _ _).trans hm
        have hm_q : N_q ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
        have hm_ne : N_ne ≤ m :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
        have hm_lim : N_lim ≤ m :=
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
        have hm_cut : normalCutoff hΦ < m := by
          have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm_base; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        obtain ⟨hu_ge, hu_le, hv_ge, hv_le⟩ := huv_bounds m hm_base
        obtain ⟨lam, hd₀, h0_norm, hlam_rad, heig₀⟩ := hfirst_eig m hm_cut
        have hquad_m := hquad m hm_q lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
        have hq_ne : q_pos m ≠ 0 := hN_ne m hm_ne
        have hu_ne : u₀ m ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le hu_ge)
        have hlim_m : ‖(oscillatoryModulus q (2 * m + ν) : ℂ) /
            ((m : ℂ) * q_pos m)‖ < eps_q := by
          have h := hN_lim m hm_lim; rw [dist_zero_right] at h; exact h
        simp only [norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (oscillatoryModulus_nonneg q _), Complex.norm_natCast] at hlim_m
        have hκ_diff : ‖(v₀ m / u₀ m) ^ 2 - q_neg m / q_pos m‖ < δ_uv ^ 2 / 2 := by
          have hid : (v₀ m / u₀ m) ^ 2 - q_neg m / q_pos m =
              (q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2) / (q_pos m * (u₀ m) ^ 2) := by
            field_simp [hq_ne, hu_ne]
          rw [hid, norm_div, norm_mul, norm_pow]
          calc
            ‖q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2‖ / (‖q_pos m‖ * ‖u₀ m‖ ^ 2)
                ≤ (C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) /
                    (‖q_pos m‖ * δ_uv ^ 2) :=
                  div_le_div₀
                    (div_nonneg (mul_nonneg hC_q.le (oscillatoryModulus_nonneg q _)) hm_pos.le)
                    hquad_m (by positivity)
                    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
                      rw [abs_of_pos hδ_pos, abs_of_nonneg (norm_nonneg _)]; exact hu_ge))
                      (norm_nonneg _))
            _ = (C_q / δ_uv ^ 2) * (oscillatoryModulus q (2 * m + ν) / ((m : ℝ) * ‖q_pos m‖)) := by
                  ring
            _ < (C_q / δ_uv ^ 2) * eps_q := mul_lt_mul_of_pos_left hlim_m (by positivity)
            _ = δ_uv ^ 2 / 2 := by dsimp only [eps_q]; field_simp [hδ_pos.ne']
        have hratio_sq_low : δ_uv ^ 2 ≤ ‖(v₀ m / u₀ m) ^ 2‖ := by
          rw [norm_pow, norm_div]
          have h1 : δ_uv ≤ ‖v₀ m‖ / ‖u₀ m‖ := by
            simpa only [div_one] using
              div_le_div₀ (norm_nonneg _) hv_ge (hδ_pos.trans_le hu_ge) hu_le
          exact sq_le_sq.mpr (by rw [abs_of_pos hδ_pos, abs_of_nonneg (by positivity)]; exact h1)
        have hratio_sq_high : ‖(v₀ m / u₀ m) ^ 2‖ ≤ 1 / δ_uv ^ 2 := by
          rw [norm_pow, norm_div]
          have h1 : ‖v₀ m‖ / ‖u₀ m‖ ≤ 1 / δ_uv := div_le_div₀ zero_le_one hv_le hδ_pos hu_ge
          calc
            (‖v₀ m‖ / ‖u₀ m‖) ^ 2 ≤ (1 / δ_uv) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]; exact h1)
            _ = 1 / δ_uv ^ 2 := by ring
        refine ⟨?_, ?_⟩
        · have htri : ‖(v₀ m / u₀ m) ^ 2‖ ≤
              ‖q_neg m / q_pos m‖ + ‖(v₀ m / u₀ m) ^ 2 - q_neg m / q_pos m‖ :=
            norm_le_insert' _ _
          linarith
        · have htri : ‖q_neg m / q_pos m‖ ≤
              ‖(v₀ m / u₀ m) ^ 2‖ + ‖(v₀ m / u₀ m) ^ 2 - q_neg m / q_pos m‖ :=
            norm_le_insert _ _
          have h1 : δ_uv ^ 2 / 2 ≤ 1 / 8 := by
            nlinarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
          linarith
    · obtain ⟨N_ne, hN_ne⟩ := Filter.eventually_atTop.mp hdec_neg.eventually_ne_zero
      obtain ⟨N_lim, hN_lim⟩ := Metric.tendsto_atTop.mp hdec_neg.tendsto eps_q (by positivity)
      let N_all : ℕ := max N_base (max N_q (max N_ne N_lim))
      rw [asympSim_def]
      refine ⟨δ_uv ^ 2 / 2, 1 / δ_uv ^ 2 + 1, by positivity, ?_,
        Filter.eventually_atTop.mpr ⟨N_all, fun m hm ↦ ?_⟩⟩
      · have h1 : δ_uv ^ 2 / 2 ≤ 1 / 8 := by
          nlinarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
        have h2 : (4 : ℝ) ≤ 1 / δ_uv ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
          nlinarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
        linarith
      · have hm_base : N_base ≤ m := (le_max_left _ _).trans hm
        have hm_q : N_q ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
        have hm_ne : N_ne ≤ m :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
        have hm_lim : N_lim ≤ m :=
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
        have hm_cut : normalCutoff hΦ < m := by
          have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm_base; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        obtain ⟨hu_ge, hu_le, hv_ge, hv_le⟩ := huv_bounds m hm_base
        obtain ⟨lam, hd₀, h0_norm, hlam_rad, heig₀⟩ := hfirst_eig m hm_cut
        have hquad_m := hquad m hm_q lam hlam_rad.le ⟨_, hd₀⟩ heig₀ h0_norm
        have hq_ne : q_neg m ≠ 0 := hN_ne m hm_ne
        have hv_ne : v₀ m ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le hv_ge)
        have hlim_m : ‖(oscillatoryModulus q (2 * m + ν) : ℂ) /
            ((m : ℂ) * q_neg m)‖ < eps_q := by
          have h := hN_lim m hm_lim; rw [dist_zero_right] at h; exact h
        rw [norm_osc_div_nat_mul _ (oscillatoryModulus_nonneg q _)] at hlim_m
        have hκ_diff : ‖(u₀ m / v₀ m) ^ 2 - q_pos m / q_neg m‖ < δ_uv ^ 2 / 2 := by
          have hid : (u₀ m / v₀ m) ^ 2 - q_pos m / q_neg m =
              -(q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2) / (q_neg m * (v₀ m) ^ 2) := by
            field_simp [hq_ne, hv_ne]; ring
          rw [hid, norm_div, norm_neg, norm_mul, norm_pow]
          calc
            ‖q_pos m * (v₀ m) ^ 2 - q_neg m * (u₀ m) ^ 2‖ / (‖q_neg m‖ * ‖v₀ m‖ ^ 2)
                ≤ (C_q * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) /
                    (‖q_neg m‖ * δ_uv ^ 2) :=
                  div_le_div₀
                    (div_nonneg (mul_nonneg hC_q.le (oscillatoryModulus_nonneg q _)) hm_pos.le)
                    hquad_m (by positivity)
                    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
                      rw [abs_of_pos hδ_pos, abs_of_nonneg (norm_nonneg _)]; exact hv_ge))
                      (norm_nonneg _))
            _ = (C_q / δ_uv ^ 2) * (oscillatoryModulus q (2 * m + ν) / ((m : ℝ) * ‖q_neg m‖)) := by
                  ring
            _ < (C_q / δ_uv ^ 2) * eps_q := mul_lt_mul_of_pos_left hlim_m (by positivity)
            _ = δ_uv ^ 2 / 2 := by dsimp only [eps_q]; field_simp [hδ_pos.ne']
        have hratio_sq_low : δ_uv ^ 2 ≤ ‖(u₀ m / v₀ m) ^ 2‖ := by
          rw [norm_pow, norm_div]
          have h1 : δ_uv ≤ ‖u₀ m‖ / ‖v₀ m‖ := by
            simpa only [div_one] using
              div_le_div₀ (norm_nonneg _) hu_ge (hδ_pos.trans_le hv_ge) hv_le
          exact sq_le_sq.mpr (by rw [abs_of_pos hδ_pos, abs_of_nonneg (by positivity)]; exact h1)
        have hratio_sq_high : ‖(u₀ m / v₀ m) ^ 2‖ ≤ 1 / δ_uv ^ 2 := by
          rw [norm_pow, norm_div]
          have h1 : ‖u₀ m‖ / ‖v₀ m‖ ≤ 1 / δ_uv := div_le_div₀ zero_le_one hu_le hδ_pos hv_ge
          calc
            (‖u₀ m‖ / ‖v₀ m‖) ^ 2 ≤ (1 / δ_uv) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]; exact h1)
            _ = 1 / δ_uv ^ 2 := by ring
        refine ⟨?_, ?_⟩
        · have htri : ‖(u₀ m / v₀ m) ^ 2‖ ≤
              ‖q_pos m / q_neg m‖ + ‖(u₀ m / v₀ m) ^ 2 - q_pos m / q_neg m‖ :=
            norm_le_insert' _ _
          linarith
        · have htri : ‖q_pos m / q_neg m‖ ≤
              ‖(u₀ m / v₀ m) ^ 2‖ + ‖(u₀ m / v₀ m) ^ 2 - q_pos m / q_neg m‖ :=
            norm_le_insert _ _
          have h1 : δ_uv ^ 2 / 2 ≤ 1 / 8 := by
            nlinarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
          linarith
  · -- Direction (⇐): `q_{2m+ν} ~ q_{-(2m+ν)}` implies Riesz basis
    intro hasymp_q
    obtain ⟨δ₁, hδ₁_pos, huv_ev⟩ :=
      eventually_norm_modeCoeff_ge_of_asympSim hν hq hΦ hdecay hasymp_q
    rw [Filter.eventually_atTop] at huv_ev
    obtain ⟨N_uv, hN_uv⟩ := huv_ev
    have hasymp_uv : AsympSim u₀ v₀ := by
      rw [asympSim_def]
      let δ₁' : ℝ := min δ₁ (1 / 2)
      have hδ₁'_pos : 0 < δ₁' := by positivity
      refine ⟨δ₁' / 2, 2 / δ₁', by positivity, ?_,
        Filter.eventually_atTop.mpr ⟨max (normalCutoff hΦ + 1) N_uv, fun m hm ↦ ?_⟩⟩
      · have h1 : δ₁' / 2 ≤ 1 / 4 := by linarith [min_le_right δ₁ (1 / 2)]
        have h2 : (4 : ℝ) ≤ 2 / δ₁' := by
          rw [le_div_iff₀ hδ₁'_pos]; linarith [min_le_right δ₁ (1 / 2)]
        linarith
      · have hm_cut : normalCutoff hΦ < m := by
          have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm; omega
        obtain ⟨_, _, h0_norm, _, _⟩ := hfirst_eig m hm_cut
        obtain ⟨hu_ge0, hv_ge0⟩ := hN_uv m ((le_max_right _ _).trans hm)
        have hu_ge : δ₁' ≤ ‖u₀ m‖ := (min_le_left _ _).trans hu_ge0
        have hv_ge : δ₁' ≤ ‖v₀ m‖ := (min_le_left _ _).trans hv_ge0
        have hu_le : ‖u₀ m‖ ≤ 1 :=
          (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, h0_norm, mul_one])
        have hv_le : ‖v₀ m‖ ≤ 1 :=
          (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, h0_norm, mul_one])
        rw [norm_div]
        refine ⟨?_, ?_⟩
        · have h1 : δ₁' ≤ ‖u₀ m‖ / ‖v₀ m‖ := by
            have := div_le_div₀ (norm_nonneg _) hu_ge (hδ₁'_pos.trans_le hv_ge) hv_le; linarith
          linarith
        · have h1 : ‖u₀ m‖ / ‖v₀ m‖ ≤ 1 / δ₁' := div_le_div₀ zero_le_one hu_le hδ₁'_pos hv_ge
          have h2 : 1 / δ₁' < 2 / δ₁' := div_lt_div_of_pos_right one_lt_two hδ₁'_pos
          exact h1.trans_lt h2
    have hfinJ : HasFiniteJordanChains ν q := by
      rw [hasFiniteJordanChains_iff_eventually, Filter.eventually_atTop]
      let N_j_bound : ℕ := max (normalCutoff hΦ + 1)
        (max N_dec (max N_uv (Nat.ceil (C_dec / δ₁) + 2)))
      refine ⟨N_j_bound, fun m hm hJ ↦ ?_⟩
      have hm_cut : normalCutoff hΦ < m := by
        have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm; omega
      have hm_thresh : spectralThreshold ν q ≤ m :=
        (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
      have hm_dec : N_dec ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
      have hm_uv : N_uv ≤ m :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
      have hm_ceil : Nat.ceil (C_dec / δ₁) + 2 ≤ m :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      let Ψ₀ := normalPairVec hΦ 0 m
      let Ψ₁ := normalPairVec hΦ 1 m
      have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
      obtain ⟨lam, hd₀, hd₁, h0_norm, _, heig₀, hchain⟩ :=
        ((hpair.hasJordanChainAt_iff_branch3 hν hq hm_thresh).1).mp hJ
      rw [isPairNormalBasis_def] at hpair
      have hbilin0 : hillBilinear Ψ₀ Ψ₀ = 0 := by
        have hgreen := hillBilinear_hillOperator_eq hε_sq hq ⟨Ψ₁, hd₁⟩ ⟨Ψ₀, hd₀⟩
        have hL₁ : hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, hd₁⟩ = lam • Ψ₁ + Ψ₀ :=
          sub_eq_iff_eq_add'.mp hchain
        rw [hL₁, heig₀, hillBilinear_add_left, hillBilinear_smul_left, hillBilinear_smul_right,
          hillBilinear_comm Ψ₁ Ψ₀] at hgreen
        linear_combination hgreen
      obtain ⟨_, _, hlam_rad, _⟩ := hfirst_eig m hm_cut
      have hd₀_let : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain := hd₀
      -- Note `lam` is the unique eigenvalue in the pair disc
      have hlam_rad' : ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
        have hmem₀ : Ψ₀ ∈ LinearMap.range
            (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap := by
          have h1 : Ψ₀ ∈ Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) :=
            Submodule.subset_span (Set.mem_insert Ψ₀ _)
          rw [hpair.2.1, pairProjection_def] at h1; exact h1
        let v_e : LinearMap.range
            (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
          ⟨Ψ₀, hmem₀⟩
        have hv_ne : v_e ≠ 0 := fun h ↦ by
          have := congrArg (fun x : LinearMap.range
              (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap ↦
            ‖(x : HillSpace)‖) h
          dsimp only [v_e, Ψ₀] at this
          rw [h0_norm, ZeroMemClass.coe_zero, norm_zero] at this
          exact one_ne_zero this
        exact norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
          (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e)
            ⟨Module.End.mem_eigenspace_iff.mpr
              ((pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam).mpr heig₀), hv_ne⟩)
      obtain ⟨hh₀_pos, hh₀_neg, hh₀_norm, _⟩ :=
        hdec m hm_dec lam hlam_rad'.le ⟨Ψ₀, hd₀_let⟩ heig₀ h0_norm
      let h₀ : HillSpace :=
        Ψ₀ - u₀ m • hillMode ν (m : ℤ) - v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
      have hΨ₀_eq : Ψ₀ = u₀ m • hillMode ν (m : ℤ) +
          v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₀ := by dsimp only [h₀]; abel
      have hb := hillBilinear_of_mode_decomp (by omega : 1 ≤ m) hΨ₀_eq hΨ₀_eq
        hh₀_pos hh₀_neg hh₀_pos hh₀_neg
      rw [hbilin0] at hb
      have heq_uv : 2 * (u₀ m * v₀ m) = -hillBilinear h₀ h₀ := by linear_combination -hb
      have hprod_le : 2 * (‖u₀ m‖ * ‖v₀ m‖) ≤ (C_dec / (m : ℝ)) ^ 2 := by
        have h1 : 2 * (‖u₀ m‖ * ‖v₀ m‖) = ‖hillBilinear h₀ h₀‖ := by
          have h2 := congrArg norm heq_uv
          simpa only [norm_mul, Complex.norm_ofNat, norm_neg] using h2
        rw [h1]
        calc
          ‖hillBilinear h₀ h₀‖ ≤ ‖h₀‖ * ‖h₀‖ := norm_hillBilinear_le h₀ h₀
          _ ≤ (C_dec / (m : ℝ)) * (C_dec / (m : ℝ)) :=
              mul_le_mul hh₀_norm hh₀_norm (norm_nonneg _) (by positivity)
          _ = (C_dec / (m : ℝ)) ^ 2 := (sq _).symm
      obtain ⟨hu_ge, hv_ge⟩ := hN_uv m hm_uv
      have hC_lt : C_dec / (m : ℝ) < δ₁ := by
        rw [div_lt_iff₀ hm_pos]
        have hm_gt : C_dec / δ₁ < (m : ℝ) := by
          have h1 : C_dec / δ₁ ≤ (Nat.ceil (C_dec / δ₁) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (C_dec / δ₁) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ceil
          linarith
        calc
          C_dec = δ₁ * (C_dec / δ₁) := (mul_div_cancel₀ _ hδ₁_pos.ne').symm
          _ < δ₁ * (m : ℝ) := mul_lt_mul_of_pos_left hm_gt hδ₁_pos
      have hsq_lt : (C_dec / (m : ℝ)) ^ 2 < δ₁ ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_pos hδ₁_pos]; exact hC_lt)
      have hmul : 2 * δ₁ ^ 2 ≤ 2 * (‖u₀ m‖ * ‖v₀ m‖) := by
        have h1 : δ₁ ^ 2 ≤ ‖u₀ m‖ * ‖v₀ m‖ := by
          calc
            δ₁ ^ 2 = δ₁ * δ₁ := sq _
            _ ≤ ‖u₀ m‖ * ‖v₀ m‖ := mul_le_mul hu_ge hv_ge hδ₁_pos.le (norm_nonneg _)
        linarith
      linarith [sq_nonneg δ₁]
    have hasymp_on : AsympSimOn {m : ℕ | IsSimplePairAt ν q m} u₀ v₀ :=
      ((asympSim_iff_asympSimOn_univ u₀ v₀).mp hasymp_uv).mono (Set.subset_univ _)
    have hcond3 : HasFiniteJordanChains ν q ∧ ∃ j : Fin 2,
        AsympSimOn {m : ℕ | IsSimplePairAt ν q m}
          (fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ)
          (fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ) :=
      ⟨hfinJ, ⟨(0 : Fin 2), hasymp_on⟩⟩
    exact ((veliev_rieszBasis_tfae hν hq hΦ).out 3 1).mp hcond3

/-! ### Main Theorems 1 (periodic) and 3 (antiperiodic) -/

/-- **Main Theorem for Periodic Boundary Value Problems (`arXiv:1407.0216v1`, Theorem 1,
lines 165–176, 491–533)**: let $q \in L^1([0, 1]; \mathbb{C})$ and suppose that
at least one of $\lim_{m \to \infty} \frac{\rho(m)}{m \, q_{2m}} = 0$ or
$\lim_{m \to \infty} \frac{\rho(m)}{m \, q_{-2m}} = 0$ holds, where
$\rho(m) = \mathrm{periodicRho}\,q\,m$. Then a normal system of root functions $\Phi$ of the
periodic Sturm–Liouville operator $L_{q, 1}$ forms a Riesz basis of $L^2([0, 1]; \mathbb{C})$ if and
only if $q_{2m} \sim q_{-2m}$. -/
theorem periodic_rieszBasis_iff {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem 0 q Φ)
    (hdecay :
      HasOscillatoryDecayRatio (periodicRho q) (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ))) ∨
      HasOscillatoryDecayRatio (periodicRho q) (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ))))) :
    (∃ A B : ℝ, IsRieszBasis ℂ Φ A B) ↔
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ)))) := by
  have hdecay' :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 0))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (0 : ℕ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 0))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (0 : ℕ)))) := by
    simpa only [Nat.cast_zero, add_zero, ← periodicRho_def] using hdecay
  simpa only [Nat.cast_zero, add_zero] using
    rieszBasis_iff_asympSim_fourierCoeff (Or.inl rfl) hq hΦ hdecay'

/-- **Main Theorem for Antiperiodic Boundary Value Problems (`arXiv:1407.0216v1`, Theorem 3,
lines 536–544)**: let $q \in L^1([0, 1]; \mathbb{C})$ and suppose that
at least one of $\lim_{m \to \infty} \frac{\rho(m)}{m \, q_{2m+1}} = 0$ or
$\lim_{m \to \infty} \frac{\rho(m)}{m \, q_{-2m-1}} = 0$ holds, where
$\rho(m) = \mathrm{antiperiodicRho}\,q\,m$. Then a normal system of root functions $\Phi$ of the
antiperiodic Sturm–Liouville operator $L_{q, -1}$ forms a Riesz basis of
$L^2([0, 1]; \mathbb{C})$ if and only if $q_{2m+1} \sim q_{-2m-1}$. -/
theorem antiperiodic_rieszBasis_iff {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem 1 q Φ)
    (hdecay :
      HasOscillatoryDecayRatio (antiperiodicRho q)
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + 1)) ∨
      HasOscillatoryDecayRatio (antiperiodicRho q)
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + 1)))) :
    (∃ A B : ℝ, IsRieszBasis ℂ Φ A B) ↔
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + 1))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + 1))) := by
  have hdecay' :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 1))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (1 : ℕ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 1))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (1 : ℕ)))) := by
    simpa only [Nat.cast_one, ← antiperiodicRho_def] using hdecay
  simpa only [Nat.cast_one] using
    rieszBasis_iff_asympSim_fourierCoeff (Or.inr rfl) hq hΦ hdecay'

/-! ### Remark (`main.tex` lines 545–553): $\rho(m) \sim q_{\pm(2m+\nu)}$ and asymptotic
simplicity -/

/-- **Remark (Part 1, periodic, lines 546–550)**: if $\rho(m) \sim q_{2m}$ or
$\rho(m) \sim q_{-2m}$, then a normal system of root functions of $L_{q, 1}$ forms a Riesz basis
of $L^2([0, 1]; \mathbb{C})$ if and only if $q_{2m} \sim q_{-2m}$. -/
theorem periodic_rieszBasis_iff_of_asympSim_rho {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem 0 q Φ)
    (hrho :
      AsympSim (fun m ↦ (periodicRho q m : ℂ)) (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ))) ∨
      AsympSim (fun m ↦ (periodicRho q m : ℂ))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ))))) :
    (∃ A B : ℝ, IsRieszBasis ℂ Φ A B) ↔
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ)))) :=
  periodic_rieszBasis_iff hq hΦ
    (hrho.imp HasOscillatoryDecayRatio.of_asympSim HasOscillatoryDecayRatio.of_asympSim)

/-- **Remark (Part 1, antiperiodic, line 550)**: if $\rho(m) \sim q_{2m+1}$ or
$\rho(m) \sim q_{-2m-1}$, then a normal system of root functions of $L_{q, -1}$ forms a Riesz
basis of $L^2([0, 1]; \mathbb{C})$ if and only if $q_{2m+1} \sim q_{-2m-1}$. -/
theorem antiperiodic_rieszBasis_iff_of_asympSim_rho {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem 1 q Φ)
    (hrho :
      AsympSim (fun m ↦ (antiperiodicRho q m : ℂ))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + 1)) ∨
      AsympSim (fun m ↦ (antiperiodicRho q m : ℂ))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + 1)))) :
    (∃ A B : ℝ, IsRieszBasis ℂ Φ A B) ↔
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + 1))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + 1))) :=
  antiperiodic_rieszBasis_iff hq hΦ
    (hrho.imp HasOscillatoryDecayRatio.of_asympSim HasOscillatoryDecayRatio.of_asympSim)

/-- **Remark (Part 2, lines 552–553)**: if at least one of $\rho(m) / (m q_{2m+\nu}) \to 0$ or
$\rho(m) / (m q_{-(2m+\nu)}) \to 0$ holds and $q_{2m+\nu} \sim q_{-(2m+\nu)}$, then all
sufficiently large eigenvalues of $L_{q, (-1)^\nu}$ are simple (`IsSimplePairAt ν q m` for all
sufficiently large $m$). -/
theorem eventually_isSimplePairAt_of_asympSim {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hdecay :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + ν))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))))
    (hasymp_q :
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))))) :
    ∀ᶠ m in Filter.atTop, IsSimplePairAt ν q m := by
  obtain ⟨Φ, hΦ⟩ := exists_isNormalRootSystem hν hq
  obtain ⟨A, B, hriesz⟩ := (rieszBasis_iff_asympSim_fourierCoeff hν hq hΦ hdecay).mpr hasymp_q
  obtain ⟨hfinJ, _⟩ := (veliev_rieszBasis_iff hν hq hΦ).mp ⟨A, B, hriesz⟩
  have hnoJ_ev := hasFiniteJordanChains_iff_eventually.mp hfinJ
  have hno_g2 := eventually_not_geometricMultTwo_of_decay hν hq hdecay
  filter_upwards [hnoJ_ev, hno_g2, Filter.eventually_gt_atTop (normalCutoff hΦ)] with
    m hnoJ hnog2 hm_cut
  have hm_thresh : spectralThreshold ν q ≤ m :=
    (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
  have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
  rw [(hpair.hasJordanChainAt_iff_branch3 hν hq hm_thresh).2]
  rw [isPairNormalBasis_def] at hpair
  rcases hpair.2.2 with hb1 | ⟨lam, hd₀, hd₁, h0_n, h1_n, horth, he0, he1⟩ | hb3
  · exact hb1
  · exfalso
    apply hnog2
    have hmem₀ : normalPairVec hΦ 0 m ∈ LinearMap.range (pairProjection ν q m).toLinearMap := by
      rw [← hpair.2.1]; exact Submodule.subset_span (Set.mem_insert _ _)
    have hmem₁ : normalPairVec hΦ 1 m ∈ LinearMap.range (pairProjection ν q m).toLinearMap := by
      rw [← hpair.2.1]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨lam, ⟨_, hd₀⟩, ⟨_, hd₁⟩, hmem₀, hmem₁, h0_n, h1_n, horth, he0, he1⟩
  · have hpair' := isPairNormalBasis_normalPairVec hΦ hm_cut
    exact absurd (((hpair'.hasJordanChainAt_iff_branch3 hν hq hm_thresh).1).mpr hb3) hnoJ

/-- **Remark (Part 2, periodic, line 552)**: if $\rho(m) / (m q_{2m}) \to 0$ or
$\rho(m) / (m q_{-2m}) \to 0$ and $q_{2m} \sim q_{-2m}$, then all sufficiently large periodic
eigenvalues are simple. -/
theorem periodic_eventually_isSimplePairAt {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hdecay :
      HasOscillatoryDecayRatio (periodicRho q) (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ))) ∨
      HasOscillatoryDecayRatio (periodicRho q) (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ)))))
    (hasymp_q :
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ))))) :
    ∀ᶠ m in Filter.atTop, IsSimplePairAt 0 q m := by
  have hdecay' :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 0))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (0 : ℕ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 0))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (0 : ℕ)))) := by
    simpa only [Nat.cast_zero, add_zero, ← periodicRho_def] using hdecay
  have hasymp' :
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (0 : ℕ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (0 : ℕ)))) := by
    simpa only [Nat.cast_zero, add_zero] using hasymp_q
  exact eventually_isSimplePairAt_of_asympSim (Or.inl rfl) hq hdecay' hasymp'

/-- **Remark (Part 2, antiperiodic, line 553)**: if $\rho(m) / (m q_{2m+1}) \to 0$ or
$\rho(m) / (m q_{-2m-1}) \to 0$ and $q_{2m+1} \sim q_{-2m-1}$, then all sufficiently large
antiperiodic eigenvalues are simple. -/
theorem antiperiodic_eventually_isSimplePairAt {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hdecay :
      HasOscillatoryDecayRatio (antiperiodicRho q)
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + 1)) ∨
      HasOscillatoryDecayRatio (antiperiodicRho q)
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + 1))))
    (hasymp_q :
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + 1))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + 1)))) :
    ∀ᶠ m in Filter.atTop, IsSimplePairAt 1 q m := by
  have hdecay' :
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 1))
        (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (1 : ℕ))) ∨
      HasOscillatoryDecayRatio (fun m ↦ oscillatoryModulus q (2 * m + 1))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (1 : ℕ)))) := by
    simpa only [Nat.cast_one, ← antiperiodicRho_def] using hdecay
  have hasymp' :
      AsympSim (fun m ↦ potentialFourierCoeff q (2 * (m : ℤ) + (1 : ℕ)))
        (fun m ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (1 : ℕ)))) := by
    simpa only [Nat.cast_one] using hasymp_q
  exact eventually_isSimplePairAt_of_asympSim (Or.inr rfl) hq hdecay' hasymp'

end Papers.arxiv_1407_0216.SturmLiouville

end
