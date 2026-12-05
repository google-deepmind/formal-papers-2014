
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuil H. Georgoulis, Omar Lakkis,
   Charalambos G. Makridakis, Juha M. Virtanen, "A posteriori error estimates for leap-frog
   and cosine methods for second order evolution problems", arXiv:1411.7572 (v1),
   https://arxiv.org/abs/1411.7572, DOI: https://doi.org/10.1137/140996318. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections
   5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1411_7572.APosterioriBound

/-!
# Fully Discrete Formulation, Numerical Indicators, Model Tests, and Counterexamples

This module formalizes Section 4 (lines 824–1041) of Georgoulis, Lakkis,
Makridakis, and Virtanen (`arXiv:1411.7572v1`) together with compiling counterexamples for the
two typographical discrepancies documented in `README.md` (`## Formalization Notes`):

## Main declarations

- `IsLeapFrogSeq.fully_discrete_step`, `IsLeapFrogSeq.corrected_initial_step`,
  `IsLeapFrogSeq.velocity_step`: fully discrete leap-frog time-stepping equations
  Eqs. (4.5)–(4.7).
- `reconErrorField`, `linearErrorField`, `linearErrorField_eq`: error fields `e_R` and `e_L`.
- `estimatorEta1`, `estimatorEta1_nonneg`, `sup_reconError_le_estimatorEta1`: the a posteriori
  estimator `\eta_1` (Eq. (4.8)) and reliability bound `sup |||e_R||| ≤ \eta_1`.
- `waveFreq2D`, `waveMode2D`, `waveMode2D_solves_pde`, `waveMode2D_dirichlet_bc`,
  `example1Sol`, `example2Sol`, `example3Sol`: exact 2D wave eigenmode solutions on `(0, 1)^2`
  for Examples 1–3 (Eq. (4.9), Eqs. (4.10)–(4.12)).
- `SatisfiesCFL`, `reconstructedEnergy`, `expOrderOfConv`, `expOrderOfConv_power_law`,
  `invEffectivityIndex`, `invEffectivityIndex_recon_le_one`: CFL condition
  Eq. (4.13), reconstructed energy Eq. (4.14), `EOC` (Eq. (4.15)), and `IEI` (Eq. (4.16)).
- `erratum_initial_step_sign_counterexample`, `erratum_repeated_coord_counterexample`:
  machine-checked counterexamples for the two typographical sign/coordinate discrepancies in
  Section 4.

## Source correspondence

- Section 4.1 (lines 826–947): fully discrete leap-frog formulation, `e_R`, `e_L`, and `\eta_1`.
- Section 4.2 (lines 971–1041): 2D wave tests (Examples 1–3), CFL
  condition, reconstructed energy, `EOC`, and `IEI`.
-/

public section

namespace Papers.arxiv_1411_7572

open scoped RealInnerProductSpace

section FullyDiscreteAndEstimator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fully discrete leap-frog update Eq. (4.5) (`1 ≤ n ≤ N`):
`U^{n+1} = 2 U^n - U^{n-1} + k^2 (\bar{f}^n - A_h^p U^n)`. -/
theorem IsLeapFrogSeq.fully_discrete_step {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : k ≠ 0) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) {n : ℤ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hfDom : f (gridNode 0 k n) ∈ A.op.domain)
    (hAUDom : (A.op (U n) : H) ∈ A.op.domain) :
    U (n + 1) = (2 : ℝ) • U n - U (n - 1) +
      (k ^ 2) • (⟨f (gridNode 0 k n), hfDom⟩ - ⟨(A.op (U n) : H), hAUDom⟩) := by
  ext
  have hs := hlf.step n hn1 hnN
  rw [secondDiff_def] at hs
  have h1 : (k ^ 2)⁻¹ • ((U (n + 1) : H) - (2 : ℝ) • (U n : H) + (U (n - 1) : H)) =
      f (gridNode 0 k n) - (A.op (U n) : H) :=
    eq_sub_of_add_eq hs
  have h2 := congrArg ((k ^ 2) • ·) h1
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hk), one_smul] at h2
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
  have h3 : (U (n + 1) : H) = ((U (n + 1) : H) - (2 : ℝ) • (U n : H) + (U (n - 1) : H)) +
      (2 : ℝ) • (U n : H) - (U (n - 1) : H) := by
    abel
  rw [h3, h2]
  module

/-- Corrected initial leap-frog step corresponding to Eq. (4.6):
`U^1 = U^0 + k V^0 + (k^2 / 2) (\bar{f}^0 - A_h^p U^0)`. -/
theorem IsLeapFrogSeq.corrected_initial_step {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : k ≠ 0) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U)
    (hfDom : f (gridNode 0 k 0) ∈ A.op.domain)
    (hAUDom : (A.op (U 0) : H) ∈ A.op.domain) :
    U 1 = U 0 + k • v₀ +
      ((k ^ 2) / 2) • (⟨f (gridNode 0 k 0), hfDom⟩ - ⟨(A.op (U 0) : H), hAUDom⟩) := by
  ext
  have hinit := hlf.init_one
  rw [fwdDiff_def, zero_add] at hinit
  have h1 : k⁻¹ • (k⁻¹ • ((U 1 : H) - (U 0 : H)) - (v₀ : H)) =
      (1 / 2 : ℝ) • f (gridNode 0 k 0) - (1 / 2 : ℝ) • (A.op (U 0) : H) :=
    eq_sub_of_add_eq hinit
  have h2 := congrArg ((k ^ 2) • ·) h1
  have hk2 : k ^ 2 * k⁻¹ = k := by field_simp [hk]
  rw [smul_smul, hk2, smul_sub, smul_smul, mul_inv_cancel₀ hk, one_smul] at h2
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
  have h3 : (U 1 : H) = ((U 1 : H) - (U 0 : H) - k • (v₀ : H)) + (U 0 : H) + k • (v₀ : H) := by
    abel
  rw [h3, h2]
  module

/-- Velocity update Eq. (4.7) (`0 ≤ n ≤ N`):
`V^{n+1/2} = V^{n-1/2} + k (\bar{f}^n - A_h^p U^n)`. -/
theorem IsLeapFrogSeq.velocity_step {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ}
    (hk : 0 < k) {f : ℝ → H} {u₀ v₀ : A.op.domain} {U : ℤ → A.op.domain}
    (hlf : IsLeapFrogSeq A N k f u₀ v₀ U) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    (lfVel k U n : H) = (lfVel k U (n - 1) : H) +
      k • (f (gridNode 0 k n) - (A.op (U n) : H)) := by
  have h2 := (hlf.staggered_two_grid hk hn0 hnN).2
  rw [fwdDiff_def, sub_add_cancel] at h2
  have h1 : k⁻¹ • ((lfVel k U n : H) - (lfVel k U (n - 1) : H)) =
      f (gridNode 0 k n) - (A.op (U n) : H) :=
    eq_sub_of_add_eq h2
  have h3 := congrArg (k • ·) h1
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hk), one_smul] at h3
  have h4 : (lfVel k U n : H) = ((lfVel k U n : H) - (lfVel k U (n - 1) : H)) +
      (lfVel k U (n - 1) : H) := by
    abel
  rw [h4, h3]
  abel

/-- Reconstruction error field `e_R(t) = (\hat{e}_U(t), \hat{e}_V(t))` (line 866). -/
noncomputable def reconErrorField {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (u : ℝ → A.op.domain) (v : ℝ → H) (U V : ℤ → A.op.domain)
    (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : A.sqrtOp.domain × H :=
  (A.toSqrtDomain (uHatErr k u U V rvCellDom t), vHatErr A k v U V g ruCell t)

/-- Piecewise linear approximation error field
`e_L(t) = e_R(t) + (\hat{U}(t) - U(t), \hat{V}(t) - V(t)) = (u(t) - U(t), u'(t) - V(t))`
(Section 4.1, line 866, with the sign of the correction term adjusted to match
`(u - U, u' - V)`). -/
noncomputable def linearErrorField {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (u : ℝ → A.op.domain) (v : ℝ → H) (U V : ℤ → A.op.domain)
    (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : A.sqrtOp.domain × H :=
  reconErrorField k u v U V g ruCell rvCellDom t +
    (A.toSqrtDomain (uHatDom k U V rvCellDom t - primalInterpDom k U t),
      vHat A k U V g ruCell t - velInterp k V t)

theorem linearErrorField_eq {A : SelfAdjointPosDefOperator H} (k : ℝ)
    (u : ℝ → A.op.domain) (v : ℝ → H) (U V : ℤ → A.op.domain)
    (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain) (t : ℝ) :
    linearErrorField k u v U V g ruCell rvCellDom t =
      (A.toSqrtDomain (u t - primalInterpDom k U t), v t - velInterp k V t) := by
  ext <;> simp [linearErrorField, reconErrorField, uHatErr_def, vHatErr_def,
    SelfAdjointPosDefOperator.toSqrtDomain_def, sub_add_sub_cancel]

/-- A posteriori estimator `\eta_1` from Eq. (4.8) (line 945). -/
noncomputable def estimatorEta1 (A : SelfAdjointPosDefOperator H) (N : ℕ) (k : ℝ)
    (fSrc : ℝ → H) (u : ℝ → A.op.domain) (v : ℝ → H)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (hreg : HasSqrtRegularData A U g ruCell) : ℝ :=
  Real.sqrt
    (2 * energyNorm A (reconErrorField k u v U V g ruCell rvCellDom 0) ^ 2 +
      4 * (∫ t in (0 : ℝ)..(gridNode 0 k N),
        energyNorm A (residualR2Sqrt A k U V g ruCell rvCellDom hreg t,
          residualR1 A k U V ruCell rvCellDom t + residualRf k fSrc g t)) ^ 2)

theorem estimatorEta1_nonneg (A : SelfAdjointPosDefOperator H) (N : ℕ) (k : ℝ)
    (fSrc : ℝ → H) (u : ℝ → A.op.domain) (v : ℝ → H)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain)
    (hreg : HasSqrtRegularData A U g ruCell) :
    0 ≤ estimatorEta1 A N k fSrc u v U V g ruCell rvCellDom hreg :=
  Real.sqrt_nonneg _

/-- Reliability bound `\sup_{t \in [0, t^N]} |||e_R(t)||| \le \eta_1`
(Theorem 3.1 and Eq. (4.8)). -/
theorem sup_reconError_le_estimatorEta1
    {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (hfCont : ContinuousOn fSrc (Set.Icc (0 : ℝ) (gridNode 0 k N)))
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    (hreg : HasSqrtRegularData A U g ruCell) :
    sSup ((fun t ↦ energyNorm A (reconErrorField k u v U V g ruCell rvCellDom t)) ''
      Set.Icc (0 : ℝ) (gridNode 0 k N)) ≤
      estimatorEta1 A N k fSrc u v U V g ruCell rvCellDom hreg := by
  have htN_nonneg : 0 ≤ gridNode 0 k N := by
    simp only [gridNode_def]
    positivity
  have hmt := main_a_posteriori_estimate hk hsol hSolSqrt hfCont hsch hg hreg
  have hcomp : IsCompact ((fun r ↦ energyNorm A
      (reconErrorField k u v U V g ruCell rvCellDom r) ^ 2) ''
      Set.Icc (0 : ℝ) (gridNode 0 k N)) :=
    isCompact_Icc.image_of_continuousOn
      ((errNorm_continuousOn_Icc hk hsol hSolSqrt hsch hg).pow 2)
  refine Real.sSup_le ?_ (estimatorEta1_nonneg A N k fSrc u v U V g ruCell rvCellDom hreg)
  rintro _ ⟨t, ht, rfl⟩
  have hle_sq : energyNorm A (reconErrorField k u v U V g ruCell rvCellDom t) ^ 2 ≤
      2 * energyNorm A (reconErrorField k u v U V g ruCell rvCellDom 0) ^ 2 +
        4 * (∫ s in (0 : ℝ)..(gridNode 0 k N),
          energyNorm A (residualR2Sqrt A k U V g ruCell rvCellDom hreg s,
            residualR1 A k U V ruCell rvCellDom s + residualRf k fSrc g s)) ^ 2 :=
    (le_csSup hcomp.bddAbove ⟨t, ht, rfl⟩).trans hmt
  exact Real.le_sqrt_of_sq_le hle_sq

end FullyDiscreteAndEstimator

section ModelTestsAndIndicators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Modal frequency `\xi_{k,j} = c \sqrt{k^2 + j^2}` (line 979). -/
noncomputable def waveFreq2D (c : ℝ) (k j : ℕ) : ℝ :=
  c * Real.sqrt ((k : ℝ) ^ 2 + (j : ℝ) ^ 2)

/-- Exact 2D Fourier eigenmode on `\Omega = (0, 1)^2` (Eq. (4.9), corrected to
`(x₁, x₂)`):
`u_{k,j}(t, x₁, x₂) = sin(k π x₁) sin(j π x₂) (α cos(ξ_{k,j} π t) + β sin(ξ_{k,j} π t))`. -/
noncomputable def waveMode2D (c α β : ℝ) (k j : ℕ) (t x₁ x₂ : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * x₁) * Real.sin ((j : ℝ) * Real.pi * x₂) *
    (α * Real.cos (waveFreq2D c k j * Real.pi * t) +
      β * Real.sin (waveFreq2D c k j * Real.pi * t))

private theorem hasDerivAt_sin_lin (a x : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s)) (a * Real.cos (a * x)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  convert hlin.sin using 1
  ring

private theorem hasDerivAt_cos_lin (a x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s)) (-(a * Real.sin (a * x))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  convert hlin.cos using 1
  ring

private theorem hasDerivAt_second_sin_lin (a x : ℝ) :
    HasDerivAt (fun s ↦ a * Real.cos (a * s)) (-(a ^ 2 * Real.sin (a * x))) x := by
  convert (hasDerivAt_cos_lin a x).const_mul a using 1
  ring

private theorem hasDerivAt_osc (ω α β t : ℝ) :
    HasDerivAt (fun s ↦ α * Real.cos (ω * s) + β * Real.sin (ω * s))
      (-α * ω * Real.sin (ω * t) + β * ω * Real.cos (ω * t)) t := by
  have h1 := (hasDerivAt_cos_lin ω t).const_mul α
  have h2 := (hasDerivAt_sin_lin ω t).const_mul β
  convert h1.add h2 using 1
  ring

private theorem hasDerivAt_second_osc (ω α β t : ℝ) :
    HasDerivAt (fun s ↦ -α * ω * Real.sin (ω * s) + β * ω * Real.cos (ω * s))
      (-(ω ^ 2 * (α * Real.cos (ω * t) + β * Real.sin (ω * t)))) t := by
  have h1 := (hasDerivAt_sin_lin ω t).const_mul (-α * ω)
  have h2 := (hasDerivAt_cos_lin ω t).const_mul (β * ω)
  convert h1.add h2 using 1
  ring

/-- Every 2D Fourier eigenmode `waveMode2D` solves the homogeneous 2D wave equation
`\partial_{tt} u - c^2 (\partial_{x_1 x_1} u + \partial_{x_2 x_2} u) = 0` (Eq. (4.1)). -/
theorem waveMode2D_solves_pde (c α β : ℝ) (k j : ℕ) (t x₁ x₂ : ℝ) :
    let ω := waveFreq2D c k j * Real.pi
    let a₁ := (k : ℝ) * Real.pi
    let a₂ := (j : ℝ) * Real.pi
    let u_tt := Real.sin (a₁ * x₁) * Real.sin (a₂ * x₂) *
      (-(ω ^ 2 * (α * Real.cos (ω * t) + β * Real.sin (ω * t))))
    let u_x1x1 := (-(a₁ ^ 2 * Real.sin (a₁ * x₁))) * Real.sin (a₂ * x₂) *
      (α * Real.cos (ω * t) + β * Real.sin (ω * t))
    let u_x2x2 := Real.sin (a₁ * x₁) * (-(a₂ ^ 2 * Real.sin (a₂ * x₂))) *
      (α * Real.cos (ω * t) + β * Real.sin (ω * t))
    HasDerivAt (fun s ↦ Real.sin (a₁ * x₁) * Real.sin (a₂ * x₂) *
      (-α * ω * Real.sin (ω * s) + β * ω * Real.cos (ω * s))) u_tt t ∧
    HasDerivAt (fun y₁ ↦ a₁ * Real.cos (a₁ * y₁) * Real.sin (a₂ * x₂) *
      (α * Real.cos (ω * t) + β * Real.sin (ω * t))) u_x1x1 x₁ ∧
    HasDerivAt (fun y₂ ↦ Real.sin (a₁ * x₁) * (a₂ * Real.cos (a₂ * y₂)) *
      (α * Real.cos (ω * t) + β * Real.sin (ω * t))) u_x2x2 x₂ ∧
    u_tt - c ^ 2 * (u_x1x1 + u_x2x2) = 0 := by
  intro ω a₁ a₂ u_tt u_x1x1 u_x2x2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [u_tt] using (hasDerivAt_second_osc ω α β t).const_mul
      (Real.sin (a₁ * x₁) * Real.sin (a₂ * x₂))
  · have h1 := ((hasDerivAt_second_sin_lin a₁ x₁).mul_const (Real.sin (a₂ * x₂))).mul_const
      (α * Real.cos (ω * t) + β * Real.sin (ω * t))
    simpa [u_x1x1] using h1
  · have h2 := ((hasDerivAt_second_sin_lin a₂ x₂).const_mul (Real.sin (a₁ * x₁))).mul_const
      (α * Real.cos (ω * t) + β * Real.sin (ω * t))
    simpa [u_x2x2] using h2
  · have hsq : ω ^ 2 = c ^ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      dsimp only [ω, waveFreq2D, a₁, a₂]
      have hnonneg : 0 ≤ (k : ℝ) ^ 2 + (j : ℝ) ^ 2 := by positivity
      calc
        (c * Real.sqrt ((k : ℝ) ^ 2 + (j : ℝ) ^ 2) * Real.pi) ^ 2
            = c ^ 2 * Real.pi ^ 2 * (Real.sqrt ((k : ℝ) ^ 2 + (j : ℝ) ^ 2)) ^ 2 := by ring
        _ = c ^ 2 * Real.pi ^ 2 * ((k : ℝ) ^ 2 + (j : ℝ) ^ 2) := by
            rw [Real.sq_sqrt hnonneg]
        _ = c ^ 2 * (((k : ℝ) * Real.pi) ^ 2 + ((j : ℝ) * Real.pi) ^ 2) := by ring
    dsimp only [u_tt, u_x1x1, u_x2x2]
    rw [hsq]
    ring

/-- Homogeneous Dirichlet boundary condition `waveMode2D = 0` on `\partial (0, 1)^2`. -/
theorem waveMode2D_dirichlet_bc (c α β : ℝ) (k j : ℕ) (t x₁ x₂ : ℝ)
    (hbc : x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1) :
    waveMode2D c α β k j t x₁ x₂ = 0 := by
  rcases hbc with rfl | rfl | rfl | rfl
  · simp [waveMode2D]
  · simp [waveMode2D, Real.sin_nat_mul_pi]
  · simp [waveMode2D]
  · simp [waveMode2D, Real.sin_nat_mul_pi]

/-- Exact solution of Numerical Example 1 (Eq. (4.10): `c = 1`, `k = j = 1`,
`\alpha_{1,1} = \beta_{1,1} = 15`). -/
noncomputable def example1Sol (t x₁ x₂ : ℝ) : ℝ :=
  waveMode2D 1 15 15 1 1 t x₁ x₂

/-- Exact solution of Numerical Example 2 (Eq. (4.11): `c = 1`, `k = j = 3`,
`\alpha_{3,3} = \beta_{3,3} = 1`). -/
noncomputable def example2Sol (t x₁ x₂ : ℝ) : ℝ :=
  waveMode2D 1 1 1 3 3 t x₁ x₂

/-- Exact solution of Numerical Example 3 (Eq. (4.12): `c = 5`, `k = j = 1`,
`\alpha_{1,1} = \beta_{1,1} = 15`). -/
noncomputable def example3Sol (t x₁ x₂ : ℝ) : ℝ :=
  waveMode2D 5 15 15 1 1 t x₁ x₂

theorem example1_dirichlet_bc (t x₁ x₂ : ℝ)
    (hbc : x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1) :
    example1Sol t x₁ x₂ = 0 :=
  waveMode2D_dirichlet_bc 1 15 15 1 1 t x₁ x₂ hbc

theorem example2_dirichlet_bc (t x₁ x₂ : ℝ)
    (hbc : x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1) :
    example2Sol t x₁ x₂ = 0 :=
  waveMode2D_dirichlet_bc 1 1 1 3 3 t x₁ x₂ hbc

theorem example3_dirichlet_bc (t x₁ x₂ : ℝ)
    (hbc : x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1) :
    example3Sol t x₁ x₂ = 0 :=
  waveMode2D_dirichlet_bc 5 15 15 1 1 t x₁ x₂ hbc

/-- Courant-Friedrichs-Lewy (CFL) step-size condition Eq. (4.13) (line 1012):
`k \le C h / (p + 1)^2`. -/
def SatisfiesCFL (k C h : ℝ) (p : ℕ) : Prop :=
  k ≤ C * (h / ((p : ℝ) + 1) ^ 2)

/-- Reconstructed energy `E_{\text{reconstruction}}(t) = |||(\hat{U}(t), \hat{V}(t))|||^2`
(Eq. (4.14), line 1026, adding the squared energy norm omitted in print). -/
noncomputable def reconstructedEnergy (A : SelfAdjointPosDefOperator H) (k : ℝ)
    (U V : ℤ → A.op.domain) (g ruCell : ℤ → H) (rvCellDom : ℤ → A.op.domain) (t : ℝ) : ℝ :=
  energyNorm A (A.toSqrtDomain (uHatDom k U V rvCellDom t), vHat A k U V g ruCell t) ^ 2

/-- Experimental order of convergence `EOC(a, i) = \log(a(i+1)/a(i)) / \log(h(i+1)/h(i))`
(Eq. (4.15), line 1031). -/
noncomputable def expOrderOfConv (a h : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (a (i + 1) / a i) / Real.log (h (i + 1) / h i)

theorem expOrderOfConv_power_law {a h : ℕ → ℝ} {M r : ℝ} (i : ℕ)
    (hM : 0 < M) (hh0 : 0 < h i) (hh1 : 0 < h (i + 1)) (hne : h (i + 1) ≠ h i)
    (ha0 : a i = M * h i ^ r) (ha1 : a (i + 1) = M * h (i + 1) ^ r) :
    expOrderOfConv a h i = r := by
  rw [expOrderOfConv, ha1, ha0]
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hratio : M * h (i + 1) ^ r / (M * h i ^ r) = (h (i + 1) / h i) ^ r := by
    rw [mul_div_mul_left _ _ hM0, Real.div_rpow (le_of_lt hh1) (le_of_lt hh0)]
  rw [hratio, Real.log_rpow (div_pos hh1 hh0)]
  have hlog_ne : Real.log (h (i + 1) / h i) ≠ 0 := by
    intro hlog0
    have hdiv1 : h (i + 1) / h i = 1 :=
      (Real.log_eq_zero.mp hlog0).resolve_left (ne_of_gt (div_pos hh1 hh0)) |>.resolve_right
        (by linarith [div_pos hh1 hh0])
    exact hne ((div_eq_one_iff_eq (ne_of_gt hh0)).mp hdiv1)
  field_simp [hlog_ne]

/-- Inverse effectivity index `IEI = ||e||_{L^\infty(0, t_m; |||\cdot|||)} / \eta_1`
(Eq. (4.16), line 1035). -/
noncomputable def invEffectivityIndex (errSup η₁ : ℝ) : ℝ :=
  errSup / η₁

/-- Whenever `0 < \eta_1`, the inverse effectivity index of the reconstruction error `e_R`
satisfies `IEI \le 1` (Theorem 3.1 and Eq. (4.8)). -/
theorem invEffectivityIndex_recon_le_one
    {A : SelfAdjointPosDefOperator H} {N : ℕ} {k : ℝ} (hk : 0 < k)
    {fSrc : ℝ → H} {u₀ : A.op.domain} {v₀ : H} {u : ℝ → A.op.domain} {v : ℝ → H}
    (hsol : IsWaveSolution A (gridNode 0 k N) fSrc u₀ v₀ u v)
    (hSolSqrt : ∀ t ∈ Set.Icc (0 : ℝ) (gridNode 0 k N), ∃ hv : v t ∈ A.sqrtOp.domain,
      HasDerivAt (fun s ↦ A.sqrtOp (A.toSqrtDomain (u s))) (A.sqrtOp ⟨v t, hv⟩) t)
    (hfCont : ContinuousOn fSrc (Set.Icc (0 : ℝ) (gridNode 0 k N)))
    {U V : ℤ → A.op.domain} {g ruCell : ℤ → H} {rvCellDom : ℤ → A.op.domain}
    (hsch : IsStaggeredMidpointScheme A N k fSrc U V ruCell rvCellDom)
    (hg : IsMidpointSourceNodes k fSrc g)
    (hreg : HasSqrtRegularData A U g ruCell)
    (hη : 0 < estimatorEta1 A N k fSrc u v U V g ruCell rvCellDom hreg) :
    invEffectivityIndex
      (sSup ((fun t ↦ energyNorm A (reconErrorField k u v U V g ruCell rvCellDom t)) ''
        Set.Icc (0 : ℝ) (gridNode 0 k N)))
      (estimatorEta1 A N k fSrc u v U V g ruCell rvCellDom hreg) ≤ 1 := by
  rw [invEffectivityIndex, div_le_one hη]
  exact sup_reconError_le_estimatorEta1 hk hsol hSolSqrt hfCont hsch hg hreg

end ModelTestsAndIndicators

section FormalizationNoteCounterexamples

/-- Counterexample for the Section 4.1 initial-step sign discrepancy (Eq. (4.6), line 850):
with `A = I` on `ℝ`, `k = 1`, `U^0 = 1`, `V^0 = 0`, `\bar{f}^0 = 0`, the printed formula
`U^1 = U^0 + k V^0 + (k^2 / 2)(A U^0 - \bar{f}^0)` produces `U^1 = 3/2`, whereas the leap-frog
initial condition Eq. (1.4) `(∂U^1 - V^0)/k + (1/2) A U^0 = (1/2) \bar{f}^0` requires
`U^1 = 1/2`. -/
theorem erratum_initial_step_sign_counterexample :
    let U0 : ℝ := 1
    let V0 : ℝ := 0
    let F0 : ℝ := 0
    let k : ℝ := 1
    let printedU1 := U0 + k * V0 + (k ^ 2 / 2) * (U0 - F0)
    let correctedU1 := U0 + k * V0 + (k ^ 2 / 2) * (F0 - U0)
    printedU1 = 3 / 2 ∧
    correctedU1 = 1 / 2 ∧
    ((printedU1 - U0) / k - V0) / k + (1 / 2) * U0 ≠ (1 / 2) * F0 ∧
    ((correctedU1 - U0) / k - V0) / k + (1 / 2) * U0 = (1 / 2) * F0 := by
  dsimp only
  norm_num

/-- Counterexample for the Section 4.2 repeated-coordinate discrepancy (Eq. (4.9), line 977):
taking `k = j = 1` with `x` repeated in both sine factors (`w(x) = sin(π x) sin(π x)`) yields
`-w''(1/4) = 0 ≠ π^2 = (1^2 + 1^2) π^2 w(1/4)`, so `w` is not an eigenfunction of `-Δ`
with eigenvalue `2 π^2`, whereas the 2D mode `sin(π x₁) sin(π x₂)` is. -/
theorem erratum_repeated_coord_counterexample :
    let w : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x) * Real.sin (Real.pi * x)
    let w'' : ℝ → ℝ := fun x ↦ 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)
    HasDerivAt (fun x ↦ 2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))
      (w'' (1 / 4)) (1 / 4) ∧
    -(w'' (1 / 4)) ≠ 2 * Real.pi ^ 2 * w (1 / 4) := by
  intro w w''
  refine ⟨?_, ?_⟩
  · have hsin := hasDerivAt_sin_lin Real.pi (1 / 4)
    have hcos := hasDerivAt_cos_lin Real.pi (1 / 4)
    have hprod := (hsin.const_mul (2 * Real.pi)).mul hcos
    convert hprod using 1
    dsimp only [w'']
    have h2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi * (1 / 4 : ℝ) + Real.pi * (1 / 4 : ℝ) := by ring
    rw [h2, Real.cos_add]
    ring
  · dsimp only [w'', w]
    have hpi : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    have hpi2 : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [hpi, hpi2, Real.cos_pi_div_two, Real.sin_pi_div_four]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    intro h
    have h' : 0 = Real.pi ^ 2 * (Real.sqrt 2 ^ 2 / 4) := by linarith
    rw [hsq2] at h'
    nlinarith [sq_pos_of_pos hpi_pos]

end FormalizationNoteCounterexamples

end Papers.arxiv_1411_7572
