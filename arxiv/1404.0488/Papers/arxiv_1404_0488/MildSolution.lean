module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu and Yangrong Li, "Sufficient
   Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with
   Deterministic Non-autonomous Terms", arXiv:1404.0488 (v1), https://arxiv.org/abs/1404.0488.
   Original paper copyright (c) 2014 Anhui Gu and Yangrong Li, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_1404_0488.AbstractAttractor
public import Papers.arxiv_1404_0488.LatticeSettings

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Mild Solutions and Continuous Dependence for SLDS in $\ell^2(\mathbb{Z})$

Formalizes the existence, uniqueness, regularity, and continuous dependence assertions of
Proposition 5.1 (`\label{uniqueness}`, Eqs. `(5.9)`–`(5.10)`) in Section 5.2 of Gu and Li
(`arXiv:1404.0488v1`) for the Ornstein–Uhlenbeck transformed non-autonomous stochastic lattice
system on `lp (fun _ : ℤ ↦ ℝ) 2`.

## Main declarations

- **Drift & predicates**: `sldsDrift`, `sldsDrift_def`, `sldsDrift_apply`, `IsCoordMildSolutionOn`,
  `isCoordMildSolutionOn_def`, `isCoordMildSolutionOn_iff`, `IsMildSolutionOn`,
  `isMildSolutionOn_def`, `isMildSolutionOn_iff`, `integrableOn_sldsDrift_of_continuousOn`,
  `isCoordMildSolutionOn_iff_isMildSolutionOn`, `IsGlobalMildSolution`, `isGlobalMildSolution_def`,
  `isGlobalMildSolution_iff`, `isGlobalMildSolution_iff_forall_isMildSolutionOn`.
- **Truncation & a priori radius**: `radialBallClamp`, `continuous_radialBallClamp`,
  `sldsDriftTrunc`, `sldsDriftTrunc_def`, `eq_add_intervalIntegral_sldsDriftTrunc`, `kLip`,
  `continuous_kLip`, `kLip_nonneg`, `norm_sldsDriftTrunc_sub_le`,
  `isCaratheodoryLipschitzOn_sldsDriftTrunc`, `aprioriRadius`, `norm_mildSol_le_aprioriRadius`.
- **Global mild solution, uniqueness & regularity**: `mildSol`, `mildSol_initial`, `mildSol_of_lt`,
  `continuousOn_mildSol`, `mildSol_eq_add_intervalIntegral`, `isMildSolutionOn_mildSol`,
  `isGlobalMildSolution_mildSol`, `isCoordMildSolutionOn_mildSol`,
  `eqOn_mildSol_of_isMildSolutionOn`, `eqOn_mildSol_of_isGlobalMildSolution`,
  `absolutelyContinuousOnInterval_mildSol`, `ae_hasDerivAt_mildSol`,
  `absolutelyContinuousOnInterval_mildSol_coord`, `ae_hasDerivAt_mildSol_coord`.
- **Stability & continuous dependence**: `norm_mildSol_sub_le`, `continuous_mildSol_init_forcing`,
  `continuous_mildSol_init`, `continuous_mildSol_forcing`, `continuous_mildSol_time_init`.

## Source correspondence & errata

- **Section 5.2**: Eqs. `(5.9)`–`(5.10)` and the global
  mild-solution existence, uniqueness, and continuous dependence parts of Proposition 5.1
  (`sldsDrift`, `IsCoordMildSolutionOn`, `IsMildSolutionOn`, `IsGlobalMildSolution`, `mildSol`,
  `isGlobalMildSolution_mildSol`, `norm_mildSol_sub_le`, `continuous_mildSol_init_forcing`).
- **Erratum note**: Measurability, cocycle generation, and the corrected Ornstein–Uhlenbeck
  initial-value conjugation $v_\tau = e^{-z(\omega)} u_\tau$ along $\theta_{-\tau}\omega$ are
  formalized in `Papers/arxiv_1404_0488/LatticeCocycle.lean`.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1404_0488

private noncomputable abbrev ouShift
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) : ℝ :=
  ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω)

private lemma continuous_ouShift (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Continuous (ouShift ω) := ProbabilityTheory.continuous_ergodicOuVar_shift ω

/-! ### 1. Transformed SLDS Drift and Mild Solution Predicates -/

section DriftAndPredicates

variable {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
  (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
  {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
  (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))

/-- Right-hand side drift `G(v, s, θ_s ω)` of the Ornstein–Uhlenbeck transformed non-autonomous
stochastic lattice dynamical system in `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def sldsDrift (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    (v : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  let z := ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω);
  -siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian v) -
    siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) v -
    Real.exp (-z) • nemytskiiLp f hf s (Real.exp z • v) + Real.exp (-z) • g s + z • v

/-- Definitional expansion of `Papers.arxiv_1404_0488.sldsDrift`. -/
theorem sldsDrift_def (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    (v : lp (fun _ : ℤ ↦ ℝ) 2) : sldsDrift hν hlam hf g ω s v =
      let z := ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω);
      -siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian v) -
        siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) v -
        Real.exp (-z) • nemytskiiLp f hf s (Real.exp z • v) + Real.exp (-z) • g s + z • v := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_1404_0488.sldsDrift`. -/
@[simp, grind =]
theorem sldsDrift_apply (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    (v : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) : sldsDrift hν hlam hf g ω s v i =
      let z := ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω);
      -ν i s * discreteLaplacian v i - lam i s * v i -
        Real.exp (-z) * f i (Real.exp z * v i) s + Real.exp (-z) * g s i + z * v i := by
  simp only [sldsDrift_def, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, siteMul_apply,
    nemytskiiLp_apply]; ring

/-- Coordinatewise mild solution predicate on `[τ, b]`. -/
@[expose] def IsCoordMildSolutionOn (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) : Prop :=
  ContinuousOn v (Set.Icc τ b) ∧ ∀ (i : ℤ), ∀ t ∈ Set.Icc τ b,
    IntervalIntegrable (fun s ↦ sldsDrift hν hlam hf g ω s (v s) i) volume τ t ∧
      v t i = v_τ i + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s) i

/-- Definitional expansion of `Papers.arxiv_1404_0488.IsCoordMildSolutionOn`. -/
theorem isCoordMildSolutionOn_def (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsCoordMildSolutionOn hν hlam hf g ω τ b v_τ v = (ContinuousOn v (Set.Icc τ b) ∧
      ∀ (i : ℤ), ∀ t ∈ Set.Icc τ b, IntervalIntegrable (fun s ↦ sldsDrift hν hlam hf g ω s
        (v s) i) volume τ t ∧ v t i = v_τ i + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s) i) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1404_0488.IsCoordMildSolutionOn`. -/
@[simp, grind =]
theorem isCoordMildSolutionOn_iff (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsCoordMildSolutionOn hν hlam hf g ω τ b v_τ v ↔ ContinuousOn v (Set.Icc τ b) ∧
      ∀ (i : ℤ), ∀ t ∈ Set.Icc τ b, IntervalIntegrable (fun s ↦ sldsDrift hν hlam hf g ω s
        (v s) i) volume τ t ∧ v t i = v_τ i + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s) i :=
  Iff.rfl

/-- Bochner integral mild solution predicate on `[τ, b]` in `ℓ²(ℤ, ℝ)`. -/
@[expose] def IsMildSolutionOn (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) : Prop :=
  ContinuousOn v (Set.Icc τ b) ∧
    ∀ t ∈ Set.Icc τ b, v t = v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s)

/-- Definitional expansion of `Papers.arxiv_1404_0488.IsMildSolutionOn`. -/
theorem isMildSolutionOn_def (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsMildSolutionOn hν hlam hf g ω τ b v_τ v = (ContinuousOn v (Set.Icc τ b) ∧
      ∀ t ∈ Set.Icc τ b, v t = v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s)) := rfl

/-- Unfolding characterization of `Papers.arxiv_1404_0488.IsMildSolutionOn`. -/
@[simp, grind =]
theorem isMildSolutionOn_iff (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsMildSolutionOn hν hlam hf g ω τ b v_τ v ↔ ContinuousOn v (Set.Icc τ b) ∧
      ∀ t ∈ Set.Icc τ b, v t = v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s) := Iff.rfl

/-- Global mild solution predicate on `[τ, +∞)` in `ℓ²(ℤ, ℝ)`. -/
@[expose] def IsGlobalMildSolution (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) : Prop :=
  ContinuousOn v (Set.Ici τ) ∧ ∀ t ≥ τ, v t = v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s)

/-- Definitional expansion of `Papers.arxiv_1404_0488.IsGlobalMildSolution`. -/
theorem isGlobalMildSolution_def (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsGlobalMildSolution hν hlam hf g ω τ v_τ v = (ContinuousOn v (Set.Ici τ) ∧
      ∀ t ≥ τ, v t = v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s)) := rfl

/-- Unfolding characterization of `Papers.arxiv_1404_0488.IsGlobalMildSolution`. -/
@[simp, grind =]
theorem isGlobalMildSolution_iff (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsGlobalMildSolution hν hlam hf g ω τ v_τ v ↔ ContinuousOn v (Set.Ici τ) ∧
      ∀ t ≥ τ, v t = v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (v s) := Iff.rfl

/-- A curve `v` is a global mild solution on `[τ, +∞)` iff it is a mild solution on `[τ, b]` for
every `b ≥ τ`. -/
theorem isGlobalMildSolution_iff_forall_isMildSolutionOn
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsGlobalMildSolution hν hlam hf g ω τ v_τ v ↔
      ∀ b ≥ τ, IsMildSolutionOn hν hlam hf g ω τ b v_τ v := by
  refine ⟨fun hv b _ ↦ ⟨hv.1.mono Set.Icc_subset_Ici_self, fun t ht ↦ hv.2 t ht.1⟩,
    fun hb ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ (hb t ht).2 t ⟨ht, le_rfl⟩⟩⟩
  exact ((hb (t + 1) (ht.trans (le_add_of_nonneg_right zero_le_one))).1 t
    ⟨ht, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩

end DriftAndPredicates

/-! ### 2. Radial Clamping, Truncated Drift, and Carathéodory–Lipschitz Theory -/

section ClampingAndSiteMul

private lemma abs_max_sub_max_le (R a b : ℝ) : |max R a - max R b| ≤ |a - b| := by
  rcases le_total R a with hRa | haR <;> rcases le_total R b with hRb | hbR
  · rw [max_eq_right hRa, max_eq_right hRb]
  · rw [max_eq_right hRa, max_eq_left hbR, abs_of_nonneg (by linarith)]
    exact (by linarith : a - R ≤ a - b).trans (le_abs_self _)
  · rw [max_eq_left haR, max_eq_right hRb, abs_of_nonpos (by linarith), neg_sub]
    exact (by linarith : b - R ≤ b - a).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · simp [max_eq_left haR, max_eq_left hbR]

/-- Radial retraction onto the closed ball of radius `R > 0` in `ℓ²(ℤ, ℝ)`. -/
noncomputable def radialBallClamp (R : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  (R / max R ‖u‖) • u

private lemma radialBallClamp_of_norm_le {R : ℝ} (hR : 0 < R) {u : lp (fun _ : ℤ ↦ ℝ) 2}
    (hu : ‖u‖ ≤ R) : radialBallClamp R u = u := by
  simp [radialBallClamp, max_eq_left hu, div_self hR.ne']

private lemma norm_radialBallClamp_le {R : ℝ} (hR : 0 < R) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖radialBallClamp R u‖ ≤ R := by
  have hmax : 0 < max R ‖u‖ := lt_of_lt_of_le hR (le_max_left R ‖u‖)
  rw [radialBallClamp, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmax.le),
    div_mul_eq_mul_div, div_le_iff₀ hmax]
  exact mul_le_mul_of_nonneg_left (le_max_right R ‖u‖) hR.le

private lemma norm_radialBallClamp_sub_le {R : ℝ} (hR : 0 < R) (u w : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖radialBallClamp R u - radialBallClamp R w‖ ≤ 2 * ‖u - w‖ := by
  let m₁ := max R ‖u‖; let m₂ := max R ‖w‖; let c₁ := R / m₁; let c₂ := R / m₂
  have hm₁ : 0 < m₁ := lt_of_lt_of_le hR (le_max_left _ _)
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hR (le_max_left _ _)
  have hc₁_le : c₁ ≤ 1 := (div_le_one hm₁).mpr (le_max_left _ _)
  have hdiff : radialBallClamp R u - radialBallClamp R w = c₁ • (u - w) + (c₁ - c₂) • w := by
    change c₁ • u - c₂ • w = _; rw [smul_sub, sub_smul]; abel
  have hterm1 : ‖c₁ • (u - w)‖ ≤ ‖u - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hm₁.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hc₁_le
  have hterm2 : ‖(c₁ - c₂) • w‖ ≤ ‖u - w‖ := by
    have hcoeff : c₁ - c₂ = R * (m₂ - m₁) / (m₁ * m₂) := by
      dsimp [c₁, c₂]; field_simp [hm₁.ne', hm₂.ne']
    rw [norm_smul, Real.norm_eq_abs, hcoeff, abs_div, abs_mul, abs_of_pos hR,
      abs_of_pos (mul_pos hm₁ hm₂),
      show R * |m₂ - m₁| / (m₁ * m₂) * ‖w‖ = c₁ * (‖w‖ / m₂) * |m₂ - m₁| by dsimp [c₁]; ring]
    have hprod : c₁ * (‖w‖ / m₂) ≤ 1 :=
      (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) hm₂.le) hc₁_le).trans
        ((div_le_one hm₂).mpr (le_max_right _ _))
    exact (mul_le_of_le_one_left (abs_nonneg _) hprod).trans ((abs_max_sub_max_le R ‖w‖ ‖u‖).trans
      (by simpa only [norm_sub_rev] using abs_norm_sub_norm_le w u))
  exact (hdiff ▸ norm_add_le _ _).trans (by linarith)

/-- Continuity of `radialBallClamp R` on `ℓ²(ℤ, ℝ)` for `R > 0`. -/
theorem continuous_radialBallClamp {R : ℝ} (hR : 0 < R) : Continuous (radialBallClamp R) :=
  Continuous.smul (continuous_const.div (continuous_const.max continuous_norm)
    fun u ↦ (lt_of_lt_of_le hR (le_max_left R ‖u‖)).ne') continuous_id

private lemma siteMul_congr_coeff {M : ℝ} (hM : 0 ≤ M) {d₁ d₂ : ℤ → ℝ}
    (hd₁ : ∀ i, |d₁ i| ≤ M) (hd₂ : ∀ i, |d₂ i| ≤ M) (h : ∀ i, d₁ i = d₂ i)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : siteMul d₁ hM hd₁ u = siteMul d₂ hM hd₂ u := by
  ext i; simp [siteMul_apply, h i]

private lemma integrableOn_siteMul_comp {M a b : ℝ} (hM : 0 ≤ M) {c : ℤ → ℝ → ℝ}
    (hc_int : ∀ i, LocallyIntegrable (c i) volume) (hc_bd : ∀ i t, |c i t| ≤ M)
    {u : ℝ → lp (fun _ : ℤ ↦ ℝ) 2} (hu : ContinuousOn u (Set.Icc a b)) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ siteMul (fun i ↦ c i s) hM (fun i ↦ hc_bd i s) (u s))
      (Set.Icc a b) := by
  let F : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2 :=
    fun s w ↦ siteMul (fun i ↦ c i s) hM (fun i ↦ hc_bd i s) w
  have hF : ODE.IsCaratheodoryLipschitzOn F a b (fun _ ↦ M) :=
    ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hM,
      fun x ↦ (aestronglyMeasurable_siteMul (μ := volume) hM
        (fun i ↦ (hc_int i).aestronglyMeasurable) (fun s i ↦ hc_bd i s) x).restrict,
      by have h0 : (fun s ↦ F s 0) = fun _ ↦ 0 := by ext s i; simp [F]
         rw [h0]; exact integrableOn_zero,
      Eventually.of_forall fun s x y ↦ by
        have hsub : F s x - F s y = F s (x - y) := by
          ext i; simp only [F, lp.coeFn_sub, Pi.sub_apply, siteMul_apply]; ring
        rw [hsub]; exact norm_siteMul_apply_le (fun i ↦ c i s) hM (fun i ↦ hc_bd i s) (x - y)⟩
  exact hF.integrableOn_comp hu

end ClampingAndSiteMul

section TruncatedDrift

variable {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
  (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
  {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
  (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))

/-- For any curve `v` that is continuous on `[τ, b]`, the drift `s ↦ sldsDrift ... ω s (v s)`
is Bochner integrable on `Set.Icc τ b`. -/
theorem integrableOn_sldsDrift_of_continuousOn
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) {τ b : ℝ}
    {v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2} (hv : ContinuousOn v (Set.Icc τ b)) :
    IntegrableOn (fun s ↦ sldsDrift hν hlam hf g ω s (v s)) (Set.Icc τ b) := by
  rcases le_or_gt τ b with hτb | hbτ
  · have h_eq : (fun s ↦ sldsDrift hν hlam hf g ω s (v s)) = fun s ↦
        -siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian (v s)) -
          siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) (v s) +
          (-Real.exp (-ouShift ω s) • nemytskiiLp f hf s (Real.exp (ouShift ω s) • v s) +
            Real.exp (-ouShift ω s) • g s + ouShift ω s • v s) := by
      ext s i; simp only [sldsDrift_def, ouShift, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg,
        lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq]
    have hnu := (integrableOn_siteMul_comp hν.max_pos.le hν.locallyIntegrable hν.abs_le
      (discreteLaplacian.continuous.comp_continuousOn hv) hτb).neg
    have hlam_i := integrableOn_siteMul_comp hlam.max_pos.le hlam.locallyIntegrable hlam.abs_le
      hv hτb
    have hz_c : ContinuousOn (ouShift ω) (Set.Icc τ b) := (continuous_ouShift ω).continuousOn
    have hexp_neg := Real.continuous_exp.comp_continuousOn hz_c.neg
    have hnl_c : ContinuousOn (fun s ↦ -Real.exp (-ouShift ω s) • nemytskiiLp f hf s
        (Real.exp (ouShift ω s) • v s) + Real.exp (-ouShift ω s) • g s + ouShift ω s • v s)
        (Set.Icc τ b) := ((hexp_neg.neg.smul ((continuous_nemytskiiLp_uncurry hf).comp_continuousOn
      (continuousOn_id.prodMk ((Real.continuous_exp.comp_continuousOn hz_c).smul hv)))).add
      (hexp_neg.smul g.continuous.continuousOn)).add (hz_c.smul hv)
    exact (hnu.sub hlam_i).add hnl_c.integrableOn_Icc
  · rw [Set.Icc_eq_empty (not_le.mpr hbτ)]; exact integrableOn_empty

/-- Equivalence between coordinatewise mild solutions (`IsCoordMildSolutionOn`) and Bochner
integral mild solutions (`IsMildSolutionOn`) on `[τ, b]`. -/
theorem isCoordMildSolutionOn_iff_isMildSolutionOn
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (τ b : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2) :
    IsCoordMildSolutionOn hν hlam hf g ω τ b v_τ v ↔
      IsMildSolutionOn hν hlam hf g ω τ b v_τ v := by
  refine ⟨fun ⟨hv_cont, hcoord⟩ ↦ ⟨hv_cont, fun t ht ↦ ?_⟩,
    fun ⟨hv_cont, hboch⟩ ↦ ⟨hv_cont, fun i t ht ↦ ?_⟩⟩
  · have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_sldsDrift_of_continuousOn hν hlam hf g ω hv_cont).mono_set
        (Set.Icc_subset_Icc_right ht.2))
    ext i; rw [lp.coeFn_add, Pi.add_apply]
    have hcomm := (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).intervalIntegral_comp_comm hint_t
    simp only [lp.evalCLM_apply] at hcomm; rw [← hcomm]; exact (hcoord i t ht).2
  · have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_sldsDrift_of_continuousOn hν hlam hf g ω hv_cont).mono_set
        (Set.Icc_subset_Icc_right ht.2))
    let L := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i
    have hcomm := L.intervalIntegral_comp_comm hint_t; simp only [L, lp.evalCLM_apply] at hcomm
    exact ⟨⟨L.integrable_comp hint_t.1, L.integrable_comp hint_t.2⟩, by
      simpa only [lp.coeFn_add, Pi.add_apply, hcomm] using
        congr_arg (fun w : lp (fun _ : ℤ ↦ ℝ) 2 ↦ w i) (hboch t ht)⟩

/-- Radially truncated SLDS drift field obtained by clamping the nonlinear argument to `‖v‖ ≤ R`. -/
@[expose] noncomputable def sldsDriftTrunc (R : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    (v : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  let z := ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω);
  -siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian v) -
    siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) v -
    Real.exp (-z) • nemytskiiLp f hf s (Real.exp z • radialBallClamp R v) +
    Real.exp (-z) • g s + z • v

/-- Definitional expansion of `Papers.arxiv_1404_0488.sldsDriftTrunc`. -/
theorem sldsDriftTrunc_def (R : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    (v : lp (fun _ : ℤ ↦ ℝ) 2) : sldsDriftTrunc hν hlam hf g R ω s v =
      let z := ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω);
      -siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian v) -
        siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) v -
        Real.exp (-z) • nemytskiiLp f hf s (Real.exp z • radialBallClamp R v) +
        Real.exp (-z) • g s + z • v := rfl

private lemma sldsDriftTrunc_eq_sldsDrift_of_norm_le {R : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    {v : lp (fun _ : ℤ ↦ ℝ) 2} (hv : ‖v‖ ≤ R) :
    sldsDriftTrunc hν hlam hf g R ω s v = sldsDrift hν hlam hf g ω s v := by
  simp [sldsDriftTrunc, sldsDrift_def, radialBallClamp_of_norm_le hR hv]

/-- A mild solution bounded in norm by `R` on `[τ, b]` solves the truncated integral equation. -/
theorem eq_add_intervalIntegral_sldsDriftTrunc {R τ b : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) {v_τ : lp (fun _ : ℤ ↦ ℝ) 2}
    {v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2} (hsol : IsMildSolutionOn hν hlam hf g ω τ b v_τ v)
    (hbd : ∀ s ∈ Set.Icc τ b, ‖v s‖ ≤ R) :
    ∀ t ∈ Set.Icc τ b, v t = v_τ + ∫ s in τ..t, sldsDriftTrunc hν hlam hf g R ω s (v s) :=
  fun t ht ↦ by
    rw [hsol.2 t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact (sldsDriftTrunc_eq_sldsDrift_of_norm_le hν hlam hf g hR ω s
      (hbd s ⟨hs.1, hs.2.trans ht.2⟩)).symm

/-- Local Lipschitz modulus `kLip νMax lamMax ζ R ω s` for `sldsDriftTrunc`. -/
noncomputable def kLip (νMax lamMax : ℝ) (ζ : ℝ → ℝ → ℝ)
    (R : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) : ℝ :=
  4 * νMax + lamMax + 2 * ζ (Real.exp (ouShift ω s) * R) s + |ouShift ω s|

/-- Continuity of the local Lipschitz modulus `kLip νMax lamMax ζ R ω`. -/
theorem continuous_kLip {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ}
    {ζ : ℝ → ℝ → ℝ} {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (νMax lamMax : ℝ) {R : ℝ} (hR : 0 < R) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Continuous (kLip νMax lamMax ζ R ω) := by
  have hz := continuous_ouShift ω
  have hζ : Continuous (fun s : ℝ ↦ ζ (Real.exp (ouShift ω s) * R) s) := continuousOn_univ.mp <|
    ContinuousOn.comp hf.zeta_continuousOn ((Real.continuous_exp.comp hz |>.mul
      continuous_const).prodMk continuous_id).continuousOn fun s _ ↦ mul_pos (Real.exp_pos _) hR
  exact ((continuous_const.add continuous_const).add (continuous_const.mul hζ)).add hz.abs

/-- Nonnegativity of the local Lipschitz modulus `kLip`. -/
theorem kLip_nonneg {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    {R : ℝ} (hR : 0 < R) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) :
    0 ≤ kLip νMax lamMax ζ R ω s := by
  have h1 : 0 ≤ νMax := hν.max_pos.le; have h2 : 0 ≤ lamMax := hlam.max_pos.le
  have h3 : 0 < ζ (Real.exp (ouShift ω s) * R) s := hf.zeta_pos (mul_pos (Real.exp_pos _) hR) s
  dsimp [kLip]; positivity

/-- Lipschitz bound for `sldsDriftTrunc` with modulus `kLip`. -/
theorem norm_sldsDriftTrunc_sub_le {R : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) (u w : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖sldsDriftTrunc hν hlam hf g R ω s u - sldsDriftTrunc hν hlam hf g R ω s w‖ ≤
      kLip νMax lamMax ζ R ω s * ‖u - w‖ := by
  let z := ouShift ω s
  let t₁ := siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s)
    (discreteLaplacian (u - w))
  let t₂ := siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) (u - w)
  let t₃ := Real.exp (-z) • (nemytskiiLp f hf s (Real.exp z • radialBallClamp R u) -
    nemytskiiLp f hf s (Real.exp z • radialBallClamp R w))
  let t₄ := z • (u - w)
  have hdiff : sldsDriftTrunc hν hlam hf g R ω s u - sldsDriftTrunc hν hlam hf g R ω s w =
      -t₁ - t₂ - t₃ + t₄ := by
    ext i; simp only [sldsDriftTrunc, t₁, t₂, t₃, t₄, siteMul_apply, discreteLaplacian_apply,
      nemytskiiLp_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ht₁ : ‖t₁‖ ≤ 4 * νMax * ‖u - w‖ := (norm_siteMul_apply_le _ hν.max_pos.le _ _).trans (by
    have hlap := (discreteLaplacian.le_opNorm (u - w)).trans
      (mul_le_mul_of_nonneg_right norm_discreteLaplacian_le (norm_nonneg _))
    nlinarith [hν.max_pos])
  have ht₂ : ‖t₂‖ ≤ lamMax * ‖u - w‖ := norm_siteMul_apply_le _ hlam.max_pos.le _ _
  have ht₃ : ‖t₃‖ ≤ 2 * ζ (Real.exp z * R) s * ‖u - w‖ := by
    have hbd (x : lp (fun _ : ℤ ↦ ℝ) 2) :
        ‖Real.exp z • radialBallClamp R x‖ ≤ Real.exp z * R := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos z).le]
      exact mul_le_mul_of_nonneg_left (norm_radialBallClamp_le hR x) (Real.exp_pos z).le
    have hnl := norm_nemytskiiLp_sub_le hf (mul_pos (Real.exp_pos z) hR) s (hbd u) (hbd w)
    have hζ_nn := (hf.zeta_pos (mul_pos (Real.exp_pos z) hR) s).le
    rw [show t₃ = Real.exp (-z) • (nemytskiiLp f hf s (Real.exp z • radialBallClamp R u) -
        nemytskiiLp f hf s (Real.exp z • radialBallClamp R w)) from rfl,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos (-z)).le]
    calc Real.exp (-z) * ‖nemytskiiLp f hf s (Real.exp z • radialBallClamp R u) -
          nemytskiiLp f hf s (Real.exp z • radialBallClamp R w)‖
      _ ≤ Real.exp (-z) * (ζ (Real.exp z * R) s * (Real.exp z *
            ‖radialBallClamp R u - radialBallClamp R w‖)) := mul_le_mul_of_nonneg_left
          (hnl.trans_eq (by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos z).le]))
          (Real.exp_pos (-z)).le
      _ = (Real.exp (-z) * Real.exp z) *
            (ζ (Real.exp z * R) s * ‖radialBallClamp R u - radialBallClamp R w‖) := by ring
      _ ≤ 2 * ζ (Real.exp z * R) s * ‖u - w‖ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          nlinarith [norm_radialBallClamp_sub_le hR u w, hζ_nn]
  have ht₄ : ‖t₄‖ ≤ |z| * ‖u - w‖ := by
    rw [show t₄ = z • (u - w) from rfl, norm_smul, Real.norm_eq_abs]
  have hnorm_sum : ‖-t₁ - t₂ - t₃ + t₄‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ + ‖t₄‖ := by
    have h1 := norm_add_le (-t₁ - t₂ - t₃) t₄; have h2 := norm_sub_le (-t₁ - t₂) t₃
    have h3 := norm_sub_le (-t₁) t₂; rw [norm_neg] at h3; linarith
  rw [hdiff]; exact hnorm_sum.trans (by dsimp [kLip, z]; nlinarith)

/-- Carathéodory–Lipschitz structure of `sldsDriftTrunc` on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_sldsDriftTrunc {R a b : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (sldsDriftTrunc hν hlam hf g R ω) a b
      (kLip νMax lamMax ζ R ω) := by
  refine ⟨hab, (continuous_kLip hf νMax lamMax hR ω).integrableOn_Icc,
    Eventually.of_forall (kLip_nonneg hν hlam hf hR ω), fun x ↦ ?_, ?_,
    Eventually.of_forall fun s u w ↦ norm_sldsDriftTrunc_sub_le hν hlam hf g hR ω s u w⟩
  · have h_eq : (fun s ↦ sldsDriftTrunc hν hlam hf g R ω s x) = fun s ↦
        (-siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian x) -
          siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) x) +
        (-Real.exp (-ouShift ω s) • nemytskiiLp f hf s
          (Real.exp (ouShift ω s) • radialBallClamp R x) +
          Real.exp (-ouShift ω s) • g s + ouShift ω s • x) := by
      ext s i; simp only [sldsDriftTrunc, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq]
    have hnu : AEStronglyMeasurable (fun s ↦ -siteMul (fun i ↦ ν i s) hν.max_pos.le
        (fun i ↦ hν.abs_le i s) (discreteLaplacian x)) (volume.restrict (Set.Icc a b)) :=
      (aestronglyMeasurable_siteMul (μ := volume) hν.max_pos.le (fun i ↦
        (hν.locallyIntegrable i).aestronglyMeasurable) (fun s i ↦ hν.abs_le i s)
        (discreteLaplacian x)).restrict.neg
    have hlam_m : AEStronglyMeasurable (fun s ↦ siteMul (fun i ↦ lam i s) hlam.max_pos.le
        (fun i ↦ hlam.abs_le i s) x) (volume.restrict (Set.Icc a b)) :=
      (aestronglyMeasurable_siteMul (μ := volume) hlam.max_pos.le (fun i ↦
        (hlam.locallyIntegrable i).aestronglyMeasurable) (fun s i ↦ hlam.abs_le i s) x).restrict
    have hz := continuous_ouShift ω; have hexp_neg := Real.continuous_exp.comp hz.neg
    have hnl_c : Continuous (fun s : ℝ ↦
        -Real.exp (-ouShift ω s) • nemytskiiLp f hf s
          (Real.exp (ouShift ω s) • radialBallClamp R x) +
        Real.exp (-ouShift ω s) • g s + ouShift ω s • x) :=
      ((hexp_neg.neg.smul ((continuous_nemytskiiLp_uncurry hf).comp (continuous_id.prodMk
        ((Real.continuous_exp.comp hz).smul continuous_const)))).add
        (hexp_neg.smul g.continuous)).add (hz.smul continuous_const)
    exact (hnu.sub hlam_m).add hnl_c.aestronglyMeasurable
  · rw [show (fun s ↦ sldsDriftTrunc hν hlam hf g R ω s 0) = fun s ↦ Real.exp (-ouShift ω s) •
        g s by ext s i; simp [sldsDriftTrunc, radialBallClamp]]
    exact ((Real.continuous_exp.comp (continuous_ouShift ω).neg).smul g.continuous).integrableOn_Icc

end TruncatedDrift

/-! ### 3. A Priori Energy Bound, Global Existence, and Uniqueness -/

section APrioriAndExistence

variable {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
  (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
  {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
  (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))

private noncomputable def aprioriWeight (νMax β : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) : ℝ :=
  8 * νMax + 2 * β + 1 + 2 * |ouShift ω s|

private lemma continuous_aprioriWeight (νMax β : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) : Continuous (aprioriWeight νMax β ω) :=
  continuous_const.add (continuous_const.mul (continuous_ouShift ω).abs)

private lemma aprioriWeight_nonneg {ν₀ νMax : ℝ} {ν : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)}
    {β : ℝ} {ζ : ℝ → ℝ → ℝ} {f : ℤ → ℝ → ℝ → ℝ}
    (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) :
    0 ≤ aprioriWeight νMax β ω s := by
  have h1 : 0 ≤ νMax := hν.max_pos.le; have h2 : 0 ≤ β := hf.beta_nonneg
  dsimp [aprioriWeight]; positivity

/-- A priori energy radius `R(ω, a, b, r_v, r_g)` bounding `‖mildSol ... s‖` on `[a, b]`. -/
noncomputable def aprioriRadius (νMax β : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (a b r_v r_g : ℝ) : ℝ :=
  Real.sqrt ((r_v ^ 2 + ∫ s in a..b, Real.exp (-2 * ouShift ω s) * r_g ^ 2) *
    Real.exp (∫ s in a..b, aprioriWeight νMax β ω s)) + 1

private lemma aprioriRadius_pos (νMax β : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (a b r_v r_g : ℝ) : 0 < aprioriRadius νMax β ω a b r_v r_g := by
  dsimp [aprioriRadius]; positivity

private lemma aprioriRadius_mono {ν₀ νMax : ℝ} {ν : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)}
    {β : ℝ} {ζ : ℝ → ℝ → ℝ} {f : ℤ → ℝ → ℝ → ℝ}
    (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {a b₁ b₂ r_v₁ r_v₂ r_g₁ r_g₂ : ℝ} (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hrv : 0 ≤ r_v₁) (hrv_le : r_v₁ ≤ r_v₂) (hrg : 0 ≤ r_g₁) (hrg_le : r_g₁ ≤ r_g₂) :
    aprioriRadius νMax β ω a b₁ r_v₁ r_g₁ ≤ aprioriRadius νMax β ω a b₂ r_v₂ r_g₂ := by
  have hfor_cont (r : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (-2 * ouShift ω s) * r ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_ouShift ω))).mul continuous_const
  have h_for_le := (intervalIntegral.integral_mono_on hab₁
      ((hfor_cont r_g₁).intervalIntegrable a b₁) ((hfor_cont r_g₂).intervalIntegrable a b₁)
      fun s _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrg hrg_le 2)
        (Real.exp_pos _).le).trans (intervalIntegral.integral_mono_interval (μ := volume) le_rfl
      hab₁ hb₁₂ (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ((hfor_cont r_g₂).intervalIntegrable a b₂))
  have hw_le := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hab₁ hb₁₂
    (Eventually.of_forall (aprioriWeight_nonneg hν hf ω))
    ((continuous_aprioriWeight νMax β ω).intervalIntegrable a b₂)
  have hfor_nn : 0 ≤ ∫ s in a..b₁, Real.exp (-2 * ouShift ω s) * r_g₁ ^ 2 :=
    intervalIntegral.integral_nonneg hab₁ fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hfor_nn2 : 0 ≤ r_v₂ ^ 2 + ∫ s in a..b₂, Real.exp (-2 * ouShift ω s) * r_g₂ ^ 2 :=
    add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg (hab₁.trans hb₁₂)
      fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hr_sq : r_v₁ ^ 2 ≤ r_v₂ ^ 2 := pow_le_pow_left₀ hrv hrv_le 2
  have hexp_le := Real.exp_le_exp.mpr hw_le
  dsimp [aprioriRadius]; gcongr

private lemma summable_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) : Summable fun i : ℤ ↦ (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2

private lemma norm_sq_eq_tsum_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' i : ℤ, (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u

private lemma two_mul_inner_sldsDriftTrunc_le {R : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    2 * ⟪u, sldsDriftTrunc hν hlam hf g R ω s u⟫_ℝ ≤
      aprioriWeight νMax β ω s * ‖u‖ ^ 2 + Real.exp (-2 * ouShift ω s) * ‖g‖ ^ 2 := by
  let z := ouShift ω s
  let t₁ := siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian u)
  let t₂ := siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) u
  let t₃ := nemytskiiLp f hf s (Real.exp z • radialBallClamp R u)
  have hinner_eq : ⟪u, sldsDriftTrunc hν hlam hf g R ω s u⟫_ℝ =
      -⟪u, t₁⟫_ℝ - ⟪u, t₂⟫_ℝ - Real.exp (-z) * ⟪u, t₃⟫_ℝ +
        Real.exp (-z) * ⟪u, g s⟫_ℝ + z * ⟪u, u⟫_ℝ := by
    change ⟪u, -t₁ - t₂ - Real.exp (-z) • t₃ + Real.exp (-z) • g s + z • u⟫_ℝ = _
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
  have h1 : -⟪u, t₁⟫_ℝ ≤ 4 * νMax * ‖u‖ ^ 2 := by
    have ha := (neg_le_abs ⟪u, t₁⟫_ℝ).trans (abs_real_inner_le_norm u t₁)
    have hlap := (discreteLaplacian.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right norm_discreteLaplacian_le (norm_nonneg u))
    have h1' := norm_siteMul_apply_le (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s)
      (discreteLaplacian u)
    have hb : ‖t₁‖ ≤ 4 * νMax * ‖u‖ := by nlinarith [hν.max_pos, hlap, h1']
    exact ha.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg u)).trans_eq (by ring))
  have h2 : 0 ≤ ⟪u, t₂⟫_ℝ := by
    rw [lp.inner_eq_tsum]; refine tsum_nonneg fun i ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]; simp only [t₂, siteMul_apply]
    nlinarith [(hlam.pos).le.trans (hlam.lower_le i s), sq_nonneg (u i)]
  have h3 : -(Real.exp (-z) * ⟪u, t₃⟫_ℝ) ≤ β * ‖u‖ ^ 2 := by
    let c : ℝ := R / max R ‖u‖
    have hc_pos : 0 < c := div_pos hR (lt_of_lt_of_le hR (le_max_left R ‖u‖))
    have hc_le : c ≤ 1 := (div_le_one (lt_of_lt_of_le hR (le_max_left R ‖u‖))).mpr (le_max_left _ _)
    have hle_coord (i : ℤ) : -(Real.exp (-z) * ⟪u i, t₃ i⟫_ℝ) ≤ β * (u i) ^ 2 := by
      have hcoord : ⟪u i, t₃ i⟫_ℝ = u i * f i (c * (Real.exp z * u i)) s := by
        rw [RCLike.inner_apply, conj_trivial, show t₃ i = f i (c * (Real.exp z * u i)) s by
          simp only [t₃, nemytskiiLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            radialBallClamp]
          congr 1; ring, mul_comm]
      have hdiss := hf.neg_beta_mul_sq_le_mul i (c * (Real.exp z * u i)) s
      have hdiv : -((Real.exp z * u i) * f i (c * (Real.exp z * u i)) s) ≤
          β * (Real.exp z * u i) ^ 2 := by
        have hmul : c * (-((Real.exp z * u i) * f i (c * (Real.exp z * u i)) s)) ≤
            c * (β * c * (Real.exp z * u i) ^ 2) := by
          linarith [show c * (β * c * (Real.exp z * u i) ^ 2) =
              β * (c * (Real.exp z * u i)) ^ 2 by ring,
            show c * (-((Real.exp z * u i) * f i (c * (Real.exp z * u i)) s)) =
              -(c * (Real.exp z * u i) * f i (c * (Real.exp z * u i)) s) by ring]
        have h1' := (mul_le_mul_iff_right₀ hc_pos).mp hmul
        have h2' := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc_le hf.beta_nonneg) (sq_nonneg (Real.exp z * u i))
        linarith
      have hexp_mul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-2 * z)).le
      have hlhs : Real.exp (-2 * z) * (-((Real.exp z * u i) * f i (c * (Real.exp z * u i)) s)) =
          -(Real.exp (-z) * ⟪u i, t₃ i⟫_ℝ) := by
        rw [hcoord, show Real.exp (-2 * z) * (-((Real.exp z * u i) *
          f i (c * (Real.exp z * u i)) s)) = -((Real.exp (-2 * z) * Real.exp z) *
          (u i * f i (c * (Real.exp z * u i)) s)) by ring, ← Real.exp_add]; congr 3; ring
      have hrhs : Real.exp (-2 * z) * (β * (Real.exp z * u i) ^ 2) = β * (u i) ^ 2 := by
        rw [show Real.exp (-2 * z) * (β * (Real.exp z * u i) ^ 2) = β * (Real.exp (-2 * z) *
          (Real.exp z * Real.exp z)) * (u i) ^ 2 by ring, ← Real.exp_add, ← Real.exp_add,
          show -2 * z + (z + z) = 0 by ring, Real.exp_zero, mul_one]
      linarith
    rw [lp.inner_eq_tsum, ← tsum_mul_left, ← tsum_neg, norm_sq_eq_tsum_sq_of_lp, ← tsum_mul_left]
    exact ((lp.summable_inner u t₃).mul_left (Real.exp (-z))).neg.tsum_le_tsum hle_coord
      ((summable_sq_of_lp u).mul_left β)
  have h4 : Real.exp (-z) * ⟪u, g s⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * Real.exp (-2 * z) * ‖g‖ ^ 2 := by
    have hin := (le_abs_self _).trans ((abs_real_inner_le_norm u (g s)).trans
      (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm g s) (norm_nonneg u)))
    have hmul : Real.exp (-z) * ⟪u, g s⟫_ℝ ≤ ‖u‖ * (Real.exp (-z) * ‖g‖) :=
      (mul_le_mul_of_nonneg_left hin (Real.exp_pos (-z)).le).trans_eq (by ring)
    have hsq := two_mul_le_add_sq ‖u‖ (Real.exp (-z) * ‖g‖)
    have hexp2 : (Real.exp (-z)) ^ 2 = Real.exp (-2 * z) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    nlinarith [hexp2]
  have h5 : z * ⟪u, u⟫_ℝ ≤ |z| * ‖u‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]; exact mul_le_mul_of_nonneg_right (le_abs_self z) (sq_nonneg _)
  rw [hinner_eq]; dsimp [aprioriWeight, z]; linarith

private lemma norm_le_aprioriRadius_of_eq_add_intervalIntegral {R a b : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (hab : a ≤ b)
    {v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2} (hv_cont : ContinuousOn v (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b, v t = v a + ∫ s in a..t, sldsDriftTrunc hν hlam hf g R ω s (v s))
    {r_v r_g : ℝ} (hrv : ‖v a‖ ≤ r_v) (hrg : ‖g‖ ≤ r_g) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖v t‖ ≤ aprioriRadius νMax β ω a b r_v r_g - 1 := by
  have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hab
  have h_ac_deriv : AbsolutelyContinuousOnInterval v a b ∧ ∀ᵐ s ∂volume.restrict (Set.Icc a b),
      HasDerivAt v (sldsDriftTrunc hν hlam hf g R ω s (v s)) s :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (hCar.integrableOn_comp hv_cont)).mpr hsol
  have h_ac_sq := AbsolutelyContinuousOnInterval.comp_of_contDiffAt h_ac_deriv.1
    (φ := fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
  let C : ℝ := r_v ^ 2 + ∫ s in a..b, Real.exp (-2 * ouShift ω s) * r_g ^ 2
  have hfor_cont : Continuous (fun s : ℝ ↦ Real.exp (-2 * ouShift ω s) * r_g ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_ouShift ω))).mul continuous_const
  have h_gronwall_hyp : ∀ r ∈ Set.Icc a b,
      ‖v r‖ ^ 2 ≤ C + ∫ s in a..r, aprioriWeight νMax β ω s * ‖v s‖ ^ 2 := by
    intro r hr
    have h_ac_r : AbsolutelyContinuousOnInterval (fun s ↦ ‖v s‖ ^ 2) a r :=
      AbsolutelyContinuousOnInterval.mono h_ac_sq
        (by rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hr.2)
    have hftc : ‖v r‖ ^ 2 - ‖v a‖ ^ 2 = ∫ s in a..r, deriv (fun u ↦ ‖v u‖ ^ 2) s :=
      (AbsolutelyContinuousOnInterval.integral_deriv_eq_sub h_ac_r).symm
    have h_w_int : IntervalIntegrable (fun s ↦ aprioriWeight νMax β ω s * ‖v s‖ ^ 2) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (((continuous_aprioriWeight νMax β
        ω).continuousOn.mul (hv_cont.norm.pow 2)).integrableOn_Icc.mono_set
          (Set.Icc_subset_Icc_right hr.2))
    have h_ae_le : ∀ᵐ s ∂volume.restrict (Set.Icc a r), deriv (fun u ↦ ‖v u‖ ^ 2) s ≤
        aprioriWeight νMax β ω s * ‖v s‖ ^ 2 + Real.exp (-2 * ouShift ω s) * r_g ^ 2 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h_ac_deriv.2] with s hs_der hs_Icc
      rw [(hs_der ⟨hs_Icc.1, hs_Icc.2.trans hr.2⟩).norm_sq.deriv]
      have h2 := two_mul_inner_sldsDriftTrunc_le hν hlam hf g hR ω s (v s)
      have hgg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hrg 2)
        (Real.exp_pos (-2 * ouShift ω s)).le
      linarith
    have hmono := intervalIntegral.integral_mono_ae_restrict hr.1
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv h_ac_r)
      (h_w_int.add (hfor_cont.intervalIntegrable a r (μ := volume))) h_ae_le
    have hsplit := intervalIntegral.integral_add (μ := volume) h_w_int
      (hfor_cont.intervalIntegrable a r (μ := volume))
    have hfor_mono := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hr.1 hr.2
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (hfor_cont.intervalIntegrable a b)
    calc ‖v r‖ ^ 2
      _ = ‖v a‖ ^ 2 + ∫ s in a..r, deriv (fun u ↦ ‖v u‖ ^ 2) s := by linarith [hftc]
      _ ≤ r_v ^ 2 + ∫ s in a..r, (aprioriWeight νMax β ω s * ‖v s‖ ^ 2 +
            Real.exp (-2 * ouShift ω s) * r_g ^ 2) :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hrv 2) hmono
      _ = r_v ^ 2 + (∫ s in a..r, aprioriWeight νMax β ω s * ‖v s‖ ^ 2) +
            ∫ s in a..r, Real.exp (-2 * ouShift ω s) * r_g ^ 2 := by rw [hsplit]; ring
      _ ≤ C + ∫ s in a..r, aprioriWeight νMax β ω s * ‖v s‖ ^ 2 := by
          dsimp [C]; linarith [hfor_mono]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (hv_cont.norm.pow 2)
    (continuous_aprioriWeight νMax β ω).integrableOn_Icc
    (Eventually.of_forall (aprioriWeight_nonneg hν hf ω)) h_gronwall_hyp t ht
  have hC_nn : 0 ≤ C := add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hab
    fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hw_mono := intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
    (Eventually.of_forall (aprioriWeight_nonneg hν hf ω))
    ((continuous_aprioriWeight νMax β ω).intervalIntegrable a b)
  have hsq_le : ‖v t‖ ^ 2 ≤ C * Real.exp (∫ s in a..b, aprioriWeight νMax β ω s) :=
    hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_mono) hC_nn)
  exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)).trans_eq
    (by dsimp [aprioriRadius]; ring)

private noncomputable def mildSolOn (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ b : ℝ) (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 :=
  (isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g
    (aprioriRadius_pos νMax β ω τ b ‖v_τ‖ ‖g‖) ω hτb).forwardSol v_τ

private lemma isMildSolutionOn_mildSolOn (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ b : ℝ) (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    IsMildSolutionOn hν hlam hf g ω τ b v_τ (mildSolOn hν hlam hf g ω τ b hτb v_τ) := by
  let R := aprioriRadius νMax β ω τ b ‖v_τ‖ ‖g‖
  have hR : 0 < R := aprioriRadius_pos νMax β ω τ b ‖v_τ‖ ‖g‖
  have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hτb
  have hcont := hCar.continuousOn_forwardSol v_τ
  have hnorm_le : ∀ s ∈ Set.Icc τ b, ‖mildSolOn hν hlam hf g ω τ b hτb v_τ s‖ ≤ R := fun s hs ↦
    (norm_le_aprioriRadius_of_eq_add_intervalIntegral hν hlam hf g hR ω hτb hcont (fun t ht ↦ by
      change hCar.forwardSol v_τ t = _; rw [hCar.forwardSol_initial]
      exact hCar.forwardSol_eq_add_intervalIntegral v_τ t ht)
      (by change ‖hCar.forwardSol v_τ τ‖ ≤ _; rw [hCar.forwardSol_initial]) le_rfl hs).trans
      (by linarith)
  refine ⟨hcont, fun t ht ↦ ?_⟩
  change hCar.forwardSol v_τ t = _; rw [hCar.forwardSol_eq_add_intervalIntegral v_τ t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  exact sldsDriftTrunc_eq_sldsDrift_of_norm_le hν hlam hf g hR ω s
    (hnorm_le s ⟨hs.1, hs.2.trans ht.2⟩)

/-- Unique global mild solution `v(t, τ; ω, v_τ, g)` in `ℓ²(ℤ, ℝ)` for `t ≥ τ` (extended by
`v_τ` for `t < τ`). -/
noncomputable def mildSol (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (t : ℝ) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  if ht : τ ≤ t then mildSolOn hν hlam hf g ω τ t ht v_τ t else v_τ

/-- Value of `mildSol` at times `t < τ`. -/
theorem mildSol_of_lt (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) {t : ℝ} (ht : t < τ) :
    mildSol hν hlam hf τ ω v_τ g t = v_τ := by simp [mildSol, not_le.mpr ht]

/-- Initial condition `mildSol ... τ ω v_τ g τ = v_τ`. -/
@[simp, grind =]
theorem mildSol_initial (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) : mildSol hν hlam hf τ ω v_τ g τ = v_τ := by
  simp only [mildSol, le_rfl, ↓reduceDIte, mildSolOn]
  exact ODE.IsCaratheodoryLipschitzOn.forwardSol_initial _ _

private lemma eqOn_of_isMildSolutionOn_aux {ω : ProbabilityTheory.ErgodicTemperedWienerPath}
    {τ b : ℝ} {v_τ : lp (fun _ : ℤ ↦ ℝ) 2} {v₁ v₂ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2}
    (hv₁ : IsMildSolutionOn hν hlam hf g ω τ b v_τ v₁)
    (hv₂ : IsMildSolutionOn hν hlam hf g ω τ b v_τ v₂) : Set.EqOn v₁ v₂ (Set.Icc τ b) := by
  rcases le_or_gt τ b with hτb | hbτ
  · obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hv₁.1
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv₂.1
    let R : ℝ := max (max M₁ M₂) 0 + 1
    have hR : 0 < R := by dsimp [R]; linarith [le_max_right (max M₁ M₂) 0]
    have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hτb
    have heq₁ := hCar.eqOn_forwardSol_of_eq_add_intervalIntegral hv₁.1
      (eq_add_intervalIntegral_sldsDriftTrunc hν hlam hf g hR ω hv₁ fun s hs ↦
        (hM₁ s hs).trans ((le_max_left _ _).trans ((le_max_left _ 0).trans
          (by dsimp [R]; linarith))))
    have heq₂ := hCar.eqOn_forwardSol_of_eq_add_intervalIntegral hv₂.1
      (eq_add_intervalIntegral_sldsDriftTrunc hν hlam hf g hR ω hv₂ fun s hs ↦
        (hM₂ s hs).trans ((le_max_right _ _).trans ((le_max_left _ 0).trans
          (by dsimp [R]; linarith))))
    exact fun t ht ↦ (heq₁ ht).trans (heq₂ ht).symm
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr hbτ)

private lemma eqOn_mildSol_mildSolOn (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {τ b : ℝ} (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Set.EqOn (mildSol hν hlam hf τ ω v_τ g) (mildSolOn hν hlam hf g ω τ b hτb v_τ)
      (Set.Icc τ b) := fun t ht ↦ by
  simp only [mildSol, ht.1, ↓reduceDIte]
  have hsol_b := isMildSolutionOn_mildSolOn hν hlam hf g ω τ b hτb v_τ
  exact eqOn_of_isMildSolutionOn_aux hν hlam hf g
    (isMildSolutionOn_mildSolOn hν hlam hf g ω τ t ht.1 v_τ)
    ⟨hsol_b.1.mono (Set.Icc_subset_Icc_right ht.2), fun r hr ↦ hsol_b.2 r ⟨hr.1, hr.2.trans ht.2⟩⟩
    ⟨ht.1, le_rfl⟩

/-- `mildSol` satisfies `IsMildSolutionOn` on `[τ, b]` for every `b : ℝ`. -/
theorem isMildSolutionOn_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ b : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    IsMildSolutionOn hν hlam hf g ω τ b v_τ (mildSol hν hlam hf τ ω v_τ g) := by
  rcases le_or_gt τ b with hτb | hbτ
  · have hsol := isMildSolutionOn_mildSolOn hν hlam hf g ω τ b hτb v_τ
    have heq := eqOn_mildSol_mildSolOn hν hlam hf g ω hτb v_τ
    refine ⟨hsol.1.congr heq, fun t ht ↦ ?_⟩
    rw [heq ht, hsol.2 t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs; rw [heq ⟨hs.1, hs.2.trans ht.2⟩]
  · refine ⟨by rw [Set.Icc_eq_empty (not_le.mpr hbτ)]; exact continuousOn_empty _,
      fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hbτ)⟩

/-- `mildSol` is a global mild solution on `[τ, +∞)`. -/
theorem isGlobalMildSolution_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    IsGlobalMildSolution hν hlam hf g ω τ v_τ (mildSol hν hlam hf τ ω v_τ g) :=
  (isGlobalMildSolution_iff_forall_isMildSolutionOn hν hlam hf g ω τ v_τ _).mpr
    fun b _ ↦ isMildSolutionOn_mildSol hν hlam hf g ω τ b v_τ

/-- `mildSol` is continuous on `[τ, +∞)`. -/
theorem continuousOn_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    ContinuousOn (mildSol hν hlam hf τ ω v_τ g) (Set.Ici τ) :=
  (isGlobalMildSolution_mildSol hν hlam hf g ω τ v_τ).1

/-- Integral equation satisfied by `mildSol` for all `t ≥ τ`. -/
theorem mildSol_eq_add_intervalIntegral (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) {t : ℝ} (ht : τ ≤ t) :
    mildSol hν hlam hf τ ω v_τ g t =
      v_τ + ∫ s in τ..t, sldsDrift hν hlam hf g ω s (mildSol hν hlam hf τ ω v_τ g s) :=
  (isGlobalMildSolution_mildSol hν hlam hf g ω τ v_τ).2 t ht

/-- `mildSol` satisfies `IsCoordMildSolutionOn` on `[τ, b]` for every `b : ℝ`. -/
theorem isCoordMildSolutionOn_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (τ b : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    IsCoordMildSolutionOn hν hlam hf g ω τ b v_τ (mildSol hν hlam hf τ ω v_τ g) :=
  (isCoordMildSolutionOn_iff_isMildSolutionOn hν hlam hf g ω τ b v_τ _).mpr
    (isMildSolutionOn_mildSol hν hlam hf g ω τ b v_τ)

/-- Uniqueness of mild solutions on `[τ, b]`. -/
theorem eqOn_mildSol_of_isMildSolutionOn {ω : ProbabilityTheory.ErgodicTemperedWienerPath}
    {τ b : ℝ} {v_τ : lp (fun _ : ℤ ↦ ℝ) 2} {v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2}
    (hv : IsMildSolutionOn hν hlam hf g ω τ b v_τ v) :
    Set.EqOn v (mildSol hν hlam hf τ ω v_τ g) (Set.Icc τ b) :=
  eqOn_of_isMildSolutionOn_aux hν hlam hf g hv (isMildSolutionOn_mildSol hν hlam hf g ω τ b v_τ)

/-- Uniqueness of global mild solutions on `[τ, +∞)`. -/
theorem eqOn_mildSol_of_isGlobalMildSolution {ω : ProbabilityTheory.ErgodicTemperedWienerPath}
    {τ : ℝ} {v_τ : lp (fun _ : ℤ ↦ ℝ) 2} {v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2}
    (hv : IsGlobalMildSolution hν hlam hf g ω τ v_τ v) :
    Set.EqOn v (mildSol hν hlam hf τ ω v_τ g) (Set.Ici τ) := fun t ht ↦
  eqOn_mildSol_of_isMildSolutionOn hν hlam hf g
    ((isGlobalMildSolution_iff_forall_isMildSolutionOn hν hlam hf g ω τ v_τ v).mp hv t ht)
    ⟨ht, le_rfl⟩

private lemma ac_and_ae_hasDerivAt_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {τ b : ℝ} (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    AbsolutelyContinuousOnInterval (mildSol hν hlam hf τ ω v_τ g) τ b ∧
      ∀ᵐ s ∂volume.restrict (Set.Icc τ b), HasDerivAt (mildSol hν hlam hf τ ω v_τ g)
        (sldsDrift hν hlam hf g ω s (mildSol hν hlam hf τ ω v_τ g s)) s :=
  have hsol := isMildSolutionOn_mildSol hν hlam hf g ω τ b v_τ
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hτb
    (integrableOn_sldsDrift_of_continuousOn hν hlam hf g ω hsol.1)).mpr
      fun t ht ↦ by rw [mildSol_initial]; exact hsol.2 t ht

/-- `mildSol` is absolutely continuous on `[τ, b]` for every `τ ≤ b`. -/
theorem absolutelyContinuousOnInterval_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {τ b : ℝ} (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    AbsolutelyContinuousOnInterval (mildSol hν hlam hf τ ω v_τ g) τ b :=
  (ac_and_ae_hasDerivAt_mildSol hν hlam hf g ω hτb v_τ).1

/-- `mildSol` has derivative `sldsDrift ... s (mildSol ... s)` almost everywhere on `[τ, b]`. -/
theorem ae_hasDerivAt_mildSol (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {τ b : ℝ} (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) : ∀ᵐ s ∂volume.restrict (Set.Icc τ b),
      HasDerivAt (mildSol hν hlam hf τ ω v_τ g)
        (sldsDrift hν hlam hf g ω s (mildSol hν hlam hf τ ω v_τ g s)) s :=
  (ac_and_ae_hasDerivAt_mildSol hν hlam hf g ω hτb v_τ).2

/-- Each coordinate `s ↦ mildSol ... s i` is absolutely continuous on `[τ, b]` for `τ ≤ b`. -/
theorem absolutelyContinuousOnInterval_mildSol_coord
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) {τ b : ℝ} (hτb : τ ≤ b)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) :
    AbsolutelyContinuousOnInterval (fun s ↦ mildSol hν hlam hf τ ω v_τ g s i) τ b :=
  (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).lipschitzWith.comp_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_mildSol hν hlam hf g ω hτb v_τ)

/-- Each coordinate `s ↦ mildSol ... s i` has derivative `sldsDrift ... s (mildSol ... s) i`
almost everywhere on `[τ, b]`. -/
theorem ae_hasDerivAt_mildSol_coord (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {τ b : ℝ} (hτb : τ ≤ b) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) :
    ∀ᵐ s ∂volume.restrict (Set.Icc τ b), HasDerivAt (fun r ↦ mildSol hν hlam hf τ ω v_τ g r i)
      (sldsDrift hν hlam hf g ω s (mildSol hν hlam hf τ ω v_τ g s) i) s := by
  filter_upwards [ae_hasDerivAt_mildSol hν hlam hf g ω hτb v_τ] with s hs
  exact (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).hasFDerivAt.comp_hasDerivAt s hs

end APrioriAndExistence

/-! ### 4. Continuous Dependence in `(v_τ, g)` and Joint Continuity -/

section ContinuousDependence

variable {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
  (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
  {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)

/-- A priori energy radius bound `‖mildSol ... s‖ ≤ aprioriRadius νMax β ω τ b ‖v_τ‖ ‖g‖`. -/
theorem norm_mildSol_le_aprioriRadius
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) {τ b : ℝ} (hτb : τ ≤ b)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) {s : ℝ} (hs : s ∈ Set.Icc τ b) :
    ‖mildSol hν hlam hf τ ω v_τ g s‖ ≤ aprioriRadius νMax β ω τ b ‖v_τ‖ ‖g‖ := by
  rw [eqOn_mildSol_mildSolOn hν hlam hf g ω hτb v_τ hs]
  let R := aprioriRadius νMax β ω τ b ‖v_τ‖ ‖g‖
  have hR : 0 < R := aprioriRadius_pos νMax β ω τ b ‖v_τ‖ ‖g‖
  have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hτb
  exact (norm_le_aprioriRadius_of_eq_add_intervalIntegral hν hlam hf g hR ω hτb
    (hCar.continuousOn_forwardSol v_τ) (fun r hr ↦ by
      change hCar.forwardSol v_τ r = _; rw [hCar.forwardSol_initial]
      exact hCar.forwardSol_eq_add_intervalIntegral v_τ r hr)
    (by change ‖hCar.forwardSol v_τ τ‖ ≤ _; rw [hCar.forwardSol_initial]) le_rfl hs).trans
    (by linarith)

/-- Quantitative local `L¹`-Grönwall stability of `mildSol` with respect to initial state `v_τ` and
forcing `g` on `[τ, b]`. -/
theorem norm_mildSol_sub_le (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    {τ b : ℝ} (hτb : τ ≤ b) {r_v r_g : ℝ} (v₁ v₂ : lp (fun _ : ℤ ↦ ℝ) 2)
    (hv₁ : ‖v₁‖ ≤ r_v) (hv₂ : ‖v₂‖ ≤ r_v)
    (g₁ g₂ : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (hg₁ : ‖g₁‖ ≤ r_g) (hg₂ : ‖g₂‖ ≤ r_g) {t : ℝ} (ht : t ∈ Set.Icc τ b) :
    let z := fun s ↦ ProbabilityTheory.ergodicOuVar
      (ProbabilityTheory.ergodicTemperedWienerShift s ω);
    let R := Real.sqrt ((r_v ^ 2 + ∫ s in τ..b, Real.exp (-2 * z s) * r_g ^ 2) *
      Real.exp (∫ s in τ..b, 8 * νMax + 2 * β + 1 + 2 * |z s|)) + 1;
    ‖mildSol hν hlam hf τ ω v₁ g₁ t - mildSol hν hlam hf τ ω v₂ g₂ t‖ ≤
      (‖v₁ - v₂‖ + (∫ s in τ..b, Real.exp (-z s)) * ‖g₁ - g₂‖) *
        Real.exp (∫ s in τ..b, 4 * νMax + lamMax + 2 * ζ (Real.exp (z s) * R) s + |z s|) := by
  let R := aprioriRadius νMax β ω τ b r_v r_g
  change ‖mildSol hν hlam hf τ ω v₁ g₁ t - mildSol hν hlam hf τ ω v₂ g₂ t‖ ≤
    (‖v₁ - v₂‖ + (∫ s in τ..b, Real.exp (-ouShift ω s)) * ‖g₁ - g₂‖) *
      Real.exp (∫ s in τ..b, kLip νMax lamMax ζ R ω s)
  have hR : 0 < R := aprioriRadius_pos νMax β ω τ b r_v r_g
  have h1_le : ∀ s ∈ Set.Icc τ b, ‖mildSol hν hlam hf τ ω v₁ g₁ s‖ ≤ R := fun s hs ↦
    (norm_mildSol_le_aprioriRadius hν hlam hf g₁ ω hτb v₁ hs).trans
      (aprioriRadius_mono hν hf ω hτb le_rfl (norm_nonneg _) hv₁ (norm_nonneg _) hg₁)
  have h2_le : ∀ s ∈ Set.Icc τ b, ‖mildSol hν hlam hf τ ω v₂ g₂ s‖ ≤ R := fun s hs ↦
    (norm_mildSol_le_aprioriRadius hν hlam hf g₂ ω hτb v₂ hs).trans
      (aprioriRadius_mono hν hf ω hτb le_rfl (norm_nonneg _) hv₂ (norm_nonneg _) hg₂)
  have hCar₁ := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g₁ hR ω hτb
  have hCar₂ := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g₂ hR ω hτb
  have hsol₁ := isMildSolutionOn_mildSol hν hlam hf g₁ ω τ b v₁
  have hsol₂ := isMildSolutionOn_mildSol hν hlam hf g₂ ω τ b v₂
  have hf₁₂ : ∀ s ∈ Set.Icc τ b, ‖sldsDriftTrunc hν hlam hf g₁ R ω s
      (mildSol hν hlam hf τ ω v₂ g₂ s) - sldsDriftTrunc hν hlam hf g₂ R ω s
      (mildSol hν hlam hf τ ω v₂ g₂ s)‖ ≤ Real.exp (-ouShift ω s) * ‖g₁ - g₂‖ := fun s _ ↦ by
    have hdiff : sldsDriftTrunc hν hlam hf g₁ R ω s (mildSol hν hlam hf τ ω v₂ g₂ s) -
        sldsDriftTrunc hν hlam hf g₂ R ω s (mildSol hν hlam hf τ ω v₂ g₂ s) =
        Real.exp (-ouShift ω s) • (g₁ s - g₂ s) := by
      ext i; simp only [sldsDriftTrunc, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (g₁ - g₂) s)
      (Real.exp_pos _).le
  have hexp_c := Real.continuous_exp.comp (continuous_ouShift ω).neg
  have hgron := ODE.norm_sub_le_of_eq_add_intervalIntegral hCar₁ hsol₁.1 hsol₂.1
    (hCar₂.integrableOn_comp hsol₂.1)
    (by simpa only [mildSol_initial] using
      eq_add_intervalIntegral_sldsDriftTrunc hν hlam hf g₁ hR ω hsol₁ h1_le)
    (by simpa only [mildSol_initial] using
      eq_add_intervalIntegral_sldsDriftTrunc hν hlam hf g₂ hR ω hsol₂ h2_le) t ht
  have hint1 : IntegrableOn (fun s ↦ ‖sldsDriftTrunc hν hlam hf g₁ R ω s
      (mildSol hν hlam hf τ ω v₂ g₂ s) - sldsDriftTrunc hν hlam hf g₂ R ω s
      (mildSol hν hlam hf τ ω v₂ g₂ s)‖) (Set.Icc τ b) :=
    ((hCar₁.integrableOn_comp hsol₂.1).sub (hCar₂.integrableOn_comp hsol₂.1)).norm
  have h_pt : (∫ s in τ..t, ‖sldsDriftTrunc hν hlam hf g₁ R ω s (mildSol hν hlam hf τ ω v₂ g₂ s) -
        sldsDriftTrunc hν hlam hf g₂ R ω s (mildSol hν hlam hf τ ω v₂ g₂ s)‖) ≤
      (∫ s in τ..b, Real.exp (-ouShift ω s)) * ‖g₁ - g₂‖ :=
    (intervalIntegral.integral_mono_on ht.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le
      ht.1).mpr (hint1.mono_set (Set.Icc_subset_Icc_right ht.2)))
      ((hexp_c.mul continuous_const).intervalIntegrable τ t)
      fun s hs ↦ hf₁₂ s ⟨hs.1, hs.2.trans ht.2⟩).trans (by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        ((hexp_c.mul continuous_const).intervalIntegrable τ b))
  have h_k := intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
    (Eventually.of_forall (kLip_nonneg hν hlam hf hR ω))
    ((continuous_kLip hf νMax lamMax hR ω).intervalIntegrable τ b)
  rw [mildSol_initial, mildSol_initial] at hgron
  exact hgron.trans (mul_le_mul (add_le_add (le_refl _) h_pt) (Real.exp_le_exp.mpr h_k)
    (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg
      (intervalIntegral.integral_nonneg hτb fun _ _ ↦ (Real.exp_pos _).le) (norm_nonneg _))))

/-- Continuity of `mildSol` jointly in `(v_τ, g)` for fixed `(τ, ω, t)`. -/
theorem continuous_mildSol_init_forcing (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (t : ℝ) : Continuous (fun p : lp (fun _ : ℤ ↦ ℝ) 2 ×
      BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2) ↦ mildSol hν hlam hf τ ω p.1 p.2 t) := by
  rcases le_or_gt τ t with hτt | htτ
  · rw [Metric.continuous_iff]; rintro ⟨v₀, g₀⟩ ε hε
    let R := aprioriRadius νMax β ω τ t (‖v₀‖ + 1) (‖g₀‖ + 1)
    let C₁ : ℝ := ∫ s in τ..t, Real.exp (-ouShift ω s)
    let C₂ : ℝ := Real.exp (∫ s in τ..t, kLip νMax lamMax ζ R ω s)
    let K : ℝ := (1 + C₁) * C₂
    have hC₁ : 0 ≤ C₁ := intervalIntegral.integral_nonneg hτt fun _ _ ↦ (Real.exp_pos _).le
    have hC₂ : 0 < C₂ := Real.exp_pos _; have hK_pos : 0 < K := by dsimp [K]; positivity
    refine ⟨min 1 (ε / (2 * K)), lt_min zero_lt_one (by positivity), fun {p} hdist ↦ ?_⟩
    rcases p with ⟨v₁, g₁⟩
    have hv_dist : ‖v₁ - v₀‖ < min 1 (ε / (2 * K)) := by
      simpa only [dist_eq_norm] using (le_max_left (dist v₁ v₀) (dist g₁ g₀)).trans_lt hdist
    have hg_dist : ‖g₁ - g₀‖ < min 1 (ε / (2 * K)) := by
      simpa only [dist_eq_norm] using (le_max_right (dist v₁ v₀) (dist g₁ g₀)).trans_lt hdist
    have hv₁_le : ‖v₁‖ ≤ ‖v₀‖ + 1 := by
      have h1 : ‖v₁ - v₀‖ ≤ 1 := hv_dist.le.trans (min_le_left _ _)
      linarith [norm_add_le (v₁ - v₀) v₀, show ‖(v₁ - v₀) + v₀‖ = ‖v₁‖ by rw [sub_add_cancel]]
    have hg₁_le : ‖g₁‖ ≤ ‖g₀‖ + 1 := by
      have h1 : ‖g₁ - g₀‖ ≤ 1 := hg_dist.le.trans (min_le_left _ _)
      linarith [norm_add_le (g₁ - g₀) g₀, show ‖(g₁ - g₀) + g₀‖ = ‖g₁‖ by rw [sub_add_cancel]]
    have hstab := norm_mildSol_sub_le hν hlam hf ω hτt v₁ v₀ hv₁_le (by linarith) g₁ g₀ hg₁_le
      (by linarith) ⟨hτt, le_rfl⟩
    rw [dist_eq_norm]
    calc ‖mildSol hν hlam hf τ ω v₁ g₁ t - mildSol hν hlam hf τ ω v₀ g₀ t‖
      _ ≤ (‖v₁ - v₀‖ + C₁ * ‖g₁ - g₀‖) * C₂ := hstab
      _ ≤ (ε / (2 * K) + C₁ * (ε / (2 * K))) * C₂ := mul_le_mul_of_nonneg_right
          (add_le_add (hv_dist.le.trans (min_le_right _ _))
            (mul_le_mul_of_nonneg_left (hg_dist.le.trans (min_le_right _ _)) hC₁)) hC₂.le
      _ = ε / 2 := by dsimp [K]; field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  · have heq : (fun p : lp (fun _ : ℤ ↦ ℝ) 2 × BoundedContinuousFunction ℝ
          (lp (fun _ : ℤ ↦ ℝ) 2) ↦ mildSol hν hlam hf τ ω p.1 p.2 t) = fun p ↦ p.1 := by
      ext p i; rw [mildSol_of_lt hν hlam hf p.2 τ ω p.1 htτ]
    rw [heq]; exact continuous_fst

/-- Continuity of `mildSol` with respect to initial state `v_τ`. -/
@[continuity, fun_prop]
theorem continuous_mildSol_init (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) (t : ℝ) :
    Continuous (fun v_τ : lp (fun _ : ℤ ↦ ℝ) 2 ↦ mildSol hν hlam hf τ ω v_τ g t) :=
  (continuous_mildSol_init_forcing hν hlam hf τ ω t).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `mildSol` with respect to forcing `g ∈ C_b(ℝ, ℓ²(ℤ))`. -/
@[continuity, fun_prop]
theorem continuous_mildSol_forcing (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℝ) : Continuous (fun g ↦ mildSol hν hlam hf τ ω v_τ g t) :=
  (continuous_mildSol_init_forcing hν hlam hf τ ω t).comp (continuous_const.prodMk continuous_id)

/-- Joint continuity of `(t, v_τ) ↦ mildSol ... τ ω v_τ g ((t : ℝ) + τ)` on `ℝ≥0 × ℓ²(ℤ)`. -/
theorem continuous_mildSol_time_init (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) : Continuous (fun p : ℝ≥0 ×
      lp (fun _ : ℤ ↦ ℝ) 2 ↦ mildSol hν hlam hf τ ω p.2 g ((p.1 : ℝ) + τ)) := by
  rw [Metric.continuous_iff]; rintro ⟨t₀, v₀⟩ ε hε
  let b : ℝ := (t₀ : ℝ) + τ + 1
  have hτb : τ ≤ b := by dsimp [b]; linarith [t₀.coe_nonneg]
  let R := aprioriRadius νMax β ω τ b (‖v₀‖ + 1) ‖g‖
  let C : ℝ := Real.exp (∫ s in τ..b, kLip νMax lamMax ζ R ω s)
  have hC_pos : 0 < C := Real.exp_pos _
  have hmap : ContinuousAt (fun r : ℝ≥0 ↦ (r : ℝ) + τ) t₀ := by fun_prop
  have ht_cont : ContinuousAt (fun r : ℝ≥0 ↦ mildSol hν hlam hf τ ω v₀ g ((r : ℝ) + τ)) t₀ := by
    rw [← continuousWithinAt_univ]
    exact ContinuousWithinAt.comp (g := mildSol hν hlam hf τ ω v₀ g) (f := fun r : ℝ≥0 ↦
      (r : ℝ) + τ) ((continuousOn_mildSol hν hlam hf g ω τ v₀).continuousWithinAt
        (by simp [t₀.coe_nonneg])) hmap.continuousWithinAt (fun r _ ↦ by simp [r.coe_nonneg])
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp ht_cont (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ 1) (ε / (2 * C)), lt_min (lt_min hδ₁ zero_lt_one) (by positivity), ?_⟩
  rintro ⟨t₁, v₁⟩ hdist
  have ht_dist : dist t₁ t₀ < min δ₁ 1 :=
    (le_max_left (dist t₁ t₀) (dist v₁ v₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hv_dist : ‖v₁ - v₀‖ < min 1 (ε / (2 * C)) := by
    have h1 := (le_max_right (dist t₁ t₀) (dist v₁ v₀)).trans_lt hdist; rw [dist_eq_norm] at h1
    exact lt_min (h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (h1.trans_le (min_le_right _ _))
  have ht₁_mem : (t₁ : ℝ) + τ ∈ Set.Icc τ b := ⟨by linarith [t₁.coe_nonneg], by
    have h1 : dist (t₁ : ℝ) (t₀ : ℝ) < 1 := ht_dist.trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_sub_lt_iff] at h1; dsimp [b]; linarith⟩
  have hv₁_le : ‖v₁‖ ≤ ‖v₀‖ + 1 := by
    have h1 : ‖v₁ - v₀‖ ≤ 1 := hv_dist.le.trans (min_le_left _ _)
    linarith [norm_add_le (v₁ - v₀) v₀, show ‖(v₁ - v₀) + v₀‖ = ‖v₁‖ by rw [sub_add_cancel]]
  have hstab := norm_mildSol_sub_le hν hlam hf ω hτb v₁ v₀ hv₁_le (by linarith) g g le_rfl le_rfl
    ht₁_mem
  simp only [sub_self, norm_zero, mul_zero, add_zero] at hstab
  have hterm1 : dist (mildSol hν hlam hf τ ω v₁ g ((t₁ : ℝ) + τ))
      (mildSol hν hlam hf τ ω v₀ g ((t₁ : ℝ) + τ)) < ε / 2 := by
    rw [dist_eq_norm]; exact hstab.trans_lt ((mul_lt_mul_of_pos_right (hv_dist.trans_le
      (min_le_right _ _)) hC_pos).trans_eq (by field_simp [hC_pos.ne']))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hterm1 (hδ₁_spec (ht_dist.trans_le
    (min_le_left _ _)))).trans_eq (add_halves ε))

end ContinuousDependence

end Papers.arxiv_1404_0488
