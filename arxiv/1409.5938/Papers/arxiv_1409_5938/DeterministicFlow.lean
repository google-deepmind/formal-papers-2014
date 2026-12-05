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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1409_5938.Nonlinearity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc

/-!
# Deterministic Non-Autonomous Lattice Porous-Medium Estimates on `ℓ²(ℤ, ℝ)`

Deterministic vector field, `C([0, T], ℓ²)` solution predicate, local Lipschitz regularity,
energy dissipation, pathwise uniqueness, and weighted spatial cutoff tail estimates for the
non-autonomous porous media lattice ODE (Eq. (3.7)) on `L2Z = ℓ²(ℤ, ℝ)` driven by a
continuous scalar path `ζ : ℝ → ℝ` (`arXiv:1409.5938v2`, Sections 3–4), under standard Lean
axioms.

## Main declarations

* `porousDrift`, `IsPorousSolutionOn`, `isPorousSolutionOn_iff_integral`: non-autonomous vector
  field and `C([0, T], ℓ²)` solution predicate with integral-equation equivalence.
* `porousLipConst`, `norm_porousDrift_sub_le`, `norm_porousDrift_sub_on_closedBall_le`,
  `continuous_porousDrift`: local Lipschitz regularity on bounded balls and joint continuity of
  `porousDrift`.
* `hasDerivWithinAt_norm_sq_of_isPorousSolutionOn`, `exp_neg_mul_inner_opA_phiMap_exp_smul_ge`,
  `norm_sq_add_integrals_le_of_isPorousSolutionOn`, `porousEta`, `porousEta_mono`,
  `norm_sq_le_exp_mul_add_porousEta`: energy identity, coercivity, integrating-factor Grönwall
  dissipation inequality, and `[0, T]` a priori bound.
* `norm_sub_sq_le_exp_mul`, `norm_sub_sq_le_gronwall_perturbation`, `isPorousSolutionOn_unique`:
  difference energy bounds and pathwise uniqueness.
* `tsum_cutoff_mul_sq_le_of_isPorousSolutionOn`,
  `tsum_cutoff_mul_sq_le_of_isPorousSolutionOn_bound`: weighted spatial cutoff Grönwall tail
  estimates.

## Source correspondence

* Equation (3.7), energy identity Eq. (3.8), coercivity Eq. (3.9), repaired
  dissipation bounds Eqs. (3.10) and (3.11), and uniqueness/difference estimates
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 483–662).
* Spatial cutoff estimates Eqs. (4.5)–(4.9)
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 816–948).
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_1409_5938

/-! ### Continuity and Interval Integral Helpers -/

private lemma continuous_comp_projIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 T)) :
    Continuous (fun s ↦ f (Set.projIcc 0 T hT s : ℝ)) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun s ↦ (Set.projIcc 0 T hT s).2

private lemma integral_projIcc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) (f : ℝ → E) :
    (∫ s in (0 : ℝ)..t, f (Set.projIcc 0 T hT s : ℝ)) = ∫ s in (0 : ℝ)..t, f s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]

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

private lemma continuous_tsum_abs_rpow {q : ℝ} (hq : 2 ≤ q) :
    Continuous (fun u : L2Z ↦ ∑' i : ℤ, |u i| ^ q) := by
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have htoLp : Continuous (toLpZ hq) := by
    refine (LipschitzWith.mk_one fun u v ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : toLpZ hq u - toLpZ hq v = toLpZ hq (u - v) := by ext i; simp [toLpZ_apply]
    exact hsub ▸ norm_toLpZ_le hq (u - v)
  exact (htoLp.norm.rpow_const fun _ ↦ Or.inr (by linarith)).congr
    fun u ↦ norm_toLpZ_rpow_eq_tsum hq u

private lemma continuous_phiMap {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) :
    Continuous (phiMap Φ hΦ) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
  have hc : Continuous (fun u : L2Z ↦ c₁ * (1 + (‖u‖ + ‖u₀‖) ^ (p - 1)) * ‖u - u₀‖) :=
    (continuous_const.mul (continuous_const.add
      ((continuous_norm.add continuous_const).rpow_const fun _ ↦ Or.inr hp1))).mul
      (continuous_id.sub continuous_const).norm
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ norm_phiMap_sub_le Φ hΦ u u₀)
    (by simpa using hc.tendsto u₀)

private lemma continuous_powSignMap (p : ℝ) (hp : 1 < p) : Continuous (powSignMap p hp) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hc : Continuous (fun u : L2Z ↦ p * (max ‖u‖ ‖u₀‖) ^ (p - 1) * ‖u - u₀‖) :=
    (continuous_const.mul ((continuous_norm.max continuous_const).rpow_const
      fun _ ↦ Or.inr hp1)).mul (continuous_id.sub continuous_const).norm
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ norm_powSignMap_sub_le p hp u u₀)
    (by simpa using hc.tendsto u₀)

private lemma ode_iff_integral_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} {v₀ : E} {T : ℝ} (hT : 0 < T)
    (hF_cont : ContinuousOn F (Set.Icc 0 T)) {v : ℝ → E}
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) :
    (v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt v (F t) (Set.Icc 0 T) t) ↔
      ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, F s := by
  constructor
  · rintro ⟨hv0, hv_deriv⟩ t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hv0]
    · have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      have hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt v (F x) x := fun x hx ↦
        (hv_deriv x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hv_cont.mono hsub) hderiv ((hF_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
      rw [hv0] at hftc
      exact eq_add_of_sub_eq' hftc.symm
  · intro hint_eq
    let F_ext : ℝ → E := fun s ↦ F (Set.projIcc 0 T hT.le s : ℝ)
    have hF_ext : Continuous F_ext := continuous_comp_projIcc hT.le hF_cont
    refine ⟨by simpa using hint_eq 0 ⟨le_rfl, hT.le⟩, fun t ht ↦ ?_⟩
    have heq_on : ∀ u ∈ Set.Icc 0 T, v u = v₀ + ∫ s in (0 : ℝ)..u, F_ext s := fun u hu ↦ by
      rw [hint_eq u hu, integral_projIcc_eq hT.le hu F]
    have hd_ext : HasDerivWithinAt (fun u ↦ v₀ + ∫ s in (0 : ℝ)..u, F_ext s)
        (F_ext t) (Set.Icc 0 T) t :=
      ((hF_ext.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add v₀).hasDerivWithinAt
    rw [show F_ext t = F t from by dsimp only [F_ext]; rw [Set.projIcc_of_mem hT.le ht]] at hd_ext
    exact hd_ext.congr heq_on (heq_on t ht)

/-! ### Vector Field `porousDrift` and Solution Predicate `IsPorousSolutionOn` -/

/-- The non-autonomous vector field on `L2Z` for the transformed porous media lattice equation. -/
def porousDrift {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ) (g : L2Z)
    (z : ℝ) (v : L2Z) : L2Z :=
  -(Real.exp (-α * z) • opA (phiMap Φ hΦ (Real.exp (α * z) • v))) + (α * z - lam) • v -
    (lam * Real.exp (α * (p - 1) * z)) • powSignMap p hΦ.one_lt_p v + Real.exp (-α * z) • g

theorem porousDrift_def {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ)
    (g : L2Z) :
    porousDrift Φ hΦ lam α g = fun z v ↦
      -(Real.exp (-α * z) • opA (phiMap Φ hΦ (Real.exp (α * z) • v))) + (α * z - lam) • v -
        (lam * Real.exp (α * (p - 1) * z)) • powSignMap p hΦ.one_lt_p v +
          Real.exp (-α * z) • g := by
  rfl

@[simp, grind =]
theorem porousDrift_apply {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ)
    (g : L2Z) (z : ℝ) (v : L2Z) :
    porousDrift Φ hΦ lam α g z v =
      -(Real.exp (-α * z) • opA (phiMap Φ hΦ (Real.exp (α * z) • v))) + (α * z - lam) • v -
        (lam * Real.exp (α * (p - 1) * z)) • powSignMap p hΦ.one_lt_p v +
          Real.exp (-α * z) • g := by
  rfl

/-- Joint continuity of `(z, v) ↦ porousDrift Φ hΦ lam α g z v` on `ℝ × L2Z`. -/
theorem continuous_porousDrift {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) :
    Continuous (fun q : ℝ × L2Z ↦ porousDrift Φ hΦ lam α g q.1 q.2) := by
  have h1 : Continuous (fun q : ℝ × L2Z ↦ Real.exp (α * q.1) • q.2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_snd
  have h2 : Continuous (fun q : ℝ × L2Z ↦
      -(Real.exp (-α * q.1) • opA (phiMap Φ hΦ (Real.exp (α * q.1) • q.2)))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (opA.continuous.comp ((continuous_phiMap Φ hΦ).comp h1))).neg
  have h3 : Continuous (fun q : ℝ × L2Z ↦ (α * q.1 - lam) • q.2) :=
    ((continuous_const.mul continuous_fst).sub continuous_const).smul continuous_snd
  have h4 : Continuous (fun q : ℝ × L2Z ↦
      (lam * Real.exp (α * (p - 1) * q.1)) • powSignMap p hΦ.one_lt_p q.2) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).smul
      ((continuous_powSignMap p hΦ.one_lt_p).comp continuous_snd)
  have h5 : Continuous (fun q : ℝ × L2Z ↦ Real.exp (-α * q.1) • g) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_const
  exact ((h2.add h3).sub h4).add h5

/-- Continuity of `x ↦ porousDrift Φ hΦ lam α g (ζ x) (v x)` on a set `s`. -/
theorem continuousOn_porousDrift_comp {X : Type*} [TopologicalSpace X] {p c₁ c₂ : ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ) (g : L2Z) {s : Set X}
    {ζ : X → ℝ} {v : X → L2Z} (hζ : ContinuousOn ζ s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ porousDrift Φ hΦ lam α g (ζ x) (v x)) s :=
  ((continuous_porousDrift Φ hΦ lam α g).comp_continuousOn (hζ.prodMk hv)).congr
    fun _ _ ↦ congrArg₂ (porousDrift Φ hΦ lam α g) rfl rfl

/-- Solution predicate on `Set.Icc 0 T` for the non-autonomous porous media lattice equation. -/
def IsPorousSolutionOn {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ)
    (g : L2Z) (ζ : ℝ → ℝ) (v₀ : L2Z) (T : ℝ) (v : ℝ → L2Z) : Prop :=
  ContinuousOn v (Set.Icc 0 T) ∧ v 0 = v₀ ∧
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt v (porousDrift Φ hΦ lam α g (ζ t) (v t)) (Set.Icc 0 T) t

theorem isPorousSolutionOn_def {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) (ζ : ℝ → ℝ) (v₀ : L2Z) (T : ℝ) :
    IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T = fun v ↦
      ContinuousOn v (Set.Icc 0 T) ∧ v 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt v (porousDrift Φ hΦ lam α g (ζ t) (v t)) (Set.Icc 0 T) t := by
  rfl

@[simp, grind =]
theorem isPorousSolutionOn_iff {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) (ζ : ℝ → ℝ) (v₀ : L2Z) (T : ℝ) (v : ℝ → L2Z) :
    IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v ↔
      ContinuousOn v (Set.Icc 0 T) ∧ v 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt v (porousDrift Φ hΦ lam α g (ζ t) (v t)) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Restriction of a solution on `Set.Icc 0 T` to a subinterval `Set.Icc 0 T₁` with `T₁ ≤ T`. -/
theorem IsPorousSolutionOn.mono {p c₁ c₂ : ℝ} {Φ : ℝ → ℝ} {hΦ : HasCond0 Φ p c₁ c₂}
    {lam α : ℝ} {g : L2Z} {ζ : ℝ → ℝ} {v₀ : L2Z} {T₁ T : ℝ} {v : ℝ → L2Z}
    (hv : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v) (hT : T₁ ≤ T) :
    IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T₁ v := by
  have hsub : Set.Icc 0 T₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hT
  exact ⟨hv.1.mono hsub, hv.2.1, fun t ht ↦ (hv.2.2 t (hsub ht)).mono hsub⟩

/-- Equivalence between `IsPorousSolutionOn` and the Bochner integral equation on `[0, T]`. -/
theorem isPorousSolutionOn_iff_integral {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} (v₀ : L2Z) {T : ℝ} (hT : 0 < T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) (v : ℝ → L2Z) :
    IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v ↔
      ContinuousOn v (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, porousDrift Φ hΦ lam α g (ζ s) (v s) := by
  rw [isPorousSolutionOn_iff]
  refine and_congr_right fun hv_cont ↦ ?_
  exact ode_iff_integral_on_Icc (E := L2Z) hT
    (continuousOn_porousDrift_comp Φ hΦ lam α g hζ hv_cont) hv_cont

/-! ### Local Lipschitz Regularity of `porousDrift` -/

/-- Explicit local Lipschitz constant for `porousDrift` on `Metric.closedBall 0 R` when `|z| ≤ Z`.
-/
def porousLipConst (p c₁ lam α Z R : ℝ) : ℝ :=
  4 * c₁ * (1 + Real.exp (|α| * (p - 1) * Z) * (2 * R) ^ (p - 1)) +
    |α| * Z + |lam| + |lam| * Real.exp (|α| * (p - 1) * Z) * p * R ^ (p - 1)

theorem porousLipConst_def :
    porousLipConst = fun p c₁ lam α Z R ↦
      4 * c₁ * (1 + Real.exp (|α| * (p - 1) * Z) * (2 * R) ^ (p - 1)) +
        |α| * Z + |lam| + |lam| * Real.exp (|α| * (p - 1) * Z) * p * R ^ (p - 1) := by
  rfl

@[simp, grind =]
theorem porousLipConst_apply (p c₁ lam α Z R : ℝ) :
    porousLipConst p c₁ lam α Z R =
      4 * c₁ * (1 + Real.exp (|α| * (p - 1) * Z) * (2 * R) ^ (p - 1)) +
        |α| * Z + |lam| + |lam| * Real.exp (|α| * (p - 1) * Z) * p * R ^ (p - 1) := by
  rfl

/-- Nonnegativity of `porousLipConst` for `1 < p`, `0 < c₁`, `0 ≤ Z`, and `0 ≤ R`. -/
theorem porousLipConst_nonneg {p c₁ : ℝ} (hp : 1 < p) (hc₁ : 0 < c₁) (lam α : ℝ)
    {Z R : ℝ} (hZ : 0 ≤ Z) (hR : 0 ≤ R) :
    0 ≤ porousLipConst p c₁ lam α Z R := by
  rw [porousLipConst_apply]
  have hp0 : 0 < p := zero_lt_one.trans hp
  positivity

/-- Two-point norm difference bound for `porousDrift` at fixed `z : ℝ`. -/
theorem norm_porousDrift_sub_le {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) (z : ℝ) (u v : L2Z) :
    ‖porousDrift Φ hΦ lam α g z u - porousDrift Φ hΦ lam α g z v‖ ≤
      (4 * c₁ * (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) +
        |α * z - lam| + |lam| * Real.exp (α * (p - 1) * z) * p * (max ‖u‖ ‖v‖) ^ (p - 1)) *
        ‖u - v‖ := by
  have he_pos : 0 < Real.exp (α * z) := Real.exp_pos _
  have he_inv : Real.exp (-α * z) * Real.exp (α * z) = 1 := by
    rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ he_pos.ne']
  have he_pow : (Real.exp (α * z) * (‖u‖ + ‖v‖)) ^ (p - 1) =
      Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1) := by
    rw [Real.mul_rpow he_pos.le (by positivity), ← Real.exp_mul]; ring_nf
  have hsplit : porousDrift Φ hΦ lam α g z u - porousDrift Φ hΦ lam α g z v =
      -(Real.exp (-α * z) • (opA (phiMap Φ hΦ (Real.exp (α * z) • u)) -
          opA (phiMap Φ hΦ (Real.exp (α * z) • v)))) +
        (α * z - lam) • (u - v) -
        (lam * Real.exp (α * (p - 1) * z)) •
          (powSignMap p hΦ.one_lt_p u - powSignMap p hΦ.one_lt_p v) := by
    simp only [porousDrift_apply, smul_sub]; abel
  have h1 : ‖-(Real.exp (-α * z) • (opA (phiMap Φ hΦ (Real.exp (α * z) • u)) -
        opA (phiMap Φ hΦ (Real.exp (α * z) • v))))‖ ≤
      4 * c₁ * (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hA := norm_opA_phiMap_sub_le Φ hΦ (Real.exp (α * z) • u) (Real.exp (α * z) • v)
    rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos he_pos,
      ← mul_add, he_pow] at hA
    calc Real.exp (-α * z) * ‖opA (phiMap Φ hΦ (Real.exp (α * z) • u)) -
            opA (phiMap Φ hΦ (Real.exp (α * z) • v))‖
        ≤ Real.exp (-α * z) * (4 * c₁ *
            (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) *
            (Real.exp (α * z) * ‖u - v‖)) := mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
      _ = 4 * c₁ * (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖ := by
          calc Real.exp (-α * z) * (4 * c₁ *
                (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) *
                (Real.exp (α * z) * ‖u - v‖))
              = (Real.exp (-α * z) * Real.exp (α * z)) * (4 * c₁ *
                  (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖) := by
                ring
            _ = 4 * c₁ * (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) * ‖u - v‖ := by
                rw [he_inv, one_mul]
  have h2 : ‖(α * z - lam) • (u - v)‖ = |α * z - lam| * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h3 : ‖(lam * Real.exp (α * (p - 1) * z)) •
        (powSignMap p hΦ.one_lt_p u - powSignMap p hΦ.one_lt_p v)‖ ≤
      |lam| * Real.exp (α * (p - 1) * z) * p * (max ‖u‖ ‖v‖) ^ (p - 1) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (norm_powSignMap_sub_le p hΦ.one_lt_p u v)
      (by positivity)).trans_eq (by ring)
  rw [hsplit]
  have htri : ‖-(Real.exp (-α * z) • (opA (phiMap Φ hΦ (Real.exp (α * z) • u)) -
          opA (phiMap Φ hΦ (Real.exp (α * z) • v)))) +
        (α * z - lam) • (u - v) -
        (lam * Real.exp (α * (p - 1) * z)) •
          (powSignMap p hΦ.one_lt_p u - powSignMap p hΦ.one_lt_p v)‖ ≤
      ‖-(Real.exp (-α * z) • (opA (phiMap Φ hΦ (Real.exp (α * z) • u)) -
          opA (phiMap Φ hΦ (Real.exp (α * z) • v))))‖ +
        ‖(α * z - lam) • (u - v)‖ +
        ‖(lam * Real.exp (α * (p - 1) * z)) •
          (powSignMap p hΦ.one_lt_p u - powSignMap p hΦ.one_lt_p v)‖ := by
    refine le_trans (norm_sub_le _ _) (add_le_add_left (norm_add_le _ _) _)
  linarith

/-- Uniform local Lipschitz bound for `porousDrift` on `Metric.closedBall 0 R` when `|z| ≤ Z`. -/
theorem norm_porousDrift_sub_on_closedBall_le {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) {Z R z : ℝ} (hz : |z| ≤ Z) {u v : L2Z}
    (hu : u ∈ Metric.closedBall (0 : L2Z) R) (hv : v ∈ Metric.closedBall (0 : L2Z) R) :
    ‖porousDrift Φ hΦ lam α g z u - porousDrift Φ hΦ lam α g z v‖ ≤
      porousLipConst p c₁ lam α Z R * ‖u - v‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
  have hp0 : 0 ≤ p := zero_le_one.trans hΦ.one_lt_p.le
  have hc₁ : 0 ≤ c₁ := hΦ.c₁_pos.le
  have hexp : Real.exp (α * (p - 1) * z) ≤ Real.exp (|α| * (p - 1) * Z) := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hp1]; gcongr
  have hlin : |α * z - lam| ≤ |α| * Z + |lam| :=
    (abs_sub _ _).trans (by rw [abs_mul]; gcongr)
  have hsum : (‖u‖ + ‖v‖) ^ (p - 1) ≤ (2 * R) ^ (p - 1) :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp1
  have hmax : (max ‖u‖ ‖v‖) ^ (p - 1) ≤ R ^ (p - 1) :=
    Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg u)) (max_le hu hv) hp1
  refine (norm_porousDrift_sub_le Φ hΦ lam α g z u v).trans ?_
  rw [porousLipConst_apply]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hA : 4 * c₁ * (1 + Real.exp (α * (p - 1) * z) * (‖u‖ + ‖v‖) ^ (p - 1)) ≤
      4 * c₁ * (1 + Real.exp (|α| * (p - 1) * Z) * (2 * R) ^ (p - 1)) := by gcongr
  have hB : |lam| * Real.exp (α * (p - 1) * z) * p * (max ‖u‖ ‖v‖) ^ (p - 1) ≤
      |lam| * Real.exp (|α| * (p - 1) * Z) * p * R ^ (p - 1) := by gcongr
  linarith

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hlt : ∀ x y : ℝ, x < y → |y| ≤ M → |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
    intro x y hxy hyM
    obtain ⟨ξ, ⟨_, hξy⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hxy
      Real.continuous_exp.continuousOn fun t _ ↦ Real.hasDerivAt_exp t
    have heq : Real.exp y - Real.exp x = Real.exp ξ * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    rw [abs_sub_comm (Real.exp x), heq, abs_mul, abs_of_pos (Real.exp_pos ξ), abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hξy.le.trans ((le_abs_self y).trans hyM))) (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt a b hab hb
  · simp
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a b]; exact hlt b a hba ha

private lemma exists_porousDrift_lip_left {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) (Z R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z₁ z₂ : ℝ} {v : L2Z}, |z₁| ≤ Z → |z₂| ≤ Z → ‖v‖ ≤ R →
      ‖porousDrift Φ hΦ lam α g z₁ v - porousDrift Φ hΦ lam α g z₂ v‖ ≤ C * |z₁ - z₂| := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
  have hp0 : 0 ≤ p := zero_le_one.trans hΦ.one_lt_p.le
  have hc₁ : 0 ≤ c₁ := hΦ.c₁_pos.le
  let E₁ : ℝ := Real.exp (|α| * Z)
  let E₂ : ℝ := Real.exp (|α| * (p - 1) * Z)
  let M_A : ℝ := 4 * c₁ * (1 + (E₁ * R) ^ (p - 1)) * (E₁ * R)
  let M_dA : ℝ := 4 * c₁ * (1 + (2 * E₁ * R) ^ (p - 1)) * R
  let C : ℝ := E₁ * |α| * M_A + E₁ ^ 2 * |α| * M_dA + |α| * R +
    |lam| * E₂ * (|α| * (p - 1)) * (p * R ^ (p - 1) * R) + E₁ * |α| * ‖g‖
  refine ⟨C, by positivity, fun {z₁ z₂ v} hz₁ hz₂ hv ↦ ?_⟩
  have ha1 : |α * z₁| ≤ |α| * Z := by rw [abs_mul]; gcongr
  have ha2 : |α * z₂| ≤ |α| * Z := by rw [abs_mul]; gcongr
  have hna1 : |-α * z₁| ≤ |α| * Z := by simpa [abs_mul] using ha1
  have hna2 : |-α * z₂| ≤ |α| * Z := by simpa [abs_mul] using ha2
  have hpa1 : |α * (p - 1) * z₁| ≤ |α| * (p - 1) * Z := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp1]; gcongr
  have hpa2 : |α * (p - 1) * z₂| ≤ |α| * (p - 1) * Z := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp1]; gcongr
  have he1_le : Real.exp (α * z₁) ≤ E₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans ha1)
  have he2_le : Real.exp (α * z₂) ≤ E₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans ha2)
  have hne2_le : Real.exp (-α * z₂) ≤ E₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans hna2)
  have hphi0 : phiMap Φ hΦ 0 = 0 := by ext i; simp [phiMap_apply, hΦ.map_zero]
  have hpows0 : powSignMap p hΦ.one_lt_p 0 = 0 := by ext i; simp [powSignMap_apply]
  have hA1_norm : ‖opA (phiMap Φ hΦ (Real.exp (α * z₁) • v))‖ ≤ M_A := by
    have h0 := norm_opA_phiMap_sub_le Φ hΦ (Real.exp (α * z₁) • v) 0
    rw [hphi0, map_zero, sub_zero, sub_zero, norm_zero, add_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h0
    have hrv : Real.exp (α * z₁) * ‖v‖ ≤ E₁ * R :=
      mul_le_mul he1_le hv (norm_nonneg _) (Real.exp_pos _).le
    exact h0.trans (by dsimp only [M_A]; gcongr)
  have hdA_norm : ‖opA (phiMap Φ hΦ (Real.exp (α * z₁) • v)) -
        opA (phiMap Φ hΦ (Real.exp (α * z₂) • v))‖ ≤
      M_dA * |Real.exp (α * z₁) - Real.exp (α * z₂)| := by
    have hd := norm_opA_phiMap_sub_le Φ hΦ (Real.exp (α * z₁) • v) (Real.exp (α * z₂) • v)
    rw [← sub_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hd
    have hsum_le : Real.exp (α * z₁) * ‖v‖ + Real.exp (α * z₂) * ‖v‖ ≤ 2 * E₁ * R := by
      nlinarith [norm_nonneg v, Real.exp_pos (α * z₁), Real.exp_pos (α * z₂)]
    exact hd.trans (by
      dsimp only [M_dA]
      calc 4 * c₁ * (1 + (Real.exp (α * z₁) * ‖v‖ + Real.exp (α * z₂) * ‖v‖) ^ (p - 1)) *
            (|Real.exp (α * z₁) - Real.exp (α * z₂)| * ‖v‖)
          = 4 * c₁ * (1 + (Real.exp (α * z₁) * ‖v‖ + Real.exp (α * z₂) * ‖v‖) ^ (p - 1)) *
              ‖v‖ * |Real.exp (α * z₁) - Real.exp (α * z₂)| := by ring
        _ ≤ 4 * c₁ * (1 + (2 * E₁ * R) ^ (p - 1)) * R *
              |Real.exp (α * z₁) - Real.exp (α * z₂)| := by gcongr)
  have hexp_diff1 : |Real.exp (α * z₁) - Real.exp (α * z₂)| ≤ E₁ * |α| * |z₁ - z₂| :=
    (abs_exp_sub_exp_le ha1 ha2).trans_eq (by rw [← mul_sub, abs_mul, mul_assoc])
  have hexp_diff_neg : |Real.exp (-α * z₁) - Real.exp (-α * z₂)| ≤ E₁ * |α| * |z₁ - z₂| := by
    refine (abs_exp_sub_exp_le hna1 hna2).trans_eq ?_
    rw [show (-α * z₁) - (-α * z₂) = -(α * (z₁ - z₂)) by ring, abs_neg, abs_mul, mul_assoc]
  have hexp_diff_p : |Real.exp (α * (p - 1) * z₁) - Real.exp (α * (p - 1) * z₂)| ≤
      E₂ * (|α| * (p - 1)) * |z₁ - z₂| :=
    (abs_exp_sub_exp_le hpa1 hpa2).trans_eq
      (by rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp1]; ring)
  have hpows_norm : ‖powSignMap p hΦ.one_lt_p v‖ ≤ p * R ^ (p - 1) * R := by
    have h0 := norm_powSignMap_sub_le p hΦ.one_lt_p v 0
    rw [hpows0, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg v)] at h0
    exact h0.trans (by gcongr)
  let tA := -((Real.exp (-α * z₁) - Real.exp (-α * z₂)) •
    opA (phiMap Φ hΦ (Real.exp (α * z₁) • v)))
  let tB := Real.exp (-α * z₂) • (opA (phiMap Φ hΦ (Real.exp (α * z₁) • v)) -
    opA (phiMap Φ hΦ (Real.exp (α * z₂) • v)))
  let tC := (α * (z₁ - z₂)) • v
  let tD := (lam * (Real.exp (α * (p - 1) * z₁) - Real.exp (α * (p - 1) * z₂))) •
    powSignMap p hΦ.one_lt_p v
  let tE := (Real.exp (-α * z₁) - Real.exp (-α * z₂)) • g
  have hdecomp : porousDrift Φ hΦ lam α g z₁ v - porousDrift Φ hΦ lam α g z₂ v =
      tA - tB + tC - tD + tE := by
    dsimp only [tA, tB, tC, tD, tE]
    simp only [porousDrift_apply, sub_smul, smul_sub, mul_sub]
    abel
  have ht1 : ‖tA‖ ≤ E₁ * |α| * M_A * |z₁ - z₂| := by
    dsimp only [tA]; rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hexp_diff_neg hA1_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : ‖tB‖ ≤ E₁ ^ 2 * |α| * M_dA * |z₁ - z₂| := by
    dsimp only [tB]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hne2_le (hdA_norm.trans (mul_le_mul_of_nonneg_left hexp_diff1
      (by positivity))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : ‖tC‖ ≤ |α| * R * |z₁ - z₂| := by
    dsimp only [tC]; rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
  have ht4 : ‖tD‖ ≤ |lam| * E₂ * (|α| * (p - 1)) * (p * R ^ (p - 1) * R) * |z₁ - z₂| := by
    dsimp only [tD]; rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp_diff_p (abs_nonneg _)) hpows_norm
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht5 : ‖tE‖ ≤ E₁ * |α| * ‖g‖ * |z₁ - z₂| := by
    dsimp only [tE]; rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hexp_diff_neg (norm_nonneg _)).trans_eq (by ring)
  rw [hdecomp]
  linarith [norm_add_le (tA - tB + tC - tD) tE, norm_sub_le (tA - tB + tC) tD,
    norm_add_le (tA - tB) tC, norm_sub_le tA tB]

/-! ### Energy Identity, Coercivity, and Integrating-Factor Grönwall Bound -/

/-- Expansion of `2 * ⟪porousDrift Φ hΦ lam α g z v, v⟫_ℝ` into diffusive, linear, power-damping,
and forcing terms. -/
theorem inner_porousDrift_self {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) (z : ℝ) (v : L2Z) :
    2 * ⟪porousDrift Φ hΦ lam α g z v, v⟫_ℝ =
      -2 * Real.exp (-α * z) * ⟪opA (phiMap Φ hΦ (Real.exp (α * z) • v)), v⟫_ℝ +
        2 * (α * z - lam) * ‖v‖ ^ 2 -
        2 * lam * Real.exp (α * (p - 1) * z) * (∑' i : ℤ, |v i| ^ (p + 1)) +
        2 * Real.exp (-α * z) * ⟪g, v⟫_ℝ := by
  rw [porousDrift_apply, inner_add_left, inner_sub_left, inner_add_left, inner_neg_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_powSignMap_self p hΦ.one_lt_p v]
  ring

/-- Energy derivative identity on `Set.Icc 0 T` for any solution `v` of `IsPorousSolutionOn`. -/
theorem hasDerivWithinAt_norm_sq_of_isPorousSolutionOn {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} {v₀ : L2Z} {T : ℝ}
    {v : ℝ → L2Z} (hv : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ‖v s‖ ^ 2)
      (2 * ⟪porousDrift Φ hΦ lam α g (ζ t) (v t), v t⟫_ℝ) (Set.Icc 0 T) t := by
  have hd := (hv.2.2 t ht).norm_sq
  rwa [real_inner_comm] at hd

/-- Scaled coercivity lower bound for `Real.exp (-α * z) * ⟪opA (phiMap Φ hΦ (Real.exp (α * z) •
v)), v⟫_ℝ` under `HasCond1`. -/
theorem exp_neg_mul_inner_opA_phiMap_exp_smul_ge {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) (α z : ℝ) (v : L2Z) :
    k * Real.exp (α * (p - 1) * z) * (∑' i : ℤ, |opB v i| ^ (p + 1)) -
        Real.exp (-2 * α * z) * (∑' i : ℤ, a i) ≤
      Real.exp (-α * z) * ⟪opA (phiMap Φ hΦ (Real.exp (α * z) • v)), v⟫_ℝ := by
  have h := inv_mul_inner_opA_phiMap_smul_ge Φ hΦ h₁ (Real.exp_pos (α * z)) v
  have h1 : (Real.exp (α * z)) ^ (p - 1) = Real.exp (α * (p - 1) * z) := by
    rw [← Real.exp_mul]; ring_nf
  have h2 : (Real.exp (α * z)) ^ (-2 : ℝ) = Real.exp (-2 * α * z) := by
    rw [← Real.exp_mul]; ring_nf
  have h3 : (Real.exp (α * z))⁻¹ = Real.exp (-α * z) := by rw [neg_mul, Real.exp_neg]
  rwa [h1, h2, h3] at h

private lemma continuousOn_integrating_kernel (lam α : ℝ) {T t : ℝ} (hT : 0 ≤ T)
    {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r)) (Set.Icc 0 t) := by
  let ζ_ext : ℝ → ℝ := fun r ↦ ζ (Set.projIcc 0 T hT r : ℝ)
  have hζ_ext : Continuous ζ_ext := continuous_comp_projIcc hT hζ
  have hprim : Continuous (fun s ↦ ∫ r in (0 : ℝ)..s, ζ_ext r) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((hζ_ext.integral_hasStrictDerivAt 0 s).hasDerivAt).continuousAt
  have hc : Continuous (fun s ↦ Real.exp (-lam * (t - s) +
      2 * α * ((∫ r in (0 : ℝ)..t, ζ_ext r) - ∫ r in (0 : ℝ)..s, ζ_ext r))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).add
      (continuous_const.mul (continuous_const.sub hprim)))
  refine hc.continuousOn.congr fun s hs ↦ ?_
  congr 1
  rw [integral_projIcc_eq hT ⟨hs.1, hs.2.trans ht.2⟩ ζ, integral_projIcc_eq hT ht ζ,
    integral_sub_eq_of_Icc hs.1 hs.2 ht.2 hζ]

private lemma integratingFactor_gronwall_on_Icc {lam α T : ℝ} (hT : 0 < T)
    {ζ E E' D Q : ℝ → ℝ} (hζ : ContinuousOn ζ (Set.Icc 0 T))
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hD_cont : ContinuousOn D (Set.Icc 0 T))
    (hQ_cont : ContinuousOn Q (Set.Icc 0 T))
    (hE_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt E (E' s) (Set.Icc 0 T) s)
    (hineq : ∀ s ∈ Set.Icc 0 T, E' s + D s ≤ (2 * α * ζ s - lam) * E s + Q s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    E t + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * D s ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * E 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  let ζ_ext : ℝ → ℝ := fun r ↦ ζ (Set.projIcc 0 T hT.le r : ℝ)
  have hζ_ext : Continuous ζ_ext := continuous_comp_projIcc hT.le hζ
  let I : ℝ → ℝ := fun s ↦ lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ_ext r
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (lam - 2 * α * ζ_ext s) s := fun s ↦
    (((hasDerivAt_id s).const_mul lam).sub
      (((hζ_ext.integral_hasStrictDerivAt 0 s).hasDerivAt).const_mul (2 * α))).congr_deriv (by ring)
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  let M : ℝ → ℝ := fun s ↦ Real.exp (I s) * E s
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hM_cont : ContinuousOn M (Set.Icc 0 t) :=
    (Real.continuous_exp.comp hI_cont).continuousOn.mul (hE_cont.mono hsub_t)
  let φ : ℝ → ℝ := fun s ↦ Real.exp (I s) * (Q s - D s)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    (Real.continuous_exp.comp hI_cont).continuousOn.mul ((hQ_cont.sub hD_cont).mono hsub_t)
  have hM_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivWithinAt M (Real.exp (I s) * ((lam - 2 * α * ζ s) * E s + E' s)) (Set.Ioi s) s := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hE_at := (hE_deriv s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hd := (((hI_deriv s).exp).mul hE_at).hasDerivWithinAt (s := Set.Ioi s)
    rw [show ζ_ext s = ζ s from by dsimp only [ζ_ext]; rw [Set.projIcc_of_mem hT.le hsT]] at hd
    exact hd.congr_deriv (by ring)
  have hM_le : ∀ s ∈ Set.Ioo 0 t,
      Real.exp (I s) * ((lam - 2 * α * ζ s) * E s + E' s) ≤ φ s := fun s hs ↦
    mul_le_mul_of_nonneg_left (by linarith [hineq s ⟨hs.1.le, hs.2.le.trans ht.2⟩])
      (Real.exp_pos _).le
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1 hM_cont hM_deriv
    hφ_cont.integrableOn_Icc hM_le
  rw [show M 0 = E 0 by simp [M, I]] at hftc
  have hmul := mul_le_mul_of_nonneg_left hftc (Real.exp_pos (-I t)).le
  have hIt : -I t = -lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s := by
    dsimp only [I]; rw [integral_projIcc_eq hT.le ht ζ]; ring
  have hker : ∀ s ∈ Set.uIcc 0 t,
      Real.exp (-I t) * Real.exp (I s) =
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    rw [← Real.exp_add]
    congr 1
    dsimp only [I]
    rw [integral_projIcc_eq hT.le ⟨hs.1, hs.2.trans ht.2⟩ ζ, integral_projIcc_eq hT.le ht ζ,
      ← integral_sub_eq_of_Icc hs.1 hs.2 ht.2 hζ]
    ring
  have hK_cont := continuousOn_integrating_kernel lam α hT.le hζ ht
  have hint_Q : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q s)
      MeasureTheory.volume 0 t :=
    (hK_cont.mul (hQ_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hint_D : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * D s)
      MeasureTheory.volume 0 t :=
    (hK_cont.mul (hD_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hrhs : Real.exp (-I t) * (∫ s in (0 : ℝ)..t, φ s) =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q s) -
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * D s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_Q hint_D]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      dsimp only [φ]; rw [← mul_assoc, hker s hs, mul_sub]
  have hlhs : Real.exp (-I t) * (M t - E 0) = E t - Real.exp (-I t) * E 0 := by
    dsimp only [M]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hlhs, hrhs, hIt] at hmul
  linarith

/-- Integrating-factor Grönwall dissipation inequality for solutions of `IsPorousSolutionOn`. -/
theorem norm_sq_add_integrals_le_of_isPorousSolutionOn {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} {v₀ : L2Z} {T : ℝ} (hT : 0 < T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) {v : ℝ → L2Z}
    (hv : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖v t‖ ^ 2 +
        (lam / 2) * (∫ s in (0 : ℝ)..t,
          Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * ‖v s‖ ^ 2) +
        2 * lam * (∫ s in (0 : ℝ)..t,
          Real.exp (α * (p - 1) * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
            (∑' i : ℤ, |v s i| ^ (p + 1))) ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
        (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
  let P : ℝ → ℝ := fun s ↦ ∑' i : ℤ, |v s i| ^ (p + 1)
  have hP_cont : ContinuousOn P (Set.Icc 0 T) :=
    (continuous_tsum_abs_rpow (by linarith [hΦ.one_lt_p])).comp_continuousOn hv.1
  let D₁ : ℝ → ℝ := fun s ↦ (lam / 2) * ‖v s‖ ^ 2
  let D₂ : ℝ → ℝ := fun s ↦ 2 * lam * Real.exp (α * (p - 1) * ζ s) * P s
  let C_f : ℝ := 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i
  let Q : ℝ → ℝ := fun s ↦ C_f * Real.exp (-2 * α * ζ s)
  have hE_cont : ContinuousOn (fun s ↦ ‖v s‖ ^ 2) (Set.Icc 0 T) := hv.1.norm.pow 2
  have hD₁_cont : ContinuousOn D₁ (Set.Icc 0 T) := continuousOn_const.mul hE_cont
  have hD₂_cont : ContinuousOn D₂ (Set.Icc 0 T) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hζ))).mul hP_cont
  have hQ_cont : ContinuousOn Q (Set.Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hζ))
  have hineq : ∀ s ∈ Set.Icc 0 T,
      2 * ⟪porousDrift Φ hΦ lam α g (ζ s) (v s), v s⟫_ℝ + (D₁ s + D₂ s) ≤
        (2 * α * ζ s - lam) * ‖v s‖ ^ 2 + Q s := by
    intro s _
    rw [inner_porousDrift_self]
    have hcoerc := exp_neg_mul_inner_opA_phiMap_exp_smul_ge Φ hΦ h₁ α (ζ s) (v s)
    have hnonneg_B : 0 ≤ k * Real.exp (α * (p - 1) * ζ s) *
        (∑' i : ℤ, |opB (v s) i| ^ (p + 1)) :=
      mul_nonneg (mul_nonneg h₁.k_pos.le (Real.exp_pos _).le)
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hcs : 2 * Real.exp (-α * ζ s) * ⟪g, v s⟫_ℝ ≤
        (lam / 2) * ‖v s‖ ^ 2 + (8 * ‖g‖ ^ 2 / lam) * Real.exp (-2 * α * ζ s) := by
      have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm g (v s))
        (by positivity : 0 ≤ 2 * Real.exp (-α * ζ s))
      have hexp_sq : Real.exp (-(α * ζ s)) ^ 2 = Real.exp (-(2 * α * ζ s)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : 0 ≤ (lam / 2) * (‖v s‖ - (2 / lam) * Real.exp (-α * ζ s) * ‖g‖) ^ 2 +
          (6 * ‖g‖ ^ 2 / lam) * Real.exp (-2 * α * ζ s) := by positivity
      have hexpand : (lam / 2) * (‖v s‖ - (2 / lam) * Real.exp (-α * ζ s) * ‖g‖) ^ 2 +
          (6 * ‖g‖ ^ 2 / lam) * Real.exp (-2 * α * ζ s) =
          (lam / 2) * ‖v s‖ ^ 2 + (8 * ‖g‖ ^ 2 / lam) * Real.exp (-2 * α * ζ s) -
            2 * Real.exp (-α * ζ s) * (‖g‖ * ‖v s‖) := by
        have hne : lam ≠ 0 := hlam.ne'; field_simp; rw [← hexp_sq]; ring
      linarith
    dsimp only [D₁, D₂, P, Q, C_f]; linarith
  have hgr := integratingFactor_gronwall_on_Icc (D := fun s ↦ D₁ s + D₂ s) hT hζ hE_cont
    (hD₁_cont.add hD₂_cont) hQ_cont
    (fun s hs ↦ hasDerivWithinAt_norm_sq_of_isPorousSolutionOn Φ hΦ lam α g hv hs) hineq ht
  rw [hv.2.1] at hgr
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hK_cont := continuousOn_integrating_kernel lam α hT.le hζ ht
  have hint1 : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * D₁ s)
      MeasureTheory.volume 0 t :=
    (hK_cont.mul (hD₁_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * D₂ s)
      MeasureTheory.volume 0 t :=
    (hK_cont.mul (hD₂_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hlhs_split : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * (D₁ s + D₂ s)) =
      (lam / 2) * (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * ‖v s‖ ^ 2) +
      2 * lam * (∫ s in (0 : ℝ)..t,
        Real.exp (α * (p - 1) * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * P s) := by
    simp_rw [mul_add]; rw [intervalIntegral.integral_add hint1 hint2]; congr 1
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [D₁]; ring
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hexp : Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
          Real.exp (α * (p - 1) * ζ s) =
          Real.exp (α * (p - 1) * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [D₂]
      calc Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
            (2 * lam * Real.exp (α * (p - 1) * ζ s) * P s)
          = 2 * lam * ((Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
              Real.exp (α * (p - 1) * ζ s)) * P s) := by ring
        _ = 2 * lam * (Real.exp (α * (p - 1) * ζ s - lam * (t - s) +
              2 * α * ∫ r in s..t, ζ r) * P s) := by rw [hexp]
  have hrhs_split : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q s) =
      C_f * ∫ s in (0 : ℝ)..t,
        Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [Q]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [hlhs_split, hrhs_split] at hgr
  linarith

/-- The path-dependent forcing constant `η` in the uniform `[0, T]` energy bound. -/
def porousEta (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ζ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
    sSup ((fun t ↦ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) *
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * α * ζ s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ r)) ''
      Set.Icc 0 T)

theorem porousEta_def :
    porousEta = fun lam α g a ζ T ↦
      (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
        sSup ((fun t ↦ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ r)) ''
          Set.Icc 0 T) := by
  rfl

@[simp, grind =]
theorem porousEta_apply (lam α : ℝ) (g : L2Z) (a : ℤ → ℝ) (ζ : ℝ → ℝ) (T : ℝ) :
    porousEta lam α g a ζ T =
      (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
        sSup ((fun t ↦ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ r)) ''
          Set.Icc 0 T) := by
  rfl

private lemma continuousOn_porousEta_kernel (lam α : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) *
      ∫ s in (0 : ℝ)..t,
        Real.exp (-2 * α * ζ s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ r)) (Set.Icc 0 T) := by
  let ζ_ext : ℝ → ℝ := fun r ↦ ζ (Set.projIcc 0 T hT r : ℝ)
  have hζ_ext : Continuous ζ_ext := continuous_comp_projIcc hT hζ
  have hprim1 : Continuous (fun s ↦ ∫ r in (0 : ℝ)..s, ζ_ext r) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((hζ_ext.integral_hasStrictDerivAt 0 s).hasDerivAt).continuousAt
  let J_ext : ℝ → ℝ := fun s ↦ Real.exp (-2 * α * ζ_ext s + lam * s -
    2 * α * ∫ r in (0 : ℝ)..s, ζ_ext r)
  have hJ_ext : Continuous J_ext :=
    Real.continuous_exp.comp ((((continuous_const.mul hζ_ext).add
      (continuous_const.mul continuous_id)).sub (continuous_const.mul hprim1)))
  have hprim2 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, J_ext s) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((hJ_ext.integral_hasStrictDerivAt 0 t).hasDerivAt).continuousAt
  have hfull : Continuous (fun t ↦ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ_ext s) *
      ∫ s in (0 : ℝ)..t, J_ext s) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add
      (continuous_const.mul hprim1))).mul hprim2
  refine hfull.continuousOn.congr fun t ht ↦ ?_
  congr 1
  · rw [integral_projIcc_eq hT ht ζ]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [J_ext, ζ_ext]
    rw [Set.projIcc_of_mem hT hsT, integral_projIcc_eq hT hsT ζ]

/-- Nonnegativity of `porousEta` when `0 < lam`, `∀ i, 0 ≤ a i`, `0 ≤ T`, and `ζ` is continuous on
`Set.Icc 0 T`. -/
theorem porousEta_nonneg {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) {ζ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hζ : ContinuousOn ζ (Set.Icc 0 T)) :
    0 ≤ porousEta lam α g a ζ T := by
  rw [porousEta_apply]
  have hC : 0 ≤ 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (tsum_nonneg ha))
  have hbdd : BddAbove _ :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_porousEta_kernel lam α hT hζ)).bddAbove
  exact mul_nonneg hC (le_csSup hbdd ⟨0, ⟨le_rfl, hT⟩, by simp⟩)

/-- Monotonicity of `porousEta` in the time horizon `T`. -/
theorem porousEta_mono {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) {ζ : ℝ → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) :
    porousEta lam α g a ζ t ≤ porousEta lam α g a ζ T := by
  rw [porousEta_apply, porousEta_apply]
  have hC : 0 ≤ 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (tsum_nonneg ha))
  have hbdd : BddAbove ((fun u ↦ Real.exp (-lam * u + 2 * α * ∫ s in (0 : ℝ)..u, ζ s) *
      ∫ s in (0 : ℝ)..u,
        Real.exp (-2 * α * ζ s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ r)) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_porousEta_kernel lam α (ht.trans htT) hζ)).bddAbove
  exact mul_le_mul_of_nonneg_left (csSup_le_csSup hbdd ⟨0, ⟨0, ⟨le_rfl, ht⟩, by simp⟩⟩
    (Set.image_mono (Set.Icc_subset_Icc_right htT))) hC

/-- Uniform `[0, T]` energy bound `‖v t‖ ^ 2 ≤ ‖v₀‖ ^ 2 * exp (2 |α| ∫_0^T |ζ|) + porousEta` for
solutions of `IsPorousSolutionOn`. -/
theorem norm_sq_le_exp_mul_add_porousEta {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (g : L2Z) {ζ : ℝ → ℝ} {v₀ : L2Z} {T : ℝ} (hT : 0 < T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) {v : ℝ → L2Z}
    (hv : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖v t‖ ^ 2 ≤
      ‖v₀‖ ^ 2 * Real.exp (2 * |α| * ∫ s in (0 : ℝ)..T, |ζ s|) +
        porousEta lam α g a ζ T := by
  have hdiss := norm_sq_add_integrals_le_of_isPorousSolutionOn Φ hΦ h₁ hlam α g hT hζ hv ht
  have hI1_nonneg : 0 ≤ (lam / 2) * (∫ s in (0 : ℝ)..t,
      Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * ‖v s‖ ^ 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
  have hI2_nonneg : 0 ≤ 2 * lam * (∫ s in (0 : ℝ)..t,
      Real.exp (α * (p - 1) * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
        (∑' i : ℤ, |v s i| ^ (p + 1))) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have hexp1 : Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 ≤
      ‖v₀‖ ^ 2 * Real.exp (2 * |α| * ∫ s in (0 : ℝ)..T, |ζ s|) := by
    rw [mul_comm _ (‖v₀‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hlam_t : -lam * t ≤ 0 := by nlinarith [ht.1]
    have habs_int : 2 * α * (∫ s in (0 : ℝ)..t, ζ s) ≤ 2 * |α| * ∫ s in (0 : ℝ)..t, |ζ s| :=
      (le_abs_self _).trans ((by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two] :
        |2 * α * ∫ s in (0 : ℝ)..t, ζ s| = 2 * |α| * |∫ s in (0 : ℝ)..t, ζ s|).trans_le
        (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht.1)
          (by positivity)))
    have hmono_int := integral_nonneg_mono_Icc ht hζ.abs fun _ _ ↦ abs_nonneg _
    linarith [mul_le_mul_of_nonneg_left hmono_int (by positivity : 0 ≤ 2 * |α|)]
  have hfac : (∫ s in (0 : ℝ)..t,
        Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r)) =
      Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-2 * α * ζ s + lam * s - 2 * α * ∫ r in (0 : ℝ)..s, ζ r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [← Real.exp_add]
    congr 1
    rw [← integral_sub_eq_of_Icc hs.1 hs.2 ht.2 hζ]; ring
  have hC : 0 ≤ 8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i :=
    add_nonneg (by positivity) (mul_nonneg zero_le_two (tsum_nonneg h₁.nonneg))
  have hbdd : BddAbove _ :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_porousEta_kernel lam α hT.le hζ)).bddAbove
  have hexp2 : (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
        (∫ s in (0 : ℝ)..t,
          Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r)) ≤
      porousEta lam α g a ζ T := by
    rw [hfac, porousEta_apply]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t, ht, rfl⟩) hC
  linarith

/-! ### Uniqueness, Continuous Dependence, Global Existence, and Cocycle Flow -/

private lemma gronwall_on_Icc_of_derivWithin {T K ε : ℝ} {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (hbound : ∀ t ∈ Set.Icc 0 T, f' t ≤ K * f t + ε) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t ≤ gronwallBound (f 0) K ε t := by
  have hr_slope : ∀ x ∈ Set.Ico 0 T, ∀ r, f' x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := by
    intro x hx r hr
    have hmem : Set.Icc 0 T ∈ 𝓝[≥] x :=
      Filter.mem_inf_of_inter (Iio_mem_nhds hx.2) (Filter.mem_principal_self _)
        fun y hy ↦ ⟨hx.1.trans hy.2, hy.1.le⟩
    exact ((hf_deriv x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin hmem).liminf_right_slope_le hr
  simpa using le_gronwallBound_of_liminf_deriv_right_le hf_cont hr_slope le_rfl
    (fun x hx ↦ hbound x ⟨hx.1, hx.2.le⟩) t ht

/-- Difference energy inequality `‖X t - Y t‖ ^ 2 ≤ exp (ϱ * T) * ‖u₀ - v₀‖ ^ 2` on `[0, T]`. -/
theorem norm_sub_sq_le_exp_mul {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} {u₀ v₀ : L2Z}
    {T Z R : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hζ_bd : ∀ t ∈ Set.Icc 0 T, |ζ t| ≤ Z)
    {X Y : ℝ → L2Z} (hX : IsPorousSolutionOn Φ hΦ lam α g ζ u₀ T X)
    (hY : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T Y)
    (hX_bd : ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ R) (hY_bd : ∀ t ∈ Set.Icc 0 T, ‖Y t‖ ≤ R) :
    let L := 4 * c₁ * (1 + Real.exp (|α| * (p - 1) * Z) * (2 * R) ^ (p - 1))
    let ϱ := 2 * (L + |α| * Z)
    ∀ t ∈ Set.Icc 0 T, ‖X t - Y t‖ ^ 2 ≤ Real.exp (ϱ * T) * ‖u₀ - v₀‖ ^ 2 := by
  intro L ϱ t ht
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
  have hc₁ : 0 ≤ c₁ := hΦ.c₁_pos.le
  have hZ : 0 ≤ Z := (abs_nonneg (ζ 0)).trans (hζ_bd 0 ⟨le_rfl, hT.le⟩)
  have hϱ_nn : 0 ≤ ϱ := by dsimp only [ϱ, L]; positivity
  let f : ℝ → ℝ := fun s ↦ ‖X s - Y s‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦ 2 * ⟪X s - Y s,
    porousDrift Φ hΦ lam α g (ζ s) (X s) - porousDrift Φ hΦ lam α g (ζ s) (Y s)⟫_ℝ
  have hbound : ∀ s ∈ Set.Icc 0 T, f' s ≤ ϱ * f s + 0 := by
    intro s hs
    have hz := hζ_bd s hs; have hXs := hX_bd s hs; have hYs := hY_bd s hs
    have he_pos : 0 < Real.exp (α * ζ s) := Real.exp_pos _
    have he_inv : Real.exp (-α * ζ s) * Real.exp (α * ζ s) = 1 := by
      rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ he_pos.ne']
    have he_pow : (Real.exp (α * ζ s) * (‖X s‖ + ‖Y s‖)) ^ (p - 1) =
        Real.exp (α * (p - 1) * ζ s) * (‖X s‖ + ‖Y s‖) ^ (p - 1) := by
      rw [Real.mul_rpow he_pos.le (by positivity), ← Real.exp_mul]; ring_nf
    have hsplit : porousDrift Φ hΦ lam α g (ζ s) (X s) - porousDrift Φ hΦ lam α g (ζ s) (Y s) =
        -(Real.exp (-α * ζ s) • (opA (phiMap Φ hΦ (Real.exp (α * ζ s) • X s)) -
            opA (phiMap Φ hΦ (Real.exp (α * ζ s) • Y s)))) +
          (α * ζ s - lam) • (X s - Y s) -
          (lam * Real.exp (α * (p - 1) * ζ s)) •
            (powSignMap p hΦ.one_lt_p (X s) - powSignMap p hΦ.one_lt_p (Y s)) := by
      simp only [porousDrift_apply, smul_sub]; abel
    have hA_cs : -2 * Real.exp (-α * ζ s) *
          ⟪X s - Y s, opA (phiMap Φ hΦ (Real.exp (α * ζ s) • X s)) -
            opA (phiMap Φ hΦ (Real.exp (α * ζ s) • Y s))⟫_ℝ ≤
        2 * L * ‖X s - Y s‖ ^ 2 := by
      have h1 : -⟪X s - Y s, opA (phiMap Φ hΦ (Real.exp (α * ζ s) • X s)) -
            opA (phiMap Φ hΦ (Real.exp (α * ζ s) • Y s))⟫_ℝ ≤
          ‖X s - Y s‖ * ‖opA (phiMap Φ hΦ (Real.exp (α * ζ s) • X s)) -
            opA (phiMap Φ hΦ (Real.exp (α * ζ s) • Y s))‖ := by
        rw [← inner_neg_right]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      have hA := norm_opA_phiMap_sub_le Φ hΦ (Real.exp (α * ζ s) • X s) (Real.exp (α * ζ s) • Y s)
      rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos he_pos,
        ← mul_add, he_pow] at hA
      have hexp_le : Real.exp (α * (p - 1) * ζ s) ≤ Real.exp (|α| * (p - 1) * Z) := by
        refine Real.exp_le_exp.mpr ?_
        calc α * (p - 1) * ζ s ≤ |α * (p - 1) * ζ s| := le_abs_self _
          _ = |α| * (p - 1) * |ζ s| := by rw [abs_mul, abs_mul, abs_of_nonneg hp1]
          _ ≤ |α| * (p - 1) * Z := by gcongr
      have hsum_le : (‖X s‖ + ‖Y s‖) ^ (p - 1) ≤ (2 * R) ^ (p - 1) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp1
      have hL_step :
          4 * c₁ * (1 + Real.exp (α * (p - 1) * ζ s) * (‖X s‖ + ‖Y s‖) ^ (p - 1)) ≤ L := by
        dsimp only [L]; gcongr
      calc -2 * Real.exp (-α * ζ s) *
              ⟪X s - Y s, opA (phiMap Φ hΦ (Real.exp (α * ζ s) • X s)) -
                opA (phiMap Φ hΦ (Real.exp (α * ζ s) • Y s))⟫_ℝ
          = 2 * Real.exp (-α * ζ s) * (-⟪X s - Y s,
              opA (phiMap Φ hΦ (Real.exp (α * ζ s) • X s)) -
                opA (phiMap Φ hΦ (Real.exp (α * ζ s) • Y s))⟫_ℝ) := by ring
        _ ≤ 2 * Real.exp (-α * ζ s) * (‖X s - Y s‖ *
              (4 * c₁ * (1 + Real.exp (α * (p - 1) * ζ s) * (‖X s‖ + ‖Y s‖) ^ (p - 1)) *
                (Real.exp (α * ζ s) * ‖X s - Y s‖))) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))) (by positivity)
        _ = 2 * (Real.exp (-α * ζ s) * Real.exp (α * ζ s)) *
              (4 * c₁ * (1 + Real.exp (α * (p - 1) * ζ s) * (‖X s‖ + ‖Y s‖) ^ (p - 1))) *
              ‖X s - Y s‖ ^ 2 := by ring
        _ ≤ 2 * L * ‖X s - Y s‖ ^ 2 := by rw [he_inv, mul_one]; gcongr
    have hlin_le : 2 * (α * ζ s - lam) * ‖X s - Y s‖ ^ 2 ≤ 2 * (|α| * Z) * ‖X s - Y s‖ ^ 2 := by
      have haz : α * ζ s - lam ≤ |α| * Z :=
        (show α * ζ s - lam ≤ α * ζ s by linarith).trans ((le_abs_self _).trans
          (by rw [abs_mul]; gcongr))
      nlinarith [sq_nonneg ‖X s - Y s‖]
    have hpows_nn : 0 ≤ 2 * (lam * Real.exp (α * (p - 1) * ζ s)) *
        ⟪X s - Y s, powSignMap p hΦ.one_lt_p (X s) - powSignMap p hΦ.one_lt_p (Y s)⟫_ℝ := by
      rw [real_inner_comm]
      exact mul_nonneg (by positivity) (inner_powSignMap_sub_nonneg p hΦ.one_lt_p (X s) (Y s))
    dsimp only [f', f, ϱ]
    rw [hsplit, inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hgr := gronwall_on_Icc_of_derivWithin ((hX.1.sub hY.1).norm.pow 2)
    (fun s hs ↦ ((hX.2.2 s hs).sub (hY.2.2 s hs)).norm_sq) hbound ht
  change f t ≤ gronwallBound (f 0) ϱ 0 t at hgr
  rw [gronwallBound_ε0, show f 0 = ‖u₀ - v₀‖ ^ 2 by simp [f, hX.2.1, hY.2.1]] at hgr
  exact hgr.trans (by
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hϱ_nn)) (sq_nonneg _))

/-- Difference energy perturbation inequality with uniform `(K, C)` depending only on `(Z, R)`. -/
theorem norm_sub_sq_le_gronwall_perturbation {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (lam α : ℝ) (g : L2Z) {T Z R : ℝ} (_hT : 0 < T)
    (hZ : 0 ≤ Z) (hR : 0 ≤ R) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
      ∀ {ζ₁ ζ₂ : ℝ → ℝ} {u₀ v₀ : L2Z} {X Y : ℝ → L2Z} {δ : ℝ},
        (∀ t ∈ Set.Icc 0 T, |ζ₁ t| ≤ Z) → (∀ t ∈ Set.Icc 0 T, |ζ₂ t| ≤ Z) →
        IsPorousSolutionOn Φ hΦ lam α g ζ₁ u₀ T X →
        IsPorousSolutionOn Φ hΦ lam α g ζ₂ v₀ T Y →
        (∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ R) → (∀ t ∈ Set.Icc 0 T, ‖Y t‖ ≤ R) →
        (∀ t ∈ Set.Icc 0 T, |ζ₁ t - ζ₂ t| ≤ δ) → 0 ≤ δ →
        ∀ t ∈ Set.Icc 0 T,
          ‖X t - Y t‖ ^ 2 ≤ gronwallBound (‖u₀ - v₀‖ ^ 2) K (C * δ ^ 2) T := by
  obtain ⟨Cz, hCz_nn, hCz⟩ := exists_porousDrift_lip_left Φ hΦ lam α g Z R hR
  let L := porousLipConst p c₁ lam α Z R
  have hL_nn : 0 ≤ L := porousLipConst_nonneg hΦ.one_lt_p hΦ.c₁_pos lam α hZ hR
  refine ⟨2 * L + 1, Cz ^ 2, by positivity, by positivity,
    fun {ζ₁ ζ₂ u₀ v₀ X Y δ} hζ₁_bd hζ₂_bd hX hY hX_bd hY_bd hδ_bd hδ_nn t ht ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ ‖X s - Y s‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦ 2 * ⟪X s - Y s,
    porousDrift Φ hΦ lam α g (ζ₁ s) (X s) - porousDrift Φ hΦ lam α g (ζ₂ s) (Y s)⟫_ℝ
  have hbound : ∀ s ∈ Set.Icc 0 T, f' s ≤ (2 * L + 1) * f s + Cz ^ 2 * δ ^ 2 := by
    intro s hs
    have hsplit : porousDrift Φ hΦ lam α g (ζ₁ s) (X s) - porousDrift Φ hΦ lam α g (ζ₂ s) (Y s) =
        (porousDrift Φ hΦ lam α g (ζ₁ s) (X s) - porousDrift Φ hΦ lam α g (ζ₁ s) (Y s)) +
          (porousDrift Φ hΦ lam α g (ζ₁ s) (Y s) - porousDrift Φ hΦ lam α g (ζ₂ s) (Y s)) := by
      abel
    have hd1 := norm_porousDrift_sub_on_closedBall_le Φ hΦ lam α g (hζ₁_bd s hs)
      (by simpa using hX_bd s hs) (by simpa using hY_bd s hs)
    have hd2 := (hCz (hζ₁_bd s hs) (hζ₂_bd s hs) (hY_bd s hs)).trans
      (mul_le_mul_of_nonneg_left (hδ_bd s hs) hCz_nn)
    have hcs1 : 2 * ⟪X s - Y s, porousDrift Φ hΦ lam α g (ζ₁ s) (X s) -
          porousDrift Φ hΦ lam α g (ζ₁ s) (Y s)⟫_ℝ ≤ 2 * L * ‖X s - Y s‖ ^ 2 := by
      have h := (real_inner_le_norm (X s - Y s) (porousDrift Φ hΦ lam α g (ζ₁ s) (X s) -
        porousDrift Φ hΦ lam α g (ζ₁ s) (Y s))).trans
        (mul_le_mul_of_nonneg_left hd1 (norm_nonneg _))
      nlinarith [norm_nonneg (X s - Y s)]
    have hcs2 : 2 * ⟪X s - Y s, porousDrift Φ hΦ lam α g (ζ₁ s) (Y s) -
          porousDrift Φ hΦ lam α g (ζ₂ s) (Y s)⟫_ℝ ≤ ‖X s - Y s‖ ^ 2 + Cz ^ 2 * δ ^ 2 := by
      have h := (real_inner_le_norm (X s - Y s) (porousDrift Φ hΦ lam α g (ζ₁ s) (Y s) -
        porousDrift Φ hΦ lam α g (ζ₂ s) (Y s))).trans
        (mul_le_mul_of_nonneg_left hd2 (norm_nonneg _))
      nlinarith [sq_nonneg (‖X s - Y s‖ - Cz * δ)]
    dsimp only [f', f]; rw [hsplit, inner_add_right]; linarith
  have hgr := gronwall_on_Icc_of_derivWithin ((hX.1.sub hY.1).norm.pow 2)
    (fun s hs ↦ ((hX.2.2 s hs).sub (hY.2.2 s hs)).norm_sq) hbound ht
  change f t ≤ gronwallBound (f 0) (2 * L + 1) (Cz ^ 2 * δ ^ 2) t at hgr
  rw [show f 0 = ‖u₀ - v₀‖ ^ 2 by simp [f, hX.2.1, hY.2.1]] at hgr
  exact hgr.trans (gronwallBound_mono (sq_nonneg _) (by positivity) (by positivity) ht.2)

/-- Pathwise uniqueness of `IsPorousSolutionOn` on `Set.Icc 0 T`. -/
theorem isPorousSolutionOn_unique {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂)
    (lam α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} {v₀ : L2Z} {T : ℝ} (hT : 0 < T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) {X Y : ℝ → L2Z}
    (hX : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T X)
    (hY : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T Y) :
    ∀ t ∈ Set.Icc 0 T, X t = Y t := by
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ
  obtain ⟨RX, hRX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX.1
  obtain ⟨RY, hRY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY.1
  let Z₀ := max 0 Z
  let R := max 0 (max RX RY)
  obtain ⟨K, C, _, _, hpert⟩ := norm_sub_sq_le_gronwall_perturbation Φ hΦ lam α g hT
    (le_max_left 0 Z) (le_max_left 0 (max RX RY))
  intro t ht
  have hZ₀ : ∀ s ∈ Set.Icc 0 T, |ζ s| ≤ Z₀ := fun s hs ↦
    (Real.norm_eq_abs (ζ s) ▸ hZ s hs).trans (le_max_right 0 Z)
  have h0 := hpert hZ₀ hZ₀ hX hY
    (fun s hs ↦ (hRX s hs).trans ((le_max_left RX RY).trans (le_max_right 0 _)))
    (fun s hs ↦ (hRY s hs).trans ((le_max_right RX RY).trans (le_max_right 0 _)))
    (fun _ _ ↦ by simp) le_rfl t ht
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, gronwallBound_ε0_δ0] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

/-! ### Weighted Spatial Cutoff Tail Estimates -/

private def cutoffCLM (χ : ℤ → ℝ) (hχ₀ : ∀ i, 0 ≤ χ i) (hχ₁ : ∀ i, χ i ≤ 1) :
    L2Z →L[ℝ] L2Z :=
  let hbd : ∃ C : ℝ, ∀ i, |χ i| ≤ C := ⟨1, fun i ↦ by rw [abs_of_nonneg (hχ₀ i)]; exact hχ₁ i⟩
  let f : L2Z →ₗ[ℝ] L2Z :=
    { toFun := cutoffMul χ hbd
      map_add' := fun x y ↦ by ext i; simp [cutoffMul_apply]; ring
      map_smul' := fun c x ↦ by ext i; simp [cutoffMul_apply]; ring }
  LinearMap.mkContinuous f 1 fun x ↦ by
    change ‖cutoffMul χ hbd x‖ ≤ 1 * ‖x‖
    refine norm_lp_le_const_mul zero_le_one fun i ↦ ?_
    rw [cutoffMul_apply, abs_mul, abs_of_nonneg (hχ₀ i)]
    exact mul_le_mul_of_nonneg_right (hχ₁ i) (abs_nonneg _)

private lemma inner_cutoffCLM_symm (χ : ℤ → ℝ) (hχ₀ : ∀ i, 0 ≤ χ i) (hχ₁ : ∀ i, χ i ≤ 1)
    (u v : L2Z) :
    ⟪u, cutoffCLM χ hχ₀ hχ₁ v⟫_ℝ = ⟪v, cutoffCLM χ hχ₀ hχ₁ u⟫_ℝ := by
  rw [inner_eq_tsum, inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  simp only [cutoffCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    cutoffMul_apply]
  ring

private lemma inner_powSignMap_cutoffMul_nonneg {p : ℝ} (hp : 1 < p) (χ : ℤ → ℝ)
    (hχ₀ : ∀ i, 0 ≤ χ i) (hχbd : ∃ C : ℝ, ∀ i, |χ i| ≤ C) (u : L2Z) :
    0 ≤ ⟪powSignMap p hp u, cutoffMul χ hχbd u⟫_ℝ := by
  rw [inner_eq_tsum]
  refine tsum_nonneg fun i ↦ ?_
  rw [powSignMap_apply, cutoffMul_apply]
  have h0 : 0 ≤ χ i * (|u i| ^ (p - 1) * (u i * u i)) :=
    mul_nonneg (hχ₀ i) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_self_nonneg _))
  exact h0.trans_eq (by ring)

/-- Weighted spatial cutoff Grönwall tail inequality for solutions of `IsPorousSolutionOn`. -/
theorem tsum_cutoff_mul_sq_le_of_isPorousSolutionOn {p c₁ c₂ k : ℝ} {a : ℤ → ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (g : L2Z) {ζ : ℝ → ℝ} {v₀ : L2Z} {T : ℝ} (hT : 0 < T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) {v : ℝ → L2Z}
    (hv : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v) {χ : ℤ → ℝ} (hχ₀ : ∀ i, 0 ≤ χ i)
    (hχ₁ : ∀ i, χ i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hχ_lip : ∀ i : ℤ, |χ (i + 1) - χ i| ≤ δ)
    (N : ℕ) (hχ_zero : ∀ i : ℤ, |i| < (N : ℤ) → χ i = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑' i : ℤ, χ i * (v t i) ^ 2 ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
        4 * δ * c₁ * (∫ s in (0 : ℝ)..t,
          Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
            (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * ∑' i : ℤ, |v s i| ^ (p + 1))) +
        (∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
  have hχbd : ∃ C : ℝ, ∀ i, |χ i| ≤ C := ⟨1, fun i ↦ by rw [abs_of_nonneg (hχ₀ i)]; exact hχ₁ i⟩
  let M : L2Z →L[ℝ] L2Z := cutoffCLM χ hχ₀ hχ₁
  have hM_apply : ∀ u : L2Z, M u = cutoffMul χ hχbd u := fun _ ↦ rfl
  let E : ℝ → ℝ := fun s ↦ ⟪v s, M (v s)⟫_ℝ
  let E' : ℝ → ℝ := fun s ↦ 2 * ⟪porousDrift Φ hΦ lam α g (ζ s) (v s), M (v s)⟫_ℝ
  have hE_eq : ∀ s : ℝ, E s = ∑' i : ℤ, χ i * (v s i) ^ 2 := fun s ↦ by
    dsimp only [E]
    rw [inner_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    rw [hM_apply, cutoffMul_apply]; ring
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := hv.1.inner (M.continuous.comp_continuousOn hv.1)
  have hE_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt E (E' s) (Set.Icc 0 T) s := by
    intro s hs
    have hd1 := hv.2.2 s hs
    have hd2 : HasDerivWithinAt (fun r ↦ M (v r)) (M (porousDrift Φ hΦ lam α g (ζ s) (v s)))
        (Set.Icc 0 T) s := M.hasFDerivAt.comp_hasDerivWithinAt s hd1
    have hinner := hd1.inner ℝ hd2
    have hsym : ⟪v s, M (porousDrift Φ hΦ lam α g (ζ s) (v s))⟫_ℝ =
        ⟪porousDrift Φ hΦ lam α g (ζ s) (v s), M (v s)⟫_ℝ :=
      inner_cutoffCLM_symm χ hχ₀ hχ₁ (v s) _
    exact hinner.congr_deriv (by dsimp only [E']; rw [hsym]; ring)
  let P : ℝ → ℝ := fun s ↦ ∑' i : ℤ, |v s i| ^ (p + 1)
  have hP_cont : ContinuousOn P (Set.Icc 0 T) :=
    (continuous_tsum_abs_rpow (by linarith [hΦ.one_lt_p])).comp_continuousOn hv.1
  let Q₁ : ℝ → ℝ := fun s ↦ 4 * δ * c₁ * (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * P s)
  let C_tail : ℝ := ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0
  let Q : ℝ → ℝ := fun s ↦ Q₁ s + C_tail * Real.exp (-2 * α * ζ s)
  have hQ₁_cont : ContinuousOn Q₁ (Set.Icc 0 T) :=
    continuousOn_const.mul ((hv.1.norm.pow 2).add
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hζ)).mul hP_cont))
  have hQ_cont : ContinuousOn Q (Set.Icc 0 T) :=
    hQ₁_cont.add (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hζ)))
  have hs_a : Summable a := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (h₁.nonneg _)] using h₁.memℓp.summable (by simp)
  have hs_g2 : Summable fun i : ℤ ↦ (g i) ^ 2 := summable_sq g
  have hs_a_tail : Summable fun i : ℤ ↦ if (N : ℤ) ≤ |i| then a i else 0 :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact h₁.nonneg i; exact le_rfl])
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact h₁.nonneg i]) hs_a
  have hs_g2_tail : Summable fun i : ℤ ↦ if (N : ℤ) ≤ |i| then (g i) ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hs_g2
  have hs_chi_a : Summable fun i : ℤ ↦ χ i * a i :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hχ₀ i) (h₁.nonneg i))
      (fun i ↦ mul_le_of_le_one_left (h₁.nonneg i) (hχ₁ i)) hs_a
  have htail_split : C_tail =
      2 * (∑' i : ℤ, if (N : ℤ) ≤ |i| then a i else 0) +
        (1 / lam) * (∑' i : ℤ, if (N : ℤ) ≤ |i| then (g i) ^ 2 else 0) := by
    dsimp only [C_tail]
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_a_tail.mul_left 2).tsum_add
      (hs_g2_tail.mul_left (1 / lam))]
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> ring
  have hineq : ∀ s ∈ Set.Icc 0 T, E' s + 0 ≤ (2 * α * ζ s - lam) * E s + Q s := by
    intro s _
    rw [add_zero]
    dsimp only [E']
    have he_pos : 0 < Real.exp (α * ζ s) := Real.exp_pos _
    have hexp_inv : (Real.exp (α * ζ s))⁻¹ = Real.exp (-α * ζ s) := by
      rw [neg_mul, Real.exp_neg]
    have hexp_p1 : (Real.exp (α * ζ s)) ^ (p - 1) = Real.exp (α * (p - 1) * ζ s) := by
      rw [← Real.exp_mul]; ring_nf
    have hexp_p : Real.exp (-α * ζ s) * (Real.exp (α * ζ s)) ^ p =
        Real.exp (α * (p - 1) * ζ s) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    have hexp_neg2 : (Real.exp (α * ζ s)) ^ (-2 : ℝ) = Real.exp (-2 * α * ζ s) := by
      rw [← Real.exp_mul]; ring_nf
    have hexp_sq : Real.exp (-α * ζ s) ^ 2 = Real.exp (-2 * α * ζ s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsplit : 2 * ⟪porousDrift Φ hΦ lam α g (ζ s) (v s), M (v s)⟫_ℝ =
        -2 * Real.exp (-α * ζ s) *
            ⟪opA (phiMap Φ hΦ (Real.exp (α * ζ s) • v s)), cutoffMul χ hχbd (v s)⟫_ℝ +
          2 * (α * ζ s - lam) * E s -
          2 * lam * Real.exp (α * (p - 1) * ζ s) *
            ⟪powSignMap p hΦ.one_lt_p (v s), cutoffMul χ hχbd (v s)⟫_ℝ +
          2 * Real.exp (-α * ζ s) * ⟪g, cutoffMul χ hχbd (v s)⟫_ℝ := by
      rw [porousDrift_apply, inner_add_left, inner_sub_left, inner_add_left, inner_neg_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hM_apply]
      dsimp only [E]
      rw [hM_apply]
      ring
    have hA_eq := inner_opA_phiMap_cutoff Φ hΦ (Real.exp (α * ζ s) • v s) (v s) χ hχbd
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hA_eq
    have hA_comm := abs_tsum_diff_phiMap_cutoff_le Φ hΦ he_pos.le hδ hχ_lip (v s)
    have hA_comm_bd : -2 * Real.exp (-α * ζ s) *
          (∑' i : ℤ, (Φ (Real.exp (α * ζ s) * v s (i + 1)) -
            Φ (Real.exp (α * ζ s) * v s i)) * (χ (i + 1) - χ i) * v s (i + 1)) ≤ Q₁ s := by
      have h1 : -(∑' i : ℤ, (Φ (Real.exp (α * ζ s) * v s (i + 1)) -
            Φ (Real.exp (α * ζ s) * v s i)) * (χ (i + 1) - χ i) * v s (i + 1)) ≤
          2 * δ * c₁ * (Real.exp (α * ζ s) * ‖v s‖ ^ 2 +
            Real.exp (α * ζ s) ^ p * P s) := (neg_le_abs _).trans hA_comm
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.exp (-α * ζ s))
      have hlhs : -2 * Real.exp (-α * ζ s) *
            (∑' i : ℤ, (Φ (Real.exp (α * ζ s) * v s (i + 1)) -
              Φ (Real.exp (α * ζ s) * v s i)) * (χ (i + 1) - χ i) * v s (i + 1)) =
          2 * Real.exp (-α * ζ s) * (-(∑' i : ℤ, (Φ (Real.exp (α * ζ s) * v s (i + 1)) -
              Φ (Real.exp (α * ζ s) * v s i)) * (χ (i + 1) - χ i) * v s (i + 1))) := by ring
      have he_cancel : Real.exp (-α * ζ s) * Real.exp (α * ζ s) = 1 := by
        rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ he_pos.ne']
      have hrhs : 2 * Real.exp (-α * ζ s) * (2 * δ * c₁ * (Real.exp (α * ζ s) * ‖v s‖ ^ 2 +
            Real.exp (α * ζ s) ^ p * P s)) = Q₁ s := by
        calc 2 * Real.exp (-α * ζ s) * (2 * δ * c₁ * (Real.exp (α * ζ s) * ‖v s‖ ^ 2 +
              Real.exp (α * ζ s) ^ p * P s))
            = 4 * δ * c₁ * ((Real.exp (-α * ζ s) * Real.exp (α * ζ s)) * ‖v s‖ ^ 2 +
                (Real.exp (-α * ζ s) * Real.exp (α * ζ s) ^ p) * P s) := by ring
          _ = Q₁ s := by rw [he_cancel, one_mul, hexp_p]
      rw [hlhs]; exact h2.trans_eq hrhs
    have hA_coerc_raw := inner_opA_phiMap_cutoff_ge Φ hΦ h₁ he_pos hχ₀ hχ₁ (v s)
    have hB_nn : 0 ≤ k * (Real.exp (α * ζ s)) ^ (p - 1) * ∑' i : ℤ, χ i * |opB (v s) i| ^ (p + 1) :=
      mul_nonneg (mul_nonneg h₁.k_pos.le (Real.rpow_nonneg he_pos.le _))
        (tsum_nonneg fun i ↦ mul_nonneg (hχ₀ i) (Real.rpow_nonneg (abs_nonneg _) _))
    have hchi_a_le : ∑' i : ℤ, χ i * a i ≤ ∑' i : ℤ, if (N : ℤ) ≤ |i| then a i else 0 := by
      refine hs_chi_a.tsum_le_tsum (fun i ↦ ?_) hs_a_tail
      by_cases hi : (N : ℤ) ≤ |i|
      · simp only [hi, ↓reduceIte]; exact mul_le_of_le_one_left (h₁.nonneg i) (hχ₁ i)
      · have hzero := hχ_zero i (lt_of_not_ge hi)
        simp [hi, hzero]
    have hA_coerc_bd : -2 * Real.exp (-α * ζ s) *
          (∑' i : ℤ, χ i * (Φ (Real.exp (α * ζ s) * v s (i + 1)) -
            Φ (Real.exp (α * ζ s) * v s i)) * (v s (i + 1) - v s i)) ≤
        2 * Real.exp (-2 * α * ζ s) * ∑' i : ℤ, if (N : ℤ) ≤ |i| then a i else 0 := by
      rw [hexp_inv, hexp_neg2] at hA_coerc_raw
      have h1 : -2 * Real.exp (-α * ζ s) *
            (∑' i : ℤ, χ i * (Φ (Real.exp (α * ζ s) * v s (i + 1)) -
              Φ (Real.exp (α * ζ s) * v s i)) * (v s (i + 1) - v s i)) ≤
          2 * Real.exp (-2 * α * ζ s) * ∑' i : ℤ, χ i * a i := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hchi_a_le (by positivity))
    have hpows_nn : 0 ≤ 2 * lam * Real.exp (α * (p - 1) * ζ s) *
        ⟪powSignMap p hΦ.one_lt_p (v s), cutoffMul χ hχbd (v s)⟫_ℝ :=
      mul_nonneg (by positivity) (inner_powSignMap_cutoffMul_nonneg hΦ.one_lt_p χ hχ₀ hχbd (v s))
    have hg_bd : 2 * Real.exp (-α * ζ s) * ⟪g, cutoffMul χ hχbd (v s)⟫_ℝ ≤
        lam * E s + (1 / lam) * Real.exp (-2 * α * ζ s) *
          ∑' i : ℤ, if (N : ℤ) ≤ |i| then (g i) ^ 2 else 0 := by
      have hs_lhs : Summable fun i : ℤ ↦ 2 * Real.exp (-α * ζ s) * (g i * (χ i * v s i)) :=
        ((summable_mul g (cutoffMul χ hχbd (v s))).congr fun i ↦ by
          rw [cutoffMul_apply]).mul_left _
      have hs_rhs1 : Summable fun i : ℤ ↦ lam * (χ i * (v s i) ^ 2) :=
        ((summable_mul (v s) (cutoffMul χ hχbd (v s))).mul_left lam).congr fun i ↦ by
          rw [cutoffMul_apply]; ring
      have hs_rhs2 : Summable fun i : ℤ ↦
          (1 / lam) * Real.exp (-2 * α * ζ s) * (if (N : ℤ) ≤ |i| then (g i) ^ 2 else 0) :=
        hs_g2_tail.mul_left _
      have hpt : ∀ i : ℤ, 2 * Real.exp (-α * ζ s) * (g i * (χ i * v s i)) ≤
          lam * (χ i * (v s i) ^ 2) +
            (1 / lam) * Real.exp (-2 * α * ζ s) * (if (N : ℤ) ≤ |i| then (g i) ^ 2 else 0) := by
        intro i
        by_cases hi : (N : ℤ) ≤ |i|
        · simp only [hi, ↓reduceIte]
          have hsq : 0 ≤ χ i * (lam * (v s i - Real.exp (-α * ζ s) * g i / lam) ^ 2) :=
            mul_nonneg (hχ₀ i) (mul_nonneg hlam.le (sq_nonneg _))
          have hsub : χ i * (lam * (v s i - Real.exp (-α * ζ s) * g i / lam) ^ 2) =
              lam * (χ i * (v s i) ^ 2) +
                (1 / lam) * Real.exp (-2 * α * ζ s) * (χ i * (g i) ^ 2) -
                2 * Real.exp (-α * ζ s) * (g i * (χ i * v s i)) := by
            have h1 : χ i * (lam * (v s i - Real.exp (-α * ζ s) * g i / lam) ^ 2) =
                lam * (χ i * (v s i) ^ 2) +
                  (1 / lam) * (Real.exp (-α * ζ s) ^ 2) * (χ i * (g i) ^ 2) -
                  2 * Real.exp (-α * ζ s) * (g i * (χ i * v s i)) := by
              field_simp [hlam.ne']; ring
            rwa [hexp_sq] at h1
          have hg_le : (1 / lam) * Real.exp (-2 * α * ζ s) * (χ i * (g i) ^ 2) ≤
              (1 / lam) * Real.exp (-2 * α * ζ s) * (g i) ^ 2 :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hχ₁ i)) (by positivity)
          linarith
        · have hzero := hχ_zero i (lt_of_not_ge hi)
          simp [hi, hzero]
      have hsum := hs_lhs.tsum_le_tsum hpt (hs_rhs1.add hs_rhs2)
      rw [hs_rhs1.tsum_add hs_rhs2, tsum_mul_left, tsum_mul_left, tsum_mul_left, ← hE_eq s] at hsum
      rw [inner_eq_tsum]
      simpa only [cutoffMul_apply] using hsum
    have hA_total : -2 * Real.exp (-α * ζ s) *
          ⟪opA (phiMap Φ hΦ (Real.exp (α * ζ s) • v s)), cutoffMul χ hχbd (v s)⟫_ℝ ≤
        Q₁ s + 2 * Real.exp (-2 * α * ζ s) * ∑' i : ℤ, if (N : ℤ) ≤ |i| then a i else 0 := by
      rw [hA_eq]; linarith
    dsimp only [Q]
    rw [hsplit, htail_split]
    linarith
  have hgr := integratingFactor_gronwall_on_Icc (D := fun _ ↦ 0) hT hζ hE_cont continuousOn_const
    hQ_cont hE_deriv hineq ht
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgr
  have hE0_le : E 0 ≤ ‖v₀‖ ^ 2 := by
    rw [hE_eq 0, hv.2.1, norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ (summable_sq v₀)
    · exact mul_le_of_le_one_left (sq_nonneg _) (hχ₁ i)
    · exact ((summable_mul v₀ (cutoffMul χ hχbd v₀)).congr fun i ↦ by
        rw [cutoffMul_apply]; ring)
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hK_cont := continuousOn_integrating_kernel lam α hT.le hζ ht
  have hint1 : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q₁ s)
      MeasureTheory.volume 0 t :=
    (hK_cont.mul (hQ₁_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
        (C_tail * Real.exp (-2 * α * ζ s))) MeasureTheory.volume 0 t :=
    (hK_cont.mul ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hζ))).mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hQ_eq : (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q s) =
      fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q₁ s +
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
          (C_tail * Real.exp (-2 * α * ζ s)) := funext fun s ↦ by
    dsimp only [Q]; ring
  have hrhs_eq1 : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q₁ s) =
      4 * δ * c₁ * ∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
          (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * P s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [Q₁]; ring
  have hrhs_eq2 : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
          (C_tail * Real.exp (-2 * α * ζ s))) =
      C_tail * ∫ s in (0 : ℝ)..t,
        Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hrhs_eq : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * Q s) =
      4 * δ * c₁ * (∫ s in (0 : ℝ)..t,
          Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
            (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * P s)) +
        C_tail * ∫ s in (0 : ℝ)..t,
          Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
    rw [hQ_eq, intervalIntegral.integral_add hint1 hint2, hrhs_eq1, hrhs_eq2]
  rw [hE_eq t] at hgr
  rw [hrhs_eq] at hgr
  have hinit := mul_le_mul_of_nonneg_left hE0_le
    (Real.exp_pos (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s)).le
  exact hgr.trans ((by gcongr : Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * E 0 +
      ((4 * δ * c₁ * (∫ s in (0 : ℝ)..t,
          Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
            (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * P s))) +
        C_tail * ∫ s in (0 : ℝ)..t,
          Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r)) ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
        ((4 * δ * c₁ * (∫ s in (0 : ℝ)..t,
            Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
              (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * P s))) +
          C_tail * ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r))).trans_eq
    (add_assoc _ _ _).symm)

/-- Spatial cutoff tail estimate combined with the global integrating-factor Grönwall energy bound.
-/
theorem tsum_cutoff_mul_sq_le_of_isPorousSolutionOn_bound {p c₁ c₂ k : ℝ} {a : ℤ → ℝ}
    (Φ : ℝ → ℝ) (hΦ : HasCond0 Φ p c₁ c₂) (h₁ : HasCond1 Φ p k a) {lam : ℝ} (hlam : 0 < lam)
    (α : ℝ) (g : L2Z) {ζ : ℝ → ℝ} {v₀ : L2Z} {T : ℝ} (hT : 0 < T)
    (hζ : ContinuousOn ζ (Set.Icc 0 T)) {v : ℝ → L2Z}
    (hv : IsPorousSolutionOn Φ hΦ lam α g ζ v₀ T v) {χ : ℤ → ℝ} (hχ₀ : ∀ i, 0 ≤ χ i)
    (hχ₁ : ∀ i, χ i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hχ_lip : ∀ i : ℤ, |χ (i + 1) - χ i| ≤ δ)
    (N : ℕ) (hχ_zero : ∀ i : ℤ, |i| < (N : ℤ) → χ i = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑' i : ℤ, χ i * (v t i) ^ 2 ≤
      (1 + 8 * δ * c₁ / lam) *
          (Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2) +
        ((8 * δ * c₁ / lam) * (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) +
          ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
  have hcut := tsum_cutoff_mul_sq_le_of_isPorousSolutionOn Φ hΦ h₁ hlam α g hT hζ hv
    hχ₀ hχ₁ hδ hχ_lip N hχ_zero ht
  have hdiss := norm_sq_add_integrals_le_of_isPorousSolutionOn Φ hΦ h₁ hlam α g hT hζ hv ht
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hK_cont := continuousOn_integrating_kernel lam α hT.le hζ ht
  have hP_cont : ContinuousOn (fun s ↦ ∑' i : ℤ, |v s i| ^ (p + 1)) (Set.Icc 0 T) :=
    (continuous_tsum_abs_rpow (by linarith [hΦ.one_lt_p])).comp_continuousOn hv.1
  have hint1 : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * ‖v s‖ ^ 2)
      MeasureTheory.volume 0 t :=
    (hK_cont.mul ((hv.1.norm.pow 2).mono hsub_t)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
        (Real.exp (α * (p - 1) * ζ s) * ∑' i : ℤ, |v s i| ^ (p + 1)))
      MeasureTheory.volume 0 t :=
    (hK_cont.mul (((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hζ)).mul hP_cont).mono hsub_t)).intervalIntegrable_of_Icc ht.1
  set I₁ : ℝ := ∫ s in (0 : ℝ)..t,
    Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) * ‖v s‖ ^ 2
  set I₂ : ℝ := ∫ s in (0 : ℝ)..t,
    Real.exp (α * (p - 1) * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
      (∑' i : ℤ, |v s i| ^ (p + 1))
  have hI2_eq : (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
          (Real.exp (α * (p - 1) * ζ s) * ∑' i : ℤ, |v s i| ^ (p + 1))) = I₂ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc (Real.exp (-lam * (t - s) + _)), ← Real.exp_add]
    congr 2; ring
  have hI2_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg ht.1 fun s _ ↦
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hc₁ : 0 ≤ c₁ := hΦ.c₁_pos.le
  have hsplit_comm : 4 * δ * c₁ * ∫ s in (0 : ℝ)..t,
        Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
          (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * ∑' i : ℤ, |v s i| ^ (p + 1)) =
      (8 * δ * c₁ / lam) * ((lam / 2) * I₁) + (2 * δ * c₁ / lam) * (2 * lam * I₂) := by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add hint1 hint2, hI2_eq]
    have hne : lam ≠ 0 := hlam.ne'
    dsimp only [I₁]; field_simp; ring
  have hcomb : (8 * δ * c₁ / lam) * ((lam / 2) * I₁) + (2 * δ * c₁ / lam) * (2 * lam * I₂) ≤
      (8 * δ * c₁ / lam) * ((lam / 2) * I₁ + 2 * lam * I₂) := by
    have hle : 2 * δ * c₁ / lam ≤ 8 * δ * c₁ / lam := by gcongr; norm_num
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * lam) hI2_nn]
  have hdiss_drop : (lam / 2) * I₁ + 2 * lam * I₂ ≤
      Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
        (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
    dsimp only [I₁, I₂] at *
    linarith [sq_nonneg ‖v t‖]
  have hcomm_bd := hsplit_comm ▸ hcomb.trans
    (mul_le_mul_of_nonneg_left hdiss_drop (by positivity))
  have hlin : Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
        (8 * δ * c₁ / lam) *
          (Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
            (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
              ∫ s in (0 : ℝ)..t,
                Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r)) +
        (∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) =
      (1 + 8 * δ * c₁ / lam) *
          (Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2) +
        ((8 * δ * c₁ / lam) * (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) +
          ∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
          ∫ s in (0 : ℝ)..t,
            Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
    ring
  calc ∑' i : ℤ, χ i * (v t i) ^ 2
      ≤ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
          4 * δ * c₁ * (∫ s in (0 : ℝ)..t,
            Real.exp (-lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) *
              (‖v s‖ ^ 2 + Real.exp (α * (p - 1) * ζ s) * ∑' i : ℤ, |v s i| ^ (p + 1))) +
          (∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
            ∫ s in (0 : ℝ)..t,
              Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := hcut
    _ ≤ Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
          (8 * δ * c₁ / lam) *
            (Real.exp (-lam * t + 2 * α * ∫ s in (0 : ℝ)..t, ζ s) * ‖v₀‖ ^ 2 +
              (8 * ‖g‖ ^ 2 / lam + 2 * ∑' i : ℤ, a i) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r)) +
          (∑' i : ℤ, if (N : ℤ) ≤ |i| then 2 * a i + (g i) ^ 2 / lam else 0) *
            ∫ s in (0 : ℝ)..t,
              Real.exp (-2 * α * ζ s - lam * (t - s) + 2 * α * ∫ r in s..t, ζ r) := by
        gcongr
    _ = _ := hlin

end Papers.arxiv_1409_5938
