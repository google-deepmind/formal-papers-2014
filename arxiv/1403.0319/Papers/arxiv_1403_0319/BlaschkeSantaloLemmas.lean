module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjiang Lin, Gangsong Leng, Lujun Guo, "A
   new approach to Steiner symmetrization of coercive convex functions", arXiv:1403.0319v1,
   https://arxiv.org/abs/1403.0319. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1403_0319.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Conjugate
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Blaschke–Santaló Monotonicity and Radial Lemmas

Formalization of the two Section 4 lemmas used in the proof of the functional Blaschke–Santaló
inequality in Youjiang Lin, Gangsong Leng, and Lujun Guo, *A new approach to Steiner
symmetrization of coercive convex functions* (`arXiv:1403.0319v1`):

1. Monotonicity of `∫ e^{-L f}` under functional Steiner symmetrization `S_u f` (Lemma 4.2).
2. The functional Blaschke–Santaló inequality for radially symmetric convex functions
   `x ↦ h ‖x‖` (Lemma 4.3).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».legendreTransform_steinerSymm_le`: pointwise slicing inequality
  for `L (S_u f)` (eq. (4.4)).
- `Papers.«arxiv-1403.0319».lintegral_ennrealExpNegEReal_legendreTransform_le_steinerSymm`:
  extended-nonnegative integral monotonicity of `e^{-L f}` under `S_u`.
- `Papers.«arxiv-1403.0319».integral_expNegEReal_legendreTransform_le_steinerSymm`:
  Bochner integral monotonicity `∫ e^{-L f} ≤ ∫ e^{-L (S_u f)}` (Lemma 4.2, eq. (4.3)).
- `Papers.«arxiv-1403.0319».integral_expNegEReal_legendreTransform_le_steinerSymm_euclidean`:
  specialization of Lemma 4.2 to `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-1403.0319».radialLegendre`: radial Legendre transform
  `r ↦ ⨆ t ≥ 0, (r * t - h t)`.
- `Papers.«arxiv-1403.0319».legendreTransform_comp_norm`: identification
  `L (h ‖·‖) x = radialLegendre h ‖x‖`.
- `Papers.«arxiv-1403.0319».radial_blaschke_santalo_oneDim`: one-dimensional radial
  Prékopa–Leindler inequality (eq. (4.10)).
- `Papers.«arxiv-1403.0319».radial_blaschke_santalo`: radial functional Blaschke–Santaló
  inequality (Lemma 4.3, eq. (4.7)).
- `Papers.«arxiv-1403.0319».radial_blaschke_santalo_euclidean`: specialization of Lemma 4.3
  to `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Lemma 4.2 (eqs. (4.3)–(4.6)): `legendreTransform_steinerSymm_le`,
    `integral_expNegEReal_legendreTransform_le_steinerSymm`,
    `integral_expNegEReal_legendreTransform_le_steinerSymm_euclidean`
  - Lemma 4.3 (eqs. (4.7)–(4.10)): `legendreTransform_comp_norm`,
    `radial_blaschke_santalo_oneDim`, `radial_blaschke_santalo`,
    `radial_blaschke_santalo_euclidean`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1403_0319

section ERealHelpers

private lemma ereal_coe_mul_le_mul {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · exact (EReal.coe_mul_le_coe_mul_iff hc_pos x y).mpr hxy

private lemma ereal_coe_sub_le_coe_iff (r c : ℝ) (x : EReal) :
    (r : EReal) - x ≤ (c : EReal) ↔ ((r - c : ℝ) : EReal) ≤ x := by
  cases x using EReal.rec with
  | bot =>
    rw [EReal.sub_bot (EReal.coe_ne_bot r)]
    exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top c),
      fun h ↦ absurd (le_bot_iff.mp h) (EReal.coe_ne_bot (r - c))⟩
  | top =>
    simp [EReal.sub_top]
  | coe a =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_coe_sub_le_sub_of_le (r : ℝ) {x y : EReal} (hxy : x ≤ y) :
    (r : EReal) - y ≤ (r : EReal) - x := by
  cases x using EReal.rec with
  | bot =>
    rw [EReal.sub_bot (EReal.coe_ne_bot r)]
    exact le_top
  | top =>
    have hy : y = ⊤ := top_le_iff.mp hxy
    subst hy
    simp [EReal.sub_top]
  | coe a =>
    cases y using EReal.rec with
    | bot => exact absurd (le_antisymm hxy bot_le) (EReal.coe_ne_bot a)
    | top => simp [EReal.sub_top]
    | coe b =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hab : a ≤ b := EReal.coe_le_coe_iff.mp hxy
      linarith

private lemma ereal_coe_sub_iInf_le {ι : Type*} (r : ℝ) (A : ι → EReal) (C : EReal)
    (h : ∀ i, (r : EReal) - A i ≤ C) :
    (r : EReal) - (⨅ i, A i) ≤ C := by
  cases C using EReal.rec with
  | top => exact le_top
  | bot =>
    have htop : ∀ i, A i = ⊤ := by
      intro i
      have hi := h i
      cases hAi : A i using EReal.rec with
      | top => rfl
      | bot =>
        rw [hAi, EReal.sub_bot (EReal.coe_ne_bot r)] at hi
        exact absurd (top_le_iff.mp hi) bot_ne_top
      | coe a =>
        rw [hAi, ← EReal.coe_sub] at hi
        exact absurd (le_antisymm hi bot_le) (EReal.coe_ne_bot _)
    have hinf : (⨅ i, A i) = ⊤ := by simp [htop]
    rw [hinf, EReal.sub_top]
  | coe c =>
    rw [ereal_coe_sub_le_coe_iff]
    exact le_iInf fun i ↦ (ereal_coe_sub_le_coe_iff r c (A i)).mp (h i)

private lemma ereal_half_sub_le (a₁ a₂ : ℝ) {v₁ v₂ : EReal} (hv₁ : v₁ ≠ ⊥) (hv₂ : v₂ ≠ ⊥) :
    (((1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * a₂ : ℝ) : EReal) -
        (((1 / 2 : ℝ) : EReal) * v₁ + ((1 / 2 : ℝ) : EReal) * v₂) ≤
      ((1 / 2 : ℝ) : EReal) * ((a₁ : EReal) - v₁) +
        ((1 / 2 : ℝ) : EReal) * ((a₂ : EReal) - v₂) := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  cases v₁ using EReal.rec with
  | bot => exact absurd rfl hv₁
  | top =>
    cases v₂ using EReal.rec with
    | bot => exact absurd rfl hv₂
    | top =>
      rw [EReal.coe_mul_top_of_pos hpos, EReal.top_add_top, EReal.sub_top]
      exact bot_le
    | coe r₂ =>
      rw [EReal.coe_mul_top_of_pos hpos, ← EReal.coe_mul,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  | coe r₁ =>
    cases v₂ using EReal.rec with
    | bot => exact absurd rfl hv₂
    | top =>
      rw [EReal.coe_mul_top_of_pos hpos, ← EReal.coe_mul,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
    | coe r₂ =>
      simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

private lemma ennreal_rpow_half_mul_self (a : ℝ≥0∞) :
    a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  norm_num

private lemma ennrealExpNegEReal_half_mul_le {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (ennrealExpNegEReal a).rpow (1 / 2) * (ennrealExpNegEReal b).rpow (1 / 2) ≤
      ennrealExpNegEReal (((1 / 2 : ℝ) : EReal) * a + ((1 / 2 : ℝ) : EReal) * b) := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  cases a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    change (ennrealExpNegEReal ⊤) ^ (1 / 2 : ℝ) * _ ≤ _
    rw [ennrealExpNegEReal_top, ENNReal.zero_rpow_of_pos hpos, zero_mul]
    exact zero_le
  | coe r₁ =>
    cases b using EReal.rec with
    | bot => exact absurd rfl hb
    | top =>
      change _ * (ennrealExpNegEReal ⊤) ^ (1 / 2 : ℝ) ≤ _
      rw [ennrealExpNegEReal_top, ENNReal.zero_rpow_of_pos hpos, mul_zero]
      exact zero_le
    | coe r₂ =>
      change (ennrealExpNegEReal (r₁ : EReal)) ^ (1 / 2 : ℝ) *
          (ennrealExpNegEReal (r₂ : EReal)) ^ (1 / 2 : ℝ) ≤ _
      rw [ennrealExpNegEReal_coe, ennrealExpNegEReal_coe,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ennrealExpNegEReal_coe,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos (-r₁)),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos (-r₂)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      exact le_of_eq (congrArg Real.exp (by ring))

end ERealHelpers

section LegendreIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre transform of an even function is even. -/
theorem legendreTransform_even {f : E → EReal} (hf : Function.Even f) :
    Function.Even (legendreTransform f) := by
  intro x
  rw [legendreTransform_apply, legendreTransform_apply]
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    have h1 : ⟪y, -x⟫ = ⟪-y, x⟫ := by simp
    rw [h1, ← hf y]
    exact le_iSup (fun z : E ↦ ((⟪z, x⟫ : EReal) - f z)) (-y)
  · refine iSup_le fun y ↦ ?_
    have h1 : ⟪y, x⟫ = ⟪-y, -x⟫ := by simp
    rw [h1, ← hf y]
    exact le_iSup (fun z : E ↦ ((⟪z, -x⟫ : EReal) - f z)) (-y)

/-- If `g : E → EReal` is bounded above by `M` on the closed unit ball, then so is its Steiner
symmetrization `steinerSymm u g` for any unit vector `u`. -/
theorem steinerSymm_le_of_bddAbove_closedBall {u : E} (hu : ‖u‖ = 1) {g : E → EReal} {M : ℝ}
    (hg : ∀ x ∈ Metric.closedBall (0 : E) 1, g x ≤ (M : EReal)) :
    ∀ x ∈ Metric.closedBall (0 : E) 1, steinerSymm u g x ≤ (M : EReal) := by
  intro x hx
  set x' : E := orthProj u x
  set t : ℝ := ⟪u, x⟫
  have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x
  have hx'u : ⟪x', u⟫ = 0 := by rw [real_inner_comm]; exact hx'
  have hx_eq : x = x' + t • u := (orthProj_add_inner_smul u x).symm
  have hnorm_neg : ‖x' - t • u‖ = ‖x‖ := by
    have h1 : ‖x' + t • u‖ ^ 2 = ‖x'‖ ^ 2 + ‖t • u‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hx'u, mul_zero, mul_zero, add_zero]
    have h2 : ‖x' - t • u‖ ^ 2 = ‖x'‖ ^ 2 + ‖t • u‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, hx'u, mul_zero, mul_zero, sub_zero]
    have hsq : ‖x' - t • u‖ ^ 2 = ‖x‖ ^ 2 := by rw [h2, ← h1, ← hx_eq]
    nlinarith [norm_nonneg (x' - t • u), norm_nonneg x]
  have hx_neg_ball : x' - t • u ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_neg]
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [hx_eq, steinerSymm_apply_add_smul hu g hx' t, steinerSymm1D_eq_iSup_iInf_shift]
  refine iSup_le fun lam ↦ (iInf_le _ t).trans ?_
  have hsub : t - 2 * t = -t := by ring
  rw [hsub, neg_smul, ← sub_eq_add_neg, ← hx_eq]
  have h1 : ((lam : ℝ) : EReal) * g x ≤ ((lam : ℝ) : EReal) * (M : EReal) :=
    ereal_coe_mul_le_mul lam.2.1 (hg x hx)
  have h2 : ((1 - (lam : ℝ) : ℝ) : EReal) * g (x' - t • u) ≤
      ((1 - (lam : ℝ) : ℝ) : EReal) * (M : EReal) :=
    ereal_coe_mul_le_mul (sub_nonneg.mpr lam.2.2) (hg (x' - t • u) hx_neg_ball)
  refine (add_le_add h1 h2).trans ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact le_of_eq (congrArg ((↑) : ℝ → EReal) (by ring))

section MeasurableLegendre

variable [MeasurableSpace E] [BorelSpace E]

/-- The Legendre transform of any `f : E → EReal` is Borel measurable. -/
theorem measurable_legendreTransform (f : E → EReal) :
    Measurable (legendreTransform f) := by
  have heq : legendreTransform f = TauCeti.fenchelConjugate (innerₗ E) f := by
    ext x; exact legendreTransform_def f x
  rw [heq]
  exact (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f).measurable

/-- `x ↦ expNegEReal (legendreTransform f x)` is Borel measurable. -/
theorem measurable_expNegEReal_legendreTransform (f : E → EReal) :
    Measurable (fun x : E ↦ expNegEReal (legendreTransform f x)) :=
  measurable_expNegEReal.comp (measurable_legendreTransform f)

/-- `x ↦ ennrealExpNegEReal (legendreTransform f x)` is Borel measurable. -/
theorem measurable_ennrealExpNegEReal_legendreTransform (f : E → EReal) :
    Measurable (fun x : E ↦ ennrealExpNegEReal (legendreTransform f x)) :=
  measurable_ennrealExpNegEReal.comp (measurable_legendreTransform f)

end MeasurableLegendre

section IntegrableLegendre

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volume_univ_eq_one_of_finrank_zero (h0 : Module.finrank ℝ E = 0) :
    volume (univ : Set E) = 1 := by
  set n : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  have hcomp :
      MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ∘ e) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)).comp
      e.measurePreserving
  have hpre : ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ∘ e) ⁻¹' (univ : Set (Fin n → ℝ)) =
      (univ : Set E) := rfl
  rw [← hpre, hcomp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))) univ = 1
  have : IsEmpty (Fin n) := by rw [show n = 0 from h0]; infer_instance
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_bddAbove_closedBall_of_convex {f : E → ℝ} (hf : ConvexOn ℝ univ f) :
    ∃ M : ℝ, ∀ x ∈ Metric.closedBall (0 : E) 1, (f x : EReal) ≤ (M : EReal) := by
  have hcont : Continuous f := by
    rw [← continuousOn_univ]
    simpa [interior_univ] using hf.continuousOn_interior
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image hcont.continuousOn
  exact ⟨M, fun x hx ↦ EReal.coe_le_coe_iff.mpr (hM ⟨x, hx, rfl⟩)⟩

/-- The radial exponential `x ↦ exp (-a * ‖x‖)` is integrable on any finite-dimensional real
inner product space `E` for `a > 0`. -/
theorem integrable_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ Real.exp (-a * ‖x‖)) volume := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    rw [MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure E))
      (f := fun r : ℝ ↦ Real.exp (-a * r))]
    have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (s := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (b := a) hs zero_lt_one ha
    refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_one, smul_eq_mul]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hmeas : Measurable (fun x : E ↦ Real.exp (-a * ‖x‖)) :=
      Real.measurable_exp.comp (measurable_const.mul continuous_norm.measurable)
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hfin_vol : IsFiniteMeasure (volume : Measure E) :=
      ⟨(volume_univ_eq_one_of_finrank_zero h0).trans_lt ENNReal.one_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])

/-- If `g : E → EReal` is bounded above by `M` on the closed unit ball, then
`y ↦ expNegEReal (legendreTransform g y)` is integrable on `E`. -/
theorem integrable_expNegEReal_legendreTransform_of_bddAbove_closedBall {g : E → EReal} {M : ℝ}
    (hg : ∀ x ∈ Metric.closedBall (0 : E) 1, g x ≤ (M : EReal)) :
    Integrable (fun y : E ↦ expNegEReal (legendreTransform g y)) volume := by
  classical
  have hdom : Integrable (fun y : E ↦ Real.exp M * Real.exp (-1 * ‖y‖)) volume :=
    (integrable_exp_neg_mul_norm (E := E) zero_lt_one).const_mul (Real.exp M)
  refine hdom.mono' (measurable_expNegEReal_legendreTransform g).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (expNegEReal_nonneg _)]
  let x : E := if y = 0 then 0 else ‖y‖⁻¹ • y
  have hx_ball : x ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy : y = 0
    · simp [x, hy]
    · simp only [x, hy, ↓reduceIte, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hinner : ⟪x, y⟫ = ‖y‖ := by
    by_cases hy : y = 0
    · simp [x, hy]
    · simp only [x, hy, ↓reduceIte, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
  have hL : ((‖y‖ - M : ℝ) : EReal) ≤ legendreTransform g y := by
    rw [legendreTransform_apply]
    refine le_trans ?_ (le_iSup (fun z : E ↦ ((⟪z, y⟫ : EReal) - g z)) x)
    rw [hinner, EReal.coe_sub]
    exact ereal_coe_sub_le_sub_of_le ‖y‖ (hg x hx_ball)
  calc expNegEReal (legendreTransform g y)
      ≤ expNegEReal ((‖y‖ - M : ℝ) : EReal) :=
        expNegEReal_le_expNegEReal (EReal.coe_ne_bot _) hL
    _ = Real.exp (-(‖y‖ - M)) := expNegEReal_coe _
    _ = Real.exp M * Real.exp (-1 * ‖y‖) := by rw [← Real.exp_add]; congr 1; ring

/-- For any finite-valued convex function `f : E → ℝ` on a finite-dimensional real inner product
space, `x ↦ expNegEReal (legendreTransform f x)` is integrable. -/
theorem integrable_expNegEReal_legendreTransform_of_convex {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) :
    Integrable (fun x : E ↦ expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x)) volume := by
  obtain ⟨M, hM⟩ := exists_bddAbove_closedBall_of_convex hf
  exact integrable_expNegEReal_legendreTransform_of_bddAbove_closedBall (M := M) hM

/-- For any finite-valued convex function `f : E → ℝ` and unit vector `u`,
`x ↦ expNegEReal (legendreTransform (steinerSymm u f) x)` is integrable. -/
theorem integrable_expNegEReal_legendreTransform_steinerSymm_of_convex {u : E} (hu : ‖u‖ = 1)
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) :
    Integrable
      (fun x : E ↦ expNegEReal (legendreTransform (steinerSymm u (fun y ↦ (f y : EReal))) x))
      volume := by
  obtain ⟨M, hM⟩ := exists_bddAbove_closedBall_of_convex hf
  exact integrable_expNegEReal_legendreTransform_of_bddAbove_closedBall (M := M)
    (steinerSymm_le_of_bddAbove_closedBall hu hM)

end IntegrableLegendre

end LegendreIntegrability

section Lemma42

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise slicing inequality for the Legendre transform of `steinerSymm u f`
(`new3.tex`, eq. `\label{c97}`). -/
theorem legendreTransform_steinerSymm_le {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hbot : ∀ y : E, f y ≠ ⊥) {x₁' x₂' : E} (hx₁ : ⟪u, x₁'⟫ = 0) (hx₂ : ⟪u, x₂'⟫ = 0) (t : ℝ) :
    legendreTransform (steinerSymm u f) (x₁' + x₂' + t • u) ≤
      ((1 / 2 : ℝ) : EReal) * legendreTransform f ((2 : ℝ) • x₁' + t • u) +
        ((1 / 2 : ℝ) : EReal) * legendreTransform f ((2 : ℝ) • x₂' - t • u) := by
  rw [legendreTransform_apply]
  refine iSup_le fun y ↦ ?_
  refine (ereal_coe_sub_le_sub_of_le _ (tildeSteinerSymm_le_steinerSymm u f y)).trans ?_
  set y' : E := orthProj u y
  set s : ℝ := ⟪u, y⟫
  have hy' : ⟪u, y'⟫ = 0 := inner_orthProj_eq_zero hu y
  have hy_eq : y = y' + s • u := (orthProj_add_inner_smul u y).symm
  rw [tildeSteinerSymm_def, tildeSteinerSymm1D_def]
  refine ereal_coe_sub_iInf_le _ _ _ fun s₁ ↦ ?_
  have hinner :
      ⟪y, x₁' + x₂' + t • u⟫ =
        (1 / 2 : ℝ) * ⟪y' + (2 * s₁) • u, (2 : ℝ) • x₁' + t • u⟫ +
          (1 / 2 : ℝ) * ⟪y' + (2 * s₁ - 2 * s) • u, (2 : ℝ) • x₂' - t • u⟫ := by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hy'u : ⟪y', u⟫ = 0 := by rw [real_inner_comm]; exact hy'
    rw [hy_eq]
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, huu, hy'u, hx₁, hx₂]
    ring
  rw [hinner]
  refine (ereal_half_sub_le _ _ (hbot _) (hbot _)).trans ?_
  refine add_le_add ?_ ?_
  · refine ereal_coe_mul_le_mul (by norm_num) ?_
    rw [legendreTransform_apply]
    exact le_iSup (fun z : E ↦ ((⟪z, (2 : ℝ) • x₁' + t • u⟫ : EReal) - f z))
      (y' + (2 * s₁) • u)
  · refine ereal_coe_mul_le_mul (by norm_num) ?_
    rw [legendreTransform_apply]
    exact le_iSup (fun z : E ↦ ((⟪z, (2 : ℝ) • x₂' - t • u⟫ : EReal) - f z))
      (y' + (2 * s₁ - 2 * s) • u)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Extended-nonnegative integral monotonicity of `e^{-L f}` under functional Steiner
symmetrization `S_u f` (Lemma 4.2 in `ℝ≥0∞`). -/
theorem lintegral_ennrealExpNegEReal_legendreTransform_le_steinerSymm {u : E} (hu : ‖u‖ = 1)
    {f : E → EReal} (hbot : ∀ y : E, f y ≠ ⊥) (hne_top : ∃ y : E, f y ≠ ⊤)
    (heven : Function.Even f) :
    ∫⁻ x : E, ennrealExpNegEReal (legendreTransform f x) ≤
      ∫⁻ x : E, ennrealExpNegEReal (legendreTransform (steinerSymm u f) x) := by
  have hL_ne_bot : ∀ x : E, legendreTransform f x ≠ ⊥ := fun x ↦ by
    obtain ⟨y₀, hy₀⟩ := hne_top
    rw [legendreTransform_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) hy₀ x
  have hg1 : Measurable (fun x : E ↦ ennrealExpNegEReal (legendreTransform f x)) :=
    measurable_ennrealExpNegEReal_legendreTransform f
  have hg2 : Measurable
      (fun x : E ↦ ennrealExpNegEReal (legendreTransform (steinerSymm u f) x)) :=
    measurable_ennrealExpNegEReal_legendreTransform (steinerSymm u f)
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line u hu hg1.aemeasurable,
    TauCeti.lintegral_eq_lintegral_lintegral_line u hu hg2.aemeasurable]
  have hcont_add : Continuous (fun p : (ℝ ∙ u)ᗮ × ℝ ↦ (p.1 : E) + p.2 • u) :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have h1_unc : AEMeasurable
      (Function.uncurry fun (y : (ℝ ∙ u)ᗮ) (t : ℝ) ↦
        ennrealExpNegEReal (legendreTransform f ((y : E) + t • u)))
      (volume.prod volume) :=
    (hg1.comp hcont_add.measurable).aemeasurable
  have h2_unc : AEMeasurable
      (Function.uncurry fun (y : (ℝ ∙ u)ᗮ) (t : ℝ) ↦
        ennrealExpNegEReal (legendreTransform (steinerSymm u f) ((y : E) + t • u)))
      (volume.prod volume) :=
    (hg2.comp hcont_add.measurable).aemeasurable
  rw [lintegral_lintegral_swap h1_unc, lintegral_lintegral_swap h2_unc]
  refine lintegral_mono fun t ↦ ?_
  let F : (ℝ ∙ u)ᗮ → ℝ≥0∞ :=
    fun x' ↦ ennrealExpNegEReal (legendreTransform f ((x' : E) + t • u))
  let G : (ℝ ∙ u)ᗮ → ℝ≥0∞ :=
    fun x' ↦ ennrealExpNegEReal (legendreTransform f ((x' : E) - t • u))
  let K : (ℝ ∙ u)ᗮ → ℝ≥0∞ :=
    fun x' ↦ ennrealExpNegEReal (legendreTransform (steinerSymm u f) ((x' : E) + t • u))
  have hF_meas : Measurable F :=
    hg1.comp (continuous_subtype_val.add continuous_const).measurable
  have hG_meas : Measurable G :=
    hg1.comp (continuous_subtype_val.sub continuous_const).measurable
  have hK_meas : Measurable K :=
    hg2.comp (continuous_subtype_val.add continuous_const).measurable
  have hPL_cond : ∀ x₁' x₂' : (ℝ ∙ u)ᗮ,
      (F x₁').rpow (1 - 1 / 2) * (G x₂').rpow (1 / 2) ≤
        K ((1 - (1 / 2 : ℝ)) • x₁' + (1 / 2 : ℝ) • x₂') := by
    intro x₁' x₂'
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    have hx₁ : ⟪u, (1 / 2 : ℝ) • (x₁' : E)⟫ = 0 := by
      rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self u) x₁'.2, mul_zero]
    have hx₂ : ⟪u, (1 / 2 : ℝ) • (x₂' : E)⟫ = 0 := by
      rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self u) x₂'.2, mul_zero]
    have h97 := legendreTransform_steinerSymm_le hu hbot hx₁ hx₂ t
    have h2x₁ : (2 : ℝ) • ((1 / 2 : ℝ) • (x₁' : E)) = (x₁' : E) := by rw [smul_smul]; norm_num
    have h2x₂ : (2 : ℝ) • ((1 / 2 : ℝ) • (x₂' : E)) = (x₂' : E) := by rw [smul_smul]; norm_num
    rw [h2x₁, h2x₂] at h97
    have hcoe : (((1 / 2 : ℝ) • x₁' + (1 / 2 : ℝ) • x₂' : (ℝ ∙ u)ᗮ) : E) =
        (1 / 2 : ℝ) • (x₁' : E) + (1 / 2 : ℝ) • (x₂' : E) := rfl
    refine (ennrealExpNegEReal_half_mul_le (hL_ne_bot _) (hL_ne_bot _)).trans ?_
    simpa only [K, hcoe] using ennrealExpNegEReal_antitone h97
  have hPL := (MeasureTheory.Measure.hasPrekopaLeindler_def volume (1 / 2 : ℝ)).mp
    (TauCeti.hasPrekopaLeindler_volume ((ℝ ∙ u)ᗮ) (θ := 1 / 2) (by norm_num) (by norm_num))
    hF_meas hG_meas hK_meas hPL_cond
  have hGF : ∫⁻ x' : (ℝ ∙ u)ᗮ, G x' = ∫⁻ x' : (ℝ ∙ u)ᗮ, F x' := by
    have hGe : ∀ x' : (ℝ ∙ u)ᗮ, G x' = F (-x') := fun x' ↦ by
      dsimp only [F, G]
      have hneg : ((-x' : (ℝ ∙ u)ᗮ) : E) + t • u = -((x' : E) - t • u) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hneg, legendreTransform_even heven]
    simp_rw [hGe]
    exact (Measure.measurePreserving_neg (volume : Measure (ℝ ∙ u)ᗮ)).lintegral_comp_emb
      (MeasurableEquiv.neg ↥(ℝ ∙ u)ᗮ).measurableEmbedding F
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, hGF, ennreal_rpow_half_mul_self] at hPL
  exact hPL

/-- Lemma 4.2 (`\label{c123}`, eq. `\label{d50}`): for an even convex function `f : E → ℝ` on a
finite-dimensional real inner product space `E` and any unit vector `u ∈ E`,
`∫ e^{-L f} ≤ ∫ e^{-L (S_u f)}`. -/
theorem integral_expNegEReal_legendreTransform_le_steinerSymm {u : E} (hu : ‖u‖ = 1)
    {f : E → ℝ} (hf_even : Function.Even f) (hf_conv : ConvexOn ℝ univ f) :
    ∫ x : E, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x) ≤
      ∫ x : E, expNegEReal (legendreTransform (steinerSymm u (fun y ↦ (f y : EReal))) x) := by
  let fE : E → EReal := fun y ↦ (f y : EReal)
  have hfE_bot : ∀ y : E, fE y ≠ ⊥ := fun y ↦ EReal.coe_ne_bot (f y)
  have hfE_top : ∃ y : E, fE y ≠ ⊤ := ⟨0, EReal.coe_ne_top (f 0)⟩
  have hfE_even : Function.Even fE := fun y ↦ congrArg ((↑) : ℝ → EReal) (hf_even y)
  have hint1 : Integrable (fun x : E ↦ expNegEReal (legendreTransform fE x)) volume :=
    integrable_expNegEReal_legendreTransform_of_convex hf_conv
  have hint2 : Integrable
      (fun x : E ↦ expNegEReal (legendreTransform (steinerSymm u fE) x)) volume :=
    integrable_expNegEReal_legendreTransform_steinerSymm_of_convex hu hf_conv
  have hL1_ne_bot : ∀ x : E, legendreTransform fE x ≠ ⊥ := fun x ↦ by
    rw [legendreTransform_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) (EReal.coe_ne_top (f 0)) x
  have hS0_ne_top : steinerSymm u fE 0 ≠ ⊤ := by
    obtain ⟨M, hM⟩ := exists_bddAbove_closedBall_of_convex hf_conv
    have hle := steinerSymm_le_of_bddAbove_closedBall hu hM 0
      (Metric.mem_closedBall_self zero_le_one)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top M) hle
  have hL2_ne_bot : ∀ x : E, legendreTransform (steinerSymm u fE) x ≠ ⊥ := fun x ↦ by
    rw [legendreTransform_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) hS0_ne_top x
  have hlin :=
    lintegral_ennrealExpNegEReal_legendreTransform_le_steinerSymm hu hfE_bot hfE_top hfE_even
  have heq1 : (∫⁻ x : E, ennrealExpNegEReal (legendreTransform fE x)) =
      ENNReal.ofReal (∫ x : E, expNegEReal (legendreTransform fE x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1
      (Eventually.of_forall fun x ↦ expNegEReal_nonneg _)]
    exact lintegral_congr fun x ↦ ennrealExpNegEReal_eq_ofReal (hL1_ne_bot x)
  have heq2 : (∫⁻ x : E, ennrealExpNegEReal (legendreTransform (steinerSymm u fE) x)) =
      ENNReal.ofReal (∫ x : E, expNegEReal (legendreTransform (steinerSymm u fE) x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2
      (Eventually.of_forall fun x ↦ expNegEReal_nonneg _)]
    exact lintegral_congr fun x ↦ ennrealExpNegEReal_eq_ofReal (hL2_ne_bot x)
  rw [heq1, heq2] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ expNegEReal_nonneg _)).mp hlin

/-- Specialization of Lemma 4.2 (`\label{c123}`, eq. `\label{d50}`) to
`EuclideanSpace ℝ (Fin n)`. -/
theorem integral_expNegEReal_legendreTransform_le_steinerSymm_euclidean {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_even : Function.Even f) (hf_conv : ConvexOn ℝ univ f) :
    ∫ x : EuclideanSpace ℝ (Fin n), expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x) ≤
      ∫ x : EuclideanSpace ℝ (Fin n),
        expNegEReal (legendreTransform (steinerSymm u (fun y ↦ (f y : EReal))) x) :=
  integral_expNegEReal_legendreTransform_le_steinerSymm hu hf_even hf_conv

end Lemma42

section Lemma43

/-- Radial Legendre transform `h*(r) = sup_{t ≥ 0} (r * t - h(t))` of `h : ℝ → ℝ`. -/
def radialLegendre (h : ℝ → ℝ) (r : ℝ) : EReal :=
  ⨆ t : Set.Ici (0 : ℝ), ((r * t.1 - h t.1 : ℝ) : EReal)

theorem radialLegendre_def (h : ℝ → ℝ) (r : ℝ) :
    radialLegendre h r = ⨆ t : Set.Ici (0 : ℝ), ((r * t.1 - h t.1 : ℝ) : EReal) := by rfl

private lemma radialLegendre_ne_bot (h : ℝ → ℝ) (r : ℝ) :
    radialLegendre h r ≠ ⊥ := by
  intro hbot
  have h0 : ((r * 0 - h 0 : ℝ) : EReal) ≤ radialLegendre h r := by
    rw [radialLegendre_def]
    exact le_iSup (fun t : Set.Ici (0 : ℝ) ↦ ((r * t.1 - h t.1 : ℝ) : EReal)) ⟨0, le_rfl⟩
  rw [hbot] at h0
  exact EReal.coe_ne_bot _ (le_antisymm h0 bot_le)

private lemma radialLegendre_mono (h : ℝ → ℝ) :
    Monotone (radialLegendre h) := by
  intro r₁ r₂ hr
  rw [radialLegendre_def, radialLegendre_def]
  refine iSup_mono fun t ↦ ?_
  have ht : (0 : ℝ) ≤ t.1 := t.2
  exact EReal.coe_le_coe_iff.mpr (by nlinarith)

private lemma radialLegendre_zero {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Ici 0)) :
    radialLegendre h 0 = ((-h 0 : ℝ) : EReal) := by
  rw [radialLegendre_def]
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    rw [zero_mul, zero_sub, EReal.coe_le_coe_iff]
    exact neg_le_neg (hh_mono self_mem_Ici t.2 t.2)
  · simpa using le_iSup (fun t : Set.Ici (0 : ℝ) ↦ ((0 * t.1 - h t.1 : ℝ) : EReal)) ⟨0, le_rfl⟩

private lemma measurable_expNegEReal_radialLegendre (h : ℝ → ℝ) :
    Measurable (fun r : ℝ ↦ expNegEReal (radialLegendre h r)) :=
  Antitone.measurable fun _ _ hr ↦
    expNegEReal_le_expNegEReal (radialLegendre_ne_bot h _) (radialLegendre_mono h hr)

private lemma expNegEReal_radialLegendre_le (h : ℝ → ℝ) (r : ℝ) :
    expNegEReal (radialLegendre h r) ≤ Real.exp (h 1) * Real.exp (-r) := by
  have h1 : ((r - h 1 : ℝ) : EReal) ≤ radialLegendre h r := by
    rw [radialLegendre_def]
    simpa [mul_one] using le_iSup
      (fun t : Set.Ici (0 : ℝ) ↦ ((r * t.1 - h t.1 : ℝ) : EReal)) ⟨1, zero_le_one⟩
  calc expNegEReal (radialLegendre h r)
      ≤ expNegEReal ((r - h 1 : ℝ) : EReal) :=
        expNegEReal_le_expNegEReal (EReal.coe_ne_bot _) h1
    _ = Real.exp (-(r - h 1)) := expNegEReal_coe _
    _ = Real.exp (h 1) * Real.exp (-r) := by rw [← Real.exp_add]; congr 1; ring

/-- Identification of the Legendre transform of a radially symmetric function `y ↦ h ‖y‖`
(`new3.tex`, eq. `\label{c105}`). -/
theorem legendreTransform_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Ici 0)) (x : E) :
    legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x = radialLegendre h ‖x‖ := by
  rw [legendreTransform_apply, radialLegendre_def]
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    rw [← EReal.coe_sub]
    refine le_trans ?_
      (le_iSup (fun t : Set.Ici (0 : ℝ) ↦ ((‖x‖ * t.1 - h t.1 : ℝ) : EReal))
        ⟨‖y‖, norm_nonneg y⟩)
    rw [EReal.coe_le_coe_iff]
    linarith [real_inner_le_norm y x]
  · refine iSup_le fun t ↦ ?_
    by_cases hx : x = 0
    · subst hx
      simp only [norm_zero, zero_mul, zero_sub]
      refine le_trans ?_
        (le_iSup (fun y : E ↦ ((⟪y, (0 : E)⟫ : EReal) - (h ‖y‖ : EReal))) (0 : E))
      simp only [inner_zero_right, norm_zero, ← EReal.coe_sub, zero_sub, EReal.coe_le_coe_iff]
      exact neg_le_neg (hh_mono self_mem_Ici t.2 t.2)
    · let y : E := (t.1 * ‖x‖⁻¹) • x
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy_norm : ‖y‖ = t.1 := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg t.2 (inv_nonneg.mpr hxpos.le))]
        field_simp [hxpos.ne']
      have hy_inner : ⟪y, x⟫ = ‖x‖ * t.1 := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp [hxpos.ne']
      refine le_trans ?_ (le_iSup (fun z : E ↦ ((⟪z, x⟫ : EReal) - (h ‖z‖ : EReal))) y)
      rw [hy_inner, hy_norm, ← EReal.coe_sub]

/-- A convex nondecreasing function `h` on `[0, ∞)` with `∫_0^∞ e^{-h(t)} dt < ∞` grows at least
linearly on `[0, ∞)`. -/
theorem exists_linear_lower_bound_of_convexOn_Ici {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) (hh_conv : ConvexOn ℝ (Ici 0) h)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0)) :
    ∃ a > 0, ∃ b : ℝ, ∀ t ≥ 0, a * t + b ≤ h t := by
  classical
  have hex : ∃ t₁ > 0, h 0 < h t₁ := by
    by_contra hall
    push Not at hall
    have hconst : Integrable (fun _ : ℝ ↦ Real.exp (-h 0)) (volume.restrict (Ioi (0 : ℝ))) := by
      refine hh_int.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg (hall t ht))
    have hfin : IsFiniteMeasure (volume.restrict (Ioi (0 : ℝ))) :=
      (integrable_const_iff_isFiniteMeasure (Real.exp_pos _).ne').mp hconst
    have hvol : volume (Ioi (0 : ℝ)) < ∞ := by
      simpa [Measure.restrict_apply_univ] using
        measure_lt_top (volume.restrict (Ioi (0 : ℝ))) univ
    exact absurd hvol (by simp [Real.volume_Ioi])
  obtain ⟨t₁, ht₁_pos, ht₁_gt⟩ := hex
  refine ⟨(h t₁ - h 0) / t₁, div_pos (sub_pos.mpr ht₁_gt) ht₁_pos, 2 * h 0 - h t₁, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ t₁
  · have h1 : (h t₁ - h 0) / t₁ * t ≤ h t₁ - h 0 := by
      have := mul_le_mul_of_nonneg_left hle (div_nonneg (sub_nonneg.mpr ht₁_gt.le) ht₁_pos.le)
      rwa [div_mul_cancel₀ _ ht₁_pos.ne'] at this
    have h2 : h 0 ≤ h t := hh_mono self_mem_Ici ht ht
    linarith
  · push Not at hle
    have ht_pos : 0 < t := lt_trans ht₁_pos hle
    have ha0 : 0 ≤ 1 - t₁ / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hle.le)
    have hb0 : 0 ≤ t₁ / t := div_nonneg ht₁_pos.le ht_pos.le
    have hab : (1 - t₁ / t) + t₁ / t = 1 := by ring
    have hcomb : (1 - t₁ / t) • (0 : ℝ) + (t₁ / t) • t = t₁ := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ t₁ ht_pos.ne'
    have hcv := hh_conv.2 self_mem_Ici ht ha0 hb0 hab
    rw [hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    have hmul : (h t₁ - h 0) * t ≤ (h t - h 0) * t₁ := by
      have hcv' : h t₁ - h 0 ≤ (t₁ / t) * (h t - h 0) := by linarith
      have := mul_le_mul_of_nonneg_right hcv' ht_pos.le
      calc (h t₁ - h 0) * t ≤ (t₁ / t) * (h t - h 0) * t := this
        _ = (h t - h 0) * ((t₁ / t) * t) := by ring
        _ = (h t - h 0) * t₁ := by rw [div_mul_cancel₀ _ ht_pos.ne']
    have hdiv : (h t₁ - h 0) * t / t₁ ≤ h t - h 0 := (div_le_iff₀ ht₁_pos).mpr hmul
    rw [div_mul_eq_mul_div]
    linarith

private lemma measurable_h_max {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Ici 0)) :
    Measurable (fun r : ℝ ↦ h (max r 0)) :=
  Monotone.measurable fun r₁ r₂ hr ↦
    hh_mono (le_max_right r₁ 0) (le_max_right r₂ 0) (max_le_max_right 0 hr)

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-a * r)) (Ioi (0 : ℝ)) volume := by
  have hs : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := a)
    hs zero_lt_one ha).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one]

private lemma integrableOn_pow_mul_exp_neg_h (k : ℕ) {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) (hh_conv : ConvexOn ℝ (Ici 0) h)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-h r)) (Ioi (0 : ℝ)) volume := by
  obtain ⟨a, ha, b, hlin⟩ := exists_linear_lower_bound_of_convexOn_Ici hh_mono hh_conv hh_int
  have hdom := (integrableOn_pow_mul_exp_neg_mul_Ioi k ha).const_mul (Real.exp (-b))
  have hmeas : Measurable (fun r : ℝ ↦ r ^ k * Real.exp (-h (max r 0))) :=
    (measurable_id.pow_const k).mul (Real.measurable_exp.comp (measurable_h_max hh_mono).neg)
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-h (max r 0))) (Ioi (0 : ℝ)) volume := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [max_eq_left hr0, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (Real.exp_pos _).le)]
    have hexp : Real.exp (-h r) ≤ Real.exp (-b) * Real.exp (-a * r) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hlin r hr0])
    calc r ^ k * Real.exp (-h r)
        ≤ r ^ k * (Real.exp (-b) * Real.exp (-a * r)) :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg hr0 k)
      _ = Real.exp (-b) * (r ^ k * Real.exp (-a * r)) := by ring
  refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only; rw [max_eq_left (le_of_lt hr)]

private lemma integrableOn_pow_mul_expNegEReal_radialLegendre (k : ℕ) (h : ℝ → ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * expNegEReal (radialLegendre h r)) (Ioi (0 : ℝ)) volume := by
  have hdom := (integrableOn_pow_mul_exp_neg_mul_Ioi k zero_lt_one).const_mul (Real.exp (h 1))
  have hmeas : Measurable (fun r : ℝ ↦ r ^ k * expNegEReal (radialLegendre h r)) :=
    (measurable_id.pow_const k).mul (measurable_expNegEReal_radialLegendre h)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (expNegEReal_nonneg _))]
  calc r ^ k * expNegEReal (radialLegendre h r)
      ≤ r ^ k * (Real.exp (h 1) * Real.exp (-r)) :=
        mul_le_mul_of_nonneg_left (expNegEReal_radialLegendre_le h r) (pow_nonneg hr0 k)
    _ = Real.exp (h 1) * (r ^ k * Real.exp (-1 * r)) := by rw [neg_one_mul]; ring

private lemma integrableOn_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2 / 2)) (Ioi (0 : ℝ)) volume := by
  have hs : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := (k : ℝ))
    (by norm_num) hs).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.rpow_natCast]; congr 2; ring

private lemma lintegral_Ioi_eq_lintegral_exp (φ : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), φ r = ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) * φ (Real.exp t) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, Real.range_exp]
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := (univ : Set ℝ)) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn φ,
    Measure.restrict_univ]
  exact lintegral_congr fun t ↦ by rw [abs_of_pos (Real.exp_pos t)]

private lemma radial_pl_pointwise (k : ℕ) (h : ℝ → ℝ) (s t : ℝ) :
    (ENNReal.ofReal (Real.exp s * ((Real.exp s) ^ k * Real.exp (-h (Real.exp s))))).rpow (1 / 2) *
      (ENNReal.ofReal (Real.exp t *
        ((Real.exp t) ^ k * expNegEReal (radialLegendre h (Real.exp t))))).rpow (1 / 2) ≤
      ENNReal.ofReal (Real.exp ((s + t) / 2) *
        ((Real.exp ((s + t) / 2)) ^ k * Real.exp (-(Real.exp ((s + t) / 2)) ^ 2 / 2))) := by
  set A : ℝ := Real.exp s * ((Real.exp s) ^ k * Real.exp (-h (Real.exp s)))
  set B : ℝ := Real.exp t * ((Real.exp t) ^ k * expNegEReal (radialLegendre h (Real.exp t)))
  set C : ℝ := Real.exp ((s + t) / 2) *
    ((Real.exp ((s + t) / 2)) ^ k * Real.exp (-(Real.exp ((s + t) / 2)) ^ 2 / 2))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (Real.exp_pos _).le k) (expNegEReal_nonneg _))
  have hC_nn : 0 ≤ C := by positivity
  have hAB_le_C2 : A * B ≤ C ^ 2 := by
    have hleg : ((Real.exp (s + t) - h (Real.exp s) : ℝ) : EReal) ≤
        radialLegendre h (Real.exp t) := by
      rw [radialLegendre_def]
      have heq : Real.exp t * Real.exp s = Real.exp (s + t) := by rw [← Real.exp_add, add_comm]
      rw [← heq]
      exact le_iSup (fun u : Set.Ici (0 : ℝ) ↦ ((Real.exp t * u.1 - h u.1 : ℝ) : EReal))
        ⟨Real.exp s, (Real.exp_pos s).le⟩
    have hexp_leg : expNegEReal (radialLegendre h (Real.exp t)) ≤
        Real.exp (h (Real.exp s)) * Real.exp (-Real.exp (s + t)) := by
      calc expNegEReal (radialLegendre h (Real.exp t))
          ≤ expNegEReal ((Real.exp (s + t) - h (Real.exp s) : ℝ) : EReal) :=
            expNegEReal_le_expNegEReal (EReal.coe_ne_bot _) hleg
        _ = Real.exp (-(Real.exp (s + t) - h (Real.exp s))) := expNegEReal_coe _
        _ = Real.exp (h (Real.exp s)) * Real.exp (-Real.exp (s + t)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hprod_exp : Real.exp (-h (Real.exp s)) * expNegEReal (radialLegendre h (Real.exp t)) ≤
        Real.exp (-Real.exp (s + t)) := by
      calc Real.exp (-h (Real.exp s)) * expNegEReal (radialLegendre h (Real.exp t))
          ≤ Real.exp (-h (Real.exp s)) *
              (Real.exp (h (Real.exp s)) * Real.exp (-Real.exp (s + t))) :=
            mul_le_mul_of_nonneg_left hexp_leg (Real.exp_pos _).le
        _ = (Real.exp (-h (Real.exp s)) * Real.exp (h (Real.exp s))) *
              Real.exp (-Real.exp (s + t)) := by ring
        _ = Real.exp (-Real.exp (s + t)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h1 : Real.exp ((s + t) / 2) ^ 2 = Real.exp (s + t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((s + t) / 2) * Real.exp ((s + t) / 2) = Real.exp s * Real.exp t := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : (Real.exp ((s + t) / 2) ^ k) ^ 2 = (Real.exp s) ^ k * (Real.exp t) ^ k := by
      rw [sq, ← mul_pow, h2, mul_pow]
    have h4 : Real.exp (-(Real.exp ((s + t) / 2)) ^ 2 / 2) ^ 2 = Real.exp (-Real.exp (s + t)) := by
      rw [sq, ← Real.exp_add, h1]; congr 1; ring
    have hC_sq : C ^ 2 =
        (Real.exp s * (Real.exp s) ^ k) * (Real.exp t * (Real.exp t) ^ k) *
          Real.exp (-Real.exp (s + t)) := by
      dsimp only [C]
      calc (Real.exp ((s + t) / 2) *
              (Real.exp ((s + t) / 2) ^ k * Real.exp (-(Real.exp ((s + t) / 2)) ^ 2 / 2))) ^ 2
          = (Real.exp ((s + t) / 2) * Real.exp ((s + t) / 2)) *
              ((Real.exp ((s + t) / 2) ^ k) ^ 2) *
              (Real.exp (-(Real.exp ((s + t) / 2)) ^ 2 / 2) ^ 2) := by ring
        _ = (Real.exp s * Real.exp t) * ((Real.exp s) ^ k * (Real.exp t) ^ k) *
              Real.exp (-Real.exp (s + t)) := by rw [h2, h3, h4]
        _ = _ := by ring
    rw [hC_sq]
    calc A * B
        = (Real.exp s * (Real.exp s) ^ k) * (Real.exp t * (Real.exp t) ^ k) *
            (Real.exp (-h (Real.exp s)) * expNegEReal (radialLegendre h (Real.exp t))) := by
          dsimp only [A, B]; ring
      _ ≤ (Real.exp s * (Real.exp s) ^ k) * (Real.exp t * (Real.exp t) ^ k) *
            Real.exp (-Real.exp (s + t)) :=
          mul_le_mul_of_nonneg_left hprod_exp (by positivity)
  have hAB_rpow : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ C := by
    rw [← Real.mul_rpow hA_nn hB_nn]
    calc (A * B) ^ (1 / 2 : ℝ)
        ≤ (C ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hA_nn hB_nn) hAB_le_C2 (by norm_num)
      _ = C := by rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC_nn]; norm_num
  change ENNReal.ofReal A ^ (1 / 2 : ℝ) * ENNReal.ofReal B ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C
  rw [ENNReal.ofReal_rpow_of_nonneg hA_nn (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg hB_nn (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hA_nn _)]
  exact ENNReal.ofReal_le_ofReal hAB_rpow

/-- One-dimensional radial Prékopa–Leindler inequality
(`new3.tex`, eq. `\label{c110}`). -/
theorem radial_blaschke_santalo_oneDim (k : ℕ) {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) (hh_conv : ConvexOn ℝ (Ici 0) h)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-h r)) *
        (∫ r in Ioi (0 : ℝ), r ^ k * expNegEReal (radialLegendre h r)) ≤
      (∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2)) ^ 2 := by
  have hint1 := integrableOn_pow_mul_exp_neg_h k hh_mono hh_conv hh_int
  have hint2 := integrableOn_pow_mul_expNegEReal_radialLegendre k h
  have hint3 := integrableOn_pow_mul_exp_neg_sq_div_two k
  have hnn1 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ r ^ k * Real.exp (-h r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) k) (Real.exp_pos _).le
  have hnn2 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ ↦ r ^ k * expNegEReal (radialLegendre h r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) k) (expNegEReal_nonneg _)
  have hnn3 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) k) (Real.exp_pos _).le
  let g₁ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (Real.exp s * ((Real.exp s) ^ k * Real.exp (-h (max (Real.exp s) 0))))
  let g₂ : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp t * ((Real.exp t) ^ k * expNegEReal (radialLegendre h (Real.exp t))))
  let g₃ : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (Real.exp u * ((Real.exp u) ^ k * Real.exp (-(Real.exp u) ^ 2 / 2)))
  have hg₁_meas : Measurable g₁ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.mul
      ((Real.measurable_exp.pow_const k).mul
        (Real.measurable_exp.comp ((measurable_h_max hh_mono).comp Real.measurable_exp).neg)))
  have hg₂_meas : Measurable g₂ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.mul
      ((Real.measurable_exp.pow_const k).mul
        ((measurable_expNegEReal_radialLegendre h).comp Real.measurable_exp)))
  have hg₃_meas : Measurable g₃ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.mul
      ((Real.measurable_exp.pow_const k).mul
        (Real.measurable_exp.comp (((Real.measurable_exp.pow_const 2).neg).div_const 2))))
  have hPL_cond : ∀ s t : ℝ,
      (g₁ s).rpow (1 - 1 / 2) * (g₂ t).rpow (1 / 2) ≤
        g₃ ((1 - (1 / 2 : ℝ)) • s + (1 / 2 : ℝ) • t) := fun s t ↦ by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hmid : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • t = (s + t) / 2 := by simp [smul_eq_mul]; ring
    dsimp only [g₁, g₂, g₃]
    rw [hhalf, hmid, max_eq_left (Real.exp_pos s).le]
    exact radial_pl_pointwise k h s t
  have hPL := (MeasureTheory.Measure.hasPrekopaLeindler_def volume (1 / 2 : ℝ)).mp
    (TauCeti.Real.hasPrekopaLeindler_volume (θ := 1 / 2) (by norm_num) (by norm_num))
    hg₁_meas hg₂_meas hg₃_meas hPL_cond
  have hPL_sq : (∫⁻ s, g₁ s) * (∫⁻ t, g₂ t) ≤ (∫⁻ u, g₃ u) ^ 2 := by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hPL
    calc (∫⁻ s, g₁ s) * (∫⁻ t, g₂ t)
        = ((∫⁻ s, g₁ s) ^ (1 / 2 : ℝ) * (∫⁻ s, g₁ s) ^ (1 / 2 : ℝ)) *
            ((∫⁻ t, g₂ t) ^ (1 / 2 : ℝ) * (∫⁻ t, g₂ t) ^ (1 / 2 : ℝ)) := by
          rw [ennreal_rpow_half_mul_self, ennreal_rpow_half_mul_self]
      _ = ((∫⁻ s, g₁ s) ^ (1 / 2 : ℝ) * (∫⁻ t, g₂ t) ^ (1 / 2 : ℝ)) *
            ((∫⁻ s, g₁ s) ^ (1 / 2 : ℝ) * (∫⁻ t, g₂ t) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (∫⁻ u, g₃ u) * (∫⁻ u, g₃ u) := mul_le_mul' hPL hPL
      _ = (∫⁻ u, g₃ u) ^ 2 := (sq _).symm
  have hI1 : ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-h r)) = ∫⁻ s, g₁ s := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1 hnn1, lintegral_Ioi_eq_lintegral_exp]
    exact lintegral_congr fun s ↦ by
      dsimp only [g₁]; rw [max_eq_left (Real.exp_pos s).le, ENNReal.ofReal_mul (Real.exp_pos s).le]
  have hI2 : ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ k * expNegEReal (radialLegendre h r)) =
      ∫⁻ t, g₂ t := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2 hnn2, lintegral_Ioi_eq_lintegral_exp]
    exact lintegral_congr fun t ↦ by dsimp only [g₂]; rw [ENNReal.ofReal_mul (Real.exp_pos t).le]
  have hI3 : ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2)) =
      ∫⁻ u, g₃ u := by
    rw [ofReal_integral_eq_lintegral_ofReal hint3 hnn3, lintegral_Ioi_eq_lintegral_exp]
    exact lintegral_congr fun u ↦ by dsimp only [g₃]; rw [ENNReal.ofReal_mul (Real.exp_pos u).le]
  rw [← hI1, ← hI2, ← hI3, ← ENNReal.ofReal_mul (integral_nonneg_of_ae hnn1),
    sq, ← ENNReal.ofReal_mul (integral_nonneg_of_ae hnn3), ← sq] at hPL_sq
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hPL_sq

section RadialBS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `x ↦ Real.exp (-h ‖x‖)` on `E`. -/
theorem integrable_exp_neg_comp_norm {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) (hh_conv : ConvexOn ℝ (Ici 0) h)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0)) :
    Integrable (fun x : E ↦ Real.exp (-h ‖x‖)) volume := by
  obtain ⟨a, ha, b, hlin⟩ := exists_linear_lower_bound_of_convexOn_Ici hh_mono hh_conv hh_int
  have hdom : Integrable (fun x : E ↦ Real.exp (-b) * Real.exp (-a * ‖x‖)) volume :=
    (integrable_exp_neg_mul_norm (E := E) ha).const_mul (Real.exp (-b))
  have hmeas : Measurable (fun x : E ↦ Real.exp (-h (max ‖x‖ 0))) :=
    Real.measurable_exp.comp ((measurable_h_max hh_mono).comp continuous_norm.measurable).neg
  have heq : (fun x : E ↦ Real.exp (-h (max ‖x‖ 0))) = (fun x : E ↦ Real.exp (-h ‖x‖)) := by
    ext x; rw [max_eq_left (norm_nonneg x)]
  rw [← heq]
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [max_eq_left (norm_nonneg x), Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlin ‖x‖ (norm_nonneg x)])

/-- Integrability of `x ↦ expNegEReal (legendreTransform (fun y ↦ (h ‖y‖ : EReal)) x)` on `E`. -/
theorem integrable_expNegEReal_legendreTransform_comp_norm {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) :
    Integrable (fun x : E ↦ expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x))
      volume := by
  have heq : (fun x : E ↦ expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x)) =
      (fun x : E ↦ expNegEReal (radialLegendre h ‖x‖)) := by
    ext x; rw [legendreTransform_comp_norm hh_mono x]
  rw [heq]
  have hdom : Integrable (fun x : E ↦ Real.exp (h 1) * Real.exp (-1 * ‖x‖)) volume :=
    (integrable_exp_neg_mul_norm (E := E) zero_lt_one).const_mul (Real.exp (h 1))
  have hmeas : Measurable (fun x : E ↦ expNegEReal (radialLegendre h ‖x‖)) :=
    (measurable_expNegEReal_radialLegendre h).comp continuous_norm.measurable
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (expNegEReal_nonneg _), neg_one_mul]
  exact expNegEReal_radialLegendre_le h ‖x‖

/-- Gaussian integral on a finite-dimensional real inner product space `E`:
`∫ x : E, exp (-‖x‖ ^ 2 / 2) = (√(2 π)) ^ (finrank ℝ E)`. -/
theorem integral_exp_neg_norm_sq_div_two :
    ∫ x : E, Real.exp (-‖x‖ ^ 2 / 2) = (Real.sqrt (2 * Real.pi)) ^ Module.finrank ℝ E := by
  set n : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let e_meas : E ≃ᵐ (Fin n → ℝ) :=
    e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e_meas volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)).comp
      e.measurePreserving
  have hnorm : ∀ x : E, ‖x‖ ^ 2 = ∑ i : Fin n, (e_meas x i) ^ 2 := fun x ↦ by
    have h1 : ‖x‖ = ‖e x‖ := (e.norm_map x).symm
    rw [h1, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e_meas, Real.norm_eq_abs, sq_abs]
  let g : (Fin n → ℝ) → ℝ := fun y ↦ ∏ i : Fin n, Real.exp (-(y i) ^ 2 / 2)
  have hfun : (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) = fun x ↦ g (e_meas x) := by
    ext x
    dsimp only [g]
    rw [hnorm x, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [hfun, hmp.integral_comp']
  change ∫ y : Fin n → ℝ, (∏ i : Fin n, Real.exp (-(y i) ^ 2 / 2)) ∂(Measure.pi fun _ ↦ volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_pow (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)),
    Fintype.card_fin]
  congr 1
  have hg : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) =
      (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    ext t; congr 1; ring
  rw [hg, integral_gaussian (1 / 2 : ℝ)]
  congr 1; ring

/-- Lemma 4.3 (`\label{c101}`, eq. `\label{c102}`): functional Blaschke–Santaló inequality for
radially symmetric functions `x ↦ h ‖x‖` on any finite-dimensional real inner product space `E`. -/
theorem radial_blaschke_santalo {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) (hh_conv : ConvexOn ℝ (Ici 0) h)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0)) :
    (∫ x : E, Real.exp (-h ‖x‖)) *
        (∫ x : E, expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x)) ≤
      (2 * Real.pi) ^ Module.finrank ℝ E := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    set ω : ℝ := (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1)
    have hcomp1 : ∫ x : E, Real.exp (-h ‖x‖) =
        ω * ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * Real.exp (-h r) := by
      simpa only [ω, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
        MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E))
          (fun r : ℝ ↦ Real.exp (-h r))
    have hcomp2 :
        ∫ x : E, expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x) =
          ω * ∫ r in Ioi (0 : ℝ),
            r ^ (Module.finrank ℝ E - 1) * expNegEReal (radialLegendre h r) := by
      have heq :
          (fun x : E ↦ expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x)) =
            (fun x : E ↦ expNegEReal (radialLegendre h ‖x‖)) := by
        ext x; rw [legendreTransform_comp_norm hh_mono x]
      rw [heq]
      simpa only [ω, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
        MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E))
          (fun r : ℝ ↦ expNegEReal (radialLegendre h r))
    have hcomp3 : ∫ x : E, Real.exp (-‖x‖ ^ 2 / 2) =
        ω * ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * Real.exp (-r ^ 2 / 2) := by
      simpa only [ω, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
        MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E))
          (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2))
    have h1D := radial_blaschke_santalo_oneDim (Module.finrank ℝ E - 1) hh_mono hh_conv hh_int
    calc (∫ x : E, Real.exp (-h ‖x‖)) *
            (∫ x : E, expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x))
        = ω ^ 2 * ((∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * Real.exp (-h r)) *
            (∫ r in Ioi (0 : ℝ),
              r ^ (Module.finrank ℝ E - 1) * expNegEReal (radialLegendre h r))) := by
          rw [hcomp1, hcomp2]; ring
      _ ≤ ω ^ 2 *
            (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * Real.exp (-r ^ 2 / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1D (sq_nonneg ω)
      _ = (∫ x : E, Real.exp (-‖x‖ ^ 2 / 2)) ^ 2 := by rw [hcomp3]; ring
      _ = ((Real.sqrt (2 * Real.pi)) ^ Module.finrank ℝ E) ^ 2 := by
          rw [integral_exp_neg_norm_sq_div_two]
      _ = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ Module.finrank ℝ E := by
          rw [← pow_mul, mul_comm (Module.finrank ℝ E) 2, pow_mul]
      _ = (2 * Real.pi) ^ Module.finrank ℝ E := by
          rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hvol : volume (univ : Set E) = 1 := volume_univ_eq_one_of_finrank_zero h0
    have hI1 : ∫ x : E, Real.exp (-h ‖x‖) = Real.exp (-h 0) := by
      have hconst : (fun x : E ↦ Real.exp (-h ‖x‖)) = fun _ : E ↦ Real.exp (-h 0) := by
        ext x; rw [Subsingleton.elim x 0, norm_zero]
      rw [hconst, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
    have hI2 : ∫ x : E, expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x) =
        Real.exp (h 0) := by
      have hconst :
          (fun x : E ↦ expNegEReal (legendreTransform (fun y : E ↦ (h ‖y‖ : EReal)) x)) =
            fun _ : E ↦ Real.exp (h 0) := by
        ext x
        rw [Subsingleton.elim x 0, legendreTransform_comp_norm hh_mono 0, norm_zero,
          radialLegendre_zero hh_mono, expNegEReal_coe, neg_neg]
      rw [hconst, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
    rw [h0, pow_zero, hI1, hI2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Specialization of Lemma 4.3 (`\label{c101}`, eq. `\label{c102}`) to
`EuclideanSpace ℝ (Fin n)`. -/
theorem radial_blaschke_santalo_euclidean (n : ℕ) {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Ici 0)) (hh_conv : ConvexOn ℝ (Ici 0) h)
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0)) :
    (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-h ‖x‖)) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          expNegEReal (legendreTransform (fun y : EuclideanSpace ℝ (Fin n) ↦ (h ‖y‖ : EReal)) x)) ≤
      (2 * Real.pi) ^ n := by
  simpa [finrank_euclideanSpace_fin] using
    radial_blaschke_santalo (E := EuclideanSpace ℝ (Fin n)) hh_mono hh_conv hh_int

end RadialBS

end Lemma43

end Papers.arxiv_1403_0319
