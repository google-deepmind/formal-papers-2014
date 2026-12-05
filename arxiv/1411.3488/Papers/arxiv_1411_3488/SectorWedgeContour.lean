module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi
   Mao, Ai-Guo Xiao, "The subordinated processes controlled by a family of subordinators and
   corresponding Fokker-Planck type equations", arXiv:1411.3488 (v1),
   https://arxiv.org/abs/1411.3488, DOI: https://doi.org/10.1088/1742-5468/2014/12/P12002.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1411_3488.ContourLaplace
public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.PowerScaledSubordination

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_1411_3488.ContourRefutation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Sectorial Branch Validity and Cauchy Wedge Contour Repair (Section 4)

Sharp repair of the contour-integral step in Section 4 Eq. (41) of Shi, Yu, Huang, Mao,
and Xiao (`arXiv:1411.3488v1`), resolving both the half-plane divergence and branch-cut
discrepancies proved in `ContourRefutation.lean`:

1. **Sectorial domain `Complex.openSector (α * π / 2)`**: for `0 < α < 1` and every `s` in
   `Complex.openSector (α * Real.pi / 2)`, `w := s ^ (1 / α : ℂ)` satisfies `0 < w.re`,
   `w ^ (α : ℂ) = s`, and `s ^ ((1 - α) / α : ℂ) * w ^ (α - 1 : ℂ) = 1`. Both rays
   `a + sectorRay (±θ) r` (`a > 0`, `r ≥ 0`, `|θ| < α * π / 2`) lie inside this sector.
2. **Line 3 sectorial identity**: pointwise validity of the Eq. (41) line-3 kernel identity
   on `Complex.openSector (α * Real.pi / 2)` (`section4_eq41_line3_valid_on_openSector`).
3. **Cauchy wedge contour deformation (`wedgeIntegral`)**: via the 2D divergence theorem,
   `verticalLineIntegral a G = wedgeIntegral a θ G` for every function continuous and quadratically
   decaying (`‖G s‖ ≤ C / (1 + ‖s‖) ^ 2`) on `{s | a ≤ s.re ∧ (s.re - a) * tan θ ≤ |s.im|}`
   and holomorphic on its interior, as well as under `HasHalfPlaneDecay σ₀ 0 G`.
4. **Repaired Eq. (41) and witness**: exact wedge-contour identity for `u * L{W}(u) - f₁(x, 0)`
   with global non-vacuity instantiation on `freeParentPDF` (`F = 0`, `x ≠ 0`).

## Formalization Notes

See `Papers/arxiv-1411.3488/README.md` (`## Formalization Notes`) and `ContourRefutation.lean`
for the corresponding vertical-contour obstructions in Section 4 Eq. (41) lines 3--4 and Eq. (43).
-/

public section

noncomputable section

open Filter MeasureTheory Set LaplaceTransform
open scoped Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Sectorial Domain `Complex.openSector (α * π / 2)` and Rays -/

private lemma cpow_re_of_ne_zero {w : ℂ} {p : ℝ} (hw : w ≠ 0) :
    (w ^ (p : ℂ)).re = ‖w‖ ^ p * Real.cos (p * w.arg) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, Complex.log_re, Complex.log_im]
  rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hw), zero_add, mul_comm p w.arg]

/-- On `Complex.openSector (α * Real.pi / 2)` (`0 < α < 1`), the principal fractional power
`w := s ^ ((1 / α : ℝ) : ℂ)` lies in the open right half-plane (`0 < w.re`), inverts `· ^ α`
(`w ^ (α : ℂ) = s`), has `Complex.log w = ((1 / α : ℝ) : ℂ) * Complex.log s`, and satisfies the
prefactor cancellation `s ^ (((1 - α) / α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) = 1`. -/
theorem openSector_valid {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ}
    (hs : s ∈ Complex.openSector (α * Real.pi / 2)) :
    let w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
    0 < s.re ∧ 0 < w.re ∧ w ≠ 0 ∧ w ^ (α : ℂ) = s ∧
      Complex.log w = ((1 / α : ℝ) : ℂ) * Complex.log s ∧
      s ^ (((1 - α) / α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) = 1 := by
  intro w
  rw [Complex.mem_openSector_iff] at hs
  obtain ⟨hs_ne, hs_arg⟩ := hs
  have hs_arg_pi2 : |s.arg| < Real.pi / 2 := hs_arg.trans (by nlinarith [Real.pi_pos])
  have hs_re : 0 < s.re := by
    have hcos : 0 < Real.cos s.arg := Real.cos_pos_of_mem_Ioo (abs_lt.mp hs_arg_pi2)
    rw [← Complex.norm_mul_cos_arg s, mul_comm]
    exact mul_pos hcos (norm_pos_iff.mpr hs_ne)
  have hwa_abs : |(1 / α) * s.arg| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hα0)]
    calc (1 / α) * |s.arg| < (1 / α) * (α * Real.pi / 2) :=
          mul_lt_mul_of_pos_left hs_arg (one_div_pos.mpr hα0)
      _ = Real.pi / 2 := by field_simp [hα0.ne']
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [cpow_re_of_ne_zero hs_ne]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _)
      (Real.cos_pos_of_mem_Ioo (abs_lt.mp hwa_abs))
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hs_arg_Ioc : s.arg ∈ Ioc (-(α * Real.pi)) (α * Real.pi) := by
    have hlt := abs_lt.mp hs_arg
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hwα : w ^ (α : ℂ) = s := by
    simpa [w, one_div] using TauCeti.cpow_inv_cpow_of_arg_mem_Ioc hα0 hs_arg_Ioc
  let z : ℂ := ((1 / α : ℝ) : ℂ) * Complex.log s
  have hz_exp : Complex.exp z = w := by
    dsimp [z, w]; rw [Complex.cpow_def_of_ne_zero hs_ne, mul_comm]
  have hz_im : z.im = (1 / α) * s.arg := by simp [z, Complex.mul_im, Complex.log_im]
  have hz_log : Complex.log w = z := by
    rw [← hz_exp]
    have hbd := abs_lt.mp hwa_abs
    exact Complex.log_exp (by linarith [hz_im, Real.pi_pos]) (by linarith [hz_im, Real.pi_pos])
  have hpref : s ^ (((1 - α) / α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) = 1 := by
    rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.cpow_def_of_ne_zero hw_ne, hz_log,
      ← Complex.exp_add]
    have hzero : Complex.log s * (((1 - α) / α : ℝ) : ℂ) +
        ((1 / α : ℝ) : ℂ) * Complex.log s * ((α - 1 : ℝ) : ℂ) = 0 := by
      push_cast; field_simp [hα0.ne']; ring
    rw [hzero, Complex.exp_zero]
  exact ⟨hs_re, hw_re, hw_ne, hwα, hz_log, hpref⟩

/-- Characterization of vertical contour points `(a : ℂ) + (y : ℂ) * Complex.I` (`0 < a`) that
lie in `Complex.openSector (α * Real.pi / 2)` (`0 < α < 1`). -/
theorem add_mul_I_mem_openSector_iff {α a y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    (a : ℂ) + (y : ℂ) * Complex.I ∈ Complex.openSector (α * Real.pi / 2) ↔
      |y| < a * Real.tan (α * Real.pi / 2) := by
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
  have harg : s.arg = Real.arctan (y / a) := arg_add_mul_I_eq_arctan ha
  have hθ_lo : -(Real.pi / 2) < α * Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hθ_hi : α * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  rw [Complex.mem_openSector_iff, and_iff_right hs_ne, harg]
  have habs_arg : |Real.arctan (y / a)| = Real.arctan (|y| / a) := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr (div_nonneg hy ha.le)), abs_of_nonneg hy]
    · rw [abs_of_neg (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos hy ha)), abs_of_neg hy,
        ← Real.arctan_neg, neg_div]
  rw [habs_arg, show α * Real.pi / 2 = Real.arctan (Real.tan (α * Real.pi / 2)) from
    (Real.arctan_tan hθ_lo hθ_hi).symm, Real.arctan_lt_arctan_iff, div_lt_iff₀ ha,
    Real.tan_arctan, mul_comm]

/-- Every point `(a : ℂ) + Complex.sectorRay θ r` (`a > 0`, `r ≥ 0`, `|θ| < α * Real.pi / 2`)
lies in `Complex.openSector (α * Real.pi / 2)`. -/
theorem add_polar_mem_openSector {α a r θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    (hr : 0 ≤ r) (hθ : |θ| < α * Real.pi / 2) :
    (a : ℂ) + Complex.sectorRay θ r ∈ Complex.openSector (α * Real.pi / 2) := by
  set s : ℂ := (a : ℂ) + Complex.sectorRay θ r
  have hθ_pi2 : |θ| < Real.pi / 2 := hθ.trans (by nlinarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ_pi2)
  have hs_re : s.re = a + r * Real.cos θ := by
    dsimp [s]
    rw [Complex.sectorRay_def]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hs_im : s.im = r * Real.sin θ := by
    dsimp [s]
    rw [Complex.sectorRay_def]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hre_pos : 0 < s.re := by rw [hs_re]; nlinarith
  have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  rw [hs_eq, add_mul_I_mem_openSector_iff hα0 hα1 hre_pos, hs_re, hs_im, abs_mul, abs_of_nonneg hr]
  have hθ_ab : |θ| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [abs_nonneg θ], hθ_pi2⟩
  have hα_ab : α * Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have htan_lt : |Real.tan θ| < Real.tan (α * Real.pi / 2) := by
    rw [show |Real.tan θ| = Real.tan |θ| by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h
          (abs_lt.mp hθ_pi2).2.le)]
      · rw [abs_of_neg h, ← abs_neg (Real.tan θ), ← Real.tan_neg, abs_of_nonneg
          (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h.le)
            (by linarith [abs_lt.mp hθ_pi2]))]]
    exact Real.strictMonoOn_tan hθ_ab hα_ab hθ
  have htan_pos : 0 < Real.tan (α * Real.pi / 2) := by
    simpa [Real.tan_zero] using Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩ hα_ab (by positivity)
  have hsin : |Real.sin θ| = |Real.tan θ| * Real.cos θ := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos, div_mul_cancel₀ _ hcos.ne']
  rw [hsin]
  calc r * (|Real.tan θ| * Real.cos θ) = |Real.tan θ| * (r * Real.cos θ) := by ring
    _ ≤ Real.tan (α * Real.pi / 2) * (r * Real.cos θ) :=
        mul_le_mul_of_nonneg_right htan_lt.le (mul_nonneg hr hcos.le)
    _ < Real.tan (α * Real.pi / 2) * (a + r * Real.cos θ) := by
        nlinarith [htan_pos, ha]
    _ = (a + r * Real.cos θ) * Real.tan (α * Real.pi / 2) := by ring

/-! ### Part 2: Sharp Repair 1 — Eq. (41) Line 3 on `Complex.openSector (α * π / 2)` -/

/-- Complex scalar homogeneity of `complexFokkerPlanck1D`. -/
theorem complexFokkerPlanck1D_const_mul (F : ℝ → ℝ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    complexFokkerPlanck1D F (fun y ↦ c * u y) x = c * complexFokkerPlanck1D F u x := by
  simp only [complexFokkerPlanck1D_apply, mul_left_comm _ c,
    show deriv (fun y ↦ c * u y) = fun y ↦ c * deriv u y from
      funext fun _ ↦ deriv_const_mul_field c,
    deriv_const_mul_field]
  ring

/-- Local neighborhood congruence for `complexFokkerPlanck1D`. -/
theorem complexFokkerPlanck1D_congr (F : ℝ → ℝ) {u v : ℝ → ℂ} {x : ℝ} (h : u =ᶠ[𝓝 x] v) :
    complexFokkerPlanck1D F u x = complexFokkerPlanck1D F v x := by
  have hm : (fun y ↦ (F y : ℂ) * u y) =ᶠ[𝓝 x] fun y ↦ (F y : ℂ) * v y :=
    h.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]
  rw [complexFokkerPlanck1D_apply, complexFokkerPlanck1D_apply, hm.deriv_eq, h.deriv.deriv_eq]

/-- **Sharp Repair 1 (Eq. (41) line 3 sectorial validity)**: for every `0 < α < 1`, `0 < β`, and
`s ∈ Complex.openSector (α * Real.pi / 2)` where `f₁ := scaledParentPDF α β f` is locally
Laplace-integrable near `x` at rate `(w.re) ^ α` (`w := s ^ (1 / α : ℂ)`), the line-3 kernel
substitution holds pointwise cleanly without branch-cut discontinuities. -/
theorem section4_eq41_line3_valid_on_openSector {α β : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} {s : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hs : s ∈ Complex.openSector (α * Real.pi / 2))
    (h_int : ∃ s₀ ∈ 𝓝 x, ∀ y ∈ s₀, IntegrableOn
      (fun τ ↦ Real.exp (-((s ^ ((1 / α : ℝ) : ℂ)).re) ^ α * τ) *
        scaledParentPDF α β f y τ) (Ioi 0)) (u : ℂ) :
    let w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
    let f₁ := scaledParentPDF α β f
    let W := subordinatedPDF f (section4PDF α β)
    0 < w.re ∧ w ^ (α : ℂ) = s ∧
      complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x =
        s ^ (((1 - α) / α : ℝ) : ℂ) *
          complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) w) x ∧
      complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x *
          section4MultiplierLaplace α β (u ^ (α : ℂ) - s) =
        section4ContourKernelTilde α β u s *
          complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) w) x := by
  intro w f₁ W
  obtain ⟨_, hw_re, hw_ne, hwα, _, hpref⟩ := openSector_valid hα0 hα1 hs
  obtain ⟨s₀, hs₀, hball⟩ := h_int
  have hwinv : w ^ ((1 - α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hw_ne, show ((1 - α : ℝ) : ℂ) + ((α - 1 : ℝ) : ℂ) = 0 by
      push_cast; ring, Complex.cpow_zero]
  have hs_eq_w : s ^ (((1 - α) / α : ℝ) : ℂ) = w ^ ((1 - α : ℝ) : ℂ) := by
    have hmul : s ^ (((1 - α) / α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) =
        w ^ ((1 - α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) := hpref.trans hwinv.symm
    have hne0 : w ^ ((α - 1 : ℝ) : ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne))
    exact mul_right_cancel₀ hne0 hmul
  have hev : (fun y ↦ laplaceTransform (f₁ y) s) =ᶠ[𝓝 x]
      fun y ↦ s ^ (((1 - α) / α : ℝ) : ℂ) * laplaceTransform (W y) w := by
    refine eventually_of_mem hs₀ fun y hy ↦ ?_
    dsimp only
    rw [show W y = subordinatedPDF f (section4PDF α β) y from rfl,
      laplaceTransform_subordinatedPDF_section4 hα0 hα1 hβ hw_re (hball y hy), hwα,
      hs_eq_w, ← mul_assoc, hwinv, one_mul]
  have hline3 : complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x =
      s ^ (((1 - α) / α : ℝ) : ℂ) *
        complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) w) x := by
    rw [complexFokkerPlanck1D_congr F hev, complexFokkerPlanck1D_const_mul]
  have hker : complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x *
      section4MultiplierLaplace α β (u ^ (α : ℂ) - s) =
      section4ContourKernelTilde α β u s *
        complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) w) x := by
    rw [hline3, section4ContourKernelTilde_eq]; ring
  exact ⟨hw_re, hwα, hline3, hker⟩

/-! ### Part 3: Hankel Wedge Contour and Cauchy Deformation -/

/-- Hankel-type wedge contour integral of `G` with apex `a : ℝ` and half-opening angle `θ : ℝ`:
$$\frac{1}{2\pi i} \left( \int_0^\infty G(a + r e^{i\theta}) e^{i\theta}\,dr
- \int_0^\infty G(a + r e^{-i\theta}) e^{-i\theta}\,dr \right).$$ -/
def wedgeIntegral (a θ : ℝ) (G : ℂ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ((∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay θ r) *
        Complex.exp ((θ : ℂ) * Complex.I)) -
      ∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
        Complex.exp (-((θ : ℂ) * Complex.I)))

/-- Function-level unfolding of `wedgeIntegral`. -/
theorem wedgeIntegral_def (a θ : ℝ) (G : ℂ → ℂ) :
    wedgeIntegral a θ G =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay θ r) *
            Complex.exp ((θ : ℂ) * Complex.I)) -
          ∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
            Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [wedgeIntegral]

/-- Pointwise evaluation of `wedgeIntegral`. -/
@[simp]
theorem wedgeIntegral_apply (a θ : ℝ) (G : ℂ → ℂ) :
    wedgeIntegral a θ G =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay θ r) *
            Complex.exp ((θ : ℂ) * Complex.I)) -
          ∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
            Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [wedgeIntegral]

/-- The wedge contour integral of zero vanishes. -/
theorem wedgeIntegral_zero (a θ : ℝ) : wedgeIntegral a θ (fun _ ↦ 0) = 0 := by
  simp [wedgeIntegral_apply]

/-- Scalar multiplication pulls out of `wedgeIntegral`. -/
theorem wedgeIntegral_const_mul (a θ : ℝ) (c : ℂ) (G : ℂ → ℂ) :
    wedgeIntegral a θ (fun s ↦ c * G s) = c * wedgeIntegral a θ G := by
  simp only [wedgeIntegral_apply, mul_assoc c, integral_const_mul, ← mul_sub]
  ring

/-- Congruence along both wedge rays for `wedgeIntegral`. -/
theorem wedgeIntegral_congr {a θ : ℝ} {G₁ G₂ : ℂ → ℂ}
    (h_pos : ∀ r ∈ Ioi (0 : ℝ),
      G₁ ((a : ℂ) + Complex.sectorRay θ r) = G₂ ((a : ℂ) + Complex.sectorRay θ r))
    (h_neg : ∀ r ∈ Ioi (0 : ℝ),
      G₁ ((a : ℂ) + Complex.sectorRay (-θ) r) = G₂ ((a : ℂ) + Complex.sectorRay (-θ) r)) :
    wedgeIntegral a θ G₁ = wedgeIntegral a θ G₂ := by
  simp only [wedgeIntegral_apply]
  congr 2
  · exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [h_pos r hr]
  · exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [h_neg r hr]

/-- Lebesgue integrability along a wedge ray `r ↦ G (a + sectorRay γ r) * exp (γ * I)` on
`(0, ∞)` from continuity and quadratic decay along the ray. -/
theorem integrableOn_wedge_ray_of_bound {a γ C : ℝ} {G : ℂ → ℂ} (hC : 0 ≤ C)
    (hcont : ContinuousOn (fun r : ℝ ↦ G ((a : ℂ) + Complex.sectorRay γ r)) (Ioi 0))
    (hb : ∀ r ∈ Ioi (0 : ℝ),
      ‖G ((a : ℂ) + Complex.sectorRay γ r)‖ ≤
        C / (1 + ‖(a : ℂ) + Complex.sectorRay γ r‖) ^ 2) :
    IntegrableOn (fun r : ℝ ↦ G ((a : ℂ) + Complex.sectorRay γ r) *
      Complex.exp ((γ : ℂ) * Complex.I)) (Ioi 0) := by
  set M : ℝ := max (2 * |a|) 1
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMa : 2 * |a| ≤ M := le_max_left _ _
  have hm : AEStronglyMeasurable
      (fun r : ℝ ↦ G ((a : ℂ) + Complex.sectorRay γ r) * Complex.exp ((γ : ℂ) * Complex.I))
      (volume.restrict (Ioi 0)) :=
    (hcont.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have h_occ : IntegrableOn (fun r : ℝ ↦
      G ((a : ℂ) + Complex.sectorRay γ r) * Complex.exp ((γ : ℂ) * Complex.I)) (Ioc 0 M) := by
    refine (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self :
      IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 M)).mono' (hm.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hb r hr.1).trans ?_
    exact div_le_self hC (one_le_pow₀ (by linarith [norm_nonneg ((a : ℂ) + Complex.sectorRay γ r)]))
  have h_tail_maj : IntegrableOn (fun r : ℝ ↦ C * (1 + (r / 2) ^ 2)⁻¹) (Ioi M) := by
    have hi : Integrable (fun r : ℝ ↦ (1 + (r / 2) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_div (by norm_num : (2 : ℝ) ≠ 0)
    exact (hi.const_mul C).integrableOn
  have h_tail : IntegrableOn (fun r : ℝ ↦
      G ((a : ℂ) + Complex.sectorRay γ r) * Complex.exp ((γ : ℂ) * Complex.I)) (Ioi M) := by
    refine h_tail_maj.mono' (hm.mono_set (Ioi_subset_Ioi hM0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : M < r)
    have hr0 : 0 < r := hM0.trans hr
    have hnorm_lo : r / 2 ≤ ‖(a : ℂ) + Complex.sectorRay γ r‖ := by
      have htri := norm_sub_le_norm_add (Complex.sectorRay γ r) (a : ℂ)
      rw [Complex.norm_sectorRay γ hr0.le, Complex.norm_real, Real.norm_eq_abs,
        add_comm (Complex.sectorRay γ r) (a : ℂ)] at htri
      linarith
    have hsq : 1 + (r / 2) ^ 2 ≤ (1 + ‖(a : ℂ) + Complex.sectorRay γ r‖) ^ 2 := by
      have h1 : (1 + r / 2) ^ 2 ≤ (1 + ‖(a : ℂ) + Complex.sectorRay γ r‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : 1 + (r / 2) ^ 2 ≤ (1 + r / 2) ^ 2 := by nlinarith [hr0]
      exact h2.trans h1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hb r hr0).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hC
  exact (h_occ.union h_tail).mono_set (by rw [Ioc_union_Ioi_eq_Ioi hM0.le])

private lemma vertical_half_eq_ray_half {a θ σ C : ℝ} {G : ℂ → ℂ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi / 2) (hσ : σ = 1 ∨ σ = -1) (hC : 0 ≤ C)
    (hcont : ContinuousOn G {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|})
    (hdiff : ∀ s : ℂ, a < s.re → (s.re - a) * Real.tan θ < |s.im| → DifferentiableAt ℂ G s)
    (hb : ∀ s : ℂ, a ≤ s.re → (s.re - a) * Real.tan θ ≤ |s.im| →
      ‖G s‖ ≤ C / (1 + ‖s‖) ^ 2) :
    Tendsto (fun Y : ℝ ↦
        (∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (σ * θ) r) *
            Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I)) -
          σ * ∫ y in 0..Y, G ((a : ℂ) + (((σ * y : ℝ) : ℂ) * Complex.I)) * Complex.I)
      atTop (𝓝 0) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  let k : ℝ := Real.cos θ / Real.sin θ
  have hk0 : 0 < k := div_pos hcos hsin
  have htan_k : k * Real.tan θ = 1 := by
    dsimp [k]; rw [Real.tan_eq_sin_div_cos]; field_simp [hsin.ne', hcos.ne']
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let ζ : ℝ × ℝ → ℂ := fun p ↦
    ((a + p.1 * p.2 * k : ℝ) : ℂ) + ((σ * p.2 : ℝ) : ℂ) * Complex.I
  let u : ℝ × ℝ → ℂ := fun p ↦ ((p.1 * k : ℝ) : ℂ) + (σ : ℂ) * Complex.I
  let v : ℝ × ℝ → ℂ := fun p ↦ ((p.2 * k : ℝ) : ℂ)
  let f : ℝ × ℝ → ℂ := fun p ↦ G (ζ p) * u p
  let g : ℝ × ℝ → ℂ := fun p ↦ -(G (ζ p) * v p)
  have hζ_cont : Continuous ζ := by fun_prop
  have hu_cont : Continuous u := by fun_prop
  have hv_cont : Continuous v := by fun_prop
  have hζ_mem : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ p.2 →
      ζ p ∈ {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|} := fun p hp1 hp2 ↦ by
    have hre : (ζ p).re = a + p.1 * p.2 * k := by simp [ζ]
    have him : (ζ p).im = σ * p.2 := by simp [ζ]
    rw [Set.mem_ofPred_eq, hre, him, abs_mul, hσ_abs, one_mul, abs_of_nonneg hp2]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp1.1 hp2) hk0.le), ?_⟩
    rw [show a + p.1 * p.2 * k - a = p.1 * p.2 * k by ring,
      show p.1 * p.2 * k * Real.tan θ = p.1 * (p.2 * (k * Real.tan θ)) by ring,
      htan_k, mul_one]
    exact mul_le_of_le_one_left hp2 hp1.2
  have hζ_int : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → 0 < p.2 →
      a < (ζ p).re ∧ ((ζ p).re - a) * Real.tan θ < |(ζ p).im| := fun p hp1 hp2 ↦ by
    have hre : (ζ p).re = a + p.1 * p.2 * k := by simp [ζ]
    have him : (ζ p).im = σ * p.2 := by simp [ζ]
    rw [hre, him, abs_mul, hσ_abs, one_mul, abs_of_pos hp2]
    refine ⟨lt_add_of_pos_right a (mul_pos (mul_pos hp1.1 hp2) hk0), ?_⟩
    rw [show a + p.1 * p.2 * k - a = p.1 * p.2 * k by ring,
      show p.1 * p.2 * k * Real.tan θ = p.1 * (p.2 * (k * Real.tan θ)) by ring,
      htan_k, mul_one]
    exact mul_lt_of_lt_one_left hp2 hp1.2
  let fst : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let cF : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let icF : ℝ →L[ℝ] ℂ := (Complex.I : ℂ) • cF
  have hid_t : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fst p := fun p ↦ fst.hasFDerivAt
  have hid_y : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) snd p := fun p ↦ snd.hasFDerivAt
  have hζ_fd : ∀ p : ℝ × ℝ, HasFDerivAt ζ
      ((p.2 * k) • (cF.comp fst) + (p.1 * k) • (cF.comp snd) + σ • (icF.comp snd)) p := fun p ↦ by
    have h12 := (hid_t p).mul (hid_y p)
    have hre_d : HasFDerivAt (fun q : ℝ × ℝ ↦ a + q.1 * q.2 * k)
        ((p.2 * k) • fst + (p.1 * k) • snd) p := by
      refine ((h12.mul_const k).const_add a).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      simp [fst, snd]; ring
    have him_d : HasFDerivAt (fun q : ℝ × ℝ ↦ σ * q.2) (σ • snd) p :=
      ((hid_y p).const_mul σ).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [snd])
    have h1c := cF.hasFDerivAt.comp p hre_d
    have h2c := icF.hasFDerivAt.comp p him_d
    refine (h1c.add h2c).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_) |>.congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ ?_)
    · simp [ζ, cF, icF]; ring
    · simp [cF, icF, fst, snd]
  have hu_fd : ∀ p : ℝ × ℝ, HasFDerivAt u (k • (cF.comp fst)) p := fun p ↦ by
    have hr := cF.hasFDerivAt.comp p ((hid_t p).mul_const k)
    refine (hr.add_const ((σ : ℂ) * Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [u, cF]) |>.congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ ?_)
    simp [cF, fst]
  have hv_fd : ∀ p : ℝ × ℝ, HasFDerivAt v (k • (cF.comp snd)) p := fun p ↦ by
    have hr := cF.hasFDerivAt.comp p ((hid_y p).mul_const k)
    refine hr.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [v, cF])
      |>.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp [cF, snd]
  let Lζ := fun p : ℝ × ℝ ↦
    (p.2 * k) • (cF.comp fst) + (p.1 * k) • (cF.comp snd) + σ • (icF.comp snd)
  have hLζ_10 (p : ℝ × ℝ) : Lζ p (1, 0) = v p := by simp [Lζ, cF, icF, fst, snd, v]
  have hLζ_01 (p : ℝ × ℝ) : Lζ p (0, 1) = u p := by simp [Lζ, cF, icF, fst, snd, u]
  have hdiv_zero (Y : ℝ) (hY : 0 < Y) :
      (((∫ t in (0 : ℝ)..1, g (t, Y)) - ∫ t in (0 : ℝ)..1, g (t, 0)) +
          ∫ y in (0 : ℝ)..Y, f (1, y)) - ∫ y in (0 : ℝ)..Y, f (0, y) = 0 := by
    have hbox_mem : ∀ p ∈ uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) Y,
        ζ p ∈ {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|} := fun p hp ↦ by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hY.le] at hp
      exact hζ_mem p hp.1 hp.2.1
    have hcf : ContinuousOn f (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) Y) :=
      (hcont.comp hζ_cont.continuousOn hbox_mem).mul hu_cont.continuousOn
    have hcg : ContinuousOn g (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) Y) :=
      ((hcont.comp hζ_cont.continuousOn hbox_mem).mul hv_cont.continuousOn).neg
    let dG := fun p : ℝ × ℝ ↦
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv G (ζ p))).restrictScalars ℝ
    let f'_l := fun p : ℝ × ℝ ↦
      (G ∘ ζ) p • (k • (cF.comp fst)) + u p • ((dG p).comp (Lζ p))
    let g'_l := fun p : ℝ × ℝ ↦
      -((G ∘ ζ) p • (k • (cF.comp snd)) + v p • ((dG p).comp (Lζ p)))
    have hG_fd : ∀ p ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) ×ˢ Ioo (min 0 Y) (max 0 Y),
        HasFDerivAt (G ∘ ζ) ((dG p).comp (Lζ p)) p := fun p hp ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one, min_eq_left hY.le,
        max_eq_right hY.le] at hp
      have hi := hζ_int p hp.1 hp.2.1
      have hGd : HasFDerivAt G (ContinuousLinearMap.toSpanSingleton ℂ (deriv G (ζ p))) (ζ p) :=
        (hdiff _ hi.1 hi.2).hasDerivAt.hasFDerivAt
      exact (hGd.restrictScalars ℝ).comp p (hζ_fd p)
    have hdf : ∀ p ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) ×ˢ Ioo (min 0 Y) (max 0 Y),
        HasFDerivAt f (f'_l p) p := fun p hp ↦ (hG_fd p hp).mul (hu_fd p)
    have hdg : ∀ p ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) ×ˢ Ioo (min 0 Y) (max 0 Y),
        HasFDerivAt g (g'_l p) p := fun p hp ↦ ((hG_fd p hp).mul (hv_fd p)).neg
    have hsum0 : ∀ p : ℝ × ℝ, f'_l p (1, 0) + g'_l p (0, 1) = 0 := fun p ↦ by
      simp only [f'_l, g'_l, dG, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        Function.comp_apply, smul_eq_mul, cF, Complex.ofRealCLM_apply, fst, snd,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      rw [hLζ_10 p, hLζ_01 p]
      ring
    have hi : IntegrableOn (fun p ↦ f'_l p (1, 0) + g'_l p (0, 1))
        (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) Y) := by
      simp_rw [hsum0]; exact integrableOn_zero
    have hdiv := integral2_divergence_prod_of_hasFDerivAt f g f'_l g'_l 0 0 1 Y hcf hcg hdf hdg hi
    simp_rw [hsum0] at hdiv
    simpa using hdiv.symm
  have hg0 : ∫ t in (0 : ℝ)..1, g (t, 0) = 0 := by simp [g, v]
  have htop_tend : Tendsto (fun Y : ℝ ↦ ∫ t in (0 : ℝ)..1, g (t, Y)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun Y : ℝ ↦ C * (Y * k) * ((1 + Y) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun Y : ℝ ↦ (Y * k) / (1 + Y) ^ 2) atTop (𝓝 0) := by
        have hrew : (fun Y : ℝ ↦ (Y * k) / (1 + Y) ^ 2) =
            fun Y ↦ k * ((1 + Y)⁻¹ - ((1 + Y) ^ 2)⁻¹) := by
          ext Y; field_simp; ring
        rw [hrew]
        have h1 : Tendsto (fun Y : ℝ ↦ (1 + Y)⁻¹) atTop (𝓝 0) :=
          Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
        have h2 : Tendsto (fun Y : ℝ ↦ ((1 + Y) ^ 2)⁻¹) atTop (𝓝 0) :=
          Tendsto.inv_tendsto_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop 1 tendsto_id))
        simpa using (h1.sub h2).const_mul k
      simpa [div_eq_mul_inv, mul_assoc] using hdiv.const_mul C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [sub_zero]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t ↦ g (t, Y)) (C := C * (Y * k) * ((1 + Y) ^ 2)⁻¹) fun t ht ↦ ?_).trans_eq
      (by norm_num)
    rw [uIoc_of_le zero_le_one] at ht
    have hmem := hζ_mem (t, Y) ⟨ht.1.le, ht.2⟩ hY.le
    have hbY := hb _ hmem.1 hmem.2
    have hYnorm : 1 + Y ≤ 1 + ‖ζ (t, Y)‖ := by
      have him : Y ≤ ‖ζ (t, Y)‖ := by
        have him_eq : |(ζ (t, Y)).im| = Y := by
          simp [ζ, abs_mul, hσ_abs, abs_of_pos hY]
        have hle := Complex.abs_im_le_norm (ζ (t, Y))
        rw [him_eq] at hle
        exact hle
      linarith
    have hG_le : ‖G (ζ (t, Y))‖ ≤ C * ((1 + Y) ^ 2)⁻¹ :=
      hbY.trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hYnorm 2)) hC)
    dsimp only [g, v]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hY.le hk0.le)]
    calc ‖G (ζ (t, Y))‖ * (Y * k) ≤ C * ((1 + Y) ^ 2)⁻¹ * (Y * k) :=
          mul_le_mul_of_nonneg_right hG_le (mul_nonneg hY.le hk0.le)
      _ = C * (Y * k) * ((1 + Y) ^ 2)⁻¹ := by ring
  have hdiff_eq : ∀ Y > (0 : ℝ),
      (∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (σ * θ) r) *
          Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I)) -
        σ * ∫ y in 0..Y, G ((a : ℂ) + (((σ * y : ℝ) : ℂ) * Complex.I)) * Complex.I =
      -(∫ t in (0 : ℝ)..1, g (t, Y)) := fun Y hY ↦ by
    have hexp : ((k : ℂ) + (σ : ℂ) * Complex.I) * (Real.sin θ : ℂ) =
        Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I) := by
      have hk_sin : k * Real.sin θ = Real.cos θ := div_mul_cancel₀ _ hsin.ne'
      rcases hσ with rfl | rfl <;> apply Complex.ext <;>
        simp [Complex.exp_re, Complex.exp_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, hk_sin]
    have hf1 : ∫ y in (0 : ℝ)..Y, f (1, y) =
        ∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (σ * θ) r) *
          Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I) := by
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun y ↦ f (1, y)) hsin.ne' (a := (0 : ℝ)) (b := Y / Real.sin θ)
      rw [mul_zero, mul_div_cancel₀ Y hsin.ne', Complex.real_smul] at hsub
      have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
      have hinv := congrArg ((Real.sin θ : ℂ) * ·) hsub
      rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hsinC, one_mul] at hinv
      rw [← hinv, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [f, u, ζ]
      have hray : ((a + 1 * (Real.sin θ * r) * k : ℝ) : ℂ) +
          ((σ * (Real.sin θ * r) : ℝ) : ℂ) * Complex.I =
          (a : ℂ) + Complex.sectorRay (σ * θ) r := by
        have hre_r : a + 1 * (Real.sin θ * r) * k = a + r * Real.cos θ := by
          dsimp [k]; field_simp [hsin.ne']
        have him_r : Real.sin θ * r = r * Real.sin θ := mul_comm _ _
        rw [hre_r, Complex.sectorRay_def]
        rcases hσ with rfl | rfl <;> apply Complex.ext <;>
          simp [Complex.exp_re, Complex.exp_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, him_r]
      rw [hray, one_mul, ← hexp]; ring
    have hf0 : ∫ y in (0 : ℝ)..Y, f (0, y) =
        σ * ∫ y in (0 : ℝ)..Y, G ((a : ℂ) + (((σ * y : ℝ) : ℂ) * Complex.I)) * Complex.I := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [f, u, ζ]
      simp only [zero_mul, add_zero]
      rcases hσ with rfl | rfl <;> simp
    have hd0 := hdiv_zero Y hY
    rw [hg0, sub_zero, hf1, hf0] at hd0
    linear_combination hd0
  have hneg : Tendsto (fun Y : ℝ ↦ -(∫ t in (0 : ℝ)..1, g (t, Y))) atTop (𝓝 0) := by
    simpa only [neg_zero] using htop_tend.neg
  exact hneg.congr'
    (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun Y hY ↦ (hdiff_eq Y hY).symm)

/-- **Cauchy wedge contour deformation (`verticalLineIntegral_eq_wedgeIntegral_on`)**: if `G` is
continuous and satisfies `‖G s‖ ≤ C / (1 + ‖s‖) ^ 2` on the closed wedge-exterior
`{s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|}` (`0 < θ < π / 2`), and is
differentiable on its open interior, then `verticalLineIntegral a G = wedgeIntegral a θ G`. -/
theorem verticalLineIntegral_eq_wedgeIntegral_on {a θ C : ℝ} {G : ℂ → ℂ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi / 2) (hC : 0 ≤ C)
    (hcont : ContinuousOn G {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|})
    (hdiff : ∀ s : ℂ, a < s.re → (s.re - a) * Real.tan θ < |s.im| → DifferentiableAt ℂ G s)
    (hb : ∀ s : ℂ, a ≤ s.re → (s.re - a) * Real.tan θ ≤ |s.im| →
      ‖G s‖ ≤ C / (1 + ‖s‖) ^ 2) :
    verticalLineIntegral a G = wedgeIntegral a θ G := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hv_mem (y : ℝ) : (a : ℂ) + (y : ℂ) * Complex.I ∈
      {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|} := by
    simp [abs_nonneg]
  have hv_cont : Continuous (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I) :=
    (hcont.comp_continuous (by fun_prop) hv_mem).mul continuous_const
  have hv_int : Integrable (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I) := by
    have hmaj : Integrable (fun y : ℝ ↦ C * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    refine hmaj.mono' hv_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hy_le : 1 + y ^ 2 ≤ (1 + ‖(a : ℂ) + (y : ℂ) * Complex.I‖) ^ 2 := by
      have him : |y| ≤ ‖(a : ℂ) + (y : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((a : ℂ) + (y : ℂ) * Complex.I)
      have h1 : (1 + |y|) ^ 2 ≤ (1 + ‖(a : ℂ) + (y : ℂ) * Complex.I‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      exact h2.trans h1
    rw [norm_mul, Complex.norm_I, mul_one]
    refine (hb _ (hv_mem y).1 (hv_mem y).2).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hy_le) hC
  have hray_mem (γ : ℝ) (hγ : |γ| = θ) {r : ℝ} (hr : 0 < r) :
      (a : ℂ) + Complex.sectorRay γ r ∈
        {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|} := by
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    have hre : ((a : ℂ) + Complex.sectorRay γ r).re = a + r * Real.cos θ := by
      rw [Complex.sectorRay_def]
      rcases eq_or_eq_neg_of_abs_eq hγ with rfl | rfl <;>
        simp [Complex.exp_re, Complex.exp_im]
    have him : |((a : ℂ) + Complex.sectorRay γ r).im| = r * Real.sin θ := by
      rw [Complex.sectorRay_def]
      rcases eq_or_eq_neg_of_abs_eq hγ with rfl | rfl <;>
        simp [Complex.exp_re, Complex.exp_im, abs_mul, abs_of_pos hr, abs_of_pos hsin]
    rw [Set.mem_ofPred_eq, hre, him]
    refine ⟨by nlinarith [hr, hcos], ?_⟩
    rw [show a + r * Real.cos θ - a = r * Real.cos θ by ring, mul_assoc, Real.tan_eq_sin_div_cos,
      mul_div_cancel₀ _ hcos.ne']
  have hray_cont (γ : ℝ) (hγ : |γ| = θ) :
      ContinuousOn (fun r : ℝ ↦ G ((a : ℂ) + Complex.sectorRay γ r)) (Ioi 0) := by
    have hc : Continuous (fun r : ℝ ↦ (a : ℂ) + Complex.sectorRay γ r) := by
      simp_rw [Complex.sectorRay_def]; fun_prop
    exact hcont.comp hc.continuousOn fun _ hr ↦ hray_mem γ hγ hr
  have hray_int (γ : ℝ) (hγ : |γ| = θ) :
      IntegrableOn (fun r : ℝ ↦ G ((a : ℂ) + Complex.sectorRay γ r) *
        Complex.exp ((γ : ℂ) * Complex.I)) (Ioi 0) :=
    integrableOn_wedge_ray_of_bound hC (hray_cont γ hγ) fun r hr ↦
      hb _ (hray_mem γ hγ hr).1 (hray_mem γ hγ hr).2
  have htop := vertical_half_eq_ray_half hθ0 hθpi (Or.inl rfl) hC hcont hdiff hb
  have hbot := vertical_half_eq_ray_half hθ0 hθpi (Or.inr rfl) hC hcont hdiff hb
  have hlim_ray_pos : Tendsto (fun Y : ℝ ↦
      ∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay θ r) *
        Complex.exp ((θ : ℂ) * Complex.I))
      atTop (𝓝 (∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay θ r) *
        Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hi := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (hray_int θ (abs_of_pos hθ0)) (tendsto_id.atTop_div_const hsin)
    simpa using hi
  have hlim_ray_neg : Tendsto (fun Y : ℝ ↦
      ∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
        Complex.exp (-((θ : ℂ) * Complex.I)))
      atTop (𝓝 (∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
        Complex.exp (-((θ : ℂ) * Complex.I)))) := by
    have hi := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (hray_int (-θ) (by rw [abs_neg, abs_of_pos hθ0])) (tendsto_id.atTop_div_const hsin)
    simpa only [Complex.ofReal_neg, neg_mul, id_eq] using hi
  have hlim_vert : Tendsto (fun Y : ℝ ↦
      ((1 : ℝ) : ℂ) * (∫ y in 0..Y, G ((a : ℂ) + (((1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I) -
        ((-1 : ℝ) : ℂ) *
          (∫ y in 0..Y, G ((a : ℂ) + (((-1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I)) := by
    have hfull := intervalIntegral_tendsto_integral hv_int tendsto_neg_atTop_atBot tendsto_id
    refine hfull.congr' (Eventually.of_forall fun Y ↦ ?_)
    have hneg : ((-1 : ℝ) : ℂ) *
        (∫ y in 0..Y, G ((a : ℂ) + (((-1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I) =
        -(∫ y in (-Y)..0, G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I) (a := (0 : ℝ)) (b := Y)
      rw [neg_zero] at hcomp
      have heq : (∫ y in 0..Y, G ((a : ℂ) + (((-1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I) =
          ∫ y in 0..Y, G ((a : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) * Complex.I := by
        simp only [neg_one_mul]
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, heq, hcomp]
    have hpos : ((1 : ℝ) : ℂ) *
        (∫ y in 0..Y, G ((a : ℂ) + (((1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I) =
        ∫ y in 0..Y, G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
      simp
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv_int.intervalIntegrable (a := -Y) (b := 0)) (hv_int.intervalIntegrable (a := 0) (b := Y))
    dsimp only [id_eq]
    rw [hpos, hneg, sub_neg_eq_add, add_comm, hadj]
  have heq_int : (∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay θ r) *
        Complex.exp ((θ : ℂ) * Complex.I)) -
      ∫ r in Ioi (0 : ℝ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
        Complex.exp (-((θ : ℂ) * Complex.I)) =
      ∫ y : ℝ, G ((a : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
    have hlim_sub := (hlim_ray_pos.sub hlim_ray_neg).sub hlim_vert
    have hev : (fun Y : ℝ ↦
        ((∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay θ r) *
            Complex.exp ((θ : ℂ) * Complex.I)) -
          ∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
            Complex.exp (-((θ : ℂ) * Complex.I))) -
        (((1 : ℝ) : ℂ) *
            (∫ y in 0..Y, G ((a : ℂ) + (((1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I) -
          ((-1 : ℝ) : ℂ) *
            (∫ y in 0..Y, G ((a : ℂ) + (((-1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I))) =
        fun Y : ℝ ↦
        ((∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay θ r) *
            Complex.exp ((θ : ℂ) * Complex.I)) -
          ((1 : ℝ) : ℂ) *
            (∫ y in 0..Y, G ((a : ℂ) + (((1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I)) -
        ((∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
            Complex.exp (-((θ : ℂ) * Complex.I))) -
          ((-1 : ℝ) : ℂ) *
            (∫ y in 0..Y, G ((a : ℂ) + (((-1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I)) := by
      ext Y; ring
    have h0' : Tendsto (fun Y : ℝ ↦
        ((∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay θ r) *
            Complex.exp ((θ : ℂ) * Complex.I)) -
          ((1 : ℝ) : ℂ) *
            (∫ y in 0..Y, G ((a : ℂ) + (((1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I)) -
        ((∫ r in 0..(Y / Real.sin θ), G ((a : ℂ) + Complex.sectorRay (-θ) r) *
            Complex.exp (-((θ : ℂ) * Complex.I))) -
          ((-1 : ℝ) : ℂ) *
            (∫ y in 0..Y, G ((a : ℂ) + (((-1 * y : ℝ) : ℂ) * Complex.I)) * Complex.I)))
        atTop (𝓝 0) := by
      simpa only [sub_zero, one_mul, neg_one_mul, Complex.ofReal_one, Complex.ofReal_neg,
        neg_mul] using htop.sub hbot
    rw [hev] at hlim_sub
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim_sub h0')
  rw [wedgeIntegral_apply, heq_int, verticalLineIntegral_def, integral_mul_const]
  set S := ∫ y : ℝ, G ((a : ℂ) + (y : ℂ) * Complex.I)
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

/-- Specialization of `verticalLineIntegral_eq_wedgeIntegral_on` when `HasHalfPlaneDecay σ₀ 0 G`
and `σ₀ < a`. -/
theorem verticalLineIntegral_eq_wedgeIntegral {σ₀ a θ : ℝ} {G : ℂ → ℂ}
    (hG : HasHalfPlaneDecay σ₀ 0 G) (ha : σ₀ < a) (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    verticalLineIntegral a G = wedgeIntegral a θ G := by
  obtain ⟨C, hC, hb⟩ := hG.2 a ha
  have hopen : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|} ⊆ {s : ℂ | σ₀ < s.re} :=
    fun _ hs ↦ ha.trans_le hs.1
  exact verticalLineIntegral_eq_wedgeIntegral_on hθ0 hθpi hC (hG.1.continuousOn.mono hsub)
    (fun s hs _ ↦ hG.1.differentiableAt (hopen.mem_nhds (ha.trans hs)))
    fun s hs _ ↦ hb s hs

/-! ### Part 4: Repaired Section 4 Eq. (41) Wedge Formula and Witness -/

private lemma openSector_sub_mem_slitPlane_and_bound {a θ : ℝ} {p : ℂ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi / 2) (hp : p ∈ Complex.openSector θ) :
    ∃ c > 0, ∀ s : ℂ, a ≤ s.re → (s.re - a) * Real.tan θ ≤ |s.im| →
      p - (s - (a : ℂ)) ∈ Complex.slitPlane ∧ c ≤ ‖p - (s - (a : ℂ))‖ := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθpi
  have hp_ne : p ≠ 0 := (Complex.mem_openSector_iff.mp hp).1
  have hp_arg : |p.arg| < θ := (Complex.mem_openSector_iff.mp hp).2
  have hp_pi2 : |p.arg| < Real.pi / 2 := hp_arg.trans hθpi
  have hp_tan : |p.im| < p.re * Real.tan θ := by
    have hre : p.re = ‖p‖ * Real.cos p.arg := by
      rw [Complex.cos_arg hp_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hp_ne)]
    have him : p.im = ‖p‖ * Real.sin p.arg := by
      rw [Complex.sin_arg p, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hp_ne)]
    have hcp : 0 < Real.cos p.arg := Real.cos_pos_of_mem_Ioo (abs_lt.mp hp_pi2)
    have hab : |p.arg| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [abs_nonneg p.arg], hp_pi2⟩
    have hθ_ab : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hθpi⟩
    have htl : |Real.tan p.arg| < Real.tan θ := by
      rw [show |Real.tan p.arg| = Real.tan |p.arg| by
        rcases le_or_gt 0 p.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h
            (abs_lt.mp hp_pi2).2.le)]
        · rw [abs_of_neg h, ← abs_neg (Real.tan p.arg), ← Real.tan_neg, abs_of_nonneg
            (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h.le)
              (by linarith [abs_lt.mp hp_pi2]))]]
      exact Real.strictMonoOn_tan hab hθ_ab hp_arg
    rw [hre, him, abs_mul, abs_of_nonneg (norm_nonneg p)]
    have hst : |Real.sin p.arg| = |Real.tan p.arg| * Real.cos p.arg := by
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcp, div_mul_cancel₀ _ hcp.ne']
    rw [hst]
    calc ‖p‖ * (|Real.tan p.arg| * Real.cos p.arg) = |Real.tan p.arg| * (‖p‖ * Real.cos p.arg) :=
          by ring
      _ < Real.tan θ * (‖p‖ * Real.cos p.arg) :=
          mul_lt_mul_of_pos_right htl (mul_pos (norm_pos_iff.mpr hp_ne) hcp)
      _ = (‖p‖ * Real.cos p.arg) * Real.tan θ := by ring
  let δ : ℝ := p.re - |p.im| / Real.tan θ
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ htan).mpr hp_tan)
  let c : ℝ := min (δ / 2) ((δ / 2) * Real.tan θ)
  have hc : 0 < c := lt_min (half_pos hδ) (mul_pos (half_pos hδ) htan)
  refine ⟨c, hc, fun s hsa hsim ↦ ?_⟩
  have hslit : p - (s - (a : ℂ)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him0 : (p - (s - (a : ℂ))).im = 0
    · left
      have hsim' : s.im = p.im := by simp at him0; linarith
      have hsre : (s.re - a) * Real.tan θ < p.re * Real.tan θ := by
        calc (s.re - a) * Real.tan θ ≤ |s.im| := hsim
          _ = |p.im| := by rw [hsim']
          _ < p.re * Real.tan θ := hp_tan
      have hlt := lt_of_mul_lt_mul_right hsre htan.le
      simp; linarith
    · exact Or.inr him0
  have hbd : c ≤ ‖p - (s - (a : ℂ))‖ := by
    rcases le_or_gt (s.re - a) (p.re - δ / 2) with hr | hr
    · have hre : δ / 2 ≤ (p - (s - (a : ℂ))).re := by simp; linarith
      exact (min_le_left _ _).trans (hre.trans (Complex.re_le_norm _))
    · have him : (δ / 2) * Real.tan θ ≤ |(p - (s - (a : ℂ))).im| := by
        have h1 : (p.re - δ / 2) * Real.tan θ ≤ |s.im| :=
          (mul_le_mul_of_nonneg_right hr.le htan.le).trans hsim
        have h2 : (p.re - δ / 2) * Real.tan θ = |p.im| + (δ / 2) * Real.tan θ := by
          dsimp [δ]; field_simp [htan.ne']; ring
        have h3 : |s.im| - |p.im| ≤ |p.im - s.im| := by
          have := abs_sub_abs_le_abs_sub s.im p.im
          rwa [abs_sub_comm] at this
        have h4 : |(p - (s - (a : ℂ))).im| = |p.im - s.im| := by simp
        linarith
      exact (min_le_right _ _).trans (him.trans (Complex.abs_im_le_norm _))
  exact ⟨hslit, hbd⟩

/-- **Repaired Section 4 Eq. (41) Wedge Formula**: for `0 < α < 1`, `0 < β`, `0 < a`, `σ₀ < a`,
`0 < θ < α * Real.pi / 2`, `0 < u.re`, `a < u.re ^ α` with `u ^ (α : ℂ) - (a : ℂ) ∈
Complex.openSector θ` (automatically satisfied for all real `u > 0` with `a < u ^ α`), Eq. (41)
deforms rigorously to the `wedgeIntegral a θ` along which `complexFokkerPlanck1D` transforms
without branch cuts into `section4ContourKernelTilde`. -/
theorem section4_eq41_wedge_repair {α β σ₀ a θ r₀ : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} {u : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hH : HasHalfPlaneDecay σ₀ 0
      (fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) s) x))
    (ha0 : 0 < a) (ha : σ₀ < a) (hθ0 : 0 < θ) (hθ : θ < α * Real.pi / 2) (hr₀ : σ₀ < r₀)
    (hu : 0 < u.re) (hua : a < u.re ^ α) (hu_sec : u ^ (α : ℂ) - (a : ℂ) ∈ Complex.openSector θ)
    (hu_sub_int : IntegrableOn
      (fun s ↦ Real.exp (-u.re ^ α * s) * scaledParentPDF α β f x s) (Ioi 0))
    (hf₁_cont : ContinuousOn (scaledParentPDF α β f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x) (τ ^ (β / α)))
    (hg_cont : ContinuousOn (fun τ ↦ fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x)
      (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) *
      fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x) (Ioi 0))
    (hH_eq : ∀ w : ℂ, σ₀ < w.re →
      complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) w) x =
        complexLaplace (fun τ ↦ (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x : ℂ))
          w)
    (h_sec_int : ∀ s ∈ Complex.openSector (α * Real.pi / 2), ∃ s₀ ∈ 𝓝 x, ∀ y ∈ s₀, IntegrableOn
      (fun τ ↦ Real.exp (-((s ^ ((1 / α : ℝ) : ℂ)).re) ^ α * τ) *
        scaledParentPDF α β f y τ) (Ioi 0)) :
    let W := subordinatedPDF f (section4PDF α β)
    let f₁ := scaledParentPDF α β f
    let H := fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x
    u * laplaceTransform (W x) u - (f₁ x 0 : ℂ) =
        wedgeIntegral a θ (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s)) ∧
      wedgeIntegral a θ (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s)) =
        wedgeIntegral a θ (fun s ↦ section4ContourKernelTilde α β u s *
          complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) (s ^ ((1 / α : ℝ) : ℂ))) x) := by
  intro W f₁ H
  have hθpi : θ < Real.pi / 2 := hθ.trans (by nlinarith [Real.pi_pos])
  have hlines := complexLaplace_section4_eq41_lines1_2 hα0 hα1 hβ hH ha hr₀ hu hua hu_sub_int
    hf₁_cont hf_fpe hg_cont hg_int hH_eq
  obtain ⟨c_min, hc_min, h_slit⟩ :=
    openSector_sub_mem_slitPlane_and_bound (a := a) hθ0 hθpi hu_sec
  obtain ⟨C_H, hCH, hbH⟩ := hH.2 a ha
  let p : ℝ := β / α
  have hp0 : 0 < p := div_pos hβ hα0
  let M_q : ℝ := ‖Complex.Gamma (((p + 1 : ℝ) : ℂ))‖ / c_min ^ p
  have hMq : 0 ≤ M_q := by positivity
  let G : ℂ → ℂ := fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s)
  have hopen : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hslit_s : ∀ s : ℂ, a ≤ s.re → (s.re - a) * Real.tan θ ≤ |s.im| →
      u ^ (α : ℂ) - s ∈ Complex.slitPlane ∧ c_min ≤ ‖u ^ (α : ℂ) - s‖ := fun s hsa hsim ↦ by
    simpa [show u ^ (α : ℂ) - (a : ℂ) - (s - (a : ℂ)) = u ^ (α : ℂ) - s by ring] using
      h_slit s hsa hsim
  have hG_cont : ContinuousOn G {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|} := by
    refine (hH.1.continuousOn.mono fun (s : ℂ)
        (hs : s ∈ {s : ℂ | a ≤ s.re ∧ (s.re - a) * Real.tan θ ≤ |s.im|}) ↦ ha.trans_le hs.1).mul
      ?_
    intro s hs
    have hzs := (hslit_s s hs.1 hs.2).1
    have hzne : (u ^ (α : ℂ) - s) ^ (p : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hzs))
    have hcp : ContinuousAt (fun z : ℂ ↦ (u ^ (α : ℂ) - z) ^ (p : ℂ)) s :=
      (((hasDerivAt_const s (u ^ (α : ℂ))).sub (hasDerivAt_id s)).cpow_const hzs).continuousAt
    exact ((continuousAt_const (y := Complex.Gamma (((p + 1 : ℝ) : ℂ))).div hcp hzne).congr
      (Eventually.of_forall fun _ ↦ by
        simp [section4MultiplierLaplace_apply, p])).continuousWithinAt
  have hG_diff : ∀ s : ℂ, a < s.re → (s.re - a) * Real.tan θ < |s.im| →
      DifferentiableAt ℂ G s := fun s hsa hsim ↦ by
    have hHd : DifferentiableAt ℂ H s := hH.1.differentiableAt (hopen.mem_nhds (ha.trans hsa))
    have hzs := (hslit_s s hsa.le hsim.le).1
    have hzne : (u ^ (α : ℂ) - s) ^ (p : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hzs))
    have hcp : DifferentiableAt ℂ (fun z : ℂ ↦ (u ^ (α : ℂ) - z) ^ (p : ℂ)) s :=
      ((hasDerivAt_const s (u ^ (α : ℂ))).sub (hasDerivAt_id s) |>.cpow_const hzs).differentiableAt
    have hqd : DifferentiableAt ℂ (fun z : ℂ ↦ section4MultiplierLaplace α β (u ^ (α : ℂ) - z)) s :=
      ((differentiableAt_const (Complex.Gamma (((p + 1 : ℝ) : ℂ)))).div hcp
        hzne).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [section4MultiplierLaplace_apply, p])
    exact hHd.mul hqd
  have hG_bd : ∀ s : ℂ, a ≤ s.re → (s.re - a) * Real.tan θ ≤ |s.im| →
      ‖G s‖ ≤ (C_H * M_q) / (1 + ‖s‖) ^ 2 := fun s hsa hsim ↦ by
    obtain ⟨_, hcnorm⟩ := hslit_s s hsa hsim
    have hq_bd : ‖section4MultiplierLaplace α β (u ^ (α : ℂ) - s)‖ ≤ M_q := by
      rw [section4MultiplierLaplace_apply, norm_div, Complex.norm_cpow_real]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hc_min p)
        (Real.rpow_le_rpow hc_min.le hcnorm hp0.le)
    rw [show G s = H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s) from rfl, norm_mul]
    calc ‖H s‖ * ‖section4MultiplierLaplace α β (u ^ (α : ℂ) - s)‖
        ≤ (C_H / (1 + ‖s‖) ^ 2) * M_q :=
          mul_le_mul (hbH s hsa) hq_bd (norm_nonneg _) (by positivity)
      _ = (C_H * M_q) / (1 + ‖s‖) ^ 2 := by ring
  have hwedge := verticalLineIntegral_eq_wedgeIntegral_on hθ0 hθpi (mul_nonneg hCH hMq)
    hG_cont hG_diff hG_bd
  have hcong : wedgeIntegral a θ G = wedgeIntegral a θ (fun s ↦
      section4ContourKernelTilde α β u s *
        complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) (s ^ ((1 / α : ℝ) : ℂ))) x) := by
    refine wedgeIntegral_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hs_mem := add_polar_mem_openSector hα0 hα1 ha0 hr.le (by rwa [abs_of_pos hθ0])
      exact (section4_eq41_line3_valid_on_openSector hα0 hα1 hβ hs_mem
        (h_sec_int _ hs_mem) u).2.2.2
    · have hs_mem := add_polar_mem_openSector hα0 hα1 ha0 hr.le
        (by rw [abs_neg, abs_of_pos hθ0]; exact hθ)
      exact (section4_eq41_line3_valid_on_openSector hα0 hα1 hβ hs_mem
        (h_sec_int _ hs_mem) u).2.2.2
  exact ⟨hlines.1.trans (hlines.2.trans hwedge), hcong⟩

/-- Real positive frequency specialization of `section4_eq41_wedge_repair` (`u : ℝ`, `0 < u`,
`a < u ^ α`). -/
theorem section4_eq41_wedge_repair_of_real {α β σ₀ a θ r₀ u : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hH : HasHalfPlaneDecay σ₀ 0
      (fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) s) x))
    (ha0 : 0 < a) (ha : σ₀ < a) (hθ0 : 0 < θ) (hθ : θ < α * Real.pi / 2) (hr₀ : σ₀ < r₀)
    (hu : 0 < u) (hua : a < u ^ α)
    (hu_sub_int : IntegrableOn
      (fun s ↦ Real.exp (-u ^ α * s) * scaledParentPDF α β f x s) (Ioi 0))
    (hf₁_cont : ContinuousOn (scaledParentPDF α β f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x) (τ ^ (β / α)))
    (hg_cont : ContinuousOn (fun τ ↦ fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x)
      (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) *
      fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x) (Ioi 0))
    (hH_eq : ∀ w : ℂ, σ₀ < w.re →
      complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) w) x =
        complexLaplace (fun τ ↦ (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x : ℂ))
          w)
    (h_sec_int : ∀ s ∈ Complex.openSector (α * Real.pi / 2), ∃ s₀ ∈ 𝓝 x, ∀ y ∈ s₀, IntegrableOn
      (fun τ ↦ Real.exp (-((s ^ ((1 / α : ℝ) : ℂ)).re) ^ α * τ) *
        scaledParentPDF α β f y τ) (Ioi 0)) :
    let W := subordinatedPDF f (section4PDF α β)
    let f₁ := scaledParentPDF α β f
    let H := fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x
    (u : ℂ) * laplaceTransform (W x) (u : ℂ) - (f₁ x 0 : ℂ) =
        wedgeIntegral a θ
          (fun s ↦ H s * section4MultiplierLaplace α β ((u : ℂ) ^ (α : ℂ) - s)) ∧
      wedgeIntegral a θ
          (fun s ↦ H s * section4MultiplierLaplace α β ((u : ℂ) ^ (α : ℂ) - s)) =
        wedgeIntegral a θ (fun s ↦ section4ContourKernelTilde α β (u : ℂ) s *
          complexFokkerPlanck1D F (fun y ↦ laplaceTransform (W y) (s ^ ((1 / α : ℝ) : ℂ))) x) := by
  have hsec : (u : ℂ) ^ (α : ℂ) - (a : ℂ) ∈ Complex.openSector θ := by
    have hdiff : (u : ℂ) ^ (α : ℂ) - (a : ℂ) = ((u ^ α - a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hu.le, Complex.ofReal_sub]
    rw [hdiff]
    exact Complex.ofReal_mem_openSector (sub_pos.mpr hua) hθ0
  exact section4_eq41_wedge_repair hα0 hα1 hβ hH ha0 ha hθ0 hθ hr₀
    (by simpa using hu) (by simpa using hua) hsec (by simpa using hu_sub_int) hf₁_cont hf_fpe
    hg_cont hg_int hH_eq h_sec_int

/-- Global non-vacuity witness for `section4_eq41_wedge_repair` on `freeParentPDF` (`F = 0`,
`x ≠ 0`), valid for every `0 < α < 1`, `0 < β`, `0 < a`, `0 < θ < α * Real.pi / 2`, and `u : ℂ`
with `0 < u.re`, `a < u.re ^ α`, and `u ^ (α : ℂ) - (a : ℂ) ∈ Complex.openSector θ`. -/
theorem section4_eq41_wedge_repair_freeParentPDF {α β a θ x : ℝ} {u : ℂ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hx : x ≠ 0) (ha : 0 < a) (hθ0 : 0 < θ)
    (hθ : θ < α * Real.pi / 2) (hu : 0 < u.re) (hua : a < u.re ^ α)
    (hu_sec : u ^ (α : ℂ) - (a : ℂ) ∈ Complex.openSector θ) :
    let f₁ := scaledParentPDF α β freeParentPDF
    let W := subordinatedPDF freeParentPDF (section4PDF α β)
    let H := fun s ↦ complexFokkerPlanck1D 0 (fun y ↦ laplaceTransform (f₁ y) s) x
    u * laplaceTransform (W x) u - (f₁ x 0 : ℂ) =
        wedgeIntegral a θ (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s)) ∧
      wedgeIntegral a θ (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s)) =
        wedgeIntegral a θ (fun s ↦ section4ContourKernelTilde α β u s *
          complexFokkerPlanck1D 0 (fun y ↦ laplaceTransform (W y) (s ^ ((1 / α : ℝ) : ℂ))) x) := by
  intro f₁ W H
  obtain ⟨hH_eq, hH_dec⟩ := hasHalfPlaneDecay_complexFokkerPlanck1D_freeParentPDF hα0 hβ hx
  obtain ⟨hf₁_cont, _⟩ := continuousOn_scaledFreeParentPDF hα0 hβ hx
  have hu_sub_int := integrableOn_exp_neg_mul_scaledFreeParentPDF hα0 hβ
    (Real.rpow_pos_of_pos hu α) hx
  have hf_fpe : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (freeParentPDF x)
      (fokkerPlanck1D 0 (fun y ↦ freeParentPDF y (τ ^ (β / α))) x) (τ ^ (β / α)) :=
    fun τ hτ ↦ hasDerivAt_freeParentPDF (Real.rpow_pos_of_pos hτ _) x
  have hg_eq : ∀ τ ∈ Ioi (0 : ℝ), fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x =
      (x ^ 2 / (4 * (τ ^ (β / α)) ^ 2) - 1 / (2 * τ ^ (β / α))) * f₁ x τ := fun τ _ ↦ by
    rw [show f₁ = scaledParentPDF α β freeParentPDF from rfl, fokkerPlanck1D_scaledParentPDF,
      fokkerPlanck1D_zero_force, deriv_deriv_freeParentPDF_space, scaledParentPDF_apply]
  have hg_cont : ContinuousOn (fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x) (Ioi 0) := by
    have hpow : ContinuousOn (fun τ : ℝ ↦ τ ^ (β / α)) (Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦ Or.inl (mem_Ioi.mp hτ).ne'
    have hne : ∀ τ ∈ Ioi (0 : ℝ), τ ^ (β / α) ≠ 0 :=
      fun τ hτ ↦ (Real.rpow_pos_of_pos hτ _).ne'
    have hcoeff : ContinuousOn
        (fun τ : ℝ ↦ x ^ 2 / (4 * (τ ^ (β / α)) ^ 2) - 1 / (2 * τ ^ (β / α))) (Ioi 0) :=
      (continuousOn_const.div (continuousOn_const.mul (hpow.pow 2)) fun τ hτ ↦
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne τ hτ))).sub
        (continuousOn_const.div (continuousOn_const.mul hpow) fun τ hτ ↦
          mul_ne_zero (by norm_num) (hne τ hτ))
    exact (hcoeff.mul (hf₁_cont.mono Ioi_subset_Ici_self)).congr fun τ hτ ↦ hg_eq τ hτ
  have hg_int : IntegrableOn (fun τ ↦ Real.exp (-1 * τ) *
      fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x) (Ioi 0) := by
    let c : ℝ := x ^ 2 / 4
    let K : ℝ := (4 * Real.pi) ^ (-1 / 2 : ℝ)
    have hc : 0 < c := by positivity
    have hK : 0 < K := by positivity
    have hpow_bd : ∀ {k u : ℝ}, 0 ≤ k → k ≤ 3 → 0 < u →
        u ^ (-k) * Real.exp (-c * u⁻¹) ≤ 1 + 27 / c ^ 3 := by
      intro k u hk0 hk3 hu0
      let r : ℝ := u⁻¹
      have hr0 : 0 < r := inv_pos.mpr hu0
      have hrk : u ^ (-k) = r ^ k := by
        rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le]
      rw [hrk]
      rcases le_or_gt r 1 with hr1 | hr1
      · have h1 : r ^ k ≤ 1 := Real.rpow_le_one hr0.le hr1 hk0
        have h2 : Real.exp (-c * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc r ^ k * Real.exp (-c * r) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
          _ ≤ 1 + 27 / c ^ 3 := by linarith [show (0 : ℝ) ≤ 27 / c ^ 3 by positivity]
      · have h1 : r ^ k ≤ r ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1.le hk3
        have h2 : (c * r / 3) ^ 3 ≤ Real.exp (c * r) := by
          have hex := Real.add_one_le_exp (c * r / 3)
          have hpow3 : (c * r / 3) ^ 3 ≤ (Real.exp (c * r / 3)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
          rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (c * r / 3) = c * r by ring] at hpow3
        have h3 : r ^ (3 : ℝ) * Real.exp (-c * r) ≤ 27 / c ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul, Real.exp_neg,
            ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          calc r ^ 3 * c ^ 3 = 27 * (c * r / 3) ^ 3 := by ring
            _ ≤ 27 * Real.exp (c * r) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        calc r ^ k * Real.exp (-c * r) ≤ r ^ (3 : ℝ) * Real.exp (-c * r) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ 27 / c ^ 3 := h3
          _ ≤ 1 + 27 / c ^ 3 := le_add_of_nonneg_left zero_le_one
    let M : ℝ := (c * K + (1 / 2) * K) * (1 + 27 / c ^ 3)
    have hM : 0 ≤ M := by positivity
    have hmaj : IntegrableOn (fun τ : ℝ ↦ M * Real.exp (-1 * τ)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 one_pos).const_mul M
    refine hmaj.mono' ((by fun_prop : Continuous fun τ : ℝ ↦
        Real.exp (-1 * τ)).aestronglyMeasurable.mul
      (hg_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    set uτ : ℝ := τ ^ (β / α)
    have huτ : 0 < uτ := Real.rpow_pos_of_pos hτ _
    have hf_val : f₁ x τ = K * uτ ^ (-1 / 2 : ℝ) * Real.exp (-c * uτ⁻¹) := by
      dsimp only [f₁, K, c, uτ]
      rw [scaledParentPDF_apply, freeParentPDF_apply, Real.mul_rpow (by positivity) huτ.le,
        show -x ^ 2 / (4 * τ ^ (β / α)) = -(x ^ 2 / 4) * (τ ^ (β / α))⁻¹ by ring]
    have hbd_tau : |fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x| ≤ M := by
      rw [hg_eq τ hτ, show τ ^ (β / α) = uτ from rfl, hf_val, abs_mul]
      have hcoef : |x ^ 2 / (4 * uτ ^ 2) - 1 / (2 * uτ)| ≤ c * uτ ^ (-2 : ℝ) + (1 / 2) *
          uτ ^ (-1 : ℝ) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          Real.rpow_neg huτ.le, Real.rpow_neg_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        dsimp only [c]; ring_nf; rfl
      have hexp_nn : 0 ≤ K * uτ ^ (-1 / 2 : ℝ) * Real.exp (-c * uτ⁻¹) := by positivity
      rw [abs_of_nonneg hexp_nn]
      calc |x ^ 2 / (4 * uτ ^ 2) - 1 / (2 * uτ)| *
            (K * uτ ^ (-1 / 2 : ℝ) * Real.exp (-c * uτ⁻¹))
          ≤ (c * uτ ^ (-2 : ℝ) + (1 / 2) * uτ ^ (-1 : ℝ)) *
              (K * uτ ^ (-1 / 2 : ℝ) * Real.exp (-c * uτ⁻¹)) :=
            mul_le_mul_of_nonneg_right hcoef hexp_nn
        _ = c * K * (uτ ^ (-5 / 2 : ℝ) * Real.exp (-c * uτ⁻¹)) +
              (1 / 2) * K * (uτ ^ (-3 / 2 : ℝ) * Real.exp (-c * uτ⁻¹)) := by
            have h5 : uτ ^ (-2 : ℝ) * uτ ^ (-1 / 2 : ℝ) = uτ ^ (-5 / 2 : ℝ) := by
              rw [← Real.rpow_add huτ]; norm_num
            have h3 : uτ ^ (-1 : ℝ) * uτ ^ (-1 / 2 : ℝ) = uτ ^ (-3 / 2 : ℝ) := by
              rw [← Real.rpow_add huτ]; norm_num
            linear_combination (c * K * Real.exp (-c * uτ⁻¹)) * h5 +
              ((1 / 2) * K * Real.exp (-c * uτ⁻¹)) * h3
        _ ≤ c * K * (1 + 27 / c ^ 3) + (1 / 2) * K * (1 + 27 / c ^ 3) := by
            gcongr
            · simpa [neg_div] using hpow_bd (k := (5 / 2 : ℝ)) (by norm_num) (by norm_num) huτ
            · simpa [neg_div] using hpow_bd (k := (3 / 2 : ℝ)) (by norm_num) (by norm_num) huτ
        _ = M := by dsimp [M]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
    exact mul_le_mul_of_nonneg_left hbd_tau (Real.exp_pos _).le
  have h_sec_int : ∀ s ∈ Complex.openSector (α * Real.pi / 2), ∃ s₀ ∈ 𝓝 x, ∀ y ∈ s₀, IntegrableOn
      (fun τ ↦ Real.exp (-((s ^ ((1 / α : ℝ) : ℂ)).re) ^ α * τ) * f₁ y τ) (Ioi 0) := by
    intro s hs
    have hw_re : 0 < (s ^ ((1 / α : ℝ) : ℂ)).re := (openSector_valid hα0 hα1 hs).2.1
    refine ⟨Metric.ball x (|x| / 2), Metric.ball_mem_nhds x (half_pos (abs_pos.mpr hx)),
      fun y hy ↦ ?_⟩
    have hy_ne : y ≠ 0 := by
      have hdist : |y - x| < |x| / 2 := by simpa [Real.dist_eq] using hy
      have hlo : |x| / 2 ≤ |y| := by linarith [abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]
      intro h0; rw [h0, abs_zero] at hlo; linarith [abs_pos.mpr hx]
    exact integrableOn_exp_neg_mul_scaledFreeParentPDF hα0 hβ (Real.rpow_pos_of_pos hw_re α) hy_ne
  exact section4_eq41_wedge_repair hα0 hα1 hβ hH_dec ha ha hθ0 hθ one_pos hu hua hu_sec
    hu_sub_int hf₁_cont hf_fpe hg_cont hg_int hH_eq h_sec_int

end Papers.arxiv_1411_3488
