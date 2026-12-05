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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1411_3488.ContourLaplace
public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.PowerScaledSubordination
public import Papers.arxiv_1411_3488.Subordinator

import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Section 4 Contour-Integral Discrepancies (`arXiv:1411.3488v1`)

Formal refutations for Section 4 Eqs. (41)--(43) of Shi, Yu, Huang, Mao, and Xiao
(`arXiv:1411.3488v1`):

1. **Obstruction A (Vertical contour divergence of Eq. (41) line 4 and Eq. (43))**: for every
   `0 < α < 1` and `a > 0`, on the nonempty open arc
   `y ∈ Ioo (a * tan (α * π / 2)) (a * tan ((α * π / 2 + min (3 * α * π / 2) (π / 2)) / 2))`,
   the vertical contour point `s = a + y * i` satisfies `Re(s ^ (1 / α)) < 0`. Consequently,
   the inner Laplace integral $\int_0^\infty h(t') e^{-s^{1/\alpha} t'} dt'$ fails to be
   Lebesgue integrable on `(0, ∞)` for `h ≡ 1`, `h(t') = (t' + 1) ^ (-p)`, the Section 4
   subordinated free-field density `W(0, t')` (`τ₀ > 0`), and `L_{FP} W(0, t')`.
2. **Obstruction B (Branch-cut failure in Eq. (41) line 3)**: for every `0 < α < 1 / 2` and
   `a > 0`, on the open arc
   `y ∈ Ioo (a * tan (α * π)) (a * tan ((α * π + min (2 * α * π) (π / 2)) / 2))`,
   `(s ^ (1 / α)) ^ α ≠ s`. Moreover, for `0 < α < 1 / 3`, on the open arc
   `y ∈ Ioo (a * tan (3 * α * π / 2)) (a * tan ((3 * α * π / 2 + min (2 * α * π) (π / 2)) / 2))`,
   we simultaneously have `Re(s ^ (1 / α)) > 0` and `(s ^ (1 / α)) ^ α ≠ s`, causing strict
   modulus separation (and integrand disagreement) between Eq. (41) line 2 and line 3 at any
   `x ≠ 0` on the genuine normalized smooth free-field parent PDF `freeParentPDF`
   (`TauCeti.heatKernel`).

See `SectorWedgeContour.lean` and `Section4FPERepair.lean` for the corresponding sharp repairs
(sectorial validity $S_\alpha$, Cauchy wedge contour deformation, and the physical-time FPE repair).

## Formalization Notes

See `Papers/arxiv-1411.3488/README.md` (`## Formalization Notes`) for full bibliography and
line-by-line documentation.
-/

public section

noncomputable section

open Filter MeasureTheory Set LaplaceTransform
open scoped Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Obstruction A — Half-Plane Failure & Divergent Kernel on Re(s) = a -/

/-- Principal argument along the vertical line `s = a + y * I` for `0 < a`. -/
theorem arg_add_mul_I_eq_arctan {a y : ℝ} (ha : 0 < a) :
    ((a : ℂ) + (y : ℂ) * Complex.I).arg = Real.arctan (y / a) := by
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  have hs_re : 0 < s.re := by simpa [s] using ha
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re))
  have htan : Real.tan s.arg = y / a := by
    rw [Complex.tan_arg]; simp [s]
  exact (Real.arctan_eq_of_tan_eq htan harg).symm

private lemma cpow_re_eq {w : ℂ} {p : ℝ} (hw : w ≠ 0) :
    (w ^ (p : ℂ)).re = ‖w‖ ^ p * Real.cos (p * w.arg) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, Complex.log_re, Complex.log_im]
  rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hw), zero_add, mul_comm p w.arg]

/-- For every `0 < α < 1` and `a > 0`, there is a nonempty open vertical arc on `Re(s) = a`
where `(s ^ (1 / α : ℂ)).re < 0`. -/
theorem vertical_line_cpow_re_neg {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    let θ₁ : ℝ := α * Real.pi / 2
    let θ₂ : ℝ := (α * Real.pi / 2 + min (3 * α * Real.pi / 2) (Real.pi / 2)) / 2
    0 < a * Real.tan θ₁ ∧ a * Real.tan θ₁ < a * Real.tan θ₂ ∧
      ∀ y ∈ Ioo (a * Real.tan θ₁) (a * Real.tan θ₂),
        (((a : ℂ) + (y : ℂ) * Complex.I) ^ ((1 / α : ℝ) : ℂ)).re < 0 := by
  intro θ₁ θ₂
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁_lt_pi2 : θ₁ < Real.pi / 2 := by dsimp [θ₁]; nlinarith [Real.pi_pos]
  have hθ₁_lt_3 : θ₁ < 3 * α * Real.pi / 2 := by dsimp [θ₁]; nlinarith [Real.pi_pos]
  have hθ₁_lt_min : θ₁ < min (3 * α * Real.pi / 2) (Real.pi / 2) :=
    lt_min hθ₁_lt_3 hθ₁_lt_pi2
  have hθ₁_lt_θ₂ : θ₁ < θ₂ := by
    have h1 : α * Real.pi / 2 < min (3 * α * Real.pi / 2) (Real.pi / 2) := hθ₁_lt_min
    dsimp [θ₁, θ₂]; linarith
  have hθ₂_lt_min : θ₂ < min (3 * α * Real.pi / 2) (Real.pi / 2) := by
    have h1 : α * Real.pi / 2 < min (3 * α * Real.pi / 2) (Real.pi / 2) := hθ₁_lt_min
    dsimp [θ₂]; linarith
  have hθ₂_lt_pi2 : θ₂ < Real.pi / 2 := lt_of_lt_of_le hθ₂_lt_min (min_le_right _ _)
  have hθ₂_lt_3 : θ₂ < 3 * α * Real.pi / 2 := lt_of_lt_of_le hθ₂_lt_min (min_le_left _ _)
  have hθ₁_mem : θ₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, hθ₁_lt_pi2⟩
  have hθ₂_mem : θ₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ₁_pos, hθ₁_lt_θ₂], hθ₂_lt_pi2⟩
  have htan_pos : 0 < Real.tan θ₁ := by
    simpa [Real.tan_zero] using
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩ hθ₁_mem hθ₁_pos
  have htan_lt : Real.tan θ₁ < Real.tan θ₂ :=
    Real.strictMonoOn_tan hθ₁_mem hθ₂_mem hθ₁_lt_θ₂
  refine ⟨mul_pos ha htan_pos, mul_lt_mul_of_pos_left htan_lt ha, fun y hy ↦ ?_⟩
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  have hs_ne : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have harg_eq : s.arg = Real.arctan (y / a) := arg_add_mul_I_eq_arctan ha
  have hdiv : Real.tan θ₁ < y / a ∧ y / a < Real.tan θ₂ :=
    ⟨(lt_div_iff₀ ha).mpr (by linarith [hy.1]), (div_lt_iff₀ ha).mpr (by linarith [hy.2])⟩
  have harg_lo : θ₁ < s.arg := by
    rw [harg_eq, ← Real.arctan_tan hθ₁_mem.1 hθ₁_mem.2]
    exact Real.arctan_strictMono hdiv.1
  have harg_hi : s.arg < θ₂ := by
    rw [harg_eq, ← Real.arctan_tan hθ₂_mem.1 hθ₂_mem.2]
    exact Real.arctan_strictMono hdiv.2
  have hmul_lo : Real.pi / 2 < (1 / α) * s.arg := by
    calc Real.pi / 2 = (1 / α) * θ₁ := by dsimp [θ₁]; field_simp [hα0.ne']
      _ < (1 / α) * s.arg := mul_lt_mul_of_pos_left harg_lo (one_div_pos.mpr hα0)
  have hmul_hi : (1 / α) * s.arg < 3 * Real.pi / 2 := by
    have hlt3 : s.arg < 3 * α * Real.pi / 2 := harg_hi.trans hθ₂_lt_3
    calc (1 / α) * s.arg < (1 / α) * (3 * α * Real.pi / 2) :=
          mul_lt_mul_of_pos_left hlt3 (one_div_pos.mpr hα0)
      _ = 3 * Real.pi / 2 := by field_simp [hα0.ne']
  rw [cpow_re_eq hs_ne]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _)
    (Real.cos_neg_of_pi_div_two_lt_of_lt hmul_lo (by linarith [hmul_hi]))

/-- Any real function satisfying a lower algebraic tail bound `c * t ^ (-q) ≤ |h t|` for `t ≥ T`
cannot be Laplace-integrable against `exp (-w * t)` when `w.re < 0`. -/
theorem not_integrableOn_cexp_neg_mul_of_lower {w : ℂ} {h : ℝ → ℝ} {T c q : ℝ}
    (hw : w.re < 0) (hc : 0 < c) (hlo : ∀ t ≥ T, c * t ^ (-q) ≤ |h t|) :
    ¬ IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (h t : ℂ)) (Ioi 0) := by
  intro hint
  set r : ℝ := -w.re
  have hr : 0 < r := neg_pos.mpr hw
  have htend : Tendsto (fun t : ℝ ↦ t ^ q * Real.exp (-r * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q r hr
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend (Iic_mem_nhds zero_lt_one))
  let M : ℝ := max (max T 1) T₀
  have hM1 : 1 ≤ M := (le_max_right T 1).trans (le_max_left _ _)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hMT : T ≤ M := (le_max_left T 1).trans (le_max_left _ _)
  have hMT₀ : T₀ ≤ M := le_max_right _ _
  have hintM : IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (h t : ℂ)) (Ici M) :=
    hint.mono_set (Ici_subset_Ioi.mpr hM0)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Ici M) := by
    refine hintM.norm.mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ici fun t (ht : M ≤ t) ↦ ?_)
    have ht0 : 0 < t := hM0.trans_le ht
    have hprod_le : t ^ q * Real.exp (-r * t) ≤ 1 := hT₀ t (hMT₀.trans ht)
    have hinv_ge : 1 ≤ t ^ (-q) * Real.exp (r * t) := by
      have hpos : 0 < t ^ q * Real.exp (-r * t) :=
        mul_pos (Real.rpow_pos_of_pos ht0 q) (Real.exp_pos _)
      have h1 : 1 ≤ (t ^ q * Real.exp (-r * t))⁻¹ := (one_le_inv₀ hpos).mpr hprod_le
      rw [mul_inv, ← Real.rpow_neg ht0.le, ← Real.exp_neg] at h1
      have hre_eq : -(-r * t) = r * t := by ring
      rwa [hre_eq] at h1
    rw [Real.norm_of_nonneg hc.le, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-w * (t : ℂ)).re = r * t by simp [r]]
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (t ^ (-q) * Real.exp (r * t)) := mul_le_mul_of_nonneg_left hinv_ge hc.le
      _ = Real.exp (r * t) * (c * t ^ (-q)) := by ring
      _ ≤ Real.exp (r * t) * |h t| :=
          mul_le_mul_of_nonneg_left (hlo t (hMT.trans ht)) (Real.exp_pos _).le
  have hle (n : ℕ) : (n : ℝ) * c ≤ ∫ _ in Ici M, c := by
    have h1 : ∫ _ in Ioc M (M + n), c = (n : ℝ) * c := by
      rw [← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    have h2 : ∫ _ in Ioc M (M + n), c ≤ ∫ _ in Ici M, c :=
      setIntegral_mono_set hc_int (ae_restrict_of_forall_mem measurableSet_Ici fun _ _ ↦ hc.le)
        (show Ioc M (M + n) ⊆ Ici M from fun _ h ↦ h.1.le).eventuallySubset
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ _ in Ici M, c) / c)
  have hlt := (div_lt_iff₀ hc).mp hn
  linarith [hle n]

/-- The constant function `1` is not Laplace-integrable against `exp (-w * t)` when `w.re < 0`. -/
theorem not_integrableOn_cexp_neg_mul_one {w : ℂ} (hw : w.re < 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (1 : ℂ)) (Ioi 0) :=
  not_integrableOn_cexp_neg_mul_of_lower (h := fun _ ↦ (1 : ℝ)) (T := 1) (c := 1) (q := 0)
    hw one_pos fun t _ ↦ by simp

/-- Any algebraically decaying function `(t + 1) ^ (-p)` is not Laplace-integrable against
`exp (-w * t)` when `w.re < 0`. -/
theorem not_integrableOn_cexp_neg_mul_one_add_rpow {w : ℂ} (hw : w.re < 0) (p : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (((t + 1) ^ (-p) : ℝ) : ℂ))
      (Ioi 0) := by
  let c : ℝ := min 1 (2 ^ (-p))
  have hc : 0 < c := lt_min one_pos (Real.rpow_pos_of_pos two_pos _)
  refine not_integrableOn_cexp_neg_mul_of_lower (h := fun t ↦ (t + 1) ^ (-p))
    (T := 1) (c := c) (q := max p 0) hw hc fun t (ht : 1 ≤ t) ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rcases le_or_gt p 0 with hp | hp
  · have hq : max p 0 = 0 := max_eq_right hp
    rw [hq, neg_zero, Real.rpow_zero, mul_one]
    have hge1 : 1 ≤ (t + 1) ^ (-p) :=
      Real.one_le_rpow (by linarith) (neg_nonneg.mpr hp)
    exact (min_le_left _ _).trans hge1
  · have hq : max p 0 = p := max_eq_left hp.le
    rw [hq]
    have ht2 : t + 1 ≤ 2 * t := by linarith
    have hpow : (2 * t) ^ (-p) ≤ (t + 1) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) ht2 (neg_nonpos.mpr hp.le)
    rw [Real.mul_rpow two_pos.le ht0.le] at hpow
    calc c * t ^ (-p) ≤ 2 ^ (-p) * t ^ (-p) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht0.le _)
      _ ≤ (t + 1) ^ (-p) := hpow

private lemma exists_pos_min_posStablePDF_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ m > 0, ∀ z ∈ Icc (1 : ℝ) 2, m ≤ posStablePDF α z := by
  obtain ⟨z₀, hz₀, hz₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), le_rfl, one_le_two⟩
    (continuous_posStablePDF α).continuousOn
  exact ⟨posStablePDF α z₀, (posStablePDF_pos_iff hα0 hα1 z₀).mpr (by linarith [hz₀.1]),
    fun z hz ↦ hz₀_min hz⟩

/-- Polynomial lower bound at `x = 0` for the Section 4 subordinated density
`W = subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β)` when `t ≥ 1`. -/
theorem subordinatedPDF_shiftedFreeParentPDF_section4_lower {α β τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀) :
    ∃ c > 0, ∀ t ≥ (1 : ℝ),
      c * t ^ (-β / 2) ≤ subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) 0 t := by
  obtain ⟨m, hm, hmin⟩ := exists_pos_min_posStablePDF_Icc hα0 hα1
  let c : ℝ := m * (4 * Real.pi * (1 + τ₀)) ^ (-1 / 2 : ℝ)
  have hc : 0 < c := mul_pos hm (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨c, hc, fun t (ht : 1 ≤ t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [subordinatedPDF_apply, section4PDF_def,
    integral_mul_powerSubordinatorPDF_eq hβ ht0 (shiftedFreeParentPDF τ₀ 0)]
  have hint_pos : IntegrableOn (fun z : ℝ ↦
      shiftedFreeParentPDF τ₀ 0 (t ^ β * z ^ (-β)) * posStablePDF α z) (Ioi 0) :=
    ((integrable_posStablePDF α).integrableOn.const_mul
      ((4 * Real.pi * τ₀) ^ (-1 / 2 : ℝ))).mono'
      (by
        simp_rw [shiftedFreeParentPDF_apply, freeParentPDF_apply]
        exact (by fun_prop : Measurable _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
        have hτ : 0 ≤ t ^ β * z ^ (-β) :=
          mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hz.le _)
        rw [Real.norm_of_nonneg (mul_nonneg (shiftedFreeParentPDF_nonneg (by linarith) 0)
          (posStablePDF_nonneg α z))]
        exact mul_le_mul_of_nonneg_right (shiftedFreeParentPDF_le hτ₀ hτ 0)
          (posStablePDF_nonneg α z))
  have hmono_set := setIntegral_mono_set hint_pos
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦
      mul_nonneg (shiftedFreeParentPDF_nonneg
        (by linarith [mul_nonneg (Real.rpow_nonneg ht0.le β) (Real.rpow_nonneg hz.le (-β))]) 0)
        (posStablePDF_nonneg α z))
    (show Ioo (1 : ℝ) 2 ⊆ Ioi 0 from fun _ hz ↦ zero_lt_one.trans hz.1).eventuallySubset
  have hlow : ∫ z in Ioo (1 : ℝ) 2, c * t ^ (-β / 2) ≤
      ∫ z in Ioo (1 : ℝ) 2, shiftedFreeParentPDF τ₀ 0 (t ^ β * z ^ (-β)) * posStablePDF α z := by
    refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hint_pos.mono_set (fun _ hz ↦ zero_lt_one.trans hz.1)) measurableSet_Ioo fun z hz ↦ ?_
    have hz1 : 1 ≤ z := hz.1.le
    have hz_rpow : z ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (neg_nonpos.mpr hβ.le)
    have htb : 1 ≤ t ^ β := Real.one_le_rpow ht hβ.le
    have hsum_le : t ^ β * z ^ (-β) + τ₀ ≤ (1 + τ₀) * t ^ β := by
      have h1 : t ^ β * z ^ (-β) ≤ t ^ β :=
        mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hz_rpow
      have h2 : τ₀ ≤ τ₀ * t ^ β := le_mul_of_one_le_right hτ₀.le htb
      linarith
    have harg_pos : 0 < t ^ β * z ^ (-β) + τ₀ := by positivity
    have hf_lo : (4 * Real.pi * ((1 + τ₀) * t ^ β)) ^ (-1 / 2 : ℝ) ≤
        shiftedFreeParentPDF τ₀ 0 (t ^ β * z ^ (-β)) := by
      rw [shiftedFreeParentPDF_apply, freeParentPDF_apply, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    have hfac : (4 * Real.pi * ((1 + τ₀) * t ^ β)) ^ (-1 / 2 : ℝ) =
        (4 * Real.pi * (1 + τ₀)) ^ (-1 / 2 : ℝ) * t ^ (-β / 2) := by
      rw [show 4 * Real.pi * ((1 + τ₀) * t ^ β) = (4 * Real.pi * (1 + τ₀)) * t ^ β by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      congr 2; ring
    rw [hfac] at hf_lo
    have hpsi : m ≤ posStablePDF α z := hmin z (Ioo_subset_Icc_self hz)
    calc c * t ^ (-β / 2) = ((4 * Real.pi * (1 + τ₀)) ^ (-1 / 2 : ℝ) * t ^ (-β / 2)) * m := by
          dsimp [c]; ring
      _ ≤ shiftedFreeParentPDF τ₀ 0 (t ^ β * z ^ (-β)) * posStablePDF α z :=
          mul_le_mul hf_lo hpsi hm.le
            (shiftedFreeParentPDF_nonneg harg_pos 0)
  have hconst_val : ∫ _ in Ioo (1 : ℝ) 2, c * t ^ (-β / 2) = c * t ^ (-β / 2) := by
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le one_le_two]
    ring
  linarith

/-- For `w.re < 0`, the Section 4 subordinated free-field density `W(0, t')` (`τ₀ > 0`) is not
integrable against `exp (-w * t')` on `(0, ∞)`. -/
theorem not_integrableOn_cexp_neg_mul_subordinated_section4_zero {α β τ₀ : ℝ} {w : ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀) (hw : w.re < 0) :
    ¬ IntegrableOn (fun t' : ℝ ↦ Complex.exp (-w * (t' : ℂ)) *
      (subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) 0 t' : ℂ)) (Ioi 0) := by
  obtain ⟨c, hc, hlo⟩ := subordinatedPDF_shiftedFreeParentPDF_section4_lower hα0 hα1 hβ hτ₀
  refine not_integrableOn_cexp_neg_mul_of_lower (T := 1) (c := c) (q := β / 2) hw hc
    fun t ht ↦ ?_
  have hnn : 0 ≤ subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) 0 t :=
    subordinatedPDF_nonneg (fun τ hτ ↦ shiftedFreeParentPDF_nonneg (by linarith [mem_Ioi.mp hτ]) 0)
      (fun _ _ ↦ section4PDF_nonneg hβ.le)
  rw [abs_of_nonneg hnn, show -(β / 2) = -β / 2 by ring]
  exact hlo t ht

/-- Exact integral representation and negative upper bound for `L_{FP, 0} W(0, t)` on
`W = subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β)` when `t ≥ 1`. -/
theorem fokkerPlanck1D_subordinated_shiftedFreeParentPDF_section4_upper {α β τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀) :
    ∃ c > 0, ∀ t ≥ (1 : ℝ),
      fokkerPlanck1D 0 (fun y ↦ subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) y t) 0 ≤
        -(c * t ^ (-3 * β / 2)) := by
  let B₀ : ℝ := (4 * Real.pi * τ₀) ^ (-1 / 2 : ℝ)
  let B₁ : ℝ := (1 / (2 * τ₀)) * B₀
  let B₂ : ℝ := (1 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) * B₀
  let f := shiftedFreeParentPDF τ₀
  have hf_le : ∀ τ ≥ (0 : ℝ), ∀ y : ℝ, |f y τ| ≤ B₀ := fun τ hτ y ↦ by
    rw [abs_of_nonneg (shiftedFreeParentPDF_nonneg (by linarith) y)]
    exact shiftedFreeParentPDF_le hτ₀ hτ y
  have hf1_eq : ∀ τ y : ℝ, HasDerivAt (fun z ↦ f z τ) (-(y / (2 * (τ + τ₀))) * f y τ) y :=
    fun τ y ↦ by
      dsimp only [f]; simp_rw [shiftedFreeParentPDF_apply]
      exact hasDerivAt_freeParentPDF_space y (τ + τ₀)
  have hf1_le : ∀ τ ≥ (0 : ℝ), ∀ y ∈ Metric.ball (0 : ℝ) 1,
      |-(y / (2 * (τ + τ₀))) * f y τ| ≤ B₁ := fun τ hτ y hy ↦ by
    have hτp : 0 < τ + τ₀ := by linarith
    have hy1 : |y| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * (τ + τ₀))]
    exact mul_le_mul (div_le_div₀ zero_le_one hy1 (by positivity) (by linarith))
      (hf_le τ hτ y) (abs_nonneg _) (by positivity)
  have hf2_eq : ∀ τ y : ℝ, HasDerivAt (fun z ↦ -(z / (2 * (τ + τ₀))) * f z τ)
      ((y ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f y τ) y := fun τ y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ -(z / (2 * (τ + τ₀)))) (-(1 / (2 * (τ + τ₀)))) y := by
      simpa using ((hasDerivAt_id y).div_const (2 * (τ + τ₀))).fun_neg
    refine (hlin.mul (hf1_eq τ y)).congr_deriv ?_
    by_cases h0 : τ + τ₀ = 0
    · simp [h0]
    · field_simp [h0]; ring
  have hf2_le : ∀ τ ≥ (0 : ℝ), ∀ y ∈ Metric.ball (0 : ℝ) 1,
      |(y ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f y τ| ≤ B₂ := fun τ hτ y hy ↦ by
    have hτp : 0 < τ + τ₀ := by linarith
    have hy1 : |y| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
    have hy2 : y ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy1 2
    have hq : |y ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))| ≤
        1 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_nonneg (sq_nonneg y), abs_of_pos (by positivity)]
        exact div_le_div₀ zero_le_one hy2 (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀.le (by linarith) 2) (by norm_num))
      · rw [abs_div, abs_one, abs_of_pos (by positivity)]
        exact div_le_div₀ zero_le_one le_rfl (by positivity) (by linarith)
    rw [abs_mul]
    exact mul_le_mul hq (hf_le τ hτ y) (abs_nonneg _) (by positivity)
  obtain ⟨m, hm, hmin⟩ := exists_pos_min_posStablePDF_Icc hα0 hα1
  let c : ℝ := (m / 2) * (4 * Real.pi) ^ (-1 / 2 : ℝ) * (1 + τ₀) ^ (-3 / 2 : ℝ)
  have hc : 0 < c := mul_pos (mul_pos (half_pos hm) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨c, hc, fun t (ht : 1 ≤ t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let W := subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β)
  have hW_eq (y : ℝ) : W y t = ∫ z in Ioi (0 : ℝ), f y (t ^ β * z ^ (-β)) * posStablePDF α z := by
    rw [show W y t = subordinatedPDF f (section4PDF α β) y t from rfl,
      subordinatedPDF_apply, section4PDF_def]
    exact integral_mul_powerSubordinatorPDF_eq hβ ht0 (f y)
  have hf_m (y : ℝ) : AEStronglyMeasurable (fun z : ℝ ↦ f y (t ^ β * z ^ (-β)))
      (volume.restrict (Ioi 0)) := by
    simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]; fun_prop
  have hf1_m (y : ℝ) : AEStronglyMeasurable
      (fun z : ℝ ↦ -(y / (2 * (t ^ β * z ^ (-β) + τ₀))) * f y (t ^ β * z ^ (-β)))
      (volume.restrict (Ioi 0)) := by
    simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]; fun_prop
  have hf2_m (y : ℝ) : AEStronglyMeasurable (fun z : ℝ ↦
      (y ^ 2 / (4 * (t ^ β * z ^ (-β) + τ₀) ^ 2) - 1 / (2 * (t ^ β * z ^ (-β) + τ₀))) *
        f y (t ^ β * z ^ (-β))) (volume.restrict (Ioi 0)) := by
    simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]; fun_prop
  have hd1 : ∀ y ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun z ↦ W z t)
      (∫ z in Ioi (0 : ℝ), (-(y / (2 * (t ^ β * z ^ (-β) + τ₀))) *
        f y (t ^ β * z ^ (-β))) * posStablePDF α z) y := fun y hy ↦ by
    rw [show (fun z ↦ W z t) = fun z ↦ ∫ u in Ioi (0 : ℝ),
        f z (t ^ β * u ^ (-β)) * posStablePDF α u from funext hW_eq]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z u ↦ f z (t ^ β * u ^ (-β)) * posStablePDF α u)
      (F' := fun z u ↦ (-(z / (2 * (t ^ β * u ^ (-β) + τ₀))) *
        f z (t ^ β * u ^ (-β))) * posStablePDF α u)
      (bound := fun u ↦ B₁ * posStablePDF α u) (Metric.isOpen_ball.mem_nhds hy)
      (.of_forall fun z ↦ (hf_m z).mul (measurable_posStablePDF α).aestronglyMeasurable)
      (((integrable_posStablePDF α).integrableOn.const_mul B₀).mono'
        ((hf_m y).mul (measurable_posStablePDF α).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α u)]
          exact mul_le_mul_of_nonneg_right
            (hf_le _ (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hu.le _)) y)
            (posStablePDF_nonneg α u)))
      ((hf1_m y).mul (measurable_posStablePDF α).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) z hz ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α u)]
        exact mul_le_mul_of_nonneg_right
          (hf1_le _ (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hu.le _)) z hz)
          (posStablePDF_nonneg α u))
      ((integrable_posStablePDF α).integrableOn.const_mul B₁)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ z _ ↦
        (hf1_eq (t ^ β * u ^ (-β)) z).mul_const (posStablePDF α u))).2
  have hd2 : HasDerivAt (fun z ↦ deriv (fun w ↦ W w t) z)
      (∫ z in Ioi (0 : ℝ), ((0 ^ 2 / (4 * (t ^ β * z ^ (-β) + τ₀) ^ 2) -
        1 / (2 * (t ^ β * z ^ (-β) + τ₀))) * f 0 (t ^ β * z ^ (-β))) *
          posStablePDF α z) 0 := by
    have hev : deriv (fun z ↦ W z t) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ ∫ z in Ioi (0 : ℝ),
        (-(y / (2 * (t ^ β * z ^ (-β) + τ₀))) * f y (t ^ β * z ^ (-β))) *
          posStablePDF α z :=
      eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun y hy ↦ (hd1 y hy).deriv
    refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z u ↦ (-(z / (2 * (t ^ β * u ^ (-β) + τ₀))) *
        f z (t ^ β * u ^ (-β))) * posStablePDF α u)
      (F' := fun z u ↦ ((z ^ 2 / (4 * (t ^ β * u ^ (-β) + τ₀) ^ 2) -
        1 / (2 * (t ^ β * u ^ (-β) + τ₀))) * f z (t ^ β * u ^ (-β))) *
          posStablePDF α u)
      (bound := fun u ↦ B₂ * posStablePDF α u) (Metric.ball_mem_nhds 0 one_pos)
      (.of_forall fun z ↦ (hf1_m z).mul (measurable_posStablePDF α).aestronglyMeasurable)
      (((integrable_posStablePDF α).integrableOn.const_mul B₁).mono'
        ((hf1_m 0).mul (measurable_posStablePDF α).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α u)]
          exact mul_le_mul_of_nonneg_right
            (hf1_le _ (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hu.le _)) 0
              (Metric.mem_ball_self one_pos)) (posStablePDF_nonneg α u)))
      ((hf2_m 0).mul (measurable_posStablePDF α).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) z hz ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α u)]
        exact mul_le_mul_of_nonneg_right
          (hf2_le _ (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hu.le _)) z hz)
          (posStablePDF_nonneg α u))
      ((integrable_posStablePDF α).integrableOn.const_mul B₂)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ z _ ↦
        (hf2_eq (t ^ β * u ^ (-β)) z).mul_const (posStablePDF α u))).2).congr_of_eventuallyEq hev
  have hfp_eq : fokkerPlanck1D 0 (fun y ↦ W y t) 0 =
      -(∫ z in Ioi (0 : ℝ), (1 / (2 * (t ^ β * z ^ (-β) + τ₀))) *
        f 0 (t ^ β * z ^ (-β)) * posStablePDF α z) := by
    rw [fokkerPlanck1D_zero_force, hd2.deriv, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    ring
  have hint_ker : IntegrableOn (fun z : ℝ ↦
      (1 / (2 * (t ^ β * z ^ (-β) + τ₀))) * f 0 (t ^ β * z ^ (-β)) * posStablePDF α z)
      (Ioi 0) := by
    refine ((integrable_posStablePDF α).integrableOn.const_mul B₂).mono'
      (by
        simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]
        exact (by fun_prop : Measurable _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_)
    have hτnn : 0 ≤ t ^ β * z ^ (-β) :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hz.le _)
    have h0le := hf2_le (t ^ β * z ^ (-β)) hτnn 0 (Metric.mem_ball_self one_pos)
    have habs_eq : |((0 : ℝ) ^ 2 / (4 * (t ^ β * z ^ (-β) + τ₀) ^ 2) -
        1 / (2 * (t ^ β * z ^ (-β) + τ₀))) * f 0 (t ^ β * z ^ (-β))| =
        |(1 / (2 * (t ^ β * z ^ (-β) + τ₀))) * f 0 (t ^ β * z ^ (-β))| := by
      simp [abs_neg]
    rw [habs_eq] at h0le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
    exact mul_le_mul_of_nonneg_right h0le (posStablePDF_nonneg α z)
  have hmono_set := setIntegral_mono_set hint_ker
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      have harg : 0 < t ^ β * z ^ (-β) + τ₀ := by positivity
      exact mul_nonneg (mul_nonneg (by positivity)
        (shiftedFreeParentPDF_nonneg harg 0)) (posStablePDF_nonneg α z))
    (show Ioo (1 : ℝ) 2 ⊆ Ioi 0 from fun _ hz ↦ zero_lt_one.trans hz.1).eventuallySubset
  have hlow : c * t ^ (-3 * β / 2) ≤ ∫ z in Ioo (1 : ℝ) 2,
      (1 / (2 * (t ^ β * z ^ (-β) + τ₀))) * f 0 (t ^ β * z ^ (-β)) * posStablePDF α z := by
    have hconst_val : ∫ _ in Ioo (1 : ℝ) 2, c * t ^ (-3 * β / 2) = c * t ^ (-3 * β / 2) := by
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le one_le_two]
      ring
    rw [← hconst_val]
    refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hint_ker.mono_set (fun _ hz ↦ zero_lt_one.trans hz.1)) measurableSet_Ioo fun z hz ↦ ?_
    have hz1 : 1 ≤ z := hz.1.le
    have hz_rpow : z ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (neg_nonpos.mpr hβ.le)
    have htb : 1 ≤ t ^ β := Real.one_le_rpow ht hβ.le
    have hsum_le : t ^ β * z ^ (-β) + τ₀ ≤ (1 + τ₀) * t ^ β := by
      have h1 : t ^ β * z ^ (-β) ≤ t ^ β :=
        mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hz_rpow
      have h2 : τ₀ ≤ τ₀ * t ^ β := le_mul_of_one_le_right hτ₀.le htb
      linarith
    have hinv_lo : (1 / (2 * ((1 + τ₀) * t ^ β))) ≤ 1 / (2 * (t ^ β * z ^ (-β) + τ₀)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hf_lo : (4 * Real.pi * ((1 + τ₀) * t ^ β)) ^ (-1 / 2 : ℝ) ≤
        f 0 (t ^ β * z ^ (-β)) := by
      dsimp only [f]
      rw [shiftedFreeParentPDF_apply, freeParentPDF_apply, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    have hpsi : m ≤ posStablePDF α z := hmin z (Ioo_subset_Icc_self hz)
    have hprod : (1 / (2 * ((1 + τ₀) * t ^ β))) *
        (4 * Real.pi * ((1 + τ₀) * t ^ β)) ^ (-1 / 2 : ℝ) * m ≤
        (1 / (2 * (t ^ β * z ^ (-β) + τ₀))) * f 0 (t ^ β * z ^ (-β)) * posStablePDF α z :=
      mul_le_mul (mul_le_mul hinv_lo hf_lo (by positivity) (by positivity)) hpsi hm.le
        (mul_nonneg (by positivity) (shiftedFreeParentPDF_nonneg (by positivity) 0))
    have hpow_eq : (1 / (2 * ((1 + τ₀) * t ^ β))) *
        (4 * Real.pi * ((1 + τ₀) * t ^ β)) ^ (-1 / 2 : ℝ) * m = c * t ^ (-3 * β / 2) := by
      have h1 : (4 * Real.pi * ((1 + τ₀) * t ^ β)) ^ (-1 / 2 : ℝ) =
          (4 * Real.pi) ^ (-1 / 2 : ℝ) * ((1 + τ₀) ^ (-1 / 2 : ℝ) * t ^ (-β / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
        congr 2; ring
      have h2 : (1 + τ₀)⁻¹ * (1 + τ₀) ^ (-1 / 2 : ℝ) = (1 + τ₀) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
      have h3 : (t ^ β)⁻¹ * t ^ (-β / 2) = t ^ (-3 * β / 2) := by
        rw [← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; ring
      have hdiv : 1 / (2 * ((1 + τ₀) * t ^ β)) = (1 / 2) * (1 + τ₀)⁻¹ * (t ^ β)⁻¹ := by
        field_simp [hτ₀.ne', (Real.rpow_pos_of_pos ht0 β).ne']
      rw [h1, hdiv]
      dsimp only [c]
      calc ((1 / 2) * (1 + τ₀)⁻¹ * (t ^ β)⁻¹) *
            ((4 * Real.pi) ^ (-1 / 2 : ℝ) * ((1 + τ₀) ^ (-1 / 2 : ℝ) * t ^ (-β / 2))) * m
          = (m / 2) * (4 * Real.pi) ^ (-1 / 2 : ℝ) * ((1 + τ₀)⁻¹ * (1 + τ₀) ^ (-1 / 2 : ℝ)) *
              ((t ^ β)⁻¹ * t ^ (-β / 2)) := by ring
        _ = (m / 2) * (4 * Real.pi) ^ (-1 / 2 : ℝ) * (1 + τ₀) ^ (-3 / 2 : ℝ) *
              t ^ (-3 * β / 2) := by rw [h2, h3]
    linarith
  rw [hfp_eq]; linarith

/-- For `w.re < 0`, the Fokker–Planck image `L_{FP, 0} W(0, t')` of the Section 4 subordinated
free-field density (`τ₀ > 0`) is not integrable against `exp (-w * t')` on `(0, ∞)`. -/
theorem not_integrableOn_cexp_neg_mul_fokkerPlanck1D_subordinated_section4_zero
    {α β τ₀ : ℝ} {w : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀)
    (hw : w.re < 0) :
    ¬ IntegrableOn (fun t' : ℝ ↦ Complex.exp (-w * (t' : ℂ)) *
      (fokkerPlanck1D 0 (fun y ↦ subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) y t')
        0 : ℂ)) (Ioi 0) := by
  obtain ⟨c, hc, hup⟩ :=
    fokkerPlanck1D_subordinated_shiftedFreeParentPDF_section4_upper hα0 hα1 hβ hτ₀
  refine not_integrableOn_cexp_neg_mul_of_lower (T := 1) (c := c) (q := 3 * β / 2) hw hc
    fun t ht ↦ ?_
  have hle : c * t ^ (-(3 * β / 2)) ≤
      |fokkerPlanck1D 0 (fun y ↦ subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) y t)
        0| := by
    have h1 := hup t ht
    have hneg : fokkerPlanck1D 0 (fun y ↦
        subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) y t) 0 ≤ 0 := by
      linarith [mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) (-3 * β / 2))]
    rw [abs_of_nonpos hneg]
    linarith [show c * t ^ (-(3 * β / 2)) = c * t ^ (-3 * β / 2) by ring_nf]
  exact hle

/-- **Obstruction A (formal refutation of Eq. (41) line 4 and Eq. (43))**: for all `0 < α < 1`,
`0 < β`, `0 < a`, and `0 < τ₀`, on the nonempty open vertical arc `y ∈ Ioo (a * tan θ₁)
(a * tan θ₂)` along `Re(s) = a`, `w := (a + y * I) ^ (1 / α)` satisfies `w.re < 0`, so the inner
Laplace transform $\int_0^\infty h(t') e^{-s^{1/\alpha} t'} dt'$ fails to be integrable for
`h ≡ 1`, `(t' + 1) ^ (-p)`, `W(0, t')`, and `L_{FP, 0} W(0, t')`. -/
theorem section4_eq41_line4_eq43_vertical_obstruction {α β a τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ha : 0 < a) (hτ₀ : 0 < τ₀) :
    let θ₁ : ℝ := α * Real.pi / 2
    let θ₂ : ℝ := (α * Real.pi / 2 + min (3 * α * Real.pi / 2) (Real.pi / 2)) / 2
    0 < a * Real.tan θ₁ ∧ a * Real.tan θ₁ < a * Real.tan θ₂ ∧
      ∀ y ∈ Ioo (a * Real.tan θ₁) (a * Real.tan θ₂),
        let w : ℂ := ((a : ℂ) + (y : ℂ) * Complex.I) ^ ((1 / α : ℝ) : ℂ)
        w.re < 0 ∧
          (¬ IntegrableOn (fun t' : ℝ ↦ Complex.exp (-w * (t' : ℂ)) * (1 : ℂ)) (Ioi 0)) ∧
          (∀ p : ℝ, ¬ IntegrableOn (fun t' : ℝ ↦ Complex.exp (-w * (t' : ℂ)) *
            (((t' + 1) ^ (-p) : ℝ) : ℂ)) (Ioi 0)) ∧
          (¬ IntegrableOn (fun t' : ℝ ↦ Complex.exp (-w * (t' : ℂ)) *
            (subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) 0 t' : ℂ)) (Ioi 0)) ∧
          (¬ IntegrableOn (fun t' : ℝ ↦ Complex.exp (-w * (t' : ℂ)) *
            (fokkerPlanck1D 0 (fun y' ↦
              subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) y' t') 0 : ℂ))
            (Ioi 0)) := by
  obtain ⟨hpos, hlt, hre⟩ := vertical_line_cpow_re_neg hα0 hα1 ha
  refine ⟨hpos, hlt, fun y hy ↦ ?_⟩
  have hw := hre y hy
  exact ⟨hw, not_integrableOn_cexp_neg_mul_one hw,
    fun p ↦ not_integrableOn_cexp_neg_mul_one_add_rpow hw p,
    not_integrableOn_cexp_neg_mul_subordinated_section4_zero hα0 hα1 hβ hτ₀ hw,
    not_integrableOn_cexp_neg_mul_fokkerPlanck1D_subordinated_section4_zero hα0 hα1 hβ hτ₀ hw⟩

/-! ### Part 2: Obstruction B — Branch-Cut Identity Failure in Eq. (41) Line 3 -/

private lemma cpow_im_eq {w : ℂ} {p : ℝ} (hw : w ≠ 0) :
    (w ^ (p : ℂ)).im = ‖w‖ ^ p * Real.sin (p * w.arg) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_im]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, Complex.log_re, Complex.log_im]
  rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hw), zero_add, mul_comm p w.arg]

/-- For every `0 < α < 1 / 2` and `a > 0`, there is a nonempty open vertical arc on `Re(s) = a`
where `(s ^ (1 / α : ℂ)) ^ (α : ℂ) ≠ s`. -/
theorem vertical_line_cpow_inv_cpow_ne {α a : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (ha : 0 < a) :
    let φ₁ : ℝ := α * Real.pi
    let φ₂ : ℝ := (α * Real.pi + min (2 * α * Real.pi) (Real.pi / 2)) / 2
    0 < a * Real.tan φ₁ ∧ a * Real.tan φ₁ < a * Real.tan φ₂ ∧
      ∀ y ∈ Ioo (a * Real.tan φ₁) (a * Real.tan φ₂),
        let s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
        (s ^ ((1 / α : ℝ) : ℂ)) ^ (α : ℂ) ≠ s := by
  intro φ₁ φ₂
  have hα1 : α < 1 := by linarith
  have hφ₁_pos : 0 < φ₁ := by dsimp [φ₁]; positivity
  have hφ₁_lt_pi2 : φ₁ < Real.pi / 2 := by dsimp [φ₁]; nlinarith [Real.pi_pos]
  have hφ₁_lt_2 : φ₁ < 2 * α * Real.pi := by dsimp [φ₁]; nlinarith [Real.pi_pos]
  have hφ₁_lt_min : φ₁ < min (2 * α * Real.pi) (Real.pi / 2) := lt_min hφ₁_lt_2 hφ₁_lt_pi2
  have hφ₁_lt_φ₂ : φ₁ < φ₂ := by dsimp [φ₁, φ₂]; linarith
  have hφ₂_lt_min : φ₂ < min (2 * α * Real.pi) (Real.pi / 2) := by
    have h1 : α * Real.pi < min (2 * α * Real.pi) (Real.pi / 2) := hφ₁_lt_min
    dsimp [φ₂]; linarith
  have hφ₂_lt_pi2 : φ₂ < Real.pi / 2 := lt_of_lt_of_le hφ₂_lt_min (min_le_right _ _)
  have hφ₂_lt_2 : φ₂ < 2 * α * Real.pi := lt_of_lt_of_le hφ₂_lt_min (min_le_left _ _)
  have hφ₁_mem : φ₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hφ₁_lt_pi2⟩
  have hφ₂_mem : φ₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hφ₂_lt_pi2⟩
  have htan_pos : 0 < Real.tan φ₁ := by
    simpa [Real.tan_zero] using
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩ hφ₁_mem hφ₁_pos
  have htan_lt : Real.tan φ₁ < Real.tan φ₂ :=
    Real.strictMonoOn_tan hφ₁_mem hφ₂_mem hφ₁_lt_φ₂
  refine ⟨mul_pos ha htan_pos, mul_lt_mul_of_pos_left htan_lt ha, fun y hy ↦ ?_⟩
  dsimp only
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  have hs_ne : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_im : 0 < s.im := by
    have hmul : 0 < a * Real.tan φ₁ := mul_pos ha htan_pos
    simpa [s] using hmul.trans hy.1
  have harg_eq : s.arg = Real.arctan (y / a) := arg_add_mul_I_eq_arctan ha
  have hdiv : Real.tan φ₁ < y / a ∧ y / a < Real.tan φ₂ :=
    ⟨(lt_div_iff₀ ha).mpr (by linarith [hy.1]), (div_lt_iff₀ ha).mpr (by linarith [hy.2])⟩
  have harg_lo : φ₁ < s.arg := by
    rw [harg_eq, ← Real.arctan_tan hφ₁_mem.1 hφ₁_mem.2]
    exact Real.arctan_strictMono hdiv.1
  have harg_hi : s.arg < φ₂ := by
    rw [harg_eq, ← Real.arctan_tan hφ₂_mem.1 hφ₂_mem.2]
    exact Real.arctan_strictMono hdiv.2
  have hmul_lo : Real.pi < (1 / α) * s.arg := by
    calc Real.pi = (1 / α) * φ₁ := by dsimp [φ₁]; field_simp [hα0.ne']
      _ < (1 / α) * s.arg := mul_lt_mul_of_pos_left harg_lo (one_div_pos.mpr hα0)
  have hmul_hi : (1 / α) * s.arg < 2 * Real.pi := by
    have hlt2 : s.arg < 2 * α * Real.pi := harg_hi.trans hφ₂_lt_2
    calc (1 / α) * s.arg < (1 / α) * (2 * α * Real.pi) :=
          mul_lt_mul_of_pos_left hlt2 (one_div_pos.mpr hα0)
      _ = 2 * Real.pi := by field_simp [hα0.ne']
  have hsin_neg : Real.sin ((1 / α) * s.arg) < 0 := by
    have hsin_sub := Real.sin_sub_pi ((1 / α) * s.arg)
    have hpos : 0 < Real.sin ((1 / α) * s.arg - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  set w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
  have hw_im : w.im < 0 := by
    rw [show w.im = (s ^ ((1 / α : ℝ) : ℂ)).im from rfl, cpow_im_eq hs_ne]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _) hsin_neg
  have hw_ne : w ≠ 0 := by intro h; simp [h] at hw_im
  have hw_arg_neg : w.arg < 0 := by
    by_contra h
    rw [not_lt] at h
    have hsin : 0 ≤ Real.sin w.arg := Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi w)
    have him0 : 0 ≤ w.im := by
      have hm := mul_nonneg (norm_nonneg w) hsin
      rwa [Complex.sin_arg w, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)] at hm
    linarith
  have hw_arg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hw_sin_neg : Real.sin (α * w.arg) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hα0 hw_arg_neg) (by nlinarith)
  have hwα_im : (w ^ (α : ℂ)).im < 0 := by
    rw [cpow_im_eq hw_ne]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) _) hw_sin_neg
  intro heq
  have him_eq := congrArg Complex.im heq
  linarith

private lemma branch_shift_arc_props {α a : ℝ} (hα0 : 0 < α) (hα_third : α < 1 / 3) (ha : 0 < a) :
    let φ₁ : ℝ := 3 * α * Real.pi / 2
    let φ₂ : ℝ := (3 * α * Real.pi / 2 + min (2 * α * Real.pi) (Real.pi / 2)) / 2
    0 < a * Real.tan φ₁ ∧ a * Real.tan φ₁ < a * Real.tan φ₂ ∧
      ∀ y ∈ Ioo (a * Real.tan φ₁) (a * Real.tan φ₂),
        let s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
        let w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
        0 < s.im ∧ s ≠ 0 ∧ 0 < w.re ∧ w ≠ 0 ∧
          Complex.log w =
            ((1 / α : ℝ) : ℂ) * Complex.log s - ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  intro φ₁ φ₂
  have hφ₁_pos : 0 < φ₁ := by dsimp [φ₁]; positivity
  have hφ₁_lt_pi2 : φ₁ < Real.pi / 2 := by dsimp [φ₁]; nlinarith [Real.pi_pos]
  have hφ₁_lt_2 : φ₁ < 2 * α * Real.pi := by dsimp [φ₁]; nlinarith [Real.pi_pos]
  have hφ₁_lt_min : φ₁ < min (2 * α * Real.pi) (Real.pi / 2) := lt_min hφ₁_lt_2 hφ₁_lt_pi2
  have hφ₁_lt_φ₂ : φ₁ < φ₂ := by
    have h1 : 3 * α * Real.pi / 2 < min (2 * α * Real.pi) (Real.pi / 2) := hφ₁_lt_min
    dsimp [φ₁, φ₂]; linarith
  have hφ₂_lt_min : φ₂ < min (2 * α * Real.pi) (Real.pi / 2) := by
    have h1 : 3 * α * Real.pi / 2 < min (2 * α * Real.pi) (Real.pi / 2) := hφ₁_lt_min
    dsimp [φ₂]; linarith
  have hφ₂_lt_pi2 : φ₂ < Real.pi / 2 := lt_of_lt_of_le hφ₂_lt_min (min_le_right _ _)
  have hφ₂_lt_2 : φ₂ < 2 * α * Real.pi := lt_of_lt_of_le hφ₂_lt_min (min_le_left _ _)
  have hφ₁_mem : φ₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hφ₁_lt_pi2⟩
  have hφ₂_mem : φ₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hφ₂_lt_pi2⟩
  have htan_pos : 0 < Real.tan φ₁ := by
    simpa [Real.tan_zero] using
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩ hφ₁_mem hφ₁_pos
  have htan_lt : Real.tan φ₁ < Real.tan φ₂ :=
    Real.strictMonoOn_tan hφ₁_mem hφ₂_mem hφ₁_lt_φ₂
  refine ⟨mul_pos ha htan_pos, mul_lt_mul_of_pos_left htan_lt ha, fun y hy ↦ ?_⟩
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  set w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_im : 0 < s.im := by
    have hmul : 0 < a * Real.tan φ₁ := mul_pos ha htan_pos
    simpa [s] using hmul.trans hy.1
  have harg_eq : s.arg = Real.arctan (y / a) := arg_add_mul_I_eq_arctan ha
  have hdiv : Real.tan φ₁ < y / a ∧ y / a < Real.tan φ₂ :=
    ⟨(lt_div_iff₀ ha).mpr (by linarith [hy.1]), (div_lt_iff₀ ha).mpr (by linarith [hy.2])⟩
  have harg_lo : φ₁ < s.arg := by
    rw [harg_eq, ← Real.arctan_tan hφ₁_mem.1 hφ₁_mem.2]
    exact Real.arctan_strictMono hdiv.1
  have harg_hi : s.arg < φ₂ := by
    rw [harg_eq, ← Real.arctan_tan hφ₂_mem.1 hφ₂_mem.2]
    exact Real.arctan_strictMono hdiv.2
  have hmul_lo : 3 * Real.pi / 2 < (1 / α) * s.arg := by
    calc 3 * Real.pi / 2 = (1 / α) * φ₁ := by dsimp [φ₁]; field_simp [hα0.ne']
      _ < (1 / α) * s.arg := mul_lt_mul_of_pos_left harg_lo (one_div_pos.mpr hα0)
  have hmul_hi : (1 / α) * s.arg < 2 * Real.pi := by
    have hlt2 : s.arg < 2 * α * Real.pi := harg_hi.trans hφ₂_lt_2
    calc (1 / α) * s.arg < (1 / α) * (2 * α * Real.pi) :=
          mul_lt_mul_of_pos_left hlt2 (one_div_pos.mpr hα0)
      _ = 2 * Real.pi := by field_simp [hα0.ne']
  have hcos_pos : 0 < Real.cos ((1 / α) * s.arg) := by
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [cpow_re_eq hs_ne]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _) hcos_pos
  have hw_ne : w ≠ 0 := by intro h; simp [h] at hw_re
  let z : ℂ := ((1 / α : ℝ) : ℂ) * Complex.log s - ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hexp_z : Complex.exp z = w := by
    have h2pi : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_neg, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I, inv_one]
    dsimp [z, w]
    rw [sub_eq_add_neg, Complex.exp_add, h2pi, mul_one, Complex.cpow_def_of_ne_zero hs_ne, mul_comm]
  have hz_im : z.im = (1 / α) * s.arg - 2 * Real.pi := by
    simp [z, Complex.mul_im, Complex.log_im]
  have hz_log : Complex.log w = z := by
    rw [← hexp_z]
    exact Complex.log_exp (by linarith [hz_im, Real.pi_pos]) (by linarith [hz_im, Real.pi_pos])
  exact ⟨hs_im, hs_ne, hw_re, hw_ne, hz_log⟩

/-- For `0 < α < 1 / 3` and `a > 0`, there is a nonempty open vertical arc on `Re(s) = a` where
`w := s ^ (1 / α)` simultaneously satisfies `0 < w.re` (so the inner Laplace transform converges)
and `w ^ α ≠ s` (with explicit branch factor `exp (-2π α i)`). -/
theorem vertical_line_cpow_re_pos_and_inv_cpow_ne {α a : ℝ} (hα0 : 0 < α) (hα_third : α < 1 / 3)
    (ha : 0 < a) :
    let φ₁ : ℝ := 3 * α * Real.pi / 2
    let φ₂ : ℝ := (3 * α * Real.pi / 2 + min (2 * α * Real.pi) (Real.pi / 2)) / 2
    0 < a * Real.tan φ₁ ∧ a * Real.tan φ₁ < a * Real.tan φ₂ ∧
      ∀ y ∈ Ioo (a * Real.tan φ₁) (a * Real.tan φ₂),
        let s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
        let w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
        0 < w.re ∧ w ^ (α : ℂ) = s * Complex.exp (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) ∧
          w ^ (α : ℂ) ≠ s := by
  obtain ⟨hpos, hlt, harc⟩ := branch_shift_arc_props hα0 hα_third ha
  refine ⟨hpos, hlt, fun y hy ↦ ?_⟩
  obtain ⟨_, hs_ne, hw_re, hw_ne, hlog_w⟩ := harc y hy
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  set w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
  have hwα : w ^ (α : ℂ) = s * Complex.exp (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, hlog_w, sub_mul, mul_assoc ((1 / α : ℝ) : ℂ) _,
      mul_comm (Complex.log s) (α : ℂ), ← mul_assoc ((1 / α : ℝ) : ℂ),
      show ((1 / α : ℝ) : ℂ) * (α : ℂ) = 1 by push_cast; field_simp [hα0.ne'],
      one_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_log hs_ne]
    congr 2; push_cast; ring
  have hexp_ne : Complex.exp (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    have harg_eq : (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * α) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg_eq, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hneg : Real.sin (-(2 * Real.pi * α)) < 0 := by
      rw [Real.sin_neg]
      have hpos : 0 < Real.sin (2 * Real.pi * α) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      linarith
    linarith
  have hne : w ^ (α : ℂ) ≠ s := by
    intro heq
    rw [hwα] at heq
    exact hexp_ne (mul_left_cancel₀ hs_ne (heq.trans (mul_one s).symm))
  exact ⟨hw_re, hwα, hne⟩

private lemma inv_gauss_integral_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - β ^ 2 / u ^ 2) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * β) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 - β ^ 2 / u ^ 2)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun y hy ↦ (Real.continuous_exp.continuousAt.comp
      ((continuousAt_id.pow 2).neg.sub (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (mem_Ioi.mp hy).ne')))).continuousWithinAt) measurableSet_Ioi
  have hgauss : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Ioi 0) := by
    simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine hgauss.mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
  let φ : ℝ → ℝ := fun u ↦ β / u
  have hφ_inj : InjOn φ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦
    (mul_right_injective₀ hβ.ne'
      ((div_eq_div_iff (mem_Ioi.mp hu₁).ne' (mem_Ioi.mp hu₂).ne').mp h)).symm
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-β / u ^ 2) (Ioi 0) u := fun u hu ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ β * u⁻¹) (-β / u ^ 2) u := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul β
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv β x).symm)).hasDerivWithinAt
  have hφ_img : φ '' Ioi 0 = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ div_pos hβ hu,
      fun hy ↦ ⟨β / y, div_pos hβ hy, by field_simp [hy.ne']⟩⟩
  have hφ_pt : EqOn (fun u ↦ |-β / u ^ 2| • g (φ u)) (fun u ↦ (β / u ^ 2) * g u) (Ioi 0) :=
    fun u hu ↦ by
      have hu_pos : 0 < u := mem_Ioi.mp hu
      dsimp only
      rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hβ, abs_of_pos (sq_pos_of_pos hu_pos)]
      congr 1; dsimp only [g, φ]; congr 1; field_simp [hβ.ne', hu_pos.ne']; ring
  have h_inv_eq : (∫ y in Ioi (0 : ℝ), g y) = ∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u := by
    have h_ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
    rw [hφ_img] at h_ch; exact h_ch.trans (setIntegral_congr_fun measurableSet_Ioi hφ_pt)
  have h_inv_int : IntegrableOn (fun u : ℝ ↦ (β / u ^ 2) * g u) (Ioi 0) := by
    have hg_img : IntegrableOn g (φ '' Ioi 0) := by rw [hφ_img]; exact hg_int
    have h_ch := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj g).mp hg_img
    exact (h_ch : IntegrableOn (fun u ↦ |-β / u ^ 2| • g (φ u)) (Ioi 0) volume).congr_fun
      hφ_pt measurableSet_Ioi
  let ψ : ℝ → ℝ := fun u ↦ u - β / u
  have hψ_inj : InjOn ψ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    dsimp [ψ] at h
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · linarith [div_lt_div_of_pos_left hβ (mem_Ioi.mp hu₁) hlt]
    · rfl
    · linarith [div_lt_div_of_pos_left hβ (mem_Ioi.mp hu₂) hgt]
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (1 + β / u ^ 2) (Ioi 0) u := fun u hu ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ u - β * u⁻¹) (1 + β / u ^ 2) u := by
      simpa [sub_neg_eq_add, div_eq_mul_inv] using
        (hasDerivAt_id u).fun_sub ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul β)
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [ψ, div_eq_mul_inv])).hasDerivWithinAt
  have hψ_img : ψ '' Ioi 0 = univ := by
    rw [eq_univ_iff_forall]; intro w
    let u : ℝ := (w + Real.sqrt (w ^ 2 + 4 * β)) / 2
    have habs_lt : |w| < Real.sqrt (w ^ 2 + 4 * β) := by
      rw [← Real.sqrt_sq_eq_abs w]; exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
    have hu_pos : 0 < u := by have hle : -w ≤ |w| := neg_le_abs w; dsimp [u]; linarith
    refine ⟨u, hu_pos, ?_⟩; dsimp [ψ]
    have hsq : Real.sqrt (w ^ 2 + 4 * β) ^ 2 = w ^ 2 + 4 * β := Real.sq_sqrt (by positivity)
    have hquad : u ^ 2 - w * u - β = 0 := by
      dsimp [u]
      calc ((w + Real.sqrt (w ^ 2 + 4 * β)) / 2) ^ 2 -
            w * ((w + Real.sqrt (w ^ 2 + 4 * β)) / 2) - β
          = (Real.sqrt (w ^ 2 + 4 * β) ^ 2 - w ^ 2 - 4 * β) / 4 := by ring
        _ = 0 := by rw [hsq]; ring
    field_simp [hu_pos.ne']; linarith
  have h_w_eq : (∫ u in Ioi (0 : ℝ), (1 + β / u ^ 2) * Real.exp (-(u - β / u) ^ 2)) =
      Real.sqrt Real.pi := by
    have h_ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
      (fun w : ℝ ↦ Real.exp (-w ^ 2))
    rw [hψ_img, setIntegral_univ] at h_ch
    have hgauss1 : (∫ w : ℝ, Real.exp (-w ^ 2)) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian 1
    rw [hgauss1] at h_ch; rw [h_ch]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [smul_eq_mul, abs_of_pos (by have := mem_Ioi.mp hu; positivity : 0 < 1 + β / u ^ 2)]
  have h_sum : 2 * ∫ y in Ioi (0 : ℝ), g y = Real.exp (-2 * β) * Real.sqrt Real.pi := by
    have h2 : 2 * ∫ y in Ioi (0 : ℝ), g y =
        (∫ u in Ioi (0 : ℝ), g u) + (∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u) := by
      rw [← h_inv_eq, two_mul]
    rw [h2, ← integral_add hg_int h_inv_int]
    have h_pull : (∫ u in Ioi (0 : ℝ), (g u + (β / u ^ 2) * g u)) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-2 * β) *
          ((1 + β / u ^ 2) * Real.exp (-(u - β / u) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_ne : u ≠ 0 := (mem_Ioi.mp hu).ne'
      dsimp only [g]
      rw [show Real.exp (-u ^ 2 - β ^ 2 / u ^ 2) =
        Real.exp (-2 * β) * Real.exp (-(u - β / u) ^ 2) by
          rw [← Real.exp_add]; congr 1; field_simp [hu_ne]; ring]
      ring
    rw [h_pull, integral_const_mul, h_w_eq]
  linarith

/-- Unilateral real Laplace transform of the 1D free-field parent density `freeParentPDF y`
for `p > 0`: $\mathcal{L}\{f(y, \cdot)\}(p) = (2\sqrt{p})^{-1} e^{-|y|\sqrt{p}}$. -/
theorem realLaplaceTransform_freeParentPDF (y p : ℝ) (hp : 0 < p) :
    realLaplaceTransform (freeParentPDF y) p =
      (2 * Real.sqrt p)⁻¹ * Real.exp (-|y| * Real.sqrt p) := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hcongr : EqOn (freeParentPDF 0) (fun t : ℝ ↦ (4 * Real.pi) ^ (-1 / 2 : ℝ) *
        t ^ (-1 / 2 : ℝ)) (Ioi 0) := fun t (ht : 0 < t) ↦ by
      simp only [freeParentPDF_apply, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
        mul_one]
      rw [Real.mul_rpow (by positivity) ht.le]
    rw [realLaplaceTransform_congr hcongr p, realLaplaceTransform_const_mul,
      realLaplaceTransform_rpow (α := (-1 / 2 : ℝ)) (by norm_num) hp]
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow p, abs_zero, neg_zero, zero_mul, Real.exp_zero, mul_one,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, show (4 * Real.pi) = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hpi, hsp]
  · let β : ℝ := |y| * Real.sqrt p / 2
    have hβ : 0 < β := div_pos (mul_pos (abs_pos.mpr hy) (Real.sqrt_pos.mpr hp)) two_pos
    let φ : ℝ → ℝ := fun u ↦ u ^ 2 / p
    have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * u / p) (Ioi 0) u := fun u _ ↦
      (((hasDerivAt_pow 2 u).div_const p).congr_deriv (by simp)).hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
      dsimp [φ] at h
      have hsq : u₁ ^ 2 = u₂ ^ 2 := by
        simpa [div_eq_mul_inv, hp.ne'] using congrArg (· * p) h
      exact (sq_eq_sq₀ (mem_Ioi.mp hu₁).le (mem_Ioi.mp hu₂).le).mp hsq
    have hφ_img : φ '' Ioi 0 = Ioi (0 : ℝ) := by
      ext t; simp only [mem_image, mem_Ioi, φ]
      refine ⟨fun ⟨u, hu, ht⟩ ↦ ht ▸ div_pos (sq_pos_of_pos hu) hp, fun ht ↦ ?_⟩
      exact ⟨Real.sqrt (p * t), Real.sqrt_pos.mpr (mul_pos hp ht), by
        rw [Real.sq_sqrt (mul_pos hp ht).le]; field_simp [hp.ne']⟩
    have h_ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun t : ℝ ↦ Real.exp (-p * t) * freeParentPDF y t)
    rw [hφ_img] at h_ch
    rw [realLaplaceTransform_def, h_ch]
    have hpt : (∫ u in Ioi (0 : ℝ),
        |2 * u / p| • (Real.exp (-p * φ u) * freeParentPDF y (φ u))) =
        (Real.sqrt (Real.pi * p))⁻¹ *
          ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - β ^ 2 / u ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hpref : (2 * u / p) * (4 * Real.pi * (u ^ 2 / p)) ^ (-1 / 2 : ℝ) =
          (Real.sqrt (Real.pi * p))⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow, show 4 * Real.pi * (u ^ 2 / p) =
            (2 * u) ^ 2 * (Real.pi / p) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
        field_simp [hu.ne', hpi, hsp]
        ring_nf
        rw [Real.sq_sqrt hp.le]
      have hexp : -p * (u ^ 2 / p) + -y ^ 2 / (4 * (u ^ 2 / p)) = -u ^ 2 - β ^ 2 / u ^ 2 := by
        dsimp [β]
        have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
        have hys : |y| ^ 2 = y ^ 2 := sq_abs y
        field_simp [hp.ne', hu.ne']
        rw [hys, hsp]; ring
      dsimp only [φ]
      rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos two_pos hu) hp), freeParentPDF_apply,
        ← mul_assoc (Real.exp _), mul_right_comm (Real.exp _), ← Real.exp_add, hexp,
        ← mul_assoc (2 * u / p), mul_right_comm (2 * u / p), hpref]
    rw [hpt, inv_gauss_integral_Ioi hβ, ← mul_assoc]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    rw [Real.sqrt_mul Real.pi_pos.le, show -2 * β = -|y| * Real.sqrt p by dsimp [β]; ring]
    field_simp [hpi, hsp]

/-- Complex right-half-plane Laplace transform of `freeParentPDF y` (`0 < z.re`), obtained by
analytic continuation from `(0, ∞)`. -/
theorem laplaceTransform_freeParentPDF (y : ℝ) (z : ℂ) (hz : 0 < z.re) :
    laplaceTransform (freeParentPDF y) z =
      (2 * z ^ ((1 / 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-((|y| : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := laplaceTransform (freeParentPDF y)
  let G : ℂ → ℂ := fun w ↦
    (2 * w ^ ((1 / 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-((|y| : ℝ) : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF_diff : DifferentiableOn ℂ F U := fun w (hw : 0 < w.re) ↦ by
    have hd := (hasDerivAt_laplaceTransform (half_lt_self hw)
      (integrableOn_exp_neg_mul_freeParentPDF (half_pos hw) y)).2
    exact hd.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun w (hw : 0 < w.re) ↦ by
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hcp_d : DifferentiableAt ℂ (fun s : ℂ ↦ s ^ ((1 / 2 : ℝ) : ℂ)) w :=
      ((hasDerivAt_id w).cpow_const hslit).differentiableAt
    have hcp_ne : w ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne)
    have hinv_d : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * s ^ ((1 / 2 : ℝ) : ℂ))⁻¹) w :=
      (hcp_d.const_mul 2).inv (mul_ne_zero two_ne_zero hcp_ne)
    have hexp_d : DifferentiableAt ℂ (fun s : ℂ ↦
        Complex.exp (-((|y| : ℝ) : ℂ) * s ^ ((1 / 2 : ℝ) : ℂ))) w :=
      (hcp_d.const_mul (-((|y| : ℝ) : ℂ))).cexp
    exact (hinv_d.mul hexp_d).differentiableWithinAt
  have hF_anal : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_anal : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 0 < r → F r = G r := fun r hr ↦ by
    dsimp only [F, G]
    rw [laplaceTransform_ofReal, realLaplaceTransform_freeParentPDF y r hr,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg,
      show ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]]
    push_cast; rfl
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))
  exact hF_anal.eqOn_of_preconnected_of_frequently_eq hG_anal
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq hz

private lemma complexFokkerPlanck1D_const_mul_local (F : ℝ → ℝ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    complexFokkerPlanck1D F (fun y ↦ c * u y) x = c * complexFokkerPlanck1D F u x := by
  simp only [complexFokkerPlanck1D_apply, mul_left_comm _ c,
    show deriv (fun y ↦ c * u y) = fun y ↦ c * deriv u y from
      funext fun _ ↦ deriv_const_mul_field c,
    deriv_const_mul_field]
  ring

private lemma complexFokkerPlanck1D_congr_local (F : ℝ → ℝ) {u v : ℝ → ℂ} {x : ℝ}
    (h : u =ᶠ[𝓝 x] v) :
    complexFokkerPlanck1D F u x = complexFokkerPlanck1D F v x := by
  have hm : (fun y ↦ (F y : ℂ) * u y) =ᶠ[𝓝 x] fun y ↦ (F y : ℂ) * v y :=
    h.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]
  rw [complexFokkerPlanck1D_apply, complexFokkerPlanck1D_apply, hm.deriv_eq, h.deriv.deriv_eq]

/-- Closed-form free-field Fokker–Planck action on `y ↦ laplaceTransform (freeParentPDF y) z`
at any nonzero point `x ≠ 0` and right-half-plane frequency `0 < z.re`. -/
theorem complexFokkerPlanck1D_laplace_freeParentPDF (x : ℝ) (hx : x ≠ 0) (z : ℂ)
    (hz : 0 < z.re) :
    complexFokkerPlanck1D 0 (fun y ↦ laplaceTransform (freeParentPDF y) z) x =
      (z ^ ((1 / 2 : ℝ) : ℂ) / 2) *
        Complex.exp (-((|x| : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ)) := by
  let ζ : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hζ_ne : ζ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne)
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · let g : ℝ → ℂ := fun y ↦ (2 * ζ)⁻¹ * Complex.exp ((y : ℂ) * ζ)
    have hev : (fun y ↦ laplaceTransform (freeParentPDF y) z) =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds hx_neg] with y (hy : y < 0)
      rw [laplaceTransform_freeParentPDF y z hz, abs_of_neg hy, Complex.ofReal_neg, neg_neg]
    have hd1 : ∀ y : ℝ, HasDerivAt g ((1 / 2 : ℂ) * Complex.exp ((y : ℂ) * ζ)) y := fun y ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ζ) ζ y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const ζ
      refine (hlin.cexp.const_mul (2 * ζ)⁻¹).congr_deriv ?_
      field_simp [hζ_ne]
    have hfun : deriv g = fun y : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((y : ℂ) * ζ) :=
      funext fun y ↦ (hd1 y).deriv
    have hd2 : HasDerivAt (deriv g) ((ζ / 2) * Complex.exp ((x : ℂ) * ζ)) x := by
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ζ) ζ x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const ζ
      refine (hlin.cexp.const_mul (1 / 2 : ℂ)).congr_deriv ?_
      ring
    rw [complexFokkerPlanck1D_congr_local 0 hev, complexFokkerPlanck1D_apply]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, deriv_const', neg_zero, zero_add,
      hd2.deriv, abs_of_neg hx_neg, Complex.ofReal_neg, neg_neg]
    rfl
  · let g : ℝ → ℂ := fun y ↦ (2 * ζ)⁻¹ * Complex.exp (-(y : ℂ) * ζ)
    have hev : (fun y ↦ laplaceTransform (freeParentPDF y) z) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y (hy : 0 < y)
      rw [laplaceTransform_freeParentPDF y z hz, abs_of_pos hy]
    have hd1 : ∀ y : ℝ, HasDerivAt g ((-(1 / 2 : ℂ)) * Complex.exp (-(y : ℂ) * ζ)) y := fun y ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * ζ) (-ζ) y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).neg).mul_const ζ
      refine (hlin.cexp.const_mul (2 * ζ)⁻¹).congr_deriv ?_
      field_simp [hζ_ne]
    have hfun : deriv g = fun y : ℝ ↦ (-(1 / 2 : ℂ)) * Complex.exp (-(y : ℂ) * ζ) :=
      funext fun y ↦ (hd1 y).deriv
    have hd2 : HasDerivAt (deriv g) ((ζ / 2) * Complex.exp (-(x : ℂ) * ζ)) x := by
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * ζ) (-ζ) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).neg).mul_const ζ
      refine (hlin.cexp.const_mul (-(1 / 2 : ℂ))).congr_deriv ?_
      ring
    rw [complexFokkerPlanck1D_congr_local 0 hev, complexFokkerPlanck1D_apply]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, deriv_const', neg_zero, zero_add,
      hd2.deriv, abs_of_pos hx_pos]
    rfl

/-- **Obstruction B (formal refutation of Eq. (41) line 3)**: for `0 < α < 1 / 3` (`β = α`),
`a > 0`, and any `x ≠ 0`, on the nonempty open arc `y ∈ Ioo (a * tan φ₁) (a * tan φ₂)` along
`Re(s) = a`, setting `s := a + y * I` and `w := s ^ (1 / α)`, we have `0 < w.re` so all Laplace
transforms converge on the genuine normalized smooth free-field parent PDF `freeParentPDF`
(`scaledParentPDF α α freeParentPDF x 0 = 0`, satisfying `HasHalfPlaneDecay 0 0`), yet the
substituted Eq. (41) line-3 integrand factor has strictly smaller modulus than (and differs from)
line 2 at `x`, invalidating the full Eq. (41) line-2/line-3 integrand identity. -/
theorem section4_eq41_line3_branch_obstruction {α a : ℝ} (hα0 : 0 < α) (hα_third : α < 1 / 3)
    (ha : 0 < a) (x : ℝ) (hx : x ≠ 0) :
    let φ₁ : ℝ := 3 * α * Real.pi / 2
    let φ₂ : ℝ := (3 * α * Real.pi / 2 + min (2 * α * Real.pi) (Real.pi / 2)) / 2
    let f₁ := scaledParentPDF α α freeParentPDF
    let W := subordinatedPDF freeParentPDF (section4PDF α α)
    f₁ x 0 = 0 ∧
      HasHalfPlaneDecay 0 0
        (fun s ↦ complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x) ∧
      0 < a * Real.tan φ₁ ∧ a * Real.tan φ₁ < a * Real.tan φ₂ ∧
      ∀ y ∈ Ioo (a * Real.tan φ₁) (a * Real.tan φ₂),
        let s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
        let w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
        let e_inv : ℂ := Complex.exp (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
        0 < w.re ∧ w ^ (α : ℂ) ≠ s ∧
          complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x =
            (s ^ ((1 / 2 : ℝ) : ℂ) / 2) *
              Complex.exp (-((|x| : ℝ) : ℂ) * s ^ ((1 / 2 : ℝ) : ℂ)) ∧
          s ^ (((1 - α) / α : ℝ) : ℂ) *
              complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x =
            e_inv * (((s * e_inv) ^ ((1 / 2 : ℝ) : ℂ) / 2) *
              Complex.exp (-((|x| : ℝ) : ℂ) * (s * e_inv) ^ ((1 / 2 : ℝ) : ℂ))) ∧
          ‖s ^ (((1 - α) / α : ℝ) : ℂ) *
              complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x‖ <
            ‖complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x‖ ∧
          complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x ≠
            s ^ (((1 - α) / α : ℝ) : ℂ) *
              complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x ∧
          ∀ u : ℂ, u ^ (α : ℂ) ≠ s →
            complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x *
                section4MultiplierLaplace α α (u ^ (α : ℂ) - s) ≠
              section4ContourKernelTilde α α u s *
                complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x := by
  intro φ₁ φ₂ f₁ W
  have hf₁_cont := continuousOn_scaledFreeParentPDF hα0 hα0 hx
  have hdec := (hasHalfPlaneDecay_complexFokkerPlanck1D_freeParentPDF hα0 hα0 hx).2
  obtain ⟨hpos, hlt, harc⟩ := branch_shift_arc_props hα0 hα_third ha
  have hα1 : α < 1 := by linarith
  refine ⟨hf₁_cont.2, hdec, hpos, hlt, fun y hy ↦ ?_⟩
  obtain ⟨_, hs_ne, hw_re, hw_ne, hlog_w⟩ := harc y hy
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  set w : ℂ := s ^ ((1 / α : ℝ) : ℂ)
  let e : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  let e_inv : ℂ := Complex.exp (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hs_re : 0 < s.re := by simpa [s] using ha
  have hf₁_lap (z : ℝ) {v : ℂ} (hv : 0 < v.re) :
      laplaceTransform (f₁ z) v = laplaceTransform (freeParentPDF z) v := by
    rw [laplaceTransform_def, laplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    dsimp only [f₁]
    rw [scaledParentPDF_apply, div_self hα0.ne', Real.rpow_one]
  have hf₁_eq (z : ℝ) :
      laplaceTransform (f₁ z) s = laplaceTransform (freeParentPDF z) s := hf₁_lap z hs_re
  have hfp_f₁ : complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x =
      (s ^ ((1 / 2 : ℝ) : ℂ) / 2) *
        Complex.exp (-((|x| : ℝ) : ℂ) * s ^ ((1 / 2 : ℝ) : ℂ)) := by
    rw [show (fun z ↦ laplaceTransform (f₁ z) s) = fun z ↦ laplaceTransform (freeParentPDF z) s
      from funext hf₁_eq]
    exact complexFokkerPlanck1D_laplace_freeParentPDF x hx s hs_re
  have hwα_re : 0 < (w ^ (α : ℂ)).re := cpow_re_pos_of_re_pos hα0 hα1 hw_re
  have hW_eq (z : ℝ) : laplaceTransform (W z) w =
      w ^ ((α - 1 : ℝ) : ℂ) * laplaceTransform (freeParentPDF z) (w ^ (α : ℂ)) := by
    have hint : IntegrableOn (fun τ ↦ Real.exp (-w.re ^ α * τ) * f₁ z τ) (Ioi 0) := by
      refine (integrableOn_exp_neg_mul_freeParentPDF (Real.rpow_pos_of_pos hw_re α) z).congr_fun
        (fun τ _ ↦ ?_) measurableSet_Ioi
      dsimp only [f₁]
      rw [scaledParentPDF_apply, div_self hα0.ne', Real.rpow_one]
    change laplaceTransform (W z) w = _
    rw [laplaceTransform_subordinatedPDF_section4 hα0 hα1 hα0 hw_re hint,
      hf₁_lap z hwα_re]
  have he_mul : e_inv * e = 1 := by
    dsimp [e, e_inv]
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  have hwα : w ^ (α : ℂ) = s * e_inv := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, hlog_w, sub_mul, mul_assoc ((1 / α : ℝ) : ℂ) _,
      mul_comm (Complex.log s) (α : ℂ), ← mul_assoc ((1 / α : ℝ) : ℂ),
      show ((1 / α : ℝ) : ℂ) * (α : ℂ) = 1 by push_cast; field_simp [hα0.ne'],
      one_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_log hs_ne]
    congr 2; push_cast; ring
  have hpref : s ^ (((1 - α) / α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) = e_inv := by
    rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.cpow_def_of_ne_zero hw_ne, hlog_w,
      ← Complex.exp_add]
    have hsum : Complex.log s * (((1 - α) / α : ℝ) : ℂ) +
        (((1 / α : ℝ) : ℂ) * Complex.log s - ((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
          ((α - 1 : ℝ) : ℂ) =
        -((2 * Real.pi * α : ℝ) : ℂ) * Complex.I + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hα0.ne']; ring
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    rw [hsum, Complex.exp_add, h2pi, mul_one]
  have he_im : 0 < e.im := by
    dsimp [e]
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have he_ne_one : e ≠ 1 := by intro h1; have := congrArg Complex.im h1; simp at this; linarith
  have hwα_ne : w ^ (α : ℂ) ≠ s := by
    intro heq
    rw [hwα] at heq
    have h1 : e_inv = 1 := mul_left_cancel₀ hs_ne (heq.trans (mul_one s).symm)
    exact absurd he_mul (by rw [h1, one_mul]; exact he_ne_one)
  have hline3 : s ^ (((1 - α) / α : ℝ) : ℂ) *
      complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x =
      e_inv * (((s * e_inv) ^ ((1 / 2 : ℝ) : ℂ) / 2) *
        Complex.exp (-((|x| : ℝ) : ℂ) * (s * e_inv) ^ ((1 / 2 : ℝ) : ℂ))) := by
    rw [show (fun z ↦ laplaceTransform (W z) w) =
        fun z ↦ w ^ ((α - 1 : ℝ) : ℂ) * laplaceTransform (freeParentPDF z) (w ^ (α : ℂ))
      from funext hW_eq,
      complexFokkerPlanck1D_const_mul_local, ← mul_assoc, hpref,
      complexFokkerPlanck1D_laplace_freeParentPDF x hx (w ^ (α : ℂ)) hwα_re, hwα]
  have hs_arg_eq : s.arg = Real.arctan (y / a) := arg_add_mul_I_eq_arctan ha
  have hφ₁_mem : φ₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [φ₁]; nlinarith [Real.pi_pos], by dsimp [φ₁]; nlinarith [Real.pi_pos]⟩
  have hφ₂_lt_pi2 : φ₂ < Real.pi / 2 := by
    have hmin : 3 * α * Real.pi / 2 < min (2 * α * Real.pi) (Real.pi / 2) :=
      lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : φ₂ < min (2 * α * Real.pi) (Real.pi / 2) := by dsimp [φ₂]; linarith
    exact lt_of_lt_of_le h2 (min_le_right _ _)
  have hφ₂_lt_2 : φ₂ < 2 * α * Real.pi := by
    have hmin : 3 * α * Real.pi / 2 < min (2 * α * Real.pi) (Real.pi / 2) :=
      lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : φ₂ < min (2 * α * Real.pi) (Real.pi / 2) := by dsimp [φ₂]; linarith
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  have hφ₂_mem : φ₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hmin0 : 0 < min (2 * α * Real.pi) (Real.pi / 2) := lt_min (by positivity) (by positivity)
    exact ⟨by dsimp [φ₂]; nlinarith [Real.pi_pos], hφ₂_lt_pi2⟩
  have hs_arg_lo : φ₁ < s.arg := by
    rw [hs_arg_eq, ← Real.arctan_tan hφ₁_mem.1 hφ₁_mem.2]
    exact Real.arctan_strictMono ((lt_div_iff₀ ha).mpr (by linarith [hy.1]))
  have hs_arg_hi : s.arg < φ₂ := by
    rw [hs_arg_eq, ← Real.arctan_tan hφ₂_mem.1 hφ₂_mem.2]
    exact Real.arctan_strictMono ((div_lt_iff₀ ha).mpr (by linarith [hy.2]))
  have hse_arg : (s * e_inv).arg = s.arg - 2 * Real.pi * α := by
    have hse_eq : s * e_inv = (‖s‖ : ℂ) * (Complex.cos ((s.arg - 2 * Real.pi * α : ℝ) : ℂ) +
        Complex.sin ((s.arg - 2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      calc s * e_inv
          = ((‖s‖ : ℂ) * Complex.exp ((s.arg : ℂ) * Complex.I)) *
              Complex.exp (-((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.norm_mul_exp_arg_mul_I s]
        _ = (‖s‖ : ℂ) * Complex.exp (((s.arg - 2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
            rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        _ = (‖s‖ : ℂ) * (Complex.cos ((s.arg - 2 * Real.pi * α : ℝ) : ℂ) +
              Complex.sin ((s.arg - 2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I]
    rw [hse_eq]
    exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hs_ne)
      ⟨by dsimp [φ₁] at hs_arg_lo; nlinarith [Real.pi_pos],
       by have := hs_arg_hi.trans hφ₂_lt_2; nlinarith [Real.pi_pos]⟩
  have he_inv_norm : ‖e_inv‖ = 1 := by
    dsimp [e_inv]
    rw [show -((2 * Real.pi * α : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hse_ne : s * e_inv ≠ 0 := by rw [← hwα]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne)
  have hse_norm : ‖s * e_inv‖ = ‖s‖ := by rw [norm_mul, he_inv_norm, mul_one]
  have hre_lt : (s ^ ((1 / 2 : ℝ) : ℂ)).re < ((s * e_inv) ^ ((1 / 2 : ℝ) : ℂ)).re := by
    rw [cpow_re_eq hs_ne, cpow_re_eq hse_ne, hse_norm, hse_arg,
      show (1 / 2 : ℝ) * (s.arg - 2 * Real.pi * α) = -((2 * Real.pi * α - s.arg) / 2) by ring,
      Real.cos_neg]
    have hs_arg_pos : 0 < s.arg :=
      lt_trans (by dsimp [φ₁]; positivity : (0 : ℝ) < φ₁) hs_arg_lo
    have hs_arg_lt_pi2 : s.arg < Real.pi / 2 := hs_arg_hi.trans hφ₂_lt_pi2
    have hs_arg_lt_2 : s.arg < 2 * α * Real.pi := hs_arg_hi.trans hφ₂_lt_2
    have hcos_lt : Real.cos ((1 / 2 : ℝ) * s.arg) <
        Real.cos ((2 * Real.pi * α - s.arg) / 2) := by
      refine Real.strictAntiOn_cos
        ⟨by linarith, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
      have h1 : Real.pi * α < s.arg := by
        dsimp [φ₁] at hs_arg_lo; nlinarith [Real.pi_pos]
      linarith
    exact mul_lt_mul_of_pos_left hcos_lt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _)
  have hnorm_lt : ‖s ^ (((1 - α) / α : ℝ) : ℂ) *
        complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x‖ <
      ‖complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x‖ := by
    rw [hfp_f₁, hline3, norm_mul, he_inv_norm, one_mul, norm_mul, norm_mul, norm_div, norm_div,
      Complex.norm_cpow_real, Complex.norm_cpow_real,
      hse_norm, Complex.norm_exp, Complex.norm_exp,
      show (-((|x| : ℝ) : ℂ) * s ^ ((1 / 2 : ℝ) : ℂ)).re =
        -|x| * (s ^ ((1 / 2 : ℝ) : ℂ)).re by simp,
      show (-((|x| : ℝ) : ℂ) * (s * e_inv) ^ ((1 / 2 : ℝ) : ℂ)).re =
        -|x| * ((s * e_inv) ^ ((1 / 2 : ℝ) : ℂ)).re by simp]
    have hpre_pos : 0 < ‖s‖ ^ (1 / 2 : ℝ) / ‖(2 : ℂ)‖ :=
      div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _) (by norm_num)
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by nlinarith [abs_pos.mpr hx, hre_lt])) hpre_pos
  have hne : complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x ≠
      s ^ (((1 - α) / α : ℝ) : ℂ) *
        complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x :=
    fun heq ↦ hnorm_lt.ne (congrArg norm heq).symm
  have hfull : ∀ u : ℂ, u ^ (α : ℂ) ≠ s →
      complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (f₁ z) s) x *
          section4MultiplierLaplace α α (u ^ (α : ℂ) - s) ≠
        section4ContourKernelTilde α α u s *
          complexFokkerPlanck1D 0 (fun z ↦ laplaceTransform (W z) w) x := by
    intro u hu heq
    have hq_ne : section4MultiplierLaplace α α (u ^ (α : ℂ) - s) ≠ 0 := by
      have hG2 : Complex.Gamma (2 : ℂ) = 1 := by simp
      rw [section4MultiplierLaplace_apply, div_self hα0.ne', show ((1 + 1 : ℝ) : ℂ) = 2 by
        norm_num, hG2, Complex.ofReal_one, Complex.cpow_one, one_div]
      exact inv_ne_zero (sub_ne_zero.mpr hu)
    rw [section4ContourKernelTilde_eq, mul_assoc,
      mul_comm (section4MultiplierLaplace α α _), ← mul_assoc] at heq
    exact hne (mul_right_cancel₀ hq_ne heq)
  exact ⟨hw_re, hwα_ne, hfp_f₁, hline3, hnorm_lt, hne, hfull⟩

end Papers.arxiv_1411_3488
