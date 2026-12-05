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

public import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
public import Papers.arxiv_1411_3488.InverseStableMSD
public import Papers.arxiv_1411_3488.InverseStableSubordination
public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.Subordinator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Stretched Fractional Subordination (`s(t) = t ^ β * Z ^ (-α)`) and Stretched FPE (Section 3)

Formalization of Section 3 (Eqs. (19)–(30)) of Shi, Yu, Huang, Mao, and Xiao (`arXiv:1411.3488v1`):
- Subordinator $s(t) = t^\beta Z^{-\alpha}$ ($0 < \alpha < 1$, $0 < \beta < 2$), tail
  probability (Eq. (19)), explicit density $g(\tau, t)$ (Eq. (20)), normalization, and reduction
  $g(\tau, t) = h(\tau, t^{\beta/\alpha})$ (Eqs. (21)–(22)).
- Subordinated PDF $W(x, t) = W_1(x, t^{\beta/\alpha})$ (Eq. (23)), temporal chain rule (Eq. (24)),
  the stretched fractional operator $\Phi_t$ (Eq. (28)) backed by
  `MeasureTheory.scaleRiemannLiouvilleIntegral` with scale $t \mapsto t^{\beta/\alpha}$, and the
  stretched time-fractional Fokker–Planck equation $\partial_t W = \Phi_t L_{\mathrm{FP}} W$
  (Eqs. (25)–(27)) plus its reduction at $\beta = \alpha$ and global non-vacuity witness on
  `shiftedFreeParentPDF τ₀`.
- Free-field mean square displacement $\langle x^2 \rangle(t) = \frac{2}{\Gamma(\alpha + 1)}
  t^\beta$ (Eqs. (29)–(30)), derived both directly and from the stretched FPE, together with the
  subdiffusive / normal-diffusive / superdiffusive trichotomy on $0 < \beta < 2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Section 3 Subordinator, PDF, and Time-Rescaling Reduction (Eqs. (19)–(22)) -/

/-- Subordinator $s(t) = t^\beta Z^{-\alpha}$ of Section 3 ($0 < \alpha < 1$, $0 < \beta < 2$). -/
def section3SubordinatorRV (α β t ω : ℝ) : ℝ := powerSubordinatorRV β α t ω

/-- Pointwise equivalence between `section3SubordinatorRV` and `powerSubordinatorRV β α`. -/
theorem section3SubordinatorRV_eq (α β t ω : ℝ) :
    section3SubordinatorRV α β t ω = powerSubordinatorRV β α t ω := by
  rw [section3SubordinatorRV]

/-- Pointwise evaluation of `section3SubordinatorRV`. -/
@[simp]
theorem section3SubordinatorRV_apply (α β t ω : ℝ) :
    section3SubordinatorRV α β t ω = t ^ β * ω ^ (-α) := by
  rw [section3SubordinatorRV, powerSubordinatorRV_apply]

/-- Definitional unfolding of `section3SubordinatorRV`. -/
theorem section3SubordinatorRV_def :
    section3SubordinatorRV = fun α β t ω ↦ powerSubordinatorRV β α t ω :=
  funext fun α ↦ funext fun β ↦ funext fun t ↦ funext (section3SubordinatorRV_eq α β t)

/-- Probability density $g(\tau, t)$ of the Section 3 subordinator $s(t) = t^\beta Z^{-\alpha}$
(Eq. (20)). -/
def section3PDF (α β τ t : ℝ) : ℝ := powerSubordinatorPDF α β α τ t

/-- Pointwise evaluation of `section3PDF`. -/
@[simp]
theorem section3PDF_apply (α β τ t : ℝ) :
    section3PDF α β τ t = powerSubordinatorPDF α β α τ t := by
  rw [section3PDF]

/-- Definitional unfolding of `section3PDF`. -/
theorem section3PDF_def :
    section3PDF = fun α β τ t ↦ powerSubordinatorPDF α β α τ t :=
  funext fun α ↦ funext fun β ↦ funext fun τ ↦ funext (section3PDF_apply α β τ)

/-- Nonnegativity of `section3PDF` for `0 ≤ α`. -/
theorem section3PDF_nonneg {α β τ t : ℝ} (hα : 0 ≤ α) : 0 ≤ section3PDF α β τ t := by
  rw [section3PDF_apply]; exact powerSubordinatorPDF_nonneg hα

/-- Measurability of `τ ↦ section3PDF α β τ t`. -/
@[fun_prop]
theorem measurable_section3PDF_left (α β t : ℝ) : Measurable (fun τ ↦ section3PDF α β τ t) := by
  simpa only [section3PDF_apply] using measurable_powerSubordinatorPDF_left α β α t

/-- Integrability of `τ ↦ section3PDF α β τ t` on `(0, ∞)` for `0 < α`, `0 < t`. -/
theorem integrableOn_section3PDF {α β t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun τ ↦ section3PDF α β τ t) (Ioi 0) := by
  simpa only [section3PDF_apply] using integrableOn_powerSubordinatorPDF (α := α) (a := β) hα ht

/-- Normalization of `section3PDF α β · t` as a probability density on `(0, ∞)`. -/
theorem integral_section3PDF_eq_one {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ τ in Ioi 0, section3PDF α β τ t = 1 := by
  simpa only [section3PDF_apply] using
    integral_powerSubordinatorPDF_eq_one (α := α) (a := β) hα0 hα1 hα0 ht

/-- Tail probability formula for $s(t) = t^\beta Z^{-\alpha}$ (Eq. (19)):
$P(s(t) \le \tau) = \int_{t^{\beta/\alpha}/\tau^{1/\alpha}}^\infty \psi_\alpha(t')\,\mathrm{d}t'$.
-/
theorem posStableMeasure_section3SubordinatorRV_le {α β t τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hτ : 0 < τ) :
    (posStableMeasure α).real {ω | 0 < ω ∧ section3SubordinatorRV α β t ω ≤ τ} =
      ∫ z in Ioi (t ^ (β / α) / τ ^ (1 / α)), posStablePDF α z := by
  simpa only [section3SubordinatorRV_eq] using
    posStableMeasure_powerSubordinatorRV_le (a := β) hα0 hα1 hα0 ht hτ

/-- Explicit formula for `section3PDF α β τ t` on `τ > 0`, `t > 0` (Eq. (20)):
$g(\tau, t) = \frac{1}{\alpha} \frac{t^{\beta/\alpha}}{\tau^{1 + 1/\alpha}}
\psi_\alpha\left(\frac{t^{\beta/\alpha}}{\tau^{1/\alpha}}\right)$. -/
theorem section3PDF_eq_of_pos {α β τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    section3PDF α β τ t =
      (1 / α) * (t ^ (β / α) / τ ^ (1 + 1 / α)) *
        posStablePDF α (t ^ (β / α) / τ ^ (1 / α)) := by
  rw [section3PDF_apply, powerSubordinatorPDF_of_pos hτ ht, one_div]

/-- Cumulative distribution integral of `section3PDF α β · t` on `(0, τ]` (Eqs. (19)–(20)). -/
theorem integral_section3PDF_Ioc_eq_cdf {α β t τ : ℝ} (hα : 0 < α) (ht : 0 < t) (hτ : 0 < τ) :
    ∫ τ' in Ioc 0 τ, section3PDF α β τ' t =
      ∫ z in Ioi (t ^ (β / α) / τ ^ (1 / α)), posStablePDF α z := by
  simpa only [section3PDF_apply] using
    integral_powerSubordinatorPDF_Ioc_eq_cdf (α := α) (a := β) hα ht hτ

/-- Time-rescaling identity linking `section3PDF` and `section2PDF` (Eqs. (21)–(22)):
$g(\tau, t) = h(\tau, t^{\beta/\alpha})$ where $h = \text{section2PDF}\ \alpha$. -/
theorem section3PDF_eq_section2PDF {α β τ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    section3PDF α β τ t = section2PDF α τ (t ^ (β / α)) := by
  rw [section3PDF_apply, section2PDF_apply, powerSubordinatorPDF_eq_diag hα ht]

/-- Specialization of `section3PDF` at $\beta = \alpha$ back to `section2PDF`. -/
theorem section3PDF_self {α τ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    section3PDF α α τ t = section2PDF α τ t := by
  rw [section3PDF_eq_section2PDF hα ht, div_self hα.ne', Real.rpow_one]

/-- Pointwise temporal chain rule for `section3PDF` via `section2PDF`:
$\partial_t g(\tau, t) = \partial_{t_1} h(\tau, t_1) \frac{dt_1}{dt}$ with $t_1 = t^{\beta/\alpha}$.
-/
theorem hasDerivAt_section3PDF {α β τ t : ℝ} (hα : 0 < α) (hτ : 0 < τ) (ht : 0 < t) :
    HasDerivAt (section3PDF α β τ)
      (deriv (section2PDF α τ) (t ^ (β / α)) * ((β / α) * t ^ (β / α - 1))) t := by
  have ht1 : 0 < t ^ (β / α) := Real.rpow_pos_of_pos ht _
  have hc : HasDerivAt (fun s : ℝ ↦ s ^ (β / α)) ((β / α) * t ^ (β / α - 1)) t := by
    simpa using (hasDerivAt_id' t).rpow_const (p := β / α) (Or.inl ht.ne')
  have h2_eq : EqOn (section2PDF α τ) (fun u : ℝ ↦
      (1 / α) * (u / τ ^ (1 + 1 / α)) * posStablePDF α (u / τ ^ (1 / α))) (Ioi 0) :=
    fun u hu ↦ section2PDF_eq_of_pos hα hτ hu
  have h2_diff : DifferentiableAt ℝ (section2PDF α τ) (t ^ (β / α)) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      (h2_eq.eventuallyEq_of_mem (Ioi_mem_nhds ht1))
    have hd_psi := ((contDiff_posStablePDF α).differentiable (by simp))
      (t ^ (β / α) / τ ^ (1 / α))
    exact ((differentiableAt_id.div_const _).const_mul _).mul
      (hd_psi.comp (t ^ (β / α)) (differentiableAt_id.div_const _))
  refine (h2_diff.hasDerivAt.comp t hc).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact section3PDF_eq_section2PDF hα hs

/-- Pointwise derivative equality for `section3PDF` and `section2PDF`. -/
theorem deriv_section3PDF_eq_section2PDF {α β τ t : ℝ} (hα : 0 < α) (hτ : 0 < τ) (ht : 0 < t) :
    deriv (section3PDF α β τ) t =
      deriv (section2PDF α τ) (t ^ (β / α)) * ((β / α) * t ^ (β / α - 1)) :=
  (hasDerivAt_section3PDF hα hτ ht).deriv

/-! ### Part 2: Subordinated PDF and Temporal Chain Rule (Eqs. (23)–(24)) -/

/-- Time-rescaling reduction of the Section 3 subordinated PDF (Eq. (23)):
$W(x, t) = W_1(x, t^{\beta/\alpha})$ for $t > 0$, where $W_1$ uses `section2PDF α`. -/
theorem subordinatedPDF_section3_eq_section2 {α β t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (f : ℝ → ℝ → ℝ) (x : ℝ) :
    subordinatedPDF f (section3PDF α β) x t =
      subordinatedPDF f (section2PDF α) x (t ^ (β / α)) := by
  simp_rw [subordinatedPDF_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
    rw [section3PDF_eq_section2PDF hα ht]

/-- Temporal chain rule for the Section 3 subordinated PDF (Eq. (24)):
$\partial_t W(x, t) = \partial_{t_1} W_1(x, t_1) \cdot \frac{dt_1}{dt}$ ($t_1 = t^{\beta/\alpha}$).
-/
theorem hasDerivAt_subordinatedPDF_section3 {α β t d : ℝ} (hα : 0 < α) (ht : 0 < t)
    {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hd : HasDerivAt (subordinatedPDF f (section2PDF α) x) d (t ^ (β / α))) :
    HasDerivAt (subordinatedPDF f (section3PDF α β) x) (d * ((β / α) * t ^ (β / α - 1))) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ s ^ (β / α)) ((β / α) * t ^ (β / α - 1)) t := by
    simpa using (hasDerivAt_id' t).rpow_const (p := β / α) (Or.inl ht.ne')
  refine (hd.comp t hc).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact subordinatedPDF_section3_eq_section2 hα hs f x

/-- Derivative form of the temporal chain rule for `subordinatedPDF` (Eq. (24)). -/
theorem deriv_subordinatedPDF_section3 {α β t : ℝ} (hα : 0 < α) (ht : 0 < t) {f : ℝ → ℝ → ℝ}
    {x : ℝ} (hd : DifferentiableAt ℝ (subordinatedPDF f (section2PDF α) x) (t ^ (β / α))) :
    deriv (subordinatedPDF f (section3PDF α β) x) t =
      deriv (subordinatedPDF f (section2PDF α) x) (t ^ (β / α)) *
        ((β / α) * t ^ (β / α - 1)) :=
  (hasDerivAt_subordinatedPDF_section3 hα ht hd.hasDerivAt).deriv

/-- Temporal differentiability on `(0, ∞)` of `subordinatedPDF (shiftedFreeParentPDF τ₀)
(section3PDF α β) x`. -/
theorem differentiableOn_subordinated_shiftedFreeParentPDF_section3 {α β τ₀ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hτ₀ : 0 < τ₀) (x : ℝ) :
    DifferentiableOn ℝ (subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α β) x) (Ioi 0) :=
  fun t (ht : 0 < t) ↦
    (hasDerivAt_subordinatedPDF_section3 hα0 ht
      ((differentiableOn_subordinated_shiftedFreeParentPDF_section2 hα0 hα1 hτ₀ x).differentiableAt
        (Ioi_mem_nhds (Real.rpow_pos_of_pos ht _))).hasDerivAt
      ).differentiableAt.differentiableWithinAt

/-! ### Part 3: Stretched Fractional Operator $\Phi_t$ and Stretched FPE (Eqs. (25)–(28)) -/

/-- Scale-Riemann–Liouville fractional integral with scale $g(t) = t^{\beta/\alpha}$ underlying
the stretched fractional operator $\Phi_t$ of Section 3. -/
def stretchedFractionalIntegral (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  scaleRiemannLiouvilleIntegral α 0 (fun s : ℝ ↦ s ^ (β / α)) h t

/-- Pointwise evaluation of `stretchedFractionalIntegral`. -/
@[simp]
theorem stretchedFractionalIntegral_apply (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    stretchedFractionalIntegral α β h t =
      scaleRiemannLiouvilleIntegral α 0 (fun s : ℝ ↦ s ^ (β / α)) h t := by
  rw [stretchedFractionalIntegral]

/-- Definitional unfolding of `stretchedFractionalIntegral`. -/
theorem stretchedFractionalIntegral_def (α β : ℝ) (h : ℝ → ℝ) :
    stretchedFractionalIntegral α β h =
      scaleRiemannLiouvilleIntegral α 0 (fun s : ℝ ↦ s ^ (β / α)) h :=
  funext (stretchedFractionalIntegral_apply α β h)

/-- Stretched fractional operator $\Phi_t$ of Section 3 (Eq. (28)):
$\Phi_t h(t) = \frac{\beta}{\Gamma(\alpha + 1)} \frac{\partial}{\partial t}
\int_0^t t'^{\beta/\alpha - 1} (t^{\beta/\alpha} - t'^{\beta/\alpha})^{\alpha - 1}
h(t')\,\mathrm{d}t'$. -/
def stretchedFractionalOp (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (stretchedFractionalIntegral α β h) t

/-- Pointwise evaluation of `stretchedFractionalOp`. -/
@[simp]
theorem stretchedFractionalOp_apply (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    stretchedFractionalOp α β h t = deriv (stretchedFractionalIntegral α β h) t := by
  rw [stretchedFractionalOp]

/-- Definitional unfolding of `stretchedFractionalOp`. -/
theorem stretchedFractionalOp_def (α β : ℝ) (h : ℝ → ℝ) :
    stretchedFractionalOp α β h = deriv (stretchedFractionalIntegral α β h) :=
  funext (stretchedFractionalOp_apply α β h)

/-- Local congruence of `stretchedFractionalIntegral` on `(0, t)`. -/
theorem stretchedFractionalIntegral_congr {α β t : ℝ} {h₁ h₂ : ℝ → ℝ} (h : EqOn h₁ h₂ (Ioo 0 t)) :
    stretchedFractionalIntegral α β h₁ t = stretchedFractionalIntegral α β h₂ t :=
  scaleRiemannLiouvilleIntegral_congr (eqOn_refl _ _) h

private lemma deriv_rpow_ratio {α β s : ℝ} (hs : 0 < s) :
    deriv (fun u : ℝ ↦ u ^ (β / α)) s = (β / α) * s ^ (β / α - 1) := by
  simpa using ((hasDerivAt_id' s).rpow_const (p := β / α) (Or.inl hs.ne')).deriv

/-- Explicit integral formula matching Eq. (28):
`stretchedFractionalIntegral α β h t` equals
$\frac{\beta}{\Gamma(\alpha + 1)} \int_0^t t'^{\beta/\alpha - 1}
(t^{\beta/\alpha} - t'^{\beta/\alpha})^{\alpha - 1} h(t')\,\mathrm{d}t'$. -/
theorem stretchedFractionalIntegral_eq_integral {α β t : ℝ} (hα : 0 < α) (h : ℝ → ℝ) :
    stretchedFractionalIntegral α β h t =
      (β / Real.Gamma (α + 1)) *
        ∫ t' in Ioo 0 t, t' ^ (β / α - 1) * (t ^ (β / α) - t' ^ (β / α)) ^ (α - 1) * h t' := by
  rw [stretchedFractionalIntegral_apply, scaleRiemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t' ht' ↦ ?_
  rw [smul_eq_mul, deriv_rpow_ratio ht'.1, Real.Gamma_add_one hα.ne']
  field_simp [hα.ne', (Real.Gamma_pos_of_pos hα).ne']

/-- Explicit Eq. (28) representation of `stretchedFractionalOp`:
$\Phi_t h(t) = \frac{\beta}{\Gamma(\alpha + 1)} \frac{\partial}{\partial t}
\int_0^t t'^{\beta/\alpha - 1} (t^{\beta/\alpha} - t'^{\beta/\alpha})^{\alpha - 1}
h(t')\,\mathrm{d}t'$. -/
theorem stretchedFractionalOp_eq_deriv_integral {α β t : ℝ} (hα : 0 < α) (h : ℝ → ℝ) :
    stretchedFractionalOp α β h t =
      deriv (fun u ↦ (β / Real.Gamma (α + 1)) *
        ∫ t' in Ioo 0 u, t' ^ (β / α - 1) * (u ^ (β / α) - t' ^ (β / α)) ^ (α - 1) * h t') t := by
  rw [stretchedFractionalOp_apply]
  congr 1; ext u; exact stretchedFractionalIntegral_eq_integral hα h

private lemma scale_rpow_continuousOn {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (fun s : ℝ ↦ s ^ (β / α)) (Icc 0 t) :=
  continuousOn_id.rpow_const fun _ _ ↦ Or.inr (div_pos hβ hα).le

private lemma scale_rpow_differentiableOn {α β t : ℝ} :
    DifferentiableOn ℝ (fun s : ℝ ↦ s ^ (β / α)) (Ioo 0 t) :=
  DifferentiableOn.rpow_const differentiableOn_id fun _ hs ↦ Or.inl hs.1.ne'

private lemma scale_rpow_deriv_pos {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ s ∈ Ioo (0 : ℝ) t, 0 < deriv (fun u : ℝ ↦ u ^ (β / α)) s := fun s hs ↦ by
  rw [deriv_rpow_ratio hs.1]
  exact mul_pos (div_pos hβ hα) (Real.rpow_pos_of_pos hs.1 _)

/-- Scale-conjugation identity (`ScaleCaputo.scaleRiemannLiouvilleIntegral_comp`) relating
`stretchedFractionalIntegral` to `riemannLiouvilleIntegral` at $t^{\beta/\alpha}$ (Eq. (26)). -/
theorem stretchedFractionalIntegral_eq_riemannLiouvilleIntegral {α β t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ht : 0 ≤ t) {q q₁ : ℝ → ℝ} (hq : EqOn q (fun s ↦ q₁ (s ^ (β / α))) (Ioo 0 t)) :
    stretchedFractionalIntegral α β q t = riemannLiouvilleIntegral α 0 q₁ (t ^ (β / α)) := by
  rw [stretchedFractionalIntegral_congr hq, stretchedFractionalIntegral_apply]
  have hcomp := scaleRiemannLiouvilleIntegral_comp (a := 0) (x := t) (α := α)
    (g := fun s : ℝ ↦ s ^ (β / α)) (F := q₁) ht (scale_rpow_continuousOn hα hβ)
    scale_rpow_differentiableOn (scale_rpow_deriv_pos hα hβ)
  rwa [Real.zero_rpow (div_pos hβ hα).ne'] at hcomp

/-- At $\beta = \alpha$, `stretchedFractionalIntegral α α h t` reduces to
`riemannLiouvilleIntegral α 0 h t`. -/
theorem stretchedFractionalIntegral_self {α : ℝ} (hα : 0 < α) (t : ℝ) (h : ℝ → ℝ) :
    stretchedFractionalIntegral α α h t = riemannLiouvilleIntegral α 0 h t := by
  rw [stretchedFractionalIntegral_apply, ← scaleRiemannLiouvilleIntegral_id α 0 h t]
  exact scaleRiemannLiouvilleIntegral_congr (fun s _ ↦ by
    have : s ^ (α / α) = s := by rw [div_self hα.ne', Real.rpow_one]
    exact this) (eqOn_refl h _)

/-- At $\beta = \alpha$, `stretchedFractionalOp α α h t` reduces to the Section 2 Riemann–Liouville
derivative ${}_0 D_t^{1-\alpha} h(t)$ (line after Eq. (28)). -/
theorem stretchedFractionalOp_self {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (h : ℝ → ℝ) :
    stretchedFractionalOp α α h t = riemannLiouvilleDeriv (1 - α) 0 h t := by
  rw [stretchedFractionalOp_apply, riemannLiouvilleDeriv_def, sub_sub_cancel]
  exact EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s _ ↦
    stretchedFractionalIntegral_self hα s h)

/-- Section 3 stretched time-fractional Fokker–Planck equation (Eqs. (25)–(27)):
from Eq. (25) for $W_1(x, t) = (\text{subordinatedPDF } f (\text{section2PDF } \alpha))(x, t)$,
$W(x, t) = (\text{subordinatedPDF } f (\text{section3PDF } \alpha\ \beta))(x, t)$ satisfies
$\partial_t W(x, t) = \Phi_t L_{\mathrm{FP}} W(x, t)$ for all $t > 0$. -/
theorem fpe_section3 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ}
    (hW₁_diff : DifferentiableOn ℝ (subordinatedPDF f (section2PDF α) x) (Ioi 0))
    (hI₁_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral α 0
      (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x)) (Ioi 0))
    (h_fpe₁ : ∀ u ∈ Ioi (0 : ℝ),
      deriv (subordinatedPDF f (section2PDF α) x) u =
        riemannLiouvilleDeriv (1 - α) 0
          (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x) u) :
    let W₁ := subordinatedPDF f (section2PDF α)
    let W := subordinatedPDF f (section3PDF α β)
    ∀ t ∈ Ioi (0 : ℝ),
      deriv (W x) t =
          deriv (fun u ↦ riemannLiouvilleIntegral α 0
            (fun s ↦ fokkerPlanck1D F (fun y ↦ W₁ y s) x) (u ^ (β / α))) t ∧
        deriv (W x) t =
          stretchedFractionalOp α β (fun s ↦ fokkerPlanck1D F (fun y ↦ W y s) x) t := by
  intro W₁ W t (ht : 0 < t)
  have ht1 : 0 < t ^ (β / α) := Real.rpow_pos_of_pos ht _
  have hq_eq : EqOn (fun s ↦ fokkerPlanck1D F (fun y ↦ W y s) x)
      (fun s ↦ fokkerPlanck1D F (fun y ↦ W₁ y (s ^ (β / α))) x) (Ioi 0) := fun s hs ↦ by
    change fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section3PDF α β) y s) x =
      fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y (s ^ (β / α))) x
    congr 1; ext y; exact subordinatedPDF_section3_eq_section2 hα hs f y
  have hI_eq : stretchedFractionalIntegral α β (fun s ↦ fokkerPlanck1D F (fun y ↦ W y s) x) =ᶠ[𝓝 t]
      fun u ↦ riemannLiouvilleIntegral α 0
        (fun s ↦ fokkerPlanck1D F (fun y ↦ W₁ y s) x) (u ^ (β / α)) := by
    filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    exact stretchedFractionalIntegral_eq_riemannLiouvilleIntegral hα hβ hu.le
      (hq_eq.mono Ioo_subset_Ioi_self)
  have h_pow : HasDerivAt (fun u : ℝ ↦ u ^ (β / α)) ((β / α) * t ^ (β / α - 1)) t := by
    simpa using (hasDerivAt_id' t).rpow_const (p := β / α) (Or.inl ht.ne')
  have hI_d := (hI₁_diff.differentiableAt (Ioi_mem_nhds ht1)).hasDerivAt
  have h_chain_I : deriv (fun u ↦ riemannLiouvilleIntegral α 0
      (fun s ↦ fokkerPlanck1D F (fun y ↦ W₁ y s) x) (u ^ (β / α))) t =
      deriv (riemannLiouvilleIntegral α 0 (fun s ↦ fokkerPlanck1D F (fun y ↦ W₁ y s) x))
        (t ^ (β / α)) * ((β / α) * t ^ (β / α - 1)) := by
    simpa only [Function.comp_def] using (hI_d.comp t h_pow).deriv
  have hW_deriv : deriv (W x) t =
      deriv (W₁ x) (t ^ (β / α)) * ((β / α) * t ^ (β / α - 1)) :=
    deriv_subordinatedPDF_section3 hα ht (hW₁_diff.differentiableAt (Ioi_mem_nhds ht1))
  have h_eq26 : deriv (W x) t =
      deriv (fun u ↦ riemannLiouvilleIntegral α 0
        (fun s ↦ fokkerPlanck1D F (fun y ↦ W₁ y s) x) (u ^ (β / α))) t := by
    rw [hW_deriv, h_fpe₁ (t ^ (β / α)) ht1, riemannLiouvilleDeriv_def, sub_sub_cancel, ← h_chain_I]
  refine ⟨h_eq26, h_eq26.trans ?_⟩
  rw [stretchedFractionalOp_apply]
  exact hI_eq.deriv_eq.symm

/-- Non-vacuity witness for `fpe_section3` on the global smooth parent density
`shiftedFreeParentPDF τ₀` (`τ₀ > 0`) in a free force field (`F = 0`), valid for all
`0 < α < 1`, `0 < β`, `x : ℝ`, and `t > 0`. -/
theorem fpe_section3_shiftedFreeParentPDF {α β τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ₀ : 0 < τ₀) (x : ℝ) :
    let W := subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α β)
    ∀ t ∈ Ioi (0 : ℝ),
      deriv (W x) t =
        stretchedFractionalOp α β (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W y s) x) t := fun t ht ↦
  (fpe_section3 hα0 hβ
    (differentiableOn_subordinated_shiftedFreeParentPDF_section2 hα0 hα1 hτ₀ x)
    (differentiableOn_riemannLiouvilleIntegral_shiftedFreeParentPDF_section2 hα0 hα1 hτ₀ x)
    (fpe_section2_shiftedFreeParentPDF hα0 hα1 hτ₀ x) t ht).2

/-- At $\beta = \alpha$, the Section 3 stretched FPE on `shiftedFreeParentPDF τ₀` reduces back to
the Section 2 time-fractional FPE (Eq. (16)). -/
theorem fpe_section3_self_eq_section2 {α τ₀ : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) (_hτ₀ : 0 < τ₀)
    (x : ℝ) :
    let W₂ := subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)
    let W₃ := subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α α)
    ∀ t ∈ Ioi (0 : ℝ),
      W₃ x t = W₂ x t ∧
        stretchedFractionalOp α α (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W₃ y s) x) t =
          riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W₂ y s) x) t := by
  intro W₂ W₃ t ht
  have hW_eq : ∀ y : ℝ, ∀ s ∈ Ioi (0 : ℝ), W₃ y s = W₂ y s := fun y s hs ↦ by
    change subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α α) y s =
      subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α) y s
    exact subordinatedPDF_congr_right fun τ _ ↦ section3PDF_self hα0 hs
  refine ⟨hW_eq x t ht, ?_⟩
  rw [stretchedFractionalOp_self hα0 ht, riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
    sub_sub_cancel]
  refine EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u _ ↦ ?_)
  exact riemannLiouvilleIntegral_congr (fun s hs ↦ by
    congr 1; ext y; exact hW_eq y s hs.1)

/-! ### Part 4: Free-Field Mean Square Displacement and Diffusive Regimes (Eqs. (29)–(30)) -/

/-- Integrability of $x \mapsto x^2 W(x, t)$ for `subordinatedPDF freeParentPDF (section3PDF α β)`.
-/
theorem integrable_sq_mul_subordinated_freeParentPDF_section3 {α β t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ x ^ 2 * subordinatedPDF freeParentPDF (section3PDF α β) x t) :=
  integrable_sq_mul_subordinated_freeParentPDF (fun _ _ ↦ section3PDF_nonneg hα0.le) (by
    simpa only [section3PDF_def] using integrableOn_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht)

/-- Direct evaluation of the Section 3 free-field mean square displacement (Eq. (30)):
$\langle x^2 \rangle(t) = \frac{2}{\Gamma(\alpha + 1)} t^\beta$. -/
theorem msd_subordinated_freeParentPDF_section3 {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    msd (subordinatedPDF freeParentPDF (section3PDF α β)) t = (2 / Real.Gamma (α + 1)) * t ^ β := by
  have hint : IntegrableOn (fun τ ↦ τ * section3PDF α β τ t) (Ioi 0) := by
    simpa only [section3PDF_def] using integrableOn_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht
  rw [msd_subordinated_freeParentPDF (fun _ _ ↦ section3PDF_nonneg hα0.le) hint]
  have hid : ∫ τ in Ioi (0 : ℝ), τ * section3PDF α β τ t =
      t ^ β * (Real.Gamma (α / α) / (α * Real.Gamma α)) := by
    simpa only [section3PDF_def] using integral_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht
  rw [hid, div_self hα0.ne', Real.Gamma_one, Real.Gamma_add_one hα0.ne']; ring

/-- Substitution step in Eq. (29):
$\int_0^t t'^{\beta/\alpha - 1} (t^{\beta/\alpha} - t'^{\beta/\alpha})^{\alpha - 1}\,\mathrm{d}t'
= \int_0^{t^{\beta/\alpha}} \frac{\alpha}{\beta} (t^{\beta/\alpha} - s)^{\alpha - 1}\,\mathrm{d}s
= \frac{t^\beta}{\beta}$. -/
theorem integral_stretched_beta_eq {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    (∫ t' in Ioo 0 t, t' ^ (β / α - 1) * (t ^ (β / α) - t' ^ (β / α)) ^ (α - 1) =
        ∫ s in Ioo 0 (t ^ (β / α)), (α / β) * (t ^ (β / α) - s) ^ (α - 1)) ∧
      ∫ s in Ioo 0 (t ^ (β / α)), (α / β) * (t ^ (β / α) - s) ^ (α - 1) = t ^ β / β := by
  have hmono : StrictMonoOn (fun u : ℝ ↦ u ^ (β / α)) (Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t) (scale_rpow_continuousOn hα hβ) (by
      rw [interior_Icc]; exact scale_rpow_deriv_pos hα hβ)
  have himg : (fun u : ℝ ↦ u ^ (β / α)) '' Ioo 0 t = Ioo 0 (t ^ (β / α)) := by
    simpa [Real.zero_rpow (div_pos hβ hα).ne'] using
      (scale_rpow_continuousOn hα hβ).image_Ioo_of_strictMonoOn ht.le hmono
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f := fun u : ℝ ↦ u ^ (β / α)) (f' := fun u : ℝ ↦ (β / α) * u ^ (β / α - 1))
    (fun u hu ↦ (((hasDerivAt_id' u).rpow_const (p := β / α)
      (Or.inl hu.1.ne')).congr_deriv (by ring)).hasDerivWithinAt)
    (hmono.mono Ioo_subset_Icc_self).injOn
    (fun s : ℝ ↦ (α / β) * (t ^ (β / α) - s) ^ (α - 1))
  rw [himg] at hsub
  have h_step1 : ∫ s in Ioo 0 (t ^ (β / α)), (α / β) * (t ^ (β / α) - s) ^ (α - 1) =
      ∫ t' in Ioo 0 t, t' ^ (β / α - 1) * (t ^ (β / α) - t' ^ (β / α)) ^ (α - 1) := by
    refine hsub.trans (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_)
    rw [smul_eq_mul, abs_of_pos (mul_pos (div_pos hβ hα) (Real.rpow_pos_of_pos hu.1 _))]
    field_simp [hα.ne', hβ.ne']
  have h_step2 : ∫ s in Ioo 0 (t ^ (β / α)), (α / β) * (t ^ (β / α) - s) ^ (α - 1) =
      t ^ β / β := by
    have hrl := riemannLiouvilleIntegral_const (a := (0 : ℝ)) (x := t ^ (β / α))
      (hα := hα) (Real.rpow_pos_of_pos ht _).le (1 : ℝ)
    rw [riemannLiouvilleIntegral_def, sub_zero, smul_eq_mul, mul_one,
      ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hα.ne', Real.Gamma_add_one hα.ne'] at hrl
    have hcongr : ∫ s in Ioo 0 (t ^ (β / α)), (α / β) * (t ^ (β / α) - s) ^ (α - 1) =
        ((α / β) * Real.Gamma α) *
          ∫ s in Ioo 0 (t ^ (β / α)), (t ^ (β / α) - s) ^ (α - 1) / Real.Gamma α := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        field_simp [(Real.Gamma_pos_of_pos hα).ne']
    rw [hcongr]
    have hrl' : ∫ s in Ioo 0 (t ^ (β / α)), (t ^ (β / α) - s) ^ (α - 1) / Real.Gamma α =
        t ^ β / (α * Real.Gamma α) := by
      simpa [smul_eq_mul] using hrl
    rw [hrl']
    field_simp [hα.ne', hβ.ne', (Real.Gamma_pos_of_pos hα).ne']
  exact ⟨h_step1.symm, h_step2⟩

/-- Evaluation of `stretchedFractionalIntegral` on a constant function for `t ≥ 0`. -/
theorem stretchedFractionalIntegral_const {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t)
    (c : ℝ) :
    stretchedFractionalIntegral α β (fun _ ↦ c) t = (c / Real.Gamma (α + 1)) * t ^ β := by
  rw [stretchedFractionalIntegral_eq_riemannLiouvilleIntegral hα hβ ht (q₁ := fun _ ↦ c)
      (fun _ _ ↦ rfl),
    riemannLiouvilleIntegral_const hα (Real.rpow_nonneg ht _) c, sub_zero, smul_eq_mul,
    ← Real.rpow_mul ht, div_mul_cancel₀ _ hα.ne']
  ring

/-- Action of $\Phi_t$ on a constant function (Eq. (29)):
$\Phi_t(c)(t) = \frac{c\beta}{\Gamma(\alpha + 1)} t^{\beta - 1}$ for $t > 0$. -/
theorem stretchedFractionalOp_const {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) (c : ℝ) :
    stretchedFractionalOp α β (fun _ ↦ c) t = (c * β / Real.Gamma (α + 1)) * t ^ (β - 1) := by
  have hev : stretchedFractionalIntegral α β (fun _ ↦ c) =ᶠ[𝓝 t]
      fun u ↦ (c / Real.Gamma (α + 1)) * u ^ β :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦
      stretchedFractionalIntegral_const hα hβ hu.le c
  have hd : HasDerivAt (fun u : ℝ ↦ (c / Real.Gamma (α + 1)) * u ^ β)
      ((c * β / Real.Gamma (α + 1)) * t ^ (β - 1)) t := by
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul
      (c / Real.Gamma (α + 1))).congr_deriv ?_)
    ring
  rw [stretchedFractionalOp_apply, (hd.congr_of_eventuallyEq hev).deriv]

/-- Derivative identity in the FPE-based MSD derivation (Eq. (29)):
`deriv (msd W) t = (2 * β / Real.Gamma (α + 1)) * t ^ (β - 1)`. -/
theorem deriv_msd_of_fpe_section3 {α β t : ℝ} {W : ℝ → ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) (h_fpe : deriv (msd W) t = stretchedFractionalOp α β (fun _ ↦ (2 : ℝ)) t) :
    deriv (msd W) t = (2 * β / Real.Gamma (α + 1)) * t ^ (β - 1) := by
  rw [h_fpe, stretchedFractionalOp_const hα hβ ht 2]

/-- Derivation of the Section 3 free-field MSD (Eq. (30)) from the stretched time-fractional FPE
$\partial_t \langle x^2 \rangle(t) = \Phi_t(2)$ with initial condition
$\langle x^2 \rangle(0^+) = 0$. -/
theorem msd_of_fpe_section3 {α β : ℝ} {W : ℝ → ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h_diff : DifferentiableOn ℝ (msd W) (Ioi 0))
    (h_fpe : ∀ t ∈ Ioi (0 : ℝ), deriv (msd W) t = stretchedFractionalOp α β (fun _ ↦ (2 : ℝ)) t)
    (h_tend : Tendsto (msd W) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioi (0 : ℝ), msd W t = (2 / Real.Gamma (α + 1)) * t ^ β := by
  intro t (ht : 0 < t)
  have hderiv (s : ℝ) (hs : 0 < s) :
      deriv (msd W) s = (2 * β / Real.Gamma (α + 1)) * s ^ (β - 1) :=
    deriv_msd_of_fpe_section3 hα hβ hs (h_fpe s hs)
  have hlim_eps : Tendsto (fun ε : ℝ ↦ msd W ε + (2 / Real.Gamma (α + 1)) * (t ^ β - ε ^ β))
      (𝓝[>] 0) (𝓝 ((2 / Real.Gamma (α + 1)) * t ^ β)) := by
    have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ β) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hβ.ne'] using
        (continuousAt_id.rpow_const (Or.inr hβ.le)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [zero_add, sub_zero] using
      h_tend.add ((tendsto_const_nhds.sub hrpow).const_mul (2 / Real.Gamma (α + 1)))
  have hev : (fun ε : ℝ ↦ msd W ε + (2 / Real.Gamma (α + 1)) * (t ^ β - ε ^ β)) =ᶠ[𝓝[>] 0]
      fun _ ↦ msd W t := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
    have hint_d : IntervalIntegrable (deriv (msd W)) volume ε t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεt.le]
      have hir := ((intervalIntegral.intervalIntegrable_rpow' (a := ε) (b := t)
        (by linarith : -1 < β - 1)).const_mul (2 * β / Real.Gamma (α + 1)))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεt.le] at hir
      exact hir.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [hderiv s (hε0.trans hs.1)])
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := ε) (b := t) (f := msd W)
      (fun s hs ↦ h_diff.differentiableAt (Ioi_mem_nhds (by
        rw [uIcc_of_le hεt.le] at hs; linarith [hs.1]))) hint_d
    have hrpow_int : ∫ s in ε..t, (2 * β / Real.Gamma (α + 1)) * s ^ (β - 1) =
        (2 / Real.Gamma (α + 1)) * (t ^ β - ε ^ β) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)), sub_add_cancel]
      field_simp [hβ.ne', (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne']
    have heq_int : ∫ s in ε..t, deriv (msd W) s =
        ∫ s in ε..t, (2 * β / Real.Gamma (α + 1)) * s ^ (β - 1) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hεt.le] at hs; exact hderiv s (by linarith [hs.1])
    rw [heq_int, hrpow_int] at hftc
    linarith
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim_eps

/-- Exact MSD of the Section 3 subordinated shifted free-field parent process (`τ₀ > 0`):
$\mathrm{msd}(W)(t) = 2\tau_0 + \frac{2}{\Gamma(\alpha + 1)} t^\beta$. -/
theorem msd_subordinated_shiftedFreeParentPDF_section3 {α β τ₀ t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hτ₀ : 0 < τ₀) (ht : 0 < t) :
    msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α β)) t =
      2 * τ₀ + (2 / Real.Gamma (α + 1)) * t ^ β := by
  have ht1 : 0 < t ^ (β / α) := Real.rpow_pos_of_pos ht _
  have hmsd_eq : msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α β)) t =
      msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)) (t ^ (β / α)) := by
    simp_rw [msd_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [subordinatedPDF_section3_eq_section2 hα0 ht])
  rw [hmsd_eq, msd_subordinated_shiftedFreeParentPDF_section2 hα0 hα1 hτ₀ ht1,
    ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hα0.ne']

/-- Derivative consistency of the MSD for `shiftedFreeParentPDF τ₀` with the stretched fractional
FPE rate $\Phi_t(2)$. -/
theorem deriv_msd_subordinated_shiftedFreeParentPDF_section3 {α β τ₀ t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀) (ht : 0 < t) :
    deriv (msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α β))) t =
      stretchedFractionalOp α β (fun _ ↦ (2 : ℝ)) t := by
  have hev : msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section3PDF α β)) =ᶠ[𝓝 t]
      fun s ↦ 2 * τ₀ + (2 / Real.Gamma (α + 1)) * s ^ β :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      msd_subordinated_shiftedFreeParentPDF_section3 hα0 hα1 hτ₀ hs
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * τ₀ + (2 / Real.Gamma (α + 1)) * s ^ β)
      ((2 * β / Real.Gamma (α + 1)) * t ^ (β - 1)) t := by
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul
      (2 / Real.Gamma (α + 1))).const_add (2 * τ₀)).congr_deriv ?_
    ring
  rw [(hd.congr_of_eventuallyEq hev).deriv, stretchedFractionalOp_const hα0 hβ ht 2]

/-- Diffusive regime trichotomy for the Section 3 subordinated process ($0 < \alpha < 1$,
$0 < \beta < 2$): subdiffusive for $0 < \beta < 1$, normal diffusive for $\beta = 1$, and
superdiffusive for $1 < \beta < 2$. -/
theorem section3_diffusiveRegime {β : ℝ} :
    (0 < β → β < 1 → diffusiveRegimeOfExponent β = .subdiffusive) ∧
      (β = 1 → diffusiveRegimeOfExponent β = .normalDiffusive) ∧
      (1 < β → β < 2 → diffusiveRegimeOfExponent β = .superdiffusive) :=
  ⟨fun _ h1 ↦ (diffusiveRegimeOfExponent_eq_subdiffusive_iff β).mpr h1,
    fun h1 ↦ (diffusiveRegimeOfExponent_eq_normalDiffusive_iff β).mpr h1,
    fun h1 _ ↦ (diffusiveRegimeOfExponent_eq_superdiffusive_iff β).mpr h1⟩

end Papers.arxiv_1411_3488
