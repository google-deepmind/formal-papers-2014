module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Positive Green's
   functions for some fractional-order boundary value problems", arXiv:1411.5616v1,
   https://arxiv.org/abs/1411.5616. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_5616.ConformableCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Four Iterated Fractional Derivatives: Cantilever Beam BVP

Formalizes the first half of Section 4 of Douglas R. Anderson, "Positive Green's functions for some
fractional-order boundary value problems" (`arXiv:1411.5616v1`), covering the four-term iterated
conformable cantilever beam boundary value problem on $[0, 1]$ under standard Lean axioms.

## Main declarations

* `cantileverGreen`, `continuousOn_cantileverGreen`, `cantileverGreen_symm_iff`:
  the four-parameter fractional cantilever Green's kernel, its boundary vanishing, joint
  continuity on $[0, 1]^2$, and symmetry iff $\gamma = \alpha$.
* `IsCantileverBVPSolution`, `IsCantileverGreensFunction`, `cantileverGreenOp`,
  `isCantileverBVPSolution_cantileverGreenOp`, `isCantileverBVPSolution_iff_eqOn_cantileverGreenOp`,
  `isCantileverGreensFunction_cantileverGreen`, `isCantileverGreensFunction_iff_eqOn`:
  Theorem 4.1 (solution representation, uniqueness, and kernel characterization for the
  fractional cantilever BVP).
* `cantileverGreen_mono_left_Icc`, `cantileverGreen_bounds_Icc`, `cantileverGreen_pos_of_mem_Ioc`:
  Theorem 4.2 ($0 \le G(t, s) \le G(1, s)$ on $[0, 1]^2$ and strict positivity on $(0, 1]^2$).

## Source correspondence

* `main.tex` (`arXiv:1411.5616v1`), Section 4:
  * Eqs. (4.1)–(4.4), Theorem 4.1: `cantileverGreen`, `IsCantileverBVPSolution`,
    `IsCantileverGreensFunction`, `cantileverGreenOp`,
    `isCantileverBVPSolution_cantileverGreenOp`,
    `isCantileverBVPSolution_iff_eqOn_cantileverGreenOp`,
    `isCantileverGreensFunction_cantileverGreen`, `isCantileverGreensFunction_iff_eqOn`,
    `cantileverGreen_symm_iff`.
  * Eq. (4.5), Theorem 4.2: `cantileverGreen_mono_left_Icc`, `cantileverGreen_bounds_Icc`,
    `cantileverGreen_pos_of_mem_Ioc`.
-/

@[expose] public section

namespace Papers.arxiv_1411_5616

open Filter Set
open scoped Topology

/-! ### 0. Shared Weighted-Integral and Conformable Helpers -/

/-- Split a weighted integral over `[0, 1]` at `t ∈ [0, 1]`. -/
theorem integral_mul_rpow_split {K h : ℝ → ℝ} {ν t : ℝ} (hν : 0 < ν)
    (hK : ContinuousOn K (Set.Icc 0 1)) (hh : ContinuousOn h (Set.Icc 0 1))
    (ht : t ∈ Set.Icc 0 1) :
    (∫ s in (0 : ℝ)..1, K s * h s * s ^ (ν - 1)) =
      (∫ s in (0 : ℝ)..t, K s * h s * s ^ (ν - 1)) +
        ∫ s in t..1, K s * h s * s ^ (ν - 1) := by
  have hKh : ContinuousOn (fun s ↦ K s * h s) (Set.Icc 0 1) := hK.mul hh
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hi₁ : IntervalIntegrable (fun s ↦ K s * h s * s ^ (ν - 1)) MeasureTheory.volume 0 t :=
    intervalIntegrable_mul_rpow_sub_one hν hKh h01 ht
  have hi₂ : IntervalIntegrable (fun s ↦ K s * h s * s ^ (ν - 1)) MeasureTheory.volume t 1 :=
    intervalIntegrable_mul_rpow_sub_one hν hKh ht h11
  exact (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm

/-- Absorb a factor `c * s ^ p` into the conformable weight `s ^ (ν - 1)`. -/
theorem integral_rpow_mul_split_right {c : ℝ} {q : ℝ → ℝ} {p ν a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    (∫ s in a..b, (c * s ^ p) * q s * s ^ (ν - 1)) =
      c * ∫ s in a..b, q s * s ^ (p + ν - 1) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ≠ (0 : ℝ) :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hae] with s hs hmem
  by_cases hpos : 0 < s
  · have hr : s ^ p * s ^ (ν - 1) = s ^ (p + ν - 1) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    calc
      c * s ^ p * q s * s ^ (ν - 1) = c * (q s * (s ^ p * s ^ (ν - 1))) := by ring
      _ = c * (q s * s ^ (p + ν - 1)) := by rw [hr]
  · have hneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hs
    have hIcc : s ∈ Set.Icc 0 1 :=
      Set.ordConnected_Icc.uIcc_subset ha hb (Set.uIoc_subset_uIcc hmem)
    exact False.elim (not_lt_of_ge hIcc.1 hneg)

/-- Conformable product-rule derivative for `u ↦ c * u ^ p * ∫ s in a..u, q s * s ^ (ν - 1)` on
`Set.Ioc 0 1`. -/
theorem hasConformableDerivIccAt_mul_integral_left_Ioc {α ν a c p t : ℝ} {q : ℝ → ℝ}
    (hν : 0 < ν) (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α
      (fun u ↦ c * u ^ p * ∫ s in a..u, q s * s ^ (ν - 1))
      (c * p * t ^ (p - α) * (∫ s in a..t, q s * s ^ (ν - 1)) +
        c * q t * t ^ (p + ν - α)) t := by
  have hf := (hasConformableDerivIccAt_rpow_of_mem_Ioc α p ht).const_mul c
  have hg := hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc
    (α := α) hν hq ha ht
  have hmul := hf.mul_of_mem_Ioc ht hg
  have hval : c * t ^ p * (q t * t ^ (ν - α)) = c * q t * t ^ (p + ν - α) := by
    have hp : t ^ p * t ^ (ν - α) = t ^ (p + ν - α) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    calc
      c * t ^ p * (q t * t ^ (ν - α)) = c * q t * (t ^ p * t ^ (ν - α)) := by ring
      _ = c * q t * t ^ (p + ν - α) := by rw [hp]
  convert hmul using 1
  rw [hval]; ring

private theorem hasConformableDerivIccAt_mul_integral_right_Ioc {α ν b c p t : ℝ} {q : ℝ → ℝ}
    (hν : 0 < ν) (hq : ContinuousOn q (Set.Icc 0 1)) (hb : b ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α
      (fun u ↦ c * u ^ p * ∫ s in u..b, q s * s ^ (ν - 1))
      (c * p * t ^ (p - α) * (∫ s in t..b, q s * s ^ (ν - 1)) -
        c * q t * t ^ (p + ν - α)) t := by
  have hsymm : (fun u ↦ c * u ^ p * ∫ s in u..b, q s * s ^ (ν - 1)) =
      fun u ↦ -(c * u ^ p * ∫ s in b..u, q s * s ^ (ν - 1)) := by
    ext u; rw [intervalIntegral.integral_symm b u]; ring
  rw [hsymm]
  have hd := (hasConformableDerivIccAt_mul_integral_left_Ioc (α := α) (c := c) (p := p)
    hν hq hb ht).neg
  convert hd using 1
  rw [intervalIntegral.integral_symm b t]; ring

/-- Multiplicativity `x ^ a * x ^ c = x ^ (a + c)` for nonnegative `x` and nonzero exponents. -/
theorem rpow_mul_rpow_of_nonneg {x a c : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0) (hac : a + c ≠ 0) :
    x ^ a * x ^ c = x ^ (a + c) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow ha, Real.zero_rpow hac]
  · rw [← Real.rpow_add hpos]

/-- Interval integrability of `(c * s ^ p) * h s * s ^ (ν - 1)` on `[a, b] ⊆ [0, 1]`. -/
theorem intervalIntegrable_const_rpow_mul {c p ν a b : ℝ} {h : ℝ → ℝ}
    (hp : 0 ≤ p) (hν : 0 < ν) (hh : ContinuousOn h (Set.Icc 0 1))
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun s ↦ (c * s ^ p) * h s * s ^ (ν - 1)) MeasureTheory.volume a b :=
  intervalIntegrable_mul_rpow_sub_one hν
    ((continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp).continuousOn).mul hh)
    ha hb

private theorem tendsto_rpow_zero_right {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousAt
  simpa [Real.zero_rpow hp.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private def IsFourIteratedODE (α β γ δ : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
    ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1,
      ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
    ContinuousOn
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1,
      HasConformableDerivIccAt δ
        (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t)

private theorem isFourIteratedODE_congr_of_eqOn {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1)) (hx : Set.EqOn x₁ x₂ (Set.Icc 0 1))
    (hsol : IsFourIteratedODE α β γ δ h₁ x₁) :
    IsFourIteratedODE α β γ δ h₂ x₂ ∧
      Set.EqOn (conformableDerivIcc α x₁) (conformableDerivIcc α x₂) (Set.Icc 0 1) ∧
      Set.EqOn (conformableDerivIcc β (conformableDerivIcc α x₁))
        (conformableDerivIcc β (conformableDerivIcc α x₂)) (Set.Icc 0 1) ∧
      Set.EqOn (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)))
        (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂)))
        (Set.Icc 0 1) := by
  rcases hsol with ⟨hcx, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄⟩
  have heq₁ : Set.EqOn (conformableDerivIcc α x₁) (conformableDerivIcc α x₂) (Set.Icc 0 1) :=
    fun t ht ↦ conformableDerivIcc_congr_of_eqOn hx ht
  have heq₂ : Set.EqOn (conformableDerivIcc β (conformableDerivIcc α x₁))
      (conformableDerivIcc β (conformableDerivIcc α x₂)) (Set.Icc 0 1) :=
    fun t ht ↦ conformableDerivIcc_congr_of_eqOn heq₁ ht
  have heq₃ : Set.EqOn
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)))
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂))) (Set.Icc 0 1) :=
    fun t ht ↦ conformableDerivIcc_congr_of_eqOn heq₂ ht
  refine ⟨⟨hcx.congr fun t ht ↦ (hx ht).symm,
    fun t ht ↦ ⟨_, (hd₁ t ht).hasConformableDerivIccAt.congr_of_eqOn hx ht⟩,
    hcd₁.congr fun t ht ↦ (heq₁ ht).symm,
    fun t ht ↦ ⟨_, (hd₂ t ht).hasConformableDerivIccAt.congr_of_eqOn heq₁ ht⟩,
    hcd₂.congr fun t ht ↦ (heq₂ ht).symm,
    fun t ht ↦ ⟨_, (hd₃ t ht).hasConformableDerivIccAt.congr_of_eqOn heq₂ ht⟩,
    hcd₃.congr fun t ht ↦ (heq₃ ht).symm,
    fun t ht ↦ by rw [← hh ht]; exact (hd₄ t ht).congr_of_eqOn heq₃ ht⟩, heq₁, heq₂, heq₃⟩

private theorem isFourIteratedODE_sub {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hs₁ : IsFourIteratedODE α β γ δ h₁ x₁) (hs₂ : IsFourIteratedODE α β γ δ h₂ x₂) :
    IsFourIteratedODE α β γ δ (fun t ↦ h₁ t - h₂ t) (fun t ↦ x₁ t - x₂ t) ∧
      Set.EqOn (fun t ↦ conformableDerivIcc α x₁ t - conformableDerivIcc α x₂ t)
        (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)) (Set.Icc 0 1) ∧
      Set.EqOn
        (fun t ↦ conformableDerivIcc β (conformableDerivIcc α x₁) t -
          conformableDerivIcc β (conformableDerivIcc α x₂) t)
        (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))) (Set.Icc 0 1) ∧
      Set.EqOn
        (fun t ↦ conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)) t -
          conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂)) t)
        (conformableDerivIcc γ
          (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))))
        (Set.Icc 0 1) := by
  rcases hs₁ with ⟨cx₁, d1₁, cd1₁, d2₁, cd2₁, d3₁, cd3₁, d4₁⟩
  rcases hs₂ with ⟨cx₂, d1₂, cd1₂, d2₂, cd2₂, d3₂, cd3₂, d4₂⟩
  have heq₁ : Set.EqOn (fun t ↦ conformableDerivIcc α x₁ t - conformableDerivIcc α x₂ t)
      (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)) (Set.Icc 0 1) := fun t ht ↦
    (conformableDerivIcc_sub ht (d1₁ t ht) (d1₂ t ht)).symm
  have hd₂ : ∀ t ∈ Set.Icc 0 1,
      HasConformableDerivIccAt β (conformableDerivIcc α (fun u ↦ x₁ u - x₂ u))
        (conformableDerivIcc β (conformableDerivIcc α x₁) t -
          conformableDerivIcc β (conformableDerivIcc α x₂) t) t := fun t ht ↦
    ((d2₁ t ht).hasConformableDerivIccAt.sub
      (d2₂ t ht).hasConformableDerivIccAt).congr_of_eqOn heq₁ ht
  have heq₂ : Set.EqOn
      (fun t ↦ conformableDerivIcc β (conformableDerivIcc α x₁) t -
        conformableDerivIcc β (conformableDerivIcc α x₂) t)
      (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))) (Set.Icc 0 1) :=
    fun t ht ↦ (hd₂ t ht).conformableDerivIcc ht |>.symm
  have hd₃ : ∀ t ∈ Set.Icc 0 1,
      HasConformableDerivIccAt γ
        (conformableDerivIcc β (conformableDerivIcc α (fun u ↦ x₁ u - x₂ u)))
        (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)) t -
          conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂)) t) t :=
    fun t ht ↦ ((d3₁ t ht).hasConformableDerivIccAt.sub
      (d3₂ t ht).hasConformableDerivIccAt).congr_of_eqOn heq₂ ht
  have heq₃ : Set.EqOn
      (fun t ↦ conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)) t -
        conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂)) t)
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))))
      (Set.Icc 0 1) := fun t ht ↦ (hd₃ t ht).conformableDerivIcc ht |>.symm
  refine ⟨⟨cx₁.sub cx₂,
    fun t ht ↦ ((d1₁ t ht).hasConformableDerivIccAt.sub
      (d1₂ t ht).hasConformableDerivIccAt).conformableDiffIccAt,
    (cd1₁.sub cd1₂).congr fun t ht ↦ (heq₁ ht).symm,
    fun t ht ↦ (hd₂ t ht).conformableDiffIccAt,
    (cd2₁.sub cd2₂).congr fun t ht ↦ (heq₂ ht).symm,
    fun t ht ↦ (hd₃ t ht).conformableDiffIccAt,
    (cd3₁.sub cd3₂).congr fun t ht ↦ (heq₃ ht).symm,
    fun t ht ↦ ((d4₁ t ht).sub (d4₂ t ht)).congr_of_eqOn heq₃ ht⟩, heq₁, heq₂, heq₃⟩

/-- Gluing lemma for joint continuity of triangular kernels on `[0, 1]^2`. -/
theorem continuousOn_triangle_kernel {K : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ × ℝ → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hle : ∀ t s, t ∈ Set.Icc 0 1 → t ≤ s → K t s = F₁ (t, s))
    (hge : ∀ t s, t ∈ Set.Icc 0 1 → s ≤ t → K t s = F₂ (t, s)) :
    ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  let S₁ : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  let S₂ : Set (ℝ × ℝ) := S ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS : IsClosed S := isClosed_Icc.prod isClosed_Icc
  have hcov : S = S₁ ∪ S₂ := by
    ext ⟨t, s⟩; simp only [S, S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ (le_total t s).imp (fun hts ↦ ⟨h, hts⟩) (fun hst ↦ ⟨h, hst⟩),
      fun h ↦ h.elim And.left And.left⟩
  change ContinuousOn (Function.uncurry K) S
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (hS.inter (isClosed_le continuous_fst continuous_snd))
    (hS.inter (isClosed_le continuous_snd continuous_fst))
  · exact hF₁.continuousOn.congr fun ⟨t, s⟩ ⟨⟨ht, _⟩, hts⟩ ↦ hle t s ht hts
  · exact hF₂.continuousOn.congr fun ⟨t, s⟩ ⟨⟨ht, _⟩, hst⟩ ↦ hge t s ht hst

private theorem conformableDeriv_eq_conformableDerivIcc_on_Ioo (ν : ℝ) {f₁ f₂ : ℝ → ℝ}
    (heq : Set.EqOn f₁ f₂ (Set.Ioo 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    conformableDeriv ν f₁ t = conformableDerivIcc ν f₂ t := by
  have hev : f₁ =ᶠ[𝓝 t] f₂ := Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq
  rw [conformableDeriv_congr_of_eventuallyEq hev ht.1,
    ← conformableDerivIcc_eq_conformableDeriv ν f₂ ht]

/-- Agreement of `conformableDeriv` with `conformableDerivIcc` across four iterated orders on
`Set.Ioo 0 1`. -/
theorem conformableDeriv_four_on_Ioo (α β γ δ : ℝ) (x : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    conformableDeriv α x t = conformableDerivIcc α x t ∧
      conformableDeriv β (conformableDeriv α x) t =
        conformableDerivIcc β (conformableDerivIcc α x) t ∧
      conformableDeriv γ (conformableDeriv β (conformableDeriv α x)) t =
        conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x)) t ∧
      conformableDeriv δ (conformableDeriv γ (conformableDeriv β (conformableDeriv α x))) t =
        conformableDerivIcc δ
          (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) t := by
  have h1 : Set.EqOn (conformableDeriv α x) (conformableDerivIcc α x) (Set.Ioo 0 1) :=
    fun s hs ↦ (conformableDerivIcc_eq_conformableDeriv α x hs).symm
  have h2 : Set.EqOn (conformableDeriv β (conformableDeriv α x))
      (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Ioo 0 1) :=
    fun s hs ↦ conformableDeriv_eq_conformableDerivIcc_on_Ioo β h1 hs
  have h3 : Set.EqOn (conformableDeriv γ (conformableDeriv β (conformableDeriv α x)))
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (Set.Ioo 0 1) :=
    fun s hs ↦ conformableDeriv_eq_conformableDerivIcc_on_Ioo γ h2 hs
  exact ⟨h1 ht, h2 ht, h3 ht, conformableDeriv_eq_conformableDerivIcc_on_Ioo δ h3 ht⟩

/-- Congruence lemma for four-term iterated conformable ODEs on `Set.Icc 0 1`. -/
theorem fourIteratedODE_congr_of_eqOn {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1)) (hx : Set.EqOn x₁ x₂ (Set.Icc 0 1))
    (hc : ContinuousOn x₁ (Set.Icc 0 1))
    (hd₁ : ∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x₁ t)
    (hcd₁ : ContinuousOn (conformableDerivIcc α x₁) (Set.Icc 0 1))
    (hd₂ : ∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x₁) t)
    (hcd₂ : ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x₁)) (Set.Icc 0 1))
    (hd₃ : ∀ t ∈ Set.Icc 0 1,
      ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x₁)) t)
    (hcd₃ : ContinuousOn
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁))) (Set.Icc 0 1))
    (hd₄ : ∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁))) (h₁ t) t) :
    (ContinuousOn x₂ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x₂ t) ∧
      ContinuousOn (conformableDerivIcc α x₂) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x₂) t) ∧
      ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x₂)) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1,
        ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x₂)) t) ∧
      ContinuousOn
        (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂))) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
        (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂))) (h₂ t) t)) ∧
      Set.EqOn (conformableDerivIcc α x₁) (conformableDerivIcc α x₂) (Set.Icc 0 1) ∧
      Set.EqOn (conformableDerivIcc β (conformableDerivIcc α x₁))
        (conformableDerivIcc β (conformableDerivIcc α x₂)) (Set.Icc 0 1) ∧
      Set.EqOn (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)))
        (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂)))
        (Set.Icc 0 1) :=
  isFourIteratedODE_congr_of_eqOn hh hx ⟨hc, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄⟩

/-- Subtraction lemma for four-term iterated conformable ODEs on `Set.Icc 0 1`. -/
theorem fourIteratedODE_sub {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn x₁ (Set.Icc 0 1))
    (hd1₁ : ∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x₁ t)
    (hcd1₁ : ContinuousOn (conformableDerivIcc α x₁) (Set.Icc 0 1))
    (hd2₁ : ∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x₁) t)
    (hcd2₁ : ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x₁)) (Set.Icc 0 1))
    (hd3₁ : ∀ t ∈ Set.Icc 0 1,
      ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x₁)) t)
    (hcd3₁ : ContinuousOn
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁))) (Set.Icc 0 1))
    (hd4₁ : ∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁))) (h₁ t) t)
    (hc₂ : ContinuousOn x₂ (Set.Icc 0 1))
    (hd1₂ : ∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x₂ t)
    (hcd1₂ : ContinuousOn (conformableDerivIcc α x₂) (Set.Icc 0 1))
    (hd2₂ : ∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x₂) t)
    (hcd2₂ : ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x₂)) (Set.Icc 0 1))
    (hd3₂ : ∀ t ∈ Set.Icc 0 1,
      ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x₂)) t)
    (hcd3₂ : ContinuousOn
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂))) (Set.Icc 0 1))
    (hd4₂ : ∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂))) (h₂ t) t) :
    (ContinuousOn (fun t ↦ x₁ t - x₂ t) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α (fun t ↦ x₁ t - x₂ t) t) ∧
      ContinuousOn (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1,
        ConformableDiffIccAt β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)) t) ∧
      ContinuousOn (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)))
        (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt γ
        (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))) t) ∧
      ContinuousOn (conformableDerivIcc γ
        (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)))) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ (conformableDerivIcc γ
        (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))))
        (h₁ t - h₂ t) t)) ∧
      Set.EqOn (fun t ↦ conformableDerivIcc α x₁ t - conformableDerivIcc α x₂ t)
        (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t)) (Set.Icc 0 1) ∧
      Set.EqOn
        (fun t ↦ conformableDerivIcc β (conformableDerivIcc α x₁) t -
          conformableDerivIcc β (conformableDerivIcc α x₂) t)
        (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))) (Set.Icc 0 1) ∧
      Set.EqOn
        (fun t ↦ conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₁)) t -
          conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x₂)) t)
        (conformableDerivIcc γ
          (conformableDerivIcc β (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))))
        (Set.Icc 0 1) :=
  isFourIteratedODE_sub ⟨hc₁, hd1₁, hcd1₁, hd2₁, hcd2₁, hd3₁, hcd3₁, hd4₁⟩
    ⟨hc₂, hd1₂, hcd1₂, hd2₂, hcd2₂, hd3₂, hcd3₂, hd4₂⟩


/-! ### 1. Fractional Cantilever Beam: Green's Kernel (Eqs. (4.4) & (4.5)) -/

/-- The four-parameter Green's kernel for the fractional cantilever beam problem (`0 < α, β, γ`). -/
noncomputable def cantileverGreen (α β γ t s : ℝ) : ℝ :=
  if t ≤ s then
    (t ^ (α + β) / γ) * (s ^ γ / (β * (α + β)) - t ^ γ / ((β + γ) * (α + β + γ)))
  else
    (s ^ (β + γ) / α) * (t ^ α / (β * (β + γ)) - s ^ α / ((α + β) * (α + β + γ)))

/-- Definitional unfolding formula for `cantileverGreen`. -/
theorem cantileverGreen_def (α β γ t s : ℝ) :
    cantileverGreen α β γ t s =
      if t ≤ s then
        (t ^ (α + β) / γ) * (s ^ γ / (β * (α + β)) - t ^ γ / ((β + γ) * (α + β + γ)))
      else
        (s ^ (β + γ) / α) * (t ^ α / (β * (β + γ)) - s ^ α / ((α + β) * (α + β + γ))) := rfl

/-- Evaluation of `cantileverGreen` on the upper triangle `t ≤ s`. -/
theorem cantileverGreen_of_le (α β γ : ℝ) {t s : ℝ} (hts : t ≤ s) :
    cantileverGreen α β γ t s =
      (t ^ (α + β) / γ) * (s ^ γ / (β * (α + β)) - t ^ γ / ((β + γ) * (α + β + γ))) := by
  simp [cantileverGreen_def, hts]

/-- Diagonal formula for `cantileverGreen` at `t = s ≥ 0`. -/
theorem cantileverGreen_diag {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) :
    cantileverGreen α β γ t t =
      t ^ (α + β + γ) * ((α + 2 * β + γ) / (β * (α + β) * (β + γ) * (α + β + γ))) := by
  rw [cantileverGreen_of_le α β γ le_rfl]
  have h1 := rpow_mul_rpow_of_nonneg ht (by linarith : α + β ≠ 0) (by linarith : α + β + γ ≠ 0)
    (c := γ)
  have hne : β ≠ 0 ∧ γ ≠ 0 ∧ α + β ≠ 0 ∧ β + γ ≠ 0 ∧ α + β + γ ≠ 0 :=
    ⟨hβ.ne', hγ.ne', by linarith, by linarith, by linarith⟩
  calc
    _ = (t ^ (α + β) * t ^ γ) *
          (1 / (γ * β * (α + β)) - 1 / (γ * (β + γ) * (α + β + γ))) := by
        field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    _ = _ := by
        rw [h1]; congr 1
        field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; ring

/-- Diagonal agreement of the two branches of `cantileverGreen` for `0 < α, β, γ` and `0 ≤ t`. -/
theorem cantileverGreen_diag_eq {α β γ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) :
    (t ^ (α + β) / γ) * (t ^ γ / (β * (α + β)) - t ^ γ / ((β + γ) * (α + β + γ))) =
      (t ^ (β + γ) / α) * (t ^ α / (β * (β + γ)) - t ^ α / ((α + β) * (α + β + γ))) := by
  have h1 : (t ^ (α + β) / γ) * (t ^ γ / (β * (α + β)) - t ^ γ / ((β + γ) * (α + β + γ))) =
      t ^ (α + β + γ) * ((α + 2 * β + γ) / (β * (α + β) * (β + γ) * (α + β + γ))) := by
    rw [← cantileverGreen_of_le α β γ le_rfl, cantileverGreen_diag hα hβ hγ ht]
  have h2 := rpow_mul_rpow_of_nonneg ht (by linarith : β + γ ≠ 0) (by linarith : β + γ + α ≠ 0)
    (c := α)
  rw [show (β + γ + α : ℝ) = α + β + γ by ring] at h2
  rw [h1]; symm; calc
    _ = (t ^ (β + γ) * t ^ α) *
          (1 / (α * β * (β + γ)) - 1 / (α * (α + β) * (α + β + γ))) := by
        field_simp [hα.ne', hβ.ne', (by linarith : α + β ≠ 0), (by linarith : β + γ ≠ 0),
          (by linarith : α + β + γ ≠ 0)]
    _ = _ := by
        rw [h2]; congr 1
        field_simp [hα.ne', hβ.ne', (by linarith : α + β ≠ 0), (by linarith : β + γ ≠ 0),
          (by linarith : α + β + γ ≠ 0)]; ring

/-- Evaluation of `cantileverGreen` on the lower triangle `s ≤ t` for `0 < α, β, γ` and
`0 ≤ t`. -/
theorem cantileverGreen_of_ge {α β γ t s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hst : s ≤ t) :
    cantileverGreen α β γ t s =
      (s ^ (β + γ) / α) * (t ^ α / (β * (β + γ)) - s ^ α / ((α + β) * (α + β + γ))) := by
  by_cases hts : t ≤ s
  · obtain rfl : s = t := le_antisymm hst hts
    rw [cantileverGreen_of_le α β γ le_rfl, cantileverGreen_diag_eq hα hβ hγ ht]
  · simp [cantileverGreen_def, hts]

/-- Left boundary vanishing: `cantileverGreen α β γ 0 s = 0` for `0 < α, β` and `0 ≤ s`. -/
@[simp] theorem cantileverGreen_zero_left (α β γ : ℝ) {s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 ≤ s) : cantileverGreen α β γ 0 s = 0 := by
  rw [cantileverGreen_of_le α β γ hs, Real.zero_rpow (by linarith)]; ring

/-- Right boundary vanishing: `cantileverGreen α β γ t 0 = 0` for `0 < α, β, γ` and `0 ≤ t`. -/
@[simp] theorem cantileverGreen_zero_right (α β γ : ℝ) {t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (ht : 0 ≤ t) : cantileverGreen α β γ t 0 = 0 := by
  rw [cantileverGreen_of_ge hα hβ hγ ht ht, Real.zero_rpow (by linarith)]; ring

/-- Joint continuity of `cantileverGreen α β γ` on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem continuousOn_cantileverGreen {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ContinuousOn (Function.uncurry (cantileverGreen α β γ)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  refine continuousOn_triangle_kernel
    (F₁ := fun p ↦ (p.1 ^ (α + β) / γ) *
      (p.2 ^ γ / (β * (α + β)) - p.1 ^ γ / ((β + γ) * (α + β + γ))))
    (F₂ := fun p ↦ (p.2 ^ (β + γ) / α) *
      (p.1 ^ α / (β * (β + γ)) - p.2 ^ α / ((α + β) * (α + β + γ))))
    (((continuous_fst.rpow_const fun _ ↦ Or.inr (by linarith)).div_const γ).mul
      (((continuous_snd.rpow_const fun _ ↦ Or.inr hγ.le).div_const _).sub
        ((continuous_fst.rpow_const fun _ ↦ Or.inr hγ.le).div_const _)))
    (((continuous_snd.rpow_const fun _ ↦ Or.inr (by linarith)).div_const α).mul
      (((continuous_fst.rpow_const fun _ ↦ Or.inr hα.le).div_const _).sub
        ((continuous_snd.rpow_const fun _ ↦ Or.inr hα.le).div_const _)))
    (fun t s _ hts ↦ cantileverGreen_of_le α β γ hts)
    fun t s ht hst ↦ cantileverGreen_of_ge hα hβ hγ ht.1 hst

private theorem cantileverGreen_not_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, cantileverGreen a b c t 1 = cantileverGreen a b c 1 t) :
    ¬ a < c := by
  intro hlt
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)
  have _ := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  have h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      1 / (c * b * (a + b)) - t ^ c / (c * (b + c) * (a + b + c)) =
        1 / (a * b * (b + c)) * t ^ (c - a) - t ^ c / (a * (a + b) * (a + b + c)) := fun t ht ↦ by
    have hts := heq t ht
    rw [cantileverGreen_of_le a b c ht.2.le,
      cantileverGreen_of_ge ha hb hc zero_le_one ht.2.le] at hts
    simp only [Real.one_rpow] at hts
    have hpow_ne : t ^ (a + b) ≠ 0 := (Real.rpow_pos_of_pos ht.1 (a + b)).ne'
    have hne : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a + b ≠ 0 ∧ b + c ≠ 0 ∧ a + b + c ≠ 0 :=
      ⟨ha.ne', hb.ne', hc.ne', by linarith, by linarith, by linarith⟩
    have hdiv := congrArg (· / t ^ (a + b)) hts
    rw [show t ^ (c - a) = t ^ (b + c) / t ^ (a + b) by rw [← Real.rpow_sub ht.1]; congr 1; ring,
      show t ^ c = t ^ (b + c) * t ^ a / t ^ (a + b) by
        rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]; congr 1; ring]
    calc
      _ = (t ^ (a + b) / c) * (1 / (b * (a + b)) -
            (t ^ (b + c) * t ^ a / t ^ (a + b)) / ((b + c) * (a + b + c))) / t ^ (a + b) := by
          field_simp [hpow_ne, hne.2.2.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
      _ = (t ^ (a + b) / c) * (1 / (b * (a + b)) - t ^ c / ((b + c) * (a + b + c))) /
            t ^ (a + b) := by
          rw [show t ^ (b + c) * t ^ a / t ^ (a + b) = t ^ c by
            rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]; congr 1; ring]
      _ = (t ^ (b + c) / a) * (1 / (b * (b + c)) - t ^ a / ((a + b) * (a + b + c))) /
            t ^ (a + b) := hdiv
      _ = _ := by field_simp [hpow_ne, hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  have h_lhs : Filter.Tendsto
      (fun t : ℝ ↦ 1 / (c * b * (a + b)) - t ^ c / (c * (b + c) * (a + b + c)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (c * b * (a + b)))) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_rpow_zero_right hc).div_const (c * (b + c) * (a + b + c)))
  have h_rhs : Filter.Tendsto
      (fun t : ℝ ↦ 1 / (a * b * (b + c)) * t ^ (c - a) - t ^ c / (a * (a + b) * (a + b + c)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_rpow_zero_right (sub_pos.mpr hlt))).sub
      ((tendsto_rpow_zero_right hc).div_const (a * (a + b) * (a + b + c)))
  have h0 := tendsto_nhds_unique
    (h_lhs.congr' (by filter_upwards [hmem] with t ht using h_eq t ht)) h_rhs
  linarith [div_pos (one_pos : (0 : ℝ) < 1) (mul_pos (mul_pos hc hb) (add_pos ha hb))]

/-- **Symmetry characterization of `cantileverGreen`**: for `α, β, γ ∈ Set.Ioc 0 1`,
`cantileverGreen α β γ` is symmetric on `[0, 1]^2` if and only if `γ = α`. -/
theorem cantileverGreen_symm_iff {α β γ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1)
    (hγ : γ ∈ Set.Ioc 0 1) :
    (∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1,
      cantileverGreen α β γ t s = cantileverGreen α β γ s t) ↔ γ = α := by
  constructor
  · intro hsymm
    have heq1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        cantileverGreen α β γ t 1 = cantileverGreen α β γ 1 t := fun t ht ↦
      hsymm t (Set.Ioo_subset_Icc_self ht) 1 (right_mem_Icc.mpr zero_le_one)
    have heq2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        cantileverGreen γ β α t 1 = cantileverGreen γ β α 1 t := fun t ht ↦ by
      have h1 := (heq1 t ht).symm
      rw [cantileverGreen_of_le α β γ ht.2.le,
        cantileverGreen_of_ge hα.1 hβ.1 hγ.1 zero_le_one ht.2.le] at h1
      rw [cantileverGreen_of_le γ β α ht.2.le,
        cantileverGreen_of_ge hγ.1 hβ.1 hα.1 zero_le_one ht.2.le]
      simpa [add_comm, add_left_comm, mul_comm, mul_left_comm] using h1
    exact le_antisymm (not_lt.mp (cantileverGreen_not_lt hα.1 hβ.1 hγ.1 heq1))
      (not_lt.mp (cantileverGreen_not_lt hγ.1 hβ.1 hα.1 heq2))
  · intro hga t ht s hs; subst hga
    rcases le_total t s with hts | hst
    · rw [cantileverGreen_of_le γ β γ hts, cantileverGreen_of_ge hγ.1 hβ.1 hγ.1 hs.1 hts,
        add_comm γ β]
    · rw [cantileverGreen_of_ge hγ.1 hβ.1 hγ.1 ht.1 hst, cantileverGreen_of_le γ β γ hst,
        add_comm γ β]

/-! ### 2. Theorem 4.1: Fractional Cantilever Beam BVP and Green's Operator -/

/-- `x : ℝ → ℝ` solves the four-term fractional cantilever beam BVP
`D^δ D^γ D^β D^α x = h` on `[0, 1]` with `x 0 = D^α x 0 = D^β D^α x 1 = D^γ D^β D^α x 1 = 0`. -/
def IsCantileverBVPSolution (α β γ δ : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
    ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1,
      ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
    ContinuousOn
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
      (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t) ∧
    x 0 = 0 ∧ conformableDerivIcc α x 0 = 0 ∧
    conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 ∧
    conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x)) 1 = 0

/-- Definitional characterization of `IsCantileverBVPSolution`. -/
theorem isCantileverBVPSolution_def (α β γ δ : ℝ) (h x : ℝ → ℝ) :
    IsCantileverBVPSolution α β γ δ h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
        ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1,
          ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
        ContinuousOn (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x)))
          (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
          (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t) ∧
        x 0 = 0 ∧ conformableDerivIcc α x 0 = 0 ∧
        conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 ∧
        conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x)) 1 = 0 := Iff.rfl

/-- Equational characterization of `IsCantileverBVPSolution` for `grind`. -/
@[grind =] theorem isCantileverBVPSolution_iff (α β γ δ : ℝ) (h x : ℝ → ℝ) :
    IsCantileverBVPSolution α β γ δ h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt β (conformableDerivIcc α x) t) ∧
        ContinuousOn (conformableDerivIcc β (conformableDerivIcc α x)) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1,
          ConformableDiffIccAt γ (conformableDerivIcc β (conformableDerivIcc α x)) t) ∧
        ContinuousOn (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x)))
          (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt δ
          (conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x))) (h t) t) ∧
        x 0 = 0 ∧ conformableDerivIcc α x 0 = 0 ∧
        conformableDerivIcc β (conformableDerivIcc α x) 1 = 0 ∧
        conformableDerivIcc γ (conformableDerivIcc β (conformableDerivIcc α x)) 1 = 0 := Iff.rfl

/-- Locality of `IsCantileverBVPSolution` under equality on `Set.Icc 0 1`. -/
theorem IsCantileverBVPSolution.congr_of_eqOn {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1)) (hx : Set.EqOn x₁ x₂ (Set.Icc 0 1))
    (hsol : IsCantileverBVPSolution α β γ δ h₁ x₁) :
    IsCantileverBVPSolution α β γ δ h₂ x₂ := by
  rcases hsol with ⟨hcx, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄, hbc0, hbc1, hbc2, hbc3⟩
  obtain ⟨hode, heq₁, heq₂, heq₃⟩ :=
    isFourIteratedODE_congr_of_eqOn hh hx ⟨hcx, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄⟩
  refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2.1, hode.2.2.2.2.2.1,
    hode.2.2.2.2.2.2.1, hode.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [← hx (left_mem_Icc.mpr zero_le_one), hbc0]
  · rw [← heq₁ (left_mem_Icc.mpr zero_le_one), hbc1]
  · rw [← heq₂ (right_mem_Icc.mpr zero_le_one), hbc2]
  · rw [← heq₃ (right_mem_Icc.mpr zero_le_one), hbc3]

/-- Predicate expressing that `K` is a Green's function for the four-term fractional cantilever
BVP: `K` is jointly continuous on `[0, 1]^2` and its weighted integral operator solves the
cantilever BVP for every continuous forcing function `h` on `[0, 1]`. -/
def IsCantileverGreensFunction (α β γ δ : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IsCantileverBVPSolution α β γ δ h (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (δ - 1))

/-- Definitional characterization of `IsCantileverGreensFunction`. -/
theorem isCantileverGreensFunction_def (α β γ δ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsCantileverGreensFunction α β γ δ K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) → IsCantileverBVPSolution α β γ δ h
          (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (δ - 1)) := Iff.rfl

/-- Equational characterization of `IsCantileverGreensFunction` for `grind`. -/
@[grind =] theorem isCantileverGreensFunction_iff (α β γ δ : ℝ) (K : ℝ → ℝ → ℝ) :
    IsCantileverGreensFunction α β γ δ K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) → IsCantileverBVPSolution α β γ δ h
          (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (δ - 1)) := Iff.rfl

/-- Integral operator with kernel `cantileverGreen α β γ` and conformable weight `s ^ (δ - 1)`. -/
noncomputable def cantileverGreenOp (α β γ δ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, cantileverGreen α β γ t s * h s * s ^ (δ - 1)

/-- Definitional unfolding formula for `cantileverGreenOp`. -/
theorem cantileverGreenOp_def (α β γ δ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    cantileverGreenOp α β γ δ h t =
      ∫ s in (0 : ℝ)..1, cantileverGreen α β γ t s * h s * s ^ (δ - 1) := rfl

/-- Pointwise evaluation formula for `cantileverGreenOp`. -/
@[simp, grind =] theorem cantileverGreenOp_apply (α β γ δ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    cantileverGreenOp α β γ δ h t =
      ∫ s in (0 : ℝ)..1, cantileverGreen α β γ t s * h s * s ^ (δ - 1) := rfl

private noncomputable def powIntL (r : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, h s * s ^ (r - 1)

private noncomputable def powIntR (r : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in t..1, h s * s ^ (r - 1)

private noncomputable def cantD₁ (β γ δ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (β * (β + γ))) * powIntL (β + γ + δ) h t +
    (t ^ β / (β * γ)) * powIntR (γ + δ) h t - (t ^ (β + γ) / (γ * (β + γ))) * powIntR δ h t

private noncomputable def cantD₂ (γ δ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / γ) * powIntR (γ + δ) h t - (t ^ γ / γ) * powIntR δ h t

private noncomputable def cantD₃ (δ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ := -powIntR δ h t

private theorem cantileverGreenOp_eq_decomp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    cantileverGreenOp α β γ δ h t =
      (t ^ α / (α * β * (β + γ))) * powIntL (β + γ + δ) h t -
        (1 / (α * (α + β) * (α + β + γ))) * powIntL (α + β + γ + δ) h t +
        (t ^ (α + β) / (β * γ * (α + β))) * powIntR (γ + δ) h t -
        (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))) * powIntR δ h t := by
  have hcontK : ContinuousOn (cantileverGreen α β γ t) (Set.Icc 0 1) :=
    (continuousOn_cantileverGreen hα hβ hγ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨ht, hs⟩
  rw [cantileverGreenOp_apply, integral_mul_rpow_split hδ hcontK hh ht]
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hne : α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ α + β ≠ 0 ∧ β + γ ≠ 0 ∧ α + β + γ ≠ 0 :=
    ⟨hα.ne', hβ.ne', hγ.ne', by linarith, by linarith, by linarith⟩
  have hleft : (∫ s in (0 : ℝ)..t, cantileverGreen α β γ t s * h s * s ^ (δ - 1)) =
      (t ^ α / (α * β * (β + γ))) * powIntL (β + γ + δ) h t -
        (1 / (α * (α + β) * (α + β + γ))) * powIntL (α + β + γ + δ) h t := by
    have hcongr : Set.EqOn (fun s ↦ cantileverGreen α β γ t s * h s * s ^ (δ - 1))
        (fun s ↦ (t ^ α / (α * β * (β + γ)) * s ^ (β + γ)) * h s * s ^ (δ - 1) -
          (1 / (α * (α + β) * (α + β + γ)) * s ^ (α + β + γ)) * h s * s ^ (δ - 1))
        (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; intro s hs; dsimp only
      rw [cantileverGreen_of_ge hα hβ hγ ht.1 hs.2]
      have hsp := rpow_mul_rpow_of_nonneg hs.1 hne.2.2.2.2.1 (by linarith : β + γ + α ≠ 0) (c := α)
      rw [show (β + γ + α : ℝ) = α + β + γ by ring] at hsp
      calc
        _ = (t ^ α / (α * β * (β + γ)) * s ^ (β + γ)) * h s * s ^ (δ - 1) -
            (1 / (α * (α + β) * (α + β + γ)) * (s ^ (β + γ) * s ^ α)) * h s * s ^ (δ - 1) := by
          field_simp [hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
        _ = _ := by rw [hsp]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      (intervalIntegrable_const_rpow_mul (by linarith) hδ hh h01 ht)
      (intervalIntegrable_const_rpow_mul (by linarith) hδ hh h01 ht),
      integral_rpow_mul_split_right h01 ht, integral_rpow_mul_split_right h01 ht]
    simp [powIntL, add_assoc]
  have hright : (∫ s in t..1, cantileverGreen α β γ t s * h s * s ^ (δ - 1)) =
      (t ^ (α + β) / (β * γ * (α + β))) * powIntR (γ + δ) h t -
        (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))) * powIntR δ h t := by
    have hcongr : Set.EqOn (fun s ↦ cantileverGreen α β γ t s * h s * s ^ (δ - 1))
        (fun s ↦ (t ^ (α + β) / (β * γ * (α + β)) * s ^ γ) * h s * s ^ (δ - 1) -
          (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))) * h s * s ^ (δ - 1))
        (Set.uIcc t 1) := by
      rw [Set.uIcc_of_le ht.2]; intro s hs; dsimp only
      rw [cantileverGreen_of_le α β γ hs.1]
      have htp := rpow_mul_rpow_of_nonneg ht.1 hne.2.2.2.1 hne.2.2.2.2.2 (c := γ)
      calc
        _ = (t ^ (α + β) / (β * γ * (α + β)) * s ^ γ) * h s * s ^ (δ - 1) -
            (t ^ (α + β) * t ^ γ / (γ * (β + γ) * (α + β + γ))) * h s * s ^ (δ - 1) := by
          field_simp [hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
        _ = _ := by rw [htp]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      (intervalIntegrable_const_rpow_mul hγ.le hδ hh ht h11)
      (by simpa [mul_assoc] using ((intervalIntegrable_mul_rpow_sub_one hδ hh ht h11).const_mul
        (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))))),
      integral_rpow_mul_split_right ht h11]
    rw [show (fun s ↦ (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))) * h s * s ^ (δ - 1)) =
        fun s ↦ (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))) * (h s * s ^ (δ - 1)) from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]; rfl
  rw [hleft, hright]; ring

/-- Joint continuity of `cantileverGreenOp α β γ δ h` on `Set.Icc 0 1`. -/
theorem continuousOn_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (cantileverGreenOp α β γ δ h) (Set.Icc 0 1) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ContinuousOn.congr (f := fun t ↦
      (t ^ α / (α * β * (β + γ))) * powIntL (β + γ + δ) h t -
        (1 / (α * (α + β) * (α + β + γ))) * powIntL (α + β + γ + δ) h t +
        (t ^ (α + β) / (β * γ * (α + β))) * powIntR (γ + δ) h t -
        (t ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ))) * powIntR δ h t)
    ((((((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).div_const _).continuousOn.mul
        (continuousOn_integral_mul_rpow_left (by linarith : 0 < β + γ + δ) hh h01)).sub
      (continuousOn_const.mul
        (continuousOn_integral_mul_rpow_left (by linarith : 0 < α + β + γ + δ) hh h01))).add
      (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _).continuousOn.mul
        (continuousOn_integral_mul_rpow_right (by linarith : 0 < γ + δ) hh h11))).sub
      (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _).continuousOn.mul
        (continuousOn_integral_mul_rpow_right hδ hh h11)))
    fun t ht ↦ cantileverGreenOp_eq_decomp hα hβ hγ hδ hh ht

private theorem continuousOn_cantD₁ {β γ δ : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (cantD₁ β γ δ h) (Set.Icc 0 1) :=
  ((continuousOn_const.mul (continuousOn_integral_mul_rpow_left (by linarith : 0 < β + γ + δ)
    hh (left_mem_Icc.mpr zero_le_one))).add
    (((continuous_id.rpow_const fun _ ↦ Or.inr hβ.le).div_const _).continuousOn.mul
      (continuousOn_integral_mul_rpow_right (by linarith : 0 < γ + δ) hh
        (right_mem_Icc.mpr zero_le_one)))).sub
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _).continuousOn.mul
      (continuousOn_integral_mul_rpow_right hδ hh (right_mem_Icc.mpr zero_le_one)))

private theorem continuousOn_cantD₂ {γ δ : ℝ} {h : ℝ → ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (cantD₂ γ δ h) (Set.Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_integral_mul_rpow_right (by linarith : 0 < γ + δ) hh
    (right_mem_Icc.mpr zero_le_one))).sub
    (((continuous_id.rpow_const fun _ ↦ Or.inr hγ.le).div_const _).continuousOn.mul
      (continuousOn_integral_mul_rpow_right hδ hh (right_mem_Icc.mpr zero_le_one)))

private theorem continuousOn_cantD₃ {δ : ℝ} {h : ℝ → ℝ}
    (hδ : 0 < δ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (cantD₃ δ h) (Set.Icc 0 1) :=
  (continuousOn_integral_mul_rpow_right hδ hh (right_mem_Icc.mpr zero_le_one)).neg

/-- First conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (cantileverGreenOp α β γ δ h)
      ((1 / (β * (β + γ))) * (∫ s in (0 : ℝ)..t, h s * s ^ (β + γ + δ - 1)) +
        (t ^ β / (β * γ)) * (∫ s in t..1, h s * s ^ (γ + δ - 1)) -
        (t ^ (β + γ) / (γ * (β + γ))) * (∫ s in t..1, h s * s ^ (δ - 1))) t := by
  change HasConformableDerivIccAt α (cantileverGreenOp α β γ δ h) (cantD₁ β γ δ h t) t
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine hasConformableDerivIccAt_of_Ioc_continuousOn (continuousOn_cantD₁ hβ hγ hδ hh)
    (fun u hu ↦ ?_) t ht
  have d₁ := hasConformableDerivIccAt_mul_integral_left_Ioc (α := α) (c := 1 / (α * β * (β + γ)))
    (p := α) (by linarith : 0 < β + γ + δ) hh h01 hu
  have d₂ := (hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := α)
    (by linarith : 0 < α + β + γ + δ) hh h01 hu).const_mul (1 / (α * (α + β) * (α + β + γ)))
  have d₃ := hasConformableDerivIccAt_mul_integral_right_Ioc (α := α) (c := 1 / (β * γ * (α + β)))
    (p := α + β) (by linarith : 0 < γ + δ) hh h11 hu
  have d₄ := hasConformableDerivIccAt_mul_integral_right_Ioc (α := α)
    (c := 1 / (γ * (β + γ) * (α + β + γ))) (p := α + β + γ) hδ hh h11 hu
  have hsum := (((d₁.sub d₂).add d₃).sub d₄).congr_of_eqOn (f₂ := cantileverGreenOp α β γ δ h)
    (fun v hv ↦ by
      rw [cantileverGreenOp_eq_decomp hα hβ hγ hδ hh hv]
      simp only [powIntL, powIntR]; ring)
    (Set.Ioc_subset_Icc_self hu)
  convert hsum using 1
  simp only [cantD₁, powIntL, powIntR]
  rw [show u ^ (α - α) = 1 by simp, show u ^ (α + β - α) = u ^ β by congr 1; ring,
    show u ^ (α + β + γ - α) = u ^ (β + γ) by congr 1; ring,
    show u ^ (α + (β + γ + δ) - α) = u ^ (β + γ + δ) by congr 1; ring,
    show u ^ (α + β + γ + δ - α) = u ^ (β + γ + δ) by congr 1; ring,
    show u ^ (α + β + (γ + δ) - α) = u ^ (β + γ + δ) by congr 1; ring]
  field_simp [hα.ne', hβ.ne', hγ.ne', (by linarith : α + β ≠ 0), (by linarith : β + γ ≠ 0),
    (by linarith : α + β + γ ≠ 0)]; ring

/-- Pointwise first conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem conformableDerivIcc_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (cantileverGreenOp α β γ δ h) t =
      (1 / (β * (β + γ))) * (∫ s in (0 : ℝ)..t, h s * s ^ (β + γ + δ - 1)) +
        (t ^ β / (β * γ)) * (∫ s in t..1, h s * s ^ (γ + δ - 1)) -
        (t ^ (β + γ) / (γ * (β + γ))) * (∫ s in t..1, h s * s ^ (δ - 1)) :=
  (hasConformableDerivIccAt_cantileverGreenOp hα hβ hγ hδ hh ht).conformableDerivIcc ht

/-- Second conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_cantileverGreenOp {α β γ δ : ℝ}
    {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt β (conformableDerivIcc α (cantileverGreenOp α β γ δ h))
      ((1 / γ) * (∫ s in t..1, h s * s ^ (γ + δ - 1)) -
        (t ^ γ / γ) * (∫ s in t..1, h s * s ^ (δ - 1))) t := by
  refine HasConformableDerivIccAt.congr_of_eqOn (fun v hv ↦
    (conformableDerivIcc_cantileverGreenOp hα hβ hγ hδ hh hv).symm) ht ?_
  change HasConformableDerivIccAt β (cantD₁ β γ δ h) (cantD₂ γ δ h t) t
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine hasConformableDerivIccAt_of_Ioc_continuousOn (continuousOn_cantD₂ hγ hδ hh)
    (fun u hu ↦ ?_) t ht
  have d₁ := (hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := β)
    (by linarith : 0 < β + γ + δ) hh h01 hu).const_mul (1 / (β * (β + γ)))
  have d₂ := hasConformableDerivIccAt_mul_integral_right_Ioc (α := β) (c := 1 / (β * γ))
    (p := β) (by linarith : 0 < γ + δ) hh h11 hu
  have d₃ := hasConformableDerivIccAt_mul_integral_right_Ioc (α := β) (c := 1 / (γ * (β + γ)))
    (p := β + γ) hδ hh h11 hu
  have hsum := ((d₁.add d₂).sub d₃).congr_of_eqOn (f₂ := cantD₁ β γ δ h)
    (fun v _ ↦ by dsimp only [cantD₁, powIntL, powIntR]; ring) (Set.Ioc_subset_Icc_self hu)
  convert hsum using 1
  simp only [cantD₂, powIntR]
  rw [show u ^ (β - β) = 1 by simp, show u ^ (β + γ - β) = u ^ γ by congr 1; ring,
    show u ^ (β + γ + δ - β) = u ^ (γ + δ) by congr 1; ring,
    show u ^ (β + (γ + δ) - β) = u ^ (γ + δ) by congr 1; ring]
  field_simp [hβ.ne', hγ.ne', (by linarith : β + γ ≠ 0)]; ring

/-- Pointwise second conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem conformableDerivIcc_two_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h)) t =
      (1 / γ) * (∫ s in t..1, h s * s ^ (γ + δ - 1)) -
        (t ^ γ / γ) * (∫ s in t..1, h s * s ^ (δ - 1)) :=
  (hasConformableDerivIccAt_conformableDerivIcc_cantileverGreenOp
    hα hβ hγ hδ hh ht).conformableDerivIcc ht

/-- Third conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_two_cantileverGreenOp {α β γ δ : ℝ}
    {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt γ
      (conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h)))
      (∫ s in (1 : ℝ)..t, h s * s ^ (δ - 1)) t := by
  refine HasConformableDerivIccAt.congr_of_eqOn (fun v hv ↦
    (conformableDerivIcc_two_cantileverGreenOp hα hβ hγ hδ hh hv).symm) ht ?_
  rw [show ∫ s in (1 : ℝ)..t, h s * s ^ (δ - 1) = cantD₃ δ h t by
    rw [cantD₃, powIntR, intervalIntegral.integral_symm t 1]]
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine hasConformableDerivIccAt_of_Ioc_continuousOn (continuousOn_cantD₃ hδ hh)
    (fun u hu ↦ ?_) t ht
  have da : HasConformableDerivIccAt γ (fun u ↦ (1 / γ) * powIntR (γ + δ) h u)
      ((1 / γ) * (-(h u * u ^ (γ + δ - γ)))) u := by
    simpa [Real.rpow_zero, powIntR, mul_assoc] using hasConformableDerivIccAt_mul_integral_right_Ioc
      (α := γ) (c := 1 / γ) (p := 0) (by linarith : 0 < γ + δ) hh h11 hu
  have db := hasConformableDerivIccAt_mul_integral_right_Ioc
    (α := γ) (c := 1 / γ) (p := γ) hδ hh h11 hu
  have hsub := (da.sub db).congr_of_eqOn (f₂ := cantD₂ γ δ h)
    (fun v _ ↦ by dsimp only [cantD₂, powIntR]; ring) (Set.Ioc_subset_Icc_self hu)
  have hder : (1 / γ * -(h u * u ^ (γ + δ - γ)) -
      ((1 / γ * γ * u ^ (γ - γ) * ∫ s in u..1, h s * s ^ (δ - 1)) -
        1 / γ * h u * u ^ (γ + δ - γ))) = cantD₃ δ h u := by
    dsimp only [cantD₃, powIntR]
    rw [show u ^ (γ - γ) = 1 by simp, show u ^ (γ + δ - γ) = u ^ δ by congr 1; ring]
    field_simp [hγ.ne']; ring
  rwa [hder] at hsub

/-- Pointwise third conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem conformableDerivIcc_three_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc γ
      (conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h))) t =
      ∫ s in (1 : ℝ)..t, h s * s ^ (δ - 1) :=
  (hasConformableDerivIccAt_conformableDerivIcc_two_cantileverGreenOp
    hα hβ hγ hδ hh ht).conformableDerivIcc ht

/-- Fourth conformable derivative formula for `cantileverGreenOp` on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_three_cantileverGreenOp {α β γ δ : ℝ}
    {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt δ
      (conformableDerivIcc γ
        (conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h))))
      (h t) t := by
  have heq : Set.EqOn (fun u ↦ ∫ s in (1 : ℝ)..u, h s * s ^ (δ - 1))
      (conformableDerivIcc γ
        (conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h))))
      (Set.Icc 0 1) := fun v hv ↦
    (conformableDerivIcc_three_cantileverGreenOp hα hβ hγ hδ hh hv).symm
  refine HasConformableDerivIccAt.congr_of_eqOn heq ht ?_
  exact hasConformableDerivIccAt_integral_mul_rpow_self_left hδ hh
    (right_mem_Icc.mpr zero_le_one) ht

/-- Pointwise fourth conformable derivative formula `D^δ D^γ D^β D^α (cantileverGreenOp) = h` on
`Set.Icc 0 1`. -/
theorem conformableDerivIcc_four_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc δ
      (conformableDerivIcc γ
        (conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h)))) t =
      h t :=
  (hasConformableDerivIccAt_conformableDerivIcc_three_cantileverGreenOp
    hα hβ hγ hδ hh ht).conformableDerivIcc ht

/-- Agreement of `conformableDeriv` with `conformableDerivIcc` across all four iterated orders
of `cantileverGreenOp α β γ δ h` on `Set.Ioo 0 1`. -/
theorem conformableDeriv_cantileverGreenOp_on_Ioo {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    conformableDeriv α (cantileverGreenOp α β γ δ h) t =
        conformableDerivIcc α (cantileverGreenOp α β γ δ h) t ∧
      conformableDeriv β (conformableDeriv α (cantileverGreenOp α β γ δ h)) t =
        conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h)) t ∧
      conformableDeriv γ
          (conformableDeriv β (conformableDeriv α (cantileverGreenOp α β γ δ h))) t =
        conformableDerivIcc γ
          (conformableDerivIcc β (conformableDerivIcc α (cantileverGreenOp α β γ δ h))) t ∧
      conformableDeriv δ (conformableDeriv γ
          (conformableDeriv β (conformableDeriv α (cantileverGreenOp α β γ δ h)))) t = h t := by
  have hf := conformableDeriv_four_on_Ioo α β γ δ (cantileverGreenOp α β γ δ h) ht
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
  rw [hf.2.2.2, conformableDerivIcc_four_cantileverGreenOp hα hβ hγ hδ hh
    (Set.Ioo_subset_Icc_self ht)]

/-- `cantileverGreenOp α β γ δ h` solves the four-term fractional cantilever beam BVP for every
`h` continuous on `[0, 1]`. -/
theorem isCantileverBVPSolution_cantileverGreenOp {α β γ δ : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsCantileverBVPSolution α β γ δ h (cantileverGreenOp α β γ δ h) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨continuousOn_cantileverGreenOp hα hβ hγ hδ hh,
    fun t ht ↦ (hasConformableDerivIccAt_cantileverGreenOp hα hβ hγ hδ hh ht).conformableDiffIccAt,
    (continuousOn_cantD₁ hβ hγ hδ hh).congr fun t ht ↦
      conformableDerivIcc_cantileverGreenOp hα hβ hγ hδ hh ht,
    fun t ht ↦ (hasConformableDerivIccAt_conformableDerivIcc_cantileverGreenOp
      hα hβ hγ hδ hh ht).conformableDiffIccAt,
    (continuousOn_cantD₂ hγ hδ hh).congr fun t ht ↦
      conformableDerivIcc_two_cantileverGreenOp hα hβ hγ hδ hh ht,
    fun t ht ↦ (hasConformableDerivIccAt_conformableDerivIcc_two_cantileverGreenOp
      hα hβ hγ hδ hh ht).conformableDiffIccAt,
    (continuousOn_cantD₃ hδ hh).congr fun t ht ↦ by
      rw [conformableDerivIcc_three_cantileverGreenOp hα hβ hγ hδ hh ht, cantD₃, powIntR,
        intervalIntegral.integral_symm t 1],
    fun t ht ↦ hasConformableDerivIccAt_conformableDerivIcc_three_cantileverGreenOp
      hα hβ hγ hδ hh ht, ?_, ?_, ?_, ?_⟩
  · rw [cantileverGreenOp_eq_decomp hα hβ hγ hδ hh h01]
    simp [powIntL, Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : α + β ≠ 0),
      Real.zero_rpow (by linarith : α + β + γ ≠ 0)]
  · rw [conformableDerivIcc_cantileverGreenOp hα hβ hγ hδ hh h01]
    simp [Real.zero_rpow hβ.ne', Real.zero_rpow (by linarith : β + γ ≠ 0)]
  · rw [conformableDerivIcc_two_cantileverGreenOp hα hβ hγ hδ hh h11]; simp
  · rw [conformableDerivIcc_three_cantileverGreenOp hα hβ hγ hδ hh h11]; simp

/-- Homogeneous uniqueness for the fractional cantilever beam BVP (`h = 0`). -/
theorem eqOn_zero_of_isCantileverBVPSolution_zero {α β γ δ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsol : IsCantileverBVPSolution α β γ δ (fun _ ↦ 0) x) :
    ∀ t ∈ Set.Icc 0 1, x t = 0 := by
  rcases hsol with ⟨hcx, hd₁, hcd₁, hd₂, hcd₂, hd₃, hcd₃, hd₄, hbc0, hbc1, hbc2, hbc3⟩
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  let d₁ := conformableDerivIcc α x
  let d₂ := conformableDerivIcc β d₁
  let d₃ := conformableDerivIcc γ d₂
  have hz₃ : ∀ t ∈ Set.Icc 0 1, d₃ t = 0 := fun t ht ↦ by
    have hc := eq_add_rpow_div_of_hasConformableDerivIccAt_const hδ hcd₃
      (fun u hu ↦ hd₄ u (Set.Ioo_subset_Icc_self hu))
    have h0 : d₃ 0 = 0 := by simpa [hbc3] using (hc 1 h11).symm
    change d₃ t = 0; rw [show d₃ t = d₃ 0 + 0 * (t ^ δ / δ) from hc t ht, h0]; simp
  have hz₂ : ∀ t ∈ Set.Icc 0 1, d₂ t = 0 := fun t ht ↦ by
    have hc := eq_add_rpow_div_of_hasConformableDerivIccAt_const (c := 0) hγ hcd₂
      (fun u hu ↦ by
        rw [← hz₃ u (Set.Ioo_subset_Icc_self hu)]
        exact (hd₃ u (Set.Ioo_subset_Icc_self hu)).hasConformableDerivIccAt)
    have h0 : d₂ 0 = 0 := by simpa [hbc2] using (hc 1 h11).symm
    change d₂ t = 0; rw [show d₂ t = d₂ 0 + 0 * (t ^ γ / γ) from hc t ht, h0]; simp
  have hz₁ : ∀ t ∈ Set.Icc 0 1, d₁ t = 0 := fun t ht ↦ by
    have hc := eq_add_rpow_div_of_hasConformableDerivIccAt_const (c := 0) hβ hcd₁
      (fun u hu ↦ by
        rw [← hz₂ u (Set.Ioo_subset_Icc_self hu)]
        exact (hd₂ u (Set.Ioo_subset_Icc_self hu)).hasConformableDerivIccAt) t ht
    change d₁ t = 0; simpa [hbc1] using hc
  intro t ht
  simpa [hbc0] using eq_add_rpow_div_of_hasConformableDerivIccAt_const (c := 0) hα hcx
    (fun u hu ↦ by
      rw [← hz₁ u (Set.Ioo_subset_Icc_self hu)]
      exact (hd₁ u (Set.Ioo_subset_Icc_self hu)).hasConformableDerivIccAt) t ht

private theorem isCantileverBVPSolution_sub {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hs₁ : IsCantileverBVPSolution α β γ δ h₁ x₁)
    (hs₂ : IsCantileverBVPSolution α β γ δ h₂ x₂) :
    IsCantileverBVPSolution α β γ δ (fun t ↦ h₁ t - h₂ t) (fun t ↦ x₁ t - x₂ t) := by
  rcases hs₁ with ⟨c₁, d1₁, cd1₁, d2₁, cd2₁, d3₁, cd3₁, d4₁, b0₁, b1₁, b2₁, b3₁⟩
  rcases hs₂ with ⟨c₂, d1₂, cd1₂, d2₂, cd2₂, d3₂, cd3₂, d4₂, b0₂, b1₂, b2₂, b3₂⟩
  obtain ⟨hode, heq₁, heq₂, heq₃⟩ := isFourIteratedODE_sub
    ⟨c₁, d1₁, cd1₁, d2₁, cd2₁, d3₁, cd3₁, d4₁⟩ ⟨c₂, d1₂, cd1₂, d2₂, cd2₂, d3₂, cd3₂, d4₂⟩
  refine ⟨hode.1, hode.2.1, hode.2.2.1, hode.2.2.2.1, hode.2.2.2.2.1, hode.2.2.2.2.2.1,
    hode.2.2.2.2.2.2.1, hode.2.2.2.2.2.2.2, by simp [b0₁, b0₂], ?_, ?_, ?_⟩
  · rw [← heq₁ (left_mem_Icc.mpr zero_le_one)]; simp [b1₁, b1₂]
  · rw [← heq₂ (right_mem_Icc.mpr zero_le_one)]; simp [b2₁, b2₂]
  · rw [← heq₃ (right_mem_Icc.mpr zero_le_one)]; simp [b3₁, b3₂]

/-- Solution uniqueness on `Set.Icc 0 1` for the fractional cantilever beam BVP. -/
theorem eqOn_of_isCantileverBVPSolution {α β γ δ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1))
    (hs₁ : IsCantileverBVPSolution α β γ δ h₁ x₁)
    (hs₂ : IsCantileverBVPSolution α β γ δ h₂ x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 1) := fun t ht ↦ sub_eq_zero.mp <|
  eqOn_zero_of_isCantileverBVPSolution_zero hα hβ hγ hδ
    ((isCantileverBVPSolution_sub hs₁ hs₂).congr_of_eqOn (h₂ := fun _ ↦ 0)
      (fun u hu ↦ by simp [hh hu]) (Set.eqOn_refl _ _)) t ht

/-- Full solution characterization for the inhomogeneous cantilever BVP on `Set.Icc 0 1`. -/
theorem isCantileverBVPSolution_iff_eqOn_cantileverGreenOp {α β γ δ : ℝ} {h x : ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsCantileverBVPSolution α β γ δ h x ↔ Set.EqOn x (cantileverGreenOp α β γ δ h) (Set.Icc 0 1) :=
  ⟨fun hx ↦ eqOn_of_isCantileverBVPSolution hα.1 hβ.1 hγ.1 hδ.1 (Set.eqOn_refl _ _) hx
      (isCantileverBVPSolution_cantileverGreenOp hα.1 hβ.1 hγ.1 hδ.1 hh),
    fun hx ↦ (isCantileverBVPSolution_cantileverGreenOp hα.1 hβ.1 hγ.1 hδ.1 hh).congr_of_eqOn
      (Set.eqOn_refl _ _) hx.symm⟩

/-- `cantileverGreen α β γ` is a Green's function for the four-term fractional cantilever BVP. -/
theorem isCantileverGreensFunction_cantileverGreen {α β γ δ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1) :
    IsCantileverGreensFunction α β γ δ (cantileverGreen α β γ) :=
  ⟨continuousOn_cantileverGreen hα.1 hβ.1 hγ.1, fun _ hh ↦
    isCantileverBVPSolution_cantileverGreenOp hα.1 hβ.1 hγ.1 hδ.1 hh⟩

/-- Kernel uniqueness characterization for `IsCantileverGreensFunction` on `[0, 1]^2`. -/
theorem isCantileverGreensFunction_iff_eqOn {α β γ δ : ℝ} {K : ℝ → ℝ → ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1) :
    IsCantileverGreensFunction α β γ δ K ↔
      ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K t s = cantileverGreen α β γ t s := by
  constructor
  · rintro ⟨hKc, hKbvp⟩
    exact eqOn_of_integral_kernel_eq hδ.1
      (fun t ht ↦ hKc.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
        ⟨ht, hs⟩)
      (fun t ht ↦ (continuousOn_cantileverGreen hα.1 hβ.1 hγ.1).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩)
      fun h hh t ht ↦ (isCantileverBVPSolution_iff_eqOn_cantileverGreenOp
        hα hβ hγ hδ hh).mp (hKbvp h hh) ht
  · intro hK
    refine ⟨(continuousOn_cantileverGreen hα.1 hβ.1 hγ.1).congr fun p hp ↦ hK p.1 hp.1 p.2 hp.2,
      fun h hh ↦ (isCantileverBVPSolution_cantileverGreenOp hα.1 hβ.1 hγ.1 hδ.1 hh).congr_of_eqOn
        (Set.eqOn_refl _ _) fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_⟩
    rw [Set.uIcc_of_le zero_le_one] at hs; rw [hK t ht s hs]

/-! ### 3. Theorem 4.2: Monotonicity and Positivity of the Cantilever Green's Kernel -/

private theorem hasDerivAt_cantileverGreen_left {α β γ s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : t ∈ Set.Ioo 0 s) :
    HasDerivAt (fun u ↦ cantileverGreen α β γ u s)
      ((t ^ (α + β - 1) / (β * γ * (β + γ))) * (γ * s ^ γ + β * (s ^ γ - t ^ γ))) t := by
  have hF_eq : (fun u ↦ cantileverGreen α β γ u s) =ᶠ[𝓝 t] fun u ↦
      u ^ (α + β) * (s ^ γ / (γ * β * (α + β))) -
        u ^ (α + β + γ) / (γ * (β + γ) * (α + β + γ)) := by
    filter_upwards [Iio_mem_nhds ht.2, Ioi_mem_nhds ht.1] with u hu1 hu2
    rw [cantileverGreen_of_le α β γ hu1.le,
      show u ^ (α + β + γ) = u ^ (α + β) * u ^ γ by rw [← Real.rpow_add hu2]]
    field_simp [hβ.ne', hγ.ne', (by linarith : α + β ≠ 0), (by linarith : β + γ ≠ 0),
      (by linarith : α + β + γ ≠ 0)]
  have hd := ((Real.hasDerivAt_rpow_const (p := α + β) (Or.inl ht.1.ne')).mul_const
    (s ^ γ / (γ * β * (α + β)))).sub
    ((Real.hasDerivAt_rpow_const (p := α + β + γ) (Or.inl ht.1.ne')).div_const
      (γ * (β + γ) * (α + β + γ)))
  refine (hd.congr_of_eventuallyEq hF_eq).congr_deriv ?_
  rw [show t ^ (α + β + γ - 1) = t ^ (α + β - 1) * t ^ γ by
    rw [← Real.rpow_add ht.1]; congr 1; ring]
  field_simp [hβ.ne', hγ.ne', (by linarith : α + β ≠ 0), (by linarith : β + γ ≠ 0),
    (by linarith : α + β + γ ≠ 0)]; ring

/-- Monotonicity of `t ↦ cantileverGreen α β γ t s` on `Set.Icc 0 1`. -/
theorem cantileverGreen_mono_left_Icc {α β γ s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : s ∈ Set.Icc 0 1) :
    MonotoneOn (fun t ↦ cantileverGreen α β γ t s) (Set.Icc 0 1) := by
  let G : ℝ → ℝ := fun t ↦ cantileverGreen α β γ t s
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    (continuousOn_cantileverGreen hα hβ hγ).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, hs⟩
  have h_left : MonotoneOn G (Set.Icc 0 s) := by
    rcases eq_or_lt_of_le hs.1 with rfl | _
    · intro x hx y hy _; rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (hG_cont.mono fun _ hx ↦ ⟨hx.1, hx.2.trans hs.2⟩)
        (fun t ht ↦ by
          have ht' : t ∈ Set.Ioo 0 s := by rwa [interior_Icc] at ht
          exact (hasDerivAt_cantileverGreen_left
            hα hβ hγ ht').differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hasDerivAt_cantileverGreen_left hα hβ hγ ht).deriv]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le _)
          (mul_pos (mul_pos hβ hγ) (add_pos hβ hγ)).le)
        (add_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hs.1 _))
          (mul_nonneg hβ.le (sub_nonneg.mpr (Real.rpow_le_rpow ht.1.le ht.2.le hγ.le))))
  have h_right : MonotoneOn G (Set.Icc s 1) := fun t₁ ht₁ t₂ ht₂ h₁₂ ↦ by
    dsimp only [G]
    rw [cantileverGreen_of_ge hα hβ hγ (hs.1.trans ht₁.1) ht₁.1,
      cantileverGreen_of_ge hα hβ hγ (hs.1.trans ht₂.1) ht₂.1]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (hs.1.trans ht₁.1) h₁₂ hα.le) (mul_pos hβ (add_pos hβ hγ)).le) _)
      (div_nonneg (Real.rpow_nonneg hs.1 _) hα.le)
  intro t₁ ht₁ t₂ ht₂ h₁₂
  rcases le_or_gt t₁ s with h₁s | hs₁
  · rcases le_or_gt t₂ s with h₂s | hs₂
    · exact h_left ⟨ht₁.1, h₁s⟩ ⟨ht₂.1, h₂s⟩ h₁₂
    · exact (h_left ⟨ht₁.1, h₁s⟩ ⟨hs.1, le_rfl⟩ h₁s).trans
        (h_right ⟨le_rfl, hs.2⟩ ⟨hs₂.le, ht₂.2⟩ hs₂.le)
  · exact h_right ⟨hs₁.le, ht₁.2⟩ ⟨hs₁.le.trans h₁₂, ht₂.2⟩ h₁₂

/-- Bounds `0 ≤ cantileverGreen α β γ t s ≤ cantileverGreen α β γ 1 s` for `α, β, γ ∈ Set.Ioc 0 1`
and `t, s ∈ Set.Icc 0 1`. -/
theorem cantileverGreen_bounds_Icc {α β γ t s : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1)
    (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ cantileverGreen α β γ t s ∧ cantileverGreen α β γ t s ≤ cantileverGreen α β γ 1 s := by
  have hm := cantileverGreen_mono_left_Icc hα.1 hβ.1 hγ.1 hs
  refine ⟨?_, hm ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
  simpa [cantileverGreen_zero_left α β γ hα.1 hβ.1 hs.1] using
    hm (left_mem_Icc.mpr zero_le_one) ht ht.1

/-- Strict interior positivity `0 < cantileverGreen α β γ t s` for `t, s ∈ Set.Ioc 0 1`. -/
theorem cantileverGreen_pos_of_mem_Ioc {α β γ t s : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hγ : γ ∈ Set.Ioc 0 1)
    (ht : t ∈ Set.Ioc 0 1) (hs : s ∈ Set.Ioc 0 1) :
    0 < cantileverGreen α β γ t s := by
  rcases le_total t s with hts | hst
  · rw [cantileverGreen_of_le α β γ hts]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos ht.1 _) hγ.1) (sub_pos.mpr <|
      (div_lt_div_of_pos_left (Real.rpow_pos_of_pos ht.1 γ)
        (mul_pos hβ.1 (add_pos hα.1 hβ.1)) (by nlinarith [hα.1, hβ.1, hγ.1])).trans_le
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1.le hts hγ.1.le)
          (mul_pos hβ.1 (add_pos hα.1 hβ.1)).le))
  · rw [cantileverGreen_of_ge hα.1 hβ.1 hγ.1 ht.1.le hst]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hs.1 _) hα.1) (sub_pos.mpr <|
      (div_lt_div_of_pos_left (Real.rpow_pos_of_pos hs.1 α)
        (mul_pos hβ.1 (add_pos hβ.1 hγ.1)) (by nlinarith [hα.1, hβ.1, hγ.1])).trans_le
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hs.1.le hst hα.1.le)
          (mul_pos hβ.1 (add_pos hβ.1 hγ.1)).le))

end Papers.arxiv_1411_5616
