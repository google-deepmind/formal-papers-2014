module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v2), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_6128.FbmErgodicity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Well-Posedness for Stochastic Lattice Dynamical Systems

This module formalizes Section 3 (Eqs. (9)–(12) and Proposition 1) of
Gu (2013/2014) (`arXiv:1408.6128v2`, lines 379–488):

1. Drift operators `sldsDrift` (`G(u) = -κ A u - λ u + f(u) + g` in Eq. (9)) and
   `rodeDrift` (`\tilde{G}(t, v) = G(v + W(t, ω))` in Eq. (12)), together with the pathwise
   equivalence between the integral SLDS Eq. (9), the integral RODE Eq. (11), and the
   differential RODE Eq. (12).
2. Repaired pathwise a priori energy estimate (Eq. (10) repaired: replacing the divergent
   unweighted coordinate-supremum series by the `ℓ²` path supremum `sup_{τ ∈ [0, T]} ‖W(τ, ω)‖`
   and restoring the `+ 1` constant and `‖u₀‖` term) and global existence and uniqueness on
   `[0, ∞)` (Proposition 1).

## Main declarations

* `Papers.«arxiv-1408.6128».sldsDrift`,
  `Papers.«arxiv-1408.6128».rodeDrift`: SLDS and conjugate RODE drift fields on `L2Z`.
* `Papers.«arxiv-1408.6128».IsSldsIntegralSolOn`,
  `Papers.«arxiv-1408.6128».IsRodeIntegralSolOn`,
  `Papers.«arxiv-1408.6128».IsRodeDiffSolOn`,
  `Papers.«arxiv-1408.6128».isSldsIntegralSolOn_iff_isRodeIntegralSolOn`,
  `Papers.«arxiv-1408.6128».isRodeIntegralSolOn_iff_isRodeDiffSolOn`: pathwise equivalence of
  Eqs. (9), (11), and (12).
* `Papers.«arxiv-1408.6128».noiseSupBound`,
  `Papers.«arxiv-1408.6128».rodeAprioriRadius`,
  `Papers.«arxiv-1408.6128».rode_apriori_bound_repaired`,
  `Papers.«arxiv-1408.6128».slds_apriori_bound_repaired`: repaired Eq. (10) a priori bounds.
* `Papers.«arxiv-1408.6128».rodeSol`,
  `Papers.«arxiv-1408.6128».sldsSol`,
  `Papers.«arxiv-1408.6128».proposition_existence_repaired`: global existence, uniqueness, and
  repaired Eq. (10) bound (Proposition 1).

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 379–488, Eqs. (9)–(12),
  Proposition 1):
  `sldsDrift`, `rodeDrift`, `isSldsIntegralSolOn_iff_isRodeIntegralSolOn`,
  `isRodeIntegralSolOn_iff_isRodeDiffSolOn`, `rode_apriori_bound_repaired`,
  `slds_apriori_bound_repaired`, `rodeSol`, `sldsSol`, `proposition_existence_repaired`.

## Formalization Notes

See `Papers/arxiv-1408.6128/README.md` (`## Formalization Notes`, Note 2 on Eq. (10) and proof
lines 448, 453, 476–480).
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

variable {f : ℤ → ℝ → ℝ}

/-! ### SLDS and conjugate RODE drift operators (Eqs. (9), (11), (12)) -/

section DriftAndEquivalence

/-- The deterministic SLDS drift field `G(x) = -κ A x - λ x + f(x) + g`. -/
noncomputable def sldsDrift (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g x : L2Z) : L2Z :=
  -κ • opA x - lam • x + nemytskii f x + g

lemma sldsDrift_def (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g x : L2Z) :
    sldsDrift κ lam f g x = -κ • opA x - lam • x + nemytskii f x + g := rfl

/-- The time-dependent conjugate RODE drift field
`\tilde{G}(t, v) = -κ A v - λ v + f(v + W(t, ω)) + g - κ A W(t, ω) - λ W(t, ω)`. -/
noncomputable def rodeDrift (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (ω : FbmPathSpace)
    (t : ℝ) (v : L2Z) : L2Z :=
  -κ • opA v - lam • v + nemytskii f (v + ω t) + g - κ • opA (ω t) - lam • ω t

lemma rodeDrift_def (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (ω : FbmPathSpace)
    (t : ℝ) (v : L2Z) :
    rodeDrift κ lam f g ω t v =
      -κ • opA v - lam • v + nemytskii f (v + ω t) + g - κ • opA (ω t) - lam • ω t := rfl

lemma rodeDrift_eq_sldsDrift (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (ω : FbmPathSpace)
    (t : ℝ) (v : L2Z) :
    rodeDrift κ lam f g ω t v = sldsDrift κ lam f g (v + ω t) := by
  simp only [rodeDrift, sldsDrift, map_add, smul_add, neg_smul]
  abel

lemma continuous_sldsDrift {κ lam L K p : ℝ} (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    Continuous (sldsDrift κ lam f g) := by
  unfold sldsDrift
  have h1 : Continuous (fun x : L2Z ↦ -κ • opA x) :=
    opA.continuous.const_smul (-κ)
  have h2 : Continuous (fun x : L2Z ↦ lam • x) :=
    continuous_id.const_smul lam
  exact ((h1.sub h2).add hf.continuous).add continuous_const

lemma continuous_rodeDrift {κ lam L K p : ℝ} (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (ω : FbmPathSpace) :
    Continuous (fun q : ℝ × L2Z ↦ rodeDrift κ lam f g ω q.1 q.2) := by
  have harg : Continuous (fun q : ℝ × L2Z ↦ q.2 + ω q.1) :=
    continuous_snd.add ((map_continuous ω).comp continuous_fst)
  have hcomp : Continuous (fun q : ℝ × L2Z ↦ sldsDrift κ lam f g (q.2 + ω q.1)) :=
    Continuous.comp (continuous_sldsDrift hf g) harg
  simpa only [rodeDrift_eq_sldsDrift] using hcomp

lemma continuousOn_rodeDrift_comp {κ lam L K p : ℝ} (hf : IsDissipativeNonlinearity f L K p)
    (g : L2Z) (ω : FbmPathSpace) {s : Set ℝ} {v : ℝ → L2Z} (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ rodeDrift κ lam f g ω t (v t)) s := by
  intro t ht
  have harg : ContinuousWithinAt (fun r : ℝ ↦ v r + ω r) s t :=
    (hv t ht).add (map_continuous ω).continuousWithinAt
  have hcomp : ContinuousWithinAt (fun r : ℝ ↦ sldsDrift κ lam f g (v r + ω r)) s t :=
    ContinuousAt.comp_continuousWithinAt (continuous_sldsDrift hf g).continuousAt harg
  simpa only [rodeDrift_eq_sldsDrift] using hcomp

/-- Integral solution predicate for the conjugate RODE on `[0, T]`. -/
def IsRodeIntegralSolOn (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (ω : FbmPathSpace)
    (u₀ : L2Z) (T : ℝ) (v : ℝ → L2Z) : Prop :=
  ContinuousOn v (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, v t = u₀ + ∫ s in (0 : ℝ)..t, rodeDrift κ lam f g ω s (v s)

/-- Differential solution predicate for the conjugate RODE on `[0, T]`. -/
def IsRodeDiffSolOn (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (ω : FbmPathSpace)
    (u₀ : L2Z) (T : ℝ) (v : ℝ → L2Z) : Prop :=
  v 0 = u₀ ∧ ContinuousOn v (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt v (rodeDrift κ lam f g ω t (v t)) (Icc 0 T) t

/-- Integral solution predicate for the SLDS on `[0, T]`. -/
def IsSldsIntegralSolOn (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (ω : FbmPathSpace)
    (u₀ : L2Z) (T : ℝ) (u : ℝ → L2Z) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = u₀ + (∫ s in (0 : ℝ)..t, sldsDrift κ lam f g (u s)) + ω t

/-- Pathwise conjugacy between SLDS integral solutions and conjugate RODE integral solutions on
`[0, T]` via `v(t) = u(t) - W(t, ω)`. -/
theorem isSldsIntegralSolOn_iff_isRodeIntegralSolOn (κ lam : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z)
    (ω : FbmPathSpace) (u₀ : L2Z) (T : ℝ) (u : ℝ → L2Z) :
    IsSldsIntegralSolOn κ lam f g ω u₀ T u ↔
      IsRodeIntegralSolOn κ lam f g ω u₀ T (fun t ↦ u t - ω t) := by
  have h_eq : ∀ t : ℝ, sldsDrift κ lam f g (u t) = rodeDrift κ lam f g ω t (u t - ω t) := by
    intro t
    rw [rodeDrift_eq_sldsDrift, sub_add_cancel]
  constructor
  · rintro ⟨hu_cont, hu_int⟩
    refine ⟨hu_cont.sub (map_continuous ω).continuousOn, fun t ht ↦ ?_⟩
    dsimp only
    rw [hu_int t ht]
    simp_rw [h_eq]
    abel
  · rintro ⟨hv_cont, hv_int⟩
    have hu_eq : u = fun t ↦ (u t - ω t) + ω t := funext fun t ↦ (sub_add_cancel _ _).symm
    refine ⟨hu_eq ▸ hv_cont.add (map_continuous ω).continuousOn, fun t ht ↦ ?_⟩
    have hvt := hv_int t ht
    simp_rw [← h_eq] at hvt
    calc
      u t = (u t - ω t) + ω t := (sub_add_cancel _ _).symm
      _ = u₀ + (∫ s in (0 : ℝ)..t, sldsDrift κ lam f g (u s)) + ω t := by rw [hvt]

/-- Equivalence between integral and differential solutions of the conjugate RODE on `[0, T]`
via the fundamental theorem of calculus when `0 ≤ T`. -/
theorem isRodeIntegralSolOn_iff_isRodeDiffSolOn {κ lam L K p : ℝ}
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    (u₀ : L2Z) {T : ℝ} (hT : 0 ≤ T) (v : ℝ → L2Z) :
    IsRodeIntegralSolOn κ lam f g ω u₀ T v ↔ IsRodeDiffSolOn κ lam f g ω u₀ T v := by
  constructor
  · rintro ⟨hv_cont, hv_int⟩
    have hg_cont : ContinuousOn (fun s ↦ rodeDrift κ lam f g ω s (v s)) (Icc 0 T) :=
      continuousOn_rodeDrift_comp hf g ω hv_cont
    have hv0 : v 0 = u₀ := by
      have h0 := hv_int 0 ⟨le_rfl, hT⟩
      simpa using h0
    refine ⟨hv0, hv_cont, fun t ht ↦ ?_⟩
    have hint : IntervalIntegrable (fun s ↦ rodeDrift κ lam f g ω s (v s)) volume 0 t :=
      (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hftc := intervalIntegral.integral_hasDerivWithinAt_right hint (s := Icc 0 T) (t := Icc 0 T)
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont.continuousWithinAt ht)
    have hshift := hftc.const_add u₀
    refine hshift.congr_of_eventuallyEq ?_ (by rw [hv_int t ht])
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hv_int s hs
  · rintro ⟨hv0, hv_cont, hv_deriv⟩
    have hg_cont : ContinuousOn (fun s ↦ rodeDrift κ lam f g ω s (v s)) (Icc 0 T) :=
      continuousOn_rodeDrift_comp hf g ω hv_cont
    refine ⟨hv_cont, fun t ht ↦ ?_⟩
    have hint : IntervalIntegrable (fun s ↦ rodeDrift κ lam f g ω s (v s)) volume 0 t :=
      (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hv_cont.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ by
        have hs' : s ∈ Icc 0 T := ⟨hs.1.le, le_trans hs.2.le ht.2⟩
        exact ((hv_deriv s hs').mono (Icc_subset_Icc le_rfl ht.2)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2))
      hint
    rw [hsub, hv0, add_sub_cancel]

end DriftAndEquivalence

/-! ### Repaired a priori bounds (Eq. (10)) and Grönwall helpers -/

section AprioriAndGronwall

lemma hasDerivWithinAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {v' : E} {s : Set ℝ} {t : ℝ} (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ ‖v r‖ ^ 2) (2 * ⟪v t, v'⟫) s t := by
  have hinner : HasDerivWithinAt (fun r ↦ ⟪v r, v r⟫) (⟪v t, v'⟫ + ⟪v', v t⟫) s t :=
    hv.inner ℝ hv
  have h2 : ⟪v t, v'⟫ + ⟪v', v t⟫ = 2 * ⟪v t, v'⟫ := by
    rw [real_inner_comm v' (v t)]; ring
  simpa only [real_inner_self_eq_norm_sq, h2] using hinner

lemma exp_mul_le_of_hasDerivWithinAt_Icc {a b c : ℝ} (hab : a ≤ b) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hy_le : ∀ t ∈ Icc a b, y' t ≤ -c * y t) :
    ∀ t ∈ Icc a b, y t ≤ y a * Real.exp (-c * (t - a)) := by
  let z : ℝ → ℝ := fun t ↦ Real.exp (c * t) * y t
  have hz_cont : ContinuousOn z (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy_cont
  have hz_anti : AntitoneOn z (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hz_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hy_at : HasDerivAt y (y' t) t := (hy_deriv t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hexp_at : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
        simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (c * t)).comp t
          ((hasDerivAt_id' t).const_mul c)
      exact (hexp_at.mul hy_at).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have hy_at : HasDerivAt y (y' t) t := (hy_deriv t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hexp_at : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
        simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (c * t)).comp t
          ((hasDerivAt_id' t).const_mul c)
      have hz_at : HasDerivAt z (Real.exp (c * t) * c * y t + Real.exp (c * t) * y' t) t :=
        hexp_at.mul hy_at
      rw [hz_at.deriv]
      have hnonpos : y' t + c * y t ≤ 0 := by linarith [hy_le t ht']
      calc
        Real.exp (c * t) * c * y t + Real.exp (c * t) * y' t
            = Real.exp (c * t) * (y' t + c * y t) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos
  intro t ht
  have hza := hz_anti ⟨le_rfl, hab⟩ ht ht.1
  dsimp [z] at hza
  calc
    y t = Real.exp (-c * t) * (Real.exp (c * t) * y t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-c * t) * (Real.exp (c * a) * y a) :=
          mul_le_mul_of_nonneg_left hza (Real.exp_pos _).le
    _ = y a * Real.exp (-c * (t - a)) := by
          rw [mul_comm (Real.exp (c * a)), ← mul_assoc, mul_comm (Real.exp (-c * t)),
            mul_assoc, ← Real.exp_add]
          congr 2; ring

/-- Path supremum `sup_{τ ∈ [0, T]} ‖W(τ, ω)‖` replacing the divergent unweighted coordinate
supremum series in the a priori estimate. -/
noncomputable def noiseSupBound (ω : FbmPathSpace) (T : ℝ) : ℝ :=
  sSup ((fun τ : ℝ ↦ ‖ω τ‖) '' Icc 0 T)

lemma noiseSupBound_nonneg (ω : FbmPathSpace) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ noiseSupBound ω T := by
  have hmem : ‖ω 0‖ ∈ (fun τ : ℝ ↦ ‖ω τ‖) '' Icc 0 T := ⟨0, ⟨le_rfl, hT⟩, rfl⟩
  have hbdd : BddAbove ((fun τ : ℝ ↦ ‖ω τ‖) '' Icc 0 T) :=
    (isCompact_Icc.image (continuous_norm.comp (map_continuous ω))).bddAbove
  exact le_trans (norm_nonneg _) (le_csSup hbdd hmem)

lemma norm_le_noiseSupBound (ω : FbmPathSpace) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ω t‖ ≤ noiseSupBound ω T := by
  have hbdd : BddAbove ((fun τ : ℝ ↦ ‖ω τ‖) '' Icc 0 T) :=
    (isCompact_Icc.image (continuous_norm.comp (map_continuous ω))).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Repaired pathwise a priori radius for the conjugate RODE on `[0, T]`. -/
noncomputable def rodeAprioriRadius (κ lam L K p : ℝ) (g u₀ : L2Z) (ω : FbmPathSpace)
    (T : ℝ) : ℝ :=
  ‖u₀‖ + (K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T) /
    (2 * Real.sqrt (lam * L))

lemma rodeAprioriRadius_def (κ lam L K p : ℝ) (g u₀ : L2Z) (ω : FbmPathSpace) (T : ℝ) :
    rodeAprioriRadius κ lam L K p g u₀ ω T =
      ‖u₀‖ + (K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T) /
        (2 * Real.sqrt (lam * L)) := rfl

lemma rodeAprioriRadius_nonneg {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hL : 0 < L)
    (hK : 0 < K) (g u₀ : L2Z) (ω : FbmPathSpace) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ rodeAprioriRadius κ lam L K p g u₀ ω T := by
  unfold rodeAprioriRadius
  have hw := noiseSupBound_nonneg ω hT
  have hden : 0 < 2 * Real.sqrt (lam * L) := by positivity
  have hnum : 0 ≤ K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T := by
    have : 0 ≤ (noiseSupBound ω T) ^ p := Real.rpow_nonneg hw p
    positivity
  linarith [norm_nonneg u₀, div_nonneg hnum hden.le]

lemma inner_rodeDrift_le {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (x : L2Z) :
    2 * ⟪x, rodeDrift κ lam f g ω t x⟫ ≤
      -2 * lam * ‖x‖ ^ 2 +
        (K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T) ^ 2 /
          (2 * L) := by
  have hpos_L := hf.pos_L
  set C : ℝ := K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T
  have hsplit : rodeDrift κ lam f g ω t x =
      (-κ • opA x - lam • x + (nemytskii f (x + ω t) - nemytskii f (ω t))) +
        (nemytskii f (ω t) + g - κ • opA (ω t) - lam • ω t) := by
    unfold rodeDrift
    abel
  have hdiss : ⟪x, nemytskii f (x + ω t) - nemytskii f (ω t)⟫ ≤ -L * ‖x‖ ^ 2 := by
    simpa [add_sub_cancel_right] using hf.dissipative (x + ω t) (ω t)
  have hA : 0 ≤ κ * ⟪x, opA x⟫ :=
    mul_nonneg hκ.le (by rw [real_inner_comm]; exact inner_opA_self_nonneg x)
  have hrem_norm : ‖nemytskii f (ω t) + g - κ • opA (ω t) - lam • ω t‖ ≤ C := by
    have hw_le : ‖ω t‖ ≤ noiseSupBound ω T := norm_le_noiseSupBound ω ht
    have hw_nonneg : 0 ≤ noiseSupBound ω T := noiseSupBound_nonneg ω hT
    have hp_nonneg : 0 ≤ p := le_trans zero_le_one hf.one_le_p
    calc
      ‖nemytskii f (ω t) + g - κ • opA (ω t) - lam • ω t‖
          ≤ ‖nemytskii f (ω t) + g - κ • opA (ω t)‖ + ‖lam • ω t‖ := norm_sub_le _ _
      _ ≤ (‖nemytskii f (ω t) + g‖ + ‖κ • opA (ω t)‖) + ‖lam • ω t‖ := by
            gcongr; exact norm_sub_le _ _
      _ ≤ (‖nemytskii f (ω t)‖ + ‖g‖ + ‖κ • opA (ω t)‖) + ‖lam • ω t‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ K * (1 + ‖ω t‖ ^ p) + ‖g‖ + κ * (4 * ‖ω t‖) + lam * ‖ω t‖ := by
            have h1 := hf.norm_nemytskii_le (ω t)
            have h2 : ‖κ • opA (ω t)‖ ≤ κ * (4 * ‖ω t‖) := by
              rw [norm_smul, Real.norm_of_nonneg hκ.le]
              exact mul_le_mul_of_nonneg_left (norm_opA_le _) hκ.le
            have h3 : ‖lam • ω t‖ = lam * ‖ω t‖ := by
              rw [norm_smul, Real.norm_of_nonneg hlam.le]
            linarith
      _ ≤ K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T := by
            have hrp : ‖ω t‖ ^ p ≤ (noiseSupBound ω T) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hw_le hp_nonneg
            have hK_le : K * (1 + ‖ω t‖ ^ p) ≤ K * (1 + (noiseSupBound ω T) ^ p) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hrp) hf.pos_K.le
            nlinarith
  have hcs : ⟪x, nemytskii f (ω t) + g - κ • opA (ω t) - lam • ω t⟫ ≤ ‖x‖ * C :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg x))
  have hinner_tot : ⟪x, rodeDrift κ lam f g ω t x⟫ ≤ -(lam + L) * ‖x‖ ^ 2 + ‖x‖ * C := by
    rw [hsplit, inner_add_right, inner_add_right,
      inner_sub_right x (-κ • opA x) (lam • x),
      neg_smul, inner_neg_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith
  have hyoung : 2 * (‖x‖ * C) ≤ 2 * L * ‖x‖ ^ 2 + C ^ 2 / (2 * L) := by
    have hpos2L : 0 < 2 * L := by positivity
    rw [← sub_nonneg]
    have hsq : 0 ≤ (2 * L * ‖x‖ - C) ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) hpos2L.le
    refine hsq.trans_eq ?_
    field_simp [hpos2L.ne']
    ring
  linarith

/-- Repaired pathwise a priori estimate for any differential solution `v` of the conjugate RODE
on `[0, T]`. -/
theorem rode_apriori_bound_repaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    {u₀ : L2Z} {T : ℝ} (hT : 0 ≤ T) {v : ℝ → L2Z}
    (hv : IsRodeDiffSolOn κ lam f g ω u₀ T v) :
    ∀ t ∈ Icc 0 T, ‖v t‖ ≤ rodeAprioriRadius κ lam L K p g u₀ ω T := by
  have hpos_L := hf.pos_L
  set C : ℝ := K * (1 + (noiseSupBound ω T) ^ p) + ‖g‖ + (4 * κ + lam) * noiseSupBound ω T
  set E₀ : ℝ := C ^ 2 / (4 * lam * L)
  let y : ℝ → ℝ := fun t ↦ ‖v t‖ ^ 2 - E₀
  let y' : ℝ → ℝ := fun t ↦ 2 * ⟪v t, rodeDrift κ lam f g ω t (v t)⟫
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    ((continuous_norm.comp_continuousOn hv.2.1).pow 2).sub continuousOn_const
  have hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t := fun t ht ↦
    (hasDerivWithinAt_norm_sq (hv.2.2 t ht)).sub_const E₀
  have hy_le : ∀ t ∈ Icc 0 T, y' t ≤ -(2 * lam) * y t := by
    intro t ht
    have hdrift := inner_rodeDrift_le hκ hlam hf g ω hT ht (v t)
    have hE : 2 * lam * E₀ = C ^ 2 / (2 * L) := by
      dsimp [E₀]
      field_simp [hlam.ne', hpos_L.ne']
      ring
    dsimp [y', y]
    linarith
  have hgron := exp_mul_le_of_hasDerivWithinAt_Icc hT hy_cont hy_deriv hy_le
  intro t ht
  have hyt := hgron t ht
  have hy0 : y 0 ≤ ‖u₀‖ ^ 2 := by
    dsimp [y]
    rw [hv.1]
    have hE_nonneg : 0 ≤ E₀ := by dsimp [E₀]; positivity
    linarith
  have hexp_le : Real.exp (-(2 * lam) * (t - 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hnorm_sq : ‖v t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + E₀ := by
    have h1 : y t ≤ ‖u₀‖ ^ 2 :=
      hyt.trans ((mul_le_mul_of_nonneg_right hy0 (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (sq_nonneg _) hexp_le))
    dsimp [y] at h1
    linarith
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hw := noiseSupBound_nonneg ω hT
    have : 0 ≤ (noiseSupBound ω T) ^ p := Real.rpow_nonneg hw p
    have := hf.pos_K
    positivity
  have hrad_sq : ‖u₀‖ ^ 2 + E₀ ≤ (rodeAprioriRadius κ lam L K p g u₀ ω T) ^ 2 := by
    unfold rodeAprioriRadius
    have hsqrt_sq : (2 * Real.sqrt (lam * L)) ^ 2 = 4 * lam * L := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hE_eq : E₀ = (C / (2 * Real.sqrt (lam * L))) ^ 2 := by
      rw [div_pow, hsqrt_sq]
    change ‖u₀‖ ^ 2 + E₀ ≤ (‖u₀‖ + C / (2 * Real.sqrt (lam * L))) ^ 2
    rw [hE_eq]
    have hdiv_nonneg : 0 ≤ C / (2 * Real.sqrt (lam * L)) := by positivity
    nlinarith [norm_nonneg u₀]
  have hrad_nonneg := rodeAprioriRadius_nonneg (p := p) hκ hlam hpos_L hf.pos_K g u₀ ω hT
  exact (abs_le_of_sq_le_sq' (hnorm_sq.trans hrad_sq) hrad_nonneg).2

/-- Repaired pathwise a priori bound for any integral solution `u` of the SLDS on `[0, T]`. -/
theorem slds_apriori_bound_repaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    {u₀ : L2Z} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → L2Z}
    (hu : IsSldsIntegralSolOn κ lam f g ω u₀ T u) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ rodeAprioriRadius κ lam L K p g u₀ ω T + noiseSupBound ω T := by
  have hv_int := (isSldsIntegralSolOn_iff_isRodeIntegralSolOn κ lam f g ω u₀ T u).mp hu
  have hv_diff := (isRodeIntegralSolOn_iff_isRodeDiffSolOn hf g ω u₀ hT _).mp hv_int
  have hv_bd := rode_apriori_bound_repaired hκ hlam hf g ω hT hv_diff
  intro t ht
  calc
    ‖u t‖ = ‖(u t - ω t) + ω t‖ := by rw [sub_add_cancel]
    _ ≤ ‖u t - ω t‖ + ‖ω t‖ := norm_add_le _ _
    _ ≤ rodeAprioriRadius κ lam L K p g u₀ ω T + noiseSupBound ω T :=
          add_le_add (hv_bd t ht) (norm_le_noiseSupBound ω ht)

end AprioriAndGronwall

/-! ### Global existence and uniqueness (Proposition 1) -/

section GlobalExistence

lemma rodeDrift_local_bounds {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    {T : ℝ} (hT : 0 ≤ T) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (M_b L_b : ℝ≥0), 0 < M_b ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : L2Z) R, ‖rodeDrift κ lam f g ω t x‖ ≤ M_b) ∧
      (∀ t ∈ Icc 0 T, LipschitzOnWith L_b (rodeDrift κ lam f g ω t) (closedBall (0 : L2Z) R)) := by
  have hw_nonneg : 0 ≤ noiseSupBound ω T := noiseSupBound_nonneg ω hT
  have hp_nonneg : 0 ≤ p := le_trans zero_le_one hf.one_le_p
  let B : ℝ := R + noiseSupBound ω T
  have hB_nonneg : 0 ≤ B := by positivity
  let L_val : ℝ := 4 * κ + lam + K * (1 + B ^ p)
  let M_val : ℝ := 1 + (4 * κ + lam) * R + K * (1 + B ^ p) +
    ‖g‖ + (4 * κ + lam) * noiseSupBound ω T
  have hL_pos : 0 < L_val := by have := hf.pos_K; positivity
  have hM_pos : 0 < M_val := by have := hf.pos_K; positivity
  refine ⟨M_val.toNNReal, L_val.toNNReal, Real.toNNReal_pos.mpr hM_pos, ?_, ?_⟩
  · intro t ht x hx
    rw [Real.coe_toNNReal M_val hM_pos.le]
    have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
    have hw_le : ‖ω t‖ ≤ noiseSupBound ω T := norm_le_noiseSupBound ω ht
    have hxB : ‖x + ω t‖ ≤ B := (norm_add_le _ _).trans (add_le_add hxR hw_le)
    have hsplit : rodeDrift κ lam f g ω t x =
        (-κ • opA x - lam • x) + nemytskii f (x + ω t) + g - κ • opA (ω t) - lam • ω t := by
      unfold rodeDrift; abel
    rw [hsplit]
    have h1 : ‖-κ • opA x - lam • x‖ ≤ (4 * κ + lam) * R := by
      calc
        ‖-κ • opA x - lam • x‖ ≤ ‖-κ • opA x‖ + ‖lam • x‖ := norm_sub_le _ _
        _ = κ * ‖opA x‖ + lam * ‖x‖ := by
              rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hκ.le,
                Real.norm_of_nonneg hlam.le]
        _ ≤ κ * (4 * R) + lam * R := by
              gcongr; exact (norm_opA_le x).trans (mul_le_mul_of_nonneg_left hxR (by norm_num))
        _ = (4 * κ + lam) * R := by ring
    have h2 : ‖nemytskii f (x + ω t)‖ ≤ K * (1 + B ^ p) :=
      (hf.norm_nemytskii_le _).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) hxB hp_nonneg))
          hf.pos_K.le)
    have h3 : ‖κ • opA (ω t)‖ ≤ 4 * κ * noiseSupBound ω T := by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      have h4w := (norm_opA_le (ω t)).trans (mul_le_mul_of_nonneg_left hw_le (by norm_num))
      exact (mul_le_mul_of_nonneg_left h4w hκ.le).trans_eq (by ring)
    have h4 : ‖lam • ω t‖ ≤ lam * noiseSupBound ω T := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      exact mul_le_mul_of_nonneg_left hw_le hlam.le
    have htri : ‖(-κ • opA x - lam • x) + nemytskii f (x + ω t) + g - κ • opA (ω t) - lam • ω t‖ ≤
        ‖-κ • opA x - lam • x‖ + ‖nemytskii f (x + ω t)‖ + ‖g‖ + ‖κ • opA (ω t)‖ +
          ‖lam • ω t‖ := by
      calc
        _ ≤ ‖(-κ • opA x - lam • x) + nemytskii f (x + ω t) + g - κ • opA (ω t)‖ +
              ‖lam • ω t‖ := norm_sub_le _ _
        _ ≤ ‖(-κ • opA x - lam • x) + nemytskii f (x + ω t) + g‖ + ‖κ • opA (ω t)‖ +
              ‖lam • ω t‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖(-κ • opA x - lam • x) + nemytskii f (x + ω t)‖ + ‖g‖ + ‖κ • opA (ω t)‖ +
              ‖lam • ω t‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ _ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
    dsimp [M_val]
    linarith
  · intro t ht
    have hw_le : ‖ω t‖ ≤ noiseSupBound ω T := norm_le_noiseSupBound ω ht
    have hlip_f := hf.lipschitzOnWith_closedBall hB_nonneg
    rw [lipschitzOnWith_iff_norm_sub_le, Real.coe_toNNReal L_val hL_pos.le]
    intro x hx y hy
    have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
    have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hy
    have hxB : x + ω t ∈ closedBall (0 : L2Z) B := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add hxR hw_le)
    have hyB : y + ω t ∈ closedBall (0 : L2Z) B := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add hyR hw_le)
    have hdiff : rodeDrift κ lam f g ω t x - rodeDrift κ lam f g ω t y =
        -κ • opA (x - y) - lam • (x - y) + (nemytskii f (x + ω t) - nemytskii f (y + ω t)) := by
      unfold rodeDrift
      rw [map_sub, smul_sub, smul_sub]
      abel
    rw [hdiff]
    have h1 : ‖-κ • opA (x - y) - lam • (x - y)‖ ≤ (4 * κ + lam) * ‖x - y‖ := by
      calc
        ‖-κ • opA (x - y) - lam • (x - y)‖ ≤ ‖-κ • opA (x - y)‖ + ‖lam • (x - y)‖ :=
          norm_sub_le _ _
        _ = κ * ‖opA (x - y)‖ + lam * ‖x - y‖ := by
              rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hκ.le,
                Real.norm_of_nonneg hlam.le]
        _ ≤ κ * (4 * ‖x - y‖) + lam * ‖x - y‖ := by gcongr; exact norm_opA_le _
        _ = (4 * κ + lam) * ‖x - y‖ := by ring
    have h2 : ‖nemytskii f (x + ω t) - nemytskii f (y + ω t)‖ ≤
        K * (1 + B ^ p) * ‖x - y‖ := by
      have h := lipschitzOnWith_iff_norm_sub_le.mp hlip_f hxB hyB
      rw [add_sub_add_right_eq_sub] at h
      exact h
    calc
      ‖-κ • opA (x - y) - lam • (x - y) + (nemytskii f (x + ω t) - nemytskii f (y + ω t))‖
          ≤ ‖-κ • opA (x - y) - lam • (x - y)‖ +
              ‖nemytskii f (x + ω t) - nemytskii f (y + ω t)‖ := norm_add_le _ _
      _ ≤ (4 * κ + lam) * ‖x - y‖ + K * (1 + B ^ p) * ‖x - y‖ := add_le_add h1 h2
      _ = L_val * ‖x - y‖ := by dsimp [L_val]; ring

lemma unique_isRodeDiffSolOn {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    {u₀ : L2Z} {T : ℝ} (hT : 0 ≤ T) {v₁ v₂ : ℝ → L2Z}
    (hv₁ : IsRodeDiffSolOn κ lam f g ω u₀ T v₁) (hv₂ : IsRodeDiffSolOn κ lam f g ω u₀ T v₂) :
    ∀ t ∈ Icc 0 T, v₁ t = v₂ t := by
  let R := rodeAprioriRadius κ lam L K p g u₀ ω T
  have hR := rodeAprioriRadius_nonneg (p := p) hκ hlam hf.pos_L hf.pos_K g u₀ ω hT
  obtain ⟨_, L_b, _, _, hlip⟩ := rodeDrift_local_bounds hκ hlam hf g ω hT hR
  have hb₁ := rode_apriori_bound_repaired hκ hlam hf g ω hT hv₁
  have hb₂ := rode_apriori_bound_repaired hκ hlam hf g ω hT hv₂
  exact ODE_solution_unique_of_mem_Icc_right
    (s := fun _ ↦ closedBall (0 : L2Z) R)
    (fun t ht ↦ hlip t (Ico_subset_Icc_self ht))
    hv₁.2.1
    (fun t ht ↦ (hv₁.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2,
        fun s hs ↦ ⟨le_trans ht.1 hs.2, hs.1.le⟩⟩))
    (fun t ht ↦ by rw [mem_closedBall, dist_zero_right]; exact hb₁ t (Ico_subset_Icc_self ht))
    hv₂.2.1
    (fun t ht ↦ (hv₂.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2,
        fun s hs ↦ ⟨le_trans ht.1 hs.2, hs.1.le⟩⟩))
    (fun t ht ↦ by rw [mem_closedBall, dist_zero_right]; exact hb₂ t (Ico_subset_Icc_self ht))
    (hv₁.1.trans hv₂.1.symm)

lemma exists_isRodeDiffSolOn {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    (u₀ : L2Z) {T : ℝ} (hT : 0 ≤ T) :
    ∃ v : ℝ → L2Z, IsRodeDiffSolOn κ lam f g ω u₀ T v := by
  let R := rodeAprioriRadius κ lam L K p g u₀ ω T
  have hR := rodeAprioriRadius_nonneg (p := p) hκ hlam hf.pos_L hf.pos_K g u₀ ω hT
  obtain ⟨M_b, L_b, hM_pos, hnorm_b, hlip_b⟩ :=
    rodeDrift_local_bounds hκ hlam hf g ω hT (by positivity : 0 ≤ R + 1)
  let δ : ℝ := 1 / (M_b : ℝ)
  have hδ_pos : 0 < δ := one_div_pos.mpr (by exact_mod_cast hM_pos)
  have hstep : ∀ (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hwidth : b - a ≤ δ)
      (x_a : L2Z) (hxa : ‖x_a‖ ≤ R),
      ∃ α : ℝ → L2Z, α a = x_a ∧ ContinuousOn α (Icc a b) ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt α (rodeDrift κ lam f g ω t (α t)) (Icc a b) t := by
    intro a b ha0 hab hbT hwidth x_a hxa
    have hball_sub : closedBall x_a 1 ⊆ closedBall (0 : L2Z) (R + 1) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_closedBall, dist_zero_right]
      calc
        ‖y‖ = ‖(y - x_a) + x_a‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x_a‖ + ‖x_a‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add hy hxa
        _ = R + 1 := add_comm _ _
    have hsub_Icc : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
    have hpl : IsPicardLindelof (fun t x ↦ rodeDrift κ lam f g ω t x)
        (⟨a, ⟨le_rfl, hab⟩⟩ : Icc a b) x_a 1 0 M_b L_b :=
      { lipschitzOnWith := fun t ht ↦ (hlip_b t (hsub_Icc ht)).mono hball_sub
        continuousOn := fun x _ ↦ continuousOn_rodeDrift_comp hf g ω continuousOn_const
        norm_le := fun t ht x hx ↦ hnorm_b t (hsub_Icc ht) x (hball_sub hx)
        mul_max_le := by
          have hM_ne : (M_b : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
          dsimp only
          rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_one, NNReal.coe_zero,
            sub_zero]
          calc
            (M_b : ℝ) * (b - a) ≤ (M_b : ℝ) * δ :=
              mul_le_mul_of_nonneg_left hwidth M_b.coe_nonneg
            _ = 1 := mul_one_div_cancel hM_ne }
    obtain ⟨α, hαa, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, hαa, fun t ht ↦ (hαd t ht).continuousWithinAt, hαd⟩
  have hind : ∀ n : ℕ, ∃ v : ℝ → L2Z,
      IsRodeDiffSolOn κ lam f g ω u₀ (min T ((n : ℝ) * δ)) v := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, min_eq_right hT]
        refine ⟨fun _ ↦ u₀, rfl, continuousOn_const, fun t ht ↦ ?_⟩
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0
        have hsub : Icc (0 : ℝ) 0 = insert 0 ∅ := by
          rw [Icc_self, insert_empty_eq]
        rw [hsub, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_insert_self]
        exact HasFDerivWithinAt.empty
    | succ n ih =>
        obtain ⟨v_n, hv_n⟩ := ih
        let t₁ : ℝ := min T ((n : ℝ) * δ)
        let t₂ : ℝ := min T (((n + 1 : ℕ) : ℝ) * δ)
        have ht₁_nonneg : 0 ≤ t₁ := le_min hT (by positivity)
        have ht₁_le_t₂ : t₁ ≤ t₂ := by
          refine min_le_min le_rfl ?_
          have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          exact mul_le_mul_of_nonneg_right this hδ_pos.le
        have ht₂_le_T : t₂ ≤ T := min_le_left _ _
        have hwidth : t₂ - t₁ ≤ δ := by
          rcases le_total T ((n : ℝ) * δ) with hTn | hTn
          · have h1 : t₁ = T := min_eq_left hTn
            have h2 : t₂ = T := min_eq_left (hTn.trans (by
              have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
              exact mul_le_mul_of_nonneg_right this hδ_pos.le))
            rw [h2, h1, sub_self]; exact hδ_pos.le
          · have h1 : t₁ = (n : ℝ) * δ := min_eq_right hTn
            have h2 : t₂ ≤ ((n + 1 : ℕ) : ℝ) * δ := min_le_right _ _
            have hcast : ((n + 1 : ℕ) : ℝ) * δ - (n : ℝ) * δ = δ := by push_cast; ring
            linarith
        have hv_n_bound : ‖v_n t₁‖ ≤ R := by
          have hb := rode_apriori_bound_repaired hκ hlam hf g ω ht₁_nonneg hv_n t₁
            ⟨ht₁_nonneg, le_rfl⟩
          refine hb.trans ?_
          change rodeAprioriRadius κ lam L K p g u₀ ω t₁ ≤
            rodeAprioriRadius κ lam L K p g u₀ ω T
          unfold rodeAprioriRadius
          have hsup_mono : noiseSupBound ω t₁ ≤ noiseSupBound ω T := by
            refine csSup_le ((nonempty_Icc.mpr ht₁_nonneg).image _) ?_
            rintro _ ⟨τ, hτ, rfl⟩
            exact norm_le_noiseSupBound ω ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
          have hp_nonneg : 0 ≤ p := le_trans zero_le_one hf.one_le_p
          have hrp : (noiseSupBound ω t₁) ^ p ≤ (noiseSupBound ω T) ^ p :=
            Real.rpow_le_rpow (noiseSupBound_nonneg ω ht₁_nonneg) hsup_mono hp_nonneg
          have hK_nonneg : 0 ≤ K := hf.pos_K.le
          have h4k_nonneg : 0 ≤ 4 * κ + lam := by positivity
          have hden_nonneg : 0 ≤ 2 * Real.sqrt (lam * L) := by positivity
          have hnum : K * (1 + noiseSupBound ω t₁ ^ p) + ‖g‖ +
              (4 * κ + lam) * noiseSupBound ω t₁ ≤
              K * (1 + noiseSupBound ω T ^ p) + ‖g‖ +
              (4 * κ + lam) * noiseSupBound ω T := by
            have hK_mul : K * (1 + noiseSupBound ω t₁ ^ p) ≤
                K * (1 + noiseSupBound ω T ^ p) :=
              mul_le_mul_of_nonneg_left (by linarith) hK_nonneg
            have h4k_mul : (4 * κ + lam) * noiseSupBound ω t₁ ≤
                (4 * κ + lam) * noiseSupBound ω T :=
              mul_le_mul_of_nonneg_left hsup_mono h4k_nonneg
            linarith
          exact add_le_add le_rfl (div_le_div_of_nonneg_right hnum hden_nonneg)
        obtain ⟨α, hα_init, hα_cont, hα_deriv⟩ :=
          hstep t₁ t₂ ht₁_nonneg ht₁_le_t₂ ht₂_le_T hwidth (v_n t₁) hv_n_bound
        let v_next : ℝ → L2Z := fun t ↦ if t ≤ t₁ then v_n t else α t
        have hv_eq_t₁ : v_next t₁ = α t₁ := by simp [v_next, hα_init]
        have hv_agree_left : ∀ t ∈ Icc 0 t₁, v_next t = v_n t := fun t ht ↦ by
          simp [v_next, ht.2]
        have hv_agree_right : ∀ t ∈ Icc t₁ t₂, v_next t = α t := by
          intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · exact hv_eq_t₁
          · simp [v_next, not_le.mpr hlt]
        have hv_next_cont : ContinuousOn v_next (Icc 0 t₂) := by
          have h_union : Icc 0 t₂ = Icc 0 t₁ ∪ Icc t₁ t₂ :=
            (Icc_union_Icc_eq_Icc ht₁_nonneg ht₁_le_t₂).symm
          rw [h_union]
          exact (hv_n.2.1.congr hv_agree_left).union_of_isClosed
            (hα_cont.congr hv_agree_right) isClosed_Icc isClosed_Icc
        refine ⟨v_next, ?_, hv_next_cont, fun t ht ↦ ?_⟩
        · rw [hv_agree_left 0 ⟨le_rfl, ht₁_nonneg⟩, hv_n.1]
        · change HasDerivWithinAt v_next (rodeDrift κ lam f g ω t (v_next t)) (Icc 0 t₂) t
          rcases lt_trichotomy t t₁ with hlt | rfl | hgt
          · have hnhds : Icc 0 t₁ ∈ 𝓝[Icc 0 t₂] t :=
              mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, hlt,
                fun s hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
            have hd1 : HasDerivWithinAt v_n (rodeDrift κ lam f g ω t (v_n t)) (Icc 0 t₁) t :=
              hv_n.2.2 t ⟨ht.1, hlt.le⟩
            have hd2 : HasDerivWithinAt v_next (rodeDrift κ lam f g ω t (v_n t)) (Icc 0 t₂) t :=
              (hd1.congr_of_eventuallyEq
                (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hv_agree_left s hs)
                (hv_agree_left t ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin hnhds
            simpa only [hv_agree_left t ⟨ht.1, hlt.le⟩] using hd2
          · have hd_left : HasDerivWithinAt v_next (rodeDrift κ lam f g ω t₁ (v_next t₁))
                (Icc 0 t₁) t₁ := by
              have hd1 := hv_n.2.2 t₁ ⟨ht₁_nonneg, le_rfl⟩
              have hd2 := hd1.congr_of_eventuallyEq
                (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hv_agree_left s hs)
                (hv_agree_left t₁ ⟨ht₁_nonneg, le_rfl⟩)
              simpa only [hv_agree_left t₁ ⟨ht₁_nonneg, le_rfl⟩] using hd2
            have hd_right : HasDerivWithinAt v_next (rodeDrift κ lam f g ω t₁ (v_next t₁))
                (Icc t₁ t₂) t₁ := by
              have hd1 := hα_deriv t₁ ⟨le_rfl, ht₁_le_t₂⟩
              have hd2 := hd1.congr_of_eventuallyEq
                (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hv_agree_right s hs)
                hv_eq_t₁
              simpa only [hv_eq_t₁] using hd2
            have h_union : Icc 0 t₂ = Icc 0 t₁ ∪ Icc t₁ t₂ :=
              (Icc_union_Icc_eq_Icc ht₁_nonneg ht₁_le_t₂).symm
            rw [h_union]
            exact hd_left.union hd_right
          · have hnhds : Icc t₁ t₂ ∈ 𝓝[Icc 0 t₂] t :=
              mem_nhdsWithin.mpr ⟨Ioi t₁, isOpen_Ioi, hgt,
                fun s hs ↦ ⟨le_of_lt hs.1, hs.2.2⟩⟩
            have hd1 : HasDerivWithinAt α (rodeDrift κ lam f g ω t (α t)) (Icc t₁ t₂) t :=
              hα_deriv t ⟨hgt.le, ht.2⟩
            have hd2 : HasDerivWithinAt v_next (rodeDrift κ lam f g ω t (α t)) (Icc 0 t₂) t :=
              (hd1.congr_of_eventuallyEq
                (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hv_agree_right s hs)
                (hv_agree_right t ⟨hgt.le, ht.2⟩)).mono_of_mem_nhdsWithin hnhds
            simpa only [hv_agree_right t ⟨hgt.le, ht.2⟩] using hd2
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hNT : T ≤ (N : ℝ) * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  obtain ⟨v, hv⟩ := hind N
  rw [min_eq_left hNT] at hv
  exact ⟨v, hv⟩

/-- Global pathwise solution `v(t)` of the conjugate RODE on `[0, ∞)`. -/
noncomputable def rodeSol {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (u₀ : L2Z) (ω : FbmPathSpace)
    (t : ℝ) : L2Z :=
  (exists_isRodeDiffSolOn hκ hlam hf g ω u₀ (T := max 1 t) (le_max_of_le_left zero_le_one)).choose t

/-- Global pathwise solution `u(t) = v(t) + W(t, ω)` of the SLDS on `[0, ∞)`. -/
noncomputable def sldsSol {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (u₀ : L2Z) (ω : FbmPathSpace)
    (t : ℝ) : L2Z :=
  rodeSol hκ hlam hf g u₀ ω t + ω t

lemma sldsSol_def {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (u₀ : L2Z) (ω : FbmPathSpace)
    (t : ℝ) :
    sldsSol hκ hlam hf g u₀ ω t = rodeSol hκ hlam hf g u₀ ω t + ω t := rfl

lemma rodeSol_isRodeDiffSolOn {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (u₀ : L2Z) (ω : FbmPathSpace)
    {T : ℝ} (hT : 0 ≤ T) :
    IsRodeDiffSolOn κ lam f g ω u₀ T (rodeSol hκ hlam hf g u₀ ω) := by
  obtain ⟨vT, hvT⟩ := exists_isRodeDiffSolOn hκ hlam hf g ω u₀ hT
  have hagree : ∀ t ∈ Icc 0 T, rodeSol hκ hlam hf g u₀ ω t = vT t := by
    intro t ht
    let T' := max 1 t
    have hT' : 0 ≤ T' := le_max_of_le_left zero_le_one
    have hv' := (exists_isRodeDiffSolOn hκ hlam hf g ω u₀ hT').choose_spec
    let M := max T T'
    have hM : 0 ≤ M := le_trans hT (le_max_left _ _)
    obtain ⟨vM, hvM⟩ := exists_isRodeDiffSolOn hκ hlam hf g ω u₀ hM
    have hsub1 : Icc 0 T ⊆ Icc 0 M := Icc_subset_Icc le_rfl (le_max_left _ _)
    have hsub2 : Icc 0 T' ⊆ Icc 0 M := Icc_subset_Icc le_rfl (le_max_right _ _)
    have hvM_T : IsRodeDiffSolOn κ lam f g ω u₀ T vM :=
      ⟨hvM.1, hvM.2.1.mono hsub1, fun s hs ↦ (hvM.2.2 s (hsub1 hs)).mono hsub1⟩
    have hvM_T' : IsRodeDiffSolOn κ lam f g ω u₀ T' vM :=
      ⟨hvM.1, hvM.2.1.mono hsub2, fun s hs ↦ (hvM.2.2 s (hsub2 hs)).mono hsub2⟩
    have h1 := unique_isRodeDiffSolOn hκ hlam hf g ω hT' hv' hvM_T' t ⟨ht.1, le_max_right 1 t⟩
    have h2 := unique_isRodeDiffSolOn hκ hlam hf g ω hT hvM_T hvT t ht
    exact h1.trans h2
  refine ⟨?_, hvT.2.1.congr hagree, fun t ht ↦ ?_⟩
  · rw [hagree 0 ⟨le_rfl, hT⟩, hvT.1]
  · have hd := (hvT.2.2 t ht).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hagree s hs) (hagree t ht)
    simpa [hagree t ht] using hd

lemma rodeSol_zero {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (u₀ : L2Z) (ω : FbmPathSpace) :
    rodeSol hκ hlam hf g u₀ ω 0 = u₀ :=
  (rodeSol_isRodeDiffSolOn hκ hlam hf g u₀ ω zero_le_one).1

/-- Global pathwise existence, uniqueness on `[0, T]`, and repaired pathwise a priori bound for
every `u₀ ∈ ℓ²`, `ω ∈ C₀(ℝ, ℓ²)`, and `T > 0`. -/
theorem proposition_existence_repaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (u₀ : L2Z) (ω : FbmPathSpace) :
    (∀ {T : ℝ}, 0 < T →
      IsSldsIntegralSolOn κ lam f g ω u₀ T (sldsSol hκ hlam hf g u₀ ω) ∧
        (∀ w : ℝ → L2Z, IsSldsIntegralSolOn κ lam f g ω u₀ T w →
          ∀ t ∈ Icc 0 T, w t = sldsSol hκ hlam hf g u₀ ω t) ∧
        ∀ t ∈ Icc 0 T,
          ‖sldsSol hκ hlam hf g u₀ ω t‖ ≤
            rodeAprioriRadius κ lam L K p g u₀ ω T + noiseSupBound ω T) := by
  intro T hT
  have hdiff := rodeSol_isRodeDiffSolOn hκ hlam hf g u₀ ω hT.le
  have hint := (isRodeIntegralSolOn_iff_isRodeDiffSolOn hf g ω u₀ hT.le _).mpr hdiff
  have hsl : IsSldsIntegralSolOn κ lam f g ω u₀ T (sldsSol hκ hlam hf g u₀ ω) := by
    rw [isSldsIntegralSolOn_iff_isRodeIntegralSolOn]
    simpa [sldsSol, add_sub_cancel_right] using hint
  refine ⟨hsl, ?_, slds_apriori_bound_repaired hκ hlam hf g ω hT.le hsl⟩
  intro w hw t ht
  have hw_int := (isSldsIntegralSolOn_iff_isRodeIntegralSolOn κ lam f g ω u₀ T w).mp hw
  have hw_diff := (isRodeIntegralSolOn_iff_isRodeDiffSolOn hf g ω u₀ hT.le _).mp hw_int
  have h_eq := unique_isRodeDiffSolOn hκ hlam hf g ω hT.le hw_diff hdiff t ht
  calc
    w t = (w t - ω t) + ω t := (sub_add_cancel _ _).symm
    _ = sldsSol hκ hlam hf g u₀ ω t := by rw [h_eq]; rfl

end GlobalExistence


end Papers.arxiv_1408_6128
