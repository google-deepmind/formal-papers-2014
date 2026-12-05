module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and invariant
   set of constraints for the reversely iterated integrals (energies) in the theory of the
   Riemann zeta-function", arXiv:1412.2941v1, https://arxiv.org/abs/1412.2941. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1412_2941.IteratedEnergy
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Appendix Applications and Concrete Jacob's Ladder Instantiation

This module formalizes the two applications in the Appendix of Jan Moser,
*Jacob's ladders and invariant set of constraints for the reversely iterated integrals (energies)
in the theory of the Riemann zeta-function* (`arXiv:1412.2941v1`), together with an explicit
intended-domain instantiation establishing joint satisfiability of the main theorem hypotheses:

1. **Unbounded equal division of reversely iterated integrals (Appendix A.1,
   Eqs. `(A.1)`–`(A.2)`)**:
   - `unbounded_equal_division_mul` (Eq. `(A.1)`): for fixed $g \in (0, +\infty)$, $N \ge 1$, and
     $\delta = g / N$,
     $$\int_{\overset{k}{T}}^{\overset{k}{\wideparen{T+N\delta}}}
     \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t =
     N \int_{\overset{k}{T}}^{\overset{k}{\wideparen{T+\delta}}}
     \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t.$$
   - `unbounded_equal_division_subinterval` (Eq. `(A.2)`): for each $n \in \{1, \dots, N\}$,
     $$\int_{\overset{k}{\wideparen{T+(n-1)\delta}}}^{\overset{k}{\wideparen{T+n\delta}}}
     \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t =
     \int_{\overset{k}{T}}^{\overset{k}{\wideparen{T+\delta}}}
     \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t = \delta.$$
2. **Chain of $n$-fold Gaussian-cosine integrals (Appendix A.2, Remark 12)**:
   - `halfLine_gaussian_cosine_integral`:
     $\int_0^\infty e^{-x^2/2} \cos(\omega x)\,\mathrm{d}x = \sqrt{\pi/2}\,e^{-\omega^2/2}$.
   - `halfLine_gaussian_integral`:
     $\int_0^\infty e^{-x^2/2}\,\mathrm{d}x = \sqrt{\pi/2}$.
   - `nFold_gaussian_cosine_chain_integral`: for every $n \in \mathbb{N}$ and $k_0 \ge 1$,
     $$\int_{(\mathbb{R}_{\ge 0})^n} \left( \int_{(\mathbb{R}_{\ge 0})^n}
     \left(\prod_{l=1}^n \cos(\omega_l x_l)\right)
     \left(\int_{\overset{k}{T}}^{\overset{k}{\wideparen{T + \prod_{l=1}^n \exp(-x_l^2/2)}}}
     \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t\right)
     \mathrm{d}x \right) \mathrm{d}\omega = \left(\frac{\pi}{2}\right)^n.$$
3. **Explicit intended-domain witness (`modelJacobsLadder`)**:
   - `modelJacobsLadder` ($t \mapsto t - \sqrt{t}$ on $[4, \infty)$),
     `isJacobsLadder_modelJacobsLadder`, and `modelJacobsLadder_local_equalities_witness`.

## Main declarations

- `Papers.«arxiv-1412.2941».unbounded_equal_division_mul`,
  `Papers.«arxiv-1412.2941».unbounded_equal_division_subinterval`
- `Papers.«arxiv-1412.2941».halfLine_gaussian_cosine_integral`,
  `Papers.«arxiv-1412.2941».halfLine_gaussian_integral`,
  `Papers.«arxiv-1412.2941».halfSpaceProdMeasure`,
  `Papers.«arxiv-1412.2941».nFold_gaussian_cosine_chain_integral`
- `Papers.«arxiv-1412.2941».modelJacobsLadder`,
  `Papers.«arxiv-1412.2941».isJacobsLadder_modelJacobsLadder`,
  `Papers.«arxiv-1412.2941».modelJacobsLadder_local_equalities_witness`

## Source correspondence

`main.tex` (`arXiv:1412.2941v1`):
- Appendix, Subsection A.1, Eqs. `(A.1)`–`(A.2)`, lines 600–634 (`unbounded_equal_division_mul`,
  `unbounded_equal_division_subinterval`)
- Appendix, Subsection A.2, Remark 12, lines 636–656 (`halfLine_gaussian_cosine_integral`,
  `halfLine_gaussian_integral`, `nFold_gaussian_cosine_chain_integral`)

## Formalization notes

In Appendix A.2 (lines 649 and 652 of `main.tex`), the inner
domain is written `\int_{\mbb{R}^+_0}` and the inner differential is misprinted
`{\rm d}\omega_1\dots{\rm d}\omega_n` (with `{\rm d}x_1\dots{\rm d}\omega_n` outside).
`nFold_gaussian_cosine_chain_integral` integrates over $(\mathbb{R}_{\ge 0})^n$ in both $x$
(inner) and $\omega$ (outer).
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped Interval

namespace Papers.arxiv_1412_2941

variable {φ₁ : ℝ → ℝ} {T₁ : ℝ}

/-! ### 1. Appendix A.1: Unbounded division of reversely iterated integrals into equal parts -/

/-- **Unbounded division into $N$ equal parts: multiplicative identity** (Appendix A.1,
Equation `(A.1)` in `arXiv:1412.2941v1`): for fixed $g \in (0, +\infty)$, $N \in \mathbb{N}$ with
$1 \le N$, and $k_0 \in \mathbb{N}$ with $1 \le k_0$, setting $\delta = g / N$, there exists
$T_0 > 0$ such that for all $T > T_0$ and all $k \in \{1, \dots, k_0\}$,
$$\int_{\overset{k}{T}}^{\overset{k}{\wideparen{T + N\delta}}}
\prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t =
N \int_{\overset{k}{T}}^{\overset{k}{\wideparen{T + \delta}}}
\prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t.$$ -/
theorem unbounded_equal_division_mul (hφ : IsJacobsLadder φ₁ T₁) {g : ℝ} (hg : 0 < g)
    {N : ℕ} (hN : 1 ≤ N) {k₀ : ℕ} (_hk₀ : 1 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀, ∀ k ∈ Set.Icc 1 k₀,
      let δ : ℝ := g / (N : ℝ)
      (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k (T + (N : ℝ) * δ)),
        iteratedSquaredProduct φ₁ k t) =
      (N : ℝ) * (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k (T + δ)),
        iteratedSquaredProduct φ₁ k t) := by
  obtain ⟨_, T₀, hT₀_pos, hT₀⟩ := exists_threshold_littleO_log hφ.one_le_base hg
  refine ⟨T₀, hT₀_pos, fun T hT k _ ↦ ?_⟩
  dsimp only
  have hT_ge : T₁ ≤ T := (hT₀ T (Set.mem_Ioi.mp hT)).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hδ_nonneg : 0 ≤ g / (N : ℝ) := div_nonneg hg.le hN_pos.le
  have hNδ_nonneg : 0 ≤ (N : ℝ) * (g / (N : ℝ)) := mul_nonneg hN_pos.le hδ_nonneg
  rw [nonLocalEnergy_eq hφ hT_ge hNδ_nonneg k, nonLocalEnergy_eq hφ hT_ge hδ_nonneg k]

/-- **Unbounded division into $N$ equal parts: subinterval energy equality** (Appendix A.1,
Equation `(A.2)` in `arXiv:1412.2941v1`): under the hypotheses of `unbounded_equal_division_mul`,
for every $T > T_0$, $k \in \{1, \dots, k_0\}$, and $n \in \{1, \dots, N\}$,
$$\int_{\overset{k}{\wideparen{T+(n-1)\delta}}}^{\overset{k}{\wideparen{T+n\delta}}}
\prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t =
\int_{\overset{k}{T}}^{\overset{k}{\wideparen{T+\delta}}}
\prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t = \delta.$$ -/
theorem unbounded_equal_division_subinterval (hφ : IsJacobsLadder φ₁ T₁) {g : ℝ} (hg : 0 < g)
    {N : ℕ} (hN : 1 ≤ N) {k₀ : ℕ} (_hk₀ : 1 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀, ∀ k ∈ Set.Icc 1 k₀, ∀ n ∈ Set.Icc 1 N,
      let δ : ℝ := g / (N : ℝ)
      (∫ t in (revIter φ₁ T₁ k (T + ((n - 1 : ℕ) : ℝ) * δ))..
          (revIter φ₁ T₁ k (T + (n : ℝ) * δ)),
        iteratedSquaredProduct φ₁ k t) =
      (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k (T + δ)),
        iteratedSquaredProduct φ₁ k t) ∧
      (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k (T + δ)),
        iteratedSquaredProduct φ₁ k t) = δ := by
  obtain ⟨_, T₀, hT₀_pos, hT₀⟩ := exists_threshold_littleO_log hφ.one_le_base hg
  refine ⟨T₀, hT₀_pos, fun T hT k _ n hn ↦ ?_⟩
  dsimp only
  have hT_ge : T₁ ≤ T := (hT₀ T (Set.mem_Ioi.mp hT)).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  set δ : ℝ := g / (N : ℝ)
  have hδ_nonneg : 0 ≤ δ := div_nonneg hg.le hN_pos.le
  have hn1 : 1 ≤ n := (Set.mem_Icc.mp hn).1
  have hn_cast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have hnat : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    exact_mod_cast hnat.symm
  have h_prev_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_nonneg
  have h_curr_nonneg : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_nonneg
  have h_int_single :
      (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k (T + δ)),
        iteratedSquaredProduct φ₁ k t) = δ :=
    nonLocalEnergy_eq hφ hT_ge hδ_nonneg k
  refine ⟨?_, h_int_single⟩
  rw [h_int_single]
  set a : ℝ := revIter φ₁ T₁ k T
  set b : ℝ := revIter φ₁ T₁ k (T + ((n - 1 : ℕ) : ℝ) * δ)
  set c : ℝ := revIter φ₁ T₁ k (T + (n : ℝ) * δ)
  have hab : a ≤ b := revIter_le_of_le hφ hT_ge (by linarith) k
  have hbc : b ≤ c := by
    refine revIter_le_of_le hφ (by linarith) ?_ k
    rw [hn_cast]
    nlinarith
  have ha_ge : revIter φ₁ T₁ k T₁ ≤ a := revIter_base_le_revIter_left hφ hT_ge (le_refl k)
  have hint_ac : IntervalIntegrable (iteratedSquaredProduct φ₁ k) volume a c := by
    have hsub : Set.uIcc a c ⊆ Set.Ici (revIter φ₁ T₁ k T₁) := by
      rw [Set.uIcc_of_le (hab.trans hbc)]
      intro x hx
      exact Set.mem_Ici.mpr (ha_ge.trans hx.1)
    exact ((continuousOn_iteratedSquaredProduct hφ k).mono hsub).intervalIntegrable
  have hb_mem : b ∈ Set.uIcc a c := Set.mem_uIcc.mpr (Or.inl ⟨hab, hbc⟩)
  have hint_ab : IntervalIntegrable (iteratedSquaredProduct φ₁ k) volume a b :=
    hint_ac.mono_set (Set.uIcc_subset_uIcc_left hb_mem)
  have hint_bc : IntervalIntegrable (iteratedSquaredProduct φ₁ k) volume b c :=
    hint_ac.mono_set (Set.uIcc_subset_uIcc_right hb_mem)
  have h_add := intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bc
  have h_ab_eq : ∫ t in a..b, iteratedSquaredProduct φ₁ k t = ((n - 1 : ℕ) : ℝ) * δ :=
    nonLocalEnergy_eq hφ hT_ge h_prev_nonneg k
  have h_ac_eq : ∫ t in a..c, iteratedSquaredProduct φ₁ k t = (n : ℝ) * δ :=
    nonLocalEnergy_eq hφ hT_ge h_curr_nonneg k
  rw [h_ab_eq, h_ac_eq, hn_cast] at h_add
  linarith

/-! ### 2. Appendix A.2: Chain of n-fold Gaussian-cosine integrals -/

private lemma integrable_halfGaussian_cos (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * Real.cos (ω * x)) := by
  have h_base : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine h_base.mono' ((Real.continuous_exp.comp (by fun_prop)).mul
    (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h_eq : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
  rw [h_eq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integral_univ_halfGaussian_cos (ω : ℝ) :
    ∫ x : ℝ, Real.exp (-x ^ 2 / 2) * Real.cos (ω * x) =
      Real.sqrt (2 * Real.pi) * Real.exp (-ω ^ 2 / 2) := by
  have hb : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have h_fourier := fourierIntegral_gaussian hb (ω : ℂ)
  have h_int_c : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
    have h1 := integrable_cexp_quadratic hb (Complex.I * (ω : ℂ)) 0
    refine h1.congr ?_
    filter_upwards with x
    rw [← Complex.exp_add]
    congr 1
    ring
  have h_re := congrArg RCLike.re h_fourier
  rw [← integral_re h_int_c] at h_re
  have h_lhs : (fun x : ℝ ↦
      RCLike.re (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2))) =
      (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * Real.cos (ω * x)) := by
    ext x
    have h_arg : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h_exp_r : Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [h_arg, h_exp_r, Complex.exp_mul_I, mul_comm]
    change (((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) *
      (Complex.cos ((ω * x : ℝ) : ℂ) + Complex.sin ((ω * x : ℝ) : ℂ) * Complex.I)).re = _
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_im]
    simp
  rw [h_lhs] at h_re
  have h_half : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have h_sqrt : (((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)).re =
      Real.sqrt (2 * Real.pi) := by
    have h_div : (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h_div, ← h_half, ← Complex.ofReal_cpow (by positivity)]
    simp [Real.sqrt_eq_rpow]
  have h_rhs_exp : Complex.exp (-(ω : ℂ) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ))) =
      ((Real.exp (-ω ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  change _ = (((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
    Complex.exp (-(ω : ℂ) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ)))).re at h_re
  rw [h_rhs_exp, Complex.mul_re, h_sqrt] at h_re
  have h_im_zero : (((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)).im = 0 := by
    have h_div : (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h_div, ← h_half, ← Complex.ofReal_cpow (by positivity)]
    simp
  rw [h_im_zero, Complex.ofReal_re] at h_re
  simpa using h_re

/-- **Half-line Gaussian cosine Fourier transform** (Appendix A.2, line 640 in
`arXiv:1412.2941v1`):
$$\int_{x \in [0, \infty)} e^{-x^2/2} \cos(\omega x)\,\mathrm{d}x =
\sqrt{\frac{\pi}{2}} e^{-\omega^2/2}.$$ -/
theorem halfLine_gaussian_cosine_integral (ω : ℝ) :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (ω * x) =
      Real.sqrt (Real.pi / 2) * Real.exp (-ω ^ 2 / 2) := by
  set f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2) * Real.cos (ω * x)
  have hf_int : Integrable f := integrable_halfGaussian_cos ω
  have h_split : (∫ x in Set.Ici (0 : ℝ), f x) + (∫ x in (Set.Ici (0 : ℝ))ᶜ, f x) =
      ∫ x : ℝ, f x :=
    MeasureTheory.integral_add_compl measurableSet_Ici hf_int
  have h_compl : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := Set.compl_Ici
  have h_iio_eq : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ici (0 : ℝ), f x := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have h_neg_map := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h_pre : (Neg.neg) ⁻¹' (Set.Ioi (0 : ℝ)) = Set.Iio 0 := by
      ext x
      simp
    have h_eq : ∫ x in Set.Ioi (0 : ℝ), f x = ∫ x in Set.Iio (0 : ℝ), f (-x) := by
      rw [← h_pre]
      exact (h_neg_map.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f
        (Set.Ioi 0)).symm
    rw [h_eq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
    simp [f]
  rw [h_compl, h_iio_eq, ← two_mul, integral_univ_halfGaussian_cos ω] at h_split
  have h_sqrt2 : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
    have h1 : 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h_sqrt2] at h_split
  linarith

/-- **Half-line Gaussian integral** (Appendix A.2, line 641 in `arXiv:1412.2941v1`):
$$\int_{x \in [0, \infty)} e^{-x^2/2}\,\mathrm{d}x = \sqrt{\frac{\pi}{2}}.$$ -/
theorem halfLine_gaussian_integral :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-x ^ 2 / 2) = Real.sqrt (Real.pi / 2) := by
  simpa using halfLine_gaussian_cosine_integral 0

/-- Iterated two-dimensional half-line Gaussian cosine integral equal to $\pi / 2$. -/
theorem iterated_halfLine_gaussian_cosine_integral :
    ∫ ω in Set.Ici (0 : ℝ),
      (∫ x in Set.Ici (0 : ℝ), Real.cos (ω * x) * Real.exp (-x ^ 2 / 2)) =
      Real.pi / 2 := by
  have h_inner : (fun ω : ℝ ↦ ∫ x in Set.Ici (0 : ℝ), Real.cos (ω * x) * Real.exp (-x ^ 2 / 2)) =
      fun ω : ℝ ↦ Real.sqrt (Real.pi / 2) * Real.exp (-ω ^ 2 / 2) := by
    ext ω
    simp_rw [mul_comm (Real.cos (ω * _))]
    exact halfLine_gaussian_cosine_integral ω
  rw [h_inner, MeasureTheory.integral_const_mul, halfLine_gaussian_integral,
    Real.mul_self_sqrt (by positivity)]

/-- Product Lebesgue measure on the nonnegative orthant $(\mathbb{R}_{\ge 0})^n$. -/
noncomputable def halfSpaceProdMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ Measure.restrict volume (Set.Ici (0 : ℝ)))

private instance instSigmaFiniteHalfSpaceProd (n : ℕ) :
    SigmaFinite (halfSpaceProdMeasure n) := by
  unfold halfSpaceProdMeasure
  infer_instance

/-- Evaluation of the $n$-fold iterated Gaussian-cosine integral over $(\mathbb{R}_{\ge 0})^n$. -/
theorem nFold_gaussian_cosine_integral (n : ℕ) :
    (∫ ω, (∫ x, (∏ l : Fin n, Real.cos (ω l * x l)) *
        (∏ l : Fin n, Real.exp (-(x l) ^ 2 / 2)) ∂halfSpaceProdMeasure n)
      ∂halfSpaceProdMeasure n) =
      (Real.pi / 2) ^ n := by
  induction n with
  | zero =>
    simp [halfSpaceProdMeasure, Measure.real]
  | succ n ih =>
    let μ₀ : Measure ℝ := Measure.restrict volume (Set.Ici (0 : ℝ))
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (μ₀.prod (halfSpaceProdMeasure n)) (halfSpaceProdMeasure (n + 1)) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ μ₀) 0).symm
    have h_inner_split : ∀ ω : Fin (n + 1) → ℝ,
        (∫ x, (∏ l : Fin (n + 1), Real.cos (ω l * x l)) *
            (∏ l : Fin (n + 1), Real.exp (-(x l) ^ 2 / 2))
          ∂halfSpaceProdMeasure (n + 1)) =
        (∫ a, Real.cos (ω 0 * a) * Real.exp (-a ^ 2 / 2) ∂μ₀) *
          (∫ w, (∏ l : Fin n, Real.cos (ω (Fin.succ l) * w l)) *
              (∏ l : Fin n, Real.exp (-(w l) ^ 2 / 2))
            ∂halfSpaceProdMeasure n) := by
      intro ω
      rw [← hmp.integral_comp']
      have h_fn :
          (fun p : ℝ × (Fin n → ℝ) ↦
            (∏ l : Fin (n + 1), Real.cos (ω l *
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) l)) *
            (∏ l : Fin (n + 1), Real.exp (-(((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p) l) ^ 2 / 2))) =
          fun p : ℝ × (Fin n → ℝ) ↦
            (Real.cos (ω 0 * p.1) * Real.exp (-p.1 ^ 2 / 2)) *
              ((∏ l : Fin n, Real.cos (ω (Fin.succ l) * p.2 l)) *
                (∏ l : Fin n, Real.exp (-(p.2 l) ^ 2 / 2))) := by
        ext p
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
          Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      rw [h_fn]
      exact MeasureTheory.integral_prod_mul
        (fun a : ℝ ↦ Real.cos (ω 0 * a) * Real.exp (-a ^ 2 / 2))
        (fun w : Fin n → ℝ ↦
          (∏ l : Fin n, Real.cos (ω (Fin.succ l) * w l)) *
            (∏ l : Fin n, Real.exp (-(w l) ^ 2 / 2)))
    simp_rw [h_inner_split]
    rw [← hmp.integral_comp']
    have h_outer_fn :
        (fun q : ℝ × (Fin n → ℝ) ↦
          (∫ a, Real.cos (((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 1) ↦ ℝ) 0).symm q) 0 * a) * Real.exp (-a ^ 2 / 2) ∂μ₀) *
          (∫ w, (∏ l : Fin n, Real.cos (((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (n + 1) ↦ ℝ) 0).symm q) (Fin.succ l) * w l)) *
            (∏ l : Fin n, Real.exp (-(w l) ^ 2 / 2)) ∂halfSpaceProdMeasure n)) =
        fun q : ℝ × (Fin n → ℝ) ↦
          (∫ a, Real.cos (q.1 * a) * Real.exp (-a ^ 2 / 2) ∂μ₀) *
          (∫ w, (∏ l : Fin n, Real.cos (q.2 l * w l)) *
            (∏ l : Fin n, Real.exp (-(w l) ^ 2 / 2)) ∂halfSpaceProdMeasure n) := by
      ext q
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      simp
    rw [h_outer_fn,
      MeasureTheory.integral_prod_mul
        (fun u : ℝ ↦ ∫ a, Real.cos (u * a) * Real.exp (-a ^ 2 / 2) ∂μ₀)
        (fun v : Fin n → ℝ ↦ ∫ w, (∏ l : Fin n, Real.cos (v l * w l)) *
          (∏ l : Fin n, Real.exp (-(w l) ^ 2 / 2)) ∂halfSpaceProdMeasure n),
      iterated_halfLine_gaussian_cosine_integral, ih, pow_succ']

/-- **Chain of $n$-fold Gaussian-cosine integrals** (Appendix A.2, Remark 12, lines 645–656 in
`arXiv:1412.2941v1`): for every fixed $n \in \mathbb{N}$ and $k_0 \in \mathbb{N}$ with
$1 \le k_0$, there exists $T_0 > 0$ such that for all $T \in (T_0, +\infty)$ and all
$k \in \{1, \dots, k_0\}$,
$$\int_{\omega \in (\mathbb{R}_{\ge 0})^n} \left(
\int_{x \in (\mathbb{R}_{\ge 0})^n} \left(\prod_{l : \mathrm{Fin}\,n} \cos(\omega_l x_l)\right)
\left(\int_{\overset{k}{T}}^{\overset{k}{\wideparen{T + \prod_{l : \mathrm{Fin}\,n}
\exp(-x_l^2/2)}}} \prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t\right)
\mathrm{d}x \right) \mathrm{d}\omega = \left(\frac{\pi}{2}\right)^n.$$ -/
theorem nFold_gaussian_cosine_chain_integral (hφ : IsJacobsLadder φ₁ T₁) (n : ℕ)
    {k₀ : ℕ} (_hk₀ : 1 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀, ∀ k ∈ Set.Icc 1 k₀,
      (∫ ω, (∫ x, (∏ l : Fin n, Real.cos (ω l * x l)) *
            (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k
                (T + ∏ l : Fin n, Real.exp (-(x l) ^ 2 / 2))),
              iteratedSquaredProduct φ₁ k t) ∂halfSpaceProdMeasure n)
        ∂halfSpaceProdMeasure n) =
      (Real.pi / 2) ^ n := by
  obtain ⟨_, T₀, hT₀_pos, hT₀⟩ := exists_threshold_littleO_log hφ.one_le_base zero_lt_one
  refine ⟨T₀, hT₀_pos, fun T hT k _ ↦ ?_⟩
  have hT_ge : T₁ ≤ T := (hT₀ T (Set.mem_Ioi.mp hT)).1
  have h_inner_eval : ∀ x : Fin n → ℝ,
      (∫ t in (revIter φ₁ T₁ k T)..(revIter φ₁ T₁ k
          (T + ∏ l : Fin n, Real.exp (-(x l) ^ 2 / 2))),
        iteratedSquaredProduct φ₁ k t) =
      ∏ l : Fin n, Real.exp (-(x l) ^ 2 / 2) := by
    intro x
    have hg_nonneg : 0 ≤ ∏ l : Fin n, Real.exp (-(x l) ^ 2 / 2) :=
      Finset.prod_nonneg fun l _ ↦ (Real.exp_pos _).le
    exact nonLocalEnergy_eq hφ hT_ge hg_nonneg k
  simp_rw [h_inner_eval]
  exact nFold_gaussian_cosine_integral n

/-! ### 3. Explicit intended-domain non-vacuity witness -/

/-- Explicit model Jacob's ladder $\varphi_1(t) = t - \sqrt{t}$ on $[4, \infty)$, verifying
that `IsJacobsLadder` and all main theorem hypotheses are jointly satisfiable. -/
noncomputable def modelJacobsLadder (t : ℝ) : ℝ :=
  t - Real.sqrt t

/-- Definitional unfolding of `modelJacobsLadder`. -/
theorem modelJacobsLadder_def (t : ℝ) : modelJacobsLadder t = t - Real.sqrt t := rfl

private lemma hasDerivAt_modelJacobsLadder {t : ℝ} (ht : 4 ≤ t) :
    HasDerivAt modelJacobsLadder (1 - 1 / (2 * Real.sqrt t)) t := by
  have ht_pos : 0 < t := by linarith
  exact (hasDerivAt_id t).sub (Real.hasDerivAt_sqrt ht_pos.ne')

private lemma deriv_modelJacobsLadder_eq {t : ℝ} (ht : 4 ≤ t) :
    deriv modelJacobsLadder t = 1 - 1 / (2 * Real.sqrt t) := by
  simpa using (hasDerivAt_modelJacobsLadder ht).deriv

/-- Proof that `modelJacobsLadder` satisfies `IsJacobsLadder modelJacobsLadder 4`. -/
theorem isJacobsLadder_modelJacobsLadder : IsJacobsLadder modelJacobsLadder 4 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [deriv_modelJacobsLadder_eq ht]
    simpa using hasDerivAt_modelJacobsLadder ht
  · have hcont : ContinuousOn (fun t : ℝ ↦ 1 - 1 / (2 * Real.sqrt t)) (Set.Ici 4) := by
      refine continuousOn_const.sub ?_
      refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
        fun t ht ↦ ?_
      have ht4 : 4 ≤ t := Set.mem_Ici.mp ht
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      exact mul_ne_zero two_ne_zero hsqrt_pos.ne'
    exact hcont.congr fun t ht ↦ deriv_modelJacobsLadder_eq (Set.mem_Ici.mp ht)
  · intro a ha b hb hab
    have ha4 : 4 ≤ a := Set.mem_Ici.mp ha
    have hb4 : 4 ≤ b := Set.mem_Ici.mp hb
    have ha_nonneg : 0 ≤ a := by linarith
    have hb_nonneg : 0 ≤ b := by linarith
    have h4 : Real.sqrt 4 = 2 := by
      have h2 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h2, Real.sqrt_sq (by norm_num)]
    have hsqrt_a : 2 ≤ Real.sqrt a := h4 ▸ Real.sqrt_le_sqrt ha4
    have hsqrt_b : 2 ≤ Real.sqrt b := h4 ▸ Real.sqrt_le_sqrt hb4
    have hsqrt_lt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha_nonneg hab
    have hdiff : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
      have hsq : Real.sqrt b ^ 2 - Real.sqrt a ^ 2 =
          (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by ring
      rwa [Real.sq_sqrt hb_nonneg, Real.sq_sqrt ha_nonneg] at hsq
    have hprod_gt : Real.sqrt b - Real.sqrt a < b - a := by
      rw [hdiff]
      nlinarith
    dsimp only [modelJacobsLadder]
    linarith
  · have h_sqrt_tendsto : Tendsto Real.sqrt atTop atTop :=
      Real.tendsto_sqrt_atTop
    have h_prod : Tendsto (fun t : ℝ ↦ Real.sqrt t * (Real.sqrt t - 1)) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ h_sqrt_tendsto
        (tendsto_atTop_add_const_right atTop (-1) h_sqrt_tendsto)
    refine h_prod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [modelJacobsLadder]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
    nlinarith
  · intro t ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    dsimp only [modelJacobsLadder]
    linarith

/-- Concrete instantiation of the main local equalities theorem on `modelJacobsLadder`. -/
theorem modelJacobsLadder_local_equalities_witness {g : ℝ} (hg : 0 < g) {k₀ : ℕ}
    (hk₀ : 2 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀,
      (∀ k ∈ Set.Icc 2 k₀, ∀ s ∈ Set.Icc 1 (k - 1), ∀ p ∈ Set.Icc (s + 1) k,
        reverselyIteratedEnergy modelJacobsLadder 4 T g p s = g) ∧
      (∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 2 k, ∀ s₁ ∈ Set.Icc 1 (p - 1),
        ∀ s₂ ∈ Set.Icc 1 (p - 1),
        reverselyIteratedEnergy modelJacobsLadder 4 T g p s₁ =
          reverselyIteratedEnergy modelJacobsLadder 4 T g p s₂) :=
  local_equalities_theorem isJacobsLadder_modelJacobsLadder hg hk₀

end Papers.arxiv_1412_2941
