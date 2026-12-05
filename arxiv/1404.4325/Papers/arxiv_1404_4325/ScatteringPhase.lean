module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1404_4325.JostSolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Scattering Phase, Spectral Phase, and Jost Root Factorization

Holomorphic Jost logarithm on the closed unit disk, root factorization of `jostPoly v J`, strict
outer-disk root location $1 < \|a\|$, smooth odd $2\pi$-periodic scattering phase $\eta(p)$ and
log-amplitude $\sigma(p)$, derivative lower bounds, and smooth spectral phase $\delta(\lambda)$ on
$(0, 4)$ vanishing at the band edges $0$ and $4$, proved under standard Lean axioms.

## Main declarations

- `aeval_jostPoly_ne_zero_of_norm_eq_one`, `aeval_jostPoly_ne_zero_of_norm_le_one`,
  `one_lt_norm_of_mem_roots_jostPoly`, `aeval_jostPoly_eq_prod_roots`: closed-disk nonvanishing,
  strict outer-disk root bound $1 < \|a\|$, and root factorization of `jostPoly v J`.
- `jostLog`, `exp_jostLog`, `jostLog_star`, `jostLog_ofReal_eq_log`, `contDiffAt_jostLog`,
  `hasDerivAt_jostLog_sum_roots`, `hasDerivAt_jostLog`: holomorphic Jost logarithm on $\|z\| \le 1$.
- `scatteringLogAmp`, `scatteringPhase`, `scatteringPhase_periodic`,
  `exp_scatteringLogAmp_sub_I_mul_scatteringPhase`, `scatteringLogAmp_neg`,
  `scatteringPhase_neg`, `scatteringPhase_zero`, `scatteringPhase_pi`, `contDiff_scatteringPhase`,
  `hasDerivAt_scatteringPhase_sum_roots`, `deriv_scatteringPhase_eq`,
  `neg_half_natDegree_le_deriv_scatteringPhase`, `quantization_deriv_lower_bound`,
  `quantization_deriv_lower_bound_of_pos`: scattering amplitude and phase API.
- `spectralPhase`, `spectralPhase_realDispersion`, `spectralPhase_zero`, `spectralPhase_four`,
  `contDiffOn_spectralPhase`, `deriv_spectralPhase_realDispersion`: spectral phase
  $\delta(\lambda)$.

## Source correspondence

Corresponds to Section 3 (conditions (1)–(3) and Eqs. (3.13)–(3.16), lines 331–408) of
`main.tex` (`arXiv:1404.4325v1`).

## Formalization notes

In Eq. (3.15), the root-index range is printed as $n = 1, \dots, J$, whereas `jostPoly v J` has
degree up to $2J - 1$; `one_lt_norm_of_mem_roots_jostPoly` establishes $1 < \|a\|$ for every root
in the full complex root multiset (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 1. Closed-Disk Nonvanishing and Root Factorization of `jostPoly` -/

/-- For any real compactly supported potential, $\hat{F}(z)$ cannot vanish on the unit circle
except possibly at $z = \pm 1$. -/
theorem aeval_jostPoly_ne_zero_of_norm_eq_one {v : ℕ → ℝ} {J : ℕ} (hv : HasCompactSupportAt v J)
    {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    Polynomial.aeval z (jostPoly v J) ≠ 0 := by
  intro hzero
  have hzne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; norm_num at hz
  have hconj : starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num)
  have hzero_inv : Polynomial.aeval z⁻¹ (jostPoly v J) = 0 := by
    rw [← hconj, Polynomial.aeval_conj, hzero, map_zero]
  have hW := discreteWronskian_jostSol_inv hv hzne 0
  rw [discreteWronskian_apply, jostSol_zero_eq_aeval_jostPoly v J hzne,
    jostSol_zero_eq_aeval_jostPoly v J (inv_ne_zero hzne), hzero, hzero_inv] at hW
  simp only [zero_mul, mul_zero, sub_self] at hW
  have heq : z⁻¹ = z := sub_eq_zero.mp hW.symm
  have hsq : z ^ 2 = 1 := by
    calc z ^ 2 = z * z := sq z
      _ = z * z⁻¹ := by conv_rhs => rw [heq]
      _ = 1 := mul_inv_cancel₀ hzne
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact h1 rfl
  · exact hm1 rfl

/-- Under admissibility, $\hat{F}(z) \ne 0$ on the entire closed unit disk $\|z\| \le 1$. -/
theorem aeval_jostPoly_ne_zero_of_norm_le_one {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Polynomial.aeval z (jostPoly v J) ≠ 0 := by
  obtain ⟨hsupp, hnb, hnsb⟩ := (isAdmissiblePotential_iff v J).mp hv
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact (hasNoBoundStates_iff v J).mp hnb z hlt
  · by_cases h1 : z = 1
    · subst h1
      rw [show (1 : ℂ) = algebraMap ℝ ℂ 1 by simp,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      exact Complex.ofReal_ne_zero.mpr ((hasNoSemiBoundStates_iff v J).mp hnsb).1
    · by_cases hm1 : z = -1
      · subst hm1
        rw [show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp,
          Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        exact Complex.ofReal_ne_zero.mpr ((hasNoSemiBoundStates_iff v J).mp hnsb).2
      · exact aeval_jostPoly_ne_zero_of_norm_eq_one hsupp heq h1 hm1

/-- Every complex root $a$ of $\hat{F}(z)$ for an admissible potential lies strictly outside the
closed unit disk: $1 < \|a\|$. -/
theorem one_lt_norm_of_mem_roots_jostPoly {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {a : ℂ} (ha : a ∈ ((jostPoly v J).map (algebraMap ℝ ℂ)).roots) : 1 < ‖a‖ := by
  by_contra hle; push Not at hle
  have hroot : Polynomial.aeval a (jostPoly v J) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero (jostPoly_ne_zero v J))).mp ha
  exact aeval_jostPoly_ne_zero_of_norm_le_one hv hle hroot

/-- Exact root factorization $\hat{F}(z) = \prod_{a \in R} (1 - z / a)$ of the Jost polynomial
over $\mathbb{C}$, valid unconditionally since $\hat{F}(0) = 1$. -/
theorem aeval_jostPoly_eq_prod_roots (v : ℕ → ℝ) (J : ℕ) (z : ℂ) :
    Polynomial.aeval z (jostPoly v J) =
      (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map (fun a ↦ 1 - z / a)).prod := by
  let g : ℂ[X] := (jostPoly v J).map (algebraMap ℝ ℂ)
  have hgne : g ≠ 0 := Polynomial.map_ne_zero (jostPoly_ne_zero v J)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have heval : ∀ w : ℂ, g.eval w = g.leadingCoeff * (g.roots.map (fun a ↦ w - a)).prod := by
    intro w; conv_lhs => rw [← hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  have hg0 : g.eval 0 = 1 := by
    rw [show g.eval 0 = Polynomial.aeval (algebraMap ℝ ℂ 0) (jostPoly v J) by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; simp [g],
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, jostPoly_eval_zero, map_one]
  have h0_eq : g.leadingCoeff * (g.roots.map (fun a ↦ -a)).prod = 1 := by
    simpa [zero_sub] using (heval 0).symm.trans hg0
  have ha_ne : ∀ a ∈ g.roots, a ≠ 0 := fun a ha ha0 ↦ by
    subst ha0
    have h0r : g.eval 0 = 0 := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hgne).mp ha)
    rw [hg0] at h0r; norm_num at h0r
  have hprod_mul : (g.roots.map (fun a ↦ z - a)).prod =
      (g.roots.map (fun a ↦ -a)).prod * (g.roots.map (fun a ↦ 1 - z / a)).prod := by
    rw [← Multiset.prod_map_mul]; congr 1
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    have hane := ha_ne a ha; field_simp [hane]; ring
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]; change g.eval z = _
  rw [heval z, hprod_mul, ← mul_assoc, h0_eq, one_mul]

/-! ### 2. Holomorphic Jost Logarithm on the Closed Unit Disk -/

/-- Canonical branch of $\log \hat{F}(z)$ on the closed unit disk defined as the sum of
principal logarithms $\sum_{a \in R} \log(1 - z / a)$ over the complex root multiset of
`jostPoly v J`. -/
def jostLog (v : ℕ → ℝ) (J : ℕ) (z : ℂ) : ℂ :=
  (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map (fun a ↦ Complex.log (1 - z / a))).sum

/-- Definitional formula for `jostLog`. -/
theorem jostLog_def (v : ℕ → ℝ) (J : ℕ) :
    jostLog v J = fun z : ℂ ↦
      (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map (fun a ↦ Complex.log (1 - z / a))).sum :=
  by rfl

/-- Normalization `jostLog v J 0 = 0`. -/
@[simp] theorem jostLog_zero (v : ℕ → ℝ) (J : ℕ) : jostLog v J 0 = 0 := by rw [jostLog_def]; simp

private lemma one_sub_div_re_pos {z a : ℂ} (hz : ‖z‖ ≤ 1) (ha : 1 < ‖a‖) :
    0 < (1 - z / a).re := by
  have hza : ‖z / a‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (by linarith)).mpr (hz.trans_lt ha)
  have hre : (z / a).re ≤ ‖z / a‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma exp_multiset_sum (s : Multiset ℂ) :
    Complex.exp s.sum = (s.map Complex.exp).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.sum_cons, Complex.exp_add, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma norm_exp_I_mul_le_one (p : ℝ) : ‖Complex.exp (Complex.I * (p : ℂ))‖ ≤ 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

section AdmissiblePhase
variable {v : ℕ → ℝ} {J : ℕ}

/-- Exponential identity $\exp(\mathrm{jostLog}(z)) = \hat{F}(z)$ on the closed unit disk
$\|z\| \le 1$ for an admissible potential. -/
theorem exp_jostLog (hv : IsAdmissiblePotential v J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Complex.exp (jostLog v J z) = Polynomial.aeval z (jostPoly v J) := by
  rw [jostLog_def, exp_multiset_sum, Multiset.map_map, aeval_jostPoly_eq_prod_roots]
  congr 1
  refine Multiset.map_congr rfl fun a ha ↦ Complex.exp_log fun h0 ↦ ?_
  have hre := one_sub_div_re_pos hz (one_lt_norm_of_mem_roots_jostPoly hv ha)
  rw [h0, Complex.zero_re] at hre; linarith

private lemma roots_jostPoly_map_conj (v : ℕ → ℝ) (J : ℕ) :
    (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map (starRingEnd ℂ)) =
      ((jostPoly v J).map (algebraMap ℝ ℂ)).roots := by
  let g : ℂ[X] := (jostPoly v J).map (algebraMap ℝ ℂ)
  have hmap : g.map (starRingEnd ℂ) = g := by
    simp only [g, Polynomial.map_map]; congr 1; ext x; simp
  rw [← (IsAlgClosed.splits g).roots_map_of_injective (RingHom.injective (starRingEnd ℂ)), hmap]

/-- Conjugation symmetry $\mathrm{jostLog}(\bar z) = \overline{\mathrm{jostLog}(z)}$ on the
closed unit disk for an admissible potential. -/
theorem jostLog_star (hv : IsAdmissiblePotential v J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    jostLog v J (starRingEnd ℂ z) = starRingEnd ℂ (jostLog v J z) := by
  rw [jostLog_def]; dsimp only
  rw [map_multiset_sum, Multiset.map_map]
  conv_lhs => rw [← roots_jostPoly_map_conj v J, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  have hre := one_sub_div_re_pos hz (one_lt_norm_of_mem_roots_jostPoly hv ha)
  have harg : (1 - z / a).arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
  have hconj : 1 - starRingEnd ℂ z / starRingEnd ℂ a = starRingEnd ℂ (1 - z / a) := by simp
  simp only [Function.comp_apply, hconj, Complex.log_conj _ harg]

/-- Positivity $\hat{F}(x) > 0$ and real-logarithm identity
$\mathrm{jostLog}(x) = \ln \hat{F}(x)$ on $[-1, 1]$ for an admissible potential. -/
theorem jostLog_ofReal_eq_log (hv : IsAdmissiblePotential v J) {x : ℝ} (hx : |x| ≤ 1) :
    0 < (jostPoly v J).eval x ∧
      jostLog v J (x : ℂ) = (Real.log ((jostPoly v J).eval x) : ℂ) := by
  have hnorm : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hconj := jostLog_star hv hnorm; rw [Complex.conj_ofReal] at hconj
  have him : (jostLog v J (x : ℂ)).im = 0 := by
    have h := congrArg Complex.im hconj; simp only [Complex.conj_im] at h; linarith
  have hexp := exp_jostLog hv hnorm
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap] at hexp
  have hre := congrArg Complex.re hexp
  rw [Complex.exp_re, him, Real.cos_zero, mul_one, Complex.ofReal_re] at hre
  exact ⟨by rw [← hre]; exact Real.exp_pos _,
    by apply Complex.ext <;> simp [him, ← hre, Real.log_exp]⟩

/-- Holomorphicity (`ContDiffAt ℂ ⊤`) of `jostLog v J` at every point of the closed unit disk. -/
theorem contDiffAt_jostLog (hv : IsAdmissiblePotential v J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℂ (⊤ : ℕ∞) (jostLog v J) z := by
  rw [jostLog_def]
  have hgen : ∀ s : Multiset ℂ, (∀ a ∈ s, 1 < ‖a‖) →
      ContDiffAt ℂ (⊤ : ℕ∞) (fun w : ℂ ↦ (s.map (fun a ↦ Complex.log (1 - w / a))).sum) z := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => simpa using contDiffAt_const
    | cons a t ih =>
      have hterm : ContDiffAt ℂ (⊤ : ℕ∞) (fun w : ℂ ↦ Complex.log (1 - w / a)) z :=
        (Complex.contDiffAt_log (Or.inl (one_sub_div_re_pos hz
          (hs a (Multiset.mem_cons_self _ _))))).comp z
          (contDiffAt_const.sub (contDiffAt_id.div_const a))
      simpa only [Multiset.map_cons, Multiset.sum_cons] using
        hterm.add (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
  exact hgen _ fun a ha ↦ one_lt_norm_of_mem_roots_jostPoly hv ha

/-- Sum-over-roots complex derivative of `jostLog v J` on the closed unit disk. -/
theorem hasDerivAt_jostLog_sum_roots (hv : IsAdmissiblePotential v J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (jostLog v J) ((((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map
      (fun a ↦ -(a⁻¹) / (1 - z / a))).sum) z := by
  rw [jostLog_def]
  have hgen : ∀ s : Multiset ℂ, (∀ a ∈ s, 1 < ‖a‖) →
      HasDerivAt (fun w : ℂ ↦ (s.map (fun a ↦ Complex.log (1 - w / a))).sum)
        ((s.map (fun a ↦ -(a⁻¹) / (1 - z / a))).sum) z := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => simpa using hasDerivAt_const z (0 : ℂ)
    | cons a t ih =>
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w / a) (-(a⁻¹)) z := by
        have hpoly := (Polynomial.C (1 : ℂ) - Polynomial.C a⁻¹ * Polynomial.X).hasDerivAt z
        have hd : Polynomial.eval z
            (Polynomial.derivative (Polynomial.C (1 : ℂ) - Polynomial.C a⁻¹ * Polynomial.X)) =
            -(a⁻¹) := by
          simp
        rw [hd] at hpoly
        exact hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
          simp [div_eq_mul_inv]; ring)
      have hterm : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w / a)) (-(a⁻¹) / (1 - z / a)) z := by
        have h1 := (Complex.hasDerivAt_log (Or.inl (one_sub_div_re_pos hz
          (hs a (Multiset.mem_cons_self _ _))))).comp z hlin
        rwa [show (1 - z / a)⁻¹ * -(a⁻¹) = -(a⁻¹) / (1 - z / a) by ring] at h1
      have hcongr : (fun w : ℂ ↦ ((a ::ₘ t).map (fun b ↦ Complex.log (1 - w / b))).sum) =ᶠ[𝓝 z]
          (fun w : ℂ ↦ Complex.log (1 - w / a) +
            (t.map (fun b ↦ Complex.log (1 - w / b))).sum) :=
        Filter.Eventually.of_forall fun w ↦ by simp only [Multiset.map_cons, Multiset.sum_cons]
      simpa only [Multiset.map_cons, Multiset.sum_cons] using
        (hterm.add (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))).congr_of_eventuallyEq
          hcongr
  exact hgen _ fun a ha ↦ one_lt_norm_of_mem_roots_jostPoly hv ha

/-- Logarithmic derivative identity $\mathrm{jostLog}'(z) = \hat{F}'(z) / \hat{F}(z)$ on the
closed unit disk. -/
theorem hasDerivAt_jostLog (hv : IsAdmissiblePotential v J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (jostLog v J)
      (Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
        Polynomial.aeval z (jostPoly v J)) z := by
  have hd := hasDerivAt_jostLog_sum_roots hv hz
  let d := (((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map (fun a ↦ -(a⁻¹) / (1 - z / a))).sum
  have hpoly_d : HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w (jostPoly v J))
      (Polynomial.aeval z (Polynomial.derivative (jostPoly v J))) z :=
    (jostPoly v J).hasDerivAt_aeval z
  have hne := aeval_jostPoly_ne_zero_of_norm_le_one hv hz
  have hEq : (fun w : ℂ ↦ Complex.exp (jostLog v J w)) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ Polynomial.aeval w (jostPoly v J)) := by
    filter_upwards [hpoly_d.continuousAt.eventually_ne hne] with w hw
    rw [jostLog_def, exp_multiset_sum, Multiset.map_map, aeval_jostPoly_eq_prod_roots]
    congr 1
    refine Multiset.map_congr rfl fun a ha ↦ Complex.exp_log fun h0 ↦ hw ?_
    rw [aeval_jostPoly_eq_prod_roots]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, h0⟩)
  have heq_deriv := (hd.cexp.congr_of_eventuallyEq hEq.symm).unique hpoly_d
  rw [exp_jostLog hv hz] at heq_deriv
  have hd_eq : d = Polynomial.aeval z (Polynomial.derivative (jostPoly v J)) /
      Polynomial.aeval z (jostPoly v J) := eq_div_of_mul_eq hne (by rw [mul_comm, heq_deriv])
  simpa [d, hd_eq] using hd

end AdmissiblePhase

/-! ### 3. Scattering Phase $\eta(p)$, Derivative Bounds, and Spectral Phase $\delta(\lambda)$ -/

/-- Scattering log-amplitude
$\sigma(p) = \mathrm{Re}\,\mathrm{jostLog}(\mathrm{e}^{\mathrm{i}p})$. -/
def scatteringLogAmp (v : ℕ → ℝ) (J : ℕ) (p : ℝ) : ℝ :=
  (jostLog v J (Complex.exp (Complex.I * (p : ℂ)))).re

/-- Definitional formula for `scatteringLogAmp`. -/
theorem scatteringLogAmp_def (v : ℕ → ℝ) (J : ℕ) :
    scatteringLogAmp v J = fun p : ℝ ↦ (jostLog v J (Complex.exp (Complex.I * (p : ℂ)))).re := by
  rfl

/-- Scattering phase $\eta(p) = -\mathrm{Im}\,\mathrm{jostLog}(\mathrm{e}^{\mathrm{i}p})$. -/
def scatteringPhase (v : ℕ → ℝ) (J : ℕ) (p : ℝ) : ℝ :=
  -(jostLog v J (Complex.exp (Complex.I * (p : ℂ)))).im

/-- Definitional formula for `scatteringPhase`. -/
theorem scatteringPhase_def (v : ℕ → ℝ) (J : ℕ) :
    scatteringPhase v J = fun p : ℝ ↦ -(jostLog v J (Complex.exp (Complex.I * (p : ℂ)))).im := by
  rfl

private lemma exp_I_add_two_pi (p : ℝ) :
    Complex.exp (Complex.I * ((p + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (p : ℂ)) := by
  push_cast
  rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
    2 * (Real.pi : ℂ) * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]

/-- $2\pi$-periodicity of the scattering log-amplitude $\sigma(p)$. -/
theorem scatteringLogAmp_periodic (v : ℕ → ℝ) (J : ℕ) :
    Function.Periodic (scatteringLogAmp v J) (2 * Real.pi) := by
  intro p; simp only [scatteringLogAmp_def, exp_I_add_two_pi]

/-- $2\pi$-periodicity of the scattering phase $\eta(p)$. -/
theorem scatteringPhase_periodic (v : ℕ → ℝ) (J : ℕ) :
    Function.Periodic (scatteringPhase v J) (2 * Real.pi) := by
  intro p; simp only [scatteringPhase_def, exp_I_add_two_pi]

section ScatteringPhaseProps
variable {v : ℕ → ℝ} {J : ℕ}

private lemma jostLog_exp_neg (hv : IsAdmissiblePotential v J) (p : ℝ) :
    jostLog v J (Complex.exp (Complex.I * (-p : ℂ))) =
      starRingEnd ℂ (jostLog v J (Complex.exp (Complex.I * (p : ℂ)))) := by
  rw [show Complex.exp (Complex.I * (-p : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (p : ℂ))) by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1; ring]
  exact jostLog_star hv (norm_exp_I_mul_le_one p)

/-- Polar representation $F(p) = \exp(\sigma(p) - \mathrm{i}\eta(p))$ of the Jost function. -/
theorem exp_scatteringLogAmp_sub_I_mul_scatteringPhase (hv : IsAdmissiblePotential v J) (p : ℝ) :
    Complex.exp ((scatteringLogAmp v J p : ℂ) - Complex.I * (scatteringPhase v J p : ℂ)) =
      jostFun v J p := by
  rw [scatteringLogAmp_def, scatteringPhase_def, jostFun_apply,
    ← exp_jostLog hv (norm_exp_I_mul_le_one p)]
  congr 1; dsimp only; simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
  conv_rhs => rw [← Complex.re_add_im (jostLog v J (Complex.exp (Complex.I * (p : ℂ))))]
  ring

/-- Evenness $\sigma(-p) = \sigma(p)$ of the scattering log-amplitude. -/
theorem scatteringLogAmp_neg (hv : IsAdmissiblePotential v J) (p : ℝ) :
    scatteringLogAmp v J (-p) = scatteringLogAmp v J p := by
  rw [scatteringLogAmp_def]; dsimp only
  rw [Complex.ofReal_neg, jostLog_exp_neg hv p, Complex.conj_re]

/-- Oddness $\eta(-p) = -\eta(p)$ of the scattering phase. -/
theorem scatteringPhase_neg (hv : IsAdmissiblePotential v J) (p : ℝ) :
    scatteringPhase v J (-p) = -scatteringPhase v J p := by
  rw [scatteringPhase_def]; dsimp only
  rw [Complex.ofReal_neg, jostLog_exp_neg hv p, Complex.conj_im, neg_neg]

/-- Vanishing $\eta(0) = 0$ of the scattering phase at zero momentum. -/
theorem scatteringPhase_zero (hv : IsAdmissiblePotential v J) : scatteringPhase v J 0 = 0 := by
  have h := scatteringPhase_neg hv 0; rw [neg_zero] at h; linarith

/-- Vanishing $\eta(\pi) = 0$ of the scattering phase at the band edge $p = \pi$. -/
theorem scatteringPhase_pi (hv : IsAdmissiblePotential v J) :
    scatteringPhase v J Real.pi = 0 := by
  rw [scatteringPhase_def]; dsimp only
  rw [show Complex.exp (Complex.I * (Real.pi : ℂ)) = ((-1 : ℝ) : ℂ) by
      rw [mul_comm, Complex.exp_pi_mul_I]; norm_num,
    (jostLog_ofReal_eq_log hv (by norm_num)).2]; simp

/-- Smoothness ($C^\infty$) of the scattering log-amplitude $\sigma : \mathbb{R} \to \mathbb{R}$. -/
theorem contDiff_scatteringLogAmp (hv : IsAdmissiblePotential v J) :
    ContDiff ℝ (⊤ : ℕ∞) (scatteringLogAmp v J) := by
  rw [contDiff_iff_contDiffAt]; intro p
  have hlog := (contDiffAt_jostLog hv (norm_exp_I_mul_le_one p)).restrict_scalars ℝ
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ))) p :=
    (((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      ((jostLog v J) ∘ fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ))) p := hlog.comp p hexp
  have hre : ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun z : ℂ ↦ z.re) ∘ (jostLog v J) ∘ fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ))) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p hcomp
  simpa only [scatteringLogAmp_def, Function.comp_def] using hre

/-- Smoothness ($C^\infty$) of the scattering phase $\eta : \mathbb{R} \to \mathbb{R}$ on all of
$\mathbb{R}$. -/
theorem contDiff_scatteringPhase (hv : IsAdmissiblePotential v J) :
    ContDiff ℝ (⊤ : ℕ∞) (scatteringPhase v J) := by
  rw [contDiff_iff_contDiffAt]; intro p
  have hlog := (contDiffAt_jostLog hv (norm_exp_I_mul_le_one p)).restrict_scalars ℝ
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ))) p :=
    (((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      ((jostLog v J) ∘ fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ))) p := hlog.comp p hexp
  have him : ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun z : ℂ ↦ z.im) ∘ (jostLog v J) ∘ fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ))) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p hcomp
  simpa only [scatteringPhase_def, Function.comp_def] using him.neg

private lemma hasDerivAt_scatteringPhase_of_jostLog {p : ℝ} {d : ℂ}
    (hlog : HasDerivAt (jostLog v J) d (Complex.exp (Complex.I * (p : ℂ)))) :
    HasDerivAt (scatteringPhase v J) (-(Complex.exp (Complex.I * (p : ℂ)) * d).re) p := by
  have h1 : HasDerivAt (fun q : ℝ ↦ Complex.I * (q : ℂ)) Complex.I p := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := p)).const_mul Complex.I
  have hcomp : HasDerivAt (fun q : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (q : ℂ))))
      ((Complex.exp (Complex.I * (p : ℂ)) * Complex.I) • d) p :=
    (hlog.scomp p h1.cexp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have him : HasDerivAt (scatteringPhase v J)
      (-(Complex.imCLM ((Complex.exp (Complex.I * (p : ℂ)) * Complex.I) • d))) p :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hcomp).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by rw [scatteringPhase_def]; rfl)
  convert him using 1
  simp only [Complex.imCLM_apply, smul_eq_mul,
    show Complex.exp (Complex.I * (p : ℂ)) * Complex.I * d =
      Complex.I * (Complex.exp (Complex.I * (p : ℂ)) * d) by ring,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

/-- Sum-over-roots real derivative of `scatteringPhase v J` at any $p \in \mathbb{R}$. -/
theorem hasDerivAt_scatteringPhase_sum_roots (hv : IsAdmissiblePotential v J) (p : ℝ) :
    HasDerivAt (scatteringPhase v J)
      ((((jostPoly v J).map (algebraMap ℝ ℂ)).roots.map
        (fun a ↦ ((Complex.exp (Complex.I * (p : ℂ)) / a) /
          (1 - Complex.exp (Complex.I * (p : ℂ)) / a)).re)).sum) p := by
  let z := Complex.exp (Complex.I * (p : ℂ))
  have him := hasDerivAt_scatteringPhase_of_jostLog
    (hasDerivAt_jostLog_sum_roots hv (norm_exp_I_mul_le_one p))
  convert him using 1
  have hsum : ∀ s : Multiset ℂ, -(z * (s.map (fun a ↦ -(a⁻¹) / (1 - z / a))).sum).re =
      (s.map (fun a ↦ ((z / a) / (1 - z / a)).re)).sum := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.add_re, neg_add, ih,
        Multiset.map_cons, Multiset.sum_cons]; congr 1
      rw [← Complex.neg_re, show -(z * (-(a⁻¹) / (1 - z / a))) = (z / a) / (1 - z / a) by
        simp only [div_eq_mul_inv]; ring]
  exact (hsum _).symm

/-- Exact derivative formula $\eta'(p) = -\mathrm{Re}(\mathrm{e}^{\mathrm{i}p}
\hat{F}'(\mathrm{e}^{\mathrm{i}p}) / \hat{F}(\mathrm{e}^{\mathrm{i}p}))$. -/
theorem deriv_scatteringPhase_eq (hv : IsAdmissiblePotential v J) (p : ℝ) :
    deriv (scatteringPhase v J) p =
      -(Complex.exp (Complex.I * (p : ℂ)) *
        Polynomial.aeval (Complex.exp (Complex.I * (p : ℂ)))
          (Polynomial.derivative (jostPoly v J)) / jostFun v J p).re := by
  have hd := hasDerivAt_scatteringPhase_of_jostLog (hasDerivAt_jostLog hv (norm_exp_I_mul_le_one p))
  simpa only [jostFun_apply, mul_div_assoc] using hd.deriv

private lemma neg_half_lt_re_div_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    -(1 / 2 : ℝ) < (w / (1 - w)).re := by
  have h1w : 1 - w ≠ 0 := fun h0 ↦ by
    have : w = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hw; exact lt_irrefl 1 hw
  have hnsq_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
  have hnsq_w : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hnum : (w.re * (1 - w.re) + w.im * (-w.im)) * 2 + Complex.normSq (1 - w) =
      1 - Complex.normSq w := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
  have hcalc : (w / (1 - w)).re + 1 / 2 =
      (1 - Complex.normSq w) / (2 * Complex.normSq (1 - w)) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
    have hne := hnsq_pos.ne'; field_simp [hne]; linear_combination hnum
  have hpos : 0 < (1 - Complex.normSq w) / (2 * Complex.normSq (1 - w)) :=
    div_pos (by linarith) (by linarith)
  linarith

/-- Poisson-kernel lower bound $-\frac{1}{2}\deg\hat{F} \le \eta'(p)$ for all $p \in \mathbb{R}$.
-/
theorem neg_half_natDegree_le_deriv_scatteringPhase (hv : IsAdmissiblePotential v J) (p : ℝ) :
    -(((jostPoly v J).natDegree : ℝ) / 2) ≤ deriv (scatteringPhase v J) p := by
  rw [(hasDerivAt_scatteringPhase_sum_roots hv p).deriv]
  let g : ℂ[X] := (jostPoly v J).map (algebraMap ℝ ℂ)
  have hcard : g.roots.card = (jostPoly v J).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hle : ∀ s : Multiset ℂ, (∀ a ∈ s, 1 < ‖a‖) →
      -((s.card : ℝ) / 2) ≤
        (s.map (fun a ↦ ((Complex.exp (Complex.I * (p : ℂ)) / a) /
          (1 - Complex.exp (Complex.I * (p : ℂ)) / a)).re)).sum := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have hw : ‖Complex.exp (Complex.I * (p : ℂ)) / a‖ < 1 := by
        have ha : 1 < ‖a‖ := hs a (Multiset.mem_cons_self _ _)
        rw [norm_div, mul_comm, Complex.norm_exp_ofReal_mul_I]
        exact (div_lt_one (by linarith)).mpr ha
      have hterm := neg_half_lt_re_div_one_sub hw
      have hih := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
      linarith
  rw [← hcard]; exact hle g.roots fun a ha ↦ one_lt_norm_of_mem_roots_jostPoly hv ha

/-- Strict positivity bound $2(M - J) + 1 \le (2M + 1) + 2\eta'(p)$ on the quantization phase
derivative for every $M \ge J$ (including $J = 0$). -/
theorem quantization_deriv_lower_bound {M : ℕ} (hv : IsAdmissiblePotential v J) (p : ℝ) :
    2 * ((M : ℝ) - (J : ℝ)) + 1 ≤ (2 * (M : ℝ) + 1) + 2 * deriv (scatteringPhase v J) p := by
  have hdeg : ((jostPoly v J).natDegree : ℝ) ≤ 2 * (J : ℝ) := by
    exact_mod_cast natDegree_jostPoly_le_two_mul v J
  linarith [neg_half_natDegree_le_deriv_scatteringPhase hv p]

/-- Sharper positivity bound $2(M - J + 1) \le (2M + 1) + 2\eta'(p)$ when $J \ge 1$. -/
theorem quantization_deriv_lower_bound_of_pos {M : ℕ} (hv : IsAdmissiblePotential v J)
    (hJ : 1 ≤ J) (p : ℝ) :
    2 * ((M : ℝ) - (J : ℝ) + 1) ≤ (2 * (M : ℝ) + 1) + 2 * deriv (scatteringPhase v J) p := by
  have hnat := natDegree_jostPoly_le v J
  have hcast : ((jostPoly v J).natDegree : ℝ) + 1 ≤ 2 * (J : ℝ) := by
    exact_mod_cast (by omega : (jostPoly v J).natDegree + 1 ≤ 2 * J)
  linarith [neg_half_natDegree_le_deriv_scatteringPhase hv p]

end ScatteringPhaseProps

/-- Spectral phase $\delta(\lambda) = \eta(\arccos(1 - \lambda / 2))$ on $[0, 4]$. -/
def spectralPhase (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  scatteringPhase v J (Real.arccos (1 - lam / 2))

/-- Definitional formula for `spectralPhase`. -/
theorem spectralPhase_def (v : ℕ → ℝ) (J : ℕ) :
    spectralPhase v J = fun lam : ℝ ↦ scatteringPhase v J (Real.arccos (1 - lam / 2)) := by rfl

/-- Change-of-variables identity $\delta(\omega(p)) = \eta(p)$ for $p \in [0, \pi]$. -/
theorem spectralPhase_realDispersion (v : ℕ → ℝ) (J : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 Real.pi) :
    spectralPhase v J (realDispersion p) = scatteringPhase v J p := by
  rw [spectralPhase_def, realDispersion_def]; dsimp only
  rw [show 1 - (2 - 2 * Real.cos p) / 2 = Real.cos p by ring, Real.arccos_cos hp.1 hp.2]

/-- Band-edge boundary condition $\delta(0) = 0$. -/
theorem spectralPhase_zero {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPhase v J 0 = 0 := by
  have h := spectralPhase_realDispersion v J ⟨le_rfl, Real.pi_pos.le⟩
  rwa [realDispersion_zero, scatteringPhase_zero hv] at h

/-- Band-edge boundary condition $\delta(4) = 0$. -/
theorem spectralPhase_four {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPhase v J 4 = 0 := by
  have h := spectralPhase_realDispersion v J ⟨Real.pi_pos.le, le_rfl⟩
  rwa [realDispersion_pi, scatteringPhase_pi hv] at h

/-- Smoothness ($C^\infty$) of `spectralPhase v J` on the open band $(0, 4)$. -/
theorem contDiffOn_spectralPhase {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (spectralPhase v J) (Set.Ioo 0 4) := by
  rw [spectralPhase_def]
  have hmaps : Set.MapsTo (fun lam : ℝ ↦ 1 - lam / 2) (Set.Ioo 0 4) ({-1, 1}ᶜ) := by
    intro lam hlam; simp only [Set.mem_Ioo] at hlam
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not; exact ⟨by linarith, by linarith⟩
  exact (contDiff_scatteringPhase hv).comp_contDiffOn
    (Real.contDiffOn_arccos.comp (contDiff_const.sub (contDiff_id.div_const 2)).contDiffOn hmaps)

/-- Chain-rule identity $\delta'(\omega(p)) \cdot 2\sin p = \eta'(p)$ on $(0, \pi)$. -/
theorem deriv_spectralPhase_realDispersion {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 Real.pi) :
    deriv (spectralPhase v J) (realDispersion p) * (2 * Real.sin p) =
      deriv (scatteringPhase v J) p := by
  have hdisp_mem : realDispersion p ∈ Set.Ioo (0 : ℝ) 4 := by
    rw [realDispersion_def]
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hp.1.le, hp.2.le⟩ hp.1
    have h2 := Real.strictAntiOn_cos ⟨hp.1.le, hp.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hp.2
    rw [Real.cos_zero] at h1; rw [Real.cos_pi] at h2; exact ⟨by linarith, by linarith⟩
  have hdiff_δ : DifferentiableAt ℝ (spectralPhase v J) (realDispersion p) :=
    ((contDiffOn_spectralPhase hv).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hdisp_mem)
  have hderiv_ω : HasDerivAt realDispersion (2 * Real.sin p) p := by
    have h := (hasDerivAt_const p (2 : ℝ)).sub ((Real.hasDerivAt_cos p).const_mul 2)
    simpa only [zero_sub, mul_neg, neg_neg] using h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by rw [realDispersion_def]; rfl)
  have hEq : scatteringPhase v J =ᶠ[𝓝 p] (fun q ↦ spectralPhase v J (realDispersion q)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    exact (spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩).symm
  exact ((hdiff_δ.hasDerivAt.comp p hderiv_ω).congr_of_eventuallyEq hEq).deriv.symm

end Papers.arxiv_1404_4325
