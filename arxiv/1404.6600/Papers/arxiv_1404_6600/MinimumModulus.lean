module

public import Papers.arxiv_1404_6600.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_1404_6600.AzizRather

/-!
# Minimum Modulus Bounds, Lacunary Growth Ratios, and Monomial Rigidity

This module develops minimum-modulus inequalities on circles $\{z \in \mathbb{C} : |z| = k\}$ for
univariate complex polynomials with restricted zeros, Rouché-free root confinement for leading-term
perturbations, the Gardner–Govil–Weems lacunary growth ratio inequality, and the resulting bounds
for the refined polar-derivative ratio $A_\mu$.

## Main declarations

* `Papers.«arxiv-1404.6600».div_pow_mul_norm_pow_le_norm_eval`,
  `Papers.«arxiv-1404.6600».natDegree_and_rootSet_sub_circleInfNorm_mul_X_pow`: exterior radial
  lower bound $(m / k^n) |z|^n \le |P(z)|$ for $|z| \ge k$ when all roots of $P$ lie in
  $|r| \le k$, and Rouché-free root confinement in $|r| < k$ for $P(z) - (m w / k^n) z^n$
  ($|w| < 1$, $m > 0$).
* `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_le_circleSupNorm`,
  `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_le_norm_coeff`,
  `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_lt_norm_coeff_iff`,
  `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_lt_norm_coeff_of_ne_monomial`,
  `Papers.«arxiv-1404.6600».lemma_Mm_counterexample_monomial`: unit-circle supremum comparison
  $m / k^n \le \max_{|z| = 1} |P(z)|$, leading-coefficient bound $m / k^n \le |a_n|$, strict
  inequality characterization $m / k^n < |a_n| \iff P(z) \ne a_n z^n$, and explicit quadratic
  monomial boundary witness $P(z) = z^2$ at $k = 1 / 2$.
* `Papers.«arxiv-1404.6600».mul_norm_coeff_le_sub_circleInfNorm`,
  `Papers.«arxiv-1404.6600».pow_le_gardnerGovilWeemsRatio`: refined lacunary coefficient bound
  $\mu |a_\mu| k^\mu \le n (|a_0| - m)$ for polynomials nonvanishing on $|z| < k$ and the
  Gardner–Govil–Weems growth ratio bound $k^\mu \le s_0$ for $|z| \le k$ ($k \ge 1$).
* `Papers.«arxiv-1404.6600».mul_norm_coeff_sub_le_natDegree_mul_sub_circleInfNorm`,
  `Papers.«arxiv-1404.6600».polarRefinementRatio_denom_pos_iff`,
  `Papers.«arxiv-1404.6600».polarRefinementRatio_le_pow_of_ne_monomial`: conjugate-reciprocal
  lacunary bound $\mu |a_{n - \mu}| \le n (|a_n| - m / k^n) k^\mu$, characterization of strict
  positivity of the denominator of $A_\mu$, and the bound $A_\mu \le k^\mu$ for
  $P(z) \ne a_n z^n$.

## Source correspondence

* `main.tex` (`arXiv:1404.6600v1`):
  - Section 2 (Lemma 2.3, Equations (2.7)–(2.8)):
    `Papers.«arxiv-1404.6600».div_pow_mul_norm_pow_le_norm_eval`,
    `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_le_circleSupNorm`,
    `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_le_norm_coeff`,
    `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_lt_norm_coeff_iff`,
    `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_lt_norm_coeff_of_ne_monomial`,
    `Papers.«arxiv-1404.6600».lemma_Mm_counterexample_monomial`.
  - Section 2 (Lemma 2.5, perturbation root confinement):
    `Papers.«arxiv-1404.6600».natDegree_and_rootSet_sub_circleInfNorm_mul_X_pow`.
  - Section 2 (Lemma 2.6, Equation (2.16)):
    `Papers.«arxiv-1404.6600».mul_norm_coeff_le_sub_circleInfNorm`,
    `Papers.«arxiv-1404.6600».pow_le_gardnerGovilWeemsRatio`.
  - Section 2 (Lemma 2.7, Equation (2.17), Equation (1.6)):
    `Papers.«arxiv-1404.6600».mul_norm_coeff_sub_le_natDegree_mul_sub_circleInfNorm`,
    `Papers.«arxiv-1404.6600».polarRefinementRatio_denom_pos_iff`,
    `Papers.«arxiv-1404.6600».polarRefinementRatio_le_pow_of_ne_monomial`.

## Formalization notes

* In `arXiv:1404.6600v1`, Lemma 2.3 (Equation (2.8)) states the strict inequality
  $|a_n| > m / k^n$ for every degree-$n$ polynomial $P(z) = \sum_{j=1}^n a_j z^j$ having all its
  zeros in $|z| \le k \le 1$, where $m = \min_{|z| = k} |P(z)|$, and Lemma 2.7 (Equation (2.17))
  states $A_\mu \le k^\mu$ with $A_\mu$ defined by Equation (1.6). For a pure monomial
  $P(z) = a_n z^n$ ($a_n \ne 0$, $n \ge 1$), which satisfies $P(z) = \sum_{j=1}^n a_j z^j$ as well
  as $P(z) = a_n z^n + \sum_{j=\mu}^n a_{n - j} z^{n - j}$ (with $a_{n - j} = 0$) and has all its
  zeros at $0$ inside $|z| \le k$, the conjugate-reciprocal polynomial
  $Q(z) = z^n \overline{P(1 / \overline{z})} = \overline{a_n}$ is constant; thus $m = |a_n| k^n$,
  equality $|a_n| = m / k^n$ holds in Equation (2.8), and the denominator
  $n (|a_n| - m / k^n) k^{\mu - 1} + \mu |a_{n - \mu}|$ of $A_\mu$ vanishes. This boundary case
  is recorded by `Papers.«arxiv-1404.6600».lemma_Mm_counterexample_monomial` ($P(z) = z^2$,
  $k = 1 / 2$), while `Papers.«arxiv-1404.6600».circleInfNorm_div_pow_lt_norm_coeff_iff`,
  `Papers.«arxiv-1404.6600».polarRefinementRatio_denom_pos_iff`, and
  `Papers.«arxiv-1404.6600».polarRefinementRatio_le_pow_of_ne_monomial` establish the sharp
  characterization $P(z) \ne a_n z^n$.
-/

public section

open scoped Polynomial

open Polynomial

namespace Papers.arxiv_1404_6600

private lemma ne_zero_and_coeff_ne_zero_of_natDegree_eq {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) :
    p ≠ 0 ∧ p.coeff n ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp_deg; omega
  refine ⟨hp0, ?_⟩
  rw [← hp_deg, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hp0

private lemma diffContOnCl_inv_eval_of_ne_zero {q : ℂ[X]} {R : ℝ}
    (hne : ∀ u : ℂ, ‖u‖ ≤ R → q.eval u ≠ 0) :
    DiffContOnCl ℂ (fun u ↦ (q.eval u)⁻¹) (Metric.ball (0 : ℂ) R) := by
  have hdiff_cb : DifferentiableOn ℂ (fun u ↦ (q.eval u)⁻¹) (Metric.closedBall (0 : ℂ) R) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact ((q.differentiable u).inv (hne u hu)).differentiableWithinAt
  exact ⟨hdiff_cb.mono Metric.ball_subset_closedBall,
    hdiff_cb.continuousOn.mono Metric.closure_ball_subset_closedBall⟩

private lemma circleInfNorm_le_norm_eval_of_eval_ne_zero {q : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hne : ∀ u : ℂ, ‖u‖ ≤ R → q.eval u ≠ 0) {u : ℂ} (hu : ‖u‖ ≤ R) :
    circleInfNorm R q ≤ ‖q.eval u‖ := by
  have hm_pos : 0 < circleInfNorm R q :=
    (circleInfNorm_pos_iff hR.le).mpr fun w hw ↦ hne w hw.le
  have hf_dc := diffContOnCl_inv_eval_of_ne_zero hne
  have hu_cl : u ∈ closure (Metric.ball (0 : ℂ) R) := by
    rwa [closure_ball (0 : ℂ) hR.ne', Metric.mem_closedBall, dist_zero_right]
  have hinv_le : ‖(q.eval u)⁻¹‖ ≤ (circleInfNorm R q)⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf_dc
      (fun w hw ↦ ?_) hu_cl
    have hwR : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere hw)
    rw [norm_inv]
    exact inv_anti₀ hm_pos (circleInfNorm_le_norm_eval hwR)
  rw [norm_inv] at hinv_le
  exact (inv_le_inv₀ (norm_pos_iff.mpr (hne u hu)) hm_pos).mp hinv_le

private lemma eq_C_eval_zero_of_circleInfNorm_eq_norm_eval_zero {q : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hne : ∀ u : ℂ, ‖u‖ ≤ R → q.eval u ≠ 0) (heq : circleInfNorm R q = ‖q.eval 0‖) :
    q = C (q.eval 0) := by
  have h0_pos : 0 < ‖q.eval 0‖ := norm_pos_iff.mpr (hne 0 (by simp [hR.le]))
  have hf_dc := diffContOnCl_inv_eval_of_ne_zero hne
  have hmax : IsMaxOn (norm ∘ fun u : ℂ ↦ (q.eval u)⁻¹) (Metric.ball (0 : ℂ) R) 0 := by
    intro u hu
    have hu_le : ‖u‖ ≤ R := (mem_ball_zero_iff.mp hu).le
    have hq_le : ‖q.eval 0‖ ≤ ‖q.eval u‖ :=
      heq ▸ circleInfNorm_le_norm_eval_of_eval_ne_zero hR hne hu_le
    simp only [Function.comp_apply, norm_inv]
    exact inv_anti₀ h0_pos hq_le
  have hconst := Complex.eqOn_closedBall_of_isMaxOn_norm hf_dc hmax
  have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) R).Infinite :=
    (Set.Ioo_infinite hR).image Complex.ofReal_injective.injOn
  refine eq_of_infinite_eval_eq q (C (q.eval 0)) (hinf.mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  have ht_cb : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_of_nonneg ht.1.le]
    exact ht.2.le
  have hinv_eq : (q.eval (t : ℂ))⁻¹ = (q.eval 0)⁻¹ := hconst ht_cb
  rw [Set.mem_ofPred_eq, eval_C]
  exact inv_inj.mp hinv_eq

private lemma conjReverse_eval_ne_zero_of_lt_inv {n : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {u : ℂ}
    (hu : ‖u‖ < k⁻¹) :
    (p.conjReverse n).eval u ≠ 0 := by
  obtain ⟨hp0, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg hn
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  intro hqu
  by_cases hu0 : u = 0
  · subst hu0
    rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
      map_eq_zero] at hqu
    exact hcn hqu
  · have hpu : p.eval (starRingEnd ℂ u)⁻¹ = 0 := (eval_conjReverse_eq_zero_iff hdeg hu0).mp hqu
    have hle : ‖(starRingEnd ℂ u)⁻¹‖ ≤ k :=
      hroots _ ((mem_rootSet_of_ne hp0).mpr (by simpa using hpu))
    rw [norm_inv, Complex.norm_conj] at hle
    exact ((lt_inv_comm₀ hk0 (norm_pos_iff.mpr hu0)).mpr hu).not_ge hle

private lemma conjReverse_eval_ne_zero_of_circleInfNorm_pos {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) (hm_pos : 0 < circleInfNorm k p) {u : ℂ}
    (hu : ‖u‖ ≤ k⁻¹) :
    (p.conjReverse n).eval u ≠ 0 := by
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact conjReverse_eval_ne_zero_of_lt_inv hp_deg hn hk0 hroots hlt
  · have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (heq ▸ inv_ne_zero hk0.ne')
    intro hqu
    have hpu : p.eval (starRingEnd ℂ u)⁻¹ = 0 := (eval_conjReverse_eq_zero_iff hdeg hu0).mp hqu
    have hnorm : ‖(starRingEnd ℂ u)⁻¹‖ = k := by simp [heq]
    exact (circleInfNorm_pos_iff hk0.le).mp hm_pos _ hnorm hpu

private lemma circleInfNorm_div_pow_le_norm_eval_conjReverse {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {u : ℂ} (hu : ‖u‖ ≤ k⁻¹) :
    circleInfNorm k p / k ^ n ≤ ‖(p.conjReverse n).eval u‖ := by
  rcases eq_or_lt_of_le (circleInfNorm_nonneg k p) with hm0 | hm_pos
  · rw [← hm0, zero_div]
    exact norm_nonneg _
  · have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
    rw [← circleInfNorm_conjReverse hdeg hk0]
    exact circleInfNorm_le_norm_eval_of_eval_ne_zero (inv_pos.mpr hk0)
      (fun w hw ↦ conjReverse_eval_ne_zero_of_circleInfNorm_pos hp_deg hn hk0 hroots hm_pos hw) hu

/-! ### Exterior Radial Lower Bound and Perturbation Root Confinement -/

section ExteriorRadialAndPerturbation

/-- Exterior radial lower bound in terms of the circle minimum modulus: if `p : ℂ[X]` has degree
`p.natDegree = n ≥ 1` and all complex roots in `‖r‖ ≤ k` (`k > 0`), then
`(circleInfNorm k p / k ^ n) * ‖z‖ ^ n ≤ ‖p.eval z‖` for every `z : ℂ` with `k ≤ ‖z‖`. -/
theorem div_pow_mul_norm_pow_le_norm_eval {n : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ}
    (hz : k ≤ ‖z‖) :
    (circleInfNorm k p / k ^ n) * ‖z‖ ^ n ≤ ‖p.eval z‖ := by
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hz_pos : 0 < ‖z‖ := hk0.trans_le hz
  let u : ℂ := (starRingEnd ℂ z)⁻¹
  have hu_norm : ‖u‖ = ‖z‖⁻¹ := by simp [u]
  have hu_le : ‖u‖ ≤ k⁻¹ := hu_norm ▸ inv_anti₀ hk0 hz
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ inv_ne_zero hz_pos.ne')
  have hle := circleInfNorm_div_pow_le_norm_eval_conjReverse hp_deg hn hk0 hroots hu_le
  have hev : (p.conjReverse n).eval u = u ^ n * starRingEnd ℂ (p.eval z) := by
    rw [eval_conjReverse_of_ne_zero hdeg hu0]
    simp [u]
  rw [hev, norm_mul, norm_pow, hu_norm, Complex.norm_conj, inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (pow_pos hz_pos n)] at hle
  exact hle

/-- Rouché-free perturbation root confinement: if `p : ℂ[X]` has degree `p.natDegree = n ≥ 1`, all
complex roots in `‖r‖ ≤ k` (`k > 0`), and `0 < circleInfNorm k p`, then for every `w : ℂ` with
`‖w‖ < 1`, the perturbed polynomial `p - C ((circleInfNorm k p : ℂ) * w / (k : ℂ) ^ n) * X ^ n`
has exact degree `n` and every root in `ℂ` strictly inside `‖r‖ < k`. -/
theorem natDegree_and_rootSet_sub_circleInfNorm_mul_X_pow {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) (hm_pos : 0 < circleInfNorm k p) {w : ℂ}
    (hw : ‖w‖ < 1) :
    (p - C ((circleInfNorm k p : ℂ) * w / (k : ℂ) ^ n) * X ^ n).natDegree = n ∧
      ∀ r ∈ (p - C ((circleInfNorm k p : ℂ) * w / (k : ℂ) ^ n) * X ^ n).rootSet ℂ, ‖r‖ < k := by
  let c : ℂ := (circleInfNorm k p : ℂ) * w / (k : ℂ) ^ n
  let F : ℂ[X] := p - C c * X ^ n
  have hkn_pos : 0 < k ^ n := pow_pos hk0 n
  have hc_norm : ‖c‖ = (circleInfNorm k p / k ^ n) * ‖w‖ := by
    dsimp [c]
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hm_pos.le, norm_pow,
      Complex.norm_of_nonneg hk0.le, mul_div_right_comm]
  have hcoeff_bound : circleInfNorm k p / k ^ n ≤ ‖p.coeff n‖ := by
    have h0 := circleInfNorm_div_pow_le_norm_eval_conjReverse hp_deg hn hk0 hroots
      (u := 0) (by simp [hk0.le])
    rwa [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
      Complex.norm_conj] at h0
  have hc_lt : ‖c‖ < ‖p.coeff n‖ := by
    rw [hc_norm]
    exact (mul_lt_of_lt_one_right (div_pos hm_pos hkn_pos) hw).trans_le hcoeff_bound
  have hFn_ne : F.coeff n ≠ 0 := by
    simp only [F, coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, sub_ne_zero]
    exact fun heq ↦ hc_lt.ne' (congrArg norm heq)
  have hF_le : F.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    simp [F, coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj), show ¬ j = n by omega]
  refine ⟨le_antisymm hF_le (le_natDegree_of_ne_zero hFn_ne), fun r hr ↦ ?_⟩
  by_contra! hr_ge
  have hpr : p.eval r = c * r ^ n := by
    have h0 : p.eval r - (circleInfNorm k p : ℂ) * w / (k : ℂ) ^ n * r ^ n = 0 := by
      simpa using (mem_rootSet.mp hr).2
    exact sub_eq_zero.mp h0
  have hrad := div_pow_mul_norm_pow_le_norm_eval hp_deg hn hk0 hroots hr_ge
  have hr_pos : 0 < ‖r‖ ^ n := pow_pos (hk0.trans_le hr_ge) n
  have hpr_norm : ‖p.eval r‖ = (circleInfNorm k p / k ^ n) * ‖r‖ ^ n * ‖w‖ := by
    rw [hpr, norm_mul, norm_pow, hc_norm]
    ring
  have hstrict : (circleInfNorm k p / k ^ n) * ‖r‖ ^ n * ‖w‖ <
      (circleInfNorm k p / k ^ n) * ‖r‖ ^ n :=
    mul_lt_of_lt_one_right (mul_pos (div_pos hm_pos hkn_pos) hr_pos) hw
  linarith

end ExteriorRadialAndPerturbation

/-! ### Minimum Modulus Coefficient and Unit-Circle Bounds -/

section MinimumModulusBounds

/-- If `p : ℂ[X]` has degree `p.natDegree = n ≥ 1` and all complex roots in `‖r‖ ≤ k` with
`0 < k ≤ 1`, then `circleInfNorm k p / k ^ n ≤ p.circleSupNorm`. -/
theorem circleInfNorm_div_pow_le_circleSupNorm {n : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    circleInfNorm k p / k ^ n ≤ p.circleSupNorm := by
  have h1 := div_pow_mul_norm_pow_le_norm_eval hp_deg hn hk0 hroots
    (z := 1) (by simpa using hk1)
  rw [norm_one, one_pow, mul_one] at h1
  exact h1.trans (norm_eval_le_circleSupNorm_of_norm_eq_one norm_one)

/-- Leading-coefficient upper bound on the scaled circle minimum modulus: if `p : ℂ[X]` has degree
`p.natDegree = n ≥ 1` and all complex roots in `‖r‖ ≤ k` (`k > 0`), then
`circleInfNorm k p / k ^ n ≤ ‖p.coeff n‖`. -/
theorem circleInfNorm_div_pow_le_norm_coeff {n : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    circleInfNorm k p / k ^ n ≤ ‖p.coeff n‖ := by
  have h0 := circleInfNorm_div_pow_le_norm_eval_conjReverse hp_deg hn hk0 hroots
    (u := 0) (by simp [hk0.le])
  rwa [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
    Complex.norm_conj] at h0

/-- Monomial rigidity for the leading-coefficient minimum-modulus inequality: for `p : ℂ[X]` of
degree `p.natDegree = n ≥ 1` with all complex roots in `‖r‖ ≤ k` (`k > 0`), strict inequality
`circleInfNorm k p / k ^ n < ‖p.coeff n‖` holds if and only if `p ≠ C (p.coeff n) * X ^ n`. -/
theorem circleInfNorm_div_pow_lt_norm_coeff_iff {n : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    circleInfNorm k p / k ^ n < ‖p.coeff n‖ ↔ p ≠ C (p.coeff n) * X ^ n := by
  refine ⟨fun hlt hmon ↦ ?_, fun hne ↦ ?_⟩
  · have hinf : circleInfNorm k p = ‖p.coeff n‖ * k ^ n := by
      conv_lhs => rw [hmon]
      exact circleInfNorm_C_mul_X_pow hk0.le (p.coeff n) n
    rw [hinf, mul_div_cancel_right₀ _ (pow_ne_zero n hk0.ne')] at hlt
    exact lt_irrefl _ hlt
  · refine lt_of_le_of_ne (circleInfNorm_div_pow_le_norm_coeff hp_deg hn hk0 hroots) fun heq ↦
      hne ?_
    obtain ⟨_, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg hn
    have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
    have hm_pos : 0 < circleInfNorm k p := by
      have hdiv_pos : 0 < circleInfNorm k p / k ^ n := heq.symm ▸ norm_pos_iff.mpr hcn
      exact (div_pos_iff_of_pos_right (pow_pos hk0 n)).mp hdiv_pos
    let Q : ℂ[X] := p.conjReverse n
    have hQ0 : Q.eval 0 = starRingEnd ℂ (p.coeff n) := by
      rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero]
    have hQ_eq : Q = C (starRingEnd ℂ (p.coeff n)) := by
      rw [← hQ0]
      refine eq_C_eval_zero_of_circleInfNorm_eq_norm_eval_zero (inv_pos.mpr hk0)
        (fun u hu ↦ conjReverse_eval_ne_zero_of_circleInfNorm_pos hp_deg hn hk0 hroots hm_pos hu) ?_
      rw [circleInfNorm_conjReverse hdeg hk0, hQ0, Complex.norm_conj, heq]
    calc
      p = Q.conjReverse n := (conjReverse_conjReverse hdeg).symm
      _ = (C (starRingEnd ℂ (p.coeff n))).conjReverse n := by rw [hQ_eq]
      _ = C (p.coeff n) * X ^ n := by
        rw [conjReverse_C, Complex.conj_conj, C_mul_X_pow_eq_monomial]

/-- If `p : ℂ[X]` has degree `p.natDegree = n ≥ 1`, all complex roots in `‖r‖ ≤ k` (`k > 0`), and
`p ≠ C (p.coeff n) * X ^ n`, then `circleInfNorm k p / k ^ n < ‖p.coeff n‖`. -/
theorem circleInfNorm_div_pow_lt_norm_coeff_of_ne_monomial {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) (hp_mon : p ≠ C (p.coeff n) * X ^ n) :
    circleInfNorm k p / k ^ n < ‖p.coeff n‖ :=
  (circleInfNorm_div_pow_lt_norm_coeff_iff hp_deg hn hk0 hroots).mpr hp_mon

/-- Quadratic monomial witness `p = X ^ 2` at `k = 1 / 2`: `p` has the expansion
`∑ j ∈ Finset.Icc 1 2, C (p.coeff j) * X ^ j`, degree `2`, `0 < k ≤ 1`, and all roots in
`‖r‖ ≤ k`, while `circleInfNorm k p / k ^ 2 = ‖p.coeff 2‖` (so strict inequality fails) and the
denominator of `p.polarRefinementRatio 2 2 k` vanishes. -/
theorem lemma_Mm_counterexample_monomial :
    let p : ℂ[X] := X ^ 2
    let k : ℝ := 1 / 2
    p = ∑ j ∈ Finset.Icc 1 2, C (p.coeff j) * X ^ j ∧
      p.natDegree = 2 ∧
      0 < k ∧
      k ≤ 1 ∧
      (∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) ∧
      circleInfNorm k p / k ^ 2 = ‖p.coeff 2‖ ∧
      ¬ (circleInfNorm k p / k ^ 2 < ‖p.coeff 2‖) ∧
      (2 : ℝ) * (‖p.coeff 2‖ - circleInfNorm k p / k ^ 2) * k ^ (2 - 1) +
        (2 : ℝ) * ‖p.coeff (2 - 2)‖ = 0 := by
  dsimp only
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have heq_norm : circleInfNorm (1 / 2) (X ^ 2 : ℂ[X]) / (1 / 2 : ℝ) ^ 2 =
      ‖(X ^ 2 : ℂ[X]).coeff 2‖ := by
    rw [circleInfNorm_X_pow (by norm_num) 2, coeff_X_pow_self, norm_one]
    norm_num
  refine ⟨?_, natDegree_X_pow 2, by norm_num, by norm_num, ?_, heq_norm, heq_norm ▸ lt_irrefl _,
    ?_⟩
  · rw [hIcc]
    simp [coeff_X_pow]
  · intro r hr
    have hr0 : r = 0 :=
      (pow_eq_zero_iff (by omega)).mp (by simpa using (mem_rootSet.mp hr).2 : r ^ 2 = 0)
    rw [hr0, norm_zero]
    norm_num
  · rw [heq_norm, sub_self, mul_zero, zero_mul, zero_add, Nat.sub_self, coeff_X_pow,
      ite_eq_right (by omega), norm_zero, mul_zero]

end MinimumModulusBounds

/-! ### Gardner–Govil–Weems Lacunary Growth Ratio Bound -/

section GardnerGovilWeems

private lemma mul_norm_coeff_le_of_eval_ne_zero_ball {n μ : ℕ} {f : ℂ[X]}
    (hf_deg : ∀ j > n, f.coeff j = 0) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hf_lac : ∀ j, 1 ≤ j → j < μ → f.coeff j = 0) {k : ℝ} (hk0 : 0 < k)
    (hf_zero : ∀ z : ℂ, ‖z‖ < k → f.eval z ≠ 0) :
    (μ : ℝ) * ‖f.coeff μ‖ * k ^ μ ≤ (n : ℝ) * ‖f.coeff 0‖ := by
  have hf0 : f.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact hf_zero 0 (by simpa using hk0)
  let q : ℂ[X] := f.conjReverse n
  have hqn : q.coeff n ≠ 0 := by
    simp [q, coeff_conjReverse, hf0]
  have hq_deg : q.natDegree = n :=
    le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj)
      (le_natDegree_of_ne_zero hqn)
  have hq_lac : ∀ j, 1 ≤ j → j < μ → q.coeff (n - j) = 0 := fun j hj1 hjμ ↦ by
    rw [coeff_conjReverse, ite_eq_left (Nat.sub_le n j),
      show n - (n - j) = j by omega, hf_lac j hj1 hjμ, map_zero]
  have hq_roots : ∀ r ∈ q.rootSet ℂ, ‖r‖ ≤ k⁻¹ := fun r hr ↦
    norm_le_inv_of_isRoot_conjReverse hf_deg hk0 hf_zero (by simpa using (mem_rootSet.mp hr).2)
  have hvieta := mul_norm_coeff_sub_le_natDegree_mul_pow hq_deg hμ1 hμn hq_lac
    (inv_nonneg.mpr hk0.le) hq_roots
  have hq_sub : ‖q.coeff (n - μ)‖ = ‖f.coeff μ‖ := by
    simp [q, coeff_conjReverse, show n - (n - μ) = μ by omega]
  have hq_top : ‖q.coeff n‖ = ‖f.coeff 0‖ := by simp [q, coeff_conjReverse]
  rw [hq_sub, hq_top, inv_pow] at hvieta
  have hmul := mul_le_mul_of_nonneg_right hvieta (pow_nonneg hk0.le μ)
  rwa [mul_assoc ((n : ℝ) * ‖f.coeff 0‖), inv_mul_cancel₀ (pow_ne_zero μ hk0.ne'),
    mul_one] at hmul

/-- Refined lacunary coefficient bound for polynomials nonvanishing in an open disk: if `p : ℂ[X]`
has `p.coeff j = 0` for `j > n` and for `1 ≤ j < μ` (`1 ≤ μ ≤ n`), and `p.eval z ≠ 0` whenever
`‖z‖ < k` (`k > 0`), then
`(μ : ℝ) * ‖p.coeff μ‖ * k ^ μ ≤ (n : ℝ) * (‖p.coeff 0‖ - circleInfNorm k p)`. -/
theorem mul_norm_coeff_le_sub_circleInfNorm {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : ∀ j > n, p.coeff j = 0) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff j = 0) {k : ℝ} (hk0 : 0 < k)
    (hzero : ∀ z : ℂ, ‖z‖ < k → p.eval z ≠ 0) :
    (μ : ℝ) * ‖p.coeff μ‖ * k ^ μ ≤ (n : ℝ) * (‖p.coeff 0‖ - circleInfNorm k p) := by
  let m : ℝ := circleInfNorm k p
  rcases eq_or_lt_of_le (circleInfNorm_nonneg k p) with hm0 | hm_pos
  · change (μ : ℝ) * ‖p.coeff μ‖ * k ^ μ ≤ (n : ℝ) * (‖p.coeff 0‖ - m)
    rw [show m = 0 from hm0.symm, sub_zero]
    exact mul_norm_coeff_le_of_eval_ne_zero_ball hp_deg hμ1 hμn hlac hk0 hzero
  · have hp_ne_cb : ∀ z : ℂ, ‖z‖ ≤ k → p.eval z ≠ 0 := fun z hz ↦ by
      rcases lt_or_eq_of_le hz with hlt | heq
      · exact hzero z hlt
      · exact (circleInfNorm_pos_iff hk0.le).mp hm_pos z heq
    have hm_le : ∀ z : ℂ, ‖z‖ ≤ k → m ≤ ‖p.eval z‖ := fun z hz ↦
      circleInfNorm_le_norm_eval_of_eval_ne_zero hk0 hp_ne_cb hz
    have hm_le_c0 : m ≤ ‖p.coeff 0‖ := by
      rw [coeff_zero_eq_eval_zero]
      exact hm_le 0 (by simp [hk0.le])
    have hc0_pos : 0 < ‖p.coeff 0‖ := hm_pos.trans_le hm_le_c0
    have hstep : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (μ : ℝ) * ‖p.coeff μ‖ * k ^ μ ≤ (n : ℝ) * (‖p.coeff 0‖ - r * m) := by
      intro r hr
      let u : ℂ := p.coeff 0 / (‖p.coeff 0‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_of_nonneg hc0_pos.le, div_self hc0_pos.ne']
      let pr : ℂ[X] := p - C (((r * m : ℝ) : ℂ) * u)
      have hpr_deg : ∀ j > n, pr.coeff j = 0 := fun j hj ↦ by
        simp [pr, hp_deg j hj, coeff_C, show j ≠ 0 by omega]
      have hpr_lac : ∀ j, 1 ≤ j → j < μ → pr.coeff j = 0 := fun j hj1 hjμ ↦ by
        simp [pr, hlac j hj1 hjμ, coeff_C, show j ≠ 0 by omega]
      have hpr_μ : pr.coeff μ = p.coeff μ := by
        simp [pr, coeff_C, show μ ≠ 0 by omega]
      have hpr_zero : ∀ z : ℂ, ‖z‖ < k → pr.eval z ≠ 0 := fun z hz h0 ↦ by
        have heq : p.eval z = ((r * m : ℝ) : ℂ) * u := sub_eq_zero.mp (by simpa [pr] using h0)
        have hnorm_eq : ‖p.eval z‖ = r * m := by
          rw [heq, norm_mul, Complex.norm_of_nonneg (mul_pos hr.1 hm_pos).le, hu_norm, mul_one]
        have hlt_m : r * m < m := mul_lt_of_lt_one_left hm_pos hr.2
        linarith [hm_le z hz.le]
      have hpr_c0 : ‖pr.coeff 0‖ = ‖p.coeff 0‖ - r * m := by
        have hsub_nn : 0 ≤ ‖p.coeff 0‖ - r * m := by
          linarith [mul_lt_of_lt_one_left hm_pos hr.2]
        have hc0_eq : pr.coeff 0 = u * ((‖p.coeff 0‖ - r * m : ℝ) : ℂ) := by
          simp only [pr, coeff_sub, coeff_C_zero, u]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hc0_pos.ne']
        rw [hc0_eq, norm_mul, hu_norm, one_mul, Complex.norm_of_nonneg hsub_nn]
      have hb := mul_norm_coeff_le_of_eval_ne_zero_ball hpr_deg hμ1 hμn hpr_lac hk0 hpr_zero
      rwa [hpr_μ, hpr_c0] at hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnm_pos : 0 < (n : ℝ) * m :=
      mul_pos (Nat.cast_pos.mpr (hμ1.trans hμn)) hm_pos
    let δ : ℝ := min (1 / 2) (ε / ((n : ℝ) * m))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hnm_pos)
    have hr_mem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [min_le_left (1 / 2) (ε / ((n : ℝ) * m))], by linarith⟩
    have hle_r := hstep (1 - δ) hr_mem
    have hδ_mul : (n : ℝ) * m * δ ≤ ε := by
      have hmin : δ ≤ ε / ((n : ℝ) * m) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left hmin hnm_pos.le).trans_eq (mul_div_cancel₀ ε hnm_pos.ne')
    linarith

/-- **Gardner–Govil–Weems Growth Ratio Inequality**: if `p : ℂ[X]` has degree `p.natDegree = n`
(`1 ≤ μ ≤ n`), vanishing low-degree coefficients `p.coeff j = 0` for `1 ≤ j < μ`, and no roots in
`‖z‖ ≤ k` with `1 ≤ k`, then `circleInfNorm k p < ‖p.coeff 0‖` and
`k ^ μ ≤ gardnerGovilWeemsRatio n μ k p`. -/
theorem pow_le_gardnerGovilWeemsRatio {n μ : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hμ1 : 1 ≤ μ) (hμn : μ ≤ n) (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff j = 0) {k : ℝ}
    (hk1 : 1 ≤ k) (hzero : ∀ z : ℂ, ‖z‖ ≤ k → p.eval z ≠ 0) :
    circleInfNorm k p < ‖p.coeff 0‖ ∧ k ^ μ ≤ gardnerGovilWeemsRatio n μ k p := by
  have hn : 1 ≤ n := hμ1.trans hμn
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hm_lt : circleInfNorm k p < ‖p.coeff 0‖ := by
    have hm_le : circleInfNorm k p ≤ ‖p.coeff 0‖ := by
      rw [coeff_zero_eq_eval_zero]
      exact circleInfNorm_le_norm_eval_of_eval_ne_zero hk0 hzero (by simp [hk0.le])
    refine lt_of_le_of_ne hm_le fun heq ↦ ?_
    rw [coeff_zero_eq_eval_zero] at heq
    have hp_const := eq_C_eval_zero_of_circleInfNorm_eq_norm_eval_zero hk0 hzero heq
    rw [hp_const, natDegree_C] at hp_deg
    omega
  refine ⟨hm_lt, ?_⟩
  have hsub_pos : 0 < ‖p.coeff 0‖ - circleInfNorm k p := sub_pos.mpr hm_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoeff := mul_norm_coeff_le_sub_circleInfNorm hdeg hμ1 hμn hlac hk0 fun z hz ↦ hzero z hz.le
  let t : ℝ := (μ : ℝ) / (n : ℝ) * (‖p.coeff μ‖ / (‖p.coeff 0‖ - circleInfNorm k p))
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  have ht_le : t * k ^ μ ≤ 1 := by
    have hrewrite : t * k ^ μ =
        ((μ : ℝ) * ‖p.coeff μ‖ * k ^ μ) / ((n : ℝ) * (‖p.coeff 0‖ - circleInfNorm k p)) := by
      dsimp [t]; field_simp [hn_pos.ne', hsub_pos.ne']
    rw [hrewrite, div_le_one (mul_pos hn_pos hsub_pos)]
    exact hcoeff
  have hden_pos : 0 < t * k ^ (μ + 1) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht_nn (pow_nonneg hk0.le _)) zero_lt_one
  rw [gardnerGovilWeemsRatio_def]
  change k ^ μ ≤ k ^ (μ + 1) * ((t * k ^ (μ - 1) + 1) / (t * k ^ (μ + 1) + 1))
  rw [← mul_div_assoc, le_div_iff₀ hden_pos]
  have hk_pow1 : k ^ (μ - 1) * k = k ^ μ := by rw [← pow_succ, Nat.sub_add_cancel hμ1]
  have hk_pow2 : k ^ (μ + 1) = k ^ μ * k := pow_succ k μ
  have hdiff :
      k ^ (μ + 1) * (t * k ^ (μ - 1) + 1) - k ^ μ * (t * k ^ (μ + 1) + 1) =
        k ^ μ * (k - 1) * (1 - t * k ^ μ) := by
    linear_combination t * k ^ μ * hk_pow1 + (t * k ^ (μ - 1) + 1 - t * k ^ μ * k) * hk_pow2
  have hnn : 0 ≤ k ^ μ * (k - 1) * (1 - t * k ^ μ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hk0.le μ) (sub_nonneg.mpr hk1)) (sub_nonneg.mpr ht_le)
  linarith

end GardnerGovilWeems

/-! ### Refined Lacunary Coefficient and Ratio Bounds (`A_μ ≤ k^μ`) -/

section PolarRefinementBounds

/-- Refined lacunary coefficient bound in terms of the circle minimum modulus: if `p : ℂ[X]` has
degree `p.natDegree = n` (`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex
roots in `‖r‖ ≤ k` (`k > 0`), then
`(μ : ℝ) * ‖p.coeff (n - μ)‖ ≤ (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ μ`. -/
theorem mul_norm_coeff_sub_le_natDegree_mul_sub_circleInfNorm {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    (μ : ℝ) * ‖p.coeff (n - μ)‖ ≤
      (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ μ := by
  have hn : 1 ≤ n := hμ1.trans hμn
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  let Q : ℂ[X] := p.conjReverse n
  have hQ_deg : ∀ j > n, Q.coeff j = 0 := fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj
  have hQ_lac : ∀ j, 1 ≤ j → j < μ → Q.coeff j = 0 :=
    conjReverse_coeff_eq_zero_of_lacunary hμn hlac
  have hQ_zero : ∀ u : ℂ, ‖u‖ < k⁻¹ → Q.eval u ≠ 0 := fun u hu ↦
    conjReverse_eval_ne_zero_of_lt_inv hp_deg hn hk0 hroots hu
  have hggw := mul_norm_coeff_le_sub_circleInfNorm hQ_deg hμ1 hμn hQ_lac (inv_pos.mpr hk0) hQ_zero
  have hQ_μ : ‖Q.coeff μ‖ = ‖p.coeff (n - μ)‖ := by simp [Q, coeff_conjReverse, hμn]
  have hQ_0 : ‖Q.coeff 0‖ = ‖p.coeff n‖ := by simp [Q, coeff_conjReverse]
  rw [hQ_μ, hQ_0, circleInfNorm_conjReverse hdeg hk0, inv_pow] at hggw
  have hmul := mul_le_mul_of_nonneg_right hggw (pow_nonneg hk0.le μ)
  rwa [mul_assoc ((μ : ℝ) * ‖p.coeff (n - μ)‖), inv_mul_cancel₀ (pow_ne_zero μ hk0.ne'),
    mul_one] at hmul

/-- For a lacunary polynomial `p : ℂ[X]` of degree `p.natDegree = n` (`1 ≤ μ ≤ n`,
`p.coeff (n - j) = 0` for `1 ≤ j < μ`) with all complex roots in `‖r‖ ≤ k` (`k > 0`), the
denominator `(n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
(μ : ℝ) * ‖p.coeff (n - μ)‖` of `polarRefinementRatio n μ k p` is strictly positive if and only if
`p ≠ C (p.coeff n) * X ^ n`. -/
theorem polarRefinementRatio_denom_pos_iff {n μ : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hμ1 : 1 ≤ μ) (hμn : μ ≤ n) (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ}
    (hk0 : 0 < k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    0 < (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
        (μ : ℝ) * ‖p.coeff (n - μ)‖ ↔
      p ≠ C (p.coeff n) * X ^ n := by
  have hn : 1 ≤ n := hμ1.trans hμn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hupper := mul_norm_coeff_sub_le_natDegree_mul_sub_circleInfNorm hp_deg hμ1 hμn hlac hk0
    hroots
  rw [← circleInfNorm_div_pow_lt_norm_coeff_iff hp_deg hn hk0 hroots]
  refine ⟨fun hden ↦ ?_, fun hlt ↦ ?_⟩
  · have hsum_le :
        (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
            (μ : ℝ) * ‖p.coeff (n - μ)‖ ≤
          ((n : ℝ) * (k ^ (μ - 1) + k ^ μ)) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) := by
      linarith
    have hfac_pos : 0 < (n : ℝ) * (k ^ (μ - 1) + k ^ μ) :=
      mul_pos hn_pos (add_pos (pow_pos hk0 (μ - 1)) (pow_pos hk0 μ))
    have hdiff_pos : 0 < ‖p.coeff n‖ - circleInfNorm k p / k ^ n :=
      pos_of_mul_pos_right (hden.trans_le hsum_le) hfac_pos.le
    exact sub_pos.mp hdiff_pos
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hn_pos (sub_pos.mpr hlt)) (pow_pos hk0 (μ - 1))) (by positivity)

/-- For a non-monomial lacunary polynomial `p : ℂ[X]` (`p ≠ C (p.coeff n) * X ^ n`) of degree
`p.natDegree = n` (`1 ≤ μ ≤ n`, `p.coeff (n - j) = 0` for `1 ≤ j < μ`) with all complex roots in
`‖r‖ ≤ k` (`0 < k ≤ 1`), the denominator of `polarRefinementRatio n μ k p` is strictly positive and
`polarRefinementRatio n μ k p ≤ k ^ μ`. -/
theorem polarRefinementRatio_le_pow_of_ne_monomial {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) (hp_mon : p ≠ C (p.coeff n) * X ^ n) :
    0 < (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
        (μ : ℝ) * ‖p.coeff (n - μ)‖ ∧
      polarRefinementRatio n μ k p ≤ k ^ μ := by
  have hden := (polarRefinementRatio_denom_pos_iff hp_deg hμ1 hμn hlac hk0 hroots).mpr hp_mon
  refine ⟨hden, ?_⟩
  have hbound := mul_norm_coeff_sub_le_natDegree_mul_sub_circleInfNorm hp_deg hμ1 hμn hlac hk0
    hroots
  rw [polarRefinementRatio_eq, div_le_iff₀ hden]
  let x : ℝ := ‖p.coeff n‖ - circleInfNorm k p / k ^ n
  have hk_pow1 : k ^ μ = k ^ (μ - 1) * k := by rw [← pow_succ, Nat.sub_add_cancel hμ1]
  have hk_pow2 : k ^ (2 * μ) = k ^ (μ - 1) * k * k ^ μ := by
    rw [← pow_succ, Nat.sub_add_cancel hμ1, ← pow_add, two_mul]
  have hdiff :
      k ^ μ * ((n : ℝ) * x * k ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖) -
        ((n : ℝ) * x * k ^ (2 * μ) + (μ : ℝ) * ‖p.coeff (n - μ)‖ * k ^ (μ - 1)) =
      k ^ (μ - 1) * (1 - k) * ((n : ℝ) * x * k ^ μ - (μ : ℝ) * ‖p.coeff (n - μ)‖) := by
    linear_combination
      (μ : ℝ) * ‖p.coeff (n - μ)‖ * hk_pow1 - (n : ℝ) * x * hk_pow2
  have hnn : 0 ≤ k ^ (μ - 1) * (1 - k) *
      ((n : ℝ) * x * k ^ μ - (μ : ℝ) * ‖p.coeff (n - μ)‖) :=
    mul_nonneg (mul_nonneg (pow_nonneg hk0.le _) (sub_nonneg.mpr hk1)) (sub_nonneg.mpr hbound)
  linarith

end PolarRefinementBounds

end Papers.arxiv_1404_6600

