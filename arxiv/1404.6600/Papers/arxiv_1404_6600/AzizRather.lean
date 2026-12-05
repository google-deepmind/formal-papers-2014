module

public import Papers.arxiv_1404_6600.Defs

import PaperLib.Analysis.Polynomial.EulerRayleigh
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Complex.Schwarz

/-!
# Aziz–Rather Lacunary Derivative Inequality and Pointwise Polar Derivative Bounds

This module proves the Aziz–Rather lacunary conjugate-reciprocal derivative inequality on the
complex unit circle together with the Vieta–Newton lacunary coefficient bound
$(\mu / n) |a_{n - \mu} / a_n| \le k^\mu$, the inequality $S_\mu \le k^\mu$, the resulting
pointwise lower bounds on $|P'(z)|$ and $|D_\alpha P(z)|$ for $|z| = 1$ and $|\alpha| \ge S_\mu$,
and the explicit quadratic counterexample showing that $D_\alpha P(z)$ need not keep all its zeros
in $|z| < k$ when $1 < \mu \le n$ and $|\alpha| \ge k^\mu$.

## Main declarations

* `Papers.«arxiv-1404.6600».mul_norm_coeff_sub_le_natDegree_mul_pow`,
  `Papers.«arxiv-1404.6600».div_mul_norm_coeff_div_le_pow`,
  `Papers.«arxiv-1404.6600».azizRatherRatio_le_pow`: Vieta–Newton lacunary coefficient inequality
  $\mu |a_{n - \mu}| \le n |a_n| k^\mu$, its quotient form
  $(\mu / n) |a_{n - \mu} / a_n| \le k^\mu$, and the bound $S_\mu \le k^\mu$.
* `Papers.«arxiv-1404.6600».norm_eval_derivative_conjReverse_le_azizRatherRatio_mul`,
  `Papers.«arxiv-1404.6600».norm_eval_derivative_conjReverse_le_pow_mul`,
  `Papers.«arxiv-1404.6600».aziz_rather_lemma`: the Aziz–Rather unit-circle derivative comparison
  $|(P^{*,n})'(z)| \le S_\mu |P'(z)| \le k^\mu |P'(z)|$ for lacunary polynomials with zeros in
  $|z| \le k \le 1$.
* `Papers.«arxiv-1404.6600».natDegree_mul_norm_eval_le_add_conjReverse`,
  `Papers.«arxiv-1404.6600».natDegree_div_one_add_pow_mul_norm_eval_le_derivative`,
  `Papers.«arxiv-1404.6600».norm_mul_derivative_sub_conjReverse_le_polarDeriv`,
  `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_of_azizRatherRatio_le`: pointwise unit-circle
  lower bounds for $|P'(z)|$ and $|D_\alpha P(z)|$ when $|\alpha| \ge S_\mu$.
* `Papers.«arxiv-1404.6600».dewan_polarDeriv_root_counterexample`: the quadratic witness
  $P(z) = 4 z^2 - 1$ with $k = 3 / 5$ and $\alpha = 2 / 5$ demonstrating that $D_\alpha P$ can have
  a root strictly outside $|z| \le k$ despite $|\alpha| > k^2$.

## Source correspondence

* `main.tex` (`arXiv:1404.6600v1`):
  - Section 1 (Introduction, quadratic counterexample to Laguerre-based step, p. 2):
    `Papers.«arxiv-1404.6600».dewan_polarDeriv_root_counterexample`.
  - Section 2 (Lemma 2.1, Equations (2.1)–(2.2)):
    `Papers.«arxiv-1404.6600».mul_norm_coeff_sub_le_natDegree_mul_pow`,
    `Papers.«arxiv-1404.6600».div_mul_norm_coeff_div_le_pow`,
    `Papers.«arxiv-1404.6600».azizRatherRatio_le_pow`,
    `Papers.«arxiv-1404.6600».norm_eval_derivative_conjReverse_le_azizRatherRatio_mul`,
    `Papers.«arxiv-1404.6600».norm_eval_derivative_conjReverse_le_pow_mul`,
    `Papers.«arxiv-1404.6600».aziz_rather_lemma`.
  - Section 2 (Lemma 2.2, Equations (2.3)–(2.6)):
    `Papers.«arxiv-1404.6600».natDegree_mul_norm_eval_le_add_conjReverse`,
    `Papers.«arxiv-1404.6600».natDegree_div_one_add_pow_mul_norm_eval_le_derivative`,
    `Papers.«arxiv-1404.6600».norm_mul_derivative_sub_conjReverse_le_polarDeriv`,
    `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_of_azizRatherRatio_le`.
-/

public section

open Filter Topology
open scoped Polynomial

open Polynomial

namespace Papers.arxiv_1404_6600

private lemma ne_zero_and_coeff_ne_zero_of_natDegree_eq {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) :
    p ≠ 0 ∧ p.coeff n ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp_deg; omega
  have hcn : p.coeff n ≠ 0 := by
    rw [← hp_deg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp0
  exact ⟨hp0, hcn⟩

/-! ### Lacunary Vieta–Newton Coefficient Bound and `S_μ ≤ k^μ` -/

section LacunaryCoeffBound

private lemma norm_multiset_pow_sum_le {s : Multiset ℂ} (μ : ℕ) {k : ℝ}
    (hs : ∀ r ∈ s, ‖r‖ ≤ k) :
    ‖(s.map (· ^ μ)).sum‖ ≤ (s.card : ℝ) * k ^ μ := by
  have hmap : ∀ x ∈ s, ‖x ^ μ‖ ≤ k ^ μ := fun x hx ↦ by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) (hs x hx) μ
  calc
    ‖(s.map (· ^ μ)).sum‖
        ≤ ((s.map (· ^ μ)).map norm).sum := norm_multiset_sum_le _
    _ = (s.map fun x ↦ ‖x ^ μ‖).sum := by rw [Multiset.map_map]; rfl
    _ ≤ (s.map fun _ ↦ k ^ μ).sum := Multiset.sum_map_le_sum_map _ _ hmap
    _ = (s.card : ℝ) * k ^ μ := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]

/-- If `p : ℂ[X]` has degree `p.natDegree = n` with `1 ≤ μ ≤ n`, vanishing intermediate
coefficients `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex roots in `‖r‖ ≤ k` (`0 ≤ k`),
then `(μ : ℝ) * ‖p.coeff (n - μ)‖ ≤ (n : ℝ) * ‖p.coeff n‖ * k ^ μ`. -/
theorem mul_norm_coeff_sub_le_natDegree_mul_pow {n μ : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hμ1 : 1 ≤ μ) (hμn : μ ≤ n) (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ}
    (hk0 : 0 ≤ k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    (μ : ℝ) * ‖p.coeff (n - μ)‖ ≤ (n : ℝ) * ‖p.coeff n‖ * k ^ μ := by
  rcases eq_or_ne (p.coeff (n - μ)) 0 with h0 | _
  · rw [h0, norm_zero, mul_zero]; positivity
  obtain ⟨hp0, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg (hμ1.trans hμn)
  let q : ℂ[X] := C (p.coeff n)⁻¹ * p
  have hq_deg : q.natDegree = n := by rw [natDegree_C_mul (inv_ne_zero hcn), hp_deg]
  have hq_monic : q.Monic := by
    rw [Monic.def, ← coeff_natDegree, hq_deg, coeff_C_mul, inv_mul_cancel₀ hcn]
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hNewton := hq_splits.rootPowerSum_add_sum_Icc_altCoeff_eq_zero hq_monic hμ1
  have hmid0 : ∑ i ∈ Finset.Icc 1 (μ - 1),
      (-1 : ℂ) ^ i * q.rootPowerSum (μ - i) * q.altCoeff i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [altCoeff_of_le (by omega), hq_deg, coeff_C_mul, hlac i hi.1 (by omega), mul_zero, mul_zero,
      mul_zero]
  have hlast : (-1 : ℂ) ^ μ * (μ : ℂ) * q.altCoeff μ =
      (μ : ℂ) * ((p.coeff n)⁻¹ * p.coeff (n - μ)) := by
    rw [altCoeff_of_le (hq_deg ▸ hμn), hq_deg, coeff_C_mul]
    calc
      (-1 : ℂ) ^ μ * (μ : ℂ) * ((-1 : ℂ) ^ μ * ((p.coeff n)⁻¹ * p.coeff (n - μ)))
          = ((-1 : ℂ) * (-1 : ℂ)) ^ μ * ((μ : ℂ) * ((p.coeff n)⁻¹ * p.coeff (n - μ))) := by
            rw [mul_pow]; ring
      _ = (μ : ℂ) * ((p.coeff n)⁻¹ * p.coeff (n - μ)) := by norm_num
  rw [hmid0, add_zero, hlast] at hNewton
  have hcoeff_eq : (μ : ℂ) * p.coeff (n - μ) = -(p.coeff n * q.rootPowerSum μ) := by
    have hmul := congrArg (fun w : ℂ ↦ p.coeff n * w) hNewton
    simp only [mul_add, mul_zero] at hmul
    have hc_cancel : p.coeff n * ((μ : ℂ) * ((p.coeff n)⁻¹ * p.coeff (n - μ))) =
        (μ : ℂ) * p.coeff (n - μ) := by field_simp [hcn]
    rw [hc_cancel] at hmul
    linear_combination hmul
  have hq_roots : ∀ r ∈ q.roots, ‖r‖ ≤ k := fun r hr ↦ by
    have hqr : q.eval r = 0 := (mem_roots hq_monic.ne_zero).mp hr
    simp only [q, eval_mul, eval_C, mul_eq_zero, inv_eq_zero] at hqr
    exact hroots r ((mem_rootSet_of_ne hp0).mpr (by simpa using hqr.resolve_left hcn))
  have hps_le : ‖q.rootPowerSum μ‖ ≤ (n : ℝ) * k ^ μ := by
    rw [rootPowerSum_def, ← hq_deg, hq_splits.natDegree_eq_card_roots]
    exact norm_multiset_pow_sum_le μ hq_roots
  have hnorm_eq := congrArg norm hcoeff_eq
  rw [norm_mul, Complex.norm_natCast, norm_neg, norm_mul] at hnorm_eq
  calc
    (μ : ℝ) * ‖p.coeff (n - μ)‖ = ‖p.coeff n‖ * ‖q.rootPowerSum μ‖ := hnorm_eq
    _ ≤ ‖p.coeff n‖ * ((n : ℝ) * k ^ μ) :=
      mul_le_mul_of_nonneg_left hps_le (norm_nonneg _)
    _ = (n : ℝ) * ‖p.coeff n‖ * k ^ μ := by ring

/-- Quotient form of the lacunary Vieta–Newton coefficient bound: if `p : ℂ[X]` has degree
`p.natDegree = n` with `1 ≤ μ ≤ n`, `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex roots
satisfy `‖r‖ ≤ k` (`0 ≤ k`), then `((μ : ℝ) / (n : ℝ)) * ‖p.coeff (n - μ) / p.coeff n‖ ≤ k ^ μ`. -/
theorem div_mul_norm_coeff_div_le_pow {n μ : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n)
    (hμ1 : 1 ≤ μ) (hμn : μ ≤ n) (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ}
    (hk0 : 0 ≤ k) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    ((μ : ℝ) / (n : ℝ)) * ‖p.coeff (n - μ) / p.coeff n‖ ≤ k ^ μ := by
  obtain ⟨_, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg (hμ1.trans hμn)
  have hcn_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr hcn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hμ1.trans hμn)
  rw [norm_div, div_mul_div_comm, div_le_iff₀ (mul_pos hn_pos hcn_pos), mul_comm (k ^ μ)]
  exact mul_norm_coeff_sub_le_natDegree_mul_pow hp_deg hμ1 hμn hlac hk0 hroots

/-- For a lacunary polynomial `p : ℂ[X]` of degree `p.natDegree = n` (`1 ≤ μ ≤ n`,
`p.coeff (n - j) = 0` for `1 ≤ j < μ`) whose complex roots lie in `‖r‖ ≤ k` with `0 < k ≤ 1`,
the auxiliary ratio `azizRatherRatio n μ k p` satisfies `azizRatherRatio n μ k p ≤ k ^ μ`. -/
theorem azizRatherRatio_le_pow {n μ : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ)
    (hμn : μ ≤ n) (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k)
    (hk1 : k ≤ 1) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    azizRatherRatio n μ k p ≤ k ^ μ := by
  obtain ⟨_, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg (hμ1.trans hμn)
  have hden := azizRatherRatio_denom_pos (μ := μ) (hμ1.trans hμn) hk0 hcn
  have hvieta := mul_norm_coeff_sub_le_natDegree_mul_pow hp_deg hμ1 hμn hlac hk0.le hroots
  rw [azizRatherRatio_eq, div_le_iff₀ hden]
  have hk_pow1 : k ^ μ = k ^ (μ - 1) * k := by rw [← pow_succ, Nat.sub_add_cancel hμ1]
  have hk_pow2 : k ^ (2 * μ) = k ^ (μ - 1) * k * k ^ μ := by
    rw [← pow_succ, Nat.sub_add_cancel hμ1, ← pow_add, two_mul]
  have hdiff :
      k ^ μ * ((n : ℝ) * ‖p.coeff n‖ * k ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖) -
        ((n : ℝ) * ‖p.coeff n‖ * k ^ (2 * μ) + (μ : ℝ) * ‖p.coeff (n - μ)‖ * k ^ (μ - 1)) =
      k ^ (μ - 1) * (1 - k) *
        ((n : ℝ) * ‖p.coeff n‖ * k ^ μ - (μ : ℝ) * ‖p.coeff (n - μ)‖) := by
    linear_combination
      (μ : ℝ) * ‖p.coeff (n - μ)‖ * hk_pow1 - (n : ℝ) * ‖p.coeff n‖ * hk_pow2
  have hnn : 0 ≤ k ^ (μ - 1) * (1 - k) *
      ((n : ℝ) * ‖p.coeff n‖ * k ^ μ - (μ : ℝ) * ‖p.coeff (n - μ)‖) :=
    mul_nonneg (mul_nonneg (pow_nonneg hk0.le _) (sub_nonneg.mpr hk1)) (sub_nonneg.mpr hvieta)
  linarith

end LacunaryCoeffBound

/-! ### Aziz–Rather Lacunary Derivative Inequality -/

section AzizRatherInequality

private lemma norm_eval_derivative_conjReverse_le_of_roots_le_one {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ ≤ ‖p.derivative.eval z‖ := by
  obtain ⟨hp0, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg hn
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  let q : ℂ[X] := p.conjReverse n
  have hq_deg : ∀ j > n, q.coeff j = 0 := fun _ hj ↦ coeff_conjReverse_eq_zero_of_gt hj
  have hq_zero : ∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0 := fun w hw hqw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      rw [← coeff_zero_eq_eval_zero] at hqw
      simp only [q, coeff_conjReverse, Nat.zero_le, ↓reduceIte, Nat.sub_zero, map_eq_zero] at hqw
      exact hcn hqw
    · have hpw : p.eval (starRingEnd ℂ w)⁻¹ = 0 :=
        (eval_conjReverse_eq_zero_iff hdeg hw0).mp hqw
      have hle1 : ‖(starRingEnd ℂ w)⁻¹‖ ≤ 1 :=
        hroots _ ((mem_rootSet_of_ne hp0).mpr (by simpa using hpw))
      rw [norm_inv, Complex.norm_conj] at hle1
      exact ((one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw).not_ge hle1
  have hmalik := mul_norm_eval_derivative_le_conjReverse hq_deg le_rfl hq_zero hz
  rwa [one_mul, conjReverse_conjReverse hdeg] at hmalik

private lemma conjReverse_comp_C_mul_X {n : ℕ} (p : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (p.comp (C (r : ℂ) * X)).conjReverse n =
      C ((r : ℂ) ^ n) * (p.conjReverse n).comp (C (r : ℂ)⁻¹ * X) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff, coeff_conjReverse, coeff_conjReverse]
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceIte, comp_C_mul_X_coeff, map_mul, map_pow, Complex.conj_ofReal]
    have hpow : (r : ℂ) ^ n * ((r : ℂ)⁻¹) ^ j = (r : ℂ) ^ (n - j) := by
      have hmul : (r : ℂ) ^ (n - j) * (r : ℂ) ^ j = (r : ℂ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [inv_pow, ← hmul, mul_inv_cancel_right₀ (pow_ne_zero j hrc)]
    rw [← hpow]; ring
  · simp [hj]

private lemma norm_eval_derivative_conjReverse_le_mul_of_lt {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k r : ℝ} (hkr : k < r)
    (hroots : ∀ w ∈ p.rootSet ℂ, ‖w‖ ≤ k) {u : ℂ} (hu : ‖u‖ = r⁻¹) :
    ‖(p.conjReverse n).derivative.eval u‖ ≤ r * ‖(p.derivative.conjReverse (n - 1)).eval u‖ := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp_deg; omega
  have hr0 : 0 < r := by
    have hcard : 0 < p.roots.card := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, hp_deg]; omega
    obtain ⟨w₀, hw₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    have hw₀_le : ‖w₀‖ ≤ k := hroots w₀
      ((mem_rootSet_of_ne hp0).mpr (by simpa using (mem_roots hp0).mp hw₀))
    linarith [norm_nonneg w₀]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  let pr : ℂ[X] := p.comp (C (r : ℂ) * X)
  have hpr_deg : pr.natDegree = n := by
    have hc_deg : (C (r : ℂ) * X).natDegree = 1 := natDegree_C_mul_X (r : ℂ) hrc
    rw [natDegree_comp, hp_deg, hc_deg, mul_one]
  have hpr_roots : ∀ w ∈ pr.rootSet ℂ, ‖w‖ ≤ 1 := fun w hw ↦ by
    have hpw : p.eval ((r : ℂ) * w) = 0 := by
      simpa [pr, eval_comp] using (mem_rootSet.mp hw).2
    have hle : ‖(r : ℂ) * w‖ ≤ k :=
      hroots _ ((mem_rootSet_of_ne hp0).mpr (by simpa using hpw))
    rw [norm_mul, Complex.norm_of_nonneg hr0.le] at hle
    exact ((le_div_iff₀' hr0).mpr hle).trans (div_le_one_of_le₀ hkr.le hr0.le)
  let ζ : ℂ := (r : ℂ) * u
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le, hu, mul_inv_cancel₀ hr0.ne']
  have h1 := norm_eval_derivative_conjReverse_le_of_roots_le_one hpr_deg hn hpr_roots hζ
  have hlhs : ‖(pr.conjReverse n).derivative.eval ζ‖ =
      r ^ (n - 1) * ‖(p.conjReverse n).derivative.eval u‖ := by
    rw [conjReverse_comp_C_mul_X p hr0, derivative_C_mul, derivative_comp, derivative_C_mul,
      derivative_X, mul_one, eval_mul, eval_C, eval_mul, eval_comp, eval_mul, eval_C, eval_X,
      show (r : ℂ)⁻¹ * ζ = u by dsimp [ζ]; exact inv_mul_cancel_left₀ hrc u,
      norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, norm_inv,
      Complex.norm_of_nonneg hr0.le]
    have hrpow : r ^ n * r⁻¹ = r ^ (n - 1) := by
      have hmul : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [← hmul, mul_inv_cancel_right₀ hr0.ne']
    linear_combination ‖(p.conjReverse n).derivative.eval u‖ * hrpow
  have hp'_deg : ∀ j > n - 1, p.derivative.coeff j = 0 := fun j hj ↦ by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ inv_ne_zero hr0.ne')
  have hu_inv : (starRingEnd ℂ u)⁻¹ = (r : ℂ) * ζ := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [ζ]
    have hconj : u * starRingEnd ℂ u = (((r⁻¹) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    calc
      starRingEnd ℂ u * ((r : ℂ) * ((r : ℂ) * u))
          = ((r : ℂ) ^ 2) * (u * starRingEnd ℂ u) := by ring
      _ = ((r ^ 2 * (r⁻¹) ^ 2 : ℝ) : ℂ) := by rw [hconj]; push_cast; ring
      _ = 1 := by push_cast; field_simp [hr0.ne']
  have hrhs : ‖pr.derivative.eval ζ‖ =
      r ^ n * ‖(p.derivative.conjReverse (n - 1)).eval u‖ := by
    have hpr_d : pr.derivative.eval ζ = (r : ℂ) * p.derivative.eval ((r : ℂ) * ζ) := by
      simp [pr, derivative_comp]
    have hH_ev := congrArg norm (eval_conjReverse_of_ne_zero hp'_deg hu0)
    rw [norm_mul, norm_pow, hu, Complex.norm_conj, hu_inv] at hH_ev
    rw [hpr_d, norm_mul, Complex.norm_of_nonneg hr0.le, hH_ev, inv_pow]
    have hrn : r * (r ^ (n - 1) * ((r ^ (n - 1))⁻¹ * ‖p.derivative.eval ((r : ℂ) * ζ)‖)) =
        r * ‖p.derivative.eval ((r : ℂ) * ζ)‖ := by field_simp [pow_ne_zero (n - 1) hr0.ne']
    have hrpow : r * r ^ (n - 1) = r ^ n := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    rw [← hrpow, mul_assoc]
    exact hrn.symm
  rw [hlhs, hrhs] at h1
  have hr_sub_pos : 0 < r ^ (n - 1) := pow_pos hr0 (n - 1)
  have h1' : r ^ (n - 1) * ‖(p.conjReverse n).derivative.eval u‖ ≤
      r ^ (n - 1) * (r * ‖(p.derivative.conjReverse (n - 1)).eval u‖) := by
    rwa [show r ^ (n - 1) * (r * ‖(p.derivative.conjReverse (n - 1)).eval u‖) =
      r ^ n * ‖(p.derivative.conjReverse (n - 1)).eval u‖ by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]]
  exact le_of_mul_le_mul_left h1' hr_sub_pos

private lemma moebius_mapsTo_closedBall {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    1 - starRingEnd ℂ a * ζ ≠ 0 ∧ ‖(ζ - a) / (1 - starRingEnd ℂ a * ζ)‖ ≤ 1 := by
  have hmul_lt : ‖starRingEnd ℂ a * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hζ).trans_lt ha
  have hne : 1 - starRingEnd ℂ a * ζ ≠ 0 := fun h0 ↦
    hmul_lt.ne' (by rw [← sub_eq_zero.mp h0, norm_one])
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  have hdiff : Complex.normSq (1 - starRingEnd ℂ a * ζ) - Complex.normSq (ζ - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq ζ) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have ha_sq : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hζ_sq : Complex.normSq ζ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
  have hsq_le : ‖ζ - a‖ ^ 2 ≤ ‖1 - starRingEnd ℂ a * ζ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    nlinarith
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

private lemma norm_le_add_div_one_add_mul_of_moebius_le {a ζ : ℂ} {r : ℝ} (ha : ‖a‖ < 1)
    (hr1 : r < 1) (hne : 1 - starRingEnd ℂ a * ζ ≠ 0)
    (hmoeb : ‖(ζ - a) / (1 - starRingEnd ℂ a * ζ)‖ ≤ r) :
    ‖ζ‖ ≤ (r + ‖a‖) / (1 + r * ‖a‖) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hmoeb
  let η : ℂ := (ζ - a) / (1 - starRingEnd ℂ a * ζ)
  have hη_le_r : ‖η‖ ≤ r := hmoeb
  have hη_lt1 : ‖η‖ < 1 := hη_le_r.trans_lt hr1
  have h1aη_ne : 1 + starRingEnd ℂ a * η ≠ 0 := by
    intro h0
    have hlt : ‖starRingEnd ℂ a * η‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg a) hη_lt1.le).trans_lt ha
    have heq : starRingEnd ℂ a * η = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hrel : η * (1 - starRingEnd ℂ a * ζ) = ζ - a := div_mul_cancel₀ _ hne
  have hζ_eq : ζ = (η + a) / (1 + starRingEnd ℂ a * η) :=
    eq_div_of_mul_eq h1aη_ne (by linear_combination -hrel)
  have hstep1 : ‖(η + a) / (1 + starRingEnd ℂ a * η)‖ ≤ (‖η‖ + ‖a‖) / (1 + ‖a‖ * ‖η‖) := by
    have hden1 : 0 < ‖1 + starRingEnd ℂ a * η‖ := norm_pos_iff.mpr h1aη_ne
    have hden2 : 0 < 1 + ‖a‖ * ‖η‖ := by positivity
    rw [norm_div, div_le_div_iff₀ hden1 hden2]
    have hre : (starRingEnd ℂ a * η).re ≤ ‖a‖ * ‖η‖ := by
      calc
        (starRingEnd ℂ a * η).re ≤ ‖starRingEnd ℂ a * η‖ := Complex.re_le_norm _
        _ = ‖a‖ * ‖η‖ := by rw [norm_mul, Complex.norm_conj]
    have ha_ns : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hη_ns : η.re ^ 2 + η.im ^ 2 = ‖η‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hns1 : ‖1 + starRingEnd ℂ a * η‖ ^ 2 =
        1 + 2 * (starRingEnd ℂ a * η).re + ‖a‖ ^ 2 * ‖η‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← ha_ns, ← hη_ns]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hns2 : ‖η + a‖ ^ 2 = ‖η‖ ^ 2 + 2 * (starRingEnd ℂ a * η).re + ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← ha_ns, ← hη_ns]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hsq_id :
        ((‖η‖ + ‖a‖) * ‖1 + starRingEnd ℂ a * η‖) ^ 2 -
          (‖η + a‖ * (1 + ‖a‖ * ‖η‖)) ^ 2 =
        2 * (‖a‖ * ‖η‖ - (starRingEnd ℂ a * η).re) * (1 - ‖a‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
      rw [mul_pow, mul_pow, hns1, hns2]
      ring
    have hnn : 0 ≤ 2 * (‖a‖ * ‖η‖ - (starRingEnd ℂ a * η).re) *
        (1 - ‖a‖ ^ 2) * (1 - ‖η‖ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hre))
        (by nlinarith [norm_nonneg a])) (by nlinarith [norm_nonneg η])
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have hstep2 : (‖η‖ + ‖a‖) / (1 + ‖a‖ * ‖η‖) ≤ (r + ‖a‖) / (1 + r * ‖a‖) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (r + ‖a‖) * (1 + ‖a‖ * ‖η‖) - (‖η‖ + ‖a‖) * (1 + r * ‖a‖) =
        (r - ‖η‖) * (1 - ‖a‖ ^ 2) := by ring
    have hnn : 0 ≤ (r - ‖η‖) * (1 - ‖a‖ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hη_le_r) (by nlinarith [norm_nonneg a])
    exact sub_nonneg.mp (hdiff.symm ▸ hnn)
  rw [hζ_eq]
  exact hstep1.trans hstep2

private lemma exists_lacunary_deriv_factor {n μ : ℕ} {p : ℂ[X]} (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) :
    ∃ g : ℂ[X], (p.conjReverse n).derivative = X ^ (μ - 1) * g ∧
      g.eval 0 = (μ : ℂ) * starRingEnd ℂ (p.coeff (n - μ)) := by
  let Q : ℂ[X] := p.conjReverse n
  have hQ_lac := conjReverse_coeff_eq_zero_of_lacunary hμn hlac
  let g : ℂ[X] := ∑ i ∈ Finset.range (n + 1 - μ), monomial i (Q.derivative.coeff (i + (μ - 1)))
  refine ⟨g, AddMonoidAlgebra.ext (DFunLike.ext _ _ fun m ↦ ?_), ?_⟩
  · rw [coeff_X_pow_mul']
    split_ifs with hm
    · dsimp [g, Q]
      rw [finsetSum_coeff]
      simp_rw [coeff_monomial, Finsupp.single_apply]
      by_cases hmn : m < n
      · rw [Finset.sum_ite_eq' (Finset.range (n + 1 - μ)) (m - (μ - 1))]
        simp [show m - (μ - 1) < n + 1 - μ by omega, Nat.sub_add_cancel hm]
      · rw [coeff_derivative, coeff_conjReverse_eq_zero_of_gt (by omega), zero_mul,
          Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)]
    · rw [coeff_derivative, hQ_lac (m + 1) (by omega) (by omega), zero_mul]
  · dsimp [g]
    rw [← coeff_zero_eq_eval_zero, finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1 - μ)) 0, ite_eq_left (by simp; omega), zero_add,
      coeff_derivative]
    have hsub : μ - 1 + 1 = μ := Nat.sub_add_cancel hμ1
    have hcast : ((μ - 1 : ℕ) : ℂ) + 1 = (μ : ℂ) := by exact_mod_cast hsub
    rw [hsub, hcast]
    simp only [Q, coeff_conjReverse, hμn, ↓reduceIte]
    ring

private lemma deriv_conjReverse_ne_zero_on_closedBall {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k r : ℝ} (hk0 : 0 ≤ k) (hkr : k < r)
    (hroots : ∀ w ∈ p.rootSet ℂ, ‖w‖ ≤ k) :
    (p.derivative.conjReverse (n - 1)).eval 0 = (n : ℂ) * starRingEnd ℂ (p.coeff n) ∧
      ∀ u : ℂ, ‖u‖ ≤ r⁻¹ → (p.derivative.conjReverse (n - 1)).eval u ≠ 0 := by
  obtain ⟨_, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg hn
  have hr0 : 0 < r := hk0.trans_lt hkr
  let H : ℂ[X] := p.derivative.conjReverse (n - 1)
  have hH0 : H.eval 0 = (n : ℂ) * starRingEnd ℂ (p.coeff n) := by
    rw [← coeff_zero_eq_eval_zero]
    simp only [H, coeff_conjReverse, Nat.zero_le, ↓reduceIte, Nat.sub_zero, coeff_derivative]
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
    rw [hsub, hcast, map_mul, map_natCast, mul_comm]
  refine ⟨hH0, fun u hu hHu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    rw [hH0, mul_eq_zero, Nat.cast_eq_zero, map_eq_zero] at hHu
    exact hHu.elim (by omega) hcn
  · have hp'_deg : ∀ j > n - 1, p.derivative.coeff j = 0 := fun j hj ↦ by
      rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    have hp'_ev : p.derivative.eval (starRingEnd ℂ u)⁻¹ = 0 :=
      (eval_conjReverse_eq_zero_iff hp'_deg hu0).mp hHu
    have hp_deg_pos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (hp_deg ▸ hn)
    have hp'0 : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hmem_d : (starRingEnd ℂ u)⁻¹ ∈ p.derivative.rootSet ℂ :=
      (mem_rootSet_of_ne hp'0).mpr (by simpa using hp'_ev)
    have hsub_cb : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) k := fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hroots w hw
    have hmem_cb : (starRingEnd ℂ u)⁻¹ ∈ Metric.closedBall (0 : ℂ) k :=
      (convex_closedBall (0 : ℂ) k).convexHull_subset_iff.mpr hsub_cb
        (rootSet_derivative_subset_convexHull_rootSet hp_deg_pos hmem_d)
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Complex.norm_conj] at hmem_cb
    have hr_le : r ≤ ‖u‖⁻¹ := (le_inv_comm₀ hr0 (norm_pos_iff.mpr hu0)).mpr hu
    linarith

private lemma norm_eval_derivative_conjReverse_le_azizRatherRatio_of_Ioo {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k r : ℝ} (hk0 : 0 < k)
    (hr : r ∈ Set.Ioo k 1) (hroots : ∀ w ∈ p.rootSet ℂ, ‖w‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ ≤ azizRatherRatio n μ r p * ‖p.derivative.eval z‖ := by
  have hn : 1 ≤ n := hμ1.trans hμn
  obtain ⟨_, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg hn
  have hr0 : 0 < r := hk0.trans hr.1
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  obtain ⟨g, hg_eq, hg0⟩ := exists_lacunary_deriv_factor hμ1 hμn hlac
  let H : ℂ[X] := p.derivative.conjReverse (n - 1)
  obtain ⟨hH0, hH_ne⟩ := deriv_conjReverse_ne_zero_on_closedBall hp_deg hn hk0.le hr.1 hroots
  let Ψ : ℂ → ℂ := fun w ↦ g.eval (w / (r : ℂ)) / ((r : ℂ) ^ μ * H.eval (w / (r : ℂ)))
  have hden_ne : ∀ w : ℂ, ‖w‖ ≤ 1 → (r : ℂ) ^ μ * H.eval (w / (r : ℂ)) ≠ 0 := fun w hw ↦
    mul_ne_zero (pow_ne_zero μ hrc) <| hH_ne _ <| by
      rw [norm_div, Complex.norm_of_nonneg hr0.le]
      exact (div_le_div_of_nonneg_right hw hr0.le).trans_eq (one_div r)
  have hΨ_diff_cb : DifferentiableOn ℂ Ψ (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((g.differentiable.comp (differentiable_id.div_const (r : ℂ))) w).div
      (((H.differentiable.comp (differentiable_id.div_const (r : ℂ))).const_mul ((r : ℂ) ^ μ)) w)
      (hden_ne w hw)
  have hΨ_dc : DiffContOnCl ℂ Ψ (Metric.ball (0 : ℂ) 1) :=
    ⟨hΨ_diff_cb.mono Metric.ball_subset_closedBall,
      hΨ_diff_cb.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hΨ_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖Ψ w‖ ≤ 1 := fun w hw ↦ by
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    let u : ℂ := w / (r : ℂ)
    have hu : ‖u‖ = r⁻¹ := by
      dsimp [u]; rw [norm_div, hw1, Complex.norm_of_nonneg hr0.le, one_div]
    have hQr := norm_eval_derivative_conjReverse_le_mul_of_lt hp_deg hn hr.1 hroots hu
    rw [hg_eq, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hu, inv_pow] at hQr
    have hg_le : ‖g.eval u‖ ≤ r ^ μ * ‖H.eval u‖ := by
      have hmul := mul_le_mul_of_nonneg_left hQr (pow_nonneg hr0.le (μ - 1))
      have hleft : r ^ (μ - 1) * ((r ^ (μ - 1))⁻¹ * ‖g.eval u‖) = ‖g.eval u‖ := by
        field_simp [pow_ne_zero (μ - 1) hr0.ne']
      have hright : r ^ (μ - 1) * (r * ‖H.eval u‖) = r ^ μ * ‖H.eval u‖ := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hμ1]
      rwa [hleft, hright] at hmul
    have hH_pos : 0 < r ^ μ * ‖H.eval u‖ :=
      mul_pos (pow_pos hr0 μ) (norm_pos_iff.mpr (hH_ne u hu.le))
    dsimp [Ψ]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
    exact (div_le_one hH_pos).mpr hg_le
  have hΨ_le1 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Ψ w‖ ≤ 1 := fun w hw ↦ by
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hΨ_dc
      (fun ζ hζ ↦ hΨ_sphere ζ (Metric.frontier_ball_subset_sphere hζ)) hw_cl
  let a : ℂ := Ψ 0
  have ha_norm : ‖a‖ = ((μ : ℝ) * ‖p.coeff (n - μ)‖) / ((n : ℝ) * ‖p.coeff n‖ * r ^ μ) := by
    dsimp [a, Ψ]
    rw [zero_div, hg0, hH0, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_conj,
      norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, norm_mul, Complex.norm_natCast,
      Complex.norm_conj]
    ring
  have ha_lt1 : ‖a‖ < 1 := by
    have hvieta := mul_norm_coeff_sub_le_natDegree_mul_pow hp_deg hμ1 hμn hlac hk0.le hroots
    have hk_lt_r : k ^ μ < r ^ μ := pow_lt_pow_left₀ hr.1 hk0.le (by omega)
    have hnc_pos : 0 < (n : ℝ) * ‖p.coeff n‖ :=
      mul_pos (Nat.cast_pos.mpr hn) (norm_pos_iff.mpr hcn)
    rw [ha_norm, div_lt_one (mul_pos hnc_pos (pow_pos hr0 μ))]
    exact hvieta.trans_lt (mul_lt_mul_of_pos_left hk_lt_r hnc_pos)
  let Φ : ℂ → ℂ := fun w ↦ (Ψ w - a) / (1 - starRingEnd ℂ a * Ψ w)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    have hw_le1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_cb
    have hΨ_at : DifferentiableAt ℂ Ψ w :=
      hΨ_diff_cb.differentiableAt (Metric.closedBall_mem_nhds_of_mem hw)
    exact ((hΨ_at.sub_const a).div
      ((differentiableAt_const (1 : ℂ)).sub (hΨ_at.const_mul (starRingEnd ℂ a)))
      (moebius_mapsTo_closedBall ha_lt1 (hΨ_le1 w hw_le1)).1).differentiableWithinAt
  have hΦ_maps : Set.MapsTo Φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun w hw ↦ by
      have hw_le1 : ‖w‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using Metric.ball_subset_closedBall hw
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (moebius_mapsTo_closedBall ha_lt1 (hΨ_le1 w hw_le1)).2
  have hΦ0 : Φ 0 = 0 := by simp [Φ, a]
  let w₀ : ℂ := (r : ℂ) * z
  have hw₀_norm : ‖w₀‖ = r := by
    dsimp [w₀]; rw [norm_mul, Complex.norm_of_nonneg hr0.le, hz, mul_one]
  have hΦ_w₀ : ‖Φ w₀‖ ≤ r := by
    have hsch := Complex.norm_le_norm_of_mapsTo_ball hΦ_diff hΦ_maps hΦ0
      (hw₀_norm.trans_lt hr.2)
    rwa [hw₀_norm] at hsch
  have hΨ_w₀ : ‖Ψ w₀‖ ≤ (r + ‖a‖) / (1 + r * ‖a‖) :=
    norm_le_add_div_one_add_mul_of_moebius_le ha_lt1 hr.2
      (moebius_mapsTo_closedBall ha_lt1 (hΨ_le1 w₀ (hw₀_norm.le.trans hr.2.le))).1 hΦ_w₀
  have hratio_eq : r ^ μ * ((r + ‖a‖) / (1 + r * ‖a‖)) = azizRatherRatio n μ r p := by
    have hnc_ne : (n : ℝ) * ‖p.coeff n‖ ≠ 0 :=
      (mul_pos (Nat.cast_pos.mpr hn) (norm_pos_iff.mpr hcn)).ne'
    have hden_r : (n : ℝ) * ‖p.coeff n‖ * r ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖ ≠ 0 :=
      (azizRatherRatio_denom_pos hn hr0 hcn).ne'
    have hr_pow1 : r ^ μ = r ^ (μ - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hμ1]
    have hr_pow2 : r ^ (2 * μ) = r ^ (μ - 1) * r ^ μ * r := by
      rw [← pow_add, ← pow_succ, show μ - 1 + μ + 1 = 2 * μ by omega]
    rw [ha_norm, azizRatherRatio_eq, hr_pow2, hr_pow1]
    field_simp [hnc_ne, hr0.ne', pow_ne_zero (μ - 1) hr0.ne', hden_r]
  have hp'_deg : ∀ j > n - 1, p.derivative.coeff j = 0 := fun j hj ↦ by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hHz : ‖H.eval z‖ = ‖p.derivative.eval z‖ :=
    norm_eval_conjReverse_of_norm_eq_one hp'_deg hz
  have hQz : ‖(p.conjReverse n).derivative.eval z‖ = ‖g.eval z‖ := by
    rw [hg_eq, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, one_mul]
  have hw₀_div : w₀ / (r : ℂ) = z := by dsimp [w₀]; exact mul_div_cancel_left₀ z hrc
  have hHz_pos : 0 < ‖p.derivative.eval z‖ := by
    rw [← hHz]; exact norm_pos_iff.mpr (hH_ne z (hz.trans_le ((one_le_inv₀ hr0).mpr hr.2.le)))
  dsimp [Ψ] at hΨ_w₀
  rw [hw₀_div, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, hHz, ← hQz,
    div_le_iff₀ (mul_pos (pow_pos hr0 μ) hHz_pos)] at hΨ_w₀
  calc
    ‖(p.conjReverse n).derivative.eval z‖
        ≤ (r + ‖a‖) / (1 + r * ‖a‖) * (r ^ μ * ‖p.derivative.eval z‖) := hΨ_w₀
    _ = r ^ μ * ((r + ‖a‖) / (1 + r * ‖a‖)) * ‖p.derivative.eval z‖ := by ring
    _ = azizRatherRatio n μ r p * ‖p.derivative.eval z‖ := by rw [hratio_eq]

/-- **Aziz–Rather Lacunary Derivative Inequality**: if `p : ℂ[X]` has degree `p.natDegree = n`
(`1 ≤ μ ≤ n`), vanishing intermediate coefficients `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all
complex roots in `‖r‖ ≤ k` with `0 < k ≤ 1`, then on the unit circle `‖z‖ = 1`,
`‖(p.conjReverse n).derivative.eval z‖ ≤ azizRatherRatio n μ k p * ‖p.derivative.eval z‖`. -/
theorem norm_eval_derivative_conjReverse_le_azizRatherRatio_mul {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ ≤ azizRatherRatio n μ k p * ‖p.derivative.eval z‖ := by
  have hn : 1 ≤ n := hμ1.trans hμn
  obtain ⟨_, hcn⟩ := ne_zero_and_coeff_ne_zero_of_natDegree_eq hp_deg hn
  rcases eq_or_lt_of_le hk1 with rfl | hk_lt
  · rw [azizRatherRatio_one hn hcn, one_mul]
    exact norm_eval_derivative_conjReverse_le_of_roots_le_one hp_deg hn hroots hz
  · have hden_k : (n : ℝ) * ‖p.coeff n‖ * k ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖ ≠ 0 :=
      (azizRatherRatio_denom_pos hn hk0 hcn).ne'
    have hcont : ContinuousAt (fun r : ℝ ↦ azizRatherRatio n μ r p * ‖p.derivative.eval z‖) k := by
      have heq : (fun r : ℝ ↦ azizRatherRatio n μ r p * ‖p.derivative.eval z‖) =
          fun r : ℝ ↦
            (((n : ℝ) * ‖p.coeff n‖ * r ^ (2 * μ) +
                (μ : ℝ) * ‖p.coeff (n - μ)‖ * r ^ (μ - 1)) /
              ((n : ℝ) * ‖p.coeff n‖ * r ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖)) *
            ‖p.derivative.eval z‖ := by
        ext r; rw [azizRatherRatio_eq]
      rw [heq]
      fun_prop (disch := exact hden_k)
    refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi k)) ?_
    filter_upwards [Ioo_mem_nhdsGT hk_lt] with r hr
    exact norm_eval_derivative_conjReverse_le_azizRatherRatio_of_Ioo
      hp_deg hμ1 hμn hlac hk0 hr hroots hz

/-- Coarse `k ^ μ` form of the Aziz–Rather lacunary derivative inequality: if `p : ℂ[X]` has degree
`p.natDegree = n` (`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex roots in
`‖r‖ ≤ k` with `0 < k ≤ 1`, then on `‖z‖ = 1`,
`‖(p.conjReverse n).derivative.eval z‖ ≤ k ^ μ * ‖p.derivative.eval z‖`. -/
theorem norm_eval_derivative_conjReverse_le_pow_mul {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ ≤ k ^ μ * ‖p.derivative.eval z‖ :=
  (norm_eval_derivative_conjReverse_le_azizRatherRatio_mul
    hp_deg hμ1 hμn hlac hk0 hk1 hroots hz).trans
    (mul_le_mul_of_nonneg_right (azizRatherRatio_le_pow hp_deg hμ1 hμn hlac hk0 hk1 hroots)
      (norm_nonneg _))

/-- Bundled Aziz–Rather lacunary derivative inequality on `‖z‖ = 1` together with the comparison
`azizRatherRatio n μ k p * ‖p.derivative.eval z‖ ≤ k ^ μ * ‖p.derivative.eval z‖` and the
coefficient bound `((μ : ℝ) / (n : ℝ)) * ‖p.coeff (n - μ) / p.coeff n‖ ≤ k ^ μ`. -/
theorem aziz_rather_lemma {n μ : ℕ} {p : ℂ[X]} (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ)
    (hμn : μ ≤ n) (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k)
    (hk1 : k ≤ 1) (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ ≤ azizRatherRatio n μ k p * ‖p.derivative.eval z‖ ∧
      azizRatherRatio n μ k p * ‖p.derivative.eval z‖ ≤ k ^ μ * ‖p.derivative.eval z‖ ∧
      ((μ : ℝ) / (n : ℝ)) * ‖p.coeff (n - μ) / p.coeff n‖ ≤ k ^ μ :=
  ⟨norm_eval_derivative_conjReverse_le_azizRatherRatio_mul hp_deg hμ1 hμn hlac hk0 hk1 hroots hz,
    mul_le_mul_of_nonneg_right (azizRatherRatio_le_pow hp_deg hμ1 hμn hlac hk0 hk1 hroots)
      (norm_nonneg _),
    div_mul_norm_coeff_div_le_pow hp_deg hμ1 hμn hlac hk0.le hroots⟩

end AzizRatherInequality

/-! ### Lacunary Polar Derivative Pointwise Bounds -/

section LacunaryPolarDerivBound

/-- Unit-circle triangle inequality relating `p` to the derivatives of `p` and `p.conjReverse n`:
if all coefficients of `p : ℂ[X]` above degree `n` vanish and `‖z‖ = 1`, then
`(n : ℝ) * ‖p.eval z‖ ≤ ‖(p.conjReverse n).derivative.eval z‖ + ‖p.derivative.eval z‖`. -/
theorem natDegree_mul_norm_eval_le_add_conjReverse {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    (n : ℝ) * ‖p.eval z‖ ≤ ‖(p.conjReverse n).derivative.eval z‖ + ‖p.derivative.eval z‖ := by
  rw [norm_eval_derivative_conjReverse_of_norm_eq_one hdeg hz]
  have htri := norm_add_le ((n : ℂ) * p.eval z - z * p.derivative.eval z)
    (z * p.derivative.eval z)
  rw [sub_add_cancel, norm_mul, Complex.norm_natCast, norm_mul, hz, one_mul] at htri
  exact htri

/-- Pointwise unit-circle inverse derivative bound for lacunary polynomials: if `p : ℂ[X]` has
degree `p.natDegree = n` (`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex
roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), then
`((n : ℝ) / (1 + k ^ μ)) * ‖p.eval z‖ ≤ ‖p.derivative.eval z‖` whenever `‖z‖ = 1`. -/
theorem natDegree_div_one_add_pow_mul_norm_eval_le_derivative {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ((n : ℝ) / (1 + k ^ μ)) * ‖p.eval z‖ ≤ ‖p.derivative.eval z‖ := by
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have h1 := natDegree_mul_norm_eval_le_add_conjReverse hdeg hz
  have h2 := norm_eval_derivative_conjReverse_le_pow_mul hp_deg hμ1 hμn hlac hk0 hk1 hroots hz
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Reverse triangle inequality for the polar derivative on `‖z‖ = 1`: when all coefficients of
`p : ℂ[X]` above degree `n` vanish,
`‖α‖ * ‖p.derivative.eval z‖ - ‖(p.conjReverse n).derivative.eval z‖ ≤ ‖(polarDeriv n α p).eval z‖`.
-/
theorem norm_mul_derivative_sub_conjReverse_le_polarDeriv {n : ℕ} {p : ℂ[X]}
    (hdeg : ∀ j > n, p.coeff j = 0) (α : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖α‖ * ‖p.derivative.eval z‖ - ‖(p.conjReverse n).derivative.eval z‖ ≤
      ‖(polarDeriv n α p).eval z‖ := by
  rw [norm_eval_derivative_conjReverse_of_norm_eq_one hdeg hz, eval_polarDeriv]
  have hid : α * p.derivative.eval z =
      ((n : ℂ) * p.eval z + (α - z) * p.derivative.eval z) -
        ((n : ℂ) * p.eval z - z * p.derivative.eval z) := by ring
  have htri := norm_sub_le ((n : ℂ) * p.eval z + (α - z) * p.derivative.eval z)
    ((n : ℂ) * p.eval z - z * p.derivative.eval z)
  rw [← hid, norm_mul] at htri
  linarith

/-- Pointwise unit-circle lower bound for the polar derivative of a lacunary polynomial: if
`p : ℂ[X]` has degree `p.natDegree = n` (`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, all
complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), and `azizRatherRatio n μ k p ≤ ‖α‖`, then on `‖z‖ = 1`,
`(n : ℝ) * ((‖α‖ - azizRatherRatio n μ k p) / (1 + k ^ μ)) * ‖p.eval z‖ ≤
  ‖(polarDeriv n α p).eval z‖`. -/
theorem norm_eval_polarDeriv_ge_of_azizRatherRatio_le {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {α : ℂ} (hα : azizRatherRatio n μ k p ≤ ‖α‖)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (n : ℝ) * ((‖α‖ - azizRatherRatio n μ k p) / (1 + k ^ μ)) * ‖p.eval z‖ ≤
      ‖(polarDeriv n α p).eval z‖ := by
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hpolar := norm_mul_derivative_sub_conjReverse_le_polarDeriv hdeg α hz
  have haziz := norm_eval_derivative_conjReverse_le_azizRatherRatio_mul
    hp_deg hμ1 hμn hlac hk0 hk1 hroots hz
  have hderiv := natDegree_div_one_add_pow_mul_norm_eval_le_derivative
    hp_deg hμ1 hμn hlac hk0 hk1 hroots hz
  calc
    (n : ℝ) * ((‖α‖ - azizRatherRatio n μ k p) / (1 + k ^ μ)) * ‖p.eval z‖
        = (‖α‖ - azizRatherRatio n μ k p) * (((n : ℝ) / (1 + k ^ μ)) * ‖p.eval z‖) := by ring
    _ ≤ (‖α‖ - azizRatherRatio n μ k p) * ‖p.derivative.eval z‖ :=
      mul_le_mul_of_nonneg_left hderiv (sub_nonneg.mpr hα)
    _ ≤ ‖(polarDeriv n α p).eval z‖ := by linarith

end LacunaryPolarDerivBound

/-! ### Quadratic Counterexample to Laguerre Root-Containment under `|\alpha| \ge k^\mu` -/

section Counterexample

/-- Explicit quadratic witness `p = 4 X ^ 2 - 1` (`n = μ = 2`) with `k = 3 / 5` and `α = 2 / 5`
showing that `p` has all roots strictly inside `‖r‖ < k` and `k ^ 2 < ‖α‖`, whereas the polar
derivative `polarDeriv 2 α p = (16 / 5) X - 2` vanishes at `5 / 8` with `k < ‖(5 / 8 : ℂ)‖`. -/
theorem dewan_polarDeriv_root_counterexample :
    let p : ℂ[X] := 4 * X ^ 2 - 1
    let k : ℝ := 3 / 5
    let α : ℂ := 2 / 5
    p.natDegree = 2 ∧
      (∀ j, 1 ≤ j → j < 2 → p.coeff (2 - j) = 0) ∧
      (∀ r ∈ p.rootSet ℂ, ‖r‖ < k) ∧
      k ^ 2 < ‖α‖ ∧
      polarDeriv 2 α p = C (16 / 5 : ℂ) * X - C 2 ∧
      (5 / 8 : ℂ) ∈ (polarDeriv 2 α p).rootSet ℂ ∧
      k < ‖(5 / 8 : ℂ)‖ := by
  dsimp only
  have hp_deg : (4 * X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
    rw [show (4 * X ^ 2 - 1 : ℂ[X]) = C 4 * X ^ 2 - C 1 by rw [C_ofNat, C_1],
      natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow 2 4 (by norm_num)
    · rw [natDegree_C, natDegree_C_mul_X_pow 2 4 (by norm_num)]; omega
  have hpd_eq : polarDeriv 2 (2 / 5 : ℂ) (4 * X ^ 2 - 1 : ℂ[X]) = C (16 / 5 : ℂ) * X - C 2 := by
    ext m
    rw [coeff_polarDeriv]
    rcases m with _ | _ | _ | m
    · simp [coeff_one]
    · simp [coeff_one, coeff_X_pow]; norm_num
    · simp [coeff_one, coeff_X_pow]
    · simp [coeff_one, coeff_X_pow]
  refine ⟨hp_deg, ?_, ?_, ?_, hpd_eq, ?_, ?_⟩
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    simp [coeff_one, coeff_X_pow]
  · intro r hr
    have hev : 4 * r ^ 2 - 1 = 0 := by simpa using (mem_rootSet.mp hr).2
    have hr2 : r ^ 2 = (1 / 4 : ℂ) := by linear_combination (1 / 4 : ℂ) * hev
    have hnorm2 : ‖r‖ ^ 2 = 1 / 4 := by
      have h := congrArg norm hr2
      rw [norm_pow] at h
      norm_num at h
      exact h
    nlinarith [norm_nonneg r]
  · have hnorm_α : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by norm_num
    rw [hnorm_α]; norm_num
  · rw [hpd_eq]
    have hne : (C (16 / 5 : ℂ) * X - C 2 : ℂ[X]) ≠ 0 := by
      intro h0
      have h := congrArg (fun q : ℂ[X] ↦ q.eval 0) h0
      simp at h
    refine (mem_rootSet_of_ne hne).mpr ?_
    rw [coe_aeval_eq_eval, eval_sub, eval_mul, eval_C, eval_X, eval_C]
    norm_num
  · have hnorm_58 : ‖(5 / 8 : ℂ)‖ = 5 / 8 := by norm_num
    rw [hnorm_58]; norm_num

end Counterexample

end Papers.arxiv_1404_6600

