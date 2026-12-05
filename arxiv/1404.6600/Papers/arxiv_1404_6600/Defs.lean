module

public import PaperLib.Analysis.Polynomial.BernsteinLax
public import PaperLib.Analysis.Polynomial.PolarDerivative

/-!
# Circle Minimum Modulus, Lacunary Auxiliary Ratios, and Polar Derivative Limits

This module develops the circle minimum modulus $m = \min_{|z| = k} |P(z)|$, lacunary coefficient
expansions $P(z) = a_n z^n + \sum_{j = \mu}^n a_{n - j} z^{n - j}$, the rational scale function
$S_\mu(x)$ and its monotonicity on positive-denominator domains, the auxiliary ratios $S_\mu$,
$A_\mu$, and $s_0$, and the compact-ball uniform convergence $\lim_{\alpha \to \infty}
D_\alpha P(z) / \alpha = P'(z)$ for univariate complex polynomials.

## Main declarations

* `Papers.«arxiv-1404.6600».circleInfNorm`, `Papers.«arxiv-1404.6600».circleInfNorm_def`,
  `Papers.«arxiv-1404.6600».isLeast_circleInfNorm`,
  `Papers.«arxiv-1404.6600».exists_norm_eq_norm_eval_eq_circleInfNorm`,
  `Papers.«arxiv-1404.6600».circleInfNorm_le_norm_eval`,
  `Papers.«arxiv-1404.6600».le_circleInfNorm_iff`,
  `Papers.«arxiv-1404.6600».circleInfNorm_nonneg`,
  `Papers.«arxiv-1404.6600».circleInfNorm_pos_iff`,
  `Papers.«arxiv-1404.6600».circleInfNorm_eq_zero_iff`,
  `Papers.«arxiv-1404.6600».circleInfNorm_one_le_circleSupNorm`,
  `Papers.«arxiv-1404.6600».circleInfNorm_conjReverse`: the circle minimum modulus on
  $\{z \in \mathbb{C} : |z| = k\}$ and its conjugate-reciprocal inversion law.
* `Papers.«arxiv-1404.6600».eq_C_mul_X_pow_add_sum_Icc_iff`,
  `Papers.«arxiv-1404.6600».conjReverse_coeff_eq_zero_of_lacunary`: lacunary polynomial
  decomposition and transfer of missing intermediate coefficients to `Polynomial.conjReverse`.
* `Papers.«arxiv-1404.6600».lacunaryScaleFn`, `Papers.«arxiv-1404.6600».lacunaryScaleFn_def`,
  `Papers.«arxiv-1404.6600».lacunaryScaleFn_sub`,
  `Papers.«arxiv-1404.6600».antitoneOn_lacunaryScaleFn`,
  `Papers.«arxiv-1404.6600».antitoneOn_lacunaryScaleFn_Ioi`: the rational scale function
  $S_\mu(x)$ and its antitonicity for $0 \le k \le 1$ and $\mu \ge 1$.
* `Papers.«arxiv-1404.6600».azizRatherRatio`, `Papers.«arxiv-1404.6600».azizRatherRatio_denom_pos`,
  `Papers.«arxiv-1404.6600».polarRefinementRatio`,
  `Papers.«arxiv-1404.6600».gardnerGovilWeemsRatio`: the auxiliary ratios $S_\mu$, $A_\mu$, and
  $s_0$ for polynomials with restricted zeros.
* `Papers.«arxiv-1404.6600».tendstoUniformlyOn_polarDeriv_div`: uniform convergence of
  $D_\alpha P(z) / \alpha$ to $P'(z)$ as $\alpha \to \infty$ on closed disks $|z| \le R$
  ($R > 0$).

## Source correspondence

* `main.tex` (`arXiv:1404.6600v1`):
  - Section 1 (Introduction, polar derivative uniform limit):
    `Papers.«arxiv-1404.6600».tendstoUniformlyOn_polarDeriv_div`.
  - Section 1 (Theorem 1.1, Equation (1.6)): `Papers.«arxiv-1404.6600».circleInfNorm`,
    `Papers.«arxiv-1404.6600».eq_C_mul_X_pow_add_sum_Icc_iff`,
    `Papers.«arxiv-1404.6600».polarRefinementRatio`,
    `Papers.«arxiv-1404.6600».polarRefinementRatio_def`,
    `Papers.«arxiv-1404.6600».polarRefinementRatio_eq`.
  - Section 2 (Lemma 2.1, Equation (2.2)): `Papers.«arxiv-1404.6600».azizRatherRatio`,
    `Papers.«arxiv-1404.6600».azizRatherRatio_def`,
    `Papers.«arxiv-1404.6600».azizRatherRatio_eq`,
    `Papers.«arxiv-1404.6600».azizRatherRatio_denom_pos`,
    `Papers.«arxiv-1404.6600».azizRatherRatio_nonneg`,
    `Papers.«arxiv-1404.6600».azizRatherRatio_one`,
    `Papers.«arxiv-1404.6600».conjReverse_coeff_eq_zero_of_lacunary`,
    `Papers.«arxiv-1404.6600».circleInfNorm_conjReverse`.
  - Section 2 (Lemma 2.4, Equation (2.9)): `Papers.«arxiv-1404.6600».lacunaryScaleFn`,
    `Papers.«arxiv-1404.6600».lacunaryScaleFn_def`,
    `Papers.«arxiv-1404.6600».lacunaryScaleFn_sub`,
    `Papers.«arxiv-1404.6600».antitoneOn_lacunaryScaleFn`,
    `Papers.«arxiv-1404.6600».antitoneOn_lacunaryScaleFn_Ioi`.
  - Section 2 (Lemma 2.6, Equation (2.16)): `Papers.«arxiv-1404.6600».gardnerGovilWeemsRatio`,
    `Papers.«arxiv-1404.6600».gardnerGovilWeemsRatio_def`.
-/

public section

open scoped Polynomial

open Polynomial

namespace Papers.arxiv_1404_6600

/-! ### Circle Minimum Modulus -/

section CircleInfNorm

/-- The minimum modulus $\inf_{|z| = k} |p(z)|$ of a complex polynomial `p : ℂ[X]` on the circle
`Metric.sphere (0 : ℂ) k` of radius `k : ℝ`. -/
noncomputable def circleInfNorm (k : ℝ) (p : ℂ[X]) : ℝ :=
  sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere (0 : ℂ) k)

/-- Unfolding equation for `Papers.«arxiv-1404.6600».circleInfNorm`. -/
theorem circleInfNorm_def (k : ℝ) (p : ℂ[X]) :
    circleInfNorm k p = sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere (0 : ℂ) k) := by rfl

private lemma sphere_zero_nonempty {k : ℝ} (hk : 0 ≤ k) : (Metric.sphere (0 : ℂ) k).Nonempty :=
  ⟨(k : ℂ), by rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg hk]⟩

/-- For `0 ≤ k`, `|p(z)|` attains `circleInfNorm k p` as a least element on the compact circle
`Metric.sphere (0 : ℂ) k`. -/
theorem isLeast_circleInfNorm {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    IsLeast ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere (0 : ℂ) k) (circleInfNorm k p) := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere (0 : ℂ) k) :=
    (isCompact_sphere (0 : ℂ) k).image p.continuous.norm
  rw [circleInfNorm_def]
  exact ⟨hcomp.sInf_mem ((sphere_zero_nonempty hk).image _),
    fun _ hy ↦ csInf_le hcomp.bddBelow hy⟩

/-- Every complex polynomial `p` attains `circleInfNorm k p` at some `z : ℂ` with `‖z‖ = k` when
`0 ≤ k`. -/
theorem exists_norm_eq_norm_eval_eq_circleInfNorm {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    ∃ z : ℂ, ‖z‖ = k ∧ ‖p.eval z‖ = circleInfNorm k p := by
  obtain ⟨z, hz, heq⟩ := (isLeast_circleInfNorm hk p).1
  exact ⟨z, mem_sphere_zero_iff_norm.mp hz, heq⟩

/-- Pointwise lower bound `circleInfNorm k p ≤ ‖p.eval z‖` on the circle `‖z‖ = k`. -/
theorem circleInfNorm_le_norm_eval {k : ℝ} {p : ℂ[X]} {z : ℂ} (hz : ‖z‖ = k) :
    circleInfNorm k p ≤ ‖p.eval z‖ :=
  (isLeast_circleInfNorm (hz ▸ norm_nonneg z) p).2 ⟨z, mem_sphere_zero_iff_norm.mpr hz, rfl⟩

/-- Greatest-lower-bound characterization of `Papers.«arxiv-1404.6600».circleInfNorm` for `0 ≤ k`:
`c ≤ circleInfNorm k p` if and only if `c ≤ ‖p.eval z‖` for all `z : ℂ` with `‖z‖ = k`. -/
theorem le_circleInfNorm_iff {k c : ℝ} (hk : 0 ≤ k) {p : ℂ[X]} :
    c ≤ circleInfNorm k p ↔ ∀ z : ℂ, ‖z‖ = k → c ≤ ‖p.eval z‖ := by
  refine ⟨fun h z hz ↦ h.trans (circleInfNorm_le_norm_eval hz), fun h ↦ ?_⟩
  obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleInfNorm hk p
  exact heq ▸ h z hz

/-- The circle minimum modulus `circleInfNorm k p` is nonnegative for every `k : ℝ`. -/
theorem circleInfNorm_nonneg (k : ℝ) (p : ℂ[X]) : 0 ≤ circleInfNorm k p := by
  rw [circleInfNorm_def]
  exact Real.sInf_nonneg fun _ ⟨z, _, hy⟩ ↦ hy ▸ norm_nonneg (p.eval z)

/-- For `0 ≤ k`, `circleInfNorm k p` is strictly positive if and only if `p` has no root on the
circle `‖z‖ = k`. -/
theorem circleInfNorm_pos_iff {k : ℝ} (hk : 0 ≤ k) {p : ℂ[X]} :
    0 < circleInfNorm k p ↔ ∀ z : ℂ, ‖z‖ = k → p.eval z ≠ 0 := by
  refine ⟨fun hpos z hz h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hle := circleInfNorm_le_norm_eval (p := p) hz
    rw [h0, norm_zero] at hle
    exact hpos.not_ge hle
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleInfNorm hk p
    exact heq ▸ norm_pos_iff.mpr (hne z hz)

/-- For `0 ≤ k`, `circleInfNorm k p = 0` if and only if `p` vanishes at some point on the circle
`‖z‖ = k`. -/
theorem circleInfNorm_eq_zero_iff {k : ℝ} (hk : 0 ≤ k) {p : ℂ[X]} :
    circleInfNorm k p = 0 ↔ ∃ z : ℂ, ‖z‖ = k ∧ p.eval z = 0 := by
  have hnn : 0 ≤ circleInfNorm k p := circleInfNorm_nonneg k p
  have hiff : circleInfNorm k p = 0 ↔ ¬ 0 < circleInfNorm k p :=
    ⟨fun h0 hlt ↦ hlt.ne' h0, fun hnot ↦ le_antisymm (le_of_not_gt hnot) hnn⟩
  rw [hiff, circleInfNorm_pos_iff hk]
  push Not
  rfl

/-- The circle minimum modulus of the zero polynomial is zero for every radius `k : ℝ`. -/
@[scoped simp, scoped grind =]
theorem circleInfNorm_zero (k : ℝ) : circleInfNorm k (0 : ℂ[X]) = 0 := by
  rcases le_or_gt 0 k with hk | hk
  · exact le_antisymm
      (by simpa using circleInfNorm_le_norm_eval (p := 0) (Complex.norm_of_nonneg hk))
      (circleInfNorm_nonneg k 0)
  · rw [circleInfNorm_def, Metric.sphere_eq_empty_of_neg hk, Set.image_empty, Real.sInf_empty]

/-- For `0 ≤ k`, the circle minimum modulus of a constant polynomial `C a` equals `‖a‖`. -/
@[scoped simp, scoped grind =]
theorem circleInfNorm_C {k : ℝ} (hk : 0 ≤ k) (a : ℂ) : circleInfNorm k (C a) = ‖a‖ :=
  le_antisymm
    (by simpa using circleInfNorm_le_norm_eval (p := C a) (Complex.norm_of_nonneg hk))
    ((le_circleInfNorm_iff hk).mpr fun _ _ ↦ by simp)

/-- For `0 ≤ k`, the circle minimum modulus of `monomial n a` equals `‖a‖ * k ^ n`. -/
@[scoped simp, scoped grind =]
theorem circleInfNorm_monomial {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (a : ℂ) :
    circleInfNorm k (monomial n a) = ‖a‖ * k ^ n :=
  le_antisymm
    (by simpa [abs_of_nonneg hk] using
      circleInfNorm_le_norm_eval (p := monomial n a) (Complex.norm_of_nonneg hk))
    ((le_circleInfNorm_iff hk).mpr fun _ hz ↦ by simp [hz])

/-- For `0 ≤ k`, the circle minimum modulus of `C a * X ^ n` equals `‖a‖ * k ^ n`. -/
@[scoped simp, scoped grind =]
theorem circleInfNorm_C_mul_X_pow {k : ℝ} (hk : 0 ≤ k) (a : ℂ) (n : ℕ) :
    circleInfNorm k (C a * X ^ n) = ‖a‖ * k ^ n := by
  rw [C_mul_X_pow_eq_monomial, circleInfNorm_monomial hk]

/-- For `0 ≤ k`, the circle minimum modulus of `X ^ n` equals `k ^ n`. -/
@[scoped simp, scoped grind =]
theorem circleInfNorm_X_pow {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    circleInfNorm k (X ^ n : ℂ[X]) = k ^ n := by
  rw [← monomial_one_right_eq_X_pow, circleInfNorm_monomial hk, norm_one, one_mul]

/-- On the unit circle `k = 1`, the minimum modulus is bounded above by the supremum norm
`p.circleSupNorm`. -/
theorem circleInfNorm_one_le_circleSupNorm (p : ℂ[X]) :
    circleInfNorm 1 p ≤ p.circleSupNorm :=
  (circleInfNorm_le_norm_eval (z := 1) norm_one).trans
    (norm_eval_le_circleSupNorm_of_norm_eq_one norm_one)

/-- Inversion identity for the circle minimum modulus under degree-`n` conjugate-reciprocal
reflection: if `k > 0` and all coefficients of `p` above degree `n` vanish, then
`circleInfNorm k⁻¹ (p.conjReverse n) = circleInfNorm k p / k ^ n`. -/
theorem circleInfNorm_conjReverse {n : ℕ} {p : ℂ[X]} (hdeg : ∀ j > n, p.coeff j = 0) {k : ℝ}
    (hk : 0 < k) :
    circleInfNorm k⁻¹ (p.conjReverse n) = circleInfNorm k p / k ^ n := by
  have hk_inv_nn : 0 ≤ k⁻¹ := inv_nonneg.mpr hk.le
  have heval_norm : ∀ {w : ℂ}, ‖w‖ = k⁻¹ →
      ‖(p.conjReverse n).eval w‖ = ‖p.eval (starRingEnd ℂ w)⁻¹‖ / k ^ n := fun {w} hw ↦ by
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hw ▸ inv_ne_zero hk.ne')
    rw [eval_conjReverse_of_ne_zero hdeg hw0, norm_mul, norm_pow, hw, Complex.norm_conj, inv_pow,
      inv_mul_eq_div]
  refine le_antisymm ?_ ((le_circleInfNorm_iff hk_inv_nn).mpr fun w hw ↦ ?_)
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleInfNorm hk.le p
    let w : ℂ := (starRingEnd ℂ z)⁻¹
    have hw : ‖w‖ = k⁻¹ := by simp [w, hz]
    have hw_inv : (starRingEnd ℂ w)⁻¹ = z := by simp [w]
    calc
      circleInfNorm k⁻¹ (p.conjReverse n) ≤ ‖(p.conjReverse n).eval w‖ :=
        circleInfNorm_le_norm_eval hw
      _ = ‖p.eval z‖ / k ^ n := by rw [heval_norm hw, hw_inv]
      _ = circleInfNorm k p / k ^ n := by rw [heq]
  · have hnorm_z : ‖(starRingEnd ℂ w)⁻¹‖ = k := by simp [hw]
    rw [heval_norm hw]
    exact div_le_div_of_nonneg_right (circleInfNorm_le_norm_eval hnorm_z) (pow_nonneg hk.le n)

end CircleInfNorm

/-! ### Lacunary Polynomial Expansion -/

section LacunaryExpansion

/-- A polynomial `p : ℂ[X]` of degree at most `n` with `1 ≤ μ ≤ n` has vanishing intermediate
coefficients `p.coeff (n - j) = 0` for `1 ≤ j < μ` if and only if
`p = C (p.coeff n) * X ^ n + ∑ j ∈ Finset.Icc μ n, C (p.coeff (n - j)) * X ^ (n - j)`. -/
theorem eq_C_mul_X_pow_add_sum_Icc_iff {n μ : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    (hμ1 : 1 ≤ μ) (hμn : μ ≤ n) :
    (∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) ↔
      p = C (p.coeff n) * X ^ n + ∑ j ∈ Finset.Icc μ n, C (p.coeff (n - j)) * X ^ (n - j) := by
  have hrhs_coeff : ∀ m : ℕ,
      (C (p.coeff n) * X ^ n +
        ∑ j ∈ Finset.Icc μ n, C (p.coeff (n - j)) * X ^ (n - j)).coeff m =
        if m = n ∨ m ≤ n - μ then p.coeff m else 0 := fun m ↦ by
    rw [coeff_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hmn : m = n
    · subst m
      have hsum0 : ∑ x ∈ Finset.Icc μ n, (if n = n - x then p.coeff (n - x) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rw [Finset.mem_Icc] at hx; omega)
      simp [hsum0]
    · by_cases hmle : m ≤ n - μ
      · have hmem : n - m ∈ Finset.Icc μ n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum : ∑ x ∈ Finset.Icc μ n, (if m = n - x then p.coeff (n - x) else 0) =
            p.coeff m := by
          rw [Finset.sum_eq_single (n - m)]
          · rw [ite_eq_left (by omega), show n - (n - m) = m by omega]
          · intro x hx hne
            exact ite_eq_right (by rw [Finset.mem_Icc] at hx; omega)
          · exact fun hnot ↦ absurd hmem hnot
        simp [hmn, hmle, hsum]
      · have hsum0 : ∑ x ∈ Finset.Icc μ n, (if m = n - x then p.coeff (n - x) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rw [Finset.mem_Icc] at hx; omega)
        simp [hmn, hmle, hsum0]
  refine ⟨fun hlac ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ fun m ↦ ?_),
    fun hp j hj1 hjμ ↦ ?_⟩
  · rw [hrhs_coeff]
    split_ifs with hm
    · rfl
    · push Not at hm
      rcases lt_or_gt_of_ne hm.1 with hlt | hgt
      · simpa [show n - (n - m) = m by omega] using hlac (n - m) (by omega) (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)
  · have h := congrArg (fun q : ℂ[X] ↦ q.coeff (n - j)) hp
    rw [hrhs_coeff] at h
    exact h.trans (ite_eq_right (by omega))

/-- If `μ ≤ n` and `p : ℂ[X]` has vanishing coefficients `p.coeff (n - j) = 0` for `1 ≤ j < μ`,
then `p.conjReverse n` has vanishing low-degree coefficients `(p.conjReverse n).coeff j = 0` for
`1 ≤ j < μ`. -/
theorem conjReverse_coeff_eq_zero_of_lacunary {n μ : ℕ} {p : ℂ[X]} (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) :
    ∀ j, 1 ≤ j → j < μ → (p.conjReverse n).coeff j = 0 := by
  intro j hj1 hjμ
  rw [coeff_conjReverse, ite_eq_left (hjμ.le.trans hμn), hlac j hj1 hjμ, map_zero]

end LacunaryExpansion

/-! ### Rational Scale Function and Auxiliary Lacunary Ratios -/

section LacunaryRatios

/-- The rational auxiliary scale function
$S_\mu(x) = \frac{n x k^{2\mu} + \mu c k^{\mu - 1}}{n x k^{\mu - 1} + \mu c}$. -/
noncomputable def lacunaryScaleFn (n μ : ℕ) (k c x : ℝ) : ℝ :=
  ((n : ℝ) * x * k ^ (2 * μ) + (μ : ℝ) * c * k ^ (μ - 1)) /
    ((n : ℝ) * x * k ^ (μ - 1) + (μ : ℝ) * c)

/-- Unfolding equation for `Papers.«arxiv-1404.6600».lacunaryScaleFn`. -/
theorem lacunaryScaleFn_def (n μ : ℕ) (k c x : ℝ) :
    lacunaryScaleFn n μ k c x =
      ((n : ℝ) * x * k ^ (2 * μ) + (μ : ℝ) * c * k ^ (μ - 1)) /
        ((n : ℝ) * x * k ^ (μ - 1) + (μ : ℝ) * c) := by rfl

/-- Exact difference identity for `Papers.«arxiv-1404.6600».lacunaryScaleFn` when `1 ≤ μ` and
both denominators are strictly positive. -/
theorem lacunaryScaleFn_sub {n μ : ℕ} (hμ : 1 ≤ μ) {k c x₁ x₂ : ℝ}
    (hd₁ : 0 < (n : ℝ) * x₁ * k ^ (μ - 1) + (μ : ℝ) * c)
    (hd₂ : 0 < (n : ℝ) * x₂ * k ^ (μ - 1) + (μ : ℝ) * c) :
    lacunaryScaleFn n μ k c x₂ - lacunaryScaleFn n μ k c x₁ =
      (n : ℝ) * (μ : ℝ) * c * k ^ (2 * μ - 2) * (k ^ 2 - 1) * (x₂ - x₁) /
        (((n : ℝ) * x₂ * k ^ (μ - 1) + (μ : ℝ) * c) *
          ((n : ℝ) * x₁ * k ^ (μ - 1) + (μ : ℝ) * c)) := by
  rw [lacunaryScaleFn_def, lacunaryScaleFn_def, div_sub_div _ _ hd₂.ne' hd₁.ne']
  congr 1
  have hk_top : k ^ (2 * μ) = k ^ (2 * μ - 2) * k ^ 2 := by
    rw [← pow_add, show 2 * μ - 2 + 2 = 2 * μ by omega]
  have hk_mid : k ^ (μ - 1) * k ^ (μ - 1) = k ^ (2 * μ - 2) := by
    rw [← pow_add, show μ - 1 + (μ - 1) = 2 * μ - 2 by omega]
  linear_combination
    (n : ℝ) * (μ : ℝ) * c * (x₂ - x₁) * hk_top -
      (n : ℝ) * (μ : ℝ) * c * (x₂ - x₁) * hk_mid

/-- For `1 ≤ μ`, `0 ≤ k ≤ 1`, and `0 ≤ c`, `Papers.«arxiv-1404.6600».lacunaryScaleFn n μ k c` is
antitone on its positive-denominator domain `{x : ℝ | 0 < n * x * k ^ (μ - 1) + μ * c}`. -/
theorem antitoneOn_lacunaryScaleFn {n μ : ℕ} (hμ : 1 ≤ μ) {k c : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hc : 0 ≤ c) :
    AntitoneOn (lacunaryScaleFn n μ k c) {x : ℝ | 0 < (n : ℝ) * x * k ^ (μ - 1) + (μ : ℝ) * c} := by
  intro x₁ hx₁ x₂ hx₂ hx
  rw [← sub_nonpos, lacunaryScaleFn_sub hμ hx₁ hx₂]
  have hk_sq : k ^ 2 - 1 ≤ 0 := sub_nonpos.mpr (pow_le_one₀ hk0 hk1)
  have hnum_nonpos :
      (n : ℝ) * (μ : ℝ) * c * k ^ (2 * μ - 2) * (k ^ 2 - 1) * (x₂ - x₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg μ)) hc)
          (pow_nonneg hk0 (2 * μ - 2)))
        hk_sq)
      (sub_nonneg.mpr hx)
  exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (mul_pos hx₂ hx₁).le

/-- For `1 ≤ n`, `1 ≤ μ`, and `0 < k ≤ 1`, the rational function
$x \mapsto \frac{n x k^{2\mu} + \mu |a_{n - \mu}| k^{\mu - 1}}{n x k^{\mu - 1} + \mu |a_{n - \mu}|}$
is non-increasing on $(0, \infty)$. -/
theorem antitoneOn_lacunaryScaleFn_Ioi {n μ : ℕ} (hn : 1 ≤ n) (hμ : 1 ≤ μ) {k : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (p : ℂ[X]) :
    AntitoneOn (fun x : ℝ ↦
      ((n : ℝ) * x * k ^ (2 * μ) + (μ : ℝ) * ‖p.coeff (n - μ)‖ * k ^ (μ - 1)) /
        ((n : ℝ) * x * k ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖)) (Set.Ioi 0) := by
  refine (antitoneOn_lacunaryScaleFn (n := n) hμ hk0.le hk1 (norm_nonneg (p.coeff (n - μ)))).mono
    fun x hx ↦ ?_
  rw [Set.mem_Ioi] at hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < k ^ (μ - 1) := pow_pos hk0 (μ - 1)
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hn_pos hx) hpow_pos) (by positivity)

/-- The Aziz–Rather lacunary scale ratio
$S_\mu = (n |a_n| k^{2\mu} + \mu |a_{n - \mu}| k^{\mu - 1}) /
  (n |a_n| k^{\mu - 1} + \mu |a_{n - \mu}|)$ associated to `p : ℂ[X]`. -/
noncomputable def azizRatherRatio (n μ : ℕ) (k : ℝ) (p : ℂ[X]) : ℝ :=
  lacunaryScaleFn n μ k ‖p.coeff (n - μ)‖ ‖p.coeff n‖

/-- Unfolding equation for `Papers.«arxiv-1404.6600».azizRatherRatio` in terms of
`Papers.«arxiv-1404.6600».lacunaryScaleFn`. -/
theorem azizRatherRatio_def (n μ : ℕ) (k : ℝ) (p : ℂ[X]) :
    azizRatherRatio n μ k p = lacunaryScaleFn n μ k ‖p.coeff (n - μ)‖ ‖p.coeff n‖ := by rfl

/-- Explicit quotient formula for `Papers.«arxiv-1404.6600».azizRatherRatio`. -/
theorem azizRatherRatio_eq (n μ : ℕ) (k : ℝ) (p : ℂ[X]) :
    azizRatherRatio n μ k p =
      ((n : ℝ) * ‖p.coeff n‖ * k ^ (2 * μ) + (μ : ℝ) * ‖p.coeff (n - μ)‖ * k ^ (μ - 1)) /
        ((n : ℝ) * ‖p.coeff n‖ * k ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖) := by rfl

/-- When `1 ≤ n`, `0 < k`, and `p.coeff n ≠ 0`, the denominator of `azizRatherRatio n μ k p` is
strictly positive. -/
theorem azizRatherRatio_denom_pos {n μ : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 < k) {p : ℂ[X]}
    (hcoeff : p.coeff n ≠ 0) :
    0 < (n : ℝ) * ‖p.coeff n‖ * k ^ (μ - 1) + (μ : ℝ) * ‖p.coeff (n - μ)‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr hcoeff
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hn_pos hc_pos) (pow_pos hk (μ - 1)))
    (by positivity)

/-- For `0 ≤ k`, `azizRatherRatio n μ k p` is nonnegative. -/
theorem azizRatherRatio_nonneg (n μ : ℕ) {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    0 ≤ azizRatherRatio n μ k p := by
  rw [azizRatherRatio_eq]
  positivity

/-- At radius `k = 1`, `azizRatherRatio n μ 1 p = 1` whenever `1 ≤ n` and `p.coeff n ≠ 0`. -/
@[scoped simp, scoped grind =]
theorem azizRatherRatio_one {n μ : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hcoeff : p.coeff n ≠ 0) :
    azizRatherRatio n μ 1 p = 1 := by
  have hden := azizRatherRatio_denom_pos (μ := μ) hn zero_lt_one hcoeff
  rw [one_pow, mul_one] at hden
  rw [azizRatherRatio_eq, one_pow, one_pow, mul_one, mul_one, div_self hden.ne']

/-- The refined lacunary polar-derivative ratio
$A_\mu = S_\mu(|a_n| - m / k^n)$ with $m = \min_{|z| = k} |p(z)|$. -/
noncomputable def polarRefinementRatio (n μ : ℕ) (k : ℝ) (p : ℂ[X]) : ℝ :=
  lacunaryScaleFn n μ k ‖p.coeff (n - μ)‖ (‖p.coeff n‖ - circleInfNorm k p / k ^ n)

/-- Unfolding equation for `Papers.«arxiv-1404.6600».polarRefinementRatio` in terms of
`Papers.«arxiv-1404.6600».lacunaryScaleFn`. -/
theorem polarRefinementRatio_def (n μ : ℕ) (k : ℝ) (p : ℂ[X]) :
    polarRefinementRatio n μ k p =
      lacunaryScaleFn n μ k ‖p.coeff (n - μ)‖ (‖p.coeff n‖ - circleInfNorm k p / k ^ n) := by rfl

/-- Explicit quotient formula for `Papers.«arxiv-1404.6600».polarRefinementRatio`. -/
theorem polarRefinementRatio_eq (n μ : ℕ) (k : ℝ) (p : ℂ[X]) :
    polarRefinementRatio n μ k p =
      ((n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (2 * μ) +
          (μ : ℝ) * ‖p.coeff (n - μ)‖ * k ^ (μ - 1)) /
        ((n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
          (μ : ℝ) * ‖p.coeff (n - μ)‖) := by rfl

/-- The Gardner–Govil–Weems exterior-root growth ratio
$s_0 = k^{\mu + 1} \frac{(\mu / n) (|a_\mu| / (|a_0| - m)) k^{\mu - 1} + 1}
{(\mu / n) (|a_\mu| / (|a_0| - m)) k^{\mu + 1} + 1}$ with $m = \min_{|z| = k} |p(z)|$. -/
noncomputable def gardnerGovilWeemsRatio (n μ : ℕ) (k : ℝ) (p : ℂ[X]) : ℝ :=
  k ^ (μ + 1) *
    (((μ : ℝ) / (n : ℝ) * (‖p.coeff μ‖ / (‖p.coeff 0‖ - circleInfNorm k p)) * k ^ (μ - 1) + 1) /
      ((μ : ℝ) / (n : ℝ) * (‖p.coeff μ‖ / (‖p.coeff 0‖ - circleInfNorm k p)) * k ^ (μ + 1) + 1))

/-- Unfolding equation for `Papers.«arxiv-1404.6600».gardnerGovilWeemsRatio`. -/
theorem gardnerGovilWeemsRatio_def (n μ : ℕ) (k : ℝ) (p : ℂ[X]) :
    gardnerGovilWeemsRatio n μ k p =
      k ^ (μ + 1) *
        (((μ : ℝ) / (n : ℝ) * (‖p.coeff μ‖ / (‖p.coeff 0‖ - circleInfNorm k p)) *
              k ^ (μ - 1) + 1) /
          ((μ : ℝ) / (n : ℝ) * (‖p.coeff μ‖ / (‖p.coeff 0‖ - circleInfNorm k p)) *
              k ^ (μ + 1) + 1)) := by rfl

end LacunaryRatios

/-! ### Polar Derivative Uniform Limit -/

section PolarDerivLimit

/-- As `α` tends to infinity (`Bornology.cobounded ℂ`), `(polarDeriv n α p).eval z / α` converges
uniformly to `p.derivative.eval z` on every closed disk `Metric.closedBall (0 : ℂ) R` of radius
`R > 0`. -/
theorem tendstoUniformlyOn_polarDeriv_div {n : ℕ} {p : ℂ[X]} {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun α : ℂ ↦ fun z : ℂ ↦ (polarDeriv n α p).eval z / α)
      (fun z : ℂ ↦ p.derivative.eval z) (Bornology.cobounded ℂ) (Metric.closedBall (0 : ℂ) R) := by
  let g : ℂ → ℝ := fun z ↦ ‖(n : ℂ) * p.eval z - z * p.derivative.eval z‖
  have hg_cont : Continuous g := by fun_prop
  have hK_ne : (Metric.closedBall (0 : ℂ) R).Nonempty := Metric.nonempty_closedBall.mpr hR.le
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn hK_ne hg_cont.continuousOn
  let M : ℝ := g z₀ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (Filter.eventually_gt_atTop (M / ε))]
    with α hα z hz
  have hα_pos : 0 < ‖α‖ := lt_trans (div_pos hM_pos hε) hα
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp hα_pos.ne'
  rw [dist_comm, dist_eq_norm, eval_polarDeriv,
    show ((n : ℂ) * p.eval z + (α - z) * p.derivative.eval z) / α - p.derivative.eval z =
      ((n : ℂ) * p.eval z - z * p.derivative.eval z) / α by field_simp [hα0]; ring,
    norm_div]
  have hgz_lt : g z < M := lt_add_of_le_of_pos (isMaxOn_iff.mp hz₀ z hz) zero_lt_one
  exact (div_lt_iff₀ hα_pos).mpr (hgz_lt.trans ((div_lt_iff₀ hε).mp hα |>.trans_eq (mul_comm _ _)))

end PolarDerivLimit

end Papers.arxiv_1404_6600

