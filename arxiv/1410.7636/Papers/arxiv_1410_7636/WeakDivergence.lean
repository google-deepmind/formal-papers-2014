module

public import PaperLib.Analysis.WalshSeries.AtomicCriterion
public import Papers.arxiv_1410_7636.KernelEstimates

import Mathlib.Analysis.PSeries

/-!
# Weak-$L^p$ Divergence of Weighted Walsh–Fejér Means on $H_p(G)$

Pointwise atom Fejér-mean evaluations on $I_2(e_0 + e_1)$, weighted weak-$L^p$ divergence of
Walsh–Fejér means for dyadic martingales in $H_p(G)$, concrete power-weight non-vacuity, and
Goginava's unboundedness theorem for $0 < p < 1/2$:

1. **Exact Fejér-mean evaluation of `dyadicDirichletAtom` on $I_2(e_0 + e_1)$**:
   vanishing for $n \le 2^m$ everywhere on $G$, vanishing for $2^{m+1} \le n$ ($m \ge 2$) on
   $I_2(e_0 + e_1)$, dyadic-block representation for $2^m \le n \le 2^{m+1}$, and exact modulus
   $|\sigma_n a_{p, m}(x)| = 2^{m(1/p - 1)} / n$ on $I_2(e_0 + e_1)$ for $n \in \mathbb{A}_{0,2}
   \cap (2^m, 2^{m+1})$ ($m \ge 3$).
2. **Weighted weak-$L^p$ divergence of Walsh–Fejér means**: equivalence of the extended-real
   $\limsup = \infty$ growth condition with frequent real lower bounds, lacunary atomic synthesis
   in $H_p(G)$ ($0 < p \le 1$), and divergence of $\sum_{m=1}^\infty \|\sigma_m F\|_{L^{p,\infty}}^p
   / \Phi(m)$ in both real partial-sum and `ℝ≥0∞` series forms, specialized to $0 < p < 1/2$.
3. **Concrete power-weight non-vacuity and Goginava's unboundedness ($0 < p < 1/2$)**:
   simultaneous verification of all weight and summability hypotheses for
   $\Phi(n) = \max(1, n)^{3/2 - p}$ ($0 < p < 1/2$), and deduction of $F \in H_p(G)$ with
   $\sup_{n \in \mathbb{N}} \|\sigma_n F\|_{L^p(G)} = \infty$.

## Main declarations

* `Papers.«arxiv-1410.7636».walshFejerMean_dyadicDirichletAtom_eq_zero_of_le`,
  `Papers.«arxiv-1410.7636».walshFejerMean_dyadicDirichletAtom_eq_zero_of_two_pow_succ_le`,
  `Papers.«arxiv-1410.7636».walshFejerMean_dyadicDirichletAtom_of_Icc`,
  `Papers.«arxiv-1410.7636».abs_walshFejerMean_dyadicDirichletAtom_of_mem_walshSetA02`,
  `Papers.«arxiv-1410.7636».abs_two_rpow_neg_mul_walshFejerMean_dyadicDirichletAtom`.
* `Papers.«arxiv-1410.7636».limsup_ofReal_two_rpow_div_eq_top_iff`,
  `Papers.«arxiv-1410.7636».exists_memHardy_tendsto_sum_weakLpNorm_fejerMean_div_atTop`,
  `Papers.«arxiv-1410.7636».exists_memHardy_tsum_weakLpENNorm_fejerMean_div_eq_top`,
  `Papers.«arxiv-1410.7636».exists_memHardy_weakLp_fejerMean_diverges_of_lt_half`.
* `Papers.«arxiv-1410.7636».memHardy_weakLp_fejerMean_diverges_max_rpow_of_lt_half`,
  `Papers.«arxiv-1410.7636».exists_memHardy_iSup_eLpNorm_fejerMean_eq_top_of_lt_half`,
  `Papers.«arxiv-1410.7636».exists_memHardy_unbounded_eLpNorm_fejerMean_of_lt_half`.

## Source correspondence

* `arXiv:1410.7636v1` (`main.tex`):
  - Lines 749–870: `walshFejerMean_dyadicDirichletAtom_eq_zero_of_le`,
    `walshFejerMean_dyadicDirichletAtom_eq_zero_of_two_pow_succ_le`,
    `walshFejerMean_dyadicDirichletAtom_of_Icc`,
    `abs_walshFejerMean_dyadicDirichletAtom_of_mem_walshSetA02`,
    `abs_two_rpow_neg_mul_walshFejerMean_dyadicDirichletAtom`.
  - Theorem 1(b) (lines 405–418 and 661–908): `limsup_ofReal_two_rpow_div_eq_top_iff`,
    `exists_memHardy_tendsto_sum_weakLpNorm_fejerMean_div_atTop`,
    `exists_memHardy_tsum_weakLpENNorm_fejerMean_div_eq_top`,
    `exists_memHardy_weakLp_fejerMean_diverges_of_lt_half`,
    `memHardy_weakLp_fejerMean_diverges_max_rpow_of_lt_half`.
  - Theorem G for $0 < p < 1/2$ (lines 107–111):
    `exists_memHardy_iSup_eLpNorm_fejerMean_eq_top_of_lt_half`,
    `exists_memHardy_unbounded_eLpNorm_fejerMean_of_lt_half`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1410_7636

/-! ### 1. Exact Fejér-Mean Evaluation of `dyadicDirichletAtom` on $I_2(e_0 + e_1)$ -/

private lemma not_mem_originDyadicCylinder_of_mem_bitPair_two {r : ℕ} (hr : 1 ≤ r)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1)) :
    x ∉ originDyadicCylinder r := fun h0 ↦ by
  have hx0 := mem_dyadicCylinder.mp hx 0 (by omega)
  rw [Pi.add_apply, cantorBitVec_apply_self, cantorBitVec_apply_of_ne (by omega), add_zero] at hx0
  exact one_ne_zero (hx0.symm.trans (mem_originDyadicCylinder.mp h0 0 hr))

private lemma sum_Ico_walshPaley_eq_sub {a b : ℕ} (hab : a ≤ b) (x : CantorGroup) :
    ∑ k ∈ Finset.Ico a b, walshPaley k x =
      walshDirichletKernel b x - walshDirichletKernel a x := by
  rw [walshDirichletKernel_def, walshDirichletKernel_def,
    ← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]

private lemma walshFourierCoeff_dyadicDirichletAtom (p : ℝ) (m k : ℕ) :
    walshFourierCoeff (dyadicDirichletAtom p m) k =
      if k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)) then (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) else 0 := by
  have hfn : dyadicDirichletAtom p m = fun x ↦
      ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) * walshPaley j x := by
    ext x
    rw [dyadicDirichletAtom_def,
      ← sum_Ico_walshPaley_eq_sub (Nat.pow_le_pow_right two_pos (Nat.le_succ m)), Finset.mul_sum]
  rw [hfn, walshFourierCoeff_sum_walshPaley]

private lemma walshPartialSum_dyadicDirichletAtom (p : ℝ) (m j : ℕ) (x : CantorGroup) :
    walshPartialSum j (dyadicDirichletAtom p m) x =
      (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
        (walshDirichletKernel (min j (2 ^ (m + 1))) x -
          walshDirichletKernel (min j (2 ^ m)) x) := by
  have hle : min j (2 ^ m) ≤ min j (2 ^ (m + 1)) :=
    min_le_min_left j (Nat.pow_le_pow_right two_pos (Nat.le_succ m))
  have hfilt : (Finset.range j).filter (· ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1))) =
      Finset.Ico (min j (2 ^ m)) (min j (2 ^ (m + 1))) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [walshPartialSum_def]
  simp_rw [walshFourierCoeff_dyadicDirichletAtom, ite_mul, zero_mul, ← Finset.sum_filter, hfilt,
    ← Finset.mul_sum, sum_Ico_walshPaley_eq_sub hle]

/-- Coarse Walsh–Fejér means $\sigma_n a_{p, m}(x)$ vanish identically when $n \le 2^m$. -/
theorem walshFejerMean_dyadicDirichletAtom_eq_zero_of_le (p : ℝ) {m n : ℕ} (hn : n ≤ 2 ^ m)
    (x : CantorGroup) : walshFejerMean n (dyadicDirichletAtom p m) x = 0 :=
  congrFun ((isZeroMeanDyadicAtom_dyadicDirichletAtom p m).walshFejerMean_eq_zero_of_le hn) x

/-- High-index Walsh–Fejér means $\sigma_n a_{p, m}(x)$ vanish on $I_2(e_0 + e_1)$ whenever
$m \ge 2$ and $2^{m + 1} \le n$. -/
theorem walshFejerMean_dyadicDirichletAtom_eq_zero_of_two_pow_succ_le (p : ℝ) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ^ (m + 1) ≤ n) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1)) :
    walshFejerMean n (dyadicDirichletAtom p m) x = 0 := by
  have hm_lt : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self m)
  have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hDm : walshDirichletKernel (2 ^ m) x = 0 := by
    rw [walshDirichletKernel_two_pow,
      ite_eq_right (not_mem_originDyadicCylinder_of_mem_bitPair_two (by omega) hx)]
  have hDm1 : walshDirichletKernel (2 ^ (m + 1)) x = 0 := by
    rw [walshDirichletKernel_two_pow,
      ite_eq_right (not_mem_originDyadicCylinder_of_mem_bitPair_two (by omega) hx)]
  have hKm : walshFejerKernel (2 ^ m) x = 0 :=
    walshFejerKernel_two_pow_eq_zero_of_mem_bitPair (k := 0) (l := 1) (by omega) (by omega) hx
  have hKm1 : walshFejerKernel (2 ^ (m + 1)) x = 0 :=
    walshFejerKernel_two_pow_eq_zero_of_mem_bitPair (k := 0) (l := 1) (by omega) (by omega) hx
  have hsplit1 : Finset.Icc 1 n =
      Finset.Icc 1 (2 ^ (m + 1)) ∪ Finset.Icc (2 ^ (m + 1) + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 (2 ^ (m + 1))) (Finset.Icc (2 ^ (m + 1) + 1) n) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
  have hsplit2 : Finset.Icc 1 (2 ^ (m + 1)) =
      Finset.Icc 1 (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc 1 (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
  rw [walshFejerMean_def, hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hlo : ∑ j ∈ Finset.Icc 1 (2 ^ m), walshPartialSum j (dyadicDirichletAtom p m) x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_le := (Finset.mem_Icc.mp hj).2
      rw [walshPartialSum_dyadicDirichletAtom, min_eq_left (hj_le.trans hm_lt.le),
        min_eq_left hj_le, sub_self, mul_zero]
  have hhi : ∑ j ∈ Finset.Icc (2 ^ (m + 1) + 1) n,
      walshPartialSum j (dyadicDirichletAtom p m) x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_ge : 2 ^ (m + 1) ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      rw [walshPartialSum_dyadicDirichletAtom, min_eq_right hj_ge,
        min_eq_right (hm_lt.le.trans hj_ge), hDm1, hDm, sub_self, mul_zero]
  have hmid : ∑ j ∈ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)),
      walshPartialSum j (dyadicDirichletAtom p m) x = 0 := by
    have hrew : ∑ j ∈ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)),
        walshPartialSum j (dyadicDirichletAtom p m) x =
        (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) *
          ∑ j ∈ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)), walshDirichletKernel j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [walshPartialSum_dyadicDirichletAtom, min_eq_left hj2, min_eq_right (by omega), hDm,
        sub_zero]
    have hfejer_diff : ∑ j ∈ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)), walshDirichletKernel j x =
        ((2 ^ (m + 1) : ℕ) : ℝ) * walshFejerKernel (2 ^ (m + 1)) x -
          ((2 ^ m : ℕ) : ℝ) * walshFejerKernel (2 ^ m) x := by
      rw [mul_walshFejerKernel, mul_walshFejerKernel, hsplit2, Finset.sum_union hdisj2]
      ring
    rw [hrew, hfejer_diff, hKm1, hKm]; ring
  rw [hlo, hmid, hhi]; ring

/-- Exact dyadic-block representation of $\sigma_n a_{p, m}(x)$ for $2^m \le n \le 2^{m + 1}$:
$$\sigma_n a_{p, m}(x) = n^{-1} 2^{m(1 / p - 1)} w_{2^m}(x) (n - 2^m) K_{n - 2^m}(x).$$ -/
theorem walshFejerMean_dyadicDirichletAtom_of_Icc (p : ℝ) {m n : ℕ} (hn1 : 2 ^ m ≤ n)
    (hn2 : n ≤ 2 ^ (m + 1)) (x : CantorGroup) :
    walshFejerMean n (dyadicDirichletAtom p m) x =
      (n : ℝ)⁻¹ * (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) * walshPaley (2 ^ m) x *
        (((n - 2 ^ m : ℕ) : ℝ) * walshFejerKernel (n - 2 ^ m) x) := by
  rcases eq_or_lt_of_le hn1 with rfl | hlt
  · rw [walshFejerMean_dyadicDirichletAtom_eq_zero_of_le p le_rfl, Nat.sub_self, Nat.cast_zero,
      zero_mul, mul_zero]
  · have hsplit : Finset.Icc 1 n = Finset.Icc 1 (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) n := by
      have := Nat.one_le_two_pow (n := m)
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ m)) (Finset.Icc (2 ^ m + 1) n) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
    have hlo : ∑ j ∈ Finset.Icc 1 (2 ^ m), walshPartialSum j (dyadicDirichletAtom p m) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        congrFun ((isZeroMeanDyadicAtom_dyadicDirichletAtom p m).walshPartialSum_eq_zero_of_le
          (Finset.mem_Icc.mp hj).2) x
    have hmap : Finset.Icc (2 ^ m + 1) n =
        (Finset.Icc 1 (n - 2 ^ m)).map ⟨(· + 2 ^ m), add_left_injective (2 ^ m)⟩ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨j - 2 ^ m, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨i, hi, hij⟩ ↦ ⟨by omega, by omega⟩⟩
    have hsub_le : n - 2 ^ m ≤ 2 ^ m := by rw [pow_succ] at hn2; omega
    rw [walshFejerMean_def, hsplit, Finset.sum_union hdisj, hlo, zero_add, hmap, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hsum : (∑ i ∈ Finset.Icc 1 (n - 2 ^ m),
          walshPartialSum (i + 2 ^ m) (dyadicDirichletAtom p m) x) =
        (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) * walshPaley (2 ^ m) x *
          ∑ i ∈ Finset.Icc 1 (n - 2 ^ m), walshDirichletKernel i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have hi_le_m : i ≤ 2 ^ m := hi2.trans hsub_le
      have hi_le_m1 : i + 2 ^ m ≤ 2 ^ (m + 1) := by omega
      rw [walshPartialSum_dyadicDirichletAtom, min_eq_left hi_le_m1, min_eq_right (by omega),
        walshDirichletKernel_add_two_pow hi_le_m, add_sub_cancel_left]
      ring
    rw [hsum, ← mul_walshFejerKernel]
    ring

/-- Exact Fejér-mean modulus $|\sigma_n a_{p, m}(x)| = 2^{m(1 / p - 1)} / n$ on $I_2(e_0 + e_1)$
for $m \ge 3$ and $n \in \mathbb{A}_{0,2} \cap (2^m, 2^{m + 1})$. -/
theorem abs_walshFejerMean_dyadicDirichletAtom_of_mem_walshSetA02 (p : ℝ) {m n : ℕ}
    (hm : 3 ≤ m) (hn1 : 2 ^ m < n) (hn2 : n < 2 ^ (m + 1)) (hA : n ∈ walshSetA02)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1)) :
    |walshFejerMean n (dyadicDirichletAtom p m) x| =
      (2 : ℝ) ^ ((m : ℝ) * (1 / p - 1)) / (n : ℝ) := by
  rw [walshFejerMean_dyadicDirichletAtom_of_Icc p hn1.le hn2.le x]
  have hsub_mem : n - 2 ^ m ∈ walshSetA02 := sub_two_pow_mem_walshSetA02 hm hn1 hn2 hA
  have hker := mul_abs_walshFejerKernel_eq_one_of_mem_walshSetA02 hsub_mem hx
  rw [abs_mul, abs_mul, abs_mul, abs_walshPaley, mul_one, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hker, mul_one]
  ring

/-- Normalized Fejér-mean modulus $|2^{-m(1 / p - 1)} \sigma_n a_{p, m}(x)| = 1 / n$ on
$I_2(e_0 + e_1)$ for $m \ge 3$ and $n \in \mathbb{A}_{0,2} \cap (2^m, 2^{m + 1})$. -/
theorem abs_two_rpow_neg_mul_walshFejerMean_dyadicDirichletAtom (p : ℝ) {m n : ℕ}
    (hm : 3 ≤ m) (hn1 : 2 ^ m < n) (hn2 : n < 2 ^ (m + 1)) (hA : n ∈ walshSetA02)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1)) :
    |(2 : ℝ) ^ (-(m : ℝ) * (1 / p - 1)) * walshFejerMean n (dyadicDirichletAtom p m) x| =
      1 / (n : ℝ) := by
  rw [abs_mul, abs_of_nonneg (by positivity),
    abs_walshFejerMean_dyadicDirichletAtom_of_mem_walshSetA02 p hm hn1 hn2 hA hx,
    ← mul_div_assoc, ← Real.rpow_add two_pos,
    show -(m : ℝ) * (1 / p - 1) + (m : ℝ) * (1 / p - 1) = 0 by ring, Real.rpow_zero]

/-! ### 2. Weak-$L^p$ Divergence of Weighted Walsh–Fejér Means -/

private lemma limsup_ofReal_eq_top_iff (g : ℕ → ℝ) :
    Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (g k)) Filter.atTop = ⊤ ↔
      ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop, M ≤ g k := by
  constructor
  · intro htop M
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    let M' : ℝ := max M 1
    have hle : ∀ᶠ k : ℕ in Filter.atTop, ENNReal.ofReal (g k) ≤ ENNReal.ofReal M' :=
      hnot.mono fun k hk ↦ ENNReal.ofReal_le_ofReal ((lt_of_not_ge hk).le.trans (le_max_left M 1))
    have hlim_le : Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (g k)) Filter.atTop ≤
        ENNReal.ofReal M' := Filter.limsup_le_of_le (by isBoundedDefault) hle
    rw [htop] at hlim_le
    exact ENNReal.ofReal_ne_top (top_unique hlim_le)
  · intro hfreq
    by_contra hne
    let L := Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (g k)) Filter.atTop
    have hL_ne : L ≠ ⊤ := hne
    let M : ℝ := L.toReal + 1
    have hM_pos : 0 < M := by positivity
    have hfreq_ofReal : ∃ᶠ k : ℕ in Filter.atTop, ENNReal.ofReal M ≤ ENNReal.ofReal (g k) :=
      (hfreq M).mono fun k hk ↦ ENNReal.ofReal_le_ofReal hk
    have hle_L : ENNReal.ofReal M ≤ L := Filter.le_limsup_of_frequently_le hfreq_ofReal
    rw [← ENNReal.ofReal_toReal hL_ne] at hle_L
    have hlt := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_L
    linarith

/-- Equivalence between the `ℝ≥0∞` upper-limit divergence condition
$\limsup_{k \to \infty} 2^{k(2 - 2p)} / \Phi(2^k) = \infty$ and frequent real lower bounds. -/
theorem limsup_ofReal_two_rpow_div_eq_top_iff (p : ℝ) (Φ : ℕ → ℝ) :
    Filter.limsup
        (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)))
        Filter.atTop = ⊤ ↔
      ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
        M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k) :=
  limsup_ofReal_eq_top_iff _

private lemma exists_ge_succ_ratio {p : ℝ} {Φ : ℕ → ℝ}
    (hΦ_limsup : ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
      M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k))
    (B : ℕ) (M : ℝ) :
    ∃ m : ℕ, B ≤ m ∧ M ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) / Φ (2 ^ (m + 1)) := by
  obtain ⟨k, hkB, hkM⟩ := (Filter.frequently_atTop.mp (hΦ_limsup M)) (B + 1)
  refine ⟨k - 1, by omega, ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

private noncomputable def lacunarySubseq {p : ℝ} {Φ : ℕ → ℝ}
    (hΦ_limsup : ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
      M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)) : ℕ → ℕ
  | 0 => (exists_ge_succ_ratio hΦ_limsup 3 1).choose
  | η + 1 =>
      (exists_ge_succ_ratio hΦ_limsup (lacunarySubseq hΦ_limsup η + 1)
        ((4 : ℝ) ^ (η + 1))).choose

private lemma lacunarySubseq_spec {p : ℝ} {Φ : ℕ → ℝ}
    (hΦ_limsup : ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
      M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)) :
    StrictMono (lacunarySubseq hΦ_limsup) ∧
      (∀ η, 3 ≤ lacunarySubseq hΦ_limsup η) ∧
      ∀ η, (4 : ℝ) ^ η ≤
        (2 : ℝ) ^ (((lacunarySubseq hΦ_limsup η + 1 : ℕ) : ℝ) * (2 - 2 * p)) /
          Φ (2 ^ (lacunarySubseq hΦ_limsup η + 1)) := by
  let α := lacunarySubseq hΦ_limsup
  have h0 := (exists_ge_succ_ratio hΦ_limsup 3 1).choose_spec
  have hstep : ∀ η, α η + 1 ≤ α (η + 1) ∧
      (4 : ℝ) ^ (η + 1) ≤ (2 : ℝ) ^ (((α (η + 1) + 1 : ℕ) : ℝ) * (2 - 2 * p)) /
        Φ (2 ^ (α (η + 1) + 1)) := fun η ↦
    (exists_ge_succ_ratio hΦ_limsup (α η + 1) ((4 : ℝ) ^ (η + 1))).choose_spec
  have hstrict : StrictMono α := strictMono_nat_of_lt_succ fun η ↦ (hstep η).1
  refine ⟨hstrict, fun η ↦ h0.1.trans (hstrict.monotone (Nat.zero_le η)), fun η ↦ ?_⟩
  cases η with
  | zero => rw [pow_zero]; exact h0.2
  | succ η => exact (hstep η).2

private lemma rpow_half_div_two_rpow_le_inv_pow {p : ℝ} {Φ : ℕ → ℝ} {m η : ℕ}
    (hΦ_pos : 0 < Φ (2 ^ (m + 1)))
    (hbound : (4 : ℝ) ^ η ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) / Φ (2 ^ (m + 1))) :
    Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - p)) ≤
      (2⁻¹ : ℝ) ^ η := by
  let u : ℝ := Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - p))
  let v : ℝ := (2⁻¹ : ℝ) ^ η
  have hu_nn : 0 ≤ u := div_nonneg (Real.rpow_nonneg hΦ_pos.le _) (by positivity)
  have hv_nn : 0 ≤ v := by positivity
  have hu_sq : u ^ 2 = Φ (2 ^ (m + 1)) / (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) := by
    dsimp only [u]
    rw [div_pow, ← Real.rpow_natCast (Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hΦ_pos.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
    congr 2; push_cast; ring
  have hv_sq : v ^ 2 = ((4 : ℝ) ^ η)⁻¹ := by
    dsimp only [v]
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
  have hsq_le : u ^ 2 ≤ v ^ 2 := by
    rw [hu_sq, hv_sq]
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ η := by positivity
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) := by positivity
    rw [div_le_iff₀ h2_pos]
    have hmul := (le_div_iff₀ hΦ_pos).mp hbound
    calc Φ (2 ^ (m + 1))
        = ((4 : ℝ) ^ η)⁻¹ * ((4 : ℝ) ^ η * Φ (2 ^ (m + 1))) := by
          rw [← mul_assoc, inv_mul_cancel₀ h4_pos.ne', one_mul]
      _ ≤ ((4 : ℝ) ^ η)⁻¹ * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg hu_nn, abs_of_nonneg hv_nn] at habs

private lemma two_pow_le_two_rpow_div_rpow_half {p : ℝ} {Φ : ℕ → ℝ} {m k : ℕ}
    (hΦ_pos : 0 < Φ (2 ^ (m + 1)))
    (hbound : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) / Φ (2 ^ (m + 1))) :
    (2 : ℝ) ^ k ≤
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - p)) / Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) := by
  let u : ℝ := (2 : ℝ) ^ k
  let v : ℝ := (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - p)) / Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := div_nonneg (by positivity) (Real.rpow_nonneg hΦ_pos.le _)
  have hu_sq : u ^ 2 = (4 : ℝ) ^ k := by
    dsimp only [u]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hv_sq : v ^ 2 = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (2 - 2 * p)) / Φ (2 ^ (m + 1)) := by
    dsimp only [v]
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast (Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hΦ_pos.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    congr 2; push_cast; ring
  have habs := sq_le_sq.mp (by rwa [hu_sq, hv_sq] : u ^ 2 ≤ v ^ 2)
  rwa [abs_of_nonneg hu_nn, abs_of_nonneg hv_nn] at habs

private lemma weakLpENNorm_fejerMean_lt_top {p : ℝ} (hp0 : 0 < p) (F : DyadicMartingale)
    (n : ℕ) : weakLpENNorm p (F.fejerMean n) < ⊤ := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace
    (F.measurable_dyadicMeasurableSpace_fejerMean Nat.lt_two_pow_self.le)
  exact weakLpENNorm_lt_top_of_bdd hp0 (F.measurable_fejerMean n) ⟨M, hM⟩

private lemma ofReal_weakLpNorm_rpow_fejerMean {p : ℝ} (hp0 : 0 < p) (F : DyadicMartingale)
    (n : ℕ) :
    ENNReal.ofReal (weakLpNorm p (F.fejerMean n) ^ p) = weakLpENNorm p (F.fejerMean n) ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by rw [weakLpNorm_def]; positivity) hp0.le, weakLpNorm_def,
    ENNReal.ofReal_toReal (weakLpENNorm_fejerMean_lt_top hp0 F n).ne]

private lemma weakLpNorm_rpow_fejerMean_div_ge {p : ℝ} (hp0 : 0 < p) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n) (hΦ_mono : MonotoneOn Φ (Set.Ici 1))
    (F : DyadicMartingale) {m n : ℕ} (hn1 : 2 ^ m < n) (hn2 : n < 2 ^ (m + 1))
    (habs : ∀ x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1),
      |F.fejerMean n x| = Φ (2 ^ (m + 1)) ^ (1 / (2 * p)) / (n : ℝ)) :
    (1 / 4 : ℝ) / (Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * p)) ≤
      weakLpNorm p (F.fejerMean n) ^ p / Φ n := by
  have hΦ_m_pos : 0 < Φ (2 ^ (m + 1)) := lt_of_lt_of_le zero_lt_one (hΦ_ge _ Nat.one_le_two_pow)
  let t : ℝ := Φ (2 ^ (m + 1)) ^ (1 / (2 * p)) / (2 : ℝ) ^ (m + 1)
  have ht_pos : 0 < t := div_pos (Real.rpow_pos_of_pos hΦ_m_pos _) (by positivity)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.two_pow_pos m).trans hn1
  have hn_lt_real : (n : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hn2
  have hsub_set : dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1) ⊆
      {x | t < |F.fejerMean n x|} := fun x hx ↦ by
    change t < |F.fejerMean n x|
    rw [habs x hx]
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hΦ_m_pos _) hn_pos hn_lt_real
  have hmeas_lo : ENNReal.ofReal (1 / 4 : ℝ) ≤ cantorMeasure {x | t < |F.fejerMean n x|} := by
    refine (le_of_eq ?_).trans (measure_mono hsub_set)
    rw [cantorMeasure_dyadicCylinder, show (1 / 4 : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hw_en : ENNReal.ofReal (t ^ p * (1 / 4 : ℝ)) ≤
      ENNReal.ofReal (weakLpNorm p (F.fejerMean n) ^ p) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_weakLpNorm_rpow_fejerMean hp0]
    exact (mul_le_mul_of_nonneg_left hmeas_lo zero_le).trans
      (mul_cantorMeasure_lt_le_weakLpENNorm_rpow hp0 ht_pos (F.fejerMean n))
  have hw_real : t ^ p * (1 / 4 : ℝ) ≤ weakLpNorm p (F.fejerMean n) ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (by rw [weakLpNorm_def]; positivity)).mp hw_en
  have htp_eq : t ^ p =
      Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * p) := by
    dsimp only [t]
    rw [Real.div_rpow (Real.rpow_nonneg hΦ_m_pos.le _) (by positivity) p,
      ← Real.rpow_mul hΦ_m_pos.le,
      show 1 / (2 * p) * p = (1 / 2 : ℝ) by field_simp [hp0.ne'],
      ← Real.rpow_natCast 2 (m + 1), ← Real.rpow_mul two_pos.le]
  have hn_ge1 : 1 ≤ n := by have := Nat.one_le_two_pow (n := m); omega
  have hΦn_pos : 0 < Φ n := lt_of_lt_of_le zero_lt_one (hΦ_ge n hn_ge1)
  have hΦ_le : Φ n ≤ Φ (2 ^ (m + 1)) := hΦ_mono hn_ge1 Nat.one_le_two_pow hn2.le
  calc (1 / 4 : ℝ) / (Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * p))
      = (t ^ p * (1 / 4 : ℝ)) / Φ (2 ^ (m + 1)) := by
        rw [htp_eq]
        have hhalf_sq : Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) * Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) =
            Φ (2 ^ (m + 1)) := by rw [← Real.rpow_add hΦ_m_pos]; norm_num
        have h1 : Φ (2 ^ (m + 1)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hΦ_m_pos _).ne'
        have h2 : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * p) ≠ 0 := by positivity
        field_simp [h1, h2, hΦ_m_pos.ne']
        rw [sq, hhalf_sq]
    _ ≤ weakLpNorm p (F.fejerMean n) ^ p / Φ (2 ^ (m + 1)) :=
        div_le_div_of_nonneg_right hw_real hΦ_m_pos.le
    _ ≤ weakLpNorm p (F.fejerMean n) ^ p / Φ n :=
        div_le_div_of_nonneg_left (by rw [weakLpNorm_def]; positivity) hΦn_pos hΦ_le

private lemma tsum_weakLpENNorm_fejerMean_div_eq_top_of_tendsto {p : ℝ} (hp0 : 0 < p)
    {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n) (F : DyadicMartingale)
    (htendsto : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m)
      Filter.atTop Filter.atTop) :
    (∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))) = ⊤ := by
  by_contra hne_top
  let S := ∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))
  have hS_ne : S ≠ ⊤ := hne_top
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) (S.toReal + 1)
  have hpart := hN N le_rfl
  have hmap : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hm ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ ⟨by omega, by omega⟩⟩
  have hsum_le_S : ENNReal.ofReal
      (∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m) ≤ S := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun m hm ↦ div_nonneg (by rw [weakLpNorm_def]; positivity)
      (lt_of_lt_of_le zero_lt_one (hΦ_ge m (Finset.mem_Icc.mp hm).1)).le),
      hmap, Finset.sum_map]
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans (sum_le_tsum (Finset.range N))
    dsimp only [Function.Embedding.coeFn_mk]
    have hΦ_pos : 0 < Φ (m + 1) := lt_of_lt_of_le zero_lt_one (hΦ_ge (m + 1) (by omega))
    rw [ENNReal.ofReal_div_of_pos hΦ_pos, ofReal_weakLpNorm_rpow_fejerMean hp0]
  have hlt_S : ENNReal.ofReal (S.toReal + 1) ≤ ENNReal.ofReal S.toReal := by
    calc ENNReal.ofReal (S.toReal + 1)
        ≤ ENNReal.ofReal (∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m) :=
          ENNReal.ofReal_le_ofReal hpart
      _ ≤ S := hsum_le_S
      _ = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS_ne).symm
  have := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlt_S
  linarith

private lemma exists_memHardy_weakLp_fejerMean_diverges_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n) (hΦ_mono : MonotoneOn Φ (Set.Ici 1))
    (hΦ_limsup : ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
      M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m)
        Filter.atTop Filter.atTop ∧
      (∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))) = ⊤ := by
  let α := lacunarySubseq hΦ_limsup
  have hα_strict : StrictMono α := (lacunarySubseq_spec hΦ_limsup).1
  have hα_ge3 : ∀ η, 3 ≤ α η := (lacunarySubseq_spec hΦ_limsup).2.1
  have hα_ratio : ∀ η,
      (4 : ℝ) ^ η ≤ (2 : ℝ) ^ (((α η + 1 : ℕ) : ℝ) * (2 - 2 * p)) / Φ (2 ^ (α η + 1)) :=
    (lacunarySubseq_spec hΦ_limsup).2.2
  have hΦ_α_pos : ∀ η, 0 < Φ (2 ^ (α η + 1)) := fun η ↦
    lt_of_lt_of_le zero_lt_one (hΦ_ge _ Nat.one_le_two_pow)
  let a : ℕ → CantorGroup → ℝ := fun η ↦ dyadicDirichletAtom p (α η)
  have ha : ∀ η, IsSimpleDyadicAtom p (a η) := fun η ↦ isSimpleDyadicAtom_dyadicDirichletAtom p _
  let μ_seq : ℕ → ℝ := fun η ↦
    Φ (2 ^ (α η + 1)) ^ (1 / (2 * p)) / (2 : ℝ) ^ ((α η : ℝ) * (1 / p - 1))
  have hμ_nn : ∀ η, 0 ≤ μ_seq η := fun η ↦ by
    dsimp only [μ_seq]; exact div_nonneg (Real.rpow_nonneg (hΦ_α_pos η).le _) (by positivity)
  have hμ_rpow : ∀ η, |μ_seq η| ^ p ≤ (2 : ℝ) ^ (1 - p) * (2⁻¹ : ℝ) ^ η := fun η ↦ by
    rw [abs_of_nonneg (hμ_nn η)]
    dsimp only [μ_seq]
    rw [Real.div_rpow (Real.rpow_nonneg (hΦ_α_pos η).le _) (by positivity) p,
      ← Real.rpow_mul (hΦ_α_pos η).le, ← Real.rpow_mul two_pos.le,
      show 1 / (2 * p) * p = (1 / 2 : ℝ) by field_simp [hp0.ne'],
      show (α η : ℝ) * (1 / p - 1) * p = (α η : ℝ) * (1 - p) by field_simp [hp0.ne']]
    have hexp_split : (2 : ℝ) ^ (((α η + 1 : ℕ) : ℝ) * (1 - p)) =
        (2 : ℝ) ^ ((α η : ℝ) * (1 - p)) * (2 : ℝ) ^ (1 - p) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have hfactor : Φ (2 ^ (α η + 1)) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ ((α η : ℝ) * (1 - p)) =
        (2 : ℝ) ^ (1 - p) *
          (Φ (2 ^ (α η + 1)) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (((α η + 1 : ℕ) : ℝ) * (1 - p))) := by
      rw [hexp_split]
      have hne : (2 : ℝ) ^ (1 - p) ≠ 0 := by positivity
      field_simp [hne]
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left
      (rpow_half_div_two_rpow_le_inv_pow (hΦ_α_pos η) (hα_ratio η)) (by positivity)
  have hμ : Summable (fun η ↦ |μ_seq η| ^ p) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hμ_rpow
      ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left _)
  let F := DyadicMartingale.atomicMartingale hp0 hp1 ha hμ
  have hF_hardy : F.MemHardy p := DyadicMartingale.memHardy_atomicMartingale hp0 hp1 ha hμ
  have hF_fejer_abs : ∀ (k n : ℕ), 2 ^ α k < n → n < 2 ^ (α k + 1) → n ∈ walshSetA02 →
      ∀ x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1),
        |F.fejerMean n x| = Φ (2 ^ (α k + 1)) ^ (1 / (2 * p)) / (n : ℝ) := by
    intro k n hn1 hn2 hA x hx
    have hhas := DyadicMartingale.hasSum_fejerMean_of_atomic hp0 hp1 ha hμ
      (DyadicMartingale.hasSum_atomicMartingale hp0 hp1 ha hμ) n x
    have hsingle : HasSum (fun η ↦ μ_seq η * walshFejerMean n (a η) x)
        (μ_seq k * walshFejerMean n (a k) x) :=
      hasSum_single k fun η hηk ↦ by
        rcases lt_or_gt_of_ne hηk with hlt | hgt
        · have hn_ge : 2 ^ (α η + 1) ≤ n :=
            (Nat.pow_le_pow_right two_pos (hα_strict hlt)).trans hn1.le
          rw [walshFejerMean_dyadicDirichletAtom_eq_zero_of_two_pow_succ_le p
            (by linarith [hα_ge3 η]) hn_ge hx, mul_zero]
        · have hn_le : n ≤ 2 ^ (α η) :=
            hn2.le.trans (Nat.pow_le_pow_right two_pos (hα_strict hgt))
          rw [walshFejerMean_dyadicDirichletAtom_eq_zero_of_le p hn_le, mul_zero]
    rw [hhas.unique hsingle, abs_mul, abs_of_nonneg (hμ_nn k),
      abs_walshFejerMean_dyadicDirichletAtom_of_mem_walshSetA02 p (hα_ge3 k) hn1 hn2 hA hx]
    dsimp only [μ_seq]
    have hpow_ne : (2 : ℝ) ^ ((α k : ℝ) * (1 / p - 1)) ≠ 0 := by positivity
    field_simp [hpow_ne]
  have hsum_block_lo : ∀ (k N : ℕ), 2 ^ (α k + 1) ≤ N →
      (1 / 64 : ℝ) * (2 : ℝ) ^ k ≤
        ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m := by
    intro k N hN
    let S_k := (Finset.Ioo (2 ^ α k) (2 ^ (α k + 1))).filter (· ∈ walshSetA02)
    have hsub : S_k ⊆ Finset.Icc 1 N := fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1
      have := Nat.one_le_two_pow (n := α k)
      exact Finset.mem_Icc.mpr ⟨by omega, hn2.le.trans hN⟩
    have hnn_term : ∀ m ∈ Finset.Icc 1 N, m ∉ S_k →
        0 ≤ weakLpNorm p (F.fejerMean m) ^ p / Φ m := fun m hm _ ↦
      div_nonneg (by rw [weakLpNorm_def]; positivity)
        (lt_of_lt_of_le zero_lt_one (hΦ_ge m (Finset.mem_Icc.mp hm).1)).le
    have hcard_real : (S_k.card : ℝ) = (1 / 16 : ℝ) * (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ)) := by
      rw [card_Ioo_two_pow_filter_walshSetA02 (hα_ge3 k), Real.rpow_natCast]
      have hpow : (2 : ℝ) ^ (α k + 1) = 16 * (2 : ℝ) ^ (α k - 3) := by
        have hk3 := hα_ge3 k
        rw [show α k + 1 = 4 + (α k - 3) by omega, pow_add]; norm_num
      push_cast; linarith
    have h2k_lo := two_pow_le_two_rpow_div_rpow_half (hΦ_α_pos k) (hα_ratio k)
    calc (1 / 64 : ℝ) * (2 : ℝ) ^ k
        ≤ (1 / 64 : ℝ) *
            ((2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ) * (1 - p)) / Φ (2 ^ (α k + 1)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2k_lo (by positivity)
      _ = (S_k.card : ℝ) *
            ((1 / 4 : ℝ) /
              (Φ (2 ^ (α k + 1)) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ) * p))) := by
          rw [hcard_real]
          have hpow_split : (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ) * (1 - p)) *
                (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ) * p) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          rw [hpow_split]
          have h1 : Φ (2 ^ (α k + 1)) ^ (1 / 2 : ℝ) ≠ 0 :=
            (Real.rpow_pos_of_pos (hΦ_α_pos k) _).ne'
          have h2 : (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ) * p) ≠ 0 := by positivity
          field_simp [h1, h2]; ring
      _ = ∑ _ ∈ S_k,
            ((1 / 4 : ℝ) /
              (Φ (2 ^ (α k + 1)) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((α k + 1 : ℕ) : ℝ) * p))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S_k, weakLpNorm p (F.fejerMean n) ^ p / Φ n :=
          Finset.sum_le_sum fun n hn ↦ by
            obtain ⟨hn_ioo, hA⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn1, hn2⟩ := Finset.mem_Ioo.mp hn_ioo
            exact weakLpNorm_rpow_fejerMean_div_ge hp0 hΦ_ge hΦ_mono F hn1 hn2
              (hF_fejer_abs k n hn1 hn2 hA)
      _ ≤ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn_term
  have htendsto : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have htend_2k : Filter.Tendsto (fun k : ℕ ↦ (1 / 64 : ℝ) * (2 : ℝ) ^ k)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp htend_2k B)
    exact ⟨2 ^ (α k + 1), fun N hN ↦ (hk k le_rfl).trans (hsum_block_lo k N hN)⟩
  exact ⟨F, hF_hardy, htendsto,
    tsum_weakLpENNorm_fejerMean_div_eq_top_of_tendsto hp0 hΦ_ge F htendsto⟩

/-- Weighted weak-$L^p$ divergence of Walsh–Fejér means in real partial-sum form ($0 < p \le 1$):
for any nondecreasing weight $\Phi : \mathbb{N} \to \mathbb{R}$ on $\{n \ge 1\}$ with
$\Phi(n) \ge 1$ and $\limsup_{k \to \infty} 2^{k(2 - 2p)} / \Phi(2^k) = \infty$, there exists a
dyadic martingale $F \in H_p(G)$ whose partial sums
$\sum_{m=1}^N \|\sigma_m F\|_{L^{p,\infty}}^p / \Phi(m)$ tend to $+\infty$. -/
theorem exists_memHardy_tendsto_sum_weakLpNorm_fejerMean_div_atTop
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n) (hΦ_mono : MonotoneOn Φ (Set.Ici 1))
    (hΦ_limsup : ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
      M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m)
        Filter.atTop Filter.atTop := by
  obtain ⟨F, hF, htend, _⟩ :=
    exists_memHardy_weakLp_fejerMean_diverges_aux hp0 hp1 hΦ_ge hΦ_mono hΦ_limsup
  exact ⟨F, hF, htend⟩

/-- Weighted weak-$L^p$ divergence of Walsh–Fejér means in `ℝ≥0∞` series form ($0 < p \le 1$):
for any nondecreasing weight $\Phi : \mathbb{N} \to \mathbb{R}$ on $\{n \ge 1\}$ with
$\Phi(n) \ge 1$ and $\limsup_{k \to \infty} 2^{k(2 - 2p)} / \Phi(2^k) = \infty$, there exists a
dyadic martingale $F \in H_p(G)$ with
$\sum_{m=1}^\infty \|\sigma_m F\|_{L^{p,\infty}}^p / \Phi(m) = \infty$. -/
theorem exists_memHardy_tsum_weakLpENNorm_fejerMean_div_eq_top
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n) (hΦ_mono : MonotoneOn Φ (Set.Ici 1))
    (hΦ_limsup : Filter.limsup
      (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)))
      Filter.atTop = ⊤) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      (∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))) = ⊤ := by
  obtain ⟨F, hF, _, htsum⟩ := exists_memHardy_weakLp_fejerMean_diverges_aux hp0 hp1 hΦ_ge hΦ_mono
    ((limsup_ofReal_two_rpow_div_eq_top_iff p Φ).mp hΦ_limsup)
  exact ⟨F, hF, htsum⟩

/-- Weighted weak-$L^p$ divergence of Walsh–Fejér means on $H_p(G)$ in the regime $0 < p < 1 / 2$:
for any nondecreasing weight $\Phi : \mathbb{N} \to \mathbb{R}$ on $\{n \ge 1\}$ with
$\Phi(n) \ge 1$ and $\limsup_{k \to \infty} 2^{k(2 - 2p)} / \Phi(2^k) = \infty$, there exists a
dyadic martingale $F \in H_p(G)$ whose weighted weak-$L^p$ Fejér series diverges both in real
partial sums and in `ℝ≥0∞`. -/
theorem exists_memHardy_weakLp_fejerMean_diverges_of_lt_half
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n) (hΦ_mono : MonotoneOn Φ (Set.Ici 1))
    (hΦ_limsup : Filter.limsup
      (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)))
      Filter.atTop = ⊤) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m)
        Filter.atTop Filter.atTop ∧
      (∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))) = ⊤ :=
  exists_memHardy_weakLp_fejerMean_diverges_aux hp0 (hp_half.le.trans (by norm_num)) hΦ_ge hΦ_mono
    ((limsup_ofReal_two_rpow_div_eq_top_iff p Φ).mp hΦ_limsup)

/-! ### 3. Concrete Power-Weight Non-Vacuity and Goginava's Unboundedness ($0 < p < 1 / 2$) -/

/-- Joint intended-domain non-vacuity for $0 < p < 1 / 2$: the concrete weight
$\Phi(n) = \max(1, n)^{3 / 2 - p}$ simultaneously satisfies $\Phi(n) \ge 1$ for $n \ge 1$,
monotonicity on $\{n \ge 1\}$, $\lim_{n \to \infty} \Phi(n) = \infty$,
$\limsup_{k \to \infty} 2^{k(2 - 2p)} / \Phi(2^k) = \infty$, and
$\sum_{m=1}^\infty 1 / \Phi(m) < \infty$, and admits $F \in H_p(G)$ with divergent weighted
weak-$L^p$ Fejér series. -/
theorem memHardy_weakLp_fejerMean_diverges_max_rpow_of_lt_half
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    let Φ : ℕ → ℝ := fun n ↦ (max 1 (n : ℝ)) ^ (3 / 2 - p)
    (∀ n, 1 ≤ n → 1 ≤ Φ n) ∧
      MonotoneOn Φ (Set.Ici 1) ∧
      Filter.Tendsto Φ Filter.atTop Filter.atTop ∧
      (∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
        M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)) ∧
      Filter.limsup
          (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)))
          Filter.atTop = ⊤ ∧
      Summable (fun m : ℕ ↦ 1 / Φ (m + 1)) ∧
      ∃ F : DyadicMartingale, F.MemHardy p ∧
        Filter.Tendsto
          (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 N, weakLpNorm p (F.fejerMean m) ^ p / Φ m)
          Filter.atTop Filter.atTop ∧
        (∑' m : ℕ,
          weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))) = ⊤ := by
  intro Φ
  have hexp_gt_one : 1 < 3 / 2 - p := by linarith
  have hexp_pos : 0 < 3 / 2 - p := by linarith
  have hdiff_pos : 0 < 1 / 2 - p := by linarith
  have hΦ_ge : ∀ n, 1 ≤ n → 1 ≤ Φ n := fun n _ ↦
    Real.one_le_rpow (le_max_left 1 (n : ℝ)) hexp_pos.le
  have hΦ_mono : MonotoneOn Φ (Set.Ici 1) := fun a _ b _ hab ↦
    Real.rpow_le_rpow (by positivity) (max_le_max_left 1 (Nat.cast_le.mpr hab)) hexp_pos.le
  have hΦ_top : Filter.Tendsto Φ Filter.atTop Filter.atTop := by
    refine ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply, Φ]
    rw [max_eq_right (by exact_mod_cast hn)]
  have hΦ_freq : ∀ M : ℝ, ∃ᶠ k : ℕ in Filter.atTop,
      M ≤ (2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k) := by
    intro M
    have hbase_gt : 1 < (2 : ℝ) ^ (1 / 2 - p) := Real.one_lt_rpow one_lt_two hdiff_pos
    have htend_pow : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (1 / 2 - p)) ^ k)
        Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hbase_gt
    refine (htend_pow.eventually_ge_atTop M).frequently.mono fun k hk ↦ hk.trans_eq ?_
    dsimp only [Φ]
    have h2k_ge : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    rw [max_eq_right h2k_ge, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 k,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_sub two_pos, ← Real.rpow_natCast _ k,
      ← Real.rpow_mul two_pos.le]
    congr 1; ring
  have hΦ_limsup : Filter.limsup
      (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (2 - 2 * p)) / Φ (2 ^ k)))
      Filter.atTop = ⊤ :=
    (limsup_ofReal_two_rpow_div_eq_top_iff p Φ).mpr hΦ_freq
  have hΦ_sum_inv : Summable (fun m : ℕ ↦ 1 / Φ (m + 1)) := by
    have hsum_base : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ (3 / 2 - p)) :=
      Real.summable_one_div_nat_rpow.mpr hexp_gt_one
    refine ((_root_.summable_nat_add_iff 1).mpr hsum_base).congr fun m ↦ ?_
    dsimp only [Φ]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    rw [max_eq_right hm1]
  exact ⟨hΦ_ge, hΦ_mono, hΦ_top, hΦ_freq, hΦ_limsup, hΦ_sum_inv,
    exists_memHardy_weakLp_fejerMean_diverges_of_lt_half hp0 hp_half hΦ_ge hΦ_mono hΦ_limsup⟩

/-- Goginava's $L^p$-unboundedness of Walsh–Fejér means on $H_p(G)$ for $0 < p < 1 / 2$:
there exists a dyadic martingale $F \in H_p(G)$ such that
$\sup_{n \in \mathbb{N}} \|\sigma_n F\|_{L^p(G, \mu)} = \infty$. -/
theorem exists_memHardy_iSup_eLpNorm_fejerMean_eq_top_of_lt_half
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      (⨆ n : ℕ, eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure) = ⊤ := by
  obtain ⟨hΦ_ge, -, -, -, -, hΦ_sum_inv, F, hF, -, htsum_top⟩ :=
    memHardy_weakLp_fejerMean_diverges_max_rpow_of_lt_half hp0 hp_half
  refine ⟨F, hF, ?_⟩
  let Φ : ℕ → ℝ := fun n ↦ (max 1 (n : ℝ)) ^ (3 / 2 - p)
  let S : ℝ≥0∞ := ⨆ n : ℕ, eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure
  change S = ⊤
  by_contra hS_ne
  have hterm_le : ∀ m : ℕ,
      weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1)) ≤
        S ^ p * ENNReal.ofReal (1 / Φ (m + 1)) := fun m ↦ by
    have hweak_le : weakLpENNorm p (F.fejerMean (m + 1)) ≤ S :=
      (weakLpENNorm_le_eLpNorm hp0 (F.measurable_fejerMean (m + 1)).aemeasurable).trans
        (le_iSup (fun n ↦ eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure) (m + 1))
    have hrpow_le : weakLpENNorm p (F.fejerMean (m + 1)) ^ p ≤ S ^ p :=
      ENNReal.rpow_le_rpow hweak_le hp0.le
    have hΦ_pos : 0 < Φ (m + 1) := lt_of_lt_of_le zero_lt_one (hΦ_ge (m + 1) (by omega))
    rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hΦ_pos]
    exact mul_le_mul_of_nonneg_right hrpow_le zero_le
  have htsum_lt_top :
      (∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1))) < ⊤ := by
    calc (∑' m : ℕ, weakLpENNorm p (F.fejerMean (m + 1)) ^ p / ENNReal.ofReal (Φ (m + 1)))
        ≤ ∑' m : ℕ, S ^ p * ENNReal.ofReal (1 / Φ (m + 1)) := tsum_le_tsum hterm_le
      _ = S ^ p * ∑' m : ℕ, ENNReal.ofReal (1 / Φ (m + 1)) := ENNReal.tsum_mul_left
      _ = S ^ p * ENNReal.ofReal (∑' m : ℕ, 1 / Φ (m + 1)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ one_div_nonneg.mpr
              (lt_of_lt_of_le zero_lt_one (hΦ_ge (m + 1) (by omega))).le) hΦ_sum_inv]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hS_ne) ENNReal.ofReal_lt_top
  exact htsum_lt_top.ne htsum_top

/-- Real-valued formulation of Goginava's $L^p$-unboundedness of Walsh–Fejér means on $H_p(G)$
for $0 < p < 1 / 2$: there exists $F \in H_p(G)$ such that for every $M \in \mathbb{R}$, some
index $n \ge 1$ satisfies $M \le \|\sigma_n F\|_{L^p(G, \mu)}$. -/
theorem exists_memHardy_unbounded_eLpNorm_fejerMean_of_lt_half
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    ∃ F : DyadicMartingale, F.MemHardy p ∧
      ∀ M : ℝ, ∃ n ≥ 1,
        M ≤ (eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure).toReal := by
  obtain ⟨F, hF, hsup⟩ := exists_memHardy_iSup_eLpNorm_fejerMean_eq_top_of_lt_half hp0 hp_half
  refine ⟨F, hF, fun M ↦ ?_⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlt_sup : ENNReal.ofReal M' <
      ⨆ n : ℕ, eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure := by
    rw [hsup]; exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn_gt⟩ := lt_iSup_iff.mp hlt_sup
  have hn_ne_zero : n ≠ 0 := by
    rintro rfl
    have hzero : F.fejerMean 0 = 0 := funext F.fejerMean_zero
    rw [hzero, eLpNorm_zero] at hn_gt
    exact not_lt_zero hn_gt
  have hfin : eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure ≠ ⊤ :=
    (memLp_of_measurable_dyadicMeasurableSpace
      (F.measurable_dyadicMeasurableSpace_fejerMean Nat.lt_two_pow_self.le)
      (ENNReal.ofReal p)).eLpNorm_lt_top.ne
  refine ⟨n, Nat.one_le_iff_ne_zero.mpr hn_ne_zero, ?_⟩
  calc M ≤ M' := le_max_left M 1
    _ = (ENNReal.ofReal M').toReal := (ENNReal.toReal_ofReal hM'_pos.le).symm
    _ ≤ (eLpNorm (F.fejerMean n) (ENNReal.ofReal p) cantorMeasure).toReal :=
        ENNReal.toReal_mono hfin hn_gt.le

end Papers.arxiv_1410_7636
