module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mainak Chowdhury, Andrea Goldsmith,
   "Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC", arXiv:1404.2352 (v1),
   https://arxiv.org/abs/1404.2352. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1404_2352.SystemModel

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# General Fading Distributions via Berry–Esseen

This module formalizes Subsection VI.A ("General Fading Distributions") of Mainak Chowdhury and
Andrea Goldsmith, *"Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC"*,
`arXiv:1404.2352` (v1):

- the standard Gaussian CDF $\Phi(x) = 1 - Q(x)$, reflection symmetry $\Phi(-x) = 1 - \Phi(x)$,
  continuity, and symmetric interval probability $\mathcal{N}(0, 1)(-u, u) = \Phi(u) - \Phi(-u)$;
- weighted non-i.i.d. and quantitative i.i.d. Berry–Esseen cumulative distribution bounds (Lemma 3);
- i.i.d. row-product Laplace factorization for $\|\mathbf{H}\mathbf{c}\|_2^2$;
- Fubini / layer-cake representation and the Berry–Esseen CDF-to-Laplace comparison bound;
- asymptotic power decay and the end-to-end i.i.d. general-fading Laplace and lower-tail decay
  theorems (`generalFading_laplace_decay_of_iid_entries`,
  `generalFading_tail_bound_of_iid_entries`).

## Main declarations

- `stdNormalCdf`, `stdNormalCdf_eq_one_sub_gaussianQ`, `stdNormalCdf_neg`, `stdNormalCdf_zero`,
  `continuous_stdNormalCdf`, `measureReal_gaussianReal_abs_lt_eq_stdNormalCdf_sub`
- `berryEsseen_weighted_row_sum`, `lemma3_berryEsseen_iid`
- `generalFading_sqNorm_mulVec_eq_mul_div_sqrt`, `generalFading_row_prod_eq_pow`
- `integrableOn_Ioi_two_mul_exp_neg_sq`, `integral_Ioi_two_mul_exp_neg_sq_eq_exp`,
  `integral_Ioi_two_mul_exp_neg_sq`, `integral_exp_neg_mul_sq_eq_integral_Ioi_prob`,
  `integral_Ioi_two_mul_exp_neg_sq_mul_stdNormalCdf_sub`
- `measureReal_abs_lt_le_stdNormalCdf_sub_add`, `generalFading_laplace_le_of_cdf_bound`,
  `generalFading_pow_le_exp_neg_mul_log`, `generalFading_laplace_decay_of_iid_entries`,
  `generalFading_tail_bound_of_iid_entries`

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`
(`arXiv:1404.2352v1`), Section VI.A (Lemma 3, Eqs. (19)–(26), lines 609–640).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology

namespace Papers.arxiv_1404_2352

/-! ### Subsection VI.A: General Fading Distribution and Berry–Esseen Laplace Bound -/

/-- The standard normal cumulative distribution function $\Phi(x)$ of $\mathcal{N}(0, 1)$. -/
def stdNormalCdf (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x
/-- Defining formula for `stdNormalCdf`. -/
theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl
/-- Complementary tail identity $\Phi(x) = 1 - Q(x)$. -/
theorem stdNormalCdf_eq_one_sub_gaussianQ (x : ℝ) :
    stdNormalCdf x = 1 - ProbabilityTheory.gaussianQ x := by
  rw [stdNormalCdf_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]; ring
/-- Reflection identity $\Phi(-x) = 1 - \Phi(x)$ for the standard normal CDF. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x
/-- Value of the standard normal CDF at the origin: $\Phi(0) = 1 / 2$. -/
@[simp] theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_zero]; norm_num
/-- The standard normal CDF is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_stdNormalCdf : Continuous stdNormalCdf := by
  rw [funext stdNormalCdf_eq_one_sub_gaussianQ]
  exact continuous_const.sub ProbabilityTheory.continuous_gaussianQ
/-- For $u \ge 0$, the standard normal mass of $(-u, u)$ equals $\Phi(u) - \Phi(-u)$. -/
theorem measureReal_gaussianReal_abs_lt_eq_stdNormalCdf_sub {u : ℝ} (hu : 0 ≤ u) :
    (ProbabilityTheory.gaussianReal 0 1).real {z : ℝ | |z| < u} =
      stdNormalCdf u - stdNormalCdf (-u) := by
  have hset : {z : ℝ | |z| < u} = Set.Ioo (-u) u := by ext z; simp [abs_lt]
  rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith : -u ≤ u) Subset.rfl Set.Ioo_subset_Icc_self]
  simp [stdNormalCdf_def]
/-- Weighted non-i.i.d. Berry–Esseen bound for $\sum_{j < n} c_j U_j$. -/
theorem berryEsseen_weighted_row_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {U : ℕ → Ω → ℝ} {c : ℕ → ℝ} {σ : ℝ}
    (hU : ∀ j < n, AEMeasurable (U j) P) (hind : iIndepFun ((Finset.range n).restrict U) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |U j ω| ^ 3) P) (hmean : ∀ j < n, ∫ ω, U j ω ∂P = 0)
    (hvar : ∀ j < n, ∫ ω, (U j ω) ^ 2 ∂P = σ ^ 2) (hσ : 0 < σ)
    (hc : 0 < ∑ j ∈ Finset.range n, (c j) ^ 2) (x : ℝ) :
    |P.real {ω | (∑ j ∈ Finset.range n, c j * U j ω) /
        (Real.sqrt (∑ j ∈ Finset.range n, (c j) ^ 2) * σ) ≤ x} - stdNormalCdf x| ≤
      27 * (∑ j ∈ Finset.range n, |c j| ^ 3 * ∫ ω, |U j ω| ^ 3 ∂P) /
        (σ ^ 3 * (Real.sqrt (∑ j ∈ Finset.range n, (c j) ^ 2)) ^ 3) := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ c j * U j ω
  have hX_aem (j) (hj : j < n) : AEMeasurable (X j) P := (hU j hj).const_mul (c j)
  have hX_ind : iIndepFun ((Finset.range n).restrict X) P :=
    hind.comp (fun j : Finset.range n ↦ fun u : ℝ ↦ c j.1 * u) (fun _ ↦ measurable_const_mul _)
  have hX_cube (j : ℕ) : (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |c j| ^ 3 * |U j ω| ^ 3 := by
    ext ω; dsimp [X]; rw [abs_mul, mul_pow]
  have hX_int3 (j) (hj : j < n) : Integrable (fun ω ↦ |X j ω| ^ 3) P := by
    rw [hX_cube j]; exact (hint3 j hj).const_mul _
  have hX_mean (j) (hj : j < n) : ∫ ω, X j ω ∂P = 0 := by
    dsimp [X]; rw [integral_const_mul, hmean j hj, mul_zero]
  have hX_var_eq : ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P =
      (∑ j ∈ Finset.range n, (c j) ^ 2) * σ ^ 2 := by
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P = (c j) ^ 2 * σ ^ 2 := fun j hj ↦ by
      rw [show (fun ω ↦ X j ω ^ 2) = fun ω ↦ (c j) ^ 2 * (U j ω) ^ 2 by ext ω; dsimp [X]; ring,
        integral_const_mul, hvar j (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P := by rw [hX_var_eq]; positivity
  have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hX_aem hX_ind hX_int3 hX_mean hB x
  have hsqrt_B : Real.sqrt (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) =
      Real.sqrt (∑ j ∈ Finset.range n, (c j) ^ 2) * σ := by
    rw [hX_var_eq, Real.sqrt_mul hc.le, Real.sqrt_sq hσ.le]
  have hset : {ω | (∑ j ∈ Finset.range n, c j * U j ω) /
      (Real.sqrt (∑ j ∈ Finset.range n, (c j) ^ 2) * σ) ≤ x} =
      {ω | (Real.sqrt (∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range n, X j ω ≤ x} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsqrt_B, div_eq_inv_mul, X]
  have hsum_cube : (∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P) =
      ∑ j ∈ Finset.range n, |c j| ^ 3 * ∫ ω, |U j ω| ^ 3 ∂P :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hX_cube j, integral_const_mul]
  have hrpow : (∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) =
      (σ ^ 3 * (Real.sqrt (∑ j ∈ Finset.range n, (c j) ^ 2)) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hB.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul hB.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow, hsqrt_B, mul_pow, mul_comm]
  rw [stdNormalCdf_def, hset]; exact hbe.trans_eq (by rw [hsum_cube, hrpow]; ring)
/-- Quantitative i.i.d. Berry–Esseen cumulative distribution bound with universal constant
$K > 0$. -/
theorem lemma3_berryEsseen_iid :
    ∃ K > 0, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : ℕ → Ω → ℝ) (σ : ℝ) (N : ℕ), iIndepFun U P →
      (∀ j : ℕ, IdentDistrib (U j) (U 0) P P) → Integrable (fun ω ↦ |U 0 ω| ^ 3) P →
      (∫ ω, U 0 ω ∂P = 0) → 0 < σ → (∫ ω, (U 0 ω) ^ 2 ∂P = σ ^ 2) → 1 ≤ N → ∀ x : ℝ,
        |P.real {ω | (∑ i ∈ Finset.range N, U i ω) / (Real.sqrt (N : ℝ) * σ) ≤ x} -
            stdNormalCdf x| ≤ K * (∫ ω, |U 0 ω| ^ 3 ∂P) / (σ ^ 3 * Real.sqrt (N : ℝ)) := by
  refine ⟨27, by norm_num, fun Ω _ P _ U σ N hind hident hint3 hmean0 hσ hvar0 hN x ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hU_aem (j) (_ : j < N) : AEMeasurable (U j) P := (hident j).aemeasurable_fst
  have hU_int3 (j) (_ : j < N) : Integrable (fun ω ↦ |U j ω| ^ 3) P :=
    ((hident j).comp (u := fun y : ℝ ↦ |y| ^ 3)
      (continuous_abs.pow 3).measurable).integrable_iff.mpr hint3
  have hU_mean (j) (_ : j < N) : ∫ ω, U j ω ∂P = 0 := (hident j).integral_eq.trans hmean0
  have hU_var (j) (_ : j < N) : ∫ ω, (U j ω) ^ 2 ∂P = σ ^ 2 := by
    have hid2 : ∫ ω, (U j ω) ^ 2 ∂P = ∫ ω, (U 0 ω) ^ 2 ∂P := by
      simpa only [Function.comp_apply] using
        ((hident j).comp (u := fun y : ℝ ↦ y ^ 2) (measurable_id.pow_const 2)).integral_eq
    exact hid2.trans hvar0
  have hU_cube (j) (_ : j < N) : ∫ ω, |U j ω| ^ 3 ∂P = ∫ ω, |U 0 ω| ^ 3 ∂P := by
    simpa only [Function.comp_apply] using
      ((hident j).comp (u := fun y : ℝ ↦ |y| ^ 3) (continuous_abs.pow 3).measurable).integral_eq
  have hbe := berryEsseen_weighted_row_sum P (c := fun _ ↦ (1 : ℝ)) hU_aem
    (hind.restrict (Finset.range N)) hU_int3 hU_mean hU_var hσ (by simp [hN_pos]) x
  simp only [one_mul, one_pow, abs_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hbe
  refine hbe.trans_eq ?_
  have hcube_sum : (∑ x ∈ Finset.range N, ∫ ω, |U x ω| ^ 3 ∂P) = (N : ℝ) * ∫ ω, |U 0 ω| ^ 3 ∂P := by
    rw [Finset.sum_congr rfl fun j hj ↦ hU_cube j (Finset.mem_range.mp hj), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hsqN : (Real.sqrt (N : ℝ)) ^ 3 = (N : ℝ) * Real.sqrt (N : ℝ) := by
    calc (Real.sqrt (N : ℝ)) ^ 3 = (Real.sqrt (N : ℝ)) ^ 2 * Real.sqrt (N : ℝ) := by ring
      _ = (N : ℝ) * Real.sqrt (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]
  rw [hcube_sum, hsqN]
  have hsqn_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  field_simp [hsqn_ne, hσ.ne', hN_pos.ne']
/-- Normalization identity $-t \|\mathbf{H}\mathbf{c}\|_2^2 =
-t n \sum_{i=1}^m (\sum_{j=1}^n c_j H_{i,j} / \sqrt{n})^2$ for $n \ge 1$. -/
theorem generalFading_sqNorm_mulVec_eq_mul_div_sqrt {m n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (t : ℝ) : -t * sqNorm (H.mulVec c) =
      -t * (n : ℝ) * ∑ i : Fin m, ((∑ j : Fin n, c j * H i j) / Real.sqrt (n : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sqNorm_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : H.mulVec c i = ∑ j : Fin n, c j * H i j := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hdot, div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
/-- Under i.i.d. channel rows with law `rowLaw`, the Laplace transform of
$\|\mathbf{H}\mathbf{c}\|_2^2$ factors as the $m$-th power of the single-row Laplace transform. -/
theorem generalFading_row_prod_eq_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (rowLaw : Measure (Fin n → ℝ)) [IsProbabilityMeasure rowLaw] (c : Fin n → ℝ) (t : ℝ) :
    ∫ H : Matrix (Fin m) (Fin n) ℝ, Real.exp (-t * sqNorm (H.mulVec c))
        ∂(Measure.pi fun _ : Fin m ↦ rowLaw) = (∫ h : Fin n → ℝ,
        Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2)
        ∂rowLaw) ^ m := by
  have hprod : ∀ H : Matrix (Fin m) (Fin n) ℝ, Real.exp (-t * sqNorm (H.mulVec c)) = ∏ i : Fin m,
          Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * H i j) / Real.sqrt (n : ℝ)) ^ 2) := by
    intro H
    rw [← Real.exp_sum, generalFading_sqNorm_mulVec_eq_mul_div_sqrt hn H c t, Finset.mul_sum]
  simp_rw [hprod]
  change (∫ H : Fin m → Fin n → ℝ, (∏ i : Fin m,
        Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * H i j) / Real.sqrt (n : ℝ)) ^ 2))
      ∂(Measure.pi fun _ : Fin m ↦ rowLaw)) = _
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (h : Fin n → ℝ) ↦
      Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2))]
  simp [Finset.card_univ, Fintype.card_fin]
/-- For $a > 0$ and $b \ge 0$, $2 u a e^{-a u^2}$ is integrable on $(b, \infty)$. -/
theorem integrableOn_Ioi_two_mul_exp_neg_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntegrableOn (fun u : ℝ ↦ 2 * u * a * Real.exp (-a * u ^ 2)) (Set.Ioi b) := by
  have hderiv : ∀ u ∈ Set.Ici b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x ^ 2)) (2 * u * a * Real.exp (-a * u ^ 2)) u :=
    fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul (-a)).exp.neg).congr_deriv (by ring)
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -a * x ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop (by decide))
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u hu ↦ by have : 0 < u := hb.trans_lt hu; positivity) htend
/-- Improper integral $\int_b^\infty 2 u a e^{-a u^2}\,du = e^{-a b^2}$ ($a > 0$, $b \ge 0$). -/
theorem integral_Ioi_two_mul_exp_neg_sq_eq_exp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ u in Set.Ioi b, 2 * u * a * Real.exp (-a * u ^ 2)) = Real.exp (-a * b ^ 2) := by
  have hderiv : ∀ u ∈ Set.Ici b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x ^ 2)) (2 * u * a * Real.exp (-a * u ^ 2)) u :=
    fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul (-a)).exp.neg).congr_deriv (by ring)
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -a * x ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop (by decide))
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u hu ↦ by have : 0 < u := hb.trans_lt hu; positivity) htend, zero_sub, neg_neg]
/-- Exact improper integral $\int_0^\infty 2 u a e^{-a u^2}\,du = 1$ for $a > 0$. -/
theorem integral_Ioi_two_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ), 2 * u * a * Real.exp (-a * u ^ 2)) = 1 := by
  rw [integral_Ioi_two_mul_exp_neg_sq_eq_exp ha le_rfl]; simp
/-- Fubini / layer-cake representation
$\int \exp(-a Y(\omega)^2)\,dP = \int_0^\infty 2 u a e^{-a u^2} P(|Y| < u)\,du$. -/
theorem integral_exp_neg_mul_sq_eq_integral_Ioi_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {a : ℝ} (ha : 0 < a) :
    ∫ ω, Real.exp (-a * (Y ω) ^ 2) ∂P =
      ∫ u in Set.Ioi (0 : ℝ), 2 * u * a * Real.exp (-a * u ^ 2) * P.real {ω | |Y ω| < u} := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let S : Set (Ω × ℝ) := {p : Ω × ℝ | |Y p.1| < p.2}
  have hS : MeasurableSet S := measurableSet_lt (continuous_abs.measurable.comp
    (hY.comp measurable_fst)) measurable_snd
  let g : ℝ → ℝ := fun u ↦ 2 * u * a * Real.exp (-a * u ^ 2)
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  have hg_int : Integrable g ν := integrableOn_Ioi_two_mul_exp_neg_sq ha le_rfl
  let F : Ω × ℝ → ℝ := S.indicator (fun p ↦ g p.2)
  have hdom : Integrable (fun p : Ω × ℝ ↦ (fun _ : Ω ↦ (1 : ℝ)) p.1 * g p.2) (P.prod ν) :=
    (integrable_const (1 : ℝ)).mul_prod hg_int
  have hF_meas : AEStronglyMeasurable F (P.prod ν) :=
    ((hg_meas.comp measurable_snd).indicator hS).aestronglyMeasurable
  have hF_int : Integrable F (P.prod ν) := by
    refine hdom.mono hF_meas (ae_of_all _ fun p ↦ ?_)
    simpa only [F, one_mul] using norm_indicator_le_norm_self (s := S) (fun q : Ω × ℝ ↦ g q.2) p
  have hlhs : ∀ ω : Ω, ∫ u, F (ω, u) ∂ν = Real.exp (-a * (Y ω) ^ 2) := fun ω ↦ by
    have hpre : (fun u : ℝ ↦ F (ω, u)) = (Set.Ioi |Y ω|).indicator g := by
      ext u; by_cases h : |Y ω| < u <;> simp [F, S, h]
    have hsub : Set.Ioi |Y ω| ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (abs_nonneg (Y ω))
    rw [hpre, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left hsub]
    simpa [g, sq_abs] using integral_Ioi_two_mul_exp_neg_sq_eq_exp ha (abs_nonneg (Y ω))
  have hrhs : ∀ u : ℝ, ∫ ω, F (ω, u) ∂P = g u * P.real {ω | |Y ω| < u} := fun u ↦ by
    have hpre : (fun ω : Ω ↦ F (ω, u)) = {ω | |Y ω| < u}.indicator (fun _ ↦ g u) := by
      ext ω; by_cases h : |Y ω| < u <;> simp [F, S, h]
    have hmeas : MeasurableSet {ω | |Y ω| < u} :=
      measurableSet_lt (continuous_abs.measurable.comp hY) measurable_const
    rw [hpre, integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]
  calc ∫ ω, Real.exp (-a * (Y ω) ^ 2) ∂P = ∫ ω, (∫ u, F (ω, u) ∂ν) ∂P := by simp_rw [hlhs]
    _ = ∫ u, (∫ ω, F (ω, u) ∂P) ∂ν :=
      (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
    _ = ∫ u in Set.Ioi (0 : ℝ), 2 * u * a * Real.exp (-a * u ^ 2) * P.real {ω | |Y ω| < u} := by
      simp_rw [hrhs]; rfl
/-- Exact evaluation $\int_0^\infty 2 u a e^{-a u^2} (\Phi(u) - \Phi(-u))\,du = (1 + 2a)^{-1/2}$
for $a > 0$. -/
theorem integral_Ioi_two_mul_exp_neg_sq_mul_stdNormalCdf_sub {a : ℝ} (ha : 0 < a) :
    (∫ u in Set.Ioi (0 : ℝ),
        2 * u * a * Real.exp (-a * u ^ 2) * (stdNormalCdf u - stdNormalCdf (-u))) =
      (1 + 2 * a) ^ (-(1 / 2 : ℝ)) := by
  have hfub := integral_exp_neg_mul_sq_eq_integral_Ioi_prob
    (ProbabilityTheory.gaussianReal 0 1) (Y := fun z : ℝ ↦ z) measurable_id ha
  rw [integral_exp_neg_mul_sq_gaussianReal_one ha.le] at hfub
  refine (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_).trans hfub.symm
  rw [measureReal_gaussianReal_abs_lt_eq_stdNormalCdf_sub (Set.mem_Ioi.mp hu).le]
/-- If $|P(Y \le x) - \Phi(x)| \le \Delta$ for all $x \in \mathbb{R}$, then for every $u > 0$,
$P(|Y| < u) \le \Phi(u) - \Phi(-u) + 2\Delta$. -/
theorem measureReal_abs_lt_le_stdNormalCdf_sub_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {Δ : ℝ}
    (hY_cdf : ∀ x : ℝ, |P.real {ω | Y ω ≤ x} - stdNormalCdf x| ≤ Δ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | |Y ω| < u} ≤ stdNormalCdf u - stdNormalCdf (-u) + 2 * Δ := by
  have hsub : {ω | |Y ω| < u} ⊆ {ω | Y ω ≤ u} \ {ω | Y ω ≤ -u} := fun ω hω ↦ by
    have habs : -u < Y ω ∧ Y ω < u := abs_lt.mp hω
    exact ⟨habs.2.le, not_le.mpr habs.1⟩
  have hinc : {ω | Y ω ≤ -u} ⊆ {ω | Y ω ≤ u} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hmeas_neg : MeasurableSet {ω | Y ω ≤ -u} := measurableSet_le hY measurable_const
  have hle1 : P.real {ω | |Y ω| < u} ≤ P.real {ω | Y ω ≤ u} - P.real {ω | Y ω ≤ -u} :=
    (measureReal_mono hsub).trans_eq (measureReal_sdiff hinc hmeas_neg)
  have h1 : P.real {ω | Y ω ≤ u} ≤ stdNormalCdf u + Δ := by linarith [(abs_le.mp (hY_cdf u)).2]
  have h2 : stdNormalCdf (-u) - Δ ≤ P.real {ω | Y ω ≤ -u} := by
    linarith [(abs_le.mp (hY_cdf (-u))).1]
  linarith
/-- Berry–Esseen Laplace transform upper bound for a general fading row sum $Y$. -/
theorem generalFading_laplace_le_of_cdf_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {t B0 : ℝ} {n : ℕ} (ht : 0 < t) (hB0 : 0 ≤ B0) (hn : 1 ≤ n)
    (hY_cdf : ∀ x : ℝ, |P.real {ω | Y ω ≤ x} - stdNormalCdf x| ≤ B0 / Real.sqrt (n : ℝ)) :
    (∫ ω, Real.exp (-t * (n : ℝ) * (Y ω) ^ 2) ∂P ≤
        (1 + 2 * (n : ℝ) * t) ^ (-(1 / 2 : ℝ)) + 2 * B0 / Real.sqrt (n : ℝ)) ∧
      ((1 + 2 * (n : ℝ) * t) ^ (-(1 / 2 : ℝ)) + 2 * B0 / Real.sqrt (n : ℝ) ≤
        (2 * B0 + t ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := t * (n : ℝ)
  have ha : 0 < a := mul_pos ht hn_pos
  let Δ : ℝ := B0 / Real.sqrt (n : ℝ)
  have hΔ : 0 ≤ Δ := by positivity
  constructor
  · have hrew : (fun ω ↦ Real.exp (-t * (n : ℝ) * (Y ω) ^ 2)) =
        fun ω ↦ Real.exp (-a * (Y ω) ^ 2) := by ext ω; dsimp [a]; ring_nf
    rw [hrew, integral_exp_neg_mul_sq_eq_integral_Ioi_prob P hY ha]
    let g : ℝ → ℝ := fun u ↦ 2 * u * a * Real.exp (-a * u ^ 2)
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_Ioi_two_mul_exp_neg_sq ha le_rfl
    have hint_prob : IntegrableOn (fun u : ℝ ↦ g u * P.real {ω | |Y ω| < u}) (Set.Ioi (0 : ℝ)) := by
      refine hg_int.mono' ((hg_int.1.mul ((monotone_iff_forall_lt.mpr fun u v huv ↦
          measureReal_mono fun ω hω ↦ lt_trans hω huv).measurable.aestronglyMeasurable)))
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun u hu ↦ ?_)
      have hg_nn : 0 ≤ g u := by have hu0 : 0 < u := hu; dsimp [g]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hg_nn measureReal_nonneg)]
      exact mul_le_of_le_one_right hg_nn measureReal_le_one
    have hint_phi : IntegrableOn (fun u : ℝ ↦ g u * (stdNormalCdf u - stdNormalCdf (-u)))
        (Set.Ioi (0 : ℝ)) := by
      refine hg_int.mono' (hg_int.1.mul (by fun_prop))
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun u hu ↦ ?_)
      have hu0 : 0 < u := hu
      have hg_nn : 0 ≤ g u := by dsimp [g]; positivity
      have hphi_eq := (measureReal_gaussianReal_abs_lt_eq_stdNormalCdf_sub hu0.le).symm
      have hphi_nn : 0 ≤ stdNormalCdf u - stdNormalCdf (-u) := hphi_eq ▸ measureReal_nonneg
      have hphi_le : stdNormalCdf u - stdNormalCdf (-u) ≤ 1 := hphi_eq ▸ measureReal_le_one
      rw [Real.norm_of_nonneg (mul_nonneg hg_nn hphi_nn)]
      exact mul_le_of_le_one_right hg_nn hphi_le
    have hint_const : IntegrableOn (fun u : ℝ ↦ g u * (2 * Δ)) (Set.Ioi (0 : ℝ)) :=
      hg_int.mul_const (2 * Δ)
    have hmono : (∫ u in Set.Ioi (0 : ℝ), g u * P.real {ω | |Y ω| < u}) ≤
        ∫ u in Set.Ioi (0 : ℝ), (g u * (stdNormalCdf u - stdNormalCdf (-u)) + g u * (2 * Δ)) := by
      refine setIntegral_mono_on hint_prob (hint_phi.add hint_const) measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      have hg_nn : 0 ≤ g u := by dsimp [g]; positivity
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (measureReal_abs_lt_le_stdNormalCdf_sub_add P hY hY_cdf hu0) hg_nn
    rw [integral_add hint_phi hint_const,
      integral_Ioi_two_mul_exp_neg_sq_mul_stdNormalCdf_sub ha, integral_mul_const,
      integral_Ioi_two_mul_exp_neg_sq ha, one_mul] at hmono
    exact hmono.trans_eq
      (by dsimp [a, Δ]; rw [show 2 * (t * (n : ℝ)) = 2 * (n : ℝ) * t by ring, mul_div_assoc])
  · have hle_base : (n : ℝ) * t ≤ 1 + 2 * (n : ℝ) * t := by
      have : 0 ≤ (n : ℝ) * t := by positivity
      linarith
    have hrpow : (1 + 2 * (n : ℝ) * t) ^ (-(1 / 2 : ℝ)) ≤
        t ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hle_base (by norm_num)).trans_eq ?_
      rw [mul_comm (n : ℝ) t, Real.mul_rpow ht.le hn_pos.le]
    have hdiv : 2 * B0 / Real.sqrt (n : ℝ) = 2 * B0 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    linarith
/-- Raising the Berry–Esseen single-row Laplace upper bound $((C + t^{-1/2}) n^{-1/2})$ to power
$m \ge \alpha n$ yields $\exp(-(\alpha / 4) n \log n)$ for all sufficiently large $n$. -/
theorem generalFading_pow_le_exp_neg_mul_log {α C t : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (ht : 0 < t) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ((C + t ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m ≤
        Real.exp (-(α / 4) * (n : ℝ) * Real.log (n : ℝ)) := by
  let M : ℝ := C + t ^ (-(1 / 2 : ℝ))
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos hC (Real.rpow_pos_of_pos ht _)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (M ^ 4) 1)
  refine ⟨N0, fun n hn m hm ↦ ?_⟩
  have hN0_lt : max (M ^ 4) 1 < (n : ℝ) := hN0.trans_le (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hN0_lt
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hm_pos : 0 < (m : ℝ) := (mul_pos hα hn_pos).trans_le hm
  have hM4 : M ^ 4 ≤ (n : ℝ) := ((le_max_left _ _).trans_lt hN0_lt).le
  have hM_le : M ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (M ^ 4) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hM4 (by norm_num)
    rwa [← Real.rpow_natCast M 4, ← Real.rpow_mul hM_pos.le,
      show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hbase_le : M * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by
    calc M * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ = Real.exp (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  calc (M * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m ≤ (Real.exp (-(1 / 4 : ℝ) * Real.log (n : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase_le m
    _ = Real.exp (-(m : ℝ) / 4 * Real.log (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(α / 4) * (n : ℝ) * Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
        nlinarith
/-- An i.i.d. random matrix with entry law $\mu$ has pushforward law equal to the iterated product
measure `Measure.pi (fun _ ↦ Measure.pi (fun _ ↦ μ))`. -/
private lemma map_matrix_eq_pi_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {H : Ω → Matrix (Fin m) (Fin n) ℝ} (hH_meas : ∀ i j, Measurable (fun ω ↦ H ω i j))
    (hH_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ H ω p.1 p.2) P)
    (hH_law : ∀ i j, P.map (fun ω ↦ H ω i j) = μ) :
    P.map (fun ω (i : Fin m) (j : Fin n) ↦ H ω i j) =
      Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ μ)) := by
  have hflat : P.map (fun ω (p : Fin m × Fin n) ↦ H ω p.1 p.2) =
      Measure.pi (fun _ : Fin m × Fin n ↦ μ) := by
    refine (ProbabilityTheory.iIndepFun.map_fun_eq_pi_map
      (fun p : Fin m × Fin n ↦ (hH_meas p.1 p.2).aemeasurable) hH_ind).trans ?_
    congr 1; funext p; exact hH_law p.1 p.2
  have hcur := (TauCeti.measurePreserving_curry (fun (_ : Fin m) (_ : Fin n) ↦ μ)).map_eq
  have hmeas_flat : Measurable (fun ω (p : Fin m × Fin n) ↦ H ω p.1 p.2) :=
    Measurable.of_eval fun p ↦ hH_meas p.1 p.2
  have hcomp : (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) ∘
      (fun ω (p : Fin m × Fin n) ↦ H ω p.1 p.2) =
      (fun ω (i : Fin m) (j : Fin n) ↦ H ω i j) := by funext ω i j; rfl
  rw [← hcur, ← hflat, Measure.map_map (MeasurableEquiv.curry _ _ _).measurable hmeas_flat, hcomp]
/-- Single-row Laplace transform upper bound for an i.i.d. row with entry law $\mu$, composing
`berryEsseen_weighted_row_sum` and `generalFading_laplace_le_of_cdf_bound`. -/
private lemma generalFading_row_laplace_le_of_iid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {k' v B t : ℝ} (hn : 1 ≤ n) (hk' : 0 < k') (hv : 0 < v) (hB : 0 ≤ B) (ht : 0 < t)
    (hmean : ∫ u, u ∂μ = 0) (hvar : ∫ u, u ^ 2 ∂μ = v ^ 2)
    (hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ) (c : Fin n → ℝ)
    (hcB : ∀ j, |c j| ≤ B) (hck : k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2) :
    ∫ h : Fin n → ℝ,
        Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      (2 * (27 * B * (∫ u, |u| ^ 3 ∂μ) / (v ^ 3 * Real.sqrt k')) +
        (t * k' * v ^ 2) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Sc : ℝ := ∑ j : Fin n, (c j) ^ 2
  have hSc_pos : 0 < Sc := lt_of_lt_of_le (mul_pos hk' hn_pos) hck
  let ρ : ℝ := ∫ u, |u| ^ 3 ∂μ
  have hρ_nn : 0 ≤ ρ := integral_nonneg fun u ↦ by positivity
  let B0 : ℝ := 27 * B * ρ / (v ^ 3 * Real.sqrt k')
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  let tEff : ℝ := t * k' * v ^ 2
  have htEff : 0 < tEff := by dsimp [tEff]; positivity
  let Y : (Fin n → ℝ) → ℝ := fun h ↦ (∑ j : Fin n, c j * h j) / (Real.sqrt Sc * v)
  have hY_meas : Measurable Y := by dsimp [Y]; fun_prop
  let U : ℕ → (Fin n → ℝ) → ℝ := fun j h ↦ if hj : j < n then h ⟨j, hj⟩ else 0
  let c' : ℕ → ℝ := fun j ↦ if hj : j < n then c ⟨j, hj⟩ else 0
  have hsum_c2 : ∑ j ∈ Finset.range n, (c' j) ^ 2 = Sc := by
    dsimp [Sc]; rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [c', Finset.mem_range.mp hj]
  have hsum_cU : ∀ h : Fin n → ℝ, ∑ j ∈ Finset.range n, c' j * U j h = ∑ j : Fin n, c j * h j := by
    intro h; rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [c', U, Finset.mem_range.mp hj]
  have hU_eq : ∀ j (hj : j < n), U j = Function.eval ⟨j, hj⟩ := fun j hj ↦ by
    ext h; simp [U, hj]
  have hmp : ∀ j (hj : j < n), MeasurePreserving (Function.eval ⟨j, hj⟩) rowLaw μ :=
    fun j hj ↦ measurePreserving_eval (fun _ : Fin n ↦ μ) ⟨j, hj⟩
  have hU_aem : ∀ j < n, AEMeasurable (U j) rowLaw := fun j hj ↦
    hU_eq j hj ▸ (hmp j hj).measurable.aemeasurable
  have hU_int3 : ∀ j < n, Integrable (fun h ↦ |U j h| ^ 3) rowLaw := fun j hj ↦ by
    rw [hU_eq j hj]
    exact (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hmp j hj).measurable.aemeasurable).mp ((hmp j hj).map_eq.symm ▸ hint3)
  have hU_mean : ∀ j < n, ∫ h, U j h ∂rowLaw = 0 := fun j hj ↦ by
    have hint := integral_map (μ := rowLaw) (hmp j hj).measurable.aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [hU_eq j hj, ← hint, (hmp j hj).map_eq, hmean]
  have hU_var : ∀ j < n, ∫ h, (U j h) ^ 2 ∂rowLaw = v ^ 2 := fun j hj ↦ by
    have hint := integral_map (μ := rowLaw) (hmp j hj).measurable.aemeasurable
      (f := fun u : ℝ ↦ u ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hU_eq j hj, ← hint, (hmp j hj).map_eq, hvar]
  have hU_cube : ∀ j < n, ∫ h, |U j h| ^ 3 ∂rowLaw = ρ := fun j hj ↦ by
    have hint := integral_map (μ := rowLaw) (hmp j hj).measurable.aemeasurable
      (f := fun u : ℝ ↦ |u| ^ 3) (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [hU_eq j hj, ← hint, (hmp j hj).map_eq]
  have hind : iIndepFun ((Finset.range n).restrict U) rowLaw := by
    have hpi : iIndepFun (fun (j : Fin n) (h : Fin n → ℝ) ↦ h j) rowLaw :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
    let e : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hrest : (Finset.range n).restrict U =
        fun i' : Finset.range n ↦ (fun (j : Fin n) (h : Fin n → ℝ) ↦ h j) (e i') := by
      ext j h; simp [U, e, Finset.mem_range.mp j.2]
    rw [hrest]; exact ProbabilityTheory.iIndepFun.precomp he_inj hpi
  have hY_cdf : ∀ x : ℝ, |rowLaw.real {h | Y h ≤ x} - stdNormalCdf x| ≤ B0 / Real.sqrt (n : ℝ) := by
    intro x
    have hbe := berryEsseen_weighted_row_sum rowLaw hU_aem hind hU_int3 hU_mean hU_var hv
      (hsum_c2.symm ▸ hSc_pos) x
    simp_rw [hsum_cU, hsum_c2] at hbe
    refine hbe.trans ?_
    have hcube_sum : ∑ j ∈ Finset.range n, |c' j| ^ 3 * ∫ h, |U j h| ^ 3 ∂rowLaw =
        (∑ j : Fin n, |c j| ^ 3) * ρ := by
      rw [Finset.sum_mul, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n := Finset.mem_range.mp hj
      rw [hU_cube j hj']; simp [c', hj']
    have hcube_le : ∑ j : Fin n, |c j| ^ 3 ≤ B * Sc := by
      dsimp [Sc]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc |c j| ^ 3 = |c j| * (c j) ^ 2 := by rw [pow_succ', sq_abs]
        _ ≤ B * (c j) ^ 2 := mul_le_mul_of_nonneg_right (hcB j) (sq_nonneg _)
    have hsqrt_Sc3 : (Real.sqrt Sc) ^ 3 = Sc * Real.sqrt Sc := by
      rw [pow_succ, Real.sq_sqrt hSc_pos.le, mul_comm]
    have hsqrt_kn : Real.sqrt k' * Real.sqrt (n : ℝ) ≤ Real.sqrt Sc := by
      rw [← Real.sqrt_mul hk'.le]; exact Real.sqrt_le_sqrt hck
    rw [hcube_sum, hsqrt_Sc3]
    calc 27 * ((∑ j : Fin n, |c j| ^ 3) * ρ) / (v ^ 3 * (Sc * Real.sqrt Sc))
        ≤ 27 * (B * Sc * ρ) / (v ^ 3 * (Sc * Real.sqrt Sc)) := by
          gcongr
      _ = 27 * B * ρ / (v ^ 3 * Real.sqrt Sc) := by
          field_simp [hSc_pos.ne', hv.ne', (Real.sqrt_pos.mpr hSc_pos).ne']
      _ ≤ 27 * B * ρ / (v ^ 3 * (Real.sqrt k' * Real.sqrt (n : ℝ))) := by
          gcongr
      _ = B0 / Real.sqrt (n : ℝ) := by
          dsimp [B0]; ring
  have hlap := (generalFading_laplace_le_of_cdf_bound rowLaw hY_meas htEff hB0 hn hY_cdf)
  have hlap_tot : ∫ h, Real.exp (-tEff * (n : ℝ) * (Y h) ^ 2) ∂rowLaw ≤
      (2 * B0 + tEff ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := hlap.1.trans hlap.2
  have hpt : ∀ h : Fin n → ℝ,
      Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2) ≤
        Real.exp (-tEff * (n : ℝ) * (Y h) ^ 2) := fun h ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hrew1 : t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2 =
        t * Sc * v ^ 2 * (Y h) ^ 2 := by
      dsimp [Y]; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hSc_pos.le]
      field_simp [hn_pos.ne', hSc_pos.ne', hv.ne']
    have hcoeff : tEff * (n : ℝ) ≤ t * Sc * v ^ 2 := by
      dsimp [tEff]; have := mul_le_mul_of_nonneg_left hck ht.le
      nlinarith [sq_nonneg v]
    have hy2 : 0 ≤ (Y h) ^ 2 := sq_nonneg _
    nlinarith
  have hint_lhs : Integrable (fun h : Fin n → ℝ ↦
      Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2)) rowLaw := by
    have hlin : Measurable (fun h : Fin n → ℝ ↦ ∑ j : Fin n, c j * h j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hmeas : Measurable (fun h : Fin n → ℝ ↦
        Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2)) :=
      (((hlin.div_const _).pow_const 2).const_mul (-t * (n : ℝ))).exp
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2 := by positivity
    linarith
  have hint_rhs : Integrable (fun h : Fin n → ℝ ↦
      Real.exp (-tEff * (n : ℝ) * (Y h) ^ 2)) rowLaw := by
    have hmeas : Measurable (fun h : Fin n → ℝ ↦ Real.exp (-tEff * (n : ℝ) * (Y h) ^ 2)) :=
      ((hY_meas.pow_const 2).const_mul (-tEff * (n : ℝ))).exp
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ tEff * (n : ℝ) * (Y h) ^ 2 := by positivity
    linarith
  exact (integral_mono hint_lhs hint_rhs hpt).trans hlap_tot
/-- End-to-end Laplace transform decay for an i.i.d. general fading matrix $\mathbf{H}$ whose
entries have common law $\mu$ with mean $0$, variance $v^2 > 0$, and finite third absolute moment.
Composes `berryEsseen_weighted_row_sum`, `generalFading_row_prod_eq_pow`,
`generalFading_laplace_le_of_cdf_bound`, and `generalFading_pow_le_exp_neg_mul_log`. -/
theorem generalFading_laplace_decay_of_iid_entries {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α k' v B t : ℝ} (hα : 0 < α) (hk' : 0 < k') (hv : 0 < v) (hB : 0 ≤ B) (ht : 0 < t)
    (hmean : ∫ u, u ∂μ = 0) (hvar : ∫ u, u ^ 2 ∂μ = v ^ 2)
    (hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin m) (Fin n) ℝ),
        (∀ i j, Measurable (fun ω ↦ H ω i j)) →
        iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ H ω p.1 p.2) P →
        (∀ i j, P.map (fun ω ↦ H ω i j) = μ) →
        ∀ c : Fin n → ℝ, (∀ j, |c j| ≤ B) → k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 →
          ∫ ω, Real.exp (-t * sqNorm ((H ω).mulVec c)) ∂P ≤
            Real.exp (-(α / 4) * (n : ℝ) * Real.log (n : ℝ)) := by
  let B0 : ℝ := 27 * B * (∫ u, |u| ^ 3 ∂μ) / (v ^ 3 * Real.sqrt k')
  have hρ_nn : 0 ≤ ∫ u, |u| ^ 3 ∂μ := integral_nonneg fun u ↦ by positivity
  have hC : 0 ≤ 2 * B0 := by dsimp [B0]; positivity
  let tEff : ℝ := t * k' * v ^ 2
  have htEff : 0 < tEff := by dsimp [tEff]; positivity
  obtain ⟨n0, hn0⟩ := generalFading_pow_le_exp_neg_mul_log hα hC htEff
  refine ⟨max n0 1, fun n hn m hm Ω _ P _ H hH_meas hH_ind hH_law c hcB hck ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right n0 1).trans hn
  let H' : Ω → Fin m → Fin n → ℝ := fun ω i j ↦ H ω i j
  have hH'_m : Measurable H' :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hH_meas i j
  have hmap := map_matrix_eq_pi_pi P hH_meas hH_ind hH_law
  let phi : (Fin m → Fin n → ℝ) → ℝ :=
    fun M ↦ Real.exp (-t * ∑ i : Fin m, (∑ j : Fin n, M i j * c j) ^ 2)
  have hphi_meas : Measurable phi :=
    ((Finset.measurable_sum _ fun i _ ↦ (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul
        measurable_const).pow_const 2).const_mul (-t)).exp
  have hint_eq : ∫ ω, Real.exp (-t * sqNorm ((H ω).mulVec c)) ∂P =
      ∫ M : Matrix (Fin m) (Fin n) ℝ, Real.exp (-t * sqNorm (M.mulVec c))
        ∂(Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ μ) := by
    calc ∫ ω, Real.exp (-t * sqNorm ((H ω).mulVec c)) ∂P
        = ∫ ω, phi (H' ω) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [H', phi, sqNorm_def, Matrix.mulVec, dotProduct]
      _ = ∫ M : Fin m → Fin n → ℝ, phi M ∂(P.map H') :=
          (integral_map hH'_m.aemeasurable hphi_meas.aestronglyMeasurable).symm
      _ = ∫ M : Fin m → Fin n → ℝ, phi M
            ∂(Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ μ) := by
          have hmap' : P.map H' = Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ μ) := hmap
          rw [hmap']
      _ = ∫ M : Matrix (Fin m) (Fin n) ℝ, Real.exp (-t * sqNorm (M.mulVec c))
            ∂(Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ μ) := by
          change (∫ M : Fin m → Fin n → ℝ, phi M
              ∂(Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ μ)) =
            ∫ M : Fin m → Fin n → ℝ,
              Real.exp (-t * sqNorm (Matrix.mulVec (Matrix.of M) c))
              ∂(Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ μ)
          refine integral_congr_ae (ae_of_all _ fun M ↦ ?_)
          simp only [phi, sqNorm_def, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [hint_eq, generalFading_row_prod_eq_pow m hn1 (Measure.pi fun _ : Fin n ↦ μ) c t]
  have hrow := generalFading_row_laplace_le_of_iid hn1 hk' hv hB ht hmean hvar hint3 c hcB hck
  have hrow_nn : 0 ≤ ∫ h : Fin n → ℝ,
      Real.exp (-t * (n : ℝ) * ((∑ j : Fin n, c j * h j) / Real.sqrt (n : ℝ)) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ μ) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact (pow_le_pow_left₀ hrow_nn hrow m).trans (hn0 n ((le_max_left n0 1).trans hn) m hm)
/-- End-to-end lower-tail exponential decay (general-fading analog of Lemma 1) for an i.i.d.
fading matrix $\mathbf{H}$ with zero-mean, finite-third-moment entries of variance $v^2 > 0$:
for $a = \alpha / 8 > 0$ and all sufficiently large $n$ with $m \ge \alpha n$,
$P(\|\mathbf{H}\mathbf{c}\|_2^2 < a n \log n) \le \exp(-a n \log n)$ uniformly over all
bounded-coordinate vectors $\mathbf{c}$ with $|c_j| \le B$ and $\sum_j c_j^2 \ge k' n$. -/
theorem generalFading_tail_bound_of_iid_entries {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α k' v B : ℝ} (hα : 0 < α) (hk' : 0 < k') (hv : 0 < v) (hB : 0 ≤ B)
    (hmean : ∫ u, u ∂μ = 0) (hvar : ∫ u, u ^ 2 ∂μ = v ^ 2)
    (hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ) :
    ∃ a > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin m) (Fin n) ℝ),
        (∀ i j, Measurable (fun ω ↦ H ω i j)) →
        iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ H ω p.1 p.2) P →
        (∀ i j, P.map (fun ω ↦ H ω i j) = μ) →
        ∀ c : Fin n → ℝ, (∀ j, |c j| ≤ B) → k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 →
          P.real {ω | sqNorm ((H ω).mulVec c) < a * (n : ℝ) * Real.log (n : ℝ)} ≤
            Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  let a : ℝ := α / 8
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨n0, hn0⟩ := generalFading_laplace_decay_of_iid_entries hα hk' hv hB zero_lt_one
    hmean hvar hint3
  refine ⟨a, ha, n0, fun n hn m hm Ω _ P _ H hH_meas hH_ind hH_law c hcB hck ↦ ?_⟩
  let thr : ℝ := a * (n : ℝ) * Real.log (n : ℝ)
  let S : Set Ω := {ω | sqNorm ((H ω).mulVec c) < thr}
  have hsq_meas : Measurable (fun ω ↦ sqNorm ((H ω).mulVec c)) := by
    simp only [sqNorm_def, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun i _ ↦ (Finset.measurable_sum _ fun j _ ↦ ?_).pow_const 2
    exact (hH_meas i j).mul measurable_const
  have hS : MeasurableSet S := measurableSet_lt hsq_meas measurable_const
  have hind_le : ∀ ω : Ω,
      S.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        Real.exp thr * Real.exp (-1 * sqNorm ((H ω).mulVec c)) := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, ← Real.exp_add]
      have hlt : sqNorm ((H ω).mulVec c) < thr := hω
      exact Real.one_le_exp (by linarith)
    · rw [Set.indicator_of_notMem hω]; positivity
  have hint_exp : Integrable (fun ω : Ω ↦ Real.exp (-1 * sqNorm ((H ω).mulVec c))) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((hsq_meas.const_mul (-1)).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := sqNorm_nonneg ((H ω).mulVec c); linarith
  have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator hS)
    (hint_exp.const_mul (Real.exp thr)) hind_le
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, integral_const_mul] at hmono
  have hlap := hn0 n hn m hm Ω P H hH_meas hH_ind hH_law c hcB hck
  calc P.real S ≤ Real.exp thr * ∫ ω, Real.exp (-1 * sqNorm ((H ω).mulVec c)) ∂P := hmono
    _ ≤ Real.exp thr * Real.exp (-(α / 4) * (n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlap (Real.exp_nonneg _)
    _ = Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [thr, a]; ring

end Papers.arxiv_1404_2352
end
