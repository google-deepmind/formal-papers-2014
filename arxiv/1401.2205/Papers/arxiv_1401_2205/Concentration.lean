module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Berthet, "Optimal Testing for
   Planted Satisfiability Problems", arXiv:1401.2205 (v3), https://arxiv.org/abs/1401.2205.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2205.FiberDistribution
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Double-Hit Concentration and Divergence of Satisfying Assignment Counts

This module formalizes Appendix A and Section 2.1 concentration lemmas of Quentin Berthet,
*Optimal Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`):

1. **Double-hit occupancy bounds** (Lemma A.1): in the linear regime $m \ge \Delta n$,
   $\mathbf{P}_{\mathrm{unif}}(T < \varepsilon_\Delta n) \le r_\Delta / n$; in the square-root
   regime $m \ge C \sqrt{n}$ (with $12 C^2 \le n$),
   $\mathbf{P}_{\mathrm{unif}}(T < C^2 / 4) \le 576 / C^2$ (and similarly under
   $\mathbf{P}_{\mathrm{planted}}$), together with a small-$n$ boundary counterexample when
   $12 C^2 \le n$ is omitted.
2. **Conditional Hoeffding bounds on same-sign pairs** $P$: conditionally on the first-variable
   sequence $v$, the double-hit signs are independent Bernoulli trials, giving
   $\mathbf{P}_{\mathrm{unif}}(|P - T/2| \ge \varepsilon \mid v) \le 2 \exp(-2\varepsilon^2 / T)$
   and $\mathbf{P}_{\mathrm{planted}}(P \le p_k T - \varepsilon \mid v)
   \le \exp(-2\varepsilon^2 / T)$.
3. **Divergence of $Z$ from $\mathbb{E}_{\mathrm{unif}}[Z]$** (Lemma 2.3 and Lemma 2.2): in both
   the linear regime $m \ge \Delta n$ and the square-root regime $m \ge C \sqrt{n}$, $Z(\phi)$
   falls exponentially below $\mathbb{E}_{\mathrm{unif}}[Z]$ with high probability under
   $\mathbf{P}_{\mathrm{unif}}$.

## Main declarations

* `Papers.«arxiv-1401.2205».pair_linear_regime`,
  `Papers.«arxiv-1401.2205».pair_sqrt_regime`,
  `Papers.«arxiv-1401.2205».plantedDist_pair_sqrt_regime`,
  `Papers.«arxiv-1401.2205».pair_sqrt_regime_counterexample_small_n`:
  Lemma A.1 in the linear and square-root regimes and small-$n$ boundary counterexample.
* `Papers.«arxiv-1401.2205».unifDist_sameSignPair_dev_le`,
  `Papers.«arxiv-1401.2205».unifDist_sameSignPair_upper_tail_le`,
  `Papers.«arxiv-1401.2205».plantedDist_sameSignPair_lower_tail_le`:
  conditional Hoeffding bounds for $P(\phi)$ given $T(\phi) \ge t_0$.
* `Papers.«arxiv-1401.2205».satCount_divergence_linear_regime`:
  Lemma 2.3 ($Z < e^{-c_{k,\Delta} n} \mathbb{E}_{\mathrm{unif}}[Z]$ with probability
  $1 - o(1)$).
* `Papers.«arxiv-1401.2205».satCount_divergence_sqrt_regime`:
  Lemma 2.2 ($Z < e^{-\gamma_k C^2 / C_0} \mathbb{E}_{\mathrm{unif}}[Z]$ with probability
  $1 - C_0 / C^2$ for an absolute constant $C_0 > 0$).

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Section 2.1 (Lemma 2.2, lines 383–387; Lemma 2.3, lines 391–395) and Appendix A (Lemma A.1,
  lines 596–647; proofs of Lemma 2.2 and Lemma 2.3, lines 648–749).
  See `Papers/arxiv-1401.2205/README.md` (`## Formalization Notes`) for the sample-size guard
  in Lemma A.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_1401_2205

/-! ### Lemma A.1: Double-Hit Occupancy Lower-Tail Bounds -/

section DoubleHitTail

/-- **Double-hit occupancy in the linear regime** (Lemma A.1, part 1): for every
$\Delta > 0$, there exist constants $\varepsilon_\Delta > 0$ and $r_\Delta > 0$ such that for all
$1 \le k \le n$ and $m \ge \Delta n$,
$\mathbf{P}_{\mathrm{unif}}(T(\phi) < \varepsilon_\Delta n) \le r_\Delta / n$. -/
theorem pair_linear_regime {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ε > 0, ∃ r > 0, ∀ {n m k : ℕ} (hk : 1 ≤ k) (_hkn : k ≤ n),
      Δ * (n : ℝ) ≤ (m : ℝ) →
        (unifDist n m k).real {φ | (doubleHitVarCount hk φ : ℝ) < ε * (n : ℝ)} ≤
          r / (n : ℝ) := by
  obtain ⟨hε, r, hr, hbound⟩ :=
    exists_measureReal_doubleHitCount_lt_linear_le_of_map_eq_uniformOn hΔ
  refine ⟨_, hε, r, hr, fun {n m k} hk hkn hmn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hset :
      {φ : KFormula n m k | (doubleHitVarCount hk φ : ℝ) <
        ((1 - (1 + Δ) * Real.exp (-Δ)) / 2) * (n : ℝ)} =
      {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk φ) : ℝ) <
        ((1 - (1 + Δ) * Real.exp (-Δ)) / 2) * (Fintype.card (Fin n) : ℝ)} := by
    ext φ
    simp [doubleHitVarCount_eq_doubleHitCount]
  rw [hset]
  have hres := hbound (measurable_of_finite (firstVarSeq hk)).aemeasurable
    (map_firstVarSeq_unifDist hk hkn) (by simpa [Fintype.card_fin] using hmn)
  simpa [Fintype.card_fin] using hres

/-- **Double-hit occupancy in the square-root regime** (Lemma A.1, part 2): for every
$C > 0$, $1 \le k \le n$ with $12 C^2 \le n$, and $m \ge C \sqrt{n}$,
$\mathbf{P}_{\mathrm{unif}}(T(\phi) < C^2 / 4) \le 576 / C^2$. -/
theorem pair_sqrt_regime {n m k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hC : 0 < C)
    (hn : 12 * C ^ 2 ≤ (n : ℝ)) (hm : C * Real.sqrt (n : ℝ) ≤ (m : ℝ)) :
    (unifDist n m k).real {φ | (doubleHitVarCount hk φ : ℝ) < C ^ 2 / 4} ≤
      576 / C ^ 2 := by
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hset :
      {φ : KFormula n m k | (doubleHitVarCount hk φ : ℝ) < C ^ 2 / 4} =
        {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk φ) : ℝ) < C ^ 2 / 4} := by
    ext φ
    simp [doubleHitVarCount_eq_doubleHitCount]
  rw [hset]
  have h48 :=
    measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn
      (measurable_of_finite (firstVarSeq hk)).aemeasurable
      (map_firstVarSeq_unifDist hk hkn) hC
      (by simpa [Fintype.card_fin] using hn)
      (by simpa [Fintype.card_fin] using hm)
  have hle : 48 / C ^ 2 ≤ 576 / C ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg C)
  exact h48.trans hle

/-- **Small-$n$ counterexample to the unguarded square-root part of Lemma A.1**
(Appendix A, lines 602–604): at $n = 4$, $m = 50$, $k = 2$, and $C = 25$, we have
$m = C \sqrt{n}$, yet $T(\phi) \le 4 < C^2 / 4$ deterministically, so
$\mathbf{P}_{\mathrm{unif}}(T(\phi) < C^2 / 4) = 1 > 576 / C^2$. -/
theorem pair_sqrt_regime_counterexample_small_n :
    ((50 : ℕ) : ℝ) = (25 : ℝ) * Real.sqrt (4 : ℝ) ∧
      (unifDist 4 50 2).real
        {φ | (doubleHitVarCount (by decide : 1 ≤ 2) φ : ℝ) < (25 : ℝ) ^ 2 / 4} = 1 ∧
      (576 : ℝ) / (25 : ℝ) ^ 2 < 1 := by
  have hce := counterexample_doubleHitCount_sqrt_without_large_codomain
  have hset :
      {φ : KFormula 4 50 2 |
        (doubleHitVarCount (by decide : 1 ≤ 2) φ : ℝ) < (25 : ℝ) ^ 2 / 4} =
        {φ : KFormula 4 50 2 |
          (doubleHitCount (firstVarSeq (by decide : 1 ≤ 2) φ) : ℝ) < (25 : ℝ) ^ 2 / 4} := by
    ext φ; simp [doubleHitVarCount_eq_doubleHitCount]
  refine ⟨hce.1, ?_, hce.2.2⟩
  rw [hset, measureReal_doubleHitCount_lt_of_map_eq_uniformOn
    (measurable_of_finite (firstVarSeq (by decide : 1 ≤ 2))).aemeasurable
    (map_firstVarSeq_unifDist (by decide : 1 ≤ 2) (by decide : 2 ≤ 4))]
  exact hce.2.1

/-- Square-root regime lower-tail bound for $T(\phi)$ under $\mathbf{P}_{\mathrm{planted}}$
(using the uniform marginal of `firstVarSeq hk` under `plantedDist`). -/
theorem plantedDist_pair_sqrt_regime {n m k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hC : 0 < C)
    (hn : 12 * C ^ 2 ≤ (n : ℝ)) (hm : C * Real.sqrt (n : ℝ) ≤ (m : ℝ)) :
    (plantedDist n m k).real {φ | (doubleHitVarCount hk φ : ℝ) < C ^ 2 / 4} ≤
      576 / C ^ 2 := by
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  have hset :
      {φ : KFormula n m k | (doubleHitVarCount hk φ : ℝ) < C ^ 2 / 4} =
        {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk φ) : ℝ) < C ^ 2 / 4} := by
    ext φ
    simp [doubleHitVarCount_eq_doubleHitCount]
  rw [hset]
  have h48 :=
    measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn
      (measurable_of_finite (firstVarSeq hk)).aemeasurable
      (map_firstVarSeq_plantedDist hk hkn) hC
      (by simpa [Fintype.card_fin] using hn)
      (by simpa [Fintype.card_fin] using hm)
  have hle : 48 / C ^ 2 ≤ 576 / C ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg C)
  exact h48.trans hle

end DoubleHitTail

/-! ### Conditional Hoeffding Concentration for Same-Sign Pairs $P(\phi)$ -/

section ConditionalHoeffding

/-- Single-trial Bernoulli(`p`) probability measure on `Bool`. -/
private noncomputable def bernBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem isProbabilityMeasure_bernBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernBoolMeasure p) := by
  refine ⟨?_⟩
  simp [bernBoolMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]

private theorem hasSubgaussianMGF_centered_bernBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasSubgaussianMGF (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - p) (1 / 4)
      (bernBoolMeasure p) := by
  let _ := isProbabilityMeasure_bernBoolMeasure hp0 hp1
  have h_eq :
      (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - p) =
        fun b : Bool ↦ (if b then (1 : ℝ) else 0) -
          (bernBoolMeasure p)[fun b : Bool ↦ if b then (1 : ℝ) else 0] := by
    have hint :
        (bernBoolMeasure p)[fun b : Bool ↦ if b then (1 : ℝ) else 0] = p := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [bernBoolMeasure, Measure.real_def, ENNReal.toReal_ofReal hp0,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    ext b
    rw [hint]
  rw [h_eq]
  have hsub :=
    hasSubgaussianMGF_of_mem_Icc
      (μ := bernBoolMeasure p) (X := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun b ↦ by cases b <;> simp)
  have hc : (‖(1 : ℝ) - (0 : ℝ)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext
    norm_num
  rwa [hc] at hsub

/-- Finite-product Bernoulli(`p`) Hoeffding tail bound on `ι → Bool`:
for any finite index type `ι`, `0 ≤ p ≤ 1`, and `ε ≥ 0`,
`∑ b : ι → Bool with ε ≤ ∑ i, ((if b i then 1 else 0) - p), ∏ i, (if b i then p else 1 - p)
  ≤ exp (-2 * ε ^ 2 / Fintype.card ι)`. -/
private theorem bernoulli_prod_upper_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦
        ε ≤ ∑ i : ι, ((if b i then (1 : ℝ) else 0) - p)),
      ∏ i : ι, (if b i then p else 1 - p)) ≤
      Real.exp (-2 * ε ^ 2 / (Fintype.card ι : ℝ)) := by
  classical
  let _ := isProbabilityMeasure_bernBoolMeasure hp0 hp1
  let X₁ : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else 0) - p
  have hsg1 := hasSubgaussianMGF_centered_bernBool hp0 hp1
  have hmgf1 : ∀ t : ℝ,
      (∑ x : Bool, (if x then p else 1 - p) * Real.exp (t * X₁ x)) ≤
        Real.exp ((1 / 4 : ℝ) * t ^ 2 / 2) := by
    intro t
    have hm := hsg1.mgf_le t
    rw [mgf, integral_fintype Integrable.of_finite, Fintype.sum_bool] at hm
    rw [Fintype.sum_bool]
    simpa [bernBoolMeasure, Measure.real_def, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), X₁, mul_comm] using hm
  have hw_nn : ∀ b : ι → Bool, 0 ≤ ∏ i : ι, (if b i then p else 1 - p) := by
    intro b
    refine Finset.prod_nonneg fun i _ ↦ ?_
    split_ifs <;> linarith
  have hmgf_prod : ∀ t : ℝ,
      (∑ b : ι → Bool,
        (∏ i : ι, (if b i then p else 1 - p)) * Real.exp (t * ∑ i : ι, X₁ (b i))) ≤
        Real.exp ((Fintype.card ι : ℝ) * ((1 / 4 : ℝ) * t ^ 2 / 2)) := by
    intro t
    have hrew :
        (∑ b : ι → Bool,
          (∏ i : ι, (if b i then p else 1 - p)) * Real.exp (t * ∑ i : ι, X₁ (b i))) =
        ∑ b : ι → Bool,
          ∏ i : ι, ((if b i then p else 1 - p) * Real.exp (t * X₁ (b i))) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    rw [hrew, ← Fintype.prod_sum (fun (_ : ι) (x : Bool) ↦
      (if x then p else 1 - p) * Real.exp (t * X₁ x))]
    have hterm_nn : ∀ x : Bool, 0 ≤ (if x then p else 1 - p) * Real.exp (t * X₁ x) := by
      intro x
      have : 0 ≤ (if x then p else 1 - p) := by split_ifs <;> linarith
      positivity
    have hprod_le : ∀ s : Finset ι,
        (∏ _i ∈ s, ∑ x : Bool, (if x then p else 1 - p) * Real.exp (t * X₁ x)) ≤
          ∏ _i ∈ s, Real.exp ((1 / 4 : ℝ) * t ^ 2 / 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hmgf1 t) ih
          (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn x)
          (Real.exp_nonneg _)
    calc
      (∏ _i : ι, ∑ x : Bool, (if x then p else 1 - p) * Real.exp (t * X₁ x))
          ≤ ∏ _i : ι, Real.exp ((1 / 4 : ℝ) * t ^ 2 / 2) := hprod_le Finset.univ
      _ = Real.exp ((Fintype.card ι : ℝ) * ((1 / 4 : ℝ) * t ^ 2 / 2)) := by
            rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  have hmarkov : ∀ t : ℝ, 0 ≤ t →
      (∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦ ε ≤ ∑ i : ι, X₁ (b i)),
        ∏ i : ι, (if b i then p else 1 - p)) ≤
        Real.exp (-t * ε + (Fintype.card ι : ℝ) * ((1 / 4 : ℝ) * t ^ 2 / 2)) := by
    intro t ht
    have h1 :
        Real.exp (t * ε) *
          (∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦ ε ≤ ∑ i : ι, X₁ (b i)),
            ∏ i : ι, (if b i then p else 1 - p)) ≤
          ∑ b : ι → Bool,
            (∏ i : ι, (if b i then p else 1 - p)) * Real.exp (t * ∑ i : ι, X₁ (b i)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      split_ifs with hb
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht))
          (hw_nn b)
      · positivity
    have h2 := h1.trans (hmgf_prod t)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-t * ε))
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at h3
    have hzero : -t * ε + t * ε = 0 := by ring
    rwa [hzero, Real.exp_zero, one_mul] at h3
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard_pos
  · have hsum0 : ∀ b : ι → Bool, ∑ i : ι, X₁ (b i) = 0 := by
      intro b
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      simp
    by_cases hε0 : ε = 0
    · subst hε0
      simpa [hcard0, hsum0] using hmarkov 0 le_rfl
    · have hfilt :
          (Finset.univ.filter fun b : ι → Bool ↦ ε ≤ ∑ i : ι, X₁ (b i)) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le, hsum0]
        exact lt_of_le_of_ne hε (Ne.symm hε0)
      rw [hfilt, Finset.sum_empty]
      exact Real.exp_nonneg _
  · have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hres := hmarkov (4 * ε / (Fintype.card ι : ℝ)) (by positivity)
    refine hres.trans_eq ?_
    congr 1
    field_simp [hN.ne']
    ring

/-- Lower-tail version of `bernoulli_prod_upper_tail_le` via `b ↦ !b` symmetry. -/
private theorem bernoulli_prod_lower_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦
        ∑ i : ι, ((if b i then (1 : ℝ) else 0) - p) ≤ -ε),
      ∏ i : ι, (if b i then p else 1 - p)) ≤
      Real.exp (-2 * ε ^ 2 / (Fintype.card ι : ℝ)) := by
  have hup := bernoulli_prod_upper_tail_le (ι := ι) (sub_nonneg.mpr hp1)
    (sub_le_self 1 hp0) hε
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun b i ↦ !(b i)
      invFun := fun b i ↦ !(b i)
      left_inv := fun b ↦ by funext i; simp
      right_inv := fun b ↦ by funext i; simp }
  have hsum_comp :
      (∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦
          ∑ i : ι, ((if b i then (1 : ℝ) else 0) - p) ≤ -ε),
        ∏ i : ι, (if b i then p else 1 - p)) =
      ∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦
          ε ≤ ∑ i : ι, ((if b i then (1 : ℝ) else 0) - (1 - p))),
        ∏ i : ι, (if b i then (1 - p) else 1 - (1 - p)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine (Equiv.sum_comp flip (fun b ↦
      if ∑ i : ι, ((if b i then (1 : ℝ) else 0) - p) ≤ -ε then
        ∏ i : ι, (if b i then p else 1 - p)
      else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hterm :
        ∀ i : ι,
          ((if !(b i) then (1 : ℝ) else 0) - p) =
            -(((if b i then (1 : ℝ) else 0) - (1 - p))) := by
      intro i
      cases b i <;> simp
    have hprod :
        (∏ i : ι, (if !(b i) then p else 1 - p)) =
          ∏ i : ι, (if b i then (1 - p) else 1 - (1 - p)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases b i <;> simp
    have hsum_neg :
        (∑ i : ι, ((if !(b i) then (1 : ℝ) else 0) - p)) =
          -(∑ i : ι, ((if b i then (1 : ℝ) else 0) - (1 - p))) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib]
    dsimp [flip]
    split_ifs with h1 h2
    · exact hprod
    · linarith
    · linarith
    · rfl
  rw [hsum_comp]
  exact hup

/-- Set of double-hit variables for a given first-variable sequence `v`. -/
private def doubleHitVars {n m : ℕ} (v : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ 2 ≤ (firstVarFiber v i).card

private theorem card_doubleHitVars_eq {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    (doubleHitVars (firstVarSeq hk φ)).card = doubleHitVarCount hk φ := by
  rw [doubleHitVars, doubleHitVarCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstTwoSign_def]
  by_cases hg : 2 ≤ (firstVarFiber (firstVarSeq hk φ) i).card
  · simp only [hg, ↓reduceDIte]
    split_ifs <;> simp
  · simp [hg]

/-- Equivalence between valid sign assignments `σ` on `v` and Boolean vectors on
`doubleHitVars v`. -/
private def equivValidSignBool {n m : ℕ} (v : Fin m → Fin n) :
    {σ : Fin n → ℤ // IsValidPair v σ} ≃ (doubleHitVars v → Bool) where
  toFun σ i := decide (σ.1 i.1 = 1)
  invFun b :=
    ⟨fun i ↦ if hi : i ∈ doubleHitVars v then (if b ⟨i, hi⟩ then 1 else -1) else 0, by
      intro i
      by_cases hg : 2 ≤ (firstVarFiber v i).card
      · have hi : i ∈ doubleHitVars v := by
          simp [doubleHitVars, hg]
        simp only [hg, ↓reduceIte, hi, ↓reduceDIte]
        cases b ⟨i, hi⟩ <;> simp
      · have hi : i ∉ doubleHitVars v := by
          simp [doubleHitVars, hg]
        simp [hg, hi]⟩
  left_inv σ := by
    apply Subtype.ext
    funext i
    have hvi := σ.2 i
    by_cases hg : 2 ≤ (firstVarFiber v i).card
    · have hi : i ∈ doubleHitVars v := by
        simp [doubleHitVars, hg]
      simp only [hg, ↓reduceIte] at hvi
      simp only [hi, ↓reduceDIte]
      rcases hvi with h1 | hm1
      · simp [h1]
      · simp [hm1]
    · have hi : i ∉ doubleHitVars v := by
        simp [doubleHitVars, hg]
      simp only [hg, ↓reduceIte] at hvi
      simp [hi, hvi]
  right_inv b := by
    funext i
    simp [i.2]

private theorem pairSameCount_equivValidSignBool {n m : ℕ} (v : Fin m → Fin n)
    (b : doubleHitVars v → Bool) :
    pairSameCount n ((equivValidSignBool v).symm b).1 =
      (Finset.univ.filter fun i : doubleHitVars v ↦ b i = true).card := by
  rw [pairSameCount_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, by
      have h1 : ((equivValidSignBool v).symm b).1 i = 1 := (Finset.mem_filter.mp hi).2
      dsimp [equivValidSignBool] at h1
      split_ifs at h1 with hm hb <;> simp at h1
      exact hm⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 : ((equivValidSignBool v).symm b).1 i = 1 := (Finset.mem_filter.mp hi).2
      dsimp [equivValidSignBool] at h1
      split_ifs at h1 with hm hb <;> simp at h1
      exact hb⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hb : b i = true := (Finset.mem_filter.mp hi).2
      simp [equivValidSignBool, i.2, hb]⟩, rfl⟩)

private theorem pairDiffCount_equivValidSignBool {n m : ℕ} (v : Fin m → Fin n)
    (b : doubleHitVars v → Bool) :
    pairDiffCount n ((equivValidSignBool v).symm b).1 =
      (Finset.univ.filter fun i : doubleHitVars v ↦ b i = false).card := by
  rw [pairDiffCount_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, by
      have h1 : ((equivValidSignBool v).symm b).1 i = -1 := (Finset.mem_filter.mp hi).2
      dsimp [equivValidSignBool] at h1
      split_ifs at h1 with hm hb; simp at h1
      exact hm⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 : ((equivValidSignBool v).symm b).1 i = -1 := (Finset.mem_filter.mp hi).2
      dsimp [equivValidSignBool] at h1
      split_ifs at h1 with hm hb; simp at h1
      exact Bool.eq_false_iff.mpr hb⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hb : b i = false := (Finset.mem_filter.mp hi).2
      simp [equivValidSignBool, i.2, hb]⟩, rfl⟩)

private theorem prod_bern_eq_pow_pairCounts {n m : ℕ} (v : Fin m → Fin n) (p : ℝ)
    (b : doubleHitVars v → Bool) :
    (∏ i : doubleHitVars v, (if b i then p else 1 - p)) =
      p ^ pairSameCount n ((equivValidSignBool v).symm b).1 *
        (1 - p) ^ pairDiffCount n ((equivValidSignBool v).symm b).1 := by
  rw [pairSameCount_equivValidSignBool, pairDiffCount_equivValidSignBool,
    ← Finset.prod_const, ← Finset.prod_const]
  have hsplit :
      (∏ i : doubleHitVars v, (if b i then p else 1 - p)) =
        (∏ i ∈ Finset.univ.filter (fun i : doubleHitVars v ↦ b i = true),
          (if b i then p else 1 - p)) *
        (∏ i ∈ Finset.univ.filter (fun i : doubleHitVars v ↦ b i = false),
          (if b i then p else 1 - p)) := by
    rw [← Finset.prod_union]
    · congr 1
      ext i
      cases b i <;> simp
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2
      cases h2
  rw [hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]

/-- Explicit finset of all valid sign assignments on `v` via `equivValidSignBool v`. -/
private def validSignFinset {n m : ℕ} (v : Fin m → Fin n) :
    Finset {σ : Fin n → ℤ // IsValidPair v σ} :=
  Finset.univ.map (equivValidSignBool v).symm.toEmbedding

private theorem mem_validSignFinset {n m : ℕ} {v : Fin m → Fin n}
    (σ : {σ : Fin n → ℤ // IsValidPair v σ}) :
    σ ∈ validSignFinset v :=
  Finset.mem_map.mpr ⟨equivValidSignBool v σ, Finset.mem_univ _,
    (equivValidSignBool v).symm_apply_apply σ⟩

/-- Conditional Hoeffding upper-tail bound for `pairSameCount` under any Bernoulli(`p`)
product fiber law on `v`. -/
private theorem validSign_upper_tail_le {n m : ℕ} (v : Fin m → Fin n)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) :
    (∑ σ ∈ (validSignFinset v).filter (fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
        p * ((doubleHitVars v).card : ℝ) + ε ≤ (pairSameCount n σ.1 : ℝ)),
      p ^ pairSameCount n σ.1 * (1 - p) ^ pairDiffCount n σ.1) ≤
      Real.exp (-2 * ε ^ 2 / ((doubleHitVars v).card : ℝ)) := by
  let e := equivValidSignBool v
  have hsum_eq :
      (∑ σ ∈ (validSignFinset v).filter (fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
          p * ((doubleHitVars v).card : ℝ) + ε ≤ (pairSameCount n σ.1 : ℝ)),
        p ^ pairSameCount n σ.1 * (1 - p) ^ pairDiffCount n σ.1) =
      ∑ b ∈ Finset.univ.filter (fun b : doubleHitVars v → Bool ↦
          ε ≤ ∑ i : doubleHitVars v, ((if b i then (1 : ℝ) else 0) - p)),
        ∏ i : doubleHitVars v, (if b i then p else 1 - p) := by
    rw [validSignFinset, Finset.filter_map, Finset.sum_map,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [Function.comp]
    rw [← prod_bern_eq_pow_pairCounts v p b]
    have hcnt :
        (pairSameCount n (e.symm b).1 : ℝ) - p * ((doubleHitVars v).card : ℝ) =
          ∑ i : doubleHitVars v, ((if b i then (1 : ℝ) else 0) - p) := by
      rw [pairSameCount_equivValidSignBool, Finset.card_filter, Nat.cast_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_comm]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hiff :
        p * ((doubleHitVars v).card : ℝ) + ε ≤ (pairSameCount n (e.symm b).1 : ℝ) ↔
          ε ≤ ∑ i : doubleHitVars v, ((if b i then (1 : ℝ) else 0) - p) := by
      constructor <;> intro h <;> linarith
    dsimp only [e] at hiff
    simp only [hiff]
    rfl
  rw [hsum_eq]
  simpa [Fintype.card_coe] using
    bernoulli_prod_upper_tail_le (ι := doubleHitVars v) hp0 hp1 hε

/-- Conditional Hoeffding lower-tail bound for `pairSameCount` under any Bernoulli(`p`)
product fiber law on `v`. -/
private theorem validSign_lower_tail_le {n m : ℕ} (v : Fin m → Fin n)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) :
    (∑ σ ∈ (validSignFinset v).filter (fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
        (pairSameCount n σ.1 : ℝ) ≤ p * ((doubleHitVars v).card : ℝ) - ε),
      p ^ pairSameCount n σ.1 * (1 - p) ^ pairDiffCount n σ.1) ≤
      Real.exp (-2 * ε ^ 2 / ((doubleHitVars v).card : ℝ)) := by
  let e := equivValidSignBool v
  have hsum_eq :
      (∑ σ ∈ (validSignFinset v).filter (fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
          (pairSameCount n σ.1 : ℝ) ≤ p * ((doubleHitVars v).card : ℝ) - ε),
        p ^ pairSameCount n σ.1 * (1 - p) ^ pairDiffCount n σ.1) =
      ∑ b ∈ Finset.univ.filter (fun b : doubleHitVars v → Bool ↦
          ∑ i : doubleHitVars v, ((if b i then (1 : ℝ) else 0) - p) ≤ -ε),
        ∏ i : doubleHitVars v, (if b i then p else 1 - p) := by
    rw [validSignFinset, Finset.filter_map, Finset.sum_map,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [Function.comp]
    rw [← prod_bern_eq_pow_pairCounts v p b]
    have hcnt :
        (pairSameCount n (e.symm b).1 : ℝ) - p * ((doubleHitVars v).card : ℝ) =
          ∑ i : doubleHitVars v, ((if b i then (1 : ℝ) else 0) - p) := by
      rw [pairSameCount_equivValidSignBool, Finset.card_filter, Nat.cast_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_comm]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hiff :
        (pairSameCount n (e.symm b).1 : ℝ) ≤ p * ((doubleHitVars v).card : ℝ) - ε ↔
          ∑ i : doubleHitVars v, ((if b i then (1 : ℝ) else 0) - p) ≤ -ε := by
      constructor <;> intro h <;> linarith
    dsimp only [e] at hiff
    simp only [hiff]
    rfl
  rw [hsum_eq]
  simpa [Fintype.card_coe] using
    bernoulli_prod_lower_tail_le (ι := doubleHitVars v) hp0 hp1 hε

/-- Finite-set union bound for nonnegative summands. -/
private theorem finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_union, Finset.sum_insert ha]
    by_cases hat : a ∈ t
    · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ hat)]
      linarith [hf a]
    · have ha_st : a ∉ s ∪ t := by simp [ha, hat]
      rw [Finset.sum_insert ha_st]
      linarith

/-- Distinct `(v, σ)` pairs index pairwise disjoint fiber finsets in `KFormula n m k`. -/
private theorem pairwise_disjoint_fiberOfPair {n m k : ℕ} (hk : 1 ≤ k)
    (s : Finset (Σ v : Fin m → Fin n, {σ : Fin n → ℤ // IsValidPair v σ}))
    [∀ p : Σ v : Fin m → Fin n, {σ : Fin n → ℤ // IsValidPair v σ},
      DecidablePred fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1] :
    (s : Set (Σ v : Fin m → Fin n, {σ : Fin n → ℤ // IsValidPair v σ})).Pairwise
      (Function.onFun Disjoint fun p ↦
        Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1) := by
  intro p₁ _ p₂ _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro φ h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fiberOfPair_iff] at h1 h2
  rcases p₁ with ⟨v₁, ⟨σ₁, hv₁⟩⟩
  rcases p₂ with ⟨v₂, ⟨σ₂, hv₂⟩⟩
  dsimp only at h1 h2
  obtain rfl : v₁ = v₂ := h1.1.symm.trans h2.1
  obtain rfl : σ₁ = σ₂ := h1.2.symm.trans h2.2
  exact hne rfl

/-- **Uniform-distribution Hoeffding deviation bound on $P(\phi)$**: for $1 \le k \le n$,
$\alpha \ge 0$, and $t_0 > 0$,
$\mathbf{P}_{\mathrm{unif}}(t_0 \le T(\phi) \land |P(\phi) - T(\phi)/2| \ge \alpha (T(\phi)/2))
  \le 2 \exp(-\alpha^2 t_0 / 2)$. -/
theorem unifDist_sameSignPair_dev_le {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α t₀ : ℝ} (hα : 0 ≤ α) (ht₀ : 0 < t₀) :
    (unifDist n m k).real {φ | t₀ ≤ (doubleHitVarCount hk φ : ℝ) ∧
        α * ((doubleHitVarCount hk φ : ℝ) / 2) ≤
          |(sameSignPairCount hk φ : ℝ) - (doubleHitVarCount hk φ : ℝ) / 2|} ≤
      2 * Real.exp (-α ^ 2 * t₀ / 2) := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E : Finset (KFormula n m k) :=
    Finset.univ.filter fun φ ↦ t₀ ≤ (doubleHitVarCount hk φ : ℝ) ∧
      α * ((doubleHitVarCount hk φ : ℝ) / 2) ≤
        |(sameSignPairCount hk φ : ℝ) - (doubleHitVarCount hk φ : ℝ) / 2|
  have hE_coe :
      (E : Set (KFormula n m k)) =
        {φ | t₀ ≤ (doubleHitVarCount hk φ : ℝ) ∧
          α * ((doubleHitVarCount hk φ : ℝ) / 2) ≤
            |(sameSignPairCount hk φ : ℝ) - (doubleHitVarCount hk φ : ℝ) / 2|} := by
    ext φ; simp [E]
  let V_good : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun v ↦ t₀ ≤ ((doubleHitVars v).card : ℝ)
  let S_fib (v : Fin m → Fin n) : Finset {σ : Fin n → ℤ // IsValidPair v σ} :=
    (validSignFinset v).filter fun σ ↦
      α * (((doubleHitVars v).card : ℝ) / 2) ≤
        |(pairSameCount n σ.1 : ℝ) - ((doubleHitVars v).card : ℝ) / 2|
  have hE_part :
      E = (V_good.sigma S_fib).biUnion fun p ↦
        Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1 := by
    ext φ
    simp only [E, V_good, S_fib, Finset.mem_filter, Finset.mem_univ, mem_validSignFinset, true_and,
      Finset.mem_biUnion, Finset.mem_sigma, mem_fiberOfPair_iff]
    constructor
    · rintro ⟨ht, hdev⟩
      refine ⟨⟨firstVarSeq hk φ, ⟨firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ),
        isValidPair_of_formula hk φ⟩⟩, ⟨?_, ?_⟩, rfl, rfl⟩
      · dsimp only
        rwa [card_doubleHitVars_eq]
      · dsimp only
        rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk φ]
    · rintro ⟨⟨v, ⟨σ, hval⟩⟩, ⟨ht, hdev⟩, hv_eq, hσ_eq⟩
      dsimp only at ht hdev hv_eq hσ_eq
      subst hv_eq
      subst hσ_eq
      refine ⟨?_, ?_⟩
      · rwa [card_doubleHitVars_eq] at ht
      · rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk φ] at hdev
  rw [← hE_coe, ← sum_measureReal_singleton, hE_part, Finset.sum_biUnion]
  · have hterm_fib :
        ∀ p ∈ V_good.sigma S_fib,
          (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1),
            (unifDist n m k).real {φ}) =
            ((n : ℝ) ^ m)⁻¹ *
              ((1 / 2 : ℝ) ^ pairSameCount n p.2.1 *
                (1 - (1 / 2 : ℝ)) ^ pairDiffCount n p.2.1) := by
      intro p _
      rw [sum_measureReal_singleton]
      have hcoe :
          ((Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1 :
            Finset (KFormula n m k)) : Set (KFormula n m k)) = fiberOfPair hk p.1 p.2.1 := by
        ext φ; simp
      rw [hcoe, unifDist_fiberOfPair_eq hk hkn p.2.2, pow_add]
      norm_num
    rw [Finset.sum_congr rfl hterm_fib, Finset.sum_sigma]
    simp_rw [← Finset.mul_sum]
    have hV_bound :
        ∀ v ∈ V_good,
          (∑ σ ∈ S_fib v,
            (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1) ≤
            2 * Real.exp (-α ^ 2 * t₀ / 2) := by
      intro v hv
      have htv : t₀ ≤ ((doubleHitVars v).card : ℝ) := (Finset.mem_filter.mp hv).2
      let ε := α * (((doubleHitVars v).card : ℝ) / 2)
      have hε : 0 ≤ ε := by positivity
      have hsub :
          S_fib v ⊆
            ((validSignFinset v).filter fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
              (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) + ε ≤ (pairSameCount n σ.1 : ℝ)) ∪
            ((validSignFinset v).filter fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
              (pairSameCount n σ.1 : ℝ) ≤ (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) - ε) := by
        intro σ hσ
        have hdev := (Finset.mem_filter.mp hσ).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases le_abs.mp hdev with hpos | hneg
        · exact Or.inl ⟨mem_validSignFinset σ, by dsimp [ε]; linarith⟩
        · exact Or.inr ⟨mem_validSignFinset σ, by dsimp [ε]; linarith⟩
      have hnn :
          ∀ σ : {σ : Fin n → ℤ // IsValidPair v σ},
            0 ≤ (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1 :=
        fun _ ↦ by positivity
      have h1 := validSign_upper_tail_le v (p := 1 / 2) (by norm_num) (by norm_num) hε
      have h2 := validSign_lower_tail_le v (p := 1 / 2) (by norm_num) (by norm_num) hε
      have hexp_le :
          Real.exp (-2 * ε ^ 2 / ((doubleHitVars v).card : ℝ)) ≤
            Real.exp (-α ^ 2 * t₀ / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hcard_pos : (0 : ℝ) < ((doubleHitVars v).card : ℝ) := lt_of_lt_of_le ht₀ htv
        have hid :
            -2 * ε ^ 2 / ((doubleHitVars v).card : ℝ) =
              -α ^ 2 * ((doubleHitVars v).card : ℝ) / 2 := by
          dsimp [ε]
          field_simp [hcard_pos.ne']
        rw [hid]
        nlinarith
      calc
        (∑ σ ∈ S_fib v,
            (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1)
            ≤ ∑ σ ∈
                ((validSignFinset v).filter fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
                  (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) + ε ≤ (pairSameCount n σ.1 : ℝ)) ∪
                ((validSignFinset v).filter fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
                  (pairSameCount n σ.1 : ℝ) ≤ (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) - ε),
              (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ ↦ hnn σ)
        _ ≤ (∑ σ ∈ (validSignFinset v).filter (fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
                (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) + ε ≤ (pairSameCount n σ.1 : ℝ)),
              (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1) +
            (∑ σ ∈ (validSignFinset v).filter (fun σ : {σ : Fin n → ℤ // IsValidPair v σ} ↦
                (pairSameCount n σ.1 : ℝ) ≤ (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) - ε),
              (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1) :=
              finset_sum_union_le _ _ hnn
        _ ≤ Real.exp (-2 * ε ^ 2 / ((doubleHitVars v).card : ℝ)) +
              Real.exp (-2 * ε ^ 2 / ((doubleHitVars v).card : ℝ)) := add_le_add h1 h2
        _ ≤ 2 * Real.exp (-α ^ 2 * t₀ / 2) := by linarith
    calc
      ((n : ℝ) ^ m)⁻¹ *
          ∑ v ∈ V_good, ∑ σ ∈ S_fib v,
            (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1
          ≤ ((n : ℝ) ^ m)⁻¹ * ∑ _v ∈ V_good, (2 * Real.exp (-α ^ 2 * t₀ / 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hV_bound) (by positivity)
      _ ≤ ((n : ℝ) ^ m)⁻¹ *
            ∑ _v ∈ (Finset.univ : Finset (Fin m → Fin n)), (2 * Real.exp (-α ^ 2 * t₀ / 2)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ by positivity))
              (by positivity)
      _ = 2 * Real.exp (-α ^ 2 * t₀ / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp [hn_pos.ne']
  · exact pairwise_disjoint_fiberOfPair hk _

/-- **Uniform-distribution one-sided Hoeffding upper-tail bound on $P(\phi)$** (used in
Theorem 3.1): for $1 \le k \le n$, $\alpha \ge 0$, and $t_0 > 0$,
$\mathbf{P}_{\mathrm{unif}}(t_0 \le T(\phi) \land (1/2) T(\phi) + \alpha T(\phi) \le P(\phi))
  \le \exp(-2\alpha^2 t_0)$. -/
theorem unifDist_sameSignPair_upper_tail_le {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α t₀ : ℝ} (hα : 0 ≤ α) (ht₀ : 0 < t₀) :
    (unifDist n m k).real {φ | t₀ ≤ (doubleHitVarCount hk φ : ℝ) ∧
        (1 / 2 : ℝ) * (doubleHitVarCount hk φ : ℝ) + α * (doubleHitVarCount hk φ : ℝ) ≤
          (sameSignPairCount hk φ : ℝ)} ≤
      Real.exp (-2 * α ^ 2 * t₀) := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E : Finset (KFormula n m k) :=
    Finset.univ.filter fun φ ↦ t₀ ≤ (doubleHitVarCount hk φ : ℝ) ∧
      (1 / 2 : ℝ) * (doubleHitVarCount hk φ : ℝ) + α * (doubleHitVarCount hk φ : ℝ) ≤
        (sameSignPairCount hk φ : ℝ)
  have hE_coe :
      (E : Set (KFormula n m k)) =
        {φ | t₀ ≤ (doubleHitVarCount hk φ : ℝ) ∧
          (1 / 2 : ℝ) * (doubleHitVarCount hk φ : ℝ) + α * (doubleHitVarCount hk φ : ℝ) ≤
            (sameSignPairCount hk φ : ℝ)} := by
    ext φ; simp [E]
  let V_good : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun v ↦ t₀ ≤ ((doubleHitVars v).card : ℝ)
  let S_fib (v : Fin m → Fin n) : Finset {σ : Fin n → ℤ // IsValidPair v σ} :=
    (validSignFinset v).filter fun σ ↦
      (1 / 2 : ℝ) * ((doubleHitVars v).card : ℝ) + α * ((doubleHitVars v).card : ℝ) ≤
        (pairSameCount n σ.1 : ℝ)
  have hE_part :
      E = (V_good.sigma S_fib).biUnion fun p ↦
        Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1 := by
    ext φ
    simp only [E, V_good, S_fib, Finset.mem_filter, Finset.mem_univ, mem_validSignFinset, true_and,
      Finset.mem_biUnion, Finset.mem_sigma, mem_fiberOfPair_iff]
    constructor
    · rintro ⟨ht, hdev⟩
      refine ⟨⟨firstVarSeq hk φ, ⟨firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ),
        isValidPair_of_formula hk φ⟩⟩, ⟨?_, ?_⟩, rfl, rfl⟩
      · dsimp only
        rwa [card_doubleHitVars_eq]
      · dsimp only
        rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk φ]
    · rintro ⟨⟨v, ⟨σ, hval⟩⟩, ⟨ht, hdev⟩, hv_eq, hσ_eq⟩
      dsimp only at ht hdev hv_eq hσ_eq
      subst hv_eq
      subst hσ_eq
      refine ⟨?_, ?_⟩
      · rwa [card_doubleHitVars_eq] at ht
      · rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk φ] at hdev
  rw [← hE_coe, ← sum_measureReal_singleton, hE_part, Finset.sum_biUnion]
  · have hterm_fib :
        ∀ p ∈ V_good.sigma S_fib,
          (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1),
            (unifDist n m k).real {φ}) =
            ((n : ℝ) ^ m)⁻¹ *
              ((1 / 2 : ℝ) ^ pairSameCount n p.2.1 *
                (1 - (1 / 2 : ℝ)) ^ pairDiffCount n p.2.1) := by
      intro p _
      rw [sum_measureReal_singleton]
      have hcoe :
          ((Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk p.1 p.2.1 :
            Finset (KFormula n m k)) : Set (KFormula n m k)) = fiberOfPair hk p.1 p.2.1 := by
        ext φ; simp
      rw [hcoe, unifDist_fiberOfPair_eq hk hkn p.2.2, pow_add]
      norm_num
    rw [Finset.sum_congr rfl hterm_fib, Finset.sum_sigma]
    simp_rw [← Finset.mul_sum]
    have hV_bound :
        ∀ v ∈ V_good,
          (∑ σ ∈ S_fib v,
            (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1) ≤
            Real.exp (-2 * α ^ 2 * t₀) := by
      intro v hv
      have htv : t₀ ≤ ((doubleHitVars v).card : ℝ) := (Finset.mem_filter.mp hv).2
      have h1 := validSign_upper_tail_le v (p := 1 / 2) (ε := α * ((doubleHitVars v).card : ℝ))
        (by norm_num) (by norm_num) (by positivity)
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hcard_pos : (0 : ℝ) < ((doubleHitVars v).card : ℝ) := lt_of_lt_of_le ht₀ htv
      have hid :
          -2 * (α * ((doubleHitVars v).card : ℝ)) ^ 2 / ((doubleHitVars v).card : ℝ) =
            -2 * α ^ 2 * ((doubleHitVars v).card : ℝ) := by
        field_simp [hcard_pos.ne']
      rw [hid]
      nlinarith [sq_nonneg α]
    calc
      ((n : ℝ) ^ m)⁻¹ *
          ∑ v ∈ V_good, ∑ σ ∈ S_fib v,
            (1 / 2 : ℝ) ^ pairSameCount n σ.1 * (1 - (1 / 2 : ℝ)) ^ pairDiffCount n σ.1
          ≤ ((n : ℝ) ^ m)⁻¹ * ∑ _v ∈ V_good, Real.exp (-2 * α ^ 2 * t₀) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hV_bound) (by positivity)
      _ ≤ ((n : ℝ) ^ m)⁻¹ *
            ∑ _v ∈ (Finset.univ : Finset (Fin m → Fin n)), Real.exp (-2 * α ^ 2 * t₀) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ Real.exp_nonneg _))
              (by positivity)
      _ = Real.exp (-2 * α ^ 2 * t₀) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp [hn_pos.ne']
  · exact pairwise_disjoint_fiberOfPair hk _

/-- **Planted-distribution Hoeffding lower-tail bound on $P(\phi)$** (used in
Theorem 3.1): for $2 \le k \le n$, $\alpha \ge 0$, and $t_0 > 0$,
$\mathbf{P}_{\mathrm{planted}}(t_0 \le T(\phi) \land
  P(\phi) \le (1/2 + 1/[2(2^k - 1)^2]) T(\phi) - \alpha T(\phi)) \le \exp(-2\alpha^2 t_0)$. -/
theorem plantedDist_sameSignPair_lower_tail_le {n m k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {α t₀ : ℝ} (hα : 0 ≤ α) (ht₀ : 0 < t₀) :
    (plantedDist n m k).real {φ | t₀ ≤ (doubleHitVarCount (by omega : 1 ≤ k) φ : ℝ) ∧
        (sameSignPairCount (by omega : 1 ≤ k) φ : ℝ) ≤
          (1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) *
            (doubleHitVarCount (by omega : 1 ≤ k) φ : ℝ) -
            α * (doubleHitVarCount (by omega : 1 ≤ k) φ : ℝ)} ≤
      Real.exp (-2 * α ^ 2 * t₀) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let _ := isProbabilityMeasure_plantedDist (m := m) hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let pk : ℝ := 1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)
  have h2k_ge : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hpk0 : 0 ≤ pk := by
    dsimp [pk]
    positivity
  have hpk1 : pk ≤ 1 := by
    dsimp [pk]
    have : 9 ≤ ((2 : ℝ) ^ k - 1) ^ 2 := by nlinarith
    have : 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2) ≤ 1 / 18 := by
      refine one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let E : Finset (KFormula n m k) :=
    Finset.univ.filter fun φ ↦ t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
      (sameSignPairCount hk1 φ : ℝ) ≤
        pk * (doubleHitVarCount hk1 φ : ℝ) - α * (doubleHitVarCount hk1 φ : ℝ)
  have hE_coe :
      (E : Set (KFormula n m k)) =
        {φ | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
          (sameSignPairCount hk1 φ : ℝ) ≤
            pk * (doubleHitVarCount hk1 φ : ℝ) - α * (doubleHitVarCount hk1 φ : ℝ)} := by
    ext φ; simp [E, pk]
  let V_good : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun v ↦ t₀ ≤ ((doubleHitVars v).card : ℝ)
  let S_fib (v : Fin m → Fin n) : Finset {σ : Fin n → ℤ // IsValidPair v σ} :=
    (validSignFinset v).filter fun σ ↦
      (pairSameCount n σ.1 : ℝ) ≤
        pk * ((doubleHitVars v).card : ℝ) - α * ((doubleHitVars v).card : ℝ)
  have hE_part :
      E = (V_good.sigma S_fib).biUnion fun p ↦
        Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1 := by
    ext φ
    simp only [E, V_good, S_fib, Finset.mem_filter, Finset.mem_univ, mem_validSignFinset, true_and,
      Finset.mem_biUnion, Finset.mem_sigma, mem_fiberOfPair_iff]
    constructor
    · rintro ⟨ht, hdev⟩
      refine ⟨⟨firstVarSeq hk1 φ, ⟨firstTwoSign (firstVarSeq hk1 φ) (firstPolSeq hk1 φ),
        isValidPair_of_formula hk1 φ⟩⟩, ⟨?_, ?_⟩, rfl, rfl⟩
      · dsimp only
        rwa [card_doubleHitVars_eq]
      · dsimp only
        rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk1 φ]
    · rintro ⟨⟨v, ⟨σ, hval⟩⟩, ⟨ht, hdev⟩, hv_eq, hσ_eq⟩
      dsimp only at ht hdev hv_eq hσ_eq
      subst hv_eq
      subst hσ_eq
      refine ⟨?_, ?_⟩
      · rwa [card_doubleHitVars_eq] at ht
      · rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk1 φ] at hdev
  rw [← hE_coe, ← sum_measureReal_singleton, hE_part, Finset.sum_biUnion]
  · have hterm_fib :
        ∀ p ∈ V_good.sigma S_fib,
          (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1),
            (plantedDist n m k).real {φ}) =
            ((n : ℝ) ^ m)⁻¹ *
              (pk ^ pairSameCount n p.2.1 * (1 - pk) ^ pairDiffCount n p.2.1) := by
      intro p _
      rw [sum_measureReal_singleton]
      have hcoe :
          ((Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1 :
            Finset (KFormula n m k)) : Set (KFormula n m k)) = fiberOfPair hk1 p.1 p.2.1 := by
        ext φ; simp
      rw [hcoe, plantedDist_fiberOfPair_eq hk1 hkn p.2.2]
      dsimp [pk]
      have hsub : 1 - (1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) =
          1 / 2 - 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2) := by ring
      rw [hsub]
      ring
    rw [Finset.sum_congr rfl hterm_fib, Finset.sum_sigma]
    simp_rw [← Finset.mul_sum]
    have hV_bound :
        ∀ v ∈ V_good,
          (∑ σ ∈ S_fib v, pk ^ pairSameCount n σ.1 * (1 - pk) ^ pairDiffCount n σ.1) ≤
            Real.exp (-2 * α ^ 2 * t₀) := by
      intro v hv
      have htv : t₀ ≤ ((doubleHitVars v).card : ℝ) := (Finset.mem_filter.mp hv).2
      have h1 := validSign_lower_tail_le v (ε := α * ((doubleHitVars v).card : ℝ))
        hpk0 hpk1 (by positivity)
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hcard_pos : (0 : ℝ) < ((doubleHitVars v).card : ℝ) := lt_of_lt_of_le ht₀ htv
      have hid :
          -2 * (α * ((doubleHitVars v).card : ℝ)) ^ 2 / ((doubleHitVars v).card : ℝ) =
            -2 * α ^ 2 * ((doubleHitVars v).card : ℝ) := by field_simp [hcard_pos.ne']
      rw [hid]; nlinarith [sq_nonneg α]
    calc
      ((n : ℝ) ^ m)⁻¹ *
          ∑ v ∈ V_good, ∑ σ ∈ S_fib v,
            pk ^ pairSameCount n σ.1 * (1 - pk) ^ pairDiffCount n σ.1
          ≤ ((n : ℝ) ^ m)⁻¹ * ∑ _v ∈ V_good, Real.exp (-2 * α ^ 2 * t₀) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hV_bound) (by positivity)
      _ ≤ ((n : ℝ) ^ m)⁻¹ *
            ∑ _v ∈ (Finset.univ : Finset (Fin m → Fin n)), Real.exp (-2 * α ^ 2 * t₀) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun _ _ _ ↦ Real.exp_nonneg _)) (by positivity)
      _ = Real.exp (-2 * α ^ 2 * t₀) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]; field_simp [hn_pos.ne']
  · exact pairwise_disjoint_fiberOfPair hk1 _

end ConditionalHoeffding

/-! ### Lemmas 2.3 and 2.2: Divergence of $Z(\phi)$ from $\mathbb{E}[Z]$ -/

section CountDivergence

/-- Analytic imbalance decay lemma (Appendix A, lines 699–701): for every $k \ge 2$, there exist
constants $\alpha_k \in (0, 1)$ and $\gamma_k > 0$ such that for all $P, D \in \mathbb{N}$ with
$T = P + D > 0$ and $|P - T/2| \le \alpha_k (T/2)$,
$(1 + \mathrm{pairBias}(k))^P (1 - \mathrm{pairBias}(k))^D \le \exp(-\gamma_k T / 2)$. -/
private theorem exists_imbalance_decay_constants {k : ℕ} (hk : 2 ≤ k) :
    ∃ α > 0, α < 1 ∧ ∃ γ > 0, ∀ (P D : ℕ),
      let T : ℝ := (P : ℝ) + (D : ℝ)
      0 < T → |(P : ℝ) - T / 2| ≤ α * (T / 2) →
        (1 + pairBias k) ^ P * (1 - pairBias k) ^ D ≤ Real.exp (-γ * T / 2) := by
  have hk1 : 1 ≤ k := by omega
  have ht_pos : 0 < pairBias k := pairBias_pos hk1
  have ht_lt1 : pairBias k < 1 := pairBias_lt_one hk
  let f : ℝ → ℝ := fun a ↦ (1 + pairBias k) ^ (1 + a) * (1 - pairBias k) ^ (1 - a)
  have hf_cont : Continuous f := by
    refine Continuous.mul
      (Continuous.rpow continuous_const (continuous_const.add continuous_id)
        (fun _ ↦ Or.inl (by linarith)))
      (Continuous.rpow continuous_const (continuous_const.sub continuous_id)
        (fun _ ↦ Or.inl (by linarith)))
  have hf0 : f 0 = 1 - (pairBias k) ^ 2 := by
    dsimp [f]; simp only [add_zero, sub_zero, Real.rpow_one]; ring
  have hlt : f 0 < 1 - (pairBias k) ^ 2 / 2 := by rw [hf0]; nlinarith
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt
      ((1 - (pairBias k) ^ 2 / 2) - f 0) (by linarith)
  let α : ℝ := min (δ / 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (by linarith) (by norm_num)
  have hα_lt1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbase_pos : 0 < 1 - (pairBias k) ^ 2 / 2 := by nlinarith
  have hbase_lt1 : 1 - (pairBias k) ^ 2 / 2 < 1 := by nlinarith
  let γ : ℝ := -Real.log (1 - (pairBias k) ^ 2 / 2)
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg hbase_pos hbase_lt1)
  refine ⟨α, hα_pos, hα_lt1, γ, hγ_pos, fun P D ↦ ?_⟩
  intro T hT hdev
  let a : ℝ := ((P : ℝ) - (D : ℝ)) / T
  have ha_abs : |a| ≤ α := by
    dsimp [a, T] at hdev ⊢
    rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
    have hdiff : (P : ℝ) - (D : ℝ) = 2 * ((P : ℝ) - ((P : ℝ) + (D : ℝ)) / 2) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ha_dist : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero]; exact ha_abs.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hfa_le : f a ≤ 1 - (pairBias k) ^ 2 / 2 := by
    have hdist := hδ_ball ha_dist; rw [Real.dist_eq] at hdist
    linarith [(le_abs_self _).trans hdist.le]
  have hT_ne : (P : ℝ) + (D : ℝ) ≠ 0 := hT.ne'
  have hP_eq : (P : ℝ) = (1 + a) * (T / 2) := by dsimp [a, T]; field_simp [hT_ne]; ring
  have hD_eq : (D : ℝ) = (1 - a) * (T / 2) := by dsimp [a, T]; field_simp [hT_ne]; ring
  have hpow_rewrite :
      (1 + pairBias k) ^ P * (1 - pairBias k) ^ D = f a ^ (T / 2) := by
    rw [← Real.rpow_natCast (1 + pairBias k) P, ← Real.rpow_natCast (1 - pairBias k) D,
      hP_eq, hD_eq, Real.rpow_mul (by linarith), Real.rpow_mul (by linarith),
      ← Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)]
  rw [hpow_rewrite]
  calc
    f a ^ (T / 2) ≤ (1 - (pairBias k) ^ 2 / 2) ^ (T / 2) :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith) _)) hfa_le (by linarith)
    _ = Real.exp (-γ * T / 2) := by
      rw [Real.rpow_def_of_pos hbase_pos]; congr 1; dsimp [γ]; ring

/-- Master conditional-expectation + Markov divergence inequality (Appendix A, lines 710–746):
if `t₀ > 0`, `α > 0`, `γ > 0`, and `(1 + pairBias k)^P (1 - pairBias k)^D ≤ exp(-γ T / 2)`
whenever `t₀ ≤ T` and `|P - T/2| ≤ α (T/2)`, then
$\mathbf{P}_{\mathrm{unif}}(Z \ge e^{-\gamma t_0 / 4} \mathbb{E}_{\mathrm{unif}}[Z]) \le
  e^{-\gamma t_0 / 4} + \mathbf{P}_{\mathrm{unif}}(T < t_0) + 2 e^{-\alpha^2 t_0 / 2}$. -/
private theorem divergence_of_good_event_params {n m k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {t₀ α γ : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) (hγ : 0 < γ)
    (hdecay : ∀ (P D : ℕ),
      let T : ℝ := (P : ℝ) + (D : ℝ)
      0 < T → |(P : ℝ) - T / 2| ≤ α * (T / 2) →
        (1 + pairBias k) ^ P * (1 - pairBias k) ^ D ≤ Real.exp (-γ * T / 2)) :
    (unifDist n m k).real
        {φ | Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k ≤ (φ.satCount : ℝ)} ≤
      Real.exp (-γ * t₀ / 4) +
        (unifDist n m k).real {φ | (doubleHitVarCount (by omega : 1 ≤ k) φ : ℝ) < t₀} +
        2 * Real.exp (-α ^ 2 * t₀ / 2) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hEpos := expectedSatCountUnif_pos n m hk1
  let B : Finset (KFormula n m k) :=
    Finset.univ.filter fun φ ↦ t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
      |(sameSignPairCount hk1 φ : ℝ) - (doubleHitVarCount hk1 φ : ℝ) / 2| ≤
        α * ((doubleHitVarCount hk1 φ : ℝ) / 2)
  let V_good : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun v ↦ t₀ ≤ ((doubleHitVars v).card : ℝ)
  let S_good (v : Fin m → Fin n) : Finset {σ : Fin n → ℤ // IsValidPair v σ} :=
    (validSignFinset v).filter fun σ ↦
      |(pairSameCount n σ.1 : ℝ) - ((doubleHitVars v).card : ℝ) / 2| ≤
        α * (((doubleHitVars v).card : ℝ) / 2)
  have hB_part :
      B = (V_good.sigma S_good).biUnion fun p ↦
        Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1 := by
    ext φ
    simp only [B, V_good, S_good, Finset.mem_filter, Finset.mem_univ, mem_validSignFinset,
      true_and, Finset.mem_biUnion, Finset.mem_sigma, mem_fiberOfPair_iff]
    constructor
    · rintro ⟨ht, hdev⟩
      refine ⟨⟨firstVarSeq hk1 φ, ⟨firstTwoSign (firstVarSeq hk1 φ) (firstPolSeq hk1 φ),
        isValidPair_of_formula hk1 φ⟩⟩, ⟨?_, ?_⟩, rfl, rfl⟩
      · dsimp only
        rwa [card_doubleHitVars_eq]
      · dsimp only
        rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk1 φ]
    · rintro ⟨⟨v, ⟨σ, hval⟩⟩, ⟨ht, hdev⟩, hv_eq, hσ_eq⟩
      dsimp only at ht hdev hv_eq hσ_eq
      subst hv_eq
      subst hσ_eq
      refine ⟨?_, ?_⟩
      · rwa [card_doubleHitVars_eq] at ht
      · rwa [card_doubleHitVars_eq, pairSameCount_firstTwoSign_eq hk1 φ] at hdev
  have hsum_B :
      (∑ φ ∈ B, (unifDist n m k).real {φ} * (φ.satCount : ℝ)) ≤
        Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k := by
    rw [hB_part, Finset.sum_biUnion]
    · have hfib_bound :
          ∀ p ∈ V_good.sigma S_good,
            (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1),
              (unifDist n m k).real {φ} * (φ.satCount : ℝ)) ≤
              (unifDist n m k).real (fiberOfPair hk1 p.1 p.2.1) *
                (Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k) := by
        intro p hp
        rw [Finset.mem_sigma] at hp
        have htv : t₀ ≤ ((doubleHitVars p.1).card : ℝ) := (Finset.mem_filter.mp hp.1).2
        have hdev :
            |(pairSameCount n p.2.1 : ℝ) - ((doubleHitVars p.1).card : ℝ) / 2| ≤
              α * (((doubleHitVars p.1).card : ℝ) / 2) :=
          (Finset.mem_filter.mp hp.2).2
        have hT_eq :
            (pairSameCount n p.2.1 : ℝ) + (pairDiffCount n p.2.1 : ℝ) =
              ((doubleHitVars p.1).card : ℝ) := by
          have hnat :
              pairSameCount n p.2.1 + pairDiffCount n p.2.1 = (doubleHitVars p.1).card := by
            rw [pairSameCount_def, pairDiffCount_def, doubleHitVars,
              ← Finset.card_union_of_disjoint]
            · congr 1
              ext i
              have hvi := p.2.2 i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hg : 2 ≤ (firstVarFiber p.1 i).card
              · simp only [hg, ↓reduceIte] at hvi ⊢
                rcases hvi with h1 | hm1
                · simp [h1]
                · simp [hm1]
              · simp only [hg, ↓reduceIte] at hvi ⊢
                simp [hvi]
            · rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
          exact_mod_cast hnat
        have hT_pos : 0 < (pairSameCount n p.2.1 : ℝ) + (pairDiffCount n p.2.1 : ℝ) := by
          linarith
        have hdev' :
            |(pairSameCount n p.2.1 : ℝ) -
                ((pairSameCount n p.2.1 : ℝ) + (pairDiffCount n p.2.1 : ℝ)) / 2| ≤
              α * (((pairSameCount n p.2.1 : ℝ) + (pairDiffCount n p.2.1 : ℝ)) / 2) := by
          rwa [hT_eq]
        have hd := hdecay (pairSameCount n p.2.1) (pairDiffCount n p.2.1) hT_pos hdev'
        change
          (1 + pairBias k) ^ pairSameCount n p.2.1 * (1 - pairBias k) ^ pairDiffCount n p.2.1 ≤
            Real.exp (-γ * ((pairSameCount n p.2.1 : ℝ) + (pairDiffCount n p.2.1 : ℝ)) / 2) at hd
        rw [hT_eq] at hd
        have hexp_mon :
            Real.exp (-γ * ((doubleHitVars p.1).card : ℝ) / 2) ≤
              Real.exp (-γ * t₀ / 2) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
        have hfilt_fib :
            (Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1) =
              Finset.univ.filter fun φ : KFormula n m k ↦
                firstVarSeq hk1 φ = p.1 ∧ firstTwoSign p.1 (firstPolSeq hk1 φ) = p.2.1 := by
          ext φ; simp [mem_fiberOfPair_iff]
        rw [hfilt_fib, sum_unifDist_mul_satCount_fiberOfPair hk1 hkn p.2.2]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        calc
          expectedSatCountUnif n m k * (1 + pairBias k) ^ pairSameCount n p.2.1 *
              (1 - pairBias k) ^ pairDiffCount n p.2.1
              = expectedSatCountUnif n m k *
                  ((1 + pairBias k) ^ pairSameCount n p.2.1 *
                    (1 - pairBias k) ^ pairDiffCount n p.2.1) := by ring
          _ ≤ expectedSatCountUnif n m k *
                Real.exp (-γ * ((doubleHitVars p.1).card : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hd hEpos.le
          _ ≤ Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k := by
              nlinarith [Real.exp_pos (-γ * ((doubleHitVars p.1).card : ℝ) / 2)]
      calc
        (∑ p ∈ V_good.sigma S_good,
            ∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦ φ ∈ fiberOfPair hk1 p.1 p.2.1),
              (unifDist n m k).real {φ} * (φ.satCount : ℝ))
            ≤ ∑ p ∈ V_good.sigma S_good,
                (unifDist n m k).real (fiberOfPair hk1 p.1 p.2.1) *
                  (Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k) :=
              Finset.sum_le_sum hfib_bound
        _ = (∑ p ∈ V_good.sigma S_good,
              (unifDist n m k).real (fiberOfPair hk1 p.1 p.2.1)) *
              (Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k) := by
              rw [Finset.sum_mul]
        _ = (∑ φ ∈ B, (unifDist n m k).real {φ}) *
              (Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k) := by
              congr 1
              rw [hB_part, Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [sum_measureReal_singleton]
                congr 1
                ext φ; simp
              · intro p₁ _ p₂ _ hne
                simp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro φ h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  mem_fiberOfPair_iff] at h1 h2
                rcases p₁ with ⟨v₁, ⟨σ₁, hv₁⟩⟩
                rcases p₂ with ⟨v₂, ⟨σ₂, hv₂⟩⟩
                dsimp only at h1 h2
                obtain rfl : v₁ = v₂ := h1.1.symm.trans h2.1
                obtain rfl : σ₁ = σ₂ := h1.2.symm.trans h2.2
                exact hne rfl
        _ ≤ 1 * (Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [sum_measureReal_singleton]
              exact (measureReal_mono (Set.subset_univ _)).trans_eq
                (probReal_univ (μ := unifDist n m k))
        _ = Real.exp (-γ * t₀ / 2) * expectedSatCountUnif n m k := one_mul _
    · exact pairwise_disjoint_fiberOfPair hk1 _
  let E_sat : Finset (KFormula n m k) :=
    Finset.univ.filter fun φ ↦
      Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k ≤ (φ.satCount : ℝ)
  have hEsat_coe :
      (E_sat : Set (KFormula n m k)) =
        {φ | Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k ≤ (φ.satCount : ℝ)} := by
    ext φ; simp [E_sat]
  have hmarkov_B :
      (∑ φ ∈ E_sat ∩ B, (unifDist n m k).real {φ}) ≤ Real.exp (-γ * t₀ / 4) := by
    have hthresh_pos : 0 < Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k := by positivity
    have h1 :
        (Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k) *
          (∑ φ ∈ E_sat ∩ B, (unifDist n m k).real {φ}) ≤
          ∑ φ ∈ B, (unifDist n m k).real {φ} * (φ.satCount : ℝ) := by
      rw [Finset.mul_sum]
      calc
        (∑ φ ∈ E_sat ∩ B,
            (Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k) *
              (unifDist n m k).real {φ})
            ≤ ∑ φ ∈ E_sat ∩ B, (unifDist n m k).real {φ} * (φ.satCount : ℝ) := by
              refine Finset.sum_le_sum fun φ hφ ↦ ?_
              have hφE : Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k ≤ (φ.satCount : ℝ) :=
                (Finset.mem_filter.mp (Finset.mem_inter.mp hφ).1).2
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hφE measureReal_nonneg
        _ ≤ ∑ φ ∈ B, (unifDist n m k).real {φ} * (φ.satCount : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                (fun φ _ _ ↦ by positivity)
    have h2 :
        (Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k) *
          (∑ φ ∈ E_sat ∩ B, (unifDist n m k).real {φ}) ≤
          (Real.exp (-γ * t₀ / 4) * expectedSatCountUnif n m k) *
            Real.exp (-γ * t₀ / 4) := by
      refine h1.trans (hsum_B.trans_eq ?_)
      have hexp_split :
          Real.exp (-γ * t₀ / 2) = Real.exp (-γ * t₀ / 4) * Real.exp (-γ * t₀ / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split]
      ring
    exact le_of_mul_le_mul_left h2 hthresh_pos
  have hBc_bound :
      (∑ φ ∈ Finset.univ \ B, (unifDist n m k).real {φ}) ≤
        (unifDist n m k).real {φ | (doubleHitVarCount hk1 φ : ℝ) < t₀} +
          2 * Real.exp (-α ^ 2 * t₀ / 2) := by
    let E₁ : Finset (KFormula n m k) :=
      Finset.univ.filter fun φ ↦ (doubleHitVarCount hk1 φ : ℝ) < t₀
    let E₂ : Finset (KFormula n m k) :=
      Finset.univ.filter fun φ ↦ t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
        α * ((doubleHitVarCount hk1 φ : ℝ) / 2) ≤
          |(sameSignPairCount hk1 φ : ℝ) - (doubleHitVarCount hk1 φ : ℝ) / 2|
    have hsub : Finset.univ \ B ⊆ E₁ ∪ E₂ := by
      intro φ hφ
      have hnotB : ¬ (t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
          |(sameSignPairCount hk1 φ : ℝ) - (doubleHitVarCount hk1 φ : ℝ) / 2| ≤
            α * ((doubleHitVarCount hk1 φ : ℝ) / 2)) := by
        simpa [B] using (Finset.mem_sdiff.mp hφ).2
      rw [Finset.mem_union]
      by_cases ht : t₀ ≤ (doubleHitVarCount hk1 φ : ℝ)
      · right
        simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ht, le_of_not_ge fun hle ↦ hnotB ⟨ht, hle⟩⟩
      · left
        simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_not_ge ht
    have hE1_coe :
        (E₁ : Set (KFormula n m k)) = {φ | (doubleHitVarCount hk1 φ : ℝ) < t₀} := by
      ext φ; simp [E₁]
    have hE2_coe :
        (E₂ : Set (KFormula n m k)) =
          {φ | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
            α * ((doubleHitVarCount hk1 φ : ℝ) / 2) ≤
              |(sameSignPairCount hk1 φ : ℝ) - (doubleHitVarCount hk1 φ : ℝ) / 2|} := by
      ext φ; simp [E₂]
    calc
      (∑ φ ∈ Finset.univ \ B, (unifDist n m k).real {φ})
          ≤ ∑ φ ∈ E₁ ∪ E₂, (unifDist n m k).real {φ} :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ measureReal_nonneg)
      _ ≤ (∑ φ ∈ E₁, (unifDist n m k).real {φ}) +
            (∑ φ ∈ E₂, (unifDist n m k).real {φ}) :=
            finset_sum_union_le E₁ E₂ (fun _ ↦ measureReal_nonneg)
      _ ≤ (unifDist n m k).real {φ | (doubleHitVarCount hk1 φ : ℝ) < t₀} +
            2 * Real.exp (-α ^ 2 * t₀ / 2) := by
            rw [sum_measureReal_singleton, sum_measureReal_singleton, hE1_coe, hE2_coe]
            exact add_le_add (le_refl _)
              (unifDist_sameSignPair_dev_le (m := m) hk1 hkn hα.le ht₀)
  rw [← hEsat_coe, ← sum_measureReal_singleton]
  have hEsat_sub : E_sat ⊆ (E_sat ∩ B) ∪ (Finset.univ \ B) := by
    intro φ hφ
    by_cases hB : φ ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hφ, hB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩)
  have hEsat_le :
      (∑ φ ∈ E_sat, (unifDist n m k).real {φ}) ≤
        (∑ φ ∈ E_sat ∩ B, (unifDist n m k).real {φ}) +
          (∑ φ ∈ Finset.univ \ B, (unifDist n m k).real {φ}) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hEsat_sub (fun _ _ _ ↦ measureReal_nonneg)).trans
      (finset_sum_union_le _ _ (fun _ ↦ measureReal_nonneg))
  linarith

/-- **Divergence of $Z$ from $\mathbb{E}_{\mathrm{unif}}[Z]$ in the linear regime**
(Lemma 2.3): for all $k \ge 2$ and $\Delta > 0$, there exists a constant
$c_{k,\Delta} > 0$ such that for all $\eta > 0$, for all sufficiently large $n$ and
$m \ge \Delta n$,
$\mathbf{P}_{\mathrm{unif}}(Z(\phi) \ge e^{-c_{k,\Delta} n} \mathbb{E}_{\mathrm{unif}}[Z])
  \le \eta$. -/
theorem satCount_divergence_linear_regime {k : ℕ} (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ c > 0, ∀ {η : ℝ}, 0 < η → ∃ N : ℕ, ∀ {n m : ℕ}, N ≤ n →
      Δ * (n : ℝ) ≤ (m : ℝ) →
        (unifDist n m k).real
            {φ | Real.exp (-c * (n : ℝ)) * expectedSatCountUnif n m k ≤ (φ.satCount : ℝ)} ≤
          η := by
  obtain ⟨ε, hε, r, hr, hpair⟩ := pair_linear_regime hΔ
  obtain ⟨α, hα, _, γ, hγ, hdecay⟩ := exists_imbalance_decay_constants hk
  let c : ℝ := γ * ε / 4
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun {η} hη ↦ ?_⟩
  let N₀ : ℕ := max k (max (Nat.ceil (3 * r / η) + 1)
    (max (Nat.ceil (Real.log (3 / η) / c) + 1)
      (Nat.ceil (Real.log (6 / η) / (α ^ 2 * ε / 2)) + 1)))
  refine ⟨N₀, fun {n m} hn hmn ↦ ?_⟩
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht₀ : 0 < ε * (n : ℝ) := by positivity
  have hmaster := divergence_of_good_event_params (m := m) hk hkn ht₀ hα hγ hdecay
  have hexp_eq1 : -γ * (ε * (n : ℝ)) / 4 = -c * (n : ℝ) := by
    dsimp [c]
    ring
  rw [hexp_eq1] at hmaster
  have hb1 : Real.exp (-c * (n : ℝ)) ≤ η / 3 := by
    have hn1 : Real.log (3 / η) / c ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.log (3 / η) / c) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (Nat.le_succ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
      exact (Nat.le_ceil _).trans this
    have hlog : Real.log (3 / η) ≤ c * (n : ℝ) := by
      have hmul := (div_le_iff₀ hc).mp hn1
      linarith
    have hle : 3 / η ≤ Real.exp (c * (n : ℝ)) := by
      calc
        3 / η = Real.exp (Real.log (3 / η)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (c * (n : ℝ)) := Real.exp_le_exp.mpr hlog
    have hneg1 : -c * (n : ℝ) = -(c * (n : ℝ)) := by ring
    rw [hneg1, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hle
  have hb2 : r / (n : ℝ) ≤ η / 3 := by
    have hn2 : 3 * r / η ≤ (n : ℝ) := by
      have : (Nat.ceil (3 * r / η) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (Nat.le_succ _)
          (le_trans (le_max_left _ _) (le_max_right _ _))) hn
      exact (Nat.le_ceil _).trans this
    rw [div_le_iff₀ hn_pos] at *
    rw [div_le_iff₀ hη] at hn2
    linarith
  have hb3 : 2 * Real.exp (-α ^ 2 * (ε * (n : ℝ)) / 2) ≤ η / 3 := by
    have hc2 : 0 < α ^ 2 * ε / 2 := by positivity
    have hn3 : Real.log (6 / η) / (α ^ 2 * ε / 2) ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.log (6 / η) / (α ^ 2 * ε / 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (Nat.le_succ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
      exact (Nat.le_ceil _).trans this
    have hlog : Real.log (6 / η) ≤ (α ^ 2 * ε / 2) * (n : ℝ) := by
      have hmul := (div_le_iff₀ hc2).mp hn3
      linarith
    have hle : 6 / η ≤ Real.exp ((α ^ 2 * ε / 2) * (n : ℝ)) := by
      calc
        6 / η = Real.exp (Real.log (6 / η)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((α ^ 2 * ε / 2) * (n : ℝ)) := Real.exp_le_exp.mpr hlog
    have hrew : -α ^ 2 * (ε * (n : ℝ)) / 2 = -((α ^ 2 * ε / 2) * (n : ℝ)) := by ring
    rw [hrew, Real.exp_neg]
    have hinv : (Real.exp ((α ^ 2 * ε / 2) * (n : ℝ)))⁻¹ ≤ η / 6 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact hle
    linarith
  have hp_lin := hpair (by omega) hkn hmn
  linarith

/-- **Divergence of $Z$ from $\mathbb{E}_{\mathrm{unif}}[Z]$ in the square-root regime**
(Lemma 2.2): there exists an absolute constant $C_0 > 0$ (specifically $C_0 = 580$) such that
for every $k \ge 2$, there exists $\gamma_k > 0$ such that for all sufficiently large $C$,
$n \ge \max(k, 12 C^2)$, and $m \ge C \sqrt{n}$,
$\mathbf{P}_{\mathrm{unif}}(Z(\phi) \ge e^{-\gamma_k C^2 / C_0} \mathbb{E}_{\mathrm{unif}}[Z])
  \le C_0 / C^2$. -/
theorem satCount_divergence_sqrt_regime :
    ∃ C₀ > 0, ∀ {k : ℕ}, 2 ≤ k → ∃ γ > 0, ∃ C_min > 0, ∀ {n m : ℕ} {C : ℝ},
      C_min ≤ C → k ≤ n → 12 * C ^ 2 ≤ (n : ℝ) → C * Real.sqrt (n : ℝ) ≤ (m : ℝ) →
        (unifDist n m k).real
            {φ | Real.exp (-γ * C ^ 2 / C₀) * expectedSatCountUnif n m k ≤ (φ.satCount : ℝ)} ≤
          C₀ / C ^ 2 := by
  let C₀ : ℝ := 580
  have hC₀ : 0 < C₀ := by norm_num
  refine ⟨C₀, hC₀, fun {k} hk ↦ ?_⟩
  obtain ⟨α, hα, _, γ₀, hγ₀, hdecay⟩ := exists_imbalance_decay_constants hk
  let γ : ℝ := γ₀ * C₀ / 16
  have hγ : 0 < γ := by positivity
  let r₁ : ℝ := γ₀ / 16
  let r₂ : ℝ := α ^ 2 / 8
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  let C_min : ℝ := max 1 (max (1 / r₁) (2 / r₂))
  have hC_min : 0 < C_min := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨γ, hγ, C_min, hC_min, fun {n m C} hC hkn hn hm ↦ ?_⟩
  have hC_pos : 0 < C := lt_of_lt_of_le hC_min hC
  have ht₀ : 0 < C ^ 2 / 4 := by positivity
  have hmaster := divergence_of_good_event_params (m := m) hk hkn ht₀ hα hγ₀ hdecay
  have hexp_eq1 : -γ₀ * (C ^ 2 / 4) / 4 = -γ * C ^ 2 / C₀ := by
    dsimp [γ, C₀]
    ring
  rw [hexp_eq1] at hmaster
  have hquad_exp : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 ≤ Real.exp x := by
    intro x hx
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one] at hsum
    linarith
  have hlin1 : 1 ≤ r₁ * C := by
    have h1 : 1 / r₁ ≤ C := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hC
    have hmul := (div_le_iff₀ hr₁).mp h1
    linarith [show C * r₁ = r₁ * C by ring]
  have hlin2 : 2 ≤ r₂ * C := by
    have h2 : 2 / r₂ ≤ C := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hC
    have hmul := (div_le_iff₀ hr₂).mp h2
    linarith [show C * r₂ = r₂ * C by ring]
  have hb1 : Real.exp (-γ * C ^ 2 / C₀) ≤ 2 / C ^ 2 := by
    have harg : -γ * C ^ 2 / C₀ = -(r₁ * C ^ 2) := by
      dsimp [γ, C₀, r₁]
      ring
    rw [harg, Real.exp_neg]
    have hlin' : C ^ 2 / 2 ≤ Real.exp (r₁ * C ^ 2) := by
      have hsq_ge : 1 ≤ (r₁ * C) ^ 2 := by nlinarith
      calc
        C ^ 2 / 2 = 1 * (C ^ 2 / 2) := (one_mul _).symm
        _ ≤ (r₁ * C) ^ 2 * (C ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hsq_ge (by positivity)
        _ = (r₁ * C ^ 2) ^ 2 / 2 := by ring
        _ ≤ Real.exp (r₁ * C ^ 2) := hquad_exp (r₁ * C ^ 2) (by positivity)
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hlin'
  have hb2 : 2 * Real.exp (-α ^ 2 * (C ^ 2 / 4) / 2) ≤ 2 / C ^ 2 := by
    have harg : -α ^ 2 * (C ^ 2 / 4) / 2 = -(r₂ * C ^ 2) := by
      dsimp [r₂]
      ring
    rw [harg, Real.exp_neg]
    have hlin' : C ^ 2 ≤ Real.exp (r₂ * C ^ 2) := by
      have hsq_ge : 2 ≤ (r₂ * C) ^ 2 := by nlinarith
      calc
        C ^ 2 = 2 * (C ^ 2 / 2) := by ring
        _ ≤ (r₂ * C) ^ 2 * (C ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hsq_ge (by positivity)
        _ = (r₂ * C ^ 2) ^ 2 / 2 := by ring
        _ ≤ Real.exp (r₂ * C ^ 2) := hquad_exp (r₂ * C ^ 2) (by positivity)
    have hinv : (Real.exp (r₂ * C ^ 2))⁻¹ ≤ 1 / C ^ 2 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      simpa using hlin'
    have hb2' : 2 * (Real.exp (r₂ * C ^ 2))⁻¹ ≤ 2 * (1 / C ^ 2) :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    linarith [show 2 * (1 / C ^ 2) = 2 / C ^ 2 by ring]
  have hpair_sq := pair_sqrt_regime (by omega : 1 ≤ k) hkn hC_pos hn hm
  have hsum_consts : 2 / C ^ 2 + 576 / C ^ 2 + 2 / C ^ 2 = C₀ / C ^ 2 := by
    dsimp [C₀]
    ring
  linarith

end CountDivergence

end Papers.arxiv_1401_2205
