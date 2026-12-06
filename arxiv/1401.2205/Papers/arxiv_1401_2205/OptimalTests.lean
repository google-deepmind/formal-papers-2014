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

public import Papers.arxiv_1401_2205.Concentration
public import Papers.arxiv_1401_2205.LowerBound

/-!
# Optimal Likelihood-Ratio and Variable-Coupling Tests in the Square-Root Regime

This module formalizes the main statistical upper-bound theorems of Quentin Berthet,
*Optimal Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`, Sections 2.1 and 3.1),
along with a small-$n$ counterexample and sample-size-guarded repair for Theorem 3.1,
and an intended-domain non-vacuity witness:

1. **Statistical optimality of $\Psi_{\mathrm{LR}}$ in the square-root regime**
   (`lrTest_optimal_sqrt_regime`, Theorem 2.1): for all $k \ge 2$ and
   $\delta \in (0, 1)$, there exists $C_{k,\delta} > 0$ such that for all
   $n \ge \max(k, \lceil 12 C_{k,\delta}^2 \rceil)$ and $m \ge C_{k,\delta} \sqrt{n}$,
   $d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}}) \ge 1 - \delta$ and
   $\mathrm{testRisk}(\Psi_{\mathrm{LR}}) \le \delta$.
2. **Small-$n$ boundary behavior of Theorem 3.1**
   (`couTest_counterexample_small_n`): at $k = 2$, $n = 2$, $m = 200$, and $\delta = 1/2$,
   $m \ge \tilde{C}_{2, 1/2} \sqrt{2}$, yet $T(\phi) \le 2$ deterministically and
   $\mathbf{P}_{\mathrm{planted}}(\Psi_{\mathrm{COU}}(\phi) = 0) > 1/2 = \delta$.
3. **Computational-statistical optimality of $\Psi_{\mathrm{COU}}$**
   (`couTest_optimal_sqrt_regime`, repaired Theorem 3.1): adding the sample-size
   condition $12 \tilde{C}_{k,\delta}^2 \le n$ (and $k \le n$), for all $k \ge 2$,
   $\delta \in (0, 1)$, and $m \ge \tilde{C}_{k,\delta} \sqrt{n}$, the polynomial-time
   variable-coupling test satisfies $\mathrm{testRisk}(\Psi_{\mathrm{COU}}) \le \delta$.
4. **Intended-domain non-vacuity witness** (`intended_domain_nonvacuity_witness`):
   explicit verification on a non-degenerate $3$-SAT instance ($n = 6, m = 2, k = 3$) that
   formulas, disjoint-variable events, planted and uniform measures, and tests are jointly
   inhabited and non-trivial.

## Main declarations

* `Papers.«arxiv-1401.2205».lrTest_optimal_sqrt_regime`:
  Theorem 2.1 ($d_{\mathrm{TV}} \ge 1 - \delta$ and
  $\mathrm{testRisk}(\Psi_{\mathrm{LR}}) \le \delta$ for $m \ge C_{k,\delta}\sqrt{n}$).
* `Papers.«arxiv-1401.2205».couTest_counterexample_small_n`:
  small-$n$ counterexample ($k = 2, n = 2, m = 200, \delta = 1/2$) to the unguarded statement of
  Theorem 3.1.
* `Papers.«arxiv-1401.2205».couTest_optimal_sqrt_regime`:
  repaired Theorem 3.1 under $12 \tilde{C}_{k,\delta}^2 \le n$ and $k \le n$.
* `Papers.«arxiv-1401.2205».intended_domain_nonvacuity_witness`:
  concrete non-degenerate $3$-SAT witness verifying joint non-vacuity.

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Section 2.1, Theorem 2.1 (lines 331–379): `lrTest_optimal_sqrt_regime`.
* Section 3.1, Theorem 3.1 (lines 473–498): `couTest_counterexample_small_n`,
  `couTest_optimal_sqrt_regime` (see `Papers/arxiv-1401.2205/README.md`, `## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_1401_2205

/-! ### Theorem 2.1: Statistical Optimality of $\Psi_{\mathrm{LR}}$ -/

section LikelihoodRatioUpperBound

/-- **Statistical optimality of the likelihood-ratio test in the square-root regime**
(Theorem 2.1): for all $k \ge 2$ and $\delta \in (0, 1)$, there exists a constant
$C_{k,\delta} > 0$ such that for all $n \ge \max(k, \lceil 12 C_{k,\delta}^2 \rceil)$ and
$m \ge C_{k,\delta} \sqrt{n}$,
$d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}}) \ge 1 - \delta$ and
$\mathrm{testRisk}(\Psi_{\mathrm{LR}}) \le \delta$. -/
theorem lrTest_optimal_sqrt_regime {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {n m : ℕ},
      k ≤ n → 12 * C ^ 2 ≤ (n : ℝ) → C * Real.sqrt (n : ℝ) ≤ (m : ℝ) →
        1 - δ ≤ (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) ∧
          testRisk n m k (lrTest n m k) ≤ δ := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨C₀, hC₀, hdiv_all⟩ := satCount_divergence_sqrt_regime
  obtain ⟨γ, hγ, C_min, hC_min, hdiv⟩ := hdiv_all hk
  let C : ℝ := max C_min (max (Real.sqrt (2 * C₀ / δ))
    (Real.sqrt ((C₀ / γ) * Real.log (2 / δ))))
  have hC_pos : 0 < C := lt_of_lt_of_le hC_min (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n m} hkn hn hm ↦ ?_⟩
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk1 hkn
  have hC_ge_min : C_min ≤ C := le_max_left _ _
  have hC_sq1 : 2 * C₀ / δ ≤ C ^ 2 := by
    have h1 : Real.sqrt (2 * C₀ / δ) ≤ C :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans (le_refl _)
    calc
      2 * C₀ / δ = (Real.sqrt (2 * C₀ / δ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h2_div_δ : 2 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by linarith)
  have hC_sq2 : (C₀ / γ) * Real.log (2 / δ) ≤ C ^ 2 := by
    have h2 : Real.sqrt ((C₀ / γ) * Real.log (2 / δ)) ≤ C :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans (le_refl _)
    calc
      (C₀ / γ) * Real.log (2 / δ) =
          (Real.sqrt ((C₀ / γ) * Real.log (2 / δ))) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hC0_le : C₀ / C ^ 2 ≤ δ / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hC_pos)]
    rw [div_le_iff₀ hδ0] at hC_sq1
    linarith
  have hexp_le : Real.exp (-γ * C ^ 2 / C₀) ≤ δ / 2 := by
    have hlog_le : Real.log (2 / δ) ≤ γ * C ^ 2 / C₀ := by
      rw [le_div_iff₀ hC₀]
      have hmul := mul_le_mul_of_nonneg_left hC_sq2 hγ.le
      have hcancel : γ * ((C₀ / γ) * Real.log (2 / δ)) = Real.log (2 / δ) * C₀ := by
        field_simp [hγ.ne']
      linarith
    have h2_le : 2 / δ ≤ Real.exp (γ * C ^ 2 / C₀) := by
      calc
        2 / δ = Real.exp (Real.log (2 / δ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (γ * C ^ 2 / C₀) := Real.exp_le_exp.mpr hlog_le
    have hneg : -γ * C ^ 2 / C₀ = -(γ * C ^ 2 / C₀) := by ring
    rw [hneg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h2_le
  let m₀ : ℕ := Nat.ceil (C * Real.sqrt (n : ℝ))
  have hm₀_ge : C * Real.sqrt (n : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
  have hm₀_le : m₀ ≤ m := Nat.ceil_le.mpr hm
  let τ : ℝ := Real.exp (-γ * C ^ 2 / C₀)
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ < 1 := lt_of_le_of_lt hexp_le (by linarith)
  have htail := hdiv hC_ge_min hkn hn hm₀_ge
  have hcompl :
      1 - C₀ / C ^ 2 ≤
        (unifDist n m₀ k).real
          {φ | (φ.satCount : ℝ) < τ * expectedSatCountUnif n m₀ k} := by
    let _ := isProbabilityMeasure_unifDist (m := m₀) hkn
    have hset :
        {φ : KFormula n m₀ k | (φ.satCount : ℝ) < τ * expectedSatCountUnif n m₀ k} =
          {φ : KFormula n m₀ k | τ * expectedSatCountUnif n m₀ k ≤ (φ.satCount : ℝ)}ᶜ := by
      ext φ
      simp
    have hsum := measureReal_add_measureReal_compl (μ := unifDist n m₀ k)
      (Set.toFinite
        {φ : KFormula n m₀ k | τ * expectedSatCountUnif n m₀ k ≤ (φ.satCount : ℝ)}).measurableSet
    rw [probReal_univ] at hsum
    rw [hset]
    dsimp [τ] at htail ⊢
    linarith
  have htv_m₀ :
      1 - δ ≤ (1 / 2) * MeasureTheory.tvDist (unifDist n m₀ k) (plantedDist n m₀ k) := by
    have htv_ge :=
      half_tvDist_unifDist_plantedDist_ge_of_tail (n := n) (m := m₀) hk1 hkn (η := τ)
    have h1_sub_τ : 1 - δ / 2 ≤ 1 - τ := by
      dsimp [τ]
      linarith
    have h1_sub_C0 : 1 - δ / 2 ≤
        (unifDist n m₀ k).real
          {φ | (φ.satCount : ℝ) < τ * expectedSatCountUnif n m₀ k} := by
      linarith
    have hprod :
        (1 - δ / 2) * (1 - δ / 2) ≤
          (1 - τ) *
            (unifDist n m₀ k).real
              {φ | (φ.satCount : ℝ) < τ * expectedSatCountUnif n m₀ k} :=
      mul_le_mul h1_sub_τ h1_sub_C0 (by linarith) (by linarith)
    have hquad : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by
      nlinarith [sq_nonneg δ]
    linarith
  have hmono := tvDist_unifDist_plantedDist_mono_clauses hk1 hkn hm₀_le
  have htv_m :
      1 - δ ≤ (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) := by
    linarith
  have hrisk_le : testRisk n m k (lrTest n m k) ≤ δ := by
    have htr := testRisk_lrTest_le_one_sub_half_tvDist (n := n) (m := m) hk1 hkn
    linarith
  exact ⟨htv_m, hrisk_le⟩

end LikelihoodRatioUpperBound

/-! ### Theorem 3.1: Small-$n$ Counterexample and Repaired Optimality Theorem -/

section VariableCouplingTest

private theorem couTest_small_n_subset (hk : 1 ≤ 2) :
    {φ : KFormula 2 200 2 | couTest hk φ = true} ⊆
      {φ : KFormula 2 200 2 | doubleHitVarCount hk φ = 1} ∪
      {φ : KFormula 2 200 2 | firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) =
        fun _ : Fin 2 ↦ (1 : ℤ)} := by
  intro φ hφ
  rw [Set.mem_ofPred_eq, couTest_def, decide_eq_true_eq, couThreshold_def] at hφ
  have hthresh : (19 : ℝ) / 36 <
      (sameSignPairCount hk φ : ℝ) / (doubleHitVarCount hk φ : ℝ) := by
    linarith
  have hT_pos : 0 < doubleHitVarCount hk φ := by
    by_contra h0
    have hT0 : doubleHitVarCount hk φ = 0 := by omega
    simp only [hT0, Nat.cast_zero, div_zero] at hthresh
    linarith
  have hT2 : doubleHitVarCount hk φ ≤ 2 := by
    rw [doubleHitVarCount_eq_doubleHitCount]
    simpa using doubleHitCount_le_card_codomain (firstVarSeq hk φ)
  have hP_le := sameSignPairCount_add_diffSignPairCount hk φ
  rw [Set.mem_union]
  rcases (by omega : doubleHitVarCount hk φ = 1 ∨ doubleHitVarCount hk φ = 2) with h1 | h2
  · exact Or.inl h1
  · right
    have hP_gt : (19 : ℝ) / 18 < (sameSignPairCount hk φ : ℝ) := by
      rw [h2, Nat.cast_ofNat] at hthresh
      linarith
    have hP2 : sameSignPairCount hk φ = 2 := by
      have : 1 < sameSignPairCount hk φ := by
        by_contra hle1
        have : (sameSignPairCount hk φ : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : sameSignPairCount hk φ ≤ 1)
        linarith
      omega
    ext i
    have hcnt_all :
        (Finset.univ.filter fun j : Fin 2 ↦
          firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) j = 1).card =
          (Finset.univ : Finset (Fin 2)).card := by
      rw [← sameSignPairCount_def, hP2, Finset.card_univ, Fintype.card_fin]
    have heq_univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcnt_all])
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin 2 ↦
        firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) j = 1 := by
      rw [heq_univ]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi_mem).2

private theorem couTest_small_n_doubleHit_eq_one_le (hk : 1 ≤ 2) :
    (plantedDist 2 200 2).real {φ : KFormula 2 200 2 | doubleHitVarCount hk φ = 1} ≤
      (1 / 2 : ℝ) ^ 190 := by
  classical
  let S₀ : Finset (Fin 200 → Fin 2) := {fun _ ↦ 0, fun _ ↦ 1}
  let S₁ : Finset (Fin 200 → Fin 2) :=
    Finset.univ.image fun j : Fin 200 ↦ Function.update (fun _ ↦ (0 : Fin 2)) j 1
  let S₂ : Finset (Fin 200 → Fin 2) :=
    Finset.univ.image fun j : Fin 200 ↦ Function.update (fun _ ↦ (1 : Fin 2)) j 0
  let S_cand : Finset (Fin 200 → Fin 2) := (S₀ ∪ S₁) ∪ S₂
  have hS_card : S_cand.card ≤ 402 := by
    have h0 : S₀.card ≤ 2 := Finset.card_insert_le _ _
    have h1 : S₁.card ≤ 200 := (Finset.card_image_le).trans (by simp)
    have h2 : S₂.card ≤ 200 := (Finset.card_image_le).trans (by simp)
    have h01 : (S₀ ∪ S₁).card ≤ S₀.card + S₁.card := Finset.card_union_le _ _
    have h012 : S_cand.card ≤ (S₀ ∪ S₁).card + S₂.card := Finset.card_union_le _ _
    omega
  have hsub_v :
      {v : Fin 200 → Fin 2 | ProbabilityTheory.doubleHitCount v = 1} ⊆
        (S_cand : Set (Fin 200 → Fin 2)) := by
    intro v hv
    rw [Set.mem_ofPred_eq, ProbabilityTheory.doubleHitCount_def] at hv
    have hex_small : ∃ b₀ : Fin 2, ¬(2 ≤ {i : Fin 200 | v i = b₀}.ncard) := by
      by_contra hall
      push Not at hall
      have huniv_eq : {b : Fin 2 | 2 ≤ {i : Fin 200 | v i = b}.ncard} = Set.univ := by
        ext b; simp [hall b]
      rw [huniv_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hv
      omega
    obtain ⟨b₀, hb₀⟩ := hex_small
    have hlt2 : {i : Fin 200 | v i = b₀}.ncard < 2 := Nat.lt_of_not_le hb₀
    fin_cases b₀
    · simp only [Fin.zero_eta] at hlt2
      rcases (by omega : {i : Fin 200 | v i = 0}.ncard = 0 ∨
          {i : Fin 200 | v i = 0}.ncard = 1) with h0 | h1
      · have hemp : {i : Fin 200 | v i = 0} = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        have hall1 : v = fun _ ↦ 1 := by
          funext i
          have hne0 : v i ≠ 0 := by
            intro hi
            have : i ∈ ({i : Fin 200 | v i = 0} : Set (Fin 200)) := hi
            rw [hemp] at this
            exact this
          obtain ⟨vi, hvi⟩ : ∃ vi, v i = vi := ⟨_, rfl⟩
          rw [hvi] at hne0 ⊢
          fin_cases vi
          · exact absurd rfl hne0
          · rfl
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hall1)))))
      · obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp h1
        have hupd : v = Function.update (fun _ ↦ (1 : Fin 2)) j 0 := by
          funext i
          by_cases hij : i = j
          · subst hij
            have hmem : i ∈ ({i : Fin 200 | v i = 0} : Set (Fin 200)) := by rw [hj]; simp
            rw [Set.mem_ofPred_eq] at hmem
            simp [hmem]
          · have hne0 : v i ≠ 0 := by
              intro hi
              have : i ∈ ({i : Fin 200 | v i = 0} : Set (Fin 200)) := hi
              rw [hj, Set.mem_singleton_iff] at this
              exact hij this
            obtain ⟨vi, hvi⟩ : ∃ vi, v i = vi := ⟨_, rfl⟩
            simp only [Function.update_of_ne hij]
            rw [hvi] at hne0 ⊢
            fin_cases vi
            · exact absurd rfl hne0
            · rfl
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hupd.symm⟩))
    · simp only [Fin.mk_one] at hlt2
      rcases (by omega : {i : Fin 200 | v i = 1}.ncard = 0 ∨
          {i : Fin 200 | v i = 1}.ncard = 1) with h0 | h1
      · have hemp : {i : Fin 200 | v i = 1} = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        have hall0 : v = fun _ ↦ 0 := by
          funext i
          have hne1 : v i ≠ 1 := by
            intro hi
            have : i ∈ ({i : Fin 200 | v i = 1} : Set (Fin 200)) := hi
            rw [hemp] at this
            exact this
          obtain ⟨vi, hvi⟩ : ∃ vi, v i = vi := ⟨_, rfl⟩
          rw [hvi] at hne1 ⊢
          fin_cases vi
          · rfl
          · exact absurd rfl hne1
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert.mpr (Or.inl hall0))))
      · obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp h1
        have hupd : v = Function.update (fun _ ↦ (0 : Fin 2)) j 1 := by
          funext i
          by_cases hij : i = j
          · subst hij
            have hmem : i ∈ ({i : Fin 200 | v i = 1} : Set (Fin 200)) := by rw [hj]; simp
            rw [Set.mem_ofPred_eq] at hmem
            simp [hmem]
          · have hne1 : v i ≠ 1 := by
              intro hi
              have : i ∈ ({i : Fin 200 | v i = 1} : Set (Fin 200)) := hi
              rw [hj, Set.mem_singleton_iff] at this
              exact hij this
            obtain ⟨vi, hvi⟩ : ∃ vi, v i = vi := ⟨_, rfl⟩
            simp only [Function.update_of_ne hij]
            rw [hvi] at hne1 ⊢
            fin_cases vi
            · rfl
            · exact absurd rfl hne1
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hupd.symm⟩)))
  have hpre :
      {φ : KFormula 2 200 2 | doubleHitVarCount hk φ = 1} =
        (firstVarSeq hk) ⁻¹' {v : Fin 200 → Fin 2 | ProbabilityTheory.doubleHitCount v = 1} := by
    ext φ; simp [doubleHitVarCount_eq_doubleHitCount]
  rw [hpre, Measure.real_def,
    ← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    map_firstVarSeq_plantedDist hk (by decide)]
  calc
    (uniformOn Set.univ {v : Fin 200 → Fin 2 | ProbabilityTheory.doubleHitCount v = 1}).toReal
        ≤ (uniformOn Set.univ (S_cand : Set (Fin 200 → Fin 2))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_v)
    _ = (S_cand.card : ℝ) / ((2 : ℝ) ^ 200) := by
          have hcard_sc : S_cand.finite_toSet.toFinset.card = S_cand.card := by simp
          rw [uniformOn_univ, Measure.count_apply_finite _ S_cand.finite_toSet,
            hcard_sc, Fintype.card_fun, Fintype.card_fin,
            ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
            Nat.cast_pow, Nat.cast_ofNat, Fintype.card_fin]
    _ ≤ 402 / ((2 : ℝ) ^ 200) := by
          gcongr
          exact_mod_cast hS_card
    _ ≤ (2 : ℝ) ^ 10 / ((2 : ℝ) ^ 200) := by
          gcongr
          norm_num
    _ = (1 / 2 : ℝ) ^ 190 := by
          rw [show (200 : ℕ) = 10 + 190 by rfl, pow_add, one_div, inv_pow,
            div_mul_eq_div_div, div_self (by norm_num), one_div]

private theorem couTest_small_n_all_same_le (hk : 1 ≤ 2) :
    (plantedDist 2 200 2).real
      {φ : KFormula 2 200 2 | firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) =
        fun _ : Fin 2 ↦ (1 : ℤ)} ≤
      (5 / 9 : ℝ) ^ 2 := by
  classical
  let _ := isProbabilityMeasure_plantedDist (n := 2) (m := 200) hk (by decide)
  let σ₁ : Fin 2 → ℤ := fun _ ↦ 1
  let E₁ : Finset (KFormula 2 200 2) :=
    Finset.univ.filter fun φ ↦ firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) = σ₁
  have hE₁_coe :
      (E₁ : Set (KFormula 2 200 2)) =
        {φ : KFormula 2 200 2 | firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) = σ₁} := by
    ext φ; simp [E₁]
  rw [← hE₁_coe, ← sum_measureReal_singleton,
    ← Finset.sum_fiberwise_of_maps_to (g := firstVarSeq hk) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hterm :
      ∀ v : Fin 200 → Fin 2,
        (∑ φ ∈ E₁.filter (fun φ ↦ firstVarSeq hk φ = v),
          (plantedDist 2 200 2).real {φ}) ≤
          ((2 : ℝ) ^ 200)⁻¹ * (5 / 9 : ℝ) ^ 2 := by
    intro v
    have hfilt_eq :
        ((E₁.filter (fun φ ↦ firstVarSeq hk φ = v) : Finset (KFormula 2 200 2)) :
          Set (KFormula 2 200 2)) = fiberOfPair hk v σ₁ := by
      ext φ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, E₁, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_fiberOfPair_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h2 ▸ h1, h2⟩⟩
    by_cases hval : IsValidPair v σ₁
    · rw [sum_measureReal_singleton, hfilt_eq, plantedDist_fiberOfPair_eq hk (by decide) hval]
      have hsame : pairSameCount 2 σ₁ = 2 := by simp [pairSameCount_def, σ₁]
      have hdiff : pairDiffCount 2 σ₁ = 0 := by simp [pairDiffCount_def, σ₁]
      rw [hsame, hdiff]
      norm_num
    · have hemp : E₁.filter (fun φ ↦ firstVarSeq hk φ = v) = ∅ := by
        rw [← Finset.coe_eq_empty, hfilt_eq, Set.eq_empty_iff_forall_notMem]
        rintro φ ⟨h1, h2⟩
        have hvp := isValidPair_of_formula hk φ
        rw [h1, h2] at hvp
        exact hval hvp
      rw [hemp, Finset.sum_empty]
      positivity
  calc
    (∑ v : Fin 200 → Fin 2,
        ∑ φ ∈ E₁.filter (fun φ ↦ firstVarSeq hk φ = v),
          (plantedDist 2 200 2).real {φ})
        ≤ ∑ _v : Fin 200 → Fin 2, ((2 : ℝ) ^ 200)⁻¹ * (5 / 9 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (5 / 9 : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp

/-- **Small-$n$ counterexample to the unguarded statement of Theorem 3.1**
(Section 3.1, lines 473–481): at $k = 2$, $n = 2$, $m = 200$, and $\delta = 1/2$, we have
$2 \le k$, $0 < m$, $0 < n$, $\delta \in (0, 1)$, and $m \ge \tilde{C}_{2, 1/2} \sqrt{2}$, yet
$T(\phi) \le 2$ deterministically and
$\mathbf{P}_{\mathrm{planted}}(\Psi_{\mathrm{COU}}(\phi) = 0) > 1/2 = \delta$. -/
theorem couTest_counterexample_small_n :
    let k : ℕ := 2
    let n : ℕ := 2
    let m : ℕ := 200
    let δ : ℝ := 1 / 2
    let hk : 1 ≤ k := by decide
    2 ≤ k ∧ 0 < m ∧ 0 < n ∧ 0 < δ ∧ δ < 1 ∧
      couConst k δ * Real.sqrt (n : ℝ) ≤ (m : ℝ) ∧
      δ < (plantedDist n m k).real {φ | couTest hk φ = false} := by
  intro k n m δ hk
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, ?_, ?_⟩
  · dsimp [k, n, m, δ]
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 3 := by
      have hrew : 2 / (1 / 2 : ℝ) = 4 := by norm_num
      rw [hrew]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsqrt1 :
        (2 * ((2 : ℝ) ^ 2 - 1)) ^ 2 * Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ))) ≤ 108 := by
      have hs : Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ))) ≤ 3 := by
        calc
          Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ))) ≤ Real.sqrt 9 :=
            Real.sqrt_le_sqrt (by linarith)
          _ = 3 := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      nlinarith
    have hsqrt2 : Real.sqrt (1024 / (1 / 2 : ℝ)) ≤ 46 := by
      calc
        Real.sqrt (1024 / (1 / 2 : ℝ)) ≤ Real.sqrt (46 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 46 := Real.sqrt_sq (by norm_num)
    have hmax_le : couConst 2 (1 / 2) ≤ 108 := by
      rw [couConst_def]
      exact max_le hsqrt1 (by linarith)
    have hsqrt_n : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
      calc
        Real.sqrt (2 : ℝ) ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    calc
      couConst 2 (1 / 2) * Real.sqrt (2 : ℝ) ≤ 108 * (3 / 2) :=
        mul_le_mul hmax_le hsqrt_n (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 200 := by norm_num
  · dsimp [k, n, m, δ]
    let _ := isProbabilityMeasure_plantedDist (n := 2) (m := 200) hk (by decide)
    have htrue_le :
        (plantedDist 2 200 2).real {φ : KFormula 2 200 2 | couTest hk φ = true} < 1 / 2 := by
      have h1 :
          (plantedDist 2 200 2).real {φ : KFormula 2 200 2 | couTest hk φ = true} ≤
            (1 / 2 : ℝ) ^ 190 + (5 / 9 : ℝ) ^ 2 := by
        calc
          (plantedDist 2 200 2).real {φ : KFormula 2 200 2 | couTest hk φ = true}
              ≤ (plantedDist 2 200 2).real
                  ({φ : KFormula 2 200 2 | doubleHitVarCount hk φ = 1} ∪
                   {φ : KFormula 2 200 2 |
                     firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) =
                       fun _ : Fin 2 ↦ (1 : ℤ)}) :=
                measureReal_mono (couTest_small_n_subset hk)
          _ ≤ (plantedDist 2 200 2).real {φ : KFormula 2 200 2 | doubleHitVarCount hk φ = 1} +
              (plantedDist 2 200 2).real
                {φ : KFormula 2 200 2 |
                  firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) =
                    fun _ : Fin 2 ↦ (1 : ℤ)} :=
                measureReal_union_le _ _
          _ ≤ (1 / 2 : ℝ) ^ 190 + (5 / 9 : ℝ) ^ 2 :=
                add_le_add (couTest_small_n_doubleHit_eq_one_le hk)
                  (couTest_small_n_all_same_le hk)
      linarith
    have hcompl := measureReal_add_measureReal_compl (μ := plantedDist 2 200 2)
      (Set.toFinite {φ : KFormula 2 200 2 | couTest hk φ = true}).measurableSet
    rw [probReal_univ] at hcompl
    have hset_false :
        {φ : KFormula 2 200 2 | couTest hk φ = false} =
          {φ : KFormula 2 200 2 | couTest hk φ = true}ᶜ := by
      ext φ
      simp
    rw [hset_false]
    linarith

/-- **Computational-statistical optimality of the variable-coupling test in the square-root
regime** (repaired Theorem 3.1, Section 3.1): for all $k \ge 2$, $\delta \in (0, 1)$,
$n \ge \max(k, \lceil 12 \tilde{C}_{k,\delta}^2 \rceil)$, and $m \ge \tilde{C}_{k,\delta}\sqrt{n}$,
$\mathrm{testRisk}(\Psi_{\mathrm{COU}}) \le \delta$. -/
theorem couTest_optimal_sqrt_regime {n m k : ℕ} {δ : ℝ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hn : 12 * (couConst k δ) ^ 2 ≤ (n : ℝ))
    (hm : couConst k δ * Real.sqrt (n : ℝ) ≤ (m : ℝ)) :
    testRisk n m k (couTest (by omega : 1 ≤ k)) ≤ δ := by
  have hk1 : 1 ≤ k := by omega
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk1 hkn
  let C : ℝ := couConst k δ
  let ε₀ : ℝ := 1 / (2 * ((2 : ℝ) ^ k - 1)) ^ 2
  let t₀ : ℝ := C ^ 2 / 4
  have h2k_ge : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2k_sub_pos : 0 < (2 : ℝ) ^ k - 1 := by linarith
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hC_ge_sqrt1 : (2 * ((2 : ℝ) ^ k - 1)) ^ 2 * Real.sqrt (2 * Real.log (2 / δ)) ≤ C := by
    dsimp [C]
    rw [couConst_def]
    exact le_max_left _ _
  have hC_ge_sqrt2 : Real.sqrt (1024 / δ) ≤ C := by
    dsimp [C]
    rw [couConst_def]
    exact le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hC_ge_sqrt2
  have ht₀ : 0 < t₀ := by
    dsimp [t₀]
    positivity
  have hC_sq2 : 1024 / δ ≤ C ^ 2 := by
    calc
      1024 / δ = (Real.sqrt (1024 / δ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC_ge_sqrt2 2
  have h48_le : 48 / C ^ 2 ≤ δ / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hC_pos)]
    rw [div_le_iff₀ hδ0] at hC_sq2
    linarith
  have h2_div_δ : 2 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by linarith)
  have hC_sq1 :
      (2 * ((2 : ℝ) ^ k - 1)) ^ 4 * (2 * Real.log (2 / δ)) ≤ C ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hC_ge_sqrt1 2
    rw [mul_pow, ← pow_mul, Real.sq_sqrt (by positivity)] at hsq
    simpa using hsq
  have hhoeff_exp : Real.exp (-2 * ε₀ ^ 2 * t₀) ≤ δ / 2 := by
    have harg : -2 * ε₀ ^ 2 * t₀ = -(C ^ 2 / (2 * (2 * ((2 : ℝ) ^ k - 1)) ^ 4)) := by
      dsimp [ε₀, t₀]
      have hne : (2 * ((2 : ℝ) ^ k - 1)) ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [harg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    have hlog_le : Real.log (2 / δ) ≤ C ^ 2 / (2 * (2 * ((2 : ℝ) ^ k - 1)) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc
      2 / δ = Real.exp (Real.log (2 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (C ^ 2 / (2 * (2 * ((2 : ℝ) ^ k - 1)) ^ 4)) :=
            Real.exp_le_exp.mpr hlog_le
  have h_type1 :
      (unifDist n m k).real {φ | couTest hk1 φ = true} ≤ δ := by
    have hsub1 :
        {φ : KFormula n m k | couTest hk1 φ = true} ⊆
          {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} ∪
          {φ : KFormula n m k | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
            (1 / 2 : ℝ) * (doubleHitVarCount hk1 φ : ℝ) +
              ε₀ * (doubleHitVarCount hk1 φ : ℝ) ≤
              (sameSignPairCount hk1 φ : ℝ)} := by
      intro φ hφ
      rw [Set.mem_ofPred_eq, couTest_def, decide_eq_true_eq, couThreshold_def] at hφ
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ← doubleHitVarCount_eq_doubleHitCount]
      by_cases ht : (doubleHitVarCount hk1 φ : ℝ) < t₀
      · exact Or.inl ht
      · right
        push Not at ht
        refine ⟨ht, ?_⟩
        have hT_pos : (0 : ℝ) < (doubleHitVarCount hk1 φ : ℝ) := lt_of_lt_of_le ht₀ ht
        have hP_gt :
            (1 / 2 + ε₀) * (doubleHitVarCount hk1 φ : ℝ) < (sameSignPairCount hk1 φ : ℝ) := by
          dsimp [ε₀]
          exact (lt_div_iff₀ hT_pos).mp hφ
        linarith
    have h48_u :
        (unifDist n m k).real
            {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} ≤
          48 / C ^ 2 := by
      dsimp [t₀]
      exact measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn
        (measurable_of_finite (firstVarSeq hk1)).aemeasurable
        (map_firstVarSeq_unifDist hk1 hkn) hC_pos
        (by simpa [Fintype.card_fin] using hn)
        (by simpa [Fintype.card_fin] using hm)
    have htail_u :=
      unifDist_sameSignPair_upper_tail_le (m := m) hk1 hkn hε₀.le ht₀
    calc
      (unifDist n m k).real {φ | couTest hk1 φ = true}
          ≤ (unifDist n m k).real
              ({φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} ∪
               {φ : KFormula n m k | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
                 (1 / 2 : ℝ) * (doubleHitVarCount hk1 φ : ℝ) +
                   ε₀ * (doubleHitVarCount hk1 φ : ℝ) ≤
                   (sameSignPairCount hk1 φ : ℝ)}) :=
            measureReal_mono hsub1
      _ ≤ (unifDist n m k).real
            {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} +
          (unifDist n m k).real
            {φ : KFormula n m k | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
              (1 / 2 : ℝ) * (doubleHitVarCount hk1 φ : ℝ) +
                ε₀ * (doubleHitVarCount hk1 φ : ℝ) ≤
                (sameSignPairCount hk1 φ : ℝ)} :=
            measureReal_union_le _ _
      _ ≤ 48 / C ^ 2 + Real.exp (-2 * ε₀ ^ 2 * t₀) := add_le_add h48_u htail_u
      _ ≤ δ := by linarith
  have h_type2 :
      (plantedDist n m k).real {φ | couTest hk1 φ = false} ≤ δ := by
    have hsub2 :
        {φ : KFormula n m k | couTest hk1 φ = false} ⊆
          {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} ∪
          {φ : KFormula n m k | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
            (sameSignPairCount hk1 φ : ℝ) ≤
              (1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) *
                (doubleHitVarCount hk1 φ : ℝ) -
                ε₀ * (doubleHitVarCount hk1 φ : ℝ)} := by
      intro φ hφ
      rw [Set.mem_ofPred_eq, couTest_def, decide_eq_false_iff_not, not_lt,
        couThreshold_def] at hφ
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ← doubleHitVarCount_eq_doubleHitCount]
      by_cases ht : (doubleHitVarCount hk1 φ : ℝ) < t₀
      · exact Or.inl ht
      · right
        push Not at ht
        refine ⟨ht, ?_⟩
        have hT_pos : (0 : ℝ) < (doubleHitVarCount hk1 φ : ℝ) := lt_of_lt_of_le ht₀ ht
        have hP_le :
            (sameSignPairCount hk1 φ : ℝ) ≤ (1 / 2 + ε₀) * (doubleHitVarCount hk1 φ : ℝ) := by
          dsimp [ε₀]
          exact (div_le_iff₀ hT_pos).mp hφ
        have hpk_eq :
            1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2) = 1 / 2 + 2 * ε₀ := by
          dsimp [ε₀]
          field_simp
        rw [hpk_eq]
        linarith
    have h48_p :
        (plantedDist n m k).real
            {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} ≤
          48 / C ^ 2 := by
      dsimp [t₀]
      exact measureReal_doubleHitCount_lt_sq_div_four_le_of_map_eq_uniformOn
        (measurable_of_finite (firstVarSeq hk1)).aemeasurable
        (map_firstVarSeq_plantedDist hk1 hkn) hC_pos
        (by simpa [Fintype.card_fin] using hn)
        (by simpa [Fintype.card_fin] using hm)
    have htail_p :=
      plantedDist_sameSignPair_lower_tail_le (m := m) hk hkn hε₀.le ht₀
    calc
      (plantedDist n m k).real {φ | couTest hk1 φ = false}
          ≤ (plantedDist n m k).real
              ({φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} ∪
               {φ : KFormula n m k | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
                 (sameSignPairCount hk1 φ : ℝ) ≤
                   (1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) *
                     (doubleHitVarCount hk1 φ : ℝ) -
                     ε₀ * (doubleHitVarCount hk1 φ : ℝ)}) :=
            measureReal_mono hsub2
      _ ≤ (plantedDist n m k).real
            {φ : KFormula n m k | (doubleHitCount (firstVarSeq hk1 φ) : ℝ) < t₀} +
          (plantedDist n m k).real
            {φ : KFormula n m k | t₀ ≤ (doubleHitVarCount hk1 φ : ℝ) ∧
              (sameSignPairCount hk1 φ : ℝ) ≤
                (1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) *
                  (doubleHitVarCount hk1 φ : ℝ) -
                  ε₀ * (doubleHitVarCount hk1 φ : ℝ)} :=
            measureReal_union_le _ _
      _ ≤ 48 / C ^ 2 + Real.exp (-2 * ε₀ ^ 2 * t₀) := add_le_add h48_p htail_p
      _ ≤ δ := by linarith
  rw [testRisk_def]
  exact max_le h_type1 h_type2

end VariableCouplingTest

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness** on a non-degenerate $3$-SAT instance
($n = 6, m = 2, k = 3$): constructs an explicit $2$-clause $3$-SAT formula $\phi_0$ on $6$
variables with pairwise disjoint variable tuples `(0, 1, 2)` and `(3, 4, 5)`, and verifies
that $\phi_0 \in \mathrm{disjointVarsSet}$, $Z(\phi_0) = 49 > 0$,
$\mathbb{E}_{\mathrm{unif}}[Z] > 0$, and both $\mathbf{P}_{\mathrm{unif}}$ and
$\mathbf{P}_{\mathrm{planted}}$ are probability measures. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (φ₀ : KFormula 6 2 3),
      φ₀ ∈ disjointVarsSet 6 2 3 ∧
      0 < φ₀.satCount ∧
      0 < expectedSatCountUnif 6 2 3 ∧
      IsProbabilityMeasure (unifDist 6 2 3) ∧
      IsProbabilityMeasure (plantedDist 6 2 3) := by
  let c₀ : OrderedKClause 6 3 :=
    ⟨![⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩], by decide⟩
  let c₁ : OrderedKClause 6 3 :=
    ⟨![⟨3, false⟩, ⟨4, false⟩, ⟨5, false⟩], by decide⟩
  let φ₀ : KFormula 6 2 3 := ![c₀, c₁]
  let x₀ : Fin 6 → Bool := fun i ↦ decide (i.val < 3)
  refine ⟨φ₀, ?_, ?_, expectedSatCountUnif_pos 6 2 (by decide),
    isProbabilityMeasure_unifDist (by decide),
    isProbabilityMeasure_plantedDist (by decide) (by decide)⟩
  · intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hj
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [φ₀, c₀, c₁, OrderedKClause.varSet_def, Finset.mem_image, Finset.mem_univ,
        true_and] at hx₁ hx₂
      rcases hx₁ with ⟨i₁, rfl⟩
      rcases hx₂ with ⟨i₂, h⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp at h
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [φ₀, c₀, c₁, OrderedKClause.varSet_def, Finset.mem_image, Finset.mem_univ,
        true_and] at hx₁ hx₂
      rcases hx₁ with ⟨i₁, rfl⟩
      rcases hx₂ with ⟨i₂, h⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp at h
    · exact absurd rfl hj
  · refine Finset.card_pos.mpr ⟨x₀, ?_⟩
    simp only [KFormula.satSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      KFormula.eval_eq_true_iff]
    intro j
    fin_cases j
    · simp only [φ₀, OrderedKClause.eval_eq_true_iff]
      refine ⟨0, ?_⟩
      decide
    · simp only [φ₀, OrderedKClause.eval_eq_true_iff]
      refine ⟨0, ?_⟩
      decide

end NonVacuity

end Papers.arxiv_1401_2205
