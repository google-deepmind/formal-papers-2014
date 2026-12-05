module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Herzet, Angélique Drémeau, Charles
   Soussen, "Relaxed Recovery Conditions for OMP/OLS by Exploiting both Coherence and Decay",
   arXiv:1401.7533, https://arxiv.org/abs/1401.7533. Original paper copyright (c) 2014–2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_7533.MainStepLemma

/-!
# Sufficient `k`-Step Recovery Conditions and Coherence Relaxation for OMP and OLS

Formalizes the ordered-support selection reductions, uniform successful termination, coherence
relaxation beyond `1 / (2k - 1)` for non-flat sparse vectors, and global `k`-step exact recovery
theorems for Orthogonal Matching Pursuit (OMP) and Orthogonal Least Squares (OLS) (`Oxx`) in both
the noisy compressible and noiseless sparse observation models of `arXiv:1401.7533`
(revised 2015-10-08).

## Main declarations

- `Papers.arxiv_1401_7533.exists_min_index_of_ordered_subset`,
  `Papers.arxiv_1401_7533.ordered_min_index_le_card`,
  `Papers.arxiv_1401_7533.oxxStep_mem_sdiff_of_decay_gap`: ordered-support `ℓ_∞`/`ℓ_1` reduction
  and one-step horizon-1 decay selection criterion.
- `Papers.arxiv_1401_7533.oxxStep_mem_sdiff_of_coherence_lt`,
  `Papers.arxiv_1401_7533.oxx_uniform_termination`: one-step and multi-step uniform successful
  termination under `μ < 1 / (2k - g - 1)`.
- `Papers.arxiv_1401_7533.exists_relaxed_coherence_of_not_flat`: coherence relaxation beyond
  `1 / (2k - 1)` for every non-flat `k`-sparse signal.
- `Papers.arxiv_1401_7533.oxx_noisy_decay_recovery`,
  `Papers.arxiv_1401_7533.oxx_noisy_coherence_recovery`,
  `Papers.arxiv_1401_7533.oxx_noisy_sparse_uniform_recovery`: noisy compressible `k`-step
  recovery theorems and the Donoho–Elad–Temlyakov uniform noisy sparse corollary.
- `Papers.arxiv_1401_7533.oxx_noiseless_decay_recovery`,
  `Papers.arxiv_1401_7533.oxx_dyadic_decay_recovery`: noiseless horizon-1 decay recovery and
  the dyadic (`|x_i| > 2 |x_{i+1}|`) corollary under `μ < 1 / k`.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `eq:sideeqth1b`–`eq:popoooopo` (lines 2013–2059): `exists_min_index_of_ordered_subset`,
  `ordered_min_index_le_card`, `oxxStep_mem_sdiff_of_decay_gap`.
- `eq:partialmucondition` (lines 1112–1118, 1975–1979): `oxxStep_mem_sdiff_of_coherence_lt`,
  `oxx_uniform_termination`.
- `eq:relaxation_theorem` (lines 724–726, 1956–1990): `exists_relaxed_coherence_of_not_flat`.
- `th:noisymainresult` (lines 1505–1518, 2001–2096): `oxx_noisy_decay_recovery`.
- `corr:SRCnoisy` (lines 1449–1460, 2300–2368) and `eq:condnoisystd1`–`eq:condnoisystd2`
  (lines 1416–1418, 1431–1433): `oxx_noisy_coherence_recovery`,
  `oxx_noisy_sparse_uniform_recovery`.
- `th:mainresult2` direct part (lines 749–759) and `cor:kstepsuccess` (lines 827–829):
  `oxx_noiseless_decay_recovery`, `oxx_dyadic_decay_recovery`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace

/-! ### Section 1: Ordered-Support Reductions and One-Step Decay Gap Criterion -/

section OrderedHelpers

/-- For any nonempty subset `R ⊆ S` of a set `S` enumerated in nonincreasing magnitude order by `σ`,
the smallest enumeration index `a` with `σ a ∈ R` attains `linftyNormOn R x` and satisfies the
tail bound `l1NormOn R x ≤ |x (σ a)| + (R.card - 1) * nextOrderedMag x σ a.1`. -/
theorem exists_min_index_of_ordered_subset {n : Type*} [DecidableEq n] {x : n → ℝ}
    {S R : Finset n} {s : ℕ} {σ : Fin s ↪ n} (hord : IsOrderedEnumeration x S σ) (hRS : R ⊆ S)
    (hRne : R.Nonempty) :
    ∃ a : Fin s, σ a ∈ R ∧ (∀ b : Fin s, b < a → σ b ∈ S \ R) ∧ |x (σ a)| = linftyNormOn R x ∧
      l1NormOn R x ≤ |x (σ a)| + ((R.card : ℝ) - 1) * nextOrderedMag x σ a.1 := by
  obtain ⟨hord_map, hord_mono, _⟩ := isOrderedEnumeration_iff.mp hord
  let I : Finset (Fin s) := Finset.univ.filter fun b : Fin s ↦ σ b ∈ R
  have hIne : I.Nonempty := by
    obtain ⟨z, hzR⟩ := hRne
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (hord_map.symm ▸ hRS hzR)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hzR⟩⟩
  let a : Fin s := I.min' hIne
  have hσa_mem : σ a ∈ R := (Finset.mem_filter.mp (I.min'_mem hIne)).2
  have ha_min : ∀ b : Fin s, σ b ∈ R → a ≤ b := fun b hb ↦
    I.min'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
  have hlt_sdiff : ∀ b : Fin s, b < a → σ b ∈ S \ R := fun b hba ↦
    Finset.mem_sdiff.mpr ⟨hord_map ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩,
      fun hbR ↦ not_le_of_gt hba (ha_min b hbR)⟩
  have hmax : |x (σ a)| = linftyNormOn R x := by
    obtain ⟨j, hjR, hj_eq⟩ := exists_mem_eq_linftyNormOn hRne x
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (hord_map.symm ▸ hRS hjR)
    exact le_antisymm (le_linftyNormOn hσa_mem x) (hj_eq ▸ hord_mono a b (ha_min b hjR))
  have hl1 : l1NormOn R x ≤ |x (σ a)| + ((R.card : ℝ) - 1) * nextOrderedMag x σ a.1 := by
    have herase : l1NormOn R x = |x (σ a)| + l1NormOn (R.erase (σ a)) x := by
      linarith only [l1NormOn_erase hσa_mem x]
    have hcard_er : ((R.erase (σ a)).card : ℝ) = (R.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hσa_mem, Nat.cast_sub (R := ℝ) (Finset.card_pos.mpr hRne)]; simp
    have hterm : ∀ z ∈ R.erase (σ a), |x z| ≤ nextOrderedMag x σ a.1 := by
      intro z hz
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (hord_map.symm ▸ hRS (Finset.mem_of_mem_erase hz))
      have hab_lt : a < b := lt_of_le_of_ne (ha_min b (Finset.mem_of_mem_erase hz))
        fun hab ↦ Finset.ne_of_mem_erase hz (congrArg σ hab.symm)
      have ha1_lt : a.1 + 1 < s := Nat.lt_of_le_of_lt (Fin.lt_def.mp hab_lt) b.isLt
      rw [nextOrderedMag_of_lt x σ ha1_lt]
      exact hord_mono ⟨a.1 + 1, ha1_lt⟩ b hab_lt
    calc
      l1NormOn R x = |x (σ a)| + ∑ z ∈ R.erase (σ a), |x z| := by rw [herase, l1NormOn_def]
      _ ≤ |x (σ a)| + ∑ _z ∈ R.erase (σ a), nextOrderedMag x σ a.1 :=
          add_le_add le_rfl (Finset.sum_le_sum hterm)
      _ = |x (σ a)| + ((R.card : ℝ) - 1) * nextOrderedMag x σ a.1 := by simp [hcard_er]
  exact ⟨a, hσa_mem, hlt_sdiff, hmax, hl1⟩

/-- If every index `b < a` along an injection `σ : Fin s ↪ n` maps into `T`, then `a.1 ≤ T.card`. -/
theorem ordered_min_index_le_card {n : Type*} {s : ℕ} (σ : Fin s ↪ n) {a : Fin s}
    {T : Finset n} (hT : ∀ b : Fin s, b < a → σ b ∈ T) : a.1 ≤ T.card := by
  let f : Fin a.1 ↪ n := ⟨fun i ↦ σ ⟨i.1, Nat.lt_trans i.2 a.2⟩,
    fun _ _ hij ↦ Fin.ext (Fin.mk.inj (σ.injective hij))⟩
  have hsub : Finset.univ.map f ⊆ T := by
    intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    exact hT ⟨i.1, Nat.lt_trans i.2 a.2⟩ (Fin.lt_def.mpr i.2)
  simpa using Finset.card_le_card hsub

private lemma alphaG_add_muG_sub_two_mul_muG (alg : OxxAlg) {μ : ℝ} {k g : ℕ} (hμ0 : 0 ≤ μ)
    (hμ_succ : μ ≤ 1 / ((g : ℝ) + 1)) (h1g_pos : 0 < 1 - (g : ℝ) * μ) :
    alphaG alg μ g + muG alg μ g - 2 * ((k : ℝ) - (g : ℝ)) * muG alg μ g =
      (alphaG alg μ g / (1 - (g : ℝ) * μ)) * (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) := by
  rw [muG_eq_of_le_inv_succ alg hμ0 hμ_succ]; simp only [div_eq_mul_inv]
  have hinv : (1 - (g : ℝ) * μ) * (1 - (g : ℝ) * μ)⁻¹ = 1 := mul_inv_cancel₀ h1g_pos.ne'
  calc
    alphaG alg μ g + μ * (1 - (g : ℝ) * μ)⁻¹ * alphaG alg μ g -
        2 * ((k : ℝ) - (g : ℝ)) * (μ * (1 - (g : ℝ) * μ)⁻¹ * alphaG alg μ g)
      = alphaG alg μ g * ((1 - (g : ℝ) * μ) * (1 - (g : ℝ) * μ)⁻¹) +
          μ * (1 - (g : ℝ) * μ)⁻¹ * alphaG alg μ g -
          2 * ((k : ℝ) - (g : ℝ)) * (μ * (1 - (g : ℝ) * μ)⁻¹ * alphaG alg μ g) := by
        rw [hinv, mul_one]
    _ = (alphaG alg μ g * (1 - (g : ℝ) * μ)⁻¹) *
          (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) := by ring

/-- One-step horizon-1 decay gap criterion: if `Q' ⊂ Qstar`, `μ < 1 / (Q'.card + 1)`, and the
largest unselected entry `|x (σ a)| = linftyNormOn (Qstar \ Q') x` dominates the
step-`(Q'.card + 1)` decay bound plus noise/tail amplification, then every `Oxx` step from `Q'`
selects an atom in `Qstar \ Q'`. -/
theorem oxxStep_mem_sdiff_of_decay_gap {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {w : EuclideanSpace ℝ m} {ε : ℝ} (hw : ‖w‖ ≤ ε) {Q' Qstar : Finset n} (hQ'Q : Q' ⊂ Qstar)
    (hμ_succ : A.mutualCoherence < 1 / ((Q'.card : ℝ) + 1)) {s : ℕ} {σ : Fin s ↪ n}
    {a : Fin s} (hinf : linftyNormOn (Qstar \ Q') x = |x (σ a)|)
    (hl1 : l1NormOn (Qstar \ Q') x ≤
      |x (σ a)| + ((Qstar.card : ℝ) - (Q'.card : ℝ) - 1) * nextOrderedMag x σ a.1)
    (hstep_ineq : |x (σ a)| >
      horizonDecayFactor A.mutualCoherence Qstar.card (Q'.card + 1) * nextOrderedMag x σ a.1 +
        (2 / (alphaG alg A.mutualCoherence Q'.card - muG alg A.mutualCoherence Q'.card)) *
          (ε + l1NormCompl Qstar x))
    {i₀ : n} (hstep : IsOxxStep alg A (linearMeasurement A x w) Q' i₀) :
    i₀ ∈ Qstar \ Q' := by
  set μ := A.mutualCoherence
  set g' := Q'.card
  set k := Qstar.card
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hmul_lt : ((g' : ℝ) + 1) * μ < 1 := (lt_div_iff₀' (by positivity)).mp hμ_succ
  have hg'_lt : (g' : ℝ) * μ < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) g']
  have hdiff_pos : 0 < alphaG alg μ g' - muG alg μ g' := alphaG_sub_muG_pos alg hμ0 hμ_succ
  have hμg'_nonneg : 0 ≤ muG alg μ g' := muG_nonneg alg hμ0 hg'_lt
  have hmul_gt := mul_lt_mul_of_pos_left hstep_ineq hdiff_pos
  have hrhs_eq : (alphaG alg μ g' - muG alg μ g') *
      (horizonDecayFactor μ k (g' + 1) * nextOrderedMag x σ a.1 +
        (2 / (alphaG alg μ g' - muG alg μ g')) * (ε + l1NormCompl Qstar x)) =
      2 * muG alg μ g' * ((k : ℝ) - (g' : ℝ) - 1) * nextOrderedMag x σ a.1 +
        2 * (ε + l1NormCompl Qstar x) := by
    have hdec : horizonDecayFactor μ k (g' + 1) =
        2 * ((k : ℝ) - (g' : ℝ) - 1) * (muG alg μ g' / (alphaG alg μ g' - muG alg μ g')) := by
      rw [horizonDecayFactor_def, muG_div_alphaG_sub_muG alg hμ0 hμ_succ]; push_cast; ring
    rw [hdec, mul_add]; simp only [div_eq_mul_inv]
    have h1 : (alphaG alg μ g' - muG alg μ g') * (2 * ((k : ℝ) - (g' : ℝ) - 1) *
        (muG alg μ g' * (alphaG alg μ g' - muG alg μ g')⁻¹) * nextOrderedMag x σ a.1) =
        ((alphaG alg μ g' - muG alg μ g') * (alphaG alg μ g' - muG alg μ g')⁻¹) *
          (2 * muG alg μ g' * ((k : ℝ) - (g' : ℝ) - 1) * nextOrderedMag x σ a.1) := by ring
    have h2 : (alphaG alg μ g' - muG alg μ g') *
        (2 * (alphaG alg μ g' - muG alg μ g')⁻¹ * (ε + l1NormCompl Qstar x)) =
        ((alphaG alg μ g' - muG alg μ g') * (alphaG alg μ g' - muG alg μ g')⁻¹) *
          (2 * (ε + l1NormCompl Qstar x)) := by ring
    rw [h1, h2, mul_inv_cancel₀ hdiff_pos.ne', one_mul, one_mul]
  rw [hrhs_eq] at hmul_gt
  have hl1_scaled : 2 * muG alg μ g' * l1NormOn (Qstar \ Q') x ≤
      2 * muG alg μ g' * (|x (σ a)| + ((k : ℝ) - (g' : ℝ) - 1) * nextOrderedMag x σ a.1) :=
    mul_le_mul_of_nonneg_left hl1 (by positivity)
  have hineq : 2 * (ε + l1NormCompl Qstar x) <
      (alphaG alg μ g' + muG alg μ g') * linftyNormOn (Qstar \ Q') x -
        2 * muG alg μ g' * l1NormOn (Qstar \ Q') x := by
    calc
      2 * (ε + l1NormCompl Qstar x)
        < (alphaG alg μ g' - muG alg μ g') * |x (σ a)| -
            2 * muG alg μ g' * ((k : ℝ) - (g' : ℝ) - 1) * nextOrderedMag x σ a.1 := by
          linarith only [hmul_gt]
      _ = (alphaG alg μ g' + muG alg μ g') * |x (σ a)| - 2 * muG alg μ g' *
            (|x (σ a)| + ((k : ℝ) - (g' : ℝ) - 1) * nextOrderedMag x σ a.1) := by ring
      _ ≤ (alphaG alg μ g' + muG alg μ g') * linftyNormOn (Qstar \ Q') x -
            2 * muG alg μ g' * l1NormOn (Qstar \ Q') x := by
          rw [hinf]; exact sub_le_sub le_rfl hl1_scaled
  exact oxxStep_mem_sdiff_of_main_ineq hA alg hw hQ'Q hg'_lt hineq hstep

end OrderedHelpers

/-! ### Section 2: Uniform Termination and Coherence Relaxation -/

section UniformAndRelaxation

/-- Uniform successful termination step: if `Q ⊂ Qstar`, `IsSupportedOn x Qstar`, and
`A.mutualCoherence < 1 / (2 * Qstar.card - Q.card - 1)`, then every `Oxx` step from `Q` selects
an index in `Qstar \ Q`. -/
theorem oxxStep_mem_sdiff_of_coherence_lt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Q Qstar : Finset n} (hx : IsSupportedOn x Qstar) (hQQ : Q ⊂ Qstar)
    (hμ : A.mutualCoherence < 1 / (2 * (Qstar.card : ℝ) - (Q.card : ℝ) - 1)) {i₀ : n}
    (hstep : IsOxxStep alg A (noiselessMeasurement A x) Q i₀) :
    i₀ ∈ Qstar \ Q := by
  set μ := A.mutualCoherence
  set k := Qstar.card
  set g := Q.card
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hgk_lt : g < k := Finset.card_lt_card hQQ
  have h1 : (g : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgk_lt
  have hdenom_pos : 0 < 2 * (k : ℝ) - (g : ℝ) - 1 := by
    linarith only [h1, Nat.cast_nonneg (α := ℝ) g]
  have hμ_prod : (2 * (k : ℝ) - (g : ℝ) - 1) * μ < 1 := (lt_div_iff₀' hdenom_pos).mp hμ
  have hμ_succ : μ < 1 / ((g : ℝ) + 1) := by
    rw [lt_div_iff₀' (by positivity)]; nlinarith only [hμ_prod, h1, hμ0]
  have hg_lt : (g : ℝ) * μ < 1 := by
    nlinarith only [(lt_div_iff₀' (by positivity : (0 : ℝ) < (g : ℝ) + 1)).mp hμ_succ, hμ0]
  have hSne : (Qstar \ Q).Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hQQ
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hz2⟩⟩
  obtain ⟨j, hj_mem, hj_eq⟩ := exists_mem_eq_linftyNormOn hSne x
  have hinf_pos : 0 < linftyNormOn (Qstar \ Q) x :=
    hj_eq ▸ abs_pos.mpr (hx.ne_zero_of_mem (Finset.mem_sdiff.mp hj_mem).1)
  have hl1_bd : l1NormOn (Qstar \ Q) x ≤ ((k : ℝ) - (g : ℝ)) * linftyNormOn (Qstar \ Q) x := by
    have hcs : ((Qstar \ Q).card : ℝ) = (k : ℝ) - (g : ℝ) := by
      rw [Finset.card_sdiff_of_subset hQQ.1, Nat.cast_sub (R := ℝ) hgk_lt.le]
    simpa [hcs] using l1NormOn_le_card_mul_linftyNormOn (Qstar \ Q) x
  have hμg_nonneg : 0 ≤ muG alg μ g := muG_nonneg alg hμ0 hg_lt
  have hα_pos : 0 < alphaG alg μ g := alphaG_pos alg hμ0 hg_lt
  have h1g_pos : 0 < 1 - (g : ℝ) * μ := by linarith only [hg_lt]
  have hcoeff_pos : 0 < alphaG alg μ g + muG alg μ g - 2 * ((k : ℝ) - (g : ℝ)) * muG alg μ g := by
    rw [alphaG_add_muG_sub_two_mul_muG alg hμ0 hμ_succ.le h1g_pos]
    have hnum_pos : 0 < 1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ := by linarith only [hμ_prod]
    positivity
  have hstep' : IsOxxStep alg A (linearMeasurement A x 0) Q i₀ := by
    simpa [linearMeasurement_zero] using hstep
  have hineq : (alphaG alg μ g + muG alg μ g) * linftyNormOn (Qstar \ Q) x -
      2 * muG alg μ g * l1NormOn (Qstar \ Q) x > 2 * ((0 : ℝ) + l1NormCompl Qstar x) := by
    rw [l1NormCompl_eq_zero_of_isSupportedOn hx, add_zero, mul_zero]
    have hsc : 2 * muG alg μ g * l1NormOn (Qstar \ Q) x ≤
        2 * muG alg μ g * (((k : ℝ) - (g : ℝ)) * linftyNormOn (Qstar \ Q) x) :=
      mul_le_mul_of_nonneg_left hl1_bd (by positivity)
    calc
      (0 : ℝ) < (alphaG alg μ g + muG alg μ g - 2 * ((k : ℝ) - (g : ℝ)) * muG alg μ g) *
            linftyNormOn (Qstar \ Q) x := mul_pos hcoeff_pos hinf_pos
      _ = (alphaG alg μ g + muG alg μ g) * linftyNormOn (Qstar \ Q) x -
            2 * muG alg μ g * (((k : ℝ) - (g : ℝ)) * linftyNormOn (Qstar \ Q) x) := by ring
      _ ≤ (alphaG alg μ g + muG alg μ g) * linftyNormOn (Qstar \ Q) x -
            2 * muG alg μ g * l1NormOn (Qstar \ Q) x := sub_le_sub le_rfl hsc
  exact oxxStep_mem_sdiff_of_main_ineq hA alg (ε := 0) (by simp) hQQ hg_lt hineq hstep'

/-- Multi-step uniform successful termination: if `IsSupportedOn x Qstar`, `Q ⊂ Qstar` with
`Q.card = g`, and `A.mutualCoherence < 1 / (2 * Qstar.card - g - 1)`, then every `Qstar.card`-step
`Oxx` trace reaching `s g = Q` selects only atoms in `Qstar \ Q` during the remaining
`Qstar.card - g` steps and terminates at `s Qstar.card = Qstar`. -/
theorem oxx_uniform_termination {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Q Qstar : Finset n} (hx : IsSupportedOn x Qstar) (hQQ : Q ⊂ Qstar) {g : ℕ}
    (hg : Q.card = g)
    (hμ : A.mutualCoherence < 1 / (2 * (Qstar.card : ℝ) - (g : ℝ) - 1))
    {s : ℕ → Finset n} (hs : IsOxxTrace alg A (noiselessMeasurement A x) Qstar.card s)
    (hsg : s g = Q) :
    (∀ u ≤ Qstar.card - g, s (g + u) ⊆ Qstar) ∧
      (∀ u < Qstar.card - g, ∀ i₀,
        IsOxxStep alg A (noiselessMeasurement A x) (s (g + u)) i₀ → i₀ ∈ Qstar \ Q) ∧
      s Qstar.card = Qstar := by
  obtain ⟨_, hs_step⟩ := (isOxxTrace_def alg A (noiselessMeasurement A x) Qstar.card s).mp hs
  have hg_lt : g < Qstar.card := hg ▸ Finset.card_lt_card hQQ
  have hind : ∀ u ≤ Qstar.card - g,
      s (g + u) ⊆ Qstar ∧
        ∀ v < u, ∀ i₀,
          IsOxxStep alg A (noiselessMeasurement A x) (s (g + v)) i₀ → i₀ ∈ Qstar \ Q := by
    intro u hu
    induction u with
    | zero => exact ⟨by rw [add_zero, hsg]; exact hQQ.1, fun _ hv ↦ absurd hv (by omega)⟩
    | succ u ih =>
      obtain ⟨hsub_u, hstep_u⟩ := ih (Nat.le_of_succ_le hu)
      have hgu_lt : g + u < Qstar.card := by omega
      have hcard_gu : (s (g + u)).card = g + u := hs.card_eq hgu_lt.le
      have hQ_sub : Q ⊆ s (g + u) := hsg ▸ hs.subset_of_le (Nat.le_add_right g u) hgu_lt.le
      have hssub : s (g + u) ⊂ Qstar := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_u, fun heq ↦ by rw [heq] at hcard_gu; omega⟩
      have hden_pos : 0 < 2 * (Qstar.card : ℝ) - ((s (g + u)).card : ℝ) - 1 := by
        have h1 : ((s (g + u)).card : ℝ) + 1 ≤ (Qstar.card : ℝ) := by
          exact_mod_cast (hcard_gu ▸ hgu_lt)
        linarith only [h1, Nat.cast_nonneg (α := ℝ) (s (g + u)).card]
      have hden_le : 2 * (Qstar.card : ℝ) - ((s (g + u)).card : ℝ) - 1 ≤
          2 * (Qstar.card : ℝ) - (g : ℝ) - 1 := by
        have h1 : (g : ℝ) ≤ (s (g + u)).card := by
          rw [hcard_gu]; exact_mod_cast Nat.le_add_right g u
        linarith only [h1]
      have hμ_gu : A.mutualCoherence < 1 / (2 * (Qstar.card : ℝ) - ((s (g + u)).card : ℝ) - 1) :=
        hμ.trans_le (one_div_le_one_div_of_le hden_pos hden_le)
      obtain ⟨j, hj_step, hj_next⟩ := hs_step (g + u) hgu_lt
      have hj_mem : j ∈ Qstar :=
        (Finset.mem_sdiff.mp (oxxStep_mem_sdiff_of_coherence_lt hA alg hx hssub hμ_gu hj_step)).1
      refine ⟨?_, fun v hv i₀ hi₀ ↦ ?_⟩
      · rw [← Nat.add_assoc, hj_next]
        exact Finset.insert_subset_iff.mpr ⟨hj_mem, hsub_u⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hv_lt | rfl
        · exact hstep_u v hv_lt i₀ hi₀
        · have hi₀_sdiff := oxxStep_mem_sdiff_of_coherence_lt hA alg hx hssub hμ_gu hi₀
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi₀_sdiff).1,
            fun hi₀Q ↦ (Finset.mem_sdiff.mp hi₀_sdiff).2 (hQ_sub hi₀Q)⟩
  have hsub_all : ∀ u ≤ Qstar.card - g, s (g + u) ⊆ Qstar := fun u hu ↦ (hind u hu).1
  have hstep_all := (hind (Qstar.card - g) le_rfl).2
  have hsk_sub : s Qstar.card ⊆ Qstar := by
    simpa [Nat.add_sub_of_le hg_lt.le] using hsub_all (Qstar.card - g) le_rfl
  exact ⟨hsub_all, hstep_all, Finset.eq_of_subset_of_card_le hsk_sub (hs.card_eq le_rfl).ge⟩

/-- Coherence relaxation for non-flat sparse vectors: if `IsSupportedOn x Qstar` and
`¬ IsFlatOn x Qstar`, there exists `μstar > 1 / (2 * Qstar.card - 1)` such that `Oxx` recovers
`Qstar` in `Qstar.card` steps for every unit-norm dictionary `A` with
`A.mutualCoherence < μstar`. -/
theorem exists_relaxed_coherence_of_not_flat {n : Type*} [Fintype n] [DecidableEq n]
    {x : n → ℝ} {Qstar : Finset n} (hx : IsSupportedOn x Qstar) (hnotflat : ¬ IsFlatOn x Qstar) :
    ∃ μstar : ℝ, 1 / (2 * (Qstar.card : ℝ) - 1) < μstar ∧
      ∀ {m : Type*} [Fintype m] (A : Matrix m n ℝ),
        IsUnitNormDictionary A → A.mutualCoherence < μstar →
        ∀ alg : OxxAlg, OxxRecoversSupport alg A (noiselessMeasurement A x) Qstar := by
  set k := Qstar.card
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hle1 : Qstar.card ≤ 1 := by omega
    exact hnotflat (isFlatOn_iff.mpr fun i hi j hj ↦ by rw [Finset.card_le_one.mp hle1 i hi j hj])
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < k := by linarith only [hk_real]
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith only [hk_real]
  have h2k2_pos : (0 : ℝ) < 2 * (k : ℝ) - 2 := by linarith only [hk_real]
  have hQpos : 0 < Qstar.card := lt_of_lt_of_le (by decide) hk2
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := exists_mem_eq_linftyNormOn (Finset.card_pos.mp hQpos) x
  have hinf_pos : 0 < linftyNormOn Qstar x := hj₀_eq ▸ abs_pos.mpr (hx.ne_zero_of_mem hj₀_mem)
  have hl1_lt : l1NormOn Qstar x < (k : ℝ) * linftyNormOn Qstar x := by
    have hex_ne : ∃ i ∈ Qstar, |x i| ≠ linftyNormOn Qstar x := by
      by_contra hall; push Not at hall
      exact hnotflat (isFlatOn_iff.mpr fun i hi j hj ↦ by rw [hall i hi, hall j hj])
    obtain ⟨i, hi_mem, hi_ne⟩ := hex_ne
    calc
      l1NormOn Qstar x = ∑ z ∈ Qstar, |x z| := l1NormOn_def Qstar x
      _ < ∑ _z ∈ Qstar, linftyNormOn Qstar x := Finset.sum_lt_sum
          (fun z hz ↦ le_linftyNormOn hz x)
          ⟨i, hi_mem, lt_of_le_of_ne (le_linftyNormOn hi_mem x) hi_ne⟩
      _ = (k : ℝ) * linftyNormOn Qstar x := by simp [k]
  have hinf_le_l1 : linftyNormOn Qstar x ≤ l1NormOn Qstar x := by
    rw [← hj₀_eq, l1NormOn_def]
    exact Finset.single_le_sum (f := fun z ↦ |x z|) (fun _ _ ↦ abs_nonneg _) hj₀_mem
  have hl1_pos : 0 < l1NormOn Qstar x := hinf_pos.trans_le hinf_le_l1
  let ρ : ℝ := linftyNormOn Qstar x / l1NormOn Qstar x
  have hρ_gt : 1 / (k : ℝ) < ρ := by
    rw [div_lt_div_iff₀ hk_pos hl1_pos, one_mul, mul_comm]; exact hl1_lt
  have hρ_le : ρ ≤ 1 := (div_le_one hl1_pos).mpr hinf_le_l1
  have h2ρ_pos : 0 < 2 - ρ := by linarith only [hρ_le]
  have hρ_ratio_gt : 1 / (2 * (k : ℝ) - 1) < ρ / (2 - ρ) := by
    rw [div_lt_div_iff₀ h2k1_pos h2ρ_pos, one_mul]
    linarith only [(div_lt_iff₀' hk_pos).mp hρ_gt]
  have h2k2_gt : 1 / (2 * (k : ℝ) - 1) < 1 / (2 * (k : ℝ) - 2) :=
    one_div_lt_one_div_of_lt h2k2_pos (by linarith only [hk_real])
  refine ⟨min (ρ / (2 - ρ)) (1 / (2 * (k : ℝ) - 2)), lt_min hρ_ratio_gt h2k2_gt, ?_⟩
  intro m _ A hA hμ alg
  refine oxxRecoversSupport_of_step fun Q hQQ i₀ hstep ↦ ?_
  by_cases hQempty : Q = ∅
  · subst hQempty
    have hμ0 : 0 ≤ A.mutualCoherence := A.mutualCoherence_nonneg
    have hμ_ρ : A.mutualCoherence < ρ / (2 - ρ) := lt_of_lt_of_le hμ (min_le_left _ _)
    have hμ_le1 : A.mutualCoherence ≤ 1 :=
      (hμ_ρ.trans_le ((div_le_one h2ρ_pos).mpr (by linarith only [hρ_le]))).le
    have hgap_ρ : 2 * A.mutualCoherence < (1 + A.mutualCoherence) * ρ := by
      linarith only [(lt_div_iff₀ h2ρ_pos).mp hμ_ρ]
    have hgap_norm : 2 * A.mutualCoherence * l1NormOn Qstar x <
        (1 + A.mutualCoherence) * linftyNormOn Qstar x := by
      have h := mul_lt_mul_of_pos_right hgap_ρ hl1_pos
      have hrhs : (1 + A.mutualCoherence) * ρ * l1NormOn Qstar x =
          (1 + A.mutualCoherence) * linftyNormOn Qstar x := by
        simp only [ρ]; rw [mul_assoc, div_mul_cancel₀ _ hl1_pos.ne']
      linarith only [h, hrhs]
    have hineq :
        (alphaG alg A.mutualCoherence (∅ : Finset n).card +
            muG alg A.mutualCoherence (∅ : Finset n).card) *
            linftyNormOn (Qstar \ ∅) x -
          2 * muG alg A.mutualCoherence (∅ : Finset n).card * l1NormOn (Qstar \ ∅) x >
        2 * ((0 : ℝ) + l1NormCompl Qstar x) := by
      rw [Finset.card_empty, alphaG_zero alg hμ0, muG_zero alg hμ0 hμ_le1, Finset.sdiff_empty,
        l1NormCompl_eq_zero_of_isSupportedOn hx, add_zero, mul_zero]
      linarith only [hgap_norm]
    have hstep' : IsOxxStep alg A (linearMeasurement A x 0) ∅ i₀ := by
      simpa [linearMeasurement_zero] using hstep
    exact oxxStep_mem_sdiff_of_main_ineq hA alg (ε := 0) (by simp) hQQ (by simp) hineq hstep'
  · have hQ_pos : 1 ≤ Q.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQempty)
    have hQ_lt : Q.card < k := Finset.card_lt_card hQQ
    have hdenom_pos : 0 < 2 * (k : ℝ) - (Q.card : ℝ) - 1 := by
      have h1 : (Q.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hQ_lt
      linarith only [h1, Nat.cast_nonneg (α := ℝ) Q.card]
    have hdenom_le : 2 * (k : ℝ) - (Q.card : ℝ) - 1 ≤ 2 * (k : ℝ) - 2 := by
      have h1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ_pos
      linarith only [h1]
    have hμ_lt : A.mutualCoherence < 1 / (2 * (k : ℝ) - (Q.card : ℝ) - 1) :=
      lt_of_lt_of_le (lt_of_lt_of_le hμ (min_le_right _ _))
        (one_div_le_one_div_of_le hdenom_pos hdenom_le)
    exact oxxStep_mem_sdiff_of_coherence_lt hA alg hx hQQ hμ_lt hstep

end UniformAndRelaxation

/-! ### Section 3: Noisy Compressible and Noiseless `k`-Step Recovery Theorems -/

section GlobalRecovery

/-- Noisy compressible `k`-step recovery under horizon-1 decay: if `μ < 1 / k` and
`|x (σ i)| > horizonDecayFactor μ k (i + 1) * nextOrderedMag x σ i + 2 γ_k (ε + ‖x_{Q*ᶜ}‖_1)`
for all `i : Fin k`, then `Oxx` recovers `Qstar` in `k` steps from `y = A x + w` (`‖w‖ ≤ ε`). -/
theorem oxx_noisy_decay_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {w : EuclideanSpace ℝ m} {ε : ℝ} (hw : ‖w‖ ≤ ε) {Qstar : Finset n} {k : ℕ}
    (hk : 1 ≤ k) (hcard : Qstar.card = k) {σ : Fin k ↪ n}
    (hord : IsOrderedEnumeration x Qstar σ) (hμ : A.mutualCoherence < 1 / (k : ℝ))
    (hdecay : ∀ i : Fin k,
      |x (σ i)| > horizonDecayFactor A.mutualCoherence k (i.1 + 1) * nextOrderedMag x σ i.1 +
        2 * gammaK alg A.mutualCoherence k * (ε + l1NormCompl Qstar x)) :
    OxxRecoversSupport alg A (linearMeasurement A x w) Qstar := by
  set μ := A.mutualCoherence
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hkmul : (k : ℝ) * μ < 1 := (lt_div_iff₀' (Nat.cast_pos.mpr hk)).mp hμ
  have htotal0 : 0 ≤ ε + l1NormCompl Qstar x :=
    add_nonneg ((norm_nonneg w).trans hw) (l1NormCompl_nonneg Qstar x)
  refine oxxRecoversSupport_of_step fun Q hQQ i₀ hstep ↦ ?_
  set g := Q.card
  have hgk_lt : g < k := by rw [← hcard]; exact Finset.card_lt_card hQQ
  have hμ_succ : μ < 1 / ((g : ℝ) + 1) := by
    rw [lt_div_iff₀' (by positivity)]
    have hg1_le : (g : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgk_lt
    nlinarith only [hkmul, hg1_le, hμ0]
  have hRne : (Qstar \ Q).Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hQQ
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hz2⟩⟩
  obtain ⟨a, _, ha_lt, ha_inf, ha_l1⟩ :=
    exists_min_index_of_ordered_subset hord Finset.sdiff_subset hRne
  have ha_le_g : a.1 ≤ g := ordered_min_index_le_card σ fun b hb ↦ by
    have hb_sdiff := ha_lt b hb
    rwa [Finset.sdiff_sdiff_eq_self hQQ.1] at hb_sdiff
  have hdec_le : horizonDecayFactor μ k (g + 1) ≤ horizonDecayFactor μ k (a.1 + 1) :=
    horizonDecayFactor_anti_of_lt_inv hμ0 hμ (Nat.add_le_add_right ha_le_g 1) hgk_lt
  have hgamma_ge : 1 / (alphaG alg μ g - muG alg μ g) ≤ gammaK alg μ k :=
    inv_alphaG_sub_muG_le_gammaK alg hk (Nat.le_pred_of_lt hgk_lt) hμ0 hμ
  have hterm1 : horizonDecayFactor μ k (g + 1) * nextOrderedMag x σ a.1 ≤
      horizonDecayFactor μ k (a.1 + 1) * nextOrderedMag x σ a.1 :=
    mul_le_mul_of_nonneg_right hdec_le (nextOrderedMag_nonneg x σ a.1)
  have hterm2 : (2 / (alphaG alg μ g - muG alg μ g)) * (ε + l1NormCompl Qstar x) ≤
      2 * gammaK alg μ k * (ε + l1NormCompl Qstar x) := by
    have h2 : 2 / (alphaG alg μ g - muG alg μ g) ≤ 2 * gammaK alg μ k := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hgamma_ge (zero_le_two (α := ℝ))
    exact mul_le_mul_of_nonneg_right h2 htotal0
  have hstep_ineq : |x (σ a)| >
      horizonDecayFactor A.mutualCoherence Qstar.card (Q.card + 1) * nextOrderedMag x σ a.1 +
        (2 / (alphaG alg A.mutualCoherence Q.card - muG alg A.mutualCoherence Q.card)) *
          (ε + l1NormCompl Qstar x) := by
    rw [hcard]; exact lt_of_le_of_lt (add_le_add hterm1 hterm2) (hdecay a)
  have hl1_cast : l1NormOn (Qstar \ Q) x ≤
      |x (σ a)| + ((Qstar.card : ℝ) - (g : ℝ) - 1) * nextOrderedMag x σ a.1 := by
    have hcs : ((Qstar \ Q).card : ℝ) = (Qstar.card : ℝ) - (g : ℝ) := by
      rw [Finset.card_sdiff_of_subset hQQ.1, Nat.cast_sub (R := ℝ) (Finset.card_le_card hQQ.1)]
    rwa [hcs] at ha_l1
  exact oxxStep_mem_sdiff_of_decay_gap hA alg hw hQQ hμ_succ ha_inf.symm hl1_cast hstep_ineq hstep

/-- Noisy compressible `k`-step coherence recovery: if `μ < 1 / (2k - 1)` and
`|x (σ i)| > 2 (‖x_{Q*ᶜ}‖_1 + ε) / (1 - (2k - (i + 1)) μ)` for all `i : Fin k`, then `Oxx`
recovers `Qstar` in `k` steps from `y = A x + w` (`‖w‖ ≤ ε`). -/
theorem oxx_noisy_coherence_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {w : EuclideanSpace ℝ m} {ε : ℝ} (hw : ‖w‖ ≤ ε) {Qstar : Finset n} {k : ℕ}
    (hk : 1 ≤ k) (hcard : Qstar.card = k) {σ : Fin k ↪ n}
    (hord : IsOrderedEnumeration x Qstar σ) (hμ : A.mutualCoherence < 1 / (2 * (k : ℝ) - 1))
    (hmag : ∀ i : Fin k,
      |x (σ i)| > 2 * (l1NormCompl Qstar x + ε) /
        (1 - (2 * (k : ℝ) - ((i.1 : ℝ) + 1)) * A.mutualCoherence)) :
    OxxRecoversSupport alg A (linearMeasurement A x w) Qstar := by
  set μ := A.mutualCoherence
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k1_mul : (2 * (k : ℝ) - 1) * μ < 1 := (lt_div_iff₀' (by linarith only [hk_pos])).mp hμ
  have hord_mono := (isOrderedEnumeration_iff.mp hord).2.1
  refine oxxRecoversSupport_of_step fun Q hQQ i₀ hstep ↦ ?_
  set g := Q.card
  have hgk_lt : g < k := by rw [← hcard]; exact Finset.card_lt_card hQQ
  have hg1_le : (g : ℝ) + 1 ≤ 2 * (k : ℝ) - (g : ℝ) - 1 := by
    have h1 : (g : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgk_lt
    linarith only [h1]
  have h2kg_mul : (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ < 1 := by
    nlinarith only [h2k1_mul, Nat.cast_nonneg (α := ℝ) g, hμ0]
  have hμ_succ : μ < 1 / ((g : ℝ) + 1) := by
    rw [lt_div_iff₀' (by positivity)]; nlinarith only [h2kg_mul, hg1_le, hμ0]
  have hg_lt : (g : ℝ) * μ < 1 := by
    nlinarith only [(lt_div_iff₀' (by positivity : (0 : ℝ) < (g : ℝ) + 1)).mp hμ_succ, hμ0]
  have hRne : (Qstar \ Q).Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hQQ
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hz2⟩⟩
  obtain ⟨a, _, ha_lt, ha_inf, _⟩ :=
    exists_min_index_of_ordered_subset hord Finset.sdiff_subset hRne
  have ha_le_g : a.1 ≤ g := ordered_min_index_le_card σ fun b hb ↦ by
    have hb_sdiff := ha_lt b hb
    rwa [Finset.sdiff_sdiff_eq_self hQQ.1] at hb_sdiff
  have hxg_le_inf : |x (σ ⟨g, hgk_lt⟩)| ≤ linftyNormOn (Qstar \ Q) x :=
    ha_inf ▸ hord_mono a ⟨g, hgk_lt⟩ ha_le_g
  have hl1_bd : l1NormOn (Qstar \ Q) x ≤ ((k : ℝ) - (g : ℝ)) * linftyNormOn (Qstar \ Q) x := by
    have hcs : ((Qstar \ Q).card : ℝ) = (k : ℝ) - (g : ℝ) := by
      rw [Finset.card_sdiff_of_subset hQQ.1, hcard, Nat.cast_sub (R := ℝ) hgk_lt.le]
    simpa [hcs] using l1NormOn_le_card_mul_linftyNormOn (Qstar \ Q) x
  have hμg_nonneg : 0 ≤ muG alg μ g := muG_nonneg alg hμ0 hg_lt
  have h1g_pos : 0 < 1 - (g : ℝ) * μ := by linarith only [hg_lt]
  have hratio_ge : 1 ≤ alphaG alg μ g / (1 - (g : ℝ) * μ) :=
    (one_le_div h1g_pos).mpr (one_sub_mul_le_alphaG alg hμ0 hg_lt)
  have h2kg_pos : 0 < 1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ := by linarith only [h2kg_mul]
  have hcoeff_eq := alphaG_add_muG_sub_two_mul_muG alg (k := k) hμ0 hμ_succ.le h1g_pos
  have hmag_g : 2 * (l1NormCompl Qstar x + ε) <
      (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * |x (σ ⟨g, hgk_lt⟩)| := by
    have h0 : 2 * (l1NormCompl Qstar x + ε) / (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) <
        |x (σ ⟨g, hgk_lt⟩)| := hmag ⟨g, hgk_lt⟩
    linarith only [(div_lt_iff₀ h2kg_pos).mp h0]
  have hineq :
      (alphaG alg μ g + muG alg μ g) * linftyNormOn (Qstar \ Q) x -
        2 * muG alg μ g * l1NormOn (Qstar \ Q) x > 2 * (ε + l1NormCompl Qstar x) := by
    have hl1_scaled : 2 * muG alg μ g * l1NormOn (Qstar \ Q) x ≤
        2 * muG alg μ g * (((k : ℝ) - (g : ℝ)) * linftyNormOn (Qstar \ Q) x) :=
      mul_le_mul_of_nonneg_left hl1_bd (by positivity)
    have hprod_ge : (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * |x (σ ⟨g, hgk_lt⟩)| ≤
        (alphaG alg μ g / (1 - (g : ℝ) * μ)) *
          (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * linftyNormOn (Qstar \ Q) x := by
      calc
        (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * |x (σ ⟨g, hgk_lt⟩)|
          ≤ 1 * ((1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * linftyNormOn (Qstar \ Q) x) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hxg_le_inf h2kg_pos.le
        _ ≤ (alphaG alg μ g / (1 - (g : ℝ) * μ)) *
              ((1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * linftyNormOn (Qstar \ Q) x) :=
            mul_le_mul_of_nonneg_right hratio_ge
              (mul_nonneg h2kg_pos.le (linftyNormOn_nonneg (Qstar \ Q) x))
        _ = (alphaG alg μ g / (1 - (g : ℝ) * μ)) *
              (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * linftyNormOn (Qstar \ Q) x := by ring
    calc
      2 * (ε + l1NormCompl Qstar x) = 2 * (l1NormCompl Qstar x + ε) := by ring
      _ < (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * |x (σ ⟨g, hgk_lt⟩)| := hmag_g
      _ ≤ (alphaG alg μ g / (1 - (g : ℝ) * μ)) *
            (1 - (2 * (k : ℝ) - ((g : ℝ) + 1)) * μ) * linftyNormOn (Qstar \ Q) x := hprod_ge
      _ = (alphaG alg μ g + muG alg μ g) * linftyNormOn (Qstar \ Q) x -
            2 * muG alg μ g * (((k : ℝ) - (g : ℝ)) * linftyNormOn (Qstar \ Q) x) := by
          rw [← hcoeff_eq]; ring
      _ ≤ (alphaG alg μ g + muG alg μ g) * linftyNormOn (Qstar \ Q) x -
            2 * muG alg μ g * l1NormOn (Qstar \ Q) x := sub_le_sub le_rfl hl1_scaled
  exact oxxStep_mem_sdiff_of_main_ineq hA alg hw hQQ hg_lt hineq hstep

/-- Uniform noisy sparse recovery (extending the Donoho–Elad–Temlyakov guarantee to both OMP and
OLS): if `IsSupportedOn x Qstar`, `1 ≤ Qstar.card`, `‖w‖ ≤ ε`, `μ < 1 / (2 Qstar.card - 1)`, and
`|x i| > 2 ε / (1 - (2 Qstar.card - 1) μ)` for all `i ∈ Qstar`, then `Oxx` recovers `Qstar` in
`Qstar.card` steps. -/
theorem oxx_noisy_sparse_uniform_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {w : EuclideanSpace ℝ m} {ε : ℝ} (hw : ‖w‖ ≤ ε) {Qstar : Finset n}
    (hx : IsSupportedOn x Qstar) (hk : 1 ≤ Qstar.card)
    (hμ : A.mutualCoherence < 1 / (2 * (Qstar.card : ℝ) - 1))
    (hmag : ∀ i ∈ Qstar,
      |x i| > 2 * ε / (1 - (2 * (Qstar.card : ℝ) - 1) * A.mutualCoherence)) :
    OxxRecoversSupport alg A (linearMeasurement A x w) Qstar := by
  obtain ⟨σ, hord⟩ := exists_isOrderedEnumeration (fun i hi ↦ hx.ne_zero_of_mem hi)
  have hord_map : Finset.map σ Finset.univ = Qstar := (isOrderedEnumeration_iff.mp hord).1
  have hμ0 : 0 ≤ A.mutualCoherence := A.mutualCoherence_nonneg
  have hε0 : 0 ≤ ε := (norm_nonneg w).trans hw
  have hk1 : (1 : ℝ) ≤ Qstar.card := by exact_mod_cast hk
  have h2k1_mul : (2 * (Qstar.card : ℝ) - 1) * A.mutualCoherence < 1 :=
    (lt_div_iff₀' (by linarith only [hk1])).mp hμ
  have hden_pos : 0 < 1 - (2 * (Qstar.card : ℝ) - 1) * A.mutualCoherence := by
    linarith only [h2k1_mul]
  refine oxx_noisy_coherence_recovery hA alg hw hk rfl hord hμ fun i ↦ ?_
  have hi_mem : σ i ∈ Qstar := (Finset.ext_iff.mp hord_map (σ i)).mp
    (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hden_le : 1 - (2 * (Qstar.card : ℝ) - 1) * A.mutualCoherence ≤
      1 - (2 * (Qstar.card : ℝ) - ((i.1 : ℝ) + 1)) * A.mutualCoherence := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) i.1, hμ0]
  have hdiv_le : 2 * (l1NormCompl Qstar x + ε) /
      (1 - (2 * (Qstar.card : ℝ) - ((i.1 : ℝ) + 1)) * A.mutualCoherence) ≤
      2 * ε / (1 - (2 * (Qstar.card : ℝ) - 1) * A.mutualCoherence) := by
    rw [l1NormCompl_eq_zero_of_isSupportedOn hx, zero_add]
    exact div_le_div_of_nonneg_left (by linarith only [hε0]) hden_pos hden_le
  exact lt_of_le_of_lt hdiv_le (hmag (σ i) hi_mem)

/-- Noiseless `k`-step recovery under horizon-1 decay: if `IsSupportedOn x Qstar`, `μ < 1 / k`,
and `|x (σ i)| > horizonDecayFactor μ k (i + 1) * |x (σ (i + 1))|` for all `i < k - 1`, then `Oxx`
recovers `Qstar` in `k` steps from `noiselessMeasurement A x`. -/
theorem oxx_noiseless_decay_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Qstar : Finset n} (hx : IsSupportedOn x Qstar) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Qstar.card = k) {σ : Fin k ↪ n} (hord : IsOrderedEnumeration x Qstar σ)
    (hμ : A.mutualCoherence < 1 / (k : ℝ))
    (hdecay : ∀ i : Fin (k - 1),
      |x (σ ⟨i.1, by omega⟩)| >
        horizonDecayFactor A.mutualCoherence k (i.1 + 1) * |x (σ ⟨i.1 + 1, by omega⟩)|) :
    OxxRecoversSupport alg A (noiselessMeasurement A x) Qstar := by
  have hord_pos : ∀ a : Fin k, 0 < |x (σ a)| := (isOrderedEnumeration_iff.mp hord).2.2
  have hrec := oxx_noisy_decay_recovery hA alg (w := (0 : EuclideanSpace ℝ m)) (ε := 0)
    (by simp) hk hcard hord hμ fun i ↦ ?_
  · simpa [linearMeasurement_zero] using hrec
  · rw [l1NormCompl_eq_zero_of_isSupportedOn hx, add_zero, mul_zero, add_zero]
    by_cases hi : i.1 < k - 1
    · have hi1 : i.1 + 1 < k := by omega
      rw [nextOrderedMag_of_lt x σ hi1]; exact hdecay ⟨i.1, hi⟩
    · have hik : i.1 + 1 = k := by omega
      rw [hik, horizonDecayFactor_self, zero_mul]; exact hord_pos i

/-- Dyadic-decay `k`-step recovery: if `IsSupportedOn x Qstar`, `μ < 1 / k`, and
`|x (σ i)| > 2 * |x (σ (i + 1))|` for all `i < k - 1`, then `Oxx` recovers `Qstar` in `k` steps
from `noiselessMeasurement A x`. -/
theorem oxx_dyadic_decay_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Qstar : Finset n} (hx : IsSupportedOn x Qstar) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Qstar.card = k) {σ : Fin k ↪ n} (hord : IsOrderedEnumeration x Qstar σ)
    (hμ : A.mutualCoherence < 1 / (k : ℝ))
    (hdecay : ∀ i : Fin (k - 1), |x (σ ⟨i.1, by omega⟩)| > 2 * |x (σ ⟨i.1 + 1, by omega⟩)|) :
    OxxRecoversSupport alg A (noiselessMeasurement A x) Qstar := by
  have hμ0 : 0 ≤ A.mutualCoherence := A.mutualCoherence_nonneg
  have hkmul : (k : ℝ) * A.mutualCoherence < 1 := (lt_div_iff₀' (Nat.cast_pos.mpr hk)).mp hμ
  refine oxx_noiseless_decay_recovery hA alg hx hk hcard hord hμ fun i ↦ ?_
  have hi1_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ k by omega)
  have hden_pos : 0 < 1 - ((i.1 + 1 : ℕ) : ℝ) * A.mutualCoherence := by
    nlinarith only [hkmul, hi1_le, hμ0]
  have hdec_le : horizonDecayFactor A.mutualCoherence k (i.1 + 1) ≤ 2 := by
    rw [horizonDecayFactor_def, div_le_iff₀ hden_pos]; push_cast; nlinarith only [hkmul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdec_le (abs_nonneg _)) (hdecay i)

end GlobalRecovery

end Papers.arxiv_1401_7533
