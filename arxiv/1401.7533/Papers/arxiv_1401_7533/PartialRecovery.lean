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

public import Papers.arxiv_1401_7533.SufficientConditions

/-!
# Partial Support Recovery and Successful Termination for OMP and OLS

Formalizes intermediate-iteration partial support recovery and successful termination guarantees for
Orthogonal Matching Pursuit (OMP) and Orthogonal Least Squares (OLS) (`Oxx`) in the noiseless
sparse observation model, covering both the sub-critical (`μ < 1 / k`) and super-critical
(`1 / k ≤ μ < 1 / (g + r)`) mutual-coherence regimes together with the first-`p`-steps and
top-`p`-components corollaries.

## Main declarations

- `Papers.arxiv_1401_7533.topUnselected`: finite set of the `p` largest-magnitude unselected
  atoms along an ordered enumeration `σ`.
- `Papers.arxiv_1401_7533.oxxStep_mem_sdiff_of_partial_lt_inv_k`,
  `Papers.arxiv_1401_7533.oxx_partial_recovery_of_lt_inv_k`: one-step and multi-step partial
  support recovery and successful termination when `μ < 1 / k`.
- `Papers.arxiv_1401_7533.oxxStep_mem_sdiff_of_partial_ge_inv_k`,
  `Papers.arxiv_1401_7533.oxx_partial_recovery_of_ge_inv_k`: one-step and multi-step partial
  support recovery when `1 / k ≤ μ < 1 / (g + r)`.
- `Papers.arxiv_1401_7533.oxx_first_p_steps_in_support`,
  `Papers.arxiv_1401_7533.oxx_until_top_p_selected`: partial support recovery during the first
  `p` steps (`μ < 1 / p`) and until all `p` largest components are selected (`μ < 1 / k`).

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `th:mainresult3` / `th:th3.a`–`th:th3.d` (lines 1151–1180, 2125–2250): `topUnselected`,
  `oxxStep_mem_sdiff_of_partial_lt_inv_k`, `oxx_partial_recovery_of_lt_inv_k`,
  `oxxStep_mem_sdiff_of_partial_ge_inv_k`, `oxx_partial_recovery_of_ge_inv_k`.
- `corr:partial_recovery` (lines 1319–1322) and `corr:partial_recovery2` (lines 1346–1350):
  `oxx_first_p_steps_in_support`, `oxx_until_top_p_selected`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace

section PartialRecovery

/-- Indices of the `p` largest-magnitude entries enumerated by `σ : Fin s ↪ n`. -/
def topUnselected {n : Type*} {s : ℕ} (σ : Fin s ↪ n) (p : ℕ) : Finset n :=
  (Finset.univ.filter fun a : Fin s ↦ a.1 < p).map σ

theorem topUnselected_def {n : Type*} {s : ℕ} (σ : Fin s ↪ n) (p : ℕ) :
    topUnselected σ p = (Finset.univ.filter fun a : Fin s ↦ a.1 < p).map σ := by rfl

@[simp]
theorem mem_topUnselected_iff {n : Type*} {s : ℕ} (σ : Fin s ↪ n) (p : ℕ) (z : n) :
    z ∈ topUnselected σ p ↔ ∃ a : Fin s, a.1 < p ∧ σ a = z := by
  simp [topUnselected_def]

/-- When `p ≤ s`, `topUnselected σ p` has cardinality `p`. -/
theorem card_topUnselected {n : Type*} {s : ℕ} (σ : Fin s ↪ n) {p : ℕ} (hp : p ≤ s) :
    (topUnselected σ p).card = p := by
  let f : Fin p ↪ Fin s := ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩,
    fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  have hfilt : (Finset.univ.filter fun a : Fin s ↦ a.1 < p) = Finset.univ.map f := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ha ↦ ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [topUnselected_def, Finset.card_map, hfilt, Finset.card_map, Finset.card_fin]

/-- Every index in `topUnselected σ p` belongs to the enumerated set `S`. -/
theorem topUnselected_subset {n : Type*} {x : n → ℝ} {S : Finset n} {s : ℕ}
    {σ : Fin s ↪ n} (hord : IsOrderedEnumeration x S σ) (p : ℕ) :
    topUnselected σ p ⊆ S := by
  intro z hz
  obtain ⟨a, -, rfl⟩ := (mem_topUnselected_iff σ p z).mp hz
  exact (isOrderedEnumeration_iff.mp hord).1 ▸ Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩

private lemma exists_min_unselected_top {n : Type*} [DecidableEq n] {x : n → ℝ}
    {Q Q' Qstar : Finset n} {s p : ℕ} {σ : Fin s ↪ n} (hord : IsOrderedEnumeration x (Qstar \ Q) σ)
    (hQQ' : Q ⊆ Q') (hQ'Q : Q' ⊂ Qstar) (hnot : ¬ (topUnselected σ p ⊆ Q')) :
    ∃ a : Fin s, a.1 < p ∧ a.1 ≤ Q'.card - Q.card ∧ linftyNormOn (Qstar \ Q') x = |x (σ a)| ∧
      l1NormOn (Qstar \ Q') x ≤
        |x (σ a)| + ((Qstar.card : ℝ) - (Q'.card : ℝ) - 1) * nextOrderedMag x σ a.1 := by
  have hRsub : Qstar \ Q' ⊆ Qstar \ Q := fun z hz ↦ Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hz).1, fun hzQ ↦ (Finset.mem_sdiff.mp hz).2 (hQQ' hzQ)⟩
  have hRne : (Qstar \ Q').Nonempty := by
    obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hQ'Q
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hz1, hz2⟩⟩
  obtain ⟨a, _, ha_lt, ha_inf, ha_l1⟩ := exists_min_index_of_ordered_subset hord hRsub hRne
  have ha_le : a.1 ≤ Q'.card - Q.card := by
    have hle : a.1 ≤ (Q' \ Q).card := ordered_min_index_le_card σ fun b hb ↦ by
      have hb_mem := (Finset.mem_sdiff.mp (ha_lt b hb)).1
      have hb_notR := (Finset.mem_sdiff.mp (ha_lt b hb)).2
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hb_mem).2⟩
      by_contra hbQ'
      exact hb_notR (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb_mem).1, hbQ'⟩)
    rwa [Finset.card_sdiff_of_subset hQQ'] at hle
  have ha_lt_p : a.1 < p := by
    rw [Finset.subset_iff] at hnot; push Not at hnot
    obtain ⟨z, hz_top, hz_notQ'⟩ := hnot
    obtain ⟨b, hb_lt, rfl⟩ := (mem_topUnselected_iff σ p z).mp hz_top
    have hb_mem : σ b ∈ Qstar \ Q :=
      (isOrderedEnumeration_iff.mp hord).1 ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
    have hb_R : σ b ∈ Qstar \ Q' :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb_mem).1, hz_notQ'⟩
    have ha_min : a ≤ b := by
      by_contra hlt_ba
      exact (Finset.mem_sdiff.mp (ha_lt b (lt_of_not_ge hlt_ba))).2 hb_R
    exact lt_of_le_of_lt ha_min hb_lt
  have hl1_cast : l1NormOn (Qstar \ Q') x ≤
      |x (σ a)| + ((Qstar.card : ℝ) - (Q'.card : ℝ) - 1) * nextOrderedMag x σ a.1 := by
    have hcs : ((Qstar \ Q').card : ℝ) = (Qstar.card : ℝ) - (Q'.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hQ'Q.1, Nat.cast_sub (R := ℝ) (Finset.card_le_card hQ'Q.1)]
    rwa [hcs] at ha_l1
  exact ⟨a, ha_lt_p, ha_le, ha_inf.symm, hl1_cast⟩

private lemma oxx_partial_trace_induction {m n : Type*} [Fintype m] [DecidableEq n]
    {alg : OxxAlg} {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {Q Qstar T : Finset n}
    {k g N : ℕ} (hk : Qstar.card = k) (hQQ : Q ⊆ Qstar)
    {s : ℕ → Finset n} (hs : IsOxxTrace alg A y (g + N) s) (hsg : s g = Q)
    (hlen_k : ∀ len < N, g + len < k)
    (hstep_sdiff : ∀ len < N, Q ⊆ s (g + len) → s (g + len) ⊂ Qstar → ¬ (T ⊆ s (g + len)) →
      ∀ i₀, IsOxxStep alg A y (s (g + len)) i₀ → i₀ ∈ Qstar \ s (g + len)) :
    (∃ t ≤ N, T ⊆ s (g + t) ∧ (∀ u ≤ t, s (g + u) ⊆ Qstar) ∧
      (∀ u < t, ∀ i₀, IsOxxStep alg A y (s (g + u)) i₀ → i₀ ∈ Qstar \ Q)) ∨
    ((∀ u ≤ N, s (g + u) ⊆ Qstar) ∧
      (∀ u < N, ∀ i₀, IsOxxStep alg A y (s (g + u)) i₀ → i₀ ∈ Qstar \ Q)) := by
  obtain ⟨_, hs_step⟩ := (isOxxTrace_def alg A y (g + N) s) ▸ hs
  have hind : ∀ len ≤ N,
      (∃ t ≤ len, T ⊆ s (g + t) ∧ (∀ u ≤ t, s (g + u) ⊆ Qstar) ∧
        (∀ u < t, ∀ i₀, IsOxxStep alg A y (s (g + u)) i₀ → i₀ ∈ Qstar \ Q)) ∨
      ((∀ u ≤ len, s (g + u) ⊆ Qstar) ∧
        (∀ u < len, ∀ i₀, IsOxxStep alg A y (s (g + u)) i₀ → i₀ ∈ Qstar \ Q)) := by
    intro len hlen; induction len with
    | zero =>
      refine Or.inr ⟨fun u hu ↦ ?_, fun u hu ↦ by omega⟩
      rcases Nat.eq_zero_of_le_zero hu with rfl; rw [add_zero, hsg]; exact hQQ
    | succ len ih =>
      rcases ih (Nat.le_of_succ_le hlen) with ⟨t, htm, htop, hsub, hstep_ok⟩ | ⟨hsub, hstep_ok⟩
      · exact Or.inl ⟨t, Nat.le_succ_of_le htm, htop, hsub, hstep_ok⟩
      · by_cases htop : T ⊆ s (g + len)
        · exact Or.inl ⟨len, Nat.le_succ len, htop, hsub, hstep_ok⟩
        · have hltN : len < N := Nat.lt_of_succ_le hlen
          have hgm_lt_gN : g + len < g + N := Nat.add_lt_add_left hltN g
          have hgm_lt_k : g + len < k := hlen_k len hltN
          have hsub_gm : s (g + len) ⊆ Qstar := hsub len le_rfl
          have hQ_sub_gm : Q ⊆ s (g + len) :=
            hsg ▸ hs.subset_of_le (Nat.le_add_right g len) hgm_lt_gN.le
          have hcard_gm : (s (g + len)).card = g + len := hs.card_eq hgm_lt_gN.le
          have hssub_gm : s (g + len) ⊂ Qstar :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub_gm, fun heq ↦ by rw [heq, hk] at hcard_gm; omega⟩
          have hgood := hstep_sdiff len hltN hQ_sub_gm hssub_gm htop
          obtain ⟨j, hj_step, hj_next⟩ := hs_step (g + len) hgm_lt_gN
          have hj_mem : j ∈ Qstar := (Finset.mem_sdiff.mp (hgood j hj_step)).1
          refine Or.inr ⟨fun u hu ↦ ?_, fun u hu i₀ hi₀ ↦ ?_⟩
          · rcases Nat.lt_or_eq_of_le hu with hu_lt | rfl
            · exact hsub u (Nat.lt_succ_iff.mp hu_lt)
            · rw [← Nat.add_assoc, hj_next]; exact Finset.insert_subset_iff.mpr ⟨hj_mem, hsub_gm⟩
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hu_lt | rfl
            · exact hstep_ok u hu_lt i₀ hi₀
            · have hi₀_sdiff := hgood i₀ hi₀
              exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi₀_sdiff).1,
                fun hi₀Q ↦ (Finset.mem_sdiff.mp hi₀_sdiff).2 (hQ_sub_gm hi₀Q)⟩
  exact hind N le_rfl

/-- One-step partial support recovery and successful termination in the sub-critical coherence
regime (`μ < 1 / k`): for `Q ⊆ Q' ⊂ Qstar` and horizon-1 decay on the top `p` unselected elements
of `Qstar \ Q`, every `Oxx` step from `Q'` before all `topUnselected σ p` are selected picks an
element of `Qstar \ Q'`. -/
theorem oxxStep_mem_sdiff_of_partial_lt_inv_k {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg)
    {x : n → ℝ} {Q Q' Qstar : Finset n} (hx : IsSupportedOn x Qstar)
    {k g p : ℕ} (hk : Qstar.card = k) (hg : Q.card = g) (hp1 : 1 ≤ p) (hp : p ≤ k - g)
    {σ : Fin (k - g) ↪ n} (hord : IsOrderedEnumeration x (Qstar \ Q) σ)
    (hμ : A.mutualCoherence < 1 / (k : ℝ))
    (hdecay : ∀ i : Fin p,
      |x (σ ⟨i.1, by omega⟩)| >
        horizonDecayFactor A.mutualCoherence k (g + i.1 + 1) * nextOrderedMag x σ i.1)
    (hQQ' : Q ⊆ Q') (hQ'Q : Q' ⊂ Qstar) (hnot : ¬ (topUnselected σ p ⊆ Q'))
    {i₀ : n} (hstep : IsOxxStep alg A (noiselessMeasurement A x) Q' i₀) :
    i₀ ∈ Qstar \ Q' := by
  set μ := A.mutualCoherence
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr
    (Nat.zero_lt_one.trans_le ((hp1.trans hp).trans (Nat.sub_le k g)))
  have hkmul : (k : ℝ) * μ < 1 := (lt_div_iff₀' hk_pos).mp hμ
  have hgg'_le : g ≤ Q'.card := by rw [← hg]; exact Finset.card_le_card hQQ'
  have hg'k_lt : Q'.card < k := by rw [← hk]; exact Finset.card_lt_card hQ'Q
  have hμ_succ : μ < 1 / ((Q'.card : ℝ) + 1) := by
    rw [lt_div_iff₀' (by positivity)]
    have hg'1_le : (Q'.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hg'k_lt
    nlinarith only [hkmul, hg'1_le, hμ0]
  obtain ⟨a, ha_lt_p, ha_le, ha_inf, ha_l1⟩ := exists_min_unselected_top hord hQQ' hQ'Q hnot
  rw [hg] at ha_le
  have hdec_le : horizonDecayFactor μ k (Q'.card + 1) ≤ horizonDecayFactor μ k (g + a.1 + 1) :=
    horizonDecayFactor_anti_of_lt_inv hμ0 hμ (by omega) hg'k_lt
  have hmul_le : horizonDecayFactor μ k (Q'.card + 1) * nextOrderedMag x σ a.1 ≤
      horizonDecayFactor μ k (g + a.1 + 1) * nextOrderedMag x σ a.1 :=
    mul_le_mul_of_nonneg_right hdec_le (nextOrderedMag_nonneg x σ a.1)
  have hstep_ineq : |x (σ a)| >
      horizonDecayFactor A.mutualCoherence Qstar.card (Q'.card + 1) * nextOrderedMag x σ a.1 +
        (2 / (alphaG alg A.mutualCoherence Q'.card - muG alg A.mutualCoherence Q'.card)) *
          ((0 : ℝ) + l1NormCompl Qstar x) := by
    rw [hk, l1NormCompl_eq_zero_of_isSupportedOn hx, add_zero, mul_zero, add_zero]
    exact lt_of_le_of_lt hmul_le (hdecay ⟨a.1, ha_lt_p⟩)
  have hstep' : IsOxxStep alg A (linearMeasurement A x 0) Q' i₀ := by
    simpa [linearMeasurement_zero] using hstep
  exact oxxStep_mem_sdiff_of_decay_gap hA alg (ε := 0) (by simp) hQ'Q hμ_succ ha_inf ha_l1
    hstep_ineq hstep'

/-- Multi-step partial support recovery and successful termination under `μ < 1 / k`: for
`1 ≤ p ≤ k - g` and horizon-1 decay on the top `p` unselected elements after reaching
`Q = s g ⊂ Qstar`, every `k`-step `Oxx` trace continues selecting in `Qstar \ Q` until
`topUnselected σ p` is contained in the active set. -/
theorem oxx_partial_recovery_of_lt_inv_k {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Q Qstar : Finset n} (hx : IsSupportedOn x Qstar) (hQQ : Q ⊂ Qstar) {k g p : ℕ}
    (hk : Qstar.card = k) (hg : Q.card = g) (hp1 : 1 ≤ p) (hp : p ≤ k - g)
    {σ : Fin (k - g) ↪ n} (hord : IsOrderedEnumeration x (Qstar \ Q) σ)
    (hμ : A.mutualCoherence < 1 / (k : ℝ))
    (hdecay : ∀ i : Fin p,
      |x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩)| >
        horizonDecayFactor A.mutualCoherence k (g + i.1 + 1) * nextOrderedMag x σ i.1)
    {s : ℕ → Finset n} (hs : IsOxxTrace alg A (noiselessMeasurement A x) k s) (hsg : s g = Q) :
    ∃ t ≤ k - g,
      topUnselected σ p ⊆ s (g + t) ∧
      (∀ u ≤ t, s (g + u) ⊆ Qstar) ∧
      (∀ u < t, ∀ i₀,
        IsOxxStep alg A (noiselessMeasurement A x) (s (g + u)) i₀ → i₀ ∈ Qstar \ Q) := by
  have hgk_lt : g < k := by rw [← hk, ← hg]; exact Finset.card_lt_card hQQ
  have hk_eq : g + (k - g) = k := by omega
  have hs' : IsOxxTrace alg A (noiselessMeasurement A x) (g + (k - g)) s := hk_eq.symm ▸ hs
  rcases oxx_partial_trace_induction (T := topUnselected σ p) hk hQQ.1 hs' hsg
      (fun len hlen ↦ by omega)
      (fun len _ hQ_sub hssub htop i₀ hi₀ ↦
        oxxStep_mem_sdiff_of_partial_lt_inv_k hA alg hx hk hg hp1 hp hord hμ hdecay
          hQ_sub hssub htop hi₀) with hdone | ⟨hsub, hstep_ok⟩
  · exact hdone
  · have hsk_sub : s k ⊆ Qstar := hk_eq ▸ hsub (k - g) le_rfl
    have hsk_eq : s k = Qstar :=
      Finset.eq_of_subset_of_card_le hsk_sub (by rw [hk, hs.card_eq le_rfl])
    have htop_sk : topUnselected σ p ⊆ s (g + (k - g)) := by
      rw [hk_eq, hsk_eq]; exact (topUnselected_subset hord p).trans Finset.sdiff_subset
    exact ⟨k - g, le_rfl, htop_sk, hsub, hstep_ok⟩

/-- One-step partial support recovery in the super-critical coherence regime
(`1 / k ≤ μ < 1 / (g + r)`): for `Q ⊆ Q' ⊂ Qstar` with `Q'.card < g + r` and constant-horizon
decay on the top `p` unselected elements of `Qstar \ Q`, every `Oxx` step from `Q'` before all
`topUnselected σ p` are selected picks an element of `Qstar \ Q'`. -/
theorem oxxStep_mem_sdiff_of_partial_ge_inv_k {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg)
    {x : n → ℝ} {Q Q' Qstar : Finset n} (hx : IsSupportedOn x Qstar)
    {k g p r : ℕ} (hk : Qstar.card = k) (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hr : r ≤ k - g) {σ : Fin (k - g) ↪ n} (hord : IsOrderedEnumeration x (Qstar \ Q) σ)
    (hμ_ge : 1 / (k : ℝ) ≤ A.mutualCoherence)
    (hμ_lt : A.mutualCoherence < 1 / ((g + r : ℕ) : ℝ))
    (hdecay : ∀ i : Fin p,
      |x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (hpr.trans hr)⟩)| >
        horizonDecayFactor A.mutualCoherence k (g + r) * nextOrderedMag x σ i.1)
    (hQQ' : Q ⊆ Q') (hQ'Q : Q' ⊂ Qstar) (hQ'card : Q'.card < g + r)
    (hnot : ¬ (topUnselected σ p ⊆ Q'))
    {i₀ : n} (hstep : IsOxxStep alg A (noiselessMeasurement A x) Q' i₀) :
    i₀ ∈ Qstar \ Q' := by
  set μ := A.mutualCoherence
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hr1 : 1 ≤ r := hp1.trans hpr
  have hk1 : 1 ≤ k := hr1.trans (hr.trans (Nat.sub_le k g))
  have hgr_pos : (0 : ℝ) < ((g + r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_right g hr1)
  have hgrmul : ((g + r : ℕ) : ℝ) * μ < 1 := (lt_div_iff₀' hgr_pos).mp hμ_lt
  have hμ_succ : μ < 1 / ((Q'.card : ℝ) + 1) := by
    rw [lt_div_iff₀' (by positivity)]
    have hg'1_le : (Q'.card : ℝ) + 1 ≤ ((g + r : ℕ) : ℝ) := by exact_mod_cast hQ'card
    nlinarith only [hgrmul, hg'1_le, hμ0]
  obtain ⟨a, ha_lt_p, _, ha_inf, ha_l1⟩ := exists_min_unselected_top hord hQQ' hQ'Q hnot
  have hdec_le : horizonDecayFactor μ k (Q'.card + 1) ≤ horizonDecayFactor μ k (g + r) :=
    horizonDecayFactor_mono_of_ge_inv hk1 hμ_ge hQ'card hgrmul
  have hmul_le : horizonDecayFactor μ k (Q'.card + 1) * nextOrderedMag x σ a.1 ≤
      horizonDecayFactor μ k (g + r) * nextOrderedMag x σ a.1 :=
    mul_le_mul_of_nonneg_right hdec_le (nextOrderedMag_nonneg x σ a.1)
  have hstep_ineq : |x (σ a)| >
      horizonDecayFactor A.mutualCoherence Qstar.card (Q'.card + 1) * nextOrderedMag x σ a.1 +
        (2 / (alphaG alg A.mutualCoherence Q'.card - muG alg A.mutualCoherence Q'.card)) *
          ((0 : ℝ) + l1NormCompl Qstar x) := by
    rw [hk, l1NormCompl_eq_zero_of_isSupportedOn hx, add_zero, mul_zero, add_zero]
    exact lt_of_le_of_lt hmul_le (hdecay ⟨a.1, ha_lt_p⟩)
  have hstep' : IsOxxStep alg A (linearMeasurement A x 0) Q' i₀ := by
    simpa [linearMeasurement_zero] using hstep
  exact oxxStep_mem_sdiff_of_decay_gap hA alg (ε := 0) (by simp) hQ'Q hμ_succ ha_inf ha_l1
    hstep_ineq hstep'

/-- Multi-step partial support recovery under `1 / k ≤ μ < 1 / (g + r)`: for `1 ≤ p ≤ r ≤ k - g`
and constant-horizon decay on the top `p` unselected elements after reaching `Q = s g ⊂ Qstar`,
every `(g + r)`-step `Oxx` trace continues selecting in `Qstar \ Q` until either
`topUnselected σ p` is selected or `g + r` steps have completed. -/
theorem oxx_partial_recovery_of_ge_inv_k {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Q Qstar : Finset n} (hx : IsSupportedOn x Qstar) (hQQ : Q ⊂ Qstar) {k g p r : ℕ}
    (hk : Qstar.card = k) (hg : Q.card = g) (hp1 : 1 ≤ p) (hpr : p ≤ r) (hr : r ≤ k - g)
    {σ : Fin (k - g) ↪ n} (hord : IsOrderedEnumeration x (Qstar \ Q) σ)
    (hμ_ge : 1 / (k : ℝ) ≤ A.mutualCoherence)
    (hμ_lt : A.mutualCoherence < 1 / ((g + r : ℕ) : ℝ))
    (hdecay : ∀ i : Fin p,
      |x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (hpr.trans hr)⟩)| >
        horizonDecayFactor A.mutualCoherence k (g + r) * nextOrderedMag x σ i.1)
    {s : ℕ → Finset n} (hs : IsOxxTrace alg A (noiselessMeasurement A x) (g + r) s)
    (hsg : s g = Q) :
    ∃ t ≤ r,
      (topUnselected σ p ⊆ s (g + t) ∨ t = r) ∧
      (∀ u ≤ t, s (g + u) ⊆ Qstar) ∧
      (∀ u < t, ∀ i₀,
        IsOxxStep alg A (noiselessMeasurement A x) (s (g + u)) i₀ → i₀ ∈ Qstar \ Q) := by
  have hgk_lt : g < k := by rw [← hk, ← hg]; exact Finset.card_lt_card hQQ
  rcases oxx_partial_trace_induction (T := topUnselected σ p) hk hQQ.1 hs hsg
      (fun len hlen ↦ by omega)
      (fun len hlen hQ_sub hssub htop i₀ hi₀ ↦
        oxxStep_mem_sdiff_of_partial_ge_inv_k hA alg hx hk hp1 hpr hr hord hμ_ge hμ_lt
          hdecay hQ_sub hssub (by rw [hs.card_eq (by omega)]; omega) htop hi₀) with
    ⟨t, htr, htop, hsub, hstep_ok⟩ | ⟨hsub, hstep_ok⟩
  · exact ⟨t, htr, Or.inl htop, hsub, hstep_ok⟩
  · exact ⟨r, le_rfl, Or.inr rfl, hsub, hstep_ok⟩

/-- First-`p`-steps support selection: for `1 ≤ p ≤ k`, `μ < 1 / p`, and sufficient decay on the
top `p + 1` coefficients (in either the `< 1 / k` or `≥ 1 / k` coherence regime), every `p`-step
`Oxx` trace selects only atoms inside `Qstar` during the first `p` steps. -/
theorem oxx_first_p_steps_in_support {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Qstar : Finset n} (hx : IsSupportedOn x Qstar) {k p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ k)
    (hcard : Qstar.card = k) {σ : Fin k ↪ n} (hord : IsOrderedEnumeration x Qstar σ)
    (hμ : A.mutualCoherence < 1 / (p : ℝ))
    (hdecay :
      (A.mutualCoherence < 1 / (k : ℝ) ∧ ∀ i : Fin p,
        |x (σ ⟨i.1, by omega⟩)| >
          horizonDecayFactor A.mutualCoherence k (i.1 + 1) * nextOrderedMag x σ i.1) ∨
      (1 / (k : ℝ) ≤ A.mutualCoherence ∧ ∀ i : Fin p,
        |x (σ ⟨i.1, by omega⟩)| >
          horizonDecayFactor A.mutualCoherence k p * nextOrderedMag x σ i.1))
    {s : ℕ → Finset n} (hs : IsOxxTrace alg A (noiselessMeasurement A x) p s) :
    ∀ t ≤ p, s t ⊆ Qstar := by
  obtain ⟨hs0, hs_step⟩ := (isOxxTrace_def alg A (noiselessMeasurement A x) p s) ▸ hs
  have hord0 : IsOrderedEnumeration x (Qstar \ ∅) σ := by simpa using hord
  have htop_card : (topUnselected σ p).card = p := card_topUnselected σ hp
  intro t ht
  induction t with
  | zero => simp [hs0]
  | succ t ih =>
    have ht_lt : t < p := Nat.lt_of_succ_le ht
    have hst_sub : s t ⊆ Qstar := ih (Nat.le_of_succ_le ht)
    have hcard_t : (s t).card = t := hs.card_eq ht_lt.le
    have hssub : s t ⊂ Qstar :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hst_sub, fun heq ↦ by rw [heq, hcard] at hcard_t; omega⟩
    have hnot_top : ¬ (topUnselected σ p ⊆ s t) := by
      intro hsub; have hc := Finset.card_le_card hsub; rw [htop_card, hcard_t] at hc; omega
    obtain ⟨j, hj_step, hj_next⟩ := hs_step t ht_lt
    have hj_mem : j ∈ Qstar := by
      rcases hdecay with ⟨hμk, hdec⟩ | ⟨hμk, hdec⟩
      · exact (Finset.mem_sdiff.mp (oxxStep_mem_sdiff_of_partial_lt_inv_k (g := 0) (p := p)
          hA alg hx hcard Finset.card_empty hp1 (by simpa using hp) hord0 hμk
          (by simpa using hdec) (Finset.empty_subset _) hssub hnot_top hj_step)).1
      · exact (Finset.mem_sdiff.mp (oxxStep_mem_sdiff_of_partial_ge_inv_k (g := 0) (p := p)
          (r := p) hA alg hx hcard hp1 le_rfl (by simpa using hp) hord0
          hμk (by simpa using hμ) (by simpa using hdec) (Finset.empty_subset _) hssub
          (by rw [hcard_t, zero_add]; exact ht_lt) hnot_top hj_step)).1
    rw [hj_next]
    exact Finset.insert_subset_iff.mpr ⟨hj_mem, hst_sub⟩

/-- Top-`p` recovery during `k` steps: for `1 ≤ p ≤ k`, `μ < 1 / k`, and horizon-1 decay on the
top `p + 1` coefficients, every `k`-step `Oxx` trace stays inside `Qstar` until all `p` largest
support atoms `topUnselected σ p` have been selected. -/
theorem oxx_until_top_p_selected {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ}
    {Qstar : Finset n} (hx : IsSupportedOn x Qstar) {k p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ k)
    (hcard : Qstar.card = k) {σ : Fin k ↪ n} (hord : IsOrderedEnumeration x Qstar σ)
    (hμ : A.mutualCoherence < 1 / (k : ℝ))
    (hdecay : ∀ i : Fin p,
      |x (σ ⟨i.1, by omega⟩)| >
        horizonDecayFactor A.mutualCoherence k (i.1 + 1) * nextOrderedMag x σ i.1)
    {s : ℕ → Finset n} (hs : IsOxxTrace alg A (noiselessMeasurement A x) k s) :
    ∃ t ≤ k,
      topUnselected σ p ⊆ s t ∧
      (∀ u ≤ t, s u ⊆ Qstar) ∧
      (∀ u < t, ∀ i₀, IsOxxStep alg A (noiselessMeasurement A x) (s u) i₀ → i₀ ∈ Qstar) := by
  obtain ⟨hs0, _⟩ := (isOxxTrace_def alg A (noiselessMeasurement A x) k s) ▸ hs
  have hQQ : (∅ : Finset n) ⊂ Qstar :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, fun heq ↦ by
      have hc := congrArg Finset.card heq; rw [Finset.card_empty, hcard] at hc; omega⟩
  have hord0 : IsOrderedEnumeration x (Qstar \ ∅) σ := by simpa using hord
  obtain ⟨t, htk, htop, hsub, hstep_ok⟩ := oxx_partial_recovery_of_lt_inv_k (g := 0) (p := p)
    hA alg hx hQQ hcard Finset.card_empty hp1 (by simpa using hp) hord0 hμ
    (by simpa using hdecay) hs hs0
  refine ⟨t, by simpa using htk, by simpa using htop, by simpa using hsub, ?_⟩
  intro u hu i₀ hi₀
  exact (Finset.mem_sdiff.mp (hstep_ok u hu i₀ (by simpa using hi₀))).1

end PartialRecovery

end Papers.arxiv_1401_7533
