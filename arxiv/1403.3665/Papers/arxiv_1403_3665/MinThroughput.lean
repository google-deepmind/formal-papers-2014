module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Sun, Gang Zhu, Chao Shen, Xuan Li,
   Zhangdui Zhong, "A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered
   Communication Networks", arXiv:1403.3665 (v1), https://arxiv.org/abs/1403.3665. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_1403_3665.SystemModel

import Mathlib.Analysis.Convex.Continuous

/-!
# Max-Min Throughput Optimization and Strict Concavity

This module formalizes Section III-B (Part 1) and the Appendix of `arXiv:1403.3665v1`, analyzing
the fairness-oriented min-throughput maximization problem over the harvest-then-transmit TDMA
time-allocation simplex.

## Main declarations

- `minThroughput`: worst-case user throughput
  $\bar{g}(\tau_0, \bm{\tau}) = \min_{1 \le i \le K} R(\gamma_i, \tau_0, \tau_i)$.
- `maxMinThroughput`: optimal max-min uplink throughput
  $g(\tau_0) = \sup_{\bm{\tau} \in \mathcal{T}(\tau_0)} \bar{g}(\tau_0, \bm{\tau})$.
- `exists_maxMinThroughput_maximizer`: attainment of $g(\tau_0)$ on the compact simplex
  $\mathcal{T}(\tau_0)$ for every $\tau_0 \in [0, 1]$.
- `maxMinThroughput_zero`, `maxMinThroughput_one`, `maxMinThroughput_pos`: boundary vanishing
  $g(0) = g(1) = 0$ and strict interior positivity $g(\tau_0) > 0$ on $(0, 1)$.
- `maxMinThroughput_active_constraints` and `maximizer_iff_active_system`: active-constraint
  characterization showing that every inner maximizer satisfies $\sum_{i=1}^K \tau_i = 1 - \tau_0$
  and equal user throughputs $R(\gamma_i, \tau_0, \tau_i) = g(\tau_0)$.
- `strictConcaveOn_maxMinThroughput`: Proposition 1, establishing strict concavity of
  $g(\tau_0)$ on $[0, 1]$.
- `continuousOn_maxMinThroughput` and `existsUnique_maxMin_opt`: continuity of $g$ on $[0, 1]$ and
  existence and uniqueness of the optimal downlink WPT time fraction $\tau_0^* \in (0, 1)$.

## Source correspondence

- `IGBSG_V7.tex:188-209` (Problem (12), Eq. (13))
- `IGBSG_V7.tex:211-248` (Proposition 1)
- `IGBSG_V7.tex:251-275` (Problem (14), Problem (15))
- `IGBSG_V7.tex:413-447` (Appendix proof of Proposition 1, Eqs. (17)–(20))
-/

public section

namespace Papers.arxiv_1403_3665

open scoped BigOperators

/-- Minimum achievable uplink user throughput
$\bar{g}(\tau_0, \bm{\tau}) = \min_{1 \le i \le K} R(\gamma_i, \tau_0, \tau_i)$ across all
$K \ge 1$ users (`IGBSG_V7.tex:193`, `IGBSG_V7.tex:209`). -/
@[expose] noncomputable def minThroughput {K : ℕ} [Nonempty (Fin K)]
    (γ : Fin K → ℝ) (τ₀ : ℝ) (τ : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ userThroughput (γ i) τ₀ (τ i))

theorem minThroughput_def {K : ℕ} [Nonempty (Fin K)]
    (γ : Fin K → ℝ) (τ₀ : ℝ) (τ : Fin K → ℝ) :
    minThroughput γ τ₀ τ =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ userThroughput (γ i) τ₀ (τ i)) := rfl

theorem le_minThroughput_iff {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} {τ₀ : ℝ} {τ : Fin K → ℝ} {r : ℝ} :
    r ≤ minThroughput γ τ₀ τ ↔ ∀ i : Fin K, r ≤ userThroughput (γ i) τ₀ (τ i) := by
  rw [minThroughput_def, Finset.le_inf'_iff]; simp

theorem minThroughput_le {K : ℕ} [Nonempty (Fin K)]
    (γ : Fin K → ℝ) (τ₀ : ℝ) (τ : Fin K → ℝ) (i : Fin K) :
    minThroughput γ τ₀ τ ≤ userThroughput (γ i) τ₀ (τ i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

@[simp]
theorem minThroughput_zero_left {K : ℕ} [Nonempty (Fin K)] (γ : Fin K → ℝ) (τ : Fin K → ℝ) :
    minThroughput γ 0 τ = 0 := by
  rw [minThroughput_def]; simp

/-- Nonnegativity of `minThroughput` when $\gamma_i \ge 0$, $\tau_0 \ge 0$, and $\tau_i \ge 0$. -/
theorem minThroughput_nonneg {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} {τ₀ : ℝ} {τ : Fin K → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hτ₀ : 0 ≤ τ₀) (hτ : ∀ i, 0 ≤ τ i) :
    0 ≤ minThroughput γ τ₀ τ :=
  le_minThroughput_iff.mpr fun i ↦ userThroughput_nonneg (hγ i) hτ₀ (hτ i)

/-- Strict positivity of `minThroughput` when $\gamma_i > 0$, $\tau_0 > 0$, and $\tau_i > 0$. -/
theorem minThroughput_pos {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} {τ₀ : ℝ} {τ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) :
    0 < minThroughput γ τ₀ τ := by
  rw [minThroughput_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ userThroughput_pos (hγ i) hτ₀ (hτ i)

/-- Strict componentwise increase of individual user throughputs strictly increases
`minThroughput`. -/
private theorem minThroughput_lt_minThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} {τ₀ : ℝ} {τ τ' : Fin K → ℝ}
    (h : ∀ i : Fin K, userThroughput (γ i) τ₀ (τ i) < userThroughput (γ i) τ₀ (τ' i)) :
    minThroughput γ τ₀ τ < minThroughput γ τ₀ τ' := by
  simp_rw [minThroughput_def]; rw [Finset.lt_inf'_iff]
  exact fun i _ ↦ lt_of_le_of_lt (minThroughput_le γ τ₀ τ i) (h i)

/-- Continuity of $\bm{\tau} \mapsto \bar{g}(\tau_0, \bm{\tau})$ on the uplink simplex
$\mathcal{T}(\tau_0)$ for $\gamma_i \ge 0$ and $\tau_0 \ge 0$. -/
theorem continuousOn_minThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 ≤ γ i) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    ContinuousOn (fun τ : Fin K → ℝ ↦ minThroughput γ τ₀ τ) (ulSimplex K τ₀) := by
  have hcomp : ∀ i : Fin K,
      ContinuousOn (fun τ : Fin K → ℝ ↦ userThroughput (γ i) τ₀ (τ i)) (ulSimplex K τ₀) :=
    fun i ↦ (continuousOn_userThroughput (hγ i)).comp
      (f := fun τ : Fin K → ℝ ↦ (τ₀, τ i))
      (continuous_const.prodMk (continuous_apply i)).continuousOn
      (fun τ hτ ↦ ⟨hτ₀, (hτ.1 i).1⟩)
  have hfin : ∀ (s : Finset (Fin K)) (hs : s.Nonempty),
      ContinuousOn (fun τ : Fin K → ℝ ↦ s.inf' hs (fun i ↦ userThroughput (γ i) τ₀ (τ i)))
        (ulSimplex K τ₀) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · convert hcomp a using 2; exact Finset.inf'_singleton _
      · convert (hcomp a).inf (ih hs') using 2; exact Finset.inf'_insert _ _
  simpa only [minThroughput_def] using hfin Finset.univ Finset.univ_nonempty

/-- Optimal max-min throughput
$g(\tau_0) = \sup_{\bm{\tau} \in \mathcal{T}(\tau_0)} \bar{g}(\tau_0, \bm{\tau})$ for a fixed
downlink WPT time fraction $\tau_0$ (`IGBSG_V7.tex:205`). -/
@[expose] noncomputable def maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    (γ : Fin K → ℝ) (τ₀ : ℝ) : ℝ :=
  sSup ((fun τ ↦ minThroughput γ τ₀ τ) '' ulSimplex K τ₀)

theorem maxMinThroughput_def {K : ℕ} [Nonempty (Fin K)] (γ : Fin K → ℝ) (τ₀ : ℝ) :
    maxMinThroughput γ τ₀ = sSup ((fun τ ↦ minThroughput γ τ₀ τ) '' ulSimplex K τ₀) := rfl

/-- For $\tau_0 \in [0, 1]$ and $\gamma_i \ge 0$, the continuous min-throughput function attains
its supremum `maxMinThroughput γ τ₀` on the compact nonempty simplex $\mathcal{T}(\tau_0)$. -/
theorem exists_maxMinThroughput_maximizer {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 ≤ γ i) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ ≤ 1) :
    ∃ τ ∈ ulSimplex K τ₀, minThroughput γ τ₀ τ = maxMinThroughput γ τ₀ := by
  obtain ⟨τ, hτ_mem, hτ_max⟩ := (isCompact_ulSimplex K τ₀).exists_isMaxOn
    (nonempty_ulSimplex K hτ₁) (continuousOn_minThroughput hγ hτ₀)
  have hmax_all : ∀ x ∈ ulSimplex K τ₀, minThroughput γ τ₀ x ≤ minThroughput γ τ₀ τ :=
    isMaxOn_iff.mp hτ_max
  refine ⟨τ, hτ_mem, ?_⟩
  rw [maxMinThroughput_def]
  exact le_antisymm
    (le_csSup ⟨minThroughput γ τ₀ τ, by rintro _ ⟨x, hx, rfl⟩; exact hmax_all x hx⟩
      ⟨τ, hτ_mem, rfl⟩)
    (csSup_le ((nonempty_ulSimplex K hτ₁).image _)
      (by rintro _ ⟨x, hx, rfl⟩; exact hmax_all x hx))

/-- Upper bound $\bar{g}(\tau_0, \bm{\tau}) \le g(\tau_0)$ for every feasible
$\bm{\tau} \in \mathcal{T}(\tau_0)$ when $\gamma_i \ge 0$ and $\tau_0 \ge 0$. -/
theorem minThroughput_le_maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 ≤ γ i) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {τ : Fin K → ℝ}
    (hτ : τ ∈ ulSimplex K τ₀) :
    minThroughput γ τ₀ τ ≤ maxMinThroughput γ τ₀ := by
  have hτ₁ : τ₀ ≤ 1 := by
    have hsum : 0 ≤ ∑ i : Fin K, τ i := Finset.sum_nonneg fun i _ ↦ (hτ.1 i).1
    linarith [hτ.2]
  obtain ⟨m, _, hm⟩ := (isCompact_ulSimplex K τ₀).exists_isMaxOn
    (nonempty_ulSimplex K hτ₁) (continuousOn_minThroughput hγ hτ₀)
  rw [maxMinThroughput_def]
  exact le_csSup ⟨minThroughput γ τ₀ m, by rintro _ ⟨x, hx, rfl⟩; exact isMaxOn_iff.mp hm x hx⟩
    ⟨τ, hτ, rfl⟩

/-- Epigraph equivalence between Eq. (13) and Problem (14)
(`IGBSG_V7.tex:205`, `IGBSG_V7.tex:252-259`). -/
theorem epigraph_maxMinThroughput_eq {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 ≤ γ i) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ ≤ 1) :
    maxMinThroughput γ τ₀ =
      sSup {r : ℝ | ∃ τ ∈ ulSimplex K τ₀, ∀ i : Fin K, r ≤ userThroughput (γ i) τ₀ (τ i)} := by
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_maxMinThroughput_maximizer hγ hτ₀ hτ₁
  have hz : (fun _ : Fin K ↦ (0 : ℝ)) ∈ ulSimplex K τ₀ :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp only [Finset.sum_const_zero]; linarith⟩
  refine le_antisymm ?_ ?_
  · rw [← hτ_eq]
    refine le_csSup ⟨maxMinThroughput γ τ₀, ?_⟩ ⟨τ, hτ_mem, le_minThroughput_iff.mp le_rfl⟩
    rintro r ⟨x, hx, hr⟩
    exact (le_minThroughput_iff.mpr hr).trans (minThroughput_le_maxMinThroughput hγ hτ₀ hx)
  · refine csSup_le ⟨0, ⟨_, hz, fun i ↦ userThroughput_nonneg (hγ i) hτ₀ le_rfl⟩⟩ ?_
    rintro r ⟨x, hx, hr⟩
    exact (le_minThroughput_iff.mpr hr).trans (minThroughput_le_maxMinThroughput hγ hτ₀ hx)

/-- Boundary vanishing $g(0) = 0$ (`IGBSG_V7.tex:211`). -/
@[simp]
theorem maxMinThroughput_zero {K : ℕ} [Nonempty (Fin K)] (γ : Fin K → ℝ) :
    maxMinThroughput γ 0 = 0 := by
  rw [maxMinThroughput_def]
  refine le_antisymm
    (csSup_le ((nonempty_ulSimplex K zero_le_one).image _) (by rintro _ ⟨τ, _, rfl⟩; simp))
    (le_csSup ⟨0, by rintro _ ⟨τ, _, rfl⟩; simp⟩
      ⟨fun _ ↦ 0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩, minThroughput_zero_left γ _⟩)

/-- Boundary vanishing $g(1) = 0$ (`IGBSG_V7.tex:211`). -/
@[simp]
theorem maxMinThroughput_one {K : ℕ} [Nonempty (Fin K)] (γ : Fin K → ℝ) :
    maxMinThroughput γ 1 = 0 := by
  have hzero : ∀ τ ∈ ulSimplex K 1, minThroughput γ 1 τ = 0 := by
    intro τ hτ
    have hsum : ∑ i : Fin K, τ i = 0 :=
      le_antisymm (by linarith [hτ.2]) (Finset.sum_nonneg fun i _ ↦ (hτ.1 i).1)
    have hτ_eq : ∀ i : Fin K, τ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hτ.1 j).1).mp hsum i (Finset.mem_univ i)
    obtain ⟨i₀⟩ := ‹Nonempty (Fin K)›
    exact le_antisymm
      ((minThroughput_le γ 1 τ i₀).trans_eq (by rw [hτ_eq i₀, userThroughput_zero_right]))
      (le_minThroughput_iff.mpr fun i ↦ by rw [hτ_eq i, userThroughput_zero_right])
  rw [maxMinThroughput_def]
  have h0_mem : (fun _ : Fin K ↦ (0 : ℝ)) ∈ ulSimplex K 1 :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine le_antisymm
    (csSup_le ((nonempty_ulSimplex K le_rfl).image _)
      (by rintro _ ⟨τ, hτ, rfl⟩; exact (hzero τ hτ).le))
    (le_csSup ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact (hzero τ hτ).le⟩ ⟨_, h0_mem, hzero _ h0_mem⟩)

/-- Nonnegativity $g(\tau_0) \ge 0$ for $\tau_0 \in [0, 1]$ and $\gamma_i \ge 0$. -/
theorem maxMinThroughput_nonneg {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 ≤ γ i) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ ≤ 1) :
    0 ≤ maxMinThroughput γ τ₀ :=
  (minThroughput_nonneg hγ hτ₀ (fun _ ↦ le_rfl)).trans
    (minThroughput_le_maxMinThroughput hγ hτ₀
      ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp only [Finset.sum_const_zero]; linarith⟩)

/-- Strict interior positivity $g(\tau_0) > 0$ for every $\tau_0 \in (0, 1)$ when $\gamma_i > 0$,
witnessed by the equal uplink allocation $\tau_i = (1 - \tau_0) / K$. -/
theorem maxMinThroughput_pos {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) :
    0 < maxMinThroughput γ τ₀ := by
  have hK_card : 0 < K := Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_card
  have hK_ge_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_card
  set τ : Fin K → ℝ := fun _ ↦ (1 - τ₀) / K
  have hτ_pos : ∀ i : Fin K, 0 < τ i := fun _ ↦ div_pos (sub_pos.mpr hτ₁) hK_pos
  have hτ_mem : τ ∈ ulSimplex K τ₀ := by
    refine ⟨fun i ↦ ⟨(hτ_pos i).le, ?_⟩, ?_⟩
    · have := div_le_div_of_nonneg_left (sub_nonneg.mpr hτ₁.le) zero_lt_one hK_ge_one; linarith
    · simp only [τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hK_pos.ne']
  exact lt_of_lt_of_le (minThroughput_pos hγ hτ₀ hτ_pos)
    (minThroughput_le_maxMinThroughput (fun i ↦ (hγ i).le) hτ₀.le hτ_mem)

/-- Active-constraint theorem (`IGBSG_V7.tex:251-275`, Problems (14)–(15)):
when $\gamma_i > 0$ and $\tau_0 \in (0, 1)$, every maximizer $\bm{\tau} \in \mathcal{T}(\tau_0)$
attaining $g(\tau_0)$ satisfies both $\sum_{i=1}^K \tau_i = 1 - \tau_0$ and equal throughput
$R(\gamma_i, \tau_0, \tau_i) = g(\tau_0)$ for every user $i$. -/
theorem maxMinThroughput_active_constraints {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1)
    {τ : Fin K → ℝ} (hτ : τ ∈ ulSimplex K τ₀)
    (hmax : minThroughput γ τ₀ τ = maxMinThroughput γ τ₀) :
    ∑ i : Fin K, τ i = 1 - τ₀ ∧
      ∀ i : Fin K, userThroughput (γ i) τ₀ (τ i) = maxMinThroughput γ τ₀ := by
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i ↦ (hγ i).le
  have hK_card : 0 < K := Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_card
  have hK_ge_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_card
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hsum_lt : ∑ i : Fin K, τ i < 1 - τ₀ := lt_of_le_of_ne hτ.2 hne
    set δ : ℝ := (1 - τ₀ - ∑ i : Fin K, τ i) / K
    have hδ : 0 < δ := div_pos (sub_pos.mpr hsum_lt) hK_pos
    set τ' : Fin K → ℝ := fun i ↦ τ i + δ
    have hτ'_sum : ∑ i : Fin K, τ' i = 1 - τ₀ := by
      simp only [τ', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, δ]
      rw [mul_div_cancel₀ _ hK_pos.ne']; ring
    have hτ'_mem : τ' ∈ ulSimplex K τ₀ := by
      refine ⟨fun i ↦ ⟨add_nonneg (hτ.1 i).1 hδ.le, ?_⟩, hτ'_sum.le⟩
      have hle_sum :=
        Finset.single_le_sum (fun j _ ↦ add_nonneg (hτ.1 j).1 hδ.le) (Finset.mem_univ i)
      linarith
    have hlt_all :
        ∀ i : Fin K, userThroughput (γ i) τ₀ (τ i) < userThroughput (γ i) τ₀ (τ' i) :=
      fun i ↦ strictMonoOn_userThroughput_right (hγ i) hτ₀ (hτ.1 i).1
        (add_nonneg (hτ.1 i).1 hδ.le) (lt_add_of_pos_right (τ i) hδ)
    have hlt_min : maxMinThroughput γ τ₀ < maxMinThroughput γ τ₀ := calc
      maxMinThroughput γ τ₀ = minThroughput γ τ₀ τ := hmax.symm
      _ < minThroughput γ τ₀ τ' := minThroughput_lt_minThroughput hlt_all
      _ ≤ maxMinThroughput γ τ₀ := minThroughput_le_maxMinThroughput hγ_nonneg hτ₀.le hτ'_mem
    exact lt_irrefl _ hlt_min
  · intro i₀
    have hle_i₀ : maxMinThroughput γ τ₀ ≤ userThroughput (γ i₀) τ₀ (τ i₀) :=
      hmax ▸ minThroughput_le γ τ₀ τ i₀
    by_contra hne_i₀
    have hgt_i₀ : maxMinThroughput γ τ₀ < userThroughput (γ i₀) τ₀ (τ i₀) :=
      lt_of_le_of_ne hle_i₀ (Ne.symm hne_i₀)
    have hK_ge_two : (2 : ℝ) ≤ K := by
      by_contra hlt2
      have hK_eq1 : K = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (not_le.mp hlt2))) hK_card
      have hsub : Subsingleton (Fin K) := by rw [hK_eq1]; infer_instance
      have heq_min : minThroughput γ τ₀ τ = userThroughput (γ i₀) τ₀ (τ i₀) :=
        le_antisymm (minThroughput_le γ τ₀ τ i₀)
          (le_minThroughput_iff.mpr fun j ↦ by rw [hsub.elim j i₀])
      linarith
    have hτi₀_pos : 0 < τ i₀ := by
      by_contra hle0
      have heq0 : τ i₀ = 0 := le_antisymm (not_lt.mp hle0) (hτ.1 i₀).1
      have hpos := maxMinThroughput_pos hγ hτ₀ hτ₁
      rw [heq0, userThroughput_zero_right] at hgt_i₀; linarith
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ userThroughput (γ i₀) τ₀ t) (Set.Ici 0) (τ i₀) :=
      ((continuousOn_userThroughput (hγ_nonneg i₀)).comp (f := fun t : ℝ ↦ (τ₀, t))
        (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ ⟨hτ₀.le, ht⟩))
        (τ i₀) (hτ.1 i₀).1
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
      (userThroughput (γ i₀) τ₀ (τ i₀) - maxMinThroughput γ τ₀) (sub_pos.mpr hgt_i₀)
    set ε : ℝ := min (τ i₀ / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hτi₀_pos) (half_pos hδ)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    set τ' : Fin K → ℝ := fun j ↦ if j = i₀ then τ i₀ - ε + ε / K else τ j + ε / K
    have hτ'_sum : ∑ j : Fin K, τ' j = ∑ j : Fin K, τ j := by
      have hsplit : ∀ j : Fin K, τ' j = τ j + ε / K - (if j = i₀ then ε else 0) := by
        intro j; by_cases hj : j = i₀
        · subst hj; simp [τ']; ring
        · simp [τ', hj]
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hK_pos.ne']; ring
    have hτ'_nonneg : ∀ j : Fin K, 0 ≤ τ' j := by
      intro j; by_cases hj : j = i₀
      · subst hj; simp only [τ', ↓reduceIte]
        have : 0 ≤ ε / K := div_nonneg hε_pos.le hK_pos.le
        have : ε < τ j := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτi₀_pos)
        linarith
      · simp only [τ', hj, ↓reduceIte]
        exact add_nonneg (hτ.1 j).1 (div_nonneg hε_pos.le hK_pos.le)
    have hτ'_mem : τ' ∈ ulSimplex K τ₀ := by
      refine ⟨fun j ↦ ⟨hτ'_nonneg j, ?_⟩, by linarith [hτ.2, hτ'_sum]⟩
      have hle_sum := Finset.single_le_sum (fun k _ ↦ hτ'_nonneg k) (Finset.mem_univ j)
      linarith [hτ.2, hτ'_sum]
    have hgt_all : ∀ j : Fin K, maxMinThroughput γ τ₀ < userThroughput (γ j) τ₀ (τ' j) := by
      intro j; by_cases hj : j = i₀
      · subst hj
        have hdist : dist (τ' j) (τ j) < δ := by
          simp only [τ', ↓reduceIte, Real.dist_eq]
          have hsub : τ j - ε + ε / K - τ j = -(ε * (1 - 1 / K)) := by ring
          have h1K : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ hK_ge_one hK_pos.le
          have h1K0 : 0 ≤ 1 / (K : ℝ) := div_nonneg zero_le_one hK_pos.le
          rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hε_pos.le (by linarith))]; nlinarith
        have hdist_val := hball (hτ'_nonneg j) hdist
        rw [Real.dist_eq, abs_lt] at hdist_val; linarith [hdist_val.1]
      · have hlt_j : τ j < τ' j := by
          simp only [τ', hj, ↓reduceIte]; exact lt_add_of_pos_right (τ j) (div_pos hε_pos hK_pos)
        calc
          maxMinThroughput γ τ₀ ≤ userThroughput (γ j) τ₀ (τ j) := hmax ▸ minThroughput_le γ τ₀ τ j
          _ < userThroughput (γ j) τ₀ (τ' j) :=
            strictMonoOn_userThroughput_right (hγ j) hτ₀ (hτ.1 j).1 (hτ'_nonneg j) hlt_j
    have hlt_min : maxMinThroughput γ τ₀ < maxMinThroughput γ τ₀ := calc
      maxMinThroughput γ τ₀ < minThroughput γ τ₀ τ' := by
        rw [minThroughput_def, Finset.lt_inf'_iff]; exact fun j _ ↦ hgt_all j
      _ ≤ maxMinThroughput γ τ₀ := minThroughput_le_maxMinThroughput hγ_nonneg hτ₀.le hτ'_mem
    exact lt_irrefl _ hlt_min

/-- Equivalence between optimality in Problem (14) and feasibility of the active
system Problem (15) at $\bar{R} = g(\tau_0)$ (`IGBSG_V7.tex:252-270`). -/
theorem maximizer_iff_active_system {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1)
    {τ : Fin K → ℝ} (hτ : τ ∈ ulSimplex K τ₀) :
    minThroughput γ τ₀ τ = maxMinThroughput γ τ₀ ↔
      (∀ i : Fin K, userThroughput (γ i) τ₀ (τ i) = maxMinThroughput γ τ₀) ∧
        ∑ i : Fin K, τ i = 1 - τ₀ := by
  refine ⟨fun hmax ↦ ?_, fun ⟨heq, _⟩ ↦ ?_⟩
  · obtain ⟨hsum, huser⟩ := maxMinThroughput_active_constraints hγ hτ₀ hτ₁ hτ hmax
    exact ⟨huser, hsum⟩
  · exact le_antisymm (minThroughput_le_maxMinThroughput (fun i ↦ (hγ i).le) hτ₀.le hτ)
      (le_minThroughput_iff.mpr fun i ↦ (heq i).ge)

/-- Every inner maximizer on $(0, 1)$ allocates strictly positive time $\tau_i > 0$ to each user. -/
private theorem maximizer_coord_pos {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {x : Fin K → ℝ} (hx : x ∈ ulSimplex K t) (hmax : minThroughput γ t x = maxMinThroughput γ t) :
    ∀ i : Fin K, 0 < x i := by
  intro i; by_contra hle0
  have heq0 : x i = 0 := le_antisymm (not_lt.mp hle0) (hx.1 i).1
  have hpos := maxMinThroughput_pos hγ ht₀ ht₁
  have hle := minThroughput_le γ t x i
  rw [heq0, userThroughput_zero_right, hmax] at hle; linarith

/-- Auxiliary strict concavity step when $t_1 \in (0, 1)$ and $t_2 = 0$. -/
private theorem strictConcave_step_right_zero {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {t₁ θ : ℝ}
    (ht₁₀ : 0 < t₁) (ht₁₁ : t₁ < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    θ * maxMinThroughput γ t₁ + (1 - θ) * maxMinThroughput γ 0 <
      maxMinThroughput γ (θ * t₁ + (1 - θ) * 0) := by
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i ↦ (hγ i).le
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K))
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := exists_maxMinThroughput_maximizer hγ_nonneg ht₁₀.le ht₁₁.le
  set tθ : ℝ := θ * t₁
  have htθ₀ : 0 < tθ := mul_pos hθ₀ ht₁₀
  set y : Fin K → ℝ := fun i ↦ θ * x₁ i + (1 - θ) / K
  have hy_nonneg : ∀ i : Fin K, 0 ≤ y i := fun i ↦
    add_nonneg (mul_nonneg hθ₀.le (hx₁_mem.1 i).1) (div_nonneg (sub_nonneg.mpr hθ₁.le) hK_pos.le)
  have hy_sum : ∑ i : Fin K, y i ≤ 1 - tθ := by
    simp only [y, tθ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hK_pos.ne']; nlinarith [hx₁_mem.2]
  have hy_mem : y ∈ ulSimplex K tθ :=
    ⟨fun i ↦ ⟨hy_nonneg i, by
      have := Finset.single_le_sum (fun j _ ↦ hy_nonneg j) (Finset.mem_univ i); nlinarith⟩, hy_sum⟩
  simp only [maxMinThroughput_zero, mul_zero, add_zero]
  calc
    θ * maxMinThroughput γ t₁ = θ * minThroughput γ t₁ x₁ := by rw [hx₁_max]
    _ < minThroughput γ tθ y := by
      simp_rw [minThroughput_def]; rw [Finset.lt_inf'_iff]; intro i _
      calc
        θ * minThroughput γ t₁ x₁ ≤ θ * userThroughput (γ i) t₁ (x₁ i) :=
          mul_le_mul_of_nonneg_left (minThroughput_le γ t₁ x₁ i) hθ₀.le
        _ = userThroughput (γ i) tθ (θ * x₁ i) :=
          (userThroughput_smul (γ i) hθ₀.le t₁ (x₁ i)).symm
        _ < userThroughput (γ i) tθ (y i) :=
          strictMonoOn_userThroughput_right (hγ i) htθ₀
            (mul_nonneg hθ₀.le (hx₁_mem.1 i).1) (hy_nonneg i)
            (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hθ₁) hK_pos))
    _ ≤ maxMinThroughput γ tθ := minThroughput_le_maxMinThroughput hγ_nonneg htθ₀.le hy_mem

/-- Auxiliary strict concavity step when $t_1 \in (0, 1)$ and $t_2 = 1$. -/
private theorem strictConcave_step_right_one {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {t₁ θ : ℝ}
    (ht₁₀ : 0 < t₁) (ht₁₁ : t₁ < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    θ * maxMinThroughput γ t₁ + (1 - θ) * maxMinThroughput γ 1 <
      maxMinThroughput γ (θ * t₁ + (1 - θ) * 1) := by
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i ↦ (hγ i).le
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := exists_maxMinThroughput_maximizer hγ_nonneg ht₁₀.le ht₁₁.le
  have hx₁_pos := maximizer_coord_pos hγ ht₁₀ ht₁₁ hx₁_mem hx₁_max
  set tθ : ℝ := θ * t₁ + (1 - θ)
  have htθ₀ : 0 < tθ := add_pos (mul_pos hθ₀ ht₁₀) (sub_pos.mpr hθ₁)
  set y : Fin K → ℝ := fun i ↦ θ * x₁ i
  have hy_mem : y ∈ ulSimplex K tθ :=
    ⟨fun i ↦ ⟨mul_nonneg hθ₀.le (hx₁_mem.1 i).1, by nlinarith [(hx₁_mem.1 i).2]⟩,
      by simp only [y, tθ, ← Finset.mul_sum]; nlinarith [hx₁_mem.2]⟩
  simp only [maxMinThroughput_one, mul_zero, add_zero, mul_one]
  calc
    θ * maxMinThroughput γ t₁ = θ * minThroughput γ t₁ x₁ := by rw [hx₁_max]
    _ < minThroughput γ tθ y := by
      simp_rw [minThroughput_def]; rw [Finset.lt_inf'_iff]; intro i _
      calc
        θ * minThroughput γ t₁ x₁ ≤ θ * userThroughput (γ i) t₁ (x₁ i) :=
          mul_le_mul_of_nonneg_left (minThroughput_le γ t₁ x₁ i) hθ₀.le
        _ = userThroughput (γ i) (θ * t₁) (y i) :=
          (userThroughput_smul (γ i) hθ₀.le t₁ (x₁ i)).symm
        _ < userThroughput (γ i) tθ (y i) :=
          strictMonoOn_userThroughput_left (hγ i) (mul_pos hθ₀ (hx₁_pos i))
            (mul_nonneg hθ₀.le ht₁₀.le) htθ₀.le (by simp only [tθ]; linarith [sub_pos.mpr hθ₁])
    _ ≤ maxMinThroughput γ tθ := minThroughput_le_maxMinThroughput hγ_nonneg htθ₀.le hy_mem

/-- Auxiliary strict concavity step in the interior $t_1, t_2 \in (0, 1)$ with $t_1 \ne t_2$. -/
private theorem strictConcave_step_interior {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {t₁ t₂ θ : ℝ}
    (ht₁₀ : 0 < t₁) (ht₁₁ : t₁ < 1) (ht₂₀ : 0 < t₂) (ht₂₁ : t₂ < 1) (hne : t₁ ≠ t₂)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    θ * maxMinThroughput γ t₁ + (1 - θ) * maxMinThroughput γ t₂ <
      maxMinThroughput γ (θ * t₁ + (1 - θ) * t₂) := by
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i ↦ (hγ i).le
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := exists_maxMinThroughput_maximizer hγ_nonneg ht₁₀.le ht₁₁.le
  obtain ⟨x₂, hx₂_mem, hx₂_max⟩ := exists_maxMinThroughput_maximizer hγ_nonneg ht₂₀.le ht₂₁.le
  obtain ⟨hsum₁, huser₁⟩ := maxMinThroughput_active_constraints hγ ht₁₀ ht₁₁ hx₁_mem hx₁_max
  obtain ⟨hsum₂, huser₂⟩ := maxMinThroughput_active_constraints hγ ht₂₀ ht₂₁ hx₂_mem hx₂_max
  have hx₁_pos := maximizer_coord_pos hγ ht₁₀ ht₁₁ hx₁_mem hx₁_max
  have hx₂_pos := maximizer_coord_pos hγ ht₂₀ ht₂₁ hx₂_mem hx₂_max
  have hex_nonray : ∃ i₀ : Fin K, t₁ * x₂ i₀ ≠ t₂ * x₁ i₀ := by
    by_contra hall; push Not at hall
    have hsum_eq : t₁ * (1 - t₂) = t₂ * (1 - t₁) := calc
      t₁ * (1 - t₂) = t₁ * ∑ i : Fin K, x₂ i := by rw [hsum₂]
      _ = ∑ i : Fin K, t₁ * x₂ i := by rw [Finset.mul_sum]
      _ = ∑ i : Fin K, t₂ * x₁ i := Finset.sum_congr rfl fun i _ ↦ hall i
      _ = t₂ * ∑ i : Fin K, x₁ i := by rw [← Finset.mul_sum]
      _ = t₂ * (1 - t₁) := by rw [hsum₁]
    exact hne (by linarith)
  obtain ⟨i₀, hi₀⟩ := hex_nonray
  have hall_nonray : ∀ i : Fin K, t₁ * x₂ i ≠ t₂ * x₁ i := by
    intro i hcol
    have hc_pos : 0 < t₂ / t₁ := div_pos ht₂₀ ht₁₀
    have hx₂_eq : x₂ i = (t₂ / t₁) * x₁ i :=
      mul_left_cancel₀ ht₁₀.ne' (hcol.trans (by field_simp [ht₁₀.ne']))
    have hratio : maxMinThroughput γ t₂ = (t₂ / t₁) * maxMinThroughput γ t₁ := calc
      maxMinThroughput γ t₂ = userThroughput (γ i) t₂ (x₂ i) := (huser₂ i).symm
      _ = userThroughput (γ i) ((t₂ / t₁) * t₁) ((t₂ / t₁) * x₁ i) := by
        rw [hx₂_eq]; congr 1; field_simp [ht₁₀.ne']
      _ = (t₂ / t₁) * userThroughput (γ i) t₁ (x₁ i) :=
        userThroughput_smul (γ i) hc_pos.le t₁ (x₁ i)
      _ = (t₂ / t₁) * maxMinThroughput γ t₁ := by rw [huser₁ i]
    have heq_thr : userThroughput (γ i₀) t₂ (x₂ i₀) =
        userThroughput (γ i₀) t₂ ((t₂ / t₁) * x₁ i₀) := calc
      userThroughput (γ i₀) t₂ (x₂ i₀) = maxMinThroughput γ t₂ := huser₂ i₀
      _ = (t₂ / t₁) * maxMinThroughput γ t₁ := hratio
      _ = (t₂ / t₁) * userThroughput (γ i₀) t₁ (x₁ i₀) := by rw [huser₁ i₀]
      _ = userThroughput (γ i₀) ((t₂ / t₁) * t₁) ((t₂ / t₁) * x₁ i₀) :=
        (userThroughput_smul (γ i₀) hc_pos.le t₁ (x₁ i₀)).symm
      _ = userThroughput (γ i₀) t₂ ((t₂ / t₁) * x₁ i₀) := by congr 1; field_simp [ht₁₀.ne']
    have hx₂_i₀ : x₂ i₀ = (t₂ / t₁) * x₁ i₀ :=
      (strictMonoOn_userThroughput_right (hγ i₀) ht₂₀).injOn
        (hx₂_mem.1 i₀).1 (mul_nonneg hc_pos.le (hx₁_mem.1 i₀).1) heq_thr
    exact hi₀ (by rw [hx₂_i₀]; field_simp [ht₁₀.ne'])
  set tθ : ℝ := θ * t₁ + (1 - θ) * t₂
  have htθ₀ : 0 < tθ := add_pos (mul_pos hθ₀ ht₁₀) (mul_pos (sub_pos.mpr hθ₁) ht₂₀)
  set y : Fin K → ℝ := fun i ↦ θ * x₁ i + (1 - θ) * x₂ i
  have hy_mem : y ∈ ulSimplex K tθ := by
    have hconv := convex_ulSimplex K 0
      (x := x₁) ⟨hx₁_mem.1, by linarith [hx₁_mem.2, ht₁₀]⟩
      (y := x₂) ⟨hx₂_mem.1, by linarith [hx₂_mem.2, ht₂₀]⟩
      hθ₀.le (sub_nonneg.mpr hθ₁.le) (add_sub_cancel θ 1)
    refine ⟨hconv.1, ?_⟩
    simp only [y, tθ, Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith [hx₁_mem.2, hx₂_mem.2]
  calc
    θ * maxMinThroughput γ t₁ + (1 - θ) * maxMinThroughput γ t₂
      < minThroughput γ tθ y := by
        rw [minThroughput_def, Finset.lt_inf'_iff]; intro i _
        rw [← huser₁ i, ← huser₂ i]
        exact strictConcaveOn_userThroughput_segment (hγ i)
          ht₁₀ (hx₁_pos i) ht₂₀ (hx₂_pos i) (hall_nonray i) hθ₀ hθ₁
    _ ≤ maxMinThroughput γ tθ := minThroughput_le_maxMinThroughput hγ_nonneg htθ₀.le hy_mem

/-- **Proposition 1** (`IGBSG_V7.tex:212-214`, `IGBSG_V7.tex:415-447`):
$g(\tau_0)$ is strictly concave with respect to $\tau_0 \in [0, 1]$ whenever $\gamma_i > 0$ for
all $i = 1, \ldots, K$. -/
theorem strictConcaveOn_maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (maxMinThroughput γ) := by
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha₁ : a < 1 := by linarith
  simp only [smul_eq_mul]
  rcases ht₁.1.eq_or_lt with rfl | ht₁₀
  · rcases ht₂.2.eq_or_lt with rfl | ht₂₁
    · simp only [maxMinThroughput_zero, maxMinThroughput_one, mul_zero, add_zero]
      exact maxMinThroughput_pos hγ (by linarith) (by linarith)
    · have ht₂₀ : 0 < t₂ := lt_of_le_of_ne ht₂.1 hne
      have hsymm := strictConcave_step_right_zero hγ ht₂₀ ht₂₁ (sub_pos.mpr ha₁) (by linarith)
      have hcomm : (1 - a) * t₂ + (1 - (1 - a)) * 0 = a * 0 + (1 - a) * t₂ := by ring
      rw [hcomm] at hsymm; linarith
  · rcases ht₁.2.eq_or_lt with rfl | ht₁₁
    · rcases ht₂.1.eq_or_lt with rfl | ht₂₀
      · simp only [maxMinThroughput_one, maxMinThroughput_zero, mul_zero, add_zero]
        exact maxMinThroughput_pos hγ (by linarith) (by linarith)
      · have ht₂₁ : t₂ < 1 := lt_of_le_of_ne ht₂.2 (Ne.symm hne)
        have hsymm := strictConcave_step_right_one hγ ht₂₀ ht₂₁ (sub_pos.mpr ha₁) (by linarith)
        have hcomm : (1 - a) * t₂ + (1 - (1 - a)) * 1 = a * 1 + (1 - a) * t₂ := by ring
        rw [hcomm] at hsymm; linarith
    · rcases ht₂.1.eq_or_lt with rfl | ht₂₀
      · exact strictConcave_step_right_zero hγ ht₁₀ ht₁₁ ha ha₁
      · rcases ht₂.2.eq_or_lt with rfl | ht₂₁
        · exact strictConcave_step_right_one hγ ht₁₀ ht₁₁ ha ha₁
        · exact strictConcave_step_interior hγ ht₁₀ ht₁₁ ht₂₀ ht₂₁ hne ha ha₁

/-- Continuity of $g(\tau_0)$ on the closed interval $[0, 1]$ for $\gamma_i > 0$. -/
theorem continuousOn_maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    ContinuousOn (maxMinThroughput γ) (Set.Icc (0 : ℝ) 1) := by
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i ↦ (hγ i).le
  obtain ⟨i₀⟩ := ‹Nonempty (Fin K)›
  have hcont_ioo : ContinuousOn (maxMinThroughput γ) (Set.Ioo (0 : ℝ) 1) := by
    have hconc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (maxMinThroughput γ) :=
      ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦
        (strictConcaveOn_maxMinThroughput hγ).concaveOn.2
          (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) ha hb hab⟩
    exact hconc.continuousOn isOpen_Ioo
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht₀
  · rw [ContinuousWithinAt, maxMinThroughput_zero]
    have hmem : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 1), s ∈ Set.Icc (0 : ℝ) 1 :=
      self_mem_nhdsWithin
    have hmap : Set.MapsTo (fun s : ℝ ↦ (s, (1 : ℝ))) (Set.Icc (0 : ℝ) 1)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := fun s hs ↦ ⟨hs.1, zero_le_one⟩
    have hupper : Filter.Tendsto (fun s : ℝ ↦ userThroughput (γ i₀) s 1)
        (nhdsWithin (0 : ℝ) (Set.Icc 0 1)) (nhds 0) := by
      have hcont := ((continuousOn_userThroughput (hγ_nonneg i₀)).comp
        (f := fun s : ℝ ↦ (s, (1 : ℝ)))
        (continuous_id.prodMk continuous_const).continuousOn hmap)
        0 ⟨le_rfl, zero_le_one⟩
      simpa [ContinuousWithinAt, Function.comp_def] using hcont
    have hlow : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ))
        (nhdsWithin (0 : ℝ) (Set.Icc 0 1)) (nhds 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupper
      (hmem.mono fun s hs ↦ maxMinThroughput_nonneg hγ_nonneg hs.1 hs.2) (hmem.mono fun s hs ↦ ?_)
    obtain ⟨τ, hτ_mem, hτ_max⟩ := exists_maxMinThroughput_maximizer hγ_nonneg hs.1 hs.2
    calc
      maxMinThroughput γ s = minThroughput γ s τ := hτ_max.symm
      _ ≤ userThroughput (γ i₀) s (τ i₀) := minThroughput_le γ s τ i₀
      _ ≤ userThroughput (γ i₀) s 1 := by
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp
        · exact (strictMonoOn_userThroughput_right (hγ i₀) hs_pos).monotoneOn
            (hτ_mem.1 i₀).1 zero_le_one (hτ_mem.1 i₀).2
  · rcases ht.2.eq_or_lt with rfl | ht₁
    · rw [ContinuousWithinAt, maxMinThroughput_one]
      have hmem : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Icc 0 1), s ∈ Set.Icc (0 : ℝ) 1 :=
        self_mem_nhdsWithin
      have hmap : Set.MapsTo (fun s : ℝ ↦ (1, 1 - s)) (Set.Icc (0 : ℝ) 1)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
        fun s hs ↦ ⟨zero_le_one, sub_nonneg.mpr hs.2⟩
      have hupper : Filter.Tendsto (fun s : ℝ ↦ userThroughput (γ i₀) 1 (1 - s))
          (nhdsWithin (1 : ℝ) (Set.Icc 0 1)) (nhds 0) := by
        have hcont := ((continuousOn_userThroughput (hγ_nonneg i₀)).comp
          (f := fun s : ℝ ↦ (1, 1 - s))
          (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn hmap)
          1 ⟨zero_le_one, le_rfl⟩
        simpa [ContinuousWithinAt, Function.comp_def] using hcont
      have hlow : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ))
          (nhdsWithin (1 : ℝ) (Set.Icc 0 1)) (nhds 0) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupper
        (hmem.mono fun s hs ↦ maxMinThroughput_nonneg hγ_nonneg hs.1 hs.2)
        (hmem.mono fun s hs ↦ ?_)
      obtain ⟨τ, hτ_mem, hτ_max⟩ := exists_maxMinThroughput_maximizer hγ_nonneg hs.1 hs.2
      have hτ_le_sub : τ i₀ ≤ 1 - s := by
        have hle_sum := Finset.single_le_sum (fun i _ ↦ (hτ_mem.1 i).1) (Finset.mem_univ i₀)
        linarith [hτ_mem.2]
      calc
        maxMinThroughput γ s = minThroughput γ s τ := hτ_max.symm
        _ ≤ userThroughput (γ i₀) s (τ i₀) := minThroughput_le γ s τ i₀
        _ ≤ userThroughput (γ i₀) 1 (τ i₀) := by
          rcases (hτ_mem.1 i₀).1.eq_or_lt with h0 | hpos
          · simp [← h0]
          · exact (strictMonoOn_userThroughput_left (hγ i₀) hpos).monotoneOn hs.1 zero_le_one hs.2
        _ ≤ userThroughput (γ i₀) 1 (1 - s) :=
          (strictMonoOn_userThroughput_right (hγ i₀) zero_lt_one).monotoneOn
            (hτ_mem.1 i₀).1 (sub_nonneg.mpr hs.2) hτ_le_sub
    · exact (isOpen_Ioo.continuousOn_iff.mp hcont_ioo ⟨ht₀, ht₁⟩).continuousWithinAt

/-- Every global maximizer $\tau_0^* \in [0, 1]$ of $g(\tau_0)$ lies strictly in the open
interval $(0, 1)$. -/
theorem maxMin_opt_mem_Ioo {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1) (hmax : IsMaxOn (maxMinThroughput γ) (Set.Icc 0 1) τ₀) :
    τ₀ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmid_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < maxMinThroughput γ τ₀ :=
    lt_of_lt_of_le (maxMinThroughput_pos hγ (by norm_num) (by norm_num))
      (isMaxOn_iff.mp hmax _ hmid_mem)
  refine ⟨lt_of_le_of_ne hτ₀.1 ?_, lt_of_le_of_ne hτ₀.2 ?_⟩
  · rintro rfl; rw [maxMinThroughput_zero] at hpos; exact lt_irrefl _ hpos
  · rintro rfl; rw [maxMinThroughput_one] at hpos; exact lt_irrefl _ hpos

/-- Existence and uniqueness of the optimal downlink WPT time fraction $\tau_0^* \in [0, 1]$
maximizing $g(\tau_0)$ (`IGBSG_V7.tex:205`, `IGBSG_V7.tex:212-214`). -/
theorem existsUnique_maxMin_opt {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    ∃! τ₀ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (maxMinThroughput γ) (Set.Icc 0 1) τ₀ := by
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (continuousOn_maxMinThroughput hγ)
  refine ⟨τ₀, ⟨hτ₀_mem, hτ₀_max⟩, fun t₁ ⟨ht₁_mem, ht₁_max⟩ ↦ ?_⟩
  by_contra hne
  set m : ℝ := (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * τ₀
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 ht₁_mem hτ₀_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsc := (strictConcaveOn_maxMinThroughput hγ).2 ht₁_mem hτ₀_mem hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have hle₁ : maxMinThroughput γ m ≤ maxMinThroughput γ t₁ := isMaxOn_iff.mp ht₁_max _ hm_mem
  have hle₂ : maxMinThroughput γ m ≤ maxMinThroughput γ τ₀ := isMaxOn_iff.mp hτ₀_max _ hm_mem
  linarith

end Papers.arxiv_1403_3665
