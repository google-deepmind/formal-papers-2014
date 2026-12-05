module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LocalGraphTopology.LocalWeakConvergence
public import Papers.arxiv_1401_2521.Defs
public import Papers.arxiv_1401_2521.LimitMeasure

import Papers.arxiv_1401_2521.BallCounting
import Papers.arxiv_1401_2521.BallExpectation
import Papers.arxiv_1401_2521.FourthMoment
import Papers.arxiv_1401_2521.LimitBallProb

/-!
# Random Local Limit of Deák's Random Tree Model (Theorem 1)

Formalizes Theorem 1 (`\label{tree_limit}`, `main.tex:100–103`) from Attila Deák, *Limits of
Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201): the random tree
sequence distributed according to `deakTreeMeasure` converges in the sense of random local
convergence (`HasRandomLocalLimit`) to `deakLimitMeasure`, which is concentrated on infinite
rooted trees (`IsInfiniteTreeClass`).

## Main declarations

- `Papers.«arxiv-1401.2521».deakTree_hasRandomLocalLimit`
- `Papers.«arxiv-1401.2521».deakTree_hasRandomLocalLimit_max`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.2521v1`):
- Section 2 (`\label{basic_def}`), Theorem 1 (`\label{tree_limit}`, lines 100–103) and Section 5
  (`main.tex:747–809`): `deakTree_hasRandomLocalLimit`, `deakTree_hasRandomLocalLimit_max`.

## Formalization notes

The finite-cutoff approximation avoids the `r_i = 1` lower-bound indexing discrepancy in
Eqs. (30)–(31) and the automorphism-product slip in the proof of Lemma 8.
-/

public section

namespace Papers.arxiv_1401_2521

open scoped BigOperators Nat Topology
open Filter MeasureTheory SimpleGraph

private lemma measureReal_iUnion_fintype_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsFiniteMeasure μ] (s : ι → Set α) :
    μ.real (⋃ i : ι, s i) ≤ ∑ i : ι, μ.real (s i) := by
  have hfin : ∑ i : ι, μ (s i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (s i)
  have hle : μ (⋃ i : ι, s i) ≤ ∑ i : ι, μ (s i) :=
    (measure_iUnion_le s).trans_eq (tsum_fintype _)
  simpa [Measure.real, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (s i))] using
    ENNReal.toReal_mono hfin hle

private lemma ballProb_markov_sub_le {n : ℕ} (hn : 2 ≤ n) (f : LabeledTree n → ℝ)
    (hf : ∀ T : LabeledTree n, 0 ≤ f T) {ε : ℝ} (hε : 0 < ε) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | f T > ε} ≤
      (∫ T, f T ∂(deakTreeMeasure n hn)) / ε := by
  let S : Set (LabeledTree n) := {T : LabeledTree n | f T > ε}
  have hpoint : ∀ T : LabeledTree n, S.indicator (fun _ ↦ ε) T ≤ f T := fun T ↦ by
    by_cases hT : T ∈ S
    · rw [Set.indicator_of_mem hT]
      exact le_of_lt hT
    · rw [Set.indicator_of_notMem hT]
      exact hf T
  have hint_ind :
      ∫ T, S.indicator (fun _ ↦ ε) T ∂(deakTreeMeasure n hn) =
        ε * (deakTreeMeasure n hn).real S := by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_comm]
  have hint_le : ε * (deakTreeMeasure n hn).real S ≤ ∫ T, f T ∂(deakTreeMeasure n hn) := by
    rw [← hint_ind]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpoint
  rw [le_div_iff₀ hε, mul_comm]
  exact hint_le

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_ballProb_diff_of_fin_tree {k : ℕ} {G₀ : SimpleGraph (Fin k)}
    (hG₀ : G₀.IsTree) (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l)
    (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (deakTreeMeasure (n + 2) (by omega)).real
          {T : LabeledTree (n + 2) |
            |ballProb l (RootedCountableClass.mk
                (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))
              (SimpleGraph.empiricalRootMeasure T.1) -
            ballProb l (RootedCountableClass.mk
                (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))
              deakLimitMeasure| > ε})
      atTop (𝓝 0) := by
  classical
  let F : RootedCountableClass :=
    RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)
  let p_lim : ℝ := limitBallProb l F
  let p_n : ∀ n : ℕ, LabeledTree (n + 2) → ℝ := fun _ T ↦
    ballProb l F (SimpleGraph.empiricalRootMeasure T.1)
  have hp_lim_eq :
      ballProb l (RootedCountableClass.mk
          (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)) deakLimitMeasure =
        p_lim :=
    ballProb_deakLimitMeasure l F
  simp_rw [hp_lim_eq]
  change Tendsto
    (fun n : ℕ ↦ (deakTreeMeasure (n + 2) (by omega)).real
      {T : LabeledTree (n + 2) | |p_n n T - p_lim| > ε}) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  let L₀ := depthLayer G₀ x₀ l
  let A : ℝ := Nat.card (PointedIso G₀ x₀ G₀ x₀)
  have hApos : 0 < A := Nat.cast_pos.mpr (card_pointedIso_pos G₀ x₀)
  obtain ⟨hconst_n, hconst_M⟩ := tendsto_sum_forestCount_div_n_const hG₀ x₀ hl hdepth
  let δ₀ : ℝ := min (ε / 6) (ε * η / 12)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hconst_M δ₀ hδ₀
  have hM_self := hM M le_rfl
  let F_lt := @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l)
    (Classical.decPred _) Finset.univ
  let K_lt : ℝ := ∏ v ∈ F_lt, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)
  let g : (L₀ → ℕ) → ℝ := fun rL ↦
    (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
      ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ rL u))
  let L_M : ℝ := ∑ rL : L₀ → Fin (M + 1), g (fun u ↦ (rL u).1)
  have hLM_dist : |L_M - p_lim| < δ₀ := by
    simpa [Real.dist_eq, L_M, p_lim, F, L₀, A, F_lt, K_lt, g] using hM_self
  have hLM_eps : |L_M - p_lim| < ε / 6 := lt_of_lt_of_le hLM_dist (min_le_left _ _)
  have hLM_eta : p_lim - L_M < ε * η / 12 := by
    have h1 : p_lim - L_M ≤ |L_M - p_lim| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hLM_dist (min_le_right _ _))
  let S_M : ∀ n : ℕ, LabeledTree (n + 2) → ℝ := fun n T ↦
    (1 / A) * ∑ rL : L₀ → Fin (M + 1),
      forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / ((n + 2 : ℕ) : ℝ)
  have hES_eq : ∀ n : ℕ,
      (∫ T, S_M n T ∂(deakTreeMeasure (n + 2) (by omega))) =
        (1 / A) * ∑ rL : L₀ → Fin (M + 1),
          (∫ T : LabeledTree (n + 2),
            forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T
              ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    simp only [S_M]
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    congr 1
    refine Finset.sum_congr rfl fun rL _ ↦ ?_
    rw [integral_div]
  have hES_lim :
      Tendsto (fun n : ℕ ↦ ∫ T, S_M n T ∂(deakTreeMeasure (n + 2) (by omega)))
        atTop (𝓝 L_M) := by
    simp_rw [hES_eq]
    exact hconst_n M
  have hp_lim :
      Tendsto (fun n : ℕ ↦ ∫ T, p_n n T ∂(deakTreeMeasure (n + 2) (by omega)))
        atTop (𝓝 p_lim) :=
    tendsto_integral_ballProb_empiricalRootMeasure hl F
  have hev_ES : ∀ᶠ n : ℕ in atTop,
      |(∫ T, S_M n T ∂(deakTreeMeasure (n + 2) (by omega))) - p_lim| < ε / 3 := by
    obtain ⟨N_ES, hN_ES⟩ := Metric.tendsto_atTop.mp hES_lim (ε / 6) (by positivity)
    filter_upwards [eventually_atTop.mpr ⟨N_ES, hN_ES⟩] with n hn
    rw [Real.dist_eq] at hn
    calc |(∫ T, S_M n T ∂(deakTreeMeasure (n + 2) (by omega))) - p_lim|
        ≤ |(∫ T, S_M n T ∂(deakTreeMeasure (n + 2) (by omega))) - L_M| + |L_M - p_lim| :=
          abs_sub_le _ _ _
      _ < ε / 6 + ε / 6 := add_lt_add hn hLM_eps
      _ = ε / 3 := by ring
  have hev_diff : ∀ᶠ n : ℕ in atTop,
      (∫ T, (p_n n T - S_M n T) ∂(deakTreeMeasure (n + 2) (by omega))) < ε * η / 6 := by
    have hsub_lim := hp_lim.sub hES_lim
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        (∫ T, p_n n T ∂(deakTreeMeasure (n + 2) (by omega))) -
          (∫ T, S_M n T ∂(deakTreeMeasure (n + 2) (by omega))) < ε * η / 6 :=
      hsub_lim.eventually_lt_const (by linarith [mul_pos hε hη])
    filter_upwards [hev_lt] with n hn
    rwa [integral_sub Integrable.of_finite Integrable.of_finite]
  let N_M : ℕ := Fintype.card (L₀ → Fin (M + 1))
  have hNM_pos : 0 < N_M := Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
  let δ : ℝ := (ε * A) / (3 * (N_M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let E : (L₀ → Fin (M + 1)) → ∀ n : ℕ, Set (LabeledTree (n + 2)) := fun rL n ↦
    {T : LabeledTree (n + 2) |
      |forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T -
          ∫ T', forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T'
            ∂(deakTreeMeasure (n + 2) (by omega))| /
        ((n + 2 : ℕ) : ℝ) > δ}
  have hev_union : ∀ᶠ n : ℕ in atTop,
      ∑ rL : L₀ → Fin (M + 1), (deakTreeMeasure (n + 2) (by omega)).real (E rL n) < η / 2 := by
    have hE_lim : ∀ rL : L₀ → Fin (M + 1),
        Tendsto (fun n : ℕ ↦ (deakTreeMeasure (n + 2) (by omega)).real (E rL n))
          atTop (𝓝 0) := fun rL ↦ by
      obtain ⟨C, _, hC⟩ := labeled_tree_deviation G₀ hG₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1))
      have hden : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 2 * δ ^ 4)) atTop atTop := by
        have hnat : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop := by
          push_cast
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hsq : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 2) atTop atTop :=
          (hnat.atTop_mul_atTop₀ hnat).congr fun n ↦ (sq _).symm
        exact hsq.atTop_mul_const (by positivity)
      exact squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun n ↦ hC (n + 2) (by omega) δ hδ_pos)
        (hden.const_div_atTop C)
    have hsum_lim :
        Tendsto (fun n : ℕ ↦ ∑ rL : L₀ → Fin (M + 1),
            (deakTreeMeasure (n + 2) (by omega)).real (E rL n))
          atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_real Finset.univ fun rL _ ↦ hE_lim rL
    exact hsum_lim.eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_ES.and (hev_diff.and hev_union))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hES_n, hdiff_n, hunion_n⟩ := hN n hn
  let A₁ : Set (LabeledTree (n + 2)) := {T | p_n n T - S_M n T > ε / 3}
  let A₂ : Set (LabeledTree (n + 2)) :=
    {T | |S_M n T - ∫ T', S_M n T' ∂(deakTreeMeasure (n + 2) (by omega))| > ε / 3}
  have hsub_A : {T : LabeledTree (n + 2) | |p_n n T - p_lim| > ε} ⊆ A₁ ∪ A₂ := fun T hT ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, A₁, A₂] at hnot
    have hnn : 0 ≤ p_n n T - S_M n T :=
      sub_nonneg.mpr (sum_forestCount_div_le_ballProb_empiricalRootMeasure hG₀ x₀ hl hdepth T)
    have htri : |p_n n T - p_lim| < ε := by
      let μS : ℝ := ∫ T', S_M n T' ∂(deakTreeMeasure (n + 2) (by omega))
      calc |p_n n T - p_lim|
          = |(p_n n T - S_M n T) + ((S_M n T - μS) + (μS - p_lim))| := by
            congr 1; ring
        _ ≤ |p_n n T - S_M n T| + |(S_M n T - μS) + (μS - p_lim)| := abs_add_le _ _
        _ ≤ |p_n n T - S_M n T| + (|S_M n T - μS| + |μS - p_lim|) := by
            gcongr; exact abs_add_le _ _
        _ = (p_n n T - S_M n T) + |S_M n T - μS| + |μS - p_lim| := by
            rw [abs_of_nonneg hnn]; ring
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hnot.1, hnot.2, hES_n]
        _ = ε := by ring
    exact absurd hT (not_lt_of_ge htri.le)
  have hsub_A₂ : A₂ ⊆ ⋃ rL : L₀ → Fin (M + 1), E rL n := fun T hT ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt, E] at hnot
    have hS_diff :
        |S_M n T - ∫ T', S_M n T' ∂(deakTreeMeasure (n + 2) (by omega))| ≤ ε / 3 := by
      rw [hES_eq n]
      dsimp only [S_M]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / A), ← Finset.sum_sub_distrib]
      have hterm_abs : ∀ rL : L₀ → Fin (M + 1),
          |forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / ((n + 2 : ℕ) : ℝ) -
              (∫ T', forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T'
                  ∂(deakTreeMeasure (n + 2) (by omega))) /
                ((n + 2 : ℕ) : ℝ)| ≤ δ := fun rL ↦ by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < ((n + 2 : ℕ) : ℝ))]
        exact hnot rL
      calc (1 / A) * |∑ rL : L₀ → Fin (M + 1),
              (forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / ((n + 2 : ℕ) : ℝ) -
                (∫ T', forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T'
                    ∂(deakTreeMeasure (n + 2) (by omega))) /
                  ((n + 2 : ℕ) : ℝ))|
          ≤ (1 / A) * ∑ rL : L₀ → Fin (M + 1),
              |forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / ((n + 2 : ℕ) : ℝ) -
                (∫ T', forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T'
                    ∂(deakTreeMeasure (n + 2) (by omega))) /
                  ((n + 2 : ℕ) : ℝ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 / A) * ∑ _rL : L₀ → Fin (M + 1), δ := by
            gcongr with rL _; exact hterm_abs rL
        _ = (1 / A) * ((N_M : ℝ) * δ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ε / 3 := by
            dsimp only [δ]
            have hNM_ne : (N_M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNM_pos.ne'
            field_simp [hApos.ne', hNM_ne]
    exact absurd hT (not_lt_of_ge hS_diff)
  have hmarkov : (deakTreeMeasure (n + 2) (by omega)).real A₁ < η / 2 := by
    have hm := ballProb_markov_sub_le (by omega : 2 ≤ n + 2)
      (fun T ↦ p_n n T - S_M n T)
      (fun T ↦ sub_nonneg.mpr
        (sum_forestCount_div_le_ballProb_empiricalRootMeasure hG₀ x₀ hl hdepth T))
      (by positivity : 0 < ε / 3)
    have hdiv : (∫ T, (p_n n T - S_M n T) ∂(deakTreeMeasure (n + 2) (by omega))) / (ε / 3) <
        (ε * η / 6) / (ε / 3) :=
      div_lt_div_of_pos_right hdiff_n (by positivity)
    have heq : (ε * η / 6) / (ε / 3) = η / 2 := by field_simp; ring
    exact lt_of_le_of_lt hm (heq ▸ hdiv)
  have hdev : (deakTreeMeasure (n + 2) (by omega)).real A₂ < η / 2 := by
    have hm := measureReal_mono (μ := deakTreeMeasure (n + 2) (by omega)) hsub_A₂
      (measure_ne_top (deakTreeMeasure (n + 2) (by omega)) _)
    have hu := measureReal_iUnion_fintype_le (deakTreeMeasure (n + 2) (by omega))
      (fun rL ↦ E rL n)
    exact lt_of_le_of_lt (hm.trans hu) hunion_n
  have hmeas_lt :
      (deakTreeMeasure (n + 2) (by omega)).real
        {T : LabeledTree (n + 2) | |p_n n T - p_lim| > ε} < η := by
    have h1 := measureReal_mono (μ := deakTreeMeasure (n + 2) (by omega)) hsub_A
      (measure_ne_top (deakTreeMeasure (n + 2) (by omega)) _)
    have h2 := measureReal_union_le (μ := deakTreeMeasure (n + 2) (by omega)) A₁ A₂
    linarith [h1.trans h2, hmarkov, hdev]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hmeas_lt

private lemma deakTree_ballProb_event_congr {m n : ℕ} (h : m = n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (R : ℕ) (F : RootedCountableClass) (ε : ℝ) :
    (deakTreeMeasure m hm).real
        {T : LabeledTree m |
          |ballProb R F (SimpleGraph.empiricalRootMeasure T.1) -
            ballProb R F deakLimitMeasure| > ε} =
      (deakTreeMeasure n hn).real
        {T : LabeledTree n |
          |ballProb R F (SimpleGraph.empiricalRootMeasure T.1) -
            ballProb R F deakLimitMeasure| > ε} := by
  subst h
  rfl

/-- **Theorem 1** (`\label{tree_limit}`): the random tree sequence `(T_n)_{n ≥ 2}` distributed
according to `deakTreeMeasure (n + 2)` converges locally in probability to `deakLimitMeasure`,
which assigns full mass to infinite rooted trees (`IsInfiniteTreeClass`). -/
theorem deakTree_hasRandomLocalLimit :
    HasRandomLocalLimit (fun n ↦ deakTreeMeasure (n + 2) (by omega))
        (fun _ T ↦ T.1) deakLimitMeasure ∧
      deakLimitMeasure {x : SimpleGraph.LocallyFiniteRootedClass |
        ¬ IsInfiniteTreeClass x} = 0 := by
  refine ⟨⟨isProbabilityMeasure_deakLimitMeasure, fun l hl F _ ε hε ↦ ?_⟩,
    deakLimitMeasure_compl_isInfiniteTree_eq_zero⟩
  by_cases hF : IsFiniteRootedTree F ∧ F.ballClass l = F
  · obtain ⟨k, G₀, hG₀, x₀, hdepth, rfl⟩ := exists_fin_tree_of_isFiniteRootedTree hF.1 hF.2
    exact tendsto_ballProb_diff_of_fin_tree hG₀ x₀ hl hdepth hε
  · have hzero : ∀ n : ℕ,
        (deakTreeMeasure (n + 2) (by omega)).real
          {T : LabeledTree (n + 2) |
            |ballProb l F (SimpleGraph.empiricalRootMeasure T.1) -
              ballProb l F deakLimitMeasure| > ε} = 0 := fun n ↦ by
      have hemp :
          {T : LabeledTree (n + 2) |
            |ballProb l F (SimpleGraph.empiricalRootMeasure T.1) -
              ballProb l F deakLimitMeasure| > ε} = ∅ := by
        ext T
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [ballProb_empiricalRootMeasure_eq_zero_of_not_finiteTree T l hF,
          ballProb_deakLimitMeasure l F, limitBallProb_eq_zero_of_not_finiteTree hl hF,
          sub_zero, abs_zero]
        exact hε.le
      rw [hemp, measureReal_empty]
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- **Theorem 1** (`\label{tree_limit}`, `max n 2` indexing): version of
`deakTree_hasRandomLocalLimit` indexed over all `n : ℕ` via `max n 2`. -/
theorem deakTree_hasRandomLocalLimit_max :
    HasRandomLocalLimit (fun n ↦ deakTreeMeasure (max n 2) (le_max_right n 2))
        (fun _ T ↦ T.1) deakLimitMeasure ∧
      deakLimitMeasure {x : SimpleGraph.LocallyFiniteRootedClass |
        ¬ IsInfiniteTreeClass x} = 0 := by
  obtain ⟨⟨hprob, hconv⟩, htree⟩ := deakTree_hasRandomLocalLimit
  refine ⟨⟨hprob, fun R hR F hF ε hε ↦ ?_⟩, htree⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have heq : ∀ n : ℕ,
      (deakTreeMeasure (max (n + 2) 2) (le_max_right (n + 2) 2)).real
          {T : LabeledTree (max (n + 2) 2) |
            |ballProb R F (SimpleGraph.empiricalRootMeasure T.1) -
              ballProb R F deakLimitMeasure| > ε} =
        (deakTreeMeasure (n + 2) (by omega)).real
          {T : LabeledTree (n + 2) |
            |ballProb R F (SimpleGraph.empiricalRootMeasure T.1) -
              ballProb R F deakLimitMeasure| > ε} := fun n ↦
    deakTree_ballProb_event_congr (Nat.max_eq_left (Nat.le_add_left 2 n)) _ _ R F ε
  simp_rw [heq]
  exact hconv R hR F hF ε hε

end Papers.arxiv_1401_2521
