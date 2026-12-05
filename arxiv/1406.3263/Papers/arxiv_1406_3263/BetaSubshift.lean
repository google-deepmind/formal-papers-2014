module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Baker, Karma Dajani, Kan Jiang, "On
   univoque points for self-similar sets", arXiv:1406.3263 (v2), https://arxiv.org/abs/1406.3263.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_3263.BetaExpansions
public import Papers.arxiv_1406_3263.MainTheorem
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Core Reduction and Lexicographic Subshift-of-Finite-Type Theorem

This module formalizes the core-interval reduction, Hausdorff dimension equality, lexicographic
unique-coding characterization, and subshift-of-finite-type theorem from Section 4 of
`arXiv:1406.3263v2` under standard Lean axioms:
1. **Core interval reduction**: `betaCoreLeft`, `betaCoreInterval`, `betaCoreOpenInterval`,
   `betaCoreUnivoqueSet`, `betaCoreUniqueCodingSet`, forward invariance under `betaGreedyMap`,
   `exists_iterate_mem_betaCoreUnivoqueSet`, and `dimH_betaUnivoqueSet_eq_core`.
2. **Lexicographic criterion and subshift of finite type**: `alphaSeq`, `epsSeq`,
   `HasInfiniteGreedyOne`, `simProj_lt_one_of_forall_shift_lexLt_alphaSeq`,
   `mem_betaUniqueCodingSet_and_openCore_iff_lexLt`, `mem_betaCoreUniqueCodingSet_iff_lexLt`,
   `betaCoreUniqueCodingSet_sft`, and `isSFTSet_betaCoreUniqueCodingSet`.

## Main declarations

- `Papers.arxiv_1406_3263.betaCoreLeft`, `Papers.arxiv_1406_3263.betaCoreInterval`,
  `Papers.arxiv_1406_3263.betaCoreOpenInterval`, `Papers.arxiv_1406_3263.betaCoreUnivoqueSet`,
  `Papers.arxiv_1406_3263.betaCoreUniqueCodingSet`,
  `Papers.arxiv_1406_3263.dimH_betaUnivoqueSet_eq_core`.
- `Papers.arxiv_1406_3263.alphaSeq`, `Papers.arxiv_1406_3263.epsSeq`,
  `Papers.arxiv_1406_3263.HasInfiniteGreedyOne`,
  `Papers.arxiv_1406_3263.mem_betaCoreUniqueCodingSet_iff_lexLt`,
  `Papers.arxiv_1406_3263.betaCoreUniqueCodingSet_sft`,
  `Papers.arxiv_1406_3263.isSFTSet_betaCoreUniqueCodingSet`.

## Source correspondence

- `univoquecoding.tex`, Section 4 (lines 385–423):
  - Core reduction (lines 388–393): `betaCoreInterval`, `betaCoreUnivoqueSet`,
    `dimH_betaUnivoqueSet_eq_core`
  - Theorems 4.4 and 4.5 (lines 396–423): `betaCoreUniqueCodingSet_sft`,
    `isSFTSet_betaCoreUniqueCodingSet`, `mem_betaCoreUniqueCodingSet_iff_lexLt`

## Formalization notes

- Line 388 and Theorem 4.5 of `arXiv:1406.3263v2` write
  $(\lceil \beta \rceil - 1 - \beta) / (\beta - 1)$ instead of
  $d_\beta - 1 = (\lceil \beta \rceil - \beta) / (\beta - 1)$.
- Theorem 4.5 states strict lexicographic inequalities on the closed core interval
  $[d_\beta - 1, 1]$ rather than $(d_\beta - 1, 1)$.
-/

@[expose] public section

open Filter Metric Set SymbolicDynamics.FullShift TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_3263

/-! ### Section 1: Core Interval Reduction and Hausdorff Dimension -/

section CoreReduction

/-- Left endpoint $c_\beta = (\lceil \beta \rceil_+ - \beta) / (\beta - 1)$ of the core interval. -/
noncomputable def betaCoreLeft (β : ℝ) : ℝ := ((⌈β⌉₊ : ℝ) - β) / (β - 1)
/-- Definitional unfolding of `betaCoreLeft`. -/
lemma betaCoreLeft_def (β : ℝ) : betaCoreLeft β = ((⌈β⌉₊ : ℝ) - β) / (β - 1) := rfl

/-- Closed core interval $[c_\beta, 1]$. -/
noncomputable def betaCoreInterval (β : ℝ) : Set ℝ := Set.Icc (betaCoreLeft β) 1
/-- Definitional unfolding of `betaCoreInterval`. -/
lemma betaCoreInterval_def (β : ℝ) : betaCoreInterval β = Set.Icc (betaCoreLeft β) 1 := rfl

/-- Open core interval $(c_\beta, 1)$. -/
noncomputable def betaCoreOpenInterval (β : ℝ) : Set ℝ := Set.Ioo (betaCoreLeft β) 1
/-- Definitional unfolding of `betaCoreOpenInterval`. -/
lemma betaCoreOpenInterval_def (β : ℝ) : betaCoreOpenInterval β = Set.Ioo (betaCoreLeft β) 1 := rfl

/-- Core univoque set $U_\beta = U \cap [c_\beta, 1]$. -/
noncomputable def betaCoreUnivoqueSet (β : ℝ) : Set ℝ := betaUnivoqueSet β ∩ betaCoreInterval β
/-- Definitional unfolding of `betaCoreUnivoqueSet`. -/
lemma betaCoreUnivoqueSet_def (β : ℝ) :
    betaCoreUnivoqueSet β = betaUnivoqueSet β ∩ betaCoreInterval β := rfl

/-- Core unique-coding set $\widetilde{U}_\beta = \pi^{-1}(U_\beta)$. -/
noncomputable def betaCoreUniqueCodingSet (β : ℝ) : Set (ℕ → Fin ⌈β⌉₊) :=
  simProj (betaRatio β) (betaTrans β) ⁻¹' betaCoreUnivoqueSet β
/-- Definitional unfolding of `betaCoreUniqueCodingSet`. -/
lemma betaCoreUniqueCodingSet_def (β : ℝ) :
    betaCoreUniqueCodingSet β = simProj (betaRatio β) (betaTrans β) ⁻¹' betaCoreUnivoqueSet β :=
  rfl

/-- Greedy expansion $\alpha = g(1)$ of $1$ in base $\beta$. -/
noncomputable def alphaSeq (β : ℝ) [NeZero ⌈β⌉₊] : ℕ → Fin ⌈β⌉₊ := betaGreedyCoding β 1
/-- Definitional unfolding of `alphaSeq`. -/
lemma alphaSeq_def (β : ℝ) [NeZero ⌈β⌉₊] : alphaSeq β = betaGreedyCoding β 1 := rfl

/-- Complement sequence $\varepsilon_n = \overline{\alpha_n}$. -/
noncomputable def epsSeq (β : ℝ) [NeZero ⌈β⌉₊] (n : ℕ) : Fin ⌈β⌉₊ := betaCompDigit (alphaSeq β n)
/-- Definitional unfolding of `epsSeq`. -/
lemma epsSeq_def (β : ℝ) [NeZero ⌈β⌉₊] (n : ℕ) : epsSeq β n = betaCompDigit (alphaSeq β n) := rfl

/-- Predicate that the greedy expansion of $1$ in base $\beta$ has infinitely many nonzero
digits. -/
def HasInfiniteGreedyOne (β : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, betaGreedyDigitNat β ((betaGreedyMap β)^[n] 1) ≠ 0
/-- Definitional unfolding of `HasInfiniteGreedyOne`. -/
lemma hasInfiniteGreedyOne_def (β : ℝ) :
    HasInfiniteGreedyOne β =
      ∀ N : ℕ, ∃ n ≥ N, betaGreedyDigitNat β ((betaGreedyMap β)^[n] 1) ≠ 0 := rfl
/-- Characterization of `HasInfiniteGreedyOne` in terms of `alphaSeq`. -/
@[simp, grind =] lemma hasInfiniteGreedyOne_iff_alphaSeq (β : ℝ) [NeZero ⌈β⌉₊] :
    HasInfiniteGreedyOne β ↔ ∀ N : ℕ, ∃ n ≥ N, (alphaSeq β n : ℕ) ≠ 0 := Iff.rfl

/-- Identity $c_\beta = d_\beta - 1$ for $\beta > 1$. -/
theorem betaCoreLeft_eq_betaMax_sub_one {β : ℝ} (hβ : 1 < β) : betaCoreLeft β = betaMax β - 1 := by
  have hsub : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [betaCoreLeft_def, betaMax_def]; field_simp [hsub]; ring

private lemma two_le_ceil_of_one_lt' {β : ℝ} (hβ : 1 < β) : 2 ≤ ⌈β⌉₊ :=
  Nat.lt_ceil.mpr (by exact_mod_cast hβ)

private lemma ceil_sub_one_lt_self' {β : ℝ} (hβ : 1 < β) : (⌈β⌉₊ : ℝ) - 1 < β := by
  linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hβ).le]

/-- Nonnegativity $0 \le c_\beta$ for $\beta > 1$. -/
lemma betaCoreLeft_nonneg {β : ℝ} (hβ : 1 < β) : 0 ≤ betaCoreLeft β := by
  rw [betaCoreLeft_eq_betaMax_sub_one hβ]; linarith [one_le_betaMax hβ]

private lemma betaCoreLeft_lt_betaMax_div {β : ℝ} (hβ : 1 < β) :
    betaCoreLeft β < betaMax β / β := by
  have hlt := (div_lt_one (zero_lt_one.trans hβ)).mpr (ceil_sub_one_lt_self' hβ)
  linarith [betaCoreLeft_eq_betaMax_sub_one hβ, betaMax_div_add_ceil_div hβ]

/-- Reflection invariance $d_\beta - x \in U$ for $x \in U$ and $\beta > 1$. -/
lemma reflect_mem_betaUnivoqueSet {β x : ℝ} (hβ : 1 < β) (hx : x ∈ betaUnivoqueSet β) :
    betaMax β - x ∈ betaUnivoqueSet β := by
  obtain ⟨ω, hω, huniq⟩ := mem_betaUnivoqueSet_iff.mp hx
  refine mem_betaUnivoqueSet_iff.mpr ⟨fun n ↦ betaCompDigit (ω n), ?_, fun τ hτ ↦ ?_⟩
  · change simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (ω n)) = betaMax β - x
    rw [simProj_comp_betaCompDigit hβ, hω]
  · have hcomp : simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (τ n)) = x := by
      rw [simProj_comp_betaCompDigit hβ, hτ, sub_sub_cancel]
    have heq := huniq _ hcomp; funext n
    simpa only [betaCompDigit_betaCompDigit] using congr_arg betaCompDigit (congr_fun heq n)

/-- Agreement $G(x) = L(x)$ at every univoque point $x \in U$. -/
lemma betaGreedyMap_eq_betaLazyMap_of_mem_univoque {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ betaUnivoqueSet β) : betaGreedyMap β x = betaLazyMap β x := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hxI : x ∈ betaInterval β := attractorSet_betaIFS hβ ▸ univoqueSet_subset_attractorSet _ _ hx
  have h0 := congr_fun ((mem_betaUnivoqueSet_iff_greedy_eq_lazy β hβ hxI).mp hx) 0
  simp only [betaGreedyCoding_apply, betaLazyCoding_apply, Function.iterate_zero_apply] at h0
  rw [betaGreedyMap_eq_sub_digit, betaLazyMap_eq_sub_digit β hβ, h0]

/-- Forward invariance of `betaUnivoqueSet β` under `betaGreedyMap β`. -/
theorem mapsTo_betaGreedyMap_betaUnivoqueSet {β : ℝ} (hβ : 1 < β) :
    Set.MapsTo (betaGreedyMap β) (betaUnivoqueSet β) (betaUnivoqueSet β) := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  intro x hx
  have hxI : x ∈ betaInterval β := attractorSet_betaIFS hβ ▸ univoqueSet_subset_attractorSet _ _ hx
  have hcode : betaGreedyCoding β x ∈ betaUniqueCodingSet β := by
    rw [betaUniqueCodingSet_def, uniqueCodingSet_def, mem_preimage,
      simProj_betaGreedyCoding β hβ hxI]; exact hx
  have hshift := mapsTo_shift_uniqueCodingSet (betaRatio_pos hβ) (betaRatio_lt_one hβ) 1 hcode
  rw [shift_betaGreedyCoding, Function.iterate_one] at hshift
  rwa [uniqueCodingSet_def, mem_preimage,
    simProj_betaGreedyCoding β hβ (mapsTo_betaGreedyMap_betaInterval hβ hxI)] at hshift

/-- Forward invariance of `betaCoreUnivoqueSet β` under `betaGreedyMap β`. -/
theorem mapsTo_betaGreedyMap_betaCoreUnivoqueSet {β : ℝ} (hβ : 1 < β) :
    Set.MapsTo (betaGreedyMap β) (betaCoreUnivoqueSet β) (betaCoreUnivoqueSet β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hg_le_one : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → betaGreedyMap β z ≤ 1 := fun z hz0 hz1 ↦
    (lt_or_eq_of_le hz1).elim (fun hlt ↦ (mapsTo_betaGreedyMap_Ico hβ0 ⟨hz0, hlt⟩).2.le)
      (fun heq ↦ by rw [heq, betaGreedyMap_of_one_le hβ le_rfl]; linarith [Nat.le_ceil β])
  rintro x ⟨hxU, hxlo, hxhi⟩
  refine ⟨mapsTo_betaGreedyMap_betaUnivoqueSet hβ hxU, ?_,
    hg_le_one x ((betaCoreLeft_nonneg hβ).trans hxlo) hxhi⟩
  rw [betaGreedyMap_eq_betaLazyMap_of_mem_univoque hβ hxU, betaLazyMap_def,
    betaCoreLeft_eq_betaMax_sub_one hβ]
  have hy0 : 0 ≤ betaMax β - x := by
    have := betaCoreLeft_nonneg hβ; rw [betaCoreLeft_eq_betaMax_sub_one hβ] at this; linarith
  have hy1 : betaMax β - x ≤ 1 := by rw [betaCoreLeft_eq_betaMax_sub_one hβ] at hxlo; linarith
  linarith [hg_le_one (betaMax β - x) hy0 hy1]

/-- Every univoque point $x \in U \setminus \{0, d_\beta\}$ eventually enters $U_\beta$. -/
theorem exists_iterate_mem_betaCoreUnivoqueSet {β x : ℝ} (hβ : 1 < β)
    (hxU : x ∈ betaUnivoqueSet β) (hx0 : x ≠ 0) (hxd : x ≠ betaMax β) :
    ∃ k : ℕ, (betaGreedyMap β)^[k] x ∈ betaCoreUnivoqueSet β := by
  classical
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hxI : x ∈ betaInterval β := attractorSet_betaIFS hβ ▸ univoqueSet_subset_attractorSet _ _ hxU
  have hex_le1 : ∃ k : ℕ, (betaGreedyMap β)^[k] x ≤ 1 := by
    by_contra! hall_gt1
    have hconst : ∀ n : ℕ, (betaGreedyCoding β x n : ℝ) = (⌈β⌉₊ : ℝ) - 1 := fun n ↦ by
      have hle1 : 1 ≤ ⌈β⌉₊ := by have := two_le_ceil_of_one_lt' hβ; omega
      rw [betaGreedyCoding_apply, coe_betaGreedyDigit, betaGreedyDigitNat_def,
        ite_eq_right (not_lt_of_gt (hall_gt1 n)), Nat.cast_sub hle1, Nat.cast_one]
    have hproj := simProj_betaGreedyCoding β hβ hxI
    rw [simProj_betaIFS_eq_tsum hβ] at hproj; simp_rw [hconst] at hproj
    rw [tsum_ceil_sub_one_div_pow hβ] at hproj; exact hxd hproj.symm
  let k₀ := Nat.find hex_le1
  have hk₀_le1 : (betaGreedyMap β)^[k₀] x ≤ 1 := Nat.find_spec hex_le1
  set z := (betaGreedyMap β)^[k₀] x
  have hzU : z ∈ betaUnivoqueSet β := (mapsTo_betaGreedyMap_betaUnivoqueSet hβ).iterate k₀ hxU
  have hzI : z ∈ betaInterval β := attractorSet_betaIFS hβ ▸ univoqueSet_subset_attractorSet _ _ hzU
  have hz_ne0 : z ≠ 0 := by
    rcases eq_or_ne k₀ 0 with hk0 | hk0
    · simpa [z, hk0] using hx0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hprev : 1 < (betaGreedyMap β)^[m] x :=
        not_le.mp (Nat.find_min hex_le1 (show m < Nat.find hex_le1 by omega))
      rw [show z = betaGreedyMap β ((betaGreedyMap β)^[m] x) by
        simp [z, hm, Function.iterate_succ_apply'], betaGreedyMap_of_one_le hβ hprev.le]
      linarith [ceil_sub_one_lt_self' hβ, lt_mul_of_one_lt_right hβ0 hprev]
  by_contra! hall_not_core
  have hz_iter_le1 : ∀ j : ℕ, (betaGreedyMap β)^[j] z ≤ 1 := fun j ↦ by
    rcases lt_or_eq_of_le hk₀_le1 with hlt1 | h1
    · exact ((mapsTo_betaGreedyMap_Ico hβ0).iterate j ⟨hzI.1, hlt1⟩).2.le
    · rcases j with _ | j
      · exact h1.le
      · have hc_gt1 : 1 < betaCoreLeft β := by
          by_contra hle; exact hall_not_core k₀ ⟨hzU, by linarith, h1.le⟩
        have hnonint : β < (⌈β⌉₊ : ℝ) := by
          rw [betaCoreLeft_def, lt_div_iff₀ (sub_pos.mpr hβ)] at hc_gt1; linarith
        rw [Function.iterate_succ_apply]
        exact ((mapsTo_betaGreedyMap_Ico hβ0).iterate j
          ⟨(mapsTo_betaGreedyMap_betaInterval hβ hzI).1, by
            rw [h1, betaGreedyMap_of_one_le hβ le_rfl]; linarith⟩).2.le
  have hz_iter_lt_core : ∀ j : ℕ, (betaGreedyMap β)^[j] z < betaCoreLeft β := fun j ↦ by
    have hjU := (mapsTo_betaGreedyMap_betaUnivoqueSet hβ).iterate j hzU
    have hnot : (betaGreedyMap β)^[j] z ∉ betaCoreUnivoqueSet β := by
      simpa [z, Function.iterate_add_apply] using hall_not_core (j + k₀)
    by_contra! hge; exact hnot ⟨hjU, hge, hz_iter_le1 j⟩
  have hgl_eq : ∀ j : ℕ, (betaLazyMap β)^[j] z = (betaGreedyMap β)^[j] z := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        betaGreedyMap_eq_betaLazyMap_of_mem_univoque hβ
          ((mapsTo_betaGreedyMap_betaUnivoqueSet hβ).iterate j hzU)]
  have hzero_dig : ∀ j : ℕ, (betaLazyCoding β z j : ℝ) = 0 := fun j ↦ by
    have hub := (hz_iter_lt_core j).le.trans (betaCoreLeft_lt_betaMax_div hβ).le
    have hmul := betaLazyMap_eq_mul_of_mem_Icc hβ
      ⟨((mapsTo_betaLazyMap_betaInterval hβ).iterate j hzI).1, (hgl_eq j).trans_le hub⟩
    rw [betaLazyMap_eq_sub_digit β hβ] at hmul; rw [betaLazyCoding_apply]; linarith
  have hproj := simProj_betaLazyCoding β hβ hzI
  rw [simProj_betaIFS_eq_tsum hβ] at hproj; simp_rw [hzero_dig, zero_div, tsum_zero] at hproj
  exact hz_ne0 hproj.symm

/-- **Hausdorff dimension reduction**: for every $\beta > 1$, $\dim_H(U) = \dim_H(U_\beta)$. -/
theorem dimH_betaUnivoqueSet_eq_core {β : ℝ} (hβ : 1 < β) :
    dimH (betaUnivoqueSet β) = dimH (betaCoreUnivoqueSet β) := by
  refine le_antisymm ?_ (dimH_mono inter_subset_left)
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hsub : betaUnivoqueSet β ⊆ ({0, betaMax β} : Set ℝ) ∪
      ⋃ w : List (Fin ⌈β⌉₊),
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w ''
          betaCoreUnivoqueSet β := fun x hxU ↦ by
    by_cases hx_end : x ∈ ({0, betaMax β} : Set ℝ)
    · exact Or.inl hx_end
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_end
      obtain ⟨k, hk⟩ := exists_iterate_mem_betaCoreUnivoqueSet hβ hxU hx_end.1 hx_end.2
      refine Or.inr (mem_iUnion.mpr ⟨Dynamics.seqRestrict (betaGreedyCoding β x) k,
        (betaGreedyMap β)^[k] x, hk, ?_⟩)
      rw [← invWordMap_betaGreedyCoding_eq_iterate β hβ,
        wordMap_invWordMap (fun j ↦ (betaRatio_pos hβ j).ne')]
  have hsim := Dynamics.isContractingSimilarity_affineSimIFS
    (t := betaTrans β) (betaRatio_pos hβ) (betaRatio_lt_one hβ)
  have hword_le : ∀ w : List (Fin ⌈β⌉₊),
      dimH (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w ''
        betaCoreUnivoqueSet β) ≤ dimH (betaCoreUnivoqueSet β) := fun w ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Dynamics.wordProd (betaRatio β) w))
      fun x y ↦ by
        rw [Dynamics.IsContractingSimilarity.dist_wordMap hsim,
          Real.coe_toNNReal _ (Dynamics.wordProd_pos (betaRatio_pos hβ) w).le]).dimH_image_le _
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_iUnion, ((Set.finite_singleton (betaMax β)).insert 0).dimH_zero]
  exact max_le bot_le (iSup_le hword_le)

end CoreReduction

/-! ### Section 2: Lexicographic Criterion and Subshift of Finite Type -/

section LexicographicSFT

private lemma betaGreedyDigitNat_mono {β : ℝ} (hβ : 0 < β) : Monotone (betaGreedyDigitNat β) := by
  have _ : NeZero ⌈β⌉₊ := ⟨(Nat.ceil_pos.mpr hβ).ne'⟩
  intro x y hxy; rw [betaGreedyDigitNat_def, betaGreedyDigitNat_def]
  split_ifs with hx1 hy1 hy1'
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy hβ.le)
  · have hlt := betaGreedyDigitNat_lt_ceil β x
    rw [betaGreedyDigitNat_def, ite_eq_left hx1] at hlt; omega
  · exfalso; linarith
  · exact le_rfl

/-- Strict monotonicity of `betaGreedyCoding β` on $\mathcal{A}_\beta$. -/
theorem lexLt_betaGreedyCoding_of_lt (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) {x y : ℝ}
    (hx : x ∈ betaInterval β) (hy : y ∈ betaInterval β) (hxy : x < y) :
    LexLt (betaGreedyCoding β x) (betaGreedyCoding β y) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hne : betaGreedyCoding β x ≠ betaGreedyCoding β y := fun heq ↦ hxy.ne <| by
    simpa [simProj_betaGreedyCoding β hβ hx, simProj_betaGreedyCoding β hβ hy] using
      congr_arg (simProj (betaRatio β) (betaTrans β)) heq
  rcases lexLt_trichotomy (betaGreedyCoding β x) (betaGreedyCoding β y) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne
  · exfalso; rcases hgt with ⟨M, heqM, hltM⟩
    have hiter_lt : ∀ k ≤ M, (betaGreedyMap β)^[k] x < (betaGreedyMap β)^[k] y := fun k hk ↦ by
      induction k with
      | zero => exact hxy
      | succ k ih =>
        have hlt_k := ih (Nat.le_of_succ_le hk)
        have hdig_eq : (betaGreedyDigit β ((betaGreedyMap β)^[k] x) : ℝ) =
            (betaGreedyDigit β ((betaGreedyMap β)^[k] y) : ℝ) := by
          have h := heqM k (Nat.lt_of_succ_le hk)
          simp only [betaGreedyCoding_apply] at h; rw [h]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          betaGreedyMap_eq_sub_digit, betaGreedyMap_eq_sub_digit, hdig_eq]; nlinarith
    have hmono := betaGreedyDigitNat_mono hβ0 (hiter_lt M le_rfl).le
    simp only [betaGreedyCoding_apply, Fin.lt_def, coe_betaGreedyDigit] at hltM; omega

/-- Strict positivity $0 < G^n(1)$ for all $n \in \mathbb{N}$ under `HasInfiniteGreedyOne β`. -/
lemma iterate_betaGreedyMap_one_pos {β : ℝ} (hβ : 1 < β) (hinf : HasInfiniteGreedyOne β)
    (n : ℕ) : 0 < (betaGreedyMap β)^[n] 1 := by
  have hnn := ((mapsTo_betaGreedyMap_betaInterval hβ).iterate n ⟨zero_le_one, one_le_betaMax hβ⟩).1
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hz_fix : ∀ k : ℕ, (betaGreedyMap β)^[n + k] 1 = 0 ∧
        betaGreedyDigitNat β ((betaGreedyMap β)^[n + k] 1) = 0 := fun k ↦ by
      induction k with
      | zero => rw [Nat.add_zero, ← h0]; exact ⟨rfl, by simp [betaGreedyDigitNat_def]⟩
      | succ k ih =>
        have hnext : (betaGreedyMap β)^[n + (k + 1)] 1 = 0 := by
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ih.1, betaGreedyMap_def,
            betaGreedyDigitNat_def, ite_eq_left zero_lt_one]; simp
        exact ⟨hnext, by rw [hnext]; simp [betaGreedyDigitNat_def]⟩
    obtain ⟨m, hmn, hdig_ne⟩ := hinf n
    exact hdig_ne (by simpa [Nat.add_sub_of_le hmn] using (hz_fix (m - n)).2)
  · exact hpos

/-- Shift recurrence $\pi(\sigma^{k + 1}(b)) = \beta \pi(\sigma^k(b)) - b_k$. -/
lemma simProj_shift_step (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) (b : ℕ → Fin ⌈β⌉₊) (k : ℕ) :
    simProj (betaRatio β) (betaTrans β) (shift (k + 1) b) =
      β * simProj (betaRatio β) (betaTrans β) (shift k b) - (b k : ℝ) := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hprep : shift k b = Dynamics.seqPrepend (b k) (shift (k + 1) b) := by
    ext n; rcases n with _ | n
    · simp [Dynamics.seqPrepend_zero, shift_apply]
    · simp [Dynamics.seqPrepend_succ, shift_apply, Nat.add_assoc, Nat.add_comm 1]
  conv_rhs => rw [hprep, simProj_seqPrepend (betaRatio_pos hβ) (betaRatio_lt_one hβ),
    simMap_betaIFS_apply]
  field_simp [hβ0]; ring

/-- Parry's upper-bound lemma: under $\beta > 1$ and `HasInfiniteGreedyOne β`, any sequence $b$
satisfying $\sigma^m(b) <_{\mathrm{lex}} \alpha$ for all $m \in \mathbb{N}$ has $\pi(b) < 1$. -/
theorem simProj_lt_one_of_forall_shift_lexLt_alphaSeq (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (hinf : HasInfiniteGreedyOne β) {b : ℕ → Fin ⌈β⌉₊}
    (hb : ∀ m : ℕ, LexLt (shift m b) (alphaSeq β)) :
    simProj (betaRatio β) (betaTrans β) b < 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set x : ℕ → ℝ := fun m ↦ simProj (betaRatio β) (betaTrans β) (shift m b)
  set y : ℕ → ℝ := fun n ↦ (betaGreedyMap β)^[n] 1
  have hblock : ∀ m : ℕ, 1 ≤ x m → ∃ d ≥ 1, x (m + d) - 1 ≥ β ^ d * (x m - 1) + y d := by
    intro m _; obtain ⟨N, heqN, hltN⟩ := hb m
    have hdiff : ∀ i ≤ N, x (m + i) - y i = β ^ i * (x m - 1) := fun i hi ↦ by
      induction i with
      | zero => simp [y]
      | succ i ih =>
        have heq_dig : (b (m + i) : ℝ) = (alphaSeq β i : ℝ) := by
          have := heqN i (Nat.lt_of_succ_le hi); simp only [shift_apply] at this; rw [this]
        have hx_step : x (m + (i + 1)) = β * x (m + i) - (b (m + i) : ℝ) := by
          rw [← Nat.add_assoc]; exact simProj_shift_step β hβ b (m + i)
        have hy_step : y (i + 1) = β * y i - (alphaSeq β i : ℝ) := by
          simp only [y, Function.iterate_succ_apply', alphaSeq_def, betaGreedyCoding_apply,
            betaGreedyMap_eq_sub_digit]
        have hlin : β * (x (m + i) - y i) = β ^ (i + 1) * (x m - 1) := by
          rw [ih (Nat.le_of_succ_le hi), pow_succ']; ring
        linarith
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hx_step : x (m + (N + 1)) = β * x (m + N) - (b (m + N) : ℝ) := by
      rw [← Nat.add_assoc]; exact simProj_shift_step β hβ b (m + N)
    have hy_step : y (N + 1) = β * y N - (alphaSeq β N : ℝ) := by
      simp only [y, Function.iterate_succ_apply', alphaSeq_def, betaGreedyCoding_apply,
        betaGreedyMap_eq_sub_digit]
    have hgap : (b (m + N) : ℝ) + 1 ≤ (alphaSeq β N : ℝ) := by
      simp only [shift_apply, Fin.lt_def] at hltN; exact_mod_cast Nat.succ_le_of_lt hltN
    have hlin : β * (x (m + N) - y N) = β ^ (N + 1) * (x m - 1) := by
      rw [hdiff N le_rfl, pow_succ']; ring
    linarith
  by_contra! hx0_ge1
  have hx0 : 1 ≤ x 0 := by simpa [x] using hx0_ge1
  obtain ⟨d₀, _, hd₀_ineq⟩ := hblock 0 hx0; rw [Nat.zero_add] at hd₀_ineq
  set δ := y d₀
  have hδ_pos : 0 < δ := iterate_betaGreedyMap_one_pos hβ hinf d₀
  have hx_d0 : 1 + δ ≤ x d₀ := by linarith [mul_nonneg (pow_nonneg hβ0.le d₀) (sub_nonneg.mpr hx0)]
  have hgrow : ∀ r : ℕ, ∃ m : ℕ, 1 + β ^ r * δ ≤ x m := fun r ↦ by
    induction r with
    | zero => exact ⟨d₀, by simpa using hx_d0⟩
    | succ r ih =>
      obtain ⟨m, hm⟩ := ih
      have hm1 : 1 ≤ x m := by linarith [mul_nonneg (pow_nonneg hβ0.le r) hδ_pos.le]
      obtain ⟨d, hd1, hd_ineq⟩ := hblock m hm1
      refine ⟨m + d, ?_⟩
      have hpow_le : β ^ (r + 1) ≤ β ^ d * β ^ r := by
        rw [← pow_add]; exact pow_le_pow_right₀ hβ.le (by omega)
      have hmul1 : β ^ (r + 1) * δ ≤ β ^ d * (β ^ r * δ) := by
        calc β ^ (r + 1) * δ ≤ (β ^ d * β ^ r) * δ := mul_le_mul_of_nonneg_right hpow_le hδ_pos.le
          _ = β ^ d * (β ^ r * δ) := mul_assoc _ _ _
      linarith [iterate_betaGreedyMap_one_pos hβ hinf d,
        mul_le_mul_of_nonneg_left (show β ^ r * δ ≤ x m - 1 by linarith) (pow_nonneg hβ0.le d)]
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (betaMax β / δ) hβ
  obtain ⟨m, hm⟩ := hgrow r
  have hxm_ub : x m ≤ betaMax β :=
    (attractorSet_betaIFS hβ ▸ simProj_mem_attractorSet _ _ _ : x m ∈ betaInterval β).2
  linarith [(div_lt_iff₀ hδ_pos).mp hr]

/-- Any coding $b$ whose shifts satisfy $\pi(\sigma^k(b)) < 1$ for all $k$ equals the greedy
coding of $\pi(b)$. -/
lemma eq_betaGreedyCoding_of_forall_shift_lt_one (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (b : ℕ → Fin ⌈β⌉₊) (hb : ∀ k : ℕ, simProj (betaRatio β) (betaTrans β) (shift k b) < 1) :
    b = betaGreedyCoding β (simProj (betaRatio β) (betaTrans β) b) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set w : ℕ → ℝ := fun k ↦ simProj (betaRatio β) (betaTrans β) (shift k b)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦
    (attractorSet_betaIFS hβ ▸ simProj_mem_attractorSet _ _ _ : w k ∈ betaInterval β).1
  have hw_step : ∀ k : ℕ, betaGreedyDigit β (w k) = b k ∧ betaGreedyMap β (w k) = w (k + 1) := by
    intro k; have hstep := simProj_shift_step β hβ b k
    change w (k + 1) = β * w k - (b k : ℝ) at hstep
    have hfl : ⌊β * w k⌋₊ = (b k : ℕ) := (Nat.floor_eq_iff (mul_nonneg hβ0.le (hw_nn k))).mpr
      ⟨by linarith [hw_nn (k + 1)], by linarith [hb (k + 1)]⟩
    have hdig : betaGreedyDigit β (w k) = b k := by
      ext; rw [coe_betaGreedyDigit, betaGreedyDigitNat_def, ite_eq_left (hb k), hfl]
    exact ⟨hdig, by rw [betaGreedyMap_eq_sub_digit, hdig, hstep]⟩
  have hw_iter : ∀ k : ℕ, (betaGreedyMap β)^[k] (w 0) = w k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, (hw_step k).2]
  ext k; have hw0 : w 0 = simProj (betaRatio β) (betaTrans β) b := by simp [w]
  rw [betaGreedyCoding_apply, ← hw0, hw_iter k, (hw_step k).1]

/-- Sequence-level **lexicographic characterization of unique codings** on $(c_\beta, 1)$. -/
theorem mem_betaUniqueCodingSet_and_openCore_iff_lexLt (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (hinf : HasInfiniteGreedyOne β) (a : ℕ → Fin ⌈β⌉₊) :
    (a ∈ betaUniqueCodingSet β ∧
      simProj (betaRatio β) (betaTrans β) a ∈ betaCoreOpenInterval β) ↔
      ∀ k : ℕ, LexLt (epsSeq β) (shift k a) ∧ LexLt (shift k a) (alphaSeq β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h1I : (1 : ℝ) ∈ betaInterval β := ⟨zero_le_one, one_le_betaMax hβ⟩
  constructor
  · rintro ⟨haU, hx_lo, hx_hi⟩ k
    set x := simProj (betaRatio β) (betaTrans β) a
    have hxI : x ∈ betaInterval β := ⟨(betaCoreLeft_nonneg hβ).trans hx_lo.le,
      hx_hi.le.trans (one_le_betaMax hβ)⟩
    have ha_greedy : a = betaGreedyCoding β x :=
      (mem_betaUniqueCodingSet_iff.mp haU _ (simProj_betaGreedyCoding β hβ hxI)).symm
    have ha_lazy : a = betaLazyCoding β x :=
      (mem_betaUniqueCodingSet_iff.mp haU _ (simProj_betaLazyCoding β hβ hxI)).symm
    have hxk_Ico := (mapsTo_betaGreedyMap_Ico hβ0).iterate k ⟨hxI.1, hx_hi⟩
    have hupper : LexLt (shift k a) (alphaSeq β) := by
      rw [ha_greedy, shift_betaGreedyCoding, alphaSeq_def]
      exact lexLt_betaGreedyCoding_of_lt β hβ
        ⟨hxk_Ico.1, hxk_Ico.2.le.trans (one_le_betaMax hβ)⟩ h1I hxk_Ico.2
    have href_lt1 : betaMax β - x < 1 := by
      rw [betaCoreLeft_eq_betaMax_sub_one hβ] at hx_lo; linarith
    have href_Ico := (mapsTo_betaGreedyMap_Ico hβ0).iterate k
      ⟨sub_nonneg.mpr hxI.2, href_lt1⟩
    have href_lex : LexLt (betaGreedyCoding β ((betaGreedyMap β)^[k] (betaMax β - x)))
        (alphaSeq β) :=
      lexLt_betaGreedyCoding_of_lt β hβ
        ⟨href_Ico.1, href_Ico.2.le.trans (one_le_betaMax hβ)⟩ h1I href_Ico.2
    refine ⟨?_, hupper⟩
    have hcomp_shift : (fun n ↦ betaCompDigit (shift k a n)) =
        betaGreedyCoding β ((betaGreedyMap β)^[k] (betaMax β - x)) := by
      ext n; rw [shift_apply, ha_lazy, betaLazyCoding_eq_comp_greedy, betaCompDigit_betaCompDigit,
        ← shift_betaGreedyCoding, shift_apply]
    have hlt' := lexLt_comp_betaCompDigit_iff.mpr href_lex
    rw [← hcomp_shift] at hlt'
    have he1 : (fun n ↦ betaCompDigit (alphaSeq β n)) = epsSeq β := rfl
    have he2 : (fun n ↦ betaCompDigit (betaCompDigit (shift k a n))) = shift k a := by
      ext n; simp
    rwa [he1, he2] at hlt'
  · intro hlex
    set z : ℕ → ℝ := fun k ↦ simProj (betaRatio β) (betaTrans β) (shift k a)
    have hz_hi : ∀ k : ℕ, z k < 1 := fun k ↦
      simProj_lt_one_of_forall_shift_lexLt_alphaSeq β hβ hinf fun m ↦ by
        rw [← shift_add]; exact (hlex (k + m)).2
    have hcomp_lex : ∀ m : ℕ, LexLt (shift m (fun n ↦ betaCompDigit (a n))) (alphaSeq β) := by
      intro m; have h1 := lexLt_comp_betaCompDigit_iff.mpr (hlex m).1
      have heq1 : (fun n ↦ betaCompDigit (epsSeq β n)) = alphaSeq β := by ext n; simp [epsSeq_def]
      rwa [heq1] at h1
    have hcomp_lt1 : ∀ k : ℕ, simProj (betaRatio β) (betaTrans β)
        (shift k (fun n ↦ betaCompDigit (a n))) < 1 := fun k ↦
      simProj_lt_one_of_forall_shift_lexLt_alphaSeq β hβ hinf fun m ↦ by
        rw [← shift_add]; exact hcomp_lex (k + m)
    have hz_lo : ∀ k : ℕ, betaCoreLeft β < z k := fun k ↦ by
      have hlt := hcomp_lt1 k
      have heq_p := simProj_comp_betaCompDigit hβ (shift k a)
      change simProj (betaRatio β) (betaTrans β) (shift k (fun n ↦ betaCompDigit (a n))) =
        betaMax β - z k at heq_p
      rw [heq_p] at hlt; rw [betaCoreLeft_eq_betaMax_sub_one hβ]; linarith
    have hz0_eq : z 0 = simProj (betaRatio β) (betaTrans β) a := by simp [z]
    have ha_g : a = betaGreedyCoding β (z 0) :=
      hz0_eq ▸ eq_betaGreedyCoding_of_forall_shift_lt_one β hβ a hz_hi
    have hca_g : (fun n ↦ betaCompDigit (a n)) = betaGreedyCoding β (betaMax β - z 0) := by
      have hp0 : simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (a n)) =
          betaMax β - z 0 := by rw [simProj_comp_betaCompDigit hβ, ← hz0_eq]
      rw [← hp0]; exact eq_betaGreedyCoding_of_forall_shift_lt_one β hβ _ hcomp_lt1
    have ha_l : a = betaLazyCoding β (z 0) := by
      ext n; rw [betaLazyCoding_eq_comp_greedy, ← congr_fun hca_g n, betaCompDigit_betaCompDigit]
    have hz0_U : z 0 ∈ betaUnivoqueSet β := (mem_betaUnivoqueSet_iff_greedy_eq_lazy β hβ
      ⟨(betaCoreLeft_nonneg hβ).trans (hz_lo 0).le,
        (hz_hi 0).le.trans (one_le_betaMax hβ)⟩).mpr (ha_g.symm.trans ha_l)
    have ha_U : a ∈ betaUniqueCodingSet β := by
      rw [betaUniqueCodingSet_def, uniqueCodingSet_def, mem_preimage, ← hz0_eq]; exact hz0_U
    rw [← hz0_eq]; exact ⟨ha_U, hz_lo 0, hz_hi 0⟩

/-- **Lexicographic characterization of unique codings** on $(c_\beta, 1)$. -/
theorem mem_betaCoreUniqueCodingSet_iff_lexLt (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (hinf : HasInfiniteGreedyOne β) {a : ℕ → Fin ⌈β⌉₊}
    (ha : simProj (betaRatio β) (betaTrans β) a ∈ betaCoreOpenInterval β) :
    a ∈ betaCoreUniqueCodingSet β ↔
      ∀ k : ℕ, LexLt (epsSeq β) (shift k a) ∧ LexLt (shift k a) (alphaSeq β) := by
  rw [← mem_betaUniqueCodingSet_and_openCore_iff_lexLt β hβ hinf a]
  exact ⟨fun h ↦ ⟨h.1, ha⟩, fun h ↦ ⟨h.1, ha.1.le, ha.2.le⟩⟩

/-- Truncated lower bound sequence $(\varepsilon_0, \dots, \varepsilon_{p - 1},
(\lceil \beta \rceil_+ - 1)^\infty)$. -/
noncomputable def epsTruncSeq (β : ℝ) [NeZero ⌈β⌉₊] (p : ℕ) (n : ℕ) : Fin ⌈β⌉₊ :=
  if n < p then epsSeq β n else ⟨⌈β⌉₊ - 1, by have := NeZero.pos ⌈β⌉₊; omega⟩
/-- Definitional unfolding of `epsTruncSeq`. -/
lemma epsTruncSeq_def (β : ℝ) [NeZero ⌈β⌉₊] (p : ℕ) (n : ℕ) :
    epsTruncSeq β p n =
      if n < p then epsSeq β n else ⟨⌈β⌉₊ - 1, by have := NeZero.pos ⌈β⌉₊; omega⟩ := rfl

/-- Truncated upper bound sequence $(\alpha_0, \dots, \alpha_{p - 1}, 0^\infty)$. -/
noncomputable def alphaTruncSeq (β : ℝ) [NeZero ⌈β⌉₊] (p : ℕ) (n : ℕ) : Fin ⌈β⌉₊ :=
  if n < p then alphaSeq β n else ⟨0, NeZero.pos ⌈β⌉₊⟩
/-- Definitional unfolding of `alphaTruncSeq`. -/
lemma alphaTruncSeq_def (β : ℝ) [NeZero ⌈β⌉₊] (p : ℕ) (n : ℕ) :
    alphaTruncSeq β p n = if n < p then alphaSeq β n else ⟨0, NeZero.pos ⌈β⌉₊⟩ := rfl

private lemma epsTruncSeq_eq_comp_alphaTruncSeq (β : ℝ) [NeZero ⌈β⌉₊] (p n : ℕ) :
    epsTruncSeq β p n = betaCompDigit (alphaTruncSeq β p n) := by
  rw [epsTruncSeq_def, alphaTruncSeq_def]; split_ifs
  · rfl
  · ext; simp

/-- Under $\beta > 1$ and $\alpha <_{\mathrm{lex}} \sigma^M(\varepsilon)$, $1 \notin U$. -/
theorem one_not_mem_betaUnivoqueSet_of_lexLt_shift_epsSeq (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    {M : ℕ} (hM : LexLt (alphaSeq β) (shift M (epsSeq β))) : 1 ∉ betaUnivoqueSet β := by
  intro h1U
  have h1I : (1 : ℝ) ∈ betaInterval β := ⟨zero_le_one, one_le_betaMax hβ⟩
  rcases le_or_gt 1 (betaCoreLeft β) with hc_ge1 | hc_lt1
  · have hd_ge2 : 2 ≤ betaMax β := by rw [betaCoreLeft_eq_betaMax_sub_one hβ] at hc_ge1; linarith
    have hβ_le2 : β ≤ 2 := by
      by_contra! hβ_gt2
      have hk3 : 3 ≤ ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ_gt2)
      have hk3r : (3 : ℝ) ≤ (⌈β⌉₊ : ℝ) := by exact_mod_cast hk3
      have hd_lt2 : betaMax β < 2 := by
        rw [betaMax_def, div_lt_iff₀ (sub_pos.mpr hβ)]; linarith [ceil_sub_one_lt_self' hβ]
      linarith
    have hβ0 : 0 < β := zero_lt_one.trans hβ
    have h1_sw : (1 : ℝ) ∈ betaSwitchRegion β 1 := by
      rw [betaSwitchRegion_def, Nat.cast_one, sub_self, zero_div, add_zero]
      exact ⟨(div_le_one hβ0).mpr hβ.le, (one_le_div hβ0).mpr (hβ_le2.trans hd_ge2)⟩
    have hl1 : 1 ∈ Finset.Icc 1 (⌈β⌉₊ - 1) := by
      have := two_le_ceil_of_one_lt' hβ; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact ((betaGreedyMap_ne_betaLazyMap_iff_mem_betaSwitchRegion hβ h1I).mpr ⟨1, hl1, h1_sw⟩)
      (betaGreedyMap_eq_betaLazyMap_of_mem_univoque hβ h1U)
  · have hcU : betaCoreLeft β ∈ betaUnivoqueSet β :=
      (betaCoreLeft_eq_betaMax_sub_one hβ).symm ▸ reflect_mem_betaUnivoqueSet hβ h1U
    have hcI : betaCoreLeft β ∈ betaInterval β :=
      ⟨betaCoreLeft_nonneg hβ, hc_lt1.le.trans (one_le_betaMax hβ)⟩
    have heps_proj : simProj (betaRatio β) (betaTrans β) (epsSeq β) = betaCoreLeft β := by
      change simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (alphaSeq β n)) = _
      rw [simProj_comp_betaCompDigit hβ, alphaSeq_def, simProj_betaGreedyCoding β hβ h1I,
        betaCoreLeft_eq_betaMax_sub_one hβ]
    obtain ⟨_, _, huniq⟩ := mem_betaUnivoqueSet_iff.mp hcU
    have heps_eq : epsSeq β = betaGreedyCoding β (betaCoreLeft β) :=
      (huniq _ heps_proj).trans (huniq _ (simProj_betaGreedyCoding β hβ hcI)).symm
    have hz_Ico := (mapsTo_betaGreedyMap_Ico (zero_lt_one.trans hβ)).iterate M
      ⟨betaCoreLeft_nonneg hβ, hc_lt1⟩
    exact lexLt_asymm hM <| by
      rw [heps_eq, shift_betaGreedyCoding, alphaSeq_def]
      exact lexLt_betaGreedyCoding_of_lt β hβ
        ⟨hz_Ico.1, hz_Ico.2.le.trans (one_le_betaMax hβ)⟩ h1I hz_Ico.2

/-- **Subshift-of-finite-type theorem for $\widetilde{U}_\beta$**. -/
theorem betaCoreUniqueCodingSet_sft (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (hinf : HasInfiniteGreedyOne β) {M : ℕ} (hM : LexLt (alphaSeq β) (shift M (epsSeq β))) :
    (∃ p > M, betaCoreUniqueCodingSet β =
      {d : ℕ → Fin ⌈β⌉₊ |
        ∀ k : ℕ, LexLt (epsTruncSeq β p) (shift k d) ∧ LexLt (shift k d) (alphaTruncSeq β p)}) ∧
    ∃ S : Subshift (Fin ⌈β⌉₊) ℕ,
      (S : Set (ℕ → Fin ⌈β⌉₊)) = betaCoreUniqueCodingSet β ∧ S.IsOfFiniteType := by
  have h1_notU := one_not_mem_betaUnivoqueSet_of_lexLt_shift_epsSeq β hβ hM
  have hc_notU : betaCoreLeft β ∉ betaUnivoqueSet β := fun hcU ↦ h1_notU <| by
    have h := reflect_mem_betaUnivoqueSet hβ hcU
    rwa [betaCoreLeft_eq_betaMax_sub_one hβ, sub_sub_cancel] at h
  have hcore_eq : betaCoreUniqueCodingSet β =
      {d : ℕ → Fin ⌈β⌉₊ |
        ∀ k : ℕ, LexLt (epsSeq β) (shift k d) ∧ LexLt (shift k d) (alphaSeq β)} := by
    ext d; simp only [Set.mem_ofPred_eq,
      ← mem_betaUniqueCodingSet_and_openCore_iff_lexLt β hβ hinf d,
      betaCoreUniqueCodingSet_def, mem_preimage, betaCoreUnivoqueSet_def, mem_inter_iff,
      betaCoreInterval_def, mem_Icc, betaCoreOpenInterval_def, mem_Ioo, betaUniqueCodingSet_def,
      uniqueCodingSet_def]
    exact ⟨fun ⟨hdU, hlo, hhi⟩ ↦ ⟨hdU, lt_of_le_of_ne hlo fun heq ↦ hc_notU (heq ▸ hdU),
      lt_of_le_of_ne hhi fun heq ↦ h1_notU (heq ▸ hdU)⟩,
      fun ⟨hdU, hlo, hhi⟩ ↦ ⟨hdU, hlo.le, hhi.le⟩⟩
  obtain ⟨q, hq_eq, hq_lt⟩ := hM
  let p : ℕ := M + q + 1
  obtain ⟨n₀, hn₀_ge, hn₀_nz⟩ := ((hasInfiniteGreedyOne_iff_alphaSeq β).mp hinf) p
  have htrunc_lt_alpha : LexLt (alphaTruncSeq β p) (alphaSeq β) := by
    classical
    let hex' : ∃ k : ℕ, (alphaSeq β (p + k) : ℕ) ≠ 0 := ⟨n₀ - p, by rwa [Nat.add_sub_of_le hn₀_ge]⟩
    refine ⟨p + Nat.find hex', fun i hi ↦ ?_, ?_⟩
    · rcases lt_or_ge i p with hip | hip
      · rw [alphaTruncSeq_def, ite_eq_left hip]
      · have h0 : (alphaSeq β (p + (i - p)) : ℕ) = 0 :=
          not_not.mp (Nat.find_min hex' (show i - p < Nat.find hex' by omega))
        rw [Nat.add_sub_of_le hip] at h0; ext; rw [alphaTruncSeq_def, ite_eq_right hip.not_gt, h0]
    · rw [Fin.lt_def, alphaTruncSeq_def, ite_eq_right (by omega)]
      exact Nat.pos_of_ne_zero (Nat.find_spec hex')
  have heps_lt_trunc : LexLt (epsSeq β) (epsTruncSeq β p) := by
    have h := lexLt_comp_betaCompDigit_iff.mpr htrunc_lt_alpha
    have h1 : (fun n ↦ betaCompDigit (alphaSeq β n)) = epsSeq β := rfl
    have h2 : (fun n ↦ betaCompDigit (alphaTruncSeq β p n)) = epsTruncSeq β p :=
      funext fun n ↦ (epsTruncSeq_eq_comp_alphaTruncSeq β p n).symm
    rwa [h1, h2] at h
  have hupper_trunc : ∀ u : ℕ → Fin ⌈β⌉₊,
      (∀ k : ℕ, LexLt (epsSeq β) (shift k u) ∧ LexLt (shift k u) (alphaSeq β)) →
      ∀ k : ℕ, LexLt (shift k u) (alphaTruncSeq β p) := by
    intro u hu k; by_contra hnot
    have hagree : ∀ i < p, shift k u i = alphaSeq β i := by
      obtain ⟨N, heqN, hltN⟩ := (hu k).2
      rcases lt_or_ge N p with hNp | hNp
      · exact absurd ⟨N, fun i hi ↦ by
          rw [alphaTruncSeq_def, ite_eq_left (hi.trans hNp), heqN i hi],
          by rwa [alphaTruncSeq_def, ite_eq_left hNp]⟩ hnot
      · exact fun i hip ↦ heqN i (hip.trans_le hNp)
    have hbad : LexLt (shift (k + M) u) (epsSeq β) := by
      refine ⟨q, fun i hi ↦ ?_, ?_⟩
      · have h1 := congr_arg betaCompDigit (hq_eq i hi); have h2 := hagree (M + i) (by omega)
        simp only [shift_apply, epsSeq_def, betaCompDigit_betaCompDigit] at h1 h2 ⊢
        rw [Nat.add_assoc, h2, ← h1, ← epsSeq_def]
      · have h1 := betaCompDigit_lt_iff.mpr hq_lt; have h2 := hagree (M + q) (by omega)
        simp only [shift_apply, epsSeq_def, betaCompDigit_betaCompDigit] at h1 h2 ⊢
        rw [Nat.add_assoc, h2, ← epsSeq_def]; exact h1
    exact lexLt_asymm hbad (hu (k + M)).1
  have htrunc_eq : betaCoreUniqueCodingSet β =
      {d : ℕ → Fin ⌈β⌉₊ |
        ∀ k : ℕ, LexLt (epsTruncSeq β p) (shift k d) ∧ LexLt (shift k d) (alphaTruncSeq β p)} := by
    rw [hcore_eq]; ext d; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hd k ↦ ⟨?_, hupper_trunc d hd k⟩,
      fun hd k ↦ ⟨lexLt_trans heps_lt_trunc (hd k).1, lexLt_trans (hd k).2 htrunc_lt_alpha⟩⟩
    have hdc : ∀ m : ℕ, LexLt (epsSeq β) (shift m (fun n ↦ betaCompDigit (d n))) ∧
        LexLt (shift m (fun n ↦ betaCompDigit (d n))) (alphaSeq β) := fun m ↦ by
      have h2 := lexLt_comp_betaCompDigit_iff.mpr (hd m).1
      have he : (fun n ↦ betaCompDigit (epsSeq β n)) = alphaSeq β := by ext n; simp [epsSeq_def]
      exact ⟨lexLt_comp_betaCompDigit_iff.mpr (hd m).2, by rwa [he] at h2⟩
    have hc := lexLt_comp_betaCompDigit_iff.mpr (hupper_trunc _ hdc k)
    have h1 : (fun n ↦ betaCompDigit (alphaTruncSeq β p n)) = epsTruncSeq β p :=
      funext fun n ↦ (epsTruncSeq_eq_comp_alphaTruncSeq β p n).symm
    have h2 : (fun n ↦ betaCompDigit (shift k (fun m ↦ betaCompDigit (d m)) n)) = shift k d := by
      ext n; simp [shift_apply]
    rwa [h1, h2] at hc
  refine ⟨⟨p, by omega, htrunc_eq⟩, ?_⟩
  let _ : Inhabited (Fin ⌈β⌉₊) := ⟨⟨0, NeZero.pos ⌈β⌉₊⟩⟩
  let W : Finset ℕ := Finset.range p
  let allowedCfg (u : ℕ → Fin ⌈β⌉₊) : Prop :=
    LexLt (epsTruncSeq β p) u ∧ LexLt u (alphaTruncSeq β p)
  have hlocal : ∀ u v : ℕ → Fin ⌈β⌉₊, (∀ i < p, u i = v i) → (allowedCfg u ↔ allowedCfg v) := by
    suffices hdir : ∀ u v : ℕ → Fin ⌈β⌉₊, (∀ i < p, u i = v i) → allowedCfg u → allowedCfg v from
      fun u v huv ↦ ⟨hdir u v huv, hdir v u (fun i hi ↦ (huv i hi).symm)⟩
    rintro u v huv ⟨⟨N₁, heq₁, hlt₁⟩, ⟨N₂, heq₂, hlt₂⟩⟩
    have hN₁ : N₁ < p := by
      by_contra! hge; rw [epsTruncSeq_def, ite_eq_right hge.not_gt, Fin.lt_def] at hlt₁
      change ⌈β⌉₊ - 1 < (u N₁ : ℕ) at hlt₁; have := (u N₁).2; omega
    have hN₂ : N₂ < p := by
      by_contra! hge; rw [alphaTruncSeq_def, ite_eq_right hge.not_gt, Fin.lt_def] at hlt₂
      change (u N₂ : ℕ) < 0 at hlt₂; omega
    exact ⟨⟨N₁, fun i hi ↦ (heq₁ i hi).trans (huv i (hi.trans hN₁)), (huv N₁ hN₁) ▸ hlt₁⟩,
      ⟨N₂, fun i hi ↦ (huv i (hi.trans hN₂)).symm.trans (heq₂ i hi), (huv N₂ hN₂) ▸ hlt₂⟩⟩
  let F : Set (Pattern (Fin ⌈β⌉₊) ℕ) := {pat | pat.support = W ∧ ¬ allowedCfg pat.config}
  let S := Subshift.ofForbidden F
  have hWin : S.HasWindow W := ⟨F, fun pat hpat ↦ hpat.1.subset, rfl⟩
  refine ⟨S, ?_, hWin.isOfFiniteType⟩
  rw [Subshift.coe_ofForbidden, htrunc_eq]; ext d; simp only [forbidden, Set.mem_ofPred_eq, F]
  refine ⟨fun hforb k ↦ ?_, fun hd pat ⟨hsup, hbad⟩ k hocc ↦ hbad ?_⟩
  · by_contra hnot
    let pat := Pattern.fromConfig (shift k d) W
    have hcfg : ¬ allowedCfg pat.config := fun hall ↦ hnot ((hlocal pat.config _
      (fun i hi ↦ Pattern.fromConfig_config_of_mem _ W (Finset.mem_range.mpr hi))).mp hall)
    exact hforb pat ⟨Pattern.fromConfig_support _ _, hcfg⟩ k
      fun i hi ↦ (Pattern.fromConfig_config_of_mem (shift k d) W hi).symm
  · exact (hlocal (shift k d) pat.config fun i hi ↦ hocc i (hsup ▸ Finset.mem_range.mpr hi)).mp
      (hd k)

/-- Corollary of `betaCoreUniqueCodingSet_sft` expressed in terms of `IsSFTSet`. -/
theorem isSFTSet_betaCoreUniqueCodingSet (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (hinf : HasInfiniteGreedyOne β) {M : ℕ} (hM : LexLt (alphaSeq β) (shift M (epsSeq β))) :
    let _ : Inhabited (Fin ⌈β⌉₊) := ⟨⟨0, NeZero.pos ⌈β⌉₊⟩⟩
    IsSFTSet (betaCoreUniqueCodingSet β) := by
  intro _; exact (betaCoreUniqueCodingSet_sft β hβ hinf hM).2

end LexicographicSFT

end Papers.arxiv_1406_3263
