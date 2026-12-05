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

public import Papers.arxiv_1406_3263.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# $\beta$-Expansions, Greedy and Lazy Maps, and Switch Regions

This module formalizes the $\beta$-expansion IFS setup from Section 1 and the greedy and lazy
expansion theory, switch regions, and unique-coding characterization from Section 4 of
`arXiv:1406.3263v2` under standard Lean axioms:
1. **$\beta$-expansion IFS and attractor $\mathcal{A}_\beta$**: `betaRatio`, `betaTrans`, `betaMax`,
   `betaInterval`, `attractorSet_betaIFS`, `wordMap_betaIFS_zero`, `simProj_betaIFS_eq_tsum`,
   `betaUnivoqueSet`, and `betaUniqueCodingSet`.
2. **Greedy and lazy expansions, switch regions, and unique-coding equivalence**: `betaGreedyDigit`,
   `betaGreedyMap`, `betaGreedyCoding`, `betaLazyDigit`, `betaLazyMap`, `betaLazyCoding`, piecewise
   formulas, `LexLt` extremality, `betaSwitchRegion`, and `mem_betaUnivoqueSet_iff_greedy_eq_lazy`.
3. **Greedy-digit clamping witness**: `errata_preprint_greedyDigit_three_halves`.

## Main declarations

- `Papers.arxiv_1406_3263.neZero_ceil_of_one_lt`, `Papers.arxiv_1406_3263.betaRatio`,
  `Papers.arxiv_1406_3263.betaTrans`, `Papers.arxiv_1406_3263.betaMax`,
  `Papers.arxiv_1406_3263.betaInterval`, `Papers.arxiv_1406_3263.attractorSet_betaIFS`,
  `Papers.arxiv_1406_3263.wordMap_betaIFS_zero`,
  `Papers.arxiv_1406_3263.simProj_betaIFS_eq_tsum`,
  `Papers.arxiv_1406_3263.betaUnivoqueSet`, `Papers.arxiv_1406_3263.betaUniqueCodingSet`.
- `Papers.arxiv_1406_3263.betaGreedyDigit`, `Papers.arxiv_1406_3263.betaGreedyMap`,
  `Papers.arxiv_1406_3263.betaGreedyCoding`, `Papers.arxiv_1406_3263.betaLazyDigit`,
  `Papers.arxiv_1406_3263.betaLazyMap`, `Papers.arxiv_1406_3263.betaLazyCoding`,
  `Papers.arxiv_1406_3263.betaSwitchRegion`, `Papers.arxiv_1406_3263.LexLt`,
  `Papers.arxiv_1406_3263.mem_betaUnivoqueSet_iff_greedy_eq_lazy`,
  `Papers.arxiv_1406_3263.errata_preprint_greedyDigit_three_halves`.

## Source correspondence

- `univoquecoding.tex`, Section 1 (lines 129–149) and Section 4
  (lines 331–384): `attractorSet_betaIFS`, `wordMap_betaIFS_zero`, `simProj_betaIFS_eq_tsum`,
  `betaGreedyMap`, `betaLazyMap`, `betaSwitchRegion`, `mem_betaUnivoqueSet_iff_greedy_eq_lazy`.

## Formalization notes

- Definition 4.1 (`arXiv:1406.3263v2`, lines 339–349) writes $a_1(x) = \lfloor \beta x \rfloor$ and
  $G(x) = \beta x - \lfloor \beta \rfloor$ on $[1, d_\beta]$; at $\beta = 3 / 2$ and $x = 2 \in
  \mathcal{A}_{3 / 2}$, $\lfloor \beta x \rfloor = 3 \notin \{0, 1\}$, and at integer $\beta = 2$
  and $x = 1$, $\beta x - \lfloor \beta \rfloor = 0$ corresponds to digit $2 \notin \{0, 1\}$.
  Clamping $a_1(x)$ on $x \ge 1$ to $\lceil \beta \rceil - 1$ (`betaGreedyDigitNat`,
  `betaGreedyMap_of_one_le`) repairs both while agreeing with $\beta x - \lfloor \beta \rfloor$ for
  all non-integer $\beta > 1$ (`betaGreedyMap_eq_sub_floor_of_not_int`); see
  `errata_preprint_greedyDigit_three_halves`.
-/

@[expose] public section

open Filter Metric Set SymbolicDynamics.FullShift TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1406_3263

/-! ### Section 1: $\beta$-Expansion IFS and Self-Similar Interval $\mathcal{A}_\beta$ -/

section BetaIFS

private lemma two_le_ceil_of_one_lt {β : ℝ} (hβ : 1 < β) : 2 ≤ ⌈β⌉₊ :=
  Nat.lt_ceil.mpr (by exact_mod_cast hβ)

/-- For $\beta > 1$, the alphabet size $\lceil \beta \rceil_+$ is nonzero. -/
theorem neZero_ceil_of_one_lt {β : ℝ} (hβ : 1 < β) : NeZero ⌈β⌉₊ :=
  ⟨by have := two_le_ceil_of_one_lt hβ; omega⟩

/-- Homogeneous contraction ratio vector $r_j = \beta^{-1}$ for the $\beta$-IFS. -/
noncomputable def betaRatio (β : ℝ) : Fin ⌈β⌉₊ → ℝ := fun _ ↦ β⁻¹
/-- Definitional unfolding of `betaRatio`. -/
lemma betaRatio_def (β : ℝ) : betaRatio β = fun _ ↦ β⁻¹ := rfl
/-- Pointwise evaluation of `betaRatio`. -/
@[simp, grind =] lemma betaRatio_apply (β : ℝ) (j : Fin ⌈β⌉₊) : betaRatio β j = β⁻¹ := rfl

/-- Translation vector $a_j = j / \beta$ for $g_j(x) = (x + j) / \beta$. -/
noncomputable def betaTrans (β : ℝ) : Fin ⌈β⌉₊ → ℝ := fun j ↦ (j : ℝ) / β
/-- Definitional unfolding of `betaTrans`. -/
lemma betaTrans_def (β : ℝ) : betaTrans β = fun j : Fin ⌈β⌉₊ ↦ (j : ℝ) / β := rfl
/-- Pointwise evaluation of `betaTrans`. -/
@[simp, grind =] lemma betaTrans_apply (β : ℝ) (j : Fin ⌈β⌉₊) : betaTrans β j = (j : ℝ) / β := rfl

/-- Right endpoint $d_\beta = (\lceil \beta \rceil_+ - 1) / (\beta - 1)$ of $\mathcal{A}_\beta$. -/
noncomputable def betaMax (β : ℝ) : ℝ := ((⌈β⌉₊ : ℝ) - 1) / (β - 1)
/-- Definitional unfolding of `betaMax`. -/
lemma betaMax_def (β : ℝ) : betaMax β = ((⌈β⌉₊ : ℝ) - 1) / (β - 1) := rfl

/-- Self-similar interval $\mathcal{A}_\beta = [0, (\lceil \beta \rceil_+ - 1) / (\beta - 1)]$. -/
noncomputable def betaInterval (β : ℝ) : Set ℝ := Set.Icc 0 (betaMax β)
/-- Definitional unfolding of `betaInterval`. -/
lemma betaInterval_def (β : ℝ) : betaInterval β = Set.Icc 0 (betaMax β) := rfl
/-- Membership characterization for `betaInterval`. -/
@[simp, grind =] lemma mem_betaInterval_iff {β x : ℝ} :
    x ∈ betaInterval β ↔ 0 ≤ x ∧ x ≤ betaMax β := Iff.rfl

/-- Univoque set $U \subseteq \mathcal{A}_\beta$ of points with a unique $\beta$-expansion. -/
noncomputable def betaUnivoqueSet (β : ℝ) : Set ℝ := univoqueSet (betaRatio β) (betaTrans β)
/-- Definitional unfolding of `betaUnivoqueSet`. -/
lemma betaUnivoqueSet_def (β : ℝ) : betaUnivoqueSet β = univoqueSet (betaRatio β) (betaTrans β) :=
  rfl
/-- Membership characterization for `betaUnivoqueSet`. -/
@[simp, grind =] lemma mem_betaUnivoqueSet_iff {β x : ℝ} :
    x ∈ betaUnivoqueSet β ↔ ∃! ω : ℕ → Fin ⌈β⌉₊, simProj (betaRatio β) (betaTrans β) ω = x := by
  rw [betaUnivoqueSet_def, mem_univoqueSet_iff]

/-- Unique $\beta$-coding set $\widetilde{U}$ in
$(\mathrm{Fin}\,\lceil \beta \rceil_+)^{\mathbb{N}}$. -/
noncomputable def betaUniqueCodingSet (β : ℝ) : Set (ℕ → Fin ⌈β⌉₊) :=
  uniqueCodingSet (betaRatio β) (betaTrans β)
/-- Definitional unfolding of `betaUniqueCodingSet`. -/
lemma betaUniqueCodingSet_def (β : ℝ) :
    betaUniqueCodingSet β = uniqueCodingSet (betaRatio β) (betaTrans β) := rfl
/-- Membership characterization for `betaUniqueCodingSet`. -/
@[simp, grind =] lemma mem_betaUniqueCodingSet_iff {β : ℝ} {ω : ℕ → Fin ⌈β⌉₊} :
    ω ∈ betaUniqueCodingSet β ↔
      ∀ ω' : ℕ → Fin ⌈β⌉₊,
        simProj (betaRatio β) (betaTrans β) ω' = simProj (betaRatio β) (betaTrans β) ω →
          ω' = ω := by rw [betaUniqueCodingSet_def, mem_uniqueCodingSet_iff]

/-- Homogeneity of `betaRatio β`. -/
theorem isHomogeneousIFS_betaRatio (β : ℝ) : IsHomogeneousIFS (betaRatio β) :=
  isHomogeneousIFS_const ⌈β⌉₊ β⁻¹

/-- Positivity $0 < r_j$ of every contraction ratio in `betaRatio β` for $\beta > 1$. -/
lemma betaRatio_pos {β : ℝ} (hβ : 1 < β) : ∀ j : Fin ⌈β⌉₊, 0 < betaRatio β j :=
  fun _ ↦ inv_pos.mpr (zero_lt_one.trans hβ)

/-- Strict contractivity $r_j < 1$ of every contraction ratio in `betaRatio β` for $\beta > 1$. -/
lemma betaRatio_lt_one {β : ℝ} (hβ : 1 < β) : ∀ j : Fin ⌈β⌉₊, betaRatio β j < 1 :=
  fun _ ↦ inv_lt_one_of_one_lt₀ hβ

private lemma ceil_sub_one_lt_self {β : ℝ} (hβ : 1 < β) : (⌈β⌉₊ : ℝ) - 1 < β := by
  linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hβ).le]

private lemma one_le_ceil_sub_one {β : ℝ} (hβ : 1 < β) : 1 ≤ (⌈β⌉₊ : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (⌈β⌉₊ : ℝ) := by exact_mod_cast two_le_ceil_of_one_lt hβ
  linarith

/-- For $\beta > 1$, `betaMax β` satisfies $1 \le d_\beta$. -/
theorem one_le_betaMax {β : ℝ} (hβ : 1 < β) : 1 ≤ betaMax β := by
  rw [betaMax_def, le_div_iff₀ (sub_pos.mpr hβ), one_mul]; linarith [Nat.le_ceil β]

/-- Algebraic fixed-point identity $\beta d_\beta - (\lceil \beta \rceil_+ - 1) = d_\beta$. -/
theorem mul_betaMax_sub_ceil {β : ℝ} (hβ : 1 < β) :
    β * betaMax β - ((⌈β⌉₊ : ℝ) - 1) = betaMax β := by
  have hsub : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [betaMax_def]; field_simp [hsub]; ring

/-- Endpoint decomposition $d_\beta / \beta + (\lceil \beta \rceil_+ - 1) / \beta = d_\beta$. -/
theorem betaMax_div_add_ceil_div {β : ℝ} (hβ : 1 < β) :
    betaMax β / β + ((⌈β⌉₊ : ℝ) - 1) / β = betaMax β := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have h := mul_betaMax_sub_ceil hβ; field_simp [hβ0]; linarith

/-- Evaluation of the $j$-th similarity branch $g_j(x) = (x + j) / \beta$. -/
theorem simMap_betaIFS_apply (β : ℝ) (j : Fin ⌈β⌉₊) (x : ℝ) :
    simMap (betaRatio β) (betaTrans β) j x = (x + (j : ℝ)) / β := by
  rw [simMap_apply, betaRatio_apply, betaTrans_apply, inv_mul_eq_div, add_div]

/-- Evaluation of the $j$-th inverse branch $T_j(x) = \beta x - j$ when $\beta \ne 0$. -/
theorem invBranch_betaIFS_apply {β : ℝ} (hβ : β ≠ 0) (j : Fin ⌈β⌉₊) (x : ℝ) :
    invBranch (betaRatio β) (betaTrans β) j x = β * x - (j : ℝ) := by
  rw [invBranch_apply, betaRatio_apply, betaTrans_apply, inv_inv]; field_simp [hβ]

private lemma image_simMap_betaInterval {β : ℝ} (hβ : 1 < β) (j : Fin ⌈β⌉₊) :
    simMap (betaRatio β) (betaTrans β) j '' betaInterval β =
      Set.Icc ((j : ℝ) / β) (betaMax β / β + (j : ℝ) / β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  ext y; simp only [mem_image, simMap_betaIFS_apply, betaInterval_def, mem_Icc]
  refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hy⟩ ↦ ?_, fun ⟨hy0, hy1⟩ ↦ ?_⟩
  · rw [← hy, add_div]
    exact ⟨le_add_of_nonneg_left (div_nonneg hx0 hβ0.le),
      add_le_add_left (div_le_div_of_nonneg_right hx1 hβ0.le) _⟩
  · refine ⟨β * y - (j : ℝ), ⟨?_, ?_⟩, by field_simp [hβ0.ne']; ring⟩
    · have hj := mul_le_mul_of_nonneg_left hy0 hβ0.le
      rw [mul_div_cancel₀ _ hβ0.ne'] at hj; linarith
    · have hj := mul_le_mul_of_nonneg_left hy1 hβ0.le
      rw [mul_add, mul_div_cancel₀ _ hβ0.ne', mul_div_cancel₀ _ hβ0.ne'] at hj; linarith

private lemma biUnion_Icc_betaPieces {β : ℝ} (hβ : 1 < β) :
    ∀ k : ℕ, 1 ≤ k → k ≤ ⌈β⌉₊ →
      (⋃ (j : Fin ⌈β⌉₊) (_ : j.1 < k),
        Set.Icc ((j : ℝ) / β) (betaMax β / β + (j : ℝ) / β)) =
      Set.Icc 0 (betaMax β / β + ((k : ℝ) - 1) / β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hd1 : 1 ≤ betaMax β := one_le_betaMax hβ
  intro k hk1 hkle; induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with hm0 | hm1
    · have hm : m = 0 := by omega
      subst hm; rw [Nat.zero_add, Nat.cast_one, sub_self, zero_div, add_zero]
      ext y; simp only [mem_iUnion, exists_prop]
      refine ⟨fun ⟨j, hj0, hy⟩ ↦ ?_, fun hy ↦ ⟨⟨0, by omega⟩, Nat.zero_lt_one, by simpa using hy⟩⟩
      have hj : (j : ℝ) = 0 := by exact_mod_cast Nat.lt_one_iff.mp hj0
      rwa [hj, zero_div, add_zero] at hy
    · have hsplit : (⋃ (j : Fin ⌈β⌉₊) (_ : j.1 < m + 1),
          Set.Icc ((j : ℝ) / β) (betaMax β / β + (j : ℝ) / β)) =
          (⋃ (j : Fin ⌈β⌉₊) (_ : j.1 < m),
            Set.Icc ((j : ℝ) / β) (betaMax β / β + (j : ℝ) / β)) ∪
          Set.Icc ((m : ℝ) / β) (betaMax β / β + (m : ℝ) / β) := by
        ext y; simp only [mem_iUnion, mem_union, exists_prop]
        exact ⟨fun ⟨j, hj, hy⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
          (fun hlt ↦ Or.inl ⟨j, hlt, hy⟩) (fun heq ↦ Or.inr (by simpa [heq] using hy)),
          fun h ↦ h.elim (fun ⟨j, hlt, hy⟩ ↦ ⟨j, Nat.lt_succ_of_lt hlt, hy⟩)
            (fun hy ↦ ⟨⟨m, hkle⟩, Nat.lt_succ_self m, by simpa using hy⟩)⟩
      rw [hsplit, ih (by omega) (by omega)]
      have hmid : (m : ℝ) / β ≤ betaMax β / β + ((m : ℝ) - 1) / β := by
        linarith [div_le_div_of_nonneg_right hd1 hβ0.le,
          show (m : ℝ) / β = 1 / β + ((m : ℝ) - 1) / β by ring]
      have hleft : (0 : ℝ) ≤ (m : ℝ) / β := by positivity
      have hright : betaMax β / β + ((m : ℝ) - 1) / β ≤ betaMax β / β + (m : ℝ) / β := by
        linarith [div_le_div_of_nonneg_right (show (m : ℝ) - 1 ≤ m by linarith) hβ0.le]
      rw [Icc_union_Icc' hmid (hleft.trans (hmid.trans hright)), min_eq_left hleft,
        max_eq_right hright, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- For every $\beta > 1$, the self-similar attractor of the $\beta$-IFS equals
$\mathcal{A}_\beta$. -/
theorem attractorSet_betaIFS {β : ℝ} (hβ : 1 < β) :
    attractorSet (betaRatio β) (betaTrans β) = betaInterval β := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  symm; rw [betaInterval_def]
  refine eq_attractorSet_of_isCompact_nonempty_iUnion (betaRatio_pos hβ) (betaRatio_lt_one hβ)
    isCompact_Icc (nonempty_Icc.mpr (zero_le_one.trans (one_le_betaMax hβ))) ?_
  have hcov := biUnion_Icc_betaPieces hβ ⌈β⌉₊ (by have := two_le_ceil_of_one_lt hβ; omega) le_rfl
  rw [betaMax_div_add_ceil_div hβ] at hcov; conv_lhs => rw [← hcov]
  ext y; simp only [mem_iUnion, exists_prop]
  refine exists_congr fun j ↦ ?_
  rw [← betaInterval_def, image_simMap_betaInterval hβ]; exact and_iff_right j.2

/-- Explicit closed-interval formula for $g_j(\mathcal{A}_\beta)$. -/
theorem firstLevelSet_betaIFS {β : ℝ} (hβ : 1 < β) (j : Fin ⌈β⌉₊) :
    firstLevelSet (betaRatio β) (betaTrans β) j =
      Set.Icc ((j : ℝ) / β) (betaMax β / β + (j : ℝ) / β) := by
  rw [firstLevelSet_def, attractorSet_betaIFS hβ, image_simMap_betaInterval hβ]

/-- Finite-word evaluation $g_{\omega_0} \circ \cdots \circ g_{\omega_{M - 1}}(0) =
\sum_{n = 0}^{M - 1} \omega_n / \beta^{n + 1}$. -/
theorem wordMap_betaIFS_zero (β : ℝ) (ω : ℕ → Fin ⌈β⌉₊) (M : ℕ) :
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (Dynamics.seqRestrict ω M) 0 =
      ∑ n ∈ Finset.range M, (ω n : ℝ) / β ^ (n + 1) := by
  induction M generalizing ω with
  | zero => simp
  | succ M ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.wordMap_cons, Function.comp_apply,
      ih (Dynamics.seqShift ω), ← simMap_eq_affineSimIFS, simMap_betaIFS_apply,
      Finset.sum_range_succ']
    simp only [Dynamics.seqShift_apply, add_div]; rw [Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ by rw [div_div, ← pow_succ]
    · simp

/-- Finite-word evaluation written with real negative powers $\beta^{-(n + 1)}$. -/
theorem wordMap_betaIFS_zero_rpow {β : ℝ} (hβ : 1 < β) (ω : ℕ → Fin ⌈β⌉₊) (M : ℕ) :
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (Dynamics.seqRestrict ω M) 0 =
      ∑ n ∈ Finset.range M, (ω n : ℝ) * β ^ (-(n + 1 : ℝ)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [wordMap_betaIFS_zero]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Real.rpow_neg hβ0.le, ← Nat.cast_add_one, Real.rpow_natCast, div_eq_mul_inv]

/-- Summability of $\sum_{n = 0}^\infty \omega_n / \beta^{n + 1}$ for $\beta > 1$. -/
theorem summable_betaIFS_series {β : ℝ} (hβ : 1 < β) (ω : ℕ → Fin ⌈β⌉₊) :
    Summable (fun n : ℕ ↦ (ω n : ℝ) / β ^ (n + 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hgeom : Summable (fun n : ℕ ↦ (⌈β⌉₊ : ℝ) * (β⁻¹) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hβ0.le)
      (inv_lt_one_of_one_lt₀ hβ)).comp_injective (add_left_injective 1)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  rw [div_eq_mul_inv, inv_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ω n).2.le) (by positivity)

/-- Series representation $\pi(\omega) = \sum_{n = 0}^\infty \omega_n / \beta^{n + 1}$ for
$\beta > 1$. -/
theorem simProj_betaIFS_eq_tsum {β : ℝ} (hβ : 1 < β) (ω : ℕ → Fin ⌈β⌉₊) :
    simProj (betaRatio β) (betaTrans β) ω = ∑' n : ℕ, (ω n : ℝ) / β ^ (n + 1) := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have ht1 := tendsto_wordMap_zero_simProj (a := betaTrans β)
    (betaRatio_pos hβ) (betaRatio_lt_one hβ) ω
  simp_rw [wordMap_betaIFS_zero β] at ht1
  exact tendsto_nhds_unique ht1 (summable_betaIFS_series hβ ω).hasSum.tendsto_sum_nat

end BetaIFS

/-! ### Section 2: Greedy and Lazy Expansions, Switch Regions, and Unique-Coding Equivalence -/

section GreedyAndLazy

/-- Strict lexicographic order on infinite sequences in $(\mathrm{Fin}\,m)^{\mathbb{N}}$. -/
def LexLt {m : ℕ} (u v : ℕ → Fin m) : Prop := ∃ M : ℕ, (∀ i < M, u i = v i) ∧ u M < v M
/-- Definitional unfolding of `LexLt`. -/
lemma lexLt_def {m : ℕ} (u v : ℕ → Fin m) :
    LexLt u v = ∃ M : ℕ, (∀ i < M, u i = v i) ∧ u M < v M := rfl
/-- Equivalence characterization for `LexLt`. -/
@[simp, grind =] lemma lexLt_iff {m : ℕ} {u v : ℕ → Fin m} :
    LexLt u v ↔ ∃ M : ℕ, (∀ i < M, u i = v i) ∧ u M < v M := Iff.rfl

/-- Irreflexivity of `LexLt`. -/
theorem lexLt_irrefl {m : ℕ} (u : ℕ → Fin m) : ¬ LexLt u u := fun ⟨M, _, hlt⟩ ↦ lt_irrefl (u M) hlt

/-- Asymmetry of `LexLt`. -/
theorem lexLt_asymm {m : ℕ} {u v : ℕ → Fin m} (h : LexLt u v) : ¬ LexLt v u := by
  rcases h with ⟨M, heqM, hltM⟩; rintro ⟨N, heqN, hltN⟩
  rcases lt_trichotomy M N with hMN | rfl | hNM
  · exact lt_irrefl _ ((heqN M hMN) ▸ hltM)
  · exact lt_asymm hltM hltN
  · exact lt_irrefl _ ((heqM N hNM) ▸ hltN)

/-- Transitivity of `LexLt`. -/
theorem lexLt_trans {m : ℕ} {u v w : ℕ → Fin m} (huv : LexLt u v) (hvw : LexLt v w) :
    LexLt u w := by
  rcases huv with ⟨M, heqM, hltM⟩; rcases hvw with ⟨N, heqN, hltN⟩
  rcases lt_trichotomy M N with hMN | rfl | hNM
  · exact ⟨M, fun i hi ↦ (heqM i hi).trans (heqN i (hi.trans hMN)), heqN M hMN ▸ hltM⟩
  · exact ⟨M, fun i hi ↦ (heqM i hi).trans (heqN i hi), hltM.trans hltN⟩
  · exact ⟨N, fun i hi ↦ (heqM i (hi.trans hNM)).trans (heqN i hi), (heqM N hNM).symm ▸ hltN⟩

/-- Trichotomy of `LexLt` on $(\mathrm{Fin}\,m)^{\mathbb{N}}$. -/
theorem lexLt_trichotomy {m : ℕ} (u v : ℕ → Fin m) : LexLt u v ∨ u = v ∨ LexLt v u := by
  classical
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hex : ∃ n : ℕ, u n ≠ v n := Function.ne_iff.mp huv
    let M := Nat.find hex
    have hprev : ∀ i < M, u i = v i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    exact (lt_or_gt_of_ne (Nat.find_spec hex)).elim (fun hlt ↦ Or.inl ⟨M, hprev, hlt⟩)
      (fun hgt ↦ Or.inr (Or.inr ⟨M, fun i hi ↦ (hprev i hi).symm, hgt⟩))

/-- Negation of `LexLt`: $\neg (u <_{\mathrm{lex}} v)$ iff $u = v$ or $v <_{\mathrm{lex}} u$. -/
theorem not_lexLt_iff {m : ℕ} {u v : ℕ → Fin m} : ¬ LexLt u v ↔ u = v ∨ LexLt v u :=
  ⟨fun h ↦ (lexLt_trichotomy u v).elim (fun hlt ↦ absurd hlt h) id,
    fun h ↦ h.elim (fun heq ↦ heq ▸ lexLt_irrefl u) lexLt_asymm⟩

/-- Digit complement $\overline{d} = m - 1 - d$ on $\mathrm{Fin}\,m$. -/
def betaCompDigit {m : ℕ} (d : Fin m) : Fin m := ⟨m - 1 - d.1, by omega⟩
/-- Definitional unfolding of `betaCompDigit`. -/
lemma betaCompDigit_def {m : ℕ} (d : Fin m) : betaCompDigit d = ⟨m - 1 - d.1, by omega⟩ := rfl
/-- Underlying natural-number value of `betaCompDigit`. -/
@[simp, grind =] lemma coe_betaCompDigit {m : ℕ} (d : Fin m) :
    (betaCompDigit d : ℕ) = m - 1 - d.1 := rfl
/-- `betaCompDigit` is an involution. -/
@[simp, grind =] lemma betaCompDigit_betaCompDigit {m : ℕ} (d : Fin m) :
    betaCompDigit (betaCompDigit d) = d := by ext; simp only [coe_betaCompDigit]; omega
/-- `betaCompDigit` strictly reverses order on $\mathrm{Fin}\,m$. -/
@[simp, grind =] lemma betaCompDigit_lt_iff {m : ℕ} {d₁ d₂ : Fin m} :
    betaCompDigit d₁ < betaCompDigit d₂ ↔ d₂ < d₁ := by
  simp only [Fin.lt_def, coe_betaCompDigit]; omega

/-- Pointwise digit complementation reverses `LexLt`. -/
theorem lexLt_comp_betaCompDigit_iff {m : ℕ} {u v : ℕ → Fin m} :
    LexLt (fun n ↦ betaCompDigit (u n)) (fun n ↦ betaCompDigit (v n)) ↔ LexLt v u := by
  simp only [lexLt_iff, betaCompDigit_lt_iff]
  refine exists_congr fun M ↦ and_congr_left fun _ ↦ forall₂_congr fun i _ ↦
    ⟨fun h ↦ by simpa using (congr_arg betaCompDigit h).symm, fun h ↦ h ▸ rfl⟩

private lemma reflect_mem_betaInterval {β x : ℝ} (hx : x ∈ betaInterval β) :
    betaMax β - x ∈ betaInterval β := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

/-- Series value of the constant maximum-digit coding equals `betaMax β`. -/
theorem tsum_ceil_sub_one_div_pow {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ, ((⌈β⌉₊ : ℝ) - 1) / β ^ (n + 1)) = betaMax β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hinv1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hrew : (fun n : ℕ ↦ ((⌈β⌉₊ : ℝ) - 1) / β ^ (n + 1)) =
      fun n : ℕ ↦ (((⌈β⌉₊ : ℝ) - 1) * β⁻¹) * (β⁻¹) ^ n := by
    ext n; rw [div_eq_mul_inv, inv_pow, pow_succ']; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hβ0.le) hinv1, betaMax_def]
  have h1 : 1 - β⁻¹ ≠ 0 := sub_ne_zero.mpr hinv1.ne'
  field_simp [hβ0.ne', hsub, h1]

/-- Projection equivariance under digit complementation: $\pi(\overline{\omega}) = d_\beta -
\pi(\omega)$. -/
theorem simProj_comp_betaCompDigit {β : ℝ} (hβ : 1 < β) (ω : ℕ → Fin ⌈β⌉₊) :
    simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (ω n)) =
      betaMax β - simProj (betaRatio β) (betaTrans β) ω := by
  have h2 := two_le_ceil_of_one_lt hβ
  rw [simProj_betaIFS_eq_tsum hβ, simProj_betaIFS_eq_tsum hβ, ← tsum_ceil_sub_one_div_pow hβ]
  have hsum_top : Summable (fun n : ℕ ↦ ((⌈β⌉₊ : ℝ) - 1) / β ^ (n + 1)) := by
    convert summable_betaIFS_series hβ (fun _ ↦ ⟨⌈β⌉₊ - 1, by omega⟩) using 2 with n
    simp [Nat.cast_sub (show 1 ≤ ⌈β⌉₊ by omega)]
  rw [← hsum_top.tsum_sub (summable_betaIFS_series hβ ω)]
  refine tsum_congr fun n ↦ ?_
  have hle1 : 1 ≤ ⌈β⌉₊ := by omega
  have hle2 : (ω n).1 ≤ ⌈β⌉₊ - 1 := by omega
  simp only [coe_betaCompDigit, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one, sub_div]

/-- Natural-number greedy digit $a_1(x) = \lfloor \beta x \rfloor_+$ for $x < 1$ and
$\lceil \beta \rceil_+ - 1$ for $x \ge 1$. -/
noncomputable def betaGreedyDigitNat (β x : ℝ) : ℕ := if x < 1 then ⌊β * x⌋₊ else ⌈β⌉₊ - 1
/-- Definitional unfolding of `betaGreedyDigitNat`. -/
lemma betaGreedyDigitNat_def (β x : ℝ) :
    betaGreedyDigitNat β x = if x < 1 then ⌊β * x⌋₊ else ⌈β⌉₊ - 1 := rfl

/-- Upper bound `betaGreedyDigitNat β x < ⌈β⌉₊` when $\lceil \beta \rceil_+ \ne 0$. -/
lemma betaGreedyDigitNat_lt_ceil (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) : betaGreedyDigitNat β x < ⌈β⌉₊ := by
  have hpos : 0 < ⌈β⌉₊ := NeZero.pos ⌈β⌉₊
  rw [betaGreedyDigitNat_def]; split_ifs with hx1
  · rcases lt_or_ge (β * x) 0 with hneg | hnn
    · rw [Nat.floor_of_nonpos hneg.le]; exact hpos
    · exact (Nat.floor_lt hnn).mpr
        ((mul_lt_of_lt_one_right (Nat.ceil_pos.mp hpos) hx1).trans_le (Nat.le_ceil β))
  · omega

/-- Greedy digit $a_1(x) \in \mathrm{Fin}\,\lceil \beta \rceil_+$ on $\mathcal{A}_\beta$. -/
noncomputable def betaGreedyDigit (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) : Fin ⌈β⌉₊ :=
  ⟨betaGreedyDigitNat β x, betaGreedyDigitNat_lt_ceil β x⟩
/-- Definitional unfolding of `betaGreedyDigit`. -/
lemma betaGreedyDigit_def (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) :
    betaGreedyDigit β x = ⟨betaGreedyDigitNat β x, betaGreedyDigitNat_lt_ceil β x⟩ := rfl
/-- Underlying natural-number value of `betaGreedyDigit`. -/
@[simp, grind =] lemma coe_betaGreedyDigit (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) :
    (betaGreedyDigit β x : ℕ) = betaGreedyDigitNat β x := rfl

/-- Greedy map $G(x) = \beta x - a_1(x)$ on $\mathcal{A}_\beta$. -/
noncomputable def betaGreedyMap (β x : ℝ) : ℝ := β * x - (betaGreedyDigitNat β x : ℝ)
/-- Definitional unfolding of `betaGreedyMap`. -/
lemma betaGreedyMap_def (β x : ℝ) : betaGreedyMap β x = β * x - (betaGreedyDigitNat β x : ℝ) := rfl
/-- Expression of `betaGreedyMap` in terms of `betaGreedyDigit`. -/
lemma betaGreedyMap_eq_sub_digit (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) :
    betaGreedyMap β x = β * x - (betaGreedyDigit β x : ℝ) := rfl

/-- Greedy $\beta$-coding $(a_n(x))_{n \in \mathbb{N}}$ generated by iterating `betaGreedyMap`. -/
noncomputable def betaGreedyCoding (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) : Fin ⌈β⌉₊ :=
  betaGreedyDigit β ((betaGreedyMap β)^[n] x)
/-- Definitional unfolding of `betaGreedyCoding`. -/
lemma betaGreedyCoding_def (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) :
    betaGreedyCoding β x n = betaGreedyDigit β ((betaGreedyMap β)^[n] x) := rfl
/-- Pointwise evaluation of `betaGreedyCoding`. -/
@[simp, grind =] lemma betaGreedyCoding_apply (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) :
    betaGreedyCoding β x n = betaGreedyDigit β ((betaGreedyMap β)^[n] x) := rfl

/-- Shift equivariance $\sigma^k(g(x)) = g(G^k(x))$ of `betaGreedyCoding`. -/
theorem shift_betaGreedyCoding (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (k : ℕ) :
    shift k (betaGreedyCoding β x) = betaGreedyCoding β ((betaGreedyMap β)^[k] x) := by
  ext n; rw [shift_apply, betaGreedyCoding_apply, betaGreedyCoding_apply, add_comm,
    Function.iterate_add_apply]

/-- On $[0, 1)$, `betaGreedyMap β x` coincides with $\mathrm{fract}(\beta x) \in [0, 1)$. -/
theorem betaGreedyMap_eq_fract_of_mem_Ico {β x : ℝ} (hβ : 0 < β) (hx : x ∈ Set.Ico 0 1) :
    betaGreedyMap β x = Int.fract (β * x) := by
  have hfl : ⌊β * x⌋ = (⌊β * x⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le (mul_nonneg hβ.le hx.1),
      by exact_mod_cast Nat.lt_floor_add_one (β * x)⟩
  rw [betaGreedyMap_def, betaGreedyDigitNat_def, ite_eq_left hx.2, Int.fract, hfl, Int.cast_natCast]

/-- `betaGreedyMap β` maps $[0, 1)$ into $[0, 1)$ for $\beta > 0$. -/
theorem mapsTo_betaGreedyMap_Ico {β : ℝ} (hβ : 0 < β) :
    Set.MapsTo (betaGreedyMap β) (Set.Ico 0 1) (Set.Ico 0 1) := fun x hx ↦ by
  rw [betaGreedyMap_eq_fract_of_mem_Ico hβ hx]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- On $[1, d_\beta]$, `betaGreedyMap β x` equals $\beta x - (\lceil \beta \rceil_+ - 1)$. -/
theorem betaGreedyMap_of_one_le {β x : ℝ} (hβ : 1 < β) (hx : 1 ≤ x) :
    betaGreedyMap β x = β * x - ((⌈β⌉₊ : ℝ) - 1) := by
  have hle : 1 ≤ ⌈β⌉₊ := by have := two_le_ceil_of_one_lt hβ; omega
  rw [betaGreedyMap_def, betaGreedyDigitNat_def, ite_eq_right hx.not_gt,
    Nat.cast_sub hle, Nat.cast_one]

/-- For non-integer $\beta > 1$ and $x \ge 1$, `betaGreedyMap β x` agrees with
$\beta x - \lfloor \beta \rfloor$. -/
theorem betaGreedyMap_eq_sub_floor_of_not_int {β x : ℝ} (hβ : 1 < β)
    (hnotint : ∀ k : ℤ, (k : ℝ) ≠ β) (hx : 1 ≤ x) :
    betaGreedyMap β x = β * x - (⌊β⌋ : ℝ) := by
  rw [betaGreedyMap_of_one_le hβ hx]
  have hlt : β < (⌈β⌉₊ : ℝ) := lt_of_le_of_ne (Nat.le_ceil β) fun h ↦ hnotint ⌈β⌉₊ h.symm
  have hgt := ceil_sub_one_lt_self hβ
  have hfl : ⌊β⌋ = (⌈β⌉₊ : ℤ) - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl, Int.cast_sub, Int.cast_natCast, Int.cast_one]

/-- Forward invariance of $\mathcal{A}_\beta$ under `betaGreedyMap β` for $\beta > 1$. -/
theorem mapsTo_betaGreedyMap_betaInterval {β : ℝ} (hβ : 1 < β) :
    Set.MapsTo (betaGreedyMap β) (betaInterval β) (betaInterval β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rintro x ⟨hx0, hx1⟩; rcases lt_or_ge x 1 with hlt1 | hge1
  · obtain ⟨hy0, hy1⟩ := mapsTo_betaGreedyMap_Ico hβ0 ⟨hx0, hlt1⟩
    exact ⟨hy0, hy1.le.trans (one_le_betaMax hβ)⟩
  · rw [betaGreedyMap_of_one_le hβ hge1]
    exact ⟨by linarith [ceil_sub_one_lt_self hβ, le_mul_of_one_le_right hβ0.le hge1],
      by linarith [mul_le_mul_of_nonneg_left hx1 hβ0.le, mul_betaMax_sub_ceil hβ]⟩

/-- Iterated inverse-branch evaluation along the greedy coding coincides with iterating
`betaGreedyMap`. -/
lemma invWordMap_betaGreedyCoding_eq_iterate (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (x : ℝ) (n : ℕ) :
    invWordMap (betaRatio β) (betaTrans β) (Dynamics.seqRestrict (betaGreedyCoding β x) n) x =
      (betaGreedyMap β)^[n] x := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hshift : Dynamics.seqShift (betaGreedyCoding β x) =
        betaGreedyCoding β (betaGreedyMap β x) := by
      ext k; simp [Dynamics.seqShift_apply, betaGreedyCoding_apply]
    rw [Dynamics.seqRestrict_succ, invWordMap_cons, hshift, betaGreedyCoding_apply,
      Function.iterate_zero_apply, invBranch_betaIFS_apply hβ0, ← betaGreedyMap_eq_sub_digit,
      ih (betaGreedyMap β x), ← Function.iterate_succ_apply]

/-- For every $x \in \mathcal{A}_\beta$, `betaGreedyCoding β x` is a valid $\beta$-coding of $x$. -/
theorem simProj_betaGreedyCoding (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) {x : ℝ}
    (hx : x ∈ betaInterval β) :
    simProj (betaRatio β) (betaTrans β) (betaGreedyCoding β x) = x := by
  rw [simProj_eq_iff_forall_invWordMap_mem_nat (betaRatio_pos hβ) (betaRatio_lt_one hβ),
    attractorSet_betaIFS hβ]
  intro n; rw [invWordMap_betaGreedyCoding_eq_iterate β hβ]
  exact (mapsTo_betaGreedyMap_betaInterval hβ).iterate n hx

private lemma seqRestrict_congr_lt {α : Type*} {u v : ℕ → α} {N : ℕ}
    (h : ∀ i < N, u i = v i) : Dynamics.seqRestrict u N = Dynamics.seqRestrict v N := by
  induction N generalizing u v with
  | zero => rfl
  | succ N ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ, h 0 (Nat.zero_lt_succ N),
      ih (u := Dynamics.seqShift u) (v := Dynamics.seqShift v)
        (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))]

/-- Lexicographic maximality of the greedy coding: every $\beta$-coding $\omega$ of $x$ satisfies
$\omega = g(x)$ or $\omega <_{\mathrm{lex}} g(x)$. -/
theorem eq_or_lexLt_betaGreedyCoding (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) {x : ℝ}
    {ω : ℕ → Fin ⌈β⌉₊} (hω : simProj (betaRatio β) (betaTrans β) ω = x) :
    ω = betaGreedyCoding β x ∨ LexLt ω (betaGreedyCoding β x) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  suffices hnot : ¬ LexLt (betaGreedyCoding β x) ω from
    (not_lexLt_iff.mp hnot).elim (fun heq ↦ Or.inl heq.symm) Or.inr
  rintro ⟨N, heqN, hltN⟩
  have hmemN1 : invWordMap (betaRatio β) (betaTrans β)
      (Dynamics.seqRestrict ω N ++ [ω N]) x ∈ betaInterval β := by
    rw [← Dynamics.seqRestrict_succ_append ω N, ← attractorSet_betaIFS hβ]
    exact (simProj_eq_iff_forall_invWordMap_mem_nat
      (betaRatio_pos hβ) (betaRatio_lt_one hβ) ω x).mp hω (N + 1)
  rw [invWordMap_append, invWordMap_singleton, seqRestrict_congr_lt (fun i hi ↦ (heqN i hi).symm),
    invWordMap_betaGreedyCoding_eq_iterate β hβ, invBranch_betaIFS_apply hβ0.ne'] at hmemN1
  set y := (betaGreedyMap β)^[N] x
  have hdigit_lt : betaGreedyDigitNat β y < (ω N : ℕ) := by
    simpa [betaGreedyCoding_apply, Fin.lt_def] using hltN
  rw [betaGreedyDigitNat_def] at hdigit_lt; split_ifs at hdigit_lt with hy1
  · have hω_ge : (⌊β * y⌋₊ : ℝ) + 1 ≤ (ω N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hdigit_lt
    linarith [Nat.lt_floor_add_one (β * y), hmemN1.1]
  · have := (ω N).2; omega

/-- Lazy map $L(x) = d_\beta - G(d_\beta - x)$ on $\mathcal{A}_\beta$. -/
noncomputable def betaLazyMap (β x : ℝ) : ℝ := betaMax β - betaGreedyMap β (betaMax β - x)
/-- Definitional unfolding of `betaLazyMap`. -/
lemma betaLazyMap_def (β x : ℝ) : betaLazyMap β x = betaMax β - betaGreedyMap β (betaMax β - x) :=
  rfl

/-- Lazy digit $b_1(x) = \overline{a_1(d_\beta - x)} \in \mathrm{Fin}\,\lceil \beta \rceil_+$. -/
noncomputable def betaLazyDigit (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) : Fin ⌈β⌉₊ :=
  betaCompDigit (betaGreedyDigit β (betaMax β - x))
/-- Definitional unfolding of `betaLazyDigit`. -/
lemma betaLazyDigit_def (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) :
    betaLazyDigit β x = betaCompDigit (betaGreedyDigit β (betaMax β - x)) := rfl

/-- Lazy $\beta$-coding $(b_n(x))_{n \in \mathbb{N}}$ generated by iterating `betaLazyMap`. -/
noncomputable def betaLazyCoding (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) : Fin ⌈β⌉₊ :=
  betaLazyDigit β ((betaLazyMap β)^[n] x)
/-- Definitional unfolding of `betaLazyCoding`. -/
lemma betaLazyCoding_def (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) :
    betaLazyCoding β x n = betaLazyDigit β ((betaLazyMap β)^[n] x) := rfl
/-- Pointwise evaluation of `betaLazyCoding`. -/
@[simp, grind =] lemma betaLazyCoding_apply (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) :
    betaLazyCoding β x n = betaLazyDigit β ((betaLazyMap β)^[n] x) := rfl

/-- Expression of `betaLazyMap` as $\beta x - b_1(x)$ for $\beta > 1$. -/
theorem betaLazyMap_eq_sub_digit (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) (x : ℝ) :
    betaLazyMap β x = β * x - (betaLazyDigit β x : ℝ) := by
  have hle1 : 1 ≤ ⌈β⌉₊ := by have := two_le_ceil_of_one_lt hβ; omega
  have hle2 : betaGreedyDigitNat β (betaMax β - x) ≤ ⌈β⌉₊ - 1 := by
    have := betaGreedyDigitNat_lt_ceil β (betaMax β - x); omega
  rw [betaLazyMap_def, betaGreedyMap_def, betaLazyDigit_def]
  have hcoe : (betaCompDigit (betaGreedyDigit β (betaMax β - x)) : ℝ) =
      ((⌈β⌉₊ : ℝ) - 1) - (betaGreedyDigitNat β (betaMax β - x) : ℝ) := by
    change ((⌈β⌉₊ - 1 - betaGreedyDigitNat β (betaMax β - x) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one]
  rw [hcoe]; linarith [mul_betaMax_sub_ceil hβ]

/-- Conjugate-reflection identity $L^n(x) = d_\beta - G^n(d_\beta - x)$. -/
theorem iterate_betaLazyMap_eq (β : ℝ) (n : ℕ) (x : ℝ) :
    (betaLazyMap β)^[n] x = betaMax β - (betaGreedyMap β)^[n] (betaMax β - x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, betaLazyMap_def, sub_sub_cancel,
      ← Function.iterate_succ_apply]

/-- Reflection duality between `betaLazyCoding` and `betaGreedyCoding`. -/
theorem betaLazyCoding_eq_comp_greedy (β : ℝ) [NeZero ⌈β⌉₊] (x : ℝ) (n : ℕ) :
    betaLazyCoding β x n = betaCompDigit (betaGreedyCoding β (betaMax β - x) n) := by
  rw [betaLazyCoding_apply, iterate_betaLazyMap_eq, betaLazyDigit_def, sub_sub_cancel,
    betaGreedyCoding_apply]

/-- Explicit piecewise formula for `betaLazyMap` on $[0, d_\beta / \beta]$: $L(x) = \beta x$. -/
theorem betaLazyMap_eq_mul_of_mem_Icc {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Icc 0 (betaMax β / β)) : betaLazyMap β x = β * x := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hle1 : 1 ≤ ⌈β⌉₊ := by have := two_le_ceil_of_one_lt hβ; omega
  rw [betaLazyMap_eq_sub_digit β hβ, betaLazyDigit_def]
  suffices hdig : (betaGreedyDigit β (betaMax β - x) : ℕ) = ⌈β⌉₊ - 1 by
    have h0 : (betaCompDigit (betaGreedyDigit β (betaMax β - x)) : ℝ) = 0 := by
      exact_mod_cast (show (betaCompDigit (betaGreedyDigit β (betaMax β - x)) : ℕ) = 0 by
        rw [coe_betaCompDigit, hdig, Nat.sub_self])
    rw [h0, sub_zero]
  rw [coe_betaGreedyDigit, betaGreedyDigitNat_def]; split_ifs with hy1
  · have hlow : (⌈β⌉₊ : ℝ) - 1 ≤ β * (betaMax β - x) := by
      have hx_le := mul_le_mul_of_nonneg_left hx.2 hβ0.le
      rw [mul_div_cancel₀ _ hβ0.ne'] at hx_le; linarith [mul_betaMax_sub_ceil hβ]
    refine (Nat.floor_eq_iff (le_trans (by linarith [one_le_ceil_sub_one hβ]) hlow)).mpr ⟨?_, ?_⟩
    · rw [Nat.cast_sub hle1, Nat.cast_one]; exact hlow
    · rw [Nat.cast_sub hle1, Nat.cast_one, sub_add_cancel]
      exact (mul_lt_of_lt_one_right hβ0 hy1).trans_le (Nat.le_ceil β)
  · rfl

/-- Explicit piecewise formula for `betaLazyMap` on
$(d_\beta / \beta + (b - 1) / \beta,\, d_\beta / \beta + b / \beta]$ ($1 \le b \le \lceil \beta
\rceil_+ - 1$): $L(x) = \beta x - b$. -/
theorem betaLazyMap_eq_mul_sub_of_mem_Ioc {β x : ℝ} (hβ : 1 < β) {b : ℕ}
    (hb : b ∈ Finset.Icc 1 (⌈β⌉₊ - 1))
    (hx : x ∈ Set.Ioc (betaMax β / β + ((b : ℝ) - 1) / β) (betaMax β / β + (b : ℝ) / β)) :
    betaLazyMap β x = β * x - (b : ℝ) := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨hb1, hble⟩ := Finset.mem_Icc.mp hb
  have hle1 : 1 ≤ ⌈β⌉₊ := by have := two_le_ceil_of_one_lt hβ; omega
  rw [betaLazyMap_eq_sub_digit β hβ, betaLazyDigit_def]
  suffices hdig : (betaGreedyDigit β (betaMax β - x) : ℕ) = ⌈β⌉₊ - 1 - b by
    have hcompr : (betaCompDigit (betaGreedyDigit β (betaMax β - x)) : ℝ) = (b : ℝ) := by
      exact_mod_cast (show (betaCompDigit (betaGreedyDigit β (betaMax β - x)) : ℕ) = b by
        rw [coe_betaCompDigit, hdig]; omega)
    rw [hcompr]
  have hy_ub : β * (betaMax β - x) < (⌈β⌉₊ : ℝ) - 1 - ((b : ℝ) - 1) := by
    have h1 := mul_lt_mul_of_pos_left hx.1 hβ0
    rw [mul_add, mul_div_cancel₀ _ hβ0.ne', mul_div_cancel₀ _ hβ0.ne'] at h1
    linarith [mul_betaMax_sub_ceil hβ]
  have hy_lb : (⌈β⌉₊ : ℝ) - 1 - (b : ℝ) ≤ β * (betaMax β - x) := by
    have h1 := mul_le_mul_of_nonneg_left hx.2 hβ0.le
    rw [mul_add, mul_div_cancel₀ _ hβ0.ne', mul_div_cancel₀ _ hβ0.ne'] at h1
    linarith [mul_betaMax_sub_ceil hβ]
  have hy_lt1 : betaMax β - x < 1 := by
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    nlinarith [ceil_sub_one_lt_self hβ]
  rw [coe_betaGreedyDigit, betaGreedyDigitNat_def, ite_eq_left hy_lt1]
  have hb_le : (b : ℝ) ≤ (⌈β⌉₊ : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hle1]; exact_mod_cast hble
  refine (Nat.floor_eq_iff (by linarith)).mpr ⟨?_, ?_⟩ <;>
    rw [Nat.cast_sub hble, Nat.cast_sub hle1, Nat.cast_one]
  · exact hy_lb
  · linarith

/-- Forward invariance of $\mathcal{A}_\beta$ under `betaLazyMap β` for $\beta > 1$. -/
theorem mapsTo_betaLazyMap_betaInterval {β : ℝ} (hβ : 1 < β) :
    Set.MapsTo (betaLazyMap β) (betaInterval β) (betaInterval β) := fun _ hx ↦
  reflect_mem_betaInterval (mapsTo_betaGreedyMap_betaInterval hβ (reflect_mem_betaInterval hx))

/-- For every $x \in \mathcal{A}_\beta$, `betaLazyCoding β x` is a valid $\beta$-coding of $x$. -/
theorem simProj_betaLazyCoding (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) {x : ℝ}
    (hx : x ∈ betaInterval β) :
    simProj (betaRatio β) (betaTrans β) (betaLazyCoding β x) = x := by
  have heq : betaLazyCoding β x = fun n ↦ betaCompDigit (betaGreedyCoding β (betaMax β - x) n) :=
    funext (betaLazyCoding_eq_comp_greedy β x)
  rw [heq, simProj_comp_betaCompDigit hβ,
    simProj_betaGreedyCoding β hβ (reflect_mem_betaInterval hx), sub_sub_cancel]

/-- Lexicographic minimality of the lazy coding: every $\beta$-coding $\omega$ of $x$ satisfies
$b(x) = \omega$ or $b(x) <_{\mathrm{lex}} \omega$. -/
theorem eq_or_lexLt_of_betaLazyCoding (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) {x : ℝ}
    {ω : ℕ → Fin ⌈β⌉₊} (hω : simProj (betaRatio β) (betaTrans β) ω = x) :
    betaLazyCoding β x = ω ∨ LexLt (betaLazyCoding β x) ω := by
  have hcomp_proj : simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (ω n)) =
      betaMax β - x := by rw [simProj_comp_betaCompDigit hβ, hω]
  have heq_fn : betaLazyCoding β x =
      fun n ↦ betaCompDigit (betaGreedyCoding β (betaMax β - x) n) :=
    funext (betaLazyCoding_eq_comp_greedy β x)
  rcases eq_or_lexLt_betaGreedyCoding β hβ hcomp_proj with heq | hlt
  · left; ext n
    have hn : betaCompDigit (ω n) = betaGreedyCoding β (betaMax β - x) n := congr_fun heq n
    rw [betaLazyCoding_eq_comp_greedy, ← hn, betaCompDigit_betaCompDigit]
  · right; have hlt' := lexLt_comp_betaCompDigit_iff.mpr hlt
    rw [← heq_fn] at hlt'; simpa only [betaCompDigit_betaCompDigit] using hlt'

private lemma head_le_of_eq_or_lexLt {m : ℕ} {u v : ℕ → Fin m} (h : u = v ∨ LexLt u v) :
    u 0 ≤ v 0 := by
  rcases h with rfl | ⟨_ | M, heq, hlt⟩
  · exact le_rfl
  · exact hlt.le
  · exact (heq 0 (Nat.zero_lt_succ M)).le

/-- Pairwise first-level overlap characterization: $g_i(\mathcal{A}_\beta) \cap
g_j(\mathcal{A}_\beta) \ne \varnothing$ iff $|i - j| \le 1$. -/
theorem firstLevelSet_betaIFS_inter_nonempty_iff {β : ℝ} (hβ : 1 < β) (i j : Fin ⌈β⌉₊) :
    (firstLevelSet (betaRatio β) (betaTrans β) i ∩
      firstLevelSet (betaRatio β) (betaTrans β) j).Nonempty ↔ |(i : ℤ) - (j : ℤ)| ≤ 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hd1 : 1 ≤ betaMax β := one_le_betaMax hβ
  rw [firstLevelSet_betaIFS hβ i, firstLevelSet_betaIFS hβ j, Icc_inter_Icc, nonempty_Icc, abs_le]
  constructor
  · intro hle
    have hij := (le_max_left _ _).trans (hle.trans (min_le_right _ _))
    have hji := (le_max_right _ _).trans (hle.trans (min_le_left _ _))
    rcases le_or_gt β 2 with hβ2 | hβ2
    · have hceil : ⌈β⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast hβ2)
      have hi := i.2; have hj := j.2; omega
    · have hk3 : 3 ≤ ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ2)
      have hd_lt2 : betaMax β < 2 := by
        rw [betaMax_def, div_lt_iff₀ (sub_pos.mpr hβ)]
        have hk3r : (3 : ℝ) ≤ (⌈β⌉₊ : ℝ) := by exact_mod_cast hk3
        linarith [ceil_sub_one_lt_self hβ]
      have h1 : (i : ℝ) - (j : ℝ) < 2 := by
        have h := mul_le_mul_of_nonneg_left hij hβ0.le
        rw [mul_add, mul_div_cancel₀ _ hβ0.ne', mul_div_cancel₀ _ hβ0.ne',
          mul_div_cancel₀ _ hβ0.ne'] at h; linarith
      have h2 : (j : ℝ) - (i : ℝ) < 2 := by
        have h := mul_le_mul_of_nonneg_left hji hβ0.le
        rw [mul_add, mul_div_cancel₀ _ hβ0.ne', mul_div_cancel₀ _ hβ0.ne',
          mul_div_cancel₀ _ hβ0.ne'] at h; linarith
      have hz1 : (i : ℤ) - (j : ℤ) < 2 := by exact_mod_cast h1
      have hz2 : (j : ℤ) - (i : ℤ) < 2 := by exact_mod_cast h2
      omega
  · rintro ⟨hlo, hhi⟩
    have hlo_r : (-1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by exact_mod_cast hlo
    have hhi_r : (i : ℝ) - (j : ℝ) ≤ 1 := by exact_mod_cast hhi
    have hself : ∀ k : Fin ⌈β⌉₊, (k : ℝ) / β ≤ betaMax β / β + (k : ℝ) / β :=
      fun _ ↦ le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hd1) hβ0.le)
    refine max_le (le_min (hself i) ?_) (le_min ?_ (hself j))
    · simpa [add_div] using div_le_div_of_nonneg_right (show (i : ℝ) ≤ betaMax β + j by linarith)
        hβ0.le
    · simpa [add_div] using div_le_div_of_nonneg_right (show (j : ℝ) ≤ betaMax β + i by linarith)
        hβ0.le

/-- The $l$-th switch region $S_l = [l / \beta,\, d_\beta / \beta + (l - 1) / \beta]$. -/
noncomputable def betaSwitchRegion (β : ℝ) (l : ℕ) : Set ℝ :=
  Set.Icc ((l : ℝ) / β) (betaMax β / β + ((l : ℝ) - 1) / β)
/-- Definitional unfolding of `betaSwitchRegion`. -/
lemma betaSwitchRegion_def (β : ℝ) (l : ℕ) :
    betaSwitchRegion β l = Set.Icc ((l : ℝ) / β) (betaMax β / β + ((l : ℝ) - 1) / β) := rfl

/-- Adjacent first-level intersection $g_{l - 1}(\mathcal{A}_\beta) \cap g_l(\mathcal{A}_\beta) =
S_l$. -/
theorem firstLevelSet_inter_succ_eq_betaSwitchRegion {β : ℝ} (hβ : 1 < β) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l < ⌈β⌉₊) :
    firstLevelSet (betaRatio β) (betaTrans β) ⟨l - 1, by omega⟩ ∩
        firstLevelSet (betaRatio β) (betaTrans β) ⟨l, hl2⟩ = betaSwitchRegion β l := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [firstLevelSet_betaIFS hβ, firstLevelSet_betaIFS hβ, Icc_inter_Icc, betaSwitchRegion_def]
  have hcast : ((⟨l - 1, by omega⟩ : Fin ⌈β⌉₊) : ℝ) = (l : ℝ) - 1 := by simp [Nat.cast_sub hl1]
  simp only [hcast]; congr 1
  · exact max_eq_right (div_le_div_of_nonneg_right (by linarith) hβ0.le)
  · have hlt : ((l : ℝ) - 1) / β ≤ (l : ℝ) / β := div_le_div_of_nonneg_right (by linarith) hβ0.le
    exact min_eq_left (by linarith)

/-- On $\mathcal{A}_\beta$, $G(x) \ne L(x)$ iff $x \in S_l$ for some $1 \le l \le \lceil \beta
\rceil_+ - 1$. -/
theorem betaGreedyMap_ne_betaLazyMap_iff_mem_betaSwitchRegion {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ betaInterval β) :
    betaGreedyMap β x ≠ betaLazyMap β x ↔
      ∃ l ∈ Finset.Icc 1 (⌈β⌉₊ - 1), x ∈ betaSwitchRegion β l := by
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hK := attractorSet_betaIFS hβ
  have hg_mem : x ∈ firstLevelSet (betaRatio β) (betaTrans β) (betaGreedyDigit β x) := by
    rw [firstLevelSet_eq_preimage_invBranch (betaRatio_pos hβ), mem_preimage, hK,
      invBranch_betaIFS_apply hβ0.ne', ← betaGreedyMap_eq_sub_digit]
    exact mapsTo_betaGreedyMap_betaInterval hβ hx
  have hl_mem : x ∈ firstLevelSet (betaRatio β) (betaTrans β) (betaLazyDigit β x) := by
    rw [firstLevelSet_eq_preimage_invBranch (betaRatio_pos hβ), mem_preimage, hK,
      invBranch_betaIFS_apply hβ0.ne', ← betaLazyMap_eq_sub_digit β hβ]
    exact mapsTo_betaLazyMap_betaInterval hβ hx
  have hlg_le : betaLazyDigit β x ≤ betaGreedyDigit β x := by
    simpa only [betaLazyCoding_apply, betaGreedyCoding_apply, Function.iterate_zero_apply] using
      head_le_of_eq_or_lexLt
        (eq_or_lexLt_betaGreedyCoding β hβ (simProj_betaLazyCoding β hβ hx))
  constructor
  · intro hne
    set a := (betaLazyDigit β x : ℕ); set b := (betaGreedyDigit β x : ℕ)
    have hdig_ne : a ≠ b := fun heq ↦ hne <| by
      rw [betaGreedyMap_eq_sub_digit, betaLazyMap_eq_sub_digit β hβ, Fin.ext heq.symm]
    have habs := (firstLevelSet_betaIFS_inter_nonempty_iff hβ _ _).mp ⟨x, hl_mem, hg_mem⟩
    rw [abs_le] at habs; have hle_nat : a ≤ b := Fin.le_def.mp hlg_le
    have hl_eq : a = b - 1 := by omega
    have hl1 : 1 ≤ b := by omega
    have hl2 : b < ⌈β⌉₊ := (betaGreedyDigit β x).2
    refine ⟨b, Finset.mem_Icc.mpr ⟨hl1, by omega⟩, ?_⟩
    rw [← firstLevelSet_inter_succ_eq_betaSwitchRegion hβ hl1 hl2]
    exact ⟨by convert hl_mem using 2; ext; exact hl_eq.symm, hg_mem⟩
  · rintro ⟨l, hl, hxS⟩
    obtain ⟨hl1, hl_le⟩ := Finset.mem_Icc.mp hl
    have hl2 : l < ⌈β⌉₊ := by have := two_le_ceil_of_one_lt hβ; omega
    rw [← firstLevelSet_inter_succ_eq_betaSwitchRegion hβ hl1 hl2] at hxS
    intro heq_map
    have heq_dig : (betaGreedyDigit β x : ℕ) = (betaLazyDigit β x : ℕ) := by
      rw [betaGreedyMap_eq_sub_digit, betaLazyMap_eq_sub_digit β hβ] at heq_map
      exact_mod_cast (show ((betaGreedyDigit β x : ℕ) : ℝ) = (betaLazyDigit β x : ℕ) by linarith)
    let d₀ : Fin ⌈β⌉₊ := ⟨l - 1, by omega⟩; let d₁ : Fin ⌈β⌉₊ := ⟨l, hl2⟩
    obtain ⟨ω₁, hω₁⟩ := mem_attractorSet_iff.mp
      ((firstLevelSet_eq_preimage_invBranch (betaRatio_pos hβ) d₀ ▸ hxS.1 : _ ∈ _ ⁻¹' _))
    obtain ⟨ω₂, hω₂⟩ := mem_attractorSet_iff.mp
      ((firstLevelSet_eq_preimage_invBranch (betaRatio_pos hβ) d₁ ▸ hxS.2 : _ ∈ _ ⁻¹' _))
    have hp₁ : simProj (betaRatio β) (betaTrans β) (Dynamics.seqPrepend d₀ ω₁) = x := by
      rw [simProj_seqPrepend (betaRatio_pos hβ) (betaRatio_lt_one hβ), hω₁,
        simMap_invBranch (betaRatio_pos hβ _).ne']
    have hp₂ : simProj (betaRatio β) (betaTrans β) (Dynamics.seqPrepend d₁ ω₂) = x := by
      rw [simProj_seqPrepend (betaRatio_pos hβ) (betaRatio_lt_one hβ), hω₂,
        simMap_invBranch (betaRatio_pos hβ _).ne']
    have hlo_le : (betaLazyDigit β x : ℕ) ≤ l - 1 := by
      simpa only [Fin.le_def, betaLazyCoding_apply, Function.iterate_zero_apply,
        Dynamics.seqPrepend_zero, d₀] using
        head_le_of_eq_or_lexLt (eq_or_lexLt_of_betaLazyCoding β hβ hp₁)
    have hhi_ge : l ≤ (betaGreedyDigit β x : ℕ) := by
      simpa only [Fin.le_def, betaGreedyCoding_apply, Function.iterate_zero_apply,
        Dynamics.seqPrepend_zero, d₁] using
        head_le_of_eq_or_lexLt (eq_or_lexLt_betaGreedyCoding β hβ hp₂)
    omega

/-- **Unique-coding equivalence via greedy and lazy expansions**: for $\beta > 1$ and
$x \in \mathcal{A}_\beta$, $x \in U$ iff $g(x) = b(x)$. -/
theorem mem_betaUnivoqueSet_iff_greedy_eq_lazy (β : ℝ) [NeZero ⌈β⌉₊] (hβ : 1 < β) {x : ℝ}
    (hx : x ∈ betaInterval β) :
    x ∈ betaUnivoqueSet β ↔ betaGreedyCoding β x = betaLazyCoding β x := by
  rw [mem_betaUnivoqueSet_iff]
  refine ⟨fun ⟨_, _, huniq⟩ ↦ (huniq _ (simProj_betaGreedyCoding β hβ hx)).trans
    (huniq _ (simProj_betaLazyCoding β hβ hx)).symm, fun heq ↦
    ⟨betaGreedyCoding β x, simProj_betaGreedyCoding β hβ hx, fun ω hω ↦ ?_⟩⟩
  rcases eq_or_lexLt_betaGreedyCoding β hβ hω with h1 | hlt1
  · exact h1
  · rcases eq_or_lexLt_of_betaLazyCoding β hβ hω with h2 | hlt2
    · exact h2.symm.trans heq.symm
    · exact absurd (lexLt_trans hlt1 (heq ▸ hlt2)) (lexLt_irrefl _)

end GreedyAndLazy

/-! ### Section 3: Greedy-Digit Clamping Witness -/

section GreedyDigitErratum

/-- **Witness for greedy digit clamping**:
1. At $\beta = 3 / 2 > 1$ (`\lceil 3 / 2 \rceil_+ = 2`, $\mathcal{A}_{3 / 2} = [0, 2]$) and
   $x = 2 \in \mathcal{A}_{3 / 2}$, the literal formula $\lfloor \beta x \rfloor_+ = 3$ falls
   outside the alphabet $\{0, 1\}$, whereas the clamped greedy digit is
   `betaGreedyDigitNat (3 / 2) 2 = 1` with `betaGreedyMap (3 / 2) 2 = 2`.
2. At integer $\beta = 2 > 1$ (`\lceil 2 \rceil_+ = 2`, $\mathcal{A}_2 = [0, 1]$) and
   $x = 1 \in \mathcal{A}_2$, the literal formula $\beta x - \lfloor \beta \rfloor = 0$ subtracts
   digit $2 \notin \{0, 1\}$, whereas `betaGreedyDigitNat 2 1 = 1` and `betaGreedyMap 2 1 = 1`. -/
theorem errata_preprint_greedyDigit_three_halves :
    (1 < (3 / 2 : ℝ) ∧ ⌈(3 / 2 : ℝ)⌉₊ = 2 ∧ betaMax (3 / 2) = 2 ∧
      (2 : ℝ) ∈ betaInterval (3 / 2) ∧ ⌊(3 / 2 : ℝ) * 2⌋₊ = 3 ∧
      ¬ ⌊(3 / 2 : ℝ) * 2⌋₊ < ⌈(3 / 2 : ℝ)⌉₊ ∧
      betaGreedyDigitNat (3 / 2) 2 = 1 ∧ betaGreedyMap (3 / 2) 2 = 2) ∧
    ((1 : ℝ) ∈ betaInterval 2 ∧ (2 : ℝ) * 1 - (⌊(2 : ℝ)⌋ : ℝ) = 0 ∧
      betaGreedyDigitNat 2 1 = 1 ∧ betaGreedyMap 2 1 = 1) := by
  have hc32 : ⌈(3 / 2 : ℝ)⌉₊ = 2 := by
    refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hc2 : ⌈(2 : ℝ)⌉₊ = 2 := by
    refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hd32 : betaMax (3 / 2) = 2 := by rw [betaMax_def, hc32]; norm_num
  have hd2 : betaMax 2 = 1 := by rw [betaMax_def, hc2]; norm_num
  have hfl3 : ⌊(3 / 2 : ℝ) * 2⌋₊ = 3 := by norm_num
  have hfl2 : ⌊(2 : ℝ)⌋ = 2 := by norm_num
  have hdig32 : betaGreedyDigitNat (3 / 2) 2 = 1 := by
    rw [betaGreedyDigitNat_def, hc32]; norm_num
  have hdig2 : betaGreedyDigitNat 2 1 = 1 := by
    rw [betaGreedyDigitNat_def, hc2]; norm_num
  refine ⟨⟨by norm_num, hc32, hd32, ?_, hfl3, by omega, hdig32, ?_⟩, ⟨?_, ?_, hdig2, ?_⟩⟩
  · rw [betaInterval_def, hd32]; norm_num
  · rw [betaGreedyMap_def, hdig32]; norm_num
  · rw [betaInterval_def, hd2]; norm_num
  · rw [hfl2]; norm_num
  · rw [betaGreedyMap_def, hdig2]; norm_num

end GreedyDigitErratum

end Papers.arxiv_1406_3263
