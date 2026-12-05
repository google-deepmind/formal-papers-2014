module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Susanth C, "Contemplating some
   invariants of the Jaco Graph, $J_n(1), n \in \Bbb N$", arXiv:1410.8328 (v1),
   https://arxiv.org/abs/1410.8328. Original paper copyright (c) 2014 Johan Kok and Susanth C,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8328.JacoGraph

/-!
# Domination Number, Recurrence, and Prefix-Deletion Bounds for Jaco Graphs $J_n(1)$

This module formalizes the domination-number recurrence, small-order evaluations, and
prefix-deletion bounds of Subsection 2.4 of Johan Kok and Susanth C, *"Contemplating some
invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*, `arXiv:1410.8328v1`
(`main.tex`, lines 139–159), including shift arithmetic for the Jaco
in-degree and reach sequences, monotonicity of $\gamma(J_n(1))$, the exact recursive formula for
$\gamma(J_n(1))$, exact domination numbers for $1 \le n \le 13$, and induced-subgraph domination
bounds after deleting $\{v_1, v_2, v_3\}$.

## Main declarations

- **Jaco domination predecessor and shift arithmetic**:
  `Papers.«arxiv-1410.8328».jacoInDegree_succ_of_jacoReach_eq`,
  `Papers.«arxiv-1410.8328».jacoInDegree_succ_of_lt_jacoReach`,
  `Papers.«arxiv-1410.8328».jacoReach_add_le`,
  `Papers.«arxiv-1410.8328».jacoInDegree_add_two_le`,
  `Papers.«arxiv-1410.8328».jacoReach_add_two_ge`,
  `Papers.«arxiv-1410.8328».jacoReach_add_three_ge`,
  `Papers.«arxiv-1410.8328».succ_le_jacoInDegree_add_three`,
  `Papers.«arxiv-1410.8328».sub_jacoInDegree_add_three_le`,
  `Papers.«arxiv-1410.8328».jacoDomPrev`,
  `Papers.«arxiv-1410.8328».jacoDomPrev_lt`,
  `Papers.«arxiv-1410.8328».monotone_jacoDomPrev`.
- **Domination monotonicity and recurrence for $J_n(1)$**:
  `Papers.«arxiv-1410.8328».mem_closedNeighborSet_jacoGraph_iff_nat`,
  `Papers.«arxiv-1410.8328».monotone_dominationNumber_jacoGraph`,
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_zero`,
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_eq_add_one`,
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_recurrence`,
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_recurrence_jacoInDegree`.
- **Small-$n$ domination numbers and prefix-deletion bounds**:
  `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_zero`,
  `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_one`,
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_one` through
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_thirteen`,
  `Papers.«arxiv-1410.8328».two_le_dominationNumber_jacoGraph`,
  `Papers.«arxiv-1410.8328».three_le_dominationNumber_jacoGraph`,
  `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_eq_one_iff`,
  `Papers.«arxiv-1410.8328».dominationNumber_induce_three_le_jacoGraph_le`,
  `Papers.«arxiv-1410.8328».dominationNumber_induce_three_le_jacoGraph_lt`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Subsection 2.4, Corollary 2.8 (lines 152–159):
    `Papers.«arxiv-1410.8328».jacoDomPrev`,
    `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_eq_add_one`,
    `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_recurrence`,
    `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_recurrence_jacoInDegree`.
  - Subsection 2.4, Theorem 2.7 structural domination decrease after deleting $\{v_1, v_2, v_3\}$
    (lines 145–151):
    `Papers.«arxiv-1410.8328».dominationNumber_induce_three_le_jacoGraph_le`,
    `Papers.«arxiv-1410.8328».dominationNumber_induce_three_le_jacoGraph_lt`.
  - Subsection 2.4, small-$n$ domination numbers for $1 \le n \le 13$ (lines 139–144):
    `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_zero`,
    `Papers.«arxiv-1410.8328».isDominatingSet_jacoGraph_one`,
    `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_one` through
    `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_thirteen`,
    `Papers.«arxiv-1410.8328».dominationNumber_jacoGraph_eq_one_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1410_8328

open Digraph SimpleGraph

/-! ### 1. Jaco Domination Predecessor and Shift Arithmetic -/

/-- If `k = jacoReach i` lies in the image of `jacoReach` for some `1 ≤ i < k`, then stepping from
`k` to `k + 1` leaves `jacoInDegree` unchanged. -/
theorem jacoInDegree_succ_of_jacoReach_eq {i k : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hr : jacoReach i = k) : jacoInDegree (k + 1) = jacoInDegree k := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [jacoReach_one] at hr; subst hr; simp
  · have hle : k - jacoInDegree k ≤ i :=
      (le_jacoReach_iff_sub_jacoInDegree_le hi hik).mp hr.symm.le
    have hprev_lt : jacoReach (i - 1) < k := by
      rw [← hr]; exact strictMono_jacoReach (by omega)
    have hge : i ≤ k - jacoInDegree k := by
      have hnot : ¬ (k - jacoInDegree k ≤ i - 1) :=
        (le_jacoReach_iff_sub_jacoInDegree_le (by omega) (by omega)).not.mp (by omega)
      omega
    have hnext_gt : i < (k + 1) - jacoInDegree (k + 1) := by
      have hnot : ¬ ((k + 1) - jacoInDegree (k + 1) ≤ i) :=
        (le_jacoReach_iff_sub_jacoInDegree_le hi (by omega)).not.mp (by omega)
      omega
    have hdeg_lt : jacoInDegree k < k := jacoInDegree_lt (by omega)
    have hdeg_mono : jacoInDegree k ≤ jacoInDegree (k + 1) :=
      monotone_jacoInDegree (Nat.le_succ k)
    omega

/-- If `k` is strictly skipped between `jacoReach i` and `jacoReach (i + 1)` (`1 ≤ i`), then
stepping from `k` to `k + 1` increments `jacoInDegree` by `1`. -/
theorem jacoInDegree_succ_of_lt_jacoReach {i k : ℕ} (hi : 1 ≤ i) (h1 : jacoReach i < k)
    (h2 : k < jacoReach (i + 1)) : jacoInDegree (k + 1) = jacoInDegree k + 1 := by
  have hik : i + 1 < k := lt_of_le_of_lt (succ_le_jacoReach hi) h1
  have hnot : ¬ (k - jacoInDegree k ≤ i) :=
    (le_jacoReach_iff_sub_jacoInDegree_le hi (by omega)).not.mp (by omega)
  have hnext : (k + 1) - jacoInDegree (k + 1) ≤ i + 1 :=
    (le_jacoReach_iff_sub_jacoInDegree_le (by omega) (by omega)).mp h2
  have hdeg_lt : jacoInDegree k < k := jacoInDegree_lt (by omega)
  rcases jacoInDegree_succ_eq_or_eq_succ (j := k) (by omega) with heq | hsucc <;> omega

/-- Vertex $v_6$ has Jaco in-degree `2`. -/
@[simp] theorem jacoInDegree_six : jacoInDegree 6 = 2 := by
  rw [jacoInDegree_succ_of_jacoReach_eq (i := 3) (by decide) (by decide) jacoReach_three,
    jacoInDegree_five]

/-- Vertex $v_6$ has Jaco reach `10`. -/
@[simp] theorem jacoReach_six : jacoReach 6 = 10 := by simp [jacoReach_def]

/-- Vertex $v_7$ has Jaco in-degree `3`. -/
@[simp] theorem jacoInDegree_seven : jacoInDegree 7 = 3 := by
  rw [jacoInDegree_succ_of_lt_jacoReach (i := 3) (by decide) (by simp) (by simp),
    jacoInDegree_six]

/-- Vertex $v_7$ has Jaco reach `11`. -/
@[simp] theorem jacoReach_seven : jacoReach 7 = 11 := by simp [jacoReach_def]

/-- Vertex $v_8$ has Jaco in-degree `3`. -/
@[simp] theorem jacoInDegree_eight : jacoInDegree 8 = 3 := by
  rw [jacoInDegree_succ_of_jacoReach_eq (i := 4) (by decide) (by decide) jacoReach_four,
    jacoInDegree_seven]

/-- Vertex $v_8$ has Jaco reach `13`. -/
@[simp] theorem jacoReach_eight : jacoReach 8 = 13 := by simp [jacoReach_def]

/-- Vertex $v_9$ has Jaco in-degree `3`. -/
@[simp] theorem jacoInDegree_nine : jacoInDegree 9 = 3 := by
  rw [jacoInDegree_succ_of_jacoReach_eq (i := 5) (by decide) (by decide) jacoReach_five,
    jacoInDegree_eight]

/-- Vertex $v_9$ has Jaco reach `15`. -/
@[simp] theorem jacoReach_nine : jacoReach 9 = 15 := by simp [jacoReach_def]

/-- Vertex $v_{10}$ has Jaco in-degree `4`. -/
@[simp] theorem jacoInDegree_ten : jacoInDegree 10 = 4 := by
  rw [jacoInDegree_succ_of_lt_jacoReach (i := 5) (by decide) (by simp) (by simp),
    jacoInDegree_nine]

/-- Vertex $v_{10}$ has Jaco reach `16`. -/
@[simp] theorem jacoReach_ten : jacoReach 10 = 16 := by simp [jacoReach_def]

/-- Vertex $v_{11}$ has Jaco in-degree `4`. -/
@[simp] theorem jacoInDegree_eleven : jacoInDegree 11 = 4 := by
  rw [jacoInDegree_succ_of_jacoReach_eq (i := 6) (by decide) (by decide) jacoReach_six,
    jacoInDegree_ten]

/-- Vertex $v_{11}$ has Jaco reach `18`. -/
@[simp] theorem jacoReach_eleven : jacoReach 11 = 18 := by simp [jacoReach_def]

/-- Vertex $v_{12}$ has Jaco in-degree `4`. -/
@[simp] theorem jacoInDegree_twelve : jacoInDegree 12 = 4 := by
  rw [jacoInDegree_succ_of_jacoReach_eq (i := 7) (by decide) (by decide) jacoReach_seven,
    jacoInDegree_eleven]

/-- Vertex $v_{12}$ has Jaco reach `20`. -/
@[simp] theorem jacoReach_twelve : jacoReach 12 = 20 := by simp [jacoReach_def]

/-- Vertex $v_{13}$ has Jaco in-degree `5`. -/
@[simp] theorem jacoInDegree_thirteen : jacoInDegree 13 = 5 := by
  rw [jacoInDegree_succ_of_lt_jacoReach (i := 7) (by decide) (by simp) (by simp),
    jacoInDegree_twelve]

/-- Vertex $v_{13}$ has Jaco reach `21`. -/
@[simp] theorem jacoReach_thirteen : jacoReach 13 = 21 := by simp [jacoReach_def]

/-- Advancing `k` steps from any `1 ≤ i` increases `jacoReach` by at least `k`. -/
theorem jacoReach_add_le {i k : ℕ} (hi : 1 ≤ i) : jacoReach i + k ≤ jacoReach (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    rcases jacoReach_succ_eq_or_eq (j := i + k) (by omega) with h | h <;> omega

private lemma exists_jacoReach_eq_or_eq_succ {u : ℕ} (hu : 3 ≤ u) :
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 < u ∧ jacoReach i < u ∧
      (jacoReach (i + 1) = u ∨ jacoReach (i + 1) = u + 1) := by
  have hu_reach : u + 2 ≤ jacoReach u := by
    have h := jacoReach_add_le (i := 3) (k := u - 3) (by decide)
    rw [jacoReach_three, show 3 + (u - 3) = u from by omega] at h
    omega
  let S := (Finset.Icc 1 u).filter fun i ↦ jacoReach i < u
  have hS : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp; omega⟩⟩
  let i := S.max' hS
  have hi_mem : i ∈ S := Finset.max'_mem S hS
  obtain ⟨hi_Icc, hi_lt⟩ := Finset.mem_filter.mp hi_mem
  obtain ⟨hi1, hiu⟩ := Finset.mem_Icc.mp hi_Icc
  have hiu_lt : i < u := lt_of_le_of_ne hiu fun h ↦ by rw [h] at hi_lt; omega
  have hsucc_ge : u ≤ jacoReach (i + 1) := by
    by_contra! hlt
    have hle : i + 1 ≤ i := Finset.le_max' S (i + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩)
    omega
  have hstep := jacoReach_succ_eq_or_eq hi1
  have hi1_lt_u : i + 1 < u := by
    by_contra! hge
    have heq : i + 1 = u := by omega
    rw [heq] at hstep
    rcases hstep with hs | hs <;> omega
  refine ⟨i, hi1, hi1_lt_u, hi_lt, ?_⟩
  rcases hstep with hs | hs <;> omega

/-- Over any two consecutive steps `u → u + 2`, `jacoInDegree` increases by at most `1`. -/
theorem jacoInDegree_add_two_le (u : ℕ) : jacoInDegree (u + 2) ≤ jacoInDegree u + 1 := by
  by_cases hu : u < 3
  · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;> simp
  · obtain ⟨i, hi1, hi1_lt, _, hcases⟩ := exists_jacoReach_eq_or_eq_succ (by omega : 3 ≤ u)
    have hu2_eq : u + 2 = (u + 1) + 1 := rfl
    rcases hcases with heq | heq
    · have h1 : jacoInDegree (u + 1) = jacoInDegree u :=
        jacoInDegree_succ_of_jacoReach_eq (by omega) hi1_lt heq
      rw [hu2_eq]
      rcases jacoInDegree_succ_eq_or_eq_succ (j := u + 1) (by omega) with h2 | h2 <;> omega
    · have h2 : jacoInDegree (u + 2) = jacoInDegree (u + 1) :=
        jacoInDegree_succ_of_jacoReach_eq (by omega) (by omega) heq
      rcases jacoInDegree_succ_eq_or_eq_succ (j := u) (by omega) with h1 | h1 <;> omega

/-- Advancing `2` steps from `1 ≤ u` increases `jacoReach` by at least `3`. -/
theorem jacoReach_add_two_ge {u : ℕ} (hu : 1 ≤ u) : jacoReach u + 3 ≤ jacoReach (u + 2) := by
  have h1 := jacoInDegree_lt hu
  have h2 := jacoInDegree_lt (i := u + 2) (by omega)
  have h3 := jacoInDegree_add_two_le u
  rw [jacoReach_def, jacoReach_def]
  omega

/-- Advancing `3` steps from `1 ≤ u` increases `jacoReach` by at least `4`. -/
theorem jacoReach_add_three_ge {u : ℕ} (hu : 1 ≤ u) : jacoReach u + 4 ≤ jacoReach (u + 3) := by
  have h := jacoReach_add_two_ge hu
  change jacoReach u + 4 ≤ jacoReach ((u + 2) + 1)
  rcases jacoReach_succ_eq_or_eq (j := u + 2) (by omega) with hs | hs <;> omega

/-- Over any three consecutive steps from `1 ≤ u`, `jacoInDegree` increases by at least `1`. -/
theorem succ_le_jacoInDegree_add_three {u : ℕ} (hu : 1 ≤ u) :
    jacoInDegree u + 1 ≤ jacoInDegree (u + 3) := by
  by_cases hu4 : u < 4
  · rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl <;> simp
  · obtain ⟨i, hi1, _, hi_lt, hcases⟩ := exists_jacoReach_eq_or_eq_succ (by omega : 3 ≤ u)
    rcases hcases with heq | heq
    · rcases jacoReach_succ_eq_or_eq (j := i + 1) (by omega) with hs | hs
      · have hr3 : jacoReach (i + 1) + 3 ≤ jacoReach ((i + 2) + 1) :=
          jacoReach_add_two_ge (u := i + 1) (by omega)
        have hs' : jacoReach (i + 2) = jacoReach (i + 1) + 1 := hs
        have hstep3 : jacoInDegree (u + 3) = jacoInDegree (u + 2) + 1 :=
          jacoInDegree_succ_of_lt_jacoReach (i := i + 2) (by omega) (by omega) (by omega)
        have hm : jacoInDegree u ≤ jacoInDegree (u + 2) := monotone_jacoInDegree (by omega)
        omega
      · have hstep2 : jacoInDegree (u + 2) = jacoInDegree (u + 1) + 1 :=
          jacoInDegree_succ_of_lt_jacoReach (i := i + 1) (by omega) (by omega) (by omega)
        have hm1 : jacoInDegree u ≤ jacoInDegree (u + 1) := monotone_jacoInDegree (by omega)
        have hm2 : jacoInDegree (u + 2) ≤ jacoInDegree (u + 3) := monotone_jacoInDegree (by omega)
        omega
    · have hstep1 : jacoInDegree (u + 1) = jacoInDegree u + 1 :=
        jacoInDegree_succ_of_lt_jacoReach hi1 hi_lt (by omega)
      have hm : jacoInDegree (u + 1) ≤ jacoInDegree (u + 3) := monotone_jacoInDegree (by omega)
      omega

/-- Over any three consecutive steps from `1 ≤ u`, the infinite Jaco out-degree
`u - jacoInDegree u` increases by at most `2`. -/
theorem sub_jacoInDegree_add_three_le {u : ℕ} (hu : 1 ≤ u) :
    (u + 3) - jacoInDegree (u + 3) ≤ (u - jacoInDegree u) + 2 := by
  have hlt := jacoInDegree_lt hu
  have hge := succ_le_jacoInDegree_add_three hu
  omega

/-- The 1-based Jaco domination predecessor
$n - d^-(v_n) - d^-(v_{n - d^-(v_n)}) - 1$, giving the prefix order in the recursive formula for
the domination number of $J_n(1)$. -/
def jacoDomPrev (n : ℕ) : ℕ :=
  let ℓ := n - jacoInDegree n
  ℓ - jacoInDegree ℓ - 1

/-- Definitional unfolding of `jacoDomPrev`. -/
lemma jacoDomPrev_def (n : ℕ) :
    jacoDomPrev n = (n - jacoInDegree n) - jacoInDegree (n - jacoInDegree n) - 1 := by rfl

/-- `jacoDomPrev` vanishes at `0`. -/
@[simp, grind =] theorem jacoDomPrev_zero : jacoDomPrev 0 = 0 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `1` is `0`. -/
@[simp, grind =] theorem jacoDomPrev_one : jacoDomPrev 1 = 0 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `2` is `0`. -/
@[simp, grind =] theorem jacoDomPrev_two : jacoDomPrev 2 = 0 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `3` is `0`. -/
@[simp, grind =] theorem jacoDomPrev_three : jacoDomPrev 3 = 0 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `4` is `1`. -/
@[simp] theorem jacoDomPrev_four : jacoDomPrev 4 = 1 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `5` is `1`. -/
@[simp] theorem jacoDomPrev_five : jacoDomPrev 5 = 1 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `6` is `2`. -/
@[simp] theorem jacoDomPrev_six : jacoDomPrev 6 = 2 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `7` is `2`. -/
@[simp] theorem jacoDomPrev_seven : jacoDomPrev 7 = 2 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `8` is `2`. -/
@[simp] theorem jacoDomPrev_eight : jacoDomPrev 8 = 2 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `9` is `3`. -/
@[simp] theorem jacoDomPrev_nine : jacoDomPrev 9 = 3 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `10` is `3`. -/
@[simp] theorem jacoDomPrev_ten : jacoDomPrev 10 = 3 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `11` is `3`. -/
@[simp] theorem jacoDomPrev_eleven : jacoDomPrev 11 = 3 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `12` is `4`. -/
@[simp] theorem jacoDomPrev_twelve : jacoDomPrev 12 = 4 := by simp [jacoDomPrev_def]
/-- The Jaco domination predecessor of `13` is `4`. -/
@[simp] theorem jacoDomPrev_thirteen : jacoDomPrev 13 = 4 := by simp [jacoDomPrev_def]

/-- For every `1 ≤ n`, `jacoDomPrev n` is strictly smaller than `n`. -/
theorem jacoDomPrev_lt {n : ℕ} (hn : 1 ≤ n) : jacoDomPrev n < n := by
  rw [jacoDomPrev_def]; omega

/-- `jacoDomPrev` is monotone on `ℕ`. -/
theorem monotone_jacoDomPrev : Monotone jacoDomPrev := by
  intro a b hab
  rw [jacoDomPrev_def, jacoDomPrev_def]
  have h1 : a - jacoInDegree a ≤ b - jacoInDegree b := monotone_sub_jacoInDegree hab
  have h2 : (a - jacoInDegree a) - jacoInDegree (a - jacoInDegree a) ≤
      (b - jacoInDegree b) - jacoInDegree (b - jacoInDegree b) :=
    monotone_sub_jacoInDegree h1
  omega

/-! ### 2. Domination Monotonicity and Recurrence for $J_n(1)$ -/

/-- Closed-neighborhood membership in `jacoGraph n` expressed directly via `jacoInDegree` and
`jacoReach`. -/
theorem mem_closedNeighborSet_jacoGraph_iff_nat {n : ℕ} {x y : Fin n} :
    y ∈ (jacoGraph n).closedNeighborSet x ↔
      (x.val + 1) - jacoInDegree (x.val + 1) ≤ y.val + 1 ∧
        y.val + 1 ≤ jacoReach (x.val + 1) := by
  rw [mem_closedNeighborSet_jacoGraph_iff, inDegree_jacoDigraph, ← jacoReach_def]
  omega

private lemma isDominatingSet_iff_forall_exists_mem_closedNeighborSet {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    G.IsDominatingSet S ↔ ∀ y : V, ∃ x ∈ S, y ∈ G.closedNeighborSet x := by
  rw [G.isDominatingSet_iff_setClosedNeighborSet_eq_univ,
    G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.eq_univ_iff_forall]
  simp

private lemma dominationNumber_jacoGraph_le_card_of_forall_lt {m n : ℕ} (hmn : m ≤ n)
    {T : Finset (Fin n)}
    (hdom : ∀ y : Fin n, y.val < m → ∃ x ∈ T, y ∈ (jacoGraph n).closedNeighborSet x) :
    (jacoGraph m).dominationNumber ≤ T.card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let clamp : Fin n → Fin m := fun x ↦ ⟨min x.val (m - 1), by omega⟩
    have hclamp_dom :
        (jacoGraph m).IsDominatingSet ((T.image clamp : Finset (Fin m)) : Set _) := by
      rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
      intro y
      obtain ⟨x, hxT, hyx⟩ := hdom ⟨y.val, by omega⟩ y.isLt
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hyx
      refine ⟨clamp x, Finset.mem_coe.mpr (Finset.mem_image_of_mem clamp hxT), ?_⟩
      rw [mem_closedNeighborSet_jacoGraph_iff_nat]
      by_cases hxm : x.val < m
      · have hval : (clamp x).val = x.val := min_eq_left (by omega)
        rw [hval]; exact hyx
      · have hval : (clamp x).val + 1 = m := by dsimp [clamp]; omega
        rw [hval]
        refine ⟨(monotone_sub_jacoInDegree (by omega : m ≤ x.val + 1)).trans hyx.1, ?_⟩
        have hr := succ_le_jacoReach (i := m) hm
        omega
    exact ((jacoGraph m).dominationNumber_le_of_isDominatingSet hclamp_dom).trans
      Finset.card_image_le

/-- The domination number of `jacoGraph n` is monotone in `n`. -/
theorem monotone_dominationNumber_jacoGraph :
    Monotone (fun n ↦ (jacoGraph n).dominationNumber) := by
  intro m n hmn
  dsimp only
  obtain ⟨S, hS, hcard⟩ := (jacoGraph n).exists_isDominatingSet_card_eq_dominationNumber
  rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet] at hS
  rw [← hcard]
  exact dominationNumber_jacoGraph_le_card_of_forall_lt hmn fun y _ ↦ hS y

/-- The empty Jaco graph `jacoGraph 0` has domination number `0`. -/
theorem dominationNumber_jacoGraph_zero : (jacoGraph 0).dominationNumber = 0 :=
  (jacoGraph 0).dominationNumber_of_isEmpty

/-- Recursive formula for the domination number of $J_n(1)$ (`1 ≤ n`) in terms of `jacoDomPrev`:
$\gamma(J_n(1)) = \gamma(J_{\mathrm{jacoDomPrev}(n)}(1)) + 1$. -/
theorem dominationNumber_jacoGraph_eq_add_one {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).dominationNumber = (jacoGraph (jacoDomPrev n)).dominationNumber + 1 := by
  set ℓ := n - jacoInDegree n
  set p := jacoDomPrev n
  have hdeg_n : jacoInDegree n < n := jacoInDegree_lt hn
  have hℓ1 : 1 ≤ ℓ := by omega
  have hdeg_ℓ : jacoInDegree ℓ < ℓ := jacoInDegree_lt hℓ1
  have hp_def : p = ℓ - jacoInDegree ℓ - 1 := jacoDomPrev_def n
  have hp_eq : p + 1 = ℓ - jacoInDegree ℓ := by omega
  have hp_lt : p < n := jacoDomPrev_lt hn
  refine le_antisymm ?_ ?_
  · obtain ⟨S₀, hS₀, hcard₀⟩ := (jacoGraph p).exists_isDominatingSet_card_eq_dominationNumber
    rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet] at hS₀
    let emb : Fin p ↪ Fin n :=
      ⟨fun u ↦ ⟨u.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let vℓ : Fin n := ⟨ℓ - 1, by omega⟩
    let S : Finset (Fin n) := insert vℓ (S₀.map emb)
    have hn_reach : n ≤ jacoReach ℓ := by
      rcases eq_or_lt_of_le (show ℓ ≤ n by omega) with heq | hlt
      · rw [heq]; exact (Nat.lt_succ_self n).le.trans (succ_le_jacoReach hn)
      · exact (le_jacoReach_iff_sub_jacoInDegree_le hℓ1 hlt).mpr le_rfl
    have hS_dom : (jacoGraph n).IsDominatingSet (S : Set (Fin n)) := by
      rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
      intro y
      by_cases hyp : y.val < p
      · obtain ⟨u, huS₀, hyu⟩ := hS₀ ⟨y.val, hyp⟩
        rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hyu
        refine ⟨emb u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb
          (Finset.mem_coe.mp huS₀))), ?_⟩
        rw [mem_closedNeighborSet_jacoGraph_iff_nat]
        exact hyu
      · refine ⟨vℓ, Finset.mem_coe.mpr (Finset.mem_insert_self vℓ _), ?_⟩
        rw [mem_closedNeighborSet_jacoGraph_iff_nat]
        have hvℓ : vℓ.val + 1 = ℓ := by dsimp [vℓ]; omega
        rw [hvℓ]
        exact ⟨by omega, (show y.val + 1 ≤ n by omega).trans hn_reach⟩
    calc
      (jacoGraph n).dominationNumber ≤ S.card :=
        (jacoGraph n).dominationNumber_le_of_isDominatingSet hS_dom
      _ ≤ (S₀.map emb).card + 1 := Finset.card_insert_le _ _
      _ = (jacoGraph p).dominationNumber + 1 := by rw [Finset.card_map, hcard₀]
  · obtain ⟨S, hS, hcard⟩ := (jacoGraph n).exists_isDominatingSet_card_eq_dominationNumber
    rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet] at hS
    obtain ⟨w, hwS_coe, hlast⟩ := hS ⟨n - 1, by omega⟩
    have hwS : w ∈ S := Finset.mem_coe.mp hwS_coe
    rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hlast
    have hw_reach : n ≤ jacoReach (w.val + 1) := by dsimp at hlast; omega
    have hℓ_le_w : ℓ ≤ w.val + 1 := by
      rcases eq_or_lt_of_le (show w.val + 1 ≤ n by omega) with heq | hlt
      · omega
      · exact (le_jacoReach_iff_sub_jacoInDegree_le (by omega) hlt).mp hw_reach
    have herase_dom : ∀ y : Fin n, y.val < p →
        ∃ x ∈ S.erase w, y ∈ (jacoGraph n).closedNeighborSet x := by
      intro y hyp
      obtain ⟨x, hxS_coe, hyx⟩ := hS y
      refine ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_coe.mp hxS_coe⟩, hyx⟩
      rintro rfl
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hyx
      have hsub : ℓ - jacoInDegree ℓ ≤ (x.val + 1) - jacoInDegree (x.val + 1) :=
        monotone_sub_jacoInDegree hℓ_le_w
      omega
    have hle := dominationNumber_jacoGraph_le_card_of_forall_lt hp_lt.le herase_dom
    have hcard_erase : (S.erase w).card + 1 = S.card := Finset.card_erase_add_one hwS
    omega

/-- Explicit digraph in-degree recurrence for the domination number of $J_n(1)$ (`1 ≤ n`):
with $v_n = \langle n - 1, \_\rangle$ and $\ell = n - d^-(v_n)$,
$\gamma(J_n(1)) = \gamma(J_{\ell - d^-(v_\ell) - 1}(1)) + 1$. -/
theorem dominationNumber_jacoGraph_recurrence {n : ℕ} (hn : 1 ≤ n) :
    let vn : Fin n := ⟨n - 1, by omega⟩
    let ℓ : ℕ := n - (jacoDigraph n).inDegree vn
    let vℓ : Fin n := ⟨ℓ - 1, by omega⟩
    (jacoGraph n).dominationNumber =
      (jacoGraph (ℓ - (jacoDigraph n).inDegree vℓ - 1)).dominationNumber + 1 := by
  dsimp only
  have hd : (jacoDigraph n).inDegree ⟨n - 1, by omega⟩ = jacoInDegree n := by
    rw [inDegree_jacoDigraph]; dsimp; congr 1; omega
  have hlt : jacoInDegree n < n := jacoInDegree_lt hn
  have hd2 : (jacoDigraph n).inDegree
      ⟨n - (jacoDigraph n).inDegree ⟨n - 1, by omega⟩ - 1, by omega⟩ =
      jacoInDegree (n - jacoInDegree n) := by
    rw [inDegree_jacoDigraph]; dsimp; rw [hd]; congr 1; omega
  rw [dominationNumber_jacoGraph_eq_add_one hn, jacoDomPrev_def, hd2, hd]

/-- Mixed digraph / 1-based Jaco in-degree recurrence for the domination number of $J_n(1)$
(`1 ≤ n`). -/
theorem dominationNumber_jacoGraph_recurrence_jacoInDegree {n : ℕ} (hn : 1 ≤ n) :
    let vn : Fin n := ⟨n - 1, by omega⟩
    let dn : ℕ := (jacoDigraph n).inDegree vn
    (jacoGraph n).dominationNumber =
      (jacoGraph (n - dn - jacoInDegree (n - dn) - 1)).dominationNumber + 1 := by
  dsimp only
  have hd : (jacoDigraph n).inDegree ⟨n - 1, by omega⟩ = jacoInDegree n := by
    rw [inDegree_jacoDigraph]; dsimp; congr 1; omega
  rw [dominationNumber_jacoGraph_eq_add_one hn, jacoDomPrev_def, hd]

/-! ### 3. Small-$n$ Domination Numbers and Prefix-Deletion Bounds -/

/-- Vertex $v_1$ (`⟨0, _⟩`) dominates `jacoGraph n` for `1 ≤ n ≤ 2`. -/
theorem isDominatingSet_jacoGraph_zero {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    (jacoGraph n).IsDominatingSet ({⟨0, by omega⟩} : Set (Fin n)) := by
  rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
  intro y
  refine ⟨⟨0, by omega⟩, Set.mem_singleton _, ?_⟩
  rw [mem_closedNeighborSet_jacoGraph_iff_nat]
  simp; omega

/-- Vertex $v_2$ (`1`) dominates `jacoGraph 3`. -/
theorem isDominatingSet_jacoGraph_one :
    (jacoGraph 3).IsDominatingSet ({1} : Set (Fin 3)) := by
  rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
  intro y
  refine ⟨1, Set.mem_singleton _, ?_⟩
  rw [mem_closedNeighborSet_jacoGraph_iff_nat]
  change (1 + 1) - jacoInDegree (1 + 1) ≤ y.val + 1 ∧ y.val + 1 ≤ jacoReach (1 + 1)
  simp only [Nat.reduceAdd, jacoInDegree_two, Nat.reduceSub, jacoReach_two]
  omega

/-- The domination number of `jacoGraph 1` is `1`. -/
@[simp] theorem dominationNumber_jacoGraph_one : (jacoGraph 1).dominationNumber = 1 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide)]; simp

/-- The domination number of `jacoGraph 2` is `1`. -/
@[simp] theorem dominationNumber_jacoGraph_two : (jacoGraph 2).dominationNumber = 1 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide)]; simp

/-- The domination number of `jacoGraph 3` is `1`. -/
@[simp] theorem dominationNumber_jacoGraph_three : (jacoGraph 3).dominationNumber = 1 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide)]; simp

/-- The domination number of `jacoGraph 4` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_four : (jacoGraph 4).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_four]; simp

/-- The domination number of `jacoGraph 5` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_five : (jacoGraph 5).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_five]; simp

/-- The domination number of `jacoGraph 6` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_six : (jacoGraph 6).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_six]; simp

/-- The domination number of `jacoGraph 7` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_seven : (jacoGraph 7).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_seven]; simp

/-- The domination number of `jacoGraph 8` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_eight : (jacoGraph 8).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_eight]; simp

/-- The domination number of `jacoGraph 9` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_nine : (jacoGraph 9).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_nine]; simp

/-- The domination number of `jacoGraph 10` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_ten : (jacoGraph 10).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_ten]; simp

/-- The domination number of `jacoGraph 11` is `2`. -/
@[simp] theorem dominationNumber_jacoGraph_eleven : (jacoGraph 11).dominationNumber = 2 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_eleven]; simp

/-- The domination number of `jacoGraph 12` is `3`. -/
@[simp] theorem dominationNumber_jacoGraph_twelve : (jacoGraph 12).dominationNumber = 3 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_twelve]; simp

/-- The domination number of `jacoGraph 13` is `3`. -/
@[simp] theorem dominationNumber_jacoGraph_thirteen : (jacoGraph 13).dominationNumber = 3 := by
  rw [dominationNumber_jacoGraph_eq_add_one (by decide), jacoDomPrev_thirteen]; simp

/-- For `4 ≤ n`, `jacoGraph n` has domination number at least `2`. -/
theorem two_le_dominationNumber_jacoGraph {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ (jacoGraph n).dominationNumber := by
  rw [← dominationNumber_jacoGraph_four]
  exact monotone_dominationNumber_jacoGraph hn

/-- For `12 ≤ n`, `jacoGraph n` has domination number at least `3`. -/
theorem three_le_dominationNumber_jacoGraph {n : ℕ} (hn : 12 ≤ n) :
    3 ≤ (jacoGraph n).dominationNumber := by
  rw [← dominationNumber_jacoGraph_twelve]
  exact monotone_dominationNumber_jacoGraph hn

/-- `jacoGraph n` has domination number `1` if and only if `n ∈ {1, 2, 3}`. -/
theorem dominationNumber_jacoGraph_eq_one_iff {n : ℕ} :
    (jacoGraph n).dominationNumber = 1 ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hn4 : 4 ≤ n
    · have := two_le_dominationNumber_jacoGraph hn4; omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp at h ⊢
  · rintro (rfl | rfl | rfl) <;> simp

private lemma mem_closedNeighborSet_induce_jacoGraph_iff {n : ℕ} {P : Fin n → Prop}
    {x y : {z : Fin n // P z}} :
    y ∈ ((jacoGraph n).induce {z : Fin n | P z}).closedNeighborSet x ↔
      (x.1.val + 1) - jacoInDegree (x.1.val + 1) ≤ y.1.val + 1 ∧
        y.1.val + 1 ≤ jacoReach (x.1.val + 1) := by
  rw [mem_closedNeighborSet, SimpleGraph.induce_adj, ← mem_closedNeighborSet_jacoGraph_iff_nat,
    mem_closedNeighborSet, Subtype.ext_iff]

/-- Deleting the first three vertices $v_1, v_2, v_3$ of `jacoGraph n` yields an induced subgraph
whose domination number is at most `(jacoGraph (n - 3)).dominationNumber`. -/
theorem dominationNumber_induce_three_le_jacoGraph_le (n : ℕ) :
    ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber ≤
      (jacoGraph (n - 3)).dominationNumber := by
  by_cases hn : n ≤ 3
  · have hEmpty : IsEmpty {x : Fin n // 3 ≤ x.val} := ⟨fun x ↦ by have := x.2; omega⟩
    rw [((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber_of_isEmpty,
      show n - 3 = 0 from by omega, dominationNumber_jacoGraph_zero]
  · obtain ⟨S, hS, hcard⟩ := (jacoGraph (n - 3)).exists_isDominatingSet_card_eq_dominationNumber
    rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet] at hS
    let φ : Fin (n - 3) ↪ {x : Fin n // 3 ≤ x.val} :=
      ⟨fun u ↦ ⟨⟨u.val + 3, by omega⟩, by dsimp; omega⟩,
        fun a b h ↦ Fin.ext (by have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega)⟩
    have hdom : ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).IsDominatingSet
        ((S.map φ : Finset _) : Set _) := by
      rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
      intro y
      obtain ⟨u, huS, hyu⟩ := hS ⟨y.1.val - 3, by have := y.2; omega⟩
      rw [mem_closedNeighborSet_jacoGraph_iff_nat] at hyu
      refine ⟨φ u, Finset.mem_coe.mpr (Finset.mem_map_of_mem φ (Finset.mem_coe.mp huS)),
        mem_closedNeighborSet_induce_jacoGraph_iff.mpr ?_⟩
      have hsub := sub_jacoInDegree_add_three_le (u := u.val + 1) (by omega)
      have hr := jacoReach_add_le (i := u.val + 1) (k := 3) (by omega)
      have hy3 : 3 ≤ y.1.val := y.2
      have hφ_val : (φ u).1.val + 1 = (u.val + 1) + 3 := by
        change (u.val + 3) + 1 = (u.val + 1) + 3; omega
      have hyu' : (u.val + 1) - jacoInDegree (u.val + 1) ≤ y.1.val - 3 + 1 ∧
          y.1.val - 3 + 1 ≤ jacoReach (u.val + 1) := hyu
      rw [hφ_val]; omega
    calc
      ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber ≤ (S.map φ).card :=
        dominationNumber_le_of_isDominatingSet hdom
      _ = (jacoGraph (n - 3)).dominationNumber := by rw [Finset.card_map, hcard]

private lemma dominationNumber_induce_three_le_one_of_witness {n k : ℕ} (hk3 : 3 ≤ k)
    (hkn : k < n) (hlo : (k + 1) - jacoInDegree (k + 1) ≤ 4) (hhi : n ≤ jacoReach (k + 1)) :
    ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber ≤ 1 := by
  let w : {x : Fin n // 3 ≤ x.val} := ⟨⟨k, hkn⟩, hk3⟩
  have hdom : ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).IsDominatingSet ({w} : Set _) := by
    rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
    intro y
    have hy : 3 ≤ y.1.val := y.2
    have hw_val : w.1.val = k := rfl
    refine ⟨w, Set.mem_singleton w, mem_closedNeighborSet_induce_jacoGraph_iff.mpr ?_⟩
    rw [hw_val]
    exact ⟨by omega, by omega⟩
  simpa using dominationNumber_le_of_isDominatingSet (S := {w}) (by simpa using hdom)

/-- Deleting the first three vertices $v_1, v_2, v_3$ of `jacoGraph n` (`4 ≤ n`) strictly
decreases the domination number. -/
theorem dominationNumber_induce_three_le_jacoGraph_lt {n : ℕ} (hn : 4 ≤ n) :
    ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber <
      (jacoGraph n).dominationNumber := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn7 : n ≤ 7
    · exact lt_of_le_of_lt
        (dominationNumber_induce_three_le_one_of_witness (k := 3) le_rfl (by omega)
          (by simp) (by simp; omega))
        (two_le_dominationNumber_jacoGraph hn)
    · by_cases hn11 : n ≤ 11
      · exact lt_of_le_of_lt
          (dominationNumber_induce_three_le_one_of_witness (k := 6) (by decide) (by omega)
            (by simp) (by simp; omega))
          (two_le_dominationNumber_jacoGraph hn)
      · set p := jacoDomPrev n
        set ℓ := n - jacoInDegree n
        have hp_lt : p < n := jacoDomPrev_lt (by omega)
        have hp_ge : 4 ≤ p := by
          have hm := monotone_jacoDomPrev (show 12 ≤ n by omega)
          rwa [jacoDomPrev_twelve] at hm
        have hℓ_ge : 8 ≤ ℓ := by
          have hm : 12 - jacoInDegree 12 ≤ ℓ :=
            monotone_sub_jacoInDegree (show 12 ≤ n by omega)
          simp only [jacoInDegree_twelve] at hm
          omega
        have hdeg_ℓ : jacoInDegree ℓ < ℓ := jacoInDegree_lt (by omega)
        have hp_def : p = ℓ - jacoInDegree ℓ - 1 := jacoDomPrev_def n
        have hp_eq : p + 1 = ℓ - jacoInDegree ℓ := by omega
        have hn_reach : n ≤ jacoReach ℓ := by
          rcases eq_or_lt_of_le (show ℓ ≤ n by omega) with heq | hlt
          · rw [heq]; exact (Nat.lt_succ_self n).le.trans (succ_le_jacoReach (by omega))
          · exact (le_jacoReach_iff_sub_jacoInDegree_le (by omega) hlt).mpr le_rfl
        have hih := ih p hp_lt hp_ge
        obtain ⟨S₀, hS₀, hcard₀⟩ :=
          ((jacoGraph p).induce
            {x : Fin p | 3 ≤ x.val}).exists_isDominatingSet_card_eq_dominationNumber
        rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet] at hS₀
        let emb : {x : Fin p // 3 ≤ x.val} ↪ {x : Fin n // 3 ≤ x.val} :=
          ⟨fun u ↦ ⟨⟨u.1.val, by omega⟩, u.2⟩,
            fun _ _ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg (fun z ↦ z.1.val) h))⟩
        let w : {x : Fin n // 3 ≤ x.val} := ⟨⟨ℓ - 1, by omega⟩, by dsimp; omega⟩
        let S : Finset {x : Fin n // 3 ≤ x.val} := insert w (S₀.map emb)
        have hS_dom :
            ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).IsDominatingSet (S : Set _) := by
          rw [isDominatingSet_iff_forall_exists_mem_closedNeighborSet]
          intro y
          by_cases hyp : y.1.val < p
          · obtain ⟨u, huS₀, hyu⟩ := hS₀ ⟨⟨y.1.val, hyp⟩, y.2⟩
            rw [mem_closedNeighborSet_induce_jacoGraph_iff] at hyu
            refine ⟨emb u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_map_of_mem emb (Finset.mem_coe.mp huS₀))), ?_⟩
            exact mem_closedNeighborSet_induce_jacoGraph_iff.mpr hyu
          · refine ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w _), ?_⟩
            rw [mem_closedNeighborSet_induce_jacoGraph_iff]
            have hw_val : w.1.val + 1 = ℓ := by dsimp [w]; omega
            rw [hw_val]
            exact ⟨by omega, (show y.1.val + 1 ≤ n by omega).trans hn_reach⟩
        have hle_card : ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber ≤
            S₀.card + 1 := by
          calc
            ((jacoGraph n).induce {x : Fin n | 3 ≤ x.val}).dominationNumber ≤ S.card :=
              dominationNumber_le_of_isDominatingSet hS_dom
            _ ≤ (S₀.map emb).card + 1 := Finset.card_insert_le _ _
            _ = S₀.card + 1 := by rw [Finset.card_map]
        have hrec : (jacoGraph n).dominationNumber = (jacoGraph p).dominationNumber + 1 :=
          dominationNumber_jacoGraph_eq_add_one (by omega)
        omega

end Papers.arxiv_1410_8328
