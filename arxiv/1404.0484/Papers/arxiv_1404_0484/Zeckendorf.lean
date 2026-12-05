module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Paul Fisher, Bettina Wilkens,
   Mokhwetha Mabula, Vivian Mukungunugwa, "Characteristics of Finite Jaco Graphs, $J_n(1), n \in
   \Bbb N$", arXiv:1404.0484 (v1), https://arxiv.org/abs/1404.0484. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_0484.Defs
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Late Section 2 and Section 3: Beatty Degree Formulas, Arc Contiguity, and Zeckendorf Theory

This module formalizes the second half of Section 2 (lines 199–252) and all of Section 3
(lines 253–288) of Kok, Fisher, Wilkens, Mabula, and Mukungunugwa, *Characteristics of Finite Jaco
Graphs, $J_n(1), n \in \mathbb{N}$* (`arXiv:1404.0484v1`), under standard Lean axioms.

We establish the golden-ratio Beatty closed forms for `jacoInfOutDegree`, `jacoReach`, and
`jacoMaxDegree`; refute the paper's conjectured subadditivity dichotomy on both branches while
proving the sharp universal three-value theorem; prove the unique-Jaconian structural identities,
outgoing/incoming arc contiguity, prime Jaconian characterization, Hope out-degree ladder, and
linear arithmetic bound for $n = 7 + 3k$; prove Bettina's Zeckendorf out-degree theorem and its
exact equivalence with the Carlitz–Knuth Fibonacci successor shift `Nat.fibSuccShift`; prove the
Fibonacci Jaco graph identities unconditionally alongside the sharp repair at $(h, l) = (5, 5)$;
and resolve the `n = 5k` maximum-degree partition problem via Beatty intervals.

## Main declarations

- `Papers.«arxiv-1404.0484».jacoInfOutDegree_eq_floor_div_goldenRatio`,
  `Papers.«arxiv-1404.0484».jacoReach_eq_floor_mul_goldenRatio_sub_one`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_eq_floor_div_goldenRatio_sub_one`:
  closed-form Beatty characterizations of $d^+(v_n)$, reach, and $\Delta(J_n(1))$.
- `Papers.«arxiv-1404.0484».ConjecturedMaxDegreeAddFormula`,
  `Papers.«arxiv-1404.0484».not_conjecturedMaxDegreeAddFormula`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_add_bounds`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_add_mem_three`:
  statement and refutation of the conjectured additive formula on both branches, together with the
  sharp universal three-value theorem $\Delta(J_{n+m}(1)) - (\Delta(J_n(1)) + \Delta(J_m(1))) \in
  \{-1, 0, 1\}$.
- `Papers.«arxiv-1404.0484».adj_last_of_jaconianSet_eq_singleton`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton`,
  `Papers.«arxiv-1404.0484».exists_jacoMaxDegree_add_jacoDegree_last_eq_and_card_gt_one`,
  `Papers.«arxiv-1404.0484».adj_jacoGraph_of_adj_of_lt_of_lt`,
  `Papers.«arxiv-1404.0484».adj_jacoGraph_of_lt_of_lt_of_adj`,
  `Papers.«arxiv-1404.0484».primeJaconian_eq_iff_jacoDegree_eq_and_forall_gt_le`,
  `Papers.«arxiv-1404.0484».outDegree_jacoGraph_eq_sub_of_jacoMaxDegree_lt`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_le_sub_of_eq_seven_add_three_mul`:
  late Section 2 structural theorems, contiguity properties, and Hope out-degree ladder.
- `Papers.«arxiv-1404.0484».jacoInfOutDegree_eq_sum_zeckendorf_fib_pred`,
  `Papers.«arxiv-1404.0484».jacoReach_eq_fibSuccShift`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_fib`,
  `Papers.«arxiv-1404.0484».jaconianSet_fib`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_fib_add_fib`,
  `Papers.«arxiv-1404.0484».jaconianSet_fib_add_fib_of_not_five_five`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_five_mul_P0`,
  `Papers.«arxiv-1404.0484».jacoMaxDegree_five_mul_P1`:
  Bettina's Zeckendorf theorem, Fibonacci Jaco graph formulas, and the `n = 5k` Beatty partition.

## Source correspondence

- Conjectured Theorem 2.10 & Open Problem 3 (lines 199–208, 287):
  `ConjecturedMaxDegreeAddFormula`, `not_conjecturedMaxDegreeAddFormula`,
  `counterexample_conjecturedMaxDegreeAddFormula_branch_one`,
  `counterexample_conjecturedMaxDegreeAddFormula_branch_two`,
  `jacoMaxDegree_add_bounds`, `jacoMaxDegree_add_mem_three`.
- Theorem 2.11 & Note (lines 209–221):
  `adj_last_of_jaconianSet_eq_singleton`,
  `jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton`,
  `adj_last_and_jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton`,
  `not_adj_last_and_sum_ne_one_at_one`,
  `exists_jacoMaxDegree_add_jacoDegree_last_eq_and_card_gt_one`.
- Theorem 2.12 (lines 222–228):
  `adj_jacoGraph_of_adj_of_lt_of_lt`, `adj_jacoGraph_sub_one_of_adj`,
  `not_adj_jacoGraph_sub_one_at_two`, `adj_jacoGraph_of_lt_of_lt_of_adj`.
- Lemma 2.13 (lines 229–235):
  `primeJaconian_eq_iff_jacoDegree_eq_and_forall_gt_le`, `not_lemma_primeJaconian_at_one`.
- Theorem 2.14 (lines 236–243):
  `outDegree_jacoGraph_eq_sub_of_jacoMaxDegree_lt`, `outDegree_jacoGraph_primeJaconian_add`,
  `outDegree_jacoGraph_last`.
- Theorem 2.15 (lines 244–252):
  `jacoMaxDegree_le_sub_of_eq_seven_add_three_mul`,
  `counterexample_adj_primeJaconian_last_nineteen`,
  `adj_primeJaconian_last_iff_jacoReach_eq`, `adj_max_jaconianSet_last`.
- Theorem 3.1 (lines 254–263):
  `jacoInfOutDegree_eq_sum_zeckendorf_fib_pred`,
  `jacoInfOutDegree_eq_sum_fib_pred_of_isZeckendorfRep`, `jacoReach_eq_fibSuccShift`.
- Proposition 3.2 (lines 264–284):
  `jacoMaxDegree_fib`, `jaconianSet_fib`, `jacoMaxDegree_fib_add_fib`,
  `counterexample_jaconianSet_fib_add_fib_five_five`,
  `jaconianSet_fib_add_fib_of_not_five_five`, `jaconianSet_fib_add_fib_of_ne`.
- Open Problem 1 (line 285):
  `jacoMaxDegree_five_mul_P0`, `jacoMaxDegree_five_mul_P1`, `jacoMaxDegree_five_mul_eq_iff`.

## Formalization Notes

- Conjectured Theorem 2.10 (lines 199–208) and Open Problem 3 (line 287): the conjectured two-value
  formula for $\Delta(J_{n+m}(1))$ fails on both branches: at $(n, m) = (3, 11)$ both $J_3(1)$ and
  $J_{11}(1)$ have unique Jaconian vertices yet $\Delta(J_{14}(1)) = 8 \neq 2 + 7 = 9$, and at
  $(n, m) = (7, 10)$ neither has a unique Jaconian vertex yet $\Delta(J_{17}(1)) = 10 \neq 4 + 6 +
  1 = 11$. The sharp universal relation is $\Delta(J_{n+m}(1)) - (\Delta(J_n(1)) + \Delta(J_m(1)))
  \in \{-1, 0, 1\}$.
- Theorem 2.11 (lines 209–213) and Lemma 2.13 (lines 229–231) omit $n \ge 2$: for $n = 1$,
  $\mathbb{J}(J_1(1)) = \{v_1\}$ and $v_1$ is prime Jaconian, yet $J_1(1)$ is loopless and
  $d(v_1) = 0 \neq 1$. Both hold unconditionally for all $n \ge 2$.
- Theorem 2.12 Part 1 (lines 222–228) states $m < i < k \le n$ without excluding $i = m + 1$: at
  $i = m + 1$, $(v_m, v_{m+1})$ is an arc while $(v_m, v_m)$ is not because $J_n(1)$ is loopless
  (`not_adj_jacoGraph_sub_one_at_two`). The implication holds unconditionally for $m + 1 < i \le n$
  (`adj_jacoGraph_sub_one_of_adj`).
- Theorem 2.15 (lines 244–247): the second clause claiming that the arc $(v_{\Delta(J_n(1))}, v_n)$
  exists for every $n = 7 + 3k$ fails at $k = 4$ ($n = 19$), where $\Delta(J_{19}(1)) = 11$ has
  reach $18 < 19$. For $n \ge 2$, $(v_{\Delta(J_n(1))}, v_n)$ exists if and only if $n$ lies in the
  range of `jacoReach` (equivalently $\Delta(J_n(1)) + d(v_n) = n$), while for all $n \ge 3$ the
  maximal Jaconian vertex always sends an arc to $v_n$.
- Proposition 3.2(c)–(d) (lines 268–270, 282–283): the paper deduces (c) and (d) from Conjectured
  Theorem 2.10 (which is false and more importantly requires $n \neq m$); moreover (d) is false at
  $n = m = 5$ ($t = f_4 = 3$, $h = l = f_5 = 5$), where $\mathbb{J}(J_{10}(1)) = \{v_6, v_7\} \neq
  \{v_6\}$. We prove (c) unconditionally via Zeckendorf representations and prove (d) for all valid
  parameters except $(h, l) = (5, 5)$.
-/

public section

namespace Papers.arxiv_1404_0484

/-! ### 1. Golden-Ratio Beatty Characterization of Out-Degree, Reach, and Maximum Degree -/

private lemma two_mul_goldenRatio_sub_one_sq :
    (2 * Real.goldenRatio - 1) ^ 2 = 5 := by
  calc (2 * Real.goldenRatio - 1) ^ 2
      = 4 * Real.goldenRatio ^ 2 - 4 * Real.goldenRatio + 1 := by ring
    _ = 4 * (Real.goldenRatio + 1) - 4 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]
    _ = 5 := by ring

private lemma two_mul_goldenRatio_sub_one_pos :
    0 < 2 * Real.goldenRatio - 1 := by
  have h1 := Real.one_lt_goldenRatio
  linarith

private lemma goldenRatio_eq_one_add_inv :
    Real.goldenRatio = 1 + 1 / Real.goldenRatio := by
  have hsq := Real.goldenRatio_sq
  have hne := Real.goldenRatio_ne_zero
  rw [one_add_div hne, eq_div_iff hne]
  linarith

private lemma mul_goldenRatio_ne_nat {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m : ℝ) * Real.goldenRatio ≠ (k : ℝ) := by
  intro heq
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrat : Real.goldenRatio = ((k : ℚ) / (m : ℚ) : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hm0 (by linarith)
  exact Real.goldenRatio_irrational ⟨(k : ℚ) / (m : ℚ), hrat.symm⟩

/-- Exact quadratic decision criterion for `(a : ℝ) * φ < b` on natural numbers. -/
private lemma mul_goldenRatio_lt_nat_iff {a b : ℕ} :
    (a : ℝ) * Real.goldenRatio < (b : ℝ) ↔ a < 2 * b ∧ a ^ 2 + a * b < b ^ 2 := by
  have hpos := two_mul_goldenRatio_sub_one_pos
  have hsq := two_mul_goldenRatio_sub_one_sq
  have hlin : (a : ℝ) * Real.goldenRatio < (b : ℝ) ↔
      (a : ℝ) * (2 * Real.goldenRatio - 1) < 2 * (b : ℝ) - (a : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hlin]
  constructor
  · intro h
    have hnonneg : 0 ≤ (a : ℝ) * (2 * Real.goldenRatio - 1) :=
      mul_nonneg (Nat.cast_nonneg a) hpos.le
    have h2ba : 0 < 2 * (b : ℝ) - (a : ℝ) := lt_of_le_of_lt hnonneg h
    have ha2b : a < 2 * b := by exact_mod_cast (by linarith : (a : ℝ) < 2 * (b : ℝ))
    have hsq_lt : ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2 < (2 * (b : ℝ) - (a : ℝ)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hnonneg, abs_of_pos h2ba]; exact h)
    have h5 : 5 * (a : ℝ) ^ 2 < (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by
      calc 5 * (a : ℝ) ^ 2 = (a : ℝ) ^ 2 * (2 * Real.goldenRatio - 1) ^ 2 := by rw [hsq]; ring
        _ = ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2 := by ring
        _ < (2 * (b : ℝ) - (a : ℝ)) ^ 2 := hsq_lt
    have hpoly : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) < (b : ℝ) ^ 2 := by linarith
    exact ⟨ha2b, by exact_mod_cast hpoly⟩
  · rintro ⟨ha2b, hpoly⟩
    have ha2b' : (a : ℝ) < 2 * (b : ℝ) := by exact_mod_cast ha2b
    have hpoly' : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) < (b : ℝ) ^ 2 := by exact_mod_cast hpoly
    have h5 : ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2 < (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by
      calc ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2
          = (a : ℝ) ^ 2 * (2 * Real.goldenRatio - 1) ^ 2 := by ring
        _ = 5 * (a : ℝ) ^ 2 := by rw [hsq]; ring
        _ < (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by linarith
    by_contra hge
    push Not at hge
    have hnonneg : 0 ≤ 2 * (b : ℝ) - (a : ℝ) := by linarith
    have hsq_le : (2 * (b : ℝ) - (a : ℝ)) ^ 2 ≤ ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hnonneg hge
    linarith

/-- Exact quadratic decision criterion for `(b : ℝ) < a * φ` when `0 < a`. -/
private lemma nat_lt_mul_goldenRatio_iff {a b : ℕ} (ha : 0 < a) :
    (b : ℝ) < (a : ℝ) * Real.goldenRatio ↔ 2 * b ≤ a ∨ b ^ 2 < a ^ 2 + a * b := by
  have hne := mul_goldenRatio_ne_nat ha b
  have hiff : (b : ℝ) < (a : ℝ) * Real.goldenRatio ↔ ¬ ((a : ℝ) * Real.goldenRatio < (b : ℝ)) := by
    constructor
    · intro h hlt; linarith
    · intro hnot
      rcases lt_trichotomy ((a : ℝ) * Real.goldenRatio) (b : ℝ) with hlt | heq | hgt
      · exact (hnot hlt).elim
      · exact (hne heq).elim
      · exact hgt
  rw [hiff, mul_goldenRatio_lt_nat_iff, not_and_or, not_lt, not_lt]
  refine or_congr_right ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
  rcases le_or_gt (2 * b) a with h2b | h2b
  · nlinarith
  · have hpos := two_mul_goldenRatio_sub_one_pos
    have hsq := two_mul_goldenRatio_sub_one_sq
    have hnonneg1 : 0 ≤ (a : ℝ) * (2 * Real.goldenRatio - 1) :=
      mul_nonneg (Nat.cast_nonneg a) hpos.le
    have hnonneg2 : 0 ≤ 2 * (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) < 2 * (b : ℝ) := by exact_mod_cast h2b
      linarith
    have hpoly : (b : ℝ) ^ 2 = (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) := by exact_mod_cast heq
    have hsq_eq : ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2 = (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by
      calc ((a : ℝ) * (2 * Real.goldenRatio - 1)) ^ 2
          = (a : ℝ) ^ 2 * (2 * Real.goldenRatio - 1) ^ 2 := by ring
        _ = 5 * (a : ℝ) ^ 2 := by rw [hsq]; ring
        _ = (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by linarith
    have habs : (a : ℝ) * (2 * Real.goldenRatio - 1) = 2 * (b : ℝ) - (a : ℝ) :=
      (sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq_eq
    exact hne (by linarith)

/-- Clean algebraic characterization of `⌊(b : ℝ) / φ⌋₊ = d` for `0 < d`. -/
private lemma floor_div_goldenRatio_eq_of_pos {b d : ℕ} (hd : 0 < d) :
    ⌊(b : ℝ) / Real.goldenRatio⌋₊ = d ↔
      (d < 2 * b ∧ d ^ 2 + d * b < b ^ 2) ∧
        (2 * b ≤ d + 1 ∨ b ^ 2 < (d + 1) ^ 2 + (d + 1) * b) := by
  have hphi := Real.goldenRatio_pos
  have hnonneg : 0 ≤ (b : ℝ) / Real.goldenRatio := div_nonneg (Nat.cast_nonneg b) hphi.le
  rw [Nat.floor_eq_iff hnonneg, le_div_iff₀ hphi, div_lt_iff₀ hphi]
  have hne : (d : ℝ) * Real.goldenRatio ≠ (b : ℝ) := mul_goldenRatio_ne_nat hd b
  have hle_iff : (d : ℝ) * Real.goldenRatio ≤ (b : ℝ) ↔ (d : ℝ) * Real.goldenRatio < (b : ℝ) :=
    ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
  rw [hle_iff, mul_goldenRatio_lt_nat_iff]
  have hcast : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, nat_lt_mul_goldenRatio_iff (Nat.succ_pos d)]

private lemma floor_mul_goldenRatio_sub_one_eq_add_floor_div (u : ℕ+) :
    ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ - 1 =
      (u : ℕ) + ⌊((u : ℝ) + 1) / Real.goldenRatio⌋₊ := by
  have hphi := goldenRatio_eq_one_add_inv
  have hrew : ((u : ℝ) + 1) * Real.goldenRatio =
      ((u : ℝ) + 1) / Real.goldenRatio + ((u : ℕ) + 1 : ℕ) := by
    push_cast
    calc ((u : ℝ) + 1) * Real.goldenRatio
        = ((u : ℝ) + 1) * (1 + 1 / Real.goldenRatio) := by nth_rw 1 [hphi]
      _ = ((u : ℝ) + 1) / Real.goldenRatio + ((u : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((u : ℝ) + 1) / Real.goldenRatio :=
    div_nonneg (by positivity) Real.goldenRatio_pos.le
  rw [hrew, Nat.floor_add_natCast hnonneg]
  omega

private lemma floor_succ_div_goldenRatio_eq_or_eq_succ (k : ℕ) :
    ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ = ⌊(k : ℝ) / Real.goldenRatio⌋₊ ∨
      ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ = ⌊(k : ℝ) / Real.goldenRatio⌋₊ + 1 := by
  have hphi := Real.goldenRatio_pos
  have h1 := Real.one_lt_goldenRatio
  have hmono : ⌊(k : ℝ) / Real.goldenRatio⌋₊ ≤ ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ :=
    Nat.floor_mono (by rw [div_le_div_iff_of_pos_right hphi]; linarith)
  have hlt : ((k : ℝ) + 1) / Real.goldenRatio < (⌊(k : ℝ) / Real.goldenRatio⌋₊ : ℝ) + 2 := by
    have hfl := Nat.lt_floor_add_one ((k : ℝ) / Real.goldenRatio)
    have hdiv1 : (1 : ℝ) / Real.goldenRatio < 1 := (div_lt_one hphi).mpr h1
    calc ((k : ℝ) + 1) / Real.goldenRatio
        = (k : ℝ) / Real.goldenRatio + 1 / Real.goldenRatio := add_div _ _ _
      _ < ((⌊(k : ℝ) / Real.goldenRatio⌋₊ : ℝ) + 1) + 1 := add_lt_add hfl hdiv1
      _ = (⌊(k : ℝ) / Real.goldenRatio⌋₊ : ℝ) + 2 := by ring
  have hle : ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ < ⌊(k : ℝ) / Real.goldenRatio⌋₊ + 2 := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hnonneg' : 0 ≤ ((k : ℝ) + 1) / Real.goldenRatio := div_nonneg (by positivity) hphi.le
    calc (⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ : ℝ)
        ≤ ((k : ℝ) + 1) / Real.goldenRatio := Nat.floor_le hnonneg'
      _ < (⌊(k : ℝ) / Real.goldenRatio⌋₊ : ℝ) + 2 := hlt
      _ = ((⌊(k : ℝ) / Real.goldenRatio⌋₊ + 2 : ℕ) : ℝ) := by push_cast; ring
  omega

private lemma floor_succ_div_goldenRatio_eq_succ_iff (i : ℕ+) :
    ⌊((i : ℝ) + 2) / Real.goldenRatio⌋₊ = ⌊((i : ℝ) + 1) / Real.goldenRatio⌋₊ + 1 ↔
      ∃ u : ℕ+, u ≤ i ∧ ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ - 1 = (i : ℕ) := by
  have hphi := Real.goldenRatio_pos
  have h1 := Real.one_lt_goldenRatio
  set d := ⌊((i : ℝ) + 1) / Real.goldenRatio⌋₊
  have hnonneg1 : 0 ≤ ((i : ℝ) + 1) / Real.goldenRatio := div_nonneg (by positivity) hphi.le
  have hnonneg2 : 0 ≤ ((i : ℝ) + 2) / Real.goldenRatio := div_nonneg (by positivity) hphi.le
  have hd_le : (d : ℝ) ≤ ((i : ℝ) + 1) / Real.goldenRatio := Nat.floor_le hnonneg1
  have hd_lt : ((i : ℝ) + 1) / Real.goldenRatio < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd_pos : 0 < d := by
    have h1le : (1 : ℝ) ≤ ((i : ℝ) + 1) / Real.goldenRatio := by
      rw [le_div_iff₀ hphi]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr i.2
      have h2 := Real.goldenRatio_lt_two; linarith
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      have : ((i : ℝ) + 1) / Real.goldenRatio < 1 := by simpa [d, h0] using hd_lt
      linarith
  constructor
  · intro hstep
    have hle2 : (d : ℝ) + 1 ≤ ((i : ℝ) + 2) / Real.goldenRatio := by
      rw [← Nat.cast_add_one d, ← hstep]; exact Nat.floor_le hnonneg2
    have hlo : (i : ℝ) + 1 < ((d : ℝ) + 1) * Real.goldenRatio := (div_lt_iff₀ hphi).mp hd_lt
    have hne : ((d : ℝ) + 1) * Real.goldenRatio ≠ (i : ℝ) + 2 := fun heq ↦
      mul_goldenRatio_ne_nat (Nat.succ_pos d) ((i : ℕ) + 2) (by push_cast; exact heq)
    have hhi : ((d : ℝ) + 1) * Real.goldenRatio < (i : ℝ) + 2 :=
      lt_of_le_of_ne ((le_div_iff₀ hphi).mp hle2) hne
    let u : ℕ+ := ⟨d, hd_pos⟩
    have hui : u ≤ i := by
      change d ≤ (i : ℕ); by_contra hgt; push Not at hgt
      have hdi : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hgt
      have hge : ((i : ℝ) + 2) * Real.goldenRatio ≤ ((d : ℝ) + 1) * Real.goldenRatio :=
        mul_le_mul_of_nonneg_right (by linarith) hphi.le
      nlinarith
    have hfl : ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ = (i : ℕ) + 1 := by
      have hu_eq : ((u : ℝ) + 1) = (d : ℝ) + 1 := rfl
      rw [hu_eq, Nat.floor_eq_iff (by positivity)]
      exact ⟨by push_cast; exact hlo.le, by push_cast; linarith⟩
    exact ⟨u, hui, by omega⟩
  · rintro ⟨u, _, hfl⟩
    have hfl_eq : ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ = (i : ℕ) + 1 := by
      have hge1 : 1 ≤ ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ := by
        rw [Nat.one_le_floor_iff]
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr u.2; nlinarith
      omega
    rcases (Nat.floor_eq_iff (by positivity)).mp hfl_eq with ⟨hlo, hhi⟩
    have hne := mul_goldenRatio_ne_nat (Nat.succ_pos (u : ℕ)) ((i : ℕ) + 1)
    have hlo_strict : (i : ℝ) + 1 < ((u : ℝ) + 1) * Real.goldenRatio := by
      push_cast at hlo hne; exact lt_of_le_of_ne' hlo hne
    have hdiv_lo : ((i : ℝ) + 1) / Real.goldenRatio < (u : ℝ) + 1 :=
      (div_lt_iff₀ hphi).mpr hlo_strict
    have hdiv_hi : (u : ℝ) + 1 ≤ ((i : ℝ) + 2) / Real.goldenRatio := by
      rw [le_div_iff₀ hphi]; push_cast at hhi; linarith
    have hd_le_u : d ≤ (u : ℕ) := Nat.lt_succ_iff.mp (Nat.cast_lt.mp
      (by push_cast; exact lt_of_le_of_lt hd_le hdiv_lo : (d : ℝ) < (((u : ℕ) + 1 : ℕ) : ℝ)))
    have hu_lt_fl2 : (u : ℕ) + 1 ≤ ⌊((i : ℝ) + 2) / Real.goldenRatio⌋₊ :=
      (Nat.le_floor_iff hnonneg2).mpr (by push_cast; exact hdiv_hi)
    rcases floor_succ_div_goldenRatio_eq_or_eq_succ ((i : ℕ) + 1) with heq | hsucc
    · have : ⌊((i : ℝ) + 2) / Real.goldenRatio⌋₊ = d := by
        simpa [add_assoc, one_add_one_eq_two] using heq
      omega
    · simpa [add_assoc, one_add_one_eq_two] using hsucc

private lemma jacoInfOutDegree_and_jacoReach_goldenRatio_aux :
    ∀ n : ℕ, ∀ i : ℕ+, (i : ℕ) ≤ n →
      jacoInfOutDegree i = ⌊((i : ℝ) + 1) / Real.goldenRatio⌋₊ ∧
        jacoReach i = ⌊((i : ℝ) + 1) * Real.goldenRatio⌋₊ - 1
  | 0, i, hi => (Nat.not_lt_zero _ (lt_of_lt_of_le i.2 hi)).elim
  | n + 1, i, hi => by
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact jacoInfOutDegree_and_jacoReach_goldenRatio_aux n i (Nat.lt_succ_iff.mp hlt)
    · rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ i) with hi1 | hi2
      · subst hi1
        have hfl : ⌊(((1 : ℕ+) : ℝ) + 1) / Real.goldenRatio⌋₊ = 1 := by
          have h2 : (((1 : ℕ+) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
          rw [h2, floor_div_goldenRatio_eq_of_pos (by decide)]
          decide
        refine ⟨by rw [jacoInfOutDegree_one, hfl], ?_⟩
        rw [floor_mul_goldenRatio_sub_one_eq_add_floor_div 1, hfl, jacoReach_one]
        rfl
      · have hi2' : 2 ≤ (i : ℕ) := PNat.add_one_le_iff.mpr hi2
        let j : ℕ+ := ⟨(i : ℕ) - 1, by omega⟩
        have hj_succ : j + 1 = i := by
          apply PNat.eq
          change ((i : ℕ) - 1) + 1 = (i : ℕ)
          omega
        have hjn : (j : ℕ) ≤ n := by
          change (i : ℕ) - 1 ≤ n
          omega
        have ih_all : ∀ u : ℕ+, u ≤ j →
            jacoInfOutDegree u = ⌊((u : ℝ) + 1) / Real.goldenRatio⌋₊ ∧
              jacoReach u = ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ - 1 :=
          fun u huj ↦ jacoInfOutDegree_and_jacoReach_goldenRatio_aux n u (le_trans huj hjn)
        have ih_j := ih_all j le_rfl
        have hex_iff : (∃ u : ℕ+, jacoReach u = (j : ℕ)) ↔
            (∃ u : ℕ+, u ≤ j ∧ ⌊((u : ℝ) + 1) * Real.goldenRatio⌋₊ - 1 = (j : ℕ)) := by
          constructor
          · rintro ⟨u, hu⟩
            have huj : u ≤ j := le_of_lt (lt_of_jacoReach_eq hu)
            exact ⟨u, huj, (ih_all u huj).2 ▸ hu⟩
          · rintro ⟨u, huj, hu⟩
            exact ⟨u, (ih_all u huj).2.trans hu⟩
        have hj_cast : ((i : ℝ) + 1) = ((j : ℝ) + 2) := by
          rw [← hj_succ]
          push_cast
          ring
        have hout_i : jacoInfOutDegree i = ⌊((i : ℝ) + 1) / Real.goldenRatio⌋₊ := by
          rw [← hj_succ]
          by_cases hex : ∃ u : ℕ+, jacoReach u = (j : ℕ)
          · rw [jacoInfOutDegree_succ_of_exists_jacoReach hex, ih_j.1, hj_succ, hj_cast,
              (floor_succ_div_goldenRatio_eq_succ_iff j).mpr (hex_iff.mp hex)]
          · rw [jacoInfOutDegree_succ_of_not_exists_jacoReach hex, ih_j.1, hj_succ, hj_cast]
            rcases floor_succ_div_goldenRatio_eq_or_eq_succ ((j : ℕ) + 1) with heq' | hsucc'
            · symm
              simpa [add_assoc, one_add_one_eq_two] using heq'
            · exfalso
              apply hex
              apply hex_iff.mpr
              exact (floor_succ_div_goldenRatio_eq_succ_iff j).mp
                (by simpa [add_assoc, one_add_one_eq_two] using hsucc')
        refine ⟨hout_i, ?_⟩
        rw [jacoReach_eq_add_outDegree, hout_i, floor_mul_goldenRatio_sub_one_eq_add_floor_div]

/-- **Golden-ratio Beatty formula for `jacoInfOutDegree`.** For every positive integer `n : ℕ+`,
the out-degree $d^+(v_n)$ in the infinite Jaco graph $J_\infty(1)$ equals
`⌊((n : ℝ) + 1) / Real.goldenRatio⌋₊`. -/
theorem jacoInfOutDegree_eq_floor_div_goldenRatio (n : ℕ+) :
    jacoInfOutDegree n = ⌊((n : ℝ) + 1) / Real.goldenRatio⌋₊ :=
  (jacoInfOutDegree_and_jacoReach_goldenRatio_aux (n : ℕ) n le_rfl).1

/-- **Golden-ratio Beatty formula for `jacoReach`.** For every positive integer `n : ℕ+`, the
reach $2n - d^-(v_n)$ in $J_\infty(1)$ equals `⌊((n : ℝ) + 1) * Real.goldenRatio⌋₊ - 1` (the lower
Wythoff sequence shifted by `-1`). -/
theorem jacoReach_eq_floor_mul_goldenRatio_sub_one (n : ℕ+) :
    jacoReach n = ⌊((n : ℝ) + 1) * Real.goldenRatio⌋₊ - 1 :=
  (jacoInfOutDegree_and_jacoReach_goldenRatio_aux (n : ℕ) n le_rfl).2

/-- **Golden-ratio Beatty formula for `jacoMaxDegree`.** For every positive integer `n : ℕ+`, the
maximum degree $\Delta(J_n(1))$ equals `⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊ - 1`. -/
theorem jacoMaxDegree_eq_floor_div_goldenRatio_sub_one (n : ℕ+) :
    jacoMaxDegree n = ⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊ - 1 := by
  rw [jacoMaxDegree_eq_outDegree_succ_sub_one, jacoInfOutDegree_eq_floor_div_goldenRatio]
  have hcast : (((n + 1 : ℕ+) : ℝ) + 1) = (n : ℝ) + 2 := by
    push_cast
    ring
  rw [hcast]

/-- Exact quadratic criterion for `jacoInfOutDegree n = d`. -/
private lemma jacoInfOutDegree_eq_iff_quad {n : ℕ+} {d : ℕ} (hd : 0 < d) :
    jacoInfOutDegree n = d ↔
      (d < 2 * ((n : ℕ) + 1) ∧ d ^ 2 + d * ((n : ℕ) + 1) < ((n : ℕ) + 1) ^ 2) ∧
        (2 * ((n : ℕ) + 1) ≤ d + 1 ∨
          ((n : ℕ) + 1) ^ 2 < (d + 1) ^ 2 + (d + 1) * ((n : ℕ) + 1)) := by
  rw [jacoInfOutDegree_eq_floor_div_goldenRatio]
  have hcast : ((n : ℝ) + 1) = (((n : ℕ) + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, floor_div_goldenRatio_eq_of_pos hd]

/-- Exact quadratic criterion for `jacoMaxDegree n = d`. -/
private lemma jacoMaxDegree_eq_iff_quad {n : ℕ+} {d : ℕ} :
    jacoMaxDegree n = d ↔
      (d + 1 < 2 * ((n : ℕ) + 2) ∧ (d + 1) ^ 2 + (d + 1) * ((n : ℕ) + 2) < ((n : ℕ) + 2) ^ 2) ∧
        (2 * ((n : ℕ) + 2) ≤ d + 2 ∨
          ((n : ℕ) + 2) ^ 2 < (d + 2) ^ 2 + (d + 2) * ((n : ℕ) + 2)) := by
  have hfl_ge : 1 ≤ ⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ Real.goldenRatio_pos]
    have h2 := Real.goldenRatio_lt_two
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.2
    linarith
  rw [jacoMaxDegree_eq_floor_div_goldenRatio_sub_one]
  have hsub : ⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊ - 1 = d ↔
      ⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊ = d + 1 := by omega
  rw [hsub]
  have hcast : ((n : ℝ) + 2) = (((n : ℕ) + 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, floor_div_goldenRatio_eq_of_pos (Nat.succ_pos d)]

/-! ### 2. Conjectured Theorem 2.10, Refutation on Both Branches, and Universal Three-Value Law -/

/-- Conjectured two-branch additive formula for the maximum degree $\Delta(J_{n+m}(1))$ of finite
Jaco graphs $J_n(1)$ and $J_m(1)$ with $n \ge 3$, $m \ge 3$, and $n \neq m$. -/
def ConjecturedMaxDegreeAddFormula : Prop :=
  ∀ n m : ℕ+, 3 ≤ n → 3 ≤ m → n ≠ m →
    jacoMaxDegree (n + m) =
      if (jaconianSet n).card = 1 ∨ (jaconianSet m).card = 1 then
        jacoMaxDegree n + jacoMaxDegree m
      else
        jacoMaxDegree n + jacoMaxDegree m + 1

/-- Definitional unfolding of `ConjecturedMaxDegreeAddFormula`. -/
theorem conjecturedMaxDegreeAddFormula_def :
    ConjecturedMaxDegreeAddFormula ↔
      ∀ n m : ℕ+, 3 ≤ n → 3 ≤ m → n ≠ m →
        jacoMaxDegree (n + m) =
          if (jaconianSet n).card = 1 ∨ (jaconianSet m).card = 1 then
            jacoMaxDegree n + jacoMaxDegree m
          else
            jacoMaxDegree n + jacoMaxDegree m + 1 :=
  Iff.rfl

private lemma jaconianSet_eq_singleton_of_jacoReach_succ_gt {n k : ℕ+} (hn : 2 ≤ n)
    (hpk : primeJaconian n = k) (hgt : (n : ℕ) + 1 < jacoReach (k + 1)) :
    jaconianSet n = {k} := by
  ext u
  rw [mem_jaconianSet_iff_of_two_le hn, Finset.mem_singleton, hpk,
    ← primeJaconian_eq_jacoMaxDegree hn, hpk]
  have hkn : (k : ℕ) < (n : ℕ) := by
    rw [← hpk]
    exact primeJaconian_lt_of_two_le hn
  refine ⟨?_, fun h ↦ .inl h⟩
  rintro (rfl | ⟨hku, _, hout⟩)
  · rfl
  · exfalso
    have hk1_le : k + 1 ≤ u := PNat.add_one_le_iff.mpr hku
    have hout_le : jacoInfOutDegree (k + 1) ≤ jacoInfOutDegree u :=
      jacoInfOutDegree_mono hk1_le
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe] at hgt
    omega

/-- Explicit evaluation of `jaconianSet 3 = {2}`. -/
theorem jaconianSet_three : jaconianSet 3 = {2} := by
  refine jaconianSet_eq_singleton_of_jacoReach_succ_gt (by decide) primeJaconian_three ?_
  change 3 + 1 < jacoReach 3
  rw [jacoReach_three]
  decide

/-- Explicit evaluation of `jaconianSet 11 = {7}`. -/
theorem jaconianSet_eleven : jaconianSet 11 = {7} := by
  have hmax : jacoMaxDegree 11 = 7 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hpk : primeJaconian 11 = 7 := by
    apply PNat.eq
    rw [primeJaconian_eq_jacoMaxDegree (by decide), hmax]
    rfl
  have hout8 : jacoInfOutDegree 8 = 5 := (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
  refine jaconianSet_eq_singleton_of_jacoReach_succ_gt (by decide) hpk ?_
  change 11 + 1 < jacoReach 8
  rw [jacoReach_eq_add_outDegree, hout8]
  decide

/-- Explicit evaluation of `jaconianSet 7 = {4, 5}`. -/
theorem jaconianSet_seven : jaconianSet 7 = {4, 5} := by
  have hmax : jacoMaxDegree 7 = 4 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hpk : primeJaconian 7 = 4 := by
    apply PNat.eq
    rw [primeJaconian_eq_jacoMaxDegree (by decide), hmax]
    rfl
  have hout5 : jacoInfOutDegree 5 = 3 := (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
  have hout6 : jacoInfOutDegree 6 = 4 := (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
  ext u
  rw [mem_jaconianSet_iff_of_two_le (by decide), hpk, hmax]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨h4u, _, hout⟩)
    · exact .inl rfl
    · have h1 : 4 < (u : ℕ) := h4u
      have h7eq : ((7 : ℕ+) : ℕ) = 7 := rfl
      rw [h7eq] at hout
      rcases eq_or_lt_of_le (by omega : 5 ≤ (u : ℕ)) with hu5 | hu6
      · exact .inr (PNat.eq hu5.symm)
      · have h6le : (6 : ℕ+) ≤ u := hu6
        have hge : 4 ≤ jacoInfOutDegree u := hout6 ▸ jacoInfOutDegree_mono h6le
        omega
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨by decide, by decide, hout5⟩

/-- Explicit evaluation of `jaconianSet 10 = {6, 7}`. -/
theorem jaconianSet_ten : jaconianSet 10 = {6, 7} := by
  have hmax : jacoMaxDegree 10 = 6 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hpk : primeJaconian 10 = 6 := by
    apply PNat.eq
    rw [primeJaconian_eq_jacoMaxDegree (by decide), hmax]
    rfl
  have hout7 : jacoInfOutDegree 7 = 4 := (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
  have hout8 : jacoInfOutDegree 8 = 5 := (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
  ext u
  rw [mem_jaconianSet_iff_of_two_le (by decide), hpk, hmax]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨h6u, _, hout⟩)
    · exact .inl rfl
    · have h1 : 6 < (u : ℕ) := h6u
      have h10eq : ((10 : ℕ+) : ℕ) = 10 := rfl
      rw [h10eq] at hout
      rcases eq_or_lt_of_le (by omega : 7 ≤ (u : ℕ)) with hu7 | hu8
      · exact .inr (PNat.eq hu7.symm)
      · have h8le : (8 : ℕ+) ≤ u := hu8
        have hge : 5 ≤ jacoInfOutDegree u := hout8 ▸ jacoInfOutDegree_mono h8le
        omega
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨by decide, by decide, hout7⟩

/-- Counterexample to the first branch of `ConjecturedMaxDegreeAddFormula` at `(n, m) = (3, 11)`:
both $J_3(1)$ and $J_{11}(1)$ have unique Jaconian vertices, yet $\Delta(J_{14}(1)) = 8 \neq 2 + 7
= 9$. -/
theorem counterexample_conjecturedMaxDegreeAddFormula_branch_one :
    3 ≤ (3 : ℕ+) ∧ 3 ≤ (11 : ℕ+) ∧ (3 : ℕ+) ≠ 11 ∧
      (jaconianSet 3).card = 1 ∧ (jaconianSet 11).card = 1 ∧
      jacoMaxDegree 14 = 8 ∧ jacoMaxDegree 3 + jacoMaxDegree 11 = 9 := by
  have hm11 : jacoMaxDegree 11 = 7 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm14 : jacoMaxDegree 14 = 8 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  refine ⟨by decide, by decide, by decide, ?_, ?_, hm14, ?_⟩
  · rw [jaconianSet_three]; rfl
  · rw [jaconianSet_eleven]; rfl
  · rw [jacoMaxDegree_three, hm11]

/-- Counterexample to the second branch of `ConjecturedMaxDegreeAddFormula` at `(n, m) = (7, 10)`:
neither $J_7(1)$ nor $J_{10}(1)$ has a unique Jaconian vertex, yet $\Delta(J_{17}(1)) = 10 \neq 4 +
6 + 1 = 11$. -/
theorem counterexample_conjecturedMaxDegreeAddFormula_branch_two :
    3 ≤ (7 : ℕ+) ∧ 3 ≤ (10 : ℕ+) ∧ (7 : ℕ+) ≠ 10 ∧
      (jaconianSet 7).card ≠ 1 ∧ (jaconianSet 10).card ≠ 1 ∧
      jacoMaxDegree 17 = 10 ∧ jacoMaxDegree 7 + jacoMaxDegree 10 + 1 = 11 := by
  have hm7 : jacoMaxDegree 7 = 4 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm10 : jacoMaxDegree 10 = 6 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm17 : jacoMaxDegree 17 = 10 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  refine ⟨by decide, by decide, by decide, ?_, ?_, hm17, ?_⟩
  · rw [jaconianSet_seven]; decide
  · rw [jaconianSet_ten]; decide
  · rw [hm7, hm10]

/-- **Refutation of `ConjecturedMaxDegreeAddFormula`.** The conjectured additive formula for
`jacoMaxDegree (n + m)` is false. -/
theorem not_conjecturedMaxDegreeAddFormula : ¬ ConjecturedMaxDegreeAddFormula := by
  intro hconj
  obtain ⟨h3, h11, hne, hc3, _, hm14, hsum⟩ :=
    counterexample_conjecturedMaxDegreeAddFormula_branch_one
  have heq := hconj 3 11 h3 h11 hne
  have h14 : (3 + 11 : ℕ+) = 14 := rfl
  rw [h14, hm14, ite_eq_left (.inl hc3), hsum] at heq
  omega

/-- **Sharp universal sub/super-additivity bounds for `jacoMaxDegree`.** For all `n m : ℕ+`,
`jacoMaxDegree n + jacoMaxDegree m ≤ jacoMaxDegree (n + m) + 1` and
`jacoMaxDegree (n + m) ≤ jacoMaxDegree n + jacoMaxDegree m + 1`. -/
theorem jacoMaxDegree_add_bounds (n m : ℕ+) :
    jacoMaxDegree n + jacoMaxDegree m ≤ jacoMaxDegree (n + m) + 1 ∧
      jacoMaxDegree (n + m) ≤ jacoMaxDegree n + jacoMaxDegree m + 1 := by
  have hphi := Real.goldenRatio_pos
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  have hge1 : ∀ x : ℕ+, 1 ≤ ⌊((x : ℝ) + 2) / Real.goldenRatio⌋₊ := fun x ↦
    (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hphi).mpr
      (by have : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr x.2; linarith))
  set fn := ⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊
  set fm := ⌊((m : ℝ) + 2) / Real.goldenRatio⌋₊
  set fnm := ⌊(((n + m : ℕ+) : ℝ) + 2) / Real.goldenRatio⌋₊
  have hfn_ge : 1 ≤ fn := hge1 n
  have hfm_ge : 1 ≤ fm := hge1 m
  have hfnm_ge : 1 ≤ fnm := hge1 (n + m)
  have hfn_le : (fn : ℝ) ≤ ((n : ℝ) + 2) / Real.goldenRatio :=
    Nat.floor_le (div_nonneg (by positivity) hphi.le)
  have hfm_le : (fm : ℝ) ≤ ((m : ℝ) + 2) / Real.goldenRatio :=
    Nat.floor_le (div_nonneg (by positivity) hphi.le)
  have hfnm_le : (fnm : ℝ) ≤ (((n + m : ℕ+) : ℝ) + 2) / Real.goldenRatio :=
    Nat.floor_le (div_nonneg (by positivity) hphi.le)
  have hfn_lt : ((n : ℝ) + 2) / Real.goldenRatio < (fn : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfm_lt : ((m : ℝ) + 2) / Real.goldenRatio < (fm : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfnm_lt : (((n + m : ℕ+) : ℝ) + 2) / Real.goldenRatio < (fnm : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hrel : (((n + m : ℕ+) : ℝ) + 2) / Real.goldenRatio =
      ((n : ℝ) + 2) / Real.goldenRatio + ((m : ℝ) + 2) / Real.goldenRatio -
        2 / Real.goldenRatio := by push_cast; ring
  have h2div_gt : 1 < 2 / Real.goldenRatio := (one_lt_div hphi).mpr h2
  have h2div_lt : 2 / Real.goldenRatio < 2 := by rw [div_lt_iff₀ hphi]; linarith
  have hlo_nat : fn + fm < fnm + 3 :=
    Nat.cast_lt.mp (by push_cast; linarith : ((fn + fm : ℕ) : ℝ) < ((fnm + 3 : ℕ) : ℝ))
  have hhi_nat : fnm < fn + fm + 1 :=
    Nat.cast_lt.mp (by push_cast; linarith : (fnm : ℝ) < ((fn + fm + 1 : ℕ) : ℝ))
  rw [jacoMaxDegree_eq_floor_div_goldenRatio_sub_one n,
    jacoMaxDegree_eq_floor_div_goldenRatio_sub_one m,
    jacoMaxDegree_eq_floor_div_goldenRatio_sub_one (n + m)]
  change (fn - 1) + (fm - 1) ≤ (fnm - 1) + 1 ∧ (fnm - 1) ≤ (fn - 1) + (fm - 1) + 1
  omega

/-- **Universal three-value theorem for `jacoMaxDegree (n + m)`.** For all `n m : ℕ+`, the
additive defect `(jacoMaxDegree (n + m) : ℤ) - (jacoMaxDegree n + jacoMaxDegree m)` lies in
`{-1, 0, 1}`, and every one of the three values `-1`, `0`, and `1` is attained on `n, m ≥ 3` with
`n ≠ m`. -/
theorem jacoMaxDegree_add_mem_three (n m : ℕ+) :
    (jacoMaxDegree (n + m) : ℤ) - ((jacoMaxDegree n : ℤ) + jacoMaxDegree m) ∈
      ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨hlo, hhi⟩ := jacoMaxDegree_add_bounds n m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Concrete witnesses with `3 ≤ n`, `3 ≤ m`, and `n ≠ m` attaining all three possible defects
`-1` at `(3, 11)`, `0` at `(3, 5)`, and `+1` at `(6, 9)`. -/
theorem exists_jacoMaxDegree_add_all_three_defects :
    ((jacoMaxDegree (3 + 11) : ℤ) - (jacoMaxDegree 3 + jacoMaxDegree 11) = -1) ∧
    ((jacoMaxDegree (3 + 5) : ℤ) - (jacoMaxDegree 3 + jacoMaxDegree 5) = 0) ∧
    ((jacoMaxDegree (6 + 9) : ℤ) - (jacoMaxDegree 6 + jacoMaxDegree 9) = 1) := by
  have hm5 : jacoMaxDegree 5 = 3 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm6 : jacoMaxDegree 6 = 3 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm8 : jacoMaxDegree 8 = 5 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm9 : jacoMaxDegree 9 = 5 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm11 : jacoMaxDegree 11 = 7 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm14 : jacoMaxDegree 14 = 8 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hm15 : jacoMaxDegree 15 = 9 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  change (jacoMaxDegree 14 : ℤ) - (jacoMaxDegree 3 + jacoMaxDegree 11) = -1 ∧
    (jacoMaxDegree 8 : ℤ) - (jacoMaxDegree 3 + jacoMaxDegree 5) = 0 ∧
    (jacoMaxDegree 15 : ℤ) - (jacoMaxDegree 6 + jacoMaxDegree 9) = 1
  rw [jacoMaxDegree_three, hm5, hm6, hm8, hm9, hm11, hm14, hm15]
  decide

/-! ### 3. Unique-Jaconian Structural Properties and Last-Vertex Degree Balance (Theorem 2.11) -/

/-- Boundary witness at `n = 1`: `jaconianSet 1 = {1}` has a unique Jaconian vertex, yet `jacoGraph
1` has no self-loop `(1, 1)` and `jacoMaxDegree 1 + jacoDegree 1 1 = 0 ≠ 1`. -/
theorem not_adj_last_and_sum_ne_one_at_one :
    jaconianSet 1 = {1} ∧
      ¬ (jacoGraph 1).Adj ⟨1, le_refl 1⟩ ⟨1, le_refl 1⟩ ∧
      jacoMaxDegree 1 + jacoDegree 1 1 ≠ (1 : ℕ) := by
  refine ⟨jaconianSet_one, isLoopless_jacoGraph 1 _, ?_⟩
  rw [jacoMaxDegree_one, jacoDegree_one_one]
  decide

/-- For every `n : ℕ+`, the degree of the last vertex `n` in $J_n(1)$ equals `jacoInfInDegree n`. -/
theorem jacoDegree_last_eq_jacoInfInDegree (n : ℕ+) :
    jacoDegree n n = jacoInfInDegree n := by
  rw [jacoDegree_eq_min le_rfl, jacoInfInDegree_eq_sub]
  have hle := jacoInfOutDegree_le_val n
  omega

/-- For `2 ≤ n`, the prime Jaconian vertex sends an arc to `n` if and only if its reach equals `n`.
-/
theorem adj_primeJaconian_last_iff_jacoReach_eq {n : ℕ+} (hn : 2 ≤ n) :
    (jacoGraph n).Adj ⟨primeJaconian n, primeJaconian_le n⟩ ⟨n, le_refl n⟩ ↔
      jacoReach (primeJaconian n) = (n : ℕ) := by
  rw [jacoGraph_adj, jacoInf_adj_iff_lt_and_le_jacoReach]
  have hlt := primeJaconian_lt_of_two_le hn
  have hle := jacoReach_primeJaconian_le hn
  exact ⟨fun ⟨_, hge⟩ ↦ le_antisymm hle hge, fun heq ↦ ⟨hlt, heq.ge⟩⟩

/-- For `2 ≤ n`, the prime Jaconian vertex sends an arc to `n` if and only if `n` lies in the range
of `jacoReach`. -/
theorem adj_primeJaconian_last_iff_exists_jacoReach {n : ℕ+} (hn : 2 ≤ n) :
    (jacoGraph n).Adj ⟨primeJaconian n, primeJaconian_le n⟩ ⟨n, le_refl n⟩ ↔
      ∃ u : ℕ+, jacoReach u = (n : ℕ) := by
  rw [adj_primeJaconian_last_iff_jacoReach_eq hn]
  exact ⟨fun h ↦ ⟨primeJaconian n, h⟩, fun ⟨u, hu⟩ ↦
    (primeJaconian_eq_of_jacoReach_eq hu).symm ▸ hu⟩

/-- For `2 ≤ n`, the prime Jaconian vertex sends an arc to `n` if and only if
`jacoMaxDegree n + jacoDegree n n = n`. -/
theorem adj_primeJaconian_last_iff_jacoMaxDegree_add_jacoDegree_last_eq {n : ℕ+} (hn : 2 ≤ n) :
    (jacoGraph n).Adj ⟨primeJaconian n, primeJaconian_le n⟩ ⟨n, le_refl n⟩ ↔
      jacoMaxDegree n + jacoDegree n n = (n : ℕ) := by
  let m : ℕ+ := ⟨(n : ℕ) - 1, by have hn' : 2 ≤ (n : ℕ) := hn; omega⟩
  have hm_succ : m + 1 = n := by
    apply PNat.eq
    change ((n : ℕ) - 1) + 1 = (n : ℕ)
    have hn' : 2 ≤ (n : ℕ) := hn
    omega
  have hm_cast : (m : ℕ) + 1 = (n : ℕ) := by
    rw [← hm_succ]; rfl
  have hin_m : jacoInfInDegree n = (m : ℕ) - jacoMaxDegree m := by
    rw [← hm_succ, jacoInfInDegree_succ_eq_sub_jacoMaxDegree]
  have hle_m : jacoMaxDegree m ≤ (m : ℕ) := le_of_lt (jacoMaxDegree_lt_val m)
  have hiff := jacoMaxDegree_add_one_eq_succ_iff_exists_jacoReach m
  rw [hm_succ, hm_cast] at hiff
  rw [adj_primeJaconian_last_iff_exists_jacoReach hn, ← hiff, jacoDegree_last_eq_jacoInfInDegree,
    hin_m]
  clear hiff
  have hstep := jacoMaxDegree_add_one_eq_or_eq_succ m
  rw [hm_succ] at hstep
  rcases hstep with heq | hsucc
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

/-- For `2 ≤ n`, `jaconianSet n` has cardinality `1` if and only if
`n + 1 < jacoReach (primeJaconian n + 1)`. -/
theorem card_jaconianSet_eq_one_iff {n : ℕ+} (hn : 2 ≤ n) :
    (jaconianSet n).card = 1 ↔ (n : ℕ) + 1 < jacoReach (primeJaconian n + 1) := by
  constructor
  · intro hcard
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hpw : primeJaconian n = w := primeJaconian_of_jaconianSet_eq_singleton hw
    subst hpw
    by_contra hle
    push Not at hle
    have hgt := lt_jacoReach_primeJaconian_succ hn
    have heq_reach : jacoReach (primeJaconian n + 1) = (n : ℕ) + 1 := by omega
    rw [jacoReach_eq_add_outDegree, PNat.add_coe, PNat.one_coe,
      primeJaconian_eq_jacoMaxDegree hn] at heq_reach
    have hklt := jacoMaxDegree_lt_val n
    have hout : jacoInfOutDegree (primeJaconian n + 1) = (n : ℕ) - jacoMaxDegree n := by omega
    have hk1_le : primeJaconian n + 1 ≤ n := PNat.add_one_le_iff.mpr (primeJaconian_lt_of_two_le hn)
    have hmem : primeJaconian n + 1 ∈ jaconianSet n :=
      (mem_jaconianSet_iff_of_two_le hn).mpr
        (.inr ⟨PNat.lt_add_right _ 1, hk1_le, hout⟩)
    rw [hw, Finset.mem_singleton] at hmem
    exact absurd hmem (ne_of_gt (PNat.lt_add_right _ 1))
  · intro hgt
    rw [jaconianSet_eq_singleton_of_jacoReach_succ_gt hn rfl hgt, Finset.card_singleton]

/-- If $J_n(1)$ (`2 ≤ n`) has a unique Jaconian vertex `i`, then `(i, n)` is an arc of `jacoGraph
n`. -/
theorem adj_last_of_jaconianSet_eq_singleton {n i : ℕ+} (hn : 2 ≤ n)
    (huniq : jaconianSet n = {i}) :
    ∃ hi : i ≤ n, (jacoGraph n).Adj ⟨i, hi⟩ ⟨n, le_refl n⟩ := by
  have hpi : primeJaconian n = i := primeJaconian_of_jaconianSet_eq_singleton huniq
  subst hpi
  have hcard : (jaconianSet n).card = 1 := by rw [huniq, Finset.card_singleton]
  have hgt := (card_jaconianSet_eq_one_iff hn).mp hcard
  have hle := jacoReach_primeJaconian_le hn
  have hstep := jacoReach_succ_eq_or_eq_add_two (primeJaconian n)
  have hreach : jacoReach (primeJaconian n) = (n : ℕ) := by
    rcases hstep with h1 | h2 <;> omega
  exact ⟨primeJaconian_le n, (adj_primeJaconian_last_iff_jacoReach_eq hn).mpr hreach⟩

/-- If $J_n(1)$ (`2 ≤ n`) has a unique Jaconian vertex `i`, then
`jacoMaxDegree n + jacoDegree n n = n`. -/
theorem jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton {n i : ℕ+} (hn : 2 ≤ n)
    (huniq : jaconianSet n = {i}) :
    jacoMaxDegree n + jacoDegree n n = (n : ℕ) := by
  have hpi : primeJaconian n = i := primeJaconian_of_jaconianSet_eq_singleton huniq
  obtain ⟨_, hadj⟩ := adj_last_of_jaconianSet_eq_singleton hn huniq
  subst hpi
  exact (adj_primeJaconian_last_iff_jacoMaxDegree_add_jacoDegree_last_eq hn).mp hadj

/-- Combined unique-Jaconian theorem: if `2 ≤ n` and `jaconianSet n = {i}`, then `(i, n)` is an arc
in `jacoGraph n` and `jacoMaxDegree n + jacoDegree n n = n`. -/
theorem adj_last_and_jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton {n i : ℕ+}
    (hn : 2 ≤ n) (huniq : jaconianSet n = {i}) :
    ∃ hi : i ≤ n,
      (jacoGraph n).Adj ⟨i, hi⟩ ⟨n, le_refl n⟩ ∧
        jacoMaxDegree n + jacoDegree n n = (n : ℕ) := by
  obtain ⟨hi, hadj⟩ := adj_last_of_jaconianSet_eq_singleton hn huniq
  exact ⟨hi, hadj, jacoMaxDegree_add_jacoDegree_last_of_jaconianSet_eq_singleton hn huniq⟩

/-- Converse non-implication: `jacoMaxDegree n + jacoDegree n n = n` does not imply uniqueness of
the Jaconian vertex, witnessed on genuine Jaco graphs at `n = 7` (`4 + 3 = 7`, `jaconianSet 7 =
{4, 5}`). -/
theorem exists_jacoMaxDegree_add_jacoDegree_last_eq_and_card_gt_one :
    ∃ n : ℕ+, 2 ≤ n ∧ jacoMaxDegree n + jacoDegree n n = (n : ℕ) ∧
      1 < (jaconianSet n).card := by
  refine ⟨7, by decide, ?_, ?_⟩
  · have hm7 : jacoMaxDegree 7 = 4 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
    have hout7 : jacoInfOutDegree 7 = 4 :=
      (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
    rw [hm7, jacoDegree_last_eq_jacoInfInDegree, jacoInfInDegree_eq_sub, hout7]
    rfl
  · rw [jaconianSet_seven]
    decide

/-! ### 4. Outgoing Prefix Contiguity, Incoming Suffix Contiguity, Prime Jaconian, and Out-Degrees
(Theorem 2.12, Lemma 2.13, Theorem 2.14) -/

/-- Outgoing prefix contiguity in $J_n(1)$: if `m < j < i ≤ n` and `(m, i)` is an arc of
`jacoGraph n`, then `(m, j)` is also an arc of `jacoGraph n`. -/
theorem adj_jacoGraph_of_adj_of_lt_of_lt {n m j i : ℕ+} (hmj : m < j) (hji : j < i)
    (hin : i ≤ n)
    (hadj : (jacoGraph n).Adj ⟨m, le_trans (le_of_lt (lt_trans hmj hji)) hin⟩ ⟨i, hin⟩) :
    (jacoGraph n).Adj ⟨m, le_trans (le_of_lt (lt_trans hmj hji)) hin⟩
      ⟨j, le_trans (le_of_lt hji) hin⟩ := by
  rw [jacoGraph_adj, jacoInf_adj_iff_lt_and_le_jacoReach] at hadj ⊢
  have hji' : (j : ℕ) < (i : ℕ) := hji
  exact ⟨hmj, le_trans (le_of_lt hji') hadj.2⟩

/-- Explicit predecessor form of outgoing contiguity: for `m + 1 < i` and `i ≤ n`, if `(m, i)` is
an arc of `jacoGraph n`, then `(m, i - 1)` is also an arc of `jacoGraph n`. -/
theorem adj_jacoGraph_sub_one_of_adj {n m i : ℕ+} (hmi : m + 1 < i) (hin : i ≤ n)
    (hadj : (jacoGraph n).Adj ⟨m, le_trans (le_of_lt (lt_trans (PNat.lt_add_right m 1) hmi)) hin⟩
      ⟨i, hin⟩) :
    (jacoGraph n).Adj ⟨m, le_trans (le_of_lt (lt_trans (PNat.lt_add_right m 1) hmi)) hin⟩
      ⟨i - 1, le_trans (PNat.sub_le i 1) hin⟩ := by
  have hi1 : (1 : ℕ+) < i :=
    lt_of_le_of_lt (one_le : (1 : ℕ+) ≤ m) (lt_trans (PNat.lt_add_right m 1) hmi)
  have hpred_add : i - 1 + 1 = i := PNat.sub_add_of_lt hi1
  have hmj : m < i - 1 := by
    rw [← add_lt_add_iff_right 1, hpred_add]
    exact hmi
  have hji : i - 1 < i := by
    rw [← hpred_add]
    exact PNat.lt_add_right (i - 1) 1
  exact adj_jacoGraph_of_adj_of_lt_of_lt hmj hji hin hadj

/-- Boundary witness for Theorem 2.12 Part 1 at `m = 1`, `i = 2`, `n = 3`: `(1, 2)` is an arc of
`jacoGraph 3`, whereas `(1, 2 - 1) = (1, 1)` is not an arc because `jacoGraph 3` is loopless. -/
theorem not_adj_jacoGraph_sub_one_at_two :
    (jacoGraph 3).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      ¬ (jacoGraph 3).Adj ⟨1, by decide⟩ ⟨(2 : ℕ+) - 1, by decide⟩ := by
  refine ⟨?_, ?_⟩
  · rw [jacoGraph_adj]
    exact jacoInf_adj_succ 1
  · rw [jacoGraph_adj]
    exact isLoopless_jacoInf 1

/-- Incoming suffix contiguity in $J_n(1)$: if `i < j < k ≤ n` and `(i, k)` is an arc of
`jacoGraph n`, then `(j, k)` is also an arc of `jacoGraph n`. -/
theorem adj_jacoGraph_of_lt_of_lt_of_adj {n i j k : ℕ+} (hij : i < j) (hjk : j < k)
    (hkn : k ≤ n)
    (hadj : (jacoGraph n).Adj ⟨i, le_trans (le_of_lt (lt_trans hij hjk)) hkn⟩ ⟨k, hkn⟩) :
    (jacoGraph n).Adj ⟨j, le_trans (le_of_lt hjk) hkn⟩ ⟨k, hkn⟩ := by
  rw [jacoGraph_adj] at hadj ⊢
  exact jacoInf_adj_of_adj_of_le_of_lt hadj (le_of_lt hij) hjk

/-- Boundary witness at `n = 1` for the prime Jaconian degree characterization: `primeJaconian 1 =
1` yet `jacoDegree 1 1 = 0 ≠ 1`. -/
theorem not_lemma_primeJaconian_at_one :
    primeJaconian 1 = 1 ∧
      ¬ (jacoDegree 1 1 = (1 : ℕ) ∧ ∀ l : ℕ+, 1 < l → l ≤ 1 → jacoDegree 1 l ≤ 1) := by
  refine ⟨primeJaconian_one, fun ⟨hd, _⟩ ↦ ?_⟩
  rw [jacoDegree_one_one] at hd
  omega

/-- **Degree characterization of the prime Jaconian vertex.** For `2 ≤ n` and `i ≤ n`, vertex `i`
is the prime Jaconian vertex of $J_n(1)$ if and only if `jacoDegree n i = i` and
`jacoDegree n l ≤ i` for all `i < l ≤ n`. -/
theorem primeJaconian_eq_iff_jacoDegree_eq_and_forall_gt_le {n i : ℕ+} (hn : 2 ≤ n) (hi : i ≤ n) :
    primeJaconian n = i ↔
      jacoDegree n i = (i : ℕ) ∧ ∀ l : ℕ+, i < l → l ≤ n → jacoDegree n l ≤ (i : ℕ) := by
  constructor
  · rintro rfl
    have heq := primeJaconian_eq_jacoMaxDegree hn
    refine ⟨(jacoDegree_primeJaconian n).trans heq.symm, fun l _ hln ↦ ?_⟩
    rw [heq]
    exact jacoDegree_le_jacoMaxDegree hln
  · rintro ⟨hdi, hgt⟩
    have hmax_le : jacoMaxDegree n ≤ (i : ℕ) :=
      jacoMaxDegree_le_iff.mpr fun u hun ↦ by
        rcases le_or_gt u i with hui | hiu
        · exact le_trans (jacoDegree_le_val hun) hui
        · exact hgt u hiu hun
    have hle_max : (i : ℕ) ≤ jacoMaxDegree n := hdi ▸ jacoDegree_le_jacoMaxDegree hi
    apply PNat.eq
    rw [primeJaconian_eq_jacoMaxDegree hn]
    omega

/-- **Out-degree ladder in the Hope subgraph.** For every `n : ℕ+` and every vertex `j ≤ n` with
`jacoMaxDegree n < j`, the out-degree of `j` in `jacoGraph n` is `n - j`. -/
theorem outDegree_jacoGraph_eq_sub_of_jacoMaxDegree_lt {n j : ℕ+} (hkj : jacoMaxDegree n < (j : ℕ))
    (hjn : j ≤ n) :
    (jacoGraph n).outDegree ⟨j, hjn⟩ = (n : ℕ) - (j : ℕ) := by
  rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ n) with hn1 | hn2
  · subst hn1
    have hj1 : j = 1 := le_antisymm hjn (one_le : (1 : ℕ+) ≤ j)
    subst hj1
    rw [outDegree_jacoGraph_eq_min le_rfl]
    simp
  · have hn2' : 2 ≤ n := PNat.add_one_le_iff.mpr hn2
    have hgt : primeJaconian n < j := by
      change (primeJaconian n : ℕ) < (j : ℕ)
      rwa [primeJaconian_eq_jacoMaxDegree hn2']
    have hreach : (n : ℕ) < jacoReach j :=
      lt_of_lt_of_le (lt_jacoReach_primeJaconian_succ hn2')
        (jacoReach_strictMono.monotone (PNat.add_one_le_iff.mpr hgt))
    exact outDegree_jacoGraph_eq_sub_of_lt_jacoReach hjn hreach

/-- Indexed Hope out-degree ladder: for `2 ≤ n` and `primeJaconian n + r ≤ n`, the out-degree of
`primeJaconian n + r` in `jacoGraph n` equals `n - jacoMaxDegree n - r`. -/
theorem outDegree_jacoGraph_primeJaconian_add {n r : ℕ+} (hn : 2 ≤ n)
    (hr : primeJaconian n + r ≤ n) :
    (jacoGraph n).outDegree ⟨primeJaconian n + r, hr⟩ = (n : ℕ) - jacoMaxDegree n - (r : ℕ) := by
  have hlt : jacoMaxDegree n < ((primeJaconian n + r : ℕ+) : ℕ) := by
    rw [PNat.add_coe, ← primeJaconian_eq_jacoMaxDegree hn]
    exact Nat.lt_add_of_pos_right r.2
  rw [outDegree_jacoGraph_eq_sub_of_jacoMaxDegree_lt hlt hr, PNat.add_coe,
    primeJaconian_eq_jacoMaxDegree hn]
  omega

/-- The last vertex `n` in `jacoGraph n` has out-degree `0`. -/
@[simp]
theorem outDegree_jacoGraph_last (n : ℕ+) :
    (jacoGraph n).outDegree ⟨n, le_refl n⟩ = 0 := by
  rw [outDegree_jacoGraph_eq_sub_of_jacoMaxDegree_lt (jacoMaxDegree_lt_val n) le_rfl, Nat.sub_self]

/-! ### 5. Arithmetic Bound for $n = 7 + 3k$, Counterexample at $n = 19$, and Maximal Jaconian Arc
(Theorem 2.15) -/

private lemma jacoReach_five_add_two_mul_ge (k : ℕ) :
    8 + 3 * k ≤ jacoReach (4 + 2 * k).succPNat := by
  induction k with
  | zero =>
    have hout5 : jacoInfOutDegree 5 = 3 :=
      (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
    change 8 ≤ jacoReach 5
    rw [jacoReach_eq_add_outDegree, hout5]
    decide
  | succ k ih =>
    let m : ℕ+ := (4 + 2 * k).succPNat
    have hm_coe : (m : ℕ) = 5 + 2 * k := by change (4 + 2 * k) + 1 = 5 + 2 * k; omega
    have hm2 : (4 + 2 * (k + 1)).succPNat = m + 2 := PNat.eq (by
      rw [PNat.add_coe, hm_coe]; change (4 + 2 * (k + 1)) + 1 = (5 + 2 * k) + 2; omega)
    have hlt := jacoInfOutDegree_lt_add_two m
    have hr_m := jacoReach_eq_add_outDegree m
    have hr_m2 := jacoReach_eq_add_outDegree (m + 2)
    have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
    rw [hm2]; rw [hm_coe] at hr_m; rw [PNat.add_coe, hm_coe, h2] at hr_m2
    change 8 + 3 * k ≤ jacoReach m at ih; omega

/-- **Linear upper bound on `jacoMaxDegree` for `n = 7 + 3 * k`.** Whenever `(n : ℕ) = 7 + 3 * k`,
`jacoMaxDegree n ≤ n - (3 + k)`. -/
theorem jacoMaxDegree_le_sub_of_eq_seven_add_three_mul {n : ℕ+} {k : ℕ}
    (hn : (n : ℕ) = 7 + 3 * k) :
    jacoMaxDegree n ≤ (n : ℕ) - (3 + k) := by
  have hn2 : 2 ≤ n := by change 2 ≤ (n : ℕ); omega
  have hge := jacoReach_five_add_two_mul_ge k
  have hnot_le : ¬ (4 + 2 * k).succPNat ≤ primeJaconian n := by
    rw [← jacoReach_le_iff_le_primeJaconian hn2]; omega
  have hlt : (primeJaconian n : ℕ) < ((4 + 2 * k).succPNat : ℕ) := not_le.mp hnot_le
  change (primeJaconian n : ℕ) < (4 + 2 * k) + 1 at hlt
  rw [← primeJaconian_eq_jacoMaxDegree hn2]; omega

/-- Counterexample to the second clause at `k = 4` (`n = 19`): `(19 : ℕ) = 7 + 3 * 4` and
`jacoMaxDegree 19 = 11`, yet `(11, 19)` is not an arc of `jacoGraph 19` (`jacoReach 11 = 18 < 19`).
-/
theorem counterexample_adj_primeJaconian_last_nineteen :
    (19 : ℕ) = 7 + 3 * 4 ∧ jacoMaxDegree 19 = 11 ∧
      ¬ (jacoGraph 19).Adj ⟨11, by decide⟩ ⟨19, le_refl 19⟩ := by
  have hm19 : jacoMaxDegree 19 = 11 := jacoMaxDegree_eq_iff_quad.mpr (by decide)
  have hout11 : jacoInfOutDegree 11 = 7 :=
    (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
  refine ⟨by decide, hm19, ?_⟩
  rw [jacoGraph_adj, jacoInf_adj_iff_lt_and_le_jacoReach, jacoReach_eq_add_outDegree, hout11]
  change ¬ ((11 : ℕ+) < 19 ∧ (19 : ℕ) ≤ 11 + 7); decide

/-- For every `3 ≤ n`, the last vertex `n` is never a Jaconian vertex of $J_n(1)$. -/
theorem last_notMem_jaconianSet_of_three_le {n : ℕ+} (hn : 3 ≤ n) :
    n ∉ jaconianSet n := by
  have hn2 : 2 ≤ n := le_trans (by decide) hn
  rw [mem_jaconianSet_iff_of_two_le hn2]
  rintro (heq | ⟨_, _, hout⟩)
  · exact absurd heq.symm (ne_of_lt (primeJaconian_lt_of_two_le hn2))
  · have hn3 : 3 ≤ (n : ℕ) := hn
    rcases (by omega : (n : ℕ) = 3 ∨ (n : ℕ) = 4 ∨ 5 ≤ (n : ℕ)) with h3 | h4 | h5
    · have hn_eq : n = 3 := PNat.eq h3; subst hn_eq
      rw [jacoInfOutDegree_three, jacoMaxDegree_three] at hout; omega
    · have hn_eq : n = 4 := PNat.eq h4; subst hn_eq
      have hout4 : jacoInfOutDegree 4 = 3 :=
        (jacoInfOutDegree_eq_iff_quad (by decide)).mpr (by decide)
      rw [hout4, jacoMaxDegree_four] at hout; omega
    · have hphi := Real.goldenRatio_pos
      set fn := ⌊((n : ℝ) + 2) / Real.goldenRatio⌋₊
      set fo := ⌊((n : ℝ) + 1) / Real.goldenRatio⌋₊
      have hfn_lt : ((n : ℝ) + 2) / Real.goldenRatio < (fn : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfo_lt : ((n : ℝ) + 1) / Real.goldenRatio < (fo : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul_lt : (((n : ℕ) + 3 : ℕ) : ℝ) * Real.goldenRatio < ((2 * (n : ℕ) + 3 : ℕ) : ℝ) :=
        mul_goldenRatio_lt_nat_iff.mpr ⟨by omega, by nlinarith⟩
      have hdiv_gt : ((n : ℝ) + 3) < (2 * (n : ℝ) + 3) / Real.goldenRatio := by
        rw [lt_div_iff₀ hphi]; push_cast at hmul_lt; linarith
      have hsum_gt : (n : ℝ) + 1 < (fn : ℝ) + (fo : ℝ) := by
        have : (2 * (n : ℝ) + 3) / Real.goldenRatio =
            ((n : ℝ) + 2) / Real.goldenRatio + ((n : ℝ) + 1) / Real.goldenRatio := by ring
        linarith
      have hsum_nat : (n : ℕ) + 2 ≤ fn + fo := Nat.succ_le_of_lt (Nat.cast_lt.mp
        (by push_cast; exact hsum_gt : (((n : ℕ) + 1 : ℕ) : ℝ) < ((fn + fo : ℕ) : ℝ)))
      have hfo_pos : 0 < fo := by
        have hpos := jacoInfOutDegree_pos n; rwa [jacoInfOutDegree_eq_floor_div_goldenRatio] at hpos
      have hfn_ge : 1 ≤ fn := le_trans hfo_pos
        (Nat.floor_mono (by rw [div_le_div_iff_of_pos_right hphi]; linarith))
      have hfn_lt_n : fn - 1 < (n : ℕ) := by
        have hlt := jacoMaxDegree_lt_val n
        rwa [jacoMaxDegree_eq_floor_div_goldenRatio_sub_one] at hlt
      rw [jacoInfOutDegree_eq_floor_div_goldenRatio,
        jacoMaxDegree_eq_floor_div_goldenRatio_sub_one] at hout
      change fo = (n : ℕ) - (fn - 1) at hout; omega

/-- **Maximal Jaconian arc theorem.** For every `3 ≤ n`, the largest Jaconian vertex
`m = (jaconianSet n).max' (jaconianSet_nonempty n)` strictly precedes `n` and sends an arc `(m, n)`
to the last vertex in `jacoGraph n`. -/
theorem adj_max_jaconianSet_last {n : ℕ+} (hn : 3 ≤ n) :
    (jacoGraph n).Adj
      ⟨(jaconianSet n).max' (jaconianSet_nonempty n),
        le_of_mem_jaconianSet (Finset.max'_mem _ _)⟩
      ⟨n, le_refl n⟩ := by
  have hn2 : 2 ≤ n := le_trans (by decide) hn
  set m := (jaconianSet n).max' (jaconianSet_nonempty n)
  have hm_mem : m ∈ jaconianSet n := Finset.max'_mem _ _
  have hmn_le : m ≤ n := le_of_mem_jaconianSet hm_mem
  have hmn_ne : m ≠ n := fun heq ↦ last_notMem_jaconianSet_of_three_le hn (heq ▸ hm_mem)
  have hmn_lt : m < n := lt_of_le_of_ne hmn_le hmn_ne
  rcases eq_or_lt_of_le (primeJaconian_le_of_mem_jaconianSet hm_mem) with hkm | hkm
  · have huniq : jaconianSet n = {m} := by
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨fun hu ↦ le_antisymm (Finset.le_max' _ u hu)
        (hkm ▸ primeJaconian_le_of_mem_jaconianSet hu), fun hu ↦ hu ▸ hm_mem⟩
    obtain ⟨_, hadj⟩ := adj_last_of_jaconianSet_eq_singleton hn2 huniq
    exact hadj
  · rw [jacoGraph_adj, jacoInf_adj_iff_lt_and_le_jacoReach]
    refine ⟨hmn_lt, le_of_lt (lt_of_lt_of_le (lt_jacoReach_primeJaconian_succ hn2) ?_)⟩
    exact jacoReach_strictMono.monotone (PNat.add_one_le_iff.mpr hkm)

/-! ### 6. Bettina's Zeckendorf Out-Degree Theorem and Carlitz–Knuth Shift (Theorem 3.1) -/

private lemma sum_map_fib_succ_eq_add :
    ∀ {l : List ℕ}, (∀ i ∈ l, 2 ≤ i) →
      (l.map fun i ↦ Nat.fib (i + 1)).sum =
        (l.map Nat.fib).sum + (l.map fun i ↦ Nat.fib (i - 1)).sum
  | [], _ => rfl
  | a :: t, h2 => by
    have ha : 2 ≤ a := h2 a List.mem_cons_self
    have ht := sum_map_fib_succ_eq_add fun i hi ↦ h2 i (List.mem_cons_of_mem a hi)
    have hfib : Nat.fib (a + 1) = Nat.fib (a - 1) + Nat.fib a := by
      have hstep : Nat.fib ((a - 1) + 2) = Nat.fib (a - 1) + Nat.fib ((a - 1) + 1) :=
        Nat.fib_add_two
      rwa [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at hstep
    simp only [List.map_cons, List.sum_cons, hfib, ht]
    omega

private lemma fibSuccShift_eq_add_sum_zeckendorf_fib_pred (m : ℕ) :
    Nat.fibSuccShift m = m + ((Nat.zeckendorf m).map fun i ↦ Nat.fib (i - 1)).sum := by
  rw [Nat.fibSuccShift_def,
    sum_map_fib_succ_eq_add (fun i hi ↦ (Nat.isZeckendorfRep_zeckendorf m).two_le_of_mem hi),
    Nat.sum_zeckendorf_fib]

private lemma eq_append_singleton_two_of_mem :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → 2 ∈ l →
      ∃ l₀ : List ℕ, l = l₀ ++ [2] ∧ l₀.IsZeckendorfRep ∧ 2 ∉ l₀
  | [], _, h2 => by cases h2
  | a :: t, hl, h2 => by
    rw [List.isZeckendorfRep_cons_iff] at hl
    rcases hl with ⟨ha2, hhead, ht⟩
    cases t with
    | nil =>
      have ha_eq : 2 = a := by simpa using h2
      subst ha_eq
      exact ⟨[], rfl, List.IsZeckendorfRep_nil, by simp⟩
    | cons b t' =>
      have hb2 : 2 ≤ b := ht.two_le_of_mem List.mem_cons_self
      have hba : b + 2 ≤ a := hhead b rfl
      have ha_ne : a ≠ 2 := by omega
      have h2t : 2 ∈ b :: t' := (List.mem_cons.mp h2).resolve_left ha_ne.symm
      obtain ⟨t₀, ht_eq, ht₀_rep, h2_not⟩ := eq_append_singleton_two_of_mem ht h2t
      refine ⟨a :: t₀, by simp [ht_eq], ?_, by simp [ha_ne.symm, h2_not]⟩
      rw [List.isZeckendorfRep_cons_iff]
      refine ⟨ha2, ?_, ht₀_rep⟩
      cases t₀ with
      | nil => simp
      | cons c t'' =>
        simp only [List.cons_append] at ht_eq
        have hbc : b = c := (List.cons.inj ht_eq).1
        subst hbc
        simpa using hba

private lemma bettina_aux :
    ∀ m : ℕ, ∀ n : ℕ+, (n : ℕ) = m →
      jacoInfOutDegree n = ((Nat.zeckendorf m).map fun i ↦ Nat.fib (i - 1)).sum := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hnm
    have hm_pos : 0 < m := hnm ▸ n.2
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · have hn1 : n = 1 := PNat.eq hnm
      subst hn1
      have hz1 : Nat.zeckendorf 1 = [2] := by simpa using Nat.zeckendorf_fib (k := 2) (by decide)
      rw [jacoInfOutDegree_one, hz1]
      rfl
    · by_cases h2 : 2 ∈ Nat.zeckendorf m
      · obtain ⟨l₀, hl_eq, hl₀_rep, h2_not⟩ :=
          eq_append_singleton_two_of_mem (Nat.isZeckendorfRep_zeckendorf m) h2
        have hm_sum : (l₀.map Nat.fib).sum + 1 = m := by
          have hs := Nat.sum_zeckendorf_fib m
          rw [hl_eq, List.map_append, List.sum_append] at hs
          simpa using hs
        have hz_pred : Nat.zeckendorf (m - 1) = l₀ :=
          (by omega : (l₀.map Nat.fib).sum = m - 1) ▸ Nat.zeckendorf_sum_fib hl₀_rep
        obtain ⟨k, hk_shift⟩ := Nat.mem_range_fibSuccShift_iff.mpr (hz_pred ▸ h2_not)
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
          subst hk0; rw [Nat.fibSuccShift_zero] at hk_shift; omega
        have hk_lt_pred : k < m - 1 := hk_shift ▸ Nat.lt_fibSuccShift hk_pos
        let kP : ℕ+ := ⟨k, hk_pos⟩
        have hkP_coe : (kP : ℕ) = k := rfl
        let nPred : ℕ+ := ⟨m - 1, by omega⟩
        have hnPred_coe : (nPred : ℕ) = m - 1 := rfl
        have hr_k : jacoReach kP = (nPred : ℕ) := by
          rw [jacoReach_eq_add_outDegree, hkP_coe, ih k (by omega) kP rfl,
            ← fibSuccShift_eq_add_sum_zeckendorf_fib_pred k, hk_shift, hnPred_coe]
        have hn_succ : nPred + 1 = n := PNat.eq (by change (m - 1) + 1 = (n : ℕ); omega)
        rw [← hn_succ, jacoInfOutDegree_succ_of_exists_jacoReach ⟨kP, hr_k⟩,
          ih (m - 1) (by omega) nPred rfl, hz_pred, hl_eq, List.map_append, List.sum_append]
        rfl
      · obtain ⟨k, hk_shift⟩ := Nat.mem_range_fibSuccShift_iff.mpr h2
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
          subst hk0; rw [Nat.fibSuccShift_zero] at hk_shift; omega
        have hk_lt : k < m := hk_shift ▸ Nat.lt_fibSuccShift hk_pos
        let kP : ℕ+ := ⟨k, hk_pos⟩
        have hkP_coe : (kP : ℕ) = k := rfl
        have hr_k : jacoReach kP = (n : ℕ) := by
          rw [jacoReach_eq_add_outDegree, hkP_coe, ih k hk_lt kP rfl,
            ← fibSuccShift_eq_add_sum_zeckendorf_fib_pred k, hk_shift, hnm]
        rw [jacoInfOutDegree_of_jacoReach_eq hr_k, hkP_coe, ← hk_shift,
          Nat.zeckendorf_fibSuccShift, List.map_map]
        have hmap : ((fun i ↦ Nat.fib (i - 1)) ∘ (· + 1)) = Nat.fib := by ext i; simp
        rw [hmap, Nat.sum_zeckendorf_fib]

/-- **Bettina's Zeckendorf Out-Degree Theorem.** For every positive integer `n : ℕ+`, if
`Nat.zeckendorf n = [i₁, ..., iᵣ]` is the Zeckendorf representation of `n`, then the out-degree
$d^+(v_n)$ in $J_\infty(1)$ equals `∑_{j=1}^r F_{i_j - 1}`. -/
theorem jacoInfOutDegree_eq_sum_zeckendorf_fib_pred (n : ℕ+) :
    jacoInfOutDegree n = ((Nat.zeckendorf (n : ℕ)).map fun i ↦ Nat.fib (i - 1)).sum :=
  bettina_aux (n : ℕ) n rfl

/-- Representation-agnostic form of Bettina's Zeckendorf out-degree theorem: for any valid
Zeckendorf representation `l` summing to `n`, `jacoInfOutDegree n` sums `Nat.fib (i - 1)` over `l`.
-/
theorem jacoInfOutDegree_eq_sum_fib_pred_of_isZeckendorfRep {n : ℕ+} {l : List ℕ}
    (hl : l.IsZeckendorfRep) (hsum : (l.map Nat.fib).sum = (n : ℕ)) :
    jacoInfOutDegree n = (l.map fun i ↦ Nat.fib (i - 1)).sum := by
  rw [jacoInfOutDegree_eq_sum_zeckendorf_fib_pred, ← hsum, Nat.zeckendorf_sum_fib hl]

/-- **Carlitz–Knuth shift characterization of `jacoReach`.** For every `n : ℕ+`, the reach
`jacoReach n` in $J_\infty(1)$ coincides with `Nat.fibSuccShift (n : ℕ)`. -/
theorem jacoReach_eq_fibSuccShift (n : ℕ+) :
    jacoReach n = Nat.fibSuccShift (n : ℕ) := by
  rw [jacoReach_eq_add_outDegree, jacoInfOutDegree_eq_sum_zeckendorf_fib_pred,
    fibSuccShift_eq_add_sum_zeckendorf_fib_pred]

/-! ### 7. Fibonacci Jaco Graphs, Unconditional Additivity, and $(5, 5)$ Repair (Prop. 3.2) -/

private lemma jacoMaxDegree_eq_of_jacoReach_eq {K N : ℕ+} (hr : jacoReach K = (N : ℕ)) :
    jacoMaxDegree N = (K : ℕ) := by
  have hN2 : 2 ≤ N := by
    have hge : 2 ≤ jacoReach K := jacoReach_one ▸ jacoReach_strictMono.monotone (one_le : 1 ≤ K)
    change 2 ≤ (N : ℕ); omega
  rw [← primeJaconian_eq_jacoMaxDegree hN2, primeJaconian_eq_of_jacoReach_eq hr]

private lemma jaconianSet_eq_singleton_of_jacoReach_eq_of_two_notMem {K N : ℕ+}
    (hr : jacoReach K = (N : ℕ)) (hnot2 : 2 ∉ Nat.zeckendorf (K : ℕ)) :
    jaconianSet N = {K} := by
  have hN2 : 2 ≤ N := by
    have hge : 2 ≤ jacoReach K := jacoReach_one ▸ jacoReach_strictMono.monotone (one_le : 1 ≤ K)
    change 2 ≤ (N : ℕ); omega
  obtain ⟨u, hu⟩ := Nat.mem_range_fibSuccShift_iff.mpr hnot2
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun huz ↦ by
    subst huz; rw [Nat.fibSuccShift_zero] at hu; exact K.2.ne' hu.symm
  have hex : ∃ uP : ℕ+, jacoReach uP = (K : ℕ) :=
    ⟨⟨u, hu_pos⟩, (jacoReach_eq_fibSuccShift ⟨u, hu_pos⟩).trans hu⟩
  have hgt : (N : ℕ) + 1 < jacoReach (K + 1) := by
    rw [jacoReach_succ_of_exists_jacoReach hex, hr]; omega
  exact jaconianSet_eq_singleton_of_jacoReach_succ_gt hN2 (primeJaconian_eq_of_jacoReach_eq hr) hgt

private lemma four_le_of_three_le_fib {m : ℕ} (hm : 3 ≤ Nat.fib m) : 4 ≤ m := by
  by_contra hlt
  have hle : Nat.fib m ≤ Nat.fib 3 := Nat.fib_mono (by omega)
  have hf3 : Nat.fib 3 = 2 := rfl
  omega

private lemma isZeckendorfRep_pair {a b : ℕ} (hb : 2 ≤ b) (hab : b + 2 ≤ a) :
    ([a, b] : List ℕ).IsZeckendorfRep := by
  rw [List.isZeckendorfRep_cons_iff]
  exact ⟨by omega, by simp [hab], List.isZeckendorfRep_singleton_iff.mpr hb⟩

/-- For every `4 ≤ n` (`3 ≤ Nat.fib n`), the maximum degree of $J_{F_n}(1)$ equals $F_{n-1}$. -/
theorem jacoMaxDegree_fib {n : ℕ} (hn : 4 ≤ n) :
    jacoMaxDegree ⟨Nat.fib n, Nat.fib_pos.mpr (by omega)⟩ = Nat.fib (n - 1) := by
  let tP : ℕ+ := ⟨Nat.fib (n - 1), Nat.fib_pos.mpr (by omega)⟩
  let hP : ℕ+ := ⟨Nat.fib n, Nat.fib_pos.mpr (by omega)⟩
  have hr : jacoReach tP = (hP : ℕ) := by
    rw [jacoReach_eq_fibSuccShift]
    change Nat.fibSuccShift (Nat.fib (n - 1)) = Nat.fib n
    rw [Nat.fibSuccShift_fib (by omega), show n - 1 + 1 = n by omega]
  exact (jacoMaxDegree_eq_of_jacoReach_eq hr : jacoMaxDegree hP = (tP : ℕ))

/-- For every `4 ≤ n` (`3 ≤ Nat.fib n`), $J_{F_n}(1)$ has the unique Jaconian vertex $v_{F_{n-1}}$.
-/
theorem jaconianSet_fib {n : ℕ} (hn : 4 ≤ n) :
    jaconianSet ⟨Nat.fib n, Nat.fib_pos.mpr (by omega)⟩ =
      {⟨Nat.fib (n - 1), Nat.fib_pos.mpr (by omega)⟩} := by
  let tP : ℕ+ := ⟨Nat.fib (n - 1), Nat.fib_pos.mpr (by omega)⟩
  let hP : ℕ+ := ⟨Nat.fib n, Nat.fib_pos.mpr (by omega)⟩
  have hr : jacoReach tP = (hP : ℕ) := by
    rw [jacoReach_eq_fibSuccShift]
    change Nat.fibSuccShift (Nat.fib (n - 1)) = Nat.fib n
    rw [Nat.fibSuccShift_fib (by omega), show n - 1 + 1 = n by omega]
  have hnot2 : 2 ∉ Nat.zeckendorf (tP : ℕ) := by
    change 2 ∉ Nat.zeckendorf (Nat.fib (n - 1))
    rw [Nat.zeckendorf_fib (by omega)]
    simp [show 2 ≠ n - 1 by omega]
  exact jaconianSet_eq_singleton_of_jacoReach_eq_of_two_notMem hr hnot2

private lemma reach_fib_pred_add_fib_pred {n m : ℕ} (hn : 5 ≤ n) (hm : 4 ≤ m) :
    let K : ℕ+ := ⟨Nat.fib (n - 1) + Nat.fib (m - 1),
      Nat.add_pos_left (Nat.fib_pos.mpr (by omega)) _⟩
    jacoReach K = Nat.fib n + Nat.fib m ∧
      (¬ (n = 5 ∧ m = 5) → 2 ∉ Nat.zeckendorf (K : ℕ)) := by
  intro K
  have hK_coe : (K : ℕ) = Nat.fib (n - 1) + Nat.fib (m - 1) := rfl
  rw [jacoReach_eq_fibSuccShift, hK_coe]
  rcases (by omega : m + 2 ≤ n ∨ n + 2 ≤ m ∨ m = n + 1 ∨ n = m + 1 ∨ n = m) with
    hmn2 | hnm2 | rfl | rfl | rfl
  · have hrep := isZeckendorfRep_pair (a := n - 1) (b := m - 1) (by omega) (by omega)
    have hsum : (([n - 1, m - 1] : List ℕ).map Nat.fib).sum = Nat.fib (n - 1) + Nat.fib (m - 1) :=
      by simp
    have hz : Nat.zeckendorf (Nat.fib (n - 1) + Nat.fib (m - 1)) = [n - 1, m - 1] :=
      hsum ▸ Nat.zeckendorf_sum_fib hrep
    refine ⟨?_, fun _ ↦ by rw [hz]; simp [show 2 ≠ n - 1 by omega, show 2 ≠ m - 1 by omega]⟩
    rw [Nat.fibSuccShift_def, hz]
    simp [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega]
  · have hrep := isZeckendorfRep_pair (a := m - 1) (b := n - 1) (by omega) (by omega)
    have hsum : (([m - 1, n - 1] : List ℕ).map Nat.fib).sum =
        Nat.fib (n - 1) + Nat.fib (m - 1) := by
      change Nat.fib (m - 1) + (Nat.fib (n - 1) + 0) = Nat.fib (n - 1) + Nat.fib (m - 1); omega
    have hz : Nat.zeckendorf (Nat.fib (n - 1) + Nat.fib (m - 1)) = [m - 1, n - 1] :=
      hsum ▸ Nat.zeckendorf_sum_fib hrep
    refine ⟨?_, fun _ ↦ by rw [hz]; simp [show 2 ≠ m - 1 by omega, show 2 ≠ n - 1 by omega]⟩
    rw [Nat.fibSuccShift_def, hz]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show m - 1 + 1 = m by omega, show n - 1 + 1 = n by omega]
    omega
  · have hK_eq : Nat.fib (n - 1) + Nat.fib (n + 1 - 1) = Nat.fib (n + 1) := by
      have hstep : Nat.fib ((n - 1) + 2) = Nat.fib (n - 1) + Nat.fib ((n - 1) + 1) :=
        Nat.fib_add_two
      rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hstep
      simpa using hstep.symm
    rw [hK_eq]
    refine ⟨?_, fun _ ↦ by rw [Nat.zeckendorf_fib (by omega)]; simp [show 2 ≠ n + 1 by omega]⟩
    rw [Nat.fibSuccShift_fib (by omega)]; exact Nat.fib_add_two
  · have hK_eq : Nat.fib (m + 1 - 1) + Nat.fib (m - 1) = Nat.fib (m + 1) := by
      have hstep : Nat.fib ((m - 1) + 2) = Nat.fib (m - 1) + Nat.fib ((m - 1) + 1) :=
        Nat.fib_add_two
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hstep
      change Nat.fib m + Nat.fib (m - 1) = Nat.fib (m + 1); omega
    rw [hK_eq]
    refine ⟨?_, fun _ ↦ by rw [Nat.zeckendorf_fib (by omega)]; simp [show 2 ≠ m + 1 by omega]⟩
    rw [Nat.fibSuccShift_fib (by omega)]
    have hstep : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    change Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m; omega
  · have hf1 : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) := by
      have hstep : Nat.fib ((n - 3) + 2) = Nat.fib (n - 3) + Nat.fib ((n - 3) + 1) :=
        Nat.fib_add_two
      rwa [show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at hstep
    have hf2 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
      have hstep : Nat.fib ((n - 2) + 2) = Nat.fib (n - 2) + Nat.fib ((n - 2) + 1) :=
        Nat.fib_add_two
      rwa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hstep
    have hf3 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
      have hstep : Nat.fib ((n - 1) + 2) = Nat.fib (n - 1) + Nat.fib ((n - 1) + 1) :=
        Nat.fib_add_two
      rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hstep
    have hrep := isZeckendorfRep_pair (a := n) (b := n - 3) (by omega) (by omega)
    have hsum : (([n, n - 3] : List ℕ).map Nat.fib).sum = Nat.fib (n - 1) + Nat.fib (n - 1) := by
      change Nat.fib n + (Nat.fib (n - 3) + 0) = Nat.fib (n - 1) + Nat.fib (n - 1); omega
    have hz : Nat.zeckendorf (Nat.fib (n - 1) + Nat.fib (n - 1)) = [n, n - 3] :=
      hsum ▸ Nat.zeckendorf_sum_fib hrep
    refine ⟨?_, fun hne ↦ ?_⟩
    · rw [Nat.fibSuccShift_def, hz]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show n - 3 + 1 = n - 2 by omega]; omega
    · have hn6 : 6 ≤ n := by omega
      rw [hz]; simp [show 2 ≠ n by omega, show 2 ≠ n - 3 by omega]

/-- **Unconditional Fibonacci maximum-degree additivity.** For Fibonacci numbers `t = Nat.fib (n -
1) ≥ 3`, `h = Nat.fib n ≥ 3`, and `l = Nat.fib m ≥ 3`, `jacoMaxDegree (h + l) = jacoMaxDegree h +
jacoMaxDegree l` holds unconditionally (including when `n = m`, without assuming the false
`ConjecturedMaxDegreeAddFormula`). -/
theorem jacoMaxDegree_fib_add_fib {n m : ℕ} (ht : 3 ≤ Nat.fib (n - 1)) (hh : 3 ≤ Nat.fib n)
    (hl : 3 ≤ Nat.fib m) :
    let hP : ℕ+ := ⟨Nat.fib n, by omega⟩
    let lP : ℕ+ := ⟨Nat.fib m, by omega⟩
    jacoMaxDegree (hP + lP) = jacoMaxDegree hP + jacoMaxDegree lP := by
  intro hP lP
  have hn5 : 5 ≤ n := by have := four_le_of_three_le_fib ht; omega
  have hm4 : 4 ≤ m := four_le_of_three_le_fib hl
  let K : ℕ+ := ⟨Nat.fib (n - 1) + Nat.fib (m - 1),
    Nat.add_pos_left (Nat.fib_pos.mpr (by omega)) _⟩
  obtain ⟨hr, _⟩ := reach_fib_pred_add_fib_pred hn5 hm4
  have hr' : jacoReach K = ((hP + lP : ℕ+) : ℕ) := hr
  have hmax : jacoMaxDegree (hP + lP) = Nat.fib (n - 1) + Nat.fib (m - 1) :=
    jacoMaxDegree_eq_of_jacoReach_eq hr'
  have hh_eq : hP = ⟨Nat.fib n, Nat.fib_pos.mpr (by omega)⟩ := rfl
  have hl_eq : lP = ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩ := rfl
  rw [hmax, hh_eq, hl_eq, jacoMaxDegree_fib (by omega), jacoMaxDegree_fib hm4]

/-- Counterexample to uniqueness of the Jaconian vertex of $J_{F_n + F_m}(1)$ at `n = m = 5`
(`t = Nat.fib 4 = 3 ≥ 3`, `h = l = Nat.fib 5 = 5 ≥ 3`): `jaconianSet (5 + 5) = {6, 7} ≠ {6}`. -/
theorem counterexample_jaconianSet_fib_add_fib_five_five :
    let f5 : ℕ+ := ⟨Nat.fib 5, by decide⟩
    3 ≤ Nat.fib (5 - 1) ∧ 3 ≤ Nat.fib 5 ∧
      jaconianSet (f5 + f5) = {6, 7} ∧
      jaconianSet (f5 + f5) ≠
        {(⟨jacoMaxDegree f5 + jacoMaxDegree f5,
          Nat.add_pos_left (jacoMaxDegree_pos_of_two_le (by change 2 ≤ Nat.fib 5; decide)) _⟩ :
          ℕ+)} := by
  intro f5
  have hset : jaconianSet (f5 + f5) = {6, 7} := by
    have hf5 : f5 = 5 := PNat.eq rfl
    have h10 : ((5 : ℕ+) + 5) = 10 := rfl
    rw [hf5, h10, jaconianSet_ten]
  refine ⟨by decide, by decide, hset, fun heq ↦ ?_⟩
  have h6 : (6 : ℕ+) ∈ jaconianSet (f5 + f5) := by rw [hset]; decide
  have h7 : (7 : ℕ+) ∈ jaconianSet (f5 + f5) := by rw [hset]; decide
  have h6' := Finset.mem_singleton.mp (heq ▸ h6)
  have h7' := Finset.mem_singleton.mp (heq ▸ h7)
  exact absurd (h6'.trans h7'.symm) (by decide)

/-- **Sharp repaired Jaconian-set formula for sums of Fibonacci orders.** For all `n, m : ℕ` with
`3 ≤ Nat.fib (n - 1)`, `3 ≤ Nat.fib n`, `3 ≤ Nat.fib m`, and `¬ (Nat.fib n = 5 ∧ Nat.fib m = 5)`,
$J_{F_n + F_m}(1)$ has the unique Jaconian vertex `jacoMaxDegree F_n + jacoMaxDegree F_m`. -/
theorem jaconianSet_fib_add_fib_of_not_five_five {n m : ℕ} (ht : 3 ≤ Nat.fib (n - 1))
    (hh : 3 ≤ Nat.fib n) (hl : 3 ≤ Nat.fib m)
    (hne55 : ¬ (Nat.fib n = 5 ∧ Nat.fib m = 5)) :
    let hP : ℕ+ := ⟨Nat.fib n, by omega⟩
    let lP : ℕ+ := ⟨Nat.fib m, by omega⟩
    jaconianSet (hP + lP) =
      {⟨jacoMaxDegree hP + jacoMaxDegree lP,
        Nat.add_pos_left (jacoMaxDegree_pos_of_two_le (by change 2 ≤ Nat.fib n; omega)) _⟩} := by
  intro hP lP
  have hn5 : 5 ≤ n := by have := four_le_of_three_le_fib ht; omega
  have hm4 : 4 ≤ m := four_le_of_three_le_fib hl
  have hnm55 : ¬ (n = 5 ∧ m = 5) := by rintro ⟨rfl, rfl⟩; exact hne55 ⟨rfl, rfl⟩
  let K : ℕ+ := ⟨Nat.fib (n - 1) + Nat.fib (m - 1),
    Nat.add_pos_left (Nat.fib_pos.mpr (by omega)) _⟩
  obtain ⟨hr, hnot2⟩ := reach_fib_pred_add_fib_pred hn5 hm4
  have hr' : jacoReach K = ((hP + lP : ℕ+) : ℕ) := hr
  rw [jaconianSet_eq_singleton_of_jacoReach_eq_of_two_notMem hr' (hnot2 hnm55)]
  congr 1
  apply PNat.eq
  have hh_eq : hP = ⟨Nat.fib n, Nat.fib_pos.mpr (by omega)⟩ := rfl
  have hl_eq : lP = ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩ := rfl
  change Nat.fib (n - 1) + Nat.fib (m - 1) = jacoMaxDegree hP + jacoMaxDegree lP
  rw [hh_eq, hl_eq, jacoMaxDegree_fib (by omega), jacoMaxDegree_fib hm4]

/-- Immediate corollary for distinct Fibonacci orders `Nat.fib n ≠ Nat.fib m`. -/
theorem jaconianSet_fib_add_fib_of_ne {n m : ℕ} (ht : 3 ≤ Nat.fib (n - 1)) (hh : 3 ≤ Nat.fib n)
    (hl : 3 ≤ Nat.fib m) (hne : Nat.fib n ≠ Nat.fib m) :
    let hP : ℕ+ := ⟨Nat.fib n, by omega⟩
    let lP : ℕ+ := ⟨Nat.fib m, by omega⟩
    jaconianSet (hP + lP) =
      {⟨jacoMaxDegree hP + jacoMaxDegree lP,
        Nat.add_pos_left (jacoMaxDegree_pos_of_two_le (by change 2 ≤ Nat.fib n; omega)) _⟩} :=
  jaconianSet_fib_add_fib_of_not_five_five ht hh hl fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)

/-! ### 8. Exact Beatty Partition for $\Delta(J_{5k}(1))$ (Open Problem 1) -/

/-- On the initial partition block $P_0 = \{1, \dots, 44\}$ (`1 ≤ k ≤ 8`), every multiple `5 * k`
satisfies `jacoMaxDegree (5 * k) = 3 * k`. -/
theorem jacoMaxDegree_five_mul_P0 {k : ℕ+} (hk : 5 * (k : ℕ) ≤ 44) :
    jacoMaxDegree (5 * k) = 3 * (k : ℕ) := by
  rw [jacoMaxDegree_eq_iff_quad]
  have hcoe : ((5 * k : ℕ+) : ℕ) = 5 * (k : ℕ) := rfl
  rw [hcoe]
  have hk1 : 1 ≤ (k : ℕ) := k.2
  have hk8 : (k : ℕ) ≤ 8 := by omega
  refine ⟨⟨by omega, by nlinarith⟩, .inr (by nlinarith)⟩

/-- On the second partition block $P_1 = \{45, \dots, 99\}$ (`9 ≤ k ≤ 19`), every multiple `5 * k`
satisfies `jacoMaxDegree (5 * k) = 3 * k + 1`. -/
theorem jacoMaxDegree_five_mul_P1 {k : ℕ+} (hlo : 45 ≤ 5 * (k : ℕ)) (hhi : 5 * (k : ℕ) ≤ 99) :
    jacoMaxDegree (5 * k) = 3 * (k : ℕ) + 1 := by
  rw [jacoMaxDegree_eq_iff_quad]
  have hcoe : ((5 * k : ℕ+) : ℕ) = 5 * (k : ℕ) := rfl
  rw [hcoe]
  have hk9 : 9 ≤ (k : ℕ) := by omega
  have hk19 : (k : ℕ) ≤ 19 := by omega
  refine ⟨⟨by omega, by nlinarith⟩, .inr (by nlinarith)⟩

/-- Exact closed-form Beatty partition criterion for all `k : ℕ+` and all offsets `r : ℕ`:
`jacoMaxDegree (5 * k) = 3 * k + r` holds if and only if
`⌊((5 * k : ℝ) + 2) / Real.goldenRatio⌋₊ = 3 * k + r + 1`. -/
theorem jacoMaxDegree_five_mul_eq_iff (k : ℕ+) (r : ℕ) :
    jacoMaxDegree (5 * k) = 3 * (k : ℕ) + r ↔
      ⌊((5 * (k : ℕ) : ℝ) + 2) / Real.goldenRatio⌋₊ = 3 * (k : ℕ) + r + 1 := by
  rw [jacoMaxDegree_eq_floor_div_goldenRatio_sub_one]
  have hcast : ((5 * k : ℕ+) : ℝ) = 5 * (k : ℝ) := by
    change ((5 * (k : ℕ) : ℕ) : ℝ) = 5 * (k : ℝ)
    push_cast; rfl
  rw [hcast]
  have hge1 : 1 ≤ ⌊(5 * (k : ℝ) + 2) / Real.goldenRatio⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ Real.goldenRatio_pos]
    have h2 := Real.goldenRatio_lt_two
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.2
    linarith
  omega

end Papers.arxiv_1404_0484
