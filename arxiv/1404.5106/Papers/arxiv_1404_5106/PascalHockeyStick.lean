module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sima Mehri, "The Hockey Stick Theorems in
   Pascal and Trinomial Triangles", arXiv:1404.5106 (v2), https://arxiv.org/abs/1404.5106.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The Hockey Stick Theorem in Pascal's Triangle

This module formalizes the Pascal-triangle hockey stick theorem and its specialization to
Hilton and Pedersen's Big Hockey Stick and Puck Theorem from Sima Mehri,
*The Hockey Stick Theorems in Pascal and Trinomial Triangles* (`arXiv:1404.5106v2`).

## Main declarations

- `Papers.«arxiv-1404.5106».pascal_hockey_stick`: for all $n, k \in \mathbb{N}$,
  $\sum_{i=0}^{k} \binom{n + 2i}{i} = \sum_{j=0}^{\lfloor k/2 \rfloor} (-1)^j
  \binom{n + 2k - j + 1}{k - 2j}$, proved by induction on $k$ via the alternating telescoping
  bracket identity and Pascal's recurrence.
- `Papers.«arxiv-1404.5106».big_hockey_stick_and_puck`: Hilton and Pedersen's Big Hockey Stick
  and Puck Theorem
  $\binom{n}{0} + \binom{n+2}{1} + \binom{n+4}{2} + \binom{n+6}{3}
  = \binom{n+7}{3} - \binom{n+6}{1}$, derived as the $k = 3$ specialization.
- `Papers.«arxiv-1404.5106».choose_add_six_one_le_choose_add_seven_three`,
  `Papers.«arxiv-1404.5106».big_hockey_stick_and_puck_nat`: non-truncating $\mathbb{N}$-valued
  form of the Big Hockey Stick and Puck Theorem.
- `Papers.«arxiv-1404.5106».pascal_hockey_stick_example_one_three`: the $n = 1, k = 3$ example
  $1 + 3 + 10 + 35 = 56 - 7$ from Figure 2.

## Source correspondence

Source file: `hockeys.tex` (`arXiv:1404.5106v2`):

- Theorem 1.1 (`hockeys.tex:52-55`, citing Hilton–Pedersen [2]; illustrated in Figure 1,
  `hockeys.tex:57-61`):
  `Papers.«arxiv-1404.5106».big_hockey_stick_and_puck`,
  `Papers.«arxiv-1404.5106».choose_add_six_one_le_choose_add_seven_three`,
  `Papers.«arxiv-1404.5106».big_hockey_stick_and_puck_nat`.
- Theorem 1.2 and Eq. (1) (`hockeys.tex:63-67`, proved `hockeys.tex:223-234`):
  `Papers.«arxiv-1404.5106».pascal_hockey_stick`.
- Figure 2 (`hockeys.tex:70-126`):
  `Papers.«arxiv-1404.5106».pascal_hockey_stick_example_one_three`.

## Formalization notes

The statement of Theorem 1.2 holds for all $n, k \in \mathbb{N}$ starting from the base case
$k = 0$ (where $\binom{n}{0} = \binom{n+1}{0} = 1$); at `hockeys.tex:224`, the proof prose writes
$k = 1$ with $\binom{n}{n} = \binom{n+1}{n+1} = 1$ for the base step, which does not affect the
theorem statement.
-/

public section

namespace Papers.arxiv_1404_5106

open Finset

private lemma pascal_bracket_step (n k j : ℕ) (hj : 2 * j ≤ k) :
    let a : ℕ → ℤ := fun m ↦
      (-1 : ℤ) ^ m *
        if 2 * m ≤ k + 1 then ((n + 2 * k - m + 2).choose (k + 1 - 2 * m) : ℤ) else 0
    a j - a (j + 1) + (-1 : ℤ) ^ j * ((n + 2 * k - j + 1).choose (k - 2 * j) : ℤ) =
      (-1 : ℤ) ^ j * ((n + 2 * (k + 1) - j + 1).choose (k + 1 - 2 * j) : ℤ) := by
  intro a
  have hj1 : 2 * j ≤ k + 1 := by omega
  have htop : n + 2 * (k + 1) - j + 1 = (n + 2 * k - j + 2) + 1 := by omega
  have hsign : -((-1 : ℤ) ^ (j + 1)) = (-1 : ℤ) ^ j := by
    rw [pow_succ]
    ring
  dsimp only [a]
  simp only [hj1, ↓reduceIte]
  by_cases h2 : 2 * (j + 1) ≤ k + 1
  · simp only [h2, ↓reduceIte]
    set d : ℕ := k - 2 * j - 1
    have hd0 : k + 1 - 2 * (j + 1) = d := by omega
    have hd1 : k - 2 * j = d + 1 := by omega
    have hd2 : k + 1 - 2 * j = d + 2 := by omega
    have htop1 : n + 2 * k - (j + 1) + 2 = n + 2 * k - j + 1 := by omega
    have htop2 : n + 2 * k - j + 2 = (n + 2 * k - j + 1) + 1 := by omega
    rw [hd0, hd1, hd2, htop1, htop]
    have hp1 :
        ((n + 2 * k - j + 1).choose d : ℤ) + ((n + 2 * k - j + 1).choose (d + 1) : ℤ) =
          ((n + 2 * k - j + 2).choose (d + 1) : ℤ) := by
      rw [htop2]
      exact_mod_cast (Nat.choose_succ_succ (n + 2 * k - j + 1) d).symm
    have hp2 :
        ((n + 2 * k - j + 2).choose (d + 1) : ℤ) + ((n + 2 * k - j + 2).choose (d + 2) : ℤ) =
          (((n + 2 * k - j + 2) + 1).choose (d + 2) : ℤ) := by
      exact_mod_cast (Nat.choose_succ_succ (n + 2 * k - j + 2) (d + 1)).symm
    calc
      (-1 : ℤ) ^ j * ((n + 2 * k - j + 2).choose (d + 2) : ℤ) -
          (-1 : ℤ) ^ (j + 1) * ((n + 2 * k - j + 1).choose d : ℤ) +
          (-1 : ℤ) ^ j * ((n + 2 * k - j + 1).choose (d + 1) : ℤ)
        = (-1 : ℤ) ^ j * (((n + 2 * k - j + 2).choose (d + 2) : ℤ) +
            (((n + 2 * k - j + 1).choose d : ℤ) +
              ((n + 2 * k - j + 1).choose (d + 1) : ℤ))) := by
          rw [pow_succ]; ring
      _ = (-1 : ℤ) ^ j * (((n + 2 * k - j + 2).choose (d + 2) : ℤ) +
            ((n + 2 * k - j + 2).choose (d + 1) : ℤ)) := by
          rw [hp1]
      _ = (-1 : ℤ) ^ j * (((n + 2 * k - j + 2) + 1).choose (d + 2) : ℤ) := by
          rw [add_comm ((n + 2 * k - j + 2).choose (d + 2) : ℤ), hp2]
  · simp only [h2, ↓reduceIte, mul_zero, sub_zero]
    have hk0 : k - 2 * j = 0 := by omega
    have hk1 : k + 1 - 2 * j = 1 := by omega
    rw [hk0, hk1, htop, Nat.choose_zero_right, Nat.cast_one]
    have hp2 :
        ((n + 2 * k - j + 2).choose 0 : ℤ) + ((n + 2 * k - j + 2).choose 1 : ℤ) =
          (((n + 2 * k - j + 2) + 1).choose 1 : ℤ) := by
      exact_mod_cast (Nat.choose_succ_succ (n + 2 * k - j + 2) 0).symm
    rw [Nat.choose_zero_right, Nat.cast_one] at hp2
    calc
      (-1 : ℤ) ^ j * ((n + 2 * k - j + 2).choose 1 : ℤ) + (-1 : ℤ) ^ j * 1
        = (-1 : ℤ) ^ j * (1 + ((n + 2 * k - j + 2).choose 1 : ℤ)) := by ring
      _ = (-1 : ℤ) ^ j * (((n + 2 * k - j + 2) + 1).choose 1 : ℤ) := by rw [hp2]

/-- The Hockey Stick Theorem in Pascal's Triangle: for all $n, k \in \mathbb{N}$,
$\sum_{i=0}^{k} \binom{n + 2i}{i} = \sum_{j=0}^{\lfloor k/2 \rfloor} (-1)^j
\binom{n + 2k - j + 1}{k - 2j}$. -/
theorem pascal_hockey_stick (n k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ((n + 2 * i).choose i : ℤ)) =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (-1 : ℤ) ^ j * ((n + 2 * k - j + 1).choose (k - 2 * j) : ℤ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    let a : ℕ → ℤ := fun m ↦
      (-1 : ℤ) ^ m *
        if 2 * m ≤ k + 1 then ((n + 2 * k - m + 2).choose (k + 1 - 2 * m) : ℤ) else 0
    have ha0 : a 0 = ((n + 2 * (k + 1)).choose (k + 1) : ℤ) := by
      simp [a, Nat.mul_add, Nat.add_assoc]
    have htele :
        ∑ j ∈ Finset.range (k / 2 + 1), (a j - a (j + 1)) = a 0 - a (k / 2 + 1) :=
      Finset.sum_range_sub' a (k / 2 + 1)
    have hsum :
        (∑ j ∈ Finset.range (k / 2 + 1), (a j - a (j + 1))) +
          (∑ j ∈ Finset.range (k / 2 + 1),
            (-1 : ℤ) ^ j * ((n + 2 * k - j + 1).choose (k - 2 * j) : ℤ)) =
        ∑ j ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ j * ((n + 2 * (k + 1) - j + 1).choose (k + 1 - 2 * j) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact pascal_bracket_step n k j (by omega)
    have hmain :
        (∑ j ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ j * ((n + 2 * k - j + 1).choose (k - 2 * j) : ℤ)) +
          ((n + 2 * (k + 1)).choose (k + 1) : ℤ) =
        (∑ j ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ j * ((n + 2 * (k + 1) - j + 1).choose (k + 1 - 2 * j) : ℤ)) +
          a (k / 2 + 1) := by
      rw [← ha0]
      omega
    rw [hmain]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv1 : (m + m) / 2 = m := by omega
      have hdiv2 : (m + m + 1) / 2 = m := by omega
      have htail : a (m + 1) = 0 := by
        dsimp only [a]
        have hnot : ¬ 2 * (m + 1) ≤ m + m + 1 := by omega
        simp [hnot]
      rw [hdiv1, hdiv2, htail, add_zero]
    · have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have htail :
          a (m + 1) =
            (-1 : ℤ) ^ (m + 1) *
              ((n + 2 * (2 * m + 1 + 1) - (m + 1) + 1).choose
                (2 * m + 1 + 1 - 2 * (m + 1)) : ℤ) := by
        dsimp only [a]
        have hle : 2 * (m + 1) ≤ 2 * m + 1 + 1 := by omega
        have hzero : 2 * m + 1 + 1 - 2 * (m + 1) = 0 := by omega
        simp only [hle, ↓reduceIte, hzero, Nat.choose_zero_right]
      rw [hdiv1, hdiv2, htail, ← Finset.sum_range_succ]

/-- Hilton and Pedersen's Big Hockey Stick and Puck Theorem: for every $n \in \mathbb{N}$,
$\binom{n}{0} + \binom{n+2}{1} + \binom{n+4}{2} + \binom{n+6}{3}
= \binom{n+7}{3} - \binom{n+6}{1}$. -/
theorem big_hockey_stick_and_puck (n : ℕ) :
    ((n.choose 0 : ℤ) + (n + 2).choose 1 + (n + 4).choose 2 + (n + 6).choose 3) =
      ((n + 7).choose 3 : ℤ) - (n + 6).choose 1 := by
  have h := pascal_hockey_stick n 3
  simp only [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) / 2 + 1 = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simpa only [mul_zero, add_zero, mul_one, Nat.reduceMul, Nat.sub_zero, Nat.sub_self, pow_zero,
    pow_one, one_mul, neg_one_mul, Nat.add_assoc, show n + 6 - 1 + 1 = n + 6 by omega,
    show (3 : ℕ) - 2 = 1 from rfl, sub_eq_add_neg] using h

/-- Non-truncation guard for the $\mathbb{N}$-valued Big Hockey Stick and Puck Theorem:
$\binom{n+6}{1} \le \binom{n+7}{3}$ for every $n \in \mathbb{N}$. -/
theorem choose_add_six_one_le_choose_add_seven_three (n : ℕ) :
    (n + 6).choose 1 ≤ (n + 7).choose 3 := by
  have h := big_hockey_stick_and_puck n
  omega

/-- The $\mathbb{N}$-valued form of Hilton and Pedersen's Big Hockey Stick and Puck Theorem
(with non-truncating subtraction verified by `choose_add_six_one_le_choose_add_seven_three`). -/
theorem big_hockey_stick_and_puck_nat (n : ℕ) :
    n.choose 0 + (n + 2).choose 1 + (n + 4).choose 2 + (n + 6).choose 3 =
      (n + 7).choose 3 - (n + 6).choose 1 := by
  have h := big_hockey_stick_and_puck n
  omega

/-- Concrete example from Figure 2 (`n = 1, k = 3`):
$\binom{1}{0} + \binom{3}{1} + \binom{5}{2} + \binom{7}{3} = 1 + 3 + 10 + 35 = 56 - 7
= \binom{8}{3} - \binom{7}{1}$. -/
theorem pascal_hockey_stick_example_one_three :
    (1 : ℕ).choose 0 = 1 ∧
    (3 : ℕ).choose 1 = 3 ∧
    (5 : ℕ).choose 2 = 10 ∧
    (7 : ℕ).choose 3 = 35 ∧
    (8 : ℕ).choose 3 = 56 ∧
    (7 : ℕ).choose 1 = 7 ∧
    (∑ i ∈ Finset.range 4, ((1 + 2 * i).choose i : ℤ)) = 49 ∧
    (∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * ((1 + 6 - j + 1).choose (3 - 2 * j) : ℤ)) = 49 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [← pascal_hockey_stick 1 3]
  decide

end Papers.arxiv_1404_5106
