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

public import PaperLib.Combinatorics.Enumerative.TrinomialTriangle

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hockey Stick Theorem in the Trinomial Triangle and Pascal's Pyramid

This module formalizes the trinomial-triangle hockey stick theorem and its Pascal-pyramid
multinomial translation from Sima Mehri, *The Hockey Stick Theorems in Pascal and Trinomial
Triangles* (`arXiv:1404.5106v2`), stated on the canonical `PaperLib.Nat.trinomialTriangle` and
`Nat.multinomial` carriers.

## Main declarations

- `Papers.«arxiv-1404.5106».trinomial_hockey_stick`: for all $n, k \in \mathbb{N}$,
  $\sum_{i=0}^{k} \binom{n + i}{n}_2 = \sum_{s=0}^{\lfloor k/2 \rfloor} (-1)^s
  \binom{n + k + 1}{n + 2s + 1}_2$, proved by induction on $k$ via the alternating telescoping
  bracket identity and the three-term trinomial triangle recurrence.
- `Papers.«arxiv-1404.5106».trinomial_hockey_stick_example_one_four`: the $n = 1, k = 4$ example
  $1 + 2 + 6 + 16 + 45 = 90 - 21 + 1$ from Figure 4 (with coefficient placement shown in Figure 3).
- `Papers.«arxiv-1404.5106».pascal_pyramid_hockey_stick`: translation of the trinomial hockey
  stick theorem into three-part multinomial coefficients of Pascal's pyramid:
  $\sum_{i=0}^{k} \sum_{2r + s = 2n + i,\, n \le r} \binom{n + i}{r, s, r - n}
  = \sum_{j=0}^{\lfloor k/2 \rfloor} (-1)^j
  \sum_{2r + s = 2n + k + 2j + 2,\, n + 2j + 1 \le r}
  \binom{n + k + 1}{r, s, r - n - 2j - 1}$.
- `Papers.«arxiv-1404.5106».pascal_pyramid_hockey_stick_example_one_four`: concrete evaluation
  of the Pascal-pyramid identity at $n = 1, k = 4$.

## Source correspondence

Source file: `hockeys.tex` (`arXiv:1404.5106v2`):

- Trinomial triangle recurrence, symmetry, and polynomial/Laurent definitions
  (`hockeys.tex:130-136`, Figure 3 at `hockeys.tex:137-148`, citing Andrews [1]): supplied by
  `PaperLib.Combinatorics.Enumerative.TrinomialTriangle` (`PaperLib.Nat.trinomialTriangle_succ`,
  `PaperLib.Nat.trinomialTriangle_neg`,
  `PaperLib.Nat.trinomialTriangle_eq_coeff_polynomial_of_nonneg`,
  `PaperLib.Nat.one_add_T_add_T_inv_pow_eq_sum`).
- Theorem 1.3 and Eq. (2) (`hockeys.tex:152-157`, proved `hockeys.tex:237-244`):
  `Papers.«arxiv-1404.5106».trinomial_hockey_stick`.
- Figure 4 (`hockeys.tex:160-220`):
  `Papers.«arxiv-1404.5106».trinomial_hockey_stick_example_one_four`.
- Section 2 Pascal-pyramid translation (`hockeys.tex:245-246`):
  `Papers.«arxiv-1404.5106».pascal_pyramid_hockey_stick`,
  `Papers.«arxiv-1404.5106».pascal_pyramid_hockey_stick_example_one_four`.

## Formalization notes

In `pascal_pyramid_hockey_stick`, the standard multinomial nonnegativity constraints $n \le r$ and
$n + 2j + 1 \le r$ (together with exact `Finset.range` bounding boxes) are stated explicitly so
that `ℕ` subtraction never truncates.
-/

public section

namespace Papers.arxiv_1404_5106

open Finset

namespace PaperLib.Nat
export _root_.Nat (trinomialTriangle)
end PaperLib.Nat

private lemma trinomial_bracket_step (n k s : ℕ) :
    let b : ℕ → ℤ := fun m ↦
      (-1 : ℤ) ^ m * (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * m : ℕ) : ℤ) : ℤ)
    b s - b (s + 1) +
        (-1 : ℤ) ^ s *
          (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ) =
      (-1 : ℤ) ^ s *
        (PaperLib.Nat.trinomialTriangle (n + k + 2) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ) := by
  intro b
  dsimp only [b]
  have hrec := Nat.trinomialTriangle_succ (n + k + 1) ((n + 2 * s + 1 : ℕ) : ℤ)
  have h1 : ((n + 2 * s + 1 : ℕ) : ℤ) - 1 = ((n + 2 * s : ℕ) : ℤ) := by omega
  have h2 : ((n + 2 * s + 1 : ℕ) : ℤ) + 1 = ((n + 2 * (s + 1) : ℕ) : ℤ) := by omega
  rw [h1, h2] at hrec
  have hrecZ :
      (PaperLib.Nat.trinomialTriangle (n + k + 2) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ) =
        (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * s : ℕ) : ℤ) : ℤ) +
        (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ) +
        (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * (s + 1) : ℕ) : ℤ) : ℤ) := by
    exact_mod_cast hrec
  rw [hrecZ, pow_succ]
  ring

/-- The Hockey Stick Theorem in the Trinomial Triangle: for all $n, k \in \mathbb{N}$,
$\sum_{i=0}^{k} \binom{n + i}{n}_2 = \sum_{s=0}^{\lfloor k/2 \rfloor} (-1)^s
\binom{n + k + 1}{n + 2s + 1}_2$. -/
theorem trinomial_hockey_stick (n k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (PaperLib.Nat.trinomialTriangle (n + i) (n : ℤ) : ℤ)) =
      ∑ s ∈ Finset.range (k / 2 + 1),
        (-1 : ℤ) ^ s *
          (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, add_zero, Nat.zero_div, pow_zero, one_mul,
      mul_zero, Nat.trinomialTriangle_self, Nat.cast_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    let b : ℕ → ℤ := fun m ↦
      (-1 : ℤ) ^ m * (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * m : ℕ) : ℤ) : ℤ)
    have hb0 : b 0 = (PaperLib.Nat.trinomialTriangle (n + (k + 1)) (n : ℤ) : ℤ) := by
      simp [b, Nat.add_assoc]
    have htele :
        ∑ s ∈ Finset.range (k / 2 + 1), (b s - b (s + 1)) = b 0 - b (k / 2 + 1) :=
      Finset.sum_range_sub' b (k / 2 + 1)
    have hsum :
        (∑ s ∈ Finset.range (k / 2 + 1), (b s - b (s + 1))) +
          (∑ s ∈ Finset.range (k / 2 + 1),
            (-1 : ℤ) ^ s *
              (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ)) =
        ∑ s ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ s *
            (PaperLib.Nat.trinomialTriangle (n + k + 2) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ trinomial_bracket_step n k s
    have hmain :
        (∑ s ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ s *
            (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ)) +
          (PaperLib.Nat.trinomialTriangle (n + (k + 1)) (n : ℤ) : ℤ) =
        (∑ s ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ s *
            (PaperLib.Nat.trinomialTriangle (n + k + 2) ((n + 2 * s + 1 : ℕ) : ℤ) : ℤ)) +
          b (k / 2 + 1) := by
      rw [← hb0]
      linarith
    have hrow : n + (k + 1) + 1 = n + k + 2 := by omega
    rw [hmain, hrow]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv1 : (m + m) / 2 = m := by omega
      have hdiv2 : (m + m + 1) / 2 = m := by omega
      have htail : b (m + 1) = 0 := by
        dsimp only [b]
        rw [Nat.trinomialTriangle_eq_zero_of_gt (by omega), Nat.cast_zero, mul_zero]
      rw [hdiv1, hdiv2, htail, add_zero]
    · have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have htail :
          b (m + 1) =
            (-1 : ℤ) ^ (m + 1) *
              (PaperLib.Nat.trinomialTriangle (n + (2 * m + 1) + 2)
                ((n + 2 * (m + 1) + 1 : ℕ) : ℤ) : ℤ) := by
        dsimp only [b]
        have heq1 : ((n + 2 * (m + 1) : ℕ) : ℤ) = ((n + (2 * m + 1) + 1 : ℕ) : ℤ) := by omega
        have heq2 : ((n + 2 * (m + 1) + 1 : ℕ) : ℤ) = ((n + (2 * m + 1) + 2 : ℕ) : ℤ) := by omega
        rw [heq1, heq2, Nat.trinomialTriangle_self, Nat.trinomialTriangle_self]
      rw [hdiv1, hdiv2, htail, ← Finset.sum_range_succ]

/-- Concrete example from Figure 4 (`n = 1, k = 4`, using the coefficient placement in Figure 3):
$\binom{1}{1}_2 + \binom{2}{1}_2 + \binom{3}{1}_2 + \binom{4}{1}_2 + \binom{5}{1}_2
= 1 + 2 + 6 + 16 + 45 = 90 - 21 + 1
= \binom{6}{2}_2 - \binom{6}{4}_2 + \binom{6}{6}_2$. -/
theorem trinomial_hockey_stick_example_one_four :
    PaperLib.Nat.trinomialTriangle 1 1 = 1 ∧
    PaperLib.Nat.trinomialTriangle 2 1 = 2 ∧
    PaperLib.Nat.trinomialTriangle 3 1 = 6 ∧
    PaperLib.Nat.trinomialTriangle 4 1 = 16 ∧
    PaperLib.Nat.trinomialTriangle 5 1 = 45 ∧
    PaperLib.Nat.trinomialTriangle 6 2 = 90 ∧
    PaperLib.Nat.trinomialTriangle 6 4 = 21 ∧
    PaperLib.Nat.trinomialTriangle 6 6 = 1 ∧
    (∑ i ∈ Finset.range 5, (PaperLib.Nat.trinomialTriangle (1 + i) 1 : ℤ)) = 70 ∧
    (∑ s ∈ Finset.range 3,
      (-1 : ℤ) ^ s * (PaperLib.Nat.trinomialTriangle 6 ((2 + 2 * s : ℕ) : ℤ) : ℤ)) = 70 := by
  obtain ⟨_, h11, h21, h31, h41, h51, h62, h64, h66⟩ := Nat.trinomialTriangle_small_values
  refine ⟨h11, h21, h31, h41, h51, h62, h64, h66, ?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [h11, h21, h31, h41, h51]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [h62, h64, h66]

/-- Translation of the trinomial hockey stick theorem into Pascal's pyramid via three-part
multinomial coefficients: for all $n, k \in \mathbb{N}$,
$\sum_{i=0}^{k} \sum_{2r + s = 2n + i,\, n \le r} \binom{n + i}{r, s, r - n}
= \sum_{j=0}^{\lfloor k/2 \rfloor} (-1)^j
\sum_{2r + s = 2n + k + 2j + 2,\, n + 2j + 1 \le r}
\binom{n + k + 1}{r, s, r - n - 2j - 1}$.
Every nonnegative integer pair $(r, s)$ satisfying the linear and nonnegativity constraints lies
in the respective `Finset.range` bounding box by `PaperLib.Nat.mem_trinomial_pairs_iff`. -/
theorem pascal_pyramid_hockey_stick (n k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      ∑ p ∈ (Finset.range (n + i + 1) ×ˢ Finset.range (n + i + 1)).filter
          (fun p ↦ 2 * p.1 + p.2 = 2 * n + i ∧ n ≤ p.1),
        (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - n] : ℤ)) =
    ∑ j ∈ Finset.range (k / 2 + 1),
      (-1 : ℤ) ^ j *
        ∑ p ∈ (Finset.range (n + k + 2) ×ˢ Finset.range (n + k + 2)).filter
            (fun p ↦ 2 * p.1 + p.2 = 2 * n + k + 2 * j + 2 ∧ n + 2 * j + 1 ≤ p.1),
          (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - n - 2 * j - 1] : ℤ) := by
  have h := trinomial_hockey_stick n k
  have hlhs :
      (∑ i ∈ Finset.range (k + 1), (PaperLib.Nat.trinomialTriangle (n + i) (n : ℤ) : ℤ)) =
        ∑ i ∈ Finset.range (k + 1),
          ∑ p ∈ (Finset.range (n + i + 1) ×ˢ Finset.range (n + i + 1)).filter
              (fun p ↦ 2 * p.1 + p.2 = 2 * n + i ∧ n ≤ p.1),
            (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - n] : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.trinomialTriangle_eq_sum_multinomial (n + i) n, Nat.cast_sum]
    have heq : n + i + n = 2 * n + i := by omega
    simp only [heq]
  have hrhs :
      (∑ j ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ j *
            (PaperLib.Nat.trinomialTriangle (n + k + 1) ((n + 2 * j + 1 : ℕ) : ℤ) : ℤ)) =
        ∑ j ∈ Finset.range (k / 2 + 1),
          (-1 : ℤ) ^ j *
            ∑ p ∈ (Finset.range (n + k + 2) ×ˢ Finset.range (n + k + 2)).filter
                (fun p ↦ 2 * p.1 + p.2 = 2 * n + k + 2 * j + 2 ∧ n + 2 * j + 1 ≤ p.1),
              (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - n - 2 * j - 1] : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.trinomialTriangle_eq_sum_multinomial (n + k + 1) (n + 2 * j + 1),
      Nat.cast_sum]
    congr 1
    have hsum : n + k + 1 + (n + 2 * j + 1) = 2 * n + k + 2 * j + 2 := by omega
    simp only [hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : p.1 - (n + 2 * j + 1) = p.1 - n - 2 * j - 1 := by omega
    rw [hsub]
  rw [← hlhs, ← hrhs]
  exact h

/-- Concrete evaluation of `pascal_pyramid_hockey_stick` at `n = 1, k = 4`, showing both sides
evaluate to `70`. -/
theorem pascal_pyramid_hockey_stick_example_one_four :
    (∑ i ∈ Finset.range 5,
      ∑ p ∈ (Finset.range (1 + i + 1) ×ˢ Finset.range (1 + i + 1)).filter
          (fun p ↦ 2 * p.1 + p.2 = 2 * 1 + i ∧ 1 ≤ p.1),
        (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - 1] : ℤ)) = 70 ∧
    (∑ j ∈ Finset.range 3,
      (-1 : ℤ) ^ j *
        ∑ p ∈ (Finset.range 7 ×ˢ Finset.range 7).filter
            (fun p ↦ 2 * p.1 + p.2 = 2 * 1 + 4 + 2 * j + 2 ∧ 1 + 2 * j + 1 ≤ p.1),
          (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - 1 - 2 * j - 1] : ℤ)) = 70 := by
  have hlhs :
      (∑ i ∈ Finset.range 5,
        ∑ p ∈ (Finset.range (1 + i + 1) ×ˢ Finset.range (1 + i + 1)).filter
            (fun p ↦ 2 * p.1 + p.2 = 2 * 1 + i ∧ 1 ≤ p.1),
          (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - 1] : ℤ)) = 70 := by
    have hconv :
        (∑ i ∈ Finset.range 5,
          ∑ p ∈ (Finset.range (1 + i + 1) ×ˢ Finset.range (1 + i + 1)).filter
              (fun p ↦ 2 * p.1 + p.2 = 2 * 1 + i ∧ 1 ≤ p.1),
            (Nat.multinomial Finset.univ ![p.1, p.2, p.1 - 1] : ℤ)) =
        ∑ i ∈ Finset.range 5, (PaperLib.Nat.trinomialTriangle (1 + i) 1 : ℤ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
      rw [h1, Nat.trinomialTriangle_eq_sum_multinomial (1 + i) 1, Nat.cast_sum]
      have heq : 1 + i + 1 = 2 * 1 + i := by omega
      simp only [heq]
    rw [hconv]
    exact trinomial_hockey_stick_example_one_four.2.2.2.2.2.2.2.2.1
  refine ⟨hlhs, ?_⟩
  rw [← pascal_pyramid_hockey_stick 1 4]
  exact hlhs

end Papers.arxiv_1404_5106
