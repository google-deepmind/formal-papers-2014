module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, C. A. Glass, Kamilla
   Rekvényi, and R. U. Schumacher, "Acyclic orientations and poly-Bernoulli numbers",
   arXiv:1412.3685v3, https://arxiv.org/abs/1412.3685 (submitted 2014, revised 2022).
   Original paper copyright (c) 2014–2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1412_3685.BipartiteCount
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stirling Log-Concavity and Unimodality of $a(K_{k, n-k})$ and $B_k^{(-(n-k))}$

This module formalizes Lemma 2.3 and Section 3.4 (Theorem 3.6, Corollary 3.7, Lemma 3.8, and
Lemma 3.9) of Cameron, Glass, Rekvényi, and Schumacher, *"Acyclic orientations and poly-Bernoulli
numbers"* (`arXiv:1412.3685v3`):

1. **Strict log-concavity of Stirling numbers of the second kind (Lemma 2.3)**:
   `stirlingSecond_sq_gt_mul` and `stirlingSecond_logConcave` prove
   $S(n - 1, k - 1)^2 > S(n - 1, k - 2) S(n - 1, k)$ for all $2 \le k \le n$ by direct induction on
   the Stirling recurrence, together with a boundary witness at $(n, k) = (2, 1)$.
2. **Stirling ratio monotonicity and product-shift inequalities (Lemmas 3.8 and 3.9)**:
   - `stirlingSecond_ratio_gt_add` and `stirlingSecond_ratio_strictAnti` formalize Lemma 3.8 in its
     intended `+` form for $2 \le k \le n - 1$, accompanied by
     `lemma3_8_literal_sign_counterexample` disproving the literal `-` sign slip at $(n, k) =
     (4, 3)$.
   - `stirlingSecond_mul_lt_of_shift` formalizes Lemma 3.9,
     $S(n_1 - m, k) S(n_2 + m, k) < S(n_1, k) S(n_2, k)$ under $n_1 \le n_2$, $1 \le m \le n_1 - 1$,
     and $2 \le k \le n_1$, alongside the non-strict version `stirlingSecond_mul_le_of_shift` valid
     for all $k \in \mathbb{N}$ and boundary counterexamples at $k = 1$ and $m = 0$.
3. **Unimodality and Turán maximality (Theorem 3.6 and Corollary 3.7)**:
   - `turanGraphTwoIsoCompleteBipartite` identifies Mathlib's canonical Turán graph
     `SimpleGraph.turanGraph n 2` with `completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))`.
   - `acyclicOrientationCount_completeBipartiteGraph_strictMono_left`,
     `acyclicOrientationCount_completeBipartiteGraph_le_turanGraph`,
     `acyclicOrientationCount_completeBipartiteGraph_lt_turanGraph_of_unbalanced`, and
     `isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph` establish Theorem 3.6.
   - `intPolyBernoulli_diag_le_balanced`, `intPolyBernoulli_diag_lt_balanced_of_unbalanced`, and
     `isUnimodalOn_intPolyBernoulli_diag` establish Corollary 3.7 for $B_k^{(-(n - k))}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

- Section 2, Lemma 2.3: `stirlingSecond_sq_gt_mul`, `stirlingSecond_logConcave`,
  `stirlingSecond_logConcave_boundary_counterexample`.
- Section 3.4, Lemma 3.8: `stirlingSecond_cross_gt`, `stirlingSecond_ratio_gt_add`,
  `stirlingSecond_ratio_strictAnti`, `lemma3_8_literal_sign_counterexample`.
- Section 3.4, Lemma 3.9: `stirlingSecond_mul_lt_of_shift_one`, `stirlingSecond_mul_lt_of_shift`,
  `stirlingSecond_mul_le_of_shift`, `lemma3_9_boundary_counterexamples`.
- Section 3.4, Theorem 3.6: `IsUnimodalOn`, `turanGraphTwoIsoCompleteBipartite`,
  `acyclicOrientationCount_turanGraph_two`,
  `acyclicOrientationCount_completeBipartiteGraph_strictMono_left`,
  `acyclicOrientationCount_completeBipartiteGraph_le_turanGraph`,
  `acyclicOrientationCount_completeBipartiteGraph_lt_turanGraph_of_unbalanced`,
  `isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph`,
  `isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph_inner`.
- Section 3.4, Corollary 3.7: `intPolyBernoulli_diag_le_balanced`,
  `intPolyBernoulli_diag_lt_balanced_of_unbalanced`, `isUnimodalOn_intPolyBernoulli_diag`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1412_3685

/-! ### 1. Strict log-concavity of Stirling numbers of the second kind (Lemma 2.3) -/

section StirlingLogConcavity

/-- Every Stirling number of the second kind `Nat.stirlingSecond n k` with `1 ≤ k ≤ n` is strictly
positive. -/
theorem stirlingSecond_pos_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases k with _ | k
    · omega
    · rcases k with _ | k
      · simp [Nat.stirlingSecond_one_right]
      · rw [Nat.stirlingSecond_succ_succ]
        have hpos : 0 < Nat.stirlingSecond n (k + 1) := ih (by omega) (by omega)
        omega

/-- **Strict log-concavity of Stirling numbers of the second kind**: for all `1 ≤ k ≤ n`,
`S(n, k - 1) * S(n, k + 1) < S(n, k) ^ 2`. -/
theorem stirlingSecond_sq_gt_mul {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) < (Nat.stirlingSecond n k) ^ 2 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simp [Nat.stirlingSecond_one_right]
    · by_cases hkn1 : k = n + 1
      · subst hkn1
        rw [Nat.stirlingSecond_self, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)]
        simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hjn : j + 2 ≤ n := by omega
        have h1 : Nat.stirlingSecond n (j + 1) * Nat.stirlingSecond n (j + 3) <
            (Nat.stirlingSecond n (j + 2)) ^ 2 := by
          simpa using ih (k := j + 2) (by omega) hjn
        have h2 : Nat.stirlingSecond n j * Nat.stirlingSecond n (j + 2) <
            (Nat.stirlingSecond n (j + 1)) ^ 2 := by
          simpa using ih (k := j + 1) (by omega) (by omega)
        have hb : 0 < Nat.stirlingSecond n (j + 1) :=
          stirlingSecond_pos_of_le (by omega) (by omega)
        have hc : 0 < Nat.stirlingSecond n (j + 2) :=
          stirlingSecond_pos_of_le (by omega) hjn
        set a := Nat.stirlingSecond n j
        set b := Nat.stirlingSecond n (j + 1)
        set c := Nat.stirlingSecond n (j + 2)
        set d := Nat.stirlingSecond n (j + 3)
        have had : a * d < b * c := by
          by_cases ha : a = 0
          · rw [ha, zero_mul]; exact Nat.mul_pos hb hc
          · have hmul : (a * d) * (b * c) < (b * c) * (b * c) := by
              calc
                (a * d) * (b * c) = (a * c) * (b * d) := by ring
                _ < b ^ 2 * c ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h2 h1
                _ = (b * c) * (b * c) := by ring
            exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
        have hrec1 : Nat.stirlingSecond (n + 1) (j + 1) = (j + 1) * b + a :=
          Nat.stirlingSecond_succ_succ n j
        have hrec2 : Nat.stirlingSecond (n + 1) (j + 2) = (j + 2) * c + b :=
          Nat.stirlingSecond_succ_succ n (j + 1)
        have hrec3 : Nat.stirlingSecond (n + 1) (j + 3) = (j + 3) * d + c :=
          Nat.stirlingSecond_succ_succ n (j + 2)
        change Nat.stirlingSecond (n + 1) (j + 1) * Nat.stirlingSecond (n + 1) (j + 3) <
          (Nat.stirlingSecond (n + 1) (j + 2)) ^ 2
        rw [hrec1, hrec2, hrec3]
        zify at h1 h2 had ⊢
        have hsq : (0 : ℤ) < ((j : ℤ) + 2) ^ 2 * ((c : ℤ) ^ 2 - (b : ℤ) * d) :=
          mul_pos (by positivity) (by linarith)
        have hlin : (0 : ℤ) < ((j : ℤ) + 3) * ((b : ℤ) * c - (a : ℤ) * d) :=
          mul_pos (by positivity) (by linarith)
        have hbd : (0 : ℤ) ≤ (b : ℤ) * d := by positivity
        linarith

/-- **Lemma 2.3 (Stirling log-concavity)**: for all `2 ≤ k ≤ n`,
`S(n - 1, k - 2) * S(n - 1, k) < S(n - 1, k - 1) ^ 2`. -/
theorem stirlingSecond_logConcave {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Nat.stirlingSecond (n - 1) (k - 2) * Nat.stirlingSecond (n - 1) k <
      (Nat.stirlingSecond (n - 1) (k - 1)) ^ 2 := by
  have h := stirlingSecond_sq_gt_mul (n := n - 1) (k := k - 1) (by omega) (by omega)
  have h1 : k - 1 - 1 = k - 2 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rwa [h1, h2] at h

/-- Boundary necessity for Lemma 2.3: at `n = 2, k = 1` (and at `n = 2, k = 3`), the strict
inequality fails because `S(1, 0) = 0` and `S(1, 2) = 0`. -/
theorem stirlingSecond_logConcave_boundary_counterexample :
    ¬ (Nat.stirlingSecond (2 - 1) (1 - 2) * Nat.stirlingSecond (2 - 1) 1 <
        (Nat.stirlingSecond (2 - 1) (1 - 1)) ^ 2) ∧
    ¬ (Nat.stirlingSecond (2 - 1) (3 - 2) * Nat.stirlingSecond (2 - 1) 3 <
        (Nat.stirlingSecond (2 - 1) (3 - 1)) ^ 2) := by
  decide

end StirlingLogConcavity

/-! ### 2. Ratio monotonicity and product-shift inequalities (Lemmas 3.8 and 3.9) -/

section StirlingInequalities

/-- Cross-multiplied integer form of Lemma 3.8 (`main.tex:286`): for `2 ≤ k` and `k + 1 ≤ n`,
`S(n - 1, k) * S(n, k - 1) + S(n - 1, k) * S(n - 1, k - 1) < S(n - 1, k - 1) * S(n, k)`. -/
theorem stirlingSecond_cross_gt {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    Nat.stirlingSecond (n - 1) k * Nat.stirlingSecond n (k - 1) +
        Nat.stirlingSecond (n - 1) k * Nat.stirlingSecond (n - 1) (k - 1) <
      Nat.stirlingSecond (n - 1) (k - 1) * Nat.stirlingSecond n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hlog : Nat.stirlingSecond m j * Nat.stirlingSecond m (j + 2) <
      (Nat.stirlingSecond m (j + 1)) ^ 2 := by
    simpa using stirlingSecond_sq_gt_mul (n := m) (k := j + 1) (by omega) (by omega)
  have hA : Nat.stirlingSecond (m + 1) (j + 2) =
      (j + 2) * Nat.stirlingSecond m (j + 2) + Nat.stirlingSecond m (j + 1) :=
    Nat.stirlingSecond_succ_succ m (j + 1)
  have hB : Nat.stirlingSecond (m + 1) (j + 1) =
      (j + 1) * Nat.stirlingSecond m (j + 1) + Nat.stirlingSecond m j :=
    Nat.stirlingSecond_succ_succ m j
  change Nat.stirlingSecond m (j + 2) * Nat.stirlingSecond (m + 1) (j + 1) +
      Nat.stirlingSecond m (j + 2) * Nat.stirlingSecond m (j + 1) <
    Nat.stirlingSecond m (j + 1) * Nat.stirlingSecond (m + 1) (j + 2)
  rw [hA, hB]
  nlinarith

/-- **Lemma 3.8 (repaired `+` sign in the middle term)**: for all `2 ≤ k` and `k + 1 ≤ n`,
`S(n - 1, k - 1) / S(n - 1, k) > S(n, k - 1) / S(n, k) + S(n - 1, k - 1) / S(n, k) >
S(n, k - 1) / S(n, k)`. -/
theorem stirlingSecond_ratio_gt_add {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    (Nat.stirlingSecond n (k - 1) : ℚ) / Nat.stirlingSecond n k +
        (Nat.stirlingSecond (n - 1) (k - 1) : ℚ) / Nat.stirlingSecond n k <
      (Nat.stirlingSecond (n - 1) (k - 1) : ℚ) / Nat.stirlingSecond (n - 1) k ∧
    (Nat.stirlingSecond n (k - 1) : ℚ) / Nat.stirlingSecond n k <
      (Nat.stirlingSecond n (k - 1) : ℚ) / Nat.stirlingSecond n k +
        (Nat.stirlingSecond (n - 1) (k - 1) : ℚ) / Nat.stirlingSecond n k := by
  have hp1 : (0 : ℚ) < Nat.stirlingSecond (n - 1) k :=
    Nat.cast_pos.mpr (stirlingSecond_pos_of_le (by omega) (by omega))
  have hp2 : (0 : ℚ) < Nat.stirlingSecond n k :=
    Nat.cast_pos.mpr (stirlingSecond_pos_of_le (by omega) (by omega))
  have hp3 : (0 : ℚ) < Nat.stirlingSecond (n - 1) (k - 1) :=
    Nat.cast_pos.mpr (stirlingSecond_pos_of_le (by omega) (by omega))
  have hcross : ((Nat.stirlingSecond (n - 1) k : ℚ) * Nat.stirlingSecond n (k - 1) +
        Nat.stirlingSecond (n - 1) k * Nat.stirlingSecond (n - 1) (k - 1)) <
      Nat.stirlingSecond (n - 1) (k - 1) * Nat.stirlingSecond n k := by
    exact_mod_cast stirlingSecond_cross_gt hk hkn
  refine ⟨?_, by linarith [div_pos hp3 hp2]⟩
  rw [← add_div, div_lt_div_iff₀ hp2 hp1]
  linarith

/-- Strict antitonicity of the Stirling ratio `n ↦ S(n, k - 1) / S(n, k)` for `2 ≤ k ≤ n₁ < n₂`
(iterated consequence of Lemma 3.8). -/
theorem stirlingSecond_ratio_strictAnti {k n₁ n₂ : ℕ} (hk : 2 ≤ k) (hkn₁ : k ≤ n₁)
    (h12 : n₁ < n₂) :
    (Nat.stirlingSecond n₂ (k - 1) : ℚ) / Nat.stirlingSecond n₂ k <
      (Nat.stirlingSecond n₁ (k - 1) : ℚ) / Nat.stirlingSecond n₁ k := by
  induction n₂ with
  | zero => omega
  | succ m ih =>
    have hstep := stirlingSecond_ratio_gt_add (n := m + 1) (k := k) hk (by omega)
    have hlt : (Nat.stirlingSecond (m + 1) (k - 1) : ℚ) / Nat.stirlingSecond (m + 1) k <
        (Nat.stirlingSecond m (k - 1) : ℚ) / Nat.stirlingSecond m k :=
      hstep.2.trans hstep.1
    by_cases hm : n₁ = m
    · subst hm; exact hlt
    · exact hlt.trans (ih (by omega))

/-- Disproof of the literal `-` sign printed in Lemma 3.8 (`main.tex:274`) at `n = 4, k = 3`:
`S(4, 2) / S(4, 3) - S(3, 2) / S(4, 3)` is strictly less than (not greater than)
`S(4, 2) / S(4, 3)`. -/
theorem lemma3_8_literal_sign_counterexample :
    ¬ ((Nat.stirlingSecond 4 2 : ℚ) / Nat.stirlingSecond 4 3 <
        (Nat.stirlingSecond 4 2 : ℚ) / Nat.stirlingSecond 4 3 -
          (Nat.stirlingSecond 3 2 : ℚ) / Nat.stirlingSecond 4 3) := by
  have hs42 : Nat.stirlingSecond 4 2 = 7 := by decide
  have hs43 : Nat.stirlingSecond 4 3 = 6 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  rw [hs42, hs43, hs32]
  norm_num

/-- Unit-shift case (`m = 1`) of Lemma 3.9: for `n₁ ≤ n₂` and `2 ≤ k ≤ n₁`,
`S(n₁ - 1, k) * S(n₂ + 1, k) < S(n₁, k) * S(n₂, k)`. -/
theorem stirlingSecond_mul_lt_of_shift_one {n₁ n₂ k : ℕ} (h12 : n₁ ≤ n₂) (hk : 2 ≤ k)
    (hkn₁ : k ≤ n₁) :
    Nat.stirlingSecond (n₁ - 1) k * Nat.stirlingSecond (n₂ + 1) k <
      Nat.stirlingSecond n₁ k * Nat.stirlingSecond n₂ k := by
  by_cases hkeq : k = n₁
  · subst hkeq
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : k - 1 < k), zero_mul]
    exact Nat.mul_pos (stirlingSecond_pos_of_le (by omega) le_rfl)
      (stirlingSecond_pos_of_le (by omega) h12)
  · have hkn1 : k ≤ n₁ - 1 := by omega
    have hratio := stirlingSecond_ratio_strictAnti (k := k) (n₁ := n₁ - 1) (n₂ := n₂)
      hk hkn1 (by omega)
    have hp1 : (0 : ℚ) < Nat.stirlingSecond (n₁ - 1) k :=
      Nat.cast_pos.mpr (stirlingSecond_pos_of_le (by omega) hkn1)
    have hp2 : (0 : ℚ) < Nat.stirlingSecond n₂ k :=
      Nat.cast_pos.mpr (stirlingSecond_pos_of_le (by omega) (by omega))
    have hrec1 : (Nat.stirlingSecond n₁ k : ℚ) / Nat.stirlingSecond (n₁ - 1) k =
        (Nat.stirlingSecond (n₁ - 1) (k - 1) : ℚ) / Nat.stirlingSecond (n₁ - 1) k + k := by
      have hr := Nat.stirlingSecond_succ_left (n₁ - 1) k (by omega)
      have hsub : n₁ - 1 + 1 = n₁ := by omega
      rw [hsub] at hr
      rw [hr, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hp1.ne', add_comm]
    have hrec2 : (Nat.stirlingSecond (n₂ + 1) k : ℚ) / Nat.stirlingSecond n₂ k =
        (Nat.stirlingSecond n₂ (k - 1) : ℚ) / Nat.stirlingSecond n₂ k + k := by
      have hr := Nat.stirlingSecond_succ_left n₂ k (by omega)
      rw [hr, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hp2.ne', add_comm]
    have hdiv : (Nat.stirlingSecond (n₂ + 1) k : ℚ) / Nat.stirlingSecond n₂ k <
        (Nat.stirlingSecond n₁ k : ℚ) / Nat.stirlingSecond (n₁ - 1) k := by
      rw [hrec1, hrec2]; linarith
    rw [div_lt_div_iff₀ hp2 hp1] at hdiv
    exact_mod_cast (show (Nat.stirlingSecond (n₁ - 1) k : ℚ) * Nat.stirlingSecond (n₂ + 1) k <
      Nat.stirlingSecond n₁ k * Nat.stirlingSecond n₂ k by linarith)

/-- **Lemma 3.9**: for natural numbers `n₁ ≤ n₂`, `1 ≤ m ≤ n₁ - 1`, and `2 ≤ k ≤ n₁`,
`S(n₁ - m, k) * S(n₂ + m, k) < S(n₁, k) * S(n₂, k)`. -/
theorem stirlingSecond_mul_lt_of_shift {n₁ n₂ m k : ℕ} (h12 : n₁ ≤ n₂) (hm1 : 1 ≤ m)
    (hmn₁ : m ≤ n₁ - 1) (hk : 2 ≤ k) (hkn₁ : k ≤ n₁) :
    Nat.stirlingSecond (n₁ - m) k * Nat.stirlingSecond (n₂ + m) k <
      Nat.stirlingSecond n₁ k * Nat.stirlingSecond n₂ k := by
  by_cases hkm : k ≤ n₁ - m
  · induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        exact stirlingSecond_mul_lt_of_shift_one h12 hk hkn₁
      · have hstep := stirlingSecond_mul_lt_of_shift_one (n₁ := n₁ - r) (n₂ := n₂ + r) (k := k)
          (by omega) hk (by omega)
        have hprev := ih (by omega) (by omega) (by omega)
        have hsub : n₁ - r - 1 = n₁ - (r + 1) := by omega
        have hadd : n₂ + r + 1 = n₂ + (r + 1) := by omega
        rw [hsub, hadd] at hstep
        exact hstep.trans hprev
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n₁ - m < k), zero_mul]
    exact Nat.mul_pos (stirlingSecond_pos_of_le (by omega) hkn₁)
      (stirlingSecond_pos_of_le (by omega) (hkn₁.trans h12))

/-- Non-strict form of Lemma 3.9 valid for all `k : ℕ` and all `m ≤ n₁`:
`S(n₁ - m, k) * S(n₂ + m, k) ≤ S(n₁, k) * S(n₂, k)`. -/
theorem stirlingSecond_mul_le_of_shift {n₁ n₂ m k : ℕ} (h12 : n₁ ≤ n₂) (hmn₁ : m ≤ n₁) :
    Nat.stirlingSecond (n₁ - m) k * Nat.stirlingSecond (n₂ + m) k ≤
      Nat.stirlingSecond n₁ k * Nat.stirlingSecond n₂ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · by_cases hk0 : k = 0
    · subst hk0
      have hnz : 0 < n₂ + m := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hnz.ne'
      rw [ht, Nat.stirlingSecond_succ_zero, mul_zero]
      exact Nat.zero_le _
    · by_cases hk1 : k = 1
      · subst hk1
        have hn1pos : 0 < n₁ := by omega
        have hn2pos : 0 < n₂ := by omega
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hn1pos.ne'
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hn2pos.ne'
        rw [ha, hb, Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right, mul_one]
        by_cases hmn : m = a + 1
        · subst hmn; simp
        · have hsubpos : 0 < a + 1 - m := by omega
          have haddpos : 0 < b + 1 + m := by omega
          obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hsubpos.ne'
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero haddpos.ne'
          rw [hc, hd, Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
      · by_cases hkn₁ : k ≤ n₁
        · by_cases hmn : m = n₁
          · subst hmn
            have : Nat.stirlingSecond 0 k = 0 := Nat.stirlingSecond_eq_zero_of_lt (by omega)
            rw [Nat.sub_self, this, zero_mul]
            exact Nat.zero_le _
          · exact le_of_lt (stirlingSecond_mul_lt_of_shift h12 hmpos (by omega) (by omega) hkn₁)
        · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n₁ - m < k), zero_mul]
          exact Nat.zero_le _

/-- Boundary necessity for Lemma 3.9: the strict inequality fails when `k = 1` (equality `1 = 1`),
when `m = 0` (equality), or when `k > n₁` (equality `0 = 0`). -/
theorem lemma3_9_boundary_counterexamples :
    ¬ (Nat.stirlingSecond (3 - 1) 1 * Nat.stirlingSecond (3 + 1) 1 <
        Nat.stirlingSecond 3 1 * Nat.stirlingSecond 3 1) ∧
    ¬ (Nat.stirlingSecond (3 - 0) 2 * Nat.stirlingSecond (3 + 0) 2 <
        Nat.stirlingSecond 3 2 * Nat.stirlingSecond 3 2) ∧
    ¬ (Nat.stirlingSecond (3 - 1) 4 * Nat.stirlingSecond (3 + 1) 4 <
        Nat.stirlingSecond 3 4 * Nat.stirlingSecond 3 4) := by
  decide

end StirlingInequalities

/-! ### 3. Unimodality of $a(K_{k, n-k})$ and $B_k^{(-(n-k))}$ (Theorem 3.6 & Corollary 3.7) -/

section Unimodality

/-- A sequence `f : ℕ → α` is *unimodal on the integer interval `[a, b]`* if there exists a peak
index `m ∈ [a, b]` such that `f` is nondecreasing on `[a, m]` and nonincreasing on `[m, b]`. -/
@[expose]
def IsUnimodalOn {α : Type*} [Preorder α] (f : ℕ → α) (a b : ℕ) : Prop :=
  ∃ m, a ≤ m ∧ m ≤ b ∧
    (∀ i j, a ≤ i → i ≤ j → j ≤ m → f i ≤ f j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ b → f j ≤ f i)

/-- Definitional characterization of `IsUnimodalOn`. -/
theorem isUnimodalOn_def {α : Type*} [Preorder α] (f : ℕ → α) (a b : ℕ) :
    IsUnimodalOn f a b ↔
      ∃ m, a ≤ m ∧ m ≤ b ∧
        (∀ i j, a ≤ i → i ≤ j → j ≤ m → f i ≤ f j) ∧
        (∀ i j, m ≤ i → i ≤ j → j ≤ b → f j ≤ f i) :=
  Iff.rfl

/-- Canonical graph isomorphism identifying Mathlib's `2`-partite Turán graph `turanGraph n 2`
with the balanced complete bipartite graph
`completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))`. -/
def turanGraphTwoIsoCompleteBipartite (n : ℕ) :
    turanGraph n 2 ≃g completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2)) where
  toFun i :=
    if h : i.1 % 2 = 1 then
      Sum.inl ⟨i.1 / 2, by omega⟩
    else
      Sum.inr ⟨i.1 / 2, by omega⟩
  invFun
    | Sum.inl j => ⟨2 * j.1 + 1, by omega⟩
    | Sum.inr j => ⟨2 * j.1, by omega⟩
  left_inv i := by
    by_cases h : i.1 % 2 = 1 <;> simp only [h, ↓reduceDIte] <;> (ext; dsimp only; omega)
  right_inv x := by
    rcases x with j | j <;> dsimp only
    · have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
      simp only [h1, ↓reduceDIte, Sum.inl.injEq]
      ext; dsimp only; omega
    · have h0 : (2 * j.1) % 2 ≠ 1 := by omega
      simp only [h0, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp only; omega
  map_rel_iff' {u v} := by
    change (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))).Adj
      (if h : u.1 % 2 = 1 then Sum.inl ⟨u.1 / 2, by omega⟩ else Sum.inr ⟨u.1 / 2, by omega⟩)
      (if h : v.1 % 2 = 1 then Sum.inl ⟨v.1 / 2, by omega⟩ else Sum.inr ⟨v.1 / 2, by omega⟩) ↔
      (turanGraph n 2).Adj u v
    by_cases hu : u.1 % 2 = 1 <;> by_cases hv : v.1 % 2 = 1
    · simp [hu, hv, turanGraph_adj]
    · simp [hu, hv, turanGraph_adj, Ne.symm hv]
    · simp [hu, hv, turanGraph_adj]
    · have h0 : u.1 % 2 = 0 := by omega
      have h1 : v.1 % 2 = 0 := by omega
      simp [h0, h1, turanGraph_adj]

/-- The number of acyclic orientations of the Turán graph `turanGraph n 2` equals
`a(K_{⌊n/2⌋, ⌈n/2⌉})`. -/
theorem acyclicOrientationCount_turanGraph_two (n : ℕ) :
    (turanGraph n 2).acyclicOrientationCount =
      (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))).acyclicOrientationCount :=
  (turanGraphTwoIsoCompleteBipartite n).acyclicOrientationCount_eq

/-- Symmetry of acyclic orientation counts of complete bipartite graphs:
`a(K_{a, b}) = a(K_{b, a})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_comm (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).acyclicOrientationCount =
      (completeBipartiteGraph (Fin b) (Fin a)).acyclicOrientationCount := by
  let e : completeBipartiteGraph (Fin a) (Fin b) ≃g completeBipartiteGraph (Fin b) (Fin a) :=
    { toEquiv := Equiv.sumComm (Fin a) (Fin b)
      map_rel_iff' := by rintro (x | y) (u | v) <;> simp }
  exact e.acyclicOrientationCount_eq

/-- Core comparison step for Theorem 3.6: whenever `a < n₁ ≤ n₂` and `a + b = n₁ + n₂`,
`a(K_{a, b}) < a(K_{n₁, n₂})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step {a b n₁ n₂ : ℕ}
    (hsum : a + b = n₁ + n₂) (han₁ : a < n₁) (hn12 : n₁ ≤ n₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).acyclicOrientationCount <
      (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount := by
  rw [acyclicOrientationCount_completeBipartiteGraph_fin,
    acyclicOrientationCount_completeBipartiteGraph_fin]
  have hmin1 : min (a + 1) (b + 1) = a + 1 := by omega
  have hmin2 : min (n₁ + 1) (n₂ + 1) = n₁ + 1 := by omega
  rw [hmin1, hmin2]
  have hle_sum :
      ∑ k ∈ Finset.Icc 1 (a + 1),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (a + 1) k * Nat.stirlingSecond (b + 1) k ≤
      ∑ k ∈ Finset.Icc 1 (a + 1),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k * Nat.stirlingSecond (n₂ + 1) k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul : Nat.stirlingSecond (a + 1) k * Nat.stirlingSecond (b + 1) k ≤
        Nat.stirlingSecond (n₁ + 1) k * Nat.stirlingSecond (n₂ + 1) k := by
      have h := stirlingSecond_mul_le_of_shift (n₁ := n₁ + 1) (n₂ := n₂ + 1)
        (m := n₁ - a) (k := k) (by omega) (by omega)
      have hsub : n₁ + 1 - (n₁ - a) = a + 1 := by omega
      have hadd : n₂ + 1 + (n₁ - a) = b + 1 := by omega
      rwa [hsub, hadd] at h
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ hmul
  have hlt_top :
      ∑ k ∈ Finset.Icc 1 (a + 1),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k * Nat.stirlingSecond (n₂ + 1) k <
      ∑ k ∈ Finset.Icc 1 (n₁ + 1),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k * Nat.stirlingSecond (n₂ + 1) k := by
    have hsub : Finset.Icc 1 (a + 1) ⊆ Finset.Icc 1 (n₁ + 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hmem : n₁ + 1 ∈ Finset.Icc 1 (n₁ + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hnotmem : n₁ + 1 ∉ Finset.Icc 1 (a + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hpos : 0 < (n₁ + 1 - 1).factorial ^ 2 *
        Nat.stirlingSecond (n₁ + 1) (n₁ + 1) * Nat.stirlingSecond (n₂ + 1) (n₁ + 1) := by
      have hf : 0 < (n₁ + 1 - 1).factorial ^ 2 := by positivity
      have hs1 : 0 < Nat.stirlingSecond (n₁ + 1) (n₁ + 1) := by
        rw [Nat.stirlingSecond_self]; exact Nat.one_pos
      have hs2 : 0 < Nat.stirlingSecond (n₂ + 1) (n₁ + 1) :=
        stirlingSecond_pos_of_le (by omega) (by omega)
      exact Nat.mul_pos (Nat.mul_pos hf hs1) hs2
    exact Finset.sum_lt_sum_of_subset
      (f := fun k ↦ (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k *
        Nat.stirlingSecond (n₂ + 1) k) hsub hmem hnotmem hpos (fun _ _ _ ↦ Nat.zero_le _)
  exact lt_of_le_of_lt hle_sum hlt_top

/-- Strict monotonicity of `k ↦ a(K_{k, n - k})` on the left half `0 ≤ k < n / 2`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_strictMono_left {n k : ℕ} (hk : k < n / 2) :
    (completeBipartiteGraph (Fin k) (Fin (n - k))).acyclicOrientationCount <
      (completeBipartiteGraph (Fin (k + 1)) (Fin (n - (k + 1)))).acyclicOrientationCount :=
  acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step (by omega) (by omega)
    (by omega)

/-- **Theorem 3.6 (Turán maximality, non-strict)**: among all complete bipartite graphs on `n`
vertices, the Turán graph `turanGraph n 2 ≃g K_{⌊n/2⌋, ⌈n/2⌉}` maximizes `acyclicOrientationCount`.
-/
theorem acyclicOrientationCount_completeBipartiteGraph_le_turanGraph (n a b : ℕ) (hab : a + b = n) :
    (completeBipartiteGraph (Fin a) (Fin b)).acyclicOrientationCount ≤
      (turanGraph n 2).acyclicOrientationCount := by
  rw [acyclicOrientationCount_turanGraph_two]
  rcases le_total a b with hle | hle
  · by_cases ha : a = n / 2
    · have hb : b = (n + 1) / 2 := by omega
      rw [ha, hb]
    · exact le_of_lt (acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step
        (by omega) (by omega) (by omega))
  · rw [acyclicOrientationCount_completeBipartiteGraph_comm]
    by_cases hb : b = n / 2
    · have ha : a = (n + 1) / 2 := by omega
      rw [hb, ha]
    · exact le_of_lt (acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step
        (by omega) (by omega) (by omega))

/-- **Theorem 3.6 (Turán strict maximality)**: any unbalanced complete bipartite graph `K_{a, b}`
(`|a - b| ≥ 2`) on `n = a + b` vertices has strictly fewer acyclic orientations than
`turanGraph n 2`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_lt_turanGraph_of_unbalanced {n a b : ℕ}
    (hab : a + b = n) (hunbal : 2 ≤ |(a : ℤ) - (b : ℤ)|) :
    (completeBipartiteGraph (Fin a) (Fin b)).acyclicOrientationCount <
      (turanGraph n 2).acyclicOrientationCount := by
  rw [acyclicOrientationCount_turanGraph_two]
  rcases le_total a b with hle | hle
  · have hlt : a < n / 2 := by
      rw [abs_of_nonpos (by omega : (a : ℤ) - (b : ℤ) ≤ 0)] at hunbal
      omega
    exact acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step
      (by omega) hlt (by omega)
  · rw [acyclicOrientationCount_completeBipartiteGraph_comm]
    have hlt : b < n / 2 := by
      rw [abs_of_nonneg (by omega : 0 ≤ (a : ℤ) - (b : ℤ))] at hunbal
      omega
    exact acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step
      (by omega) hlt (by omega)

private lemma unimodal_completeBipartiteGraph_peak_half (n : ℕ) :
    (∀ i j, i ≤ j → j ≤ n / 2 →
      (completeBipartiteGraph (Fin i) (Fin (n - i))).acyclicOrientationCount ≤
        (completeBipartiteGraph (Fin j) (Fin (n - j))).acyclicOrientationCount) ∧
    (∀ i j, n / 2 ≤ i → i ≤ j → j ≤ n →
      (completeBipartiteGraph (Fin j) (Fin (n - j))).acyclicOrientationCount ≤
        (completeBipartiteGraph (Fin i) (Fin (n - i))).acyclicOrientationCount) := by
  have hinc : ∀ i j, i ≤ j → j ≤ n / 2 →
      (completeBipartiteGraph (Fin i) (Fin (n - i))).acyclicOrientationCount ≤
        (completeBipartiteGraph (Fin j) (Fin (n - j))).acyclicOrientationCount := by
    intro i j hij hj
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · exact le_of_lt (acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step
        (by omega) (by omega) (by omega))
  refine ⟨hinc, ?_⟩
  intro i j hi hij hjn
  by_cases heq : i = j
  · subst heq; exact le_rfl
  · by_cases hi_half : i = n / 2 ∧ n % 2 = 1 ∧ j = n / 2 + 1
    · rcases hi_half with ⟨rfl, hodd, rfl⟩
      rw [show n - (n / 2 + 1) = n / 2 by omega, show n - n / 2 = n / 2 + 1 by omega,
        acyclicOrientationCount_completeBipartiteGraph_comm]
    · rw [acyclicOrientationCount_completeBipartiteGraph_comm j (n - j),
        acyclicOrientationCount_completeBipartiteGraph_comm i (n - i)]
      by_cases hni : n - i ≤ n / 2
      · have h := hinc (n - j) (n - i) (by omega) hni
        rwa [Nat.sub_sub_self hjn, Nat.sub_sub_self (hij.trans hjn)] at h
      · have hni_eq : n - i = (n + 1) / 2 := by omega
        have hi_eq : i = n / 2 := by omega
        rw [hni_eq, hi_eq,
          acyclicOrientationCount_completeBipartiteGraph_comm ((n + 1) / 2) (n / 2)]
        exact le_of_lt (acyclicOrientationCount_completeBipartiteGraph_lt_of_balanced_step
          (by omega) (by omega) (by omega))

/-- **Theorem 3.6 (Unimodality on `0 ≤ k ≤ n`)**: for every `n : ℕ`, the sequence
`k ↦ a(K_{k, n - k})` is unimodal on `[0, n]` with peak `n / 2`. -/
theorem isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph (n : ℕ) :
    IsUnimodalOn
      (fun k ↦ (completeBipartiteGraph (Fin k) (Fin (n - k))).acyclicOrientationCount) 0 n :=
  let ⟨hinc, hdec⟩ := unimodal_completeBipartiteGraph_peak_half n
  ⟨n / 2, Nat.zero_le _, Nat.div_le_self n 2, fun i j _ hij hj ↦ hinc i j hij hj, hdec⟩

/-- **Theorem 3.6 (Unimodality on `1 ≤ k ≤ n - 1`)**: for every `n ≥ 2`, the sequence
`k ↦ a(K_{k, n - k})` is unimodal on `[1, n - 1]`. -/
theorem isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph_inner {n : ℕ} (hn : 2 ≤ n) :
    IsUnimodalOn
      (fun k ↦ (completeBipartiteGraph (Fin k) (Fin (n - k))).acyclicOrientationCount) 1 (n - 1) :=
  let ⟨hinc, hdec⟩ := unimodal_completeBipartiteGraph_peak_half n
  ⟨n / 2, by omega, by omega,
    fun i j _ hij hj ↦ hinc i j hij hj,
    fun i j hi hij hj ↦ hdec i j hi hij (by omega)⟩

/-- **Corollary 3.7 (Balanced maximality of poly-Bernoulli numbers)**: for all `n₁ + n₂ = n` with
`|n₁ - n₂| ≤ 1` and any `a + b = n`, `B_a^{(-b)} ≤ B_{n₁}^{(-n₂)}`. -/
theorem intPolyBernoulli_diag_le_balanced {n a b n₁ n₂ : ℕ} (hab : a + b = n) (hn : n₁ + n₂ = n)
    (hbal : |(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1) :
    Bernoulli.intPolyBernoulli (-(b : ℤ)) a ≤ Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁ := by
  rw [← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli,
    ← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli]
  exact_mod_cast (by
    have hle := acyclicOrientationCount_completeBipartiteGraph_le_turanGraph n a b hab
    rw [acyclicOrientationCount_turanGraph_two] at hle
    rcases le_total n₁ n₂ with h12 | h21
    · have h1 : n₁ = n / 2 := by
        rw [abs_of_nonpos (by omega : (n₁ : ℤ) - (n₂ : ℤ) ≤ 0)] at hbal; omega
      have h2 : n₂ = (n + 1) / 2 := by omega
      rwa [h1, h2]
    · have h2 : n₂ = n / 2 := by
        rw [abs_of_nonneg (by omega : 0 ≤ (n₁ : ℤ) - (n₂ : ℤ))] at hbal; omega
      have h1 : n₁ = (n + 1) / 2 := by omega
      rw [h1, h2, acyclicOrientationCount_completeBipartiteGraph_comm ((n + 1) / 2) (n / 2)]
      exact hle)

/-- **Corollary 3.7 (Strict maximality for unbalanced indices)**: for `a + b = n = n₁ + n₂` with
`|n₁ - n₂| ≤ 1` and `|a - b| ≥ 2`, `B_a^{(-b)} < B_{n₁}^{(-n₂)}`. -/
theorem intPolyBernoulli_diag_lt_balanced_of_unbalanced {n a b n₁ n₂ : ℕ} (hab : a + b = n)
    (hn : n₁ + n₂ = n) (hbal : |(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1)
    (hunbal : 2 ≤ |(a : ℤ) - (b : ℤ)|) :
    Bernoulli.intPolyBernoulli (-(b : ℤ)) a < Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁ := by
  rw [← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli,
    ← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli]
  exact_mod_cast (by
    have hlt := acyclicOrientationCount_completeBipartiteGraph_lt_turanGraph_of_unbalanced
      hab hunbal
    rw [acyclicOrientationCount_turanGraph_two] at hlt
    rcases le_total n₁ n₂ with h12 | h21
    · have h1 : n₁ = n / 2 := by
        rw [abs_of_nonpos (by omega : (n₁ : ℤ) - (n₂ : ℤ) ≤ 0)] at hbal; omega
      have h2 : n₂ = (n + 1) / 2 := by omega
      rwa [h1, h2]
    · have h2 : n₂ = n / 2 := by
        rw [abs_of_nonneg (by omega : 0 ≤ (n₁ : ℤ) - (n₂ : ℤ))] at hbal; omega
      have h1 : n₁ = (n + 1) / 2 := by omega
      rw [h1, h2, acyclicOrientationCount_completeBipartiteGraph_comm ((n + 1) / 2) (n / 2)]
      exact hlt)

/-- **Corollary 3.7 (Unimodality of poly-Bernoulli numbers)**: for every `n : ℕ`, the antidiagonal
sequence `k ↦ B_k^{(-(n - k))}` is unimodal on `[0, n]`. -/
theorem isUnimodalOn_intPolyBernoulli_diag (n : ℕ) :
    IsUnimodalOn (fun k ↦ Bernoulli.intPolyBernoulli (-((n - k : ℕ) : ℤ)) k) 0 n := by
  obtain ⟨m, hm0, hmn, hinc, hdec⟩ :=
    isUnimodalOn_acyclicOrientationCount_completeBipartiteGraph n
  refine ⟨m, hm0, hmn, fun i j hi hij hjm ↦ ?_, fun i j hmi hij hjn ↦ ?_⟩
  · dsimp only
    rw [← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli,
      ← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli]
    exact_mod_cast hinc i j hi hij hjm
  · dsimp only
    rw [← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli,
      ← acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli]
    exact_mod_cast hdec i j hmi hij hjn

end Unimodality

end Papers.arxiv_1412_3685
