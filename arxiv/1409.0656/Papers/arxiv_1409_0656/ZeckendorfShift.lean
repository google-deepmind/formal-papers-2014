module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Vivian Mukungunugwa,
   "A note on the number of edges of the Jaco Graph, $J_n(1), n \in \mathbb{N}$",
   arXiv:1409.0656 (v1), https://arxiv.org/abs/1409.0656. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf

/-!
# Carlitz–Knuth Fibonacci Predecessor Shift and Zeckendorf Galois Insertion

For every natural number `n`, Zeckendorf's theorem expresses `n` uniquely as a sum of
non-consecutive Fibonacci numbers `(n.zeckendorf.map Nat.fib).sum` indexed by a strictly decreasing
list `n.zeckendorf` of integers at least `2`. Sending each summand `F_k` (`k ∈ n.zeckendorf`) to
`F_{k - 1}` defines the Carlitz–Knuth Fibonacci predecessor-shift operator `fibPredShift`.

In the study of order-`1` Jaco graphs `J_n(1)` by Kok and Mukungunugwa (`arXiv:1409.0656v1`,
Section 2), Bettina's theorem identifies the out-degree `d^+(v_n)` of vertex `v_n` in the infinite
Jaco graph with `fibPredShift n`, while the composite expression `m + d^+(v_m)` in Propositions
2.2 and 2.3 coincides with the Fibonacci successor shift `Nat.fibSuccShift m`. This module develops
`fibPredShift`, proves that `(fibPredShift, Nat.fibSuccShift)` forms a `GaloisInsertion` on
`ℕ`, characterizes the fixed points of `fibSuccShift ∘ fibPredShift` as those `n` with
`2 ∉ n.zeckendorf`, and establishes the consecutive-integer step dichotomy underlying
Proposition 2.3.

## Main declarations (in `namespace Papers.arxiv_1409_0656`)

* `fibPredShift`, `fibPredShift_def`: Carlitz–Knuth Fibonacci predecessor shift
  `n ↦ (n.zeckendorf.map fun k ↦ fib (k - 1)).sum`, with base and recursive evaluations
  `fibPredShift_zero`, `fibPredShift_one`, `fibPredShift_of_pos`, and
  `fibPredShift_fib`.
* `fibPredShift_pos`, `fibPredShift_pos_iff`, `fibPredShift_eq_zero_iff`,
  `fibPredShift_le_self`, `fibPredShift_lt_self`,
  `fibPredShift_le_fib_of_greatestFib_le`: positivity and upper bounds for `fibPredShift`.
* `fibSuccShift_eq_add_fibPredShift`, `fibPredShift_fibSuccShift`,
  `fibPredShift_le_iff_le_fibSuccShift`, `lt_fibPredShift_iff_fibSuccShift_lt`,
  `gc_fibPredShift_fibSuccShift`, `giFibPredSuccShift`, `fibPredShift_monotone`,
  `le_fibSuccShift_fibPredShift`, `fibSuccShift_fibPredShift_eq_self_iff`: interaction
  between `fibPredShift` and `Nat.fibSuccShift`, Galois insertion structure, and fixed-point
  criterion `fibSuccShift (fibPredShift n) = n ↔ 2 ∉ n.zeckendorf`.
* `two_notMem_zeckendorf_succ_of_two_mem`,
  `fibSuccShift_fibPredShift_eq_add_one_of_ne`, `fibPredShift_add_one_eq_of_ne`,
  `fibPredShift_add_one`: consecutive-integer Zeckendorf dichotomy and exact unit-step law for
  `fibPredShift (n + 1)`.

## Source correspondence

* `main.tex` (`arXiv:1409.0656v1`):
  * Section 2, Bettina's theorem discussion and Example 1 (lines 144–147), together with
    Ahlbach–Usatine–Pippenger [1] (lines 42, 49) — `fibPredShift`, `fibPredShift_def`,
    `fibPredShift_zero`, `fibPredShift_one`, `fibPredShift_of_pos`,
    `fibPredShift_fib`, `fibPredShift_pos`, `fibPredShift_pos_iff`,
    `fibPredShift_eq_zero_iff`, `fibPredShift_le_self`, `fibPredShift_lt_self`,
    `fibPredShift_le_fib_of_greatestFib_le`.
  * Section 2, Propositions 2.2–2.3 representation `n = m + d^+(v_m)` with `m = d^+(v_n)`
    (lines 150–171) — `fibSuccShift_eq_add_fibPredShift`, `fibPredShift_fibSuccShift`,
    `fibPredShift_le_iff_le_fibSuccShift`, `lt_fibPredShift_iff_fibSuccShift_lt`,
    `gc_fibPredShift_fibSuccShift`, `giFibPredSuccShift`, `fibPredShift_monotone`,
    `le_fibSuccShift_fibPredShift`, `fibSuccShift_fibPredShift_eq_self_iff`,
    `two_notMem_zeckendorf_succ_of_two_mem`,
    `fibSuccShift_fibPredShift_eq_add_one_of_ne`, `fibPredShift_add_one_eq_of_ne`,
    `fibPredShift_add_one`.
-/

public section

namespace Papers.arxiv_1409_0656

open Nat

/-! ### Definition and basic properties of `fibPredShift` -/

/-- The Carlitz–Knuth Fibonacci predecessor-shift operator, sending `n : ℕ` to the sum of
`fib (k - 1)` over all indices `k` in the Zeckendorf representation `n.zeckendorf`. By Bettina's
theorem, for `n ≥ 1` this equals the out-degree `d^+(v_n)` of vertex `v_n` in the order-`1` Jaco
graph. -/
@[expose] def fibPredShift (n : ℕ) : ℕ :=
  (n.zeckendorf.map fun k ↦ fib (k - 1)).sum

/-- Explicit list-sum characterization of `fibPredShift`. -/
lemma fibPredShift_def (n : ℕ) :
    fibPredShift n = (n.zeckendorf.map fun k ↦ fib (k - 1)).sum :=
  rfl

/-- `fibPredShift` maps `0` to `0`. -/
@[simp, grind =]
theorem fibPredShift_zero : fibPredShift 0 = 0 := by
  simp [fibPredShift_def]

/-- `fibPredShift` maps `1 = fib 2` to `fib 1 = 1`. -/
@[simp, grind =]
theorem fibPredShift_one : fibPredShift 1 = 1 := by
  have h1 : zeckendorf 1 = [2] := by
    simpa using zeckendorf_fib (k := 2) (by decide)
  rw [fibPredShift_def, h1]
  rfl

/-- Greedy Zeckendorf unfolding of `fibPredShift n` for `0 < n`. -/
theorem fibPredShift_of_pos {n : ℕ} (hn : 0 < n) :
    fibPredShift n = fib (greatestFib n - 1) + fibPredShift (n - fib (greatestFib n)) := by
  rw [fibPredShift_def, zeckendorf_of_pos hn, List.map_cons, List.sum_cons, ← fibPredShift_def]

/-- On an individual Fibonacci number `fib k` (`2 ≤ k`), `fibPredShift` shifts the index down to
`fib (k - 1)`. -/
@[simp]
theorem fibPredShift_fib {k : ℕ} (hk : 2 ≤ k) :
    fibPredShift (fib k) = fib (k - 1) := by
  rw [fibPredShift_def, zeckendorf_fib hk]
  simp

/-- `fibPredShift n` is strictly positive whenever `0 < n`. -/
theorem fibPredShift_pos {n : ℕ} (hn : 0 < n) : 0 < fibPredShift n := by
  have h2 : 2 ≤ greatestFib n := le_greatestFib.mpr hn
  have hfib : 0 < fib (greatestFib n - 1) := fib_pos.mpr (by omega)
  rw [fibPredShift_of_pos hn]
  omega

/-- `fibPredShift n` is positive if and only if `n` is positive. -/
@[simp]
theorem fibPredShift_pos_iff {n : ℕ} : 0 < fibPredShift n ↔ 0 < n := by
  refine ⟨fun h ↦ ?_, fibPredShift_pos⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · exact hn

/-- `fibPredShift n` vanishes if and only if `n = 0`. -/
@[simp]
theorem fibPredShift_eq_zero_iff {n : ℕ} : fibPredShift n = 0 ↔ n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', (fibPredShift_pos hn).ne']

/-- Every natural number dominates its Fibonacci predecessor shift: `fibPredShift n ≤ n`. -/
theorem fibPredShift_le_self (n : ℕ) : fibPredShift n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hrlt : n - fib (greatestFib n) < n :=
        Nat.sub_lt hn (fib_pos.mpr (greatestFib_pos.mpr hn))
      have hfib_le : fib (greatestFib n - 1) ≤ fib (greatestFib n) :=
        fib_mono (Nat.sub_le _ _)
      have hgf_le : fib (greatestFib n) ≤ n := fib_greatestFib_le n
      have ihr := ih _ hrlt
      rw [fibPredShift_of_pos hn]
      omega

/-- For every `2 ≤ n`, `fibPredShift n` is strictly smaller than `n`. -/
theorem fibPredShift_lt_self {n : ℕ} (hn : 2 ≤ n) : fibPredShift n < n := by
  have hn_pos : 0 < n := by omega
  have h3 : 3 ≤ greatestFib n := le_greatestFib.mpr hn
  have hfib_lt : fib (greatestFib n - 1) < fib (greatestFib n) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h3
    rw [hk, show k + 3 - 1 = k + 2 by omega, show k + 3 = (k + 2) + 1 by omega]
    exact fib_lt_fib_succ (by omega)
  have hr_le : fibPredShift (n - fib (greatestFib n)) ≤ n - fib (greatestFib n) :=
    fibPredShift_le_self _
  have hgf_le : fib (greatestFib n) ≤ n := fib_greatestFib_le n
  rw [fibPredShift_of_pos hn_pos]
  omega

/-- If `greatestFib n ≤ c`, then `fibPredShift n ≤ fib c`. -/
theorem fibPredShift_le_fib_of_greatestFib_le {n c : ℕ} (h : greatestFib n ≤ c) :
    fibPredShift n ≤ fib c := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have ha2 : 2 ≤ greatestFib n := le_greatestFib.mpr hn
      have hrlt : n - fib (greatestFib n) < n :=
        Nat.sub_lt hn (fib_pos.mpr (by omega))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha2
      have hr_gf : greatestFib (n - fib (greatestFib n)) ≤ k := by
        have hsub := greatestFib_sub_fib_greatestFib_le_greatestFib hn.ne'
        omega
      have ihr : fibPredShift (n - fib (greatestFib n)) ≤ fib k := ih _ hrlt hr_gf
      have hf_add : fib (greatestFib n) = fib k + fib (k + 1) := by
        rw [hk]
        exact fib_add_two
      have hf_le : fib (greatestFib n) ≤ fib c := fib_mono h
      rw [fibPredShift_of_pos hn, show greatestFib n - 1 = k + 1 by omega]
      omega

/-! ### Interaction with `Nat.fibSuccShift` and Galois insertion -/

private lemma map_fib_succ_sum {l : List ℕ} (hl : ∀ k ∈ l, 1 ≤ k) :
    (l.map fun k ↦ fib (k + 1)).sum =
      (l.map fib).sum + (l.map fun k ↦ fib (k - 1)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have hfa : fib (a + 1) = fib (a - 1) + fib a := fib_add_one (by omega)
    have iht := ih fun k hk ↦ hl k (List.mem_cons_of_mem a hk)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Termwise Fibonacci recurrence `F_{k + 1} = F_k + F_{k - 1}` across `m.zeckendorf` expresses
`fibSuccShift m` as `m + fibPredShift m`. -/
theorem fibSuccShift_eq_add_fibPredShift (m : ℕ) :
    fibSuccShift m = m + fibPredShift m := by
  rw [fibSuccShift_def, fibPredShift_def]
  have h1 : ∀ k ∈ m.zeckendorf, 1 ≤ k := fun k hk ↦
    le_trans (by decide) ((isZeckendorfRep_zeckendorf m).two_le_of_mem hk)
  rw [map_fib_succ_sum h1, sum_zeckendorf_fib]

/-- `fibPredShift` is a left inverse to `fibSuccShift`. -/
@[simp]
theorem fibPredShift_fibSuccShift (m : ℕ) :
    fibPredShift (fibSuccShift m) = m := by
  rw [fibPredShift_def, zeckendorf_fibSuccShift, List.map_map]
  simp only [Function.comp_def, add_tsub_cancel_right, sum_zeckendorf_fib]

private lemma fibSuccShift_of_pos {m : ℕ} (hm : 0 < m) :
    fibSuccShift m = fib (greatestFib m + 1) + fibSuccShift (m - fib (greatestFib m)) := by
  rw [fibSuccShift_def, zeckendorf_of_pos hm, List.map_cons, List.sum_cons, ← fibSuccShift_def]

/-- **Zeckendorf Shift Adjunction.** For all `n, m : ℕ`, `fibPredShift n ≤ m` holds if and only if
`n ≤ fibSuccShift m`. -/
theorem fibPredShift_le_iff_le_fibSuccShift {n m : ℕ} :
    fibPredShift n ≤ m ↔ n ≤ fibSuccShift m := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hn.ne']
      · set a := greatestFib n
        set r := n - fib a
        set b := greatestFib m
        set s := m - fib b
        have ha2 : 2 ≤ a := le_greatestFib.mpr hn
        have hr_lt : r < n := Nat.sub_lt hn (fib_pos.mpr (by omega))
        have hn_eq : n = fib a + r := (Nat.add_sub_of_le (fib_greatestFib_le n)).symm
        have hm_eq : m = fib b + s := (Nat.add_sub_of_le (fib_greatestFib_le m)).symm
        have hpred_n : fibPredShift n = fib (a - 1) + fibPredShift r := fibPredShift_of_pos hn
        have hsucc_m : fibSuccShift m = fib (b + 1) + fibSuccShift s := fibSuccShift_of_pos hm
        rcases lt_trichotomy a (b + 1) with hab | hab | hab
        · have hpred_le : fibPredShift n ≤ fib b :=
            fibPredShift_le_fib_of_greatestFib_le (by omega)
          have hn_lt : n < fib (a + 1) := lt_fib_greatestFib_add_one n
          have hf_le : fib (a + 1) ≤ fib (b + 1) := fib_mono hab
          omega
        · have ha_sub : a - 1 = b := by omega
          rw [hpred_n, ha_sub, hsucc_m, hm_eq]
          nth_rw 1 [hn_eq]
          rw [hab, Nat.add_le_add_iff_left, Nat.add_le_add_iff_left]
          exact ih r hr_lt
        · have hm_lt : m < fib (b + 1) := lt_fib_greatestFib_add_one m
          have hf_le1 : fib (b + 1) ≤ fib (a - 1) := fib_mono (by omega)
          have hsucc_lt : fibSuccShift m < fib (b + 2) := by
            rw [← sum_zeckendorf_fib (fibSuccShift m)]
            refine (isZeckendorfRep_zeckendorf (fibSuccShift m)).sum_fib_lt ?_
            rw [zeckendorf_fibSuccShift, zeckendorf_of_pos hm]
            simpa using hm_lt
          have hf_le2 : fib (b + 2) ≤ fib a := fib_mono (by omega)
          have ha_le : fib a ≤ n := fib_greatestFib_le n
          omega

/-- Strict inequality form of the Zeckendorf shift adjunction:
`m < fibPredShift n ↔ fibSuccShift m < n`. -/
theorem lt_fibPredShift_iff_fibSuccShift_lt {m n : ℕ} :
    m < fibPredShift n ↔ fibSuccShift m < n :=
  lt_iff_lt_of_le_iff_le fibPredShift_le_iff_le_fibSuccShift

/-- `fibPredShift` and `fibSuccShift` form an order-theoretic `GaloisConnection` on `ℕ`. -/
theorem gc_fibPredShift_fibSuccShift : GaloisConnection fibPredShift fibSuccShift :=
  fun _ _ ↦ fibPredShift_le_iff_le_fibSuccShift

/-- Bundled `GaloisInsertion` between `fibPredShift` (lower adjoint) and `fibSuccShift`
(upper adjoint) on `ℕ`. -/
@[expose] def giFibPredSuccShift : GaloisInsertion fibPredShift fibSuccShift where
  choice n _ := fibPredShift n
  gc := gc_fibPredShift_fibSuccShift
  le_l_u m := (fibPredShift_fibSuccShift m).ge
  choice_eq _ _ := rfl

/-- `fibPredShift` is monotone on `ℕ`. -/
theorem fibPredShift_monotone : Monotone fibPredShift :=
  gc_fibPredShift_fibSuccShift.monotone_l

/-- Unit inequality of the Galois connection: `n ≤ fibSuccShift (fibPredShift n)`. -/
theorem le_fibSuccShift_fibPredShift (n : ℕ) : n ≤ fibSuccShift (fibPredShift n) :=
  gc_fibPredShift_fibSuccShift.le_u_l n

/-- `n` is fixed by `fibSuccShift ∘ fibPredShift` if and only if `2` does not appear in
`n.zeckendorf`. -/
theorem fibSuccShift_fibPredShift_eq_self_iff {n : ℕ} :
    fibSuccShift (fibPredShift n) = n ↔ 2 ∉ n.zeckendorf := by
  rw [← mem_range_fibSuccShift_iff]
  refine ⟨fun h ↦ ⟨fibPredShift n, h⟩, ?_⟩
  rintro ⟨m, rfl⟩
  rw [fibPredShift_fibSuccShift]

/-! ### Consecutive-integer Zeckendorf dichotomy -/

private lemma exists_append_singleton_two_of_mem {l : List ℕ} (hl : l.IsZeckendorfRep)
    (h2 : 2 ∈ l) :
    ∃ l₀ : List ℕ, l = l₀ ++ [2] ∧ l₀.IsZeckendorfRep ∧ ∀ x ∈ l₀, 4 ≤ x := by
  induction l with
  | nil => simp at h2
  | cons a t ih =>
    have hall : ∀ y ∈ t, y + 2 ≤ a := (List.pairwise_cons.mp hl.pairwise_add_two_le).1
    obtain ⟨_, _, ht⟩ := List.isZeckendorfRep_cons_iff.mp hl
    rcases List.mem_cons.mp h2 with rfl | h2t
    · cases t with
      | nil => exact ⟨[], rfl, List.IsZeckendorfRep_nil, by simp⟩
      | cons b t' =>
        have hb2 : 2 ≤ b := ht.two_le_of_mem List.mem_cons_self
        have hb_le : b + 2 ≤ 2 := hall b List.mem_cons_self
        omega
    · obtain ⟨l₀, rfl, hl₀, h4⟩ := ih ht h2t
      have ha4 : 4 ≤ a := hall 2 h2t
      refine ⟨a :: l₀, List.cons_append, ?_, ?_⟩
      · rw [List.isZeckendorfRep_cons_iff]
        refine ⟨by omega, ?_, hl₀⟩
        cases l₀ with
        | nil => simp
        | cons b l₀' =>
          simp only [List.head?_cons, Option.mem_some_iff, forall_eq']
          exact hall b (by simp)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact ha4
        · exact h4 x hxl

/-- Two consecutive natural numbers cannot both contain `2` in their Zeckendorf representations:
if `2 ∈ n.zeckendorf`, then `2 ∉ (n + 1).zeckendorf`. -/
theorem two_notMem_zeckendorf_succ_of_two_mem {n : ℕ} (h : 2 ∈ n.zeckendorf) :
    2 ∉ (n + 1).zeckendorf := by
  intro hsucc
  obtain ⟨l₁, hl₁_eq, hl₁_rep, hl₁_ge4⟩ :=
    exists_append_singleton_two_of_mem (isZeckendorfRep_zeckendorf (n + 1)) hsucc
  have hsum_succ : ((l₁ ++ [2]).map fib).sum = n + 1 := by
    rw [← hl₁_eq]
    exact sum_zeckendorf_fib (n + 1)
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, fib_two, Nat.add_zero] at hsum_succ
  have hsum : (l₁.map fib).sum = n := by omega
  have hzeck_n : n.zeckendorf = l₁ := by
    rw [← hsum]
    exact zeckendorf_sum_fib hl₁_rep
  have h4 : 4 ≤ 2 := hl₁_ge4 2 (hzeck_n ▸ h)
  omega

/-- Whenever `fibSuccShift (fibPredShift n) ≠ n`, the excess is exactly `1`:
`fibSuccShift (fibPredShift n) = n + 1`. -/
theorem fibSuccShift_fibPredShift_eq_add_one_of_ne {n : ℕ}
    (hne : fibSuccShift (fibPredShift n) ≠ n) :
    fibSuccShift (fibPredShift n) = n + 1 := by
  have h2 : 2 ∈ n.zeckendorf := by
    by_contra hnot2
    exact hne (fibSuccShift_fibPredShift_eq_self_iff.mpr hnot2)
  have hnot2_succ : 2 ∉ (n + 1).zeckendorf := two_notMem_zeckendorf_succ_of_two_mem h2
  have hsucc_eq : fibSuccShift (fibPredShift (n + 1)) = n + 1 :=
    fibSuccShift_fibPredShift_eq_self_iff.mpr hnot2_succ
  have hle : n ≤ fibSuccShift (fibPredShift n) := le_fibSuccShift_fibPredShift n
  have hmono : fibSuccShift (fibPredShift n) ≤ fibSuccShift (fibPredShift (n + 1)) :=
    fibSuccShift_strictMono.monotone (fibPredShift_monotone (Nat.le_succ n))
  omega

/-- Whenever `fibSuccShift (fibPredShift n) ≠ n`, advancing from `n` to `n + 1` leaves
`fibPredShift` unchanged. -/
theorem fibPredShift_add_one_eq_of_ne {n : ℕ}
    (hne : fibSuccShift (fibPredShift n) ≠ n) :
    fibPredShift (n + 1) = fibPredShift n := by
  rw [← fibSuccShift_fibPredShift_eq_add_one_of_ne hne, fibPredShift_fibSuccShift]

/-- Exact unit-step recurrence for `fibPredShift`: advancing from `n` to `n + 1` preserves
`fibPredShift` if `2 ∈ n.zeckendorf`, and increments `fibPredShift` by `1` otherwise. -/
theorem fibPredShift_add_one (n : ℕ) :
    fibPredShift (n + 1) = if 2 ∈ n.zeckendorf then fibPredShift n else fibPredShift n + 1 := by
  split_ifs with h2
  · refine fibPredShift_add_one_eq_of_ne fun heq ↦ ?_
    exact (fibSuccShift_fibPredShift_eq_self_iff.mp heq) h2
  · have heq : fibSuccShift (fibPredShift n) = n :=
      fibSuccShift_fibPredShift_eq_self_iff.mpr h2
    apply le_antisymm
    · rw [fibPredShift_le_iff_le_fibSuccShift]
      have hlt : fibSuccShift (fibPredShift n) < fibSuccShift (fibPredShift n + 1) :=
        fibSuccShift_strictMono (Nat.lt_succ_self _)
      omega
    · by_contra hlt
      have hle : fibPredShift (n + 1) ≤ fibPredShift n := by omega
      have hn_le : n + 1 ≤ fibSuccShift (fibPredShift n) :=
        fibPredShift_le_iff_le_fibSuccShift.mp hle
      omega

end Papers.arxiv_1409_0656
