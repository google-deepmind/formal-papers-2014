module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Total Irregularity and
   $f_t$-Irregularity of Linear Jaco Graphs", arXiv:1406.6168 (submitted 2014-06-24; revised
   2016-01-12), https://arxiv.org/abs/1406.6168. Original paper copyright (c) 2014-2016 Johan Kok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1406_6168.Irregularity
public import Papers.arxiv_1406_6168.JacoGraph

/-!
# Step Recursions for Total and Fibonaccian Irregularity of Linear Jaco Graphs

This module formalizes the step-transition recursions and certified small-order evaluations for the
total irregularity $\mathrm{irr}_t(J^*_n(x))$ and total fibonaccian irregularity
$\mathrm{firr}_t(J^*_n(x))$ of finite underlying linear Jaco graphs $J^*_n(x)$ from Sections 2 and 3
of Johan Kok, *"Total Irregularity and $f_t$-Irregularity of Linear Jaco Graphs"*
(`arXiv:1406.6168`, staged revision updated `2016-01-12`):

1. **Certified evaluations for $1 \le n \le 12$ and tabulated-value checks**:
   exact sequences of $\mathrm{irr}_t(J^*_n(x))$ (`map_totalIrregularity_jacoGraph_twelve`), vertex
   Fibonacci weights of $J^*_{12}(x)$ (`map_fibWeight_jacoGraph_twelve`), and
   $\mathrm{firr}_t(J^*_n(x))$ (`map_fibTotalIrregularity_jacoGraph_twelve`), together with
   $\mathrm{irr}_t(J^*_{12}(x)) = 148 \ne 149$ and $\mathrm{firr}_t(J^*_8(x)) = 42 \ne 54$.
2. **Step recursion for total irregularity**:
   cross-partition pair counts `jacoSplitLeCount` ($\ell_1$) and `jacoSplitGtCount` ($\ell_2$),
   their rectangle-cardinality sum identity $\ell_1 + \ell_2 = \Delta(J^*_n) (n - \Delta(J^*_n))$,
   refutation of the literal triangular-sum expression
   $\sum_{i=1}^{\ell_1} i - \sum_{i=1}^{\ell_2} i$ at $n = 4$
   (`totalIrregularity_jacoGraph_five_ne_triangular`), and the exact step identity
   `totalIrregularity_jacoGraph_succ` for all $n \in \mathbb{N}$.
3. **Lumin's step recursion for total fibonaccian irregularity**:
   per-vertex front-comparison counts `luminGtCount` ($\ell_{(1,i)}$) and `luminLeCount`
   ($\ell_{(2,i)}$), their partition identity $\ell_{(1,i)} + \ell_{(2,i)} = \Delta(J^*_n)$, the
   exact step identity `fibTotalIrregularity_jacoGraph_succ` for all $n \in \mathbb{N}$, and the
   non-degenerate benchmark check at $n = 8$ (`jacoSplitCount_eight_pos_and_irregularity_nine`).

## Main declarations

- `map_totalIrregularity_jacoGraph_twelve`, `totalIrregularity_jacoGraph_twelve`,
  `totalIrregularity_jacoGraph_twelve_ne`
- `map_fibWeight_jacoGraph_twelve`, `map_fibTotalIrregularity_jacoGraph_twelve`,
  `fibTotalIrregularity_jacoGraph_eight`, `fibTotalIrregularity_jacoGraph_eight_ne`
- `jacoSplitLeCount`, `jacoSplitGtCount`, `jacoSplitLeCount_add_jacoSplitGtCount`,
  `totalIrregularity_jacoGraph_five_ne_triangular`, `totalIrregularity_jacoGraph_succ`
- `luminGtCount`, `luminLeCount`, `luminGtCount_add_luminLeCount`,
  `fibTotalIrregularity_jacoGraph_succ`, `jacoSplitCount_eight_pos_and_irregularity_nine`

## Source correspondence

- `main.tex`:
  - Section 2, Table 1 (lines 58–87): `map_totalIrregularity_jacoGraph_twelve`,
    `totalIrregularity_jacoGraph_twelve`, `totalIrregularity_jacoGraph_twelve_ne`.
  - Section 2, Theorem 2.1 (lines 90–105): `jacoSplitLeCount`, `jacoSplitGtCount`,
    `jacoSplitLeCount_add_jacoSplitGtCount`, `totalIrregularity_jacoGraph_five_ne_triangular`,
    `totalIrregularity_jacoGraph_succ`.
  - Section 3, Table 2 (lines 111–140): `map_fibWeight_jacoGraph_twelve`,
    `map_fibTotalIrregularity_jacoGraph_twelve`, `fibTotalIrregularity_jacoGraph_eight`,
    `fibTotalIrregularity_jacoGraph_eight_ne`.
  - Section 3, Theorem 3.1 / Lumin's Theorem (lines 142–155): `luminGtCount`, `luminLeCount`,
    `luminGtCount_add_luminLeCount`, `fibTotalIrregularity_jacoGraph_succ`,
    `jacoSplitCount_eight_pos_and_irregularity_nine`.

## Formalization notes

Four statement or manual-tabulation discrepancies in `main.tex` are documented and resolved here:
- In Section 2, Table 1, row $i = 12$ (line 85), the manually computed entry lists
  $\mathrm{irr}_t(J^*_{12}(x)) = 149$ for degree sequence $(1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 5, 4)$,
  whereas the exact value is $148$ (`totalIrregularity_jacoGraph_twelve`,
  `totalIrregularity_jacoGraph_twelve_ne`).
- In Section 2, Theorem 2.1 (lines 92 and 104), the recursive formula writes the triangular sums
  $\sum_{i=1}^{\ell_1} i - \sum_{i=1}^{\ell_2} i$ in place of
  $\sum_{i=1}^{\ell_1} 1 - \sum_{i=1}^{\ell_2} 1 = \ell_1 - \ell_2$ (each cross-pair contributes
  $\pm 1$, as derived in lines 98–100). At $n = 4$ ($\ell_1 = 3$, $\ell_2 = 1$), the triangular-sum
  expression evaluates to $11 \ne 8 = \mathrm{irr}_t(J^*_5(x))$
  (`totalIrregularity_jacoGraph_five_ne_triangular`); replacing the summand $i$ by $1$ yields
  `totalIrregularity_jacoGraph_succ`.
- In Section 3, Table 2, row $i = 8$ (line 130), the manually computed entry lists
  $\mathrm{firr}_t(J^*_8(x)) = 54$ for Fibonacci-weight sequence $(1, 1, 2, 3, 5, 3, 3, 2)$,
  whereas the exact value is $42$ (`fibTotalIrregularity_jacoGraph_eight`,
  `fibTotalIrregularity_jacoGraph_eight_ne`).
- In Section 3, Theorem 3.1 (line 145), the outer summation index in
  $\sum_{j=k+1}^{n-1} \sum_{j=i+1}^{n}$ is a typographical slip for $i = k + 1, \dots, n - 1$;
  note also that the concluding proof display (line 154) writes $k$ where the theorem statement
  (lines 144–147) accurately distinguishes $\ell_{(1,i)} - \ell_{(2,i)}$. The theorem statement
  itself (with outer index $i$) holds identically for all $n$
  (`fibTotalIrregularity_jacoGraph_succ`).
-/

public section

open scoped Finset

namespace Papers.arxiv_1406_6168

open SimpleGraph

/-! ### 1. Certified Small-Order Tables (`1 ≤ n ≤ 12`) -/

private def jacoInDegTable : List ℕ := [0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]

private lemma jacoInDegree_eq_table {k : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    jacoInDegree k = jacoInDegTable.getD k 0 := by
  have hd := map_jacoInDegree_and_jacoOutDegree_twelve.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  match k with
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 0 => omega
  | k + 13 => omega

private lemma degree_jacoGraph_eq_table {n : ℕ} (hn : n ≤ 12) (u : Fin n) :
    (jacoGraph n).degree u =
      min ((u : ℕ) + 1) (n - ((u : ℕ) + 1) + jacoInDegTable.getD ((u : ℕ) + 1) 0) := by
  rw [degree_jacoGraph, jacoInDegree_eq_table (by omega) (by have := u.isLt; omega)]

private lemma maxDegree_jacoGraph_eq_table {n : ℕ} (hn : n ≤ 11) :
    (jacoGraph n).maxDegree = n - jacoInDegTable.getD (n + 1) 0 := by
  rw [maxDegree_jacoGraph, jacoInDegree_eq_table (by omega) (by omega)]

private def totalIrregTableVal (n : ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
    (((min ((i : ℕ) + 1)
        (n - ((i : ℕ) + 1) + jacoInDegTable.getD ((i : ℕ) + 1) 0) : ℕ) : ℤ) -
      ((min ((j : ℕ) + 1)
        (n - ((j : ℕ) + 1) + jacoInDegTable.getD ((j : ℕ) + 1) 0) : ℕ) : ℤ)).natAbs

private lemma totalIrregularity_jacoGraph_eq_tableVal {n : ℕ} (hn : n ≤ 12) :
    totalIrregularity (jacoGraph n) = totalIrregTableVal n := by
  rw [totalIrregularity_fin_eq, totalIrregTableVal]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degree_jacoGraph_eq_table hn i, degree_jacoGraph_eq_table hn j]

private def fibTotalIrregTableVal (n : ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
    ((Nat.fib (min ((i : ℕ) + 1)
        (n - ((i : ℕ) + 1) + jacoInDegTable.getD ((i : ℕ) + 1) 0)) : ℤ) -
      Nat.fib (min ((j : ℕ) + 1)
        (n - ((j : ℕ) + 1) + jacoInDegTable.getD ((j : ℕ) + 1) 0))).natAbs

private lemma fibTotalIrregularity_jacoGraph_eq_tableVal {n : ℕ} (hn : n ≤ 12) :
    fibTotalIrregularity (jacoGraph n) = fibTotalIrregTableVal n := by
  rw [fibTotalIrregularity_fin_eq, fibTotalIrregTableVal]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fibWeight_def, fibWeight_def, degree_jacoGraph_eq_table hn i, degree_jacoGraph_eq_table hn j]

/-- Certified values of `totalIrregularity (jacoGraph n)` for `n = 1, ..., 12`. -/
theorem map_totalIrregularity_jacoGraph_twelve :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun n ↦ totalIrregularity (jacoGraph n)) =
      [0, 0, 2, 4, 8, 14, 26, 42, 60, 86, 116, 148] := by
  have heq : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map
      fun n ↦ totalIrregularity (jacoGraph n)) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map totalIrregTableVal := by
    refine List.map_congr_left fun n hn ↦ totalIrregularity_jacoGraph_eq_tableVal ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  rw [heq]
  decide

/-- The underlying linear Jaco graph `jacoGraph 12` has total irregularity `148`. -/
theorem totalIrregularity_jacoGraph_twelve : totalIrregularity (jacoGraph 12) = 148 := by
  have h := map_totalIrregularity_jacoGraph_twelve
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2

/-- The total irregularity of `jacoGraph 12` is not `149`. -/
theorem totalIrregularity_jacoGraph_twelve_ne : totalIrregularity (jacoGraph 12) ≠ 149 := by
  rw [totalIrregularity_jacoGraph_twelve]
  decide

/-- Explicit Fibonacci-weight sequence of `jacoGraph 12`. -/
theorem map_fibWeight_jacoGraph_twelve :
    (List.ofFn fun u : Fin 12 ↦ fibWeight (jacoGraph 12) u) =
      [1, 1, 2, 3, 5, 8, 13, 13, 8, 8, 5, 3] := by
  have hfn : (fun u : Fin 12 ↦ fibWeight (jacoGraph 12) u) =
      Nat.fib ∘ fun u : Fin 12 ↦ (jacoGraph 12).degree u := by
    ext u
    exact fibWeight_def (jacoGraph 12) u
  rw [hfn, ← List.map_ofFn, map_degree_jacoGraph_twelve]
  decide

/-- Certified values of `fibTotalIrregularity (jacoGraph n)` for `n = 1, ..., 12`. -/
theorem map_fibTotalIrregularity_jacoGraph_twelve :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun n ↦ fibTotalIrregularity (jacoGraph n)) =
      [0, 0, 0, 0, 4, 9, 20, 42, 70, 133, 224, 322] := by
  have heq : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map
      fun n ↦ fibTotalIrregularity (jacoGraph n)) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fibTotalIrregTableVal := by
    refine List.map_congr_left fun n hn ↦ fibTotalIrregularity_jacoGraph_eq_tableVal ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  rw [heq]
  decide

/-- The underlying linear Jaco graph `jacoGraph 8` has total fibonaccian irregularity `42`. -/
theorem fibTotalIrregularity_jacoGraph_eight : fibTotalIrregularity (jacoGraph 8) = 42 := by
  have h := map_fibTotalIrregularity_jacoGraph_twelve
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact h.2.2.2.2.2.2.2.1

/-- The total fibonaccian irregularity of `jacoGraph 8` is not `54`. -/
theorem fibTotalIrregularity_jacoGraph_eight_ne : fibTotalIrregularity (jacoGraph 8) ≠ 54 := by
  rw [fibTotalIrregularity_jacoGraph_eight]
  decide

/-! ### 2. Step Partition Helpers -/

private lemma card_filter_lt_maxDegree (n : ℕ) :
    (Finset.univ.filter (fun u : Fin n ↦ (u : ℕ) < (jacoGraph n).maxDegree)).card =
      (jacoGraph n).maxDegree := by
  have hle : (jacoGraph n).maxDegree ≤ n := maxDegree_jacoGraph_le n
  refine (Finset.card_bij (fun (u : Fin n) _ ↦ (u : ℕ))
    (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)).trans (Finset.card_range _)
  have hm_lt : m < (jacoGraph n).maxDegree := Finset.mem_range.mp hm
  exact ⟨⟨m, lt_of_lt_of_le hm_lt hle⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩

private lemma card_filter_maxDegree_le (n : ℕ) :
    (Finset.univ.filter (fun u : Fin n ↦ (jacoGraph n).maxDegree ≤ (u : ℕ))).card =
      n - (jacoGraph n).maxDegree := by
  have hnot : Finset.univ.filter (fun u : Fin n ↦ ¬ (u : ℕ) < (jacoGraph n).maxDegree) =
      Finset.univ.filter (fun u : Fin n ↦ (jacoGraph n).maxDegree ≤ (u : ℕ)) := by
    ext u
    simp only [Finset.mem_filter, not_lt]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun u : Fin n ↦ (u : ℕ) < (jacoGraph n).maxDegree)
  rw [hnot, card_filter_lt_maxDegree, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma sum_Ioi_split_at {n : ℕ} (k : ℕ) (f : Fin n → Fin n → ℤ)
    (h_lt : ∀ p q : Fin n, (p : ℕ) < k → (q : ℕ) < k → f p q = 0) :
    (∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f p q) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), f j i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
        ∑ j ∈ Finset.Ioi i, f i j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n ↦ (p : ℕ) < k)]
  have hnot : Finset.univ.filter (fun p : Fin n ↦ ¬ (p : ℕ) < k) =
      Finset.univ.filter (fun p : Fin n ↦ k ≤ (p : ℕ)) := by
    ext p
    simp only [Finset.mem_filter, not_lt]
  rw [hnot]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioi j) (fun i : Fin n ↦ (i : ℕ) < k)]
  have hzero : ∑ i ∈ (Finset.Ioi j).filter (fun i : Fin n ↦ (i : ℕ) < k), f j i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ h_lt j i hj_lt (Finset.mem_filter.mp hi).2
  have htail : (Finset.Ioi j).filter (fun i : Fin n ↦ ¬ (i : ℕ) < k) =
      Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and, not_lt, Fin.lt_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le hj_lt h, h⟩⟩
  rw [hzero, zero_add, htail]

private lemma totalWeightIrregularity_jacoGraph_step {n : ℕ} (g : ℕ → ℤ) :
    (totalWeightIrregularity (fun v : Fin (n + 1) ↦ g ((jacoGraph (n + 1)).degree v)) : ℤ) =
      (totalWeightIrregularity (fun u : Fin n ↦ g ((jacoGraph n).degree u)) : ℤ) +
        (∑ i : Fin n,
          |g (n - (jacoGraph n).maxDegree) - g ((jacoGraph (n + 1)).degree i.castSucc)|) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (jacoGraph n).maxDegree),
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
            (|g ((jacoGraph n).degree j) - g ((jacoGraph n).degree i + 1)| -
              |g ((jacoGraph n).degree j) - g ((jacoGraph n).degree i)|)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
          ∑ j ∈ Finset.Ioi i,
            (|g ((jacoGraph n).degree i + 1) - g ((jacoGraph n).degree j + 1)| -
              |g ((jacoGraph n).degree i) - g ((jacoGraph n).degree j)|)) := by
  set k := (jacoGraph n).maxDegree
  let w : Fin n → ℤ := fun u ↦ g ((jacoGraph n).degree u)
  let w' : Fin n → ℤ := fun u ↦ g ((jacoGraph (n + 1)).degree u.castSucc)
  have hsucc := congrArg (Nat.cast : ℕ → ℤ)
    (totalWeightIrregularity_fin_succ
      (fun v : Fin (n + 1) ↦ g ((jacoGraph (n + 1)).degree v)))
  simp only [Nat.cast_add, Nat.cast_sum, Int.natCast_natAbs, degree_jacoGraph_succ_last] at hsucc
  have hdiff : (totalWeightIrregularity w' : ℤ) - (totalWeightIrregularity w : ℤ) =
      ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, (|w' p - w' q| - |w p - w q|) := by
    rw [cast_totalWeightIrregularity_fin_eq, cast_totalWeightIrregularity_fin_eq,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_sub_distrib _ _).symm
  have hsplit := sum_Ioi_split_at k (fun p q ↦ |w' p - w' q| - |w p - w q|) fun p q hp hq ↦ by
    dsimp only [w', w]
    rw [degree_jacoGraph_succ_castSucc_of_lt hp, degree_jacoGraph_succ_castSucc_of_lt hq, sub_self]
  have hcross : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
        (|w' j - w' i| - |w j - w i|)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
          (|g ((jacoGraph n).degree j) - g ((jacoGraph n).degree i + 1)| -
            |g ((jacoGraph n).degree j) - g ((jacoGraph n).degree i)|) :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [w', w]
      rw [degree_jacoGraph_succ_castSucc_of_lt (Finset.mem_filter.mp hj).2,
        degree_jacoGraph_succ_castSucc_of_le (Finset.mem_filter.mp hi).2]
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
      ∑ j ∈ Finset.Ioi i, (|w' i - w' j| - |w i - w j|)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
        ∑ j ∈ Finset.Ioi i,
          (|g ((jacoGraph n).degree i + 1) - g ((jacoGraph n).degree j + 1)| -
            |g ((jacoGraph n).degree i) - g ((jacoGraph n).degree j)|) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hi_le : k ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
      have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      dsimp only [w', w]
      rw [degree_jacoGraph_succ_castSucc_of_le hi_le,
        degree_jacoGraph_succ_castSucc_of_le (le_of_lt (lt_of_le_of_lt hi_le hij))]
  rw [hcross, htail] at hsplit
  rw [hsucc]
  change (totalWeightIrregularity w' : ℤ) + _ = (totalWeightIrregularity w : ℤ) + _ + _ + _
  linarith

/-! ### 3. Step Recursion for Total Irregularity -/

/-- Number $\ell_1$ of vertex pairs `(u, v)` in `jacoGraph n` with
`(u : ℕ) < (jacoGraph n).maxDegree`, `(jacoGraph n).maxDegree ≤ (v : ℕ)`, and
`(jacoGraph n).degree u ≤ (jacoGraph n).degree v`. -/
@[expose] def jacoSplitLeCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    (p.1 : ℕ) < (jacoGraph n).maxDegree ∧
      (jacoGraph n).maxDegree ≤ (p.2 : ℕ) ∧
      (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2).card

/-- Definitional unfolding of `jacoSplitLeCount`. -/
theorem jacoSplitLeCount_def (n : ℕ) :
    jacoSplitLeCount n =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
        (p.1 : ℕ) < (jacoGraph n).maxDegree ∧
          (jacoGraph n).maxDegree ≤ (p.2 : ℕ) ∧
          (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2).card := rfl

@[simp, grind =] theorem jacoSplitLeCount_zero : jacoSplitLeCount 0 = 0 := by
  rw [jacoSplitLeCount_def]
  simp

/-- Number $\ell_2$ of vertex pairs `(u, v)` in `jacoGraph n` with
`(u : ℕ) < (jacoGraph n).maxDegree`, `(jacoGraph n).maxDegree ≤ (v : ℕ)`, and
`(jacoGraph n).degree v < (jacoGraph n).degree u`. -/
@[expose] def jacoSplitGtCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    (p.1 : ℕ) < (jacoGraph n).maxDegree ∧
      (jacoGraph n).maxDegree ≤ (p.2 : ℕ) ∧
      (jacoGraph n).degree p.2 < (jacoGraph n).degree p.1).card

/-- Definitional unfolding of `jacoSplitGtCount`. -/
theorem jacoSplitGtCount_def (n : ℕ) :
    jacoSplitGtCount n =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
        (p.1 : ℕ) < (jacoGraph n).maxDegree ∧
          (jacoGraph n).maxDegree ≤ (p.2 : ℕ) ∧
          (jacoGraph n).degree p.2 < (jacoGraph n).degree p.1).card := rfl

@[simp, grind =] theorem jacoSplitGtCount_zero : jacoSplitGtCount 0 = 0 := by
  rw [jacoSplitGtCount_def]
  simp

private lemma filter_jacoSplit_box (n : ℕ) :
    (Finset.univ.filter (fun u : Fin n ↦ (u : ℕ) < (jacoGraph n).maxDegree)) ×ˢ
      (Finset.univ.filter (fun v : Fin n ↦ (jacoGraph n).maxDegree ≤ (v : ℕ))) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦
        (p.1 : ℕ) < (jacoGraph n).maxDegree ∧ (jacoGraph n).maxDegree ≤ (p.2 : ℕ)) := by
  ext ⟨u, v⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The cross-partition counts `jacoSplitLeCount n` and `jacoSplitGtCount n` sum to the rectangle
size `(jacoGraph n).maxDegree * (n - (jacoGraph n).maxDegree)`. -/
theorem jacoSplitLeCount_add_jacoSplitGtCount (n : ℕ) :
    jacoSplitLeCount n + jacoSplitGtCount n =
      (jacoGraph n).maxDegree * (n - (jacoGraph n).maxDegree) := by
  let R := Finset.univ.filter (fun p : Fin n × Fin n ↦
    (p.1 : ℕ) < (jacoGraph n).maxDegree ∧ (jacoGraph n).maxDegree ≤ (p.2 : ℕ))
  have hle : jacoSplitLeCount n =
      (R.filter fun p ↦ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2).card := by
    rw [jacoSplitLeCount_def]
    congr 1
    ext p
    simp only [R, Finset.mem_filter, and_assoc]
  have hgt : jacoSplitGtCount n =
      (R.filter fun p ↦ ¬ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2).card := by
    rw [jacoSplitGtCount_def]
    congr 1
    ext p
    simp only [R, Finset.mem_filter, not_le, and_assoc]
  rw [hle, hgt, Finset.card_filter_add_card_filter_not]
  dsimp only [R]
  rw [← filter_jacoSplit_box, Finset.card_product, card_filter_lt_maxDegree,
    card_filter_maxDegree_le]

private lemma jacoSplitLeCount_eq_table {n : ℕ} (hn : n ≤ 11) :
    jacoSplitLeCount n =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦
        (p.1 : ℕ) < n - jacoInDegTable.getD (n + 1) 0 ∧
          n - jacoInDegTable.getD (n + 1) 0 ≤ (p.2 : ℕ) ∧
          min ((p.1 : ℕ) + 1) (n - ((p.1 : ℕ) + 1) + jacoInDegTable.getD ((p.1 : ℕ) + 1) 0) ≤
            min ((p.2 : ℕ) + 1)
              (n - ((p.2 : ℕ) + 1) + jacoInDegTable.getD ((p.2 : ℕ) + 1) 0))).card := by
  rw [jacoSplitLeCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, maxDegree_jacoGraph_eq_table hn,
    degree_jacoGraph_eq_table (by omega : n ≤ 12)]

private lemma jacoSplitGtCount_eq_table {n : ℕ} (hn : n ≤ 11) :
    jacoSplitGtCount n =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦
        (p.1 : ℕ) < n - jacoInDegTable.getD (n + 1) 0 ∧
          n - jacoInDegTable.getD (n + 1) 0 ≤ (p.2 : ℕ) ∧
          min ((p.2 : ℕ) + 1) (n - ((p.2 : ℕ) + 1) + jacoInDegTable.getD ((p.2 : ℕ) + 1) 0) <
            min ((p.1 : ℕ) + 1)
              (n - ((p.1 : ℕ) + 1) + jacoInDegTable.getD ((p.1 : ℕ) + 1) 0))).card := by
  rw [jacoSplitGtCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, maxDegree_jacoGraph_eq_table hn,
    degree_jacoGraph_eq_table (by omega : n ≤ 12)]

/-- Counterexample at `n = 4` showing that replacing `jacoSplitLeCount 4 - jacoSplitGtCount 4` by
the triangular-number difference `∑_{i=1}^{ℓ₁} i - ∑_{i=1}^{ℓ₂} i` yields `11 ≠ 8 =
totalIrregularity (jacoGraph 5)`. -/
theorem totalIrregularity_jacoGraph_five_ne_triangular :
    (totalIrregularity (jacoGraph 5) : ℤ) ≠
      (totalIrregularity (jacoGraph 4) : ℤ) +
        (∑ i ∈ Finset.Icc 1 (jacoSplitLeCount 4), (i : ℤ)) -
        (∑ i ∈ Finset.Icc 1 (jacoSplitGtCount 4), (i : ℤ)) +
        ∑ i : Fin 4,
          |((4 - (jacoGraph 4).maxDegree : ℕ) : ℤ) -
            ((jacoGraph 5).degree i.castSucc : ℤ)| := by
  have h5 : totalIrregularity (jacoGraph 5) = 8 := by
    rw [totalIrregularity_jacoGraph_eq_tableVal (by omega)]
    decide
  have h4 : totalIrregularity (jacoGraph 4) = 4 := by
    rw [totalIrregularity_jacoGraph_eq_tableVal (by omega)]
    decide
  have hle4 : jacoSplitLeCount 4 = 3 := by
    rw [jacoSplitLeCount_eq_table (by omega)]
    decide
  have hgt4 : jacoSplitGtCount 4 = 1 := by
    rw [jacoSplitGtCount_eq_table (by omega)]
    decide
  have hmax4 : (jacoGraph 4).maxDegree = 2 := by
    rw [maxDegree_jacoGraph_eq_table (by omega)]
    decide
  have hsum4 : (∑ i : Fin 4,
      |((4 - 2 : ℕ) : ℤ) - ((jacoGraph 5).degree i.castSucc : ℤ)|) = 2 := by
    have hcongr : (∑ i : Fin 4,
        |((4 - 2 : ℕ) : ℤ) - ((jacoGraph 5).degree i.castSucc : ℤ)|) =
        ∑ i : Fin 4,
          |((4 - 2 : ℕ) : ℤ) -
            ((min ((i.castSucc : ℕ) + 1)
              (5 - ((i.castSucc : ℕ) + 1) +
                jacoInDegTable.getD ((i.castSucc : ℕ) + 1) 0) : ℕ) : ℤ)| :=
      Finset.sum_congr rfl fun i _ ↦ by rw [degree_jacoGraph_eq_table (by omega) i.castSucc]
    rw [hcongr]
    decide
  rw [h5, h4, hle4, hgt4, hmax4, hsum4]
  decide

/-- Exact step recursion for the total irregularity of `jacoGraph (n + 1)` in terms of
`jacoGraph n`, the cross-partition counts `jacoSplitLeCount n` and `jacoSplitGtCount n`, and the
degree differences at the newly adjoined vertex `Fin.last n`. -/
theorem totalIrregularity_jacoGraph_succ (n : ℕ) :
    (totalIrregularity (jacoGraph (n + 1)) : ℤ) =
      (totalIrregularity (jacoGraph n) : ℤ) +
        (jacoSplitLeCount n : ℤ) - (jacoSplitGtCount n : ℤ) +
        ∑ i : Fin n,
          |((n - (jacoGraph n).maxDegree : ℕ) : ℤ) -
            ((jacoGraph (n + 1)).degree i.castSucc : ℤ)| := by
  rw [totalIrregularity_def, totalIrregularity_def]
  have hstep := totalWeightIrregularity_jacoGraph_step (n := n) (fun d : ℕ ↦ (d : ℤ))
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
      ∑ j ∈ Finset.Ioi i,
        (|(((jacoGraph n).degree i + 1 : ℕ) : ℤ) - (((jacoGraph n).degree j + 1 : ℕ) : ℤ)| -
          |((jacoGraph n).degree i : ℤ) - ((jacoGraph n).degree j : ℤ)|)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      push_cast
      rw [add_sub_add_right_eq_sub, sub_self]
  let R := Finset.univ.filter (fun p : Fin n × Fin n ↦
    (p.1 : ℕ) < (jacoGraph n).maxDegree ∧ (jacoGraph n).maxDegree ≤ (p.2 : ℕ))
  have hcross : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (jacoGraph n).maxDegree),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
        (|((jacoGraph n).degree j : ℤ) - (((jacoGraph n).degree i + 1 : ℕ) : ℤ)| -
          |((jacoGraph n).degree j : ℤ) - ((jacoGraph n).degree i : ℤ)|)) =
      (jacoSplitLeCount n : ℤ) - (jacoSplitGtCount n : ℤ) := by
    rw [← Finset.sum_product', filter_jacoSplit_box]
    change ∑ p ∈ R, _ = _
    rw [← Finset.sum_filter_add_sum_filter_not R
      (fun p : Fin n × Fin n ↦ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2)]
    have hle_sum : (∑ p ∈ R.filter (fun p ↦ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2),
        (|((jacoGraph n).degree p.1 : ℤ) - (((jacoGraph n).degree p.2 + 1 : ℕ) : ℤ)| -
          |((jacoGraph n).degree p.1 : ℤ) - ((jacoGraph n).degree p.2 : ℤ)|)) =
        (jacoSplitLeCount n : ℤ) := by
      have hcard : (R.filter
          fun p ↦ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2).card =
          jacoSplitLeCount n := by
        rw [jacoSplitLeCount_def]
        congr 1
        ext p
        simp only [R, Finset.mem_filter, and_assoc]
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun p hp ↦ ?_, Finset.sum_const,
        nsmul_eq_mul, mul_one, hcard]
      have hdeg : (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2 :=
        (Finset.mem_filter.mp hp).2
      push_cast
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      ring
    have hgt_sum : (∑ p ∈ R.filter (fun p ↦ ¬ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2),
        (|((jacoGraph n).degree p.1 : ℤ) - (((jacoGraph n).degree p.2 + 1 : ℕ) : ℤ)| -
          |((jacoGraph n).degree p.1 : ℤ) - ((jacoGraph n).degree p.2 : ℤ)|)) =
        -(jacoSplitGtCount n : ℤ) := by
      have hcard : (R.filter
          fun p ↦ ¬ (jacoGraph n).degree p.1 ≤ (jacoGraph n).degree p.2).card =
          jacoSplitGtCount n := by
        rw [jacoSplitGtCount_def]
        congr 1
        ext p
        simp only [R, Finset.mem_filter, not_le, and_assoc]
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) fun p hp ↦ ?_, Finset.sum_const,
        nsmul_eq_mul, mul_neg, mul_one, hcard]
      have hdeg : (jacoGraph n).degree p.2 < (jacoGraph n).degree p.1 :=
        not_le.mp (Finset.mem_filter.mp hp).2
      push_cast
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      ring
    rw [hle_sum, hgt_sum]
    ring
  rw [htail, hcross] at hstep
  linarith

/-! ### 4. Lumin's Step Recursion for Total Fibonaccian Irregularity -/

/-- For a vertex `i : Fin n`, the count $\ell_{(1,i)}$ of front vertices `j : Fin n` with
`(j : ℕ) < (jacoGraph n).maxDegree` whose degree in `jacoGraph n` is strictly smaller than the
updated degree `(jacoGraph (n + 1)).degree i.castSucc`. -/
@[expose] def luminGtCount (n : ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦
    (j : ℕ) < (jacoGraph n).maxDegree ∧
      (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc)).card

/-- Definitional unfolding of `luminGtCount`. -/
theorem luminGtCount_def (n : ℕ) (i : Fin n) :
    luminGtCount n i =
      (Finset.univ.filter (fun j : Fin n ↦
        (j : ℕ) < (jacoGraph n).maxDegree ∧
          (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc)).card := rfl

/-- For a vertex `i : Fin n`, the count $\ell_{(2,i)}$ of front vertices `j : Fin n` with
`(j : ℕ) < (jacoGraph n).maxDegree` whose degree in `jacoGraph n` is at least the updated degree
`(jacoGraph (n + 1)).degree i.castSucc`. -/
@[expose] def luminLeCount (n : ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦
    (j : ℕ) < (jacoGraph n).maxDegree ∧
      (jacoGraph (n + 1)).degree i.castSucc ≤ (jacoGraph n).degree j)).card

/-- Definitional unfolding of `luminLeCount`. -/
theorem luminLeCount_def (n : ℕ) (i : Fin n) :
    luminLeCount n i =
      (Finset.univ.filter (fun j : Fin n ↦
        (j : ℕ) < (jacoGraph n).maxDegree ∧
          (jacoGraph (n + 1)).degree i.castSucc ≤ (jacoGraph n).degree j)).card := rfl

/-- At every vertex `i : Fin n`, the front-comparison counts `luminGtCount n i` and
`luminLeCount n i` sum to `(jacoGraph n).maxDegree`. -/
theorem luminGtCount_add_luminLeCount (n : ℕ) (i : Fin n) :
    luminGtCount n i + luminLeCount n i = (jacoGraph n).maxDegree := by
  let A := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (jacoGraph n).maxDegree)
  have hgt : luminGtCount n i =
      (A.filter fun j ↦ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc).card := by
    rw [luminGtCount_def]
    congr 1
    ext j
    simp only [A, Finset.mem_filter, and_assoc]
  have hle : luminLeCount n i =
      (A.filter fun j ↦
        ¬ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc).card := by
    rw [luminLeCount_def]
    congr 1
    ext j
    simp only [A, Finset.mem_filter, not_lt, and_assoc]
  rw [hgt, hle, Finset.card_filter_add_card_filter_not, card_filter_lt_maxDegree]

private lemma fib_succ_abs_sub_ge {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |(Nat.fib a : ℤ) - (Nat.fib b : ℤ)| ≤ |(Nat.fib (a + 1) : ℤ) - (Nat.fib (b + 1) : ℤ)| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Nat.fib a : ℤ), abs_sub_comm (Nat.fib (a + 1) : ℤ)]
    exact this hb ha (le_of_not_ge hab)
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  change |(Nat.fib (a' + 1) : ℤ) - (Nat.fib (b' + 1) : ℤ)| ≤
    |(Nat.fib (a' + 2) : ℤ) - (Nat.fib (b' + 2) : ℤ)|
  have h0 : Nat.fib a' ≤ Nat.fib b' := Nat.fib_mono (by omega)
  have h1 : Nat.fib (a' + 1) ≤ Nat.fib (b' + 1) := Nat.fib_mono hab
  have h2 : Nat.fib (a' + 2) ≤ Nat.fib (b' + 2) := Nat.fib_mono (by omega)
  rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
  have hfa : Nat.fib (a' + 2) = Nat.fib a' + Nat.fib (a' + 1) := Nat.fib_add_two
  have hfb : Nat.fib (b' + 2) = Nat.fib b' + Nat.fib (b' + 1) := Nat.fib_add_two
  omega

/-- Lumin's step recursion for the total fibonaccian irregularity of `jacoGraph (n + 1)` in terms
of `jacoGraph n`, the Fibonacci-weight differences at `Fin.last n`, the signed front-comparison
contributions weighted by `luminGtCount` and `luminLeCount`, and the tail increment sum. -/
theorem fibTotalIrregularity_jacoGraph_succ (n : ℕ) :
    (fibTotalIrregularity (jacoGraph (n + 1)) : ℤ) =
      (fibTotalIrregularity (jacoGraph n) : ℤ) +
        (∑ i : Fin n,
          |(Nat.fib (n - (jacoGraph n).maxDegree) : ℤ) -
            (Nat.fib ((jacoGraph (n + 1)).degree i.castSucc) : ℤ)|) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
          (luminGtCount n i : ℤ) *
            |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
              (Nat.fib ((jacoGraph n).degree i) : ℤ)|) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
          (luminLeCount n i : ℤ) *
            |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
              (Nat.fib ((jacoGraph n).degree i) : ℤ)|) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ)),
          ∑ j ∈ Finset.Ioi i,
            |(|(Nat.fib ((jacoGraph n).degree i) : ℤ) -
                (Nat.fib ((jacoGraph n).degree j) : ℤ)| -
              |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
                (Nat.fib ((jacoGraph n).degree j + 1) : ℤ)|)|) := by
  have hfw1 : (fun v : Fin (n + 1) ↦ (fibWeight (jacoGraph (n + 1)) v : ℤ)) =
      fun v : Fin (n + 1) ↦ (Nat.fib ((jacoGraph (n + 1)).degree v) : ℤ) := by
    ext v
    rw [fibWeight_def]
  have hfw0 : (fun u : Fin n ↦ (fibWeight (jacoGraph n) u : ℤ)) =
      fun u : Fin n ↦ (Nat.fib ((jacoGraph n).degree u) : ℤ) := by
    ext u
    rw [fibWeight_def]
  rw [fibTotalIrregularity_def, fibTotalIrregularity_def, hfw1, hfw0]
  have hstep := totalWeightIrregularity_jacoGraph_step (n := n) (fun d : ℕ ↦ (Nat.fib d : ℤ))
  let A := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (jacoGraph n).maxDegree)
  let B := Finset.univ.filter (fun i : Fin n ↦ (jacoGraph n).maxDegree ≤ (i : ℕ))
  have hcross : (∑ j ∈ A, ∑ i ∈ B,
      (|(Nat.fib ((jacoGraph n).degree j) : ℤ) - (Nat.fib ((jacoGraph n).degree i + 1) : ℤ)| -
        |(Nat.fib ((jacoGraph n).degree j) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ)|)) =
      (∑ i ∈ B, (luminGtCount n i : ℤ) *
        |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ)|) -
      (∑ i ∈ B, (luminLeCount n i : ℤ) *
        |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ)|) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : (jacoGraph n).maxDegree ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    have hdeg_succ : (jacoGraph (n + 1)).degree i.castSucc = (jacoGraph n).degree i + 1 :=
      degree_jacoGraph_succ_castSucc_of_le hi_le
    set δ : ℤ :=
      |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ)|
    have hδ_eq : δ =
        (Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ) := by
      have hfib_le : Nat.fib ((jacoGraph n).degree i) ≤ Nat.fib ((jacoGraph n).degree i + 1) :=
        Nat.fib_mono (by omega)
      exact abs_of_nonneg (by omega)
    rw [← Finset.sum_filter_add_sum_filter_not A
      (fun j : Fin n ↦ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc)]
    have hgt_part : (∑ j ∈ A.filter
          (fun j ↦ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc),
        (|(Nat.fib ((jacoGraph n).degree j) : ℤ) - (Nat.fib ((jacoGraph n).degree i + 1) : ℤ)| -
          |(Nat.fib ((jacoGraph n).degree j) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ)|)) =
        (luminGtCount n i : ℤ) * δ := by
      have hcard : (A.filter
          fun j ↦ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc).card =
          luminGtCount n i := by
        rw [luminGtCount_def]
        congr 1
        ext j
        simp only [A, Finset.mem_filter, and_assoc]
      rw [Finset.sum_congr rfl (g := fun _ ↦ δ) fun j hj ↦ ?_, Finset.sum_const, nsmul_eq_mul,
        hcard]
      have hlt : (jacoGraph n).degree j < (jacoGraph n).degree i + 1 := by
        simpa [hdeg_succ] using (Finset.mem_filter.mp hj).2
      have h1 : Nat.fib ((jacoGraph n).degree j) ≤ Nat.fib ((jacoGraph n).degree i) :=
        Nat.fib_mono (Nat.lt_succ_iff.mp hlt)
      have h2 : Nat.fib ((jacoGraph n).degree j) ≤ Nat.fib ((jacoGraph n).degree i + 1) :=
        Nat.fib_mono (le_of_lt hlt)
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), hδ_eq]
      ring
    have hle_part : (∑ j ∈ A.filter
          (fun j ↦ ¬ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc),
        (|(Nat.fib ((jacoGraph n).degree j) : ℤ) - (Nat.fib ((jacoGraph n).degree i + 1) : ℤ)| -
          |(Nat.fib ((jacoGraph n).degree j) : ℤ) - (Nat.fib ((jacoGraph n).degree i) : ℤ)|)) =
        -((luminLeCount n i : ℤ) * δ) := by
      have hcard : (A.filter
          fun j ↦ ¬ (jacoGraph n).degree j < (jacoGraph (n + 1)).degree i.castSucc).card =
          luminLeCount n i := by
        rw [luminLeCount_def]
        congr 1
        ext j
        simp only [A, Finset.mem_filter, not_lt, and_assoc]
      rw [Finset.sum_congr rfl (g := fun _ ↦ -δ) fun j hj ↦ ?_, Finset.sum_const, nsmul_eq_mul,
        mul_neg, hcard]
      have hge : (jacoGraph n).degree i + 1 ≤ (jacoGraph n).degree j := by
        have := not_lt.mp (Finset.mem_filter.mp hj).2
        omega
      have h1 : Nat.fib ((jacoGraph n).degree i + 1) ≤ Nat.fib ((jacoGraph n).degree j) :=
        Nat.fib_mono hge
      have h2 : Nat.fib ((jacoGraph n).degree i) ≤ Nat.fib ((jacoGraph n).degree j) :=
        Nat.fib_mono (le_of_lt (Nat.lt_of_succ_le hge))
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), hδ_eq]
      ring
    rw [hgt_part, hle_part]
    ring
  have htail : (∑ i ∈ B, ∑ j ∈ Finset.Ioi i,
      (|(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
          (Nat.fib ((jacoGraph n).degree j + 1) : ℤ)| -
        |(Nat.fib ((jacoGraph n).degree i) : ℤ) -
          (Nat.fib ((jacoGraph n).degree j) : ℤ)|)) =
      ∑ i ∈ B, ∑ j ∈ Finset.Ioi i,
        |(|(Nat.fib ((jacoGraph n).degree i) : ℤ) -
            (Nat.fib ((jacoGraph n).degree j) : ℤ)| -
          |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
            (Nat.fib ((jacoGraph n).degree j + 1) : ℤ)|)| :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      have hn2 : 2 ≤ n := by
        have := j.isLt
        omega
      have hle := fib_succ_abs_sub_ge (one_le_degree_jacoGraph hn2 i)
        (one_le_degree_jacoGraph hn2 j)
      set x : ℤ := |(Nat.fib ((jacoGraph n).degree i) : ℤ) - (Nat.fib ((jacoGraph n).degree j) : ℤ)|
      set y : ℤ :=
        |(Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (Nat.fib ((jacoGraph n).degree j + 1) : ℤ)|
      change y - x = |x - y|
      rw [abs_of_nonpos (by linarith)]
      ring
  change _ = _ + _ + (∑ i ∈ B, _) - (∑ i ∈ B, _) + (∑ i ∈ B, _)
  change _ = _ + _ + (∑ j ∈ A, ∑ i ∈ B, _) + (∑ i ∈ B, _) at hstep
  rw [hcross, htail] at hstep
  linarith

/-- Non-degenerate step-transition benchmark at `n = 8`: both split counts `jacoSplitLeCount 8`
and `jacoSplitGtCount 8` are strictly positive (`11` and `4`), and the step targets at `n + 1 = 9`
evaluate to `totalIrregularity (jacoGraph 9) = 60` and
`fibTotalIrregularity (jacoGraph 9) = 70`. -/
theorem jacoSplitCount_eight_pos_and_irregularity_nine :
    0 < jacoSplitLeCount 8 ∧
      0 < jacoSplitGtCount 8 ∧
      totalIrregularity (jacoGraph 9) = 60 ∧
      fibTotalIrregularity (jacoGraph 9) = 70 := by
  have hle8 : jacoSplitLeCount 8 = 11 := by
    rw [jacoSplitLeCount_eq_table (by omega)]
    decide
  have hgt8 : jacoSplitGtCount 8 = 4 := by
    rw [jacoSplitGtCount_eq_table (by omega)]
    decide
  have ht9 : totalIrregularity (jacoGraph 9) = 60 := by
    have h := map_totalIrregularity_jacoGraph_twelve
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h.2.2.2.2.2.2.2.2.1
  have hf9 : fibTotalIrregularity (jacoGraph 9) = 70 := by
    have h := map_fibTotalIrregularity_jacoGraph_twelve
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h.2.2.2.2.2.2.2.2.1
  rw [hle8, hgt8, ht9, hf9]
  decide

end Papers.arxiv_1406_6168
