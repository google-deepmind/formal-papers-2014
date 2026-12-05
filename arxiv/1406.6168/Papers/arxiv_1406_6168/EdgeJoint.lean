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
# Disjoint-Union Bounds and Edge-Joint Irregularity of Linear Jaco Graphs

This module formalizes Section 3.1 (`main.tex`, lines 156–265) of Johan Kok, *"Total Irregularity
and $f_t$-Irregularity of Linear Jaco Graphs"* (`arXiv:1406.6168`, staged revision updated
`2016-01-12`), covering disjoint-union upper bounds and the edge-joint graph operation
$G \rightsquigarrow_{vu} H$ on finite simple graphs and underlying linear Jaco graphs $J^*_n(x)$:

1. **Prefix-matching disjoint-union bounds**: a general upper bound
   `totalWeightIrregularity_sum_fin_le_of_prefix_eq` for integer vertex weights on `Fin n ⊕ Fin m`
   agreeing on an initial prefix of length `ℓ`, together with specializations to `totalIrregularity`
   and `fibTotalIrregularity` on `jacoGraph n ⊕g jacoGraph m` for `m ≤ n`.
2. **Edge-joint operation** (`edgeJoint`): construction of $G \rightsquigarrow_{vu} H$ on `V ⊕ W`
   by adjoining the single cross-edge `s(Sum.inl v, Sum.inr u)` to `G ⊕g H`, computable adjacency
   decidability, summand-swap isomorphism `edgeJointSymmIso`, exact vertex degree formulas, and
   preservation of connectivity (`connected_edgeJoint`, `connected_jacoGraph_edgeJoint`).
3. **Edge-joint at initial vertices $v_1, u_1$**: invariance of $f_t$-irregularity under linking
   the first vertices of `jacoGraph n` and `jacoGraph m` for `2 ≤ n` and `2 ≤ m`
   (`fibTotalIrregularity_jacoGraph_edgeJoint_first_eq`), together with the exact biconditional
   across all `1 ≤ n`, `1 ≤ m` (`fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff`).
4. **General edge-joint at $v_i, u_1$**: Fibonacci-weight threshold finsets `jacoFibLeFinset` and
   `jacoFibGtFinset`, closed-form $f_t$-irregularity identities for
   `edgeJoint (jacoGraph n) (jacoGraph m) i ⟨0, _⟩` when `2 ≤ m`
   (`fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le`) and across all `2 ≤ n`, `1 ≤ m`
   (`fibTotalIrregularity_jacoGraph_edgeJoint`), and a concrete benchmark evaluation on
   `edgeJoint (jacoGraph 7) (jacoGraph 5) 3 0`.

## Main declarations

- `totalWeightIrregularity_sum_fin_le_of_prefix_eq`
- `totalIrregularity_jacoGraph_sum_le`, `totalIrregularity_jacoGraph_sum_self`,
  `fibTotalIrregularity_jacoGraph_sum_le`, `fibTotalIrregularity_jacoGraph_sum_self`,
  `not_totalIrregularity_jacoGraph_five_two_sum_le_two_mul`,
  `not_fibTotalIrregularity_jacoGraph_six_four_sum_le_two_mul`
- `edgeJoint`, `instDecidableRelEdgeJointAdj`, `edgeJoint_adj`, `edgeJointSymmIso`,
  `degree_edgeJoint_inl_self`, `degree_edgeJoint_inl_of_ne`, `degree_edgeJoint_inr_self`,
  `degree_edgeJoint_inr_of_ne`, `connected_edgeJoint`, `connected_jacoGraph_edgeJoint`
- `fibTotalIrregularity_jacoGraph_one_two_edgeJoint_ne`,
  `fibTotalIrregularity_jacoGraph_edgeJoint_first_eq`,
  `fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff`
- `jacoFibLeFinset`, `jacoFibGtFinset`, `fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le`,
  `fibTotalIrregularity_jacoGraph_edgeJoint`,
  `fibTotalIrregularity_jacoGraph_three_two_edgeJoint_ne_printed`,
  `fibTotalIrregularity_jacoGraph_three_one_edgeJoint_ne`,
  `jacoGraph_seven_five_edgeJoint_benchmark`

## Source correspondence

- Section 3.1, Theorem 3.2 (Lumin's 2nd Theorem, `main.tex`, lines 158–232) and Corollary 3.3
  (`main.tex`, lines 233–245): `totalWeightIrregularity_sum_fin_le_of_prefix_eq`,
  `totalIrregularity_jacoGraph_sum_le`, `totalIrregularity_jacoGraph_sum_self`,
  `fibTotalIrregularity_jacoGraph_sum_le`, `fibTotalIrregularity_jacoGraph_sum_self`.
- Section 3.1, Definition 3.1 (`main.tex`, lines 246–248): `edgeJoint`, `edgeJoint_adj`,
  `edgeJointSymmIso`, `connected_edgeJoint`, `connected_jacoGraph_edgeJoint`.
- Section 3.1, Lemma 3.4 (`main.tex`, lines 249–254):
  `fibTotalIrregularity_jacoGraph_edgeJoint_first_eq`,
  `fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff`.
- Section 3.1, Theorem 3.5 (`main.tex`, lines 255–265): `jacoFibLeFinset`, `jacoFibGtFinset`,
  `fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le`, `fibTotalIrregularity_jacoGraph_edgeJoint`.

## Formalization notes

Several statement discrepancies in Section 3.1 of `main.tex` are documented with concrete
counterexamples and sharp repaired formulations:

- **Theorem 3.2 and Corollary 3.3 remainder upper index (`main.tex`, lines 163, 214, 238)**:
  Under the combined vertex numbering $v_1, \dots, v_n, v_{n+1}, \dots, v_{n+m}$ of the proof
  (lines 170, 205–209), the unconverted remainder runs up to $n + m$ (i.e., $\ell + 1 \le j \le m$
  within $J^*_m(x)$), whereas the displayed formulas write $\sum_{j = n + (\ell + 1)}^m$, which is
  empty whenever $n > m$. Refuted at $(n, m) = (5, 2)$ for $\mathrm{irr}_t$
  (`not_totalIrregularity_jacoGraph_five_two_sum_le_two_mul`, $18 \not\le 16$) and at
  $(n, m) = (6, 4)$ for $\mathrm{firr}_t$
  (`not_fibTotalIrregularity_jacoGraph_six_four_sum_le_two_mul`, $21 \not\le 18$), and repaired in
  `totalIrregularity_jacoGraph_sum_le` and `fibTotalIrregularity_jacoGraph_sum_le`.
- **Lemma 3.4 at $n = 1$ or $m = 1$ (`main.tex`, lines 249–254)**:
  The proof uses $d(v_1) = 1$ and $d(u_1) = 1$, which requires $n \ge 2$ and $m \ge 2$; on the
  $1$-vertex Jaco graph $J^*_1(x)$, $d(v_1) = 0$ and $f_0 = 0 \ne 1 = f_1$. Refuted at
  $(n, m) = (1, 2)$ (`fibTotalIrregularity_jacoGraph_one_two_edgeJoint_ne`, $2 \ne 0$) and
  characterized across all $n, m \ge 1$ in `fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff`
  (holding iff $(n = 1 \wedge m = 1) \vee (n \ge 2 \wedge m \ge 2)$).
- **Theorem 3.5 increment summands and $m = 1$ boundary (`main.tex`, lines 255–265)**:
  (a) Increasing $d(v_i)$ by $1$ shifts the Fibonacci weight of $v_i$ by the uniform step
  $f_{d(v_i) + 1} - f_{d(v_i)}$ across each of the $(a - 1) + a^*$ non-$v_i$ vertices of weight at
  most $f_{d(v_i)}$ and $b + b^*$ vertices of strictly larger weight, rather than by the printed
  pairwise differences $|f_{d(v_i)} - f_{d(\cdot)}|$; refuted at $(n, m, i) = (3, 2, 2)$ in 1-based
  indexing (`fibTotalIrregularity_jacoGraph_three_two_edgeJoint_ne_printed`, $4 \ne 0$).
  (b) When $m = 1$, linking $u_1$ shifts its Fibonacci weight from $f_0 = 0$ to $f_1 = 1$,
  contributing an additional $-n$ adjustment; refuted at $(n, m, i) = (3, 1, 3)$ in 1-based
  indexing (`fibTotalIrregularity_jacoGraph_three_one_edgeJoint_ne`, $0 \ne 3$). Both issues are
  resolved in `fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le` and
  `fibTotalIrregularity_jacoGraph_edgeJoint`.
-/

public section

open scoped Finset

namespace Papers.arxiv_1406_6168

/-! ### 1. Prefix-Matching Disjoint-Union Bound and Jaco Disjoint Unions -/

private lemma sum_prefix_lt_natAbs_le_totalWeightIrregularity
    {n m ℓ : ℕ} (hℓm : ℓ ≤ m) (hℓn : ℓ ≤ n) (w₁ : Fin n → ℤ) (w₂ : Fin m → ℤ)
    (hpref : ∀ k : ℕ, (hk : k < ℓ) →
      w₁ ⟨k, Nat.lt_of_lt_of_le hk hℓn⟩ = w₂ ⟨k, Nat.lt_of_lt_of_le hk hℓm⟩) :
    (∑ i : Fin n, ∑ j : Fin m,
        if (j : ℕ) < ℓ ∧ (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0) ≤
      totalWeightIrregularity w₁ := by
  rw [Finset.sum_comm, totalWeightIrregularity_fin_eq]
  have h1 : (∑ j : Fin m, ∑ i : Fin n,
        if (j : ℕ) < ℓ ∧ (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < ℓ),
        ∑ i : Fin n, if (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [hj]
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [hj]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < ℓ),
        ∑ i : Fin n, if (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ (u : ℕ) < ℓ),
        ∑ i ∈ Finset.Ioi u, (w₁ u - w₁ i).natAbs := by
    refine Finset.sum_bij
      (fun j hj ↦ ⟨(j : ℕ), Nat.lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hℓn⟩)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun u hu ↦ ⟨⟨(u : ℕ), Nat.lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hℓm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Fin.ext rfl⟩)
      (fun j hj ↦ ?_)
    have hj' : (j : ℕ) < ℓ := (Finset.mem_filter.mp hj).2
    let u : Fin n := ⟨(j : ℕ), Nat.lt_of_lt_of_le hj' hℓn⟩
    have hju : w₁ u = w₂ j := by simpa [u] using hpref (j : ℕ) hj'
    change (∑ i : Fin n, if (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0) =
      ∑ i ∈ Finset.Ioi u, (w₁ u - w₁ i).natAbs
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp [Fin.lt_def, u]) fun i _ ↦ ?_
    rw [← hju, ← Int.natAbs_neg, neg_sub]
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- If integer vertex weights `w₁ : Fin n → ℤ` and `w₂ : Fin m → ℤ` agree on their first `ℓ`
indices (`ℓ ≤ m`, `ℓ ≤ n`), then `totalWeightIrregularity (Sum.elim w₁ w₂)` is bounded above by
twice the sum of the individual irregularities plus the cross-differences on indices at least `ℓ`.
-/
theorem totalWeightIrregularity_sum_fin_le_of_prefix_eq
    {n m ℓ : ℕ} (hℓm : ℓ ≤ m) (hℓn : ℓ ≤ n) (w₁ : Fin n → ℤ) (w₂ : Fin m → ℤ)
    (hpref : ∀ k : ℕ, (hk : k < ℓ) →
      w₁ ⟨k, Nat.lt_of_lt_of_le hk hℓn⟩ = w₂ ⟨k, Nat.lt_of_lt_of_le hk hℓm⟩) :
    totalWeightIrregularity (Sum.elim w₁ w₂) ≤
      2 * (totalWeightIrregularity w₁ + totalWeightIrregularity w₂) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ℓ ≤ (i : ℕ)),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ ≤ (j : ℕ)),
            (w₁ i - w₂ j).natAbs := by
  have hsum := totalWeightIrregularity_sum (Sum.elim w₁ w₂)
  rw [show (Sum.elim w₁ w₂ ∘ Sum.inl) = w₁ from rfl,
    show (Sum.elim w₁ w₂ ∘ Sum.inr) = w₂ from rfl] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr] at hsum
  have hsplit : ∀ (i : Fin n) (j : Fin m),
      (w₁ i - w₂ j).natAbs =
        (if (j : ℕ) < ℓ ∧ (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0) +
          (if (i : ℕ) < ℓ ∧ (i : ℕ) < (j : ℕ) then (w₁ i - w₂ j).natAbs else 0) +
          (if ℓ ≤ (i : ℕ) ∧ ℓ ≤ (j : ℕ) then (w₁ i - w₂ j).natAbs else 0) := fun i j ↦ by
    rcases lt_or_ge (i : ℕ) ℓ with hi | hi <;> rcases lt_or_ge (j : ℕ) ℓ with hj | hj
    · rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
      · have : ¬ (j : ℕ) < (i : ℕ) := by omega
        simp [hi, hj, hij, this, not_le_of_gt hi]
      · have heq : w₁ i = w₂ j := by
          rw [show i = ⟨(i : ℕ), Nat.lt_of_lt_of_le hi hℓn⟩ from rfl,
            show j = ⟨(i : ℕ), Nat.lt_of_lt_of_le hi hℓm⟩ from Fin.ext hij.symm]
          exact hpref (i : ℕ) hi
        simp [hij, heq, not_le_of_gt hj]
      · have : ¬ (i : ℕ) < (j : ℕ) := by omega
        simp [hi, hj, hji, this, not_le_of_gt hi]
    · have hij : (i : ℕ) < (j : ℕ) := lt_of_lt_of_le hi hj
      have : ¬ (j : ℕ) < (i : ℕ) := by omega
      simp [hi, hij, this, not_lt_of_ge hj, not_le_of_gt hi]
    · have hji : (j : ℕ) < (i : ℕ) := lt_of_lt_of_le hj hi
      have : ¬ (i : ℕ) < (j : ℕ) := by omega
      simp [hj, hji, this, not_lt_of_ge hi, not_le_of_gt hj]
    · simp [hi, hj, not_lt_of_ge hi, not_lt_of_ge hj]
  have hcross : (∑ i : Fin n, ∑ j : Fin m, (w₁ i - w₂ j).natAbs) =
      (∑ i : Fin n, ∑ j : Fin m,
        if (j : ℕ) < ℓ ∧ (j : ℕ) < (i : ℕ) then (w₁ i - w₂ j).natAbs else 0) +
      (∑ j : Fin m, ∑ i : Fin n,
        if (i : ℕ) < ℓ ∧ (i : ℕ) < (j : ℕ) then (w₂ j - w₁ i).natAbs else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ℓ ≤ (i : ℕ)),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ ≤ (j : ℕ)), (w₁ i - w₂ j).natAbs) := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
    simp only [Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Int.natAbs_neg, neg_sub]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      split_ifs with hi
      · exact Finset.sum_congr rfl fun j _ ↦ by simp only [hi, true_and]
      · exact Finset.sum_eq_zero fun j _ ↦ by simp only [hi, false_and, ↓reduceIte]
  have hle₁ := sum_prefix_lt_natAbs_le_totalWeightIrregularity hℓm hℓn w₁ w₂ hpref
  have hle₂ := sum_prefix_lt_natAbs_le_totalWeightIrregularity hℓn hℓm w₂ w₁
    (fun k hk ↦ (hpref k hk).symm)
  omega

open SimpleGraph

private lemma degree_jacoGraph_prefix_eq {n m : ℕ} (hmn : m ≤ n) (k : ℕ)
    (hk : k < (jacoGraph m).maxDegree) :
    (jacoGraph n).degree ⟨k, Nat.lt_of_lt_of_le hk ((maxDegree_jacoGraph_le m).trans hmn)⟩ =
      (jacoGraph m).degree ⟨k, Nat.lt_of_lt_of_le hk (maxDegree_jacoGraph_le m)⟩ := by
  have hkn : k < (jacoGraph n).maxDegree := lt_of_lt_of_le hk (maxDegree_jacoGraph_mono hmn)
  rw [degree_jacoGraph_eq_of_lt_maxDegree hkn, degree_jacoGraph_eq_of_lt_maxDegree hk]

/-- Upper bound on the total irregularity of a disjoint union `jacoGraph n ⊕g jacoGraph m` for
`m ≤ n`, splitting off the shared initial prefix of length `(jacoGraph m).maxDegree`. -/
theorem totalIrregularity_jacoGraph_sum_le {n m : ℕ} (hmn : m ≤ n) :
    totalIrregularity (jacoGraph n ⊕g jacoGraph m) ≤
      2 * (totalIrregularity (jacoGraph n) + totalIrregularity (jacoGraph m)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph m).maxDegree ≤ (i : ℕ)),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (jacoGraph m).maxDegree ≤ (j : ℕ)),
            (((jacoGraph n).degree i : ℤ) - (jacoGraph m).degree j).natAbs := by
  let w₁ : Fin n → ℤ := fun i ↦ ((jacoGraph n).degree i : ℤ)
  let w₂ : Fin m → ℤ := fun j ↦ ((jacoGraph m).degree j : ℤ)
  have heq : totalIrregularity (jacoGraph n ⊕g jacoGraph m) =
      totalWeightIrregularity (Sum.elim w₁ w₂) := by
    rw [totalIrregularity_sum, totalWeightIrregularity_sum]
    change totalIrregularity (jacoGraph n) + totalIrregularity (jacoGraph m) + _ =
      totalWeightIrregularity w₁ + totalWeightIrregularity w₂ + _
    rw [← totalIrregularity_def, ← totalIrregularity_def]
    rfl
  rw [heq, totalIrregularity_def, totalIrregularity_def]
  exact totalWeightIrregularity_sum_fin_le_of_prefix_eq
    (maxDegree_jacoGraph_le m) ((maxDegree_jacoGraph_le m).trans hmn) w₁ w₂
    fun k hk ↦ congrArg Nat.cast (degree_jacoGraph_prefix_eq hmn k hk)

/-- Self-disjoint-union identity for the total irregularity of `jacoGraph n`:
$\mathrm{irr}_t(J^*_n \oplus_g J^*_n) = 4\,\mathrm{irr}_t(J^*_n)$. -/
theorem totalIrregularity_jacoGraph_sum_self (n : ℕ) :
    totalIrregularity (jacoGraph n ⊕g jacoGraph n) = 4 * totalIrregularity (jacoGraph n) :=
  totalIrregularity_sum_self (jacoGraph n)

/-- Upper bound on the $f_t$-irregularity of a disjoint union `jacoGraph n ⊕g jacoGraph m` for
`m ≤ n`, splitting off the shared initial prefix of length `(jacoGraph m).maxDegree`. -/
theorem fibTotalIrregularity_jacoGraph_sum_le {n m : ℕ} (hmn : m ≤ n) :
    fibTotalIrregularity (jacoGraph n ⊕g jacoGraph m) ≤
      2 * (fibTotalIrregularity (jacoGraph n) + fibTotalIrregularity (jacoGraph m)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (jacoGraph m).maxDegree ≤ (i : ℕ)),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (jacoGraph m).maxDegree ≤ (j : ℕ)),
            ((fibWeight (jacoGraph n) i : ℤ) - fibWeight (jacoGraph m) j).natAbs := by
  let w₁ : Fin n → ℤ := fun i ↦ (fibWeight (jacoGraph n) i : ℤ)
  let w₂ : Fin m → ℤ := fun j ↦ (fibWeight (jacoGraph m) j : ℤ)
  have heq : fibTotalIrregularity (jacoGraph n ⊕g jacoGraph m) =
      totalWeightIrregularity (Sum.elim w₁ w₂) := by
    rw [fibTotalIrregularity_sum, totalWeightIrregularity_sum]
    change fibTotalIrregularity (jacoGraph n) + fibTotalIrregularity (jacoGraph m) + _ =
      totalWeightIrregularity w₁ + totalWeightIrregularity w₂ + _
    rw [← fibTotalIrregularity_def, ← fibTotalIrregularity_def]
    rfl
  rw [heq, fibTotalIrregularity_def, fibTotalIrregularity_def]
  refine totalWeightIrregularity_sum_fin_le_of_prefix_eq
    (maxDegree_jacoGraph_le m) ((maxDegree_jacoGraph_le m).trans hmn) w₁ w₂ fun k hk ↦ ?_
  dsimp [w₁, w₂]
  rw [fibWeight_def, fibWeight_def, degree_jacoGraph_prefix_eq hmn k hk]

/-- Self-disjoint-union identity for the $f_t$-irregularity of `jacoGraph n`:
$\mathrm{firr}_t(J^*_n \oplus_g J^*_n) = 4\,\mathrm{firr}_t(J^*_n)$. -/
theorem fibTotalIrregularity_jacoGraph_sum_self (n : ℕ) :
    fibTotalIrregularity (jacoGraph n ⊕g jacoGraph n) = 4 * fibTotalIrregularity (jacoGraph n) :=
  fibTotalIrregularity_sum_self (jacoGraph n)

private lemma jacoInDegree_small_vals :
    jacoInDegree 1 = 0 ∧ jacoInDegree 2 = 1 ∧ jacoInDegree 3 = 1 ∧
      jacoInDegree 4 = 1 ∧ jacoInDegree 5 = 2 ∧ jacoInDegree 6 = 2 ∧
      jacoInDegree 7 = 3 := by
  have hd := map_jacoInDegree_and_jacoOutDegree_twelve.1
  simp only [List.map_cons, List.cons.injEq] at hd
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩

private def jacoDegSeven (n u : ℕ) : ℕ :=
  min (u + 1) (n - (u + 1) + [0, 0, 1, 1, 1, 2, 2, 3].getD (u + 1) 0)

private lemma degree_jacoGraph_fin_seven {n : ℕ} (u : Fin n) (hn : n ≤ 7) :
    (jacoGraph n).degree u = jacoDegSeven n u := by
  rcases jacoInDegree_small_vals with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [degree_jacoGraph]
  have hu := u.isLt
  have hval : (u : ℕ) = 0 ∨ (u : ℕ) = 1 ∨ (u : ℕ) = 2 ∨ (u : ℕ) = 3 ∨
      (u : ℕ) = 4 ∨ (u : ℕ) = 5 ∨ (u : ℕ) = 6 := by omega
  rcases hval with h | h | h | h | h | h | h <;>
    simp [jacoDegSeven, h, h1, h2, h3, h4, h5, h6, h7]

private lemma totalIrregularity_jacoGraph_le_seven {n : ℕ} (hn : n ≤ 7) :
    totalIrregularity (jacoGraph n) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((jacoDegSeven n i : ℤ) - jacoDegSeven n j).natAbs := by
  rw [totalIrregularity_fin_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degree_jacoGraph_fin_seven i hn, degree_jacoGraph_fin_seven j hn]

private lemma fibWeight_jacoGraph_fin_seven {n : ℕ} (u : Fin n) (hn : n ≤ 7) :
    fibWeight (jacoGraph n) u = Nat.fib (jacoDegSeven n u) := by
  rw [fibWeight_def, degree_jacoGraph_fin_seven u hn]

private lemma fibTotalIrregularity_jacoGraph_le_seven {n : ℕ} (hn : n ≤ 7) :
    fibTotalIrregularity (jacoGraph n) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((Nat.fib (jacoDegSeven n i) : ℤ) - Nat.fib (jacoDegSeven n j)).natAbs := by
  rw [fibTotalIrregularity_fin_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fibWeight_jacoGraph_fin_seven i hn, fibWeight_jacoGraph_fin_seven j hn]

private lemma totalIrregularity_jacoGraph_sum_le_seven {n m : ℕ} (hn : n ≤ 7) (hm : m ≤ 7) :
    totalIrregularity (jacoGraph n ⊕g jacoGraph m) =
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((jacoDegSeven n i : ℤ) - jacoDegSeven n j).natAbs) +
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        ((jacoDegSeven m i : ℤ) - jacoDegSeven m j).natAbs) +
      ∑ u : Fin n, ∑ v : Fin m,
        ((jacoDegSeven n u : ℤ) - jacoDegSeven m v).natAbs := by
  rw [totalIrregularity_sum, totalIrregularity_jacoGraph_le_seven hn,
    totalIrregularity_jacoGraph_le_seven hm]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [degree_jacoGraph_fin_seven u hn, degree_jacoGraph_fin_seven v hm]

private lemma fibTotalIrregularity_jacoGraph_sum_le_seven {n m : ℕ} (hn : n ≤ 7) (hm : m ≤ 7) :
    fibTotalIrregularity (jacoGraph n ⊕g jacoGraph m) =
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((Nat.fib (jacoDegSeven n i) : ℤ) - Nat.fib (jacoDegSeven n j)).natAbs) +
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        ((Nat.fib (jacoDegSeven m i) : ℤ) - Nat.fib (jacoDegSeven m j)).natAbs) +
      ∑ u : Fin n, ∑ v : Fin m,
        ((Nat.fib (jacoDegSeven n u) : ℤ) - Nat.fib (jacoDegSeven m v)).natAbs := by
  rw [fibTotalIrregularity_sum, fibTotalIrregularity_jacoGraph_le_seven hn,
    fibTotalIrregularity_jacoGraph_le_seven hm]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [fibWeight_jacoGraph_fin_seven u hn, fibWeight_jacoGraph_fin_seven v hm]

/-- At `(n, m) = (5, 2)`, `totalIrregularity (jacoGraph 5 ⊕g jacoGraph 2) = 18` strictly exceeds
`2 * (totalIrregularity (jacoGraph 5) + totalIrregularity (jacoGraph 2)) = 16`, showing that the
non-empty cross-remainder term in `totalIrregularity_jacoGraph_sum_le` cannot be omitted. -/
theorem not_totalIrregularity_jacoGraph_five_two_sum_le_two_mul :
    ¬ totalIrregularity (jacoGraph 5 ⊕g jacoGraph 2) ≤
      2 * (totalIrregularity (jacoGraph 5) + totalIrregularity (jacoGraph 2)) := by
  rw [totalIrregularity_jacoGraph_sum_le_seven (by omega) (by omega),
    totalIrregularity_jacoGraph_le_seven (n := 5) (by omega),
    totalIrregularity_jacoGraph_le_seven (n := 2) (by omega)]
  decide

/-- At `(n, m) = (6, 4)`, `fibTotalIrregularity (jacoGraph 6 ⊕g jacoGraph 4) = 21` strictly exceeds
`2 * (fibTotalIrregularity (jacoGraph 6) + fibTotalIrregularity (jacoGraph 4)) = 18`, showing that
the cross-remainder term in `fibTotalIrregularity_jacoGraph_sum_le` cannot be omitted. -/
theorem not_fibTotalIrregularity_jacoGraph_six_four_sum_le_two_mul :
    ¬ fibTotalIrregularity (jacoGraph 6 ⊕g jacoGraph 4) ≤
      2 * (fibTotalIrregularity (jacoGraph 6) + fibTotalIrregularity (jacoGraph 4)) := by
  rw [fibTotalIrregularity_jacoGraph_sum_le_seven (by omega) (by omega),
    fibTotalIrregularity_jacoGraph_le_seven (n := 6) (by omega),
    fibTotalIrregularity_jacoGraph_le_seven (n := 4) (by omega)]
  decide

/-! ### 2. Edge-Joint of Simple Graphs -/

section EdgeJoint

/-- The **edge-joint** $G \rightsquigarrow_{vu} H$ of two simple graphs `G` and `H` at vertices
`v : V` and `u : W`, obtained from the disjoint union `G ⊕g H` by adding the single cross-edge
linking `Sum.inl v` and `Sum.inr u`. -/
@[expose] def edgeJoint {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ SimpleGraph.fromEdgeSet {s(Sum.inl v, Sum.inr u)}

theorem edgeJoint_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (u : W) :
    edgeJoint G H v u = (G ⊕g H) ⊔ SimpleGraph.fromEdgeSet {s(Sum.inl v, Sum.inr u)} := rfl

/-- Adjacency in `edgeJoint G H v u`: either an edge in `G ⊕g H` or the linking cross-edge between
`Sum.inl v` and `Sum.inr u`. -/
@[simp, grind =] theorem edgeJoint_adj {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (u : W) (x y : V ⊕ W) :
    (edgeJoint G H v u).Adj x y ↔
      (G ⊕g H).Adj x y ∨ (x = Sum.inl v ∧ y = Sum.inr u) ∨ (x = Sum.inr u ∧ y = Sum.inl v) := by
  rw [edgeJoint_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl

/-- Computable decidability of adjacency in `edgeJoint`. -/
instance instDecidableRelEdgeJointAdj {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (u : W) [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (edgeJoint G H v u).Adj :=
  fun x y ↦ decidable_of_iff' _ (edgeJoint_adj G H v u x y)

/-- Canonical summand-swapping isomorphism `edgeJoint G H v u ≃g edgeJoint H G u v` induced by
`Equiv.sumComm V W`. -/
@[expose] def edgeJointSymmIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (u : W) :
    edgeJoint G H v u ≃g edgeJoint H G u v where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y <;> simp [edgeJoint_adj, or_comm, and_comm]

@[simp, grind =] theorem edgeJointSymmIso_apply {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (u : W) (x : V ⊕ W) :
    edgeJointSymmIso G H v u x = Equiv.sumComm V W x := rfl

@[simp, grind =] theorem edgeJointSymmIso_symm {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (u : W) :
    (edgeJointSymmIso G H v u).symm = edgeJointSymmIso H G u v := rfl

section EdgeJointDegree

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- In `edgeJoint G H v u`, the linked left vertex `Sum.inl v` has degree `G.degree v + 1`. -/
@[simp, grind =]
theorem degree_edgeJoint_inl_self (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (v : V) (u : W) :
    (edgeJoint G H v u).degree (Sum.inl v) = G.degree v + 1 := by
  have hnbhd : (edgeJoint G H v u).neighborFinset (Sum.inl v) =
      insert (Sum.inr u) ((G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext z
    rcases z with x | y <;> simp [mem_neighborFinset, eq_comm]
  have hnotMem : Sum.inr u ∉ (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbhd,
    Finset.card_insert_of_notMem hnotMem, Finset.card_map]

/-- In `edgeJoint G H v u`, any unlinked left vertex `Sum.inl x` (`x ≠ v`) retains degree
`G.degree x`. -/
theorem degree_edgeJoint_inl_of_ne {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {v x : V} {u : W} (hx : x ≠ v) :
    (edgeJoint G H v u).degree (Sum.inl x) = G.degree x := by
  have hnbhd : (edgeJoint G H v u).neighborFinset (Sum.inl x) =
      (G.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z
    rcases z with x' | y' <;> simp [mem_neighborFinset, hx]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbhd, Finset.card_map]

/-- In `edgeJoint G H v u`, the linked right vertex `Sum.inr u` has degree `H.degree u + 1`. -/
@[simp, grind =]
theorem degree_edgeJoint_inr_self (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (v : V) (u : W) :
    (edgeJoint G H v u).degree (Sum.inr u) = H.degree u + 1 := by
  simpa using ((edgeJointSymmIso G H v u).degree_eq (Sum.inr u)).symm.trans
    (degree_edgeJoint_inl_self H G u v)

/-- In `edgeJoint G H v u`, any unlinked right vertex `Sum.inr y` (`y ≠ u`) retains degree
`H.degree y`. -/
theorem degree_edgeJoint_inr_of_ne {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {v : V} {u y : W} (hy : y ≠ u) :
    (edgeJoint G H v u).degree (Sum.inr y) = H.degree y := by
  simpa using ((edgeJointSymmIso G H v u).degree_eq (Sum.inr y)).symm.trans
    (degree_edgeJoint_inl_of_ne (v := u) (u := v) hy)

end EdgeJointDegree

/-- The edge-joint of two connected simple graphs is connected. -/
theorem connected_edgeJoint {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {u : W}
    (hG : G.Connected) (hH : H.Connected) :
    (edgeJoint G H v u).Connected := by
  let inlHom : G →g edgeJoint G H v u :=
    ⟨Sum.inl, fun hab ↦ (edgeJoint_adj G H v u _ _).mpr (.inl (sum_adj_inl.mpr hab))⟩
  let inrHom : H →g edgeJoint G H v u :=
    ⟨Sum.inr, fun hab ↦ (edgeJoint_adj G H v u _ _).mpr (.inl (sum_adj_inr.mpr hab))⟩
  have hlink : (edgeJoint G H v u).Reachable (Sum.inl v) (Sum.inr u) :=
    Adj.reachable ((edgeJoint_adj G H v u _ _).mpr (.inr (.inl ⟨rfl, rfl⟩)))
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl v, fun z ↦ ?_⟩
  rcases z with x | y
  · exact (hG v x).map inlHom
  · exact hlink.trans ((hH u y).map inrHom)

/-- For `1 ≤ n` and `1 ≤ m`, the edge-joint of `jacoGraph n` and `jacoGraph m` at any vertices
`i : Fin n` and `j : Fin m` is connected. -/
theorem connected_jacoGraph_edgeJoint {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (i : Fin n)
    (j : Fin m) :
    (edgeJoint (jacoGraph n) (jacoGraph m) i j).Connected :=
  connected_edgeJoint (connected_jacoGraph hn) (connected_jacoGraph hm)

end EdgeJoint

/-! ### 3. Edge-Joint of Linear Jaco Graphs at Initial Vertices -/

/-- Linking `jacoGraph 1` and `jacoGraph 2` at their initial vertices changes `fibTotalIrregularity`
from `2` to `0`, refuting unguarded equality at `n = 1`. -/
theorem fibTotalIrregularity_jacoGraph_one_two_edgeJoint_ne :
    fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph 2) ≠
      fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph 2) 0 0) := by
  have hsum : fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph 2) = 2 := by
    rw [fibTotalIrregularity_jacoGraph_sum_le_seven (by omega) (by omega)]
    decide
  have hreg : fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph 2) 0 0) = 0 := by
    rw [fibTotalIrregularity_eq_zero_iff_isFibRegular, isFibRegular_iff]
    have hw : ∀ z : Fin 1 ⊕ Fin 2,
        fibWeight (edgeJoint (jacoGraph 1) (jacoGraph 2) 0 0) z = 1 := by
      rintro (x | y)
      · rw [Subsingleton.elim x 0, fibWeight_def, degree_edgeJoint_inl_self,
          degree_jacoGraph_one_zero]
        rfl
      · rcases eq_or_ne y 0 with rfl | hy
        · rw [fibWeight_def, degree_edgeJoint_inr_self,
            degree_jacoGraph_fin_seven (0 : Fin 2) (by omega)]
          rfl
        · rw [fibWeight_def, degree_edgeJoint_inr_of_ne hy,
            degree_jacoGraph_fin_seven y (by omega)]
          fin_cases y
          · exact absurd rfl hy
          · rfl
    intro u v
    rw [hw u, hw v]
  omega

/-- For `2 ≤ n` and `2 ≤ m`, linking `jacoGraph n` and `jacoGraph m` at their initial vertices
preserves every vertex Fibonacci weight (since $f_1 = f_2 = 1$) and therefore preserves
`fibTotalIrregularity`. -/
theorem fibTotalIrregularity_jacoGraph_edgeJoint_first_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    fibTotalIrregularity (jacoGraph n ⊕g jacoGraph m) =
      fibTotalIrregularity
        (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let u₀ : Fin m := ⟨0, by omega⟩
  rw [fibTotalIrregularity_def, fibTotalIrregularity_def]
  congr 1
  ext (x | y)
  · rcases eq_or_ne x v₀ with rfl | hx
    · rw [fibWeight_sum_inl, fibWeight_def, fibWeight_def, degree_edgeJoint_inl_self,
        show (jacoGraph n).degree v₀ = 1 from degree_jacoGraph_zero_of_two_le hn]
      rfl
    · rw [fibWeight_sum_inl, fibWeight_def, fibWeight_def, degree_edgeJoint_inl_of_ne hx]
  · rcases eq_or_ne y u₀ with rfl | hy
    · rw [fibWeight_sum_inr, fibWeight_def, fibWeight_def, degree_edgeJoint_inr_self,
        show (jacoGraph m).degree u₀ = 1 from degree_jacoGraph_zero_of_two_le hm]
      rfl
    · rw [fibWeight_sum_inr, fibWeight_def, fibWeight_def, degree_edgeJoint_inr_of_ne hy]

/-! ### 4. General Edge-Joint $f_t$-Irregularity of Linear Jaco Graphs -/

/-- Subset of vertices of `jacoGraph n` whose Fibonacci weight is at most `t`. -/
@[expose] def jacoFibLeFinset (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ fibWeight (jacoGraph n) u ≤ t

theorem jacoFibLeFinset_def (n t : ℕ) :
    jacoFibLeFinset n t = Finset.univ.filter fun u ↦ fibWeight (jacoGraph n) u ≤ t := rfl

@[simp, grind =]
theorem mem_jacoFibLeFinset {n t : ℕ} {u : Fin n} :
    u ∈ jacoFibLeFinset n t ↔ fibWeight (jacoGraph n) u ≤ t := by
  simp [jacoFibLeFinset_def]

/-- Subset of vertices of `jacoGraph n` whose Fibonacci weight is strictly greater than `t`. -/
@[expose] def jacoFibGtFinset (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ t < fibWeight (jacoGraph n) u

theorem jacoFibGtFinset_def (n t : ℕ) :
    jacoFibGtFinset n t = Finset.univ.filter fun u ↦ t < fibWeight (jacoGraph n) u := rfl

@[simp, grind =]
theorem mem_jacoFibGtFinset {n t : ℕ} {u : Fin n} :
    u ∈ jacoFibGtFinset n t ↔ t < fibWeight (jacoGraph n) u := by
  simp [jacoFibGtFinset_def]

/-- `jacoFibLeFinset n t` and `jacoFibGtFinset n t` partition `Fin n`, so their cardinalities sum
to `n`. -/
theorem card_jacoFibLeFinset_add_card_jacoFibGtFinset (n t : ℕ) :
    (jacoFibLeFinset n t).card + (jacoFibGtFinset n t).card = n := by
  rw [jacoFibLeFinset_def, jacoFibGtFinset_def,
    show (Finset.univ.filter fun u : Fin n ↦ t < fibWeight (jacoGraph n) u) =
      Finset.univ.filter fun u : Fin n ↦ ¬ fibWeight (jacoGraph n) u ≤ t by
      ext u; simp [not_le],
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

private lemma fib_succ_le_of_fib_lt {a b : ℕ} (h : Nat.fib a < Nat.fib b) :
    Nat.fib (a + 1) ≤ Nat.fib b :=
  Nat.fib_mono (Nat.succ_le_of_lt (lt_of_not_ge fun hba ↦ not_lt_of_ge (Nat.fib_mono hba) h))

private lemma card_filter_sum_type {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a : α ↦ P (Sum.inl a)).card +
        (Finset.univ.filter fun b : β ↦ P (Sum.inr b)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

private lemma card_jacoFibLeFinset_eq_of_forall {n t : ℕ}
    (h : ∀ u : Fin n, fibWeight (jacoGraph n) u ≤ t) :
    (jacoFibLeFinset n t).card = n := by
  rw [jacoFibLeFinset_def, show (Finset.univ.filter fun u : Fin n ↦
    fibWeight (jacoGraph n) u ≤ t) = Finset.univ by ext u; simp [h u],
    Finset.card_univ, Fintype.card_fin]

private lemma cast_totalWeightIrregularity_jacoSum_update_inl (n m : ℕ) (i : Fin n) :
    (totalWeightIrregularity
        (Function.update
          (Sum.elim (fun j : Fin n ↦ (fibWeight (jacoGraph n) j : ℤ))
            (fun k : Fin m ↦ (fibWeight (jacoGraph m) k : ℤ)))
          (Sum.inl i)
          ((fibWeight (jacoGraph n) i : ℤ) +
            ((Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
              (fibWeight (jacoGraph n) i : ℤ)))) : ℤ) =
      (fibTotalIrregularity (jacoGraph n) : ℤ) +
        (fibTotalIrregularity (jacoGraph m) : ℤ) +
        (∑ j : Fin n, ∑ k : Fin m,
          |(fibWeight (jacoGraph n) j : ℤ) - (fibWeight (jacoGraph m) k : ℤ)|) +
        ((((jacoFibLeFinset n (fibWeight (jacoGraph n) i)).card : ℤ) - 1 -
            ((jacoFibGtFinset n (fibWeight (jacoGraph n) i)).card : ℤ) +
            ((jacoFibLeFinset m (fibWeight (jacoGraph n) i)).card : ℤ) -
            ((jacoFibGtFinset m (fibWeight (jacoGraph n) i)).card : ℤ)) *
          ((Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (fibWeight (jacoGraph n) i : ℤ))) := by
  let w : Fin n ⊕ Fin m → ℤ := Sum.elim (fun j ↦ (fibWeight (jacoGraph n) j : ℤ))
    (fun k ↦ (fibWeight (jacoGraph m) k : ℤ))
  let δ : ℤ := (Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (fibWeight (jacoGraph n) i : ℤ)
  have hδ : 0 ≤ δ := by
    have hle := Nat.fib_mono (Nat.le_add_right ((jacoGraph n).degree i) 1)
    dsimp [δ]; rw [fibWeight_def]; omega
  have hgap : ∀ z : Fin n ⊕ Fin m, w (Sum.inl i) < w z → w (Sum.inl i) + δ ≤ w z := by
    rintro (j | k) hz
    · dsimp [w, δ] at hz ⊢
      rw [fibWeight_def, fibWeight_def] at hz
      have hle := fib_succ_le_of_fib_lt (Int.ofNat_lt.mp hz)
      rw [fibWeight_def (jacoGraph n) j]; omega
    · dsimp [w, δ] at hz ⊢
      rw [fibWeight_def, fibWeight_def] at hz
      have hle := fib_succ_le_of_fib_lt (Int.ofNat_lt.mp hz)
      rw [fibWeight_def (jacoGraph m) k]; omega
  change (totalWeightIrregularity (Function.update w (Sum.inl i) (w (Sum.inl i) + δ)) : ℤ) = _
  rw [cast_totalWeightIrregularity_update_add_of_gap hδ hgap]
  have hw_tot : (totalWeightIrregularity w : ℤ) =
      (fibTotalIrregularity (jacoGraph n) : ℤ) + (fibTotalIrregularity (jacoGraph m) : ℤ) +
        ∑ j : Fin n, ∑ k : Fin m,
          |(fibWeight (jacoGraph n) j : ℤ) - (fibWeight (jacoGraph m) k : ℤ)| := by
    have hsum := totalWeightIrregularity_sum w
    have hinl : (w ∘ Sum.inl) = fun j : Fin n ↦ (fibWeight (jacoGraph n) j : ℤ) := rfl
    have hinr : (w ∘ Sum.inr) = fun k : Fin m ↦ (fibWeight (jacoGraph m) k : ℤ) := rfl
    rw [hinl, hinr, ← fibTotalIrregularity_def, ← fibTotalIrregularity_def] at hsum
    simp only [w, Sum.elim_inl, Sum.elim_inr] at hsum
    simpa only [Nat.cast_add, Nat.cast_sum, Int.natCast_natAbs] using
      congrArg (Nat.cast : ℕ → ℤ) hsum
  set t := fibWeight (jacoGraph n) i
  have hwi : w (Sum.inl i) = (t : ℤ) := rfl
  have hle_card : (((Finset.univ.erase (Sum.inl i)).filter fun z ↦ w z ≤ w (Sum.inl i)).card : ℤ) =
      ((jacoFibLeFinset n t).card : ℤ) - 1 + ((jacoFibLeFinset m t).card : ℤ) := by
    have hmem : (Sum.inl i : Fin n ⊕ Fin m) ∈
        Finset.univ.filter (fun z ↦ w z ≤ w (Sum.inl i)) := by simp
    have hfull : (Finset.univ.filter fun z ↦ w z ≤ w (Sum.inl i)).card =
        (jacoFibLeFinset n t).card + (jacoFibLeFinset m t).card := by
      rw [card_filter_sum_type, jacoFibLeFinset_def, jacoFibLeFinset_def]
      exact congrArg₂ (· + ·)
        (congrArg Finset.card (by ext x; simp [hwi, w]))
        (congrArg Finset.card (by ext x; simp [hwi, w]))
    have hi_le : 1 ≤ (jacoFibLeFinset n t).card :=
      Finset.one_le_card.mpr ⟨i, mem_jacoFibLeFinset.mpr (le_refl t)⟩
    rw [Finset.filter_erase, Finset.card_erase_of_mem hmem, hfull]
    omega
  have hgt_card : (((Finset.univ.erase (Sum.inl i)).filter fun z ↦ w (Sum.inl i) < w z).card : ℤ) =
      ((jacoFibGtFinset n t).card : ℤ) + ((jacoFibGtFinset m t).card : ℤ) := by
    have hnotMem : (Sum.inl i : Fin n ⊕ Fin m) ∉
        Finset.univ.filter (fun z ↦ w (Sum.inl i) < w z) := by simp
    have hfull : (Finset.univ.filter fun z ↦ w (Sum.inl i) < w z).card =
        (jacoFibGtFinset n t).card + (jacoFibGtFinset m t).card := by
      rw [card_filter_sum_type, jacoFibGtFinset_def, jacoFibGtFinset_def]
      exact congrArg₂ (· + ·)
        (congrArg Finset.card (by ext x; simp [hwi, w]))
        (congrArg Finset.card (by ext x; simp [hwi, w]))
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem hnotMem, hfull, Nat.cast_add]
  rw [hw_tot, hle_card, hgt_card]
  ring

/-- Closed-form $f_t$-irregularity of `edgeJoint (jacoGraph n) (jacoGraph m) i ⟨0, _⟩` for `2 ≤ m`
and any vertex `i : Fin n`: increasing `degree i` by `1` leaves the Fibonacci weight of the initial
right vertex unchanged and shifts `fibTotalIrregularity` by `(a - 1 - b + a* - b*)` times the
Fibonacci step `Nat.fib ((jacoGraph n).degree i + 1) - fibWeight (jacoGraph n) i`. -/
theorem fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le
    {n m : ℕ} (hm : 2 ≤ m) (i : Fin n) :
    (fibTotalIrregularity (edgeJoint (jacoGraph n) (jacoGraph m) i ⟨0, by omega⟩) : ℤ) =
      (fibTotalIrregularity (jacoGraph n) : ℤ) +
        (fibTotalIrregularity (jacoGraph m) : ℤ) +
        (∑ j : Fin n, ∑ k : Fin m,
          |(fibWeight (jacoGraph n) j : ℤ) - (fibWeight (jacoGraph m) k : ℤ)|) +
        ((((jacoFibLeFinset n (fibWeight (jacoGraph n) i)).card : ℤ) - 1 -
            ((jacoFibGtFinset n (fibWeight (jacoGraph n) i)).card : ℤ) +
            ((jacoFibLeFinset m (fibWeight (jacoGraph n) i)).card : ℤ) -
            ((jacoFibGtFinset m (fibWeight (jacoGraph n) i)).card : ℤ)) *
          ((Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
            (fibWeight (jacoGraph n) i : ℤ))) := by
  let u₀ : Fin m := ⟨0, by omega⟩
  let w : Fin n ⊕ Fin m → ℤ := Sum.elim (fun j ↦ (fibWeight (jacoGraph n) j : ℤ))
    (fun k ↦ (fibWeight (jacoGraph m) k : ℤ))
  let δ : ℤ := (Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (fibWeight (jacoGraph n) i : ℤ)
  have hw' : (fun z : Fin n ⊕ Fin m ↦
      (fibWeight (edgeJoint (jacoGraph n) (jacoGraph m) i u₀) z : ℤ)) =
      Function.update w (Sum.inl i) (w (Sum.inl i) + δ) := by
    ext (j | k)
    · rcases eq_or_ne j i with rfl | hj
      · simp only [w, δ, Function.update_self, Sum.elim_inl]
        rw [fibWeight_def, degree_edgeJoint_inl_self]; ring
      · have hne : (Sum.inl j : Fin n ⊕ Fin m) ≠ Sum.inl i := fun h ↦ hj (Sum.inl.inj h)
        simp only [w, Function.update_of_ne hne, Sum.elim_inl]
        rw [fibWeight_def, fibWeight_def, degree_edgeJoint_inl_of_ne hj]
    · rcases eq_or_ne k u₀ with rfl | hk
      · have hdeg : (jacoGraph m).degree u₀ = 1 := degree_jacoGraph_zero_of_two_le hm
        simp only [w, Function.update_of_ne Sum.inr_ne_inl, Sum.elim_inr]
        rw [fibWeight_def, fibWeight_def, degree_edgeJoint_inr_self, hdeg]; rfl
      · simp only [w, Function.update_of_ne Sum.inr_ne_inl, Sum.elim_inr]
        rw [fibWeight_def, fibWeight_def, degree_edgeJoint_inr_of_ne hk]
  rw [fibTotalIrregularity_def, hw']
  exact cast_totalWeightIrregularity_jacoSum_update_inl n m i

private lemma cast_fibTotalIrregularity_jacoGraph_one_edgeJoint_of_two_le
    {m : ℕ} (hm : 2 ≤ m) (v₀ : Fin 1) (u₀ : Fin m) (hu₀ : u₀ = ⟨0, by omega⟩) :
    (fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph m) v₀ u₀) : ℤ) =
      (fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph m) : ℤ) - m := by
  subst hu₀
  rw [Subsingleton.elim v₀ 0]
  have hstep := fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le (n := 1) hm 0
  have hsum_cast : ((fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph m) : ℕ) : ℤ) =
      (fibTotalIrregularity (jacoGraph 1) : ℤ) + (fibTotalIrregularity (jacoGraph m) : ℤ) +
        ∑ j : Fin 1, ∑ k : Fin m,
          |(fibWeight (jacoGraph 1) j : ℤ) - (fibWeight (jacoGraph m) k : ℤ)| := by
    rw [fibTotalIrregularity_sum]
    simp only [Nat.cast_add, Nat.cast_sum, Int.natCast_natAbs]
  have hd0 : (jacoGraph 1).degree (0 : Fin 1) = 0 := degree_jacoGraph_one_zero
  have hf0 : fibWeight (jacoGraph 1) (0 : Fin 1) = 0 := by rw [fibWeight_def, hd0, Nat.fib_zero]
  have hle1 : (jacoFibLeFinset 1 0).card = 1 :=
    card_jacoFibLeFinset_eq_of_forall fun u ↦ by rw [Subsingleton.elim u 0, hf0]
  have hgt1 : (jacoFibGtFinset 1 0).card = 0 := by
    have := card_jacoFibLeFinset_add_card_jacoFibGtFinset 1 0; omega
  have hlem : (jacoFibLeFinset m 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_jacoFibLeFinset, fibWeight_def, Nat.le_zero, Nat.fib_eq_zero] at hu
    have := one_le_degree_jacoGraph hm u; omega
  have hgtm : (jacoFibGtFinset m 0).card = m := by
    have := card_jacoFibLeFinset_add_card_jacoFibGtFinset m 0; omega
  rw [← hsum_cast, hf0, hd0, hle1, hgt1, hlem, hgtm] at hstep
  simp only [zero_add, Nat.fib_one, Nat.cast_one, Nat.cast_zero, sub_zero] at hstep
  linarith

/-- Exact characterization across all `1 ≤ n` and `1 ≤ m`: linking `jacoGraph n` and `jacoGraph m`
at their initial vertices preserves `fibTotalIrregularity` if and only if either `n = 1 ∧ m = 1`
or `2 ≤ n ∧ 2 ≤ m`. -/
theorem fibTotalIrregularity_jacoGraph_edgeJoint_first_eq_iff {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) :
    fibTotalIrregularity (jacoGraph n ⊕g jacoGraph m) =
      fibTotalIrregularity (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, hn⟩ ⟨0, hm⟩) ↔
      (n = 1 ∧ m = 1) ∨ (2 ≤ n ∧ 2 ≤ m) := by
  rcases eq_or_lt_of_le hn with rfl | hn2 <;> rcases eq_or_lt_of_le hm with rfl | hm2
  · refine iff_of_true ?_ (.inl ⟨rfl, rfl⟩)
    have hsum : fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph 1) = 0 := by
      rw [fibTotalIrregularity_sum_self, fibTotalIrregularity_of_subsingleton, mul_zero]
    have hjoint :
        fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph 1) ⟨0, hn⟩ ⟨0, hm⟩) = 0 := by
      rw [fibTotalIrregularity_eq_zero_iff_isFibRegular, isFibRegular_iff]
      have hw : ∀ z : Fin 1 ⊕ Fin 1,
          fibWeight (edgeJoint (jacoGraph 1) (jacoGraph 1) ⟨0, hn⟩ ⟨0, hm⟩) z = 1 := by
        rintro (x | y)
        · rw [Subsingleton.elim x ⟨0, hn⟩, fibWeight_def, degree_edgeJoint_inl_self,
            Subsingleton.elim (⟨0, hn⟩ : Fin 1) 0, degree_jacoGraph_one_zero]; rfl
        · rw [Subsingleton.elim y ⟨0, hm⟩, fibWeight_def, degree_edgeJoint_inr_self,
            Subsingleton.elim (⟨0, hm⟩ : Fin 1) 0, degree_jacoGraph_one_zero]; rfl
      intro u v; rw [hw u, hw v]
    omega
  · rw [iff_false_right (by omega)]
    intro heq
    have hstep := cast_fibTotalIrregularity_jacoGraph_one_edgeJoint_of_two_le hm2
      ⟨0, hn⟩ ⟨0, hm⟩ rfl
    have heq' := congrArg (Nat.cast : ℕ → ℤ) heq
    omega
  · rw [iff_false_right (by omega)]
    intro heq
    have hsum_symm : fibTotalIrregularity (jacoGraph n ⊕g jacoGraph 1) =
        fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph n) := by
      rw [fibTotalIrregularity_sum, fibTotalIrregularity_sum,
        add_comm (fibTotalIrregularity (jacoGraph n)), Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Int.natAbs_neg, neg_sub]
    have hjoint_symm :
        fibTotalIrregularity (edgeJoint (jacoGraph n) (jacoGraph 1) ⟨0, hn⟩ ⟨0, hm⟩) =
          fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph n) ⟨0, hm⟩ ⟨0, hn⟩) :=
      fibTotalIrregularity_eq_of_iso (edgeJointSymmIso (jacoGraph n) (jacoGraph 1) ⟨0, hn⟩ ⟨0, hm⟩)
    have hstep := cast_fibTotalIrregularity_jacoGraph_one_edgeJoint_of_two_le hn2
      ⟨0, hm⟩ ⟨0, hn⟩ rfl
    have heq' : ((fibTotalIrregularity (jacoGraph 1 ⊕g jacoGraph n) : ℕ) : ℤ) =
        (fibTotalIrregularity (edgeJoint (jacoGraph 1) (jacoGraph n) ⟨0, hm⟩ ⟨0, hn⟩) : ℤ) := by
      omega
    omega
  · exact iff_of_true (fibTotalIrregularity_jacoGraph_edgeJoint_first_eq hn2 hm2) (.inr ⟨hn2, hm2⟩)

/-- Unified closed-form $f_t$-irregularity of `edgeJoint (jacoGraph n) (jacoGraph m) i ⟨0, hm⟩`
across all `2 ≤ n` and `1 ≤ m`, incorporating the `-n` boundary adjustment when `m = 1`. -/
theorem fibTotalIrregularity_jacoGraph_edgeJoint
    {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (i : Fin n) :
    (fibTotalIrregularity (edgeJoint (jacoGraph n) (jacoGraph m) i ⟨0, hm⟩) : ℤ) =
      (fibTotalIrregularity (jacoGraph n) : ℤ) +
        (fibTotalIrregularity (jacoGraph m) : ℤ) +
        (∑ j : Fin n, ∑ k : Fin m,
          |(fibWeight (jacoGraph n) j : ℤ) - (fibWeight (jacoGraph m) k : ℤ)|) +
        ((((jacoFibLeFinset n (fibWeight (jacoGraph n) i)).card : ℤ) - 1 -
            ((jacoFibGtFinset n (fibWeight (jacoGraph n) i)).card : ℤ) +
            ((jacoFibLeFinset m (fibWeight (jacoGraph n) i)).card : ℤ) -
            ((jacoFibGtFinset m (fibWeight (jacoGraph n) i)).card : ℤ)) *
          ((Nat.fib ((jacoGraph n).degree i + 1) : ℤ) -
            (fibWeight (jacoGraph n) i : ℤ))) -
        if m = 1 then (n : ℤ) else 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [↓reduceIte]
    rw [Subsingleton.elim (⟨0, hm⟩ : Fin 1) 0]
    let w : Fin n ⊕ Fin 1 → ℤ := Sum.elim (fun j ↦ (fibWeight (jacoGraph n) j : ℤ))
      (fun k ↦ (fibWeight (jacoGraph 1) k : ℤ))
    let δ : ℤ := (Nat.fib ((jacoGraph n).degree i + 1) : ℤ) - (fibWeight (jacoGraph n) i : ℤ)
    let w₁ : Fin n ⊕ Fin 1 → ℤ := Function.update w (Sum.inl i) (w (Sum.inl i) + δ)
    have hw₁_inr : w₁ (Sum.inr 0) = 0 := by
      simp only [w₁, Function.update_of_ne Sum.inr_ne_inl, w, Sum.elim_inr]
      rw [fibWeight_def, degree_jacoGraph_one_zero]; rfl
    have hw₁_inl_pos : ∀ j : Fin n, 1 ≤ w₁ (Sum.inl j) := fun j ↦ by
      have hdeg_pos : 1 ≤ (jacoGraph n).degree j := one_le_degree_jacoGraph hn j
      rcases eq_or_ne j i with rfl | hj
      · have hfib_pos : 1 ≤ Nat.fib ((jacoGraph n).degree j + 1) := Nat.fib_pos.mpr (by omega)
        simp only [w₁, Function.update_self, w, Sum.elim_inl, δ]; omega
      · have hfib_pos : 1 ≤ fibWeight (jacoGraph n) j := by
          rw [fibWeight_def]; exact Nat.fib_pos.mpr (by omega)
        have hne : (Sum.inl j : Fin n ⊕ Fin 1) ≠ Sum.inl i := fun h ↦ hj (Sum.inl.inj h)
        simp only [w₁, Function.update_of_ne hne, w, Sum.elim_inl]; omega
    have hw' : (fun z : Fin n ⊕ Fin 1 ↦
        (fibWeight (edgeJoint (jacoGraph n) (jacoGraph 1) i 0) z : ℤ)) =
        Function.update w₁ (Sum.inr 0) (w₁ (Sum.inr 0) + 1) := by
      ext (j | k)
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_of_ne Sum.inl_ne_inr, w₁, Function.update_self, w,
            Sum.elim_inl, δ]
          rw [fibWeight_def, degree_edgeJoint_inl_self]; ring
        · have hne : (Sum.inl j : Fin n ⊕ Fin 1) ≠ Sum.inl i := fun h ↦ hj (Sum.inl.inj h)
          simp only [Function.update_of_ne Sum.inl_ne_inr, w₁, Function.update_of_ne hne, w,
            Sum.elim_inl]
          rw [fibWeight_def, fibWeight_def, degree_edgeJoint_inl_of_ne hj]
      · rw [Subsingleton.elim k 0, Function.update_self, hw₁_inr, zero_add, fibWeight_def,
          degree_edgeJoint_inr_self, degree_jacoGraph_one_zero]; rfl
    have hstep₂ := cast_totalWeightIrregularity_update_add_of_gap
      (w := w₁) (v₀ := Sum.inr 0) (δ := 1) (by omega) (fun _ hz ↦ by omega)
    have hle_empty : ((Finset.univ.erase (Sum.inr 0)).filter
        fun z ↦ w₁ z ≤ w₁ (Sum.inr 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro (j | k) hz
      · simp only [Finset.mem_filter, hw₁_inr] at hz; have := hw₁_inl_pos j; omega
      · rw [Subsingleton.elim k 0] at hz; simp at hz
    have hgt_all : ((Finset.univ.erase (Sum.inr 0)).filter
        fun z ↦ w₁ (Sum.inr 0) < w₁ z).card = n := by
      have heq_set : ((Finset.univ.erase (Sum.inr 0)).filter
          fun z ↦ w₁ (Sum.inr 0) < w₁ z) = Finset.univ.erase (Sum.inr 0) := by
        ext (j | k)
        · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, hw₁_inr]
          have := hw₁_inl_pos j
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
        · rw [Subsingleton.elim k 0]; simp
      rw [heq_set, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    rw [fibTotalIrregularity_def, hw', hstep₂, hle_empty, hgt_all]
    have hstep₁ := cast_totalWeightIrregularity_jacoSum_update_inl n 1 i
    dsimp [w₁, w, δ] at hstep₁ ⊢
    linarith
  · have hm_ne : m ≠ 1 := by omega
    simp only [hm_ne, ↓reduceIte, sub_zero]
    exact fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le hm2 i

/-- At `(n, m, i) = (3, 2, 1)` (1-based vertex $v_2$ of `jacoGraph 3`), the edge-joint
`edgeJoint (jacoGraph 3) (jacoGraph 2) 1 0` has `fibTotalIrregularity = 4`, whereas replacing the
Fibonacci step increment by pairwise differences `|fibWeight 1 - fibWeight ·|` yields `0`. -/
theorem fibTotalIrregularity_jacoGraph_three_two_edgeJoint_ne_printed :
    (fibTotalIrregularity (edgeJoint (jacoGraph 3) (jacoGraph 2) 1 0) : ℤ) ≠
      (fibTotalIrregularity (jacoGraph 3) : ℤ) +
        (fibTotalIrregularity (jacoGraph 2) : ℤ) +
        (∑ j : Fin 3, ∑ k : Fin 2,
          |(fibWeight (jacoGraph 3) j : ℤ) - (fibWeight (jacoGraph 2) k : ℤ)|) +
        (∑ j ∈ jacoFibLeFinset 3 (fibWeight (jacoGraph 3) 1),
          |(fibWeight (jacoGraph 3) 1 : ℤ) - (fibWeight (jacoGraph 3) j : ℤ)|) -
        (∑ j ∈ jacoFibGtFinset 3 (fibWeight (jacoGraph 3) 1),
          |(fibWeight (jacoGraph 3) 1 : ℤ) - (fibWeight (jacoGraph 3) j : ℤ)|) +
        (∑ k ∈ jacoFibLeFinset 2 (fibWeight (jacoGraph 3) 1),
          |(fibWeight (jacoGraph 3) 1 : ℤ) - (fibWeight (jacoGraph 2) k : ℤ)|) -
        (∑ k ∈ jacoFibGtFinset 2 (fibWeight (jacoGraph 3) 1),
          |(fibWeight (jacoGraph 3) 1 : ℤ) - (fibWeight (jacoGraph 2) k : ℤ)|) := by
  have hw3 : ∀ j : Fin 3, fibWeight (jacoGraph 3) j = 1 := fun j ↦ by
    rw [fibWeight_jacoGraph_fin_seven j (by omega)]; fin_cases j <;> rfl
  have hw2 : ∀ k : Fin 2, fibWeight (jacoGraph 2) k = 1 := fun k ↦ by
    rw [fibWeight_jacoGraph_fin_seven k (by omega)]; fin_cases k <;> rfl
  have hf3 : fibTotalIrregularity (jacoGraph 3) = 0 :=
    (fibTotalIrregularity_eq_zero_iff_isFibRegular _).mpr fun u v ↦ by rw [hw3 u, hw3 v]
  have hf2 : fibTotalIrregularity (jacoGraph 2) = 0 :=
    (fibTotalIrregularity_eq_zero_iff_isFibRegular _).mpr fun u v ↦ by rw [hw2 u, hw2 v]
  have hd1 : (jacoGraph 3).degree 1 = 2 := by
    rw [degree_jacoGraph_fin_seven (1 : Fin 3) (by omega)]; rfl
  have hlhs : (fibTotalIrregularity (edgeJoint (jacoGraph 3) (jacoGraph 2) 1 0) : ℤ) = 4 := by
    have h := fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le (n := 3) (m := 2) (by omega) 1
    have hle3 : (jacoFibLeFinset 3 1).card = 3 :=
      card_jacoFibLeFinset_eq_of_forall fun u ↦ by rw [hw3 u]
    have hgt3 : (jacoFibGtFinset 3 1).card = 0 := by
      have := card_jacoFibLeFinset_add_card_jacoFibGtFinset 3 1; omega
    have hle2 : (jacoFibLeFinset 2 1).card = 2 :=
      card_jacoFibLeFinset_eq_of_forall fun u ↦ by rw [hw2 u]
    have hgt2 : (jacoFibGtFinset 2 1).card = 0 := by
      have := card_jacoFibLeFinset_add_card_jacoFibGtFinset 2 1; omega
    rw [hf3, hf2, hw3 1, hd1, hle3, hgt3, hle2, hgt2] at h
    simp only [hw3, hw2, sub_self, abs_zero, Finset.sum_const_zero] at h
    exact h.trans (by decide)
  rw [hlhs, hf3, hf2]
  simp [hw3, hw2]

/-- At `(n, m, i) = (3, 1, 2)` (1-based vertex $v_3$ of `jacoGraph 3`), linking `jacoGraph 3` and
`jacoGraph 1` shifts the Fibonacci weight of `0 : Fin 1` from `0` to `1` while leaving all left
Fibonacci weights equal to `1`, so `fibTotalIrregularity` drops from `3` to `0`. -/
theorem fibTotalIrregularity_jacoGraph_three_one_edgeJoint_ne :
    (fibTotalIrregularity (edgeJoint (jacoGraph 3) (jacoGraph 1) 2 0) : ℤ) ≠
      (fibTotalIrregularity (jacoGraph 3 ⊕g jacoGraph 1) : ℤ) := by
  have hw3 : ∀ j : Fin 3, fibWeight (jacoGraph 3) j = 1 := fun j ↦ by
    rw [fibWeight_jacoGraph_fin_seven j (by omega)]; fin_cases j <;> rfl
  have hw1 : ∀ k : Fin 1, fibWeight (jacoGraph 1) k = 0 := fun k ↦ by
    rw [Subsingleton.elim k 0, fibWeight_def, degree_jacoGraph_one_zero]; rfl
  have hf3 : fibTotalIrregularity (jacoGraph 3) = 0 :=
    (fibTotalIrregularity_eq_zero_iff_isFibRegular _).mpr fun u v ↦ by rw [hw3 u, hw3 v]
  have hf1 : fibTotalIrregularity (jacoGraph 1) = 0 :=
    fibTotalIrregularity_of_subsingleton (jacoGraph 1)
  have hrhs : (fibTotalIrregularity (jacoGraph 3 ⊕g jacoGraph 1) : ℤ) = 3 := by
    rw [fibTotalIrregularity_sum, hf3, hf1]; simp [hw3, hw1]
  have hlhs : (fibTotalIrregularity (edgeJoint (jacoGraph 3) (jacoGraph 1) 2 0) : ℤ) = 0 := by
    have h := fibTotalIrregularity_jacoGraph_edgeJoint (n := 3) (m := 1) (by omega) (by omega) 2
    have hd2 : (jacoGraph 3).degree 2 = 1 := by
      rw [degree_jacoGraph_fin_seven (2 : Fin 3) (by omega)]; rfl
    rw [hf3, hf1, hw3 2, hd2] at h
    exact h.trans (by simp [hw3, hw1])
  omega

/-- Concrete non-degenerate benchmark at `(n, m, i) = (7, 5, 3)` (linking the prime Jaconian vertex
$v_4$ of `jacoGraph 7` to $u_1$ of `jacoGraph 5`): explicit evaluations of disjoint-union and
edge-joint irregularities. -/
theorem jacoGraph_seven_five_edgeJoint_benchmark :
    totalIrregularity (jacoGraph 7 ⊕g jacoGraph 5) = 76 ∧
      fibTotalIrregularity (jacoGraph 7 ⊕g jacoGraph 5) = 56 ∧
      fibTotalIrregularity (edgeJoint (jacoGraph 7) (jacoGraph 5) 3 0) = 78 := by
  have htot : totalIrregularity (jacoGraph 7 ⊕g jacoGraph 5) = 76 := by
    rw [totalIrregularity_jacoGraph_sum_le_seven (by omega) (by omega)]; decide
  have hfib_sum : fibTotalIrregularity (jacoGraph 7 ⊕g jacoGraph 5) = 56 := by
    rw [fibTotalIrregularity_jacoGraph_sum_le_seven (by omega) (by omega)]; decide
  have hfib_joint : fibTotalIrregularity (edgeJoint (jacoGraph 7) (jacoGraph 5) 3 0) = 78 := by
    apply Int.ofNat.inj
    have h := fibTotalIrregularity_jacoGraph_edgeJoint_of_two_le (n := 7) (m := 5) (by omega) 3
    have hsum_cast : ((fibTotalIrregularity (jacoGraph 7 ⊕g jacoGraph 5) : ℕ) : ℤ) =
        (fibTotalIrregularity (jacoGraph 7) : ℤ) + (fibTotalIrregularity (jacoGraph 5) : ℤ) +
          ∑ j : Fin 7, ∑ k : Fin 5,
            |(fibWeight (jacoGraph 7) j : ℤ) - (fibWeight (jacoGraph 5) k : ℤ)| := by
      rw [fibTotalIrregularity_sum]
      simp only [Nat.cast_add, Nat.cast_sum, Int.natCast_natAbs]
    have hd3 : (jacoGraph 7).degree 3 = 4 := by
      rw [degree_jacoGraph_fin_seven (3 : Fin 7) (by omega)]; rfl
    have hf3 : fibWeight (jacoGraph 7) 3 = 3 := by rw [fibWeight_def, hd3]; rfl
    have hle7 : (jacoFibLeFinset 7 3).card = 7 :=
      card_jacoFibLeFinset_eq_of_forall fun u ↦ by
        rw [fibWeight_jacoGraph_fin_seven u (by omega)]; fin_cases u <;> decide
    have hgt7 : (jacoFibGtFinset 7 3).card = 0 := by
      have := card_jacoFibLeFinset_add_card_jacoFibGtFinset 7 3; omega
    have hle5 : (jacoFibLeFinset 5 3).card = 5 :=
      card_jacoFibLeFinset_eq_of_forall fun u ↦ by
        rw [fibWeight_jacoGraph_fin_seven u (by omega)]; fin_cases u <;> decide
    have hgt5 : (jacoFibGtFinset 5 3).card = 0 := by
      have := card_jacoFibLeFinset_add_card_jacoFibGtFinset 5 3; omega
    rw [← hsum_cast, hfib_sum, hf3, hd3, hle7, hgt7, hle5, hgt5] at h
    exact h.trans (by decide)
  exact ⟨htot, hfib_sum, hfib_joint⟩

end Papers.arxiv_1406_6168
