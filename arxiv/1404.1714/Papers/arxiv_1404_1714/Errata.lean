module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Paul Fisher, Bettina Wilkens,
   Mokhwetha Mabula, Vivian Mukungunugwa, "Characteristics of Jaco Graphs, $J_\infty(a), a \in
   \Bbb N$", arXiv:1404.1714 (v1), https://arxiv.org/abs/1404.1714v1. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_1714.LucasZeckendorf
public import Papers.arxiv_1404_1714.ShortestPaths

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module provides self-contained compiling counterexamples on the paper's canonical carriers
for the statement discrepancies documented in `Papers/arxiv_1404_1714/README.md`
(`## Formalization Notes`), together with concrete intended-domain witnesses exercising both
branches of the main equivalences and piecewise formulas.

## Main declarations

* `Papers.arxiv_1404_1714.erratum_lemma_1_4_literal_nonunique`: counterexample (`a = 1, n = 2`)
  showing non-uniqueness under the literal `i > 2` bound in `main.tex:98`.
* `Papers.arxiv_1404_1714.erratum_lemma_2_2_counterexample`: counterexample (`a = 1, n = 4`)
  showing the smallest incoming neighbor `v_3` of `v_4` is not `primeJaconianVertex 1 4 = v_2`.
* `Papers.arxiv_1404_1714.erratum_theorem_3_2_counterexample`: counterexample (`a = 2, n = 3`)
  for the literal upper summation limit `k = Δ(J_n(a))` in `main.tex:191`.
* `Papers.arxiv_1404_1714.erratum_lemma_3_6_literal_counterexample`: counterexample (`i = 2`)
  for the nested typo on the right-hand side of `main.tex:231`.
* `Papers.arxiv_1404_1714.erratum_lemma_4_1_at_one`: boundary check (`i = 1` in `J_2(1)`)
  showing why `2 ≤ i` is required in `main.tex:258-260`.
* `Papers.arxiv_1404_1714.erratum_proposition_4_3_converse`: counterexample (`j = 4` in `J_4(1)`)
  showing the converse of `"if and only if d^+(v_j) ∉ 𝔽"` fails in `main.tex:276`.
* `Papers.arxiv_1404_1714.nonvacuity_prop_4_4_both_branches`,
  `nonvacuity_jaco_seven_two`: non-degenerate domain witnesses for `J_7(2)` and both `True`/`False`
  branches of Proposition 4.4 (`k = 8` and `k = 7`).

## Source correspondence

* `main.tex` (`arXiv:1404.1714v1`):
  * Lemma 1.4 (`main.tex:98`), Lemma 2.2 (`main.tex:155-157`), Theorem 3.2 (`main.tex:190-192`),
    Lemma 3.6 (`main.tex:231`), Lemma 4.1 (`main.tex:258-260`), Proposition 4.3 (`main.tex:276`),
    and Proposition 4.4 (`main.tex:282-284`).

## Implementation notes

See `Papers/arxiv_1404_1714/README.md` (`## Formalization Notes`) for full mathematical context on
each item.
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

private lemma jacoSeq_one_small :
    jacoSeq 1 2 = 1 ∧ jacoSeq 1 3 = 2 ∧ jacoSeq 1 4 = 3 ∧ jacoSeq 1 5 = 3 ∧
      jacoSeq 1 6 = 4 ∧ jacoSeq 1 7 = 4 ∧ jacoSeq 1 8 = 5 ∧ jacoSeq 1 9 = 6 := by
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf3 : Nat.fib 3 = 2 := rfl
  have hf4 : Nat.fib 4 = 3 := rfl
  have hf5 : Nat.fib 5 = 5 := rfl
  have hf6 : Nat.fib 6 = 8 := rfl
  have h2 : jacoSeq 1 2 = 1 := by
    have h := jacoSeq_one_fib (k := 3) (by decide); rwa [hf3, hf2] at h
  have h3 : jacoSeq 1 3 = 2 := by
    have h := jacoSeq_one_fib (k := 4) (by decide); rwa [hf4, hf3] at h
  have h4 : jacoSeq 1 4 = 3 := by
    have h := jacoSeq_one_fib_add_one (m := 4) (by decide); rwa [hf4, hf3] at h
  have h5 : jacoSeq 1 5 = 3 := by
    have h := jacoSeq_one_fib (k := 5) (by decide); rwa [hf5, hf4] at h
  have h6 : jacoSeq 1 6 = 4 := by
    have h := jacoSeq_one_fib_add_one (m := 5) (by decide); rwa [hf5, hf4] at h
  have h7 : jacoSeq 1 7 = 4 := by
    have h := jacoSeq_one_fib_add_two (m := 5) (by decide); rwa [hf5, hf4] at h
  have h8 : jacoSeq 1 8 = 5 := by
    have h := jacoSeq_one_fib (k := 6) (by decide); rwa [hf6, hf5] at h
  have h9 : jacoSeq 1 9 = 6 := by
    have h := jacoSeq_one_fib_add_one (m := 6) (by decide); rwa [hf6, hf5] at h
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Discrepancy 1: Lemma 1.4 (`main.tex:98`) — `i > 2` vs `2 ≤ i` -/

/-- Under the literal printed bound `∀ i > 2, α i ≤ a` in `main.tex:98` (omitting `i = 2`),
uniqueness fails at `a = 1, n = 2`: both `2 * U_2(1, -1)` and `1 * U_3(1, -1)` satisfy all
printed conditions while representing `2`. -/
theorem erratum_lemma_1_4_literal_nonunique :
    ∃ α₁ α₂ : ℕ →₀ ℕ, α₁ ≠ α₂ ∧
      (α₁ 0 = 0 ∧ α₁ 1 < 1 ∧ (∀ i, 2 < i → α₁ i ≤ 1) ∧ (∀ i, 1 ≤ i → α₁ i = 1 → α₁ (i - 1) = 0)) ∧
      (α₂ 0 = 0 ∧ α₂ 1 < 1 ∧ (∀ i, 2 < i → α₂ i ≤ 1) ∧ (∀ i, 1 ≤ i → α₂ i = 1 → α₂ (i - 1) = 0)) ∧
      genZeckendorfSum 1 α₁ = 2 ∧ genZeckendorfSum 1 α₂ = 2 := by
  refine ⟨Finsupp.single 2 2, Finsupp.single 3 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h
    simp at h2
  · refine ⟨by simp, by simp, fun i hi ↦ ?_, fun i _ heq ↦ ?_⟩
    · simp [show (2 : ℕ) ≠ i by omega]
    · simp only [Finsupp.single_apply] at heq; split_ifs at heq; omega
  · refine ⟨by simp, by simp, fun i _ ↦ ?_, fun i _ heq ↦ ?_⟩
    · simp only [Finsupp.single_apply]; split_ifs <;> decide
    · simp only [Finsupp.single_apply] at heq ⊢
      split_ifs at heq with hi3
      · subst hi3; simp
  · rw [genZeckendorfSum_single, genLucas_two]; rfl
  · rw [genZeckendorfSum_single, show (3 : ℕ) = 1 + 2 from rfl, genLucas_add_two,
      genLucas_two, genLucas_one]
    rfl

/-! ### Discrepancy 2: Lemma 2.2 (`main.tex:155-157`) — Smallest Tail to `v_n` vs Prime Jaconian -/

/-- In `J_4(1)` (`a = 1, n = 4`), `v_3` is the smallest vertex with an arc `(v_i, v_4)` in `J_4(1)`,
whereas `primeJaconianVertex 1 4 = v_2` (`v_2 ≠ v_3`). -/
theorem erratum_lemma_2_2_counterexample :
    let v2 : Set.Icc (1 : ℕ+) 4 := ⟨2, by decide, by decide⟩
    let v3 : Set.Icc (1 : ℕ+) 4 := ⟨3, by decide, by decide⟩
    let v4 : Set.Icc (1 : ℕ+) 4 := ⟨4, by decide, by decide⟩
    (finiteJacoGraph 1 4).Adj v3 v4 ∧
      (∀ j : Set.Icc (1 : ℕ+) 4, (finiteJacoGraph 1 4).Adj j v4 → v3 ≤ j) ∧
      primeJaconianVertex 1 4 = v2 ∧
      primeJaconianVertex 1 4 ≠ v3 := by
  intro v2 v3 v4
  obtain ⟨_, h3, h4, -⟩ := jacoSeq_one_small
  have hadj34 : (finiteJacoGraph 1 4).Adj v3 v4 := by
    rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree,
      infOutDegree_one_eq_jacoSeq]
    change (3 : ℕ) < 4 ∧ 4 ≤ 3 + jacoSeq 1 3
    rw [h3]; decide
  have hmin : ∀ j : Set.Icc (1 : ℕ+) 4, (finiteJacoGraph 1 4).Adj j v4 → v3 ≤ j := by
    intro j hj
    rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree,
      infOutDegree_one_eq_jacoSeq] at hj
    have hj2 : 4 ≤ ((1 : ℕ+) : ℕ) * (j.1 : ℕ) + jacoSeq 1 j.1 := by
      rw [PNat.one_coe, one_mul]; exact hj.2
    have hj_ge := jacoSeq_le_of_le_mul_add (a := 1) (n := 4) (k := j.1) (by decide) hj.1 hj2
    change (3 : ℕ) ≤ (j.1 : ℕ)
    omega
  have hp : ((primeJaconianVertex 1 4).1 : ℕ) + 1 = jacoSeq 1 4 := by
    refine (primeJaconianVertex_eq_pred_iff (a := 1) (n := 4) (by decide)).mpr ?_
    change ((1 : ℕ+) : ℕ) * (jacoSeq 1 4 - 1) + jacoSeq 1 (jacoSeq 1 4) = 4
    rw [PNat.one_coe, one_mul, h4, h3]
  have hp_eq : primeJaconianVertex 1 4 = v2 := by
    apply Subtype.ext; apply Subtype.ext
    change ((primeJaconianVertex 1 4).1 : ℕ) = 2
    omega
  refine ⟨hadj34, hmin, hp_eq, ?_⟩
  rw [hp_eq]
  intro heq
  have hval : (2 : ℕ) = 3 := congrArg (fun z : Set.Icc (1 : ℕ+) 4 ↦ (z.1 : ℕ)) heq
  omega

/-! ### Discrepancy 3: Theorem 3.2 (`main.tex:190-192`) — Upper Limit `k = Δ` at `a = 2, n = 3` -/

/-- In `J_3(2)` (`a = 2, n = 3`), `k = Δ(J_3(2)) = 2`, `#edgeFinset = 3`, `#(hopeSubgraph) = 1`,
and the literal displayed formula `ε(J_n(a)) = ε(ℍ(J_n(a))) + ∑_{i=1}^k d^+(v_i)` in `main.tex:191`
fails for both finite outdegrees (`1 + 3 = 4 ≠ 3`) and infinite outdegrees (`1 + 5 = 6 ≠ 3`). -/
theorem erratum_theorem_3_2_counterexample :
    let k := (underlyingJacoGraph 2 3).maxDegree
    k = 2 ∧
      #(underlyingJacoGraph 2 3).edgeFinset = 3 ∧
      #(hopeSubgraph 2 3).edgeFinset = 1 ∧
      #(underlyingJacoGraph 2 3).edgeFinset ≠
        #(hopeSubgraph 2 3).edgeFinset +
          ∑ v ∈ Finset.univ.filter (fun v : Set.Icc (1 : ℕ+) 3 ↦ (v.1 : ℕ) ≤ k),
            (finiteJacoGraph 2 3).outDegree v ∧
      #(underlyingJacoGraph 2 3).edgeFinset ≠
        #(hopeSubgraph 2 3).edgeFinset +
          ∑ i ∈ Finset.range k, infOutDegree 2 ⟨i + 1, Nat.succ_pos i⟩ := by
  intro k
  have hk : k = 2 := (lemma_2_1_complete (a := 2) (i := 3) (by decide)).1
  have hedge : #(underlyingJacoGraph 2 3).edgeFinset = 3 :=
    proposition_3_1_edgeFinset_card (a := 2) (m := 3) (by decide)
  have hp1 : ((primeJaconianVertex 2 3).1 : ℕ) = 1 := by
    have hjac := (lemma_2_1_complete (a := 2) (i := 3) (by decide)).2
    have hv1 : (⟨1, le_rfl, one_le⟩ : Set.Icc (1 : ℕ+) 3) ∈ jaconianVertices 2 3 :=
      hjac ▸ Finset.mem_univ _
    have hle : ((primeJaconianVertex 2 3).1 : ℕ) ≤ 1 := primeJaconianVertex_le hv1
    have hpos := (primeJaconianVertex 2 3).1.pos
    omega
  have hhope : #(hopeSubgraph 2 3).edgeFinset = 1 := by
    rw [hopeSubgraph_card_edgeFinset, hp1]; rfl
  have hclosed := theorem_3_2_closed_finite_outDegree 2 3
  dsimp only at hclosed
  change #(underlyingJacoGraph 2 3).edgeFinset = ((3 - k) * ((3 - k) - 1)) / 2 +
    ∑ v ∈ Finset.univ.filter (fun v : Set.Icc (1 : ℕ+) 3 ↦ (v.1 : ℕ) ≤ k),
      (finiteJacoGraph 2 3).outDegree v at hclosed
  have hfin_sum : ∑ v ∈ Finset.univ.filter (fun v : Set.Icc (1 : ℕ+) 3 ↦ (v.1 : ℕ) ≤ k),
      (finiteJacoGraph 2 3).outDegree v = 3 := by
    rw [hedge] at hclosed
    rw [hk] at hclosed ⊢
    omega
  have hout1 : infOutDegree 2 1 = 2 := by
    rw [infOutDegree_eq_pred_mul_add_jacoSeq]; simp
  have hc2 : jacoSeq 2 2 = 1 := by
    have hlt := jacoSeq_lt_self (a := 2) (n := 2) (by decide)
    have hpos := one_le_jacoSeq (a := 2) (n := 2) (by decide)
    omega
  have hout2 : infOutDegree 2 2 = 3 := by
    rw [infOutDegree_eq_pred_mul_add_jacoSeq]
    change (2 - 1) * 2 + jacoSeq 2 2 = 3
    rw [hc2]
  have hinf_sum : ∑ i ∈ Finset.range k, infOutDegree 2 ⟨i + 1, Nat.succ_pos i⟩ = 5 := by
    rw [hk, Finset.sum_range_succ, Finset.sum_range_one]
    exact congrArg₂ (· + ·) hout1 hout2
  refine ⟨hk, hedge, hhope, ?_, ?_⟩ <;> omega

/-! ### Discrepancy 4: Lemma 3.6 (`main.tex:231`) — Extraneous Nested `i + d^+` on RHS -/

/-- At `i = 2` in `J_∞(1)`, the literal nested right-hand side
`d^+(v_{i + d^+(v_{i + d^+(v_{i - 1})})})` in `main.tex:231` evaluates to `d^+(v_4) = 3 ≠ 2`. -/
theorem erratum_lemma_3_6_literal_counterexample :
    let i : ℕ+ := 2
    let inner : ℕ+ := ⟨(i : ℕ) + infOutDegree 1 1, by positivity⟩
    let outer : ℕ+ := ⟨(i : ℕ) + infOutDegree 1 inner, by positivity⟩
    infOutDegree 1 outer = 3 ∧ infOutDegree 1 outer ≠ (i : ℕ) := by
  intro i inner outer
  obtain ⟨-, h3, h4, -⟩ := jacoSeq_one_small
  have h1 : infOutDegree 1 1 = 1 := by rw [infOutDegree_one_eq_jacoSeq]; simp
  have hinner : inner = 3 := Subtype.ext (by change 2 + infOutDegree 1 1 = 3; rw [h1])
  have hout3 : infOutDegree 1 inner = 2 := by rw [hinner, infOutDegree_one_eq_jacoSeq]; exact h3
  have houter : outer = 4 := Subtype.ext (by change 2 + infOutDegree 1 inner = 4; rw [hout3])
  have hout4 : infOutDegree 1 outer = 3 := by rw [houter, infOutDegree_one_eq_jacoSeq]; exact h4
  exact ⟨hout4, by rw [hout4]; decide⟩

/-! ### Discrepancy 5: Lemma 4.1 (`main.tex:258-260`) — Omitted `i ≥ 2` Guard -/

/-- At `i = v_1` in `J_2(1)`, `k = v_1` is the smallest vertex with `k + d^+(v_k) ≥ 1`, yet
`dist v_1 v_1 = 0 ≠ dist v_1 v_1 + 1 = 1`. -/
theorem erratum_lemma_4_1_at_one :
    let v1 : Set.Icc (1 : ℕ+) 2 := ⟨1, le_rfl, one_le⟩
    (v1.1 : ℕ) ≤ (v1.1 : ℕ) + infOutDegree 1 v1.1 ∧
      (∀ j : Set.Icc (1 : ℕ+) 2, v1 ≤ j) ∧
      (underlyingJacoGraph 1 2).dist v1 v1 ≠ (underlyingJacoGraph 1 2).dist v1 v1 + 1 := by
  intro v1
  refine ⟨Nat.le_add_right _ _, fun j ↦ j.2.1, ?_⟩
  rw [SimpleGraph.dist_self]
  decide

/-! ### Discrepancy 6: Proposition 4.3 (`main.tex:276`) — Converse Fails When `d^+(v_j) ∈ 𝔽` -/

/-- In `J_4(1)` at `j = v_4`, `d^+(v_4) = 3 = F_4 ∈ 𝔽`, the largest Fibonacci number `< 4` is
`f_t = 3`, the smallest tail of an arc to `v_4` is `l = 3`, and yet
`ψ(v_4) = 1 = ∑_{i=3}^3 ψ(v_i)` holds, falsifying the `←` direction of `"iff d^+(v_j) ∉ 𝔽"`. -/
theorem erratum_proposition_4_3_converse :
    let v3 : Set.Icc (1 : ℕ+) 4 := ⟨3, by decide, by decide⟩
    let v4 : Set.Icc (1 : ℕ+) 4 := ⟨4, by decide, by decide⟩
    infOutDegree 1 v4.1 ∈ Set.range Nat.fib ∧
      (finiteJacoGraph 1 4).Adj v3 v4 ∧
      (∀ u : Set.Icc (1 : ℕ+) 4, (finiteJacoGraph 1 4).Adj u v4 → v3 ≤ u) ∧
      Nat.fib (Nat.greatestFib ((v4.1 : ℕ) - 1)) = 3 ∧
      numShortestPaths 4 v4 = ∑ i ∈ Finset.Icc (3 : ℕ+) 3, psi i := by
  intro v3 v4
  obtain ⟨-, -, h4, -⟩ := jacoSeq_one_small
  obtain ⟨hadj34, hmin, -⟩ := erratum_lemma_2_2_counterexample
  have hmem : infOutDegree 1 v4.1 ∈ Set.range Nat.fib := by
    rw [infOutDegree_one_eq_jacoSeq]
    change jacoSeq 1 4 ∈ Set.range Nat.fib
    rw [h4]; exact ⟨4, rfl⟩
  have hgf : Nat.greatestFib 3 = 4 := by
    have hf4 : Nat.fib 4 = 3 := rfl
    rw [← hf4]
    exact Nat.greatestFib_fib (by decide)
  have hft : Nat.fib (Nat.greatestFib ((v4.1 : ℕ) - 1)) = 3 := by
    change Nat.fib (Nat.greatestFib 3) = 3
    rw [hgf]; rfl
  have hsum : numShortestPaths 4 v4 = ∑ i ∈ Finset.Icc (3 : ℕ+) 3, psi i := by
    rw [numShortestPaths_eq_psi, Finset.Icc_self, Finset.sum_singleton]
    have hp4 : psi 4 = 1 :=
      ((proposition_4_2_unique_shortest_path_iff 4 v4).mpr hmem).symm ▸
        (numShortestPaths_eq_psi 4 v4).symm
    have hp3_raw := psi_fib (m := 4) (by decide)
    have hsub3 : (⟨Nat.fib 4, Nat.fib_pos.mpr (by decide)⟩ : ℕ+) = (3 : ℕ+) :=
      Subtype.ext (show Nat.fib 4 = ((3 : ℕ+) : ℕ) from rfl)
    rw [hsub3] at hp3_raw
    change psi 4 = psi 3
    rw [hp4, hp3_raw]
  exact ⟨hmem, hadj34, hmin, hft, hsum⟩

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Both branches of **Proposition 4.4** (`proposition_4_4_nonRepetitive_iff`) are inhabited for
`k ≥ 7`: at `k = 7` both sides are false (`d^+` is `(4, 4, 5)` and `ψ` is `(2, 2, 1)`), while at
`k = 8` both sides are true (`d^+` is `(4, 5, 6)` and `ψ` is `(2, 1, 5)`). -/
theorem nonvacuity_prop_4_4_both_branches :
    (¬ (infOutDegree 1 6 ≠ infOutDegree 1 7 ∧ infOutDegree 1 7 ≠ infOutDegree 1 8) ∧
      ¬ (psi 6 ≠ psi 7 ∧ psi 7 ≠ psi 8)) ∧
    ((infOutDegree 1 7 ≠ infOutDegree 1 8 ∧ infOutDegree 1 8 ≠ infOutDegree 1 9) ∧
      (psi 7 ≠ psi 8 ∧ psi 8 ≠ psi 9)) := by
  obtain ⟨-, -, -, -, h6, h7, h8, h9⟩ := jacoSeq_one_small
  have hc_eq : infOutDegree 1 6 = infOutDegree 1 7 := by
    rw [infOutDegree_one_eq_jacoSeq, infOutDegree_one_eq_jacoSeq]; change jacoSeq 1 6 = jacoSeq 1 7
    rw [h6, h7]
  have hc_78 : infOutDegree 1 7 ≠ infOutDegree 1 8 := by
    rw [infOutDegree_one_eq_jacoSeq, infOutDegree_one_eq_jacoSeq]; change jacoSeq 1 7 ≠ jacoSeq 1 8
    rw [h7, h8]; decide
  have hc_89 : infOutDegree 1 8 ≠ infOutDegree 1 9 := by
    rw [infOutDegree_one_eq_jacoSeq, infOutDegree_one_eq_jacoSeq]; change jacoSeq 1 8 ≠ jacoSeq 1 9
    rw [h8, h9]; decide
  have hp7 := proposition_4_4_nonRepetitive_iff (k := 7) (by decide)
  have hp8 := proposition_4_4_nonRepetitive_iff (k := 8) (by decide)
  have hnot7 : ¬ (infOutDegree 1 6 ≠ infOutDegree 1 7 ∧ infOutDegree 1 7 ≠ infOutDegree 1 8) :=
    fun h ↦ h.1 hc_eq
  have hyes8 : infOutDegree 1 7 ≠ infOutDegree 1 8 ∧ infOutDegree 1 8 ≠ infOutDegree 1 9 :=
    ⟨hc_78, hc_89⟩
  exact ⟨⟨hnot7, fun h ↦ hnot7 (hp7.mpr h)⟩, ⟨hyes8, hp8.mp hyes8⟩⟩

/-- Non-degenerate higher-order witness on `J_7(2)` (`a = 2, n = 7`): `7 = U_3(2, -1) + U_2(2, -1)`,
`c_{2, 7} = 3`, `Δ(J_7(2)) = 6`, and `jaconianVertices 2 7 = {v_3}`. -/
theorem nonvacuity_jaco_seven_two :
    jacoSeq 2 7 = 3 ∧
      (underlyingJacoGraph 2 7).maxDegree = 6 ∧
      jaconianVertices 2 7 = {⟨3, by decide, by decide⟩} := by
  have hthm := theorem_2_4_smallest_maxDegree_mul_succ 2
  have hc27 : jacoSeq 2 7 = 3 := by
    have hα : IsGenZeckendorf 2 (Finsupp.single 3 1 + Finsupp.single 2 1) := by
      refine (isGenZeckendorf_def 2 _).mpr ⟨by simp, by simp, fun i _ ↦ ?_, fun i _ heq ↦ ?_⟩
      · rw [show ((2 : ℕ+) : ℕ) = 2 from rfl]
        simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      · rw [show ((2 : ℕ+) : ℕ) = 2 from rfl] at heq
        simp only [Finsupp.add_apply, Finsupp.single_apply] at heq; split_ifs at heq <;> omega
    have hsum : genZeckendorfSum 2 (Finsupp.single 3 1 + Finsupp.single 2 1) = 7 := by
      rw [genZeckendorfSum_add, genZeckendorfSum_single, genZeckendorfSum_single,
        show (3 : ℕ) = 1 + 2 from rfl, genLucas_add_two, genLucas_two, genLucas_one]
      rfl
    have h15 := jacoSeq_eq_sum_add_tauShift (a := 2) (n := 7) (by decide) hα hsum
    have htau : tauShiftOfCoeff (Finsupp.single 3 1 + Finsupp.single 2 1) = 0 :=
      tauShiftOfCoeff_eq_of_zero (by simp)
    rw [h15, htau, add_zero,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      show (3 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, genLucas_two, genLucas_one]
    rfl
  exact ⟨hc27, hthm.1, hthm.2.1⟩

end Papers.arxiv_1404_1714
