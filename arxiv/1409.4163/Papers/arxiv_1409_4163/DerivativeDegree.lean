module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Kok, "The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
Functions", arXiv:1409.4163 (v1), https://arxiv.org/abs/1409.4163. Original paper copyright (c)
2014 Johan Kok, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_1409_4163.ParkingSeq

/-!
# Derivative Degree Sequences and Daneel's Theorem

This module formalizes the derivative degree sequence construction from Section 2 of Johan Kok's
preprint *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking Functions*
(`arXiv:1409.4163v1`, `main.tex`), exhibits a 7-vertex connected
counterexample refuting Theorem 2.10 (Daneel's theorem) as stated, and establishes sharp repaired
theorems characterizing when derivative degree sequences are zero-allowed parking functions.

## Main declarations

* `SimpleGraph.derivativeDegreeSeq`, `SimpleGraph.derivativeDegreeSeq_def`,
  `SimpleGraph.derivativeDegreeSeq_apply`, `SimpleGraph.derivativeDegreeSeqs`,
  `SimpleGraph.derivativeDegreeSeqs_def`, `SimpleGraph.mem_derivativeDegreeSeqs_iff`,
  `SimpleGraph.derivativeDegreeSeq_le_iff`, `SimpleGraph.derivativeDegreeSeq_eq_natCeil_rat`,
  `SimpleGraph.derivativeDegreeSeq_self`, `SimpleGraph.one_le_derivativeDegreeSeq`,
  `SimpleGraph.derivativeDegreeSeq_le_of_le`:
  derivative degree sequences, set of derivative degree sequences, rational ceiling identity, and
  monotonicity/bounding lemmas.
* `SimpleGraph.daneelCounterexample7`, `SimpleGraph.instDecidableRelDaneelCounterexample7Adj`,
  `SimpleGraph.daneelCounterexample7_adj`, `SimpleGraph.connected_daneelCounterexample7`,
  `SimpleGraph.daneelCounterexample7_degree_six`,
  `SimpleGraph.derivativeDegreeSeq_daneelCounterexample7_two`,
  `SimpleGraph.daneel_theorem_counterexample`:
  explicit 7-vertex finite simple connected graph (`K_6` plus a degree-2 vertex adjacent to `0`
  and `1`) whose derivative degree sequence at scale `2` is `![3, 3, 3, 3, 3, 3, 1]` and fails to
  be a zero-allowed parking function.
* `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_iff`,
  `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul`,
  `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_mem_of_degree_le_two_mul`,
  `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_card_le_six`:
  exact prefix-count characterization, sufficient `G.degree v ≤ 2 * ℓ` criterion, and sharp
  small-order theorem for graphs on at most `6` vertices.

## Source correspondence

* `main.tex` (`arXiv:1409.4163v1`), Section 2:
  * Definition 2.1 (set of derivative degree sequences `\mathbb{D}_d(G)`):
    `SimpleGraph.derivativeDegreeSeq`, `SimpleGraph.derivativeDegreeSeqs`.
  * Theorem 2.10 (Daneel's theorem — counterexample and sharp repaired conditions):
    `SimpleGraph.daneelCounterexample7`, `SimpleGraph.daneel_theorem_counterexample`,
    `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_iff`,
    `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul`,
    `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_mem_of_degree_le_two_mul`,
    `SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_card_le_six`.

## Formalization notes

* Theorem 2.10 (Daneel's theorem) in `main.tex` (`arXiv:1409.4163v1`)
  asserts that every derivative degree sequence `d_d(G) ∈ \mathbb{D}_d(G)` of a finite simple
  connected graph `G` is a parking function. This statement fails beginning at `n = 7` vertices:
  `SimpleGraph.daneelCounterexample7` (`K_6` on `{0, ..., 5}` together with vertex `6` joined to
  `0` and `1`) is finite, simple, and connected with degrees `(6, 6, 5, 5, 5, 5, 2)`, yet at
  scale `ℓ = 2 = d(6)` its derivative degree sequence is `(3, 3, 3, 3, 3, 3, 1)`, which has only
  `1 < 2` entries `≤ 2` (`SimpleGraph.daneel_theorem_counterexample`). The source proof mistakenly
  claims `Δ(G) ≤ n - 2` when some entry is `≥ 2` and treats an individual entry bound as
  sufficient for the sorted parking condition. Sharp sufficient criteria hold whenever
  `∀ v, G.degree v ≤ 2 * ℓ`
  (`SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul`) and unconditionally
  for all finite simple graphs on at most `6` vertices
  (`SimpleGraph.derivativeDegreeSeq_isZeroParkingFunction_of_card_le_six`).
-/

@[expose] public section

namespace Papers.arxiv_1409_4163

open _root_.SimpleGraph

namespace SimpleGraph

open _root_.Papers.arxiv_1409_4163.Combinatorics

/-! ### Derivative degree sequences -/

/-- The `ℓ`-derivative degree sequence of a finite simple graph `G`, assigning to each vertex `v`
the ceiling quotient `(G.degree v + ℓ - 1) / ℓ` (agreeing with `Nat.ceil ((G.degree v : ℚ) / ℓ)`
for `0 < ℓ`). -/
def derivativeDegreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) (v : V) : ℕ :=
  (G.degree v + ℓ - 1) / ℓ

/-- Definitional unfolding of `SimpleGraph.derivativeDegreeSeq`. -/
theorem derivativeDegreeSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) :
    derivativeDegreeSeq G ℓ = fun v ↦ (G.degree v + ℓ - 1) / ℓ :=
  rfl

/-- Pointwise evaluation of `SimpleGraph.derivativeDegreeSeq`. -/
@[simp, grind =]
theorem derivativeDegreeSeq_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) (v : V) :
    derivativeDegreeSeq G ℓ v = (G.degree v + ℓ - 1) / ℓ :=
  rfl

/-- The set of derivative degree sequences of a finite simple graph `G`, ranging over all scales
`ℓ = G.degree v₀` for vertices `v₀` satisfying `2 ≤ G.degree v₀`. -/
def derivativeDegreeSeqs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set (V → ℕ) :=
  {f | ∃ v₀ : V, 2 ≤ G.degree v₀ ∧ f = derivativeDegreeSeq G (G.degree v₀)}

/-- Definitional unfolding of `SimpleGraph.derivativeDegreeSeqs`. -/
theorem derivativeDegreeSeqs_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    derivativeDegreeSeqs G =
      {f | ∃ v₀ : V, 2 ≤ G.degree v₀ ∧ f = derivativeDegreeSeq G (G.degree v₀)} :=
  rfl

/-- Membership characterization for `SimpleGraph.derivativeDegreeSeqs`. -/
@[simp, grind =]
theorem mem_derivativeDegreeSeqs_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : V → ℕ} :
    f ∈ derivativeDegreeSeqs G ↔
      ∃ v₀ : V, 2 ≤ G.degree v₀ ∧ f = derivativeDegreeSeq G (G.degree v₀) :=
  Iff.rfl

/-- For a positive denominator `ℓ`, `derivativeDegreeSeq G ℓ v ≤ k` if and only if
`G.degree v ≤ k * ℓ`. -/
theorem derivativeDegreeSeq_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 0 < ℓ) (v : V) (k : ℕ) :
    derivativeDegreeSeq G ℓ v ≤ k ↔ G.degree v ≤ k * ℓ := by
  rw [derivativeDegreeSeq_apply, Nat.div_le_iff_le_mul_add_pred hℓ, mul_comm ℓ k]
  omega

/-- For a positive denominator `ℓ`, `derivativeDegreeSeq G ℓ v` equals
`Nat.ceil ((G.degree v : ℚ) / ℓ)`. -/
theorem derivativeDegreeSeq_eq_natCeil_rat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 0 < ℓ) (v : V) :
    derivativeDegreeSeq G ℓ v = Nat.ceil ((G.degree v : ℚ) / ℓ) := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  rw [derivativeDegreeSeq_le_iff G hℓ, Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hℓ)]
  exact_mod_cast Iff.rfl

/-- At any non-isolated vertex `v₀`, scaling by `G.degree v₀` evaluates to `1` at `v₀`. -/
theorem derivativeDegreeSeq_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v₀ : V} (hv₀ : 0 < G.degree v₀) :
    derivativeDegreeSeq G (G.degree v₀) v₀ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [derivativeDegreeSeq_le_iff G hv₀, one_mul]
  · rw [derivativeDegreeSeq_apply]
    exact Nat.div_pos (by omega) hv₀

/-- For a non-isolated vertex `v` and positive denominator `ℓ`,
`1 ≤ derivativeDegreeSeq G ℓ v`. -/
theorem one_le_derivativeDegreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {ℓ : ℕ} (hv : 0 < G.degree v) (hℓ : 0 < ℓ) :
    1 ≤ derivativeDegreeSeq G ℓ v := by
  rw [derivativeDegreeSeq_apply]
  exact Nat.div_pos (by omega) hℓ

/-- Increasing a positive denominator decreases `derivativeDegreeSeq` pointwise. -/
theorem derivativeDegreeSeq_le_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 0 < ℓ₁) (hℓ : ℓ₁ ≤ ℓ₂) (v : V) :
    derivativeDegreeSeq G ℓ₂ v ≤ derivativeDegreeSeq G ℓ₁ v := by
  rw [derivativeDegreeSeq_le_iff G (lt_of_lt_of_le hℓ₁ hℓ)]
  exact ((derivativeDegreeSeq_le_iff G hℓ₁ v _).mp le_rfl).trans (Nat.mul_le_mul_left _ hℓ)

/-! ### 7-vertex connected counterexample -/

/-- A 7-vertex finite simple graph consisting of `K_6` on `{0, 1, 2, 3, 4, 5}` together with
vertex `6` adjacent exclusively to `0` and `1`, having degrees `(6, 6, 5, 5, 5, 5, 2)`. -/
def daneelCounterexample7 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.1 < 6 ∧ v.1 < 6) ∨ (u.1 = 6 ∧ v.1 < 2) ∨ (v.1 = 6 ∧ u.1 < 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `SimpleGraph.daneelCounterexample7`. -/
scoped instance instDecidableRelDaneelCounterexample7Adj : DecidableRel daneelCounterexample7.Adj :=
  fun u v ↦
    inferInstanceAs
      (Decidable (u ≠ v ∧ ((u.1 < 6 ∧ v.1 < 6) ∨ (u.1 = 6 ∧ v.1 < 2) ∨ (v.1 = 6 ∧ u.1 < 2))))

/-- Adjacency characterization for `SimpleGraph.daneelCounterexample7`. -/
@[simp, grind =]
theorem daneelCounterexample7_adj (u v : Fin 7) :
    daneelCounterexample7.Adj u v ↔
      u ≠ v ∧ ((u.1 < 6 ∧ v.1 < 6) ∨ (u.1 = 6 ∧ v.1 < 2) ∨ (v.1 = 6 ∧ u.1 < 2)) :=
  Iff.rfl

/-- `SimpleGraph.daneelCounterexample7` is connected since vertex `0` is universal. -/
theorem connected_daneelCounterexample7 : daneelCounterexample7.Connected := by
  refine Connected.of_isUniversal (v := 0) fun w hw ↦ ?_
  rw [daneelCounterexample7_adj]
  refine ⟨hw, ?_⟩
  omega

/-- Vertex `6` in `SimpleGraph.daneelCounterexample7` has degree `2`. -/
theorem daneelCounterexample7_degree_six : daneelCounterexample7.degree 6 = 2 := by
  decide

/-- Scaling `SimpleGraph.daneelCounterexample7` by `2` yields `![3, 3, 3, 3, 3, 3, 1]`. -/
theorem derivativeDegreeSeq_daneelCounterexample7_two :
    derivativeDegreeSeq daneelCounterexample7 2 = ![3, 3, 3, 3, 3, 3, 1] := by
  funext v
  fin_cases v <;> decide

/-- `SimpleGraph.daneelCounterexample7` is a finite simple connected graph possessing a derivative
degree sequence that is not a zero-allowed parking function. -/
theorem daneel_theorem_counterexample :
    ∃ f ∈ derivativeDegreeSeqs daneelCounterexample7, ¬ IsZeroParkingFunction f := by
  refine ⟨derivativeDegreeSeq daneelCounterexample7 2, ?_, ?_⟩
  · rw [mem_derivativeDegreeSeqs_iff]
    exact ⟨6, by rw [daneelCounterexample7_degree_six], by rw [daneelCounterexample7_degree_six]⟩
  · rw [derivativeDegreeSeq_daneelCounterexample7_two]
    decide

/-! ### Sharp characterizations and sufficient conditions -/

/-- For a positive denominator `ℓ`, `derivativeDegreeSeq G ℓ` is a zero-allowed parking function
if and only if at least `j.1 + 1` vertices have degree at most `(j.1 + 1) * ℓ` for every
`j : Fin (Fintype.card V)`. -/
theorem derivativeDegreeSeq_isZeroParkingFunction_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsZeroParkingFunction (derivativeDegreeSeq G ℓ) ↔
      ∀ j : Fin (Fintype.card V),
        j.1 + 1 ≤ (Finset.univ.filter fun v : V ↦ G.degree v ≤ (j.1 + 1) * ℓ).card := by
  simp only [isZeroParkingFunction_iff, derivativeDegreeSeq_le_iff G hℓ]

/-- If `2 ≤ G.degree v₀` and every vertex has degree at most `2 * G.degree v₀`, then
`derivativeDegreeSeq G (G.degree v₀)` is a zero-allowed parking function. -/
theorem derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₀ : V} (hv₀ : 2 ≤ G.degree v₀) (hle : ∀ v, G.degree v ≤ 2 * G.degree v₀) :
    IsZeroParkingFunction (derivativeDegreeSeq G (G.degree v₀)) := by
  have hpos : 0 < G.degree v₀ := lt_of_lt_of_le (by omega) hv₀
  rw [derivativeDegreeSeq_isZeroParkingFunction_iff G hpos]
  intro j
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · rw [hj0, zero_add, one_mul]
    exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  · have heq :
        (Finset.univ.filter fun v : V ↦ G.degree v ≤ (j.1 + 1) * G.degree v₀) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hle v).trans (Nat.mul_le_mul_right _ (by omega))
    rw [heq, Finset.card_univ]
    exact j.isLt

/-- If every vertex has degree at most `2 * G.degree v₀` for all vertices `v₀` with
`2 ≤ G.degree v₀`, then every `f ∈ derivativeDegreeSeqs G` is a zero-allowed parking function. -/
theorem derivativeDegreeSeq_isZeroParkingFunction_of_mem_of_degree_le_two_mul
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : V → ℕ} (hf : f ∈ derivativeDegreeSeqs G)
    (hle : ∀ v₀, 2 ≤ G.degree v₀ → ∀ v, G.degree v ≤ 2 * G.degree v₀) :
    IsZeroParkingFunction f := by
  obtain ⟨v₀, hv₀, rfl⟩ := (mem_derivativeDegreeSeqs_iff G).mp hf
  exact derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul G hv₀ (hle v₀ hv₀)

/-- Every derivative degree sequence of a finite simple graph on at most `6` vertices is a
zero-allowed parking function. This small-order bound is sharp at `7` vertices by
`SimpleGraph.daneel_theorem_counterexample`. -/
theorem derivativeDegreeSeq_isZeroParkingFunction_of_card_le_six
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 6) {f : V → ℕ} (hf : f ∈ derivativeDegreeSeqs G) :
    IsZeroParkingFunction f := by
  obtain ⟨v₀, hv₀, rfl⟩ := (mem_derivativeDegreeSeqs_iff G).mp hf
  by_cases h3 : 3 ≤ G.degree v₀
  · refine derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul G hv₀ fun v ↦ ?_
    have hlt := G.degree_lt_card_verts v
    omega
  · have hdeg2 : G.degree v₀ = 2 := by omega
    by_cases hcard5 : Fintype.card V ≤ 5
    · refine derivativeDegreeSeq_isZeroParkingFunction_of_degree_le_two_mul G hv₀ fun v ↦ ?_
      have hlt := G.degree_lt_card_verts v
      omega
    · have hcard6 : Fintype.card V = 6 := by omega
      have hpos : 0 < G.degree v₀ := by omega
      rw [derivativeDegreeSeq_isZeroParkingFunction_iff G hpos]
      have hsub : (Finset.univ.filter fun v : V ↦ 4 < G.degree v) ⊆ G.neighborFinset v₀ := by
        intro v hv
        have hgt : 4 < G.degree v := (Finset.mem_filter.mp hv).2
        have hlt := G.degree_lt_card_verts v
        have huniv : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp (by omega)
        have hne : v ≠ v₀ := fun h ↦ by
          subst h
          omega
        exact (G.mem_neighborFinset v₀ v).mpr (huniv hne).symm
      have hgt_card : (Finset.univ.filter fun v : V ↦ 4 < G.degree v).card ≤ 2 := by
        refine (Finset.card_le_card hsub).trans ?_
        rw [G.card_neighborFinset_eq_degree, hdeg2]
      have hnot :
          (Finset.univ.filter fun v : V ↦ ¬ G.degree v ≤ 4) =
            Finset.univ.filter fun v : V ↦ 4 < G.degree v := by
        ext v
        simp [not_le]
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun v : V ↦ G.degree v ≤ 4)
      rw [Finset.card_univ, hnot, hcard6] at hsplit
      have h4 : 4 ≤ (Finset.univ.filter fun v : V ↦ G.degree v ≤ 4).card := by omega
      intro j
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [hj0, zero_add, one_mul]
        exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      · by_cases hj3 : j.1 ≤ 3
        · have hsub4 :
              (Finset.univ.filter fun v : V ↦ G.degree v ≤ 4) ⊆
                Finset.univ.filter fun v : V ↦ G.degree v ≤ (j.1 + 1) * G.degree v₀ := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rw [hdeg2]
            omega
          exact (show j.1 + 1 ≤ 4 by omega).trans (h4.trans (Finset.card_le_card hsub4))
        · have heq :
              (Finset.univ.filter fun v : V ↦ G.degree v ≤ (j.1 + 1) * G.degree v₀) =
                Finset.univ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hlt := G.degree_lt_card_verts v
            rw [hdeg2]
            omega
          rw [heq, Finset.card_univ]
          exact j.isLt

end SimpleGraph

end Papers.arxiv_1409_4163
