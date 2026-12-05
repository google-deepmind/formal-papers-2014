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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_1412_3685.BipartiteCount
public import Papers.arxiv_1412_3685.EdgeDeletion
public import Papers.arxiv_1412_3685.LonesumBijection
public import Papers.arxiv_1412_3685.Unimodality

/-!
# Lonesum Poly-Bernoulli Enumeration and Extremal Acyclic Orientation Conjectures

This module formalizes Brewbaker's theorem (Section 3.3, Theorem 3.4), the open conjectures of
Sections 3.4 and 5 (Conjecture 3.10, Conjecture 3.11, and the Hanging Curtains Conjecture), and
small-graph / sharpness verifications from Cameron, Glass, Rekvényi, and Schumacher, *"Acyclic
orientations and poly-Bernoulli numbers"* (`arXiv:1412.3685v3`), under standard Lean axioms:

1. **Negative-order poly-Bernoulli enumeration of lonesum matrices (Theorem 3.4)**:
   `card_isLonesum_eq_intPolyBernoulli`, `card_isLonesum_eq_intPolyBernoulli_symm`, and
   `card_isLonesum_fintype_eq_intPolyBernoulli` combine the acyclic-orientation bijection on
   complete bipartite graphs with Theorem 3.3 to identify the number of `n₁ × n₂` lonesum matrices
   with `Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁ = Bernoulli.intPolyBernoulli (-(n₁ : ℤ)) n₂`.
2. **Open extremal conjectures formalized as `Prop` predicates (Sections 3.4 and 5)**:
   - **Conjecture 3.10** (`CompleteRPartiteTuranMaxConjecture`): among all complete `r`-partite
     graphs on `n` vertices (`completeMultipartiteGraph`), the Turán graph `turanGraph n r`
     maximizes `acyclicOrientationCount` — with the `r = 2` case proved unconditionally in
     `completeRPartiteTuranMaxConjecture_two` via Theorem 3.6.
   - **Conjecture 3.11** (`JoinMonotoneAcyclicOrientationConjecture`): monotonicity of
     `acyclicOrientationCount` under `SimpleGraph.join`.
   - **Balanced bipartite maximization & Hanging Curtains Conjecture**
     (`BalancedBipartiteMaxAcyclicOrientationAt`,
     `BalancedBipartiteMaxAcyclicOrientationConjecture`, `maxAcyclicOrientationCount`,
     `HangingCurtainsConjecture`, `BalancedBipartiteSupSubEdgeMaxConjecture`).
3. **Unconditional base cases and sharpness witnesses**:
   - Proves `BalancedBipartiteMaxAcyclicOrientationAt` unconditionally for all edgeless parameters
     (`n₁ = 0` or `n₂ = 0`), all star parameters (`n₁ = 1` or `n₂ = 1`), and `(2, 2)` on four
     vertices and four edges, establishing the balanced conjecture for all pairs with `n₁ + n₂ ≤ 4`.
   - Verifies sharpness of the balance hypothesis `|n₁ - n₂| ≤ 1` at `(2, 4)` (`146 < 152` via
     `K_{3, 3} - e`) and witnesses the Table 2 separation on `n = 8, m = 15`
     (`a(K_{3, 5}) = 4718 < 5000 = a(K_{4, 4} - e)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

* Section 3.3 (*Lonesum matrices*), Theorem 3.4 (`main.tex:226–229`):
  `card_isLonesum_eq_intPolyBernoulli`, `card_isLonesum_eq_intPolyBernoulli_symm`,
  `card_isLonesum_fintype_eq_intPolyBernoulli`.
* Section 3.4, Conjecture 3.10 (`main.tex:324–326`) & Conjecture 3.11 (`main.tex:330–332`):
  `CompleteRPartiteTuranMaxConjecture`, `completeRPartiteTuranMaxConjecture_two`,
  `JoinMonotoneAcyclicOrientationConjecture`.
* Section 5 (*Computational Evidence*), Table 2 (`main.tex:743–758`), balanced-neighbor conjecture
  (`main.tex:765–767`), and Hanging Curtains Conjecture (`main.tex:796–800`):
  `BalancedBipartiteMaxAcyclicOrientationAt`, `BalancedBipartiteMaxAcyclicOrientationConjecture`,
  `maxAcyclicOrientationCount`, `HangingCurtainsConjecture`,
  `BalancedBipartiteSupSubEdgeMaxConjecture`,
  `balancedBipartiteMaxAcyclicOrientationConjecture_of_add_le_four`,
  `not_balancedBipartiteMaxAcyclicOrientationAt_two_four`,
  `acyclicOrientationCount_completeBipartiteGraph_three_five_lt_four_four_deleteEdge`.
-/

public section

open Function Polynomial SimpleGraph

namespace Papers.arxiv_1412_3685

/-! ### 1. Negative-order poly-Bernoulli enumeration of lonesum matrices (Theorem 3.4) -/

section LonesumPolyBernoulli

/-- **Theorem 3.4 (Brewbaker)**: the number of `n₁ × n₂` lonesum matrices equals Kaneko's
negative-order poly-Bernoulli number `Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁`. -/
theorem card_isLonesum_eq_intPolyBernoulli (n₁ n₂ : ℕ) :
    (Fintype.card {A : Matrix (Fin n₁) (Fin n₂) ℕ // A.IsLonesum} : ℚ) =
      Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁ := by
  rw [card_lonesum_fin_eq_acyclicOrientationCount,
    acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli]

/-- Symmetric negative-order poly-Bernoulli formula for the number of `n₁ × n₂` lonesum matrices:
`(Fintype.card {A : Matrix (Fin n₁) (Fin n₂) ℕ // A.IsLonesum} : ℚ) =
Bernoulli.intPolyBernoulli (-(n₁ : ℤ)) n₂`. -/
theorem card_isLonesum_eq_intPolyBernoulli_symm (n₁ n₂ : ℕ) :
    (Fintype.card {A : Matrix (Fin n₁) (Fin n₂) ℕ // A.IsLonesum} : ℚ) =
      Bernoulli.intPolyBernoulli (-(n₁ : ℤ)) n₂ := by
  rw [card_lonesum_fin_eq_acyclicOrientationCount,
    acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli_symm]

/-- On arbitrary finite index types `α` and `β`, the number of `α × β` lonesum matrices equals
`Bernoulli.intPolyBernoulli (-(Fintype.card β : ℤ)) (Fintype.card α)`. -/
theorem card_isLonesum_fintype_eq_intPolyBernoulli (α β : Type*) [Fintype α] [Fintype β] :
    (Fintype.card {A : Matrix α β ℕ // A.IsLonesum} : ℚ) =
      Bernoulli.intPolyBernoulli (-(Fintype.card β : ℤ)) (Fintype.card α) := by
  rw [card_lonesum_eq_acyclicOrientationCount_completeBipartiteGraph,
    (completeBipartiteGraphCongr (Fintype.equivFin α)
      (Fintype.equivFin β)).acyclicOrientationCount_eq,
    acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli]

end LonesumPolyBernoulli

/-! ### 2. Open conjectures from Sections 3.4 and 5 -/

section OpenConjectures

/-- **Conjecture 3.10 (`main.tex:324–326`)**: among all complete `r`-partite graphs on `n` vertices,
the Turán graph `turanGraph n r` maximizes `acyclicOrientationCount`. -/
@[expose] def CompleteRPartiteTuranMaxConjecture : Prop :=
  ∀ (r n : ℕ), 0 < r → ∀ (s : Fin r → ℕ), ∑ i, s i = n →
    (completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))).acyclicOrientationCount ≤
      (turanGraph n r).acyclicOrientationCount

/-- Unconditional verification of Conjecture 3.10 for `r = 2`, directly from Theorem 3.6. -/
theorem completeRPartiteTuranMaxConjecture_two (n : ℕ) (s : Fin 2 → ℕ) (hs : ∑ i, s i = n) :
    (completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (s i))).acyclicOrientationCount ≤
      (turanGraph n 2).acyclicOrientationCount := by
  have hadd : s 0 + s 1 = n := by simpa [Fin.sum_univ_two] using hs
  let φ : completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (s i)) ≃g
      completeBipartiteGraph (Fin (s 0)) (Fin (s 1)) :=
    { toFun
        | ⟨⟨0, _⟩, x⟩ => Sum.inl x
        | ⟨⟨1, _⟩, y⟩ => Sum.inr y
      invFun
        | Sum.inl x => ⟨⟨0, by decide⟩, x⟩
        | Sum.inr y => ⟨⟨1, by decide⟩, y⟩
      left_inv := by
        rintro ⟨⟨i, hi⟩, x⟩
        match i, hi, x with
        | 0, _, _ | 1, _, _ => rfl
      right_inv := by
        rintro (x | y) <;> rfl
      map_rel_iff' := by
        rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
        match i, hi, x, j, hj, y with
        | 0, _, _, 0, _, _ | 0, _, _, 1, _, _ | 1, _, _, 0, _, _ | 1, _, _, 1, _, _ =>
          simp [completeMultipartiteGraph] }
  rw [φ.acyclicOrientationCount_eq]
  exact acyclicOrientationCount_completeBipartiteGraph_le_turanGraph n (s 0) (s 1) hadd

/-- **Conjecture 3.11 (`main.tex:330–332`)**: speculative monotonicity of `acyclicOrientationCount`
under graph join `SimpleGraph.join`. -/
@[expose] def JoinMonotoneAcyclicOrientationConjecture : Prop :=
  ∀ {V₁ V₂ W : Type} [Finite V₁] [Finite V₂] [Finite W]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H : SimpleGraph W),
    G₁.acyclicOrientationCount ≤ G₂.acyclicOrientationCount →
      (G₁.join H).acyclicOrientationCount ≤ (G₂.join H).acyclicOrientationCount

/-- The maximum number $A_n(m)$ of acyclic orientations over all simple graphs on `Fin n` with `m`
edges (`0` when no such graph exists). -/
@[expose] noncomputable def maxAcyclicOrientationCount (n m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n),
    Nat.card G.edgeSet = m ∧ G.acyclicOrientationCount = k}

/-- **Hanging Curtains Conjecture (`main.tex:798–800`)**: for every `n` and every `1 ≤ r ≤ n`,
setting `m = Nat.card (turanGraph n r).edgeSet`, the Turán graph `turanGraph n r` realizes the
maximum `A_n(m)`, and whenever `1 ≤ m` and `m + 1 ≤ n.choose 2`, `A_n` is strictly concave at `m`:
`A_n(m + 1) - A_n(m) < A_n(m) - A_n(m - 1)`. -/
@[expose] def HangingCurtainsConjecture : Prop :=
  ∀ (n r : ℕ), 1 ≤ r → r ≤ n →
    let m := Nat.card (turanGraph n r).edgeSet
    (turanGraph n r).acyclicOrientationCount = maxAcyclicOrientationCount n m ∧
      (1 ≤ m → m + 1 ≤ n.choose 2 →
        (maxAcyclicOrientationCount n (m + 1) : ℤ) - (maxAcyclicOrientationCount n m : ℤ) <
          (maxAcyclicOrientationCount n m : ℤ) - (maxAcyclicOrientationCount n (m - 1) : ℤ))

/-- **Section 5 neighbor-maximality conjecture (`main.tex:765–767`)**: for equal-part complete
bipartite graphs `K_{n, n}`, both `K_{n, n} + e₁` (`n ≥ 2`) and `K_{n, n} - e` (`n ≥ 1`) maximize
`acyclicOrientationCount` among all graphs with the same numbers of vertices and edges. -/
@[expose] def BalancedBipartiteSupSubEdgeMaxConjecture : Prop :=
  (∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin (n + n))),
    Nat.card G.edgeSet = n * n + 1 →
      G.acyclicOrientationCount ≤
        (completeBipartiteGraph (Fin n) (Fin n) ⊔
          fromEdgeSet {s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩)}).acyclicOrientationCount) ∧
  (∀ (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin (n + n))),
    Nat.card G.edgeSet = n * n - 1 →
      G.acyclicOrientationCount ≤
        ((completeBipartiteGraph (Fin n) (Fin n)).deleteEdges
          {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)}).acyclicOrientationCount)

/-- Predicate asserting that `completeBipartiteGraph (Fin n₁) (Fin n₂)` maximizes the number of
acyclic orientations among all simple graphs on `n₁ + n₂` vertices with `n₁ * n₂` edges. -/
@[expose] def BalancedBipartiteMaxAcyclicOrientationAt (n₁ n₂ : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin (n₁ + n₂))), Nat.card G.edgeSet = n₁ * n₂ →
    G.acyclicOrientationCount ≤
      (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount

/-- Definitional unfolding of `BalancedBipartiteMaxAcyclicOrientationAt`. -/
lemma balancedBipartiteMaxAcyclicOrientationAt_def (n₁ n₂ : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ ↔
      ∀ (G : SimpleGraph (Fin (n₁ + n₂))), Nat.card G.edgeSet = n₁ * n₂ →
        G.acyclicOrientationCount ≤
          (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount :=
  Iff.rfl

@[simp, grind =]
theorem balancedBipartiteMaxAcyclicOrientationAt_iff {n₁ n₂ : ℕ} :
    BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ ↔
      ∀ (G : SimpleGraph (Fin (n₁ + n₂))), Nat.card G.edgeSet = n₁ * n₂ →
        G.acyclicOrientationCount ≤
          (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount :=
  Iff.rfl

/-- Bipartite Turán slice of the Hanging Curtains Conjecture: for all `n₁, n₂ : ℕ` with
`|(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1`, `completeBipartiteGraph (Fin n₁) (Fin n₂)` maximizes
`acyclicOrientationCount` over all simple graphs with `n₁ + n₂` vertices and `n₁ * n₂` edges. -/
@[expose] def BalancedBipartiteMaxAcyclicOrientationConjecture : Prop :=
  ∀ n₁ n₂ : ℕ, |(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1 → BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂

/-- Definitional unfolding of `BalancedBipartiteMaxAcyclicOrientationConjecture`. -/
lemma balancedBipartiteMaxAcyclicOrientationConjecture_def :
    BalancedBipartiteMaxAcyclicOrientationConjecture ↔
      ∀ n₁ n₂ : ℕ, |(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1 → BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ :=
  Iff.rfl

@[simp, grind =]
theorem balancedBipartiteMaxAcyclicOrientationConjecture_iff :
    BalancedBipartiteMaxAcyclicOrientationConjecture ↔
      ∀ n₁ n₂ : ℕ, |(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1 → BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ :=
  Iff.rfl

private lemma completeBipartiteGraph_acyclicOrientationCount_comm (n₁ n₂ : ℕ) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount =
      (completeBipartiteGraph (Fin n₂) (Fin n₁)).acyclicOrientationCount := by
  let φ : completeBipartiteGraph (Fin n₁) (Fin n₂) ≃g
      completeBipartiteGraph (Fin n₂) (Fin n₁) :=
    { toEquiv := Equiv.sumComm (Fin n₁) (Fin n₂)
      map_rel_iff' := by rintro (a | b) (a' | b') <;> simp [or_comm] }
  exact φ.acyclicOrientationCount_eq

private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma balancedBipartiteMaxAcyclicOrientationAt_of_symm {n₁ n₂ : ℕ}
    (h : BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂) :
    BalancedBipartiteMaxAcyclicOrientationAt n₂ n₁ := by
  rw [balancedBipartiteMaxAcyclicOrientationAt_def] at h ⊢
  intro G hG
  let e : Fin (n₂ + n₁) ≃ Fin (n₁ + n₂) := finCongr (Nat.add_comm n₂ n₁)
  let φ : G ≃g G.map e := Iso.map e G
  have hcard : Nat.card (G.map e).edgeSet = n₁ * n₂ := by
    rw [← Nat.card_congr φ.mapEdgeSet, hG, Nat.mul_comm]
  rw [φ.acyclicOrientationCount_eq, ← completeBipartiteGraph_acyclicOrientationCount_comm n₁ n₂]
  exact h (G.map e) hcard

/-- Part-swap symmetry of `BalancedBipartiteMaxAcyclicOrientationAt`. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_symm (n₁ n₂ : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ ↔
      BalancedBipartiteMaxAcyclicOrientationAt n₂ n₁ :=
  ⟨balancedBipartiteMaxAcyclicOrientationAt_of_symm,
    balancedBipartiteMaxAcyclicOrientationAt_of_symm⟩

/-- Elimination of `BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂` to any finite vertex type `V`
with `Fintype.card V = n₁ + n₂` and `G.edgeFinset.card = n₁ * n₂`. -/
theorem BalancedBipartiteMaxAcyclicOrientationAt.le_of_fintype {V : Type*} [Fintype V]
    {n₁ n₂ : ℕ} (h : BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hv : Fintype.card V = n₁ + n₂) (he : G.edgeFinset.card = n₁ * n₂) :
    G.acyclicOrientationCount ≤
      (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount := by
  rw [balancedBipartiteMaxAcyclicOrientationAt_def] at h
  have e : V ≃ Fin (n₁ + n₂) := Fintype.equivOfCardEq (by simpa [Fintype.card_fin] using hv)
  let φ : G ≃g G.map e := Iso.map e G
  have hcard : Nat.card (G.map e).edgeSet = n₁ * n₂ := by
    rw [← Nat.card_congr φ.mapEdgeSet, natCard_edgeSet_eq_card_edgeFinset, he]
  rw [φ.acyclicOrientationCount_eq]
  exact h (G.map e) hcard

/-- Universe-polymorphic equivalence characterizing `BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂`
by maximization over all finite graphs `(V : Type u)` with `Fintype.card V = n₁ + n₂` and
`G.edgeFinset.card = n₁ * n₂`. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_iff_forall_fintype.{u} (n₁ n₂ : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n₁ + n₂ → G.edgeFinset.card = n₁ * n₂ →
          G.acyclicOrientationCount ≤
            (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount := by
  refine ⟨fun h V _ G _ hv he ↦ h.le_of_fintype G hv he, fun hall ↦ ?_⟩
  rw [balancedBipartiteMaxAcyclicOrientationAt_def]
  intro G hG
  let e : Fin (n₁ + n₂) ≃ ULift.{u} (Fin (n₁ + n₂)) := Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{u} (Fin (n₁ + n₂))) := G.map e
  let φ : G ≃g G' := Iso.map e G
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hv : Fintype.card (ULift.{u} (Fin (n₁ + n₂))) = n₁ + n₂ := by
    rw [Fintype.card_ulift, Fintype.card_fin]
  have he : G'.edgeFinset.card = n₁ * n₂ := by
    rw [← natCard_edgeSet_eq_card_edgeFinset, ← Nat.card_congr φ.mapEdgeSet, hG]
  rw [φ.acyclicOrientationCount_eq]
  exact hall (ULift.{u} (Fin (n₁ + n₂))) G' hv he

end OpenConjectures

/-! ### 3. Unconditional base cases under standard Lean axioms -/

section BaseCases

/-- When the left part is empty (`Fin 0`), `completeBipartiteGraph (Fin 0) (Fin n)` is edgeless and
has `1` acyclic orientation. -/
@[grind =]
theorem acyclicOrientationCount_completeBipartiteGraph_zero_left (n : ℕ) :
    (completeBipartiteGraph (Fin 0) (Fin n)).acyclicOrientationCount = 1 := by
  have hbot : completeBipartiteGraph (Fin 0) (Fin n) = ⊥ := by
    ext u v
    rcases u with a | _ <;> [exact Fin.elim0 a; rcases v with a | _ <;> [exact Fin.elim0 a; simp]]
  rw [hbot, acyclicOrientationCount_bot]

/-- When the right part is empty (`Fin 0`), `completeBipartiteGraph (Fin n) (Fin 0)` is edgeless
and has `1` acyclic orientation. -/
@[grind =]
theorem acyclicOrientationCount_completeBipartiteGraph_zero_right (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin 0)).acyclicOrientationCount = 1 := by
  rw [completeBipartiteGraph_acyclicOrientationCount_comm,
    acyclicOrientationCount_completeBipartiteGraph_zero_left]

/-- Unconditional maximization at `(0, n)`: every `n`-vertex simple graph with `0` edges is `⊥` and
has `1 = a(K_{0, n})` acyclic orientation. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_zero_left (n : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt 0 n := by
  rw [balancedBipartiteMaxAcyclicOrientationAt_def]
  intro G hG
  have h0 : Nat.card G.edgeSet = 0 := by simpa using hG
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hemp : IsEmpty G.edgeSet :=
    Fintype.card_eq_zero_iff.mp (Nat.card_eq_fintype_card.symm.trans h0)
  have hbot : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    exact fun huv ↦ hemp.false ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  rw [hbot, acyclicOrientationCount_bot, acyclicOrientationCount_completeBipartiteGraph_zero_left]

/-- Unconditional maximization at `(n, 0)`. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_zero_right (n : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt n 0 :=
  (balancedBipartiteMaxAcyclicOrientationAt_symm 0 n).mp
    (balancedBipartiteMaxAcyclicOrientationAt_zero_left n)

/-- Unconditional maximization at `(1, n)` for every `n : ℕ`: any simple graph with `n` edges has
at most `2 ^ n = a(K_{1, n})` acyclic orientations. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_one_left (n : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt 1 n := by
  rw [balancedBipartiteMaxAcyclicOrientationAt_def]
  intro G hG
  rw [acyclicOrientationCount_completeBipartiteGraph_one_left]
  exact G.acyclicOrientationCount_le_two_pow_natCard_edgeSet.trans_eq (by rw [hG, Nat.one_mul])

/-- Unconditional maximization at `(n, 1)` for every `n : ℕ`. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_one_right (n : ℕ) :
    BalancedBipartiteMaxAcyclicOrientationAt n 1 :=
  (balancedBipartiteMaxAcyclicOrientationAt_symm 1 n).mp
    (balancedBipartiteMaxAcyclicOrientationAt_one_left n)

/-- Removing an isolated vertex `w` from a finite simple graph preserves `acyclicOrientationCount`
(via `P_H(X) = X * P_{H - w}(X)` and Stanley's theorem). -/
private lemma acyclicOrientationCount_eq_induce_compl_of_isolated {V : Type*} [Finite V]
    {H : SimpleGraph V} {w : V} (hw : ∀ x : V, ¬ H.Adj w x) :
    H.acyclicOrientationCount = (H.induce {x : V | x ≠ w}).acyclicOrientationCount := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let S : Set V := {x : V | x ≠ w}
  have hpoly : H.chromaticPolynomial = X * (H.induce S).chromaticPolynomial := by
    symm
    refine eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
    let eqv : H.Coloring (Fin k) ≃ Fin k × (H.induce S).Coloring (Fin k) :=
      { toFun := fun C ↦ (C w, C.comp (Embedding.induce S).toHom)
        invFun := fun ⟨c, C'⟩ ↦ Coloring.mk (fun x ↦ if hx : x = w then c else C' ⟨x, hx⟩)
          fun {x y} hxy ↦ by
            have hxw : x ≠ w := fun h ↦ hw y (h ▸ hxy)
            have hyw : y ≠ w := fun h ↦ hw x (h ▸ hxy.symm)
            simp only [hxw, hyw, ↓reduceDIte]
            exact C'.valid hxy
        left_inv := fun C ↦ DFunLike.ext _ _ fun x ↦ by
          change (if hx : x = w then C w else C x) = C x
          split_ifs with hx <;> [exact congrArg C hx.symm; rfl]
        right_inv := fun ⟨c, C'⟩ ↦ Prod.ext
          (by change (if h : w = w then c else C' ⟨w, h⟩) = c; simp)
          (DFunLike.ext _ _ fun ⟨x, hx⟩ ↦ by
            have hxw : x ≠ w := hx
            change (if h : x = w then c else C' ⟨x, h⟩) = C' ⟨x, hx⟩
            simp [hxw]) }
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      ← eval_chromaticPolynomial_natCast, eval_mul, eval_X]
  have hcard : Nat.card V = Nat.card S + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      show Fintype.card S = Fintype.card {x : V // x ≠ w} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    omega
  apply Nat.cast_injective (R := ℤ)
  rw [acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard,
    acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one_natCard, hpoly, hcard, pow_succ,
    eval_mul, eval_X]
  ring

/-- On `Fin 4`, if two distinct non-edges of `G` are vertex-disjoint and all other pairs are
adjacent, then `G` is isomorphic to `completeBipartiteGraph (Fin 2) (Fin 2)`. -/
private noncomputable def finFourDisjointMissingIso {G : SimpleGraph (Fin 4)}
    {u₁ v₁ u₂ v₂ : Fin 4} (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂)
    (hdisj : Disjoint ({u₁, v₁} : Finset (Fin 4)) {u₂, v₂})
    (hG_iff : ∀ x y : Fin 4, x ≠ y →
      (¬ G.Adj x y ↔ s(x, y) = s(u₁, v₁) ∨ s(x, y) = s(u₂, v₂))) :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g G := by
  let f : Fin 2 ⊕ Fin 2 → Fin 4 :=
    Sum.elim (fun i ↦ if i = 0 then u₁ else v₁) (fun j ↦ if j = 0 then u₂ else v₂)
  have hmemL (i : Fin 2) : f (Sum.inl i) ∈ ({u₁, v₁} : Finset (Fin 4)) := by
    fin_cases i <;> simp [f]
  have hmemR (j : Fin 2) : f (Sum.inr j) ∈ ({u₂, v₂} : Finset (Fin 4)) := by
    fin_cases j <;> simp [f]
  have hinj : Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [f]
    · exact False.elim (Finset.disjoint_left.mp hdisj (hmemL i₁) (heq ▸ hmemR j₂))
    · exact False.elim (Finset.disjoint_left.mp hdisj (heq ▸ hmemL i₂) (hmemR j₁))
    · fin_cases j₁ <;> fin_cases j₂ <;> simp_all [f]
  have hcross (i : Fin 2) (j : Fin 2) : G.Adj (f (Sum.inl i)) (f (Sum.inr j)) := by
    have hne : f (Sum.inl i) ≠ f (Sum.inr j) := hinj.ne (by simp)
    by_contra hnot
    rcases (hG_iff _ _ hne).mp hnot with hp | hp
    · have hR_in : f (Sum.inr j) ∈ ({u₁, v₁} : Finset (Fin 4)) := by
        rcases Sym2.eq_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      exact Finset.disjoint_left.mp hdisj hR_in (hmemR j)
    · have hL_in : f (Sum.inl i) ∈ ({u₂, v₂} : Finset (Fin 4)) := by
        rcases Sym2.eq_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      exact Finset.disjoint_left.mp hdisj (hmemL i) hL_in
  have hbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  refine ({ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {p q} ↦ ?_ } :
      completeBipartiteGraph (Fin 2) (Fin 2) ≃g G)
  change G.Adj (f p) (f q) ↔ (completeBipartiteGraph (Fin 2) (Fin 2)).Adj p q
  rcases p with i₁ | j₁ <;> rcases q with i₂ | j₂
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
      and_false, false_and, or_self, iff_false]
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [f]
    exacts [G.loopless.irrefl _, (hG_iff u₁ v₁ hne₁).mpr (.inl rfl),
      (hG_iff v₁ u₁ hne₁.symm).mpr (.inl Sym2.eq_swap), G.loopless.irrefl _]
  · exact iff_of_true (hcross i₁ j₂) (by simp)
  · exact iff_of_true (hcross i₂ j₁).symm (by simp)
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
      false_and, and_false, or_self, iff_false]
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [f]
    exacts [G.loopless.irrefl _, (hG_iff u₂ v₂ hne₂).mpr (.inr rfl),
      (hG_iff v₂ u₂ hne₂.symm).mpr (.inr Sym2.eq_swap), G.loopless.irrefl _]

/-- On `Fin 4`, if two distinct non-edges of `G` share a vertex `w`, then `G` is the paw graph (`K₃`
with a pendant edge at `w`) and has `12` acyclic orientations. -/
private lemma finFourSharedMissing_acyclicOrientationCount {G : SimpleGraph (Fin 4)}
    {w a b : Fin 4} (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (hG_iff : ∀ x y : Fin 4, x ≠ y →
      (¬ G.Adj x y ↔ s(x, y) = s(w, a) ∨ s(x, y) = s(w, b))) :
    G.acyclicOrientationCount = 12 := by
  let S : Finset (Fin 4) := {w, a, b}
  have hS_lt : S.card < (Finset.univ : Finset (Fin 4)).card := by
    have hle : S.card ≤ 3 :=
      (Finset.card_insert_le w {a, b}).trans (Nat.add_le_add_right Finset.card_le_two 1)
    rw [Finset.card_fin]; omega
  obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
  have hcw : c ≠ w := hc_not.1
  have hca : c ≠ a := hc_not.2.1
  have hcb : c ≠ b := hc_not.2.2
  have hwc_adj : G.Adj w c := by
    by_contra hnot
    rcases (hG_iff w c hcw.symm).mp hnot with hp | hp <;>
      rcases Sym2.eq_iff.mp hp with ⟨_, h⟩ | ⟨h₁, _⟩
    exacts [hca h, hwa h₁, hcb h, hwb h₁]
  have hadj_of_ne_w : ∀ {x y : Fin 4}, x ≠ y → x ≠ w → y ≠ w → G.Adj x y := by
    intro x y hxy hxw hyw
    by_contra hnot
    rcases (hG_iff x y hxy).mp hnot with hp | hp <;>
      rcases Sym2.eq_iff.mp hp with ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact hxw h | exact hyw h
  have huniv : ({w, a, b, c} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hwa, hwb, hcw.symm]),
      Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]; rfl
  have hiso_w : ∀ x : Fin 4, ¬ (G.deleteEdges {s(w, c)}).Adj w x := by
    intro x hadj
    obtain ⟨hwx, hne_wc⟩ := deleteEdges_adj.mp hadj
    have hmem : x ∈ ({w, a, b, c} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hxw_eq | hxa | hxb | hxc
    · exact hwx.ne hxw_eq.symm
    · exact ((hG_iff w a hwa).mpr (.inl rfl)) (hxa ▸ hwx)
    · exact ((hG_iff w b hwb).mpr (.inr rfl)) (hxb ▸ hwx)
    · exact hne_wc (hxc ▸ rfl)
  have hind_top : (G.deleteEdges {s(w, c)}).induce {x : Fin 4 | x ≠ w} = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, top_adj]
    refine ⟨fun h heq ↦ h.ne (congrArg Subtype.val heq), fun hxy ↦
      deleteEdges_adj.mpr ⟨hadj_of_ne_w (Subtype.coe_ne_coe.mpr hxy) hx hy, fun hp ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp hp with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hx h; exact hy h]
  have hcard_compl : Nat.card {x : Fin 4 | x ≠ w} = 3 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card {x : Fin 4 | x ≠ w} =
        Fintype.card {x : Fin 4 // x ≠ w} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hdel : (G.deleteEdges {s(w, c)}).acyclicOrientationCount = 6 := by
    rw [acyclicOrientationCount_eq_induce_compl_of_isolated hiso_w, hind_top,
      acyclicOrientationCount_top_natCard, hcard_compl]; rfl
  have hcon_top : G.contractEdge s(w, c) = ⊤ := by
    let π := contractProj s(w, c)
    have hrep : ∀ q : Quotient (edgeSetoid s(w, c)), ∃ x : Fin 4, x ≠ w ∧ π x = q := fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      by_cases hxw : x = w
      · subst hxw
        exact ⟨c, hcw, contractProj_eq_iff.mpr (.inr Sym2.eq_swap)⟩
      · exact ⟨x, hxw, rfl⟩
    ext q₁ q₂
    simp only [contractEdge_adj_iff, top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    obtain ⟨x₁, hx₁, rfl⟩ := hrep q₁
    obtain ⟨x₂, hx₂, rfl⟩ := hrep q₂
    exact ⟨x₁, x₂, hadj_of_ne_w (fun h ↦ hne (congrArg π h)) hx₁ hx₂, rfl, rfl⟩
  have hcon_card : Nat.card (Quotient (edgeSetoid s(w, c))) = 3 := by
    have h := hwc_adj.natCard_quotient_edgeSetoid_add_one
    rw [Nat.card_fin] at h; omega
  rw [hwc_adj.acyclicOrientationCount_eq_deleteEdges_add_contractEdge, hdel, hcon_top,
    acyclicOrientationCount_top_natCard, hcon_card]; rfl

/-- Unconditional maximization at `(2, 2)`: every simple graph on `4` vertices with `4` edges has at
most `14 = a(K_{2, 2})` acyclic orientations. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_two_two :
    BalancedBipartiteMaxAcyclicOrientationAt 2 2 := by
  rw [balancedBipartiteMaxAcyclicOrientationAt_def]
  intro G hG
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel Gᶜ.Adj := Classical.decRel Gᶜ.Adj
  have hG_card : G.edgeFinset.card = 4 := by rw [← natCard_edgeSet_eq_card_edgeFinset, hG]
  have htop_card : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
    ext e; induction e with | h x y =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      by_cases h : G.Adj x y <;> [exact iff_of_true (.inl h) h.ne; simp [h]]
  have hdisj_ec : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂; induction e with | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he₁ he₂
      exact (compl_adj G x y).mp he₂ |>.2 he₁
  have hcompl_card : Gᶜ.edgeFinset.card = 2 := by
    have h := Finset.card_union_of_disjoint hdisj_ec
    rw [hunion, htop_card, hG_card] at h; omega
  obtain ⟨e₁, e₂, he_ne, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl_card
  have he₁_mem : e₁ ∈ Gᶜ.edgeFinset := by rw [hcompl_eq]; simp
  have he₂_mem : e₂ ∈ Gᶜ.edgeFinset := by rw [hcompl_eq]; simp
  induction e₁ with | h u₁ v₁ =>
  induction e₂ with | h u₂ v₂ =>
  have hne₁ : u₁ ≠ v₁ := ((compl_adj G u₁ v₁).mp (Gᶜ.mem_edgeFinset.mp he₁_mem)).1
  have hne₂ : u₂ ≠ v₂ := ((compl_adj G u₂ v₂).mp (Gᶜ.mem_edgeFinset.mp he₂_mem)).1
  have hG_iff : ∀ x y : Fin 4, x ≠ y →
      (¬ G.Adj x y ↔ s(x, y) = s(u₁, v₁) ∨ s(x, y) = s(u₂, v₂)) := fun x y hxy ↦ by
    rw [show (¬ G.Adj x y ↔ s(x, y) ∈ Gᶜ.edgeFinset) by
      rw [mem_edgeFinset, mem_edgeSet, compl_adj, and_iff_right hxy],
      hcompl_eq, Finset.mem_insert, Finset.mem_singleton]
  by_cases hdisj : Disjoint ({u₁, v₁} : Finset (Fin 4)) {u₂, v₂}
  · rw [← (finFourDisjointMissingIso hne₁ hne₂ hdisj hG_iff).acyclicOrientationCount_eq]
  · obtain ⟨w, hw₁, hw₂⟩ := Finset.not_disjoint_iff.mp hdisj
    let a : Fin 4 := if w = u₁ then v₁ else u₁
    let b : Fin 4 := if w = u₂ then v₂ else u₂
    have hs₁ : s(w, a) = s(u₁, v₁) := by
      rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
      · simp [a]
      · have hwv₁ := Finset.mem_singleton.mp hw₁'
        subst hwv₁
        simp [a, hne₁.symm, Sym2.eq_swap]
    have hs₂ : s(w, b) = s(u₂, v₂) := by
      rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
      · simp [b]
      · have hwv₂ := Finset.mem_singleton.mp hw₂'
        subst hwv₂
        simp [b, hne₂.symm, Sym2.eq_swap]
    have hwa : w ≠ a := by
      have hd : ¬ (s(w, a)).IsDiag := by rw [hs₁, Sym2.mk_isDiag_iff]; exact hne₁
      rwa [Sym2.mk_isDiag_iff] at hd
    have hwb : w ≠ b := by
      have hd : ¬ (s(w, b)).IsDiag := by rw [hs₂, Sym2.mk_isDiag_iff]; exact hne₂
      rwa [Sym2.mk_isDiag_iff] at hd
    have hab : a ≠ b := fun h ↦ he_ne (by rw [← hs₁, ← hs₂, h])
    rw [finFourSharedMissing_acyclicOrientationCount hwa hwb hab
        (fun x y hxy ↦ by rw [hG_iff x y hxy, hs₁, hs₂]),
      acyclicOrientationCount_completeBipartiteGraph_fin2]
    omega

/-- Unconditional verification of `BalancedBipartiteMaxAcyclicOrientationAt` for all pairs
`(n₁, n₂)` with `n₁ + n₂ ≤ 4`. -/
theorem balancedBipartiteMaxAcyclicOrientationAt_of_add_le_four {n₁ n₂ : ℕ} (hle : n₁ + n₂ ≤ 4) :
    BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ := by
  rcases n₁ with _ | _ | n₁'
  · exact balancedBipartiteMaxAcyclicOrientationAt_zero_left n₂
  · exact balancedBipartiteMaxAcyclicOrientationAt_one_left n₂
  · rcases n₂ with _ | _ | n₂'
    · exact balancedBipartiteMaxAcyclicOrientationAt_zero_right (n₁' + 2)
    · exact balancedBipartiteMaxAcyclicOrientationAt_one_right (n₁' + 2)
    · obtain ⟨rfl, rfl⟩ : n₁' = 0 ∧ n₂' = 0 := by omega
      exact balancedBipartiteMaxAcyclicOrientationAt_two_two

/-- Unconditional verification of the balanced complete bipartite maximization conjecture across all
balanced pairs `(n₁, n₂)` on at most `4` vertices (`|(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1` and
`n₁ + n₂ ≤ 4`). -/
theorem balancedBipartiteMaxAcyclicOrientationConjecture_of_add_le_four :
    ∀ n₁ n₂ : ℕ, |(n₁ : ℤ) - (n₂ : ℤ)| ≤ 1 → n₁ + n₂ ≤ 4 →
      BalancedBipartiteMaxAcyclicOrientationAt n₁ n₂ :=
  fun _ _ _ hle ↦ balancedBipartiteMaxAcyclicOrientationAt_of_add_le_four hle

end BaseCases

/-! ### 4. Sharpness of `|n₁ - n₂| ≤ 1` and Table 2 separation witnesses -/

section SharpnessWitnesses

/-- Universal-apex cone over a simple graph `Q : SimpleGraph W`, adjoining `none : Option W`
adjacent to every `some w`. -/
private def apexCone {W : Type*} (Q : SimpleGraph W) : SimpleGraph (Option W) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => Q.Adj u v
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Adjoining a universal apex vertex multiplies the chromatic polynomial by `X` after shifting the
variable by `-1`: `(apexCone Q).chromaticPolynomial = X * Q.chromaticPolynomial.comp (X - 1)`. -/
private lemma chromaticPolynomial_apexCone {W : Type*} [Finite W] (Q : SimpleGraph W) :
    (apexCone Q).chromaticPolynomial = X * Q.chromaticPolynomial.comp (X - 1) := by
  let _ : Fintype W := Fintype.ofFinite W
  symm
  refine eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rcases k with _ | k
  · have : IsEmpty ((apexCone Q).Coloring (Fin 0)) := ⟨fun C ↦ IsEmpty.false (C none)⟩
    simp
  · let fibEquiv : (apexCone Q).Coloring (Fin (k + 1)) ≃
        Σ c : Fin (k + 1), Q.Coloring {x : Fin (k + 1) // x ≠ c} :=
      { toFun := fun C ↦
          ⟨C none, Coloring.mk (fun w ↦ ⟨C (some w), C.valid (by trivial)⟩)
            fun {u v} huv h ↦
              C.valid (show (apexCone Q).Adj (some u) (some v) from huv) (congrArg Subtype.val h)⟩
        invFun := fun ⟨c, C'⟩ ↦
          Coloring.mk (Option.elim' c fun w ↦ (C' w).1) fun {x y} hxy ↦ by
            cases x with
            | none => cases y with | none => exact hxy.elim | some w => exact (C' w).2.symm
            | some u =>
              cases y with
              | none => exact (C' u).2
              | some v => exact fun h ↦ C'.valid hxy (Subtype.ext h)
        left_inv := fun C ↦ DFunLike.ext _ _ fun x ↦ by cases x <;> rfl
        right_inv := fun ⟨c, C'⟩ ↦ Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦ rfl)) }
    have hcard_fiber (c : Fin (k + 1)) :
        Fintype.card (Q.Coloring {x : Fin (k + 1) // x ≠ c}) =
          Fintype.card (Q.Coloring (Fin k)) := by
      let ec : {x : Fin (k + 1) // x ≠ c} ≃ Fin k := Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
          Fintype.card_fin]; omega)
      exact Fintype.card_congr
        { toFun := fun C' ↦ Coloring.mk (fun w ↦ ec (C' w)) fun huv ↦ ec.injective.ne (C'.valid huv)
          invFun := fun C' ↦
            Coloring.mk (fun w ↦ ec.symm (C' w)) fun huv ↦ ec.symm.injective.ne (C'.valid huv)
          left_inv := fun C' ↦ DFunLike.ext _ _ fun w ↦ ec.symm_apply_apply (C' w)
          right_inv := fun C' ↦ DFunLike.ext _ _ fun w ↦ ec.apply_symm_apply (C' w) }
    have hcard : Fintype.card ((apexCone Q).Coloring (Fin (k + 1))) =
        (k + 1) * Fintype.card (Q.Coloring (Fin k)) := by
      rw [Fintype.card_congr fibEquiv, Fintype.card_sigma]
      simp_rw [hcard_fiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard, Nat.cast_mul, ← eval_chromaticPolynomial_natCast Q k]
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]

/-- Adding the intra-part edge `s(Sum.inl 0, Sum.inl 1)` to `completeBipartiteGraph (Fin 2) (Fin 2)`
produces a graph isomorphic to `apexCone (completeBipartiteGraph (Fin 1) (Fin 2))`. -/
private def completeBipartiteTwoTwoSupEdgeIsoApexCone :
    (completeBipartiteGraph (Fin 2) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl 0, Sum.inl 1)}) ≃g
      apexCone (completeBipartiteGraph (Fin 1) (Fin 2)) := by
  let f : Option (Fin 1 ⊕ Fin 2) → Fin 2 ⊕ Fin 2 :=
    Option.elim' (Sum.inl 0) (Sum.elim (fun _ ↦ Sum.inl 1) Sum.inr)
  let g : Fin 2 ⊕ Fin 2 → Option (Fin 1 ⊕ Fin 2) :=
    Sum.elim (fun a ↦ if a = 0 then none else some (Sum.inl 0)) (fun b ↦ some (Sum.inr b))
  have hfg : LeftInverse g f := by
    rintro (_ | (a | b)) <;> [simp [f, g]; (fin_cases a; simp [f, g]); simp [f, g]]
  have hgf : RightInverse g f := by
    rintro (a | b) <;> [(fin_cases a <;> simp [f, g]); simp [f, g]]
  refine ({ toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_rel_iff' := ?_ } :
      apexCone (completeBipartiteGraph (Fin 1) (Fin 2)) ≃g _).symm
  rintro (_ | (a₁ | b₁)) (_ | (a₂ | b₂))
  · simp [f, apexCone]
  · simp [f, apexCone]
  · simp [f, apexCone]
  · simp [f, apexCone]
  · fin_cases a₁; fin_cases a₂; simp [f, apexCone]
  · simp [f, apexCone]
  · simp [f, apexCone]
  · simp [f, apexCone]
  · by_cases hb : b₁ = b₂ <;> simp [f, apexCone, hb]

/-- Explicit chromatic polynomial of `completeBipartiteGraph (Fin 2) (Fin 2)` ($C_4$):
$P_{K_{2, 2}}(X) = X (X - 1) (X^2 - 3X + 3)$. -/
theorem chromaticPolynomial_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).chromaticPolynomial =
      X * (X - 1) * (X ^ 2 - 3 * X + 3) := by
  have hne : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1 := by decide
  have hnot : ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 0) (Sum.inl 1) := by simp
  have hrec := chromaticPolynomial_sup_fromEdgeSet_singleton hne hnot
  have htree : (completeBipartiteGraph (Fin 1) (Fin 2)).chromaticPolynomial = X * (X - 1) ^ 2 := by
    rw [(isTree_completeBipartiteGraph_one_left 2).chromaticPolynomial_eq, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hsup : (completeBipartiteGraph (Fin 2) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl 0, Sum.inl 1)}).chromaticPolynomial =
        X * ((X - 1) * (X - 1 - 1) ^ 2) := by
    rw [completeBipartiteTwoTwoSupEdgeIsoApexCone.chromaticPolynomial_eq,
      chromaticPolynomial_apexCone, htree, mul_comp, pow_comp, sub_comp, X_comp, one_comp]
  have hcon : ((completeBipartiteGraph (Fin 2) (Fin 2)).contractEdge
      s(Sum.inl 0, Sum.inl 1)).chromaticPolynomial = X * (X - 1) ^ 2 := by
    rw [(completeBipartiteGraphContractInlFinIso 2 2 (by decide)
      (by decide : (0 : Fin 2) ≠ 1)).chromaticPolynomial_eq, htree]
  rw [hsup, hcon] at hrec
  linear_combination -hrec

/-- Contracting `s(Sum.inl 0, Sum.inr 0)` in `completeBipartiteGraph (Fin 3) (Fin 3)` yields a
graph canonically isomorphic to `apexCone (completeBipartiteGraph (Fin 2) (Fin 2))`. -/
private def completeBipartiteThreeThreeContractEdgeIsoApexCone :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).contractEdge
      s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3))) ≃g
      apexCone (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  let e : Sym2 (Fin 3 ⊕ Fin 3) := s(Sum.inl 0, Sum.inr 0)
  let emb : Option (Fin 2 ⊕ Fin 2) → Quotient (edgeSetoid e) :=
    Option.elim' (contractProj e (Sum.inl 0))
      (Sum.elim (fun i ↦ contractProj e (Sum.inl i.succ))
        (fun j ↦ contractProj e (Sum.inr j.succ)))
  let rawInv : Fin 3 ⊕ Fin 3 → Option (Fin 2 ⊕ Fin 2) :=
    Sum.elim (Fin.cases none fun i ↦ some (Sum.inl i))
      (Fin.cases none fun j ↦ some (Sum.inr j))
  let inv : Quotient (edgeSetoid e) → Option (Fin 2 ⊕ Fin 2) :=
    Quotient.lift rawInv fun x y hxy ↦ by
      rcases hxy with rfl | hp
      · rfl
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hleft : LeftInverse inv emb := by rintro (_ | (i | j)) <;> rfl
  have hright : RightInverse inv emb := fun q ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    rcases u with a | b
    · exact Fin.cases rfl (fun _ ↦ rfl) a
    · exact Fin.cases (contractProj_eq_iff.mpr (.inr rfl)) (fun _ ↦ rfl) b
  have hraw_some_inl (i : Fin 2) {x : Fin 3 ⊕ Fin 3} (hx : rawInv x = some (Sum.inl i)) :
      x = Sum.inl i.succ := by
    rcases x with a | b <;> [cases a using Fin.cases <;> simp_all [rawInv];
      cases b using Fin.cases <;> simp_all [rawInv]]
  have hraw_some_inr (j : Fin 2) {x : Fin 3 ⊕ Fin 3} (hx : rawInv x = some (Sum.inr j)) :
      x = Sum.inr j.succ := by
    rcases x with a | b <;> [cases a using Fin.cases <;> simp_all [rawInv];
      cases b using Fin.cases <;> simp_all [rawInv]]
  refine ({ toFun := emb, invFun := inv, left_inv := hleft, right_inv := hright,
            map_rel_iff' := fun {p q} ↦ ?_ } :
      apexCone (completeBipartiteGraph (Fin 2) (Fin 2)) ≃g _).symm
  change ((completeBipartiteGraph (Fin 3) (Fin 3)).contractEdge e).Adj (emb p) (emb q) ↔
    (apexCone (completeBipartiteGraph (Fin 2) (Fin 2))).Adj p q
  rw [contractEdge_adj_iff]
  constructor
  · rintro ⟨hne, x, y, hxy, hx, hy⟩
    rcases p with _ | (i₁ | j₁) <;> rcases q with _ | (i₂ | j₂)
    · exact False.elim (hne rfl)
    · trivial
    · trivial
    · trivial
    · rw [hraw_some_inl i₁ (congrArg inv hx), hraw_some_inl i₂ (congrArg inv hy)] at hxy
      simp at hxy
    · simp [apexCone]
    · trivial
    · simp [apexCone]
    · rw [hraw_some_inr j₁ (congrArg inv hx), hraw_some_inr j₂ (congrArg inv hy)] at hxy
      simp at hxy
  · intro hadj
    refine ⟨hleft.injective.ne hadj.ne, ?_⟩
    rcases p with _ | (i₁ | j₁) <;> rcases q with _ | (i₂ | j₂)
    · simp [apexCone] at hadj
    · exact ⟨Sum.inr 0, Sum.inl i₂.succ, by simp,
        contractProj_eq_iff.mpr (.inr Sym2.eq_swap), rfl⟩
    · exact ⟨Sum.inl 0, Sum.inr j₂.succ, by simp, rfl, rfl⟩
    · exact ⟨Sum.inl i₁.succ, Sum.inr 0, by simp, rfl,
        contractProj_eq_iff.mpr (.inr Sym2.eq_swap)⟩
    · simp [apexCone] at hadj
    · exact ⟨Sum.inl i₁.succ, Sum.inr j₂.succ, by simp, rfl, rfl⟩
    · exact ⟨Sum.inr j₁.succ, Sum.inl 0, by simp, rfl, rfl⟩
    · exact ⟨Sum.inr j₁.succ, Sum.inl i₂.succ, by simp, rfl, rfl⟩
    · simp [apexCone] at hadj

/-- Deleting a single edge from `completeBipartiteGraph (Fin 3) (Fin 3)` yields a graph with `152`
acyclic orientations. -/
theorem acyclicOrientationCount_completeBipartiteGraph_three_three_deleteEdge :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
      {s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3))}).acyclicOrientationCount = 152 := by
  have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
  have hrec := hadj.acyclicOrientationCount_eq_deleteEdges_add_contractEdge
  have hk33 : (completeBipartiteGraph (Fin 3) (Fin 3)).acyclicOrientationCount = 230 :=
    acyclicOrientationCount_completeBipartiteGraph_table_one.2.2.2.2.2.2.1
  have hcone :
      (apexCone (completeBipartiteGraph (Fin 2) (Fin 2))).acyclicOrientationCount = 78 := by
    apply Nat.cast_injective (R := ℤ)
    rw [acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one, chromaticPolynomial_apexCone,
      chromaticPolynomial_completeBipartiteGraph_two_two, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin]
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_pow, eval_ofNat, eval_add, eval_one]
    norm_num
  have hcon : ((completeBipartiteGraph (Fin 3) (Fin 3)).contractEdge
      s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3))).acyclicOrientationCount = 78 := by
    rw [completeBipartiteThreeThreeContractEdgeIsoApexCone.acyclicOrientationCount_eq, hcone]
  omega

/-- Standalone evaluation `a(K_{2, 4}) = 146`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_two_four :
    (completeBipartiteGraph (Fin 2) (Fin 4)).acyclicOrientationCount = 146 :=
  acyclicOrientationCount_completeBipartiteGraph_table_one.2.2.1

/-- Explicit `6`-vertex, `8`-edge counterexample on `Fin (2 + 4)` obtained by transporting
`(completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges {s(Sum.inl 0, Sum.inr 0)}` along
`finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6`, achieving `152 > 146 = a(K_{2, 4})` acyclic
orientations. -/
theorem exists_fin_six_counterexample_two_four :
    ∃ G : SimpleGraph (Fin (2 + 4)),
      Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
        {s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3))}) ∧
      Nat.card G.edgeSet = 2 * 4 ∧
      G.acyclicOrientationCount = 152 ∧
      (completeBipartiteGraph (Fin 2) (Fin 4)).acyclicOrientationCount <
        G.acyclicOrientationCount := by
  let H := (completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
    {s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3))}
  let e : Fin 3 ⊕ Fin 3 ≃ Fin (2 + 4) := finSumFinEquiv
  let G : SimpleGraph (Fin (2 + 4)) := H.map e
  let φ : H ≃g G := Iso.map e H
  have hH_card : Nat.card H.edgeSet = 8 := by
    let K := completeBipartiteGraph (Fin 3) (Fin 3)
    have hk_enc : K.edgeSet.encard = 9 := by
      rw [encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_natCard, Nat.card_fin]; rfl
    have hk_ncard : K.edgeSet.ncard = 9 := by rw [Set.ncard_def, hk_enc]; rfl
    have hmem : s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 3)) ∈ K.edgeSet := by simp [K]
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr hmem) (Set.toFinite K.edgeSet)
    rw [Nat.card_coe_set_eq, show H.edgeSet = K.edgeSet \ {s(Sum.inl 0, Sum.inr 0)} from
      K.edgeSet_deleteEdges _]
    rw [Set.ncard_singleton, hk_ncard] at hdiff; omega
  have hG_card : Nat.card G.edgeSet = 2 * 4 := by rw [← Nat.card_congr φ.mapEdgeSet, hH_card]
  have hG_ao : G.acyclicOrientationCount = 152 := by
    rw [← φ.acyclicOrientationCount_eq,
      acyclicOrientationCount_completeBipartiteGraph_three_three_deleteEdge]
  refine ⟨G, ⟨φ.symm⟩, hG_card, hG_ao, ?_⟩
  rw [acyclicOrientationCount_completeBipartiteGraph_two_four, hG_ao]; decide

/-- **Sharpness of `|n₁ - n₂| ≤ 1`**: `completeBipartiteGraph (Fin 2) (Fin 4)` does not maximize the
number of acyclic orientations among `6`-vertex, `8`-edge simple graphs (`146 < 152`). -/
theorem not_balancedBipartiteMaxAcyclicOrientationAt_two_four :
    ¬ BalancedBipartiteMaxAcyclicOrientationAt 2 4 := by
  intro hmax
  obtain ⟨G, -, hcard, -, hlt⟩ := exists_fin_six_counterexample_two_four
  exact not_le_of_gt hlt (hmax G hcard)

/-- **Table 2 (`main.tex:751`) separation witness on `n = 8, m = 15`**:
`a(K_{3, 5}) = 4718 < 5000 = a(K_{4, 4} - e)`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_three_five_lt_four_four_deleteEdge :
    (completeBipartiteGraph (Fin 3) (Fin 5)).acyclicOrientationCount = 4718 ∧
      ((completeBipartiteGraph (Fin 4) (Fin 4)).deleteEdges
        {s(Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 4))}).acyclicOrientationCount = 5000 ∧
      (completeBipartiteGraph (Fin 3) (Fin 5)).acyclicOrientationCount <
        ((completeBipartiteGraph (Fin 4) (Fin 4)).deleteEdges
          {s(Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 4))}).acyclicOrientationCount := by
  have h35 : (completeBipartiteGraph (Fin 3) (Fin 5)).acyclicOrientationCount = 4718 :=
    acyclicOrientationCount_completeBipartiteGraph_table_one.2.2.2.2.2.2.2.2.1
  have h44 : ((completeBipartiteGraph (Fin 4) (Fin 4)).deleteEdges
      {s(Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 4))}).acyclicOrientationCount = 5000 :=
    acyclicOrientationCount_completeBipartiteGraph_deleteEdge_table_four.2.2.2.2.2.2.2.2.2.2.2.1
      (by simp)
  exact ⟨h35, h44, by omega⟩

end SharpnessWitnesses

end Papers.arxiv_1412_3685
