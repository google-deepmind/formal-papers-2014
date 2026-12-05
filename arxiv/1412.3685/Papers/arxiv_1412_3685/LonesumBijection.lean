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

public import PaperLib.Combinatorics.GaleRyser.Lonesum
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial

/-!
# Bijection Between Acyclic Orientations of Complete Bipartite Graphs and Lonesum Matrices

This module formalizes the bijective correspondence between acyclic orientations of complete
bipartite graphs and lonesum matrices from Section 3.3 (Theorem 3.5) of Cameron, Glass, Rekvényi,
and Schumacher, *"Acyclic orientations and poly-Bernoulli numbers"* (`arXiv:1412.3685v3`), in Lean
with standard axioms:

1. **Bipartite directed four-cycles and cycle shortening (`HasBipartiteFourCycle`,
   `isAcyclic_iff_not_hasBipartiteFourCycle`)**:
   On arbitrary vertex part types `α` and `β`, defines `HasBipartiteFourCycle` for a digraph on
   `α ⊕ β`, shows that asymmetry (`Digraph.IsOriented`) forces the four cycle vertices to satisfy
   `a₁ ≠ a₂` and `b₁ ≠ b₂`, and proves by strong-induction chord shortening on closed directed walks
   that an orientation of `completeBipartiteGraph α β` is acyclic if and only if it contains no
   bipartite directed four-cycle.
2. **Bipartite `{0, 1}`-matrix encoding (`bipartiteZeroOneMatrix`, `toBipartiteDigraph`,
   `completeBipartiteOrientationEquivZeroOneMatrix`)**:
   Associates to any digraph `D` on `α ⊕ β` the `{0, 1}`-matrix recording arcs from `Sum.inl i` to
   `Sum.inr j`, constructs the inverse bipartite digraph `toBipartiteDigraph`, establishes mutually
   inverse round-trip laws, and packages the universe-polymorphic bijection between orientations of
   `completeBipartiteGraph α β` and `{0, 1}`-valued `α × β` matrices.
3. **Forbidden `2 × 2` submatrices, lonesum bijection, and enumeration (Theorem 3.5)**:
   Identifies bipartite directed four-cycles in orientations of `completeBipartiteGraph α β` with
   alternating `2 × 2` submatrices (`Matrix.HasAlternatingTwoByTwo`), combines four-cycle
   shortening with Ryser's forbidden-submatrix characterization of `Matrix.IsLonesum` to construct
   the explicit equivalence
   `completeBipartiteAcyclicOrientationEquivLonesum :
     (completeBipartiteGraph α β).AcyclicOrientation ≃ {A : Matrix α β ℕ // A.IsLonesum}`
   on arbitrary `[Fintype α] [Fintype β]`, deduces the general and `Fin n₁ × Fin n₂` cardinality
   identities, and verifies the concrete `2 × 2` benchmark
   `(completeBipartiteGraph (Fin 2) (Fin 2)).acyclicOrientationCount = 14`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

* Section 3.3 (*Lonesum matrices*), Theorem 3.5 (`main.tex:233–256`):
  `HasBipartiteFourCycle`, `isAcyclic_iff_not_hasBipartiteFourCycle`, `bipartiteZeroOneMatrix`,
  `toBipartiteDigraph`, `completeBipartiteOrientationEquivZeroOneMatrix`,
  `hasBipartiteFourCycle_toBipartiteDigraph_iff`, `isAcyclic_iff_isLonesum`,
  `completeBipartiteAcyclicOrientationEquivLonesum`,
  `card_lonesum_eq_acyclicOrientationCount_completeBipartiteGraph`,
  `card_lonesum_fin_eq_acyclicOrientationCount`.
* Section 5 (*Computational Evidence*), Table 1 (`main.tex:724`, $a(K_{2, 2}) = 14$):
  `acyclicOrientationCount_completeBipartiteGraph_fin2`,
  `hasBipartiteFourCycle_and_not_isAcyclic_id_fin2`,
  `isAcyclic_and_not_hasBipartiteFourCycle_staircase_fin2`.
-/

public section

open Relation SimpleGraph

namespace Papers.arxiv_1412_3685

/-! ### 1. Directed four-cycles and cycle shortening on complete bipartite orientations -/

section BipartiteFourCycle

variable {α β : Type*}

/-- A digraph `D` on a disjoint union `α ⊕ β` contains a *bipartite directed four-cycle* if there
exist `a₁, a₂ : α` and `b₁, b₂ : β` joined by directed arcs
`Sum.inl a₁ → Sum.inr b₁ → Sum.inl a₂ → Sum.inr b₂ → Sum.inl a₁`. -/
@[expose] def HasBipartiteFourCycle (D : Digraph (α ⊕ β)) : Prop :=
  ∃ (a₁ a₂ : α) (b₁ b₂ : β),
    D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
    D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
    D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
    D.Adj (Sum.inr b₂) (Sum.inl a₁)

/-- Definitional unfolding of `HasBipartiteFourCycle`. -/
lemma hasBipartiteFourCycle_def (D : Digraph (α ⊕ β)) :
    HasBipartiteFourCycle D ↔
      ∃ (a₁ a₂ : α) (b₁ b₂ : β),
        D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
        D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
        D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
        D.Adj (Sum.inr b₂) (Sum.inl a₁) :=
  Iff.rfl

@[simp, grind =]
theorem hasBipartiteFourCycle_iff {D : Digraph (α ⊕ β)} :
    HasBipartiteFourCycle D ↔
      ∃ (a₁ a₂ : α) (b₁ b₂ : β),
        D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
        D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
        D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
        D.Adj (Sum.inr b₂) (Sum.inl a₁) :=
  Iff.rfl

/-- In an oriented (asymmetric) digraph on `α ⊕ β`, any witness `(a₁, a₂, b₁, b₂)` to a bipartite
directed four-cycle automatically satisfies `a₁ ≠ a₂` and `b₁ ≠ b₂`. -/
theorem ne_of_bipartiteFourCycle_of_isOriented {D : Digraph (α ⊕ β)} (hD : D.IsOriented)
    {a₁ a₂ : α} {b₁ b₂ : β}
    (hcyc :
      D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
      D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
      D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
      D.Adj (Sum.inr b₂) (Sum.inl a₁)) :
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ :=
  ⟨fun ha ↦ hD.not_adj_symm hcyc.1 (ha ▸ hcyc.2.1),
    fun hb ↦ hD.not_adj_symm hcyc.2.1 (hb ▸ hcyc.2.2.1)⟩

/-- On an oriented digraph `D` on `α ⊕ β`, `HasBipartiteFourCycle D` holds if and only if there
exist distinct `a₁ ≠ a₂` in `α` and distinct `b₁ ≠ b₂` in `β` forming a directed four-cycle. -/
theorem hasBipartiteFourCycle_iff_exists_ne_of_isOriented {D : Digraph (α ⊕ β)}
    (hD : D.IsOriented) :
    HasBipartiteFourCycle D ↔
      ∃ (a₁ a₂ : α) (b₁ b₂ : β), a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
        D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
        D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
        D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
        D.Adj (Sum.inr b₂) (Sum.inl a₁) := by
  rw [hasBipartiteFourCycle_def]
  refine ⟨fun ⟨a₁, a₂, b₁, b₂, hcyc⟩ ↦ ?_,
    fun ⟨a₁, a₂, b₁, b₂, _, _, hcyc⟩ ↦ ⟨a₁, a₂, b₁, b₂, hcyc⟩⟩
  obtain ⟨ha, hb⟩ := ne_of_bipartiteFourCycle_of_isOriented hD hcyc
  exact ⟨a₁, a₂, b₁, b₂, ha, hb, hcyc⟩

/-- In any orientation of `completeBipartiteGraph α β`, any witness `(a₁, a₂, b₁, b₂)` to a
bipartite directed four-cycle satisfies `a₁ ≠ a₂` and `b₁ ≠ b₂`. -/
theorem ne_of_bipartiteFourCycle_of_isOrientationOf {D : Digraph (α ⊕ β)}
    (hD : D.IsOrientationOf (completeBipartiteGraph α β))
    {a₁ a₂ : α} {b₁ b₂ : β}
    (hcyc :
      D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
      D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
      D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
      D.Adj (Sum.inr b₂) (Sum.inl a₁)) :
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ :=
  ne_of_bipartiteFourCycle_of_isOriented hD.isOriented hcyc

/-- For an orientation `D` of `completeBipartiteGraph α β`, `HasBipartiteFourCycle D` holds if and
only if there exist distinct `a₁ ≠ a₂` in `α` and distinct `b₁ ≠ b₂` in `β` forming a directed
four-cycle. -/
theorem hasBipartiteFourCycle_iff_exists_ne_of_isOrientationOf {D : Digraph (α ⊕ β)}
    (hD : D.IsOrientationOf (completeBipartiteGraph α β)) :
    HasBipartiteFourCycle D ↔
      ∃ (a₁ a₂ : α) (b₁ b₂ : β), a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
        D.Adj (Sum.inl a₁) (Sum.inr b₁) ∧
        D.Adj (Sum.inr b₁) (Sum.inl a₂) ∧
        D.Adj (Sum.inl a₂) (Sum.inr b₂) ∧
        D.Adj (Sum.inr b₂) (Sum.inl a₁) :=
  hasBipartiteFourCycle_iff_exists_ne_of_isOriented hD.isOriented

private lemma not_adj_inl_inl_of_isOrientationOf_completeBipartiteGraph
    {D : Digraph (α ⊕ β)} (hD : D.IsOrientationOf (completeBipartiteGraph α β))
    (a₁ a₂ : α) : ¬ D.Adj (Sum.inl a₁) (Sum.inl a₂) := by
  intro h
  have hadj := hD.adj_of_adj h
  simp at hadj

private lemma not_adj_inr_inr_of_isOrientationOf_completeBipartiteGraph
    {D : Digraph (α ⊕ β)} (hD : D.IsOrientationOf (completeBipartiteGraph α β))
    (b₁ b₂ : β) : ¬ D.Adj (Sum.inr b₁) (Sum.inr b₂) := by
  intro h
  have hadj := hD.adj_of_adj h
  simp at hadj

/-- Single chord-shortening step for closed walks based at `Sum.inl a₁`: given a closed directed
walk of positive length `n`, either it already has length `4` (yielding a directed four-cycle), or
the chord between the fourth-from-last vertex `Sum.inl a₀` and the last vertex `Sum.inr b₂` either
closes a directed four-cycle `(a₀, a₂, b₁, b₂)` or shortens the closed walk to positive length
`n - 2 < n`. -/
private lemma hasBipartiteFourCycle_of_closedWalk_inl
    {D : Digraph (α ⊕ β)} (hD : D.IsOrientationOf (completeBipartiteGraph α β))
    {n : ℕ}
    (ih : ∀ m < n, ∀ (a : α) (q : TauCeti.ArrowWalk D.AdjHom (Sum.inl a) (Sum.inl a)),
      q.length = m → 0 < m → HasBipartiteFourCycle D)
    (a₁ : α) (p : TauCeti.ArrowWalk D.AdjHom (Sum.inl a₁) (Sum.inl a₁))
    (hlen : p.length = n) (hpos : 0 < n) :
    HasBipartiteFourCycle D := by
  cases p with
  | nil =>
    simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_nil] at hlen
    omega
  | @cons u₄ _ q₁ e₄ =>
    rcases u₄ with a' | b₂
    · exact (not_adj_inl_inl_of_isOrientationOf_completeBipartiteGraph hD a' a₁ e₄.down).elim
    · cases q₁ with
      | @cons u₃ _ q₂ e₃ =>
        cases q₂ with
        | nil =>
          exact (hD.isOriented.not_adj_symm e₃.down e₄.down).elim
        | @cons u₂ _ q₃ e₂ =>
          rcases u₃ with a₂ | b'
          · cases q₃ with
            | nil =>
              exact (not_adj_inl_inl_of_isOrientationOf_completeBipartiteGraph
                hD a₁ a₂ e₂.down).elim
            | @cons u₁ _ q₄ e₁ =>
              rcases u₂ with a' | b₁
              · exact (not_adj_inl_inl_of_isOrientationOf_completeBipartiteGraph
                  hD a' a₂ e₂.down).elim
              · cases q₄ with
                | nil =>
                  exact ⟨a₁, a₂, b₁, b₂, e₁.down, e₂.down, e₃.down, e₄.down⟩
                | @cons u₀ _ q₅ e₀ =>
                  rcases u₁ with a₀ | b'
                  · have hadjG :
                        (completeBipartiteGraph α β).Adj (Sum.inl a₀) (Sum.inr b₂) := by
                      simp
                    rcases hD.adj_or_adj_of_adj hadjG with hchord | hchord
                    · let pShort : TauCeti.ArrowWalk D.AdjHom (Sum.inl a₁) (Sum.inl a₁) :=
                        TauCeti.ArrowWalk.cons
                          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q₅ e₀) ⟨hchord⟩) e₄
                      have hpShort_len :
                          pShort.length = TauCeti.ArrowWalk.length q₅ + 3 := rfl
                      have hn_eq : TauCeti.ArrowWalk.length q₅ + 5 = n := hlen
                      exact ih (TauCeti.ArrowWalk.length q₅ + 3) (by omega) a₁ pShort
                        hpShort_len (by omega)
                    · exact ⟨a₀, a₂, b₁, b₂, e₁.down, e₂.down, e₃.down, hchord⟩
                  · exact (not_adj_inr_inr_of_isOrientationOf_completeBipartiteGraph
                      hD b' b₁ e₁.down).elim
          · exact (not_adj_inr_inr_of_isOrientationOf_completeBipartiteGraph
              hD b' b₂ e₃.down).elim

/-- **Four-cycle shortening theorem for complete bipartite graphs**: an orientation `D` of
`completeBipartiteGraph α β` on arbitrary vertex part types `α` and `β` is acyclic if and only if
`D` contains no bipartite directed four-cycle. -/
theorem isAcyclic_iff_not_hasBipartiteFourCycle {D : Digraph (α ⊕ β)}
    (hD : D.IsOrientationOf (completeBipartiteGraph α β)) :
    D.IsAcyclic ↔ ¬ HasBipartiteFourCycle D := by
  constructor
  · rintro hacyc ⟨a₁, a₂, b₁, b₂, h1, h2, h3, h4⟩
    exact hacyc.not_transGen_self (Sum.inl a₁)
      ((((TransGen.single h1).tail h2).tail h3).tail h4)
  · intro hno
    rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
    have hinl : ∀ (n : ℕ) (a : α) (p : TauCeti.ArrowWalk D.AdjHom (Sum.inl a) (Sum.inl a)),
        p.length = n → 0 < n → HasBipartiteFourCycle D := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        exact fun a p hlen hpos ↦ hasBipartiteFourCycle_of_closedWalk_inl hD ih a p hlen hpos
    intro v p
    by_contra hne
    have hpos : 0 < p.length := Nat.pos_of_ne_zero hne
    rcases v with a | b
    · exact hno (hinl p.length a p rfl hpos)
    · cases p with
      | nil => exact (hne rfl).elim
      | @cons u _ q e =>
        rcases u with a | b'
        · let pRot : TauCeti.ArrowWalk D.AdjHom (Sum.inl a) (Sum.inl a) :=
            TauCeti.ArrowWalk.comp
              (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (Sum.inl a)) e) q
          have hpRot_len : pRot.length = 1 + TauCeti.ArrowWalk.length q :=
            @Quiver.Path.length_comp (α ⊕ β) ⟨D.AdjHom⟩ (Sum.inl a) (Sum.inr b)
              (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (Sum.inl a)) e) (Sum.inl a) q
          exact hno (hinl pRot.length a pRot rfl (by omega))
        · exact not_adj_inr_inr_of_isOrientationOf_completeBipartiteGraph hD b' b e.down

end BipartiteFourCycle

/-! ### 2. Bipartite `{0, 1}`-matrix encoding and orientation bijection -/

section BipartiteMatrixEncoding

variable {α β : Type*}

/-- The `{0, 1}`-valued matrix on `α × β` associated to a digraph `D` on `α ⊕ β`, with `(i, j)`
entry equal to `1` when `D.Adj (Sum.inl i) (Sum.inr j)` and `0` otherwise. -/
@[expose] noncomputable def bipartiteZeroOneMatrix (D : Digraph (α ⊕ β)) : Matrix α β ℕ := by
  classical exact Matrix.of fun i j ↦ if D.Adj (Sum.inl i) (Sum.inr j) then 1 else 0

/-- Definitional unfolding of `bipartiteZeroOneMatrix`. -/
lemma bipartiteZeroOneMatrix_def (D : Digraph (α ⊕ β)) :
    bipartiteZeroOneMatrix D =
      by classical exact Matrix.of fun i j ↦ if D.Adj (Sum.inl i) (Sum.inr j) then 1 else 0 :=
  rfl

/-- Explicit `if`-expression formula for `bipartiteZeroOneMatrix D i j` when `D.Adj` is
decidable. -/
theorem bipartiteZeroOneMatrix_apply_eq_ite (D : Digraph (α ⊕ β)) [DecidableRel D.Adj]
    (i : α) (j : β) :
    bipartiteZeroOneMatrix D i j = if D.Adj (Sum.inl i) (Sum.inr j) then 1 else 0 := by
  classical
  rw [bipartiteZeroOneMatrix_def]
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem bipartiteZeroOneMatrix_eq_one_iff {D : Digraph (α ⊕ β)} {i : α} {j : β} :
    bipartiteZeroOneMatrix D i j = 1 ↔ D.Adj (Sum.inl i) (Sum.inr j) := by
  classical
  rw [bipartiteZeroOneMatrix_def]
  simp only [Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, Classical.not_not]

@[simp, grind =]
theorem bipartiteZeroOneMatrix_eq_zero_iff {D : Digraph (α ⊕ β)} {i : α} {j : β} :
    bipartiteZeroOneMatrix D i j = 0 ↔ ¬ D.Adj (Sum.inl i) (Sum.inr j) := by
  classical
  rw [bipartiteZeroOneMatrix_def]
  simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]

/-- When `D.Adj (Sum.inl i) (Sum.inr j)`, the `(i, j)` entry of `bipartiteZeroOneMatrix D` is
`1`. -/
theorem bipartiteZeroOneMatrix_apply_of_adj {D : Digraph (α ⊕ β)} {i : α} {j : β}
    (h : D.Adj (Sum.inl i) (Sum.inr j)) :
    bipartiteZeroOneMatrix D i j = 1 :=
  bipartiteZeroOneMatrix_eq_one_iff.mpr h

/-- When `¬ D.Adj (Sum.inl i) (Sum.inr j)`, the `(i, j)` entry of `bipartiteZeroOneMatrix D` is
`0`. -/
theorem bipartiteZeroOneMatrix_apply_of_not_adj {D : Digraph (α ⊕ β)} {i : α} {j : β}
    (h : ¬ D.Adj (Sum.inl i) (Sum.inr j)) :
    bipartiteZeroOneMatrix D i j = 0 :=
  bipartiteZeroOneMatrix_eq_zero_iff.mpr h

/-- For every digraph `D` on `α ⊕ β`, `bipartiteZeroOneMatrix D` is `{0, 1}`-valued. -/
theorem isZeroOneValued_bipartiteZeroOneMatrix (D : Digraph (α ⊕ β)) :
    (bipartiteZeroOneMatrix D).IsZeroOneValued := by
  rw [Matrix.isZeroOneValued_iff]
  intro i j
  by_cases h : D.Adj (Sum.inl i) (Sum.inr j)
  · exact Or.inr (bipartiteZeroOneMatrix_eq_one_iff.mpr h)
  · exact Or.inl (bipartiteZeroOneMatrix_eq_zero_iff.mpr h)

/-- The bipartite digraph on `α ⊕ β` associated to `A : Matrix α β ℕ`, directing `Sum.inl i` to
`Sum.inr j` when `A i j = 1`, directing `Sum.inr j` to `Sum.inl i` when `A i j = 0`, and placing
no arcs within `α` or within `β`. -/
@[expose] def toBipartiteDigraph (A : Matrix α β ℕ) : Digraph (α ⊕ β) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => A i j = 1
    | Sum.inr j, Sum.inl i => A i j = 0
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False

/-- Definitional unfolding of `toBipartiteDigraph`. -/
lemma toBipartiteDigraph_def (A : Matrix α β ℕ) :
    toBipartiteDigraph A =
      ⟨fun u v ↦
        match u, v with
        | Sum.inl i, Sum.inr j => A i j = 1
        | Sum.inr j, Sum.inl i => A i j = 0
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr _, Sum.inr _ => False⟩ :=
  rfl

@[simp, grind =]
theorem toBipartiteDigraph_adj_inl_inr (A : Matrix α β ℕ) (i : α) (j : β) :
    (toBipartiteDigraph A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j = 1 :=
  Iff.rfl

@[simp, grind =]
theorem toBipartiteDigraph_adj_inr_inl (A : Matrix α β ℕ) (j : β) (i : α) :
    (toBipartiteDigraph A).Adj (Sum.inr j) (Sum.inl i) ↔ A i j = 0 :=
  Iff.rfl

@[simp, grind .]
theorem not_toBipartiteDigraph_adj_inl_inl (A : Matrix α β ℕ) (i₁ i₂ : α) :
    ¬ (toBipartiteDigraph A).Adj (Sum.inl i₁) (Sum.inl i₂) :=
  id

@[simp, grind .]
theorem not_toBipartiteDigraph_adj_inr_inr (A : Matrix α β ℕ) (j₁ j₂ : β) :
    ¬ (toBipartiteDigraph A).Adj (Sum.inr j₁) (Sum.inr j₂) :=
  id

/-- For every matrix `A : Matrix α β ℕ`, `toBipartiteDigraph A` is oriented (asymmetric). -/
theorem isOriented_toBipartiteDigraph (A : Matrix α β ℕ) :
    (toBipartiteDigraph A).IsOriented := by
  rw [Digraph.isOriented_iff]
  rintro (i₁ | j₁) (i₂ | j₂) h1 h2 <;> simp_all

/-- Every `{0, 1}`-valued matrix `A : Matrix α β ℕ` defines an orientation of
`completeBipartiteGraph α β` via `toBipartiteDigraph`. -/
theorem isOrientationOf_toBipartiteDigraph {A : Matrix α β ℕ} (hA : A.IsZeroOneValued) :
    (toBipartiteDigraph A).IsOrientationOf (completeBipartiteGraph α β) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨Digraph.isOriented_iff_inf_reverse_eq_bot.mp (isOriented_toBipartiteDigraph A), ?_⟩
  ext u v
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · simp
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, toBipartiteDigraph_adj_inl_inr,
      toBipartiteDigraph_adj_inr_inl, SimpleGraph.toDigraph_adj, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, iff_true]
    exact (Matrix.isZeroOneValued_iff.mp hA i₁ j₂).symm
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, toBipartiteDigraph_adj_inr_inl,
      toBipartiteDigraph_adj_inl_inr, SimpleGraph.toDigraph_adj, completeBipartiteGraph_adj,
      Sum.isRight_inr, Sum.isLeft_inl, and_self, or_true, iff_true]
    exact Matrix.isZeroOneValued_iff.mp hA i₂ j₁
  · simp

/-- `toBipartiteDigraph A` is an orientation of `completeBipartiteGraph α β` if and only if `A` is
`{0, 1}`-valued. -/
theorem isOrientationOf_toBipartiteDigraph_iff {A : Matrix α β ℕ} :
    (toBipartiteDigraph A).IsOrientationOf (completeBipartiteGraph α β) ↔ A.IsZeroOneValued := by
  refine ⟨fun hD ↦ Matrix.isZeroOneValued_iff.mpr fun i j ↦ ?_,
    isOrientationOf_toBipartiteDigraph⟩
  have hadj : (completeBipartiteGraph α β).Adj (Sum.inl i) (Sum.inr j) := by simp
  simpa only [toBipartiteDigraph_adj_inl_inr, toBipartiteDigraph_adj_inr_inl, or_comm] using
    hD.adj_or_adj_of_adj hadj

/-- Round-trip identity from `{0, 1}`-valued matrices to bipartite digraphs and back. -/
@[grind =]
theorem bipartiteZeroOneMatrix_toBipartiteDigraph {A : Matrix α β ℕ} (hA : A.IsZeroOneValued) :
    bipartiteZeroOneMatrix (toBipartiteDigraph A) = A := by
  ext i j
  rcases Matrix.isZeroOneValued_iff.mp hA i j with h0 | h1
  · rw [h0, bipartiteZeroOneMatrix_eq_zero_iff, toBipartiteDigraph_adj_inl_inr, h0]
    exact zero_ne_one
  · rw [h1, bipartiteZeroOneMatrix_eq_one_iff, toBipartiteDigraph_adj_inl_inr, h1]

/-- In an orientation `D` of `completeBipartiteGraph α β`, an edge between `Sum.inl i` and
`Sum.inr j` is directed from `Sum.inr j` to `Sum.inl i` if and only if it is not directed from
`Sum.inl i` to `Sum.inr j`. -/
theorem adj_inr_inl_iff_not_adj_inl_inr {D : Digraph (α ⊕ β)}
    (hD : D.IsOrientationOf (completeBipartiteGraph α β)) (i : α) (j : β) :
    D.Adj (Sum.inr j) (Sum.inl i) ↔ ¬ D.Adj (Sum.inl i) (Sum.inr j) := by
  refine ⟨fun hji hij ↦ hD.isOriented.not_adj_symm hij hji, fun hnot ↦ ?_⟩
  have hadj : (completeBipartiteGraph α β).Adj (Sum.inl i) (Sum.inr j) := by simp
  exact (hD.adj_or_adj_of_adj hadj).resolve_left hnot

/-- Round-trip identity from orientations of `completeBipartiteGraph α β` to `{0, 1}`-matrices and
back. -/
theorem toBipartiteDigraph_bipartiteZeroOneMatrix {D : Digraph (α ⊕ β)}
    (hD : D.IsOrientationOf (completeBipartiteGraph α β)) :
    toBipartiteDigraph (bipartiteZeroOneMatrix D) = D := by
  ext u v
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · simp [not_adj_inl_inl_of_isOrientationOf_completeBipartiteGraph hD]
  · simp
  · simp [adj_inr_inl_iff_not_adj_inl_inr hD]
  · simp [not_adj_inr_inr_of_isOrientationOf_completeBipartiteGraph hD]

/-- Canonical universe-polymorphic bijection between digraph orientations of
`completeBipartiteGraph α β` and `{0, 1}`-valued `α × β` matrices. -/
@[expose] noncomputable def completeBipartiteOrientationEquivZeroOneMatrix (α β : Type*) :
    {D : Digraph (α ⊕ β) // D.IsOrientationOf (completeBipartiteGraph α β)} ≃
      {A : Matrix α β ℕ // A.IsZeroOneValued} where
  toFun D := ⟨bipartiteZeroOneMatrix D.1, isZeroOneValued_bipartiteZeroOneMatrix D.1⟩
  invFun A := ⟨toBipartiteDigraph A.1, isOrientationOf_toBipartiteDigraph A.2⟩
  left_inv D := Subtype.ext (toBipartiteDigraph_bipartiteZeroOneMatrix D.2)
  right_inv A := Subtype.ext (bipartiteZeroOneMatrix_toBipartiteDigraph A.2)

@[simp, grind =]
theorem coe_completeBipartiteOrientationEquivZeroOneMatrix (α β : Type*)
    (D : {D : Digraph (α ⊕ β) // D.IsOrientationOf (completeBipartiteGraph α β)}) :
    (completeBipartiteOrientationEquivZeroOneMatrix α β D : Matrix α β ℕ) =
      bipartiteZeroOneMatrix D.1 :=
  rfl

@[simp, grind =]
theorem coe_completeBipartiteOrientationEquivZeroOneMatrix_symm (α β : Type*)
    (A : {A : Matrix α β ℕ // A.IsZeroOneValued}) :
    ((completeBipartiteOrientationEquivZeroOneMatrix α β).symm A : Digraph (α ⊕ β)) =
      toBipartiteDigraph A.1 :=
  rfl

end BipartiteMatrixEncoding

/-! ### 3. Forbidden `2 × 2` submatrices, acyclic orientation–lonesum bijection, and counts -/

section LonesumBijection

/-- For any matrix `A : Matrix α β ℕ`, `toBipartiteDigraph A` contains a bipartite directed
four-cycle if and only if `A` contains an alternating `2 × 2` submatrix. -/
theorem hasBipartiteFourCycle_toBipartiteDigraph_iff {α β : Type*} {A : Matrix α β ℕ} :
    HasBipartiteFourCycle (toBipartiteDigraph A) ↔ A.HasAlternatingTwoByTwo := by
  rw [hasBipartiteFourCycle_def, Matrix.hasAlternatingTwoByTwo_iff_diag]
  refine exists_congr fun a₁ ↦ exists_congr fun a₂ ↦
    exists_congr fun b₁ ↦ exists_congr fun b₂ ↦ ?_
  simp only [toBipartiteDigraph_adj_inl_inr, toBipartiteDigraph_adj_inr_inl]
  tauto

/-- On finite index types, the bipartite digraph associated to a `{0, 1}`-valued matrix `A` is
acyclic if and only if `A` is a lonesum matrix. -/
theorem isAcyclic_toBipartiteDigraph_iff_isLonesum {α β : Type*}
    [Fintype α] [Fintype β] {A : Matrix α β ℕ} (hA : A.IsZeroOneValued) :
    (toBipartiteDigraph A).IsAcyclic ↔ A.IsLonesum := by
  rw [isAcyclic_iff_not_hasBipartiteFourCycle (isOrientationOf_toBipartiteDigraph hA),
    hasBipartiteFourCycle_toBipartiteDigraph_iff, hA.isLonesum_iff]

/-- Every lonesum matrix `A : Matrix α β ℕ` on finite index types induces an acyclic orientation of
`completeBipartiteGraph α β`. -/
@[expose] def toBipartiteAcyclicOrientation {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} (hA : A.IsLonesum) :
    (completeBipartiteGraph α β).AcyclicOrientation where
  toDigraph := toBipartiteDigraph A
  isOrientationOf := isOrientationOf_toBipartiteDigraph hA.isZeroOneValued
  isAcyclic := (isAcyclic_toBipartiteDigraph_iff_isLonesum hA.isZeroOneValued).mpr hA

@[simp, grind =]
theorem toBipartiteAcyclicOrientation_toDigraph {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} (hA : A.IsLonesum) :
    (toBipartiteAcyclicOrientation hA).toDigraph = toBipartiteDigraph A :=
  rfl

/-- For any orientation `D` of `completeBipartiteGraph α β`, `D` contains a bipartite directed
four-cycle if and only if `bipartiteZeroOneMatrix D` contains an alternating `2 × 2` submatrix. -/
theorem hasBipartiteFourCycle_iff_hasAlternatingTwoByTwo {α β : Type*}
    {D : Digraph (α ⊕ β)} (hD : D.IsOrientationOf (completeBipartiteGraph α β)) :
    HasBipartiteFourCycle D ↔ (bipartiteZeroOneMatrix D).HasAlternatingTwoByTwo := by
  conv_lhs => rw [← toBipartiteDigraph_bipartiteZeroOneMatrix hD]
  exact hasBipartiteFourCycle_toBipartiteDigraph_iff

/-- On finite part types, an orientation `D` of `completeBipartiteGraph α β` is acyclic if and only
if `bipartiteZeroOneMatrix D` is a lonesum matrix. -/
theorem isAcyclic_iff_isLonesum {α β : Type*} [Fintype α] [Fintype β]
    {D : Digraph (α ⊕ β)} (hD : D.IsOrientationOf (completeBipartiteGraph α β)) :
    D.IsAcyclic ↔ (bipartiteZeroOneMatrix D).IsLonesum := by
  rw [isAcyclic_iff_not_hasBipartiteFourCycle hD,
    hasBipartiteFourCycle_iff_hasAlternatingTwoByTwo hD,
    (isZeroOneValued_bipartiteZeroOneMatrix D).isLonesum_iff]

/-- Every acyclic orientation `ρ` of `completeBipartiteGraph α β` on finite part types encodes to a
lonesum matrix `bipartiteZeroOneMatrix ρ.toDigraph`. -/
theorem isLonesum_bipartiteZeroOneMatrix {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    (bipartiteZeroOneMatrix ρ.toDigraph).IsLonesum :=
  (isAcyclic_iff_isLonesum ρ.isOrientationOf).mp ρ.isAcyclic

/-- **Theorem 3.5 (Bijection between acyclic orientations of `completeBipartiteGraph α β` and
lonesum matrices)**: sending an acyclic orientation `ρ` to its `{0, 1}` adjacency matrix across the
bipartition defines a bijection onto `{A : Matrix α β ℕ // A.IsLonesum}` with inverse
`toBipartiteDigraph`. -/
@[expose] noncomputable def completeBipartiteAcyclicOrientationEquivLonesum
    (α β : Type*) [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).AcyclicOrientation ≃ {A : Matrix α β ℕ // A.IsLonesum} where
  toFun ρ := ⟨bipartiteZeroOneMatrix ρ.toDigraph, isLonesum_bipartiteZeroOneMatrix ρ⟩
  invFun A := toBipartiteAcyclicOrientation A.2
  left_inv ρ := AcyclicOrientation.ext (toBipartiteDigraph_bipartiteZeroOneMatrix ρ.isOrientationOf)
  right_inv A := Subtype.ext (bipartiteZeroOneMatrix_toBipartiteDigraph A.2.isZeroOneValued)

@[simp, grind =]
theorem completeBipartiteAcyclicOrientationEquivLonesum_apply
    (α β : Type*) [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    (completeBipartiteAcyclicOrientationEquivLonesum α β ρ : Matrix α β ℕ) =
      bipartiteZeroOneMatrix ρ.toDigraph :=
  rfl

@[simp, grind =]
theorem completeBipartiteAcyclicOrientationEquivLonesum_symm_apply
    (α β : Type*) [Fintype α] [Fintype β]
    (A : {A : Matrix α β ℕ // A.IsLonesum}) :
    ((completeBipartiteAcyclicOrientationEquivLonesum α β).symm A).toDigraph =
      toBipartiteDigraph A.1 :=
  rfl

/-- **Theorem 3.5 (General finite vertex sets)**: the number of lonesum matrices on `α × β` equals
the number of acyclic orientations of `completeBipartiteGraph α β`. -/
theorem card_lonesum_eq_acyclicOrientationCount_completeBipartiteGraph
    (α β : Type*) [Fintype α] [Fintype β] :
    Fintype.card {A : Matrix α β ℕ // A.IsLonesum} =
      (completeBipartiteGraph α β).acyclicOrientationCount := by
  rw [acyclicOrientationCount_eq_fintype_card]
  exact Fintype.card_congr (completeBipartiteAcyclicOrientationEquivLonesum α β).symm

/-- **Theorem 3.5 (`Fin n₁ × Fin n₂`)**: the number of `n₁ × n₂` lonesum matrices equals the number
of acyclic orientations of `completeBipartiteGraph (Fin n₁) (Fin n₂)`. -/
theorem card_lonesum_fin_eq_acyclicOrientationCount (n₁ n₂ : ℕ) :
    Fintype.card {A : Matrix (Fin n₁) (Fin n₂) ℕ // A.IsLonesum} =
      (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount :=
  card_lonesum_eq_acyclicOrientationCount_completeBipartiteGraph (Fin n₁) (Fin n₂)

/-- Concrete `2 × 2` enumeration check: `completeBipartiteGraph (Fin 2) (Fin 2)` has `14` acyclic
orientations. -/
theorem acyclicOrientationCount_completeBipartiteGraph_fin2 :
    (completeBipartiteGraph (Fin 2) (Fin 2)).acyclicOrientationCount = 14 := by
  rw [← card_lonesum_fin_eq_acyclicOrientationCount, Matrix.card_isLonesum_fin2]

/-- Concrete cyclic orientation witness on `Fin 2 ⊕ Fin 2`: the bipartite orientation encoded by
`Matrix.of ![![1, 0], ![0, 1]]` contains a bipartite directed four-cycle and is not acyclic. -/
theorem hasBipartiteFourCycle_and_not_isAcyclic_id_fin2 :
    let D := toBipartiteDigraph (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ)
    D.IsOrientationOf (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      HasBipartiteFourCycle D ∧ ¬ D.IsAcyclic := by
  obtain ⟨h01, hnotL⟩ := Matrix.isZeroOneValued_and_not_isLonesum_id_fin2
  have hor : (toBipartiteDigraph (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ))
      |>.IsOrientationOf (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    isOrientationOf_toBipartiteDigraph h01
  have hnotA :
      ¬ (toBipartiteDigraph (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ)).IsAcyclic :=
    fun h ↦ hnotL ((isAcyclic_toBipartiteDigraph_iff_isLonesum h01).mp h)
  exact ⟨hor, by rwa [isAcyclic_iff_not_hasBipartiteFourCycle hor, Classical.not_not] at hnotA,
    hnotA⟩

/-- Concrete acyclic orientation witness on `Fin 2 ⊕ Fin 2`: the bipartite orientation encoded by
the staircase matrix `Matrix.of ![![1, 1], ![1, 0]]` is acyclic and avoids bipartite directed
four-cycles. -/
theorem isAcyclic_and_not_hasBipartiteFourCycle_staircase_fin2 :
    let D := toBipartiteDigraph (Matrix.of ![![1, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℕ)
    D.IsOrientationOf (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      D.IsAcyclic ∧ ¬ HasBipartiteFourCycle D := by
  have hL := Matrix.isLonesum_staircase_fin2
  have hor := isOrientationOf_toBipartiteDigraph hL.isZeroOneValued
  have hacyc := (isAcyclic_toBipartiteDigraph_iff_isLonesum hL.isZeroOneValued).mpr hL
  exact ⟨hor, hacyc, (isAcyclic_iff_not_hasBipartiteFourCycle hor).mp hacyc⟩

end LonesumBijection

end Papers.arxiv_1412_3685
