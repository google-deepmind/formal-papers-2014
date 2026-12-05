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

/-!
# Flippable Arc Enumeration, Single-Edge Deletion from $K_{n_1, n_2}$, and Table 4

This module formalizes the four-case flippable-orientation enumeration of $X$ used in the proof of
Theorem 4.6, the resulting edge-deletion formula for $K_{n_1, n_2} - e$, and Appendix A Table 4 of
Cameron, Glass, Rekvényi, and Schumacher, *"Acyclic orientations and poly-Bernoulli numbers"*
(`arXiv:1412.3685v3`):

1. **Flippable bipartite arcs and the extension dichotomy (`flipBipartiteArc`,
   `IsFlippableBipartiteEdge`, `bipartiteFlippableCount`)**:
   Defines reversal of a single cross-part arc `(Sum.inl a, Sum.inr b)` in a digraph on `α ⊕ β`,
   proves edge automorphism invariance of `bipartiteFlippableCount`, and establishes the extension
   dichotomy `2 * a(K_{α, β} - {a, b}) + X = 2 * a(K_{α, β})`.
2. **Consecutive-block characterization (`isFlippableBipartiteEdge_iff_block_eq_or_succ`)**:
   Proves that under `completeBipartiteBlockEquiv`, flipping `{Sum.inl a, Sum.inr b}` preserves
   acyclicity iff the block index of `some a` equals that of `some b` or its successor.
3. **Four-case enumeration of $X$ and $a(K_{n_1, n_2} - e)$ (`bipartiteEdgeFlipFormula`,
   `bipartiteFlippableCount_fin_eq_formula`,
   `acyclicOrientationCount_completeBipartiteGraph_deleteEdge`)**:
   Evaluates `bipartiteFlippableCount` via the four-case Stirling formula `bipartiteEdgeFlipFormula`
   (used in `TripartiteAndLocalOptimality.lean` to prove Theorem 4.6 for $a(K_{n_1-1, n_2-1, 1})$)
   and deduces $a(K_{n_1, n_2} - e) = a(K_{n_1, n_2}) - X / 2$.
4. **Numerical verification of Table 4
   (`acyclicOrientationCount_completeBipartiteGraph_deleteEdge_table_four`)**:
   Verifies all 21 entries of Appendix A Table 4 across $2 \le n_1 \le n_2 \le 7$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

- Section 4.2, Theorem 4.6 proof (flippability, consecutive-block criterion, four-case formula for
  $X$, and edge-deletion consequence $a(K_{n_1, n_2} - e) = a(K_{n_1, n_2}) - X/2$):
  `flipBipartiteArc`, `IsFlippableBipartiteEdge`, `bipartiteFlippableCount`,
  `two_mul_acyclicOrientationCount_deleteInlInr_add_flippable`,
  `isFlippableBipartiteEdge_iff_block_eq_or_succ`, `card_option_surjective_eq_same`,
  `card_option_surjective_eq_ne_add`, `card_option_surjective_eq_ne_int`,
  `bipartiteEdgeFlipFormula`, `bipartiteFlippableCount_eq_formula`,
  `bipartiteFlippableCount_fin_eq_formula`,
  `two_mul_acyclicOrientationCount_completeBipartiteGraph_deleteEdge`,
  `acyclicOrientationCount_completeBipartiteGraph_deleteEdge`.
- Appendix A, Table 4:
  `acyclicOrientationCount_completeBipartiteGraph_deleteEdge_three_three`,
  `acyclicOrientationCount_completeBipartiteGraph_deleteEdge_table_four`.
-/

public section

open Function Relation SimpleGraph

namespace Papers.arxiv_1412_3685

/-! ### 1. Single cross-part arc reversal on bipartite digraphs -/


section FlipBipartiteArc

variable {α β : Type*}

/-- Reverse the direction of arcs between `Sum.inl a` and `Sum.inr b` in a digraph `D` on `α ⊕ β`,
leaving adjacency on all other ordered vertex pairs unchanged. -/
@[expose]
def flipBipartiteArc (D : Digraph (α ⊕ β)) (a : α) (b : β) : Digraph (α ⊕ β) where
  Adj u v :=
    (s(u, v) = s(Sum.inl a, Sum.inr b) ∧ D.Adj v u) ∨
      (s(u, v) ≠ s(Sum.inl a, Sum.inr b) ∧ D.Adj u v)

/-- Definitional characterization of `Digraph.flipBipartiteArc`. -/
theorem flipBipartiteArc_def (D : Digraph (α ⊕ β)) (a : α) (b : β) :
    flipBipartiteArc D a b =
      ⟨fun u v ↦
        (s(u, v) = s(Sum.inl a, Sum.inr b) ∧ D.Adj v u) ∨
          (s(u, v) ≠ s(Sum.inl a, Sum.inr b) ∧ D.Adj u v)⟩ :=
  rfl

@[simp, grind =]
theorem flipBipartiteArc_adj_inl_inr_self (D : Digraph (α ⊕ β)) (a : α) (b : β) :
    (flipBipartiteArc D a b).Adj (Sum.inl a) (Sum.inr b) ↔ D.Adj (Sum.inr b) (Sum.inl a) := by
  simp [flipBipartiteArc]

@[simp, grind =]
theorem flipBipartiteArc_adj_inr_inl_self (D : Digraph (α ⊕ β)) (a : α) (b : β) :
    (flipBipartiteArc D a b).Adj (Sum.inr b) (Sum.inl a) ↔ D.Adj (Sum.inl a) (Sum.inr b) := by
  simp [flipBipartiteArc]

@[simp, grind =]
theorem flipBipartiteArc_adj_inl_inl (D : Digraph (α ⊕ β)) (a : α) (b : β) (a₁ a₂ : α) :
    (flipBipartiteArc D a b).Adj (Sum.inl a₁) (Sum.inl a₂) ↔ D.Adj (Sum.inl a₁) (Sum.inl a₂) := by
  simp [flipBipartiteArc]

@[simp, grind =]
theorem flipBipartiteArc_adj_inr_inr (D : Digraph (α ⊕ β)) (a : α) (b : β) (b₁ b₂ : β) :
    (flipBipartiteArc D a b).Adj (Sum.inr b₁) (Sum.inr b₂) ↔ D.Adj (Sum.inr b₁) (Sum.inr b₂) := by
  simp [flipBipartiteArc]

/-- On any vertex pair whose unordered pair differs from `s(Sum.inl a, Sum.inr b)`,
`flipBipartiteArc` leaves adjacency unchanged. -/
@[grind =]
theorem flipBipartiteArc_adj_of_ne (D : Digraph (α ⊕ β)) (a : α) (b : β) {u v : α ⊕ β}
    (hne : s(u, v) ≠ s(Sum.inl a, Sum.inr b)) :
    (flipBipartiteArc D a b).Adj u v ↔ D.Adj u v := by
  dsimp only [flipBipartiteArc]
  simp only [hne, false_and, ne_eq, not_false_eq_true, true_and, false_or]

/-- On any cross-part pair `(Sum.inl a', Sum.inr b')` with `a' ≠ a ∨ b' ≠ b`, `flipBipartiteArc`
preserves adjacency from `Sum.inl a'` to `Sum.inr b'`. -/
theorem flipBipartiteArc_adj_inl_inr_of_ne (D : Digraph (α ⊕ β)) (a : α) (b : β)
    {a' : α} {b' : β} (hne : a' ≠ a ∨ b' ≠ b) :
    (flipBipartiteArc D a b).Adj (Sum.inl a') (Sum.inr b') ↔
      D.Adj (Sum.inl a') (Sum.inr b') :=
  flipBipartiteArc_adj_of_ne D a b fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨h, _⟩
    · exact hne.elim (fun h ↦ h (Sum.inl.inj ha)) fun h ↦ h (Sum.inr.inj hb)
    · nomatch h

/-- On any cross-part pair `(Sum.inr b', Sum.inl a')` with `a' ≠ a ∨ b' ≠ b`, `flipBipartiteArc`
preserves adjacency from `Sum.inr b'` to `Sum.inl a'`. -/
theorem flipBipartiteArc_adj_inr_inl_of_ne (D : Digraph (α ⊕ β)) (a : α) (b : β)
    {a' : α} {b' : β} (hne : a' ≠ a ∨ b' ≠ b) :
    (flipBipartiteArc D a b).Adj (Sum.inr b') (Sum.inl a') ↔
      D.Adj (Sum.inr b') (Sum.inl a') :=
  flipBipartiteArc_adj_of_ne D a b fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨hb, ha⟩
    · nomatch h
    · exact hne.elim (fun h ↦ h (Sum.inl.inj ha)) fun h ↦ h (Sum.inr.inj hb)

/-- Reversing the arc between `Sum.inl a` and `Sum.inr b` twice recovers `D`. -/
@[simp, grind =]
theorem flipBipartiteArc_flipBipartiteArc (D : Digraph (α ⊕ β)) (a : α) (b : β) :
    flipBipartiteArc (flipBipartiteArc D a b) a b = D := by
  ext u v
  by_cases hp : s(u, v) = s(Sum.inl a, Sum.inr b)
  · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [flipBipartiteArc_adj_of_ne _ a b hp, flipBipartiteArc_adj_of_ne _ a b hp]

/-- Reversing the arc between `Sum.inl a` and `Sum.inr b` preserves the property of being an
orientation of any simple graph `G` on `α ⊕ β`. -/
theorem isOrientationOf_flipBipartiteArc {G : SimpleGraph (α ⊕ β)} {D : Digraph (α ⊕ β)}
    (hD : D.IsOrientationOf G) (a : α) (b : β) :
    (flipBipartiteArc D a b).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
    intro huv hvu
    by_cases hp : s(u, v) = s(Sum.inl a, Sum.inr b)
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [flipBipartiteArc_adj_inl_inr_self] at huv
        rw [flipBipartiteArc_adj_inr_inl_self] at hvu
        exact hD.isOriented.not_adj_symm hvu huv
      · rw [flipBipartiteArc_adj_inr_inl_self] at huv
        rw [flipBipartiteArc_adj_inl_inr_self] at hvu
        exact hD.isOriented.not_adj_symm hvu huv
    · have hp' : s(v, u) ≠ s(Sum.inl a, Sum.inr b) := fun h ↦ hp (Sym2.eq_swap.trans h)
      rw [flipBipartiteArc_adj_of_ne D a b hp] at huv
      rw [flipBipartiteArc_adj_of_ne D a b hp'] at hvu
      exact hD.isOriented.not_adj_symm huv hvu
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    by_cases hp : s(u, v) = s(Sum.inl a, Sum.inr b)
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [flipBipartiteArc_adj_inl_inr_self, flipBipartiteArc_adj_inr_inl_self, or_comm]
        exact ⟨fun h ↦ h.elim hD.adj_of_adj fun h' ↦ (hD.adj_of_adj h').symm,
          hD.adj_or_adj_of_adj⟩
      · rw [flipBipartiteArc_adj_inr_inl_self, flipBipartiteArc_adj_inl_inr_self, or_comm]
        exact ⟨fun h ↦ h.elim hD.adj_of_adj fun h' ↦ (hD.adj_of_adj h').symm,
          hD.adj_or_adj_of_adj⟩
    · have hp' : s(v, u) ≠ s(Sum.inl a, Sum.inr b) := fun h ↦ hp (Sym2.eq_swap.trans h)
      rw [flipBipartiteArc_adj_of_ne D a b hp, flipBipartiteArc_adj_of_ne D a b hp']
      exact ⟨fun h ↦ h.elim hD.adj_of_adj fun h' ↦ (hD.adj_of_adj h').symm,
        hD.adj_or_adj_of_adj⟩

end FlipBipartiteArc


/-! ### 2. Flippable acyclic orientations and the extension dichotomy -/


section FlippableOrientations

/-- An acyclic orientation `ρ` of `completeBipartiteGraph α β` has flippable edge
`{Sum.inl a, Sum.inr b}` if reversing the arc between `Sum.inl a` and `Sum.inr b` yields an
acyclic digraph. -/
@[expose]
def IsFlippableBipartiteEdge {α β : Type*}
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) : Prop :=
  (flipBipartiteArc ρ.toDigraph a b).IsAcyclic

/-- Definitional characterization of `SimpleGraph.AcyclicOrientation.IsFlippableBipartiteEdge`. -/
theorem isFlippableBipartiteEdge_def {α β : Type*}
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) :
    IsFlippableBipartiteEdge ρ a b = (flipBipartiteArc ρ.toDigraph a b).IsAcyclic :=
  rfl

@[simp, grind =]
theorem isFlippableBipartiteEdge_iff {α β : Type*}
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) :
    IsFlippableBipartiteEdge ρ a b ↔ (flipBipartiteArc ρ.toDigraph a b).IsAcyclic :=
  Iff.rfl

/-- Flip the arc between `Sum.inl a` and `Sum.inr b` in an acyclic orientation `ρ` of
`completeBipartiteGraph α β` given `h : IsFlippableBipartiteEdge ρ a b`. -/
@[expose]
def IsFlippableBipartiteEdge.flip {α β : Type*}
    {ρ : (completeBipartiteGraph α β).AcyclicOrientation} {a : α} {b : β}
    (h : IsFlippableBipartiteEdge ρ a b) :
    (completeBipartiteGraph α β).AcyclicOrientation where
  toDigraph := flipBipartiteArc ρ.toDigraph a b
  isOrientationOf := isOrientationOf_flipBipartiteArc ρ.isOrientationOf a b
  isAcyclic := h

@[simp, grind =]
theorem IsFlippableBipartiteEdge.flip_toDigraph {α β : Type*}
    {ρ : (completeBipartiteGraph α β).AcyclicOrientation} {a : α} {b : β}
    (h : IsFlippableBipartiteEdge ρ a b) :
    h.flip.toDigraph = flipBipartiteArc ρ.toDigraph a b :=
  rfl

/-- Flipping a flippable edge yields an orientation in which the same edge remains flippable. -/
theorem IsFlippableBipartiteEdge.isFlippableBipartiteEdge_flip {α β : Type*}
    {ρ : (completeBipartiteGraph α β).AcyclicOrientation} {a : α} {b : β}
    (h : IsFlippableBipartiteEdge ρ a b) :
    IsFlippableBipartiteEdge h.flip a b := by
  simpa using ρ.isAcyclic

@[simp, grind =]
theorem IsFlippableBipartiteEdge.flip_flip {α β : Type*}
    {ρ : (completeBipartiteGraph α β).AcyclicOrientation} {a : α} {b : β}
    (h : IsFlippableBipartiteEdge ρ a b) :
    h.isFlippableBipartiteEdge_flip.flip = ρ := by
  ext u v
  simp

/-- Flipping a flippable bipartite edge produces an acyclic orientation distinct from `ρ`. -/
theorem IsFlippableBipartiteEdge.flip_ne_self {α β : Type*}
    {ρ : (completeBipartiteGraph α β).AcyclicOrientation} {a : α} {b : β}
    (h : IsFlippableBipartiteEdge ρ a b) :
    h.flip ≠ ρ := by
  intro heq
  have hadj : (completeBipartiteGraph α β).Adj (Sum.inl a) (Sum.inr b) := by simp
  have hiff : h.flip.toDigraph.Adj (Sum.inl a) (Sum.inr b) ↔
      ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b) := by rw [heq]
  rw [h.flip_toDigraph, flipBipartiteArc_adj_inl_inr_self] at hiff
  rcases ρ.adj_iff_or_rev.mp hadj with huv | hvu
  · exact ρ.not_adj_symm huv (hiff.mpr huv)
  · exact ρ.not_adj_symm (hiff.mp hvu) hvu

/-- Finite-type instance on the subtype of acyclic orientations of `completeBipartiteGraph α β`
for which `{Sum.inl a, Sum.inr b}` is flippable. -/
noncomputable scoped instance instFintypeIsFlippableBipartiteEdge {α β : Type*}
    [Fintype α] [Fintype β] (a : α) (b : β) :
    Fintype {ρ : (completeBipartiteGraph α β).AcyclicOrientation //
      IsFlippableBipartiteEdge ρ a b} := by
  classical
  infer_instance

/-- The number of acyclic orientations of `completeBipartiteGraph α β` that remain acyclic when
the edge `{Sum.inl a, Sum.inr b}` is reversed. -/
noncomputable def bipartiteFlippableCount (α β : Type*) (a : α) (b : β) : ℕ :=
  Nat.card {ρ : (completeBipartiteGraph α β).AcyclicOrientation // IsFlippableBipartiteEdge ρ a b}

/-- Definitional characterization of `SimpleGraph.bipartiteFlippableCount`. -/
theorem bipartiteFlippableCount_def (α β : Type*) (a : α) (b : β) :
    bipartiteFlippableCount α β a b =
      Nat.card {ρ : (completeBipartiteGraph α β).AcyclicOrientation //
        IsFlippableBipartiteEdge ρ a b} := by
  rfl

/-- On finite part types `α` and `β`, `bipartiteFlippableCount α β a b` equals the `Fintype.card`
of the subtype of `(a, b)`-flippable acyclic orientations. -/
@[simp, grind =]
theorem bipartiteFlippableCount_eq_fintype_card (α β : Type*) [Fintype α] [Fintype β]
    (a : α) (b : β) :
    bipartiteFlippableCount α β a b =
      Fintype.card {ρ : (completeBipartiteGraph α β).AcyclicOrientation //
        IsFlippableBipartiteEdge ρ a b} :=
  Nat.card_eq_fintype_card

private def flipBipartiteArcCongrIso {α₁ β₁ α₂ β₂ : Type*}
    (ea : α₁ ≃ α₂) (eb : β₁ ≃ β₂)
    (ρ : (completeBipartiteGraph α₁ β₁).AcyclicOrientation) (a : α₁) (b : β₁) :
    (flipBipartiteArc ρ.toDigraph a b).Iso
      (flipBipartiteArc ((completeBipartiteGraphCongr ea eb).mapAcyclicOrientation ρ).toDigraph
        (ea a) (eb b)) where
  toEquiv := (completeBipartiteGraphCongr ea eb).toEquiv
  map_rel_iff' := by
    intro u v
    let φ := completeBipartiteGraphCongr ea eb
    let e := φ.toEquiv
    have hsym : s(e u, e v) = s(Sum.inl (ea a), Sum.inr (eb b)) ↔
        s(u, v) = s(Sum.inl a, Sum.inr b) := by
      rcases u with a' | b' <;> rcases v with a'' | b'' <;> simp [e, φ]
    change (s(e u, e v) = s(Sum.inl (ea a), Sum.inr (eb b)) ∧
        (φ.mapAcyclicOrientation ρ).toDigraph.Adj (e v) (e u)) ∨
      (s(e u, e v) ≠ s(Sum.inl (ea a), Sum.inr (eb b)) ∧
        (φ.mapAcyclicOrientation ρ).toDigraph.Adj (e u) (e v)) ↔ _
    simp only [ne_eq, hsym, Iso.mapAcyclicOrientation_adj]
    change _ ∧ ρ.toDigraph.Adj (e.symm (e v)) (e.symm (e u)) ∨
      _ ∧ ρ.toDigraph.Adj (e.symm (e u)) (e.symm (e v)) ↔ _
    simp only [e.symm_apply_apply]
    rfl

/-- Equivalence between flippable acyclic orientations induced by bijections `ea : α₁ ≃ α₂` and
`eb : β₁ ≃ β₂` on the bipartite parts. -/
def bipartiteFlippableEquivOfEquiv {α₁ β₁ α₂ β₂ : Type*}
    (ea : α₁ ≃ α₂) (eb : β₁ ≃ β₂) (a : α₁) (b : β₁) :
    {ρ : (completeBipartiteGraph α₁ β₁).AcyclicOrientation // IsFlippableBipartiteEdge ρ a b} ≃
      {ρ : (completeBipartiteGraph α₂ β₂).AcyclicOrientation //
        IsFlippableBipartiteEdge ρ (ea a) (eb b)} where
  toFun ρ :=
    ⟨(completeBipartiteGraphCongr ea eb).mapAcyclicOrientation ρ.1,
      (flipBipartiteArcCongrIso ea eb ρ.1 a b).isAcyclic_iff.mp ρ.2⟩
  invFun ρ :=
    ⟨(completeBipartiteGraphCongr ea eb).symm.mapAcyclicOrientation ρ.1, by
      have hsym : (completeBipartiteGraphCongr ea eb).symm =
          completeBipartiteGraphCongr ea.symm eb.symm := by
        ext x; rcases x with x | y <;> rfl
      rw [hsym, isFlippableBipartiteEdge_iff]
      have hiso := flipBipartiteArcCongrIso ea.symm eb.symm ρ.1 (ea a) (eb b)
      have hacyc := hiso.isAcyclic_iff.mp ρ.2
      simpa using hacyc⟩
  left_inv ρ := by ext u v; simp
  right_inv ρ := by ext u v; simp

/-- The number of acyclic orientations of `completeBipartiteGraph α β` with flippable edge
`{Sum.inl a, Sum.inr b}` is independent of the chosen vertices `a : α` and `b : β`. -/
theorem bipartiteFlippableCount_eq (α β : Type*) (a₁ a₂ : α) (b₁ b₂ : β) :
    bipartiteFlippableCount α β a₁ b₁ = bipartiteFlippableCount α β a₂ b₂ := by
  classical
  have eqv := bipartiteFlippableEquivOfEquiv (Equiv.swap a₁ a₂) (Equiv.swap b₁ b₂) a₁ b₁
  simp only [Equiv.swap_apply_left] at eqv
  exact Nat.card_congr eqv

/-! ### 3. Extension dichotomy and $2 a(K_{n_1, n_2} - e) + X = 2 a(K_{n_1, n_2})$ -/

private def restrBipartiteEdge {α β : Type*} (a : α) (b : β)
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    ((completeBipartiteGraph α β).deleteEdges {s(Sum.inl a, Sum.inr b)}).AcyclicOrientation where
  toDigraph := ⟨fun x y ↦ ρ.toDigraph.Adj x y ∧ s(x, y) ≠ s(Sum.inl a, Sum.inr b)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact fun ⟨h₁, _⟩ h₂ _ ↦ ρ.not_adj_symm h₁ h₂
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, deleteEdges_adj,
        Set.mem_singleton_iff]
      refine ⟨?_, fun ⟨hxy, hne⟩ ↦ ?_⟩
      · rintro (⟨hxy, hne⟩ | ⟨hyx, hne⟩)
        · exact ⟨ρ.adj_of_toDigraph_adj hxy, hne⟩
        · exact ⟨(ρ.adj_of_toDigraph_adj hyx).symm, fun hp ↦ hne (Sym2.eq_swap.trans hp)⟩
      · rcases ρ.adj_iff_or_rev.mp hxy with h | h
        exacts [.inl ⟨h, hne⟩, .inr ⟨h, fun hp ↦ hne (Sym2.eq_swap.trans hp)⟩]
  isAcyclic := ρ.isAcyclic.anti fun _ _ h ↦ h.1

private lemma restrBipartiteEdge_flip {α β : Type*} {a : α} {b : β}
    {ρ : (completeBipartiteGraph α β).AcyclicOrientation}
    (h : IsFlippableBipartiteEdge ρ a b) :
    restrBipartiteEdge a b h.flip = restrBipartiteEdge a b ρ := by
  ext x y
  change (h.flip.toDigraph.Adj x y ∧ s(x, y) ≠ s(Sum.inl a, Sum.inr b)) ↔
    (ρ.toDigraph.Adj x y ∧ s(x, y) ≠ s(Sum.inl a, Sum.inr b))
  refine and_congr_left fun hne ↦ ?_
  exact flipBipartiteArc_adj_of_ne ρ.toDigraph a b hne

private lemma eq_or_toDigraph_eq_flip_of_restr_eq {α β : Type*} {a : α} {b : β}
    {ρ₁ ρ₂ : (completeBipartiteGraph α β).AcyclicOrientation}
    (hrestr : restrBipartiteEdge a b ρ₁ = restrBipartiteEdge a b ρ₂) :
    ρ₁ = ρ₂ ∨ ρ₂.toDigraph = flipBipartiteArc ρ₁.toDigraph a b := by
  have hadj_cb : (completeBipartiteGraph α β).Adj (Sum.inl a) (Sum.inr b) := by simp
  have hsame {x y : α ⊕ β} (hne : s(x, y) ≠ s(Sum.inl a, Sum.inr b)) :
      ρ₁.toDigraph.Adj x y ↔ ρ₂.toDigraph.Adj x y := by
    have hiff : (restrBipartiteEdge a b ρ₁).toDigraph.Adj x y ↔
        (restrBipartiteEdge a b ρ₂).toDigraph.Adj x y := by rw [hrestr]
    dsimp only [restrBipartiteEdge] at hiff
    exact ⟨fun h ↦ (hiff.mp ⟨h, hne⟩).1, fun h ↦ (hiff.mpr ⟨h, hne⟩).1⟩
  by_cases hdir : ρ₁.toDigraph.Adj (Sum.inl a) (Sum.inr b) ↔
      ρ₂.toDigraph.Adj (Sum.inl a) (Sum.inr b)
  · left
    ext x y
    by_cases hp : s(x, y) = s(Sum.inl a, Sum.inr b)
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdir
      · exact ⟨fun h₁ ↦ (ρ₂.adj_iff_or_rev.mp hadj_cb).resolve_left
            (fun h₂ ↦ ρ₁.not_adj_symm (hdir.mpr h₂) h₁),
          fun h₂ ↦ (ρ₁.adj_iff_or_rev.mp hadj_cb).resolve_left
            (fun h₁ ↦ ρ₂.not_adj_symm (hdir.mp h₁) h₂)⟩
    · exact hsame hp
  · right
    ext x y
    by_cases hp : s(x, y) = s(Sum.inl a, Sum.inr b)
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [flipBipartiteArc_adj_inl_inr_self]
        rcases ρ₁.adj_iff_or_rev.mp hadj_cb with h₁ | h₁ <;>
          rcases ρ₂.adj_iff_or_rev.mp hadj_cb with h₂ | h₂
        · exact False.elim (hdir (iff_of_true h₁ h₂))
        · exact iff_of_false (ρ₂.not_adj_symm h₂) (ρ₁.not_adj_symm h₁)
        · exact iff_of_true h₂ h₁
        · exact False.elim (hdir (iff_of_false (ρ₁.not_adj_symm h₁) (ρ₂.not_adj_symm h₂)))
      · rw [flipBipartiteArc_adj_inr_inl_self]
        rcases ρ₁.adj_iff_or_rev.mp hadj_cb with h₁ | h₁ <;>
          rcases ρ₂.adj_iff_or_rev.mp hadj_cb with h₂ | h₂
        · exact False.elim (hdir (iff_of_true h₁ h₂))
        · exact iff_of_true h₂ h₁
        · exact iff_of_false (ρ₂.not_adj_symm h₂) (ρ₁.not_adj_symm h₁)
        · exact False.elim (hdir (iff_of_false (ρ₁.not_adj_symm h₁) (ρ₂.not_adj_symm h₂)))
    · rw [flipBipartiteArc_adj_of_ne ρ₁.toDigraph a b hp]
      exact (hsame hp).symm

private lemma restrBipartiteEdge_surjective {α β : Type*} (a : α) (b : β) :
    Surjective (restrBipartiteEdge a b) := by
  intro σ
  let u : α ⊕ β := Sum.inl a
  let v : α ⊕ β := Sum.inr b
  have hnot_both : ¬ ReflTransGen σ.toDigraph.Adj v u ∨ ¬ ReflTransGen σ.toDigraph.Adj u v := by
    by_contra! hboth
    have heq := σ.isAcyclic.eq_of_reflTransGen hboth.2 hboth.1
    nomatch heq
  have horient {x₀ y₀ : α ⊕ β} (hpair : s(x₀, y₀) = s(u, v)) :
      (σ.toDigraph ⊔ ⟨fun x y ↦ x = x₀ ∧ y = y₀⟩).IsOrientationOf
        (completeBipartiteGraph α β) := by
    have hne : x₀ ≠ y₀ := by
      intro h; subst h
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact absurd (h1.symm.trans h2) (by simp [u, v])
    have hno : ¬ ((completeBipartiteGraph α β).deleteEdges {s(u, v)}).Adj x₀ y₀ := by
      simp [hpair]
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.sup_adj, Digraph.bot_adj,
        iff_false, not_and]
      rintro (hxy | ⟨rfl, rfl⟩) (hyx | ⟨hy, hx⟩)
      · exact σ.not_adj_symm hxy hyx
      · subst hy hx; exact hno (σ.adj_of_toDigraph_adj hxy).symm
      · exact hno (σ.adj_of_toDigraph_adj hyx).symm
      · exact hne hy.symm
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      refine ⟨?_, fun hxy ↦ ?_⟩
      · rintro ((hxy | ⟨rfl, rfl⟩) | (hyx | ⟨rfl, rfl⟩))
        · exact (deleteEdges_adj.mp (σ.adj_of_toDigraph_adj hxy)).1
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u, v]
        · exact (deleteEdges_adj.mp (σ.adj_of_toDigraph_adj hyx)).1.symm
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u, v]
      · by_cases hp : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp (hp.trans hpair.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.inl (.inr ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)]
        · exact (σ.adj_iff_or_rev.mp (deleteEdges_adj.mpr ⟨hxy, hp⟩)).elim
            (fun h ↦ .inl (.inl h)) fun h ↦ .inr (.inl h)
  rcases hnot_both with hvu | huv
  · refine ⟨⟨_, horient rfl, (σ.isAcyclic.sup_single_iff u v).mpr hvu⟩, ?_⟩
    ext x y
    change ((σ.toDigraph.Adj x y ∨ (x = u ∧ y = v)) ∧ s(x, y) ≠ s(u, v)) ↔ σ.toDigraph.Adj x y
    exact ⟨fun ⟨hor, hp⟩ ↦ hor.resolve_right fun ⟨hx, hy⟩ ↦ hp (by rw [hx, hy]),
      fun hxy ↦ ⟨.inl hxy, (deleteEdges_adj.mp (σ.adj_of_toDigraph_adj hxy)).2⟩⟩
  · refine ⟨⟨_, horient Sym2.eq_swap, (σ.isAcyclic.sup_single_iff v u).mpr huv⟩, ?_⟩
    ext x y
    change ((σ.toDigraph.Adj x y ∨ (x = v ∧ y = u)) ∧ s(x, y) ≠ s(u, v)) ↔ σ.toDigraph.Adj x y
    exact ⟨fun ⟨hor, hp⟩ ↦ hor.resolve_right fun ⟨hx, hy⟩ ↦ hp (by rw [hx, hy, Sym2.eq_swap]),
      fun hxy ↦ ⟨.inl hxy, (deleteEdges_adj.mp (σ.adj_of_toDigraph_adj hxy)).2⟩⟩

/-- Extension-dichotomy relation between acyclic orientations of `completeBipartiteGraph α β` with
one edge `{Sum.inl a, Sum.inr b}` deleted and flippable acyclic orientations of
`completeBipartiteGraph α β`:
`2 * a(K_{α, β} - {a, b}) + bipartiteFlippableCount α β a b = 2 * a(K_{α, β})`. -/
theorem two_mul_acyclicOrientationCount_deleteInlInr_add_flippable (α β : Type*)
    [Finite α] [Finite β] (a : α) (b : β) :
    2 * ((completeBipartiteGraph α β).deleteEdges
        {s(Sum.inl a, Sum.inr b)}).acyclicOrientationCount +
      bipartiteFlippableCount α β a b =
    2 * (completeBipartiteGraph α β).acyclicOrientationCount := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  let G := completeBipartiteGraph α β
  let H := G.deleteEdges {s(Sum.inl a, Sum.inr b)}
  let U := {ρ : G.AcyclicOrientation // ¬ IsFlippableBipartiteEdge ρ a b}
  let Fpos := {ρ : G.AcyclicOrientation //
    IsFlippableBipartiteEdge ρ a b ∧ ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b)}
  let Fneg := {ρ : G.AcyclicOrientation //
    IsFlippableBipartiteEdge ρ a b ∧ ρ.toDigraph.Adj (Sum.inr b) (Sum.inl a)}
  have hadj_cb : G.Adj (Sum.inl a) (Sum.inr b) := by simp [G]
  let eqvFlipPosNeg : Fpos ≃ Fneg :=
    { toFun := fun ⟨ρ, hf, hadj⟩ ↦
        ⟨hf.flip, hf.isFlippableBipartiteEdge_flip, by simpa using hadj⟩
      invFun := fun ⟨ρ, hf, hadj⟩ ↦
        ⟨hf.flip, hf.isFlippableBipartiteEdge_flip, by simpa using hadj⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp) }
  let eqvFlippable :
      {ρ : G.AcyclicOrientation // IsFlippableBipartiteEdge ρ a b} ≃ Fpos ⊕ Fneg :=
    { toFun := fun ⟨ρ, hf⟩ ↦
        if hadj : ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b) then .inl ⟨ρ, hf, hadj⟩
        else .inr ⟨ρ, hf, (ρ.adj_iff_or_rev.mp hadj_cb).resolve_left hadj⟩
      invFun := Sum.elim (fun ⟨ρ, hf, _⟩ ↦ ⟨ρ, hf⟩) (fun ⟨ρ, hf, _⟩ ↦ ⟨ρ, hf⟩)
      left_inv := fun ⟨ρ, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨ρ, _, hadj⟩ | ⟨ρ, _, hadj⟩)
        · dsimp only [Sum.elim_inl]; split_ifs; rfl
        · dsimp only [Sum.elim_inr]
          have hn : ¬ ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b) := fun h ↦ ρ.not_adj_symm h hadj
          split_ifs; rfl }
  let eqvAll : G.AcyclicOrientation ≃ U ⊕ (Fpos ⊕ Fneg) :=
    { toFun := fun ρ ↦
        if hf : IsFlippableBipartiteEdge ρ a b then .inr (eqvFlippable ⟨ρ, hf⟩)
        else .inl ⟨ρ, hf⟩
      invFun := Sum.elim Subtype.val (Subtype.val ∘ eqvFlippable.symm)
      left_inv := fun ρ ↦ by
        dsimp only
        split_ifs with hf
        · simp
        · rfl
      right_inv := by
        rintro (⟨ρ, hnf⟩ | s)
        · dsimp only [Sum.elim_inl]; split_ifs; rfl
        · obtain ⟨⟨ρ, hf⟩, rfl⟩ := eqvFlippable.surjective s
          dsimp only [Sum.elim_inr, Function.comp_apply]
          rw [Equiv.symm_apply_apply]
          dsimp only
          split_ifs; rfl }
  let toH : U ⊕ Fpos → H.AcyclicOrientation :=
    Sum.elim (fun ρ ↦ restrBipartiteEdge a b ρ.1) (fun ρ ↦ restrBipartiteEdge a b ρ.1)
  have hbijH : Bijective toH := by
    refine ⟨?_, ?_⟩
    · rintro (⟨ρ₁, hnf₁⟩ | ⟨ρ₁, hf₁, hadj₁⟩) (⟨ρ₂, hnf₂⟩ | ⟨ρ₂, hf₂, hadj₂⟩) heq
      · dsimp only [toH, Sum.elim_inl] at heq
        rcases eq_or_toDigraph_eq_flip_of_restr_eq heq with rfl | hfl
        · rfl
        · exact False.elim (hnf₁ (by
            rw [isFlippableBipartiteEdge_iff, ← hfl]
            exact ρ₂.isAcyclic))
      · dsimp only [toH, Sum.elim_inl, Sum.elim_inr] at heq
        rcases eq_or_toDigraph_eq_flip_of_restr_eq heq with rfl | hfl
        · exact False.elim (hnf₁ hf₂)
        · exact False.elim (hnf₁ (by
            rw [isFlippableBipartiteEdge_iff, ← hfl]
            exact ρ₂.isAcyclic))
      · dsimp only [toH, Sum.elim_inl, Sum.elim_inr] at heq
        rcases eq_or_toDigraph_eq_flip_of_restr_eq heq with rfl | hfl
        · exact False.elim (hnf₂ hf₁)
        · exact False.elim (hnf₂ (by
            rw [isFlippableBipartiteEdge_iff, hfl,
              flipBipartiteArc_flipBipartiteArc]
            exact ρ₁.isAcyclic))
      · dsimp only [toH, Sum.elim_inr] at heq
        rcases eq_or_toDigraph_eq_flip_of_restr_eq heq with rfl | hfl
        · rfl
        · have hadj₂' : (flipBipartiteArc ρ₁.toDigraph a b).Adj (Sum.inl a) (Sum.inr b) :=
            hfl ▸ hadj₂
          rw [flipBipartiteArc_adj_inl_inr_self] at hadj₂'
          exact False.elim (ρ₁.not_adj_symm hadj₁ hadj₂')
    · intro σ
      obtain ⟨ρ, rfl⟩ := restrBipartiteEdge_surjective a b σ
      by_cases hf : IsFlippableBipartiteEdge ρ a b
      · rcases ρ.adj_iff_or_rev.mp hadj_cb with hadj | hrev
        · exact ⟨.inr ⟨ρ, hf, hadj⟩, rfl⟩
        · exact ⟨.inr ⟨hf.flip, hf.isFlippableBipartiteEdge_flip, by simpa using hrev⟩,
            restrBipartiteEdge_flip hf⟩
      · exact ⟨.inl ⟨ρ, hf⟩, rfl⟩
  have hcG : G.acyclicOrientationCount =
      Nat.card U + (Nat.card Fpos + Nat.card Fneg) := by
    rw [acyclicOrientationCount_def, Nat.card_congr eqvAll, Nat.card_sum, Nat.card_sum]
  have hcX : bipartiteFlippableCount α β a b = Nat.card Fpos + Nat.card Fneg := by
    rw [bipartiteFlippableCount_def, Nat.card_congr eqvFlippable, Nat.card_sum]
  have hcPN : Nat.card Fpos = Nat.card Fneg := Nat.card_congr eqvFlipPosNeg
  have hcH : H.acyclicOrientationCount = Nat.card U + Nat.card Fpos := by
    rw [acyclicOrientationCount_def, ← Nat.card_congr (Equiv.ofBijective toH hbijH), Nat.card_sum]
  change 2 * H.acyclicOrientationCount + bipartiteFlippableCount α β a b =
    2 * G.acyclicOrientationCount
  omega

end FlippableOrientations

/-! ### 4. Consecutive-block characterization in `BipartiteBlockCode` -/

section ConsecutiveBlockCriterion

private lemma isFlippableBipartiteEdge_of_height {α β : Type*}
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β)
    (hL : α → ℕ) (hR : β → ℕ)
    (hne : ∀ (a' : α) (b' : β), hL a' ≠ hR b')
    (hflip_ab : hL a < hR b ↔ ρ.toDigraph.Adj (Sum.inr b) (Sum.inl a))
    (hsame : ∀ (a' : α) (b' : β), (a' ≠ a ∨ b' ≠ b) →
      (hL a' < hR b' ↔ ρ.toDigraph.Adj (Sum.inl a') (Sum.inr b'))) :
    IsFlippableBipartiteEdge ρ a b := by
  have hadj_cb : ∀ (a' : α) (b' : β),
      (completeBipartiteGraph α β).Adj (Sum.inl a') (Sum.inr b') := fun _ _ ↦ by simp
  have hadj_sep : ∀ ⦃u v : α ⊕ β⦄, (completeBipartiteGraph α β).Adj u v →
      Sum.elim hL hR u < Sum.elim hL hR v ∨ Sum.elim hL hR v < Sum.elim hL hR u := by
    rintro (a' | b') (a'' | b'') huv
    · simp at huv
    · exact lt_or_gt_of_ne (hne a' b'')
    · exact lt_or_gt_of_ne (hne a'' b').symm
    · simp at huv
  have hdig : (AcyclicOrientation.ofHeight (completeBipartiteGraph α β)
      (Sum.elim hL hR) hadj_sep).toDigraph = flipBipartiteArc ρ.toDigraph a b := by
    classical
    ext u v
    rcases u with a' | b' <;> rcases v with a'' | b''
    · simp only [AcyclicOrientation.ofHeight_adj_iff, flipBipartiteArc_adj_inl_inl]
      exact iff_of_false (fun ⟨h, _⟩ ↦ by simp at h) fun h ↦ by
        have := ρ.adj_of_toDigraph_adj h; simp at this
    · simp only [AcyclicOrientation.ofHeight_adj_iff, hadj_cb a' b'', true_and, Sum.elim_inl,
        Sum.elim_inr]
      by_cases hab : a' = a ∧ b'' = b
      · rcases hab with ⟨rfl, rfl⟩
        rw [flipBipartiteArc_adj_inl_inr_self]
        exact hflip_ab
      · have hne' : a' ≠ a ∨ b'' ≠ b := not_and_or.mp hab
        rw [flipBipartiteArc_adj_inl_inr_of_ne ρ.toDigraph a b hne']
        exact hsame a' b'' hne'
    · simp only [AcyclicOrientation.ofHeight_adj_iff, (hadj_cb a'' b').symm, true_and,
        Sum.elim_inl, Sum.elim_inr]
      have hgt_iff (x y : ℕ) (hxy : x ≠ y) : y < x ↔ ¬ x < y :=
        ⟨not_lt_of_gt, fun hnot ↦ lt_of_le_of_ne (le_of_not_gt hnot) hxy.symm⟩
      rw [hgt_iff (hL a'') (hR b') (hne a'' b')]
      by_cases hab : a'' = a ∧ b' = b
      · rcases hab with ⟨rfl, rfl⟩
        rw [flipBipartiteArc_adj_inr_inl_self, hflip_ab]
        exact ⟨fun hnot ↦ (ρ.adj_iff_or_rev.mp (hadj_cb a'' b')).resolve_right hnot,
          fun hfwd hrev ↦ ρ.not_adj_symm hfwd hrev⟩
      · have hne' : a'' ≠ a ∨ b' ≠ b := not_and_or.mp hab
        rw [flipBipartiteArc_adj_inr_inl_of_ne ρ.toDigraph a b hne', hsame a'' b' hne']
        exact ⟨fun hnot ↦ (ρ.adj_iff_or_rev.mp (hadj_cb a'' b')).resolve_left hnot,
          fun hrev hfwd ↦ ρ.not_adj_symm hfwd hrev⟩
    · simp only [AcyclicOrientation.ofHeight_adj_iff, flipBipartiteArc_adj_inr_inr]
      exact iff_of_false (fun ⟨h, _⟩ ↦ by simp at h) fun h ↦ by
        have := ρ.adj_of_toDigraph_adj h; simp at this
  rw [isFlippableBipartiteEdge_iff, ← hdig]
  exact (AcyclicOrientation.ofHeight (completeBipartiteGraph α β)
    (Sum.elim hL hR) hadj_sep).isAcyclic

/-- **Consecutive-block flippability criterion**: an acyclic orientation `ρ` of
`completeBipartiteGraph α β` remains acyclic upon flipping `{Sum.inl a, Sum.inr b}` if and only if,
in its alternating-interval block code `c := completeBipartiteBlockEquiv ρ`, the block index of
`some a` equals either `(c.g (some b) : ℕ)` or `(c.g (some b) : ℕ) + 1`. -/
theorem isFlippableBipartiteEdge_iff_block_eq_or_succ {α β : Type*}
    [Fintype α] [Fintype β] (ρ : (completeBipartiteGraph α β).AcyclicOrientation)
    (a : α) (b : β) :
    IsFlippableBipartiteEdge ρ a b ↔
      ((completeBipartiteBlockEquiv ρ).f (some a) : ℕ) =
        ((completeBipartiteBlockEquiv ρ).g (some b) : ℕ) ∨
      ((completeBipartiteBlockEquiv ρ).f (some a) : ℕ) =
        ((completeBipartiteBlockEquiv ρ).g (some b) : ℕ) + 1 := by
  classical
  have hf_le_g (a' : α) (b' : β) :
      ρ.toDigraph.Adj (Sum.inl a') (Sum.inr b') ↔
        ((completeBipartiteBlockEquiv ρ).f (some a') : ℕ) ≤
          ((completeBipartiteBlockEquiv ρ).g (some b') : ℕ) := by
    rw [← completeBipartiteBlockEquiv_f_le_g_iff, Fin.le_def]
  have hg_lt_f (a' : α) (b' : β) :
      ρ.toDigraph.Adj (Sum.inr b') (Sum.inl a') ↔
        ((completeBipartiteBlockEquiv ρ).g (some b') : ℕ) <
          ((completeBipartiteBlockEquiv ρ).f (some a') : ℕ) := by
    rw [← completeBipartiteBlockEquiv_g_lt_f_iff, Fin.lt_def]
  set c := completeBipartiteBlockEquiv ρ
  constructor
  · intro hflip
    rw [isFlippableBipartiteEdge_iff] at hflip
    by_contra hnot
    have hlt_or_gt : (c.f (some a) : ℕ) < (c.g (some b) : ℕ) ∨
        (c.g (some b) : ℕ) + 1 < (c.f (some a) : ℕ) := by omega
    rcases hlt_or_gt with hlt | hgt
    · let i : ℕ := (c.f (some a) : ℕ)
      have hi_lt_g : i < (c.g (some b) : ℕ) := hlt
      have hg_lt : (c.g (some b) : ℕ) < c.j.1 + 1 := (c.g (some b)).isLt
      obtain ⟨x, hx⟩ := c.surjective_f ⟨i + 1, by omega⟩
      cases x with
      | none =>
        have h0 : (c.f none : ℕ) = 0 := by rw [c.f_none]; rfl
        rw [hx] at h0; dsimp only at h0; omega
      | some a' =>
        have ha'_val : (c.f (some a') : ℕ) = i + 1 := congrArg Fin.val hx
        have ha'_ne : a' ≠ a := fun heq ↦ by subst heq; omega
        obtain ⟨y, hy⟩ := c.surjective_g (c.f (some a))
        cases y with
        | none =>
          have hj : (c.g none : ℕ) = c.j.1 := by rw [c.g_none, Fin.val_last]
          rw [hy] at hj; omega
        | some b' =>
          have hb'_val : (c.g (some b') : ℕ) = i := congrArg Fin.val hy
          have hb'_ne : b' ≠ b := fun heq ↦ by subst heq; omega
          have h1 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inl a) (Sum.inr b') := by
            rw [flipBipartiteArc_adj_inl_inr_of_ne ρ.toDigraph a b (.inr hb'_ne), hf_le_g]; omega
          have h2 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inr b') (Sum.inl a') := by
            rw [flipBipartiteArc_adj_inr_inl_of_ne ρ.toDigraph a b (.inl ha'_ne), hg_lt_f]; omega
          have h3 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inl a') (Sum.inr b) := by
            rw [flipBipartiteArc_adj_inl_inr_of_ne ρ.toDigraph a b (.inl ha'_ne), hf_le_g]; omega
          have h4 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inr b) (Sum.inl a) := by
            rw [flipBipartiteArc_adj_inr_inl_self, hf_le_g]; omega
          exact hflip (Sum.inl a) ((((TransGen.single h1).tail h2).tail h3).tail h4)
    · let r : ℕ := (c.g (some b) : ℕ)
      have hr_lt_f : r + 1 < (c.f (some a) : ℕ) := hgt
      have hf_lt : (c.f (some a) : ℕ) < c.j.1 + 1 := (c.f (some a)).isLt
      let idx : Fin (c.j.1 + 1) := ⟨r + 1, by omega⟩
      obtain ⟨x, hx⟩ := c.surjective_f idx
      cases x with
      | none =>
        have h0 : (c.f none : ℕ) = 0 := by rw [c.f_none]; rfl
        rw [hx] at h0; dsimp only [idx] at h0; omega
      | some a' =>
        have ha'_val : (c.f (some a') : ℕ) = r + 1 := congrArg Fin.val hx
        have ha'_ne : a' ≠ a := fun heq ↦ by subst heq; omega
        obtain ⟨y, hy⟩ := c.surjective_g idx
        cases y with
        | none =>
          have hj : (c.g none : ℕ) = c.j.1 := by rw [c.g_none, Fin.val_last]
          rw [hy] at hj; dsimp only [idx] at hj; omega
        | some b' =>
          have hb'_val : (c.g (some b') : ℕ) = r + 1 := congrArg Fin.val hy
          have hb'_ne : b' ≠ b := fun heq ↦ by subst heq; omega
          have h1 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inr b) (Sum.inl a') := by
            rw [flipBipartiteArc_adj_inr_inl_of_ne ρ.toDigraph a b (.inl ha'_ne), hg_lt_f]; omega
          have h2 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inl a') (Sum.inr b') := by
            rw [flipBipartiteArc_adj_inl_inr_of_ne ρ.toDigraph a b (.inl ha'_ne), hf_le_g]; omega
          have h3 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inr b') (Sum.inl a) := by
            rw [flipBipartiteArc_adj_inr_inl_of_ne ρ.toDigraph a b (.inr hb'_ne), hg_lt_f]; omega
          have h4 : (flipBipartiteArc ρ.toDigraph a b).Adj (Sum.inl a) (Sum.inr b) := by
            rw [flipBipartiteArc_adj_inl_inr_self, hg_lt_f]; omega
          exact hflip (Sum.inr b) ((((TransGen.single h1).tail h2).tail h3).tail h4)
  · rintro (heq | hsucc)
    · let r : ℕ := (c.g (some b) : ℕ)
      refine isFlippableBipartiteEdge_of_height ρ a b
        (fun a' ↦ if a' = a then 10 * r + 3 else 10 * (c.f (some a') : ℕ) + 1)
        (fun b' ↦ if b' = b then 10 * r + 2 else 10 * (c.g (some b') : ℕ) + 4)
        (fun a' b' ↦ by split_ifs <;> omega)
        (by rw [hg_lt_f]; simp only [↓reduceIte]; omega)
        (fun a' b' hne' ↦ ?_)
      rw [hf_le_g]
      by_cases ha : a' = a <;> by_cases hb : b' = b
      · exact False.elim (hne'.elim (fun h ↦ h ha) fun h ↦ h hb)
      · subst ha; simp only [↓reduceIte, hb]; omega
      · subst hb; simp only [↓reduceIte, ha]; omega
      · simp only [↓reduceIte, ha, hb]; omega
    · let r : ℕ := (c.g (some b) : ℕ)
      refine isFlippableBipartiteEdge_of_height ρ a b
        (fun a' ↦ if a' = a then 10 * r + 7 else 10 * (c.f (some a') : ℕ) + 1)
        (fun b' ↦ if b' = b then 10 * r + 8 else 10 * (c.g (some b') : ℕ) + 6)
        (fun a' b' ↦ by split_ifs <;> omega)
        (by rw [hg_lt_f]; simp only [↓reduceIte]; omega)
        (fun a' b' hne' ↦ ?_)
      rw [hf_le_g]
      by_cases ha : a' = a <;> by_cases hb : b' = b
      · exact False.elim (hne'.elim (fun h ↦ h ha) fun h ↦ h hb)
      · subst ha; simp only [↓reduceIte, hb]; omega
      · subst hb; simp only [↓reduceIte, ha]; omega
      · simp only [↓reduceIte, ha, hb]; omega

end ConsecutiveBlockCriterion


/-! ### 5. Pinned-option surjection fiber counts -/

section OptionSurjectionFibers

/-- On a finite type `γ` with distinguished element `x₀ : γ`, the number of surjective maps
`f : Option γ → Fin (k + 1)` assigning both `none` and `some x₀` to the same block `d` equals
`k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1)`. -/
theorem card_option_surjective_eq_same {γ : Type*} [Fintype γ] (x₀ : γ) (k : ℕ)
    (d : Fin (k + 1)) :
    Nat.card {f : Option γ → Fin (k + 1) // Surjective f ∧ f none = d ∧ f (some x₀) = d} =
      k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1) := by
  let eqv :
      {f : Option γ → Fin (k + 1) // Surjective f ∧ f none = d ∧ f (some x₀) = d} ≃
        {f' : γ → Fin (k + 1) // Surjective f' ∧ f' x₀ = d} :=
    { toFun := fun ⟨f, hsurj, hnone, hsome⟩ ↦
        ⟨fun x ↦ f (some x), fun i ↦ by
          obtain ⟨y, hy⟩ := hsurj i
          cases y with
          | none => exact ⟨x₀, hsome.trans (hnone.symm.trans hy)⟩
          | some x => exact ⟨x, hy⟩, hsome⟩
      invFun := fun ⟨f', hsurj', hx₀⟩ ↦
        ⟨Option.elim' d f', fun i ↦ by
          obtain ⟨x, hx⟩ := hsurj' i
          exact ⟨some x, hx⟩, rfl, hx₀⟩
      left_inv := fun ⟨f, _, hnone, _⟩ ↦ Subtype.ext (funext fun y ↦ by
        cases y with
        | none => exact hnone.symm
        | some x => rfl)
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr eqv, natCard_surjective_eq_at]

/-- Additive `ℕ` identity for the number of surjective maps `f : Option γ → Fin (m + 2)` sending
`none` to `d` and `some x₀` to a prescribed block `i ≠ d`:
`m! * S(|γ|, m + 2) + |fiber(i)| = m! * S(|γ| + 1, m + 2)`. -/
theorem card_option_surjective_eq_ne_add {γ : Type*} [Fintype γ] (x₀ : γ) (m : ℕ)
    {d i : Fin (m + 2)} (hi : i ≠ d) :
    m.factorial * Nat.stirlingSecond (Fintype.card γ) (m + 2) +
      Nat.card {f : Option γ → Fin (m + 2) // Surjective f ∧ f none = d ∧ f (some x₀) = i} =
    m.factorial * Nat.stirlingSecond (Fintype.card γ + 1) (m + 2) := by
  classical
  let fib (j : Fin (m + 2)) :=
    {f : Option γ → Fin (m + 2) // Surjective f ∧ f none = d ∧ f (some x₀) = j}
  have hswap {j : Fin (m + 2)} (hj : j ≠ d) : Nat.card (fib j) = Nat.card (fib i) := by
    refine Nat.card_congr
      { toFun := fun ⟨f, hs, hn, hx⟩ ↦
          ⟨Equiv.swap j i ∘ f, (Equiv.swap j i).surjective.comp hs,
            by simp [hn, Equiv.swap_apply_of_ne_of_ne hj.symm hi.symm], by simp [hx]⟩
        invFun := fun ⟨f, hs, hn, hx⟩ ↦
          ⟨Equiv.swap j i ∘ f, (Equiv.swap j i).surjective.comp hs,
            by simp [hn, Equiv.swap_apply_of_ne_of_ne hj.symm hi.symm], by simp [hx]⟩
        left_inv := fun ⟨f, _, _, _⟩ ↦ Subtype.ext (funext fun y ↦ by simp)
        right_inv := fun ⟨f, _, _, _⟩ ↦ Subtype.ext (funext fun y ↦ by simp) }
  let splitEquiv :
      {f : Option γ → Fin (m + 2) // Surjective f ∧ f none = d} ≃ Σ j : Fin (m + 2), fib j :=
    { toFun := fun ⟨f, hs, hn⟩ ↦ ⟨f (some x₀), ⟨f, hs, hn, rfl⟩⟩
      invFun := fun ⟨_, ⟨f, hs, hn, _⟩⟩ ↦ ⟨f, hs, hn⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _, hx⟩⟩ ↦ by subst hx; rfl }
  have hsum : ∑ j : Fin (m + 2), Nat.card (fib j) =
      (m + 1).factorial * Nat.stirlingSecond (Fintype.card γ + 1) (m + 2) := by
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, ← Fintype.card_congr splitEquiv, ← Nat.card_eq_fintype_card,
      natCard_surjective_eq_at (none : Option γ) (m + 1) d, Fintype.card_option]
  have herase : ∑ j ∈ Finset.univ.erase d, Nat.card (fib j) = (m + 1) * Nat.card (fib i) := by
    have hcongr : ∀ j ∈ Finset.univ.erase d, Nat.card (fib j) = Nat.card (fib i) :=
      fun j hj ↦ hswap (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ Nat.card (fib j)) (Finset.mem_univ d)
  rw [hsum, herase, card_option_surjective_eq_same x₀ (m + 1) d] at hsplit
  have hmul :
      (m + 1) * (m.factorial * Nat.stirlingSecond (Fintype.card γ) (m + 2) + Nat.card (fib i)) =
        (m + 1) * (m.factorial * Nat.stirlingSecond (Fintype.card γ + 1) (m + 2)) := by
    rw [Nat.factorial_succ] at hsplit
    linarith
  exact Nat.mul_left_cancel (Nat.succ_pos m) hmul

/-- Integer formula for the number of surjective maps `f : Option γ → Fin (m + 2)` sending `none`
to `d` and `some x₀` to a prescribed block `i ≠ d`:
`(|fiber(i)| : ℤ) = m! * (S(|γ| + 1, m + 2) - S(|γ|, m + 2))`. -/
theorem card_option_surjective_eq_ne_int {γ : Type*} [Fintype γ] (x₀ : γ) (m : ℕ)
    {d i : Fin (m + 2)} (hi : i ≠ d) :
    (Nat.card {f : Option γ → Fin (m + 2) // Surjective f ∧ f none = d ∧ f (some x₀) = i} : ℤ) =
      (m.factorial : ℤ) * ((Nat.stirlingSecond (Fintype.card γ + 1) (m + 2) : ℤ) -
        (Nat.stirlingSecond (Fintype.card γ) (m + 2) : ℤ)) := by
  have h := congrArg (Nat.cast (R := ℤ)) (card_option_surjective_eq_ne_add x₀ m hi)
  push_cast at h
  linarith

end OptionSurjectionFibers

/-! ### 6. Four-case enumeration of $X$ and formula for $a(K_{n_1, n_2} - e)$ -/


section EdgeDeletionEnumeration

/-- Explicit Stirling-number formula for the count $X$ of acyclic orientations of $K_{n_1, n_2}$
that remain acyclic when a chosen edge is reversed, formulated over `ℤ` with ring subtraction. -/
@[expose]
def bipartiteEdgeFlipFormula (n₁ n₂ : ℕ) : ℤ :=
  1 + ∑ k ∈ Finset.Icc 2 (min n₁ n₂ + 1),
    (((k - 2).factorial : ℤ) ^ 2) *
      (((2 * (k : ℤ) - 3) * (Nat.stirlingSecond (n₁ + 1) k : ℤ) *
          (Nat.stirlingSecond (n₂ + 1) k : ℤ)) -
        ((k : ℤ) - 2) *
          ((Nat.stirlingSecond (n₁ + 1) k : ℤ) * (Nat.stirlingSecond n₂ k : ℤ) +
            (Nat.stirlingSecond n₁ k : ℤ) * (Nat.stirlingSecond (n₂ + 1) k : ℤ)) -
        (Nat.stirlingSecond n₁ k : ℤ) * (Nat.stirlingSecond n₂ k : ℤ))

/-- Definitional characterization of `SimpleGraph.bipartiteEdgeFlipFormula`. -/
theorem bipartiteEdgeFlipFormula_def (n₁ n₂ : ℕ) :
    bipartiteEdgeFlipFormula n₁ n₂ =
      1 + ∑ k ∈ Finset.Icc 2 (min n₁ n₂ + 1),
        (((k - 2).factorial : ℤ) ^ 2) *
          (((2 * (k : ℤ) - 3) * (Nat.stirlingSecond (n₁ + 1) k : ℤ) *
              (Nat.stirlingSecond (n₂ + 1) k : ℤ)) -
            ((k : ℤ) - 2) *
              ((Nat.stirlingSecond (n₁ + 1) k : ℤ) * (Nat.stirlingSecond n₂ k : ℤ) +
                (Nat.stirlingSecond n₁ k : ℤ) * (Nat.stirlingSecond (n₂ + 1) k : ℤ)) -
            (Nat.stirlingSecond n₁ k : ℤ) * (Nat.stirlingSecond n₂ k : ℤ)) :=
  rfl

/-- `SimpleGraph.bipartiteEdgeFlipFormula` is symmetric in `n₁` and `n₂`. -/
theorem bipartiteEdgeFlipFormula_symm (n₁ n₂ : ℕ) :
    bipartiteEdgeFlipFormula n₁ n₂ = bipartiteEdgeFlipFormula n₂ n₁ := by
  rw [bipartiteEdgeFlipFormula_def, bipartiteEdgeFlipFormula_def, min_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma flippableBlockPair_card_zero {α β : Type*} (a : α) (b : β) :
    Nat.card {p : {f : Option α → Fin 1 // Surjective f ∧ f none = 0} ×
        {g : Option β → Fin 1 // Surjective g ∧ g none = Fin.last 0} //
        (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) ∨
          (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) + 1} = 1 := by
  have hf_surj : Surjective (fun _ : Option α ↦ (0 : Fin 1)) :=
    fun _ ↦ ⟨none, Subsingleton.elim _ _⟩
  have hg_surj : Surjective (fun _ : Option β ↦ (0 : Fin 1)) :=
    fun _ ↦ ⟨none, Subsingleton.elim _ _⟩
  let p₀ : {f : Option α → Fin 1 // Surjective f ∧ f none = 0} ×
      {g : Option β → Fin 1 // Surjective g ∧ g none = Fin.last 0} :=
    (⟨fun _ ↦ 0, hf_surj, rfl⟩, ⟨fun _ ↦ 0, hg_surj, rfl⟩)
  have huniq : Unique {p : {f : Option α → Fin 1 // Surjective f ∧ f none = 0} ×
      {g : Option β → Fin 1 // Surjective g ∧ g none = Fin.last 0} //
      (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) ∨
        (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) + 1} :=
    { default := ⟨p₀, .inl rfl⟩
      uniq := fun _ ↦ Subtype.ext (Prod.ext
        (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))
        (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))) }
  exact Nat.card_unique

private lemma flippableBlockPair_card_succ_int {α β : Type*} [Fintype α] [Fintype β]
    (a : α) (b : β) (m : ℕ) :
    (Nat.card {p : {f : Option α → Fin (m + 2) // Surjective f ∧ f none = 0} ×
        {g : Option β → Fin (m + 2) // Surjective g ∧ g none = Fin.last (m + 1)} //
        (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) ∨
          (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) + 1} : ℤ) =
      ((m.factorial : ℤ) ^ 2) *
        (((2 * ((m : ℤ) + 2) - 3) *
            (Nat.stirlingSecond (Fintype.card α + 1) (m + 2) : ℤ) *
            (Nat.stirlingSecond (Fintype.card β + 1) (m + 2) : ℤ)) -
          (((m : ℤ) + 2) - 2) *
            ((Nat.stirlingSecond (Fintype.card α + 1) (m + 2) : ℤ) *
                (Nat.stirlingSecond (Fintype.card β) (m + 2) : ℤ) +
              (Nat.stirlingSecond (Fintype.card α) (m + 2) : ℤ) *
                (Nat.stirlingSecond (Fintype.card β + 1) (m + 2) : ℤ)) -
          (Nat.stirlingSecond (Fintype.card α) (m + 2) : ℤ) *
            (Nat.stirlingSecond (Fintype.card β) (m + 2) : ℤ)) := by
  classical
  let P (i r : Fin (m + 2)) : Prop := (i : ℕ) = (r : ℕ) ∨ (i : ℕ) = (r : ℕ) + 1
  let fibF (i : Fin (m + 2)) :=
    {f : Option α → Fin (m + 2) // Surjective f ∧ f none = 0 ∧ f (some a) = i}
  let fibG (r : Fin (m + 2)) :=
    {g : Option β → Fin (m + 2) // Surjective g ∧ g none = Fin.last (m + 1) ∧ g (some b) = r}
  let eqvF : {f : Option α → Fin (m + 2) // Surjective f ∧ f none = 0} ≃
      Σ i : Fin (m + 2), fibF i :=
    { toFun := fun ⟨f, hs, hn⟩ ↦ ⟨f (some a), ⟨f, hs, hn, rfl⟩⟩
      invFun := fun ⟨_, ⟨f, hs, hn, _⟩⟩ ↦ ⟨f, hs, hn⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _, hx⟩⟩ ↦ by subst hx; rfl }
  let eqvG : {g : Option β → Fin (m + 2) // Surjective g ∧ g none = Fin.last (m + 1)} ≃
      Σ r : Fin (m + 2), fibG r :=
    { toFun := fun ⟨g, hs, hn⟩ ↦ ⟨g (some b), ⟨g, hs, hn, rfl⟩⟩
      invFun := fun ⟨_, ⟨g, hs, hn, _⟩⟩ ↦ ⟨g, hs, hn⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _, hy⟩⟩ ↦ by subst hy; rfl }
  let eqvPair :
      {p : {f : Option α → Fin (m + 2) // Surjective f ∧ f none = 0} ×
          {g : Option β → Fin (m + 2) // Surjective g ∧ g none = Fin.last (m + 1)} //
          P (p.1.1 (some a)) (p.2.1 (some b))} ≃
        {q : (Σ i : Fin (m + 2), fibF i) × (Σ r : Fin (m + 2), fibG r) // P q.1.1 q.2.1} :=
    Equiv.subtypeEquiv (Equiv.prodCongr eqvF eqvG) fun _ ↦ Iff.rfl
  have hcard_sum :
      Nat.card {p : {f : Option α → Fin (m + 2) // Surjective f ∧ f none = 0} ×
          {g : Option β → Fin (m + 2) // Surjective g ∧ g none = Fin.last (m + 1)} //
          P (p.1.1 (some a)) (p.2.1 (some b))} =
        ∑ r : Fin (m + 2), ∑ i : Fin (m + 2),
          if P i r then Nat.card (fibF i) * Nat.card (fibG r) else 0 := by
    rw [Nat.card_congr eqvPair, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst (g : fibG r) :
        (∑ fi : Σ i : Fin (m + 2), fibF i,
            if P fi.1 (⟨r, g⟩ : Σ r' : Fin (m + 2), fibG r').1 then 1 else 0) =
          ∑ i : Fin (m + 2), if P i r then Nat.card (fibF i) else 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hP : P i r
      · have h1 (y : fibF i) :
            (if P (⟨i, y⟩ : Σ i' : Fin (m + 2), fibF i').1
              (⟨r, g⟩ : Σ r' : Fin (m + 2), fibG r').1 then 1 else 0) = 1 :=
          ite_eq_left hP
        simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          ite_eq_left hP, Nat.card_eq_fintype_card]
      · have h0 (y : fibF i) :
            (if P (⟨i, y⟩ : Σ i' : Fin (m + 2), fibF i').1
              (⟨r, g⟩ : Σ r' : Fin (m + 2), fibG r').1 then 1 else 0) = 0 :=
          ite_eq_right hP
        simp_rw [h0, Finset.sum_const_zero, ite_eq_right hP]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hcard_sum]
  push_cast
  let A₁ : ℤ := Nat.stirlingSecond (Fintype.card α + 1) (m + 2)
  let A₀ : ℤ := Nat.stirlingSecond (Fintype.card α) (m + 2)
  let B₁ : ℤ := Nat.stirlingSecond (Fintype.card β + 1) (m + 2)
  let B₀ : ℤ := Nat.stirlingSecond (Fintype.card β) (m + 2)
  let F : ℤ := m.factorial
  have hfibF0 : (Nat.card (fibF 0) : ℤ) = ((m + 1 : ℤ) * F) * A₀ := by
    rw [card_option_surjective_eq_same a (m + 1) 0, Nat.factorial_succ]
    push_cast; ring
  have hfibF_ne {i : Fin (m + 2)} (hi : i ≠ 0) : (Nat.card (fibF i) : ℤ) = F * (A₁ - A₀) :=
    card_option_surjective_eq_ne_int a m hi
  have hfibG_last : (Nat.card (fibG (Fin.last (m + 1))) : ℤ) = ((m + 1 : ℤ) * F) * B₀ := by
    rw [card_option_surjective_eq_same b (m + 1) (Fin.last (m + 1)), Nat.factorial_succ]
    push_cast; ring
  have hfibG_ne {r : Fin (m + 2)} (hr : r ≠ Fin.last (m + 1)) :
      (Nat.card (fibG r) : ℤ) = F * (B₁ - B₀) :=
    card_option_surjective_eq_ne_int b m hr
  have hfactor (r : Fin (m + 2)) :
      (∑ i : Fin (m + 2), if P i r then (Nat.card (fibF i) : ℤ) * (Nat.card (fibG r) : ℤ) else 0) =
        (∑ i : Fin (m + 2), if P i r then (Nat.card (fibF i) : ℤ) else 0) *
          (Nat.card (fibG r) : ℤ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hfactor]
  let i₁ : Fin (m + 2) := ⟨1, by omega⟩
  have hi₁_ne0 : i₁ ≠ 0 := by intro h; have hv := congrArg Fin.val h; simp [i₁] at hv
  have hlast_ne0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hinner_last :
      (∑ i : Fin (m + 2), if P i (Fin.last (m + 1)) then (Nat.card (fibF i) : ℤ) else 0) =
        F * (A₁ - A₀) := by
    have hiff (i : Fin (m + 2)) : P i (Fin.last (m + 1)) ↔ i = Fin.last (m + 1) := by
      dsimp only [P]
      rw [Fin.val_last, Fin.ext_iff, Fin.val_last]
      have := i.isLt
      omega
    simp_rw [hiff]
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last (m + 1))]
    split_ifs with hmem
    · exact hfibF_ne hlast_ne0
    · exact False.elim (hmem (Finset.mem_univ _))
  have hinner_zero :
      (∑ i : Fin (m + 2), if P i 0 then (Nat.card (fibF i) : ℤ) else 0) =
        ((m + 1 : ℤ) * F) * A₀ + F * (A₁ - A₀) := by
    have hfilt : (Finset.univ.filter fun i : Fin (m + 2) ↦ P i 0) = {0, i₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P, Fin.val_zero, zero_add, Fin.ext_iff, i₁]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hi₁_ne0.symm, hfibF0, hfibF_ne hi₁_ne0]
  have hinner_mid {r : Fin (m + 2)} (hr0 : r ≠ 0) (hrl : r ≠ Fin.last (m + 1)) :
      (∑ i : Fin (m + 2), if P i r then (Nat.card (fibF i) : ℤ) else 0) =
        2 * (F * (A₁ - A₀)) := by
    have hr_lt : (r : ℕ) < m + 1 := by
      have := r.isLt
      have hne_val : (r : ℕ) ≠ m + 1 := fun hv ↦ hrl (Fin.ext (hv.trans (Fin.val_last _).symm))
      omega
    let r' : Fin (m + 2) := ⟨(r : ℕ) + 1, by omega⟩
    have hrr' : r ≠ r' := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [r'] at hv; omega
    have hr'_ne0 : r' ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [r', Fin.val_zero] at hv; omega
    have hfilt : (Finset.univ.filter fun i : Fin (m + 2) ↦ P i r) = {r, r'} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P, Fin.ext_iff, r']
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hrr', hfibF_ne hr0, hfibF_ne hr'_ne0]
    ring
  let gTerm (r : Fin (m + 2)) : ℤ :=
    (∑ i : Fin (m + 2), if P i r then (Nat.card (fibF i) : ℤ) else 0) * (Nat.card (fibG r) : ℤ)
  change ∑ r : Fin (m + 2), gTerm r = _
  rw [← Finset.add_sum_erase Finset.univ gTerm (Finset.mem_univ (Fin.last (m + 1)))]
  have h0_mem : (0 : Fin (m + 2)) ∈ Finset.univ.erase (Fin.last (m + 1)) :=
    Finset.mem_erase.mpr ⟨hlast_ne0.symm, Finset.mem_univ 0⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase (Fin.last (m + 1))) gTerm h0_mem]
  have hmid_congr : ∀ r ∈ (Finset.univ.erase (Fin.last (m + 1))).erase 0,
      gTerm r = (2 * (F * (A₁ - A₀))) * (F * (B₁ - B₀)) := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hrl : r ≠ Fin.last (m + 1) := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    dsimp only [gTerm]
    rw [hinner_mid hr0 hrl, hfibG_ne hrl]
  have hcard_mid : ((Finset.univ.erase (Fin.last (m + 1))).erase 0).card = m := by
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_congr rfl hmid_congr, Finset.sum_const, hcard_mid, nsmul_eq_mul]
  have hg_last : gTerm (Fin.last (m + 1)) = (F * (A₁ - A₀)) * (((m + 1 : ℤ) * F) * B₀) := by
    dsimp only [gTerm]; rw [hinner_last, hfibG_last]
  have hg_zero : gTerm 0 = (((m + 1 : ℤ) * F) * A₀ + F * (A₁ - A₀)) * (F * (B₁ - B₀)) := by
    dsimp only [gTerm]; rw [hinner_zero, hfibG_ne hlast_ne0.symm]
  rw [hg_last, hg_zero]
  dsimp only [F, A₁, A₀, B₁, B₀]
  ring

/-- On arbitrary finite part types `α` and `β`, the number of acyclic orientations of
`completeBipartiteGraph α β` with flippable edge `{Sum.inl a, Sum.inr b}` equals
`bipartiteEdgeFlipFormula (Fintype.card α) (Fintype.card β)`. -/
theorem bipartiteFlippableCount_eq_formula (α β : Type*) [Fintype α] [Fintype β]
    (a : α) (b : β) :
    (bipartiteFlippableCount α β a b : ℤ) =
      bipartiteEdgeFlipFormula (Fintype.card α) (Fintype.card β) := by
  classical
  let N := min (Fintype.card α) (Fintype.card β)
  let A (j : Fin (N + 1)) :=
    {f : Option α → Fin (j.1 + 1) // Surjective f ∧ f none = 0} ×
      {g : Option β → Fin (j.1 + 1) // Surjective g ∧ g none = Fin.last j.1}
  let Q (j : Fin (N + 1)) (p : A j) : Prop :=
    (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) ∨
      (p.1.1 (some a) : ℕ) = (p.2.1 (some b) : ℕ) + 1
  let eqv₁ :
      {ρ : (completeBipartiteGraph α β).AcyclicOrientation // IsFlippableBipartiteEdge ρ a b} ≃
        {s : Σ j : Fin (N + 1), A j // Q s.1 s.2} :=
    Equiv.subtypeEquiv (completeBipartiteBlockEquiv.trans (BipartiteBlockCode.equivSigma α β))
      fun ρ ↦ by
        let c := completeBipartiteBlockEquiv ρ
        have hc : ((BipartiteBlockCode.equivSigma α β).symm
            (BipartiteBlockCode.equivSigma α β c)) = c := Equiv.symm_apply_apply _ c
        have hf : ((BipartiteBlockCode.equivSigma α β c).2.1.1 (some a) : ℕ) =
            (c.f (some a) : ℕ) := by
          conv_rhs => rw [← hc, BipartiteBlockCode.equivSigma_symm_f]
        have hg : ((BipartiteBlockCode.equivSigma α β c).2.2.1 (some b) : ℕ) =
            (c.g (some b) : ℕ) := by
          conv_rhs => rw [← hc, BipartiteBlockCode.equivSigma_symm_g]
        dsimp only [Equiv.trans_apply, Q]
        rw [hf, hg]
        exact isFlippableBipartiteEdge_iff_block_eq_or_succ ρ a b
  let eqv₂ : {s : Σ j : Fin (N + 1), A j // Q s.1 s.2} ≃ Σ j : Fin (N + 1), {p : A j // Q j p} :=
    { toFun := fun ⟨⟨j, p⟩, hp⟩ ↦ ⟨j, ⟨p, hp⟩⟩
      invFun := fun ⟨j, ⟨p, hp⟩⟩ ↦ ⟨⟨j, p⟩, hp⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hcard : bipartiteFlippableCount α β a b =
      ∑ j : Fin (N + 1), Nat.card {p : A j // Q j p} := by
    rw [bipartiteFlippableCount_def, Nat.card_congr (eqv₁.trans eqv₂), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
  rw [hcard, Fin.sum_univ_succ]
  have hzero : Nat.card {p : A 0 // Q 0 p} = 1 := flippableBlockPair_card_zero a b
  rw [hzero]
  push_cast
  let term (m : ℕ) : ℤ :=
    ((m.factorial : ℤ) ^ 2) *
      (((2 * ((m : ℤ) + 2) - 3) *
          (Nat.stirlingSecond (Fintype.card α + 1) (m + 2) : ℤ) *
          (Nat.stirlingSecond (Fintype.card β + 1) (m + 2) : ℤ)) -
        (((m : ℤ) + 2) - 2) *
          ((Nat.stirlingSecond (Fintype.card α + 1) (m + 2) : ℤ) *
              (Nat.stirlingSecond (Fintype.card β) (m + 2) : ℤ) +
            (Nat.stirlingSecond (Fintype.card α) (m + 2) : ℤ) *
              (Nat.stirlingSecond (Fintype.card β + 1) (m + 2) : ℤ)) -
        (Nat.stirlingSecond (Fintype.card α) (m + 2) : ℤ) *
          (Nat.stirlingSecond (Fintype.card β) (m + 2) : ℤ))
  have hsucc (m : Fin N) : (Nat.card {p : A m.succ // Q m.succ p} : ℤ) = term m.1 :=
    flippableBlockPair_card_succ_int a b m.1
  simp_rw [hsucc]
  rw [Fin.sum_univ_eq_sum_range term N, bipartiteEdgeFlipFormula_def]
  congr 1
  refine Finset.sum_nbij (· + 2)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
    (fun m₁ _ m₂ _ h ↦ by dsimp only at h; omega)
    (fun k hk ↦ ⟨k - 2, by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega⟩)
    (fun m _ ↦ by
      dsimp only [term]
      have hm2 : m + 2 - 2 = m := by omega
      rw [hm2]
      push_cast
      rfl)

/-- On `Fin n₁` and `Fin n₂`, the number of acyclic orientations of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` that remain acyclic when `{Sum.inl a, Sum.inr b}` is
flipped equals `bipartiteEdgeFlipFormula n₁ n₂`. -/
theorem bipartiteFlippableCount_fin_eq_formula (n₁ n₂ : ℕ) (a : Fin n₁) (b : Fin n₂) :
    (bipartiteFlippableCount (Fin n₁) (Fin n₂) a b : ℤ) =
      bipartiteEdgeFlipFormula n₁ n₂ := by
  simpa [Fintype.card_fin] using bipartiteFlippableCount_eq_formula (Fin n₁) (Fin n₂) a b

/-- Rational formula for the number of acyclic orientations of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` with a specific cross-part edge
`s(Sum.inl a, Sum.inr b)` deleted:
`a(K_{n₁, n₂} - {a, b}) = a(K_{n₁, n₂}) - (1 / 2) * bipartiteEdgeFlipFormula n₁ n₂`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_deleteInlInr (n₁ n₂ : ℕ)
    (a : Fin n₁) (b : Fin n₂) :
    (((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges
        {s(Sum.inl a, Sum.inr b)}).acyclicOrientationCount : ℚ) =
      ((completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount : ℚ) -
        (1 / 2 : ℚ) * (bipartiteEdgeFlipFormula n₁ n₂ : ℚ) := by
  have h2 := congrArg (Nat.cast (R := ℚ))
    (two_mul_acyclicOrientationCount_deleteInlInr_add_flippable (Fin n₁) (Fin n₂) a b)
  have hX := congrArg (Int.cast (R := ℚ)) (bipartiteFlippableCount_fin_eq_formula n₁ n₂ a b)
  push_cast at h2 hX
  linarith

private lemma exists_inl_inr_of_mem_edgeSet {α β : Type*} {e : Sym2 (α ⊕ β)}
    (he : e ∈ (completeBipartiteGraph α β).edgeSet) :
    ∃ (a : α) (b : β), e = s(Sum.inl a, Sum.inr b) := by
  induction e with | h u v =>
    have hadj : (completeBipartiteGraph α β).Adj u v :=
      (completeBipartiteGraph α β).mem_edgeSet.mp he
    rcases u with a | b <;> rcases v with a' | b'
    · simp at hadj
    · exact ⟨a, b', rfl⟩
    · exact ⟨a', b, Sym2.eq_swap⟩
    · simp at hadj

/-- Integer identity `2 * a(K_{n₁, n₂} - e) = 2 * a(K_{n₁, n₂}) - bipartiteEdgeFlipFormula n₁ n₂`
for any edge `e` of `completeBipartiteGraph (Fin n₁) (Fin n₂)`. -/
theorem two_mul_acyclicOrientationCount_completeBipartiteGraph_deleteEdge (n₁ n₂ : ℕ)
    {e : Sym2 (Fin n₁ ⊕ Fin n₂)}
    (he : e ∈ (completeBipartiteGraph (Fin n₁) (Fin n₂)).edgeSet) :
    2 * (((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges {e}).acyclicOrientationCount : ℤ) =
      2 * ((completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount : ℤ) -
        bipartiteEdgeFlipFormula n₁ n₂ := by
  obtain ⟨a, b, rfl⟩ := exists_inl_inr_of_mem_edgeSet he
  have h2 := congrArg (Nat.cast (R := ℤ))
    (two_mul_acyclicOrientationCount_deleteInlInr_add_flippable (Fin n₁) (Fin n₂) a b)
  have hX := bipartiteFlippableCount_fin_eq_formula n₁ n₂ a b
  push_cast at h2
  linarith

/-- For any edge `e` of `completeBipartiteGraph (Fin n₁) (Fin n₂)`, the number of acyclic
orientations of the edge-deleted graph `(completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges {e}`
satisfies `a(K_{n₁, n₂} - e) = a(K_{n₁, n₂}) - (1 / 2) * bipartiteEdgeFlipFormula n₁ n₂`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_deleteEdge (n₁ n₂ : ℕ)
    {e : Sym2 (Fin n₁ ⊕ Fin n₂)}
    (he : e ∈ (completeBipartiteGraph (Fin n₁) (Fin n₂)).edgeSet) :
    (((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges {e}).acyclicOrientationCount : ℚ) =
      ((completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount : ℚ) -
        (1 / 2 : ℚ) * (bipartiteEdgeFlipFormula n₁ n₂ : ℚ) := by
  obtain ⟨a, b, rfl⟩ := exists_inl_inr_of_mem_edgeSet he
  exact acyclicOrientationCount_completeBipartiteGraph_deleteInlInr n₁ n₂ a b

end EdgeDeletionEnumeration

/-! ### 7. Numerical evaluations for $2 \le n_1 \le n_2 \le 7$ -/

section NumericalTable

private lemma eval_completeBipartiteGraph_deleteEdge {n₁ n₂ m : ℕ}
    {e : Sym2 (Fin n₁ ⊕ Fin n₂)}
    (he : e ∈ (completeBipartiteGraph (Fin n₁) (Fin n₂)).edgeSet)
    (h : 2 * (m : ℤ) + bipartiteEdgeFlipFormula n₁ n₂ =
      2 * ((∑ k ∈ Finset.Icc 1 (min (n₁ + 1) (n₂ + 1)),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k *
          Nat.stirlingSecond (n₂ + 1) k : ℕ) : ℤ)) :
    ((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges {e}).acyclicOrientationCount = m := by
  have h2 := two_mul_acyclicOrientationCount_completeBipartiteGraph_deleteEdge n₁ n₂ he
  rw [acyclicOrientationCount_completeBipartiteGraph_fin] at h2
  omega

/-- Deleting any edge `e` from `completeBipartiteGraph (Fin 3) (Fin 3)` yields a graph with exactly
`152` acyclic orientations. -/
theorem acyclicOrientationCount_completeBipartiteGraph_deleteEdge_three_three
    {e : Sym2 (Fin 3 ⊕ Fin 3)}
    (he : e ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges {e}).acyclicOrientationCount = 152 :=
  eval_completeBipartiteGraph_deleteEdge he (by decide)

/-- Exact evaluations of `((completeBipartiteGraph (Fin n₁) (Fin n₂)).deleteEdges {e})`
acyclic-orientation counts across all 21 pairs `2 ≤ n₁ ≤ n₂ ≤ 7` and every edge `e` of
`completeBipartiteGraph (Fin n₁) (Fin n₂)`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_deleteEdge_table_four :
    (∀ {e : Sym2 (Fin 2 ⊕ Fin 2)}, e ∈ (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet →
      ((completeBipartiteGraph (Fin 2) (Fin 2)).deleteEdges {e}).acyclicOrientationCount = 8) ∧
    (∀ {e : Sym2 (Fin 2 ⊕ Fin 3)}, e ∈ (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet →
      ((completeBipartiteGraph (Fin 2) (Fin 3)).deleteEdges {e}).acyclicOrientationCount = 28) ∧
    (∀ {e : Sym2 (Fin 2 ⊕ Fin 4)}, e ∈ (completeBipartiteGraph (Fin 2) (Fin 4)).edgeSet →
      ((completeBipartiteGraph (Fin 2) (Fin 4)).deleteEdges {e}).acyclicOrientationCount = 92) ∧
    (∀ {e : Sym2 (Fin 2 ⊕ Fin 5)}, e ∈ (completeBipartiteGraph (Fin 2) (Fin 5)).edgeSet →
      ((completeBipartiteGraph (Fin 2) (Fin 5)).deleteEdges {e}).acyclicOrientationCount = 292) ∧
    (∀ {e : Sym2 (Fin 2 ⊕ Fin 6)}, e ∈ (completeBipartiteGraph (Fin 2) (Fin 6)).edgeSet →
      ((completeBipartiteGraph (Fin 2) (Fin 6)).deleteEdges {e}).acyclicOrientationCount = 908) ∧
    (∀ {e : Sym2 (Fin 2 ⊕ Fin 7)}, e ∈ (completeBipartiteGraph (Fin 2) (Fin 7)).edgeSet →
      ((completeBipartiteGraph (Fin 2) (Fin 7)).deleteEdges {e}).acyclicOrientationCount = 2788) ∧
    (∀ {e : Sym2 (Fin 3 ⊕ Fin 3)}, e ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet →
      ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges {e}).acyclicOrientationCount = 152) ∧
    (∀ {e : Sym2 (Fin 3 ⊕ Fin 4)}, e ∈ (completeBipartiteGraph (Fin 3) (Fin 4)).edgeSet →
      ((completeBipartiteGraph (Fin 3) (Fin 4)).deleteEdges {e}).acyclicOrientationCount = 736) ∧
    (∀ {e : Sym2 (Fin 3 ⊕ Fin 5)}, e ∈ (completeBipartiteGraph (Fin 3) (Fin 5)).edgeSet →
      ((completeBipartiteGraph (Fin 3) (Fin 5)).deleteEdges {e}).acyclicOrientationCount = 3344) ∧
    (∀ {e : Sym2 (Fin 3 ⊕ Fin 6)}, e ∈ (completeBipartiteGraph (Fin 3) (Fin 6)).edgeSet →
      ((completeBipartiteGraph (Fin 3) (Fin 6)).deleteEdges {e}).acyclicOrientationCount = 14608) ∧
    (∀ {e : Sym2 (Fin 3 ⊕ Fin 7)}, e ∈ (completeBipartiteGraph (Fin 3) (Fin 7)).edgeSet →
      ((completeBipartiteGraph (Fin 3) (Fin 7)).deleteEdges {e}).acyclicOrientationCount = 62192) ∧
    (∀ {e : Sym2 (Fin 4 ⊕ Fin 4)}, e ∈ (completeBipartiteGraph (Fin 4) (Fin 4)).edgeSet →
      ((completeBipartiteGraph (Fin 4) (Fin 4)).deleteEdges {e}).acyclicOrientationCount = 5000) ∧
    (∀ {e : Sym2 (Fin 4 ⊕ Fin 5)}, e ∈ (completeBipartiteGraph (Fin 4) (Fin 5)).edgeSet →
      ((completeBipartiteGraph (Fin 4) (Fin 5)).deleteEdges {e}).acyclicOrientationCount = 30952) ∧
    (∀ {e : Sym2 (Fin 4 ⊕ Fin 6)}, e ∈ (completeBipartiteGraph (Fin 4) (Fin 6)).edgeSet →
      ((completeBipartiteGraph (Fin 4) (Fin 6)).deleteEdges {e}).acyclicOrientationCount = 180632) ∧
    (∀ {e : Sym2 (Fin 4 ⊕ Fin 7)}, e ∈ (completeBipartiteGraph (Fin 4) (Fin 7)).edgeSet →
      ((completeBipartiteGraph (Fin 4) (Fin 7)).deleteEdges {e}).acyclicOrientationCount =
        1012936) ∧
    (∀ {e : Sym2 (Fin 5 ⊕ Fin 5)}, e ∈ (completeBipartiteGraph (Fin 5) (Fin 5)).edgeSet →
      ((completeBipartiteGraph (Fin 5) (Fin 5)).deleteEdges {e}).acyclicOrientationCount = 253352) ∧
    (∀ {e : Sym2 (Fin 5 ⊕ Fin 6)}, e ∈ (completeBipartiteGraph (Fin 5) (Fin 6)).edgeSet →
      ((completeBipartiteGraph (Fin 5) (Fin 6)).deleteEdges {e}).acyclicOrientationCount =
        1915672) ∧
    (∀ {e : Sym2 (Fin 5 ⊕ Fin 7)}, e ∈ (completeBipartiteGraph (Fin 5) (Fin 7)).edgeSet →
      ((completeBipartiteGraph (Fin 5) (Fin 7)).deleteEdges {e}).acyclicOrientationCount =
        13715144) ∧
    (∀ {e : Sym2 (Fin 6 ⊕ Fin 6)}, e ∈ (completeBipartiteGraph (Fin 6) (Fin 6)).edgeSet →
      ((completeBipartiteGraph (Fin 6) (Fin 6)).deleteEdges {e}).acyclicOrientationCount =
        18381608) ∧
    (∀ {e : Sym2 (Fin 6 ⊕ Fin 7)}, e ∈ (completeBipartiteGraph (Fin 6) (Fin 7)).edgeSet →
      ((completeBipartiteGraph (Fin 6) (Fin 7)).deleteEdges {e}).acyclicOrientationCount =
        164501368) ∧
    (∀ {e : Sym2 (Fin 7 ⊕ Fin 7)}, e ∈ (completeBipartiteGraph (Fin 7) (Fin 7)).edgeSet →
      ((completeBipartiteGraph (Fin 7) (Fin 7)).deleteEdges {e}).acyclicOrientationCount =
        1812141032) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact fun he ↦ eval_completeBipartiteGraph_deleteEdge he (by decide)

end NumericalTable

end Papers.arxiv_1412_3685

