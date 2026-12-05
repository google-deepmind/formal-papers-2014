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

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Acyclic Orientations of Complete Bipartite Graphs and Poly-Bernoulli Numbers

This module formalizes the alternating-interval block bijection and enumerative formulas for
acyclic orientations of complete bipartite graphs $K_{n_1, n_2}$ and single-edge extensions
$K_{n_1, n_2} + e_1$, together with their identification with negative-order poly-Bernoulli
numbers $B_{n_1}^{(-n_2)}$ and the numerical tables of small values from Cameron, Glass, Rekvényi,
and Schumacher, *"Acyclic orientations and poly-Bernoulli numbers"* (`arXiv:1412.3685v3`):

1. **Pinned-value surjection enumeration (`card_surjective_eq_at`, `natCard_surjective_eq_at`)**:
   Counts surjective maps `h : γ → Fin (k + 1)` on a finite type `γ` sending a distinguished base
   point `x₀ : γ` to a prescribed value `c : Fin (k + 1)` as `k! * S(|γ|, k + 1)`.
2. **Alternating-interval block bijection (`BipartiteBlockCode`, `completeBipartiteBlockEquiv`)**:
   Packages dummy-augmented ordered block partitions of `Option α` and `Option β` with `none` in
   the first block of `Option α` and the last block of `Option β`, proves the cardinality formula
   `card_bipartiteBlockCode`, constructs the explicit bijection with
   `(completeBipartiteGraph α β).AcyclicOrientation`, and proves the twin-equivalence
   characterizations on both parts.
3. **Enumeration of acyclic orientations of $K_{n_1, n_2}$ and $K_{n_1, n_2} + e_1$ (Theorem 3.1
   and Lemma 4.3, Equation (4))**:
   Proves the Stirling-number sum formulas for
   `(completeBipartiteGraph α β).acyclicOrientationCount` and
   `(completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount`, constructs the
   intra-block contraction isomorphism for `completeBipartiteGraph`, and proves
   `a(K_{n₁, n₂} + e₁) = a(K_{n₁, n₂}) + a(K_{n₁ - 1, n₂})`.
4. **Poly-Bernoulli identification (Theorem 3.3), closed forms, and Tables 1 and 3**:
   Identifies `(completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount` with Kaneko's
   negative-order poly-Bernoulli numbers `Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁` and
   `Bernoulli.intPolyBernoulli (-(n₁ : ℤ)) n₂`, establishes the tree structure and closed forms
   `a(K_{1, n}) = 2^n`, `a(K_{2, n} + e₁) = 2 * 3^n`, and `a(K_{2, n}) = 2 * 3^n - 2^n`, and
   verifies all 21 entries of Table 1 ($2 \le n_1 \le n_2 \le 7$) and all 36 entries of Table 3
   ($2 \le n_1, n_2 \le 7$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

- Section 3.1, Theorem 3.1 (dummy-vertex alternating block bijection and Stirling formula):
  `card_surjective_eq_at`, `natCard_surjective_eq_at`, `BipartiteBlockCode`,
  `card_bipartiteBlockCode`, `completeBipartiteBlockEquiv`, `completeBipartiteBlockEquiv_f_eq_iff`,
  `completeBipartiteBlockEquiv_g_eq_iff`, `acyclicOrientationCount_completeBipartiteGraph`,
  `acyclicOrientationCount_completeBipartiteGraph_fin`,
  `acyclicOrientationCount_completeBipartiteGraph_fin_range`.
- Section 3.2, Theorem 3.3 (identification $a(K_{n_1, n_2}) = B_{n_1}^{(-n_2)} = B_{n_2}^{(-n_1)}$):
  `acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli`,
  `acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli_symm`.
- Section 4.1, Lemma 4.3, Equation (4) (intra-part edge addition):
  `completeBipartiteGraphContractInlIso`, `completeBipartiteGraphContractInlFinIso`,
  `acyclicOrientationCount_completeBipartiteGraph_sup_edge_subtype`,
  `acyclicOrientationCount_completeBipartiteGraph_sup_edge`.
- Section 5 (closed forms, Stanley chromatic check, Table 1) and Appendix A (Table 3):
  `isTree_completeBipartiteGraph_one_left`,
  `acyclicOrientationCount_completeBipartiteGraph_one_left`,
  `acyclicOrientationCount_completeBipartiteGraph_two_sup_edge`,
  `acyclicOrientationCount_completeBipartiteGraph_two_left`,
  `acyclicOrientationCount_completeBipartiteGraph_two_left_add`,
  `acyclicOrientationCount_completeBipartiteGraph_two_left_int`,
  `eval_chromaticPolynomial_completeBipartiteGraph_neg_one`,
  `acyclicOrientationCount_completeBipartiteGraph_table_one`,
  `acyclicOrientationCount_completeBipartiteGraph_sup_edge_table_three`.
-/

public section

open Function Relation SimpleGraph

namespace Papers.arxiv_1412_3685

/-! ### Pinned-value surjection enumeration -/

/-- On a finite type `γ`, the number of surjective maps `h : γ → Fin (k + 1)` taking a prescribed
value `c` at a distinguished element `x₀ : γ` equals
`k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1)`. -/
theorem card_surjective_eq_at {γ : Type*} [Fintype γ] (x₀ : γ) (k : ℕ) (c : Fin (k + 1))
    [Fintype {h : γ → Fin (k + 1) // Surjective h ∧ h x₀ = c}] :
    Fintype.card {h : γ → Fin (k + 1) // Surjective h ∧ h x₀ = c} =
      k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1) := by
  classical
  let fiber (c' : Fin (k + 1)) := {h : γ → Fin (k + 1) // Surjective h ∧ h x₀ = c'}
  have hinst : ‹Fintype {h : γ → Fin (k + 1) // Surjective h ∧ h x₀ = c}› =
      (inferInstance : Fintype (fiber c)) := Subsingleton.elim _ _
  rw [hinst]
  have hswap (c' : Fin (k + 1)) : Fintype.card (fiber c') = Fintype.card (fiber c) := by
    refine Fintype.card_congr
      { toFun := fun ⟨h, hs, hx⟩ ↦
          ⟨Equiv.swap c c' ∘ h, (Equiv.swap c c').surjective.comp hs, by simp [hx]⟩
        invFun := fun ⟨h, hs, hx⟩ ↦
          ⟨Equiv.swap c c' ∘ h, (Equiv.swap c c').surjective.comp hs, by simp [hx]⟩
        left_inv := fun ⟨h, _, _⟩ ↦ Subtype.ext (funext fun x ↦ by simp)
        right_inv := fun ⟨h, _, _⟩ ↦ Subtype.ext (funext fun x ↦ by simp) }
  let splitEquiv : {h : γ → Fin (k + 1) // Surjective h} ≃ Σ c' : Fin (k + 1), fiber c' :=
    { toFun := fun ⟨h, hs⟩ ↦ ⟨h x₀, ⟨h, hs, rfl⟩⟩
      invFun := fun ⟨_, ⟨h, hs, _⟩⟩ ↦ ⟨h, hs⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, hx⟩⟩ ↦ by subst hx; rfl }
  have htotal : (k + 1) * Fintype.card (fiber c) =
      (k + 1) * (k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1)) := by
    calc
      (k + 1) * Fintype.card (fiber c)
          = ∑ c' : Fin (k + 1), Fintype.card (fiber c') := by
            simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = Fintype.card {h : γ → Fin (k + 1) // Surjective h} := by
            rw [Fintype.card_congr splitEquiv, Fintype.card_sigma]
      _ = (k + 1).factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1) := by
            rw [Fintype.card_surjective, Fintype.card_fin]
      _ = (k + 1) * (k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1)) := by
            rw [Nat.factorial_succ, mul_assoc]
  exact Nat.mul_left_cancel (Nat.succ_pos k) htotal

/-- `Nat.card` form of `card_surjective_eq_at`: the number of surjective maps
`h : γ → Fin (k + 1)` with `h x₀ = c` equals
`k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1)`. -/
theorem natCard_surjective_eq_at {γ : Type*} [Fintype γ] (x₀ : γ) (k : ℕ) (c : Fin (k + 1)) :
    Nat.card {h : γ → Fin (k + 1) // Surjective h ∧ h x₀ = c} =
      k.factorial * Nat.stirlingSecond (Fintype.card γ) (k + 1) := by
  classical
  rw [Nat.card_eq_fintype_card, card_surjective_eq_at]

/-! ### Dummy-vertex alternating-block codes and complete bipartite bijection -/

section BipartiteBlockBijection

/-- Alternating-interval block code for an acyclic orientation of `completeBipartiteGraph α β`,
augmented by dummy vertices `none : Option α` and `none : Option β`:
`j.1 + 1` is the number of blocks (`1 ≤ j.1 + 1 ≤ min (Fintype.card α) (Fintype.card β) + 1`),
`f` partitions `Option α` into `j.1 + 1` nonempty blocks with `none` in block `0`, and `g`
partitions `Option β` into `j.1 + 1` nonempty blocks with `none` in the last block
`Fin.last j.1`. -/
@[ext]
structure BipartiteBlockCode (α β : Type*) [Fintype α] [Fintype β] where
  /-- Zero-based block-count index `j`, corresponding to `k = j.1 + 1` alternating blocks. -/
  j : Fin (min (Fintype.card α) (Fintype.card β) + 1)
  /-- Ordered block assignment on `Option α` (`α` augmented with dummy vertex `none`). -/
  f : Option α → Fin (j.1 + 1)
  /-- Ordered block assignment on `Option β` (`β` augmented with dummy vertex `none`). -/
  g : Option β → Fin (j.1 + 1)
  /-- Every block index in `Fin (j.1 + 1)` contains at least one element of `Option α`. -/
  surjective_f : Surjective f
  /-- The dummy vertex `none : Option α` lies in the first block `0`. -/
  f_none : f none = 0
  /-- Every block index in `Fin (j.1 + 1)` contains at least one element of `Option β`. -/
  surjective_g : Surjective g
  /-- The dummy vertex `none : Option β` lies in the last block `Fin.last j.1`. -/
  g_none : g none = Fin.last j.1

/-- Extensionality criterion for `BipartiteBlockCode` in terms of `ℕ`-valued block indices. -/
theorem BipartiteBlockCode.ext_val {α β : Type*} [Fintype α] [Fintype β]
    {c₁ c₂ : BipartiteBlockCode α β} (hj : c₁.j = c₂.j)
    (hf : ∀ x : Option α, (c₁.f x : ℕ) = (c₂.f x : ℕ))
    (hg : ∀ y : Option β, (c₁.g y : ℕ) = (c₂.g y : ℕ)) : c₁ = c₂ := by
  rcases c₁ with ⟨j₁, f₁, g₁, _, _, _, _⟩
  rcases c₂ with ⟨j₂, f₂, g₂, _, _, _, _⟩
  dsimp only at hj hf hg
  subst hj
  congr
  · funext x; exact Fin.ext (hf x)
  · funext y; exact Fin.ext (hg y)

/-- Canonical sigma-product decomposition of `BipartiteBlockCode α β` over the block-count index
`j : Fin (min (Fintype.card α) (Fintype.card β) + 1)`. -/
@[expose]
def BipartiteBlockCode.equivSigma (α β : Type*) [Fintype α] [Fintype β] :
    BipartiteBlockCode α β ≃
      Σ j : Fin (min (Fintype.card α) (Fintype.card β) + 1),
        {f : Option α → Fin (j.1 + 1) // Surjective f ∧ f none = 0} ×
          {g : Option β → Fin (j.1 + 1) // Surjective g ∧ g none = Fin.last j.1} where
  toFun c := ⟨c.j, ⟨c.f, c.surjective_f, c.f_none⟩, ⟨c.g, c.surjective_g, c.g_none⟩⟩
  invFun p := ⟨p.1, p.2.1.1, p.2.2.1, p.2.1.2.1, p.2.1.2.2, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem BipartiteBlockCode.equivSigma_apply_fst {α β : Type*} [Fintype α]
    [Fintype β] (c : BipartiteBlockCode α β) :
    (BipartiteBlockCode.equivSigma α β c).1 = c.j := rfl

@[simp, grind =] theorem BipartiteBlockCode.equivSigma_symm_j {α β : Type*} [Fintype α] [Fintype β]
    (p : Σ j : Fin (min (Fintype.card α) (Fintype.card β) + 1),
      {f : Option α → Fin (j.1 + 1) // Surjective f ∧ f none = 0} ×
        {g : Option β → Fin (j.1 + 1) // Surjective g ∧ g none = Fin.last j.1}) :
    ((BipartiteBlockCode.equivSigma α β).symm p).j = p.1 := rfl

@[simp, grind =] theorem BipartiteBlockCode.equivSigma_symm_f {α β : Type*} [Fintype α] [Fintype β]
    (p : Σ j : Fin (min (Fintype.card α) (Fintype.card β) + 1),
      {f : Option α → Fin (j.1 + 1) // Surjective f ∧ f none = 0} ×
        {g : Option β → Fin (j.1 + 1) // Surjective g ∧ g none = Fin.last j.1}) :
    ((BipartiteBlockCode.equivSigma α β).symm p).f = p.2.1.1 := rfl

@[simp, grind =] theorem BipartiteBlockCode.equivSigma_symm_g {α β : Type*} [Fintype α] [Fintype β]
    (p : Σ j : Fin (min (Fintype.card α) (Fintype.card β) + 1),
      {f : Option α → Fin (j.1 + 1) // Surjective f ∧ f none = 0} ×
        {g : Option β → Fin (j.1 + 1) // Surjective g ∧ g none = Fin.last j.1}) :
    ((BipartiteBlockCode.equivSigma α β).symm p).g = p.2.2.1 := rfl

/-- Finite-type instance on `BipartiteBlockCode α β`. -/
noncomputable scoped instance instFintypeBipartiteBlockCode (α β : Type*)
    [Fintype α] [Fintype β] :
    Fintype (BipartiteBlockCode α β) := by
  classical
  exact Fintype.ofEquiv _ (BipartiteBlockCode.equivSigma α β).symm

/-- Exact cardinality of `BipartiteBlockCode α β` as a sum over `0 ≤ j ≤ min |α| |β|` of squared
factorials times Stirling numbers of the second kind. -/
theorem card_bipartiteBlockCode (α β : Type*) [Fintype α] [Fintype β] :
    Fintype.card (BipartiteBlockCode α β) =
      ∑ j ∈ Finset.range (min (Fintype.card α) (Fintype.card β) + 1),
        j.factorial ^ 2 * Nat.stirlingSecond (Fintype.card α + 1) (j + 1) *
          Nat.stirlingSecond (Fintype.card β + 1) (j + 1) := by
  classical
  rw [Fintype.card_congr (BipartiteBlockCode.equivSigma α β), Fintype.card_sigma]
  have hterm (j : Fin (min (Fintype.card α) (Fintype.card β) + 1)) :
      Fintype.card
          ({f : Option α → Fin (j.1 + 1) // Surjective f ∧ f none = 0} ×
            {g : Option β → Fin (j.1 + 1) // Surjective g ∧ g none = Fin.last j.1}) =
        j.1.factorial ^ 2 * Nat.stirlingSecond (Fintype.card α + 1) (j.1 + 1) *
          Nat.stirlingSecond (Fintype.card β + 1) (j.1 + 1) := by
    rw [Fintype.card_prod, card_surjective_eq_at, card_surjective_eq_at,
      Fintype.card_option, Fintype.card_option]
    ring
  simp_rw [hterm]
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ j.factorial ^ 2 * Nat.stirlingSecond (Fintype.card α + 1) (j + 1) *
      Nat.stirlingSecond (Fintype.card β + 1) (j + 1))
    (min (Fintype.card α) (Fintype.card β) + 1)

/-- Construct an acyclic orientation of `completeBipartiteGraph α β` from a block code
`c : BipartiteBlockCode α β` via the parity vertex height `Sum.inl a ↦ 2 * (c.f (some a) : ℕ)`
and `Sum.inr b ↦ 2 * (c.g (some b) : ℕ) + 1`. -/
private def ofBipartiteBlockCode {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) : (completeBipartiteGraph α β).AcyclicOrientation :=
  AcyclicOrientation.ofHeight (completeBipartiteGraph α β)
    (Sum.elim (fun a ↦ 2 * (c.f (some a) : ℕ)) (fun b ↦ 2 * (c.g (some b) : ℕ) + 1))
    (by
      rintro (a | b) (a' | b') hadj
      · simp at hadj
      · dsimp only [Sum.elim_inl, Sum.elim_inr]; omega
      · dsimp only [Sum.elim_inl, Sum.elim_inr]; omega
      · simp at hadj)

private lemma ofBipartiteBlockCode_adj_inl_inr {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) (a : α) (b : β) :
    (ofBipartiteBlockCode c).toDigraph.Adj (Sum.inl a) (Sum.inr b) ↔
      c.f (some a) ≤ c.g (some b) := by
  rw [ofBipartiteBlockCode, AcyclicOrientation.ofHeight_adj_iff]
  simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or,
    true_and, Sum.elim_inl, Sum.elim_inr, Fin.le_def]
  omega

private lemma ofBipartiteBlockCode_adj_inr_inl {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) (b : β) (a : α) :
    (ofBipartiteBlockCode c).toDigraph.Adj (Sum.inr b) (Sum.inl a) ↔
      c.g (some b) < c.f (some a) := by
  rw [ofBipartiteBlockCode, AcyclicOrientation.ofHeight_adj_iff]
  simp only [completeBipartiteGraph_adj, Sum.isRight_inr, Sum.isLeft_inl, and_self, or_true,
    true_and, Sum.elim_inl, Sum.elim_inr, Fin.lt_def]
  omega

/-- Dummy-augmented out-neighborhood map `Option α → Finset β` of an acyclic orientation `ρ` of
`completeBipartiteGraph α β`, mapping `none` to `Finset.univ` and `some a` to the set of `b : β`
with `ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b)`. -/
private noncomputable def optOutSet {α β : Type*} [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) : Option α → Finset β := by
  classical
  exact Option.elim' Finset.univ fun a ↦
    Finset.univ.filter fun b ↦ ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b)

private lemma optOutSet_none {α β : Type*} [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    optOutSet ρ none = Finset.univ := rfl

private lemma mem_optOutSet_some {α β : Type*} [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) :
    b ∈ optOutSet ρ (some a) ↔ ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b) := by
  classical
  simp [optOutSet]

private lemma optOutSet_total {α β : Type*} [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (x₁ x₂ : Option α) :
    optOutSet ρ x₁ ⊆ optOutSet ρ x₂ ∨ optOutSet ρ x₂ ⊆ optOutSet ρ x₁ := by
  cases x₁ with
  | none => exact Or.inr (Finset.subset_univ _)
  | some a₁ =>
    cases x₂ with
    | none => exact Or.inl (Finset.subset_univ _)
    | some a₂ =>
      by_contra! hnot
      obtain ⟨hnot₁, hnot₂⟩ := hnot
      rw [Finset.not_subset] at hnot₁ hnot₂
      obtain ⟨b₁, hb₁_in, hb₁_out⟩ := hnot₁
      obtain ⟨b₂, hb₂_in, hb₂_out⟩ := hnot₂
      rw [mem_optOutSet_some] at hb₁_in hb₁_out hb₂_in hb₂_out
      have hadj₂₁ : (completeBipartiteGraph α β).Adj (Sum.inl a₂) (Sum.inr b₁) := by simp
      have hadj₁₂ : (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inr b₂) := by simp
      have hrev₁ : ρ.toDigraph.Adj (Sum.inr b₁) (Sum.inl a₂) :=
        (ρ.adj_iff_or_rev.mp hadj₂₁).resolve_left hb₁_out
      have hrev₂ : ρ.toDigraph.Adj (Sum.inr b₂) (Sum.inl a₁) :=
        (ρ.adj_iff_or_rev.mp hadj₁₂).resolve_left hb₂_out
      exact ρ.isAcyclic (Sum.inl a₁)
        ((((TransGen.single hb₁_in).tail hrev₁).tail hb₂_in).tail hrev₂)

/-- Finite chain of distinct out-neighborhoods `{optOutSet ρ x | x : Option α}`. -/
private noncomputable def outChain {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) : Finset (Finset β) := by
  classical
  exact Finset.univ.image (optOutSet ρ)

private lemma mem_outChain_iff {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) {S : Finset β} :
    S ∈ outChain ρ ↔ ∃ x : Option α, optOutSet ρ x = S := by
  classical
  simp [outChain]

private lemma optOutSet_mem_outChain {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (x : Option α) :
    optOutSet ρ x ∈ outChain ρ :=
  (mem_outChain_iff ρ).mpr ⟨x, rfl⟩

private lemma outChain_total {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) {S T : Finset β}
    (hS : S ∈ outChain ρ) (hT : T ∈ outChain ρ) : S ⊆ T ∨ T ⊆ S := by
  obtain ⟨x₁, rfl⟩ := (mem_outChain_iff ρ).mp hS
  obtain ⟨x₂, rfl⟩ := (mem_outChain_iff ρ).mp hT
  exact optOutSet_total ρ x₁ x₂

private lemma outChain_card_pos {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    1 ≤ (outChain ρ).card :=
  Finset.card_pos.mpr ⟨Finset.univ, (mem_outChain_iff ρ).mpr ⟨none, rfl⟩⟩

private lemma outChain_card_le {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    (outChain ρ).card ≤ min (Fintype.card α) (Fintype.card β) + 1 := by
  classical
  have hle_α : (outChain ρ).card ≤ Fintype.card α + 1 := by
    have h := Finset.card_image_le (f := optOutSet ρ) (s := Finset.univ)
    simpa [outChain, Fintype.card_option] using h
  have hle_β : (outChain ρ).card ≤ Fintype.card β + 1 := by
    have hinj : Set.InjOn Finset.card (outChain ρ : Set (Finset β)) := by
      intro S₁ hS₁ S₂ hS₂ hcard
      rcases outChain_total ρ hS₁ hS₂ with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
      · exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    have hsub : (outChain ρ).image Finset.card ⊆ Finset.range (Fintype.card β + 1) := by
      intro n hn
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
    calc
      (outChain ρ).card = ((outChain ρ).image Finset.card).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Fintype.card β + 1)).card := Finset.card_le_card hsub
      _ = Fintype.card β + 1 := Finset.card_range _
  omega

/-- Descending-inclusion rank of a set `S` in `outChain ρ`: the number of strict supersets of `S`
belonging to `outChain ρ`. -/
private noncomputable def outRank {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (S : Finset β) : ℕ := by
  classical
  exact ((outChain ρ).filter fun T ↦ S ⊂ T).card

private lemma outRank_univ {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    outRank ρ Finset.univ = 0 := by
  classical
  simp only [outRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun T _ hsub ↦ not_ssubset_of_subset (Finset.subset_univ T) hsub

private lemma outRank_lt_card {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) {S : Finset β}
    (hS : S ∈ outChain ρ) :
    outRank ρ S < (outChain ρ).card := by
  classical
  have hsub : (outChain ρ).filter (fun T ↦ S ⊂ T) ⊂ outChain ρ :=
    Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
      ⟨S, hS, by simp⟩
  exact Finset.card_lt_card hsub

private lemma outRank_lt_of_ssubset {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) {S₁ S₂ : Finset β}
    (hS₂ : S₂ ∈ outChain ρ) (hss : S₁ ⊂ S₂) :
    outRank ρ S₂ < outRank ρ S₁ := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hss.trans hT.2⟩
  · exact ⟨S₂, Finset.mem_filter.mpr ⟨hS₂, hss⟩, by simp⟩

private lemma outRank_le_iff_subset {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) {S₁ S₂ : Finset β}
    (hS₁ : S₁ ∈ outChain ρ) (hS₂ : S₂ ∈ outChain ρ) :
    outRank ρ S₁ ≤ outRank ρ S₂ ↔ S₂ ⊆ S₁ := by
  constructor
  · intro hle
    rcases outChain_total ρ hS₁ hS₂ with hsub | hsub
    · rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact Finset.Subset.refl _
      · exact absurd (outRank_lt_of_ssubset ρ hS₂ hss) (not_lt_of_ge hle)
    · exact hsub
  · intro hsub
    rcases eq_or_ssubset_of_subset hsub with rfl | hss
    · exact le_rfl
    · exact (outRank_lt_of_ssubset ρ hS₁ hss).le

private lemma outRank_injOn {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) {S₁ S₂ : Finset β}
    (hS₁ : S₁ ∈ outChain ρ) (hS₂ : S₂ ∈ outChain ρ)
    (heq : outRank ρ S₁ = outRank ρ S₂) : S₁ = S₂ :=
  Finset.Subset.antisymm ((outRank_le_iff_subset ρ hS₂ hS₁).mp heq.ge)
    ((outRank_le_iff_subset ρ hS₁ hS₂).mp heq.le)

/-- Extract the alternating-interval block code from an acyclic orientation of
`completeBipartiteGraph α β` by ordering `outChain ρ` under strict superset count. -/
private noncomputable def toBipartiteBlockCode {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) : BipartiteBlockCode α β := by
  classical
  have hpos := outChain_card_pos ρ
  have hle := outChain_card_le ρ
  let j₀ : ℕ := (outChain ρ).card - 1
  have hj_card : j₀ + 1 = (outChain ρ).card := by omega
  let j : Fin (min (Fintype.card α) (Fintype.card β) + 1) := ⟨j₀, by omega⟩
  let f : Option α → Fin (j.1 + 1) := fun x ↦
    ⟨outRank ρ (optOutSet ρ x), by rw [show j.1 + 1 = (outChain ρ).card from hj_card]
                                   exact outRank_lt_card ρ (optOutSet_mem_outChain ρ x)⟩
  have hf_none : f none = 0 := Fin.ext (outRank_univ ρ)
  have hf_le_iff (x₁ x₂ : Option α) : f x₁ ≤ f x₂ ↔ optOutSet ρ x₂ ⊆ optOutSet ρ x₁ := by
    rw [Fin.le_def]
    exact outRank_le_iff_subset ρ (optOutSet_mem_outChain ρ x₁) (optOutSet_mem_outChain ρ x₂)
  have hsurj_f : Surjective f := by
    let rMap : outChain ρ → Fin (j.1 + 1) := fun S ↦
      ⟨outRank ρ S.1, hj_card ▸ outRank_lt_card ρ S.2⟩
    have hr_bij : Bijective rMap := by
      refine (Fintype.bijective_iff_injective_and_card rMap).mpr ⟨fun S₁ S₂ h ↦ ?_, ?_⟩
      · exact Subtype.ext (outRank_injOn ρ S₁.2 S₂.2 (Fin.mk.inj h))
      · rw [Fintype.card_coe, Fintype.card_fin, hj_card]
    intro i
    obtain ⟨⟨S, hS⟩, rfl⟩ := hr_bij.2 i
    obtain ⟨x, rfl⟩ := (mem_outChain_iff ρ).mp hS
    exact ⟨x, rfl⟩
  let fib (b : β) : Finset (Option α) := Finset.univ.filter fun x ↦ b ∈ optOutSet ρ x
  have hfib_ne (b : β) : (fib b).Nonempty :=
    ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [optOutSet_none]⟩⟩
  let g : Option β → Fin (j.1 + 1) :=
    Option.elim' (Fin.last j.1) fun b ↦ (fib b).sup' (hfib_ne b) f
  have hsurj_g : Surjective g := by
    intro i
    rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
    · exact ⟨none, rfl⟩
    · rw [Fin.lt_def, Fin.val_last] at hlt
      let i' : Fin (j.1 + 1) := ⟨i.1 + 1, Nat.add_lt_add_right hlt 1⟩
      obtain ⟨x₀, hx₀⟩ := hsurj_f i
      obtain ⟨x₁, hx₁⟩ := hsurj_f i'
      have hsub : optOutSet ρ x₁ ⊆ optOutSet ρ x₀ :=
        (hf_le_iff x₀ x₁).mp (by rw [hx₀, hx₁, Fin.le_def]; exact Nat.le_succ i.1)
      have hne_set : optOutSet ρ x₁ ≠ optOutSet ρ x₀ := fun heq ↦ by
        have hfeq : f x₁ = f x₀ := Fin.ext (congrArg (outRank ρ) heq)
        rw [hx₀, hx₁, Fin.ext_iff] at hfeq
        exact Nat.succ_ne_self i.1 hfeq
      obtain ⟨b, hb₀, hb₁⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩)
      refine ⟨some b, le_antisymm ?_ ?_⟩
      · refine Finset.sup'_le (hfib_ne b) f fun x hx ↦ ?_
        have hbx : b ∈ optOutSet ρ x := (Finset.mem_filter.mp hx).2
        have hnot_le : ¬ i' ≤ f x := fun hle' ↦ by
          rw [← hx₁] at hle'
          exact hb₁ ((hf_le_iff x₁ x).mp hle' hbx)
        rw [not_le, Fin.lt_def] at hnot_le
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hnot_le)
      · rw [← hx₀]
        exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩)
  exact
    { j := j
      f := f
      g := g
      surjective_f := hsurj_f
      f_none := hf_none
      surjective_g := hsurj_g
      g_none := rfl }

private lemma toBipartiteBlockCode_f_le_g_iff {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) :
    (toBipartiteBlockCode ρ).f (some a) ≤ (toBipartiteBlockCode ρ).g (some b) ↔
      ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b) := by
  classical
  let fib : Finset (Option α) := Finset.univ.filter fun x ↦ b ∈ optOutSet ρ x
  have hfib_ne : fib.Nonempty :=
    ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [optOutSet_none]⟩⟩
  change (toBipartiteBlockCode ρ).f (some a) ≤ fib.sup' hfib_ne (toBipartiteBlockCode ρ).f ↔ _
  constructor
  · intro hle
    obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup' hfib_ne (toBipartiteBlockCode ρ).f
    rw [hsup, Fin.le_def] at hle
    have hsub : optOutSet ρ x ⊆ optOutSet ρ (some a) :=
      (outRank_le_iff_subset ρ (optOutSet_mem_outChain ρ (some a))
        (optOutSet_mem_outChain ρ x)).mp hle
    exact (mem_optOutSet_some ρ a b).mp (hsub (Finset.mem_filter.mp hx).2)
  · intro hadj
    exact Finset.le_sup' (toBipartiteBlockCode ρ).f
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_optOutSet_some ρ a b).mpr hadj⟩)

private lemma ofBipartiteBlockCode_toBipartiteBlockCode {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) :
    ofBipartiteBlockCode (toBipartiteBlockCode ρ) = ρ := by
  have hno_inl (σ : (completeBipartiteGraph α β).AcyclicOrientation) (a a' : α) :
      ¬ σ.toDigraph.Adj (Sum.inl a) (Sum.inl a') := fun h ↦ by
    have hadj := σ.adj_of_toDigraph_adj h
    simp at hadj
  have hno_inr (σ : (completeBipartiteGraph α β).AcyclicOrientation) (b b' : β) :
      ¬ σ.toDigraph.Adj (Sum.inr b) (Sum.inr b') := fun h ↦ by
    have hadj := σ.adj_of_toDigraph_adj h
    simp at hadj
  ext u v
  rcases u with a | b <;> rcases v with a' | b'
  · exact iff_of_false (hno_inl _ a a') (hno_inl _ a a')
  · rw [ofBipartiteBlockCode_adj_inl_inr, toBipartiteBlockCode_f_le_g_iff]
  · rw [ofBipartiteBlockCode_adj_inr_inl, ← not_le, toBipartiteBlockCode_f_le_g_iff]
    have hadj : (completeBipartiteGraph α β).Adj (Sum.inl a') (Sum.inr b) := by simp
    exact ⟨fun hnot ↦ (ρ.adj_iff_or_rev.mp hadj).resolve_left hnot,
      fun hrev hfwd ↦ ρ.not_adj_symm hfwd hrev⟩
  · exact iff_of_false (hno_inr _ b b') (hno_inr _ b b')

private lemma toBipartiteBlockCode_ofBipartiteBlockCode {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) :
    toBipartiteBlockCode (ofBipartiteBlockCode c) = c := by
  classical
  let ρ := ofBipartiteBlockCode c
  let F : Fin (c.j.1 + 1) → Finset β := fun i ↦ Finset.univ.filter fun b ↦ i ≤ c.g (some b)
  have hopt (x : Option α) : optOutSet ρ x = F (c.f x) := by
    cases x with
    | none =>
      ext b
      simp [optOutSet_none, F, c.f_none]
    | some a =>
      ext b
      simp [mem_optOutSet_some, ρ, ofBipartiteBlockCode_adj_inl_inr, F]
  have hF_ssub_iff (i₁ i₂ : Fin (c.j.1 + 1)) : F i₂ ⊂ F i₁ ↔ i₁ < i₂ := by
    constructor
    · intro hss
      by_contra hnot
      have hle : i₂ ≤ i₁ := le_of_not_gt hnot
      have hsub : F i₁ ⊆ F i₂ := fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans (Finset.mem_filter.mp hb).2⟩
      exact not_ssubset_of_subset hsub hss
    · intro hlt
      have hsub : F i₂ ⊆ F i₁ := fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le.trans (Finset.mem_filter.mp hb).2⟩
      have hi₁_ne : i₁ ≠ Fin.last c.j.1 := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i₂))
      obtain ⟨y, hy⟩ := c.surjective_g i₁
      cases y with
      | none => exact False.elim (hi₁_ne (hy.symm.trans c.g_none))
      | some b =>
        refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨b, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.ge⟩
        · simp [F, hy, not_le.mpr hlt]
  have hF_inj : Injective F := fun i₁ i₂ heq ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (heq ▸ (hF_ssub_iff i₁ i₂).mpr hlt) (irrefl _)
    · rfl
    · exact absurd (heq ▸ (hF_ssub_iff i₂ i₁).mpr hgt) (irrefl _)
  have hChain_eq : outChain ρ = Finset.univ.image F := by
    ext S
    rw [mem_outChain_iff, Finset.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c.f x, Finset.mem_univ _, (hopt x).symm⟩
    · rintro ⟨i, -, rfl⟩
      obtain ⟨x, rfl⟩ := c.surjective_f i
      exact ⟨x, hopt x⟩
  have hChain_card : (outChain ρ).card = c.j.1 + 1 := by
    rw [hChain_eq, Finset.card_image_of_injective _ hF_inj, Finset.card_univ, Fintype.card_fin]
  have hj_eq : (toBipartiteBlockCode ρ).j = c.j := Fin.ext (by
    change (outChain ρ).card - 1 = c.j.1
    omega)
  have hf_val (x : Option α) : ((toBipartiteBlockCode ρ).f x : ℕ) = (c.f x : ℕ) := by
    change outRank ρ (optOutSet ρ x) = (c.f x : ℕ)
    rw [outRank, hopt x, hChain_eq]
    have hfilt : (Finset.univ.image F).filter (fun T ↦ F (c.f x) ⊂ T) =
        (Finset.univ.filter fun i : Fin (c.j.1 + 1) ↦ i < c.f x).image F := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hss⟩
        exact ⟨i, (hF_ssub_iff i (c.f x)).mp hss, rfl⟩
      · rintro ⟨i, hlt, rfl⟩
        exact ⟨⟨i, rfl⟩, (hF_ssub_iff i (c.f x)).mpr hlt⟩
    rw [hfilt, Finset.card_image_of_injective _ hF_inj]
    have hIio : (Finset.univ.filter fun i : Fin (c.j.1 + 1) ↦ i < c.f x) = Finset.Iio (c.f x) := by
      ext i; simp
    rw [hIio, Fin.card_Iio]
  refine BipartiteBlockCode.ext_val hj_eq hf_val fun y ↦ ?_
  cases y with
  | none =>
    have h1 : ((toBipartiteBlockCode ρ).g none : ℕ) = (toBipartiteBlockCode ρ).j.1 := by
      rw [(toBipartiteBlockCode ρ).g_none, Fin.val_last]
    have h2 : (c.g none : ℕ) = c.j.1 := by
      rw [c.g_none, Fin.val_last]
    rw [h1, h2, hj_eq]
  | some b =>
    let fib : Finset (Option α) := Finset.univ.filter fun x ↦ b ∈ optOutSet ρ x
    have hfib_ne : fib.Nonempty :=
      ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [optOutSet_none]⟩⟩
    obtain ⟨x_max, hx_max, hsup⟩ :=
      Finset.exists_mem_eq_sup' hfib_ne (toBipartiteBlockCode ρ).f
    have hg_eq : (toBipartiteBlockCode ρ).g (some b) = (toBipartiteBlockCode ρ).f x_max := hsup
    rw [hg_eq, hf_val x_max]
    apply le_antisymm
    · have hb_in : b ∈ F (c.f x_max) := hopt x_max ▸ (Finset.mem_filter.mp hx_max).2
      exact Fin.le_def.mp (Finset.mem_filter.mp hb_in).2
    · obtain ⟨x₀, hx₀⟩ := c.surjective_f (c.g (some b))
      have hb₀ : b ∈ optOutSet ρ x₀ := by
        rw [hopt x₀, hx₀]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hle_sup : (toBipartiteBlockCode ρ).f x₀ ≤ (toBipartiteBlockCode ρ).f x_max := by
        rw [← hsup]
        exact Finset.le_sup' (toBipartiteBlockCode ρ).f
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩)
      rw [Fin.le_def, hf_val x₀, hf_val x_max, hx₀] at hle_sup
      exact hle_sup

/-- Canonical bijection between acyclic orientations of `completeBipartiteGraph α β` and
dummy-augmented alternating-interval block codes `BipartiteBlockCode α β`. The inverse map sends
`c` to the orientation induced by the parity height `Sum.inl a ↦ 2 * (c.f (some a) : ℕ)` and
`Sum.inr b ↦ 2 * (c.g (some b) : ℕ) + 1`, directing `Sum.inl a` to `Sum.inr b` iff
`c.f (some a) ≤ c.g (some b)`. -/
noncomputable def completeBipartiteBlockEquiv {α β : Type*} [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).AcyclicOrientation ≃ BipartiteBlockCode α β where
  toFun := toBipartiteBlockCode
  invFun := ofBipartiteBlockCode
  left_inv := ofBipartiteBlockCode_toBipartiteBlockCode
  right_inv := toBipartiteBlockCode_ofBipartiteBlockCode

/-- Explicit height-map characterization of `completeBipartiteBlockEquiv.symm`. -/
theorem completeBipartiteBlockEquiv_symm_eq_ofHeight {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) :
    completeBipartiteBlockEquiv.symm c =
      AcyclicOrientation.ofHeight (completeBipartiteGraph α β)
        (Sum.elim (fun a ↦ 2 * (c.f (some a) : ℕ)) (fun b ↦ 2 * (c.g (some b) : ℕ) + 1))
        (by
          rintro (a | b) (a' | b') hadj
          · simp at hadj
          · dsimp only [Sum.elim_inl, Sum.elim_inr]; omega
          · dsimp only [Sum.elim_inl, Sum.elim_inr]; omega
          · simp at hadj) := by rfl

@[simp, grind =]
theorem completeBipartiteBlockEquiv_symm_adj_inl_inr {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) (a : α) (b : β) :
    (completeBipartiteBlockEquiv.symm c).toDigraph.Adj (Sum.inl a) (Sum.inr b) ↔
      c.f (some a) ≤ c.g (some b) :=
  ofBipartiteBlockCode_adj_inl_inr c a b

@[simp, grind =]
theorem completeBipartiteBlockEquiv_symm_adj_inr_inl {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) (b : β) (a : α) :
    (completeBipartiteBlockEquiv.symm c).toDigraph.Adj (Sum.inr b) (Sum.inl a) ↔
      c.g (some b) < c.f (some a) :=
  ofBipartiteBlockCode_adj_inr_inl c b a

@[simp]
theorem not_completeBipartiteBlockEquiv_symm_adj_inl_inl {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) (a₁ a₂ : α) :
    ¬ (completeBipartiteBlockEquiv.symm c).toDigraph.Adj (Sum.inl a₁) (Sum.inl a₂) := by
  intro h
  have hadj := (completeBipartiteBlockEquiv.symm c).adj_of_toDigraph_adj h
  simp at hadj

@[simp]
theorem not_completeBipartiteBlockEquiv_symm_adj_inr_inr {α β : Type*} [Fintype α] [Fintype β]
    (c : BipartiteBlockCode α β) (b₁ b₂ : β) :
    ¬ (completeBipartiteBlockEquiv.symm c).toDigraph.Adj (Sum.inr b₁) (Sum.inr b₂) := by
  intro h
  have hadj := (completeBipartiteBlockEquiv.symm c).adj_of_toDigraph_adj h
  simp at hadj

@[simp, grind =]
theorem completeBipartiteBlockEquiv_f_le_g_iff {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) :
    (completeBipartiteBlockEquiv ρ).f (some a) ≤ (completeBipartiteBlockEquiv ρ).g (some b) ↔
      ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b) :=
  toBipartiteBlockCode_f_le_g_iff ρ a b

@[simp, grind =]
theorem completeBipartiteBlockEquiv_g_lt_f_iff {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a : α) (b : β) :
    (completeBipartiteBlockEquiv ρ).g (some b) < (completeBipartiteBlockEquiv ρ).f (some a) ↔
      ρ.toDigraph.Adj (Sum.inr b) (Sum.inl a) := by
  rw [← not_le, completeBipartiteBlockEquiv_f_le_g_iff]
  have hadj : (completeBipartiteGraph α β).Adj (Sum.inl a) (Sum.inr b) := by simp
  exact ⟨fun hnot ↦ (ρ.adj_iff_or_rev.mp hadj).resolve_left hnot,
    fun hrev hfwd ↦ ρ.not_adj_symm hfwd hrev⟩

/-- Twin-equivalence characterization on the left bipartite part `α`: two vertices `a₁, a₂ : α`
lie in the same block under `completeBipartiteBlockEquiv ρ` if and only if they have identical
edge orientations toward every vertex `b : β` in `ρ`. -/
theorem completeBipartiteBlockEquiv_f_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (a₁ a₂ : α) :
    (completeBipartiteBlockEquiv ρ).f (some a₁) = (completeBipartiteBlockEquiv ρ).f (some a₂) ↔
      ∀ b : β,
        ρ.toDigraph.Adj (Sum.inl a₁) (Sum.inr b) ↔ ρ.toDigraph.Adj (Sum.inl a₂) (Sum.inr b) := by
  let c := completeBipartiteBlockEquiv ρ
  simp_rw [← completeBipartiteBlockEquiv_f_le_g_iff]
  constructor
  · intro heq b
    rw [heq]
  · intro hall
    have hupper (i : Fin (c.j.1 + 1)) : c.f (some a₁) ≤ i ↔ c.f (some a₂) ≤ i := by
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
      · simp [Fin.le_last]
      · obtain ⟨y, rfl⟩ := c.surjective_g i
        cases y with
        | none => exact False.elim ((ne_of_lt hlt) c.g_none)
        | some b => exact hall b
    exact le_antisymm ((hupper (c.f (some a₂))).mpr le_rfl) ((hupper (c.f (some a₁))).mp le_rfl)

/-- Twin-equivalence characterization on the right bipartite part `β`: two vertices `b₁, b₂ : β`
lie in the same block under `completeBipartiteBlockEquiv ρ` if and only if they have identical
edge orientations relative to every vertex `a : α` in `ρ`. -/
theorem completeBipartiteBlockEquiv_g_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    (ρ : (completeBipartiteGraph α β).AcyclicOrientation) (b₁ b₂ : β) :
    (completeBipartiteBlockEquiv ρ).g (some b₁) = (completeBipartiteBlockEquiv ρ).g (some b₂) ↔
      ∀ a : α,
        ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b₁) ↔ ρ.toDigraph.Adj (Sum.inl a) (Sum.inr b₂) := by
  let c := completeBipartiteBlockEquiv ρ
  simp_rw [← completeBipartiteBlockEquiv_f_le_g_iff]
  constructor
  · intro heq a
    rw [heq]
  · intro hall
    have hlower (i : Fin (c.j.1 + 1)) : i ≤ c.g (some b₁) ↔ i ≤ c.g (some b₂) := by
      rcases eq_or_ne i 0 with rfl | hne0
      · simp
      · obtain ⟨x, rfl⟩ := c.surjective_f i
        cases x with
        | none => exact False.elim (hne0 c.f_none)
        | some a => exact hall a
    exact le_antisymm ((hlower (c.g (some b₁))).mp le_rfl) ((hlower (c.g (some b₂))).mpr le_rfl)

end BipartiteBlockBijection

/-! ### Enumeration of acyclic orientations of $K_{n_1, n_2}$ -/

section BipartiteEnumeration

/-- Zero-indexed Stirling-number formula for the number of acyclic orientations of
`completeBipartiteGraph α β` on arbitrary finite types `α` and `β`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_range (α β : Type*)
    [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).acyclicOrientationCount =
      ∑ j ∈ Finset.range (min (Fintype.card α) (Fintype.card β) + 1),
        j.factorial ^ 2 * Nat.stirlingSecond (Fintype.card α + 1) (j + 1) *
          Nat.stirlingSecond (Fintype.card β + 1) (j + 1) := by
  rw [acyclicOrientationCount_eq_fintype_card, Fintype.card_congr completeBipartiteBlockEquiv,
    card_bipartiteBlockCode]

/-- One-indexed Stirling-number formula for the number of acyclic orientations of
`completeBipartiteGraph α β` on arbitrary finite types `α` and `β`. -/
theorem acyclicOrientationCount_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).acyclicOrientationCount =
      ∑ k ∈ Finset.Icc 1 (min (Fintype.card α + 1) (Fintype.card β + 1)),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (Fintype.card α + 1) k *
          Nat.stirlingSecond (Fintype.card β + 1) k := by
  rw [acyclicOrientationCount_completeBipartiteGraph_range]
  refine Finset.sum_nbij (· + 1)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega)
    (fun i _ j _ hij ↦ by dsimp only at hij; omega)
    (fun k hk ↦ ⟨k - 1, by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega⟩)
    (fun _ _ ↦ by simp)

/-- The number of acyclic orientations of `completeBipartiteGraph (Fin n₁) (Fin n₂)` equals
`∑ k ∈ Finset.Icc 1 (min (n₁ + 1) (n₂ + 1)), (k - 1)!^2 * S(n₁ + 1, k) * S(n₂ + 1, k)`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_fin (n₁ n₂ : ℕ) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount =
      ∑ k ∈ Finset.Icc 1 (min (n₁ + 1) (n₂ + 1)),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k *
          Nat.stirlingSecond (n₂ + 1) k := by
  simpa [Fintype.card_fin] using
    acyclicOrientationCount_completeBipartiteGraph (Fin n₁) (Fin n₂)

/-- Zero-indexed `Finset.range (min n₁ n₂ + 1)` variant for the number of acyclic orientations of
`completeBipartiteGraph (Fin n₁) (Fin n₂)`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_fin_range (n₁ n₂ : ℕ) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount =
      ∑ j ∈ Finset.range (min n₁ n₂ + 1),
        j.factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) (j + 1) *
          Nat.stirlingSecond (n₂ + 1) (j + 1) := by
  simpa [Fintype.card_fin] using
    acyclicOrientationCount_completeBipartiteGraph_range (Fin n₁) (Fin n₂)

/-- Evaluation of `(-1) ^ (n₁ + n₂) * P_{K_{n₁, n₂}}(-1)` via Stanley's chromatic reciprocity and
the Stirling-number formula for `completeBipartiteGraph (Fin n₁) (Fin n₂)`. -/
theorem eval_chromaticPolynomial_completeBipartiteGraph_neg_one (n₁ n₂ : ℕ) :
    (-1 : ℤ) ^ (n₁ + n₂) *
        (completeBipartiteGraph (Fin n₁) (Fin n₂)).chromaticPolynomial.eval (-1) =
      ∑ k ∈ Finset.Icc 1 (min (n₁ + 1) (n₂ + 1)),
        ((k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k *
          Nat.stirlingSecond (n₂ + 1) k : ℤ) := by
  let G := completeBipartiteGraph (Fin n₁) (Fin n₂)
  have hstanley := G.acyclicOrientationCount_eq_eval_chromaticPolynomial_neg_one
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hstanley
  rw [← hstanley, acyclicOrientationCount_completeBipartiteGraph_fin]
  push_cast
  rfl

end BipartiteEnumeration

/-! ### Intra-part edge addition $K_{n_1, n_2} + e_1$ -/

section IntraPartEdgeAddition

/-- Contracting an intra-part pair `s(Sum.inl a₁, Sum.inl a₂)` (`a₁ ≠ a₂`) in
`completeBipartiteGraph α β` yields a graph canonically isomorphic to
`completeBipartiteGraph {a : α // a ≠ a₂} β`. -/
noncomputable def completeBipartiteGraphContractInlIso {α β : Type*} {a₁ a₂ : α}
    (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph α β).contractEdge s(Sum.inl a₁, Sum.inl a₂) ≃g
      completeBipartiteGraph {a : α // a ≠ a₂} β := by
  classical
  let e : Sym2 (α ⊕ β) := s(Sum.inl a₁, Sum.inl a₂)
  let emb : ({a : α // a ≠ a₂} ⊕ β) → Quotient (edgeSetoid e) :=
    Sum.elim (fun a ↦ contractProj e (Sum.inl a.1)) (fun b ↦ contractProj e (Sum.inr b))
  have hemb_inj : Injective emb := by
    rintro (⟨x, hx⟩ | b₁) (⟨y, hy⟩ | b₂) heq
    · rcases contractProj_eq_iff.mp heq with h | hpair
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      · rcases Sym2.eq_iff.mp hpair with ⟨_, hy₂⟩ | ⟨hx₂, _⟩
        · exact False.elim (hy (Sum.inl.inj hy₂))
        · exact False.elim (hx (Sum.inl.inj hx₂))
    · rcases contractProj_eq_iff.mp heq with h | hpair
      · nomatch h
      · rcases Sym2.eq_iff.mp hpair with ⟨_, hb⟩ | ⟨_, hb⟩ <;> nomatch hb
    · rcases contractProj_eq_iff.mp heq with h | hpair
      · nomatch h
      · rcases Sym2.eq_iff.mp hpair with ⟨hb, _⟩ | ⟨hb, _⟩ <;> nomatch hb
    · rcases contractProj_eq_iff.mp heq with h | hpair
      · exact congrArg Sum.inr (Sum.inr.inj h)
      · rcases Sym2.eq_iff.mp hpair with ⟨hb, _⟩ | ⟨hb, _⟩ <;> nomatch hb
  have hemb_surj : Surjective emb := by
    intro c
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    rcases u with a | b
    · by_cases ha : a = a₂
      · subst ha
        exact ⟨Sum.inl ⟨a₁, hne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  have hisLeft {u v : α ⊕ β} (hp : contractProj e u = contractProj e v) :
      u.isLeft = v.isLeft ∧ u.isRight = v.isRight := by
    rcases contractProj_eq_iff.mp hp with rfl | hpair
    · exact ⟨rfl, rfl⟩
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  exact
    (RelIso.mk (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩) fun {u v} ↦ by
      change ((completeBipartiteGraph α β).contractEdge e).Adj (emb u) (emb v) ↔
        (completeBipartiteGraph {a : α // a ≠ a₂} β).Adj u v
      rw [contractEdge_adj_iff]
      constructor
      · rintro ⟨_, x, y, hxy, hx, hy⟩
        rcases u with ⟨a, ha⟩ | b₁ <;> rcases v with ⟨a', ha'⟩ | b₂
        · have hxL : x.isLeft = true := (hisLeft hx).1.trans rfl
          have hyL : y.isLeft = true := (hisLeft hy).1.trans rfl
          rw [completeBipartiteGraph_adj, hxL, hyL] at hxy
          rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all
        · simp
        · simp
        · have hxR : x.isRight = true := (hisLeft hx).2.trans rfl
          have hyR : y.isRight = true := (hisLeft hy).2.trans rfl
          rw [completeBipartiteGraph_adj, hxR, hyR] at hxy
          rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all
      · intro huv
        refine ⟨fun heq ↦ huv.ne (hemb_inj heq), ?_⟩
        rcases u with ⟨a, _⟩ | b <;> rcases v with ⟨a', _⟩ | b'
        · simp at huv
        · exact ⟨Sum.inl a, Sum.inr b', by simp, rfl, rfl⟩
        · exact ⟨Sum.inr b, Sum.inl a', by simp, rfl, rfl⟩
        · simp at huv).symm

/-- Contracting an intra-part pair `s(Sum.inl a₁, Sum.inl a₂)` (`a₁ ≠ a₂`, `1 < n₁`) in
`completeBipartiteGraph (Fin n₁) (Fin n₂)` yields a graph isomorphic to
`completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂)`. -/
noncomputable def completeBipartiteGraphContractInlFinIso (n₁ n₂ : ℕ) (hn₁ : 1 < n₁)
    {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).contractEdge s(Sum.inl a₁, Sum.inl a₂) ≃g
      completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂) := by
  have hm : (n₁ - 1) + 1 = n₁ := Nat.sub_add_cancel hn₁.le
  let a₂' : Fin ((n₁ - 1) + 1) := a₂.cast hm.symm
  let eqvLeft : {a : Fin n₁ // a ≠ a₂} ≃ Fin (n₁ - 1) :=
    (Equiv.ofBijective
      (fun i : Fin (n₁ - 1) ↦
        (⟨(a₂'.succAbove i).cast hm, fun h ↦
          Fin.succAbove_ne a₂' i (by
            ext
            simpa [a₂'] using congrArg Fin.val h)⟩ : {a : Fin n₁ // a ≠ a₂}))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij ↦ (Fin.succAbove_right_injective (p := a₂'))
          (Fin.ext (by simpa using congrArg (fun z : {a : Fin n₁ // a ≠ a₂} ↦ z.1.1) hij)),
         by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
              Fintype.card_fin]⟩)).symm
  exact (completeBipartiteGraphContractInlIso hne).trans
    (completeBipartiteGraphCongr eqvLeft (Equiv.refl (Fin n₂)))

/-- Adding an edge between two distinct vertices `a₁ ≠ a₂` in the left part `α` of
`completeBipartiteGraph α β` satisfies
`a(K_{α, β} + {a₁, a₂}) = a(K_{α, β}) + a(K_{α \ {a₂}, β})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_sup_edge_subtype
    {α β : Type*} [Finite α] [Finite β] {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph α β ⊔
        SimpleGraph.fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount =
      (completeBipartiteGraph α β).acyclicOrientationCount +
        (completeBipartiteGraph {a : α // a ≠ a₂} β).acyclicOrientationCount := by
  have hne_sum : (Sum.inl a₁ : α ⊕ β) ≠ Sum.inl a₂ := fun h ↦ hne (Sum.inl.inj h)
  have hnot_adj : ¬ (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inl a₂) := by simp
  rw [SimpleGraph.acyclicOrientationCount_sup_fromEdgeSet_singleton hne_sum hnot_adj,
    (completeBipartiteGraphContractInlIso hne).acyclicOrientationCount_eq]

/-- Adding an edge joining two distinct vertices `a₁ ≠ a₂` in the left bipartite block of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` (`1 < n₁`) satisfies
`a(K_{n₁, n₂} + e₁) = a(K_{n₁, n₂}) + a(K_{n₁ - 1, n₂})`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_sup_edge (n₁ n₂ : ℕ) (hn₁ : 1 < n₁)
    {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
        SimpleGraph.fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount =
      (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount +
        (completeBipartiteGraph (Fin (n₁ - 1)) (Fin n₂)).acyclicOrientationCount := by
  have hne_sum : (Sum.inl a₁ : Fin n₁ ⊕ Fin n₂) ≠ Sum.inl a₂ := fun h ↦ hne (Sum.inl.inj h)
  have hnot_adj : ¬ (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (Sum.inl a₁) (Sum.inl a₂) := by
    simp
  rw [SimpleGraph.acyclicOrientationCount_sup_fromEdgeSet_singleton hne_sum hnot_adj,
    (completeBipartiteGraphContractInlFinIso n₁ n₂ hn₁ hne).acyclicOrientationCount_eq]

end IntraPartEdgeAddition

/-! ### Identification with negative-order poly-Bernoulli numbers -/

section PolyBernoulliIdentification

/-- The number of acyclic orientations of `completeBipartiteGraph (Fin n₁) (Fin n₂)` equals
Kaneko's negative-order poly-Bernoulli number `Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli (n₁ n₂ : ℕ) :
    ((completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount : ℚ) =
      Bernoulli.intPolyBernoulli (-(n₂ : ℤ)) n₁ := by
  rw [acyclicOrientationCount_completeBipartiteGraph_fin,
    Bernoulli.intPolyBernoulli_neg_natCast_eq_sum_Icc]
  push_cast
  rfl

/-- Symmetric form of the poly-Bernoulli identification: the number of acyclic orientations of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` equals `Bernoulli.intPolyBernoulli (-(n₁ : ℤ)) n₂`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli_symm (n₁ n₂ : ℕ) :
    ((completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount : ℚ) =
      Bernoulli.intPolyBernoulli (-(n₁ : ℤ)) n₂ :=
  (acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli n₁ n₂).trans
    (Bernoulli.intPolyBernoulli_neg_natCast_symm n₂ n₁)

end PolyBernoulliIdentification

/-! ### Closed forms for $n_1 \in \{1, 2\}$ and numerical evaluations -/

section ClosedFormsAndTables

/-- Every star complete bipartite graph `completeBipartiteGraph (Fin 1) (Fin n)` is a tree. -/
theorem isTree_completeBipartiteGraph_one_left (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsTree := by
  rw [isTree_iff, connected_iff]
  refine ⟨⟨fun u v ↦ ?_, ⟨Sum.inl 0⟩⟩, ?_⟩
  · have hreach (x : Fin 1 ⊕ Fin n) :
        (completeBipartiteGraph (Fin 1) (Fin n)).Reachable (Sum.inl 0) x := by
      rcases x with a | b
      · rw [Subsingleton.elim a 0]
      · exact Adj.reachable (by simp)
    exact (hreach u).symm.trans (hreach v)
  · intro v c hc
    have hlen := hc.three_le_length
    have hnodup := hc.support_nodup
    cases c with
    | nil => simp at hlen
    | @cons _ u₁ _ h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | @cons _ u₂ _ h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | @cons _ u₃ _ h₃ p₃ =>
          simp only [Walk.support_cons, List.tail_cons] at hnodup
          rcases v with a₀ | b₀
          · rcases u₁ with _ | b₁
            · simp at h₁
            · rcases u₂ with a₂ | _
              · have ha : a₂ = a₀ := Subsingleton.elim a₂ a₀
                subst ha
                exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
                  (Walk.end_mem_support p₃)
              · simp at h₂
          · rcases u₁ with a₁ | _
            · rcases u₂ with _ | b₂
              · simp at h₂
              · rcases u₃ with a₃ | _
                · have ha : a₃ = a₁ := Subsingleton.elim a₃ a₁
                  subst ha
                  exact (List.nodup_cons.mp hnodup).1
                    (List.mem_cons_of_mem (Sum.inr b₂) (Walk.start_mem_support p₃))
                · simp at h₃
            · simp at h₁

/-- Closed form for star graphs: `(completeBipartiteGraph (Fin 1) (Fin n)).acyclicOrientationCount =
2 ^ n`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_one_left (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).acyclicOrientationCount = 2 ^ n := by
  classical
  have htree := isTree_completeBipartiteGraph_one_left n
  have hedges : (completeBipartiteGraph (Fin 1) (Fin n)).edgeFinset.card = n := by
    have hcard := htree.card_edgeFinset
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  rw [htree.isAcyclic.acyclicOrientationCount_eq_two_pow, hedges]

/-- Additive `ℕ` closed form for `completeBipartiteGraph (Fin 2) (Fin n)`:
`a(K_{2, n}) + 2 ^ n = 2 * 3 ^ n`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_two_left_add (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).acyclicOrientationCount + 2 ^ n = 2 * 3 ^ n := by
  have hrat := acyclicOrientationCount_completeBipartiteGraph_eq_intPolyBernoulli_symm 2 n
  simp only [Nat.cast_ofNat] at hrat
  rw [Bernoulli.intPolyBernoulli_neg_two_left] at hrat
  have hcast :
      (((completeBipartiteGraph (Fin 2) (Fin n)).acyclicOrientationCount + 2 ^ n : ℕ) : ℚ) =
        ((2 * 3 ^ n : ℕ) : ℚ) := by
    push_cast
    linarith
  exact Nat.cast_injective hcast

/-- Integer closed form for `completeBipartiteGraph (Fin 2) (Fin n)`:
`(a(K_{2, n}) : ℤ) = 2 * 3 ^ n - 2 ^ n`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_two_left_int (n : ℕ) :
    ((completeBipartiteGraph (Fin 2) (Fin n)).acyclicOrientationCount : ℤ) =
      2 * (3 : ℤ) ^ n - (2 : ℤ) ^ n := by
  have h := congrArg (Nat.cast (R := ℤ))
    (acyclicOrientationCount_completeBipartiteGraph_two_left_add n)
  push_cast at h
  linarith

/-- Closed form for `completeBipartiteGraph (Fin 2) (Fin n)` in `ℕ`:
`a(K_{2, n}) = 2 * 3 ^ n - 2 ^ n`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_two_left (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).acyclicOrientationCount = 2 * 3 ^ n - 2 ^ n := by
  have h := acyclicOrientationCount_completeBipartiteGraph_two_left_add n
  omega

/-- Closed form for `K_{2, n} + e₁` (`n` triangles sharing the added edge `e₁`):
`(completeBipartiteGraph (Fin 2) (Fin n) ⊔ fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)})` has
`2 * 3 ^ n` acyclic orientations for any distinct `a₁, a₂ : Fin 2`. -/
theorem acyclicOrientationCount_completeBipartiteGraph_two_sup_edge (n : ℕ) {a₁ a₂ : Fin 2}
    (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph (Fin 2) (Fin n) ⊔
        SimpleGraph.fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount =
      2 * 3 ^ n := by
  rw [acyclicOrientationCount_completeBipartiteGraph_sup_edge 2 n (by decide) hne,
    acyclicOrientationCount_completeBipartiteGraph_one_left,
    acyclicOrientationCount_completeBipartiteGraph_two_left_add]

private lemma eval_completeBipartiteGraph_fin {n₁ n₂ m : ℕ}
    (h : (∑ k ∈ Finset.Icc 1 (min (n₁ + 1) (n₂ + 1)),
        (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k *
          Nat.stirlingSecond (n₂ + 1) k) = m) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount = m :=
  (acyclicOrientationCount_completeBipartiteGraph_fin n₁ n₂).trans h

private lemma eval_completeBipartiteGraph_sup_edge {n₁ n₂ m : ℕ} (hn₁ : 1 < n₁)
    {a₁ a₂ : Fin n₁} (hne : a₁ ≠ a₂)
    (h : (∑ k ∈ Finset.Icc 1 (min (n₁ + 1) (n₂ + 1)),
          (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ + 1) k *
            Nat.stirlingSecond (n₂ + 1) k) +
        (∑ k ∈ Finset.Icc 1 (min (n₁ - 1 + 1) (n₂ + 1)),
          (k - 1).factorial ^ 2 * Nat.stirlingSecond (n₁ - 1 + 1) k *
            Nat.stirlingSecond (n₂ + 1) k) = m) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔
        SimpleGraph.fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = m := by
  rw [acyclicOrientationCount_completeBipartiteGraph_sup_edge n₁ n₂ hn₁ hne,
    acyclicOrientationCount_completeBipartiteGraph_fin,
    acyclicOrientationCount_completeBipartiteGraph_fin]
  exact h

/-- Exact evaluations of `(completeBipartiteGraph (Fin n₁) (Fin n₂)).acyclicOrientationCount`
across all 21 pairs `2 ≤ n₁ ≤ n₂ ≤ 7` (Table 1 of `arXiv:1412.3685v3`). -/
theorem acyclicOrientationCount_completeBipartiteGraph_table_one :
    (completeBipartiteGraph (Fin 2) (Fin 2)).acyclicOrientationCount = 14 ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).acyclicOrientationCount = 46 ∧
    (completeBipartiteGraph (Fin 2) (Fin 4)).acyclicOrientationCount = 146 ∧
    (completeBipartiteGraph (Fin 2) (Fin 5)).acyclicOrientationCount = 454 ∧
    (completeBipartiteGraph (Fin 2) (Fin 6)).acyclicOrientationCount = 1394 ∧
    (completeBipartiteGraph (Fin 2) (Fin 7)).acyclicOrientationCount = 4246 ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).acyclicOrientationCount = 230 ∧
    (completeBipartiteGraph (Fin 3) (Fin 4)).acyclicOrientationCount = 1066 ∧
    (completeBipartiteGraph (Fin 3) (Fin 5)).acyclicOrientationCount = 4718 ∧
    (completeBipartiteGraph (Fin 3) (Fin 6)).acyclicOrientationCount = 20266 ∧
    (completeBipartiteGraph (Fin 3) (Fin 7)).acyclicOrientationCount = 85310 ∧
    (completeBipartiteGraph (Fin 4) (Fin 4)).acyclicOrientationCount = 6902 ∧
    (completeBipartiteGraph (Fin 4) (Fin 5)).acyclicOrientationCount = 41506 ∧
    (completeBipartiteGraph (Fin 4) (Fin 6)).acyclicOrientationCount = 237686 ∧
    (completeBipartiteGraph (Fin 4) (Fin 7)).acyclicOrientationCount = 1315666 ∧
    (completeBipartiteGraph (Fin 5) (Fin 5)).acyclicOrientationCount = 329462 ∧
    (completeBipartiteGraph (Fin 5) (Fin 6)).acyclicOrientationCount = 2441314 ∧
    (completeBipartiteGraph (Fin 5) (Fin 7)).acyclicOrientationCount = 17234438 ∧
    (completeBipartiteGraph (Fin 6) (Fin 6)).acyclicOrientationCount = 22934774 ∧
    (completeBipartiteGraph (Fin 6) (Fin 7)).acyclicOrientationCount = 202229266 ∧
    (completeBipartiteGraph (Fin 7) (Fin 7)).acyclicOrientationCount = 2193664790 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact eval_completeBipartiteGraph_fin (by decide)

/-- Exact evaluations of
`(completeBipartiteGraph (Fin n₁) (Fin n₂) ⊔ fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)})`
acyclic-orientation counts across all 36 pairs `2 ≤ n₁, n₂ ≤ 7` and all distinct vertices
`a₁ ≠ a₂` in `Fin n₁` (Table 3 of `arXiv:1412.3685v3`). -/
theorem acyclicOrientationCount_completeBipartiteGraph_sup_edge_table_three :
    (∀ {a₁ a₂ : Fin 2}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 2) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 18) ∧
    (∀ {a₁ a₂ : Fin 2}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 2) (Fin 3) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 54) ∧
    (∀ {a₁ a₂ : Fin 2}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 2) (Fin 4) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 162) ∧
    (∀ {a₁ a₂ : Fin 2}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 2) (Fin 5) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 486) ∧
    (∀ {a₁ a₂ : Fin 2}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 2) (Fin 6) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 1458) ∧
    (∀ {a₁ a₂ : Fin 2}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 2) (Fin 7) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 4374) ∧
    (∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 3) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 60) ∧
    (∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 3) (Fin 3) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 276) ∧
    (∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 3) (Fin 4) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 1212) ∧
    (∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 3) (Fin 5) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 5172) ∧
    (∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 3) (Fin 6) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 21660) ∧
    (∀ {a₁ a₂ : Fin 3}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 3) (Fin 7) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 89556) ∧
    (∀ {a₁ a₂ : Fin 4}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 4) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 192) ∧
    (∀ {a₁ a₂ : Fin 4}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 4) (Fin 3) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 1296) ∧
    (∀ {a₁ a₂ : Fin 4}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 4) (Fin 4) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 7968) ∧
    (∀ {a₁ a₂ : Fin 4}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 4) (Fin 5) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 46224) ∧
    (∀ {a₁ a₂ : Fin 4}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 4) (Fin 6) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 257952) ∧
    (∀ {a₁ a₂ : Fin 4}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 4) (Fin 7) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 1400976) ∧
    (∀ {a₁ a₂ : Fin 5}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 5) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 600) ∧
    (∀ {a₁ a₂ : Fin 5}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 5) (Fin 3) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 5784) ∧
    (∀ {a₁ a₂ : Fin 5}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 5) (Fin 4) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 48408) ∧
    (∀ {a₁ a₂ : Fin 5}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 5) (Fin 5) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 370968) ∧
    (∀ {a₁ a₂ : Fin 5}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 5) (Fin 6) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 2679000) ∧
    (∀ {a₁ a₂ : Fin 5}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 5) (Fin 7) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 18550104) ∧
    (∀ {a₁ a₂ : Fin 6}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 6) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 1848) ∧
    (∀ {a₁ a₂ : Fin 6}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 6) (Fin 3) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 24984) ∧
    (∀ {a₁ a₂ : Fin 6}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 6) (Fin 4) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 279192) ∧
    (∀ {a₁ a₂ : Fin 6}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 6) (Fin 5) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 2770776) ∧
    (∀ {a₁ a₂ : Fin 6}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 6) (Fin 6) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 25376088) ∧
    (∀ {a₁ a₂ : Fin 6}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 6) (Fin 7) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 219463704) ∧
    (∀ {a₁ a₂ : Fin 7}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 7) (Fin 2) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 5640) ∧
    (∀ {a₁ a₂ : Fin 7}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 7) (Fin 3) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 105576) ∧
    (∀ {a₁ a₂ : Fin 7}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 7) (Fin 4) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 1553352) ∧
    (∀ {a₁ a₂ : Fin 7}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 7) (Fin 5) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 19675752) ∧
    (∀ {a₁ a₂ : Fin 7}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 7) (Fin 6) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 225164040) ∧
    (∀ {a₁ a₂ : Fin 7}, a₁ ≠ a₂ → (completeBipartiteGraph (Fin 7) (Fin 7) ⊔
      fromEdgeSet {s(Sum.inl a₁, Sum.inl a₂)}).acyclicOrientationCount = 2395894056) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact fun hne ↦ eval_completeBipartiteGraph_sup_edge (by decide) hne (by decide)

end ClosedFormsAndTables

end Papers.arxiv_1412_3685
