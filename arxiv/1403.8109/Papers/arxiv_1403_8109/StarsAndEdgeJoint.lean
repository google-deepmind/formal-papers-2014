module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, "A Study on
   Sprout Graphs", arXiv:1403.8109v1, https://arxiv.org/abs/1403.8109. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_8109.PrinciplesAndFamilies
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Sprout Weights of Stars and Edge-Joint Graphs

This module formalizes Section 4.4 (sprouting of star graphs `K_{1,n}`) and Section 4.6
(sprouting of edge-joint graphs `G ⇝_{v₀u₀} H`, via `SimpleGraph.bridgeJoin`) from Johan Kok and
Naduvath Sudev, *A Study on Sprout Graphs* (`arXiv:1403.8109v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with shared cut-counting lemmas.

## Main declarations

In `Papers.arxiv_1403_8109`:
- **Cut helpers**: `card_filter_le_eq`, `one_le_cutEdgeCount_of_connected`,
  `sum_degree_eq_cut_add_two_mul_induce`.
- **Stars**: `starGraphOptionIsoCompleteBipartite`, `maturityWeight_starGraph`,
  `minMaturityWeight_starGraph`, `minMaturityWeight_starGraph_none`,
  `minMaturityWeight_completeBipartite_one`, `minMaturityWeight_completeBipartite_one_odd`,
  `minMaturityWeight_completeBipartite_one_even`, `maxMaturityWeight_starGraph`,
  `maxMaturityWeight_starGraph_none`, `maxMaturityWeight_completeBipartite_one`,
  `maxMaturityWeight_completeBipartite_one_eq_div`,
  `eq_minMaturityWeight_starGraph_iff_odd`, `eq_minMaturityWeight_starGraph_iff_even`,
  `eq_maxMaturityWeight_starGraph_iff`,
  `eq_minMaturityWeight_completeBipartite_one_iff_odd`,
  `eq_minMaturityWeight_completeBipartite_one_iff_even`,
  `eq_maxMaturityWeight_completeBipartite_one_iff`.
- **Edge-joint graphs**: `maturityWeight_bridgeJoin_eq_add`, `maturityWeight_bridgeJoin`,
  `maturityWeight_bridgeJoin_swap`.

## Source correspondence

`main.tex` (Sections 4.4 and 4.6, lines 345–470 and 547–568):
- `\label{Thm-4.9}` (`minMaturityWeight_completeBipartite_one_odd`,
  `minMaturityWeight_completeBipartite_one_even`, `maxMaturityWeight_completeBipartite_one`);
- `\label{Cor-4.10}` (`eq_minMaturityWeight_completeBipartite_one_iff_odd`,
  `eq_minMaturityWeight_completeBipartite_one_iff_even`,
  `eq_maxMaturityWeight_completeBipartite_one_iff`);
- Section 4.6 edge-joint on `SimpleGraph.bridgeJoin` (`maturityWeight_bridgeJoin`,
  `maturityWeight_bridgeJoin_swap`).

## Formalization Notes

None in Sections 4.4 and 4.6.
-/

public section

open Finset Function

namespace Papers.arxiv_1403_8109

/-! ### 1. Shared Cut and Summation Helpers -/

section Helpers

/-- For any bijection `f : V ≃ Fin (Fintype.card V)` and `k < Fintype.card V`, the prefix
`{v | (f v : ℕ) ≤ k}` has cardinality `k + 1`. -/
theorem card_filter_le_eq {V : Type*} [Fintype V] (f : V ≃ Fin (Fintype.card V)) {k : ℕ}
    (hk : k < Fintype.card V) :
    (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k).card = k + 1 := by
  classical
  refine (Finset.card_bij (fun v _ ↦ (f v : ℕ))
    (fun v hv ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2))
    (fun _ _ _ _ h ↦ f.injective (Fin.ext h))
    (fun m hm ↦ ⟨f.symm ⟨m, by rw [Finset.mem_range] at hm; omega⟩,
      by rw [Finset.mem_range] at hm; simp; omega, by simp⟩)).trans (Finset.card_range _)

private lemma exists_adj_across_cut_of_walk {V : Type*} (G : SimpleGraph V)
    (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∉ S) (w : G.Walk u v) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih => by_cases hy : y ∈ S <;> [exact ih hy hv; exact ⟨x, hu, y, hy, hxy⟩]

/-- Every nontrivial vertex bipartition of a finite connected graph has at least one crossing
edge. -/
theorem one_le_cutEdgeCount_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {A B : Finset V}
    (hAB : SimpleGraph.IsBipartition A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    1 ≤ G.cutEdgeCount A B := by
  obtain ⟨u, hu⟩ := hA; obtain ⟨v, hv⟩ := hB; obtain ⟨w⟩ := hG.preconnected u v
  obtain ⟨a, haA, b, hbA, hab⟩ :=
    exists_adj_across_cut_of_walk G A hu (Finset.disjoint_right.mp hAB.1 hv) w
  rw [SimpleGraph.cutEdgeCount_def]
  exact Finset.card_pos.mpr ⟨(a, b), (SimpleGraph.mem_interedges_iff G).mpr
    ⟨haA, hAB.compl_eq ▸ Finset.mem_compl.mpr hbA, hab⟩⟩

/-- Degree-sum identity across a bipartition: the sum of degrees in `A` equals `G.cutEdgeCount A B`
plus twice the number of edges induced on `A`. -/
theorem sum_degree_eq_cut_add_two_mul_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hAB : SimpleGraph.IsBipartition A B) :
    ∑ v ∈ A, G.degree v = G.cutEdgeCount A B + 2 * (G.induce (A : Set V)).edgeFinset.card := by
  rw [← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A,
    G.cutEdgeCount_eq_sum_degreeIn_left A B, Nat.add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ (hAB.degreeIn_add_degreeIn v).symm

end Helpers

/-! ### 2. Sprouting of Stars (Section 4.4) -/

section Stars

private lemma sum_Icc_one_id (m : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.mul_add, ih]; ring

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private lemma even_mul_succ (k : ℕ) : k * (k + 1) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

private lemma four_mul_sq_div_four (n : ℕ) :
    4 * (((n + 1) ^ 2 / 4 : ℕ) : ℤ) =
      (if Even n then (0 : ℤ) else 1) + (n : ℤ) ^ 2 + 2 * (n : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m + 1) ^ 2 / 4 = m * (m + 1) := by
      have : (m + m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      omega
    simp [Even.add_self, this]; ring
  · have : (2 * m + 1 + 1) ^ 2 / 4 = (m + 1) ^ 2 := by
      have : (2 * m + 1 + 1) ^ 2 = 4 * ((m + 1) ^ 2) := by ring
      omega
    simp [show ¬ Even (2 * m + 1) from by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩, this]; ring

private lemma starGraph_four_mul_max {n : ℕ} :
    4 * ((n * (n + 1) / 2 : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) := by
  have := even_mul_succ n; have : 2 * (n * (n + 1) / 2) = n * (n + 1) := by omega
  zify at this ⊢; linarith

/-- Canonical isomorphism identifying `SimpleGraph.starGraph (none : Option (Fin n))` with
`completeBipartiteGraph Unit (Fin n)`. -/
@[expose] def starGraphOptionIsoCompleteBipartite (n : ℕ) :
    SimpleGraph.starGraph (none : Option (Fin n)) ≃g completeBipartiteGraph Unit (Fin n) where
  toFun | none => .inl () | some i => .inr i
  invFun | .inl () => none | .inr i => some i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i <;> rfl
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

@[simp] lemma starGraphOptionIsoCompleteBipartite_apply_none (n : ℕ) :
    starGraphOptionIsoCompleteBipartite n none = Sum.inl () := rfl

@[simp] lemma starGraphOptionIsoCompleteBipartite_apply_some (n : ℕ) (i : Fin n) :
    starGraphOptionIsoCompleteBipartite n (some i) = Sum.inr i := rfl

/-- Exact maturity weight of a star graph `SimpleGraph.starGraph r` under `toIndexPattern f`
in terms of `(f r : ℕ)` and `Fintype.card V - 1`. -/
theorem maturityWeight_starGraph {V : Type*} [Fintype V] (r : V)
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) =
      (f r : ℕ) * ((f r : ℕ) + 1) / 2 +
        (Fintype.card V - 1 - (f r : ℕ)) * (Fintype.card V - 1 - (f r : ℕ) + 1) / 2 := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.mpr ⟨r⟩)
  let c : ℕ := (f r : ℕ); have hc : c ≤ n := by have := (f r).isLt; omega
  have hsum_edge : maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) =
      ∑ v : V, arcWeight (toIndexPattern f) r v := by
    rw [maturityWeight_eq_sum_edgeFinset, ← Finset.add_sum_erase Finset.univ
      (fun v ↦ arcWeight (toIndexPattern f) r v) (Finset.mem_univ r), arcWeight_self, Nat.zero_add]
    exact (Finset.sum_bij (fun v _ ↦ s(r, v))
      (fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1.symm])
      (fun v₁ hv₁ _ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;>
          [exact h; exact absurd h (Finset.mem_erase.mp hv₁).1])
      (fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        rcases SimpleGraph.starGraph_adj.mp ((SimpleGraph.starGraph r).mem_edgeFinset.mp he) with
          ⟨hne, rfl | rfl⟩ <;>
          [exact ⟨v, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩;
           exact ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Sym2.eq_swap⟩])
      (fun _ _ ↦ rfl)).symm
  have hsum_fin : ∑ v : V, arcWeight (toIndexPattern f) r v =
      ∑ i ∈ Finset.range (n + 1), Int.natAbs ((i : ℤ) - (c : ℤ)) := by
    rw [Fintype.sum_equiv f (fun v ↦ arcWeight (toIndexPattern f) r v)
        (fun i ↦ Int.natAbs ((c : ℤ) - (i.val : ℤ)))
        fun v ↦ by simp only [arcWeight_def, toIndexPattern_apply]; congr 1; push_cast; ring,
      ← hcard, Fin.sum_univ_eq_sum_range (fun i ↦ Int.natAbs ((c : ℤ) - (i : ℤ)))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]
  have ha : 2 * ∑ i ∈ Finset.range (c + 1), Int.natAbs ((i : ℤ) - (c : ℤ)) = c * (c + 1) := by
    rw [show ∑ i ∈ Finset.range (c + 1), Int.natAbs ((i : ℤ) - (c : ℤ)) =
          ∑ i ∈ Finset.range (c + 1), (c - i) from Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rcases Int.natAbs_eq ((i : ℤ) - (c : ℤ)) with h | h <;> omega,
      ← Finset.sum_range_reflect (fun x ↦ c - x) (c + 1), Finset.sum_range_succ',
      show c - (c + 1 - 1 - 0) = 0 by omega, add_zero,
      show ∑ x ∈ Finset.range c, (c - (c + 1 - 1 - (x + 1))) =
        ∑ x ∈ Finset.range c, (x + 1) from Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.mem_range] at hx; omega, two_mul_sum_range_succ]
  have hb : 2 * ∑ k ∈ Finset.range (n - c), Int.natAbs (((c + 1 + k : ℕ) : ℤ) - (c : ℤ)) =
      (n - c) * (n - c + 1) := by
    rw [show ∑ k ∈ Finset.range (n - c), Int.natAbs (((c + 1 + k : ℕ) : ℤ) - (c : ℤ)) =
          ∑ k ∈ Finset.range (n - c), (k + 1) from Finset.sum_congr rfl fun k _ ↦ by
        rcases Int.natAbs_eq (((c + 1 + k : ℕ) : ℤ) - (c : ℤ)) with h | h <;> omega,
      two_mul_sum_range_succ]
  rw [hsum_edge, hsum_fin, show n + 1 = (c + 1) + (n - c) by omega, Finset.sum_range_add,
    show Fintype.card V - 1 = n by omega]
  change _ = c * (c + 1) / 2 + (n - c) * (n - c + 1) / 2; omega

private lemma starGraph_four_mul {V : Type*} [Fintype V] (r : V) {n : ℕ}
    (hcard : Fintype.card V = n + 1) (f : V ≃ Fin (Fintype.card V)) :
    4 * (maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) : ℤ) =
      (2 * ((f r : ℕ) : ℤ) - (n : ℤ)) ^ 2 + (n : ℤ) ^ 2 + 2 * (n : ℤ) := by
  have hc : (f r : ℕ) ≤ n := by have := (f r).isLt; omega
  have hmw := maturityWeight_starGraph r f; rw [show Fintype.card V - 1 = n by omega] at hmw
  have := even_mul_succ (f r : ℕ); have := even_mul_succ (n - (f r : ℕ))
  have h2mw : 2 * maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) =
      (f r : ℕ) * ((f r : ℕ) + 1) + (n - (f r : ℕ)) * (n - (f r : ℕ) + 1) := by omega
  zify [hc] at h2mw ⊢; nlinarith

private lemma starGraph_eq_target_iff_sq {V : Type*} [Fintype V] (r : V) {n : ℕ}
    (hcard : Fintype.card V = n + 1) (f : V ≃ Fin (Fintype.card V)) {target : ℕ} {k : ℤ}
    (ht : 4 * (target : ℤ) = k + (n : ℤ) ^ 2 + 2 * (n : ℤ)) :
    maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) = target ↔
      (2 * ((f r : ℕ) : ℤ) - (n : ℤ)) ^ 2 = k := by
  have h4 := starGraph_four_mul r hcard f; constructor <;> intro h <;> [skip; omega]
  have : ((maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) : ℕ) : ℤ) =
      (target : ℤ) := congrArg Nat.cast h
  linarith

/-- Minimum maturity weight of a finite star graph `SimpleGraph.starGraph r`:
`(Fintype.card V) ^ 2 / 4`. -/
theorem minMaturityWeight_starGraph {V : Type*} [Fintype V] (r : V) :
    minMaturityWeight (SimpleGraph.starGraph r) = (Fintype.card V) ^ 2 / 4 := by
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.mpr ⟨r⟩)
  have h4' := four_mul_sq_div_four n
  rw [show (Fintype.card V) ^ 2 / 4 = (n + 1) ^ 2 / 4 by rw [hcard]]
  apply le_antisymm
  · let f := (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V r) ⟨n / 2, by omega⟩)
    refine (minMaturityWeight_le _ f).trans_eq ?_
    have h4 := starGraph_four_mul r hcard f; rw [show (f r : ℕ) = n / 2 by simp [f]] at h4
    have hdiff : (2 * ((n / 2 : ℕ) : ℤ) - (n : ℤ)) ^ 2 = if Even n then (0 : ℤ) else 1 := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [show (m + m) / 2 = m by omega]; ring
      · simp [show ¬ Even (2 * m + 1) from by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩,
          show (2 * m + 1) / 2 = m by omega]
    rw [hdiff] at h4; omega
  · rw [le_minMaturityWeight_iff]; intro f; have h4 := starGraph_four_mul r hcard f
    have hsq : (if Even n then (0 : ℤ) else 1) ≤ (2 * ((f r : ℕ) : ℤ) - (n : ℤ)) ^ 2 := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [sq_nonneg]
      · simp only [show ¬ Even (2 * m + 1) from by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩,
          ↓reduceIte]
        nlinarith [sq_pos_iff.mpr (by omega : 2 * ((f r : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) ≠ 0)]
    omega

/-- Minimum maturity weight of `SimpleGraph.starGraph (none : Option (Fin n))` is
`(n + 1) ^ 2 / 4`. -/
theorem minMaturityWeight_starGraph_none (n : ℕ) :
    minMaturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) = (n + 1) ^ 2 / 4 := by
  simpa using minMaturityWeight_starGraph (none : Option (Fin n))

/-- Minimum maturity weight of `K_{1,n}` (`completeBipartiteGraph Unit (Fin n)`)
is `(n + 1) ^ 2 / 4`. -/
theorem minMaturityWeight_completeBipartite_one (n : ℕ) :
    minMaturityWeight (completeBipartiteGraph Unit (Fin n)) = (n + 1) ^ 2 / 4 := by
  rw [← Iso.minMaturityWeight_eq (starGraphOptionIsoCompleteBipartite n),
    minMaturityWeight_starGraph_none]

/-- Piecewise sum formula for `minMaturityWeight` of `K_{1,n}` when `n` is odd. -/
theorem minMaturityWeight_completeBipartite_one_odd {n : ℕ} (hn : Odd n) :
    minMaturityWeight (completeBipartiteGraph Unit (Fin n)) =
      2 * ∑ i ∈ Finset.Icc 1 ((n + 2) / 2 - 1), i + (n + 2) / 2 := by
  obtain ⟨m, rfl⟩ := hn
  rw [minMaturityWeight_completeBipartite_one, show (2 * m + 1 + 2) / 2 = m + 1 by omega,
    show (2 * m + 1 + 1) ^ 2 / 4 = (m + 1) ^ 2 from by
      have : (2 * m + 1 + 1) ^ 2 = 4 * ((m + 1) ^ 2) := by ring
      omega, Nat.add_sub_cancel, sum_Icc_one_id]; ring

/-- Piecewise sum formula for `minMaturityWeight` of `K_{1,n}` when `n` is even. -/
theorem minMaturityWeight_completeBipartite_one_even {n : ℕ} (hn : Even n) :
    minMaturityWeight (completeBipartiteGraph Unit (Fin n)) =
      2 * ∑ i ∈ Finset.Icc 1 ((n + 2) / 2 - 1), i := by
  obtain ⟨m, rfl⟩ := hn
  rw [minMaturityWeight_completeBipartite_one, show (m + m + 2) / 2 = m + 1 by omega,
    show (m + m + 1) ^ 2 / 4 = m * (m + 1) from by
      have : (m + m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      omega, Nat.add_sub_cancel, sum_Icc_one_id]

/-- Maximum maturity weight of a finite star graph `SimpleGraph.starGraph r`. -/
theorem maxMaturityWeight_starGraph {V : Type*} [Fintype V] (r : V) :
    maxMaturityWeight (SimpleGraph.starGraph r) = (Fintype.card V - 1) * Fintype.card V / 2 := by
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.mpr ⟨r⟩)
  have h4max := starGraph_four_mul_max (n := n)
  rw [show (Fintype.card V - 1) * Fintype.card V / 2 = n * (n + 1) / 2 by rw [hcard]; rfl]
  apply le_antisymm
  · rw [maxMaturityWeight_le_iff]; intro f
    have hc : (f r : ℕ) ≤ n := by have := (f r).isLt; omega
    have h4 := starGraph_four_mul r hcard f
    have : (2 * ((f r : ℕ) : ℤ) - (n : ℤ)) ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    omega
  · let f := (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V r) ⟨0, by omega⟩)
    refine le_trans ?_ (le_maxMaturityWeight (SimpleGraph.starGraph r) f)
    rw [maturityWeight_starGraph, show (f r : ℕ) = 0 by simp [f],
      show Fintype.card V - 1 = n by omega]; simp

/-- Maximum maturity weight of `SimpleGraph.starGraph (none : Option (Fin n))` is
`n * (n + 1) / 2`. -/
theorem maxMaturityWeight_starGraph_none (n : ℕ) :
    maxMaturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) = n * (n + 1) / 2 := by
  simpa using maxMaturityWeight_starGraph (none : Option (Fin n))

/-- Maximum maturity weight of `K_{1,n}` (`completeBipartiteGraph Unit (Fin n)`)
equals `∑ i ∈ Finset.Icc 1 n, i`. -/
theorem maxMaturityWeight_completeBipartite_one (n : ℕ) :
    maxMaturityWeight (completeBipartiteGraph Unit (Fin n)) = ∑ i ∈ Finset.Icc 1 n, i := by
  rw [← Iso.maxMaturityWeight_eq (starGraphOptionIsoCompleteBipartite n),
    maxMaturityWeight_starGraph_none]; have := sum_Icc_one_id n; omega

/-- Closed-form `maxMaturityWeight` of `K_{1,n}` as `n * (n + 1) / 2`. -/
theorem maxMaturityWeight_completeBipartite_one_eq_div (n : ℕ) :
    maxMaturityWeight (completeBipartiteGraph Unit (Fin n)) = n * (n + 1) / 2 := by
  rw [← Iso.maxMaturityWeight_eq (starGraphOptionIsoCompleteBipartite n),
    maxMaturityWeight_starGraph_none]

/-- Characterization of `minMaturityWeight`-achieving index patterns on a star graph when
`Fintype.card V - 1` is odd. -/
theorem eq_minMaturityWeight_starGraph_iff_odd {V : Type*} [Fintype V] (r : V)
    (hn : Odd (Fintype.card V - 1)) (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) =
        minMaturityWeight (SimpleGraph.starGraph r) ↔
      (f r : ℕ) + 1 ∈
        ({(Fintype.card V + 1) / 2, (Fintype.card V + 1) / 2 + 1} : Finset ℕ) := by
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hodd : Odd n := by simpa [hcard] using hn
  have h4' := four_mul_sq_div_four n; simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte] at h4'
  rw [minMaturityWeight_starGraph, show Fintype.card V ^ 2 / 4 = (n + 1) ^ 2 / 4 by rw [hcard],
    show ({(Fintype.card V + 1) / 2, (Fintype.card V + 1) / 2 + 1} : Finset ℕ) =
      {(n + 2) / 2, (n + 2) / 2 + 1} from by rw [hcard],
    starGraph_eq_target_iff_sq r hcard f h4']
  obtain ⟨m, hm⟩ := hodd; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hsq ↦ ?_, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp (show (2 * ((f r : ℕ) : ℤ) - (n : ℤ) - 1) *
      (2 * ((f r : ℕ) : ℤ) - (n : ℤ) + 1) = 0 by linarith) with h | h <;> omega
  · rcases h with h | h <;> [rw [show (f r : ℕ) = m by omega, hm];
      rw [show (f r : ℕ) = m + 1 by omega, hm]] <;> (push_cast; ring)

/-- Characterization of `minMaturityWeight`-achieving index patterns on a star graph when
`Fintype.card V - 1` is even. -/
theorem eq_minMaturityWeight_starGraph_iff_even {V : Type*} [Fintype V] (r : V)
    (hn : Even (Fintype.card V - 1)) (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) =
        minMaturityWeight (SimpleGraph.starGraph r) ↔
      (f r : ℕ) + 1 ∈ ({(Fintype.card V + 1) / 2} : Finset ℕ) := by
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hev : Even n := by simpa [hcard] using hn
  have h4' := four_mul_sq_div_four n; simp only [hev, ↓reduceIte] at h4'
  rw [minMaturityWeight_starGraph, show Fintype.card V ^ 2 / 4 = (n + 1) ^ 2 / 4 by rw [hcard],
    show ({(Fintype.card V + 1) / 2} : Finset ℕ) = {(n + 2) / 2} from by rw [hcard],
    starGraph_eq_target_iff_sq r hcard f h4']
  obtain ⟨m, hm⟩ := hev; simp only [Finset.mem_singleton]
  refine ⟨fun hsq ↦ by have := sq_eq_zero_iff.mp hsq; omega, fun h ↦ ?_⟩
  rw [show (f r : ℕ) = m by omega, hm]; push_cast; ring

/-- Characterization of `maxMaturityWeight`-achieving index patterns on a star graph. -/
theorem eq_maxMaturityWeight_starGraph_iff {V : Type*} [Fintype V] (r : V)
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight (SimpleGraph.starGraph r) (toIndexPattern f) =
        maxMaturityWeight (SimpleGraph.starGraph r) ↔
      (f r : ℕ) + 1 ∈ ({1, Fintype.card V} : Finset ℕ) := by
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n + 1 :=
    Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.mpr ⟨r⟩)
  have h4max := starGraph_four_mul_max (n := n)
  rw [maxMaturityWeight_starGraph, show (Fintype.card V - 1) * Fintype.card V / 2 =
      n * (n + 1) / 2 from by rw [hcard, Nat.add_sub_cancel],
    show ({1, Fintype.card V} : Finset ℕ) = {1, n + 1} from by rw [hcard],
    starGraph_eq_target_iff_sq r hcard f (k := (n : ℤ) ^ 2) (by linarith)]
  have hc : (f r : ℕ) ≤ n := by have := (f r).isLt; omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hsq ↦ ?_, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp (show ((f r : ℕ) : ℤ) * (((f r : ℕ) : ℤ) - (n : ℤ)) = 0 by
      linarith) with h | h <;> omega
  · rcases h with h | h <;>
      [rw [show (f r : ℕ) = 0 by omega]; rw [show (f r : ℕ) = n by omega]] <;> ring

/-- Optimal center-label characterization for `minMaturityWeight` of
`completeBipartiteGraph Unit (Fin n)` when `n` is odd. -/
theorem eq_minMaturityWeight_completeBipartite_one_iff_odd {n : ℕ} (hn : Odd n)
    (f : (Unit ⊕ Fin n) ≃ Fin (Fintype.card (Unit ⊕ Fin n))) :
    maturityWeight (completeBipartiteGraph Unit (Fin n)) (toIndexPattern f) =
        minMaturityWeight (completeBipartiteGraph Unit (Fin n)) ↔
      (f (Sum.inl ()) : ℕ) + 1 ∈ ({(n + 2) / 2, (n + 2) / 2 + 1} : Finset ℕ) := by
  have hcard : Fintype.card (Unit ⊕ Fin n) = n + 1 := by simp [Nat.add_comm]
  have h := eq_minMaturityWeight_starGraph_iff_odd (Sum.inl ())
    (by rw [hcard, Nat.add_sub_cancel]; exact hn) f
  rw [← SimpleGraph.starGraph_inl_unitMk]
  rwa [show ({(Fintype.card (Unit ⊕ Fin n) + 1) / 2,
    (Fintype.card (Unit ⊕ Fin n) + 1) / 2 + 1} : Finset ℕ) =
    {(n + 2) / 2, (n + 2) / 2 + 1} from by rw [hcard]] at h

/-- Optimal center-label characterization for `minMaturityWeight` of
`completeBipartiteGraph Unit (Fin n)` when `n` is even. -/
theorem eq_minMaturityWeight_completeBipartite_one_iff_even {n : ℕ} (hn : Even n)
    (f : (Unit ⊕ Fin n) ≃ Fin (Fintype.card (Unit ⊕ Fin n))) :
    maturityWeight (completeBipartiteGraph Unit (Fin n)) (toIndexPattern f) =
        minMaturityWeight (completeBipartiteGraph Unit (Fin n)) ↔
      (f (Sum.inl ()) : ℕ) + 1 ∈ ({(n + 2) / 2} : Finset ℕ) := by
  have hcard : Fintype.card (Unit ⊕ Fin n) = n + 1 := by simp [Nat.add_comm]
  have h := eq_minMaturityWeight_starGraph_iff_even (Sum.inl ())
    (by rw [hcard, Nat.add_sub_cancel]; exact hn) f
  rw [← SimpleGraph.starGraph_inl_unitMk]
  rwa [show ({(Fintype.card (Unit ⊕ Fin n) + 1) / 2} : Finset ℕ) = {(n + 2) / 2} from by
    rw [hcard]] at h

/-- Optimal center-label characterization for `maxMaturityWeight` of
`completeBipartiteGraph Unit (Fin n)`. -/
theorem eq_maxMaturityWeight_completeBipartite_one_iff (n : ℕ)
    (f : (Unit ⊕ Fin n) ≃ Fin (Fintype.card (Unit ⊕ Fin n))) :
    maturityWeight (completeBipartiteGraph Unit (Fin n)) (toIndexPattern f) =
        maxMaturityWeight (completeBipartiteGraph Unit (Fin n)) ↔
      (f (Sum.inl ()) : ℕ) + 1 ∈ ({1, n + 1} : Finset ℕ) := by
  have hcard : Fintype.card (Unit ⊕ Fin n) = n + 1 := by simp [Nat.add_comm]
  have h := eq_maxMaturityWeight_starGraph_iff (Sum.inl ()) f
  rw [← SimpleGraph.starGraph_inl_unitMk]
  rwa [show ({1, Fintype.card (Unit ⊕ Fin n)} : Finset ℕ) = {1, n + 1} from by rw [hcard]] at h

end Stars

/-! ### 3. Sprouting of Edge-Joint Graphs (Section 4.6) -/

section EdgeJoint

/-- Decomposes the maturity weight of `SimpleGraph.bridgeJoin G H v₀ u₀` into the maturity weight
of the disjoint union `G ⊕g H` plus the bridge edge weight. -/
theorem maturityWeight_bridgeJoin_eq_add {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (u₀ : W) (f : IndexPattern (V ⊕ W)) :
    maturityWeight (SimpleGraph.bridgeJoin G H v₀ u₀) f =
      maturityWeight (G ⊕g H) f + edgeWeight f s(Sum.inl v₀, Sum.inr u₀) := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset,
    show (SimpleGraph.bridgeJoin G H v₀ u₀).edgeFinset =
        insert s(Sum.inl v₀, Sum.inr u₀) (G ⊕g H).edgeFinset from by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert]
      rcases x with _ | _ <;> rcases y with _ | _ <;> simp [and_comm],
    Finset.sum_insert (by simp [SimpleGraph.mem_edgeFinset]), Nat.add_comm]

/-- Maturity weight of the edge-joint graph `SimpleGraph.bridgeJoin G H v₀ u₀` under concatenated
index patterns `f₁` on `G` and `f₂` on `H`. -/
theorem maturityWeight_bridgeJoin {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (u₀ : W)
    (f₁ : V ≃ Fin (Fintype.card V)) (f₂ : W ≃ Fin (Fintype.card W)) :
    maturityWeight (SimpleGraph.bridgeJoin G H v₀ u₀)
        (toIndexPattern ((ofEquivFinSum f₁ f₂).trans (finCongr Fintype.card_sum.symm))) =
      maturityWeight G (toIndexPattern f₁) + maturityWeight H (toIndexPattern f₂) +
        Int.natAbs ((((f₁ v₀ : ℕ) + 1 : ℕ) : ℤ) -
          (((f₂ u₀ : ℕ) + 1 + Fintype.card V : ℕ) : ℤ)) := by
  rw [maturityWeight_bridgeJoin_eq_add, toIndexPattern_ofEquivFinSum,
    maturityWeight_concatIndexPattern]; congr 1

/-- Maturity weight of the swapped edge-joint graph `SimpleGraph.bridgeJoin H G u₀ v₀` under
concatenated index patterns `f₂` on `H` and `f₁` on `G`. -/
theorem maturityWeight_bridgeJoin_swap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (u₀ : W)
    (f₁ : V ≃ Fin (Fintype.card V)) (f₂ : W ≃ Fin (Fintype.card W)) :
    maturityWeight (SimpleGraph.bridgeJoin H G u₀ v₀)
        (toIndexPattern ((ofEquivFinSum f₂ f₁).trans (finCongr Fintype.card_sum.symm))) =
      maturityWeight G (toIndexPattern f₁) + maturityWeight H (toIndexPattern f₂) +
        Int.natAbs ((((f₁ v₀ : ℕ) + 1 + Fintype.card W : ℕ) : ℤ) -
          (((f₂ u₀ : ℕ) + 1 : ℕ) : ℤ)) := by
  rw [maturityWeight_bridgeJoin H G u₀ v₀ f₂ f₁,
    Nat.add_comm (maturityWeight H _) (maturityWeight G _), ← Int.natAbs_neg, neg_sub]

end EdgeJoint

end Papers.arxiv_1403_8109
