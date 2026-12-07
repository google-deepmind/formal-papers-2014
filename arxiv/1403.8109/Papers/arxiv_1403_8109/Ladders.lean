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

public import Papers.arxiv_1403_8109.StarsAndEdgeJoint

/-!
# Sprout Weights of Ladder Graphs

This module formalizes Section 5.2 (the ladder graph `L_n = (P_n ∪ P_n) + {d_i d'_i : 2 ≤ i ≤ n-1}`
in 1-indexed notation) from Johan Kok and Naduvath Sudev, *A Study on Sprout Graphs*
(`arXiv:1403.8109v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `Papers.arxiv_1403_8109`:
- `ladderGraph`, `ladderGraph_def`, `instDecidableRelLadderGraphAdj`, `connected_ladderGraph`:
  construction and connectivity (`3 ≤ n`) of `L_n`.
- `minMaturityWeight_ladderGraph_three`: exact minimum maturity weight `7` for `L_3`.
- `minMaturityWeight_ladderGraph`: repaired minimum maturity weight `5 * n - 6` for `4 ≤ n`.

## Source correspondence

`main.tex` (Section 5.2, lines 593–604):
- Proposition 5.2 (`minMaturityWeight_ladderGraph_three`, `minMaturityWeight_ladderGraph`).

## Formalization Notes

- Section 5.2 (`arXiv:1403.8109v2`, lines 597–599): the stated formula `2 * (n - 1) + n * (n - 2)`
  for `L_n` agrees at `n = 3, 4` (`7`, `14`) but exceeds the true minimum `5 * n - 6` for all
  `n ≥ 5` (e.g., `19 ≠ 23` at `n = 5`; see `ErrataCounterexamples.lean`).
-/

public section

open Finset Function

namespace Papers.arxiv_1403_8109

section LadderGraphs

/-- The sprout ladder graph `L_n`, consisting of two disjoint `n`-paths joined by internal
rungs `{d_i d'_i}` at `1 ≤ i < n - 1` (0-indexed). -/
@[expose] def ladderGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inl j => (SimpleGraph.pathGraph n).Adj i j
    | .inr i, .inr j => (SimpleGraph.pathGraph n).Adj i j
    | .inl i, .inr j => i = j ∧ 1 ≤ i.val ∧ i.val + 1 < n
    | .inr i, .inl j => i = j ∧ 1 ≤ i.val ∧ i.val + 1 < n
  symm.symm
    | .inl _, .inl _ => (SimpleGraph.pathGraph n).adj_symm
    | .inr _, .inr _ => (SimpleGraph.pathGraph n).adj_symm
    | .inl _, .inr _ => fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h1 ▸ h2, h1 ▸ h3⟩
    | .inr _, .inl _ => fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h1 ▸ h2, h1 ▸ h3⟩
  loopless := ⟨fun x ↦ by cases x <;> exact (SimpleGraph.pathGraph n).loopless.irrefl _⟩

/-- Definitional unfolding of adjacency in `ladderGraph`. -/
theorem ladderGraph_def (n : ℕ) :
    (ladderGraph n).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (SimpleGraph.pathGraph n).Adj i j
      | .inr i, .inr j => (SimpleGraph.pathGraph n).Adj i j
      | .inl i, .inr j => i = j ∧ 1 ≤ i.val ∧ i.val + 1 < n
      | .inr i, .inl j => i = j ∧ 1 ≤ i.val ∧ i.val + 1 < n := rfl

@[simp, grind =] theorem ladderGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (ladderGraph n).Adj (.inl i) (.inl j) ↔ (SimpleGraph.pathGraph n).Adj i j := Iff.rfl

@[simp, grind =] theorem ladderGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (ladderGraph n).Adj (.inr i) (.inr j) ↔ (SimpleGraph.pathGraph n).Adj i j := Iff.rfl

@[simp, grind =] theorem ladderGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (ladderGraph n).Adj (.inl i) (.inr j) ↔ i = j ∧ 1 ≤ i.val ∧ i.val + 1 < n := Iff.rfl

@[simp, grind =] theorem ladderGraph_adj_inr_inl (n : ℕ) (i j : Fin n) :
    (ladderGraph n).Adj (.inr i) (.inl j) ↔ i = j ∧ 1 ≤ i.val ∧ i.val + 1 < n := Iff.rfl

/-- Decidability of adjacency in `ladderGraph`. -/
instance instDecidableRelLadderGraphAdj (n : ℕ) : DecidableRel (ladderGraph n).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable ((SimpleGraph.pathGraph n).Adj _ _))
  | .inr _, .inr _ => inferInstanceAs (Decidable ((SimpleGraph.pathGraph n).Adj _ _))
  | .inl _, .inr _ => inferInstanceAs (Decidable (_ = _ ∧ _ ≤ _ ∧ _ < _))
  | .inr _, .inl _ => inferInstanceAs (Decidable (_ = _ ∧ _ ≤ _ ∧ _ < _))

/-- `ladderGraph n` is connected whenever `3 ≤ n`. -/
theorem connected_ladderGraph {n : ℕ} (hn : 3 ≤ n) : (ladderGraph n).Connected := by
  have hp : (SimpleGraph.pathGraph n).Preconnected := SimpleGraph.preconnected_pathGraph n
  have hL : ∀ i j : Fin n, (ladderGraph n).Reachable (.inl i) (.inl j) := fun i j ↦
    (hp i j).map (⟨Sum.inl, fun h ↦ h⟩ : SimpleGraph.pathGraph n →g ladderGraph n)
  have hR : ∀ i j : Fin n, (ladderGraph n).Reachable (.inr i) (.inr j) := fun i j ↦
    (hp i j).map (⟨Sum.inr, fun h ↦ h⟩ : SimpleGraph.pathGraph n →g ladderGraph n)
  have hmid : (ladderGraph n).Reachable (.inl ⟨1, by omega⟩) (.inr ⟨1, by omega⟩) :=
    SimpleGraph.Adj.reachable ⟨rfl, by simp, by simp; omega⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨.inl ⟨0, by omega⟩⟩ }
  rcases u with i | i <;> rcases v with j | j
  · exact hL i j
  · exact (hL i ⟨1, by omega⟩).trans (hmid.trans (hR ⟨1, by omega⟩ j))
  · exact (hR i ⟨1, by omega⟩).trans (hmid.symm.trans (hL ⟨1, by omega⟩ j))
  · exact hR i j

private noncomputable def ladderSwap (n : ℕ) : ladderGraph n ≃g ladderGraph n where
  toEquiv := Equiv.sumComm (Fin n) (Fin n)
  map_rel_iff' := by rintro (i | i) (j | j) <;> simp

private noncomputable def ladderRev (n : ℕ) : ladderGraph n ≃g ladderGraph n where
  toEquiv := Equiv.sumCongr
    ⟨fun i ↦ ⟨n - 1 - i.val, by have := i.isLt; omega⟩,
     fun i ↦ ⟨n - 1 - i.val, by have := i.isLt; omega⟩,
     fun i ↦ Fin.ext (by dsimp; omega), fun i ↦ Fin.ext (by dsimp; omega)⟩
    ⟨fun i ↦ ⟨n - 1 - i.val, by have := i.isLt; omega⟩,
     fun i ↦ ⟨n - 1 - i.val, by have := i.isLt; omega⟩,
     fun i ↦ Fin.ext (by dsimp; omega), fun i ↦ Fin.ext (by dsimp; omega)⟩
  map_rel_iff' := by
    rintro (i | i) (j | j) <;>
      (have := i.isLt; have := j.isLt
       simp [SimpleGraph.pathGraph_adj, Fin.ext_iff]; omega)

private lemma ladderGraph_degree_odd {n : ℕ} (hn : 3 ≤ n) (v : Fin n ⊕ Fin n) :
    (ladderGraph n).degree v % 2 = 1 := by
  classical
  suffices hL : ∀ i : Fin n, (ladderGraph n).degree (.inl i) % 2 = 1 by
    rcases v with i | i
    · exact hL i
    · rw [← (ladderGraph n).card_neighborFinset_eq_degree,
        show (ladderGraph n).neighborFinset (.inr i) =
            ((ladderGraph n).neighborFinset (.inl i)).map (ladderSwap n).toEquiv.toEmbedding from by
          ext (k | k) <;> simp [SimpleGraph.mem_neighborFinset, ladderSwap],
        Finset.card_map, (ladderGraph n).card_neighborFinset_eq_degree]; exact hL i
  intro i; rw [← (ladderGraph n).card_neighborFinset_eq_degree]; have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [show (ladderGraph n).neighborFinset (.inl i) = {.inl ⟨1, by omega⟩} from by
      ext (k | k) <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Fin.ext_iff, h0]; omega, Finset.card_singleton]
  · by_cases hn1 : i.val + 1 = n
    · rw [show (ladderGraph n).neighborFinset (.inl i) = {.inl ⟨n - 2, by omega⟩} from by
        ext (k | k) <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Fin.ext_iff] <;> omega, Finset.card_singleton]
    · rw [show (ladderGraph n).neighborFinset (.inl i) =
          {.inl ⟨i.val - 1, by omega⟩, .inl ⟨i.val + 1, by omega⟩, .inr i} from by
        ext (k | k) <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Fin.ext_iff] <;> omega,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private lemma cutEdgeCount_ladderGraph_mod_two {n : ℕ} (hn : 3 ≤ n)
    {A B : Finset (Fin n ⊕ Fin n)} (hAB : SimpleGraph.IsBipartition A B) :
    (ladderGraph n).cutEdgeCount A B % 2 = A.card % 2 := by
  classical
  have hsum := sum_degree_eq_cut_add_two_mul_induce (ladderGraph n) hAB
  have hmod : (∑ v ∈ A, (ladderGraph n).degree v) % 2 = A.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun v _ ↦ ladderGraph_degree_odd hn v,
      Finset.sum_const, smul_eq_mul, mul_one]
  omega

private lemma ladderGraph_cut_ne_one_inl_zero {n : ℕ} (hn : 4 ≤ n)
    {A B : Finset (Fin n ⊕ Fin n)} (hAB : SimpleGraph.IsBipartition A B) (hA : 2 ≤ A.card)
    (h1 : (ladderGraph n).interedges A B = {(.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩)}) :
    False := by
  have hadj : ∀ u v, (ladderGraph n).Adj u v → u ≠ .inl ⟨0, by omega⟩ → v ≠ .inl ⟨0, by omega⟩ →
      (u ∈ A ↔ v ∈ A) := fun u v huv hu0 hv0 ↦ by
    have hnot : ∀ x y, (ladderGraph n).Adj x y → x ∈ A → y ∉ A → x = .inl ⟨0, by omega⟩ := by
      intro x y hxy hx hy
      have hmem : (x, y) ∈ (ladderGraph n).interedges A B :=
        (SimpleGraph.mem_interedges_iff (ladderGraph n)).mpr
          ⟨hx, hAB.compl_eq ▸ Finset.mem_compl.mpr hy, hxy⟩
      rw [h1, Finset.mem_singleton] at hmem; exact (Prod.mk.inj hmem).1
    exact ⟨fun hu ↦ by_contra fun hv ↦ hu0 (hnot u v huv hu hv),
      fun hv ↦ by_contra fun hu ↦ hv0 (hnot v u huv.symm hv hu)⟩
  have h1_not : (.inl ⟨1, by omega⟩ : Fin n ⊕ Fin n) ∉ A := by
    have hmem : (.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩) ∈ (ladderGraph n).interedges A B := by
      rw [h1]; exact Finset.mem_singleton_self _
    have hB := ((SimpleGraph.mem_interedges_iff (ladderGraph n)).mp hmem).2.1
    exact Finset.disjoint_right.mp hAB.1 hB
  have hinl : ∀ k (hk : 1 ≤ k) (hkn : k < n), (.inl ⟨k, hkn⟩ : Fin n ⊕ Fin n) ∉ A := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkn; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact h1_not
      · exact mt (hadj (.inl ⟨k, by omega⟩) (.inl ⟨k + 1, hkn⟩)
          (by simp [SimpleGraph.pathGraph_adj]) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff])).mpr (ih hkpos (by omega))
  have hinr1 : (.inr ⟨1, by omega⟩ : Fin n ⊕ Fin n) ∉ A :=
    mt (hadj (.inl ⟨1, by omega⟩) (.inr ⟨1, by omega⟩) ⟨rfl, by simp, by simp; omega⟩
      (by simp [Fin.ext_iff]) (by simp)).mpr (hinl 1 le_rfl (by omega))
  have hinr : ∀ k (hkn : k < n), (.inr ⟨k, hkn⟩ : Fin n ⊕ Fin n) ∉ A := by
    intro k; induction k with
    | zero => intro _; exact mt (hadj (.inr ⟨1, by omega⟩) (.inr ⟨0, by omega⟩)
        (by simp [SimpleGraph.pathGraph_adj]) (by simp) (by simp)).mpr hinr1
    | succ k ih =>
      intro hkn; rcases Nat.eq_zero_or_pos k with rfl | _
      · exact hinr1
      · exact mt (hadj (.inr ⟨k, by omega⟩) (.inr ⟨k + 1, hkn⟩)
          (by simp [SimpleGraph.pathGraph_adj]) (by simp) (by simp)).mpr (ih (by omega))
  have hsub : A ⊆ {.inl ⟨0, by omega⟩} := fun v hv ↦ by
    rcases v with i | i
    · rcases Nat.eq_zero_or_pos i.val with hi0 | hip
      · simp [Fin.ext_iff, hi0]
      · exact absurd hv (hinl i.val hip i.isLt)
    · exact absurd hv (hinr i.val i.isLt)
  have := Finset.card_le_card hsub; simp at this; omega

private lemma ladder_iso_interedges {n : ℕ} (σ : ladderGraph n ≃g ladderGraph n)
    {A B : Finset (Fin n ⊕ Fin n)} {a b : Fin n ⊕ Fin n} (hAB : SimpleGraph.IsBipartition A B)
    (h1 : (ladderGraph n).interedges A B = {(a, b)}) :
    SimpleGraph.IsBipartition (A.map σ.toEquiv.toEmbedding) (B.map σ.toEquiv.toEmbedding) ∧
      (ladderGraph n).interedges (A.map σ.toEquiv.toEmbedding) (B.map σ.toEquiv.toEmbedding) =
        {(σ a, σ b)} := by
  refine ⟨⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_map] at hx1 hx2
      obtain ⟨u, hu, rfl⟩ := hx1; obtain ⟨v, hv, heq⟩ := hx2
      have := σ.injective heq; subst this; exact Finset.disjoint_left.mp hAB.1 hu hv,
    by ext v; simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding,
         RelIso.coe_fn_toEquiv, Finset.mem_univ, iff_true]
       exact (hAB.mem_or_mem (σ.symm v)).elim
         (fun h ↦ Or.inl ⟨σ.symm v, h, by simp⟩)
         (fun h ↦ Or.inr ⟨σ.symm v, h, by simp⟩)⟩, ?_⟩
  ext ⟨x, y⟩; simp only [SimpleGraph.mem_interedges_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, huv⟩
    have hmem : (u, v) ∈ (ladderGraph n).interedges A B :=
      (SimpleGraph.mem_interedges_iff (ladderGraph n)).mpr ⟨hu, hv, (σ.map_rel_iff).mp huv⟩
    rw [h1, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨congrArg σ hmem.1, congrArg σ hmem.2⟩
  · rintro ⟨rfl, rfl⟩
    have hmem : (a, b) ∈ (ladderGraph n).interedges A B := h1 ▸ Finset.mem_singleton_self (a, b)
    have hspec := (SimpleGraph.mem_interedges_iff (ladderGraph n)).mp hmem
    exact ⟨⟨a, hspec.1, rfl⟩, ⟨b, hspec.2.1, rfl⟩, σ.map_rel_iff.mpr hspec.2.2⟩

private lemma ladderGraph_cut_ne_one {n : ℕ} (hn : 4 ≤ n)
    {A B : Finset (Fin n ⊕ Fin n)} (hAB : SimpleGraph.IsBipartition A B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : (ladderGraph n).cutEdgeCount A B ≠ 1 := by
  intro hcut; obtain ⟨⟨a, b⟩, hab_eq⟩ := Finset.card_eq_one.mp hcut
  have hab_mem : (a, b) ∈ (ladderGraph n).interedges A B :=
    hab_eq ▸ Finset.mem_singleton_self (a, b)
  rw [SimpleGraph.mem_interedges_iff] at hab_mem
  have hno4 : ∀ (X Y : Finset (Fin n ⊕ Fin n)) (hXY : SimpleGraph.IsBipartition X Y)
      {p q : Fin n ⊕ Fin n}, (ladderGraph n).interedges X Y = {(p, q)} →
      ∀ x y z w, x ≠ z → y ≠ w → (ladderGraph n).Adj x y → (ladderGraph n).Adj y z →
      (ladderGraph n).Adj z w → (ladderGraph n).Adj w x → ¬ (x = p ∧ y = q) := by
    rintro X Y hXY p q h1 x y z w hxz hyw _ hyz hzw hwx ⟨rfl, rfl⟩
    have hmem : (x, y) ∈ (ladderGraph n).interedges X Y := h1 ▸ Finset.mem_singleton_self (x, y)
    rw [SimpleGraph.mem_interedges_iff] at hmem
    have hnot : ∀ u v, (ladderGraph n).Adj u v → u ∈ X → v ∉ X → u = x ∧ v = y :=
      fun u v huv hu hv ↦ by
        have htmp : (u, v) ∈ (ladderGraph n).interedges X Y :=
          (SimpleGraph.mem_interedges_iff (ladderGraph n)).mpr
            ⟨hu, hXY.compl_eq ▸ Finset.mem_compl.mpr hv, huv⟩
        rwa [h1, Finset.mem_singleton, Prod.mk.injEq] at htmp
    have hy0 : y ∉ X := Finset.disjoint_right.mp hXY.1 hmem.2.1
    have hz0 : z ∉ X := fun hz ↦ hxz (hnot z y hyz.symm hz hy0).1.symm
    have hw0 : w ∉ X := fun hw ↦ hyz.ne (hnot w z hzw.symm hw hz0).2.symm
    exact hyw (hnot x w hwx.symm hmem.1 hw0).2.symm
  have h_inl_inl : ∀ (X Y : Finset (Fin n ⊕ Fin n)) (hXY : SimpleGraph.IsBipartition X Y)
      (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) (i j : Fin n),
      (ladderGraph n).interedges X Y = {(.inl i, .inl j)} → False := by
    intro X Y hXY hX hY i j h1
    have hmem : (Sum.inl i, Sum.inl j) ∈ (ladderGraph n).interedges X Y :=
      h1 ▸ Finset.mem_singleton_self _
    have hij := ((SimpleGraph.mem_interedges_iff (ladderGraph n)).mp hmem).2.2
    rw [ladderGraph_adj_inl_inl, SimpleGraph.pathGraph_adj] at hij
    have hi := i.isLt; have hj := j.isLt
    have hswap1 : (ladderGraph n).interedges Y X = {(.inl j, .inl i)} := by
      ext ⟨u, v⟩; simp only [SimpleGraph.mem_interedges_iff, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨hu, hv, huv⟩ ↦ ?_, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩
        have htmp : (Sum.inl i, Sum.inl j) ∈ (ladderGraph n).interedges X Y :=
          h1 ▸ Finset.mem_singleton_self _
        have hs := (SimpleGraph.mem_interedges_iff (ladderGraph n)).mp htmp
        dsimp only at hs
        exact ⟨hs.2.1, hs.1, hs.2.2.symm⟩⟩
      have htmp : (v, u) ∈ (ladderGraph n).interedges X Y :=
        (SimpleGraph.mem_interedges_iff (ladderGraph n)).mpr ⟨hv, hu, huv.symm⟩
      rw [h1, Finset.mem_singleton, Prod.mk.injEq] at htmp; exact ⟨htmp.2, htmp.1⟩
    rcases hij with hij | hij
    · by_cases him : 1 ≤ i.val ∧ j.val + 1 < n
      · exact hno4 X Y hXY h1 (.inl i) (.inl j) (.inr j) (.inr i) (by simp) (by simp)
          (by simp [SimpleGraph.pathGraph_adj, hij]) ⟨rfl, by omega, by omega⟩
          (by simp [SimpleGraph.pathGraph_adj, hij]) ⟨rfl, him.1, by omega⟩ ⟨rfl, rfl⟩
      · by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0,
            show j = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)] at h1
          exact ladderGraph_cut_ne_one_inl_zero hn hXY hX h1
        · obtain ⟨hrevB, hrev1⟩ := ladder_iso_interedges (ladderRev n) hXY.symm hswap1
          rw [show (ladderRev n) (.inl j) = .inl ⟨0, by omega⟩ from
              congrArg Sum.inl (Fin.ext (by dsimp [ladderRev]; omega)),
            show (ladderRev n) (.inl i) = .inl ⟨1, by omega⟩ from
              congrArg Sum.inl (Fin.ext (by dsimp [ladderRev]; omega))] at hrev1
          exact ladderGraph_cut_ne_one_inl_zero hn hrevB (by simpa using hY) hrev1
    · by_cases hjm : 1 ≤ j.val ∧ i.val + 1 < n
      · exact hno4 X Y hXY h1 (.inl i) (.inl j) (.inr j) (.inr i) (by simp) (by simp)
          (by simp [SimpleGraph.pathGraph_adj, hij]) ⟨rfl, hjm.1, by omega⟩
          (by simp [SimpleGraph.pathGraph_adj, hij]) ⟨rfl, by omega, by omega⟩ ⟨rfl, rfl⟩
      · by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0,
            show i = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)] at hswap1
          exact ladderGraph_cut_ne_one_inl_zero hn hXY.symm hY hswap1
        · obtain ⟨hrevB, hrev1⟩ := ladder_iso_interedges (ladderRev n) hXY h1
          rw [show (ladderRev n) (.inl i) = .inl ⟨0, by omega⟩ from
              congrArg Sum.inl (Fin.ext (by dsimp [ladderRev]; omega)),
            show (ladderRev n) (.inl j) = .inl ⟨1, by omega⟩ from
              congrArg Sum.inl (Fin.ext (by dsimp [ladderRev]; omega))] at hrev1
          exact ladderGraph_cut_ne_one_inl_zero hn hrevB (by simpa using hX) hrev1
  rcases a with i | i <;> rcases b with j | j
  · exact h_inl_inl A B hAB hA hB i j hab_eq
  · obtain ⟨rfl, hi1, hi2⟩ := hab_mem.2.2
    by_cases hup : i.val + 2 < n
    · exact hno4 A B hAB hab_eq (.inl i) (.inr i) (.inr ⟨i.val + 1, by omega⟩)
        (.inl ⟨i.val + 1, by omega⟩) (by simp) (by simp) ⟨rfl, hi1, hi2⟩
        (by simp [SimpleGraph.pathGraph_adj]) ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        (by simp [SimpleGraph.pathGraph_adj]) ⟨rfl, rfl⟩
    · exact hno4 A B hAB hab_eq (.inl i) (.inr i) (.inr ⟨i.val - 1, by omega⟩)
        (.inl ⟨i.val - 1, by omega⟩) (by simp) (by simp) ⟨rfl, hi1, hi2⟩
        (by simp [SimpleGraph.pathGraph_adj]; omega) ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        (by simp [SimpleGraph.pathGraph_adj]; omega) ⟨rfl, rfl⟩
  · obtain ⟨rfl, hi1, hi2⟩ := hab_mem.2.2
    by_cases hup : i.val + 2 < n
    · exact hno4 A B hAB hab_eq (.inr i) (.inl i) (.inl ⟨i.val + 1, by omega⟩)
        (.inr ⟨i.val + 1, by omega⟩) (by simp) (by simp) ⟨rfl, hi1, hi2⟩
        (by simp [SimpleGraph.pathGraph_adj]) ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        (by simp [SimpleGraph.pathGraph_adj]) ⟨rfl, rfl⟩
    · exact hno4 A B hAB hab_eq (.inr i) (.inl i) (.inl ⟨i.val - 1, by omega⟩)
        (.inr ⟨i.val - 1, by omega⟩) (by simp) (by simp) ⟨rfl, hi1, hi2⟩
        (by simp [SimpleGraph.pathGraph_adj]; omega) ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        (by simp [SimpleGraph.pathGraph_adj]; omega) ⟨rfl, rfl⟩
  · obtain ⟨hsB, hs1⟩ := ladder_iso_interedges (ladderSwap n) hAB hab_eq
    exact h_inl_inl _ _ hsB (by simpa using hA) (by simpa using hB) i j hs1

private def ladderSnakeEquiv (n : ℕ) :
    (Fin n ⊕ Fin n) ≃ Fin (Fintype.card (Fin n ⊕ Fin n)) where
  toFun
    | .inl i => ⟨2 * i.val, by simp; omega⟩
    | .inr i => ⟨2 * i.val + 1, by simp; omega⟩
  invFun k := if k.val % 2 = 0
    then .inl ⟨k.val / 2, by have := k.isLt; simp at this; omega⟩
    else .inr ⟨k.val / 2, by have := k.isLt; simp at this; omega⟩
  left_inv
    | .inl i => by simp
    | .inr i => by
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv k := by by_cases h : k.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

private lemma ladderSnakeEquiv_apply_inl (n : ℕ) (i : Fin n) :
    (ladderSnakeEquiv n (.inl i) : ℕ) = 2 * i.val := rfl

private lemma ladderSnakeEquiv_apply_inr (n : ℕ) (i : Fin n) :
    (ladderSnakeEquiv n (.inr i) : ℕ) = 2 * i.val + 1 := rfl

private lemma maturityWeight_ladderGraph_snake {n : ℕ} (hn : 3 ≤ n) :
    maturityWeight (ladderGraph n) (toIndexPattern (ladderSnakeEquiv n)) = 5 * n - 6 := by
  classical
  let g := toIndexPattern (ladderSnakeEquiv n)
  let EL : Finset (Sym2 (Fin n ⊕ Fin n)) := (SimpleGraph.pathGraph n).edgeFinset.map
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let ER : Finset (Sym2 (Fin n ⊕ Fin n)) := (SimpleGraph.pathGraph n).edgeFinset.map
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  let fG : Fin (n - 2) ↪ Sym2 (Fin n ⊕ Fin n) :=
    ⟨fun i ↦ s(.inl ⟨i.val + 1, by omega⟩, .inr ⟨i.val + 1, by omega⟩), fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h1); dsimp at this; omega)
      · cases h1⟩
  let EG : Finset (Sym2 (Fin n ⊕ Fin n)) := Finset.univ.map fG
  have hunion : (ladderGraph n).edgeFinset = EL ∪ ER ∪ EG := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, Sym2.exists, Finset.mem_univ, true_and, EL, ER, EG, fG]
    rcases u with i | i <;> rcases v with j | j
    · refine ⟨fun h ↦ .inl (.inl ⟨i, j, h, rfl⟩), ?_⟩
      rintro ((⟨a, b, hab, he⟩ | ⟨a, b, hab, he⟩) | ⟨k, he⟩) <;>
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [SimpleGraph.adj_comm]
    · refine ⟨fun ⟨h1, h2, h3⟩ ↦ .inr ⟨⟨i.val - 1, by omega⟩, ?_⟩, ?_⟩
      · subst h1
        exact congrArg (fun k : Fin n ↦ s(Sum.inl k, Sum.inr k)) (Fin.ext (by dsimp; omega))
      · rintro ((⟨a, b, hab, he⟩ | ⟨a, b, hab, he⟩) | ⟨k, he⟩) <;>
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases h2
        · cases h1
        · cases h1
        · cases h2
        · obtain ⟨hL, hR⟩ := And.intro (Sum.inl.inj h1) (Sum.inr.inj h2)
          exact ⟨Fin.ext (by rw [← hL, ← hR]), by rw [← hL]; dsimp; omega,
            by rw [← hL]; dsimp; omega⟩
        · cases h1
    · refine ⟨fun ⟨h1, h2, h3⟩ ↦ .inr ⟨⟨i.val - 1, by omega⟩, ?_⟩, ?_⟩
      · subst h1
        exact (congrArg (fun k : Fin n ↦ s(Sum.inl k, Sum.inr k))
          (Fin.ext (by dsimp; omega))).trans Sym2.eq_swap
      · rintro ((⟨a, b, hab, he⟩ | ⟨a, b, hab, he⟩) | ⟨k, he⟩) <;>
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases h1
        · cases h2
        · cases h2
        · cases h1
        · cases h1
        · obtain ⟨hL, hR⟩ := And.intro (Sum.inl.inj h1) (Sum.inr.inj h2)
          exact ⟨Fin.ext (by rw [← hL, ← hR]), by rw [← hR]; dsimp; omega,
            by rw [← hR]; dsimp; omega⟩
    · refine ⟨fun h ↦ .inl (.inr ⟨i, j, h, rfl⟩), ?_⟩
      rintro ((⟨a, b, hab, he⟩ | ⟨a, b, hab, he⟩) | ⟨k, he⟩) <;>
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [SimpleGraph.adj_comm]
  have hdLR : Disjoint EL ER := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [Finset.mem_map, Sym2.exists, EL, ER] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  have hdLG : Disjoint (EL ∪ ER) EG := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_map, Sym2.exists, EL, ER, EG, Finset.mem_univ,
      true_and, fG] at h1 h2
    rcases h2 with ⟨k, rfl⟩
    rcases h1 with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;>
      rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp at h h'
  have hEL : ∑ e ∈ EL, edgeWeight g e = 2 * (n - 1) := by
    rw [Finset.sum_map, Finset.sum_congr rfl fun e he ↦ ?_, Finset.sum_const,
      pathGraph_card_edgeFinset, smul_eq_mul, Nat.mul_comm]
    induction e using Sym2.ind with | _ i j =>
    have hadj := SimpleGraph.pathGraph_adj.mp ((SimpleGraph.pathGraph n).mem_edgeFinset.mp he)
    dsimp only at hadj
    dsimp only [Function.Embedding.coeFn_mk]
    change edgeWeight g s(Sum.inl i, Sum.inl j) = 2
    rw [edgeWeight_mk, arcWeight_def]
    simp only [g, toIndexPattern_apply, ladderSnakeEquiv_apply_inl]
    rcases hadj with h | h
    · have hz : (((2 * i.val + 1 : ℕ) : ℤ) - ((2 * j.val + 1 : ℕ) : ℤ)) = -2 := by omega
      rw [hz]; rfl
    · have hz : (((2 * i.val + 1 : ℕ) : ℤ) - ((2 * j.val + 1 : ℕ) : ℤ)) = 2 := by omega
      rw [hz]; rfl
  have hER : ∑ e ∈ ER, edgeWeight g e = 2 * (n - 1) := by
    rw [Finset.sum_map, Finset.sum_congr rfl fun e he ↦ ?_, Finset.sum_const,
      pathGraph_card_edgeFinset, smul_eq_mul, Nat.mul_comm]
    induction e using Sym2.ind with | _ i j =>
    have hadj := SimpleGraph.pathGraph_adj.mp ((SimpleGraph.pathGraph n).mem_edgeFinset.mp he)
    dsimp only at hadj
    dsimp only [Function.Embedding.coeFn_mk]
    change edgeWeight g s(Sum.inr i, Sum.inr j) = 2
    rw [edgeWeight_mk, arcWeight_def]
    simp only [g, toIndexPattern_apply, ladderSnakeEquiv_apply_inr]
    rcases hadj with h | h
    · have hz : (((2 * i.val + 1 + 1 : ℕ) : ℤ) - ((2 * j.val + 1 + 1 : ℕ) : ℤ)) = -2 := by omega
      rw [hz]; rfl
    · have hz : (((2 * i.val + 1 + 1 : ℕ) : ℤ) - ((2 * j.val + 1 + 1 : ℕ) : ℤ)) = 2 := by omega
      rw [hz]; rfl
  have hEG : ∑ e ∈ EG, edgeWeight g e = n - 2 := by
    rw [Finset.sum_map, Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_one]
    change edgeWeight g s(.inl ⟨i.val + 1, by omega⟩, .inr ⟨i.val + 1, by omega⟩) = 1
    rw [edgeWeight_mk, arcWeight_def]
    simp only [g, toIndexPattern_apply, ladderSnakeEquiv_apply_inl, ladderSnakeEquiv_apply_inr]
    have hz : (((2 * (i.val + 1) + 1 : ℕ) : ℤ) - ((2 * (i.val + 1) + 1 + 1 : ℕ) : ℤ)) = -1 := by
      omega
    rw [hz]; rfl
  rw [maturityWeight_eq_sum_edgeFinset, hunion, Finset.sum_union hdLG, Finset.sum_union hdLR,
    hEL, hER, hEG]; omega

/-- Minimum maturity weight of the ladder graph `L_n` (`ladderGraph n`) when `4 ≤ n`:
`5 * n - 6` (repaired form of the `2 * (n - 1) + n * (n - 2)` formula). -/
theorem minMaturityWeight_ladderGraph {n : ℕ} (hn : 4 ≤ n) :
    minMaturityWeight (ladderGraph n) = 5 * n - 6 := by
  apply le_antisymm
  · exact (minMaturityWeight_le _ (ladderSnakeEquiv n)).trans_eq
      (maturityWeight_ladderGraph_snake (by omega))
  · rw [le_minMaturityWeight_iff]; intro f
    have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
    rw [maturityWeight_eq_sum_cutEdgeCount, show Fintype.card (Fin n ⊕ Fin n) - 1 = 2 * n - 1
      by omega]
    let C : ℕ → ℕ := fun k ↦ if k = 0 ∨ k = 2 * n - 2 then 1 else if Even k then 3 else 2
    have hlb : ∀ k : Fin (2 * n - 1), C k.val ≤
        (ladderGraph n).cutEdgeCount (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) := fun k ↦ by
      have hk : k.val < 2 * n - 1 := k.isLt
      let L := Finset.univ.filter fun v : Fin n ⊕ Fin n ↦ (f v : ℕ) ≤ k.val
      let R := Finset.univ.filter fun v : Fin n ⊕ Fin n ↦ k.val < (f v : ℕ)
      have hbip : SimpleGraph.IsBipartition L R := ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
        omega, by ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact iff_true_intro (le_or_gt _ _)⟩
      have hL_card : L.card = k.val + 1 :=
        card_filter_le_eq f (k := k.val) (by rw [hcard]; omega)
      have hs := hbip.card_add_card; rw [hcard] at hs
      have hR_card : R.card = 2 * n - (k.val + 1) := by omega
      have hpos : 1 ≤ (ladderGraph n).cutEdgeCount L R :=
        one_le_cutEdgeCount_of_connected (connected_ladderGraph (by omega)) hbip
          (Finset.card_pos.mp (by rw [hL_card]; omega))
          (Finset.card_pos.mp (by rw [hR_card]; omega))
      change C k.val ≤ (ladderGraph n).cutEdgeCount L R
      by_cases hend : k.val = 0 ∨ k.val = 2 * n - 2
      · simp only [C, hend, ↓reduceIte]; exact hpos
      · have hmod := cutEdgeCount_ladderGraph_mod_two (by omega) hbip
        have hne1 : (ladderGraph n).cutEdgeCount L R ≠ 1 :=
          ladderGraph_cut_ne_one hn hbip (by rw [hL_card]; omega) (by rw [hR_card]; omega)
        rw [hL_card] at hmod
        rcases Nat.even_or_odd k.val with hk2 | hk2
        · have hkm : k.val % 2 = 0 := Nat.even_iff.mp hk2
          simp [C, hend, hk2]; omega
        · have hnev : ¬ Even k.val := Nat.not_even_iff_odd.mpr hk2
          have hkm : k.val % 2 = 1 := Nat.odd_iff.mp hk2
          simp [C, hend, hnev]; omega
    have hsumC : ∑ k ∈ Finset.range (2 * n - 1), C k = 5 * n - 6 := by
      have hico : ∀ m, ∑ k ∈ Finset.Ico 1 (2 * m + 2), (if Even k then 3 else 2) = 5 * m + 2 := by
        intro m; induction m with
        | zero => decide
        | succ m ih =>
          have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
          have hod : ¬ Even (2 * m + 2 + 1) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m + 1, by ring⟩
          rw [show 2 * (m + 1) + 2 = (2 * m + 2 + 1) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
            ite_eq_left_iff.mpr fun h ↦ absurd hev h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hod]
          omega
      rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, Finset.sum_range_succ,
        ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * n - 2),
        Finset.sum_congr rfl fun k hk ↦ show C k = if Even k then 3 else 2 from by
          rw [Finset.mem_Ico] at hk; simp [C, show k ≠ 0 by omega, show k ≠ 2 * n - 2 by omega],
        show 2 * n - 2 = 2 * (n - 2) + 2 by omega, hico (n - 2)]
      have hC0 : C 0 = 1 := by simp [C]
      have hCe : C (2 * (n - 2) + 2) = 1 := by simp [C]; omega
      rw [hC0, hCe]; omega
    calc 5 * n - 6 = ∑ k ∈ Finset.range (2 * n - 1), C k := hsumC.symm
      _ = ∑ k : Fin (2 * n - 1), C k.val := (Fin.sum_univ_eq_sum_range C _).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hlb k

private def ladderThreeEquiv : (Fin 3 ⊕ Fin 3) ≃ Fin (Fintype.card (Fin 3 ⊕ Fin 3)) where
  toFun
    | .inl 0 => ⟨0, by decide⟩ | .inl 2 => ⟨1, by decide⟩ | .inl 1 => ⟨2, by decide⟩
    | .inr 1 => ⟨3, by decide⟩ | .inr 0 => ⟨4, by decide⟩ | .inr 2 => ⟨5, by decide⟩
  invFun
    | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inl 2 | ⟨2, _⟩ => .inl 1
    | ⟨3, _⟩ => .inr 1 | ⟨4, _⟩ => .inr 0 | ⟨5, _⟩ => .inr 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Minimum maturity weight of `L_3` (`ladderGraph 3`) equals `7`. -/
theorem minMaturityWeight_ladderGraph_three : minMaturityWeight (ladderGraph 3) = 7 := by
  apply le_antisymm
  · refine (minMaturityWeight_le _ ladderThreeEquiv).trans_eq ?_
    rw [maturityWeight_eq_sum_edgeFinset]
    have h7 : ∑ e ∈ (ladderGraph 3).edgeFinset, edgeWeight (toIndexPattern ladderThreeEquiv) e =
        7 := by
      have hed : (ladderGraph 3).edgeFinset = {s(.inl 0, .inl 1), s(.inl 1, .inl 2),
          s(.inr 0, .inr 1), s(.inr 1, .inr 2), s(.inl 1, .inr 1)} := by
        ext e; induction e using Sym2.ind with | _ u v =>
        rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;> decide
      rw [hed]; decide
    exact h7
  · rw [le_minMaturityWeight_iff]; intro f
    rw [maturityWeight_eq_sum_cutEdgeCount,
      show Fintype.card (Fin 3 ⊕ Fin 3) - 1 = 5 by decide, Fin.sum_univ_five]
    have hcut : ∀ k : Fin 5, 1 ≤ (ladderGraph 3).cutEdgeCount
        (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
        (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) := fun k ↦ by
      have hk := k.isLt
      have hbip : SimpleGraph.IsBipartition (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) :=
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
         by ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (le_or_gt _ _)⟩
      have hL := card_filter_le_eq f (k := k.val) (by simp; omega)
      have hs := hbip.card_add_card; simp only [Fintype.card_sum, Fintype.card_fin] at hs
      exact one_le_cutEdgeCount_of_connected (connected_ladderGraph le_rfl) hbip
        (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    have hev : ∀ (k : Fin 5), (k.val + 1) % 2 = 0 → 2 ≤ (ladderGraph 3).cutEdgeCount
        (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
        (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) := fun k hke ↦ by
      have hk := k.isLt
      have hbip : SimpleGraph.IsBipartition (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) :=
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
         by ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (le_or_gt _ _)⟩
      have hmod := cutEdgeCount_ladderGraph_mod_two le_rfl hbip
      have hL := card_filter_le_eq f (k := k.val) (by simp; omega)
      have h1 := hcut k; omega
    have := hcut 0; have := hev 1 rfl; have := hcut 2; have := hev 3 rfl; have := hcut 4; omega

end LadderGraphs

end Papers.arxiv_1403_8109
