module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan, "Sequential
   edge-coloring on the subset of vertices of almost regular graphs", arXiv:1401.0836v1,
   https://arxiv.org/abs/1401.0836v1. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_0836.Defs

import Mathlib.Combinatorics.Hall.Finite

/-!
# Asratian's Sequential Edge-Coloring Theorem for Bipartite Graphs

This module proves Asratian's sequential edge-coloring theorem (`arXiv:1401.0836v1`, Section 1): if
`G` is a finite bipartite graph with bipartition `(X, Y)` satisfying `G.degree y ≤ G.degree x` for
every edge `G.Adj x y` with `x ∈ X` and `y ∈ Y`, then `G` admits an `X`-sequential
`G.maxDegree`-coloring.

## Proof outline

The proof proceeds by induction on `d = G.maxDegree`. When `0 < d`, let `A` be the vertices in
`X` of degree `d` and `B` the vertices in `Y` of degree `d`. Every neighbor of `B` lies in `A`,
and degree-sum counting verifies Hall's matching condition both from `A` into `Y` and from `B`
into `A`. A Mendelsohn–Dulmage alternating-reachability switch then yields an injective map
`g : A → V` along edges of `G` whose image covers `B`. Removing the matching edges
`{ {a, g a} : a ∈ A }` leaves a bipartite graph `G'` with `G'.maxDegree = d - 1` still satisfying
`G'.degree y ≤ G'.degree x` across every edge, and assigning color `d` to the matching edges
extends an `X`-sequential `(d - 1)`-coloring of `G'` to an `X`-sequential `d`-coloring of `G`.

## Main declarations

- `Papers.arxiv_1401_0836.exists_isSequentialEdgeColoring_of_isBipartiteWith_degree_ge`:
  Asratian's theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.0836v1`), Section 1,
Theorem 1 (lines 71--73; citing Asratian 1980 and Asratian--Kamalian 1987).
-/

public section

open Finset

namespace Papers.arxiv_1401_0836

section MendelsohnDulmage

private inductive ReachB {V : Type*} {A B : Finset V}
    (f₁ : A → V) (f₂ : B → A) : B → Prop
  | base (b : B) : b.1 ∉ Set.range f₁ → ReachB f₁ f₂ b
  | step (b' b : B) : f₁ (f₂ b') = b.1 → ReachB f₁ f₂ b' → ReachB f₁ f₂ b

/-- Mendelsohn–Dulmage combining step: given an injection `f₁ : A → V` along edges of `G` and
an injection `f₂ : B → A` along edges of `G`, produces an injection `g : A → V` along edges of
`G` whose range contains `B` and lies inside `Set.range f₁ ∪ B`. -/
private lemma mendelsohn_dulmage_injection {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} (f₁ : A → V) (hf₁ : Function.Injective f₁)
    (hG₁ : ∀ a : A, G.Adj a.1 (f₁ a))
    (f₂ : B → A) (hf₂ : Function.Injective f₂)
    (hG₂ : ∀ b : B, G.Adj (f₂ b).1 b.1) :
    ∃ g : A → V,
      Function.Injective g ∧
      (∀ a : A, G.Adj a.1 (g a)) ∧
      (∀ a : A, g a = f₁ a ∨ g a ∈ (B : Set V)) ∧
      (∀ b : B, b.1 ∈ Set.range g) := by
  classical
  let P : A → Prop := fun a ↦ ∃ b : B, f₂ b = a ∧ ReachB f₁ f₂ b
  let g : A → V := fun a ↦ if h : P a then (Classical.choose h).1 else f₁ a
  have hspec :
      ∀ {a : A} (h : P a), f₂ (Classical.choose h) = a ∧ ReachB f₁ f₂ (Classical.choose h) :=
    fun h ↦ Classical.choose_spec h
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ heq
    by_cases h₁ : P a₁ <;> by_cases h₂ : P a₂
    · have hb₁ := (hspec h₁).1
      have hb₂ := (hspec h₂).1
      have hval : (Classical.choose h₁).1 = (Classical.choose h₂).1 := by
        simpa [g, h₁, h₂] using heq
      have hbeq : Classical.choose h₁ = Classical.choose h₂ := Subtype.ext hval
      rw [← hb₁, ← hb₂, hbeq]
    · exfalso
      have hreach := (hspec h₁).2
      have hval : (Classical.choose h₁).1 = f₁ a₂ := by
        simpa [g, h₁, h₂] using heq
      cases hreach with
      | base _ hnot => exact hnot ⟨a₂, hval.symm⟩
      | step b' _ hstep hr' =>
        have ha₂ : f₂ b' = a₂ := hf₁ (hstep.trans hval)
        exact h₂ ⟨b', ha₂, hr'⟩
    · exfalso
      have hreach := (hspec h₂).2
      have hval : (Classical.choose h₂).1 = f₁ a₁ := by
        simpa [g, h₁, h₂] using heq.symm
      cases hreach with
      | base _ hnot => exact hnot ⟨a₁, hval.symm⟩
      | step b' _ hstep hr' =>
        have ha₁ : f₂ b' = a₁ := hf₁ (hstep.trans hval)
        exact h₁ ⟨b', ha₁, hr'⟩
    · have hf : f₁ a₁ = f₁ a₂ := by simpa [g, h₁, h₂] using heq
      exact hf₁ hf
  · intro a
    dsimp only [g]
    split_ifs with h
    · have ha : a.1 = (f₂ (Classical.choose h)).1 := congrArg Subtype.val (hspec h).1.symm
      rw [ha]
      exact hG₂ (Classical.choose h)
    · exact hG₁ a
  · intro a
    dsimp only [g]
    split_ifs with h
    · exact Or.inr (Classical.choose h).2
    · exact Or.inl rfl
  · intro b
    by_cases hrb : ReachB f₁ f₂ b
    · refine ⟨f₂ b, ?_⟩
      have hP : P (f₂ b) := ⟨b, rfl, hrb⟩
      dsimp only [g]
      split_ifs
      congr 1
      exact hf₂ (hspec hP).1
    · have hmem : b.1 ∈ Set.range f₁ := by
        by_contra hnot
        exact hrb (ReachB.base b hnot)
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, ?_⟩
      have hnotP : ¬ P a := by
        rintro ⟨b', rfl, hr'⟩
        exact hrb (ReachB.step b' b ha hr')
      dsimp only [g]
      split_ifs
      exact ha

end MendelsohnDulmage

section AsratianProof

private lemma hall_left_maxDeg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hmax : G.maxDegree = d)
    (A : Finset V) (hAd : ∀ a ∈ A, G.degree a = d) :
    ∃ f₁ : A → V, Function.Injective f₁ ∧ ∀ a : A, G.Adj a.1 (f₁ a) := by
  classical
  let t : A → Finset V := fun a ↦ G.neighborFinset a.1
  have hHall : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset V := S.biUnion t
    have hsum_deg : ∑ a ∈ S, (t a).card = d * S.card := by
      calc ∑ a ∈ S, (t a).card
          = ∑ a ∈ S, G.degree a.1 :=
              Finset.sum_congr rfl fun a _ ↦ G.card_neighborFinset_eq_degree a.1
        _ = ∑ _a ∈ S, d := Finset.sum_congr rfl fun a _ ↦ hAd a.1 a.2
        _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcount :
        ∑ a ∈ S, (t a).card =
          ∑ w ∈ T, (S.filter fun a ↦ w ∈ t a).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_filter]
      have hsub : T.filter (fun w ↦ w ∈ t a) = t a := by
        ext w
        simp only [Finset.mem_filter, T, Finset.mem_biUnion, and_iff_right_iff_imp]
        intro hw
        exact ⟨a, ha, hw⟩
      rw [hsub]
    have hle_sum :
        ∑ w ∈ T, (S.filter fun a ↦ w ∈ t a).card ≤ ∑ _w ∈ T, d := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hsub : (S.filter fun a ↦ w ∈ t a).image Subtype.val ⊆ G.neighborFinset w := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        rw [Finset.mem_filter] at ha
        rw [SimpleGraph.mem_neighborFinset]
        exact ((SimpleGraph.mem_neighborFinset _ _ _).mp ha.2).symm
      calc (S.filter fun a ↦ w ∈ t a).card
          = ((S.filter fun a ↦ w ∈ t a).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
        _ = G.degree w := G.card_neighborFinset_eq_degree w
        _ ≤ G.maxDegree := G.degree_le_maxDegree w
        _ = d := hmax
    have hmul : d * S.card ≤ d * T.card := by
      calc d * S.card = ∑ a ∈ S, (t a).card := hsum_deg.symm
        _ = ∑ w ∈ T, (S.filter fun a ↦ w ∈ t a).card := hcount
        _ ≤ ∑ _w ∈ T, d := hle_sum
        _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_left hmul hd
  obtain ⟨f₁, hf₁, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨f₁, hf₁, fun a ↦ (SimpleGraph.mem_neighborFinset _ _ _).mp (hmem a)⟩

private lemma hall_right_maxDeg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Set V} (hXY : G.IsBipartiteWith X Y)
    (hdeg : ∀ ⦃x y : V⦄, x ∈ X → y ∈ Y → G.Adj x y → G.degree y ≤ G.degree x)
    {d : ℕ} (hd : 0 < d) (hmax : G.maxDegree = d)
    (A B : Finset V) (hA : ∀ x : V, x ∈ A ↔ x ∈ X ∧ G.degree x = d)
    (hBY : ∀ b ∈ B, b ∈ Y) (hBd : ∀ b ∈ B, G.degree b = d) :
    ∃ f₂ : B → A, Function.Injective f₂ ∧ ∀ b : B, G.Adj (f₂ b).1 b.1 := by
  classical
  have hnbA : ∀ (b : B) {u : V}, u ∈ G.neighborFinset b.1 → u ∈ A := by
    intro b u hu
    have hadj : G.Adj u b.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).symm
    have huX : u ∈ X := hXY.mem_of_mem_adj' (hBY b.1 b.2) hadj
    have hdu : G.degree u = d := le_antisymm (hmax ▸ G.degree_le_maxDegree u)
      ((hBd b.1 b.2).symm.trans_le (hdeg huX (hBY b.1 b.2) hadj))
    exact (hA u).mpr ⟨huX, hdu⟩
  let t : B → Finset A := fun b ↦ (G.neighborFinset b.1).subtype (· ∈ A)
  have ht_card : ∀ b : B, (t b).card = d := by
    intro b
    have hinj : ((t b).image Subtype.val) = G.neighborFinset b.1 := by
      ext u
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right, t]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hnbA b hu, hu⟩⟩
    rw [← Finset.card_image_of_injective (t b) Subtype.val_injective, hinj,
      G.card_neighborFinset_eq_degree, hBd b.1 b.2]
  have hHall : ∀ S : Finset B, S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset A := S.biUnion t
    have hsum_deg : ∑ b ∈ S, (t b).card = d * S.card := by
      calc ∑ b ∈ S, (t b).card = ∑ _b ∈ S, d := Finset.sum_congr rfl fun b _ ↦ ht_card b
        _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcount :
        ∑ b ∈ S, (t b).card =
          ∑ a ∈ T, (S.filter fun b ↦ a ∈ t b).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← Finset.sum_filter]
      have hsub : T.filter (fun a ↦ a ∈ t b) = t b := by
        ext a
        simp only [Finset.mem_filter, T, Finset.mem_biUnion, and_iff_right_iff_imp]
        intro ha
        exact ⟨b, hb, ha⟩
      rw [hsub]
    have hle_sum :
        ∑ a ∈ T, (S.filter fun b ↦ a ∈ t b).card ≤ ∑ _a ∈ T, d := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hsub : (S.filter fun b ↦ a ∈ t b).image Subtype.val ⊆ G.neighborFinset a.1 := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨b, hb, rfl⟩ := hu
        rw [Finset.mem_filter] at hb
        have hmem : a.1 ∈ G.neighborFinset b.1 := (Finset.mem_subtype.mp hb.2)
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem).symm
      calc (S.filter fun b ↦ a ∈ t b).card
          = ((S.filter fun b ↦ a ∈ t b).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (G.neighborFinset a.1).card := Finset.card_le_card hsub
        _ = G.degree a.1 := G.card_neighborFinset_eq_degree a.1
        _ ≤ G.maxDegree := G.degree_le_maxDegree a.1
        _ = d := hmax
    have hmul : d * S.card ≤ d * T.card := by
      calc d * S.card = ∑ b ∈ S, (t b).card := hsum_deg.symm
        _ = ∑ a ∈ T, (S.filter fun b ↦ a ∈ t b).card := hcount
        _ ≤ ∑ _a ∈ T, d := hle_sum
        _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_left hmul hd
  obtain ⟨f₂, hf₂, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨f₂, hf₂, fun b ↦ ?_⟩
  have hnb : (f₂ b).1 ∈ G.neighborFinset b.1 := Finset.mem_subtype.mp (hmem b)
  exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hnb).symm

private lemma asratian_aux {V : Type*} [Fintype V] {X Y : Set V} :
    ∀ k : ℕ, ∀ {G : SimpleGraph V} [DecidableRel G.Adj],
      G.maxDegree = k →
      G.IsBipartiteWith X Y →
      (∀ ⦃x y : V⦄, x ∈ X → y ∈ Y → G.Adj x y → G.degree y ≤ G.degree x) →
      ∃ C : G.EdgeLabeling ℕ, IsSequentialEdgeColoring G k X C := by
  intro k
  induction k with
  | zero =>
    intro G _ hmax _ _
    have hbot : G = ⊥ := G.maxDegree_eq_zero_iff.mp hmax
    let C : G.EdgeLabeling ℕ := fun e ↦ False.elim (by simpa [hbot] using e.2)
    refine ⟨C, isSequentialEdgeColoring_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro e₁ _ _
      exact False.elim (by simpa [hbot] using e₁.2)
    · ext c
      simp only [Set.mem_Icc]
      refine ⟨fun ⟨e, _⟩ ↦ False.elim (by simpa [hbot] using e.2), fun ⟨h1, h0⟩ ↦ by omega⟩
    · intro v _
      have hdeg0 : G.degree v = 0 := by
        simp [hbot]
      rw [hdeg0]
      ext c
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      refine ⟨fun ⟨u, hu, _⟩ ↦ False.elim (by simp [hbot] at hu), fun ⟨h1, h0⟩ ↦ by omega⟩
  | succ k ih =>
    intro G instG hmax hXY hdeg
    classical
    let d := k + 1
    have hd : 0 < d := Nat.succ_pos k
    let A : Finset V := Finset.univ.filter fun x ↦ x ∈ X ∧ G.degree x = d
    let B : Finset V := Finset.univ.filter fun y ↦ y ∈ Y ∧ G.degree y = d
    have hA : ∀ x : V, x ∈ A ↔ x ∈ X ∧ G.degree x = d := by
      intro x; simp [A]
    have hB : ∀ y : V, y ∈ B ↔ y ∈ Y ∧ G.degree y = d := by
      intro y; simp [B]
    have hAX : ∀ a ∈ A, a ∈ X := fun a ha ↦ ((hA a).mp ha).1
    have hAd : ∀ a ∈ A, G.degree a = d := fun a ha ↦ ((hA a).mp ha).2
    have hBY : ∀ b ∈ B, b ∈ Y := fun b hb ↦ ((hB b).mp hb).1
    have hBd : ∀ b ∈ B, G.degree b = d := fun b hb ↦ ((hB b).mp hb).2
    obtain ⟨f₁, hf₁, hG₁⟩ := hall_left_maxDeg hd hmax A hAd
    obtain ⟨f₂, hf₂, hG₂⟩ := hall_right_maxDeg hXY hdeg hd hmax A B hA hBY hBd
    obtain ⟨g, hg_inj, hg_adj, hg_range, hB_sub⟩ :=
      mendelsohn_dulmage_injection f₁ hf₁ hG₁ f₂ hf₂ hG₂
    have hgY : ∀ a : A, g a ∈ Y := fun a ↦ hXY.mem_of_mem_adj (hAX a.1 a.2) (hg_adj a)
    let M : SimpleGraph V :=
      { Adj := fun u v ↦
          (∃ a : A, u = a.1 ∧ v = g a) ∨ (∃ a : A, v = a.1 ∧ u = g a)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := by
          refine ⟨fun v h ↦ ?_⟩
          rcases h with ⟨a, rfl, hvg⟩ | ⟨a, rfl, hvg⟩
          · exact (hg_adj a).ne hvg
          · exact (hg_adj a).ne hvg }
    have hMG : M ≤ G := by
      intro u v huv
      rcases huv with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · exact hg_adj a
      · exact (hg_adj a).symm
    have hM_neighborSet_A : ∀ a : A, M.neighborSet a.1 = {g a} := by
      intro a
      ext v
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, M]
      constructor
      · rintro (⟨a', ha', rfl⟩ | ⟨a', -, ha'⟩)
        · have : a' = a := Subtype.ext ha'.symm
          subst this; rfl
        · exact False.elim (Set.disjoint_left.mp hXY.disjoint (hAX a.1 a.2) (ha' ▸ hgY a'))
      · rintro rfl
        exact Or.inl ⟨a, rfl, rfl⟩
    have hM_neighborSet_range : ∀ a : A, M.neighborSet (g a) = {a.1} := by
      intro a
      ext v
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, M]
      constructor
      · rintro (⟨a', ha', -⟩ | ⟨a', rfl, ha'⟩)
        · exact False.elim (Set.disjoint_left.mp hXY.disjoint (hAX a'.1 a'.2) (ha' ▸ hgY a))
        · have : a' = a := hg_inj ha'.symm
          subst this; rfl
      · rintro rfl
        exact Or.inr ⟨a, rfl, rfl⟩
    have hM_neighborSet_other :
        ∀ v : V, v ∉ A → v ∉ Set.range g → M.neighborSet v = ∅ := by
      intro v hvA hvR
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false, M]
      rintro (⟨a, rfl, _⟩ | ⟨a, _, rfl⟩)
      · exact hvA a.2
      · exact hvR ⟨a, rfl⟩
    let G' : SimpleGraph V := G \ M
    let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
    have hG'_le : G' ≤ G := sdiff_le
    have hG'_bip : G'.IsBipartiteWith X Y :=
      ⟨hXY.disjoint, fun _ _ h ↦ hXY.mem_of_adj (hG'_le h)⟩
    have hG'_deg_A : ∀ a : A, G'.degree a.1 = k := by
      intro a
      have hsub : M.neighborSet a.1 ⊆ G.neighborSet a.1 :=
        SimpleGraph.neighborSet_mono hMG a.1
      have hset : G'.neighborSet a.1 = G.neighborSet a.1 \ M.neighborSet a.1 :=
        SimpleGraph.neighborSet_sdiff a.1
      rw [← G'.ncard_neighborSet, hset, Set.ncard_sdiff hsub (Set.toFinite _),
        G.ncard_neighborSet, hM_neighborSet_A a, Set.ncard_singleton, hAd a.1 a.2]
      omega
    have hG'_deg_range : ∀ a : A, G'.degree (g a) = G.degree (g a) - 1 := by
      intro a
      have hsub : M.neighborSet (g a) ⊆ G.neighborSet (g a) :=
        SimpleGraph.neighborSet_mono hMG (g a)
      have hset : G'.neighborSet (g a) = G.neighborSet (g a) \ M.neighborSet (g a) :=
        SimpleGraph.neighborSet_sdiff (g a)
      rw [← G'.ncard_neighborSet, hset, Set.ncard_sdiff hsub (Set.toFinite _),
        G.ncard_neighborSet, hM_neighborSet_range a, Set.ncard_singleton]
    have hG'_deg_other : ∀ v : V, v ∉ A → v ∉ Set.range g → G'.degree v = G.degree v := by
      intro v hvA hvR
      have hset : G'.neighborSet v = G.neighborSet v \ M.neighborSet v :=
        SimpleGraph.neighborSet_sdiff v
      rw [← G'.ncard_neighborSet, hset, hM_neighborSet_other v hvA hvR, Set.sdiff_empty,
        G.ncard_neighborSet]
    have hG'_deg_X_not_A : ∀ x ∈ X, x ∉ A → G'.degree x = G.degree x := by
      intro x hxX hxA
      refine hG'_deg_other x hxA ?_
      rintro ⟨a, rfl⟩
      exact Set.disjoint_left.mp hXY.disjoint hxX (hgY a)
    have hG'_deg_le : ∀ v : V, G'.degree v ≤ k := by
      intro v
      by_cases hvA : v ∈ A
      · exact (hG'_deg_A ⟨v, hvA⟩).le
      · by_cases hvR : v ∈ Set.range g
        · obtain ⟨a, rfl⟩ := hvR
          rw [hG'_deg_range a]
          have hle : G.degree (g a) ≤ d := (G.degree_le_maxDegree (g a)).trans_eq hmax
          omega
        · rw [hG'_deg_other v hvA hvR]
          by_cases hvX : v ∈ X
          · have hne : G.degree v ≠ d := fun h ↦ hvA ((hA v).mpr ⟨hvX, h⟩)
            have hle : G.degree v ≤ d := (G.degree_le_maxDegree v).trans_eq hmax
            omega
          · by_cases hvY : v ∈ Y
            · by_cases hvB : v ∈ B
              · obtain ⟨a, ha⟩ := hB_sub ⟨v, hvB⟩
                exact False.elim (hvR ⟨a, ha⟩)
              · have hne : G.degree v ≠ d := fun h ↦ hvB ((hB v).mpr ⟨hvY, h⟩)
                have hle : G.degree v ≤ d := (G.degree_le_maxDegree v).trans_eq hmax
                omega
            · have hiso : G.IsIsolated v := by
                intro w hw
                rcases hXY.mem_of_adj hw with ⟨hv, _⟩ | ⟨hv, _⟩
                · exact hvX hv
                · exact hvY hv
              have : G.degree v = 0 := hiso.degree_eq_zero
              omega
    have hA_ne : A.Nonempty := by
      have hV_ne : Nonempty V := by
        by_contra hEmpty
        rw [not_nonempty_iff] at hEmpty
        have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
        omega
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have hdv : G.degree v = d := hv.symm.trans hmax
      have hv_supp : v ∈ G.support := (G.degree_pos_iff_mem_support v).mp (hdv ▸ hd)
      rcases SimpleGraph.isBipartiteWith_support_subset hXY hv_supp with hvX | hvY
      · exact ⟨v, (hA v).mpr ⟨hvX, hdv⟩⟩
      · obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp (hdv ▸ hd)
        have huX : u ∈ X := hXY.mem_of_mem_adj' hvY hu.symm
        have hle_u : G.degree u ≤ d := (G.degree_le_maxDegree u).trans_eq hmax
        have hdu : G.degree u = d := le_antisymm hle_u
          (hdv.symm.trans_le (hdeg huX hvY hu.symm))
        exact ⟨u, (hA u).mpr ⟨huX, hdu⟩⟩
    have hG'_max : G'.maxDegree = k := by
      refine le_antisymm (G'.maxDegree_le_of_forall_degree_le k hG'_deg_le) ?_
      obtain ⟨a₀, ha₀⟩ := hA_ne
      rw [← hG'_deg_A ⟨a₀, ha₀⟩]
      exact G'.degree_le_maxDegree a₀
    have hG'_deg : ∀ ⦃x y : V⦄, x ∈ X → y ∈ Y → G'.Adj x y → G'.degree y ≤ G'.degree x := by
      intro x y hxX hyY hadj'
      by_cases hxA : x ∈ A
      · rw [hG'_deg_A ⟨x, hxA⟩]
        exact hG'_deg_le y
      · rw [hG'_deg_X_not_A x hxX hxA]
        exact (SimpleGraph.degree_le_of_le hG'_le).trans (hdeg hxX hyY (hG'_le hadj'))
    obtain ⟨C', hC'⟩ := ih hG'_max hG'_bip hG'_deg
    obtain ⟨hC'_prop, hC'_range, hC'_seq⟩ := isSequentialEdgeColoring_iff.mp hC'
    let C : G.EdgeLabeling ℕ := fun e ↦
      if he : e.1 ∈ M.edgeSet then d
      else C' ⟨e.1, by rw [SimpleGraph.edgeSet_sdiff]; exact ⟨e.2, he⟩⟩
    have hC_M : ∀ (u v : V) (hG : G.Adj u v) (hM : M.Adj u v), C.get u v hG = d := by
      intro u v hG hM
      change (if he : s(u, v) ∈ M.edgeSet then d else _) = d
      split_ifs with he
      · rfl
      · exact False.elim (he ((SimpleGraph.mem_edgeSet _).mpr hM))
    have hC_G' : ∀ (u v : V) (hG : G.Adj u v) (hnM : ¬ M.Adj u v),
        C.get u v hG = C'.get u v ⟨hG, hnM⟩ := by
      intro u v hG hnM
      change (if he : s(u, v) ∈ M.edgeSet then d else C' ⟨s(u, v), _⟩) = C'.get u v ⟨hG, hnM⟩
      split_ifs with he
      · exact False.elim (hnM ((SimpleGraph.mem_edgeSet _).mp he))
      · rfl
    have hC_proper : G.IsProperEdgeColoring C := by
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol
      change C.get v w₁ h₁ = C.get v w₂ h₂ at hcol
      by_cases hm₁ : M.Adj v w₁ <;> by_cases hm₂ : M.Adj v w₂
      · have hvw₁ : w₁ ∈ M.neighborSet v := hm₁
        have hvw₂ : w₂ ∈ M.neighborSet v := hm₂
        by_cases hvA : v ∈ A
        · rw [hM_neighborSet_A ⟨v, hvA⟩, Set.mem_singleton_iff] at hvw₁ hvw₂
          exact hvw₁.trans hvw₂.symm
        · by_cases hvR : v ∈ Set.range g
          · obtain ⟨a, rfl⟩ := hvR
            rw [hM_neighborSet_range a, Set.mem_singleton_iff] at hvw₁ hvw₂
            exact hvw₁.trans hvw₂.symm
          · rw [hM_neighborSet_other v hvA hvR] at hvw₁
            exact False.elim hvw₁
      · rw [hC_M v w₁ h₁ hm₁, hC_G' v w₂ h₂ hm₂] at hcol
        have hmem : C'.get v w₂ ⟨h₂, hm₂⟩ ∈ Set.Icc 1 k := by
          rw [← hC'_range]
          exact ⟨⟨s(v, w₂), ⟨h₂, hm₂⟩⟩, rfl⟩
        rw [Set.mem_Icc] at hmem
        dsimp [d] at hcol
        omega
      · rw [hC_G' v w₁ h₁ hm₁, hC_M v w₂ h₂ hm₂] at hcol
        have hmem : C'.get v w₁ ⟨h₁, hm₁⟩ ∈ Set.Icc 1 k := by
          rw [← hC'_range]
          exact ⟨⟨s(v, w₁), ⟨h₁, hm₁⟩⟩, rfl⟩
        rw [Set.mem_Icc] at hmem
        dsimp [d] at hcol
        omega
      · rw [hC_G' v w₁ h₁ hm₁, hC_G' v w₂ h₂ hm₂] at hcol
        exact SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hC'_prop v w₁ w₂
          ⟨h₁, hm₁⟩ ⟨h₂, hm₂⟩ hcol
    have hC_range : Set.range C = Set.Icc 1 d := by
      ext c
      constructor
      · rintro ⟨e, rfl⟩
        simp only [C]
        split_ifs with he
        · exact ⟨hd, le_rfl⟩
        · have hc' :
              C' ⟨e.1, by rw [SimpleGraph.edgeSet_sdiff]; exact ⟨e.2, he⟩⟩ ∈ Set.Icc 1 k := by
            rw [← hC'_range]
            exact Set.mem_range_self _
          exact ⟨hc'.1, hc'.2.trans (Nat.le_succ k)⟩
      · rintro ⟨hc1, hcd⟩
        by_cases hcd_eq : c = d
        · subst hcd_eq
          obtain ⟨a₀, ha₀⟩ := hA_ne
          have hGa : G.Adj a₀ (g ⟨a₀, ha₀⟩) := hg_adj ⟨a₀, ha₀⟩
          have hMa : M.Adj a₀ (g ⟨a₀, ha₀⟩) := Or.inl ⟨⟨a₀, ha₀⟩, rfl, rfl⟩
          refine ⟨⟨s(a₀, g ⟨a₀, ha₀⟩), hGa⟩, ?_⟩
          exact hC_M a₀ (g ⟨a₀, ha₀⟩) hGa hMa
        · have hck : c ∈ Set.Icc 1 k := ⟨hc1, by omega⟩
          rw [← hC'_range] at hck
          obtain ⟨⟨e, he⟩, rfl⟩ := hck
          refine ⟨⟨e, SimpleGraph.edgeSet_mono hG'_le he⟩, ?_⟩
          induction e using Sym2.ind with | _ u w =>
          exact hC_G' u w (hG'_le he) he.2
    refine ⟨C, isSequentialEdgeColoring_iff.mpr ⟨hC_proper, hC_range, fun x hxX ↦ ?_⟩⟩
    by_cases hxA : x ∈ A
    · have hGx : G.degree x = d := hAd x hxA
      have hG'x : G'.degree x = k := hG'_deg_A ⟨x, hxA⟩
      rw [hGx]
      ext c
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hmem : C.get x w hw ∈ Set.Icc 1 d := by
          rw [← hC_range]
          exact ⟨⟨s(x, w), hw⟩, rfl⟩
        exact hmem
      · rintro ⟨hc1, hcd⟩
        by_cases hcd_eq : c = d
        · subst hcd_eq
          have hGa : G.Adj x (g ⟨x, hxA⟩) := hg_adj ⟨x, hxA⟩
          have hMa : M.Adj x (g ⟨x, hxA⟩) := Or.inl ⟨⟨x, hxA⟩, rfl, rfl⟩
          exact ⟨g ⟨x, hxA⟩, hGa, hC_M x (g ⟨x, hxA⟩) hGa hMa⟩
        · have hck : c ∈ Set.Icc 1 (G'.degree x) := by
            rw [hG'x]
            exact ⟨hc1, by omega⟩
          rw [← hC'_seq x hxX] at hck
          obtain ⟨w, hw, hcw⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hck
          refine ⟨w, hG'_le hw, ?_⟩
          rw [hC_G' x w (hG'_le hw) hw.2]
          exact hcw
    · have hM_empty : M.neighborSet x = ∅ := by
        refine hM_neighborSet_other x hxA ?_
        rintro ⟨a, rfl⟩
        exact Set.disjoint_left.mp hXY.disjoint hxX (hgY a)
      have hnoM : ∀ w : V, ¬ M.Adj x w := by
        intro w hw
        have : w ∈ M.neighborSet x := hw
        rw [hM_empty] at this
        exact this
      have hdeg_eq : G'.degree x = G.degree x := hG'_deg_X_not_A x hxX hxA
      rw [← hdeg_eq, ← hC'_seq x hxX]
      ext c
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, ⟨hw, hnoM w⟩, (hC_G' x w hw (hnoM w)).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hG'_le hw, hC_G' x w (hG'_le hw) hw.2⟩

end AsratianProof

section Theorem1

/-- **Asratian's sequential edge-coloring theorem.** If `G` is a finite bipartite simple graph
with bipartition `(X, Y)` such that `G.degree y ≤ G.degree x` for every edge `G.Adj x y` with
`x ∈ X` and `y ∈ Y`, then `G` admits an `X`-sequential `G.maxDegree`-coloring. -/
theorem exists_isSequentialEdgeColoring_of_isBipartiteWith_degree_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y)
    (hdeg : ∀ ⦃x y : V⦄, x ∈ X → y ∈ Y → G.Adj x y → G.degree y ≤ G.degree x) :
    ∃ C : G.EdgeLabeling ℕ, IsSequentialEdgeColoring G G.maxDegree X C :=
  asratian_aux G.maxDegree rfl hXY hdeg

end Theorem1

section Witnesses

/-- Concrete non-vacuity witness for Asratian's theorem on `completeBipartiteGraph (Fin 2) (Fin 3)`
(`K_{2,3}`): vertices on the `Fin 2` side have degree `3`, vertices on the `Fin 3` side have
degree `2 ≤ 3`, so `K_{2,3}` admits a `(Set.range Sum.inl)`-sequential `3`-coloring. -/
theorem exists_isSequentialEdgeColoring_completeBipartite_fin_two_three :
    let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := Classical.decRel _
    ∃ C : (completeBipartiteGraph (Fin 2) (Fin 3)).EdgeLabeling ℕ,
      IsSequentialEdgeColoring (completeBipartiteGraph (Fin 2) (Fin 3))
        (completeBipartiteGraph (Fin 2) (Fin 3)).maxDegree (Set.range Sum.inl) C := by
  classical
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := Classical.decRel _
  refine exists_isSequentialEdgeColoring_of_isBipartiteWith_degree_ge
    (SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 3)) ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩ _
  have hx : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (Sum.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    cases w <;> simp [completeBipartiteGraph_adj]
  have hy : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (Sum.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    cases w <;> simp [completeBipartiteGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hx, hy, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  decide

end Witnesses

end Papers.arxiv_1401_0836
