module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Cameron, "Kinser inequalities and
   related matroids", arXiv:1401.0500 (v1), https://arxiv.org/abs/1401.0500. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_0500.ExcludedMinors

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 7 Construction Helpers: Ground Set, Free Placement, `M₁` Embedding, and Guide Basis

This module builds the ground-set partitions, sequential free placement, vector embedding of
`M₁`, no-hybrid intersection lemma, and guide-basis infrastructure for Chapter 7 of Amanda
Cameron's *"Kinser inequalities and related matroids"* (`final2.tex:1949-2017`) inside
`namespace Papers.«arxiv-1401.0500»` under standard Lean axioms, building on `ExcludedMinors`.

## Contents

- **Ground set & partitions**: `ExcludedMinorElem`, `excludedMinorPart`, `excludedMinorE`,
  `excludedMinorF`, `excludedMinorNonEF`, and disjointness/cardinality lemmas.
- **Sequential free placement**: `IsFreeIn`, `exists_isFreeIn`, and `exists_free_seq` built on
  `exists_vector_notMem_subspaces` (Lemma 7.2).
- **Embedding & no-hybrid lemma**: `ch7_embed_M1` and `no_hybrid_span_inter`.
- **Guide basis & cyclic complements**: `ch7Next`, `ch7ComplPair`, union cardinality lemmas,
  and `guide_basis_props`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Ground Set and Partition Helpers -/

section GroundSet

/-- Ground-set type for the Chapter 7 excluded-minor construction (`n` parts of size `r - 1`,
plus `{e, f}`). -/
abbrev ExcludedMinorElem (n r : ℕ) : Type := (Fin n × Fin (r - 1)) ⊕ Bool

/-- The `k`-th part `H_k` (`k : Fin n`) of size `r - 1` inside `ExcludedMinorElem n r`. -/
def excludedMinorPart (n r : ℕ) (k : Fin n) : Set (ExcludedMinorElem n r) :=
  {x | ∃ j : Fin (r - 1), x = Sum.inl (k, j)}

/-- Definitional characterization of `excludedMinorPart`. -/
@[simp] theorem mem_excludedMinorPart_iff {n r : ℕ} {k : Fin n} {x : ExcludedMinorElem n r} :
    x ∈ excludedMinorPart n r k ↔ ∃ j : Fin (r - 1), x = Sum.inl (k, j) := Iff.rfl

/-- Distinguished extension element `e`. -/
def excludedMinorE (n r : ℕ) : ExcludedMinorElem n r := Sum.inr false

/-- Definitional formula for `excludedMinorE`. -/
theorem excludedMinorE_def (n r : ℕ) : excludedMinorE n r = Sum.inr false := by
  unfold excludedMinorE; rfl

/-- Distinguished extension element `f`. -/
def excludedMinorF (n r : ℕ) : ExcludedMinorElem n r := Sum.inr true

/-- Definitional formula for `excludedMinorF`. -/
theorem excludedMinorF_def (n r : ℕ) : excludedMinorF n r = Sum.inr true := by
  unfold excludedMinorF; rfl

/-- Subset `E \ {e, f}` consisting of the union of all `H_k`. -/
def excludedMinorNonEF (n r : ℕ) : Set (ExcludedMinorElem n r) := Set.range Sum.inl

/-- Definitional characterization of `excludedMinorNonEF`. -/
@[simp] theorem mem_excludedMinorNonEF_iff {n r : ℕ} {x : ExcludedMinorElem n r} :
    x ∈ excludedMinorNonEF n r ↔ ∃ p : Fin n × Fin (r - 1), Sum.inl p = x := Iff.rfl

/-- `e ≠ f` in `ExcludedMinorElem n r`. -/
theorem excludedMinorE_ne_F (n r : ℕ) : excludedMinorE n r ≠ excludedMinorF n r := by
  intro h; cases h

/-- `e ∉ excludedMinorNonEF n r`. -/
theorem excludedMinorE_notMem_nonEF (n r : ℕ) :
    excludedMinorE n r ∉ excludedMinorNonEF n r := by
  rintro ⟨_, h⟩; cases h

/-- `f ∉ excludedMinorNonEF n r`. -/
theorem excludedMinorF_notMem_nonEF (n r : ℕ) :
    excludedMinorF n r ∉ excludedMinorNonEF n r := by
  rintro ⟨_, h⟩; cases h

/-- `H_k ⊆ excludedMinorNonEF n r`. -/
theorem excludedMinorPart_subset_nonEF (n r : ℕ) (k : Fin n) :
    excludedMinorPart n r k ⊆ excludedMinorNonEF n r := by
  rintro _ ⟨j, rfl⟩; exact ⟨(k, j), rfl⟩

/-- `e ∉ H_k`. -/
theorem excludedMinorE_notMem_part (n r : ℕ) (k : Fin n) :
    excludedMinorE n r ∉ excludedMinorPart n r k := by
  rintro ⟨_, h⟩; cases h

/-- `f ∉ H_k`. -/
theorem excludedMinorF_notMem_part (n r : ℕ) (k : Fin n) :
    excludedMinorF n r ∉ excludedMinorPart n r k := by
  rintro ⟨_, h⟩; cases h

/-- Distinct parts `H_j` and `H_k` (`j ≠ k`) are disjoint. -/
theorem excludedMinorPart_disjoint {n r : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (excludedMinorPart n r j) (excludedMinorPart n r k) :=
  Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    rw [ha] at hb; cases Sum.inl.inj hb; exact hjk rfl

/-- Cardinality `|H_k| = r - 1`. -/
theorem excludedMinorPart_ncard (n r : ℕ) (k : Fin n) :
    (excludedMinorPart n r k).ncard = r - 1 := by
  have heq : excludedMinorPart n r k = Set.range (fun j : Fin (r - 1) ↦ Sum.inl (k, j)) := by
    ext x; simp [eq_comm]
  rw [heq, Set.ncard_range_of_injective fun a b h ↦ by
    cases Sum.inl.inj h; rfl, Nat.card_fin]

/-- When `2 ≤ r`, every part `H_k` is nonempty. -/
theorem excludedMinorPart_nonempty {n r : ℕ} (hr : 2 ≤ r) (k : Fin n) :
    (excludedMinorPart n r k).Nonempty :=
  ⟨Sum.inl (k, ⟨0, by omega⟩), ⟨⟨0, by omega⟩, rfl⟩⟩

/-- Intersection of `H_j ∪ {e, f}` and `H_k ∪ {e, f}` for `j ≠ k` is `{e, f}`. -/
theorem excludedMinorPart_union_ef_inter {n r : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (excludedMinorPart n r j ∪ {excludedMinorE n r, excludedMinorF n r}) ∩
        (excludedMinorPart n r k ∪ {excludedMinorE n r, excludedMinorF n r}) =
      {excludedMinorE n r, excludedMinorF n r} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨(hj | hef), (hk | hef')⟩
    · exact ((Set.disjoint_left.mp (excludedMinorPart_disjoint hjk) hj hk)).elim
    · exact hef'
    · exact hef
    · exact hef
  · exact fun h ↦ ⟨Or.inr h, Or.inr h⟩

/-- Coverage `excludedMinorNonEF n r ∪ {e, f} = Set.univ`. -/
theorem excludedMinorNonEF_union_ef (n r : ℕ) :
    excludedMinorNonEF n r ∪ {excludedMinorE n r, excludedMinorF n r} = Set.univ := by
  ext (p | b)
  · exact iff_of_true (Or.inl ⟨p, rfl⟩) trivial
  · cases b
    · exact iff_of_true (Or.inr (Or.inl rfl)) trivial
    · exact iff_of_true (Or.inr (Or.inr rfl)) trivial

/-- Union of all parts `H_k` equals `excludedMinorNonEF n r`. -/
theorem excludedMinorPart_iUnion (n r : ℕ) :
    (⋃ k : Fin n, excludedMinorPart n r k) = excludedMinorNonEF n r := by
  ext (⟨k, j⟩ | b)
  · exact ⟨fun _ ↦ ⟨(k, j), rfl⟩, fun _ ↦ Set.mem_iUnion.mpr ⟨k, j, rfl⟩⟩
  · constructor
    · rintro h; obtain ⟨_, _, _, h⟩ := Set.mem_iUnion.mp h
    · rintro ⟨_, h⟩; cases h

end GroundSet

/-! ### Sequential Free Subspace Placement (Lemma 7.2) -/

section FreePlacement

/-- A vector `v` is *free in subspace `S` over set `F`* if `v ∈ S` and `v` avoids the span
of every finite subset `T ⊆ F` whose span does not contain `S`. -/
def IsFreeIn {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (F : Set V) (v : V) : Prop :=
  v ∈ S ∧ ∀ T : Finset V, (T : Set V) ⊆ F → ¬ S ≤ span K (T : Set V) → v ∉ span K (T : Set V)

/-- Unfolded definition of `IsFreeIn`. -/
theorem isFreeIn_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (F : Set V) (v : V) :
    IsFreeIn S F v ↔
      v ∈ S ∧ ∀ T : Finset V, (T : Set V) ⊆ F → ¬ S ≤ span K (T : Set V) →
        v ∉ span K (T : Set V) :=
  Iff.rfl

/-- Membership in `S` from `IsFreeIn S F v`. -/
theorem IsFreeIn.mem {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} {F : Set V} {v : V} (hv : IsFreeIn S F v) : v ∈ S :=
  hv.1

/-- Monotonicity of `IsFreeIn` under shrinking `F`. -/
theorem IsFreeIn.mono {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} {F₁ F₂ : Set V} {v : V} (hv : IsFreeIn S F₂ v) (hsub : F₁ ⊆ F₂) :
    IsFreeIn S F₁ v :=
  ⟨hv.1, fun T hT ↦ hv.2 T (hT.trans hsub)⟩

/-- Key consequence of `IsFreeIn`: if `v` lies in `span K A` for `A ⊆ F`, then `S ≤ span K A`. -/
theorem IsFreeIn.le_span_of_mem_span {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} {F : Set V} {v : V} (hv : IsFreeIn S F v)
    {A : Set V} (hAF : A ⊆ F) (hvA : v ∈ span K A) : S ≤ span K A := by
  obtain ⟨T, hTA, hvT⟩ := Submodule.mem_span_finite_of_mem_span hvA
  by_contra hnot
  exact hv.2 T (hTA.trans hAF) (fun hS ↦ hnot (hS.trans (span_mono hTA))) hvT

/-- Existence of a vector free in `S` over finite `F` over any infinite field `K`. -/
theorem exists_isFreeIn {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) {F : Set V} (hF : F.Finite) : ∃ v : V, IsFreeIn S F v := by
  classical
  let s : Finset (Finset V) := hF.toFinset.powerset.filter fun T ↦ ¬ S ≤ span K (T : Set V)
  obtain ⟨v, hvS, hv⟩ := exists_vector_notMem_subspaces S s (fun T ↦ span K (T : Set V))
    fun T hT ↦ (Finset.mem_filter.mp hT).2
  refine ⟨v, hvS, fun T hTF hnot ↦ hv T (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun x hx ↦ hF.mem_toFinset.mpr (hTF hx), hnot⟩)⟩

/-- Sequential selection of `k` vectors `y : Fin k → V` where each `y j` is free in `S j` over
`F₀` together with `{y i | i < j}`. -/
theorem exists_free_seq {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    {F₀ : Set V} (hF₀ : F₀.Finite) (k : ℕ) (S : Fin k → Submodule K V) :
    ∃ y : Fin k → V, ∀ j : Fin k,
      IsFreeIn (S j) (F₀ ∪ y '' {i : Fin k | i < j}) (y j) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨y₀, hy₀⟩ := ih (fun i ↦ S i.castSucc)
    have hfin : (F₀ ∪ Set.range y₀).Finite := hF₀.union (Set.finite_range y₀)
    obtain ⟨yl, hyl⟩ := exists_isFreeIn (S (Fin.last m)) hfin
    refine ⟨Fin.snoc y₀ yl, fun j ↦ ?_⟩
    by_cases hj : j = Fin.last m
    · subst hj
      have himg : Fin.snoc y₀ yl '' {i : Fin (m + 1) | i < Fin.last m} = Set.range y₀ := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha' : a.1 < m := ha
          have heq : Fin.snoc (α := fun _ ↦ V) y₀ yl a =
              Fin.snoc (α := fun _ ↦ V) y₀ yl (⟨a.1, ha'⟩ : Fin m).castSucc :=
            congrArg (Fin.snoc (α := fun _ ↦ V) y₀ yl) (Fin.ext rfl)
          have hcast : Fin.snoc (α := fun _ ↦ V) y₀ yl (⟨a.1, ha'⟩ : Fin m).castSucc =
              y₀ ⟨a.1, ha'⟩ :=
            @Fin.snoc_castSucc m (fun _ ↦ V) yl y₀ ⟨a.1, ha'⟩
          exact ⟨⟨a.1, ha'⟩, hcast.symm.trans heq.symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
      simpa [himg, Fin.snoc_last] using hyl
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have himg : Fin.snoc y₀ yl '' {a : Fin (m + 1) | a < i.castSucc} =
          y₀ '' {a : Fin m | a < i} := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have hai : a.1 < i.1 := ha
          have ham : a.1 < m := lt_trans hai i.isLt
          have heq : Fin.snoc (α := fun _ ↦ V) y₀ yl a =
              Fin.snoc (α := fun _ ↦ V) y₀ yl (⟨a.1, ham⟩ : Fin m).castSucc :=
            congrArg (Fin.snoc (α := fun _ ↦ V) y₀ yl) (Fin.ext rfl)
          have hcast : Fin.snoc (α := fun _ ↦ V) y₀ yl (⟨a.1, ham⟩ : Fin m).castSucc =
              y₀ ⟨a.1, ham⟩ :=
            @Fin.snoc_castSucc m (fun _ ↦ V) yl y₀ ⟨a.1, ham⟩
          exact ⟨⟨a.1, ham⟩, hai, hcast.symm.trans heq.symm⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ha, by simp⟩
      simpa [himg, Fin.snoc_castSucc] using hy₀ i

end FreePlacement

/-! ### Vector Embedding of `M₁` and No-Hybrid Subspace Lemma -/

section EmbedAndNoHybrid

private lemma finrank_ker_proj_last {K : Type*} [Field K] (r : ℕ) :
    Module.finrank K ↥(LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin (r + 1) ↦ K)
      ⟨r, Nat.lt_succ_self r⟩)) = r := by
  have htop : LinearMap.range
      (LinearMap.proj (R := K) (φ := fun _ : Fin (r + 1) ↦ K) ⟨r, Nat.lt_succ_self r⟩) = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨Pi.single ⟨r, Nat.lt_succ_self r⟩ c, by simp⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := K) (φ := fun _ : Fin (r + 1) ↦ K) ⟨r, Nat.lt_succ_self r⟩)
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hsum
  omega

/-- Embedding of a rank-`r` matroid `M₁` partitioned into two independent hyperplanes into a
hyperplane `S_M` of `Fin (r + 1) → K`. -/
theorem ch7_embed_M1 {K : Type*} [Field K] {r : ℕ} (hr : 5 ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))} [M₁.Finite]
    (hrank : M₁.rank = r) (hrep : M₁.IsRepresentableOver K)
    (hH0_hyp : M₁.IsHyperplane (Set.range Sum.inl))
    (hH1_hyp : M₁.IsHyperplane (Set.range Sum.inr))
    (hH0_ind : M₁.Indep (Set.range Sum.inl))
    (hH1_ind : M₁.Indep (Set.range Sum.inr)) :
    ∃ (S_M P₀ P₁ : Submodule K (Fin (r + 1) → K))
      (wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K)),
      M₁ = Matroid.vectorMatroid K wM Set.univ ∧
      Set.range wM ⊆ S_M ∧
      Module.finrank K ↥S_M = r ∧
      span K (Set.range wM) = S_M ∧
      P₀ = span K (wM '' Set.range Sum.inl) ∧
      P₁ = span K (wM '' Set.range Sum.inr) ∧
      P₀ ≤ S_M ∧ P₁ ≤ S_M ∧
      Module.finrank K ↥P₀ = r - 1 ∧
      Module.finrank K ↥P₁ = r - 1 ∧
      P₀ ⊔ P₁ = S_M ∧
      Module.finrank K ↥(P₀ ⊓ P₁) = r - 2 ∧
      (∀ j, wM (Sum.inr j) ∉ P₀) ∧
      (∀ j, wM (Sum.inl j) ∉ P₁) := by
  classical
  have hME : M₁.E = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    rcases x with a | b
    · exact hH0_ind.subset_ground ⟨a, rfl⟩
    · exact hH1_ind.subset_ground ⟨b, rfl⟩
  obtain ⟨v₀, hMv₀⟩ := (Matroid.isRepresentableOver_def K M₁).mp hrep
  let S_M : Submodule K (Fin (r + 1) → K) :=
    LinearMap.ker (LinearMap.proj ⟨r, Nat.lt_succ_self r⟩)
  have hfin_SM : Module.finrank K ↥S_M = r := finrank_ker_proj_last r
  let W₁ : Submodule K (M₁.E →₀ K) := span K (v₀ '' M₁.E)
  have _ : Module.Finite K ↥W₁ := Module.Finite.span_of_finite K (M₁.ground_finite.image v₀)
  have hfin_W1 : Module.finrank K ↥W₁ = r := by
    have hrk := Matroid.vectorMatroid_rank_eq_finrank K v₀ M₁.E
    rw [← hMv₀, hrank] at hrk
    exact hrk.symm
  let bW : Module.Basis (Fin r) K ↥W₁ := Module.finBasisOfFinrankEq K ↥W₁ hfin_W1
  let bS : Module.Basis (Fin r) K ↥S_M := Module.finBasisOfFinrankEq K ↥S_M hfin_SM
  let eWS : ↥W₁ ≃ₗ[K] ↥S_M := bW.equiv bS (Equiv.refl (Fin r))
  let wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K) := fun x ↦
    (eWS ⟨v₀ x, subset_span ⟨x, hME ▸ Set.mem_univ x, rfl⟩⟩).1
  have hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ := by
    refine Matroid.ext_indep hME fun I hIE ↦ ?_
    have hMv' : M₁.Indep I ↔ (Matroid.vectorMatroid K v₀ M₁.E).Indep I :=
      iff_of_eq (congrArg (fun N : Matroid _ ↦ N.Indep I) hMv₀)
    rw [hMv', Matroid.vectorMatroid_indep_iff_linearIndepOn,
      Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE, and_iff_right (hME ▸ hIE)]
    change LinearIndependent K (fun x : I ↦ v₀ x.1) ↔
      LinearIndependent K (fun x : I ↦ wM x.1)
    let f : ↥W₁ →ₗ[K] (Fin (r + 1) → K) := S_M.subtype.comp eWS.toLinearMap
    let g : ↥W₁ →ₗ[K] (M₁.E →₀ K) := W₁.subtype
    have hkerf : LinearMap.ker f = ⊥ :=
      LinearMap.ker_eq_bot.mpr (S_M.subtype_injective.comp eWS.injective)
    have hcompW : (fun x : I ↦ wM x.1) =
        f ∘ fun x : I ↦ ⟨v₀ x.1, subset_span ⟨x.1, hME ▸ Set.mem_univ x.1, rfl⟩⟩ := rfl
    have hcompV : (fun x : I ↦ v₀ x.1) =
        g ∘ fun x : I ↦ ⟨v₀ x.1, subset_span ⟨x.1, hME ▸ Set.mem_univ x.1, rfl⟩⟩ := rfl
    rw [hcompV, hcompW, LinearMap.linearIndependent_iff g W₁.ker_subtype,
      LinearMap.linearIndependent_iff f hkerf]
  let P₀ : Submodule K (Fin (r + 1) → K) := span K (wM '' Set.range Sum.inl)
  let P₁ : Submodule K (Fin (r + 1) → K) := span K (wM '' Set.range Sum.inr)
  have hwM_mem : Set.range wM ⊆ S_M := by
    rintro _ ⟨x, rfl⟩
    exact (eWS ⟨v₀ x, subset_span ⟨x, hME ▸ Set.mem_univ x, rfl⟩⟩).2
  have hspan_SM : span K (Set.range wM) = S_M := by
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr hwM_mem) ?_
    have hrk := Matroid.vectorMatroid_rank_eq_finrank K wM Set.univ
    rw [Set.image_univ, ← hMwM, hrank] at hrk
    exact hrk.symm.trans hfin_SM.symm
  have hfin_P0 : Module.finrank K ↥P₀ = r - 1 := by
    have hrk : M₁.rk (Set.range Sum.inl) = r - 1 := by
      rw [hH0_ind.rk_eq_ncard, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    have hvrk : M₁.rk (Set.range Sum.inl) = Module.finrank K ↥P₀ := by
      rw [hMwM, Matroid.vectorMatroid_rk_eq_finrank, Set.inter_univ]
    omega
  have hfin_P1 : Module.finrank K ↥P₁ = r - 1 := by
    have hrk : M₁.rk (Set.range Sum.inr) = r - 1 := by
      rw [hH1_ind.rk_eq_ncard, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    have hvrk : M₁.rk (Set.range Sum.inr) = Module.finrank K ↥P₁ := by
      rw [hMwM, Matroid.vectorMatroid_rk_eq_finrank, Set.inter_univ]
    omega
  have hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀ := fun j hmem ↦ by
    have hcl : Sum.inr j ∈ M₁.closure (Set.range Sum.inl) := by
      rw [hMwM, Matroid.mem_vectorMatroid_closure_iff]
      exact ⟨Set.mem_univ _, by simpa [P₀] using hmem⟩
    rw [hH0_hyp.isFlat.closure] at hcl
    rcases hcl with ⟨a, ha⟩; cases ha
  have hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁ := fun j hmem ↦ by
    have hcl : Sum.inl j ∈ M₁.closure (Set.range Sum.inr) := by
      rw [hMwM, Matroid.mem_vectorMatroid_closure_iff]
      exact ⟨Set.mem_univ _, by simpa [P₁] using hmem⟩
    rw [hH1_hyp.isFlat.closure] at hcl
    rcases hcl with ⟨b, hb⟩; cases hb
  have hP0_le : P₀ ≤ S_M := span_le.mpr (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact hwM_mem ⟨Sum.inl a, rfl⟩)
  have hP1_le : P₁ ≤ S_M := span_le.mpr (by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩; exact hwM_mem ⟨Sum.inr b, rfl⟩)
  have hP0_lt : P₀ < P₀ ⊔ P₁ := lt_of_le_of_ne le_sup_left fun heq ↦ by
    have hsub : P₁ ≤ P₀ := heq.symm ▸ le_sup_right
    exact hP0_not ⟨0, by omega⟩ (hsub (subset_span ⟨Sum.inr ⟨0, by omega⟩, ⟨_, rfl⟩, rfl⟩))
  have hsup_eq : P₀ ⊔ P₁ = S_M := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hP0_le hP1_le) ?_
    have hlt := Submodule.finrank_lt_finrank_of_lt hP0_lt
    have hle := Submodule.finrank_mono (sup_le hP0_le hP1_le)
    rw [hfin_P0] at hlt; rw [hfin_SM] at hle; omega
  have hfin_inf : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₀ P₁
    rw [hsup_eq, hfin_SM, hfin_P0, hfin_P1] at hsum; omega
  exact ⟨S_M, P₀, P₁, wM, hMwM, hwM_mem, hfin_SM, hspan_SM, rfl, rfl, hP0_le, hP1_le,
    hfin_P0, hfin_P1, hsup_eq, hfin_inf, hP0_not, hP1_not⟩

/-- No-hybrid lemma: any subset `J` of size `≤ r - 1` spanning `P₀ ⊓ P₁` must
equal one of the two hyperplanes `Set.range Sum.inl` or `Set.range Sum.inr`. -/
theorem no_hybrid_span_inter {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {r : ℕ} (hr : 5 ≤ r)
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V}
    {P₀ P₁ : Submodule K V} (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {J : Set (Fin (r - 1) ⊕ Fin (r - 1))} (hJ_card : J.ncard ≤ r - 1)
    (hQ_le : P₀ ⊓ P₁ ≤ span K (wM '' J)) :
    J = Set.range Sum.inl ∨ J = Set.range Sum.inr := by
  classical
  let Q := P₀ ⊓ P₁
  let A := J ∩ Set.range Sum.inl
  let B := J ∩ Set.range Sum.inr
  have hQ_not_0 : ∀ a ∈ Set.range Sum.inl, wM a ∉ Q := by
    rintro _ ⟨a, rfl⟩ h; exact hP1_not a h.2
  have hQ_not_1 : ∀ b ∈ Set.range Sum.inr, wM b ∉ Q := by
    rintro _ ⟨b, rfl⟩ h; exact hP0_not b h.1
  by_cases hA : A = ∅
  · have hJ_sub : J ⊆ Set.range Sum.inr := fun x hx ↦ by
      rcases x with a | b
      · have : Sum.inl a ∈ A := ⟨hx, a, rfl⟩
        rw [hA] at this; cases this
      · exact ⟨b, rfl⟩
    have hW_le : span K (wM '' J) ≤ P₁ := hP1 ▸ span_mono (Set.image_mono hJ_sub)
    have hlt : Q < span K (wM '' J) := lt_of_le_of_ne hQ_le fun heq ↦ by
      have hne : J.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hbot : Q = ⊥ := by rw [heq, hemp]; simp
        have hfr := congrArg (fun S : Submodule K V ↦ Module.finrank K ↥S) hbot
        rw [hfin_Q, finrank_bot] at hfr; omega
      obtain ⟨x, hx⟩ := hne
      exact hQ_not_1 x (hJ_sub hx) (heq ▸ subset_span ⟨x, hx, rfl⟩)
    have hfr_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hfr_le := Submodule.finrank_mono hW_le
    have hfr_card : Module.finrank K ↥(span K (wM '' J)) ≤ J.ncard :=
      (finrank_span_le_ncard _ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite J))
    rw [hfin_Q] at hfr_lt; rw [hfin_P1] at hfr_le
    refine Or.inr (Set.eq_of_subset_of_ncard_le hJ_sub ?_ (Set.toFinite _))
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]; omega
  · by_cases hB : B = ∅
    · have hJ_sub : J ⊆ Set.range Sum.inl := fun x hx ↦ by
        rcases x with a | b
        · exact ⟨a, rfl⟩
        · have : Sum.inr b ∈ B := ⟨hx, b, rfl⟩
          rw [hB] at this; cases this
      have hW_le : span K (wM '' J) ≤ P₀ := hP0 ▸ span_mono (Set.image_mono hJ_sub)
      have hlt : Q < span K (wM '' J) := lt_of_le_of_ne hQ_le fun heq ↦ by
        have hne : J.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hbot : Q = ⊥ := by rw [heq, hemp]; simp
          have hfr := congrArg (fun S : Submodule K V ↦ Module.finrank K ↥S) hbot
          rw [hfin_Q, finrank_bot] at hfr; omega
        obtain ⟨x, hx⟩ := hne
        exact hQ_not_0 x (hJ_sub hx) (heq ▸ subset_span ⟨x, hx, rfl⟩)
      have hfr_lt := Submodule.finrank_lt_finrank_of_lt hlt
      have hfr_le := Submodule.finrank_mono hW_le
      have hfr_card : Module.finrank K ↥(span K (wM '' J)) ≤ J.ncard :=
        (finrank_span_le_ncard _ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite J))
      rw [hfin_Q] at hfr_lt; rw [hfin_P0] at hfr_le
      refine Or.inl (Set.eq_of_subset_of_ncard_le hJ_sub ?_ (Set.toFinite _))
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]; omega
    · obtain ⟨a, haJ, a', rfl⟩ := Set.nonempty_iff_ne_empty.mpr hA
      obtain ⟨b, hbJ, b', rfl⟩ := Set.nonempty_iff_ne_empty.mpr hB
      let W := span K (wM '' J)
      let f : ↥W →ₗ[K] (V ⧸ Q) := Q.mkQ.comp W.subtype
      have hli2 : LinearIndependent K ![f ⟨wM (Sum.inl a'), subset_span ⟨_, haJ, rfl⟩⟩,
          f ⟨wM (Sum.inr b'), subset_span ⟨_, hbJ, rfl⟩⟩] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hsumQ : c 0 • wM (Sum.inl a') + c 1 • wM (Sum.inr b') ∈ Q := by
          rw [← Submodule.ker_mkQ Q, LinearMap.mem_ker]
          have h1 : f (c 0 • ⟨wM (Sum.inl a'), subset_span ⟨_, haJ, rfl⟩⟩ +
              c 1 • ⟨wM (Sum.inr b'), subset_span ⟨_, hbJ, rfl⟩⟩) = 0 := by
            rw [map_add, map_smul, map_smul]
            simpa [Fin.sum_univ_two] using hc
          exact h1
        have hc1 : c 1 = 0 := by_contra fun hc1_ne ↦ by
          have haP0 : wM (Sum.inl a') ∈ P₀ := hP0 ▸ subset_span ⟨_, ⟨a', rfl⟩, rfl⟩
          have hmem : c 1 • wM (Sum.inr b') ∈ P₀ := by
            have := P₀.sub_mem hsumQ.1 (P₀.smul_mem (c 0) haP0)
            simpa using this
          have hbP0 : wM (Sum.inr b') ∈ P₀ := by
            simpa [smul_smul, inv_mul_cancel₀ hc1_ne] using P₀.smul_mem (c 1)⁻¹ hmem
          exact hP0_not b' hbP0
        have hc0 : c 0 = 0 := by_contra fun hc0_ne ↦ by
          rw [hc1, zero_smul, add_zero] at hsumQ
          have haP1 : wM (Sum.inl a') ∈ P₁ := by
            simpa [smul_smul, inv_mul_cancel₀ hc0_ne] using P₁.smul_mem (c 0)⁻¹ hsumQ.2
          exact hP1_not a' haP1
        fin_cases i <;> [exact hc0; exact hc1]
      have h2_le : 2 ≤ Module.finrank K (LinearMap.range f) := by
        let v₀ : ↥W := ⟨wM (Sum.inl a'), subset_span ⟨_, haJ, rfl⟩⟩
        let v₁ : ↥W := ⟨wM (Sum.inr b'), subset_span ⟨_, hbJ, rfl⟩⟩
        have hle := Submodule.finrank_mono (span_le.mpr (Set.range_subset_iff.mpr fun i : Fin 2 ↦
          LinearMap.mem_range_self f (![v₀, v₁] i)))
        have hli2' : LinearIndependent K (fun i : Fin 2 ↦ f (![v₀, v₁] i)) := by
          convert hli2 using 1; funext i; fin_cases i <;> rfl
        rwa [finrank_span_eq_card hli2', Fintype.card_fin] at hle
      have hker_eq : LinearMap.ker f = Q.comap W.subtype := by
        rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      have hker_fin : Module.finrank K ↥(LinearMap.ker f) = r - 2 := by
        have hmap : (Q.comap W.subtype).map W.subtype = Q := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype]
          exact inf_of_le_right hQ_le
        have hinj : Function.Injective (W.subtype.domRestrict (Q.comap W.subtype)) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext h)
        rw [hker_eq, (LinearEquiv.ofInjective _ hinj).finrank_eq,
          LinearMap.range_domRestrict, hmap, hfin_Q]
      have hsum := LinearMap.finrank_range_add_finrank_ker f
      have hW_le : Module.finrank K ↥W ≤ J.ncard :=
        (finrank_span_le_ncard _ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite J))
      omega

end EmbedAndNoHybrid

/-! ### Main Chapter 7 Construction (`final2.tex:1949-2017`) -/

section MainConstruction

/-- For a linearly independent family `f : ι → V`, `f x ∈ span K (f '' s)` iff `x ∈ s`. -/
theorem mem_span_image_iff_of_linearIndependent {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : ι → V} (hf : LinearIndependent K f) {s : Set ι} {x : ι} :
    f x ∈ span K (f '' s) ↔ x ∈ s := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_span ⟨x, hx, rfl⟩⟩
  rw [Finsupp.mem_span_image_iff_linearCombination] at hx
  rcases hx with ⟨c, hc_supp, hc_eq⟩
  have hsingle : Finsupp.linearCombination K f (Finsupp.single x (1 : K)) =
      Finsupp.linearCombination K f c := by
    rw [Finsupp.linearCombination_single, one_smul, hc_eq]
  have hce : c = Finsupp.single x (1 : K) := (hf hsingle).symm
  have hmem : x ∈ c.support := by
    rw [hce, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  exact hc_supp hmem

/-- For a linearly independent family `f : ι → V`, `span K (f '' s) ≤ span K (f '' t)` iff
`s ⊆ t`. -/
theorem span_image_le_iff_of_linearIndependent {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : ι → V} (hf : LinearIndependent K f) {s t : Set ι} :
    span K (f '' s) ≤ span K (f '' t) ↔ s ⊆ t := by
  refine ⟨fun hle x hx ↦ ?_, fun hsub ↦ span_mono (Set.image_mono hsub)⟩
  exact (mem_span_image_iff_of_linearIndependent hf).mp
    (hle (subset_span ⟨x, hx, rfl⟩))

/-- For a linearly independent family `f : ι → V`,
`span K (f '' s) ⊓ span K (f '' t) = span K (f '' (s ∩ t))`. -/
theorem span_image_inter_of_linearIndependent {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : ι → V} (hf : LinearIndependent K f) (s t : Set ι) :
    span K (f '' s) ⊓ span K (f '' t) = span K (f '' (s ∩ t)) := by
  refine le_antisymm ?_ (le_inf (span_mono (Set.image_mono Set.inter_subset_left))
    (span_mono (Set.image_mono Set.inter_subset_right)))
  intro v hv
  obtain ⟨hvs, hvt⟩ := Submodule.mem_inf.mp hv
  rw [Finsupp.mem_span_image_iff_linearCombination] at hvs hvt ⊢
  rcases hvs with ⟨cs, hcs, rfl⟩
  rcases hvt with ⟨ct, hct, hct_eq⟩
  have heq : cs = ct := hf hct_eq.symm
  refine ⟨cs, fun x hx ↦ ⟨hcs hx, hct (heq ▸ hx)⟩, rfl⟩

private lemma free_avoid_compl {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {r : ℕ} (hr : 3 ≤ r) {P : Submodule K V}
    (hfinP : Module.finrank K ↥P = r - 1)
    {F : Set V} {x : V} (hx : IsFreeIn P F x) {b_mid : Fin (r - 2) → V}
    (hb_sub : Set.range b_mid ⊆ F) {v : V} (hvF : v ∈ F) (m : Fin (r - 2))
    (hv_not : v ∉ span K (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))) :
    v ∉ span K (insert x (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))) := by
  intro hmem
  have hx_in := mem_span_insert_exchange hmem hv_not
  have hsub : insert v (b_mid '' ({m}ᶜ : Set (Fin (r - 2)))) ⊆ F := by
    rintro u (rfl | ⟨j, _, rfl⟩)
    · exact hvF
    · exact hb_sub ⟨j, rfl⟩
  have hle := hx.le_span_of_mem_span hsub hx_in
  have hfr := Submodule.finrank_mono hle
  have hcard : Module.finrank K ↥(span K (insert v (b_mid '' ({m}ᶜ : Set (Fin (r - 2)))))) ≤
      (insert v (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))).ncard :=
    finrank_span_le_ncard _ (Set.toFinite _)
  have hnc : (insert v (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))).ncard ≤ r - 2 := by
    have h1 := Set.ncard_insert_le v (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))
    have h2 := Set.ncard_image_le (f := b_mid) (Set.toFinite ({m}ᶜ : Set (Fin (r - 2))))
    have h3 : ({m}ᶜ : Set (Fin (r - 2))).ncard + ({m} : Set (Fin (r - 2))).ncard = r - 2 := by
      rw [Set.ncard_compl_add_ncard, Nat.card_fin]
    rw [Set.ncard_singleton] at h3; omega
  rw [hfinP] at hfr; omega

/-- Cyclic successor on `Fin n` (`k ↦ (k + 1) mod n`) without requiring `[NeZero n]`. -/
def ch7Next {n : ℕ} (k : Fin n) : Fin n := ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩

/-- Value formula for `ch7Next`. -/
theorem ch7Next_val {n : ℕ} (k : Fin n) : (ch7Next k).1 = (k.1 + 1) % n := by
  unfold ch7Next; rfl

/-- Index set corresponding to `(X ∪ {x₀, …, x_{n-1}}) \ {x_k, x_{k+1}}`. -/
def ch7ComplPair (n r : ℕ) (k : Fin n) : Set (Fin n ⊕ Fin (r - n + 1)) :=
  {Sum.inl k, Sum.inl (ch7Next k)}ᶜ

/-- Definitional formula for `ch7ComplPair`. -/
theorem ch7ComplPair_def (n r : ℕ) (k : Fin n) :
    ch7ComplPair n r k = {Sum.inl k, Sum.inl (ch7Next k)}ᶜ := by
  unfold ch7ComplPair; rfl

/-- Membership characterization for `ch7ComplPair`. -/
@[simp] theorem mem_ch7ComplPair_iff {n r : ℕ} {k : Fin n}
    {x : Fin n ⊕ Fin (r - n + 1)} :
    x ∈ ch7ComplPair n r k ↔ x ≠ Sum.inl k ∧ x ≠ Sum.inl (ch7Next k) := by
  simp [ch7ComplPair]

/-- `ch7Next` is strictly distinct from `k` when `2 ≤ n`. -/
theorem ch7Next_ne {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : ch7Next k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [ch7Next] at hv
  by_cases hlast : k.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have hk : k.1 + 1 = n := by have := k.2; omega
    rw [hk, Nat.mod_self] at hv; omega

private lemma ch7Next_next_ne {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : ch7Next (ch7Next k) ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [ch7Next] at hv
  have hk2 : k.1 + 2 < n ∨ k.1 + 2 = n ∨ k.1 + 1 = n := by have := k.2; omega
  rcases hk2 with hlt | heq2 | heq1
  · have hm1 : (k.1 + 1) % n = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.mod_eq_of_lt (by omega : k.1 + 1 + 1 < n)] at hv; omega
  · have hm1 : (k.1 + 1) % n = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, show k.1 + 1 + 1 = n by omega, Nat.mod_self] at hv; omega
  · rw [heq1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Cardinality of `ch7ComplPair n r k` is `r - 1` when `2 ≤ n ≤ r`. -/
theorem ch7ComplPair_ncard {n r : ℕ} (hn : 2 ≤ n) (hnr : n ≤ r) (k : Fin n) :
    (ch7ComplPair n r k).ncard = r - 1 := by
  have hadd := Set.ncard_compl_add_ncard ({Sum.inl k, Sum.inl (ch7Next k)} :
    Set (Fin n ⊕ Fin (r - n + 1)))
  have hne : (Sum.inl k : Fin n ⊕ Fin (r - n + 1)) ≠ Sum.inl (ch7Next k) := fun h ↦
    ch7Next_ne hn k (Sum.inl.inj h).symm
  rw [Set.ncard_pair hne, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hadd
  change (ch7ComplPair n r k).ncard + 2 = n + (r - n + 1) at hadd
  omega

/-- `Set.range Sum.inr` is contained in every `ch7ComplPair n r k`. -/
theorem range_inr_subset_ch7ComplPair (n r : ℕ) (k : Fin n) :
    Set.range Sum.inr ⊆ ch7ComplPair n r k := by
  rintro _ ⟨t, rfl⟩ (h | h) <;> cases h

/-- For non-consecutive indices `j ≠ k`, `ch7Next j ≠ k`, and `ch7Next k ≠ j`,
`ch7ComplPair n r j ∪ ch7ComplPair n r k = Set.univ`. -/
theorem ch7ComplPair_union_eq_univ {n r : ℕ} {j k : Fin n}
    (hjk : j ≠ k) (hjnk : ch7Next j ≠ k) (hknj : ch7Next k ≠ j) :
    ch7ComplPair n r j ∪ ch7ComplPair n r k = Set.univ := by
  ext x
  simp only [ch7ComplPair, Set.mem_union, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_contra h
  push Not at h
  rcases h with ⟨hj, hk⟩
  rcases hj with rfl | rfl <;> rcases hk with hk1 | hk2
  · exact hjk (Sum.inl.inj hk1)
  · exact hknj (Sum.inl.inj hk2).symm
  · exact hjnk (Sum.inl.inj hk1)
  · have hmod := congrArg Fin.val (Sum.inl.inj hk2)
    dsimp [ch7Next] at hmod
    have h1 : j.1 + 1 < n ∨ j.1 + 1 = n := by have := j.2; omega
    have h2 : k.1 + 1 < n ∨ k.1 + 1 = n := by have := k.2; omega
    rcases h1 with hjlt | hjeq <;> rcases h2 with hklt | hkeq
    · rw [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hklt] at hmod
      exact hjk (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt hjlt, hkeq, Nat.mod_self] at hmod; omega
    · rw [hjeq, Nat.mod_self, Nat.mod_eq_of_lt hklt] at hmod; omega
    · rw [hjeq, hkeq] at hmod; exact hjk (Fin.ext (by omega))

/-- For consecutive indices `k = ch7Next j` (`3 ≤ n ≤ r`),
`(ch7ComplPair n r j ∪ ch7ComplPair n r k).ncard = r`. -/
theorem ch7ComplPair_union_ncard_consec {n r : ℕ} (hn : 3 ≤ n) (hnr : n ≤ r)
    {j k : Fin n} (hcon : k = ch7Next j ∨ j = ch7Next k) :
    (ch7ComplPair n r j ∪ ch7ComplPair n r k).ncard = r := by
  have hinter_ncard : ({Sum.inl j, Sum.inl (ch7Next j)} ∩
      {Sum.inl k, Sum.inl (ch7Next k)} : Set (Fin n ⊕ Fin (r - n + 1))).ncard = 1 := by
    have pair_inter : ∀ u : Fin n, ({Sum.inl u, Sum.inl (ch7Next u)} :
        Set (Fin n ⊕ Fin (r - n + 1))) ∩
        {Sum.inl (ch7Next u), Sum.inl (ch7Next (ch7Next u))} = {Sum.inl (ch7Next u)} := by
      intro u
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h1 | h2⟩
        · exact absurd (Sum.inl.inj h1).symm (ch7Next_ne (by omega) u)
        · exact absurd (Sum.inl.inj h2).symm (ch7Next_next_ne hn u)
        · exact h1
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    rcases hcon with rfl | rfl
    · rw [pair_inter j, Set.ncard_singleton]
    · rw [Set.inter_comm, pair_inter k, Set.ncard_singleton]
  have hcompl : ch7ComplPair n r j ∪ ch7ComplPair n r k =
      ({Sum.inl j, Sum.inl (ch7Next j)} ∩ {Sum.inl k, Sum.inl (ch7Next k)})ᶜ := by
    rw [ch7ComplPair, ch7ComplPair, ← Set.compl_inter]
  have hadd := Set.ncard_compl_add_ncard
    ({Sum.inl j, Sum.inl (ch7Next j)} ∩ {Sum.inl k, Sum.inl (ch7Next k)} :
      Set (Fin n ⊕ Fin (r - n + 1)))
  rw [← hcompl, hinter_ncard, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hadd
  omega

/-- Existence of a guide basis `G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K)` compatible with
the embedded hyperplanes `P₀, P₁` and free placement in `P₀ ⊓ P₁`. -/
theorem guide_basis_props {K : Type*} [Field K] [Infinite K] {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    {S_M P₀ P₁ : Submodule K (Fin (r + 1) → K)}
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K)}
    (hfin_SM : Module.finrank K ↥S_M = r) (hspan_SM : span K (Set.range wM) = S_M)
    (hP0 : P₀ = span K (wM '' Set.range Sum.inl)) (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hP0_le : P₀ ≤ S_M) (hP1_le : P₁ ≤ S_M)
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁) :
    ∃ G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K),
      LinearIndependent K G ∧
      span K (Set.range G) = ⊤ ∧
      span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = P₀ ∧
      span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) = P₁ ∧
      (∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
        wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k)) ∧
      (∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
        wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k)) ∧
      (∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
        (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
        (G (Sum.inr b))) := by
  let V := Fin (r + 1) → K
  have hr : 5 ≤ r := le_trans hn hnr
  have hfinV : Module.finrank K V = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨x₀, hx₀⟩ := exists_isFreeIn (⊤ : Submodule K V) (Set.finite_range wM)
  have hx₀_not_SM : x₀ ∉ S_M := fun hmem ↦ by
    have hle : (⊤ : Submodule K V) ≤ S_M := by
      rw [← hspan_SM]
      exact hx₀.le_span_of_mem_span Subset.rfl (hspan_SM.symm ▸ hmem)
    have hfr := Submodule.finrank_mono hle
    rw [finrank_top, hfinV, hfin_SM] at hfr; omega
  have hF0_fin : (insert x₀ (Set.range wM)).Finite := (Set.finite_range wM).insert x₀
  obtain ⟨b_mid, hb_mid⟩ := exists_free_seq hF0_fin (r - 2) (fun _ ↦ P₀ ⊓ P₁)
  have hb_mid_li : LinearIndependent K b_mid := by
    refine linearIndependent_iff_finset_linearIndependent.mpr fun s ↦ ?_
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases hs : s = ∅
      · subst hs; simp
      · obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image s (fun j ↦ j.1)
          (Finset.nonempty_iff_ne_empty.mpr hs)
        have hli_sub := ih (s.erase j_max) (Finset.erase_ssubset hj_mem)
        have hprev_sub : b_mid '' (s.erase j_max : Set (Fin (r - 2))) ⊆
            insert x₀ (Set.range wM) ∪ b_mid '' {i : Fin (r - 2) | i < j_max} := by
          rintro _ ⟨i, hi, rfl⟩
          have hi_s := (Finset.mem_erase.mp hi).2
          have hi_ne := (Finset.mem_erase.mp hi).1
          have hi_lt : i < j_max := lt_of_le_of_ne (hj_max i hi_s) fun h ↦ hi_ne h
          exact Or.inr ⟨i, hi_lt, rfl⟩
        have hnot_mem : b_mid j_max ∉ span K (b_mid '' (s.erase j_max : Set (Fin (r - 2)))) := by
          intro hmem
          have hle := (hb_mid j_max).le_span_of_mem_span hprev_sub hmem
          have hfr := Submodule.finrank_mono hle
          have hcard : Module.finrank K ↥(span K (b_mid '' (s.erase j_max : Set (Fin (r - 2))))) ≤
              (s.erase j_max).card :=
            (finrank_span_le_ncard _ (Set.toFinite _)).trans <|
              (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])
          have hlt : (s.erase j_max).card < r - 2 := by
            have hle1 := Finset.card_le_univ s
            rw [Fintype.card_fin] at hle1
            have hcr := Finset.card_erase_lt_of_mem hj_mem
            omega
          rw [hfin_Q] at hfr; omega
        have heq : (s : Set (Fin (r - 2))) = insert j_max (s.erase j_max : Set _) := by
          rw [← Finset.coe_insert, Finset.insert_erase hj_mem]
        change LinearIndepOn K b_mid (s : Set (Fin (r - 2)))
        rw [heq, linearIndepOn_insert (Finset.notMem_erase j_max s)]
        exact ⟨hli_sub, hnot_mem⟩
  have hb_mid_span : span K (Set.range b_mid) = P₀ ⊓ P₁ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (hb_mid j).mem)) ?_
    rw [finrank_span_eq_card hb_mid_li, Fintype.card_fin, hfin_Q]
  let F_mid : Set V := insert x₀ (Set.range wM) ∪ Set.range b_mid
  have hFmid_fin : F_mid.Finite := hF0_fin.union (Set.finite_range b_mid)
  obtain ⟨x_last, hx_last⟩ := exists_isFreeIn P₀ hFmid_fin
  obtain ⟨x_one, hx_one⟩ := exists_isFreeIn P₁ (hFmid_fin.insert x_last)
  have hx_last_not_Q : x_last ∉ P₀ ⊓ P₁ := fun hmem ↦ by
    have hle := hx_last.le_span_of_mem_span (A := Set.range b_mid)
      (fun _ hv ↦ Or.inr hv) (hb_mid_span.symm ▸ hmem)
    rw [hb_mid_span] at hle
    have hfr := Submodule.finrank_mono hle
    rw [hfin_P0, hfin_Q] at hfr; omega
  have hx_one_not_Q : x_one ∉ P₀ ⊓ P₁ := fun hmem ↦ by
    have hle := (hx_one.mono (Set.subset_insert x_last F_mid)).le_span_of_mem_span
      (A := Set.range b_mid) (fun _ hv ↦ Or.inr hv) (hb_mid_span.symm ▸ hmem)
    rw [hb_mid_span] at hle
    have hfr := Submodule.finrank_mono hle
    rw [hfin_P1, hfin_Q] at hfr; omega
  have hx_one_not_P0 : x_one ∉ P₀ := fun h ↦ hx_one_not_Q ⟨h, hx_one.mem⟩
  have hx_last_avoid : ∀ (a : Fin (r - 1)) (m : Fin (r - 2)),
      wM (Sum.inl a) ∉ span K (insert x_last (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))) :=
    fun a m ↦ free_avoid_compl (by omega) hfin_P0 hx_last (fun _ h ↦ Or.inr h)
      (Or.inl (Or.inr ⟨Sum.inl a, rfl⟩)) m fun hm ↦ by
      have hm' := span_mono (Set.image_mono (Set.subset_univ _)) hm
      rw [Set.image_univ, hb_mid_span] at hm'
      exact hP1_not a hm'.2
  have hx_one_avoid : ∀ (b : Fin (r - 1)) (m : Fin (r - 2)),
      wM (Sum.inr b) ∉ span K (insert x_one (b_mid '' ({m}ᶜ : Set (Fin (r - 2))))) :=
    fun b m ↦ free_avoid_compl (by omega) hfin_P1 hx_one
      (fun _ h ↦ Or.inr (Or.inr h)) (Or.inr (Or.inl (Or.inr ⟨Sum.inr b, rfl⟩))) m fun hm ↦ by
      have hm' := span_mono (Set.image_mono (Set.subset_univ _)) hm
      rw [Set.image_univ, hb_mid_span] at hm'
      exact hP0_not b hm'.1
  let G : Fin n ⊕ Fin (r - n + 1) → V := fun
    | Sum.inl k =>
      if hk0 : k.1 = 0 then x₀
      else if hk1 : k.1 = 1 then x_one
      else if hklast : k.1 = n - 1 then x_last
      else b_mid ⟨(r - n + 1) + (k.1 - 2), by omega⟩
    | Sum.inr t => b_mid ⟨t.1, by omega⟩
  let toIdx : Fin 3 ⊕ Fin (r - 2) → Fin n ⊕ Fin (r - n + 1) := fun
    | Sum.inl 0 => Sum.inl ⟨0, by omega⟩
    | Sum.inl 1 => Sum.inl ⟨1, by omega⟩
    | Sum.inl 2 => Sum.inl ⟨n - 1, by omega⟩
    | Sum.inr m =>
      if hm : m.1 < r - n + 1 then Sum.inr ⟨m.1, hm⟩
      else Sum.inl ⟨2 + (m.1 - (r - n + 1)), by omega⟩
  have htoIdx_inj : Injective toIdx := by
    rintro (a | a) (b | b) h
    · fin_cases a <;> fin_cases b <;>
        simp [toIdx, Fin.ext_iff] at h <;> first | rfl | omega
    · fin_cases a <;> dsimp [toIdx] at h <;> split_ifs at h with hb <;>
        first | cases h | (simp [Fin.ext_iff] at h; omega)
    · fin_cases b <;> dsimp [toIdx] at h <;> split_ifs at h with ha <;>
        first | cases h | (simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
    · dsimp [toIdx] at h
      split_ifs at h <;> first
        | cases h
        | (simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h
           exact congrArg Sum.inr (Fin.ext (by omega)))
  have hG_toIdx : ∀ u : Fin 3 ⊕ Fin (r - 2), G (toIdx u) =
      Sum.elim ![x₀, x_one, x_last] b_mid u := by
    rintro (a | m)
    · fin_cases a
      · simp [toIdx, G]
      · simp [toIdx, G]
      · have hne0 : n - 1 ≠ 0 := by omega
        have hne1 : n - 1 ≠ 1 := by omega
        simp [toIdx, G, hne0, hne1]
    · dsimp [toIdx]; split_ifs with hm
      · simp [G]
      · dsimp [G]; split_ifs <;> first | omega | exact congrArg b_mid (Fin.ext (by dsimp; omega))
  have hbase_li : LinearIndependent K (Sum.elim ![x₀, x_one, x_last] b_mid) := by
    let s : Set (Fin 3 ⊕ Fin (r - 2)) := Set.range Sum.inr
    have hli0 : LinearIndepOn K (Sum.elim ![x₀, x_one, x_last] b_mid) s := by
      let heqv : Fin (r - 2) ≃ s :=
        Equiv.ofInjective (Sum.inr : Fin (r - 2) → Fin 3 ⊕ Fin (r - 2)) Sum.inr_injective
      change LinearIndependent K ((Sum.elim ![x₀, x_one, x_last] b_mid) ∘ Subtype.val)
      have hcomp : (Sum.elim ![x₀, x_one, x_last] b_mid) ∘ (Subtype.val : s → _) =
          b_mid ∘ heqv.symm := funext fun ⟨_, j, rfl⟩ ↦ by
        have hs : (⟨Sum.inr j, j, rfl⟩ : s) = heqv j := rfl
        rw [hs]
        change b_mid j = b_mid (heqv.symm (heqv j))
        rw [heqv.symm_apply_apply]
      rw [hcomp]
      exact hb_mid_li.comp heqv.symm heqv.symm.injective
    have hspan_s : span K ((Sum.elim ![x₀, x_one, x_last] b_mid) '' s) = P₀ ⊓ P₁ := by
      have : (Sum.elim ![x₀, x_one, x_last] b_mid) '' s = Set.range b_mid := by
        ext v; simp [s]
      rw [this, hb_mid_span]
    let s1 := insert (Sum.inl (2 : Fin 3)) s
    have hli1 : LinearIndepOn K (Sum.elim ![x₀, x_one, x_last] b_mid) s1 := by
      rw [linearIndepOn_insert (by rintro ⟨j, h⟩; cases h)]
      exact ⟨hli0, by simpa [hspan_s] using hx_last_not_Q⟩
    have hspan_s1 : span K ((Sum.elim ![x₀, x_one, x_last] b_mid) '' s1) = P₀ := by
      refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_
      · rintro _ ⟨u, rfl | hu, rfl⟩
        · exact hx_last.mem
        · exact ((hspan_s ▸ subset_span ⟨u, hu, rfl⟩) : _ ∈ P₀ ⊓ P₁).1
      · have heq_img : (Sum.elim ![x₀, x_one, x_last] b_mid) '' s1 =
            insert x_last (Set.range b_mid) := by
          ext v; simp [s1, s]
        have hrange : (Sum.elim ![x₀, x_one, x_last] b_mid) '' s1 =
            Set.range fun x : s1 ↦ Sum.elim ![x₀, x_one, x_last] b_mid x.1 :=
          Set.image_eq_range _ s1
        have hnot_b : x_last ∉ Set.range b_mid := fun h ↦
          hx_last_not_Q (hb_mid_span ▸ subset_span h)
        have hli_set := hli1.linearIndepOn_id
        have hfr1 := finrank_span_set_eq_ncard hli_set
        rw [hrange, hfr1, ← hrange, heq_img, Set.ncard_insert_of_notMem hnot_b,
          Set.ncard_range_of_injective hb_mid_li.injective, Nat.card_fin, hfin_P0]; omega
    let s2 := insert (Sum.inl (1 : Fin 3)) s1
    have hli2 : LinearIndepOn K (Sum.elim ![x₀, x_one, x_last] b_mid) s2 := by
      rw [linearIndepOn_insert (by rintro (h | ⟨j, h⟩) <;> cases h)]
      exact ⟨hli1, by simpa [hspan_s1] using hx_one_not_P0⟩
    have hspan_s2 : span K ((Sum.elim ![x₀, x_one, x_last] b_mid) '' s2) = S_M := by
      refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_
      · rintro _ ⟨u, rfl | hu, rfl⟩
        · exact hP1_le hx_one.mem
        · exact hP0_le (hspan_s1 ▸ subset_span ⟨u, hu, rfl⟩)
      · have heq_img : (Sum.elim ![x₀, x_one, x_last] b_mid) '' s2 =
            insert x_one ((Sum.elim ![x₀, x_one, x_last] b_mid) '' s1) := by
          ext v; simp [s2]
        have hrange : (Sum.elim ![x₀, x_one, x_last] b_mid) '' s2 =
            Set.range fun x : s2 ↦ Sum.elim ![x₀, x_one, x_last] b_mid x.1 :=
          Set.image_eq_range _ s2
        have hnot_s1 : x_one ∉ Sum.elim ![x₀, x_one, x_last] b_mid '' s1 := fun h ↦
          hx_one_not_P0 (hspan_s1 ▸ subset_span h)
        have hli_s1 := hli1.linearIndepOn_id
        have hfr_s1 : Module.finrank K ↥(span K (Sum.elim ![x₀, x_one, x_last] b_mid '' s1)) =
            (Sum.elim ![x₀, x_one, x_last] b_mid '' s1).ncard := by
          have hr1 := Set.image_eq_range (Sum.elim ![x₀, x_one, x_last] b_mid) s1
          rw [hr1]; exact finrank_span_set_eq_ncard hli_s1
        have hli_set := hli2.linearIndepOn_id
        have hfr2 := finrank_span_set_eq_ncard hli_set
        rw [hrange, hfr2, ← hrange, heq_img, Set.ncard_insert_of_notMem hnot_s1,
          ← hfr_s1, hspan_s1, hfin_P0, hfin_SM]; omega
    have huniv_eq : (Set.univ : Set (Fin 3 ⊕ Fin (r - 2))) = insert (Sum.inl (0 : Fin 3)) s2 := by
      ext (a | m)
      · fin_cases a
        · exact iff_of_true trivial (Or.inl rfl)
        · exact iff_of_true trivial (Or.inr (Or.inl rfl))
        · exact iff_of_true trivial (Or.inr (Or.inr (Or.inl rfl)))
      · exact iff_of_true trivial (Or.inr (Or.inr (Or.inr ⟨m, rfl⟩)))
    have hli_univ : LinearIndepOn K (Sum.elim ![x₀, x_one, x_last] b_mid) Set.univ := by
      rw [huniv_eq, linearIndepOn_insert (by rintro (h | h | ⟨j, h⟩) <;> cases h)]
      exact ⟨hli2, by simpa [hspan_s2] using hx₀_not_SM⟩
    exact hli_univ.comp (fun x ↦ ⟨x, Set.mem_univ x⟩) fun _ _ h ↦ congrArg Subtype.val h
  have htoIdx_bij : Bijective toIdx :=
    (Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨htoIdx_inj, by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]; omega⟩
  let eIdx : Fin 3 ⊕ Fin (r - 2) ≃ Fin n ⊕ Fin (r - n + 1) := Equiv.ofBijective toIdx htoIdx_bij
  have hG_eq : G = (Sum.elim ![x₀, x_one, x_last] b_mid) ∘ eIdx.symm := by
    funext u
    have h1 := hG_toIdx (eIdx.symm u)
    change G (eIdx (eIdx.symm u)) = _ at h1
    rwa [eIdx.apply_symm_apply] at h1
  have hG_li : LinearIndependent K G := by
    rw [hG_eq]; exact hbase_li.comp eIdx.symm eIdx.symm.injective
  have hG_span : span K (Set.range G) = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_eq le_top ?_
    rw [finrank_span_eq_card hG_li, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      finrank_top, hfinV]; omega
  have hc0_eq : ch7Next (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by dsimp; omega))
  have hcLast_eq : ch7Next (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [ch7Next, show n - 1 + 1 = n by omega])
  have hG_P0 : span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = P₀ := by
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      rcases u with k | t
      · have hk0 : k.1 ≠ 0 := fun h ↦ hu (Or.inl (congrArg Sum.inl (Fin.ext h)))
        have hk1 : k.1 ≠ 1 := fun h ↦ hu (Or.inr (congrArg Sum.inl (by
          rw [hc0_eq]; exact Fin.ext h)))
        dsimp [G]; simp only [hk0, hk1, ↓reduceDIte]
        split_ifs
        · exact hx_last.mem
        · exact (hb_mid _).mem.1
      · dsimp [G]; exact (hb_mid _).mem.1
    · have hli_set := (hG_li.linearIndepOn (ch7ComplPair n r ⟨0, by omega⟩)).linearIndepOn_id
      have heq : G '' ch7ComplPair n r ⟨0, by omega⟩ =
          Set.range fun x : ch7ComplPair n r ⟨0, by omega⟩ ↦ G x.1 := Set.image_eq_range G _
      rw [heq, finrank_span_set_eq_ncard hli_set, ← heq, hfin_P0,
        Set.ncard_image_of_injective _ hG_li.injective, ch7ComplPair_ncard (by omega) hnr]
  have hG_P1 : span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) = P₁ := by
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      rcases u with k | t
      · have hkn : k.1 ≠ n - 1 := fun h ↦ hu (Or.inl (congrArg Sum.inl (Fin.ext h)))
        have hk0 : k.1 ≠ 0 := fun h ↦ hu (Or.inr (congrArg Sum.inl (by
          rw [hcLast_eq]; exact Fin.ext h)))
        dsimp [G]; simp only [hk0, hkn, ↓reduceDIte]
        split_ifs
        · exact hx_one.mem
        · exact (hb_mid _).mem.2
      · dsimp [G]; exact (hb_mid _).mem.2
    · have hli_set := (hG_li.linearIndepOn (ch7ComplPair n r ⟨n - 1, by omega⟩)).linearIndepOn_id
      have heq : G '' ch7ComplPair n r ⟨n - 1, by omega⟩ =
          Set.range fun x : ch7ComplPair n r ⟨n - 1, by omega⟩ ↦ G x.1 := Set.image_eq_range G _
      rw [heq, finrank_span_set_eq_ncard hli_set, ← heq, hfin_P1,
        Set.ncard_image_of_injective _ hG_li.injective, ch7ComplPair_ncard (by omega) hnr]
  have hm_mid : ∀ k : Fin n, k.1 ≠ 0 → k.1 ≠ n - 1 →
      ∃ m : Fin (r - 2), toIdx (Sum.inr m) ∈
        ({Sum.inl k, Sum.inl (ch7Next k)} : Set (Fin n ⊕ Fin (r - n + 1))) := by
    intro k hk0 hkn
    by_cases hk1 : k.1 = 1
    · let m : Fin (r - 2) := ⟨r - n + 1, by omega⟩
      refine ⟨m, Or.inr ?_⟩
      have hk1' : (ch7Next k).1 = 2 := by
        dsimp [ch7Next]; rw [hk1, Nat.mod_eq_of_lt (by omega)]
      simp only [toIdx, m, show ¬ r - n + 1 < r - n + 1 by omega, ↓reduceDIte,
        Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
      omega
    · let m : Fin (r - 2) := ⟨(r - n + 1) + (k.1 - 2), by omega⟩
      refine ⟨m, Or.inl ?_⟩
      simp only [toIdx, m, show ¬ (r - n + 1) + (k.1 - 2) < r - n + 1 by omega, ↓reduceDIte,
        Sum.inl.injEq, Fin.ext_iff]
      omega
  have havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k) := by
    intro a k hk0 hmem
    by_cases hkn : k.1 = n - 1
    · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hkn
      rw [hk_eq, hG_P1] at hmem
      exact hP1_not a hmem
    · obtain ⟨m, hm_in⟩ := hm_mid k hk0 hkn
      have hsub_inter : G '' (ch7ComplPair n r k ∩ ch7ComplPair n r ⟨0, by omega⟩) ⊆
          insert x_last (b_mid '' ({m}ᶜ : Set (Fin (r - 2)))) := by
        rintro _ ⟨u, ⟨hu_k, hu_01⟩, rfl⟩
        obtain ⟨u', rfl⟩ := htoIdx_bij.surjective u
        rw [hG_toIdx]
        rcases u' with i | j
        · fin_cases i
          · exact False.elim (hu_01 (Or.inl rfl))
          · exact False.elim (hu_01 (Or.inr (by dsimp [toIdx]; rw [hc0_eq]; rfl)))
          · exact Or.inl rfl
        · have hjne : j ≠ m := fun h ↦ hu_k (h ▸ hm_in)
          exact Or.inr ⟨j, hjne, rfl⟩
      have hP0_mem : wM (Sum.inl a) ∈ span K (G '' ch7ComplPair n r ⟨0, by omega⟩) := by
        rw [hG_P0, hP0]; exact subset_span ⟨_, ⟨a, rfl⟩, rfl⟩
      have hinter : wM (Sum.inl a) ∈
          span K (G '' (ch7ComplPair n r k ∩ ch7ComplPair n r ⟨0, by omega⟩)) := by
        rw [← span_image_inter_of_linearIndependent hG_li]
        exact ⟨hmem, hP0_mem⟩
      exact hx_last_avoid a m (span_mono hsub_inter hinter)
  have havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k) := by
    intro b k hkn hmem
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq, hG_P0] at hmem
      exact hP0_not b hmem
    · obtain ⟨m, hm_in⟩ := hm_mid k hk0 hkn
      have hsub_inter : G '' (ch7ComplPair n r k ∩ ch7ComplPair n r ⟨n - 1, by omega⟩) ⊆
          insert x_one (b_mid '' ({m}ᶜ : Set (Fin (r - 2)))) := by
        rintro _ ⟨u, ⟨hu_k, hu_n0⟩, rfl⟩
        obtain ⟨u', rfl⟩ := htoIdx_bij.surjective u
        rw [hG_toIdx]
        rcases u' with i | j
        · fin_cases i
          · exact False.elim (hu_n0 (Or.inr (by dsimp [toIdx]; rw [hcLast_eq]; rfl)))
          · exact Or.inl rfl
          · exact False.elim (hu_n0 (Or.inl rfl))
        · have hjne : j ≠ m := fun h ↦ hu_k (h ▸ hm_in)
          exact Or.inr ⟨j, hjne, rfl⟩
      have hP1_mem : wM (Sum.inr b) ∈ span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) := by
        rw [hG_P1, hP1]; exact subset_span ⟨_, ⟨b, rfl⟩, rfl⟩
      have hinter : wM (Sum.inr b) ∈
          span K (G '' (ch7ComplPair n r k ∩ ch7ComplPair n r ⟨n - 1, by omega⟩)) := by
        rw [← span_image_inter_of_linearIndependent hG_li]
        exact ⟨hmem, hP1_mem⟩
      exact hx_one_avoid b m (span_mono hsub_inter hinter)
  refine ⟨G, hG_li, hG_span, hG_P0, hG_P1, havoid0, havoid1, fun b ↦ ?_⟩
  have himg_eq : (fun j : Fin (r - n + 1) ↦ G (Sum.inr j)) '' {j | j < b} =
      b_mid '' {j : Fin (r - 2) | j < ⟨b.1, by omega⟩} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hjb, rfl⟩
      exact ⟨⟨j.1, by omega⟩, hjb, rfl⟩
    · rintro ⟨j, hjb, rfl⟩
      have hj_lt : j.1 < r - n + 1 := lt_trans hjb b.2
      exact ⟨⟨j.1, hj_lt⟩, hjb, rfl⟩
  have hsub_set : Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b} ⊆
      insert x₀ (Set.range wM) ∪ b_mid '' {j : Fin (r - 2) | j < ⟨b.1, by omega⟩} := by
    rw [himg_eq]
    intro v hv
    rcases hv with hv1 | hv2
    · exact Or.inl (Or.inr hv1)
    · exact Or.inr hv2
  exact (hb_mid ⟨b.1, by omega⟩).mono hsub_set

end MainConstruction

end Papers.arxiv_1401_0500
