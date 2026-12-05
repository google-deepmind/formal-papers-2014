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

public import Papers.arxiv_1401_0500.KinserClasses
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 7 & Chapter 1: Excluded Minors for Kinser Classes and the Mayhew–Newman–Whittle Theorem

This module formalizes Lemma 7.2 (`final2.tex:1937-1940`) and Mayhew–Newman–Whittle
Lemma 2.2 (`final2.tex:1950`) from Chapter 7 of Amanda Cameron's *"Kinser inequalities and related
matroids"* inside `namespace Papers.«arxiv-1401.0500»` unconditionally under standard Lean axioms:

- `exists_vector_notMem_subspaces` and `exists_nonzero_notMem_subspaces` (infinite-field subspace
  avoidance, Lemma 7.2).
- `exists_partition_two_indep_hyperplanes_hasIsoMinor` (constructive Mayhew–Newman–Whittle Lemma 2.2
  partitioning a rank-`r` extension into two disjoint independent hyperplanes).
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Chapter 7, Lemma 7.2: Subspace Avoidance Over Infinite Fields -/

section SubspaceAvoidance

/-- Lemma 7.2 (`final2.tex:1937-1940`): over an infinite field `K`, a subspace `S` not
contained in any member of a finite collection of subspaces `P i` (`i ∈ s`) contains a vector
avoiding every `P i`. -/
theorem exists_vector_notMem_subspaces {K W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup W] [Module K W] (S : Submodule K W) (s : Finset ι) (P : ι → Submodule K W)
    (hP : ∀ i ∈ s, ¬ S ≤ P i) : ∃ v ∈ S, ∀ i ∈ s, v ∉ P i :=
  Matroid.exists_notMem_biUnion_proper_subspaces S s P hP

/-- Nonzero projective-point form of Lemma 7.2: when `0 < Module.finrank K S`, the
chosen vector `v ∈ S` can additionally be taken nonzero. -/
theorem exists_nonzero_notMem_subspaces {K W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup W] [Module K W] (S : Submodule K W) (hS : 0 < Module.finrank K S)
    (s : Finset ι) (P : ι → Submodule K W) (hP : ∀ i ∈ s, ¬ S ≤ P i) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ i ∈ s, v ∉ P i := by
  classical
  let P' : Option ι → Submodule K W := fun x ↦ Option.elim x ⊥ P
  have hSbot : ¬ S ≤ ⊥ := fun h ↦ by
    have := Submodule.finrank_mono h
    rw [finrank_bot] at this
    omega
  obtain ⟨v, hvS, hv⟩ := exists_vector_notMem_subspaces S s.insertNone P' fun x hx ↦ by
    rcases x with _ | i
    · exact hSbot
    · exact hP i (Finset.mem_insertNone.mp hx i rfl)
  refine ⟨v, hvS, fun hv0 ↦ hv none (Finset.mem_insertNone.mpr (by simp))
      (hv0 ▸ Submodule.zero_mem _),
    fun i hi ↦ hv (some i) (Finset.mem_insertNone.mpr (by simpa using hi))⟩

/-- Finite-dimensional span avoidance helper: over an infinite field `K`, if `0 < finrank K S` and
every `P i` (`i ∈ s`) fails to contain `S`, there exists `v ∈ S \ {0}` outside every `P i`. -/
private lemma exists_nonzero_avoid_spans {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V]
    (S : Submodule K V) (hS : 0 < Module.finrank K S) (s : Finset ι)
    (T : ι → Set V) (hT : ∀ i ∈ s, ¬ S ≤ span K (T i)) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ i ∈ s, v ∉ span K (T i) :=
  exists_nonzero_notMem_subspaces S hS s (fun i ↦ span K (T i)) hT

end SubspaceAvoidance

/-! ### Mayhew–Newman–Whittle Lemma 2.2 (Constructive Proof Over Any Field) -/

section MNWLemma22

private lemma linearIndepOn_comp_iff_ker {K V W α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (v : α → V) (I : Set α) :
    LinearIndepOn K (f ∘ v) I ↔
      ∀ (s : Finset I) (c : I → K),
        (∑ y ∈ s, c y • v y.1) ∈ LinearMap.ker f → ∀ y ∈ s, c y = 0 := by
  simp only [LinearIndepOn, linearIndependent_iff', comp_apply, ← map_smul, ← map_sum,
    LinearMap.mem_ker]

private lemma linearIndepOn_of_ker_eq {K V W₁ W₂ α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂]
    (f : V →ₗ[K] W₁) (g : V →ₗ[K] W₂) (hker : LinearMap.ker f = LinearMap.ker g)
    (v : α → V) (I : Set α) :
    LinearIndepOn K (f ∘ v) I ↔ LinearIndepOn K (g ∘ v) I := by
  rw [linearIndepOn_comp_iff_ker, linearIndepOn_comp_iff_ker, hker]

private lemma exists_fin_basis_extend {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {a b : ℕ} (hab : a ≤ b) (hfin : Module.finrank K W = b)
    {u : Fin a → W} (hu : LinearIndependent K u) :
    ∃ B : Fin b → W, LinearIndependent K B ∧ span K (Set.range B) = ⊤ ∧
      ∀ i : Fin a, B ⟨i.1, lt_of_lt_of_le i.2 hab⟩ = u i := by
  classical
  let bExt := Module.Basis.sumExtend hu
  have _ : Finite (Fin a ⊕ Module.Basis.sumExtendIndex hu) := Module.Finite.finite_basis bExt
  have _ : Finite (Module.Basis.sumExtendIndex hu) :=
    Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hu →
      Fin a ⊕ Module.Basis.sumExtendIndex hu) Sum.inr_injective
  let _ : Fintype (Module.Basis.sumExtendIndex hu) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin a ⊕ Module.Basis.sumExtendIndex hu) = b := by
    rw [← Module.finrank_eq_card_basis bExt, hfin]
  have hrem : Fintype.card (Module.Basis.sumExtendIndex hu) = b - a := by
    rw [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  let eRem : Module.Basis.sumExtendIndex hu ≃ Fin (b - a) := Fintype.equivFinOfCardEq hrem
  let eSum : Fin a ⊕ Fin (b - a) ≃ Fin b :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
  let eAll : Fin a ⊕ Module.Basis.sumExtendIndex hu ≃ Fin b :=
    (Equiv.sumCongr (Equiv.refl _) eRem).trans eSum
  let B_b := bExt.reindex eAll
  refine ⟨fun j ↦ B_b j, B_b.linearIndependent, B_b.span_eq, fun i ↦ ?_⟩
  have hidx : eAll.symm ⟨i.1, lt_of_lt_of_le i.2 hab⟩ = Sum.inl i := by
    apply eAll.injective
    rw [eAll.apply_symm_apply]
    apply Fin.ext
    simp [eAll, eSum, finSumFinEquiv_apply_left]
  simp only [B_b, Module.Basis.reindex_apply, hidx, bExt, Module.Basis.sumExtend,
    Module.Basis.extend_apply_self]
  rfl

private lemma exists_functional_eq_one_on_basis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    {A : Fin n → V} (hA : LinearIndependent K A) {u₁ : V}
    (hu₁ : u₁ ∉ span K (Set.range A)) (hn : n + 1 = Module.finrank K V) :
    ∃ φ : V →ₗ[K] K, (∀ i : Fin n, φ (A i) = 1) ∧ φ u₁ = 0 := by
  classical
  let bV_fam : Option (Fin n) → V := fun x ↦ Option.elim x u₁ A
  have hbV_li : LinearIndependent K bV_fam := linearIndependent_option.mpr ⟨hA, hu₁⟩
  have hbV_card : Fintype.card (Option (Fin n)) = Module.finrank K V := by
    rw [Fintype.card_option, Fintype.card_fin, hn]
  let bV : Module.Basis (Option (Fin n)) K V :=
    basisOfLinearIndependentOfCardEqFinrank hbV_li hbV_card
  refine ⟨bV.constr K (fun x ↦ Option.elim x 0 fun _ ↦ 1), fun i ↦ ?_, ?_⟩
  · have hbi : bV (some i) = A i := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    rw [← hbi, Module.Basis.constr_basis]; rfl
  · have hb0 : bV none = u₁ := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    rw [← hb0, Module.Basis.constr_basis]; rfl

private lemma exists_fin_basis {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {n : ℕ} (hn : Module.finrank K W = n) :
    ∃ b : Fin n → W, LinearIndependent K b ∧ span K (Set.range b) = ⊤ :=
  let b := Module.finBasisOfFinrankEq K W hn
  ⟨b, b.linearIndependent, b.span_eq⟩

private lemma finrank_ker_surjective_functional {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (φ : V →ₗ[K] K) {u : V} (hu : φ u ≠ 0) :
    Module.finrank K (LinearMap.ker φ) + 1 = Module.finrank K V := by
  have htop : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨(c * (φ u)⁻¹) • u, by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu]⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  rw [htop, finrank_top, Module.finrank_self] at hsum
  omega

private lemma finrank_inf_of_ne_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (P Q : Submodule K V) {n p q : ℕ} (hn : Module.finrank K V = n)
    (hp : Module.finrank K P = p) (hq : Module.finrank K Q = q)
    (hq1 : q + 1 = n) (hne : ¬ P ≤ Q) :
    Module.finrank K ↥(P ⊓ Q) + 1 = p := by
  have hlt : Q < P ⊔ Q := lt_of_le_of_ne le_sup_right fun heq ↦
    hne (le_sup_left.trans heq.symm.le)
  have hlt_fr := Submodule.finrank_lt_finrank_of_lt hlt
  have hle_fr := Submodule.finrank_le (P ⊔ Q)
  rw [hq] at hlt_fr; rw [hn] at hle_fr
  have htop : P ⊔ Q = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hn]; omega)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [htop, finrank_top, hn, hp, hq] at hsum
  omega

private lemma vectorMatroid_isHyperplane_of_ker {K α V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {v : α → V} {E H : Set α} (hHE : H ⊆ E) (φ : V →ₗ[K] K)
    (hspanV : span K (v '' E) = ⊤) (hspanH : span K (v '' H) = LinearMap.ker φ)
    (hH_mem : ∀ x ∈ H, v x ∈ LinearMap.ker φ)
    (hH_nmem : ∀ x ∈ E \ H, v x ∉ LinearMap.ker φ)
    {u : V} (hu : φ u ≠ 0) :
    (Matroid.vectorMatroid K v E).IsHyperplane H := by
  let M := Matroid.vectorMatroid K v E
  have hfin_ker : Module.finrank K (LinearMap.ker φ) + 1 = Module.finrank K V :=
    finrank_ker_surjective_functional φ hu
  have hflat : M.IsFlat H := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure H hHE)
    rw [Matroid.mem_vectorMatroid_closure_iff] at hx
    by_contra hxH
    have hvx : v x ∈ LinearMap.ker φ :=
      (span_le.mpr (by rintro _ ⟨y, hy, rfl⟩; exact hH_mem y hy.1)) hx.2
    exact hH_nmem x ⟨hx.1, hxH⟩ hvx
  refine Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflat, ?_⟩
  rw [Matroid.vectorMatroid_rk_eq_finrank, Matroid.vectorMatroid_rank_eq_finrank,
    inter_eq_self_of_subset_left hHE, hspanH, hspanV, finrank_top]
  exact hfin_ker

private lemma linearIndependent_shift_basis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {m : ℕ} (hm : 1 ≤ m)
    {H : Submodule K V} {u₁ : V} (hu₁ : u₁ ∉ H)
    {b : Fin (m - 1) → H} (hb : LinearIndependent K b) :
    LinearIndependent K (fun j : Fin m ↦
      if hj : j.1 = 0 then u₁ else u₁ + (b ⟨j.1 - 1, by omega⟩).1) := by
  classical
  let B : Fin m → V := fun j ↦ if hj : j.1 = 0 then u₁ else u₁ + (b ⟨j.1 - 1, by omega⟩).1
  change LinearIndependent K B
  rw [linearIndependent_iff']
  intro s c hsum
  let w : H := ∑ i ∈ s, if hi : i.1 = 0 then 0 else c i • b ⟨i.1 - 1, by omega⟩
  have hsum_eq : (∑ i ∈ s, c i) • u₁ + w.1 = 0 := by
    have h1 : (∑ i ∈ s, c i) • u₁ = ∑ i ∈ s, c i • u₁ := Finset.sum_smul
    have h2 : w.1 = ∑ i ∈ s, (if hi : i.1 = 0 then (0 : V)
        else c i • (b ⟨i.1 - 1, by omega⟩).1) := by
      dsimp [w]; rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
    dsimp [B]; split_ifs <;> simp [smul_add]
  have hsum_c : ∑ i ∈ s, c i = 0 := by
    by_contra hc0
    have hu_mem : u₁ ∈ H := by
      have hsub : (∑ i ∈ s, c i) • u₁ = -w.1 := eq_neg_of_add_eq_zero_left hsum_eq
      have hmul : (∑ i ∈ s, c i)⁻¹ • ((∑ i ∈ s, c i) • u₁) = (∑ i ∈ s, c i)⁻¹ • (-w.1) :=
        congrArg _ hsub
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hmul
      rw [hmul]; exact H.smul_mem _ (H.neg_mem w.2)
    exact hu₁ hu_mem
  rw [hsum_c, zero_smul, zero_add] at hsum_eq
  have hw0 : w = 0 := Subtype.ext hsum_eq
  let d : Fin (m - 1) → K := fun t ↦
    if (⟨t.1 + 1, by have := t.2; omega⟩ : Fin m) ∈ s then c ⟨t.1 + 1, by have := t.2; omega⟩
    else 0
  have hd_sum : ∑ t : Fin (m - 1), d t • b t = 0 := by
    have hbij : ∑ t : Fin (m - 1), d t • b t =
        ∑ i ∈ Finset.univ with i.1 ≠ 0, if hi : i.1 = 0 then (0 : H)
          else if i ∈ s then c i • b ⟨i.1 - 1, by have := i.2; omega⟩ else 0 := by
      refine Finset.sum_bij (fun t _ ↦ ⟨t.1 + 1, by have := t.2; omega⟩)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero t.1⟩)
        (fun a b _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ by
          have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
          have hilt : i.1 < m := i.2
          exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun t _ ↦ by dsimp [d]; split_ifs <;> simp_all)
    have hfilt : (∑ i ∈ Finset.univ with i.1 ≠ 0, if hi : i.1 = 0 then (0 : H)
        else if i ∈ s then c i • b ⟨i.1 - 1, by have := i.2; omega⟩ else 0) = w := by
      rw [Finset.sum_filter]
      have hite : ∀ i : Fin m, (if i.1 ≠ 0 then
          if hi : i.1 = 0 then (0 : H)
          else if i ∈ s then c i • b ⟨i.1 - 1, by have := i.2; omega⟩ else 0
          else 0) = if i ∈ s then (if hi : i.1 = 0 then 0
          else c i • b ⟨i.1 - 1, by have := i.2; omega⟩) else 0 := fun i ↦ by
        by_cases hi0 : i.1 = 0 <;> by_cases his : i ∈ s
        · simp [hi0, his]
        · simp [hi0, his]
        · simp [hi0, his]
        · simp [hi0]
      rw [Finset.sum_congr rfl fun i _ ↦ hite i, Finset.sum_ite_mem Finset.univ s,
        Finset.univ_inter]
    rw [hbij, hfilt, hw0]
  have hd0 : ∀ t : Fin (m - 1), d t = 0 := fun t ↦
    (linearIndependent_iff'.mp hb) Finset.univ d hd_sum t (Finset.mem_univ t)
  intro j hj
  by_cases hj0 : j.1 = 0
  · have hrest : ∑ i ∈ s with i ≠ j, c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨his, hine⟩ := Finset.mem_filter.mp hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hine (Fin.ext (h.trans hj0.symm))
      have hdt := hd0 ⟨i.1 - 1, by have := i.2; omega⟩
      dsimp [d] at hdt
      have heq : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hdt
      simpa [his] using hdt
    rw [← Finset.add_sum_erase s c hj,
      show s.erase j = s.filter (· ≠ j) by ext x; simp [and_comm], hrest, add_zero] at hsum_c
    exact hsum_c
  · have hdt := hd0 ⟨j.1 - 1, by have := j.2; omega⟩
    dsimp [d] at hdt
    have heq : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    rw [heq] at hdt
    simpa [hj] using hdt

private lemma linearIndependent_shift_sub {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k : ℕ} (hk : 2 ≤ k)
    {H : Submodule K V} {w₀ u₁ : V} {φ : V →ₗ[K] K}
    (hφw : φ w₀ ≠ 0) (hφu : φ u₁ = 0) (hu₁H : u₁ ∉ H)
    {b : Fin (k - 2) → V} (hb_mem : ∀ t, b t ∈ H ⊓ LinearMap.ker φ)
    (hb_li : LinearIndependent K b) :
    LinearIndependent K (fun t : Fin k ↦
      if ht0 : t.1 = 0 then w₀ else if ht1 : t.1 = 1 then u₁
      else u₁ + b ⟨t.1 - 2, by have := t.2; omega⟩) := by
  let bH : Fin (k - 2) → H := fun t ↦ ⟨b t, (hb_mem t).1⟩
  have hbH_li : LinearIndependent K bH := by
    rwa [← LinearMap.linearIndependent_iff H.subtype H.ker_subtype]
  let g : Fin (k - 1) → V := fun j ↦
    if hj : j.1 = 0 then u₁ else u₁ + (bH ⟨j.1 - 1, by have := j.2; omega⟩).1
  have hg_li : LinearIndependent K g :=
    linearIndependent_shift_basis (by omega : 1 ≤ k - 1) hu₁H hbH_li
  let gOpt : Option (Fin (k - 1)) → V := fun x ↦ Option.elim x w₀ g
  have hgOpt_li : LinearIndependent K gOpt := by
    rw [linearIndependent_option]
    refine ⟨hg_li, fun hw₀ ↦ hφw ?_⟩
    have hle : span K (Set.range (gOpt ∘ some)) ≤ LinearMap.ker φ := by
      refine span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change g j ∈ LinearMap.ker φ
      dsimp [g]; split_ifs
      · exact hφu
      · exact Submodule.add_mem _ hφu (hb_mem _).2
    exact hle hw₀
  let eFin : Fin k ≃ Option (Fin (k - 1)) :=
    { toFun := fun t ↦ if ht : t.1 = 0 then none else some ⟨t.1 - 1, by have := t.2; omega⟩
      invFun := fun x ↦ Option.elim x ⟨0, by omega⟩ fun j ↦ ⟨j.1 + 1, by have := j.2; omega⟩
      left_inv := fun t ↦ by
        by_cases ht : t.1 = 0
        · simp [ht, Fin.ext_iff]
        · simp [ht, Fin.ext_iff]; omega
      right_inv := fun x ↦ by
        rcases x with _ | j
        · simp
        · simp }
  have hcomp : (fun t : Fin k ↦
      if ht0 : t.1 = 0 then w₀ else if ht1 : t.1 = 1 then u₁
      else u₁ + b ⟨t.1 - 2, by have := t.2; omega⟩) = gOpt ∘ eFin := by
    ext t
    by_cases ht0 : t.1 = 0
    · simp [eFin, ht0, gOpt]
    · by_cases ht1 : t.1 = 1
      · have h1 : eFin t = some ⟨0, by omega⟩ := by
          simp only [eFin, Equiv.coe_fn_mk, ht0, ↓reduceDIte]
          exact congrArg some (Fin.ext (by dsimp; omega))
        simp [ht1, gOpt, h1, g]
      · have h1 : eFin t = some ⟨t.1 - 1, by have := t.2; omega⟩ := by
          simp only [eFin, Equiv.coe_fn_mk, ht0, ↓reduceDIte]
        have hne0 : (⟨t.1 - 1, by have := t.2; omega⟩ : Fin (k - 1)).1 ≠ 0 := by dsimp; omega
        simp only [ht0, ht1, ↓reduceDIte, comp_apply, gOpt, h1, Option.elim_some, g, bH, hne0]
        exact congrArg (fun z ↦ u₁ + b z) (Fin.ext (by dsimp; omega))
  rw [hcomp]
  exact hgOpt_li.comp eFin eFin.injective

private lemma matroid_iso_finVecMatroid {K α : Type*} [Field K] {M : Matroid α} [M.Finite]
    (hM : M.IsRepresentableOver K) :
    ∃ v : Fin M.E.ncard → (Fin M.rank → K),
      Nonempty (M.Iso (Matroid.vectorMatroid K v Set.univ)) := by
  classical
  obtain ⟨v₀, hMv₀⟩ := (Matroid.isRepresentableOver_def K M).mp hM
  let E : Set α := M.E
  have _ : Finite E := M.ground_finite
  let W₀ : Submodule K (E →₀ K) := span K (v₀ '' E)
  have _ : Module.Finite K W₀ := Module.Finite.span_of_finite K (M.ground_finite.image v₀)
  have hr₀_eq : Module.finrank K W₀ = M.rank := by
    rw [hMv₀, Matroid.vectorMatroid_rank_eq_finrank]
  let b₀ : Module.Basis (Fin M.rank) K W₀ := Module.finBasisOfFinrankEq K W₀ hr₀_eq
  let eE : Fin M.E.ncard ≃ E := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq E)).symm
  let v : Fin M.E.ncard → (Fin M.rank → K) := fun i ↦
    b₀.equivFun ⟨v₀ (eE i).1, subset_span (mem_image_of_mem v₀ (eE i).2)⟩
  let f : M.E ≃ (Matroid.vectorMatroid K v Set.univ).E :=
    eE.symm.trans (Equiv.Set.univ (Fin M.E.ncard)).symm
  refine ⟨v, ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩⟩
  have hIE : (Subtype.val '' I : Set α) ⊆ E := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  have hIfE : (Subtype.val '' (f '' I) : Set (Fin M.E.ncard)) ⊆ Set.univ := Set.subset_univ _
  have hM_ind : M.Indep (Subtype.val '' I) =
      (Matroid.vectorMatroid K v₀ E).Indep (Subtype.val '' I) := by rw [← hMv₀]
  rw [hM_ind, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE, and_iff_right hIfE]
  let g : (Subtype.val '' (f '' I) : Set (Fin M.E.ncard)) ≃ (Subtype.val '' I : Set α) :=
    { toFun := fun i ↦ ⟨(eE i.1).1, by
        rcases i.2 with ⟨_, ⟨x, hxI, rfl⟩, hi⟩
        have hfx : eE i.1 = x := by rw [← hi]; exact eE.apply_symm_apply x
        exact ⟨x, hxI, congrArg Subtype.val hfx.symm⟩⟩
      invFun := fun a ↦ ⟨eE.symm ⟨a.1, hIE a.2⟩, by
        rcases a.2 with ⟨x, hxI, hx⟩
        exact ⟨f x, ⟨x, hxI, rfl⟩, congrArg (fun u : E ↦ eE.symm u) (Subtype.ext hx)⟩⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun a ↦ Subtype.ext (by simp) }
  change LinearIndependent K (fun x : ↑(Subtype.val '' I) ↦ v₀ x.1) ↔
    LinearIndependent K (fun y : ↑(Subtype.val '' (f '' I)) ↦ v y.1)
  have hsub : (fun x : ↑(Subtype.val '' I) ↦ v₀ x.1) =
      W₀.subtype ∘ b₀.equivFun.symm.toLinearMap ∘
        (fun y : ↑(Subtype.val '' (f '' I)) ↦ v y.1) ∘ g.symm := by
    ext ⟨a, ha⟩ i
    have hg : (eE (g.symm ⟨a, ha⟩).1).1 = a := by
      have : (g.symm ⟨a, ha⟩).1 = eE.symm ⟨a, hIE ha⟩ := rfl
      rw [this, eE.apply_symm_apply]
    simp only [comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, v]
    rw [b₀.equivFun.symm_apply_apply]
    exact congrArg (fun z : α ↦ (v₀ z) i) hg.symm
  rw [hsub, LinearMap.linearIndependent_iff W₀.subtype W₀.ker_subtype,
    LinearMap.linearIndependent_iff b₀.equivFun.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr b₀.equivFun.symm.injective),
    linearIndependent_equiv g.symm]

private lemma exists_hyperplane_A_phi {K : Type*} [Field K] {r₀ m k : ℕ}
    (v : Fin m → (Fin r₀ → K)) (hk : m + 3 ≤ k)
    (p_last : (Fin r₀ → K) × (Fin k → K) →ₗ[K] K)
    (hp : ∀ x y, p_last (x, y) = y ⟨m + 1, by omega⟩) :
    ∃ (A : Fin (r₀ + k - 1) → (Fin r₀ → K) × (Fin k → K))
      (φ : (Fin r₀ → K) × (Fin k → K) →ₗ[K] K),
      LinearIndependent K A ∧
      span K (Set.range A) = LinearMap.ker p_last ∧
      (∀ i : Fin (r₀ + k - 1), A i ∈ LinearMap.ker p_last) ∧
      (∀ i : Fin m, A ⟨i.1, by have := i.2; omega⟩ = (v i, Pi.single ⟨i.1, by omega⟩ 1)) ∧
      A ⟨m, by omega⟩ = (0, Pi.single ⟨m, by omega⟩ 1) ∧
      (∀ i : Fin (r₀ + k - 1), φ (A i) = 1) ∧
      φ (0, Pi.single ⟨m + 1, by omega⟩ 1) = 0 := by
  classical
  let V := (Fin r₀ → K) × (Fin k → K)
  have hfinV : Module.finrank K V = r₀ + k := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin]
  let j₁ : Fin k := ⟨m + 1, by omega⟩
  let H_A : Submodule K V := LinearMap.ker p_last
  let u₁ : V := (0, Pi.single j₁ (1 : K))
  have hp_u₁ : p_last u₁ = 1 := by rw [hp]; simp [j₁]
  have hfin_HA : Module.finrank K H_A = r₀ + k - 1 := by
    have h := finrank_ker_surjective_functional p_last (hp_u₁.symm ▸ one_ne_zero)
    rw [hfinV] at h; exact Nat.eq_sub_of_add_eq h
  let S_base_V : Fin (m + 1) → V := fun i ↦
    (if hi : i.1 < m then v ⟨i.1, hi⟩ else 0, Pi.single ⟨i.1, by omega⟩ 1)
  have hS_mem : ∀ i : Fin (m + 1), S_base_V i ∈ H_A := fun i ↦ by
    change p_last (S_base_V i) = 0
    rw [hp]
    have hne : (⟨i.1, by omega⟩ : Fin k) ≠ j₁ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₁] at this; omega
    simp [j₁, hne.symm]
  let S_base : Fin (m + 1) → H_A := fun i ↦ ⟨S_base_V i, hS_mem i⟩
  have hS_li : LinearIndependent K S_base := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hsumV : ∑ x ∈ s, c x • (S_base x).1 = 0 := by
      have := congrArg H_A.subtype hsum
      simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype] using this
    have h2 : (∑ x ∈ s, c x • S_base_V x).2 ⟨i.1, by omega⟩ = 0 :=
      congrArg (fun z : V ↦ z.2 ⟨i.1, by omega⟩) hsumV
    rw [Prod.snd_sum, Finset.sum_apply] at h2
    have h2' : ∑ x ∈ s, c x * (Pi.single ⟨x.1, by omega⟩ (1 : K) : Fin k → K) ⟨i.1, by omega⟩ =
        0 := by
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change c x * _ = (c x • S_base_V x).2 ⟨i.1, by omega⟩; rfl
    have hsum1 : ∑ x ∈ s, c x * (Pi.single ⟨x.1, by omega⟩ (1 : K) : Fin k → K) ⟨i.1, by omega⟩ =
        c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        have hne : (⟨x.1, by omega⟩ : Fin k) ≠ ⟨i.1, by omega⟩ := fun h ↦
          hxi (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne.symm]
      · intro h; exact (h hi).elim
    exact hsum1.symm.trans h2'
  obtain ⟨b_HA, hb_HA_li, hb_HA_span, hb_HA⟩ :=
    exists_fin_basis_extend (by omega : m + 1 ≤ r₀ + k - 1) hfin_HA hS_li
  let A : Fin (r₀ + k - 1) → V := fun i ↦ (b_HA i).1
  have hA_mem : ∀ i : Fin (r₀ + k - 1), A i ∈ H_A := fun i ↦ (b_HA i).2
  have hu₁_not_HA : u₁ ∉ H_A := fun h ↦ one_ne_zero (hp_u₁.symm.trans h)
  have hA_li : LinearIndependent K A := hb_HA_li.map' H_A.subtype H_A.ker_subtype
  have hA_span : span K (Set.range A) = H_A := by
    have h1 : Set.range A = H_A.subtype '' Set.range b_HA := by
      ext y; exact ⟨fun ⟨i, hi⟩ ↦ ⟨b_HA i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [h1, ← Submodule.map_span, hb_HA_span, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨φ, hφ_A, hφ_u₁⟩ := exists_functional_eq_one_on_basis hA_li
    (hA_span ▸ hu₁_not_HA) (by rw [hfinV]; omega)
  refine ⟨A, φ, hA_li, hA_span, hA_mem, fun i ↦ ?_, ?_, hφ_A, hφ_u₁⟩
  · have h1 := congrArg Subtype.val (hb_HA ⟨i.1, by have := i.2; omega⟩)
    dsimp [A]; change (b_HA ⟨i.1, _⟩).1 = _ at h1; rw [h1]; dsimp [S_base, S_base_V]
    exact Prod.ext (dite_eq_left_iff.mpr fun h ↦ (h i.2).elim) rfl
  · have h1 := congrArg Subtype.val (hb_HA ⟨m, by omega⟩)
    dsimp [A]; change (b_HA ⟨m, _⟩).1 = _ at h1; rw [h1]; dsimp [S_base, S_base_V]
    exact Prod.ext (dite_eq_right_iff.mpr fun h ↦ (lt_irrefl m h).elim) rfl

private lemma exists_hyperplane_B {K : Type*} [Field K] {r₀ m k : ℕ} (hk : m + 3 ≤ k)
    (p_last : (Fin r₀ → K) × (Fin k → K) →ₗ[K] K)
    (hp : ∀ x y, p_last (x, y) = y ⟨m + 1, by omega⟩)
    (π₁ : (Fin r₀ → K) × (Fin k → K) →ₗ[K] (Fin r₀ → K))
    (hπ : ∀ x y, π₁ (x, y) = x)
    (A : Fin (r₀ + k - 1) → (Fin r₀ → K) × (Fin k → K))
    (φ : (Fin r₀ → K) × (Fin k → K) →ₗ[K] K)
    (hA_mem : ∀ i, A i ∈ LinearMap.ker p_last)
    (hAm : A ⟨m, by omega⟩ = (0, Pi.single ⟨m, by omega⟩ 1))
    (hφ_A : ∀ i, φ (A i) = 1)
    (hφ_u₁ : φ (0, Pi.single ⟨m + 1, by omega⟩ 1) = 0) :
    ∃ (B : Fin (r₀ + k - 1) → (Fin r₀ → K) × (Fin k → K))
      (b_UW : Fin (k - 2) → (Fin r₀ → K) × (Fin k → K)),
      LinearIndependent K B ∧
      span K (Set.range B) = LinearMap.ker φ ∧
      (∀ j, B j ∈ LinearMap.ker φ) ∧
      (∀ j, B j ∉ LinearMap.ker p_last) ∧
      B ⟨0, by omega⟩ = (0, Pi.single ⟨m + 1, by omega⟩ 1) ∧
      (∀ t, b_UW t ∈ LinearMap.ker p_last ⊓ LinearMap.ker φ ⊓ LinearMap.ker π₁) ∧
      LinearIndependent K b_UW ∧
      (∀ t : Fin (k - 2),
        B ⟨t.1 + 1, by have := t.2; omega⟩ = (0, Pi.single ⟨m + 1, by omega⟩ 1) + b_UW t) := by
  classical
  let V := (Fin r₀ → K) × (Fin k → K)
  have hfinV : Module.finrank K V = r₀ + k := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin]
  let W : Submodule K V := LinearMap.ker π₁
  let H_A : Submodule K V := LinearMap.ker p_last
  let u₁ : V := (0, Pi.single ⟨m + 1, by omega⟩ (1 : K))
  let w₀ : V := (0, Pi.single ⟨m, by omega⟩ (1 : K))
  have hp_u₁ : p_last u₁ = 1 := by rw [hp]; simp
  have hu₁_not_HA : u₁ ∉ H_A := fun h ↦ one_ne_zero (hp_u₁.symm.trans h)
  have hfin_HA : Module.finrank K H_A = r₀ + k - 1 := by
    have h := finrank_ker_surjective_functional p_last (hp_u₁.symm ▸ one_ne_zero)
    rw [hfinV] at h; exact Nat.eq_sub_of_add_eq h
  have hfin_kerφ : Module.finrank K (LinearMap.ker φ) = r₀ + k - 1 := by
    have h := finrank_ker_surjective_functional φ (u := A ⟨0, by omega⟩)
      ((hφ_A ⟨0, by omega⟩).symm ▸ one_ne_zero)
    rw [hfinV] at h; exact Nat.eq_sub_of_add_eq h
  let U₀ : Submodule K V := H_A ⊓ LinearMap.ker φ
  have hfin_U₀ : Module.finrank K U₀ = r₀ + k - 2 := by
    have h := finrank_inf_of_ne_le H_A (LinearMap.ker φ) hfinV hfin_HA hfin_kerφ (by omega)
      fun hle ↦ one_ne_zero ((hφ_A ⟨0, by omega⟩).symm.trans (hle (hA_mem ⟨0, by omega⟩)))
    change Module.finrank K ↥U₀ + 1 = r₀ + k - 1 at h; omega
  have hfin_W : Module.finrank K W = k := by
    have hrangeπ : LinearMap.range π₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨(x, 0), hπ x 0⟩
    have hsum := LinearMap.finrank_range_add_finrank_ker π₁
    rw [hrangeπ, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfinV] at hsum
    change r₀ + Module.finrank K W = r₀ + k at hsum; omega
  have hu₁_W : u₁ ∈ W := hπ _ _
  have hfin_WHA : Module.finrank K ↥(W ⊓ H_A) = k - 1 :=
    Nat.eq_sub_of_add_eq (finrank_inf_of_ne_le W H_A hfinV hfin_W hfin_HA (by omega)
      fun hle ↦ hu₁_not_HA (hle hu₁_W))
  have hw₀_W : w₀ ∈ W := hπ _ _
  have hw₀_HA : w₀ ∈ H_A := by
    change (0, Pi.single ⟨m, by omega⟩ (1 : K)) ∈ H_A
    rw [← hAm]; exact hA_mem ⟨m, by omega⟩
  let U₀W : Submodule K V := U₀ ⊓ W
  have hU₀W_eq : U₀W = (W ⊓ H_A) ⊓ LinearMap.ker φ := by
    dsimp [U₀W, U₀]; rw [inf_comm (H_A ⊓ LinearMap.ker φ) W, inf_assoc, inf_left_comm W]
  have hfin_U₀W : Module.finrank K U₀W = k - 2 := by
    have h := finrank_inf_of_ne_le (W ⊓ H_A) (LinearMap.ker φ) hfinV hfin_WHA hfin_kerφ (by omega)
      fun hle ↦ by
        have hmem := hle ⟨hw₀_W, hw₀_HA⟩
        change (0, Pi.single ⟨m, by omega⟩ (1 : K)) ∈ LinearMap.ker φ at hmem
        rw [← hAm] at hmem
        exact one_ne_zero ((hφ_A ⟨m, by omega⟩).symm.trans hmem)
    rw [← hU₀W_eq] at h
    have hk2 : 2 ≤ k := by omega
    omega
  obtain ⟨b_UW, hb_UW_li, _⟩ := exists_fin_basis hfin_U₀W
  let ι_UW : U₀W →ₗ[K] U₀ := Submodule.inclusion inf_le_left
  have hb_UW_li' : LinearIndependent K (ι_UW ∘ b_UW) :=
    hb_UW_li.map' ι_UW (Submodule.ker_inclusion _ _ _)
  obtain ⟨b_U, hb_U_li, _, hb_U⟩ :=
    exists_fin_basis_extend (by omega : k - 2 ≤ r₀ + k - 2) hfin_U₀ hb_UW_li'
  let e_sub : Fin (r₀ + k - 1 - 1) ≃ Fin (r₀ + k - 2) :=
    (Fin.castOrderIso (by omega : r₀ + k - 1 - 1 = r₀ + k - 2)).toEquiv
  let b_U' : Fin (r₀ + k - 1 - 1) → U₀ := b_U ∘ e_sub
  have hb_U'_li : LinearIndependent K b_U' := hb_U_li.comp e_sub e_sub.injective
  let B : Fin (r₀ + k - 1) → V := fun j ↦
    if hj : j.1 = 0 then u₁ else u₁ + (b_U' ⟨j.1 - 1, by have := j.2; omega⟩).1
  have hB_kerφ : ∀ j : Fin (r₀ + k - 1), B j ∈ LinearMap.ker φ := fun j ↦ by
    dsimp [B]; split_ifs
    · exact hφ_u₁
    · exact Submodule.add_mem _ hφ_u₁ (b_U' ⟨j.1 - 1, by have := j.2; omega⟩).2.2
  have hB_not_HA : ∀ j : Fin (r₀ + k - 1), B j ∉ H_A := fun j ↦ by
    dsimp [B]; split_ifs
    · exact hu₁_not_HA
    · intro hmem
      exact hu₁_not_HA
        ((H_A.add_mem_iff_left (b_U' ⟨j.1 - 1, by have := j.2; omega⟩).2.1).mp hmem)
  have hu₁_not_U₀ : u₁ ∉ U₀ := fun h ↦ hu₁_not_HA h.1
  have hB_li : LinearIndependent K B :=
    linearIndependent_shift_basis (by omega : 1 ≤ r₀ + k - 1) hu₁_not_U₀ hb_U'_li
  have hB_span : span K (Set.range B) = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr hB_kerφ)) ?_
    rw [finrank_span_eq_card hB_li, Fintype.card_fin, hfin_kerφ]
  refine ⟨B, fun t ↦ (b_UW t).1, hB_li, hB_span, hB_kerφ, hB_not_HA, ?_,
    fun t ↦ (b_UW t).2, hb_UW_li.map' U₀W.subtype U₀W.ker_subtype, fun t ↦ ?_⟩
  · dsimp [B]
  · have h1 := congrArg Subtype.val (hb_U t)
    have hB_eq : B ⟨t.1 + 1, by have := t.2; omega⟩ =
        u₁ + (b_U' ⟨t.1, by have := t.2; omega⟩).1 := by
      dsimp [B]
    have he_eq : e_sub ⟨t.1, by have := t.2; omega⟩ = ⟨t.1, by have := t.2; omega⟩ :=
      Fin.ext rfl
    rw [hB_eq]; change u₁ + (b_U (e_sub ⟨t.1, _⟩)).1 = _; rw [he_eq]
    exact congrArg (u₁ + ·) h1

private lemma exists_partition_of_finVec {K : Type*} [Field K] {r₀ m : ℕ}
    (v : Fin m → (Fin r₀ → K)) (n : ℕ) :
    ∃ (r : ℕ) (M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))),
      max n 3 ≤ r ∧ M₁.Finite ∧ M₁.rank = r ∧ M₁.IsRepresentableOver K ∧
        M₁.IsHyperplane (Set.range Sum.inl) ∧ M₁.IsHyperplane (Set.range Sum.inr) ∧
        M₁.Indep (Set.range Sum.inl) ∧ M₁.Indep (Set.range Sum.inr) ∧
        M₁.HasIsoMinor (Matroid.vectorMatroid K v Set.univ) := by
  classical
  let k : ℕ := max (m + 3) (n + 3)
  let r : ℕ := r₀ + k
  have hk_eq : k = max (m + 3) (n + 3) := rfl
  have hr_eq : r = r₀ + k := rfl
  have hmk : m + 3 ≤ k := le_max_left _ _
  have hnk : n + 3 ≤ k := le_max_right _ _
  have hrk : k ≤ r := Nat.le_add_left k r₀
  have hr_ge : max n 3 ≤ r := by omega
  have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hr_ge
  let V := (Fin r₀ → K) × (Fin k → K)
  have hfinV : Module.finrank K V = r := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin]
  let j₀ : Fin k := ⟨m, by omega⟩
  let j₁ : Fin k := ⟨m + 1, by omega⟩
  let π₁ : V →ₗ[K] (Fin r₀ → K) := LinearMap.fst K (Fin r₀ → K) (Fin k → K)
  let W : Submodule K V := LinearMap.ker π₁
  let p_last : V →ₗ[K] K := (LinearMap.proj j₁).comp (LinearMap.snd K (Fin r₀ → K) (Fin k → K))
  let H_A : Submodule K V := LinearMap.ker p_last
  let u₁ : V := (0, Pi.single j₁ (1 : K))
  let w₀ : V := (0, Pi.single j₀ (1 : K))
  have hp_u₁ : p_last u₁ = 1 := by
    change (Pi.single j₁ (1 : K) : Fin k → K) j₁ = 1; simp
  have hu₁_not_HA : u₁ ∉ H_A := fun h ↦ one_ne_zero (hp_u₁.symm.trans h)
  have hfin_HA : Module.finrank K H_A = r - 1 := by
    have h := finrank_ker_surjective_functional p_last (hp_u₁.symm ▸ one_ne_zero)
    rw [hfinV] at h; exact Nat.eq_sub_of_add_eq h
  have hfin_W : Module.finrank K W = k := by
    have hrangeπ : LinearMap.range π₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨(x, 0), rfl⟩
    have hsum := LinearMap.finrank_range_add_finrank_ker π₁
    rw [hrangeπ, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfinV] at hsum
    change r₀ + Module.finrank K W = r at hsum; omega
  obtain ⟨A, φ, hA_li, hA_span, hA_mem, hA_v, hw₀_eq, hφ_A, hφ_u₁⟩ :=
    exists_hyperplane_A_phi v hmk p_last fun _ _ ↦ rfl
  obtain ⟨B, b_UW, hB_li, hB_span, hB_kerφ, hB_not_HA, hB0, hbUW_mem, hbUW_li, hB_UW⟩ :=
    exists_hyperplane_B hmk p_last (fun _ _ ↦ rfl) π₁ (fun _ _ ↦ rfl)
      A φ hA_mem hw₀_eq hφ_A hφ_u₁
  let v₁ : Fin (r - 1) ⊕ Fin (r - 1) → V := Sum.elim A B
  let M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1)) := Matroid.vectorMatroid K v₁ Set.univ
  have hspanV : span K (v₁ '' Set.univ) = ⊤ := by
    rw [image_univ]
    have hA_le : H_A ≤ span K (Set.range v₁) := by
      have : span K (Set.range A) ≤ span K (Set.range v₁) :=
        span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
      rwa [hA_span] at this
    have hlt : H_A < span K (Set.range v₁) := lt_of_le_of_ne hA_le fun heq ↦
      hu₁_not_HA (heq ▸ subset_span ⟨Sum.inr ⟨0, by omega⟩, by simp [v₁, hB0]; rfl⟩)
    have hlt_fr := Submodule.finrank_lt_finrank_of_lt hlt
    have hle_fr := Submodule.finrank_le (span K (Set.range v₁))
    rw [hfin_HA] at hlt_fr; rw [hfinV] at hle_fr
    exact Submodule.eq_top_of_finrank_eq (by rw [hfinV]; omega)
  have hrankM₁ : M₁.rank = r := by
    rw [Matroid.vectorMatroid_rank_eq_finrank, hspanV, finrank_top, hfinV]
  have hH0_hyp : M₁.IsHyperplane (Set.range Sum.inl) := by
    refine vectorMatroid_isHyperplane_of_ker (subset_univ _) p_last hspanV ?_ ?_ ?_
      (u := u₁) (hp_u₁.symm ▸ one_ne_zero)
    · rw [← hA_span]; congr 1; ext x; simp [v₁]; rfl
    · rintro _ ⟨i, rfl⟩; exact hA_mem i
    · rintro (i | j) ⟨_, hj⟩
      · exact (hj ⟨i, rfl⟩).elim
      · exact hB_not_HA j
  have hH1_hyp : M₁.IsHyperplane (Set.range Sum.inr) := by
    refine vectorMatroid_isHyperplane_of_ker (subset_univ _) φ hspanV ?_ ?_ ?_
      (u := A ⟨0, by omega⟩) ((hφ_A ⟨0, by omega⟩).symm ▸ one_ne_zero)
    · rw [← hB_span]; congr 1; ext x; simp [v₁]; rfl
    · rintro _ ⟨j, rfl⟩; exact hB_kerφ j
    · rintro (i | j) ⟨_, hj⟩
      · change φ (A i) ≠ 0; rw [hφ_A i]; exact one_ne_zero
      · exact (hj ⟨j, rfl⟩).elim
  have hH0_ind : M₁.Indep (Set.range Sum.inl) := by
    rw [Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
    let eInl : ↑(Set.range (Sum.inl : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) ≃ Fin (r - 1) :=
      (Equiv.ofInjective Sum.inl Sum.inl_injective).symm
    have hcomp : (fun x : ↑(Set.range (Sum.inl : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) ↦
        v₁ x.1) = A ∘ eInl :=
      funext fun ⟨_, i, rfl⟩ ↦
        congrArg A ((Equiv.ofInjective Sum.inl Sum.inl_injective).symm_apply_apply i).symm
    rw [hcomp]
    exact hA_li.comp eInl eInl.injective
  have hH1_ind : M₁.Indep (Set.range Sum.inr) := by
    rw [Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
    let eInr : ↑(Set.range (Sum.inr : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) ≃ Fin (r - 1) :=
      (Equiv.ofInjective Sum.inr Sum.inr_injective).symm
    have hcomp : (fun x : ↑(Set.range (Sum.inr : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) ↦
        v₁ x.1) = B ∘ eInr :=
      funext fun ⟨_, j, rfl⟩ ↦
        congrArg B ((Equiv.ofInjective Sum.inr Sum.inr_injective).symm_apply_apply j).symm
    rw [hcomp]
    exact hB_li.comp eInr eInr.injective
  let C : Set (Fin (r - 1) ⊕ Fin (r - 1)) :=
    insert (Sum.inl ⟨m, by omega⟩) (insert (Sum.inr ⟨0, by omega⟩)
      (Sum.inr '' {j : Fin (r - 1) | 1 ≤ j.1 ∧ j.1 ≤ k - 2}))
  let injR : Fin m ↪ Fin (r - 1) ⊕ Fin (r - 1) :=
    ⟨fun i ↦ Sum.inl ⟨i.1, by have := i.2; omega⟩, fun a b h ↦
      Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; exact this)⟩
  let R : Set (Fin (r - 1) ⊕ Fin (r - 1)) := Set.range injR
  have hRC_disj : Disjoint R C := Set.disjoint_left.mpr fun x hxR hxC ↦ by
    rcases hxR with ⟨i, rfl⟩
    rcases hxC with h1 | h2 | ⟨j, _, h3⟩
    · have := congrArg Fin.val (Sum.inl.inj h1); dsimp [injR] at this; have := i.2; omega
    · cases h2
    · cases h3
  have hR_sub : R ⊆ Set.univ \ C := Set.subset_sdiff.mpr ⟨subset_univ _, hRC_disj⟩
  have hCW : span K (v₁ '' (C ∩ Set.univ)) = W := by
    rw [inter_univ]
    have hsubW : span K (v₁ '' C) ≤ W := span_le.mpr <| by
      rintro _ ⟨x, hxC, rfl⟩
      rcases hxC with rfl | rfl | ⟨j, hj, rfl⟩
      · change A ⟨m, by omega⟩ ∈ W; rw [hw₀_eq]; rfl
      · change B ⟨0, by omega⟩ ∈ W; rw [hB0]; rfl
      · change B j ∈ W
        have hj1 : 1 ≤ j.1 := hj.1
        have hj2 : j.1 ≤ k - 2 := hj.2
        have hj_eq : j = ⟨(j.1 - 1) + 1, by have := j.2; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq, hB_UW ⟨j.1 - 1, by omega⟩]
        exact Submodule.add_mem W (show u₁ ∈ W from rfl) (hbUW_mem _).2
    let fC : Fin k → V := fun t ↦
      if ht0 : t.1 = 0 then w₀ else if ht1 : t.1 = 1 then u₁
      else u₁ + b_UW ⟨t.1 - 2, by have := t.2; omega⟩
    have hφw₀ : φ w₀ ≠ 0 := by
      rw [show w₀ = A ⟨m, by omega⟩ from hw₀_eq.symm, hφ_A ⟨m, by omega⟩]; exact one_ne_zero
    have hfC_li : LinearIndependent K fC := linearIndependent_shift_sub (by omega : 2 ≤ k)
      (H := H_A) (u₁ := u₁) (φ := φ) hφw₀ hφ_u₁ hu₁_not_HA (fun t ↦ (hbUW_mem t).1) hbUW_li
    have hfC_sub : Set.range fC ⊆ v₁ '' C := by
      rintro _ ⟨t, rfl⟩
      dsimp [fC]; split_ifs with ht0 ht1
      · exact ⟨Sum.inl ⟨m, by omega⟩, mem_insert _ _, by simpa [v₁] using hw₀_eq⟩
      · exact ⟨Sum.inr ⟨0, by omega⟩, mem_insert_of_mem _ (mem_insert _ _),
          by simpa [v₁] using hB0⟩
      · have htk : t.1 < k := t.2
        have ht2 : t.1 - 2 < k - 2 := by omega
        have ht_bd : t.1 - 1 < r - 1 := by omega
        refine ⟨Sum.inr ⟨t.1 - 1, ht_bd⟩, mem_insert_of_mem _ (mem_insert_of_mem _
            ⟨⟨t.1 - 1, ht_bd⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩), ?_⟩
        have heq : (⟨t.1 - 1, ht_bd⟩ : Fin (r - 1)) =
            ⟨(⟨t.1 - 2, ht2⟩ : Fin (k - 2)).1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        change B ⟨t.1 - 1, ht_bd⟩ = u₁ + b_UW ⟨t.1 - 2, ht2⟩
        rw [heq, hB_UW ⟨t.1 - 2, ht2⟩]
    have hfin_fC : k ≤ Module.finrank K ↥(span K (v₁ '' C)) := by
      have hle : Module.finrank K ↥(span K (Set.range fC)) ≤ Module.finrank K ↥(span K (v₁ '' C)) :=
        Submodule.finrank_mono (span_mono hfC_sub)
      rwa [finrank_span_eq_card hfC_li, Fintype.card_fin] at hle
    exact Submodule.eq_of_le_of_finrank_eq hsubW
      (by rw [hfin_W]; exact le_antisymm ((Submodule.finrank_mono hsubW).trans_eq hfin_W) hfin_fC)
  let M' := (M₁ ／ C) ↾ R
  have hM'_eq : M' = Matroid.vectorMatroid K (W.mkQ ∘ v₁) R := by
    dsimp [M', M₁]
    rw [Matroid.vectorMatroid_contract, Matroid.vectorMatroid_restrict K _ hR_sub, hCW]
  have hM'_minor : M' ≤m M₁ := by
    obtain ⟨D, -, hD⟩ := (Matroid.restrict_isRestriction (M₁ ／ C) R
      (by simpa [M₁] using hR_sub)).exists_eq_delete
    change (M₁ ／ C) ↾ R ≤m M₁
    rw [hD]
    exact Matroid.contract_delete_isMinor M₁ C D
  have hπ₁_injR : ∀ i : Fin m, π₁ (v₁ (injR i)) = v i := fun i ↦ by
    change π₁ (A ⟨i.1, _⟩) = v i
    rw [hA_v i]; rfl
  let M_R := Matroid.vectorMatroid K (W.mkQ ∘ v₁) R
  have hMRE : M_R.E = R := Matroid.vectorMatroid_ground K (W.mkQ ∘ v₁) R
  let eR : (Matroid.vectorMatroid K v Set.univ).E ≃ M_R.E :=
    (Equiv.Set.univ (Fin m)).trans ((Equiv.ofInjective injR injR.injective).trans
      { toFun := fun x ↦ ⟨x.1, Eq.mpr (congrArg (x.1 ∈ ·) hMRE) x.2⟩
        invFun := fun x ↦ ⟨x.1, Eq.mp (congrArg (x.1 ∈ ·) hMRE) x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
  have heR_val : ∀ x : (Matroid.vectorMatroid K v Set.univ).E, (eR x : Fin (r - 1) ⊕ Fin (r - 1)) =
      injR x.1 := fun _ ↦ rfl
  have hIso_R : (Matroid.vectorMatroid K v Set.univ).Iso M_R := by
    refine Matroid.Iso.ofForallIndep eR fun I ↦ ?_
    have himgR : Subtype.val '' (eR '' I) ⊆ R := by
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      exact Eq.mp (congrArg (_ ∈ ·) hMRE) (eR x).2
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn,
      Matroid.vectorMatroid_indep_iff_linearIndepOn,
      and_iff_right (subset_univ _), and_iff_right himgR]
    rw [linearIndepOn_of_ker_eq W.mkQ π₁ (Submodule.ker_mkQ W) v₁]
    have himg : (Subtype.val '' (eR '' I) : Set (Fin (r - 1) ⊕ Fin (r - 1))) =
        injR '' (Subtype.val '' I) := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, hy⟩
        exact ⟨x.1, ⟨x, hxI, rfl⟩, by rw [← hy, heR_val]⟩
      · rintro ⟨i, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨eR x, ⟨x, hxI, rfl⟩, heR_val x⟩
    rw [himg]
    exact linearIndependent_equiv' (Equiv.Set.image injR (Subtype.val '' I) injR.injective)
      (f := fun y : ↑(injR '' (Subtype.val '' I)) ↦ (π₁ ∘ v₁) y.1)
      (g := fun x : ↑(Subtype.val '' I) ↦ v x.1)
      (funext fun ⟨_, i, _, rfl⟩ ↦ by
        change π₁ (v₁ (injR _)) = _; exact hπ₁_injR _)
  have hIso : (Matroid.vectorMatroid K v Set.univ).Iso M' := hM'_eq.symm ▸ hIso_R
  exact ⟨r, M₁, hr_ge, ⟨Set.finite_univ⟩, hrankM₁,
    Matroid.vectorMatroid_isRepresentableOver K v₁ Set.univ,
    hH0_hyp, hH1_hyp, hH0_ind, hH1_ind, ⟨M', hM'_minor, ⟨hIso.symm⟩⟩⟩

/-- **Mayhew–Newman–Whittle (2009) Lemma 2.2** (`final2.tex:1950`, constructive proof over any
field `K`): for any finite `K`-representable matroid `M` and `n : ℕ`, there exists `r ≥ max n 3`
and a finite `K`-representable matroid `M₁` of rank `r`, partitioned into two disjoint independent
hyperplanes `Set.range Sum.inl` and `Set.range Sum.inr`, such that `M₁.HasIsoMinor M`. -/
theorem exists_partition_two_indep_hyperplanes_hasIsoMinor
    {K α : Type*} [Field K] {M : Matroid α} [M.Finite]
    (hM : M.IsRepresentableOver K) (n : ℕ) :
    ∃ (r : ℕ) (M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))),
      max n 3 ≤ r ∧ M₁.Finite ∧ M₁.rank = r ∧ M₁.IsRepresentableOver K ∧
        M₁.IsHyperplane (Set.range Sum.inl) ∧ M₁.IsHyperplane (Set.range Sum.inr) ∧
        M₁.Indep (Set.range Sum.inl) ∧ M₁.Indep (Set.range Sum.inr) ∧
        M₁.HasIsoMinor M := by
  obtain ⟨v, ⟨hIso⟩⟩ := matroid_iso_finVecMatroid hM
  obtain ⟨r, M₁, hr, hfin, hrank, hrep, hH0, hH1, hi0, hi1, hmin⟩ :=
    exists_partition_of_finVec v n
  exact ⟨r, M₁, hr, hfin, hrank, hrep, hH0, hH1, hi0, hi1,
    (Matroid.Iso.hasIsoMinor_iff_right hIso.symm).mp hmin⟩

end MNWLemma22

end Papers.arxiv_1401_0500
