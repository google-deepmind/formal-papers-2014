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

public import Papers.arxiv_1401_0500.ExcludedMinorsBuild

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 7 Base: Sequential Placement, One-Shot Lemma, and `{e, f}` Independence

This module builds on `ExcludedMinorsBuild` to prove the sequential-placement and `{e, f}`
independence lemmas of Chapter 7 of Amanda Cameron's *"Kinser inequalities and related matroids"*
(`final2.tex:1949-2017`) inside `namespace Papers.«arxiv-1401.0500»` under standard Lean axioms:

- **Ground-set & part spans**: `ch7EmbedM1`, `ch7LexEquiv`, `ch7VecFromSeq`,
  `ch7_part_linearIndependent_and_span`, `ch7_mem_part_notMem_other_span`.
- **One-shot & `{e, f}` independence**: `ch7_nonEF_indep_of_ncard_le`,
  `ch7_span_X_le_implies_part`, `ch7_e_f_notMem_span_nonEF`, and
  `ch7_indep_nonEF_union_ef_iff`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Ground-Set Projection and Placement Ordering -/

section PlacementSetup

/-- Map `Fin (r - 1) ⊕ Fin (r - 1)` into `ExcludedMinorElem n r` identifying `Set.range Sum.inl`
with `H_0` and `Set.range Sum.inr` with `H_{n-1}`. -/
def ch7EmbedM1 (n r : ℕ) (hn : 2 ≤ n) :
    Fin (r - 1) ⊕ Fin (r - 1) ↪ ExcludedMinorElem n r where
  toFun := Sum.elim (fun a ↦ Sum.inl (⟨0, by omega⟩, a))
    (fun b ↦ Sum.inl (⟨n - 1, by omega⟩, b))
  inj' := by
    rintro (a | a) (b | b) h
    · cases Sum.inl.inj h; rfl
    · have := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.1.1) (Sum.inl.inj h)
      dsimp at this; omega
    · have := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.1.1) (Sum.inl.inj h)
      dsimp at this; omega
    · cases Sum.inl.inj h; rfl

/-- Evaluation of `ch7EmbedM1` on `Sum.inl`. -/
@[simp] theorem ch7EmbedM1_inl (n r : ℕ) (hn : 2 ≤ n) (a : Fin (r - 1)) :
    ch7EmbedM1 n r hn (Sum.inl a) = Sum.inl (⟨0, by omega⟩, a) := by
  unfold ch7EmbedM1; rfl

/-- Evaluation of `ch7EmbedM1` on `Sum.inr`. -/
@[simp] theorem ch7EmbedM1_inr (n r : ℕ) (hn : 2 ≤ n) (b : Fin (r - 1)) :
    ch7EmbedM1 n r hn (Sum.inr b) = Sum.inl (⟨n - 1, by omega⟩, b) := by
  unfold ch7EmbedM1; rfl

/-- Image of `Set.range Sum.inl` under `ch7EmbedM1` is `H_0`. -/
theorem ch7EmbedM1_image_inl (n r : ℕ) (hn : 2 ≤ n) :
    ch7EmbedM1 n r hn '' Set.range Sum.inl = excludedMinorPart n r ⟨0, by omega⟩ := by
  ext x; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mem_excludedMinorPart_iff]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩

/-- Image of `Set.range Sum.inr` under `ch7EmbedM1` is `H_{n-1}`. -/
theorem ch7EmbedM1_image_inr (n r : ℕ) (hn : 2 ≤ n) :
    ch7EmbedM1 n r hn '' Set.range Sum.inr = excludedMinorPart n r ⟨n - 1, by omega⟩ := by
  ext x; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mem_excludedMinorPart_iff]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩

/-- Pullback of a subset `I : Set (ExcludedMinorElem n r)` to `Fin (r - 1) ⊕ Fin (r - 1)`. -/
def ch7PullM1 (n r : ℕ) (hn : 2 ≤ n) (I : Set (ExcludedMinorElem n r)) :
    Set (Fin (r - 1) ⊕ Fin (r - 1)) :=
  ch7EmbedM1 n r hn ⁻¹' I

/-- Membership characterization for `ch7PullM1`. -/
@[simp] theorem mem_ch7PullM1_iff {n r : ℕ} {hn : 2 ≤ n} {I : Set (ExcludedMinorElem n r)}
    {u : Fin (r - 1) ⊕ Fin (r - 1)} :
    u ∈ ch7PullM1 n r hn I ↔ ch7EmbedM1 n r hn u ∈ I :=
  Iff.rfl

/-- Elements of `ExcludedMinorElem n r` placed inside `H_0` and `H_{n-1}` match `range ch7EmbedM1`.
-/
theorem ch7EmbedM1_range (n r : ℕ) (hn : 2 ≤ n) :
    Set.range (ch7EmbedM1 n r hn) =
      excludedMinorPart n r ⟨0, by omega⟩ ∪ excludedMinorPart n r ⟨n - 1, by omega⟩ := by
  ext x; simp only [Set.mem_range, Set.mem_union, mem_excludedMinorPart_iff]
  constructor
  · rintro ⟨a | b, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩

/-- Lexicographic linear equivalence `Fin (n - 2) × Fin (r - 1) ≃ Fin ((n - 2) * (r - 1))`
assuming `2 ≤ r`. -/
def ch7LexEquiv (n r : ℕ) (hr : 2 ≤ r) :
    Fin (n - 2) × Fin (r - 1) ≃ Fin ((n - 2) * (r - 1)) where
  toFun p := ⟨p.1.1 * (r - 1) + p.2.1, by
    have h1 : p.1.1 + 1 ≤ n - 2 := p.1.2
    have h2 : p.2.1 < r - 1 := p.2.2
    nlinarith⟩
  invFun m := (⟨m.1 / (r - 1), Nat.div_lt_of_lt_mul (by linarith [m.2])⟩,
    ⟨m.1 % (r - 1), Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    ext <;> dsimp
    · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_add_mod_of_lt p.2.2]
  right_inv m := by
    ext; dsimp
    have h := Nat.div_add_mod m.1 (r - 1)
    linarith

/-- Order characterization of `ch7LexEquiv`. -/
theorem ch7LexEquiv_lt_iff {n r : ℕ} (hr : 2 ≤ r) (p q : Fin (n - 2) × Fin (r - 1)) :
    ch7LexEquiv n r hr p < ch7LexEquiv n r hr q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  simp only [ch7LexEquiv, Equiv.coe_fn_mk, Fin.lt_def, Fin.ext_iff]
  constructor
  · intro h
    by_cases h1 : p.1.1 < q.1.1
    · exact Or.inl h1
    · have hge : q.1.1 ≤ p.1.1 := Nat.le_of_not_lt h1
      have hlt : q.1.1 * (r - 1) ≤ p.1.1 * (r - 1) := Nat.mul_le_mul_right _ hge
      have hle_eq : p.1.1 ≤ q.1.1 := by
        by_contra hgt
        have h1' : q.1.1 + 1 ≤ p.1.1 := Nat.lt_of_not_le hgt
        nlinarith [p.2.2, q.2.2]
      have heq : p.1.1 = q.1.1 := le_antisymm hle_eq hge
      rw [heq] at h
      exact Or.inr ⟨heq, by omega⟩
  · rintro (h1 | ⟨heq, h2⟩)
    · have h1' : p.1.1 + 1 ≤ q.1.1 := h1
      nlinarith [p.2.2, q.2.2]
    · rw [heq]; omega

/-- Distinct `k ≠ j` (`5 ≤ n`) always produce incomparable `ch7ComplPair` sets. -/
theorem ch7ComplPair_not_subset_of_ne {n r : ℕ} (hn : 5 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    ¬ ch7ComplPair n r j ⊆ ch7ComplPair n r k := by
  intro hsub
  have hmem : ∀ a : Fin n, a ≠ j → a ≠ ch7Next j → Sum.inl a ∈ ch7ComplPair n r k :=
    fun a haj hanj ↦ hsub (mem_ch7ComplPair_iff.mpr
      ⟨fun h ↦ haj (Sum.inl.inj h), fun h ↦ hanj (Sum.inl.inj h)⟩)
  have hk0 : Sum.inl k ∉ ch7ComplPair n r k := fun h ↦ (mem_ch7ComplPair_iff.mp h).1 rfl
  have hk1 : Sum.inl (ch7Next k) ∉ ch7ComplPair n r k :=
    fun h ↦ (mem_ch7ComplPair_iff.mp h).2 rfl
  have h1 : k = ch7Next j := by
    by_contra hne
    exact hk0 (hmem k hjk.symm hne)
  have h2 : ch7Next k = j ∨ ch7Next k = ch7Next j := by
    by_contra hnot
    push Not at hnot
    exact hk1 (hmem (ch7Next k) hnot.1 hnot.2)
  rcases h2 with h2a | h2b
  · have hv := congrArg Fin.val (h1 ▸ h2a : ch7Next (ch7Next j) = j)
    rw [ch7Next_val, ch7Next_val] at hv
    have hjlt := j.2
    by_cases ha : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt ha] at hv
      by_cases hb : j.1 + 2 < n
      · rw [Nat.mod_eq_of_lt hb] at hv; omega
      · have hbn : j.1 + 2 = n := by omega
        rw [show j.1 + 1 + 1 = n by omega, Nat.mod_self] at hv; omega
    · have hjn : j.1 + 1 = n := by omega
      rw [hjn, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · exact ch7Next_ne (by omega) k (h2b.trans h1.symm)

end PlacementSetup

/-! ### Part Independence, Non-`{e, f}` Independence, and One-Shot Lemma -/

section PlacementLemmas

/-- Inclusion of `Fin (n - 2) × Fin (r - 1)` into middle parts `H_1, ..., H_{n-2}`. -/
def midPartElem (n r : ℕ) (hn : 5 ≤ n) (p : Fin (n - 2) × Fin (r - 1)) :
    ExcludedMinorElem n r :=
  Sum.inl (⟨p.1.1 + 1, by omega⟩, p.2)

/-- Evaluation of `midPartElem`. -/
@[simp] theorem midPartElem_apply (n r : ℕ) (hn : 5 ≤ n) (p : Fin (n - 2) × Fin (r - 1)) :
    midPartElem n r hn p = Sum.inl (⟨p.1.1 + 1, by omega⟩, p.2) := by
  unfold midPartElem; rfl

/-- `midPartElem` is injective. -/
theorem midPartElem_inj {n r : ℕ} (hn : 5 ≤ n) : Injective (midPartElem n r hn) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 := Sum.inl.inj h
  have h1 := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.1.1) h0
  have h2 := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.2) h0
  change a₁.1 + 1 = a₂.1 + 1 at h1
  change b₁ = b₂ at h2
  exact Prod.ext (Fin.ext (Nat.succ.inj h1)) h2

/-- Assemble a vector assignment on `ExcludedMinorElem n r` from `wM` (`H_0 ∪ H_{n-1}`),
a sequential middle-part sequence `y`, and `{e, f}` vectors `e_vec, f_vec`. -/
def ch7VecFromSeq {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) : ExcludedMinorElem n r → V
  | Sum.inl (k, j) =>
    if hk0 : k.1 = 0 then wM (Sum.inl j)
    else if hkl : k.1 = n - 1 then wM (Sum.inr j)
    else y (ch7LexEquiv n r hr (⟨k.1 - 1, by omega⟩, j))
  | Sum.inr false => e_vec
  | Sum.inr true => f_vec

/-- Value of `ch7VecFromSeq` on `H_0`. -/
@[simp] theorem ch7VecFromSeq_inl_zero {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) (j : Fin (r - 1)) :
    ch7VecFromSeq hn hr wM y e_vec f_vec (Sum.inl (⟨0, by omega⟩, j)) = wM (Sum.inl j) := by
  simp [ch7VecFromSeq]

/-- Value of `ch7VecFromSeq` on `H_{n-1}`. -/
@[simp] theorem ch7VecFromSeq_inl_last {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) (j : Fin (r - 1)) :
    ch7VecFromSeq hn hr wM y e_vec f_vec (Sum.inl (⟨n - 1, by omega⟩, j)) =
      wM (Sum.inr j) := by
  simp [ch7VecFromSeq, show n - 1 ≠ 0 by omega]

/-- Value of `ch7VecFromSeq` on `e`. -/
@[simp] theorem ch7VecFromSeq_e {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) :
    ch7VecFromSeq hn hr wM y e_vec f_vec (excludedMinorE n r) = e_vec := by
  rw [excludedMinorE_def]; rfl

/-- Value of `ch7VecFromSeq` on `f`. -/
@[simp] theorem ch7VecFromSeq_f {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) :
    ch7VecFromSeq hn hr wM y e_vec f_vec (excludedMinorF n r) = f_vec := by
  rw [excludedMinorF_def]; rfl

/-- Value of `ch7VecFromSeq` on `midPartElem p`. -/
theorem ch7VecFromSeq_mid {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) (p : Fin (n - 2) × Fin (r - 1)) :
    ch7VecFromSeq hn hr wM y e_vec f_vec (midPartElem n r hn p) =
      y (ch7LexEquiv n r hr p) := by
  have hkl : p.1.1 + 1 ≠ n - 1 := by have := p.1.2; omega
  dsimp [midPartElem, ch7VecFromSeq]
  split_ifs with h
  · exact absurd h hkl
  · rfl

/-- For any sequential free placement `y` in `U_k = span K (G '' ch7ComplPair n r k)`
(`1 ≤ k ≤ n - 2`) over `range wM ∪ range G`, each `H_k` (`k : Fin n`) is linearly independent
and spans `span K (G '' ch7ComplPair n r k)`. -/
theorem ch7_part_linearIndependent_and_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    (hH0_ind : M₁.Indep (Set.range Sum.inl)) (hH1_ind : M₁.Indep (Set.range Sum.inr))
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V} (hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ)
    {G : Fin n ⊕ Fin (r - n + 1) → V} (hG_li : LinearIndependent K G)
    (hG_P0 : span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = span K (wM '' Set.range Sum.inl))
    (hG_P1 : span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) =
      span K (wM '' Set.range Sum.inr))
    {y : Fin ((n - 2) * (r - 1)) → V} {e_vec f_vec : V}
    (hy : ∀ p : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨p.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p})
        (y (ch7LexEquiv n r (by omega) p))) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    ∀ k : Fin n,
      LinearIndependent K (fun j : Fin (r - 1) ↦ w (Sum.inl (k, j))) ∧
        span K (w '' excludedMinorPart n r k) = span K (G '' ch7ComplPair n r k) := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  intro w k
  have hfinU : ∀ u : Fin n,
      Module.finrank K ↥(span K (G '' ch7ComplPair n r u)) = r - 1 := fun u ↦ by
    have hli := (hG_li.linearIndepOn (ch7ComplPair n r u)).linearIndepOn_id
    have heq : G '' ch7ComplPair n r u = Set.range fun x : ch7ComplPair n r u ↦ G x.1 :=
      Set.image_eq_range G _
    rw [heq, finrank_span_set_eq_ncard hli, ← heq,
      Set.ncard_image_of_injective _ hG_li.injective, ch7ComplPair_ncard (by omega) hnr]
  by_cases hk0 : k.1 = 0
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq]
    have hli0 : LinearIndependent K (fun j : Fin (r - 1) ↦ wM (Sum.inl j)) := by
      have h1 := hH0_ind
      rw [hMwM, Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)] at h1
      let e : ↑(Set.range (Sum.inl : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) ≃ Fin (r - 1) :=
        (Equiv.ofInjective Sum.inl Sum.inl_injective).symm
      exact h1.comp e.symm e.symm.injective
    refine ⟨by simpa [w] using hli0, ?_⟩
    rw [hG_P0]; congr 1; ext v
    simp only [Set.mem_image, mem_excludedMinorPart_iff]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Sum.inl j, ⟨j, rfl⟩, (ch7VecFromSeq_inl_zero hn (by omega) wM y e_vec f_vec j).symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Sum.inl (⟨0, by omega⟩, j), ⟨j, rfl⟩,
        ch7VecFromSeq_inl_zero hn (by omega) wM y e_vec f_vec j⟩
  · by_cases hkl : k.1 = n - 1
    · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hkl
      rw [hkeq]
      have hli1 : LinearIndependent K (fun j : Fin (r - 1) ↦ wM (Sum.inr j)) := by
        have h1 := hH1_ind
        rw [hMwM, Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)] at h1
        let e : ↑(Set.range (Sum.inr : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) ≃ Fin (r - 1) :=
          (Equiv.ofInjective Sum.inr Sum.inr_injective).symm
        exact h1.comp e.symm e.symm.injective
      refine ⟨by simpa [w] using hli1, ?_⟩
      rw [hG_P1]; congr 1; ext v
      simp only [Set.mem_image, mem_excludedMinorPart_iff]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨Sum.inr j, ⟨j, rfl⟩, (ch7VecFromSeq_inl_last hn (by omega) wM y e_vec f_vec j).symm⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨Sum.inl (⟨n - 1, by omega⟩, j), ⟨j, rfl⟩,
          ch7VecFromSeq_inl_last hn (by omega) wM y e_vec f_vec j⟩
    · let i : Fin (n - 2) := ⟨k.1 - 1, by omega⟩
      have hi_eq : (⟨i.1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [i]; omega)
      let f : Fin (r - 1) → V := fun j ↦ y (ch7LexEquiv n r (by omega) (i, j))
      have hf_eq : (fun j : Fin (r - 1) ↦ w (Sum.inl (k, j))) = f := funext fun j ↦ by
        dsimp [w, ch7VecFromSeq, f]
        split_ifs
        rfl
      have hf_li : LinearIndependent K f := by
        refine linearIndependent_iff_finset_linearIndependent.mpr fun s ↦ ?_
        induction s using Finset.strongInduction with
        | H s ih =>
          by_cases hs : s = ∅
          · subst hs; simp
          · obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image s (fun j ↦ j.1)
              (Finset.nonempty_iff_ne_empty.mpr hs)
            have hli_sub := ih (s.erase j_max) (Finset.erase_ssubset hj_mem)
            have hprev : f '' (s.erase j_max : Set (Fin (r - 1))) ⊆
                Set.range wM ∪ Set.range G ∪
                  y '' {m : Fin ((n - 2) * (r - 1)) |
                    m < ch7LexEquiv n r (by omega) (i, j_max)} := by
              rintro _ ⟨j, hj, rfl⟩
              have hj_s := (Finset.mem_erase.mp hj).2
              have hj_ne := (Finset.mem_erase.mp hj).1
              have hj_lt : j < j_max := lt_of_le_of_ne (hj_max j hj_s) hj_ne
              exact Or.inr ⟨ch7LexEquiv n r (by omega) (i, j),
                (ch7LexEquiv_lt_iff (by omega) (i, j) (i, j_max)).mpr (Or.inr ⟨rfl, hj_lt⟩), rfl⟩
            have hnot : f j_max ∉ span K (f '' (s.erase j_max : Set (Fin (r - 1)))) := by
              intro hmem
              have hle := (hy (i, j_max)).le_span_of_mem_span hprev hmem
              rw [hi_eq] at hle
              have hfr := Submodule.finrank_mono hle
              have hcard : Module.finrank K ↥(span K (f '' (s.erase j_max : Set (Fin (r - 1))))) ≤
                  (s.erase j_max).card :=
                (finrank_span_le_ncard _ (Set.toFinite _)).trans <|
                  (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])
              have hlt : (s.erase j_max).card < r - 1 := by
                have h1 := Finset.card_le_univ s
                rw [Fintype.card_fin] at h1
                have h2 := Finset.card_erase_lt_of_mem hj_mem
                omega
              rw [hfinU k] at hfr; omega
            have heq : (s : Set (Fin (r - 1))) = insert j_max (s.erase j_max : Set _) := by
              rw [← Finset.coe_insert, Finset.insert_erase hj_mem]
            change LinearIndepOn K f (s : Set (Fin (r - 1)))
            rw [heq, linearIndepOn_insert (Finset.notMem_erase j_max s)]
            exact ⟨hli_sub, hnot⟩
      refine ⟨hf_eq ▸ hf_li, ?_⟩
      have himg : w '' excludedMinorPart n r k = Set.range f := by
        ext v; simp only [Set.mem_image, mem_excludedMinorPart_iff, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, (congrFun hf_eq j).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨Sum.inl (k, j), ⟨j, rfl⟩, congrFun hf_eq j⟩
      rw [himg]
      refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_)) ?_
      · exact hi_eq ▸ (hy (i, j)).mem
      · rw [finrank_span_eq_card hf_li, Fintype.card_fin, hfinU k]

/-- Dimension of the span of `G '' ch7ComplPair n r u` equals `r - 1`. -/
theorem ch7_finrank_complPair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r) {G : Fin n ⊕ Fin (r - n + 1) → V}
    (hG_li : LinearIndependent K G) (u : Fin n) :
    Module.finrank K ↥(span K (G '' ch7ComplPair n r u)) = r - 1 := by
  have hli := (hG_li.linearIndepOn (ch7ComplPair n r u)).linearIndepOn_id
  have heq : G '' ch7ComplPair n r u = Set.range fun x : ch7ComplPair n r u ↦ G x.1 :=
    Set.image_eq_range G _
  rw [heq, finrank_span_set_eq_ncard hli, ← heq,
    Set.ncard_image_of_injective _ hG_li.injective, ch7ComplPair_ncard (by omega) hnr]

/-- Any point placed in `H_j` lies outside `U_k = span K (G '' ch7ComplPair n r k)` for `j ≠ k`.
-/
theorem ch7_mem_part_notMem_other_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V} {G : Fin n ⊕ Fin (r - n + 1) → V}
    (hG_li : LinearIndependent K G)
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → V} {e_vec f_vec : V}
    (hy : ∀ p : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨p.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p})
        (y (ch7LexEquiv n r (by omega) p)))
    {j k : Fin n} (hjk : j ≠ k) {x : ExcludedMinorElem n r}
    (hx : x ∈ excludedMinorPart n r j) :
    ch7VecFromSeq hn (by omega) wM y e_vec f_vec x ∉ span K (G '' ch7ComplPair n r k) := by
  have hr : 5 ≤ r := le_trans hn hnr
  obtain ⟨a, rfl⟩ := (mem_excludedMinorPart_iff).mp hx
  by_cases hj0 : j.1 = 0
  · have hk0 : k.1 ≠ 0 := fun h ↦ hjk (Fin.ext (hj0.trans h.symm))
    dsimp [ch7VecFromSeq]; rw [ite_eq_left_iff.mpr fun h ↦ (h hj0).elim]
    exact havoid0 a k hk0
  · by_cases hjl : j.1 = n - 1
    · have hkl : k.1 ≠ n - 1 := fun h ↦ hjk (Fin.ext (hjl.trans h.symm))
      dsimp [ch7VecFromSeq]
      rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim, dite_eq_left_iff.mpr fun h ↦ (h hjl).elim]
      exact havoid1 a k hkl
    · let p : Fin (n - 2) × Fin (r - 1) := (⟨j.1 - 1, by omega⟩, a)
      have hp_eq : (⟨p.1.1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [p]; omega)
      have hval : ch7VecFromSeq hn (by omega) wM y e_vec f_vec (Sum.inl (j, a)) =
          y (ch7LexEquiv n r (by omega) p) := by
        dsimp [ch7VecFromSeq]
        split_ifs
        rfl
      rw [hval]
      intro hmem
      have hsubG : G '' ch7ComplPair n r k ⊆
          Set.range wM ∪ Set.range G ∪
            y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p} := by
        rintro _ ⟨u, _, rfl⟩; exact Or.inl (Or.inr ⟨u, rfl⟩)
      have hle := (hy p).le_span_of_mem_span hsubG hmem
      rw [hp_eq, span_image_le_iff_of_linearIndependent hG_li] at hle
      exact ch7ComplPair_not_subset_of_ne hn hjk hle

/-- Agreement of `ch7VecFromSeq` and `wM` on `ch7EmbedM1`. -/
theorem ch7Vec_ch7EmbedM1 {V : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → V) (y : Fin ((n - 2) * (r - 1)) → V)
    (e_vec f_vec : V) (z : Fin (r - 1) ⊕ Fin (r - 1)) :
    ch7VecFromSeq hn hr wM y e_vec f_vec (ch7EmbedM1 n r (by omega) z) = wM z := by
  rcases z with a | b
  · exact ch7VecFromSeq_inl_zero hn hr wM y e_vec f_vec a
  · exact ch7VecFromSeq_inl_last hn hr wM y e_vec f_vec b

/-- Decomposition of elements in `excludedMinorNonEF n r` into `range (ch7EmbedM1 n r _)` or
`midPartElem`. -/
theorem nonEF_mem_decompose {n r : ℕ} (hn : 5 ≤ n) (_hr : 2 ≤ r)
    {x : ExcludedMinorElem n r} (hx : x ∈ excludedMinorNonEF n r) :
    x ∈ Set.range (ch7EmbedM1 n r (by omega)) ∨
      ∃ p : Fin (n - 2) × Fin (r - 1), midPartElem n r hn p = x := by
  obtain ⟨⟨k, j⟩, rfl⟩ := (mem_excludedMinorNonEF_iff).mp hx
  by_cases hk0 : k.1 = 0
  · refine Or.inl ⟨Sum.inl j, ?_⟩
    have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq]; rfl
  · by_cases hkl : k.1 = n - 1
    · refine Or.inl ⟨Sum.inr j, ?_⟩
      have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hkl
      rw [hkeq]; rfl
    · refine Or.inr ⟨(⟨k.1 - 1, by omega⟩, j), ?_⟩
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)

/-- For any subset `I ⊆ E \ {e, f}` of cardinality at most `r`, `w` is linearly independent on `I`
iff `ch7PullM1 n r _ I` is independent in `M₁`. -/
theorem ch7_nonEF_indep_of_ncard_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V} (hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ)
    {G : Fin n ⊕ Fin (r - n + 1) → V} (hG_li : LinearIndependent K G)
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → V} {e_vec f_vec : V}
    (hy : ∀ p : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨p.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p})
        (y (ch7LexEquiv n r (by omega) p)))
    {I : Set (ExcludedMinorElem n r)} (hI_sub : I ⊆ excludedMinorNonEF n r)
    (hI_card : I.ncard ≤ r) :
    LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_vec f_vec) I ↔
      M₁.Indep (ch7PullM1 n r (by omega) I) := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  constructor
  · intro hli
    rw [hMwM, Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
    let emb := ch7EmbedM1 n r (by omega)
    let f_inj : ch7PullM1 n r (by omega) I → I := fun z ↦ ⟨emb z.1, z.2⟩
    have hf_inj : Injective f_inj := fun _ _ h ↦
      Subtype.ext (emb.injective (congrArg Subtype.val h))
    have hcomp : (fun z : ch7PullM1 n r (by omega) I ↦ wM z.1) =
        (fun x : I ↦ w x.1) ∘ f_inj := funext fun z ↦
      (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec z.1).symm
    change LinearIndependent K (fun z : ch7PullM1 n r (by omega) I ↦ wM z.1)
    rw [hcomp]
    exact hli.comp f_inj hf_inj
  · intro hM1
    rw [hMwM, Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
      at hM1
    let emb := ch7EmbedM1 n r (by omega)
    let prefixSet : ℕ → Set (ExcludedMinorElem n r) := fun m ↦
      I ∩ (Set.range emb ∪
        {x | ∃ p : Fin (n - 2) × Fin (r - 1), midPartElem n r hn p = x ∧
          (ch7LexEquiv n r (by omega) p).1 < m})
    have hpref : ∀ m ≤ (n - 2) * (r - 1), LinearIndepOn K w (prefixSet m) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hzero : prefixSet 0 = emb '' (ch7PullM1 n r (by omega) I) := by
          ext x
          constructor
          · rintro ⟨hxI, ⟨u, rfl⟩ | ⟨p, _, hp⟩⟩
            · exact ⟨u, hxI, rfl⟩
            · omega
          · rintro ⟨u, huI, rfl⟩
            exact ⟨huI, Or.inl ⟨u, rfl⟩⟩
        rw [hzero]
        change LinearIndepOn K w (emb '' ch7PullM1 n r (by omega) I)
        let f_emb : (emb '' ch7PullM1 n r (by omega) I) ≃ ch7PullM1 n r (by omega) I :=
          (Equiv.Set.image emb (ch7PullM1 n r (by omega) I) emb.injective).symm
        change LinearIndependent K (fun x : ↑(emb '' ch7PullM1 n r (by omega) I) ↦ w x.1)
        have hce : (fun x : ↑(emb '' ch7PullM1 n r (by omega) I) ↦ w x.1) =
            (fun z : ↑(ch7PullM1 n r (by omega) I) ↦ wM z.1) ∘ f_emb := funext fun x ↦ by
          have hx_eq : emb (f_emb x).1 = x.1 :=
            congrArg Subtype.val ((Equiv.Set.image emb (ch7PullM1 n r (by omega) I)
              emb.injective).apply_symm_apply x)
          rw [← hx_eq]; exact ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec _
        rw [hce]
        exact hM1.comp f_emb f_emb.injective
      | succ m ih =>
        intro hm_succ
        have hm : m < (n - 2) * (r - 1) := hm_succ
        have ih' := ih (le_of_lt hm)
        let mFin : Fin ((n - 2) * (r - 1)) := ⟨m, hm⟩
        let p := (ch7LexEquiv n r (by omega)).symm mFin
        let x := midPartElem n r hn p
        have hpm : (ch7LexEquiv n r (by omega) p).1 = m := by
          simp [p, mFin]
        by_cases hxI : x ∈ I
        · have hsucc_eq : prefixSet (m + 1) = insert x (prefixSet m) := by
            ext z
            simp only [prefixSet, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
              Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
            constructor
            · rintro ⟨hzI, hzr | ⟨q, rfl, hq | hq⟩⟩
              · exact Or.inr ⟨hzI, Or.inl hzr⟩
              · exact Or.inr ⟨hzI, Or.inr ⟨q, rfl, hq⟩⟩
              · have hqm : ch7LexEquiv n r (by omega) q = mFin := Fin.ext hq
                have hqp : q = p := by simp [p, ← hqm]
                exact Or.inl (by rw [hqp])
            · rintro (rfl | ⟨hzI, hzr | ⟨q, rfl, hq⟩⟩)
              · exact ⟨hxI, Or.inr ⟨p, rfl, Or.inr hpm⟩⟩
              · exact ⟨hzI, Or.inl hzr⟩
              · exact ⟨hzI, Or.inr ⟨q, rfl, Or.inl hq⟩⟩
          have hx_not : x ∉ prefixSet m := by
            rintro ⟨_, ⟨z, hz⟩ | ⟨q, hqp, hqm⟩⟩
            · rcases z with a | b
              · have h1 := congrArg (fun u : Fin n × Fin (r - 1) ↦ u.1.1) (Sum.inl.inj hz)
                dsimp [emb, x, midPartElem] at h1; omega
              · have h1 := congrArg (fun u : Fin n × Fin (r - 1) ↦ u.1.1) (Sum.inl.inj hz)
                dsimp [emb, x, midPartElem] at h1; have := p.1.2; omega
            · have hqp' := midPartElem_inj hn hqp
              rw [hqp'] at hqm
              omega
          rw [hsucc_eq, linearIndepOn_insert hx_not]
          refine ⟨ih', fun hmem ↦ ?_⟩
          have hprev_sub : w '' prefixSet m ⊆
              Set.range wM ∪ Set.range G ∪
                y '' {t : Fin ((n - 2) * (r - 1)) | t < ch7LexEquiv n r (by omega) p} := by
            rintro _ ⟨z, ⟨_, ⟨u, rfl⟩ | ⟨q, rfl, hqm⟩⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨u, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm⟩)
            · refine Or.inr ⟨ch7LexEquiv n r (by omega) q, ?_, ?_⟩
              · exact Fin.lt_def.mpr (lt_of_lt_of_eq hqm hpm.symm)
              · exact (ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec q).symm
          have hwx_eq : w x = y (ch7LexEquiv n r (by omega) p) :=
            ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec p
          have hle := (hy p).le_span_of_mem_span hprev_sub (hwx_eq ▸ hmem)
          let k : Fin n := ⟨p.1.1 + 1, by omega⟩
          have hfinUk : Module.finrank K ↥(span K (G '' ch7ComplPair n r k)) = r - 1 :=
            ch7_finrank_complPair hn hnr hG_li k
          have hfr : r - 1 ≤ Module.finrank K ↥(span K (w '' prefixSet m)) := by
            rw [← hfinUk]
            exact Submodule.finrank_mono hle
          have hcard_pref : (prefixSet m).ncard ≤ r - 1 := by
            have hss : prefixSet m ⊂ I :=
              Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun heq ↦ hx_not (heq ▸ hxI)⟩
            have hlt := Set.ncard_lt_ncard hss (Set.toFinite I)
            omega
          have hcard_span : Module.finrank K ↥(span K (w '' prefixSet m)) ≤
              (prefixSet m).ncard :=
            (finrank_span_le_ncard _ (Set.toFinite _)).trans
              (Set.ncard_image_le (Set.toFinite _))
          have hspan_eq : span K (G '' ch7ComplPair n r k) = span K (w '' prefixSet m) :=
            Submodule.eq_of_le_of_finrank_eq hle (by rw [hfinUk]; omega)
          have hpref_sub_Hk : prefixSet m ⊆ excludedMinorPart n r k := by
            intro z hz
            obtain ⟨⟨j, a⟩, hj⟩ := mem_excludedMinorNonEF_iff.mp (hI_sub hz.1)
            have hzj : z ∈ excludedMinorPart n r j := mem_excludedMinorPart_iff.mpr ⟨a, hj.symm⟩
            by_cases hjk : j = k
            · exact hjk ▸ hzj
            · exfalso
              have hnot := ch7_mem_part_notMem_other_span hn hnr hG_li havoid0 havoid1
                (e_vec := e_vec) (f_vec := f_vec) hy hjk hzj
              exact hnot (hspan_eq ▸ subset_span ⟨z, hz, rfl⟩)
          have hx_mem_Hk : x ∈ excludedMinorPart n r k := mem_excludedMinorPart_iff.mpr ⟨p.2, rfl⟩
          have hcard_le_Hk : (insert x (prefixSet m)).ncard ≤ (excludedMinorPart n r k).ncard :=
            Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hx_mem_Hk, hpref_sub_Hk⟩)
              (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hx_not (Set.toFinite _), excludedMinorPart_ncard]
            at hcard_le_Hk
          omega
        · have heq : prefixSet (m + 1) = prefixSet m := by
            ext z
            simp only [prefixSet, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
              Nat.lt_succ_iff_lt_or_eq]
            refine and_congr_right fun hzI ↦ or_congr_right ?_
            constructor
            · rintro ⟨q, rfl, hq | hq⟩
              · exact ⟨q, rfl, hq⟩
              · have hqm : ch7LexEquiv n r (by omega) q = mFin := Fin.ext hq
                have hqp : q = p := by simp [p, ← hqm]
                rw [hqp] at hzI
                exact absurd hzI hxI
            · rintro ⟨q, rfl, hq⟩
              exact ⟨q, rfl, Or.inl hq⟩
          rw [heq]
          exact ih'
    have hfull : prefixSet ((n - 2) * (r - 1)) = I := by
      ext x; simp only [prefixSet, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        and_iff_left_iff_imp]
      intro hx
      rcases nonEF_mem_decompose hn (by omega) (hI_sub hx) with h1 | ⟨p, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨p, rfl, (ch7LexEquiv n r (by omega) p).2⟩
    exact hfull ▸ hpref ((n - 2) * (r - 1)) le_rfl

/-- One-shot span characterization: if `A₀ ⊆ E \ {e, f}` has `A₀.ncard ≤ r - 1` and
`span K (G '' Set.range Sum.inr) ≤ span K (w '' A₀)`, then `A₀ = excludedMinorPart n r k` for
some `k : Fin n`. -/
theorem ch7_span_X_le_implies_part {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V}
    {P₀ P₁ : Submodule K V} (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {G : Fin n ⊕ Fin (r - n + 1) → V} (hG_li : LinearIndependent K G)
    (hG_Q : ∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
      (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
      (G (Sum.inr b)))
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → V} {e_vec f_vec : V}
    (hy : ∀ p : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨p.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p})
        (y (ch7LexEquiv n r (by omega) p)))
    {A₀ : Set (ExcludedMinorElem n r)} (hA₀_sub : A₀ ⊆ excludedMinorNonEF n r)
    (hA₀_card : A₀.ncard ≤ r - 1)
    (hX_le : span K (G '' Set.range Sum.inr) ≤
      span K (ch7VecFromSeq hn (by omega) wM y e_vec f_vec '' A₀)) :
    ∃ k : Fin n, A₀ = excludedMinorPart n r k := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let emb := ch7EmbedM1 n r (by omega)
  have hmain : ∀ m ≤ (n - 2) * (r - 1), ∀ J : Set (ExcludedMinorElem n r),
      J ⊆ excludedMinorNonEF n r → J.ncard ≤ r - 1 →
      span K (G '' Set.range Sum.inr) ≤ span K (w '' J) →
      J ⊆ Set.range emb ∪
        {z | ∃ p : Fin (n - 2) × Fin (r - 1), midPartElem n r hn p = z ∧
          (ch7LexEquiv n r (by omega) p).1 < m} →
      ∃ k : Fin n, J = excludedMinorPart n r k := by
    intro m
    induction m with
    | zero =>
      intro _ J _ hJ_card hJX hJ_sub
      have hJ_emb : J ⊆ Set.range emb := fun z hz ↦ by
        rcases hJ_sub hz with h1 | ⟨p, _, hp⟩
        · exact h1
        · omega
      let J' : Set (Fin (r - 1) ⊕ Fin (r - 1)) := ch7PullM1 n r (by omega) J
      have hJ_img : emb '' J' = J := by
        ext z; simp only [Set.mem_image, J', ch7PullM1, Set.mem_preimage]
        refine ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ hu, fun hz ↦ ?_⟩
        obtain ⟨u, rfl⟩ := hJ_emb hz
        exact ⟨u, hz, rfl⟩
      have hJ'_card : J'.ncard ≤ r - 1 := by
        have hnc := Set.ncard_image_of_injective J' emb.injective
        rw [hJ_img] at hnc; omega
      have hw_img : w '' J = wM '' J' := by
        rw [← hJ_img]
        ext v; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨emb u, ⟨u, hu, rfl⟩, ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u⟩
      have hQ_le : P₀ ⊓ P₁ ≤ span K (wM '' J') := by
        let b₀ : Fin (r - n + 1) := ⟨0, by omega⟩
        have hb₀_mem : G (Sum.inr b₀) ∈ span K (wM '' J') := by
          rw [← hw_img]; exact hJX (subset_span ⟨Sum.inr b₀, ⟨b₀, rfl⟩, rfl⟩)
        have hb₀_sub : wM '' J' ⊆
            Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b₀} :=
          fun _ ⟨u, _, hu⟩ ↦ Or.inl ⟨u, hu⟩
        exact (hG_Q b₀).le_span_of_mem_span hb₀_sub hb₀_mem
      rcases no_hybrid_span_inter hr hP0 hP1 hfin_P0 hfin_P1 hfin_Q hP0_not hP1_not
          hJ'_card hQ_le with h0 | h1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [← hJ_img, h0]; exact ch7EmbedM1_image_inl n r (by omega)
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        rw [← hJ_img, h1]; exact ch7EmbedM1_image_inr n r (by omega)
    | succ m ih =>
      intro hm_succ J hJ_nonEF hJ_card hJX hJ_sub
      have hm : m < (n - 2) * (r - 1) := hm_succ
      let mFin : Fin ((n - 2) * (r - 1)) := ⟨m, hm⟩
      let p := (ch7LexEquiv n r (by omega)).symm mFin
      let x := midPartElem n r hn p
      have hpm : (ch7LexEquiv n r (by omega) p).1 = m := by simp [p, mFin]
      by_cases hxJ : x ∈ J
      · let B := J \ {x}
        have hB_nonEF : B ⊆ excludedMinorNonEF n r := Set.sdiff_subset.trans hJ_nonEF
        have hB_sub : B ⊆ Set.range emb ∪
            {z | ∃ q : Fin (n - 2) × Fin (r - 1), midPartElem n r hn q = z ∧
              (ch7LexEquiv n r (by omega) q).1 < m} := by
          intro z ⟨hzJ, hzx⟩
          rcases hJ_sub hzJ with h1 | ⟨q, rfl, hq⟩
          · exact Or.inl h1
          · refine Or.inr ⟨q, rfl, lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) fun hqm ↦ ?_⟩
            have hqm' : ch7LexEquiv n r (by omega) q = mFin := Fin.ext hqm
            have hqp : q = p := by simp [p, ← hqm']
            exact hzx (hqp ▸ rfl)
        have hB_card : B.ncard ≤ r - 2 := by
          have hJ_eq : J = insert x B := (Set.insert_sdiff_self_of_mem hxJ).symm
          have hnc := Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl : x ∉ B) (Set.toFinite B)
          rw [← hJ_eq] at hnc; omega
        by_cases hB : ∀ b : Fin (r - n + 1), G (Sum.inr b) ∈ span K (w '' B)
        · exfalso
          have hBX : span K (G '' Set.range Sum.inr) ≤ span K (w '' B) := by
            refine span_le.mpr ?_
            rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
            exact hB b
          obtain ⟨j, hjB⟩ := ih (le_of_lt hm) B hB_nonEF (by omega) hBX hB_sub
          have hc : B.ncard = r - 1 := by rw [hjB, excludedMinorPart_ncard]
          omega
        · push Not at hB
          obtain ⟨b, hb_not⟩ := hB
          have hb_mem : G (Sum.inr b) ∈ span K (insert (w x) (w '' B)) := by
            have hJ_eq : insert x B = J := Set.insert_sdiff_self_of_mem hxJ
            rw [← Set.image_insert_eq, hJ_eq]
            exact hJX (subset_span ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
          have hwx_mem : w x ∈ span K (insert (G (Sum.inr b)) (w '' B)) :=
            mem_span_insert_exchange hb_mem hb_not
          have hsub_F : insert (G (Sum.inr b)) (w '' B) ⊆
              Set.range wM ∪ Set.range G ∪
                y '' {t : Fin ((n - 2) * (r - 1)) | t < ch7LexEquiv n r (by omega) p} := by
            rintro _ (rfl | ⟨z, hzB, rfl⟩)
            · exact Or.inl (Or.inr ⟨Sum.inr b, rfl⟩)
            · rcases hB_sub hzB with ⟨u, rfl⟩ | ⟨q, rfl, hqm⟩
              · exact Or.inl (Or.inl ⟨u, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm⟩)
              · refine Or.inr ⟨ch7LexEquiv n r (by omega) q, ?_, ?_⟩
                · exact Fin.lt_def.mpr (lt_of_lt_of_eq hqm hpm.symm)
                · exact (ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec q).symm
          have hwx_eq : w x = y (ch7LexEquiv n r (by omega) p) :=
            ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec p
          have hle := (hy p).le_span_of_mem_span hsub_F (hwx_eq ▸ hwx_mem)
          let k : Fin n := ⟨p.1.1 + 1, by omega⟩
          have hfinUk : Module.finrank K ↥(span K (G '' ch7ComplPair n r k)) = r - 1 :=
            ch7_finrank_complPair hn hnr hG_li k
          have hcard_ins : Module.finrank K ↥(span K (insert (G (Sum.inr b)) (w '' B))) ≤
              B.ncard + 1 := by
            have h1 := finrank_span_le_ncard (R := K)
              (insert (G (Sum.inr b)) (w '' B)) (Set.toFinite _)
            have h2 := Set.ncard_insert_le (G (Sum.inr b)) (w '' B)
            have h3 := Set.ncard_image_le (f := w) (Set.toFinite B)
            omega
          have hfr : r - 1 ≤ Module.finrank K ↥(span K (insert (G (Sum.inr b)) (w '' B))) := by
            rw [← hfinUk]
            exact Submodule.finrank_mono hle
          have hspan_eq : span K (G '' ch7ComplPair n r k) =
              span K (insert (G (Sum.inr b)) (w '' B)) :=
            Submodule.eq_of_le_of_finrank_eq hle (by rw [hfinUk]; omega)
          have hB_sub_Hk : B ⊆ excludedMinorPart n r k := by
            intro z hzB
            obtain ⟨⟨j, a⟩, hj⟩ := mem_excludedMinorNonEF_iff.mp (hB_nonEF hzB)
            have hzj : z ∈ excludedMinorPart n r j := mem_excludedMinorPart_iff.mpr ⟨a, hj.symm⟩
            by_cases hjk : j = k
            · exact hjk ▸ hzj
            · exfalso
              have hnot := ch7_mem_part_notMem_other_span hn hnr hG_li havoid0 havoid1
                (e_vec := e_vec) (f_vec := f_vec) hy hjk hzj
              exact hnot (hspan_eq ▸ subset_span (Set.mem_insert_of_mem _ ⟨z, hzB, rfl⟩))
          have hx_mem_Hk : x ∈ excludedMinorPart n r k := mem_excludedMinorPart_iff.mpr ⟨p.2, rfl⟩
          have hJ_sub_Hk : J ⊆ excludedMinorPart n r k := by
            rw [← Set.insert_sdiff_self_of_mem hxJ]
            exact Set.insert_subset_iff.mpr ⟨hx_mem_Hk, hB_sub_Hk⟩
          have hJ_card_eq : J.ncard = r - 1 := by
            have hJ_eq : J = insert x B := (Set.insert_sdiff_self_of_mem hxJ).symm
            have hnc := Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl : x ∉ B) (Set.toFinite B)
            rw [← hJ_eq] at hnc; omega
          refine ⟨k, Set.eq_of_subset_of_ncard_le hJ_sub_Hk ?_ (Set.toFinite _)⟩
          rw [excludedMinorPart_ncard]; omega
      · have hJ_sub' : J ⊆ Set.range emb ∪
            {z | ∃ q : Fin (n - 2) × Fin (r - 1), midPartElem n r hn q = z ∧
              (ch7LexEquiv n r (by omega) q).1 < m} := by
          intro z hzJ
          rcases hJ_sub hzJ with h1 | ⟨q, rfl, hq⟩
          · exact Or.inl h1
          · refine Or.inr ⟨q, rfl, lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) fun hqm ↦ ?_⟩
            have hqm' : ch7LexEquiv n r (by omega) q = mFin := Fin.ext hqm
            have hqp : q = p := by simp [p, ← hqm']
            rw [hqp] at hzJ
            exact absurd hzJ hxJ
        exact ih (le_of_lt hm) J hJ_nonEF hJ_card hJX hJ_sub'
  refine hmain ((n - 2) * (r - 1)) le_rfl A₀ hA₀_sub hA₀_card hX_le fun z hz ↦ ?_
  rcases nonEF_mem_decompose hn (by omega) (hA₀_sub hz) with h1 | ⟨p, rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨p, rfl, (ch7LexEquiv n r (by omega) p).2⟩

end PlacementLemmas

/-! ### `{e, f}` Vector Properties and Independence of `A₀ ∪ {e, f}` -/

section BaseProperties

/-- Finrank of a singleton span is at most `1`. -/
theorem finrank_span_singleton_le_one (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (v : V) : Module.finrank K ↥(span K ({v} : Set V)) ≤ 1 := by
  have h : Module.finrank K ↥(span K ({v} : Set V)) ≤ ({v} : Set V).ncard :=
    finrank_span_le_ncard ({v} : Set V) (Set.finite_singleton v)
  rwa [Set.ncard_singleton] at h

/-- Finrank of `span K (w '' A)` is at most `A.ncard` for finite `A`. -/
theorem finrank_span_le_card_subset (K : Type*) {V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (w : ι → V) {A : Set ι} (hA : A.Finite) :
    Module.finrank K ↥(span K (w '' A)) ≤ A.ncard :=
  (finrank_span_le_ncard (w '' A) (hA.image w)).trans (Set.ncard_image_le hA)

/-- Rank in `M.relax H` equals rank in `M` on every subset `S ≠ H` when `H` is a
circuit–hyperplane. -/
theorem ch7_relax_rk_eq_of_ne {α : Type*} {M : Matroid α} [M.RankFinite]
    {H : Set α} (hH : M.IsCircuitHyperplane H) {S : Set α} (hS : S ⊆ M.E) (hSH : S ≠ H) :
    (M.relax H).rk S = M.rk S := by
  have _ : (M.relax H).RankFinite := hH.relax_rankFinite
  by_cases hsub : H ⊆ S
  · have hss : H ⊂ S := ssubset_iff_subset_ne.mpr ⟨hsub, hSH.symm⟩
    obtain ⟨g, hgS, hgH⟩ := Set.exists_of_ssubset hss
    have hcl : g ∉ M.closure H := fun h ↦ hgH (hH.isFlat.closure ▸ h)
    have hrk_ne : M.rk (insert g H) ≠ M.rk H := fun heq ↦
      hcl ((M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set H) (hS hgS)).mpr heq)
    have hrk_le := M.rk_mono (Set.subset_insert g H)
    have hrk_ins : M.rk (insert g H) = M.rank := by
      have := isCircuitHyperplane_rk_add_one hH
      have := M.rk_le_rank (insert g H)
      omega
    have hS_eq : M.rk S = M.rank := le_antisymm (M.rk_le_rank S)
      (hrk_ins ▸ M.rk_mono (Set.insert_subset hgS hsub))
    have hSr_le : (M.relax H).rk S ≤ M.rank := by
      rw [← hH.relax_rank]; exact (M.relax H).rk_le_rank S
    have hSr_ge : M.rank ≤ (M.relax H).rk S := by
      rw [← hS_eq]
      obtain ⟨I, hI⟩ := M.exists_isBasis S hS
      rw [hI.rk_eq_ncard, ← (hH.relax_indep_iff.mpr (Or.inl hI.indep)).rk_eq_ncard]
      exact (M.relax H).rk_mono hI.subset
    omega
  · refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := (M.relax H).exists_isBasis S ((Matroid.relax_ground M H) ▸ hS)
      rw [hI.rk_eq_ncard]
      have hIM : M.Indep I := by
        rcases hH.relax_indep_iff.mp hI.indep with h1 | rfl
        · exact h1
        · exact absurd hI.subset hsub
      rw [← hIM.rk_eq_ncard]
      exact M.rk_mono hI.subset
    · obtain ⟨I, hI⟩ := M.exists_isBasis S hS
      rw [hI.rk_eq_ncard, ← (hH.relax_indep_iff.mpr (Or.inl hI.indep)).rk_eq_ncard]
      exact (M.relax H).rk_mono hI.subset

/-- Vector-space properties of the freely placed `{p, p', e, f}` points in `N`: `{e_vec, f_vec}`
is a basis for `span K {p, p'}`, neither `e_vec` nor `f_vec` lies in `span K (w '' A₀)` for
`A₀ ⊆ E \ {e, f}` of size `≤ r`, and linear independence on `insert e A₀` and `insert f A₀`
reduces to linear independence on `A₀`. -/
theorem ch7_e_f_notMem_span_nonEF {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    (hfinV : Module.finrank K V = r + 1)
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V}
    {G : Fin n ⊕ Fin (r - n + 1) → V} (hG_li : LinearIndependent K G)
    {y : Fin ((n - 2) * (r - 1)) → V} {p p' e_vec f_vec : V}
    (hp : IsFreeIn (span K (G '' Set.range Sum.inr))
      (Set.range wM ∪ Set.range G ∪ Set.range y) p)
    (hp' : IsFreeIn (⊤ : Submodule K V)
      (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)) p')
    (he_vec : IsFreeIn (span K {p, p'})
      (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y))) e_vec)
    (hf_vec : IsFreeIn (span K {p, p'})
      (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_vec) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    p ≠ 0 ∧
      p' ∉ span K {p} ∧
      e_vec ∉ span K {p} ∧
      e_vec ∉ span K {p'} ∧
      f_vec ∉ span K {e_vec} ∧
      Module.finrank K ↥(span K ({p, p'} : Set V)) = 2 ∧
      span K ({e_vec, f_vec} : Set V) = span K ({p, p'} : Set V) ∧
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r → A₀.ncard ≤ r →
        e_vec ∉ span K (w '' A₀) ∧ f_vec ∉ span K (w '' A₀)) ∧
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r →
        (LinearIndepOn K w (insert (excludedMinorE n r) A₀) ↔
          LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r) ∧
        (LinearIndepOn K w (insert (excludedMinorF n r) A₀) ↔
          LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r)) := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let F₀ : Set V := Set.range wM ∪ Set.range G ∪ Set.range y
  have hSX_pos : 0 < Module.finrank K ↥(span K (G '' Set.range Sum.inr)) := by
    have hli : LinearIndependent K (fun b : Fin (r - n + 1) ↦ G (Sum.inr b)) :=
      hG_li.comp Sum.inr Sum.inr_injective
    have heq : G '' Set.range Sum.inr = Set.range fun b : Fin (r - n + 1) ↦ G (Sum.inr b) := by
      ext v; simp [eq_comm]
    rw [heq, finrank_span_eq_card hli, Fintype.card_fin]
    omega
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have hle := hp.le_span_of_mem_span (A := ∅) (Set.empty_subset _)
      (hp0 ▸ Submodule.zero_mem (span K (∅ : Set V)))
    have hfr := Submodule.finrank_mono hle
    rw [span_empty, finrank_bot] at hfr
    omega
  have hp'_not_p : p' ∉ span K {p} := fun hmem ↦ by
    have hle := hp'.le_span_of_mem_span (A := {p}) (Set.singleton_subset_iff.mpr (Or.inl rfl)) hmem
    have hfr := Submodule.finrank_mono hle
    have h1 := finrank_span_singleton_le_one K p
    rw [finrank_top, hfinV] at hfr
    omega
  have hfin_pp' : Module.finrank K ↥(span K ({p, p'} : Set V)) = 2 := by
    have hli2 : LinearIndependent K ![p, p'] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc1 : c 1 = 0 := by_contra fun hc1 ↦ hp'_not_p <| by
        have hsum : c 0 • p + c 1 • p' = 0 := by simpa [Fin.sum_univ_two] using hc
        have h1 : p' = (-(c 1)⁻¹ * c 0) • p := by
          have : c 1 • p' = (-c 0) • p := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          calc p' = (c 1)⁻¹ • (c 1 • p') := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • ((-c 0) • p) := congrArg _ this
            _ = (-(c 1)⁻¹ * c 0) • p := by rw [smul_smul]; ring_nf
        rw [h1]; exact Submodule.smul_mem _ _ (subset_span rfl)
      have hc0 : c 0 = 0 := by_contra fun hc0 ↦ hp_ne <| by
        have hsum : c 0 • p = 0 := by simpa [Fin.sum_univ_two, hc1] using hc
        exact (smul_eq_zero.mp hsum).resolve_left hc0
      fin_cases i <;> [exact hc0; exact hc1]
    have hrange : ({p, p'} : Set V) = Set.range ![p, p'] := by
      ext v; simp [or_comm]
    rw [hrange, finrank_span_eq_card hli2, Fintype.card_fin]
  have he_not_p : e_vec ∉ span K {p} := fun hmem ↦ by
    have hle := he_vec.le_span_of_mem_span (A := {p})
      (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))) hmem
    have hfr := Submodule.finrank_mono hle
    have h1 := finrank_span_singleton_le_one K p
    rw [hfin_pp'] at hfr; omega
  have he_not_p' : e_vec ∉ span K {p'} := fun hmem ↦ by
    have hle := he_vec.le_span_of_mem_span (A := {p'})
      (Set.singleton_subset_iff.mpr (Or.inl rfl)) hmem
    have hfr := Submodule.finrank_mono hle
    have h1 := finrank_span_singleton_le_one K p'
    rw [hfin_pp'] at hfr; omega
  have hf_not_e : f_vec ∉ span K {e_vec} := fun hmem ↦ by
    have hle := hf_vec.le_span_of_mem_span (A := {e_vec})
      (Set.singleton_subset_iff.mpr (Or.inl rfl)) hmem
    have hfr := Submodule.finrank_mono hle
    have h1 := finrank_span_singleton_le_one K e_vec
    rw [hfin_pp'] at hfr; omega
  have hspan_ef : span K ({e_vec, f_vec} : Set V) = span K ({p, p'} : Set V) := by
    have hle : span K ({e_vec, f_vec} : Set V) ≤ span K ({p, p'} : Set V) :=
      span_le.mpr (Set.insert_subset_iff.mpr ⟨he_vec.mem,
        Set.singleton_subset_iff.mpr hf_vec.mem⟩)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have he_ne : e_vec ≠ 0 := fun h0 ↦ he_not_p (h0 ▸ Submodule.zero_mem _)
    have hli_ef : LinearIndependent K ![e_vec, f_vec] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc1 : c 1 = 0 := by_contra fun hc1 ↦ hf_not_e <| by
        have hsum : c 0 • e_vec + c 1 • f_vec = 0 := by simpa [Fin.sum_univ_two] using hc
        have h1 : f_vec = (-(c 1)⁻¹ * c 0) • e_vec := by
          have : c 1 • f_vec = (-c 0) • e_vec := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          calc f_vec = (c 1)⁻¹ • (c 1 • f_vec) := by
                rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • ((-c 0) • e_vec) := congrArg _ this
            _ = (-(c 1)⁻¹ * c 0) • e_vec := by rw [smul_smul]; ring_nf
        rw [h1]; exact Submodule.smul_mem _ _ (subset_span rfl)
      have hc0 : c 0 = 0 := by_contra fun hc0 ↦ he_ne <| by
        have hsum : c 0 • e_vec = 0 := by simpa [Fin.sum_univ_two, hc1] using hc
        exact (smul_eq_zero.mp hsum).resolve_left hc0
      fin_cases i <;> [exact hc0; exact hc1]
    have hrange : ({e_vec, f_vec} : Set V) = Set.range ![e_vec, f_vec] := by
      ext v; simp [or_comm]
    rw [hrange, finrank_span_eq_card hli_ef, Fintype.card_fin, hfin_pp']
  have hw_nonEF_sub : ∀ x ∈ excludedMinorNonEF n r, w x ∈ F₀ := by
    intro x hx
    rcases nonEF_mem_decompose hn (by omega) hx with ⟨u, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (Or.inl ⟨u, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm⟩)
    · exact Or.inr ⟨ch7LexEquiv n r (by omega) q,
        (ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec q).symm⟩
  have hnot_span : ∀ A₀ : Set (ExcludedMinorElem n r),
      A₀ ⊆ excludedMinorNonEF n r → A₀.ncard ≤ r →
      e_vec ∉ span K (w '' A₀) ∧ f_vec ∉ span K (w '' A₀) := by
    intro A₀ hA₀ hcard
    have hA₀_sub : w '' A₀ ⊆ F₀ := by
      rintro _ ⟨z, hz, rfl⟩; exact hw_nonEF_sub z (hA₀ hz)
    have hp'_not_A₀ : p' ∉ span K (w '' A₀) := fun hmem ↦ by
      have hle := hp'.le_span_of_mem_span (hA₀_sub.trans (Set.subset_insert p F₀)) hmem
      have hfr := Submodule.finrank_mono hle
      have hle_c := finrank_span_le_card_subset K w (Set.toFinite A₀)
      rw [finrank_top, hfinV] at hfr; omega
    refine ⟨fun he_mem ↦ hp'_not_A₀ ?_, fun hf_mem ↦ hp'_not_A₀ ?_⟩
    · have hle := he_vec.le_span_of_mem_span
        (hA₀_sub.trans ((Set.subset_insert p F₀).trans (Set.subset_insert p' _))) he_mem
      exact hle (subset_span (Or.inr rfl))
    · have hle := hf_vec.le_span_of_mem_span
        (hA₀_sub.trans ((Set.subset_insert p F₀).trans
          ((Set.subset_insert p' _).trans (Set.subset_insert e_vec _)))) hf_mem
      exact hle (subset_span (Or.inr rfl))
  have hli_ins : ∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r →
      (LinearIndepOn K w (insert (excludedMinorE n r) A₀) ↔
        LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r) ∧
      (LinearIndepOn K w (insert (excludedMinorF n r) A₀) ↔
        LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r) := by
    intro A₀ hA₀
    have he_not : excludedMinorE n r ∉ A₀ := fun h ↦ excludedMinorE_notMem_nonEF n r (hA₀ h)
    have hf_not : excludedMinorF n r ∉ A₀ := fun h ↦ excludedMinorF_notMem_nonEF n r (hA₀ h)
    have he_val : w (excludedMinorE n r) = e_vec := ch7VecFromSeq_e hn (by omega) wM y e_vec f_vec
    have hf_val : w (excludedMinorF n r) = f_vec := ch7VecFromSeq_f hn (by omega) wM y e_vec f_vec
    have hli_card_le : ∀ S : Set (ExcludedMinorElem n r), LinearIndepOn K w S → S.ncard ≤ r + 1 :=
      fun S hS ↦ by
        let _ : Fintype S := (Set.toFinite S).fintype
        have heq : w '' S = Set.range fun z : S ↦ w z.1 := Set.image_eq_range w S
        have h1 : S.ncard = Module.finrank K ↥(span K (w '' S)) := by
          rw [heq, finrank_span_eq_card hS, ← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
        have h2 := Submodule.finrank_le (span K (w '' S))
        rw [hfinV] at h2; omega
    constructor
    · rw [linearIndepOn_insert he_not, he_val]
      refine ⟨fun ⟨hli, hnot⟩ ↦ ⟨hli, ?_⟩, fun ⟨hli, hcard⟩ ↦
        ⟨hli, (hnot_span A₀ hA₀ hcard).1⟩⟩
      have hcard_ins := hli_card_le (insert (excludedMinorE n r) A₀)
        ((linearIndepOn_insert he_not).mpr ⟨hli, he_val ▸ hnot⟩)
      rw [Set.ncard_insert_of_notMem he_not (Set.toFinite A₀)] at hcard_ins
      omega
    · rw [linearIndepOn_insert hf_not, hf_val]
      refine ⟨fun ⟨hli, hnot⟩ ↦ ⟨hli, ?_⟩, fun ⟨hli, hcard⟩ ↦
        ⟨hli, (hnot_span A₀ hA₀ hcard).2⟩⟩
      have hcard_ins := hli_card_le (insert (excludedMinorF n r) A₀)
        ((linearIndepOn_insert hf_not).mpr ⟨hli, hf_val ▸ hnot⟩)
      rw [Set.ncard_insert_of_notMem hf_not (Set.toFinite A₀)] at hcard_ins
      omega
  exact ⟨hp_ne, hp'_not_p, he_not_p, he_not_p', hf_not_e, hfin_pp', hspan_ef, hnot_span, hli_ins⟩

/-- Exact characterization of `LinearIndepOn K w (A₀ ∪ {e, f})` for `A₀ ⊆ E \ {e, f}`:
`A₀ ∪ {e, f}` is linearly independent iff `A₀` is linearly independent, `A₀.ncard ≤ r - 1`, and
`A₀ ≠ excludedMinorPart n r k` for every `k : Fin n`. -/
theorem ch7_indep_nonEF_union_ef_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    (hfinV : Module.finrank K V = r + 1)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    (hH0_ind : M₁.Indep (Set.range Sum.inl)) (hH1_ind : M₁.Indep (Set.range Sum.inr))
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → V} (hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ)
    {P₀ P₁ : Submodule K V} (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {G : Fin n ⊕ Fin (r - n + 1) → V} (hG_li : LinearIndependent K G)
    (hG_P0 : span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = P₀)
    (hG_P1 : span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) = P₁)
    (hG_Q : ∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
      (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
      (G (Sum.inr b)))
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → V} {p p' e_vec f_vec : V}
    (hy : ∀ p : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨p.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p})
        (y (ch7LexEquiv n r (by omega) p)))
    (hp : IsFreeIn (span K (G '' Set.range Sum.inr))
      (Set.range wM ∪ Set.range G ∪ Set.range y) p)
    (hp' : IsFreeIn (⊤ : Submodule K V)
      (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)) p')
    (he_vec : IsFreeIn (span K {p, p'})
      (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y))) e_vec)
    (hf_vec : IsFreeIn (span K {p, p'})
      (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_vec)
    {A₀ : Set (ExcludedMinorElem n r)} (hA₀ : A₀ ⊆ excludedMinorNonEF n r) :
    LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_vec f_vec)
        (A₀ ∪ {excludedMinorE n r, excludedMinorF n r}) ↔
      LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_vec f_vec) A₀ ∧
        A₀.ncard ≤ r - 1 ∧ ∀ k : Fin n, A₀ ≠ excludedMinorPart n r k := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let e := excludedMinorE n r
  let f := excludedMinorF n r
  let F₀ : Set V := Set.range wM ∪ Set.range G ∪ Set.range y
  have he_val : w e = e_vec := ch7VecFromSeq_e hn (by omega) wM y e_vec f_vec
  have hf_val : w f = f_vec := ch7VecFromSeq_f hn (by omega) wM y e_vec f_vec
  have he_not : e ∉ A₀ := fun h ↦ excludedMinorE_notMem_nonEF n r (hA₀ h)
  have hf_not : f ∉ A₀ := fun h ↦ excludedMinorF_notMem_nonEF n r (hA₀ h)
  have hef_ne : f ≠ e := (excludedMinorE_ne_F n r).symm
  have hf_not_ins : f ∉ insert e A₀ := by simp [hf_not, hef_ne]
  have hset_eq : A₀ ∪ {e, f} = insert f (insert e A₀) := by
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨_, hp'_not_p, he_not_p, _, _, hfin_pp', hspan_ef, hnot_span, hli_ins⟩ :=
    ch7_e_f_notMem_span_nonEF hn hnr hfinV hG_li hp hp' he_vec hf_vec
  have hpart := ch7_part_linearIndependent_and_span hn hnr hH0_ind hH1_ind hMwM hG_li
    (hP0 ▸ hG_P0) (hP1 ▸ hG_P1) (e_vec := e_vec) (f_vec := f_vec) hy
  have hw_nonEF_sub : ∀ x ∈ excludedMinorNonEF n r, w x ∈ F₀ := by
    intro x hx
    rcases nonEF_mem_decompose hn (by omega) hx with ⟨u, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (Or.inl ⟨u, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm⟩)
    · exact Or.inr ⟨ch7LexEquiv n r (by omega) q,
        (ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec q).symm⟩
  rw [hset_eq, linearIndepOn_insert hf_not_ins]
  change LinearIndepOn K w (insert e A₀) ∧ w f ∉ span K (w '' insert e A₀) ↔
    LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r - 1 ∧ ∀ k : Fin n, A₀ ≠ excludedMinorPart n r k
  rw [hf_val]
  constructor
  · rintro ⟨hli_eA, hf_not_span⟩
    have hli_A := ((hli_ins A₀ hA₀).1).mp hli_eA
    have hcard_le : A₀.ncard ≤ r - 1 := by
      have he_not' : e ∉ insert f A₀ := by simp [he_not, hef_ne.symm]
      let _ : Fintype ↑(insert f (insert e A₀)) := (Set.toFinite _).fintype
      have hli_ef : LinearIndepOn K w (insert f (insert e A₀)) :=
        (linearIndepOn_insert hf_not_ins).mpr ⟨hli_eA, hf_val ▸ hf_not_span⟩
      have heq : w '' insert f (insert e A₀) =
          Set.range fun z : ↑(insert f (insert e A₀)) ↦ w z.1 :=
        Set.image_eq_range w _
      have hfr1 : (insert f (insert e A₀)).ncard =
          Module.finrank K ↥(span K (w '' insert f (insert e A₀))) := by
        rw [heq, finrank_span_eq_card hli_ef, ← Nat.card_coe_set_eq _, Nat.card_eq_fintype_card]
      have hfr2 := Submodule.finrank_le (span K (w '' insert f (insert e A₀)))
      rw [hfinV] at hfr2
      rw [Set.ncard_insert_of_notMem hf_not_ins (Set.toFinite _),
        Set.ncard_insert_of_notMem he_not (Set.toFinite A₀)] at hfr1
      omega
    refine ⟨hli_A.1, hcard_le, fun k hk ↦ hf_not_span ?_⟩
    subst hk
    have hp_in : p ∈ span K (w '' excludedMinorPart n r k) := by
      rw [(hpart k).2]
      exact (span_mono (Set.image_mono (range_inr_subset_ch7ComplPair n r k))) hp.mem
    have he_in : e_vec ∈ span K (w '' insert e (excludedMinorPart n r k)) :=
      he_val ▸ subset_span (Set.mem_image_of_mem w (Set.mem_insert e _))
    have hp_in_ins : p ∈ span K (w '' insert e (excludedMinorPart n r k)) :=
      span_mono (Set.image_mono (Set.subset_insert e _)) hp_in
    have hp'_in_ins : p' ∈ span K (w '' insert e (excludedMinorPart n r k)) := by
      have he_pp' : e_vec ∈ span K ({p, p'} : Set V) := he_vec.mem
      rw [Submodule.mem_span_pair] at he_pp'
      obtain ⟨c, d, hcd⟩ := he_pp'
      have hd : d ≠ 0 := by
        rintro rfl
        apply he_not_p
        rw [← hcd, zero_smul, add_zero]
        exact Submodule.smul_mem _ c (subset_span rfl)
      have hp'_eq : p' = d⁻¹ • (e_vec - c • p) := by
        have h1 : d • p' = e_vec - c • p := by
          rw [← hcd, add_sub_cancel_left]
        calc p' = d⁻¹ • (d • p') := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = d⁻¹ • (e_vec - c • p) := congrArg _ h1
      rw [hp'_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ he_in (Submodule.smul_mem _ _ hp_in_ins))
    have hf_in_pp' : f_vec ∈ span K ({p, p'} : Set V) := hf_vec.mem
    exact (span_le.mpr (Set.insert_subset_iff.mpr ⟨hp_in_ins,
      Set.singleton_subset_iff.mpr hp'_in_ins⟩)) hf_in_pp'
  · rintro ⟨hli_A, hcard_le, hne_Hk⟩
    have hli_eA : LinearIndepOn K w (insert e A₀) := ((hli_ins A₀ hA₀).1).mpr ⟨hli_A, by omega⟩
    refine ⟨hli_eA, fun hf_mem ↦ ?_⟩
    rw [Set.image_insert_eq, he_val] at hf_mem
    have hsub_ins : insert e_vec (w '' A₀) ⊆ insert e_vec (insert p' (insert p F₀)) := by
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (hw_nonEF_sub z (hA₀ hz))))
    have hpp'_le : span K ({p, p'} : Set V) ≤ span K (insert e_vec (w '' A₀)) :=
      hf_vec.le_span_of_mem_span hsub_ins hf_mem
    let W := span K (w '' A₀)
    let PP := span K ({p, p'} : Set V)
    have hinter_ne : PP ⊓ W ≠ ⊥ := by
      intro hbot
      let f_q : ↥PP →ₗ[K] (V ⧸ W) := W.mkQ.comp PP.subtype
      have hker : LinearMap.ker f_q = ⊥ := by
        rw [LinearMap.ker_comp, Submodule.ker_mkQ, eq_bot_iff]
        rintro ⟨v, hv⟩ hmem
        change v ∈ W at hmem
        have hv0 : v ∈ (⊥ : Submodule K V) := hbot ▸ ⟨hv, hmem⟩
        exact Subtype.ext ((Submodule.mem_bot K).mp hv0)
      have hinj : Function.Injective f_q := LinearMap.ker_eq_bot.mp hker
      have hrange_le : LinearMap.range f_q ≤ span K ({W.mkQ e_vec} : Set (V ⧸ W)) := by
        rintro _ ⟨⟨v, hv⟩, rfl⟩
        have hv_mem : v ∈ span K (insert e_vec (w '' A₀)) := hpp'_le hv
        rw [span_insert, Submodule.mem_sup] at hv_mem
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hv_mem
        rw [Submodule.mem_span_singleton] at hu₁
        obtain ⟨c, rfl⟩ := hu₁
        change W.mkQ (c • e_vec + u₂) ∈ _
        have hu₂_zero : W.mkQ u₂ = 0 := (Submodule.mkQ_apply W u₂).trans
          ((Submodule.Quotient.mk_eq_zero W).mpr hu₂)
        rw [map_add, map_smul, hu₂_zero, add_zero]
        exact Submodule.smul_mem _ c (subset_span rfl)
      have hfr1 : Module.finrank K ↥PP = Module.finrank K (LinearMap.range f_q) :=
        (LinearEquiv.ofInjective f_q hinj).finrank_eq
      have hfr2 := Submodule.finrank_mono hrange_le
      have hfr3 := finrank_span_singleton_le_one K (W.mkQ e_vec)
      rw [hfin_pp'] at hfr1
      omega
    obtain ⟨v, ⟨hv_pp, hv_W⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter_ne
    change v ∈ span K ({p, p'} : Set V) at hv_pp
    rw [Submodule.mem_span_pair] at hv_pp
    obtain ⟨c, d, hcd⟩ := hv_pp
    by_cases hd : d = 0
    · subst hd
      rw [zero_smul, add_zero] at hcd
      have hc : c ≠ 0 := fun hc0 ↦ hv_ne (by rw [← hcd, hc0, zero_smul])
      have hp_W : p ∈ W := by
        have h1 : p = c⁻¹ • v := by
          rw [← hcd, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [h1]; exact W.smul_mem _ hv_W
      have hA₀_subF : w '' A₀ ⊆ F₀ := by
        rintro _ ⟨z, hz, rfl⟩; exact hw_nonEF_sub z (hA₀ hz)
      have hSX_le := hp.le_span_of_mem_span hA₀_subF hp_W
      obtain ⟨k, hk⟩ := ch7_span_X_le_implies_part hn hnr hP0 hP1 hfin_P0 hfin_P1 hfin_Q
        hP0_not hP1_not hG_li hG_Q havoid0 havoid1 hy hA₀ hcard_le hSX_le
      exact hne_Hk k hk
    · have hp'_mem : p' ∈ span K (insert p (w '' A₀)) := by
        have h1 : d • p' = v - c • p := by rw [← hcd, add_sub_cancel_left]
        have hp'_eq : p' = d⁻¹ • (v - c • p) := by
          calc p' = d⁻¹ • (d • p') := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
            _ = d⁻¹ • (v - c • p) := congrArg _ h1
        rw [hp'_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (span_mono (Set.subset_insert p _) hv_W)
          (Submodule.smul_mem _ c (subset_span (Set.mem_insert p _))))
      have hsub_pF : insert p (w '' A₀) ⊆ insert p F₀ := by
        rintro _ (rfl | ⟨z, hz, rfl⟩)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hw_nonEF_sub z (hA₀ hz))
      have htop_le := hp'.le_span_of_mem_span hsub_pF hp'_mem
      have hfr := Submodule.finrank_mono htop_le
      have hfr_ins : Module.finrank K ↥(span K (insert p (w '' A₀))) ≤ A₀.ncard + 1 := by
        have h1 := finrank_span_le_ncard (R := K) (insert p (w '' A₀)) (Set.toFinite _)
        have h2 := Set.ncard_insert_le p (w '' A₀)
        have h3 := Set.ncard_image_le (f := w) (Set.toFinite A₀)
        omega
      rw [finrank_top, hfinV] at hfr
      omega

end BaseProperties

end Papers.arxiv_1401_0500
