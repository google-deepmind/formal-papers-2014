module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1412_5805.Containment

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Second-Moment Method and Containment Threshold Summary

Formalization of the second-moment embeddability theorem (Lemma 3.4) and the containment threshold
summary (Lemma 3.5) in Section 3.2 of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015), together with the Paley–Zygmund boundary non-vanishing bound on
`\overline{\tilde{\mathcal{M}}(S)}`.

## Main declarations

- `Papers.«arxiv-1412.5805».tendsto_probEvent_isEmbeddable_one`: Lemma 3.4, showing
  `\alpha \in \tilde{\mathcal{M}}(S) \implies \mathbb{P}_r(S \hookrightarrow Y) \to 1` via
  the second-moment method and Chebyshev's inequality.
- `Papers.«arxiv-1412.5805».not_tendsto_probEvent_isEmbeddable_zero_of_mem_closure`: Paley–Zygmund
  lower bound showing `\alpha \in \overline{\tilde{\mathcal{M}}(S)}` implies
  `\mathbb{P}_r(S \hookrightarrow Y) \not\to 0`.
- `Papers.«arxiv-1412.5805».containment_summary`: Lemma 3.5, summarizing the embeddability and
  non-embeddability thresholds across `\tilde{\mathcal{M}}(S)` and
  `\overline{\tilde{\mathcal{M}}(S)}`.

## Source correspondence

- `multiparameter2a.tex` (Section 3.2):
  - Lemma 3.4 (Eqs. (15)–(16)): `tendsto_probEvent_isEmbeddable_one`.
  - Lemma 3.5: `containment_summary`.
-/

open Filter
open Topology
open scoped BigOperators

namespace Papers.arxiv_1412_5805

public section

section SecondMoment

private theorem half_pow_mul_pow_le_descFactorial :
    ∀ {m n : ℕ}, 2 * m ≤ n → ((n : ℝ) / 2) ^ m ≤ (n.descFactorial m : ℝ)
  | 0, _, _ => by simp
  | m + 1, n, hmn => by
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
      have ih := half_pow_mul_pow_le_descFactorial (m := m) (n := n) (by omega)
      have hsub : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
        have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        have hm2 : (2 : ℝ) * (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
      exact mul_le_mul hsub ih (by positivity) (Nat.cast_nonneg _)

private noncomputable def unionComplex {n : ℕ}
    (A B : PreAbstractSimplicialComplex (Fin n)) : PreAbstractSimplicialComplex (Fin n) where
  faces := A.faces ∪ B.faces
  isRelLowerSet_faces := by
    rintro σ (hA | hB)
    · exact ⟨(A.isRelLowerSet_faces hA).1, fun {τ} hτσ hτ ↦
        Or.inl ((A.isRelLowerSet_faces hA).2 hτσ hτ)⟩
    · exact ⟨(B.isRelLowerSet_faces hB).1, fun {τ} hτσ hτ ↦
        Or.inr ((B.isRelLowerSet_faces hB).2 hτσ hτ)⟩

private noncomputable def interComplex {n : ℕ}
    (A B : PreAbstractSimplicialComplex (Fin n)) : PreAbstractSimplicialComplex (Fin n) where
  faces := A.faces ∩ B.faces
  isRelLowerSet_faces := by
    rintro σ ⟨hA, hB⟩
    exact ⟨(A.isRelLowerSet_faces hA).1, fun {τ} hτσ hτ ↦
      ⟨(A.isRelLowerSet_faces hA).2 hτσ hτ, (B.isRelLowerSet_faces hB).2 hτσ hτ⟩⟩

private theorem faceCount_unionComplex_add_interComplex {n : ℕ}
    (A B : PreAbstractSimplicialComplex (Fin n)) (i : ℕ) :
    (unionComplex A B).faceCount i + (interComplex A B).faceCount i =
      A.faceCount i + B.faceCount i := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have hunion : {σ : Finset (Fin n) | σ ∈ unionComplex A B ∧ σ.card = i + 1} =
      {σ : Finset (Fin n) | σ ∈ A ∧ σ.card = i + 1} ∪
        {σ : Finset (Fin n) | σ ∈ B ∧ σ.card = i + 1} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_union, unionComplex]
    change (σ ∈ A ∨ σ ∈ B) ∧ σ.card = i + 1 ↔
      (σ ∈ A ∧ σ.card = i + 1) ∨ (σ ∈ B ∧ σ.card = i + 1)
    tauto
  have hinter : {σ : Finset (Fin n) | σ ∈ interComplex A B ∧ σ.card = i + 1} =
      {σ : Finset (Fin n) | σ ∈ A ∧ σ.card = i + 1} ∩
        {σ : Finset (Fin n) | σ ∈ B ∧ σ.card = i + 1} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, interComplex]
    change (σ ∈ A ∧ σ ∈ B) ∧ σ.card = i + 1 ↔
      (σ ∈ A ∧ σ.card = i + 1) ∧ (σ ∈ B ∧ σ.card = i + 1)
    tauto
  rw [hunion, hinter]
  exact Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _)

private theorem faceCount_eq_zero_of_faceCount_zero_eq_zero {ι : Type*} [Finite ι]
    {T : PreAbstractSimplicialComplex ι} (h0 : T.faceCount 0 = 0) (i : ℕ) :
    T.faceCount i = 0 := by
  rw [PreAbstractSimplicialComplex.faceCount_def] at h0 ⊢
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h0 ⊢
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hσ hc
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
  have hvT : ({v} : Finset ι) ∈ T :=
    (T.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hmem : ({v} : Finset ι) ∈ {τ : Finset ι | τ ∈ T ∧ τ.card = 1} :=
    ⟨hvT, Finset.card_singleton v⟩
  rw [h0] at hmem
  exact hmem

private noncomputable def pullbackComplex {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) (I : PreAbstractSimplicialComplex (Fin n)) :
    PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ ∈ S ∧ σ.image (extendEmb h0 j) ∈ I}
  isRelLowerSet_faces := by
    rintro σ ⟨hσS, hσI⟩
    refine ⟨(S.isRelLowerSet_faces hσS).1, fun {τ} hτσ hτ ↦ ?_⟩
    exact ⟨(S.isRelLowerSet_faces hσS).2 hτσ hτ,
      (I.isRelLowerSet_faces hσI).2 (Finset.image_subset_image hτσ) (hτ.image _)⟩

private theorem pullbackComplex_le {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) (I : PreAbstractSimplicialComplex (Fin n)) :
    pullbackComplex h0 j I ≤ S :=
  fun _ hσ ↦ hσ.1

private theorem faceCount_pullbackComplex_eq {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) {I : PreAbstractSimplicialComplex (Fin n)}
    (hI : I ≤ embedFromSubtype h0 j) (i : ℕ) :
    (pullbackComplex h0 j I).faceCount i = I.faceCount i := by
  classical
  have heq_map : mapComplex (extendEmb h0 j) (pullbackComplex h0 j I) = I := by
    apply SetLike.ext
    intro τ
    simp only [mem_mapComplex, pullbackComplex]
    change (∃ σ, (σ ∈ S ∧ σ.image (extendEmb h0 j) ∈ I) ∧ σ.image (extendEmb h0 j) = τ) ↔ τ ∈ I
    refine ⟨fun ⟨_, ⟨_, hIτ⟩, hEq⟩ ↦ hEq ▸ hIτ, fun hτI ↦ ?_⟩
    obtain ⟨σ, hσS, rfl⟩ := hI hτI
    exact ⟨σ, ⟨hσS, hτI⟩, rfl⟩
  calc
    (pullbackComplex h0 j I).faceCount i =
        (mapComplex (extendEmb h0 j) (pullbackComplex h0 j I)).faceCount i :=
      (faceCount_mapComplex_eq
        ((injOn_extendEmb h0 j).mono fun v (hv : v ∈ vertexSet (pullbackComplex h0 j I)) ↦ hv.1)
        i).symm
    _ = I.faceCount i := by rw [heq_map]

private theorem card_pairs_inducing_subcomplex {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (T : PreAbstractSimplicialComplex ι) (hTS : T ≤ S)
    (P : Finset ((vertexFinset S ↪ Fin n) × (vertexFinset S ↪ Fin n)))
    (hP : ∀ p, p ∈ P ↔
      interComplex (embedFromSubtype h0 p.1) (embedFromSubtype h0 p.2) ≠ ⊥ ∧
        pullbackComplex h0 p.1
          (interComplex (embedFromSubtype h0 p.1) (embedFromSubtype h0 p.2)) = T) :
    (P.card : ℝ) ≤ ((S.faceCount 0 + 1) ^ S.faceCount 0 : ℝ) *
      (n : ℝ) ^ (2 * S.faceCount 0 - T.faceCount 0) := by
  classical
  let Emb := vertexFinset S ↪ Fin n
  let VS := vertexFinset S
  let VT := vertexFinset T
  let Tag := VS → Option VT
  let Fiber := Σ f₂ : Tag, {w : VS // f₂ w = none} → Fin n
  let f₂_of : Emb → Emb → Tag := fun j₁ j₂ w ↦
    if h : ∃ u : VT, j₂ w = j₁ ⟨u.1, mem_vertexFinset_iff.mpr
      (hTS (mem_vertexFinset_iff.mp u.2))⟩ then
      some h.choose
    else none
  let encode : Emb × Emb → (VS → Fin n) × Fiber := fun p ↦
    (fun v ↦ p.1 v, ⟨f₂_of p.1 p.2, fun w ↦ p.2 w.1⟩)
  have hsigma_eq : ∀ (g₁ g₂ : Tag)
      (f₃ : {w : VS // g₁ w = none} → Fin n) (f₃' : {w : VS // g₂ w = none} → Fin n)
      (h : (⟨g₁, f₃⟩ : Fiber) = ⟨g₂, f₃'⟩) (w : VS) (hw₁ : g₁ w = none) (hw₂ : g₂ w = none),
      f₃ ⟨w, hw₁⟩ = f₃' ⟨w, hw₂⟩ := by
    intro g₁ g₂ f₃ f₃' h
    cases h
    intro w hw₁ hw₂
    rfl
  have henc_inj : Set.InjOn encode (P : Set (Emb × Emb)) := by
    rintro ⟨j₁, j₂⟩ _ ⟨j₁', j₂'⟩ _ hEq
    have hf₁ : (fun v ↦ j₁ v) = (fun v ↦ j₁' v) := congrArg Prod.fst hEq
    have hj₁ : j₁ = j₁' := DFunLike.ext _ _ (congrFun hf₁)
    subst hj₁
    have hfib : (⟨f₂_of j₁ j₂, fun w ↦ j₂ w.1⟩ : Fiber) =
        ⟨f₂_of j₁ j₂', fun w ↦ j₂' w.1⟩ := congrArg Prod.snd hEq
    have hf₂ : f₂_of j₁ j₂ = f₂_of j₁ j₂' := congrArg Sigma.fst hfib
    have hj₂ : j₂ = j₂' := by
      apply DFunLike.ext
      intro w
      have hw : f₂_of j₁ j₂ w = f₂_of j₁ j₂' w := congrFun hf₂ w
      by_cases hex : ∃ u : VT, j₂ w = j₁ ⟨u.1, mem_vertexFinset_iff.mpr
        (hTS (mem_vertexFinset_iff.mp u.2))⟩
      · have hw1 : f₂_of j₁ j₂ w = some hex.choose := dite_eq_left hex
        by_cases hex' : ∃ u : VT, j₂' w = j₁ ⟨u.1, mem_vertexFinset_iff.mpr
          (hTS (mem_vertexFinset_iff.mp u.2))⟩
        · have hw2 : f₂_of j₁ j₂' w = some hex'.choose := dite_eq_left hex'
          rw [hw1, hw2] at hw
          have hu : hex.choose = hex'.choose := Option.some.inj hw
          rw [hex.choose_spec, hex'.choose_spec, hu]
        · have hw2 : f₂_of j₁ j₂' w = none := dite_eq_right hex'
          rw [hw1, hw2] at hw
          exact absurd hw (Option.some_ne_none _)
      · have hw1 : f₂_of j₁ j₂ w = none := dite_eq_right hex
        by_cases hex' : ∃ u : VT, j₂' w = j₁ ⟨u.1, mem_vertexFinset_iff.mpr
          (hTS (mem_vertexFinset_iff.mp u.2))⟩
        · have hw2 : f₂_of j₁ j₂' w = some hex'.choose := dite_eq_left hex'
          rw [hw1, hw2] at hw
          exact absurd hw.symm (Option.some_ne_none _)
        · exact hsigma_eq (f₂_of j₁ j₂) (f₂_of j₁ j₂')
            (fun x ↦ j₂ x.1) (fun x ↦ j₂' x.1) hfib w
            hw1 (dite_eq_right hex')
    exact Prod.ext rfl hj₂
  have hP_image_sub : P.image encode ⊆
      (Finset.univ : Finset (VS → Fin n)) ×ˢ
        (Finset.univ.filter fun fib : Fiber ↦
          (Finset.univ.filter fun w : VS ↦ fib.1 w ≠ none).card = VT.card) := by
    intro z hz
    obtain ⟨⟨j₁, j₂⟩, hpP, rfl⟩ := Finset.mem_image.mp hz
    have hpP' := (hP (j₁, j₂)).mp hpP
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let W' := Finset.univ.filter fun w : VS ↦ f₂_of j₁ j₂ w ≠ none
    have hhex : ∀ w : W', ∃ u : VT, j₂ w.1 = j₁ ⟨u.1, mem_vertexFinset_iff.mpr
        (hTS (mem_vertexFinset_iff.mp u.2))⟩ := by
      intro w
      by_contra hnot
      have hw0 := (Finset.mem_filter.mp w.2).2
      have hnone : f₂_of j₁ j₂ w.1 = none := dite_eq_right hnot
      exact hw0 hnone
    let toVT : W' → VT := fun w ↦ (hhex w).choose
    have htoVT_bij : Function.Bijective toVT := by
      refine ⟨fun w₁ w₂ hEq ↦ ?_, fun u ↦ ?_⟩
      · have hw₁ : j₂ w₁.1 = j₁ ⟨(toVT w₁).1, mem_vertexFinset_iff.mpr
            (hTS (mem_vertexFinset_iff.mp (toVT w₁).2))⟩ := (hhex w₁).choose_spec
        have hw₂ : j₂ w₂.1 = j₁ ⟨(toVT w₂).1, mem_vertexFinset_iff.mpr
            (hTS (mem_vertexFinset_iff.mp (toVT w₂).2))⟩ := (hhex w₂).choose_spec
        rw [hEq, ← hw₂] at hw₁
        exact Subtype.ext (j₂.injective hw₁)
      · have huT : ({u.1} : Finset ι) ∈ T := mem_vertexFinset_iff.mp u.2
        rw [← hpP'.2] at huT
        have huI : ({u.1} : Finset ι).image (extendEmb h0 j₁) ∈
            interComplex (embedFromSubtype h0 j₁) (embedFromSubtype h0 j₂) := huT.2
        obtain ⟨σ₂, hσ₂S, hσ₂_eq⟩ := huI.2
        have hcard1 : σ₂.card = 1 := by
          have hinj2 : Set.InjOn (extendEmb h0 j₂) (σ₂ : Set ι) :=
            (injOn_extendEmb h0 j₂).mono fun v hv ↦ mem_vertexSet_of_mem_face hσ₂S hv
          have hc := congrArg Finset.card hσ₂_eq
          rw [Finset.card_image_of_injOn hinj2, Finset.card_image_of_injOn
            ((injOn_extendEmb h0 j₁).mono fun v hv ↦
              mem_vertexSet_of_mem_face (hTS (mem_vertexFinset_iff.mp u.2)) hv),
            Finset.card_singleton] at hc
          exact hc
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hwVS : w ∈ VS :=
          mem_vertexFinset_iff.mpr (mem_vertexSet_of_mem_face hσ₂S (Finset.mem_singleton_self w))
        have huVS : u.1 ∈ VS := mem_vertexFinset_iff.mpr (hTS (mem_vertexFinset_iff.mp u.2))
        have hjw : j₂ ⟨w, hwVS⟩ = j₁ ⟨u.1, huVS⟩ := by
          have hmem : extendEmb h0 j₂ w = extendEmb h0 j₁ u.1 := by
            have := congrArg (fun s : Finset (Fin n) ↦ extendEmb h0 j₁ u.1 ∈ s) hσ₂_eq
            simp at this
            exact this.symm
          rwa [extendEmb_apply_of_mem h0 j₂ hwVS, extendEmb_apply_of_mem h0 j₁ huVS] at hmem
        have hex : ∃ u' : VT, j₂ ⟨w, hwVS⟩ = j₁ ⟨u'.1, mem_vertexFinset_iff.mpr
            (hTS (mem_vertexFinset_iff.mp u'.2))⟩ := ⟨u, hjw⟩
        have hwW' : ⟨w, hwVS⟩ ∈ W' := by
          simp only [W', Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          have hsome : f₂_of j₁ j₂ ⟨w, hwVS⟩ = some hex.choose := dite_eq_left hex
          rw [hsome]
          exact Option.some_ne_none _
        refine ⟨⟨⟨w, hwVS⟩, hwW'⟩, ?_⟩
        have hspec : j₂ ⟨w, hwVS⟩ = j₁ ⟨(toVT ⟨⟨w, hwVS⟩, hwW'⟩).1, mem_vertexFinset_iff.mpr
            (hTS (mem_vertexFinset_iff.mp (toVT ⟨⟨w, hwVS⟩, hwW'⟩).2))⟩ :=
          (hhex ⟨⟨w, hwVS⟩, hwW'⟩).choose_spec
        rw [hjw] at hspec
        have hval_eq : (toVT ⟨⟨w, hwVS⟩, hwW'⟩).1 = u.1 :=
          congrArg (Subtype.val : VS → ι) (j₁.injective hspec.symm)
        exact Subtype.ext hval_eq
    have hcard_eq : Fintype.card W' = Fintype.card VT := Fintype.card_of_bijective htoVT_bij
    simpa [W', Fintype.card_subtype] using hcard_eq
  have hcard_P : P.card ≤ (Fintype.card (VS → Fin n)) *
      ((Finset.univ.filter fun fib : Fiber ↦
        (Finset.univ.filter fun w : VS ↦ fib.1 w ≠ none).card = VT.card).card) := by
    rw [← Finset.card_image_of_injOn henc_inj]
    calc
      (P.image encode).card ≤ ((Finset.univ : Finset (VS → Fin n)) ×ˢ
          (Finset.univ.filter fun fib : Fiber ↦
            (Finset.univ.filter fun w : VS ↦ fib.1 w ≠ none).card = VT.card)).card :=
        Finset.card_le_card hP_image_sub
      _ = _ := by rw [Finset.card_product, Finset.card_univ]
  have hcard_fib : (Finset.univ.filter fun fib : Fiber ↦
      (Finset.univ.filter fun w : VS ↦ fib.1 w ≠ none).card = VT.card).card ≤
      (S.faceCount 0 + 1) ^ S.faceCount 0 * n ^ (S.faceCount 0 - T.faceCount 0) := by
    let GoodTags : Finset Tag := Finset.univ.filter fun f₂ : Tag ↦
      (Finset.univ.filter fun w : VS ↦ f₂ w ≠ none).card = VT.card
    have hsub_sigma : (Finset.univ.filter fun fib : Fiber ↦
        (Finset.univ.filter fun w : VS ↦ fib.1 w ≠ none).card = VT.card) ⊆
        GoodTags.sigma (fun _ ↦ Finset.univ) := by
      intro fib hfib
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfib
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfib⟩, Finset.mem_univ _⟩
    have hcard_sigma := Finset.card_le_card hsub_sigma
    rw [Finset.card_sigma] at hcard_sigma
    have hterm_tag : ∀ f₂ ∈ GoodTags,
        (Finset.univ : Finset ({w : VS // f₂ w = none} → Fin n)).card =
          n ^ (S.faceCount 0 - T.faceCount 0) := by
      intro f₂ hf₂
      simp only [GoodTags, Finset.mem_filter, Finset.mem_univ, true_and] at hf₂
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hcomp : Fintype.card {w : VS // f₂ w = none} +
          (Finset.univ.filter fun w : VS ↦ f₂ w ≠ none).card = VS.card := by
        rw [Fintype.card_subtype, ← Fintype.card_coe VS, ← Finset.card_univ]
        exact Finset.card_filter_add_card_filter_not (fun w : VS ↦ f₂ w = none)
          (s := Finset.univ)
      rw [hf₂, card_vertexFinset, card_vertexFinset] at hcomp
      omega
    rw [Finset.sum_congr rfl hterm_tag, Finset.sum_const, nsmul_eq_mul] at hcard_sigma
    have hGoodTags_le : GoodTags.card ≤ (S.faceCount 0 + 1) ^ S.faceCount 0 := by
      calc
        GoodTags.card ≤ Fintype.card Tag := Finset.card_le_univ _
        _ = (VT.card + 1) ^ VS.card := by
            simp [Tag, Fintype.card_option]
        _ ≤ (S.faceCount 0 + 1) ^ S.faceCount 0 := by
            rw [card_vertexFinset, card_vertexFinset]
            have hVT_le : VT.card ≤ VS.card := Finset.card_le_card fun v hv ↦
              mem_vertexFinset_iff.mpr (hTS (mem_vertexFinset_iff.mp hv))
            rw [card_vertexFinset, card_vertexFinset] at hVT_le
            exact Nat.pow_le_pow_left (by omega) _
    exact hcard_sigma.trans (Nat.mul_le_mul_right _ hGoodTags_le)
  have hVS_card : Fintype.card (VS → Fin n) = n ^ S.faceCount 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_vertexFinset]
  have htot_nat : P.card ≤
      (S.faceCount 0 + 1) ^ S.faceCount 0 * n ^ (2 * S.faceCount 0 - T.faceCount 0) := by
    calc
      P.card ≤ n ^ S.faceCount 0 *
          ((S.faceCount 0 + 1) ^ S.faceCount 0 * n ^ (S.faceCount 0 - T.faceCount 0)) := by
        rw [← hVS_card]; exact hcard_P.trans (Nat.mul_le_mul_left _ hcard_fib)
      _ = (S.faceCount 0 + 1) ^ S.faceCount 0 *
          (n ^ S.faceCount 0 * n ^ (S.faceCount 0 - T.faceCount 0)) := by ring
      _ = (S.faceCount 0 + 1) ^ S.faceCount 0 * n ^ (2 * S.faceCount 0 - T.faceCount 0) := by
          rw [← pow_add]
          congr 2
          have hT_le : T.faceCount 0 ≤ S.faceCount 0 := by
            rw [← card_vertexFinset, ← card_vertexFinset]
            exact Finset.card_le_card fun v hv ↦
              mem_vertexFinset_iff.mpr (hTS (mem_vertexFinset_iff.mp hv))
          omega
  exact_mod_cast htot_nat

private noncomputable def copyIndicator {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) (Y : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  let _ := Classical.propDecidable (embedFromSubtype h0 j ≤ Y)
  if embedFromSubtype h0 j ≤ Y then 1 else 0

private noncomputable def copyCount {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (Y : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  ∑ j : vertexFinset S ↪ Fin n, copyIndicator h0 j Y

private theorem expectation_copyCount {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (p : Fin (r + 1) → ℝ) :
    expectation r n p (copyCount h0) =
      (Fintype.card (vertexFinset S ↪ Fin n) : ℝ) *
        ∏ i : Fin (r + 1), p i ^ S.faceCount i := by
  have hEXj : ∀ j : vertexFinset S ↪ Fin n,
      expectation r n p (copyIndicator h0 j) = ∏ i : Fin (r + 1), p i ^ S.faceCount i := by
    intro j
    classical
    have h1 : expectation r n p (copyIndicator h0 j) =
        probEvent r n p (fun Y ↦ embedFromSubtype h0 j ≤ Y) := by
      rw [expectation_def, probEvent_def]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hY : embedFromSubtype h0 j ≤ Y.1
      · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
            embedFromSubtype h0 j ≤ Y.1} from hY)]
        simp [copyIndicator, hY]
      · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
            embedFromSubtype h0 j ≤ Y.1} from hY)]
        simp [copyIndicator, hY]
    rw [h1, probEvent_embedFromSubtype_le h0 hdim]
  unfold copyCount
  rw [expectation_sum, Finset.sum_congr rfl fun j _ ↦ hEXj j, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

private theorem expectation_copyIndicator_mul {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (p : Fin (r + 1) → ℝ)
    (j₁ j₂ : vertexFinset S ↪ Fin n) :
    expectation r n p (fun Y ↦ copyIndicator h0 j₁ Y * copyIndicator h0 j₂ Y) =
      ∏ i : Fin (r + 1), p i ^ (unionComplex (embedFromSubtype h0 j₁)
        (embedFromSubtype h0 j₂)).faceCount i := by
  classical
  let U := unionComplex (embedFromSubtype h0 j₁) (embedFromSubtype h0 j₂)
  have hU_le : U ≤ ambientSkeleton r n := by
    rintro σ (h1 | h2)
    · exact embedFromSubtype_le_ambientSkeleton h0 hdim j₁ h1
    · exact embedFromSubtype_le_ambientSkeleton h0 hdim j₂ h2
  have h1 : expectation r n p (fun Y ↦ copyIndicator h0 j₁ Y * copyIndicator h0 j₂ Y) =
      probEvent r n p (fun Y ↦ U ≤ Y ∧ Y ≤ ambientSkeleton r n) := by
    rw [expectation_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : (embedFromSubtype h0 j₁ ≤ Y.1 ∧ embedFromSubtype h0 j₂ ≤ Y.1) ↔
        U ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n := by
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun σ hσ ↦ hσ.elim (fun h ↦ h1 h) (fun h ↦ h2 h), Y.2⟩,
        fun ⟨hU, _⟩ ↦ ⟨fun σ hσ ↦ hU (Or.inl hσ), fun σ hσ ↦ hU (Or.inr hσ)⟩⟩
    by_cases hY : embedFromSubtype h0 j₁ ≤ Y.1 ∧ embedFromSubtype h0 j₂ ≤ Y.1
    · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          U ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from hiff.mp hY)]
      simp [copyIndicator, hY.1, hY.2]
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          U ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from fun h ↦ hY (hiff.mpr h))]
      by_cases h1' : embedFromSubtype h0 j₁ ≤ Y.1
      · have h2' : ¬ embedFromSubtype h0 j₂ ≤ Y.1 := fun h2' ↦ hY ⟨h1', h2'⟩
        simp [copyIndicator, h1', h2']
      · simp [copyIndicator, h1']
  rw [h1, probEvent_Icc_eq hU_le le_rfl
    (fun σ hExt hc _ _ _ ↦ absurd (mem_ambientSkeleton.mpr ⟨hExt.1, hc⟩) hExt.2.1),
    ambientSkeleton_def]
  have he : (∏ i : Fin (r + 1),
      (1 - p i) ^ externalFaceCount ((⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r) i) =
      1 := Finset.prod_eq_one fun i _ ↦ by
    simp [externalFaceCount_top_skeleton (Nat.le_of_lt_succ i.2)]
  rw [he, mul_one]

private theorem variance_copyCount_le_sum_intersecting {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (p : Fin (r + 1) → ℝ)
    (P_all : Finset ((vertexFinset S ↪ Fin n) × (vertexFinset S ↪ Fin n)))
    (hP_all : ∀ jj, jj ∈ P_all ↔
      interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) ≠ ⊥) :
    variance r n p (copyCount h0) ≤
      ∑ jj ∈ P_all,
        expectation r n p (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y) := by
  let Emb := vertexFinset S ↪ Fin n
  let μ_S : ℝ := ∏ i : Fin (r + 1), p i ^ S.faceCount i
  have hvar_eq : variance r n p (copyCount h0) =
      ∑ jj : Emb × Emb,
        (expectation r n p (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y) -
          μ_S ^ 2) := by
    rw [variance_eq_expectation_sq_sub]
    have hsq : expectation r n p (fun Y ↦ copyCount h0 Y ^ 2) =
        ∑ jj : Emb × Emb,
          expectation r n p (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y) := by
      have hexp : (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ copyCount h0 Y ^ 2) =
          fun Y ↦ ∑ jj : Emb × Emb, copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y := by
        ext Y
        simp only [copyCount, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type
          (fun jj : Emb × Emb ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y)).symm
      rw [hexp, expectation_sum]
    have hEX2 : expectation r n p (copyCount h0) ^ 2 = ∑ _jj : Emb × Emb, μ_S ^ 2 := by
      rw [expectation_copyCount h0 hdim, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, mul_pow, nsmul_eq_mul]
      dsimp only [Emb, μ_S]
      push_cast
      ring
    rw [hsq, hEX2, ← Finset.sum_sub_distrib]
  have hfilter_eq : (∑ jj ∈ P_all,
      expectation r n p (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y)) =
      ∑ jj : Emb × Emb, if jj ∈ P_all then
        expectation r n p (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y)
      else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext jj
    simp
  rw [hvar_eq, hfilter_eq]
  refine Finset.sum_le_sum fun jj _ ↦ ?_
  by_cases hmem : jj ∈ P_all
  · rw [ite_eq_left hmem]
    linarith [sq_nonneg μ_S]
  · rw [ite_eq_right hmem]
    have hne : interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) = ⊥ := by
      by_contra h
      exact hmem ((hP_all jj).mpr h)
    rw [expectation_copyIndicator_mul h0 hdim]
    have hprod2 : (∏ i : Fin (r + 1), p i ^ (unionComplex (embedFromSubtype h0 jj.1)
        (embedFromSubtype h0 jj.2)).faceCount i) = μ_S ^ 2 := by
      rw [sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcnt := faceCount_unionComplex_add_interComplex
        (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) i
      have hi0 : (interComplex (embedFromSubtype h0 jj.1)
          (embedFromSubtype h0 jj.2)).faceCount i = 0 := by
        rw [hne, PreAbstractSimplicialComplex.faceCount_bot]
      have hf1 : (embedFromSubtype h0 jj.1).faceCount i = S.faceCount i := by
        rw [embedFromSubtype_def, faceCount_mapComplex_eq (injOn_extendEmb h0 jj.1)]
      have hf2 : (embedFromSubtype h0 jj.2).faceCount i = S.faceCount i := by
        rw [embedFromSubtype_def, faceCount_mapComplex_eq (injOn_extendEmb h0 jj.2)]
      have hu : (unionComplex (embedFromSubtype h0 jj.1)
          (embedFromSubtype h0 jj.2)).faceCount i =
          S.faceCount i + S.faceCount i := by omega
      rw [hu, pow_add]
    linarith

private theorem variance_copyCount_fiber_le {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hn : 1 ≤ n) (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (α : Fin (r + 1) → ℝ)
    {T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) (hT0 : 0 < T.faceCount 0)
    (P_T : Finset ((vertexFinset S ↪ Fin n) × (vertexFinset S ↪ Fin n)))
    (hP_T : ∀ jj, jj ∈ P_T ↔
      interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) ≠ ⊥ ∧
        pullbackComplex h0 jj.1
          (interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2)) = T) :
    (∑ jj ∈ P_T,
        expectation r n (expParam r n α)
          (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y)) ≤
      ((∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i) ^ 2 *
          (n : ℝ) ^ (2 * S.faceCount 0)) *
        ((S.faceCount 0 + 1 : ℝ) ^ S.faceCount 0) *
        (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
          (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m := S.faceCount 0
  let p := expParam r n α
  let μ_S : ℝ := ∏ i : Fin (r + 1), p i ^ S.faceCount i
  have hterm_eq : ∀ jj ∈ P_T,
      expectation r n p (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y) =
        μ_S ^ 2 * (n : ℝ) ^ (∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)) := by
    intro jj hjj
    have hjj' := (hP_T jj).mp hjj
    rw [expectation_copyIndicator_mul h0 hdim]
    have hIle : interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) ≤
        embedFromSubtype h0 jj.1 := fun _ h ↦ h.1
    have hT_face : ∀ i : Fin (r + 1),
        (interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2)).faceCount i =
          T.faceCount i := by
      intro i
      rw [← hjj'.2]
      exact (faceCount_pullbackComplex_eq h0 jj.1 hIle i).symm
    have hU_face : ∀ i : Fin (r + 1),
        (unionComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2)).faceCount i =
          2 * S.faceCount i - T.faceCount i := by
      intro i
      have hcnt := faceCount_unionComplex_add_interComplex
        (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) i
      have hf1 : (embedFromSubtype h0 jj.1).faceCount i = S.faceCount i := by
        rw [embedFromSubtype_def, faceCount_mapComplex_eq (injOn_extendEmb h0 jj.1)]
      have hf2 : (embedFromSubtype h0 jj.2).faceCount i = S.faceCount i := by
        rw [embedFromSubtype_def, faceCount_mapComplex_eq (injOn_extendEmb h0 jj.2)]
      have hiT := hT_face i
      omega
    have hT_le_S : ∀ i : Fin (r + 1), T.faceCount i ≤ S.faceCount i := fun i ↦ by
      rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
      exact Set.ncard_le_ncard (fun σ ⟨hσ, hc⟩ ↦ ⟨hTS hσ, hc⟩) (Set.toFinite _)
    have hfactor : ∀ i : Fin (r + 1),
        p i ^ (2 * S.faceCount i - T.faceCount i) =
          (p i ^ S.faceCount i) ^ 2 * (n : ℝ) ^ (α i * (T.faceCount i : ℝ)) := by
      intro i
      have hpi_inv : p i * (n : ℝ) ^ (α i) = 1 := by
        simp only [p, expParam_def]
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      have hpi_pow_inv : p i ^ T.faceCount i * (n : ℝ) ^ (α i * (T.faceCount i : ℝ)) = 1 := by
        calc
          p i ^ T.faceCount i * (n : ℝ) ^ (α i * (T.faceCount i : ℝ))
            = p i ^ T.faceCount i * ((n : ℝ) ^ α i) ^ (T.faceCount i : ℝ) := by
                rw [Real.rpow_mul hn_pos.le]
          _ = p i ^ T.faceCount i * ((n : ℝ) ^ α i) ^ T.faceCount i := by
                rw [Real.rpow_natCast]
          _ = (p i * (n : ℝ) ^ α i) ^ T.faceCount i := (mul_pow _ _ _).symm
          _ = 1 := by rw [hpi_inv, one_pow]
      have h2S : 2 * S.faceCount i = (2 * S.faceCount i - T.faceCount i) + T.faceCount i := by
        have := hT_le_S i
        omega
      calc
        p i ^ (2 * S.faceCount i - T.faceCount i)
          = p i ^ (2 * S.faceCount i - T.faceCount i) *
              (p i ^ T.faceCount i * (n : ℝ) ^ (α i * (T.faceCount i : ℝ))) := by
            rw [hpi_pow_inv, mul_one]
        _ = (p i ^ (2 * S.faceCount i - T.faceCount i) * p i ^ T.faceCount i) *
              (n : ℝ) ^ (α i * (T.faceCount i : ℝ)) := by ring
        _ = p i ^ (2 * S.faceCount i) * (n : ℝ) ^ (α i * (T.faceCount i : ℝ)) := by
            rw [← pow_add, ← h2S]
        _ = (p i ^ S.faceCount i) ^ 2 * (n : ℝ) ^ (α i * (T.faceCount i : ℝ)) := by
            rw [mul_comm 2, pow_mul]
    calc
      (∏ i : Fin (r + 1), p i ^ (unionComplex (embedFromSubtype h0 jj.1)
          (embedFromSubtype h0 jj.2)).faceCount i)
        = ∏ i : Fin (r + 1), ((p i ^ S.faceCount i) ^ 2 *
            (n : ℝ) ^ (α i * (T.faceCount i : ℝ))) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hU_face i, hfactor i]
      _ = (∏ i : Fin (r + 1), p i ^ S.faceCount i) ^ 2 *
            (n : ℝ) ^ (∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow, Real.rpow_sum_of_pos hn_pos]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
  have hcard_le := card_pairs_inducing_subcomplex (n := n) h0 T hTS P_T hP_T
  have hT_le_2m : T.faceCount 0 ≤ 2 * m := by
    have hT_le_m : T.faceCount 0 ≤ m := by
      dsimp only [m]
      rw [← card_vertexFinset T, ← card_vertexFinset S]
      exact Finset.card_le_card fun v hv ↦
        mem_vertexFinset_iff.mpr (hTS (mem_vertexFinset_iff.mp hv))
    omega
  have hsub_cast : ((2 * m - T.faceCount 0 : ℕ) : ℝ) =
      ((2 * m : ℕ) : ℝ) - (T.faceCount 0 : ℝ) := Nat.cast_sub hT_le_2m
  have hsum_rel : (∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)) =
      (T.faceCount 0 : ℝ) * ∑ i : Fin (r + 1), densityRatioTerm T i (α i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (faceCount_zero_mul_densityRatioTerm hT0 i (α i)).symm
  calc
    (P_T.card : ℝ) *
        (μ_S ^ 2 * (n : ℝ) ^ (∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)))
      ≤ (((m + 1 : ℝ) ^ m) * (n : ℝ) ^ (2 * m - T.faceCount 0)) *
          (μ_S ^ 2 * (n : ℝ) ^ (∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) * ((m + 1 : ℝ) ^ m) *
          (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
            (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
        rw [← Real.rpow_natCast (n : ℝ) (2 * m - T.faceCount 0),
          ← Real.rpow_natCast (n : ℝ) (2 * m), hsub_cast, hsum_rel]
        calc
          ((m + 1 : ℝ) ^ m) * (n : ℝ) ^ (((2 * m : ℕ) : ℝ) - (T.faceCount 0 : ℝ)) *
              (μ_S ^ 2 * (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
                ∑ i : Fin (r + 1), densityRatioTerm T i (α i)))
            = μ_S ^ 2 * ((m + 1 : ℝ) ^ m) *
                ((n : ℝ) ^ (((2 * m : ℕ) : ℝ) - (T.faceCount 0 : ℝ)) *
                  (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
                    ∑ i : Fin (r + 1), densityRatioTerm T i (α i))) := by ring
          _ = μ_S ^ 2 * ((m + 1 : ℝ) ^ m) *
                (n : ℝ) ^ ((((2 * m : ℕ) : ℝ) - (T.faceCount 0 : ℝ)) +
                  (T.faceCount 0 : ℝ) * ∑ i : Fin (r + 1), densityRatioTerm T i (α i)) := by
                rw [← Real.rpow_add hn_pos]
          _ = μ_S ^ 2 * ((m + 1 : ℝ) ^ m) *
                (n : ℝ) ^ (((2 * m : ℕ) : ℝ) +
                  (T.faceCount 0 : ℝ) * (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
                congr 2; ring
          _ = (μ_S ^ 2 * (n : ℝ) ^ ((2 * m : ℕ) : ℝ)) * ((m + 1 : ℝ) ^ m) *
                (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
                  (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
                rw [Real.rpow_add hn_pos]; ring

private theorem variance_copyCount_bound {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hn : 1 ≤ n) (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (α : Fin (r + 1) → ℝ)
    (SubS : Finset (PreAbstractSimplicialComplex ι))
    (hSubS : ∀ T, T ∈ SubS ↔ T ≤ S ∧ 0 < T.faceCount 0) :
    variance r n (expParam r n α) (copyCount h0) ≤
      ((∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i) ^ 2 *
          (n : ℝ) ^ (2 * S.faceCount 0)) *
        ((S.faceCount 0 + 1 : ℝ) ^ S.faceCount 0) *
        ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
          (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
  classical
  let Emb := vertexFinset S ↪ Fin n
  let P_all := (Finset.univ : Finset (Emb × Emb)).filter fun jj ↦
    interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) ≠ ⊥
  let induce : Emb × Emb → PreAbstractSimplicialComplex ι := fun jj ↦
    pullbackComplex h0 jj.1 (interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2))
  have hinduce_mem : ∀ jj ∈ P_all, induce jj ∈ SubS := by
    intro jj hjj
    simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hjj
    rw [hSubS]
    have hIle : interComplex (embedFromSubtype h0 jj.1) (embedFromSubtype h0 jj.2) ≤
        embedFromSubtype h0 jj.1 := fun _ h ↦ h.1
    refine ⟨pullbackComplex_le h0 jj.1 _, ?_⟩
    rw [faceCount_pullbackComplex_eq h0 jj.1 hIle]
    by_contra h0_eq
    push Not at h0_eq
    apply hjj
    apply SetLike.ext
    intro σ
    refine ⟨fun hσ ↦ ?_, fun hσ ↦ False.elim (by cases hσ)⟩
    have hc : 1 ≤ σ.card := Finset.card_pos.mpr
      ((interComplex (embedFromSubtype h0 jj.1)
        (embedFromSubtype h0 jj.2)).isRelLowerSet_faces hσ).1
    have hpos : 0 < (interComplex (embedFromSubtype h0 jj.1)
        (embedFromSubtype h0 jj.2)).faceCount (σ.card - 1) := by
      rw [PreAbstractSimplicialComplex.faceCount_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ, ⟨hσ, by omega⟩⟩
    have := faceCount_eq_zero_of_faceCount_zero_eq_zero (Nat.le_zero.mp h0_eq) (σ.card - 1)
    omega
  have hfib_sum := Finset.sum_fiberwise_of_maps_to hinduce_mem
    (fun jj ↦ expectation r n (expParam r n α)
      (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y))
  calc
    variance r n (expParam r n α) (copyCount h0)
      ≤ ∑ jj ∈ P_all, expectation r n (expParam r n α)
          (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y) :=
        variance_copyCount_le_sum_intersecting h0 hdim (expParam r n α) P_all
          (fun jj ↦ by simp [P_all])
    _ = ∑ T ∈ SubS, ∑ jj ∈ P_all with induce jj = T,
          expectation r n (expParam r n α)
            (fun Y ↦ copyIndicator h0 jj.1 Y * copyIndicator h0 jj.2 Y) := hfib_sum.symm
    _ ≤ ∑ T ∈ SubS,
          ((∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i) ^ 2 *
              (n : ℝ) ^ (2 * S.faceCount 0)) *
            ((S.faceCount 0 + 1 : ℝ) ^ S.faceCount 0) *
            (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
              (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) :=
        Finset.sum_le_sum fun T hT ↦
          variance_copyCount_fiber_le h0 hn hdim α
            ((hSubS T).mp hT).1 ((hSubS T).mp hT).2
            (P_all.filter fun jj ↦ induce jj = T) (fun jj ↦ by
              simp only [P_all, induce, Finset.mem_filter, Finset.mem_univ, true_and])
    _ = ((∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i) ^ 2 *
          (n : ℝ) ^ (2 * S.faceCount 0)) *
        ((S.faceCount 0 + 1 : ℝ) ^ S.faceCount 0) *
        ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
          (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
        rw [← Finset.mul_sum]

/-- **Lemma 3.4**: If `\alpha = (\alpha_0, \dots, \alpha_r) \in \tilde{\mathcal{M}}(S)`, then `S`
is embeddable a.a.s. into `Y \in Y_r(n, n^{-\alpha})`. -/
theorem tendsto_probEvent_isEmbeddable_one {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : α ∈ extendedHereditaryDomain r S) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 1) := by
  let _ := Fintype.ofFinite ι
  classical
  rw [mem_extendedHereditaryDomain] at hα
  have hα_nonneg : ∀ i : Fin (r + 1), 0 ≤ α i := (hα S le_rfl h0).1
  let m := S.faceCount 0
  let SubS : Finset (PreAbstractSimplicialComplex ι) :=
    Finset.univ.filter fun T : PreAbstractSimplicialComplex ι ↦ T ≤ S ∧ 0 < T.faceCount 0
  let C : ℝ := (4 : ℝ) ^ m * ((m + 1 : ℝ) ^ m)
  let bound : ℕ → ℝ := fun n ↦
    C * ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
      (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1))
  have hbound_lim : Tendsto bound atTop (nhds 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
        (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1))) atTop (nhds 0) := by
      have hsub : ∀ U ⊆ SubS, Tendsto (fun n : ℕ ↦ ∑ T ∈ U, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
          (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1))) atTop (nhds 0) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
            intro _
            simp
        | insert T U hTU ih =>
            intro hsubU
            have hT := hsubU (Finset.mem_insert_self T U)
            simp only [SubS, Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have hT_pos : (0 : ℝ) < (T.faceCount 0 : ℝ) := Nat.cast_pos.mpr hT.2
            have hT_lt : ∑ i : Fin (r + 1), densityRatioTerm T i (α i) < 1 := (hα T hT.1 hT.2).2
            have hexp_neg : 0 < -((T.faceCount 0 : ℝ) *
                (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
              nlinarith
            have hterm_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
                (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1))) atTop (nhds 0) :=
              ((tendsto_rpow_neg_atTop hexp_neg).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
                simp
            have hU_lim := ih fun x hx ↦ hsubU (Finset.mem_insert_of_mem hx)
            simpa [Finset.sum_insert hTU] using hterm_lim.add hU_lim
      exact hsub SubS Finset.Subset.rfl
    simpa [bound] using tendsto_const_nhds.mul hsum_lim
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - bound n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hbound_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow_lim tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦ by
      by_cases hn : 1 ≤ n
      · exact probEvent_le_one (isProbParam_expParam hn hα_nonneg) _
      · have hn0 : n = 0 := by omega
        subst hn0
        rw [probEvent_isEmbeddable_zero_eq_zero h0]
        exact zero_le_one)
  filter_upwards [eventually_ge_atTop (max 1 (2 * m))] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2m : 2 * m ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let p := expParam r n α
  have hp : IsProbParam r p := isProbParam_expParam hn1 hα_nonneg
  let μ_S : ℝ := ∏ i : Fin (r + 1), p i ^ S.faceCount i
  have hμ_pos : 0 < μ_S := Finset.prod_pos fun i _ ↦ pow_pos (Real.rpow_pos_of_pos hn_pos _) _
  have hEX_low : ((n : ℝ) / 2) ^ m * μ_S ≤ expectation r n p (copyCount h0) := by
    rw [expectation_copyCount h0 hdim]
    refine mul_le_mul_of_nonneg_right ?_ hμ_pos.le
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_vertexFinset]
    exact half_pow_mul_pow_le_descFactorial h2m
  have hEX_pos : 0 < expectation r n p (copyCount h0) :=
    lt_of_lt_of_le (mul_pos (pow_pos (by positivity) _) hμ_pos) hEX_low
  have hnot_le_cheb : probEvent r n p (fun Y ↦ ¬ IsEmbeddable S Y) ≤
      variance r n p (copyCount h0) / (expectation r n p (copyCount h0)) ^ 2 := by
    have hmono : probEvent r n p (fun Y ↦ ¬ IsEmbeddable S Y) ≤
        probEvent r n p (fun Y ↦ expectation r n p (copyCount h0) ≤
          |copyCount h0 Y - expectation r n p (copyCount h0)|) := by
      refine probEvent_mono hp fun Y _ hnotY ↦ ?_
      have hX0 : copyCount h0 Y = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnotj : ¬ embedFromSubtype h0 j ≤ Y := fun hj ↦
          hnotY ((isEmbeddable_iff_exists_subtype h0 Y).mpr ⟨j, hj⟩)
        simp [copyIndicator, hnotj]
      rw [hX0, zero_sub, abs_neg, abs_of_pos hEX_pos]
    exact hmono.trans (probEvent_abs_sub_expectation_ge_le hp (copyCount h0) hEX_pos)
  have hvar_bound := variance_copyCount_bound h0 hn1 hdim α SubS (fun T ↦ by
    simp [SubS])
  have hEX_sq_low : (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m ≤
      (expectation r n p (copyCount h0)) ^ 2 := by
    have h1 : (((n : ℝ) / 2) ^ m * μ_S) ^ 2 ≤ (expectation r n p (copyCount h0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEX_low 2
    have h2 : (((n : ℝ) / 2) ^ m * μ_S) ^ 2 = (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m := by
      have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
      have hn2 : ((n : ℝ) ^ m) ^ 2 = (n : ℝ) ^ (2 * m) := by
        rw [← pow_mul, mul_comm m 2]
      rw [mul_pow, div_pow (n : ℝ) 2 m, div_pow ((n : ℝ) ^ m) ((2 : ℝ) ^ m) 2, hn2, h4]
      ring
    linarith
  have hratio_le : variance r n p (copyCount h0) / (expectation r n p (copyCount h0)) ^ 2 ≤
      bound n := by
    have hnum_nonneg : 0 ≤ (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) * ((m + 1 : ℝ) ^ m) *
        ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
          (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ ↦ ?_)
      exact Real.rpow_nonneg hn_pos.le _
    have hden_pos : 0 < (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m := by positivity
    calc
      variance r n p (copyCount h0) / (expectation r n p (copyCount h0)) ^ 2
        ≤ ((μ_S ^ 2 * (n : ℝ) ^ (2 * m)) * ((m + 1 : ℝ) ^ m) *
            ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
              (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1))) /
            ((μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m) :=
          div_le_div₀ hnum_nonneg hvar_bound hden_pos hEX_sq_low
      _ = bound n := by
          dsimp only [bound, C]
          field_simp [hμ_pos.ne', hn_pos.ne']
  have hcomp := probEvent_not r n p (fun Y ↦ IsEmbeddable S Y)
  linarith [hnot_le_cheb.trans hratio_le]

/-- **Boundary non-vanishing on `\overline{\tilde{\mathcal{M}}(S)}`**: If
`\alpha \in \overline{\tilde{\mathcal{M}}(S)}`, then the second-moment variance ratio stays
uniformly bounded and Paley–Zygmund yields a positive lower bound on
`\mathbb{P}_r(S \hookrightarrow Y)`, so the embeddability probability does not tend to `0`. -/
theorem not_tendsto_probEvent_isEmbeddable_zero_of_mem_closure {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : α ∈ closure (extendedHereditaryDomain r S)) :
    ¬ Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0) := by
  let _ := Fintype.ofFinite ι
  classical
  rw [closure_extendedHereditaryDomain r h0] at hα
  simp only [Set.mem_iInter, closure_extendedDensityDomain] at hα
  have hα_nonneg : ∀ i : Fin (r + 1), 0 ≤ α i := (hα S le_rfl h0).1
  let m := S.faceCount 0
  let SubS : Finset (PreAbstractSimplicialComplex ι) :=
    Finset.univ.filter fun T : PreAbstractSimplicialComplex ι ↦ T ≤ S ∧ 0 < T.faceCount 0
  let M : ℝ := (4 : ℝ) ^ m * ((m + 1 : ℝ) ^ m) * (SubS.card : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hlow : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / (M + 1) ≤ probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y) := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * m))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have h2m : 2 * m ≤ n := le_trans (le_max_right _ _) hn
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    let p := expParam r n α
    have hp : IsProbParam r p := isProbParam_expParam hn1 hα_nonneg
    let μ_S : ℝ := ∏ i : Fin (r + 1), p i ^ S.faceCount i
    have hμ_pos : 0 < μ_S :=
      Finset.prod_pos fun i _ ↦ pow_pos (Real.rpow_pos_of_pos hn_pos _) _
    have hEX_low : ((n : ℝ) / 2) ^ m * μ_S ≤ expectation r n p (copyCount h0) := by
      rw [expectation_copyCount h0 hdim]
      refine mul_le_mul_of_nonneg_right ?_ hμ_pos.le
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_vertexFinset]
      exact half_pow_mul_pow_le_descFactorial h2m
    have hEX_pos : 0 < expectation r n p (copyCount h0) :=
      lt_of_lt_of_le (mul_pos (pow_pos (by positivity) _) hμ_pos) hEX_low
    have hEX_sq_low : (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m ≤
        (expectation r n p (copyCount h0)) ^ 2 := by
      have h1 : (((n : ℝ) / 2) ^ m * μ_S) ^ 2 ≤ (expectation r n p (copyCount h0)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hEX_low 2
      have h2 : (((n : ℝ) / 2) ^ m * μ_S) ^ 2 = (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m := by
        have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
        have hn2 : ((n : ℝ) ^ m) ^ 2 = (n : ℝ) ^ (2 * m) := by
          rw [← pow_mul, mul_comm m 2]
        rw [mul_pow, div_pow (n : ℝ) 2 m, div_pow ((n : ℝ) ^ m) ((2 : ℝ) ^ m) 2, hn2, h4]
        ring
      linarith
    have hsum_le : ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
        (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1)) ≤ (SubS.card : ℝ) := by
      calc
        ∑ T ∈ SubS, (n : ℝ) ^ ((T.faceCount 0 : ℝ) *
            (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1))
          ≤ ∑ _T ∈ SubS, (1 : ℝ) := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            simp only [SubS, Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have hTle := (hα T hT.1 hT.2).2
            have hexp : (T.faceCount 0 : ℝ) *
                (∑ i : Fin (r + 1), densityRatioTerm T i (α i) - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
            exact Real.rpow_le_one_of_one_le_of_nonpos hn1_r hexp
        _ = (SubS.card : ℝ) := by simp
    have hvar_bound : variance r n p (copyCount h0) ≤
        ((μ_S ^ 2 * (n : ℝ) ^ (2 * m)) * ((m + 1 : ℝ) ^ m)) * (SubS.card : ℝ) := by
      have hv := variance_copyCount_bound h0 hn1 hdim α SubS (fun T ↦ by simp [SubS])
      exact hv.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    have hvar_ratio :
        variance r n p (copyCount h0) ≤ M * (expectation r n p (copyCount h0)) ^ 2 := by
      have hden_pos : 0 < (μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m := by positivity
      have hdiv : variance r n p (copyCount h0) / (expectation r n p (copyCount h0)) ^ 2 ≤ M := by
        calc
          variance r n p (copyCount h0) / (expectation r n p (copyCount h0)) ^ 2
            ≤ (((μ_S ^ 2 * (n : ℝ) ^ (2 * m)) * ((m + 1 : ℝ) ^ m)) * (SubS.card : ℝ)) /
                ((μ_S ^ 2 * (n : ℝ) ^ (2 * m)) / (4 : ℝ) ^ m) :=
              div_le_div₀ (by positivity) hvar_bound hden_pos hEX_sq_low
          _ = M := by
              dsimp only [M]
              field_simp [hμ_pos.ne', hn_pos.ne']
      exact (div_le_iff₀ (sq_pos_of_pos hEX_pos)).mp hdiv
    have hEX2_le : expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) ≤
        (M + 1) * (expectation r n p (copyCount h0)) ^ 2 := by
      have hv := variance_eq_expectation_sq_sub r n p (copyCount h0)
      linarith
    have hEX2_pos : 0 < expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) := by
      have hv_nonneg : 0 ≤ variance r n p (copyCount h0) := by
        rw [variance_def, expectation_def]
        exact Finset.sum_nonneg fun Y _ ↦ mul_nonneg (probWeight_nonneg hp Y.1) (sq_nonneg _)
      have hv := variance_eq_expectation_sq_sub r n p (copyCount h0)
      nlinarith
    -- Paley–Zygmund via nonnegativity of `∑_{Y ∈ E} w_Y (t - X_Y)^2` at `t = E[X^2] / E[X]`.
    let t : ℝ := expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) / expectation r n p (copyCount h0)
    have hquad_nonneg : 0 ≤
        probEvent r n p (fun Y ↦ IsEmbeddable S Y) * t ^ 2 -
          2 * t * expectation r n p (copyCount h0) +
          expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) := by
      have hterm_nonneg : ∀ Y : SubcomplexSpace r n,
          0 ≤ (Set.indicator {Y : SubcomplexSpace r n | IsEmbeddable S Y.1}
                (fun Y ↦ probWeight r n p Y.1) Y) * t ^ 2 -
              2 * t * (probWeight r n p Y.1 * copyCount h0 Y.1) +
              probWeight r n p Y.1 * (copyCount h0 Y.1) ^ 2 := by
        intro Y
        have hw := probWeight_nonneg hp Y.1
        by_cases hY : IsEmbeddable S Y.1
        · rw [Set.indicator_of_mem
            (show Y ∈ {Y : SubcomplexSpace r n | IsEmbeddable S Y.1} from hY)]
          have hsq : 0 ≤ probWeight r n p Y.1 * (t - copyCount h0 Y.1) ^ 2 :=
            mul_nonneg hw (sq_nonneg _)
          linarith
        · rw [Set.indicator_of_notMem
            (show Y ∉ {Y : SubcomplexSpace r n | IsEmbeddable S Y.1} from hY)]
          have hX0 : copyCount h0 Y.1 = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnotj : ¬ embedFromSubtype h0 j ≤ Y.1 := fun hj ↦
              hY ((isEmbeddable_iff_exists_subtype h0 Y.1).mpr ⟨j, hj⟩)
            simp [copyIndicator, hnotj]
          simp [hX0]
      have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (SubcomplexSpace r n)))
        fun Y _ ↦ hterm_nonneg Y
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        at hsum
      simpa only [probEvent_def, expectation_def] using hsum
    have hpz : (expectation r n p (copyCount h0)) ^ 2 ≤
        probEvent r n p (fun Y ↦ IsEmbeddable S Y) *
          expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) := by
      have hcancel : t * expectation r n p (copyCount h0) =
          expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) :=
        div_mul_cancel₀ _ hEX_pos.ne'
      have hmul : 0 ≤ probEvent r n p (fun Y ↦ IsEmbeddable S Y) * t ^ 2 -
          expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) := by linarith
      have htsq : t ^ 2 = (expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2)) ^ 2 /
          (expectation r n p (copyCount h0)) ^ 2 := by
        dsimp only [t]; rw [div_pow]
      rw [htsq] at hmul
      have hEX2_le' : expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2) ≤
          probEvent r n p (fun Y ↦ IsEmbeddable S Y) *
            ((expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2)) ^ 2 /
              (expectation r n p (copyCount h0)) ^ 2) := by linarith
      have hmul2 := mul_le_mul_of_nonneg_right hEX2_le' (sq_pos_of_pos hEX_pos).le
      have hsimp : probEvent r n p (fun Y ↦ IsEmbeddable S Y) *
          ((expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2)) ^ 2 /
            (expectation r n p (copyCount h0)) ^ 2) *
          (expectation r n p (copyCount h0)) ^ 2 =
          probEvent r n p (fun Y ↦ IsEmbeddable S Y) *
            (expectation r n p (fun Y ↦ (copyCount h0 Y) ^ 2)) ^ 2 := by
        field_simp [hEX_pos.ne']
      rw [hsimp] at hmul2
      nlinarith
    have hprob_ge : (expectation r n p (copyCount h0)) ^ 2 ≤
        probEvent r n p (fun Y ↦ IsEmbeddable S Y) *
          ((M + 1) * (expectation r n p (copyCount h0)) ^ 2) :=
      hpz.trans (mul_le_mul_of_nonneg_left hEX2_le (probEvent_nonneg hp _))
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hEX_pos]
  intro htend
  have hle0 : (1 : ℝ) / (M + 1) ≤ 0 := ge_of_tendsto htend hlow
  have hpos : (0 : ℝ) < (1 : ℝ) / (M + 1) := by positivity
  linarith

/-- **Lemma 3.5**: Summary of embeddability thresholds in terms of `\tilde{\mathcal{M}}(S)`:
1. If `\alpha \in \tilde{\mathcal{M}}(S)`, then `S` embeds into `Y \in Y_r(n, n^{-\alpha})` a.a.s.
2. If `\alpha \in \mathbb{R}_{\ge 0}^{r+1} \setminus \overline{\tilde{\mathcal{M}}(S)}`, then
   `S` does not embed into `Y \in Y_r(n, n^{-\alpha})` a.a.s. -/
theorem containment_summary {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ} :
    (α ∈ extendedHereditaryDomain r S →
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 1)) ∧
    ((∀ i : Fin (r + 1), 0 ≤ α i) → α ∉ closure (extendedHereditaryDomain r S) →
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0)) := by
  refine ⟨tendsto_probEvent_isEmbeddable_one h0 hdim, fun hα hnot ↦ ?_⟩
  rw [closure_extendedHereditaryDomain r h0] at hnot
  simp only [Set.mem_iInter, not_forall] at hnot
  obtain ⟨T, hTS, hT0, hTnot⟩ := hnot
  have hTdim : ∀ σ ∈ T, σ.card ≤ r + 1 := fun σ hσ ↦ hdim σ (hTS hσ)
  have hT_lim := tendsto_probEvent_isEmbeddable_zero_of_notMem_closure hT0 hTdim hα hTnot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hT_lim (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · by_cases hn : 1 ≤ n
    · exact probEvent_nonneg (isProbParam_expParam hn hα) _
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [probEvent_isEmbeddable_zero_eq_zero h0]
  · by_cases hn : 1 ≤ n
    · refine probEvent_mono (isProbParam_expParam hn hα) fun Y _ ⟨J, hinj, hmap⟩ ↦ ?_
      refine ⟨J, hinj.mono fun v hv ↦ hTS hv, fun σ hσ ↦ hmap σ (hTS hσ)⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [probEvent_isEmbeddable_zero_eq_zero h0, probEvent_isEmbeddable_zero_eq_zero hT0]

end SecondMoment

end

end Papers.arxiv_1412_5805
