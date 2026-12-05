module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1412_5805.SecondMoment

/-!
# Thinning Kernel and Disjoint Half-Vertex-Set Independence

Auxiliary probabilistic machinery for the boundary exclusion in Corollary 3.6
(`Papers.«arxiv-1412.5805».ReducedDomain`):

- A face-wise independent thinning Markov kernel coupling `Y_r(k; p)` to `Y_r(k; c * p)`, yielding
  the embeddability thinning bound `probEvent_isEmbeddable_mul_ge`.
- Disjoint half-vertex-set pullback independence on `Fin (2 * k)`
  (`probEvent_pullback_left_and_right`), derived directly from Lemma 2.2.
-/

open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

section ThinningAndDisjointHalves

/-! #### 3a. Thinning kernel and disjoint half-vertex-set independence for boundary exclusion -/

private theorem faceCount_skeleton_le {ι : Type*} (Y : PreAbstractSimplicialComplex ι)
    {r i : ℕ} (hi : i ≤ r) : (Y.skeleton r).faceCount i = Y.faceCount i := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  congr 1; ext σ
  simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_skeleton]
  exact ⟨fun ⟨⟨hY, _⟩, hc⟩ ↦ ⟨hY, hc⟩, fun ⟨hY, hc⟩ ↦ ⟨⟨hY, by omega⟩, hc⟩⟩

private theorem externalFaceCount_skeleton_le {ι : Type*} (Y : PreAbstractSimplicialComplex ι)
    {r i : ℕ} (hi : i ≤ r) : externalFaceCount (Y.skeleton r) i = externalFaceCount Y i := by
  rw [externalFaceCount_def, externalFaceCount_def]
  congr 1; ext σ
  simp only [Set.mem_ofPred_eq, isExternalFace_iff, PreAbstractSimplicialComplex.mem_skeleton]
  refine ⟨fun ⟨⟨hne, hnot, hbdry⟩, hc⟩ ↦ ⟨⟨hne, fun hY ↦ hnot ⟨hY, by omega⟩,
      fun τ hτσ hτ ↦ (hbdry τ hτσ hτ).1⟩, hc⟩,
    fun ⟨⟨hne, hnot, hbdry⟩, hc⟩ ↦ ⟨⟨hne, fun ⟨hY, _⟩ ↦ hnot hY,
      fun τ hτσ hτ ↦ ⟨hbdry τ hτσ hτ, by have := Finset.card_lt_card hτσ; omega⟩⟩, hc⟩⟩

private theorem probWeight_succ_factor {r n : ℕ} (p : Fin (r + 2) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    probWeight (r + 1) n p Y =
      probWeight r n (fun i ↦ p i.castSucc) (Y.skeleton r) *
        (p (Fin.last (r + 1)) ^ Y.faceCount (r + 1) *
          (1 - p (Fin.last (r + 1))) ^ externalFaceCount Y (r + 1)) := by
  rw [probWeight_def, probWeight_def,
    Fin.prod_univ_castSucc (n := r + 1), Fin.prod_univ_castSucc (n := r + 1)]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hf : ∏ i : Fin (r + 1), p i.castSucc ^ (Y.skeleton r).faceCount i =
      ∏ i : Fin (r + 1), p i.castSucc ^ Y.faceCount i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [faceCount_skeleton_le Y (Nat.le_of_lt_succ i.2)]
  have he : ∏ i : Fin (r + 1), (1 - p i.castSucc) ^ externalFaceCount (Y.skeleton r) i =
      ∏ i : Fin (r + 1), (1 - p i.castSucc) ^ externalFaceCount Y i :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [externalFaceCount_skeleton_le Y (Nat.le_of_lt_succ i.2)]
  rw [hf, he]
  ring

private theorem finset_powerset_binomial {α : Type*} (U : Finset α) (a b : ℝ) :
    ∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) = (a + b) ^ U.card := by
  rw [Finset.sum_powerset_apply_card (f := fun k ↦ a ^ k * b ^ (U.card - k))]
  simp only [nsmul_eq_mul, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem finset_interval_binomial {α : Type*} [DecidableEq α]
    {F_A G : Finset α} (hsub : F_A ⊆ G) (x : ℝ) :
    ∑ F ∈ G.powerset.filter (F_A ⊆ ·), x ^ F.card * (1 - x) ^ (G.card - F.card) = x ^ F_A.card := by
  let D := G \ F_A
  rw [← Finset.sum_bij (s := D.powerset) (fun S _ ↦ F_A ∪ S)
    (fun S hS ↦ by
      rw [Finset.mem_powerset] at hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hsub (hS.trans Finset.sdiff_subset)), Finset.subset_union_left⟩)
    (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
      rw [Finset.mem_powerset] at hS₁ hS₂
      have hd1 : Disjoint F_A S₁ := Disjoint.mono_right hS₁ disjoint_sdiff_self_right
      have hd2 : Disjoint F_A S₂ := Disjoint.mono_right hS₂ disjoint_sdiff_self_right
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2]
      exact congrArg (· \ F_A) hEq)
    (fun F hF ↦ by
      obtain ⟨hFG, hAF⟩ := Finset.mem_filter.mp hF
      rw [Finset.mem_powerset] at hFG
      exact ⟨F \ F_A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hFG Finset.Subset.rfl),
        Finset.union_sdiff_of_subset hAF⟩)
    (fun _ _ ↦ rfl)]
  have hD : D.card = G.card - F_A.card := Finset.card_sdiff_of_subset hsub
  have hFA_le : F_A.card ≤ G.card := Finset.card_le_card hsub
  have hterm : ∀ S ∈ D.powerset,
      x ^ (F_A ∪ S).card * (1 - x) ^ (G.card - (F_A ∪ S).card) =
        x ^ F_A.card * (x ^ S.card * (1 - x) ^ (D.card - S.card)) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hdisj : Disjoint F_A S := Disjoint.mono_right hS disjoint_sdiff_self_right
    have hc : (F_A ∪ S).card = F_A.card + S.card := Finset.card_union_of_disjoint hdisj
    have hSc : S.card ≤ D.card := Finset.card_le_card hS
    have hexp : G.card - (F_A.card + S.card) = D.card - S.card := by omega
    rw [hc, hexp, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, finset_powerset_binomial]
  simp

private theorem finset_interval_thinning {α : Type*} [DecidableEq α]
    {F_Z E G : Finset α} (hFG : F_Z ⊆ G) (hEG : E ⊆ G \ F_Z) (p c : ℝ) :
    ∑ F ∈ G.powerset.filter (F_Z ⊆ ·),
      p ^ F.card * (1 - p) ^ (G.card - F.card) * (c ^ F_Z.card * (1 - c) ^ (F ∩ E).card) =
        (c * p) ^ F_Z.card * (1 - c * p) ^ E.card := by
  let R := (G \ F_Z) \ E
  have hFE : Disjoint F_Z E := Disjoint.mono_right hEG disjoint_sdiff_self_right
  have hFR : Disjoint F_Z R := Disjoint.mono_right Finset.sdiff_subset disjoint_sdiff_self_right
  have hER : Disjoint E R := disjoint_sdiff_self_right
  have hG_eq : F_Z ∪ (E ∪ R) = G := by
    rw [Finset.union_sdiff_of_subset hEG, Finset.union_sdiff_of_subset hFG]
  have hG_card : G.card = F_Z.card + E.card + R.card := by
    rw [← hG_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hFE, hFR⟩),
      Finset.card_union_of_disjoint hER, add_assoc]
  rw [← Finset.sum_bij (s := E.powerset ×ˢ R.powerset)
    (fun (P : Finset α × Finset α) _ ↦ F_Z ∪ (P.1 ∪ P.2))
    (fun ⟨S_E, S_R⟩ hP ↦ by
      obtain ⟨hSE, hSR⟩ := Finset.mem_product.mp hP
      rw [Finset.mem_powerset] at hSE hSR
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      rw [← hG_eq]
      exact Finset.union_subset_union_right (Finset.union_subset_union hSE hSR))
    (fun ⟨E₁, R₁⟩ h1 ⟨E₂, R₂⟩ h2 hEq ↦ by
      obtain ⟨hE1, hR1⟩ := Finset.mem_product.mp h1
      obtain ⟨hE2, hR2⟩ := Finset.mem_product.mp h2
      rw [Finset.mem_powerset] at hE1 hR1 hE2 hR2
      have heqE : E₁ = E₂ := by
        ext x
        have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_union] at hx
        refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
        · have hxE : x ∈ E := hE1 hx1
          rcases hx.mp (Or.inr (Or.inl hx1)) with hF | hE | hR
          · exact absurd hF (Finset.disjoint_right.mp hFE hxE)
          · exact hE
          · exact absurd (hR2 hR) (Finset.disjoint_left.mp hER hxE)
        · have hxE : x ∈ E := hE2 hx2
          rcases hx.mpr (Or.inr (Or.inl hx2)) with hF | hE | hR
          · exact absurd hF (Finset.disjoint_right.mp hFE hxE)
          · exact hE
          · exact absurd (hR1 hR) (Finset.disjoint_left.mp hER hxE)
      have heqR : R₁ = R₂ := by
        ext x
        have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_union] at hx
        refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
        · have hxR : x ∈ R := hR1 hx1
          rcases hx.mp (Or.inr (Or.inr hx1)) with hF | hE | hR
          · exact absurd hF (Finset.disjoint_right.mp hFR hxR)
          · exact absurd (hE2 hE) (Finset.disjoint_right.mp hER hxR)
          · exact hR
        · have hxR : x ∈ R := hR2 hx2
          rcases hx.mpr (Or.inr (Or.inr hx2)) with hF | hE | hR
          · exact absurd hF (Finset.disjoint_right.mp hFR hxR)
          · exact absurd (hE1 hE) (Finset.disjoint_right.mp hER hxR)
          · exact hR
      exact Prod.ext heqE heqR)
    (fun F hF ↦ by
      obtain ⟨hFG', hFZ⟩ := Finset.mem_filter.mp hF
      rw [Finset.mem_powerset] at hFG'
      refine ⟨(F ∩ E, F ∩ R), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases hx with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact hFZ h
        · exact h
        · exact h
      · have hxG : x ∈ F_Z ∪ (E ∪ R) := hG_eq ▸ hFG' hx
        simp only [Finset.mem_union] at hxG
        rcases hxG with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hx, h⟩)
        · exact Or.inr (Or.inr ⟨hx, h⟩))
    (fun _ _ ↦ rfl)]
  have hterm : ∀ P ∈ E.powerset ×ˢ R.powerset,
      p ^ (F_Z ∪ (P.1 ∪ P.2)).card * (1 - p) ^ (G.card - (F_Z ∪ (P.1 ∪ P.2)).card) *
        (c ^ F_Z.card * (1 - c) ^ ((F_Z ∪ (P.1 ∪ P.2)) ∩ E).card) =
        (c * p) ^ F_Z.card *
          ((p * (1 - c)) ^ P.1.card * (1 - p) ^ (E.card - P.1.card)) *
          (p ^ P.2.card * (1 - p) ^ (R.card - P.2.card)) := by
    rintro ⟨S_E, S_R⟩ hP
    obtain ⟨hSE, hSR⟩ := Finset.mem_product.mp hP
    rw [Finset.mem_powerset] at hSE hSR
    have hd1 : Disjoint F_Z (S_E ∪ S_R) :=
      Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono_right hSE hFE, Disjoint.mono_right hSR hFR⟩
    have hd2 : Disjoint S_E S_R := Disjoint.mono hSE hSR hER
    have hcard : (F_Z ∪ (S_E ∪ S_R)).card = F_Z.card + S_E.card + S_R.card := by
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
    have hinter : (F_Z ∪ (S_E ∪ S_R)) ∩ E = S_E := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨hx, hxE⟩ ↦ ?_, fun hx ↦ ⟨Or.inr (Or.inl hx), hSE hx⟩⟩
      rcases hx with hF | hE | hR
      · exact absurd hF (Finset.disjoint_right.mp hFE hxE)
      · exact hE
      · exact absurd (hSR hR) (Finset.disjoint_left.mp hER hxE)
    have hSE_le : S_E.card ≤ E.card := Finset.card_le_card hSE
    have hSR_le : S_R.card ≤ R.card := Finset.card_le_card hSR
    have hexp : G.card - (F_Z.card + S_E.card + S_R.card) =
        (E.card - S_E.card) + (R.card - S_R.card) := by omega
    rw [hcard, hinter, hexp, pow_add, pow_add, pow_add, mul_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  have hinner : ∀ S_E ∈ E.powerset,
      ∑ S_R ∈ R.powerset, (c * p) ^ F_Z.card *
        ((p * (1 - c)) ^ S_E.card * (1 - p) ^ (E.card - S_E.card)) *
        (p ^ S_R.card * (1 - p) ^ (R.card - S_R.card)) =
        (c * p) ^ F_Z.card * ((p * (1 - c)) ^ S_E.card * (1 - p) ^ (E.card - S_E.card)) := by
    intro S_E _
    rw [← Finset.mul_sum, finset_powerset_binomial]
    simp
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, finset_powerset_binomial]
  have hsimp : p * (1 - c) + (1 - p) = 1 - c * p := by ring
  rw [hsimp]

private noncomputable def relExternalFaceCount {n : ℕ}
    (Y Z : PreAbstractSimplicialComplex (Fin n)) (i : ℕ) : ℕ :=
  Set.ncard {σ : Finset (Fin n) | σ ∈ Y ∧ IsExternalFace Z σ ∧ σ.card = i + 1}

private theorem relExternalFaceCount_skeleton_le {n r i : ℕ}
    (Y Z : PreAbstractSimplicialComplex (Fin n)) (hi : i ≤ r) :
    relExternalFaceCount (Y.skeleton r) (Z.skeleton r) i = relExternalFaceCount Y Z i := by
  unfold relExternalFaceCount
  congr 1; ext σ
  simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_skeleton, isExternalFace_iff]
  refine ⟨fun ⟨⟨hY, _⟩, ⟨hne, hnot, hbdry⟩, hc⟩ ↦
      ⟨hY, ⟨hne, fun hZ ↦ hnot ⟨hZ, by omega⟩, fun τ hτσ hτ ↦ (hbdry τ hτσ hτ).1⟩, hc⟩,
    fun ⟨hY, ⟨hne, hnot, hbdry⟩, hc⟩ ↦
      ⟨⟨hY, by omega⟩, ⟨hne, fun ⟨hZ, _⟩ ↦ hnot hZ,
        fun τ hτσ hτ ↦ ⟨hbdry τ hτσ hτ, by have := Finset.card_lt_card hτσ; omega⟩⟩, hc⟩⟩

private noncomputable def thinKernel (r n : ℕ) (c : Fin (r + 1) → ℝ)
    (Y Z : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  (∏ i : Fin (r + 1), c i ^ Z.faceCount i) *
    (∏ i : Fin (r + 1), (1 - c i) ^ relExternalFaceCount Y Z i)

private theorem thinKernel_nonneg {r n : ℕ} {c : Fin (r + 1) → ℝ} (hc : IsProbParam r c)
    (Y Z : PreAbstractSimplicialComplex (Fin n)) : 0 ≤ thinKernel r n c Y Z :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i).1 _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sub_nonneg.mpr (hc i).2) _)

private theorem thinKernel_succ_factor {r n : ℕ} (c : Fin (r + 2) → ℝ)
    (Y Z : PreAbstractSimplicialComplex (Fin n)) :
    thinKernel (r + 1) n c Y Z =
      thinKernel r n (fun i ↦ c i.castSucc) (Y.skeleton r) (Z.skeleton r) *
        (c (Fin.last (r + 1)) ^ Z.faceCount (r + 1) *
          (1 - c (Fin.last (r + 1))) ^ relExternalFaceCount Y Z (r + 1)) := by
  unfold thinKernel
  rw [Fin.prod_univ_castSucc (n := r + 1), Fin.prod_univ_castSucc (n := r + 1)]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hf : ∏ i : Fin (r + 1), c i.castSucc ^ (Z.skeleton r).faceCount i =
      ∏ i : Fin (r + 1), c i.castSucc ^ Z.faceCount i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [faceCount_skeleton_le Z (Nat.le_of_lt_succ i.2)]
  have he : ∏ i : Fin (r + 1),
      (1 - c i.castSucc) ^ relExternalFaceCount (Y.skeleton r) (Z.skeleton r) i =
      ∏ i : Fin (r + 1), (1 - c i.castSucc) ^ relExternalFaceCount Y Z i :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [relExternalFaceCount_skeleton_le Y Z (Nat.le_of_lt_succ i.2)]
  rw [hf, he]
  ring

private theorem sum_thinKernel_Icc :
    ∀ {r n : ℕ} {c : Fin (r + 1) → ℝ} {A Y : PreAbstractSimplicialComplex (Fin n)},
      A ≤ Y → Y ≤ ambientSkeleton r n →
      (∑ Z : SubcomplexSpace r n,
        Set.indicator {Z : SubcomplexSpace r n | A ≤ Z.1 ∧ Z.1 ≤ Y}
          (fun Z ↦ thinKernel r n c Y Z.1) Z) =
        ∏ i : Fin (r + 1), c i ^ A.faceCount i
  | 0, n, c, A, Y, hAY, hY => by
      classical
      let F_A : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ A
      let F_Y : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ Y
      have hFAY : F_A ⊆ F_Y := fun v hv ↦ by
        simp only [F_A, F_Y, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hAY hv
      have hcardA : F_A.card = A.faceCount 0 := by
        rw [PreAbstractSimplicialComplex.faceCount_def]
        have heq : {σ : Finset (Fin n) | σ ∈ A ∧ σ.card = 1} =
            ((F_A.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
          ext σ
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, F_A,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hA, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
          exact ⟨v, hA, rfl⟩
        rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective]
      let toSub : Finset (Fin n) → SubcomplexSpace 0 n := fun S ↦
        ⟨{ faces := {σ | ∃ v ∈ S, σ = {v}}
           isRelLowerSet_faces := by
             rintro σ ⟨v, hv, rfl⟩
             refine ⟨Finset.singleton_nonempty v, fun {τ} hτσ hτ ↦ ?_⟩
             cases Finset.subset_singleton_iff.mp hτσ with
             | inl h => exact absurd h hτ.ne_empty
             | inr h => exact ⟨v, hv, h⟩ },
         fun σ ⟨v, _, hσ⟩ ↦ hσ ▸ mem_ambientSkeleton.mpr ⟨Finset.singleton_nonempty v, by simp⟩⟩
      let Dom := Finset.univ.filter fun Z : SubcomplexSpace 0 n ↦ A ≤ Z.1 ∧ Z.1 ≤ Y
      have hind : ∀ Z : SubcomplexSpace 0 n,
          Set.indicator {Z : SubcomplexSpace 0 n | A ≤ Z.1 ∧ Z.1 ≤ Y}
            (fun Z ↦ thinKernel 0 n c Y Z.1) Z =
            if A ≤ Z.1 ∧ Z.1 ≤ Y then thinKernel 0 n c Y Z.1 else 0 := fun Z ↦ by
        by_cases hZ : A ≤ Z.1 ∧ Z.1 ≤ Y <;> simp [hZ]
      simp_rw [hind]
      rw [← Finset.sum_filter]
      rw [← Finset.sum_bij (s := F_Y.powerset.filter (F_A ⊆ ·)) (fun S _ ↦ toSub S)
        (fun S hS ↦ by
          obtain ⟨hSY, hAS⟩ := Finset.mem_filter.mp hS
          rw [Finset.mem_powerset] at hSY
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro σ hσA
            have hc := (mem_ambientSkeleton.mp (hY (hAY hσA))).2
            have hne := (A.isRelLowerSet_faces hσA).1
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hne))
            exact ⟨v, hAS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσA⟩), rfl⟩
          · rintro σ ⟨v, hv, rfl⟩
            exact (Finset.mem_filter.mp (hSY hv)).2)
        (fun S₁ _ S₂ _ hEq ↦ by
          ext v
          have hm := SetLike.ext_iff.mp (congrArg Subtype.val hEq) {v}
          change (∃ w ∈ S₁, ({v} : Finset (Fin n)) = {w}) ↔
            (∃ w ∈ S₂, ({v} : Finset (Fin n)) = {w}) at hm
          simpa [Finset.singleton_inj] using hm)
        (fun Z hZ ↦ by
          obtain ⟨-, hAZ, hZY⟩ := Finset.mem_filter.mp hZ
          let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ Z.1
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZY (Finset.mem_filter.mp hv).2⟩,
            fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAZ (Finset.mem_filter.mp hv).2⟩⟩,
            ?_⟩
          apply Subtype.ext; apply SetLike.ext; intro σ
          change (∃ v ∈ S, σ = {v}) ↔ σ ∈ Z.1
          refine ⟨fun ⟨v, hv, hσ⟩ ↦ hσ ▸ (Finset.mem_filter.mp hv).2, fun hσZ ↦ ?_⟩
          have hc := (mem_ambientSkeleton.mp (Z.2 hσZ)).2
          have hne := (Z.1.isRelLowerSet_faces hσZ).1
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hne))
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσZ⟩, rfl⟩)
        (fun _ _ ↦ rfl)]
      have hterm : ∀ S ∈ F_Y.powerset.filter (F_A ⊆ ·),
          thinKernel 0 n c Y (toSub S).1 = c 0 ^ S.card * (1 - c 0) ^ (F_Y.card - S.card) := by
        intro S hS
        obtain ⟨hSY, _⟩ := Finset.mem_filter.mp hS
        rw [Finset.mem_powerset] at hSY
        have hf0 : (toSub S).1.faceCount 0 = S.card := by
          rw [PreAbstractSimplicialComplex.faceCount_def]
          have heq : {σ : Finset (Fin n) | σ ∈ (toSub S).1 ∧ σ.card = 1} =
              ((S.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
            ext σ
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
            change (∃ v ∈ S, σ = {v}) ∧ σ.card = 1 ↔ ∃ v ∈ S, {v} = σ
            exact ⟨fun ⟨⟨v, hv, h⟩, _⟩ ↦ ⟨v, hv, h.symm⟩,
              fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv, h.symm⟩, h ▸ Finset.card_singleton v⟩⟩
          rw [heq, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ Finset.singleton_injective]
        have he0 : relExternalFaceCount Y (toSub S).1 0 = F_Y.card - S.card := by
          unfold relExternalFaceCount
          have heq : {σ : Finset (Fin n) |
              σ ∈ Y ∧ IsExternalFace (toSub S).1 σ ∧ σ.card = 1} =
              (((F_Y \ S).image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
            ext σ
            simp only [Set.mem_ofPred_eq, isExternalFace_iff, Finset.mem_coe, Finset.mem_image,
              Finset.mem_sdiff, F_Y, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hσY, ⟨_, hnot, _⟩, hc⟩ ↦ ?_, fun ⟨v, ⟨hvY, hvS⟩, h⟩ ↦ ?_⟩
            · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
              exact ⟨v, ⟨hσY, fun hvS ↦ hnot ⟨v, hvS, rfl⟩⟩, rfl⟩
            · subst h
              refine ⟨hvY, ⟨Finset.singleton_nonempty v, ?_, ?_⟩, Finset.card_singleton v⟩
              · rintro ⟨w, hwS, hEq⟩
                exact hvS ((Finset.singleton_inj.mp hEq) ▸ hwS)
              · intro τ hτ hτne
                have h1 := Finset.card_lt_card hτ
                rw [Finset.card_singleton] at h1
                have h2 := Finset.card_pos.mpr hτne
                omega
          rw [heq, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ Finset.singleton_injective,
            Finset.card_sdiff_of_subset hSY]
        unfold thinKernel
        rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.val_zero, hf0, he0]
      rw [Finset.sum_congr rfl hterm, finset_interval_binomial hFAY, hcardA, Fin.prod_univ_one,
        Fin.val_zero]
  | r + 1, n, c, A, Y, hAY, hY => by
      classical
      let c' : Fin (r + 1) → ℝ := fun i ↦ c i.castSucc
      let A' := A.skeleton r
      let Y' := Y.skeleton r
      have hA'Y' : A' ≤ Y' := fun _ h ↦
        PreAbstractSimplicialComplex.mem_skeleton.mpr
          ⟨hAY (PreAbstractSimplicialComplex.mem_skeleton.mp h).1,
            (PreAbstractSimplicialComplex.mem_skeleton.mp h).2⟩
      have hY' : Y' ≤ ambientSkeleton r n := fun σ h ↦
        let ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
        mem_ambientSkeleton.mpr ⟨(Y.isRelLowerSet_faces h1).1, h2⟩
      let proj : SubcomplexSpace (r + 1) n → SubcomplexSpace r n := fun Z ↦
        ⟨Z.1.skeleton r, fun σ h ↦
          let ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
          mem_ambientSkeleton.mpr ⟨(Z.1.isRelLowerSet_faces h1).1, h2⟩⟩
      let Dom₁ := Finset.univ.filter fun Z : SubcomplexSpace (r + 1) n ↦ A ≤ Z.1 ∧ Z.1 ≤ Y
      let Dom₀ := Finset.univ.filter fun Z₀ : SubcomplexSpace r n ↦ A' ≤ Z₀.1 ∧ Z₀.1 ≤ Y'
      have hind₁ : ∀ Z : SubcomplexSpace (r + 1) n,
          Set.indicator {Z : SubcomplexSpace (r + 1) n | A ≤ Z.1 ∧ Z.1 ≤ Y}
            (fun Z ↦ thinKernel (r + 1) n c Y Z.1) Z =
            if A ≤ Z.1 ∧ Z.1 ≤ Y then thinKernel (r + 1) n c Y Z.1 else 0 := fun Z ↦ by
        by_cases hZ : A ≤ Z.1 ∧ Z.1 ≤ Y <;> simp [hZ]
      simp_rw [hind₁]
      rw [← Finset.sum_filter]
      have hmaps : ∀ Z ∈ Dom₁, proj Z ∈ Dom₀ := fun Z hZ ↦ by
        obtain ⟨-, hAZ, hZY⟩ := Finset.mem_filter.mp hZ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ ?_, fun _ h ↦ ?_⟩
        · obtain ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
          exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hAZ h1, h2⟩
        · obtain ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
          exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hZY h1, h2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      let F_A : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ A ∧ σ.card = r + 2
      have hFA_card : F_A.card = A.faceCount (r + 1) := by
        rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
        congr 1; ext σ; simp [F_A]
      let G_Y : SubcomplexSpace r n → Finset (Finset (Fin n)) := fun Z₀ ↦
        Finset.univ.filter fun σ ↦
          σ ∈ Y ∧ σ.card = r + 2 ∧ ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Z₀.1
      have hfiber : ∀ Z₀ ∈ Dom₀,
          ∑ Z ∈ Dom₁.filter (fun Z ↦ proj Z = Z₀), thinKernel (r + 1) n c Y Z.1 =
            thinKernel r n c' Y' Z₀.1 * c (Fin.last (r + 1)) ^ A.faceCount (r + 1) := by
        intro Z₀ hZ₀
        obtain ⟨-, hA'Z₀, hZ₀Y'⟩ := Finset.mem_filter.mp hZ₀
        have hFAG : F_A ⊆ G_Y Z₀ := fun σ hσ ↦ by
          obtain ⟨-, hσA, hc⟩ := Finset.mem_filter.mp hσ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAY hσA, hc, fun τ hτσ hτ ↦ hA'Z₀ ?_⟩
          have hτc := Finset.card_lt_card hτσ
          exact PreAbstractSimplicialComplex.mem_skeleton.mpr
            ⟨boundary_mem_of_mem hσA hτσ hτ, by omega⟩
        let lift : (F : Finset (Finset (Fin n))) → F ⊆ G_Y Z₀ → SubcomplexSpace (r + 1) n :=
          fun F hFsub ↦
            ⟨{ faces := Z₀.1.faces ∪ (F : Set (Finset (Fin n)))
               isRelLowerSet_faces := by
                 rintro σ (hσZ | hσF)
                 · exact ⟨(Z₀.1.isRelLowerSet_faces hσZ).1,
                     fun {τ} hτσ hτ ↦ Or.inl ((Z₀.1.isRelLowerSet_faces hσZ).2 hτσ hτ)⟩
                 · obtain ⟨-, hσY, _, hbdry⟩ := Finset.mem_filter.mp (hFsub hσF)
                   refine ⟨(Y.isRelLowerSet_faces hσY).1, fun {τ} hτσ hτ ↦ ?_⟩
                   by_cases heq : τ = σ
                   · exact Or.inr (heq ▸ hσF)
                   · exact Or.inl (hbdry τ (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩) hτ) },
             by
               rintro σ (hσZ | hσF)
               · obtain ⟨hne, hc⟩ := mem_ambientSkeleton.mp (Z₀.2 hσZ)
                 exact mem_ambientSkeleton.mpr ⟨hne, by omega⟩
               · obtain ⟨-, hσY, hc, _⟩ := Finset.mem_filter.mp (hFsub hσF)
                 exact mem_ambientSkeleton.mpr ⟨(Y.isRelLowerSet_faces hσY).1, by omega⟩⟩
        let liftTotal : Finset (Finset (Fin n)) → SubcomplexSpace (r + 1) n := fun F ↦
          if h : F ⊆ G_Y Z₀ then lift F h else ⟨⊥, bot_le⟩
        have hlift_eq : ∀ (F : Finset (Finset (Fin n)))
            (hF : F ∈ (G_Y Z₀).powerset.filter (F_A ⊆ ·)),
            liftTotal F = lift F (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) :=
          fun F hF ↦ dite_eq_left (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
        have hskel_lift : ∀ (F : Finset (Finset (Fin n))) (hF : F ⊆ G_Y Z₀),
            proj (lift F hF) = Z₀ := fun F hF ↦ by
          apply Subtype.ext; apply SetLike.ext; intro σ
          simp only [proj, lift, PreAbstractSimplicialComplex.mem_skeleton]
          change (σ ∈ Z₀.1 ∨ σ ∈ F) ∧ σ.card ≤ r + 1 ↔ σ ∈ Z₀.1
          refine ⟨fun ⟨h, hc⟩ ↦ h.elim id fun hFσ ↦ ?_,
            fun h ↦ ⟨Or.inl h, (mem_ambientSkeleton.mp (Z₀.2 h)).2⟩⟩
          have hc2 := (Finset.mem_filter.mp (hF hFσ)).2.2.1
          omega
        rw [← Finset.sum_bij (s := (G_Y Z₀).powerset.filter (F_A ⊆ ·))
          (fun F _ ↦ liftTotal F)
          (fun F hF ↦ by
            have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
            have hFAsub := (Finset.mem_filter.mp hF).2
            rw [hlift_eq F hF]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              hskel_lift F hFsub⟩
            · intro σ hσA
              have hcA := (mem_ambientSkeleton.mp (hY (hAY hσA))).2
              by_cases hc : σ.card ≤ r + 1
              · exact Or.inl (hA'Z₀ (PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hσA, hc⟩))
              · exact Or.inr (hFAsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσA, by omega⟩))
            · rintro σ (hσZ | hσF)
              · exact PreAbstractSimplicialComplex.skeleton_le Y r (hZ₀Y' hσZ)
              · exact (Finset.mem_filter.mp (hFsub hσF)).2.1)
          (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
            have hF₁s := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₁).1
            have hF₂s := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₂).1
            rw [hlift_eq F₁ hF₁, hlift_eq F₂ hF₂] at hEq
            ext σ
            have hm := SetLike.ext_iff.mp (congrArg Subtype.val hEq) σ
            change σ ∈ Z₀.1 ∨ σ ∈ F₁ ↔ σ ∈ Z₀.1 ∨ σ ∈ F₂ at hm
            refine ⟨fun h1 ↦ (hm.mp (Or.inr h1)).elim (fun hZ ↦ ?_) id,
              fun h2 ↦ (hm.mpr (Or.inr h2)).elim (fun hZ ↦ ?_) id⟩
            · have := (mem_ambientSkeleton.mp (Z₀.2 hZ)).2
              have := (Finset.mem_filter.mp (hF₁s h1)).2.2.1; omega
            · have := (mem_ambientSkeleton.mp (Z₀.2 hZ)).2
              have := (Finset.mem_filter.mp (hF₂s h2)).2.2.1; omega)
          (fun Z hZ ↦ by
            obtain ⟨hZdom, hZproj⟩ := Finset.mem_filter.mp hZ
            obtain ⟨-, hAZ, hZY⟩ := Finset.mem_filter.mp hZdom
            let F : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ Z.1 ∧ σ.card = r + 2
            have hFsub : F ⊆ G_Y Z₀ := fun σ hσ ↦ by
              obtain ⟨-, hσZ, hc⟩ := Finset.mem_filter.mp hσ
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZY hσZ, hc, fun τ hτσ hτ ↦ ?_⟩
              rw [← hZproj]
              have hτc := Finset.card_lt_card hτσ
              exact PreAbstractSimplicialComplex.mem_skeleton.mpr
                ⟨boundary_mem_of_mem hσZ hτσ hτ, by omega⟩
            have hFmem : F ∈ (G_Y Z₀).powerset.filter (F_A ⊆ ·) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFsub, fun σ hσ ↦ by
                obtain ⟨-, hσA, hc⟩ := Finset.mem_filter.mp hσ
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAZ hσA, hc⟩⟩
            refine ⟨F, hFmem, ?_⟩
            rw [hlift_eq F hFmem]
            apply Subtype.ext; apply SetLike.ext; intro σ
            change σ ∈ Z₀.1 ∨ σ ∈ F ↔ σ ∈ Z.1
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h ↦ h.elim (fun hZ₀σ ↦ ?_) And.left, fun hZσ ↦ ?_⟩
            · rw [← hZproj] at hZ₀σ
              exact PreAbstractSimplicialComplex.skeleton_le Z.1 r hZ₀σ
            · have hc := (mem_ambientSkeleton.mp (Z.2 hZσ)).2
              by_cases hc' : σ.card ≤ r + 1
              · left; rw [← hZproj]
                exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hZσ, hc'⟩
              · right; exact ⟨hZσ, by omega⟩)
          (fun _ _ ↦ rfl)]
        have hterm : ∀ F ∈ (G_Y Z₀).powerset.filter (F_A ⊆ ·),
            thinKernel (r + 1) n c Y (liftTotal F).1 =
              thinKernel r n c' Y' Z₀.1 *
                (c (Fin.last (r + 1)) ^ F.card *
                  (1 - c (Fin.last (r + 1))) ^ ((G_Y Z₀).card - F.card)) := by
          intro F hF
          have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
          rw [hlift_eq F hF, thinKernel_succ_factor]
          have hskel_eq : (lift F hFsub).1.skeleton r = Z₀.1 :=
            congrArg Subtype.val (hskel_lift F hFsub)
          have hf_r1 : (lift F hFsub).1.faceCount (r + 1) = F.card := by
            rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
            congr 1; ext σ
            change (σ ∈ Z₀.1 ∨ σ ∈ F) ∧ σ.card = r + 2 ↔ σ ∈ F
            refine ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hZ ↦ ?_) id, fun hFσ ↦
              ⟨Or.inr hFσ, (Finset.mem_filter.mp (hFsub hFσ)).2.2.1⟩⟩
            have := (mem_ambientSkeleton.mp (Z₀.2 hZ)).2; omega
          have he_r1 :
              relExternalFaceCount Y (lift F hFsub).1 (r + 1) = (G_Y Z₀).card - F.card := by
            unfold relExternalFaceCount
            rw [← Finset.card_sdiff_of_subset hFsub, ← Set.ncard_coe_finset]
            congr 1; ext σ
            simp only [Set.mem_ofPred_eq, isExternalFace_iff, Finset.mem_coe, Finset.mem_sdiff,
              G_Y, Finset.mem_filter, Finset.mem_univ, true_and]
            change (σ ∈ Y ∧ (σ.Nonempty ∧ ¬ (σ ∈ Z₀.1 ∨ σ ∈ F) ∧
                ∀ τ, τ ⊂ σ → τ.Nonempty → τ ∈ Z₀.1 ∨ τ ∈ F) ∧ σ.card = r + 2) ↔
              (σ ∈ Y ∧ σ.card = r + 2 ∧ ∀ τ, τ ⊂ σ → τ.Nonempty → τ ∈ Z₀.1) ∧ σ ∉ F
            refine ⟨fun ⟨hσY, ⟨_, hnot, hbdry⟩, hc⟩ ↦ ⟨⟨hσY, hc, fun τ hτσ hτ ↦ ?_⟩, fun hFσ ↦
                hnot (Or.inr hFσ)⟩,
              fun ⟨⟨hσY, hc, hbdry⟩, hnotF⟩ ↦ ⟨hσY, ⟨Finset.card_pos.mp (by omega), fun h ↦
                h.elim (fun hZ ↦ by have := (mem_ambientSkeleton.mp (Z₀.2 hZ)).2; omega) hnotF,
                fun τ hτσ hτ ↦ Or.inl (hbdry τ hτσ hτ)⟩, hc⟩⟩
            exact (hbdry τ hτσ hτ).elim id fun hFτ ↦ by
              have := Finset.card_lt_card hτσ
              have := (Finset.mem_filter.mp (hFsub hFτ)).2.2.1; omega
          rw [hskel_eq, hf_r1, he_r1]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          finset_interval_binomial hFAG, hFA_card]
      have hIH := sum_thinKernel_Icc (c := c') hA'Y' hY'
      have hind₀ : ∀ Z₀ : SubcomplexSpace r n,
          Set.indicator {Z₀ : SubcomplexSpace r n | A' ≤ Z₀.1 ∧ Z₀.1 ≤ Y'}
            (fun Z₀ ↦ thinKernel r n c' Y' Z₀.1) Z₀ =
            if A' ≤ Z₀.1 ∧ Z₀.1 ≤ Y' then thinKernel r n c' Y' Z₀.1 else 0 := fun Z₀ ↦ by
        by_cases hZ : A' ≤ Z₀.1 ∧ Z₀.1 ≤ Y' <;> simp [hZ]
      simp_rw [hind₀] at hIH
      rw [← Finset.sum_filter] at hIH
      have hfA_prod : ∏ i : Fin (r + 1), c i.castSucc ^ A'.faceCount i =
          ∏ i : Fin (r + 1), c i.castSucc ^ A.faceCount i :=
        Finset.prod_congr rfl fun i _ ↦ by rw [faceCount_skeleton_le A (Nat.le_of_lt_succ i.2)]
      dsimp only [c'] at hIH
      rw [hfA_prod] at hIH
      rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul, hIH, Fin.prod_univ_castSucc (n := r + 1)]
      simp only [Fin.val_castSucc, Fin.val_last]

private theorem sum_probWeight_mul_thinKernel :
    ∀ {r n : ℕ} {p c : Fin (r + 1) → ℝ} (Z : SubcomplexSpace r n),
      (∑ Y : SubcomplexSpace r n,
        Set.indicator {Y : SubcomplexSpace r n | Z.1 ≤ Y.1}
          (fun Y ↦ probWeight r n p Y.1 * thinKernel r n c Y.1 Z.1) Y) =
        probWeight r n (fun i ↦ c i * p i) Z.1
  | 0, n, p, c, Z => by
      classical
      let F_Z : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ Z.1
      let E : Finset (Fin n) := Finset.univ \ F_Z
      have hFZ_card : F_Z.card = Z.1.faceCount 0 := by
        rw [PreAbstractSimplicialComplex.faceCount_def]
        have heq : {σ : Finset (Fin n) | σ ∈ Z.1 ∧ σ.card = 1} =
            ((F_Z.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
          ext σ
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, F_Z,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hZ, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
          exact ⟨v, hZ, rfl⟩
        rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective]
      have hE_card : E.card = externalFaceCount Z.1 0 := by
        have htot := externalFaceCount_zero_add_faceCount_zero Z.1
        have hEc : E.card = n - F_Z.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ F_Z), Finset.card_fin]
        omega
      let toSub : Finset (Fin n) → SubcomplexSpace 0 n := fun S ↦
        ⟨{ faces := {σ | ∃ v ∈ S, σ = {v}}
           isRelLowerSet_faces := by
             rintro σ ⟨v, hv, rfl⟩
             refine ⟨Finset.singleton_nonempty v, fun {τ} hτσ hτ ↦ ?_⟩
             cases Finset.subset_singleton_iff.mp hτσ with
             | inl h => exact absurd h hτ.ne_empty
             | inr h => exact ⟨v, hv, h⟩ },
         fun σ ⟨v, _, hσ⟩ ↦ hσ ▸ mem_ambientSkeleton.mpr ⟨Finset.singleton_nonempty v, by simp⟩⟩
      have hind : ∀ Y : SubcomplexSpace 0 n,
          Set.indicator {Y : SubcomplexSpace 0 n | Z.1 ≤ Y.1}
            (fun Y ↦ probWeight 0 n p Y.1 * thinKernel 0 n c Y.1 Z.1) Y =
            if Z.1 ≤ Y.1 then probWeight 0 n p Y.1 * thinKernel 0 n c Y.1 Z.1 else 0 :=
        fun Y ↦ Set.indicator_apply _ _ Y
      simp_rw [hind]
      rw [← Finset.sum_filter]
      rw [← Finset.sum_bij (s := (Finset.univ : Finset (Fin n)).powerset.filter (F_Z ⊆ ·))
        (fun S _ ↦ toSub S)
        (fun S hS ↦ by
          obtain ⟨-, hFS⟩ := Finset.mem_filter.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun σ hσZ ↦ ?_⟩
          have hc := (mem_ambientSkeleton.mp (Z.2 hσZ)).2
          have hne := (Z.1.isRelLowerSet_faces hσZ).1
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hne))
          exact ⟨v, hFS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσZ⟩), rfl⟩)
        (fun S₁ _ S₂ _ hEq ↦ by
          ext v
          have hm := SetLike.ext_iff.mp (congrArg Subtype.val hEq) {v}
          change (∃ w ∈ S₁, ({v} : Finset (Fin n)) = {w}) ↔
            (∃ w ∈ S₂, ({v} : Finset (Fin n)) = {w}) at hm
          simpa [Finset.singleton_inj] using hm)
        (fun Y hY ↦ by
          obtain ⟨-, hZY⟩ := Finset.mem_filter.mp hY
          let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ Y.1
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S),
            fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZY (Finset.mem_filter.mp hv).2⟩⟩,
            ?_⟩
          apply Subtype.ext; apply SetLike.ext; intro σ
          change (∃ v ∈ S, σ = {v}) ↔ σ ∈ Y.1
          refine ⟨fun ⟨v, hv, hσ⟩ ↦ hσ ▸ (Finset.mem_filter.mp hv).2, fun hσY ↦ ?_⟩
          have hc := (mem_ambientSkeleton.mp (Y.2 hσY)).2
          have hne := (Y.1.isRelLowerSet_faces hσY).1
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hne))
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσY⟩, rfl⟩)
        (fun _ _ ↦ rfl)]
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (F_Z ⊆ ·),
          probWeight 0 n p (toSub S).1 * thinKernel 0 n c (toSub S).1 Z.1 =
            p 0 ^ S.card * (1 - p 0) ^ ((Finset.univ : Finset (Fin n)).card - S.card) *
              (c 0 ^ F_Z.card * (1 - c 0) ^ (S ∩ E).card) := by
        intro S _
        have hfS : (toSub S).1.faceCount 0 = S.card := by
          rw [PreAbstractSimplicialComplex.faceCount_def]
          have heq : {σ : Finset (Fin n) | σ ∈ (toSub S).1 ∧ σ.card = 1} =
              ((S.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
            ext σ
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
            change (∃ v ∈ S, σ = {v}) ∧ σ.card = 1 ↔ ∃ v ∈ S, {v} = σ
            exact ⟨fun ⟨⟨v, hv, h⟩, _⟩ ↦ ⟨v, hv, h.symm⟩,
              fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv, h.symm⟩, h ▸ Finset.card_singleton v⟩⟩
          rw [heq, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ Finset.singleton_injective]
        have heS :
            externalFaceCount (toSub S).1 0 = (Finset.univ : Finset (Fin n)).card - S.card := by
          have htot := externalFaceCount_zero_add_faceCount_zero (toSub S).1
          rw [hfS] at htot
          rw [Finset.card_fin]
          omega
        have hrel : relExternalFaceCount (toSub S).1 Z.1 0 = (S ∩ E).card := by
          unfold relExternalFaceCount
          have heq : {σ : Finset (Fin n) |
              σ ∈ (toSub S).1 ∧ IsExternalFace Z.1 σ ∧ σ.card = 1} =
              (((S ∩ E).image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
            ext σ
            simp only [Set.mem_ofPred_eq, isExternalFace_iff, Finset.mem_coe, Finset.mem_image,
              Finset.mem_inter, E, Finset.mem_sdiff, Finset.mem_univ, true_and, F_Z,
              Finset.mem_filter]
            change ((∃ v ∈ S, σ = {v}) ∧ (σ.Nonempty ∧ σ ∉ Z.1 ∧
                ∀ τ, τ ⊂ σ → τ.Nonempty → τ ∈ Z.1) ∧ σ.card = 1) ↔
              ∃ v, (v ∈ S ∧ ({v} : Finset (Fin n)) ∉ Z.1) ∧ {v} = σ
            refine ⟨fun ⟨⟨v, hvS, hσ⟩, ⟨_, hnot, _⟩, _⟩ ↦ ⟨v, ⟨hvS, hσ ▸ hnot⟩, hσ.symm⟩,
              fun ⟨v, ⟨hvS, hvnot⟩, hσ⟩ ↦ hσ ▸ ⟨⟨v, hvS, rfl⟩, ⟨Finset.singleton_nonempty v, hvnot,
                fun τ hτ hτne ↦ by
                  have h1 := Finset.card_lt_card hτ
                  rw [Finset.card_singleton] at h1
                  have h2 := Finset.card_pos.mpr hτne
                  omega⟩, Finset.card_singleton v⟩⟩
          rw [heq, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ Finset.singleton_injective]
        rw [probWeight_def, Fin.prod_univ_one, Fin.prod_univ_one, Fin.val_zero, hfS, heS]
        unfold thinKernel
        rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.val_zero, hFZ_card, hrel]
      rw [Finset.sum_congr rfl hterm,
        finset_interval_thinning (Finset.subset_univ F_Z) Finset.Subset.rfl, hFZ_card, hE_card,
        probWeight_def, Fin.prod_univ_one, Fin.prod_univ_one, Fin.val_zero]
  | r + 1, n, p, c, Z => by
      classical
      let p' : Fin (r + 1) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (r + 1) → ℝ := fun i ↦ c i.castSucc
      let Z₀ : SubcomplexSpace r n :=
        ⟨Z.1.skeleton r, fun σ h ↦
          let ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
          mem_ambientSkeleton.mpr ⟨(Z.1.isRelLowerSet_faces h1).1, h2⟩⟩
      let proj : SubcomplexSpace (r + 1) n → SubcomplexSpace r n := fun Y ↦
        ⟨Y.1.skeleton r, fun σ h ↦
          let ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
          mem_ambientSkeleton.mpr ⟨(Y.1.isRelLowerSet_faces h1).1, h2⟩⟩
      let Dom₁ := Finset.univ.filter fun Y : SubcomplexSpace (r + 1) n ↦ Z.1 ≤ Y.1
      let Dom₀ := Finset.univ.filter fun Y₀ : SubcomplexSpace r n ↦ Z₀.1 ≤ Y₀.1
      have hind₁ : ∀ Y : SubcomplexSpace (r + 1) n,
          Set.indicator {Y : SubcomplexSpace (r + 1) n | Z.1 ≤ Y.1}
            (fun Y ↦ probWeight (r + 1) n p Y.1 * thinKernel (r + 1) n c Y.1 Z.1) Y =
            if Z.1 ≤ Y.1 then probWeight (r + 1) n p Y.1 * thinKernel (r + 1) n c Y.1 Z.1
            else 0 := fun Y ↦ Set.indicator_apply _ _ Y
      simp_rw [hind₁]
      rw [← Finset.sum_filter]
      have hmaps : ∀ Y ∈ Dom₁, proj Y ∈ Dom₀ := fun Y hY ↦ by
        obtain ⟨-, hZY⟩ := Finset.mem_filter.mp hY
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ ?_⟩
        obtain ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp h
        exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hZY h1, h2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      let F_Z : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ Z.1 ∧ σ.card = r + 2
      let E : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun σ ↦ IsExternalFace Z.1 σ ∧ σ.card = r + 2
      have hFZ_card : F_Z.card = Z.1.faceCount (r + 1) := by
        rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
        congr 1; ext σ; simp [F_Z]
      have hE_card : E.card = externalFaceCount Z.1 (r + 1) := by
        rw [externalFaceCount_def, ← Set.ncard_coe_finset]
        congr 1; ext σ; simp [E]
      let G_all : SubcomplexSpace r n → Finset (Finset (Fin n)) := fun Y₀ ↦
        Finset.univ.filter fun σ ↦
          σ.Nonempty ∧ σ.card = r + 2 ∧ ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1
      have hfiber : ∀ Y₀ ∈ Dom₀,
          ∑ Y ∈ Dom₁.filter (fun Y ↦ proj Y = Y₀),
            probWeight (r + 1) n p Y.1 * thinKernel (r + 1) n c Y.1 Z.1 =
            (probWeight r n p' Y₀.1 * thinKernel r n c' Y₀.1 Z₀.1) *
              ((c (Fin.last (r + 1)) * p (Fin.last (r + 1))) ^ Z.1.faceCount (r + 1) *
                (1 - c (Fin.last (r + 1)) * p (Fin.last (r + 1))) ^
                  externalFaceCount Z.1 (r + 1)) := by
        intro Y₀ hY₀
        obtain ⟨-, hZ₀Y₀⟩ := Finset.mem_filter.mp hY₀
        have hFZG : F_Z ⊆ G_all Y₀ := fun σ hσ ↦ by
          obtain ⟨-, hσZ, hc⟩ := Finset.mem_filter.mp hσ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Z.1.isRelLowerSet_faces hσZ).1, hc,
            fun τ hτσ hτ ↦ hZ₀Y₀ ?_⟩
          have hτc := Finset.card_lt_card hτσ
          exact PreAbstractSimplicialComplex.mem_skeleton.mpr
            ⟨boundary_mem_of_mem hσZ hτσ hτ, by omega⟩
        have hEG : E ⊆ G_all Y₀ \ F_Z := fun σ hσ ↦ by
          obtain ⟨-, hExt, hc⟩ := Finset.mem_filter.mp hσ
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hExt.1, hc,
            fun τ hτσ hτ ↦ hZ₀Y₀ ?_⟩, fun hFZ ↦ hExt.2.1 (Finset.mem_filter.mp hFZ).2.1⟩
          have hτc := Finset.card_lt_card hτσ
          exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hExt.2.2 τ hτσ hτ, by omega⟩
        let lift : (F : Finset (Finset (Fin n))) → F ⊆ G_all Y₀ → SubcomplexSpace (r + 1) n :=
          fun F hFsub ↦
            ⟨{ faces := Y₀.1.faces ∪ (F : Set (Finset (Fin n)))
               isRelLowerSet_faces := by
                 rintro σ (hσY | hσF)
                 · exact ⟨(Y₀.1.isRelLowerSet_faces hσY).1,
                     fun {τ} hτσ hτ ↦ Or.inl ((Y₀.1.isRelLowerSet_faces hσY).2 hτσ hτ)⟩
                 · obtain ⟨-, hne, _, hbdry⟩ := Finset.mem_filter.mp (hFsub hσF)
                   refine ⟨hne, fun {τ} hτσ hτ ↦ ?_⟩
                   by_cases heq : τ = σ
                   · exact Or.inr (heq ▸ hσF)
                   · exact Or.inl (hbdry τ (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩) hτ) },
             by
               rintro σ (hσY | hσF)
               · obtain ⟨hne, hc⟩ := mem_ambientSkeleton.mp (Y₀.2 hσY)
                 exact mem_ambientSkeleton.mpr ⟨hne, by omega⟩
               · obtain ⟨-, hne, hc, _⟩ := Finset.mem_filter.mp (hFsub hσF)
                 exact mem_ambientSkeleton.mpr ⟨hne, by omega⟩⟩
        let liftTotal : Finset (Finset (Fin n)) → SubcomplexSpace (r + 1) n := fun F ↦
          if h : F ⊆ G_all Y₀ then lift F h else ⟨⊥, bot_le⟩
        have hlift_eq : ∀ (F : Finset (Finset (Fin n)))
            (hF : F ∈ (G_all Y₀).powerset.filter (F_Z ⊆ ·)),
            liftTotal F = lift F (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) :=
          fun F hF ↦ dite_eq_left (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
        have hskel_lift : ∀ (F : Finset (Finset (Fin n))) (hF : F ⊆ G_all Y₀),
            proj (lift F hF) = Y₀ := fun F hF ↦ by
          apply Subtype.ext; apply SetLike.ext; intro σ
          simp only [proj, lift, PreAbstractSimplicialComplex.mem_skeleton]
          change (σ ∈ Y₀.1 ∨ σ ∈ F) ∧ σ.card ≤ r + 1 ↔ σ ∈ Y₀.1
          refine ⟨fun ⟨h, hc⟩ ↦ h.elim id fun hFσ ↦ ?_,
            fun h ↦ ⟨Or.inl h, (mem_ambientSkeleton.mp (Y₀.2 h)).2⟩⟩
          have := (Finset.mem_filter.mp (hF hFσ)).2.2.1; omega
        rw [← Finset.sum_bij (s := (G_all Y₀).powerset.filter (F_Z ⊆ ·))
          (fun F _ ↦ liftTotal F)
          (fun F hF ↦ by
            have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
            have hFZsub := (Finset.mem_filter.mp hF).2
            rw [hlift_eq F hF]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              hskel_lift F hFsub⟩
            intro σ hσZ
            have hcZ := (mem_ambientSkeleton.mp (Z.2 hσZ)).2
            by_cases hc : σ.card ≤ r + 1
            · exact Or.inl (hZ₀Y₀ (PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hσZ, hc⟩))
            · exact Or.inr (hFZsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσZ, by omega⟩)))
          (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
            have hF₁s := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₁).1
            have hF₂s := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₂).1
            rw [hlift_eq F₁ hF₁, hlift_eq F₂ hF₂] at hEq
            ext σ
            have hm := SetLike.ext_iff.mp (congrArg Subtype.val hEq) σ
            change σ ∈ Y₀.1 ∨ σ ∈ F₁ ↔ σ ∈ Y₀.1 ∨ σ ∈ F₂ at hm
            refine ⟨fun h1 ↦ (hm.mp (Or.inr h1)).elim (fun hY ↦ ?_) id,
              fun h2 ↦ (hm.mpr (Or.inr h2)).elim (fun hY ↦ ?_) id⟩
            · have := (mem_ambientSkeleton.mp (Y₀.2 hY)).2
              have := (Finset.mem_filter.mp (hF₁s h1)).2.2.1; omega
            · have := (mem_ambientSkeleton.mp (Y₀.2 hY)).2
              have := (Finset.mem_filter.mp (hF₂s h2)).2.2.1; omega)
          (fun Y hY ↦ by
            obtain ⟨hYdom, hYproj⟩ := Finset.mem_filter.mp hY
            obtain ⟨-, hZY⟩ := Finset.mem_filter.mp hYdom
            let F : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ Y.1 ∧ σ.card = r + 2
            have hFsub : F ⊆ G_all Y₀ := fun σ hσ ↦ by
              obtain ⟨-, hσY, hc⟩ := Finset.mem_filter.mp hσ
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Y.1.isRelLowerSet_faces hσY).1, hc,
                fun τ hτσ hτ ↦ ?_⟩
              rw [← hYproj]
              have hτc := Finset.card_lt_card hτσ
              exact PreAbstractSimplicialComplex.mem_skeleton.mpr
                ⟨boundary_mem_of_mem hσY hτσ hτ, by omega⟩
            have hFmem : F ∈ (G_all Y₀).powerset.filter (F_Z ⊆ ·) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFsub, fun σ hσ ↦ by
                obtain ⟨-, hσZ, hc⟩ := Finset.mem_filter.mp hσ
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZY hσZ, hc⟩⟩
            refine ⟨F, hFmem, ?_⟩
            rw [hlift_eq F hFmem]
            apply Subtype.ext; apply SetLike.ext; intro σ
            change σ ∈ Y₀.1 ∨ σ ∈ F ↔ σ ∈ Y.1
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h ↦ h.elim (fun hY₀σ ↦ ?_) And.left, fun hYσ ↦ ?_⟩
            · rw [← hYproj] at hY₀σ
              exact PreAbstractSimplicialComplex.skeleton_le Y.1 r hY₀σ
            · have hc := (mem_ambientSkeleton.mp (Y.2 hYσ)).2
              by_cases hc' : σ.card ≤ r + 1
              · left; rw [← hYproj]
                exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hYσ, hc'⟩
              · right; exact ⟨hYσ, by omega⟩)
          (fun _ _ ↦ rfl)]
        have hterm : ∀ F ∈ (G_all Y₀).powerset.filter (F_Z ⊆ ·),
            probWeight (r + 1) n p (liftTotal F).1 *
                thinKernel (r + 1) n c (liftTotal F).1 Z.1 =
              (probWeight r n p' Y₀.1 * thinKernel r n c' Y₀.1 Z₀.1) *
                (p (Fin.last (r + 1)) ^ F.card *
                  (1 - p (Fin.last (r + 1))) ^ ((G_all Y₀).card - F.card) *
                  (c (Fin.last (r + 1)) ^ F_Z.card *
                    (1 - c (Fin.last (r + 1))) ^ (F ∩ E).card)) := by
          intro F hF
          have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
          rw [hlift_eq F hF, probWeight_succ_factor, thinKernel_succ_factor]
          have hskel_eq : (lift F hFsub).1.skeleton r = Y₀.1 :=
            congrArg Subtype.val (hskel_lift F hFsub)
          have hf_r1 : (lift F hFsub).1.faceCount (r + 1) = F.card := by
            rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
            congr 1; ext σ
            change (σ ∈ Y₀.1 ∨ σ ∈ F) ∧ σ.card = r + 2 ↔ σ ∈ F
            refine ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hY ↦ ?_) id, fun hFσ ↦
              ⟨Or.inr hFσ, (Finset.mem_filter.mp (hFsub hFσ)).2.2.1⟩⟩
            have := (mem_ambientSkeleton.mp (Y₀.2 hY)).2; omega
          have he_r1 : externalFaceCount (lift F hFsub).1 (r + 1) = (G_all Y₀).card - F.card := by
            rw [externalFaceCount_def, ← Finset.card_sdiff_of_subset hFsub, ← Set.ncard_coe_finset]
            congr 1; ext σ
            simp only [Set.mem_ofPred_eq, isExternalFace_iff, Finset.mem_coe, Finset.mem_sdiff,
              G_all, Finset.mem_filter, Finset.mem_univ, true_and]
            change ((σ.Nonempty ∧ ¬ (σ ∈ Y₀.1 ∨ σ ∈ F) ∧
                ∀ τ, τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1 ∨ τ ∈ F) ∧ σ.card = r + 2) ↔
              (σ.Nonempty ∧ σ.card = r + 2 ∧ ∀ τ, τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1) ∧ σ ∉ F
            refine ⟨fun ⟨⟨hne, hnot, hbdry⟩, hc⟩ ↦ ⟨⟨hne, hc, fun τ hτσ hτ ↦ ?_⟩, fun hFσ ↦
                hnot (Or.inr hFσ)⟩,
              fun ⟨⟨hne, hc, hbdry⟩, hnotF⟩ ↦ ⟨⟨hne, fun h ↦
                h.elim (fun hY ↦ by have := (mem_ambientSkeleton.mp (Y₀.2 hY)).2; omega) hnotF,
                fun τ hτσ hτ ↦ Or.inl (hbdry τ hτσ hτ)⟩, hc⟩⟩
            exact (hbdry τ hτσ hτ).elim id fun hFτ ↦ by
              have := Finset.card_lt_card hτσ
              have := (Finset.mem_filter.mp (hFsub hFτ)).2.2.1; omega
          have hrel_r1 : relExternalFaceCount (lift F hFsub).1 Z.1 (r + 1) = (F ∩ E).card := by
            unfold relExternalFaceCount
            rw [← Set.ncard_coe_finset]
            congr 1; ext σ
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_inter, E,
              Finset.mem_filter, Finset.mem_univ, true_and]
            change ((σ ∈ Y₀.1 ∨ σ ∈ F) ∧ IsExternalFace Z.1 σ ∧ σ.card = r + 2) ↔
              σ ∈ F ∧ IsExternalFace Z.1 σ ∧ σ.card = r + 2
            refine ⟨fun ⟨h, hExt, hc⟩ ↦ ⟨h.elim (fun hY ↦ ?_) id, hExt, hc⟩,
              fun ⟨hFσ, hExt, hc⟩ ↦ ⟨Or.inr hFσ, hExt, hc⟩⟩
            have := (mem_ambientSkeleton.mp (Y₀.2 hY)).2; omega
          rw [hskel_eq, hf_r1, he_r1, hrel_r1, hFZ_card]
          dsimp only [p', c', Z₀]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          finset_interval_thinning hFZG hEG, hFZ_card, hE_card]
      have hIH := sum_probWeight_mul_thinKernel (p := p') (c := c') Z₀
      have hind₀ : ∀ Y₀ : SubcomplexSpace r n,
          Set.indicator {Y₀ : SubcomplexSpace r n | Z₀.1 ≤ Y₀.1}
            (fun Y₀ ↦ probWeight r n p' Y₀.1 * thinKernel r n c' Y₀.1 Z₀.1) Y₀ =
            if Z₀.1 ≤ Y₀.1 then probWeight r n p' Y₀.1 * thinKernel r n c' Y₀.1 Z₀.1
            else 0 := fun Y₀ ↦ Set.indicator_apply _ _ Y₀
      simp_rw [hind₀] at hIH
      rw [← Finset.sum_filter] at hIH
      rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul, hIH]
      have hsucc := probWeight_succ_factor (fun i ↦ c i * p i) Z.1
      dsimp only [p', c', Z₀] at hsucc ⊢
      exact hsucc.symm

/-- Thinning lower bound for embeddability: multiplying the face probability vector `p`
coordinatewise by `c ∈ [0, 1]^{r+1}` reduces `\mathbb{P}_r(T \hookrightarrow Y)` by at most
the factor `\prod_i c_i^{f_i(T)}`. -/
theorem probEvent_isEmbeddable_mul_ge {ι : Type*} [Finite ι]
    {T : PreAbstractSimplicialComplex ι} (h0 : 0 < T.faceCount 0) {r k : ℕ}
    {p c : Fin (r + 1) → ℝ}
    (hp : IsProbParam r p) (hc : IsProbParam r c) :
    (∏ i : Fin (r + 1), c i ^ T.faceCount i) *
      probEvent r k p (fun Y ↦ IsEmbeddable T Y) ≤
        probEvent r k (fun i ↦ c i * p i) (fun Y ↦ IsEmbeddable T Y) := by
  let _ := Fintype.ofFinite ι
  classical
  let E : Finset (SubcomplexSpace r k) := Finset.univ.filter fun Y ↦ IsEmbeddable T Y.1
  have hE_eq : ∀ q : Fin (r + 1) → ℝ,
      probEvent r k q (fun Y ↦ IsEmbeddable T Y) = ∑ Y ∈ E, probWeight r k q Y.1 := fun q ↦ by
    rw [probEvent_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hY : IsEmbeddable T Y.1 <;> simp [hY]
  have hY_low : ∀ Y ∈ E,
      (∏ i : Fin (r + 1), c i ^ T.faceCount i) ≤
        ∑ Z ∈ E, if Z.1 ≤ Y.1 then thinKernel r k c Y.1 Z.1 else 0 := by
    intro Y hY
    have hEmb : IsEmbeddable T Y.1 := (Finset.mem_filter.mp hY).2
    obtain ⟨j, hj⟩ := (isEmbeddable_iff_exists_subtype h0 Y.1).mp hEmb
    let A := embedFromSubtype h0 j
    have hfaceA : ∏ i : Fin (r + 1), c i ^ A.faceCount i =
        ∏ i : Fin (r + 1), c i ^ T.faceCount i :=
      Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [A]
        rw [embedFromSubtype_def, faceCount_mapComplex_eq (injOn_extendEmb h0 j)]
    rw [← hfaceA, ← sum_thinKernel_Icc (c := c) hj Y.2]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    by_cases hAZ : A ≤ Z.1 ∧ Z.1 ≤ Y.1
    · have hEZ : IsEmbeddable T Z.1 := (isEmbeddable_iff_exists_subtype h0 Z.1).mpr ⟨j, hAZ.1⟩
      rw [Set.indicator_of_mem
          (show Z ∈ {Z : SubcomplexSpace r k | A ≤ Z.1 ∧ Z.1 ≤ Y.1} from hAZ),
        ite_eq_left hEZ, ite_eq_left hAZ.2]
    · rw [Set.indicator_of_notMem
        (show Z ∉ {Z : SubcomplexSpace r k | A ≤ Z.1 ∧ Z.1 ≤ Y.1} from hAZ)]
      split_ifs
      · exact thinKernel_nonneg hc Y.1 Z.1
      · exact le_rfl
      · exact le_rfl
  rw [hE_eq p, hE_eq (fun i ↦ c i * p i), Finset.mul_sum]
  calc
    ∑ Y ∈ E, (∏ i : Fin (r + 1), c i ^ T.faceCount i) * probWeight r k p Y.1
      ≤ ∑ Y ∈ E, probWeight r k p Y.1 *
          ∑ Z ∈ E, if Z.1 ≤ Y.1 then thinKernel r k c Y.1 Z.1 else 0 := by
        refine Finset.sum_le_sum fun Y hY ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hY_low Y hY) (probWeight_nonneg hp Y.1)
    _ = ∑ Z ∈ E, ∑ Y ∈ E,
          probWeight r k p Y.1 * (if Z.1 ≤ Y.1 then thinKernel r k c Y.1 Z.1 else 0) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ Z ∈ E, probWeight r k (fun i ↦ c i * p i) Z.1 := by
        refine Finset.sum_le_sum fun Z _ ↦ ?_
        rw [← sum_probWeight_mul_thinKernel (p := p) (c := c) Z]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun Y _ ↦ ?_
        by_cases hZY : Z.1 ≤ Y.1
        · rw [Set.indicator_of_mem
            (show Y ∈ {Y : SubcomplexSpace r k | Z.1 ≤ Y.1} from hZY)]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (probWeight_nonneg hp Y.1) (thinKernel_nonneg hc Y.1 Z.1)
        · rw [Set.indicator_of_notMem
            (show Y ∉ {Y : SubcomplexSpace r k | Z.1 ≤ Y.1} from hZY)]
          simp [hZY]

/-- Canonical inclusion of the left half `{0, ..., k - 1}` into `Fin (2 * k)`. -/
def leftEmb (k : ℕ) : Fin k ↪ Fin (2 * k) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Canonical inclusion of the right half `{k, ..., 2 * k - 1}` into `Fin (2 * k)`. -/
def rightEmb (k : ℕ) : Fin k ↪ Fin (2 * k) :=
  ⟨fun i ↦ ⟨k + i.1, by omega⟩, fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

/-- The left and right half embeddings have disjoint ranges in `Fin (2 * k)`. -/
theorem leftEmb_ne_rightEmb (k : ℕ) (i j : Fin k) : leftEmb k i ≠ rightEmb k j := by
  intro h
  have hv : i.1 = k + j.1 := congrArg Fin.val h
  omega

/-- Pullback of a simplicial complex along an injective vertex map `Fin k ↪ Fin (2 * k)`. -/
def pullbackEmb {k : ℕ} (f : Fin k ↪ Fin (2 * k))
    (Y : PreAbstractSimplicialComplex (Fin (2 * k))) : PreAbstractSimplicialComplex (Fin k) where
  faces := {σ : Finset (Fin k) | σ.map f ∈ Y}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨Finset.map_nonempty.mp (Y.isRelLowerSet_faces hσ).1, fun {τ} hτσ hτ ↦ ?_⟩
    exact (Y.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτ.map

private theorem pullbackEmb_le_ambientSkeleton {r k : ℕ} (f : Fin k ↪ Fin (2 * k))
    {Y : PreAbstractSimplicialComplex (Fin (2 * k))} (hY : Y ≤ ambientSkeleton r (2 * k)) :
    pullbackEmb f Y ≤ ambientSkeleton r k := fun σ hσ ↦ by
  obtain ⟨hne, hc⟩ := mem_ambientSkeleton.mp (hY hσ)
  exact mem_ambientSkeleton.mpr ⟨Finset.map_nonempty.mp hne, by simpa using hc⟩

private theorem probEvent_pullback_eq_mul {r k : ℕ} (p : Fin (r + 1) → ℝ)
    (A₁ A₂ : SubcomplexSpace r k) :
    probEvent r (2 * k) p
        (fun Y ↦ pullbackEmb (leftEmb k) Y = A₁.1 ∧ pullbackEmb (rightEmb k) Y = A₂.1) =
      probWeight r k p A₁.1 * probWeight r k p A₂.1 := by
  classical
  let A : PreAbstractSimplicialComplex (Fin (2 * k)) :=
    { faces := {σ | (∃ τ ∈ A₁.1, τ.map (leftEmb k) = σ) ∨ (∃ τ ∈ A₂.1, τ.map (rightEmb k) = σ)}
      isRelLowerSet_faces := by
        rintro σ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
        · refine ⟨(A₁.1.isRelLowerSet_faces hτ).1.map, fun {ρ} hρ hρne ↦ Or.inl ?_⟩
          let τ' := τ.filter fun v ↦ leftEmb k v ∈ ρ
          have himg : τ'.map (leftEmb k) = ρ := by
            ext x; simp only [τ', Finset.mem_map, Finset.mem_filter]
            refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hρ hx)
            exact ⟨v, ⟨hv, hx⟩, rfl⟩
          have hτ'ne : τ'.Nonempty := by
            obtain ⟨x, hx⟩ := hρne
            obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
            exact ⟨v, hv⟩
          exact ⟨τ', (A₁.1.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ τ) hτ'ne, himg⟩
        · refine ⟨(A₂.1.isRelLowerSet_faces hτ).1.map, fun {ρ} hρ hρne ↦ Or.inr ?_⟩
          let τ' := τ.filter fun v ↦ rightEmb k v ∈ ρ
          have himg : τ'.map (rightEmb k) = ρ := by
            ext x; simp only [τ', Finset.mem_map, Finset.mem_filter]
            refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hρ hx)
            exact ⟨v, ⟨hv, hx⟩, rfl⟩
          have hτ'ne : τ'.Nonempty := by
            obtain ⟨x, hx⟩ := hρne
            obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
            exact ⟨v, hv⟩
          exact ⟨τ', (A₂.1.isRelLowerSet_faces hτ).2 (Finset.filter_subset _ τ) hτ'ne, himg⟩ }
  let B : PreAbstractSimplicialComplex (Fin (2 * k)) :=
    { faces := {σ | σ ∈ ambientSkeleton r (2 * k) ∧
        (∀ τ : Finset (Fin k), τ.Nonempty → τ.map (leftEmb k) ⊆ σ → τ ∈ A₁.1) ∧
        (∀ τ : Finset (Fin k), τ.Nonempty → τ.map (rightEmb k) ⊆ σ → τ ∈ A₂.1)}
      isRelLowerSet_faces := by
        rintro σ ⟨hσsk, h1, h2⟩
        exact ⟨(mem_ambientSkeleton.mp hσsk).1, fun {ρ} hρ hρne ↦
          ⟨mem_ambientSkeleton.mpr
            ⟨hρne, (Finset.card_le_card hρ).trans (mem_ambientSkeleton.mp hσsk).2⟩,
           fun τ hτne hsub ↦ h1 τ hτne (hsub.trans hρ),
           fun τ hτne hsub ↦ h2 τ hτne (hsub.trans hρ)⟩⟩ }
  have hAB : A ≤ B := by
    rintro σ (⟨τ₀, hτ₀, rfl⟩ | ⟨τ₀, hτ₀, rfl⟩)
    · obtain ⟨hne, hc⟩ := mem_ambientSkeleton.mp (A₁.2 hτ₀)
      refine ⟨mem_ambientSkeleton.mpr ⟨hne.map, by simpa using hc⟩, fun τ hτne hsub ↦ ?_,
        fun τ ⟨v, hv⟩ hsub ↦ ?_⟩
      · have hτsub : τ ⊆ τ₀ := Finset.map_subset_map.mp hsub
        exact (A₁.1.isRelLowerSet_faces hτ₀).2 hτsub hτne
      · obtain ⟨w, _, hEq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map_of_mem _ hv))
        exact absurd hEq (leftEmb_ne_rightEmb k w v)
    · obtain ⟨hne, hc⟩ := mem_ambientSkeleton.mp (A₂.2 hτ₀)
      refine ⟨mem_ambientSkeleton.mpr ⟨hne.map, by simpa using hc⟩, fun τ ⟨v, hv⟩ hsub ↦ ?_,
        fun τ hτne hsub ↦ ?_⟩
      · obtain ⟨w, _, hEq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map_of_mem _ hv))
        exact absurd hEq.symm (leftEmb_ne_rightEmb k v w)
      · have hτsub : τ ⊆ τ₀ := Finset.map_subset_map.mp hsub
        exact (A₂.1.isRelLowerSet_faces hτ₀).2 hτsub hτne
  have hB : B ≤ ambientSkeleton r (2 * k) := fun _ h ↦ h.1
  have hExtB : ∀ σ : Finset (Fin (2 * k)), IsExternalFace B σ → σ.card ≤ r + 1 →
      (∃ τ : Finset (Fin k), IsExternalFace A₁.1 τ ∧ τ.map (leftEmb k) = σ) ∨
      (∃ τ : Finset (Fin k), IsExternalFace A₂.1 τ ∧ τ.map (rightEmb k) = σ) := by
    intro σ ⟨hσne, hσnot, hbdry⟩ hσc
    have hσsk : σ ∈ ambientSkeleton r (2 * k) := mem_ambientSkeleton.mpr ⟨hσne, hσc⟩
    have hnot12 : ¬ ((∀ τ : Finset (Fin k), τ.Nonempty → τ.map (leftEmb k) ⊆ σ → τ ∈ A₁.1) ∧
        (∀ τ : Finset (Fin k), τ.Nonempty → τ.map (rightEmb k) ⊆ σ → τ ∈ A₂.1)) :=
      fun h ↦ hσnot ⟨hσsk, h.1, h.2⟩
    rw [not_and_or] at hnot12
    rcases hnot12 with hnot1 | hnot2
    · push Not at hnot1
      obtain ⟨τ, hτne, hτsub, hτnot⟩ := hnot1
      have heq : τ.map (leftEmb k) = σ := by
        by_contra hne
        have hss : τ.map (leftEmb k) ⊂ σ := Finset.ssubset_iff_subset_ne.mpr ⟨hτsub, hne⟩
        exact hτnot ((hbdry _ hss hτne.map).2.1 τ hτne Finset.Subset.rfl)
      refine Or.inl ⟨τ, ⟨hτne, hτnot, fun ρ hρτ hρne ↦ ?_⟩, heq⟩
      have hρss : ρ.map (leftEmb k) ⊂ σ := by
        rw [← heq]; exact Finset.map_ssubset_map.mpr hρτ
      exact (hbdry _ hρss hρne.map).2.1 ρ hρne Finset.Subset.rfl
    · push Not at hnot2
      obtain ⟨τ, hτne, hτsub, hτnot⟩ := hnot2
      have heq : τ.map (rightEmb k) = σ := by
        by_contra hne
        have hss : τ.map (rightEmb k) ⊂ σ := Finset.ssubset_iff_subset_ne.mpr ⟨hτsub, hne⟩
        exact hτnot ((hbdry _ hss hτne.map).2.2 τ hτne Finset.Subset.rfl)
      refine Or.inr ⟨τ, ⟨hτne, hτnot, fun ρ hρτ hρne ↦ ?_⟩, heq⟩
      have hρss : ρ.map (rightEmb k) ⊂ σ := by
        rw [← heq]; exact Finset.map_ssubset_map.mpr hρτ
      exact (hbdry _ hρss hρne.map).2.2 ρ hρne Finset.Subset.rfl
  have hExtCond : ∀ σ : Finset (Fin (2 * k)), IsExternalFace B σ → σ.card ≤ r + 1 →
      ∀ ρ : Finset (Fin (2 * k)), ρ ⊂ σ → ρ.Nonempty → ρ ∈ A := by
    intro σ hExt hσc ρ hρσ hρne
    rcases hExtB σ hExt hσc with ⟨τ, hτExt, rfl⟩ | ⟨τ, hτExt, rfl⟩
    · let τ' := τ.filter fun v ↦ leftEmb k v ∈ ρ
      have himg : τ'.map (leftEmb k) = ρ := by
        ext x; simp only [τ', Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hρσ.1 hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
      have hτ'ne : τ'.Nonempty := by
        obtain ⟨x, hx⟩ := hρne
        obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
        exact ⟨v, hv⟩
      have hτ'ss : τ' ⊂ τ := Finset.map_ssubset_map.mp (himg.symm ▸ hρσ)
      exact Or.inl ⟨τ', hτExt.2.2 τ' hτ'ss hτ'ne, himg⟩
    · let τ' := τ.filter fun v ↦ rightEmb k v ∈ ρ
      have himg : τ'.map (rightEmb k) = ρ := by
        ext x; simp only [τ', Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hρσ.1 hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
      have hτ'ne : τ'.Nonempty := by
        obtain ⟨x, hx⟩ := hρne
        obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
        exact ⟨v, hv⟩
      have hτ'ss : τ' ⊂ τ := Finset.map_ssubset_map.mp (himg.symm ▸ hρσ)
      exact Or.inr ⟨τ', hτExt.2.2 τ' hτ'ss hτ'ne, himg⟩
  have hevent : probEvent r (2 * k) p
      (fun Y ↦ pullbackEmb (leftEmb k) Y = A₁.1 ∧ pullbackEmb (rightEmb k) Y = A₂.1) =
      probEvent r (2 * k) p (fun Y ↦ A ≤ Y ∧ Y ≤ B) := by
    rw [probEvent_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : (pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1) ↔
        (A ≤ Y.1 ∧ Y.1 ≤ B) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun σ hσY ↦ ⟨Y.2 hσY, fun τ hτne hsub ↦ ?_, fun τ hτne hsub ↦ ?_⟩⟩
        · rintro σ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
          · rw [← h1] at hτ; exact hτ
          · rw [← h2] at hτ; exact hτ
        · rw [← h1]
          exact (Y.1.isRelLowerSet_faces hσY).2 hsub hτne.map
        · rw [← h2]
          exact (Y.1.isRelLowerSet_faces hσY).2 hsub hτne.map
      · rintro ⟨hAY, hYB⟩
        refine ⟨SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, fun hτ ↦ hAY (Or.inl ⟨τ, hτ, rfl⟩)⟩,
          SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, fun hτ ↦ hAY (Or.inr ⟨τ, hτ, rfl⟩)⟩⟩
        · exact (hYB hτ).2.1 τ (Finset.map_nonempty.mp (Y.1.isRelLowerSet_faces hτ).1)
            Finset.Subset.rfl
        · exact (hYB hτ).2.2 τ (Finset.map_nonempty.mp (Y.1.isRelLowerSet_faces hτ).1)
            Finset.Subset.rfl
    by_cases hY : A ≤ Y.1 ∧ Y.1 ≤ B
    · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r (2 * k) |
            pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1} from
            hiff.mpr hY),
        Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r (2 * k) | A ≤ Y.1 ∧ Y.1 ≤ B} from hY)]
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r (2 * k) |
            pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1} from
            fun h ↦ hY (hiff.mp h)),
        Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r (2 * k) | A ≤ Y.1 ∧ Y.1 ≤ B} from
            hY)]
  have hfA : ∀ i : ℕ, A.faceCount i = A₁.1.faceCount i + A₂.1.faceCount i := fun i ↦ by
    rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
      PreAbstractSimplicialComplex.faceCount_def]
    let S₁ : Set (Finset (Fin (2 * k))) :=
      (fun τ : Finset (Fin k) ↦ τ.map (leftEmb k)) '' {τ | τ ∈ A₁.1 ∧ τ.card = i + 1}
    let S₂ : Set (Finset (Fin (2 * k))) :=
      (fun τ : Finset (Fin k) ↦ τ.map (rightEmb k)) '' {τ | τ ∈ A₂.1 ∧ τ.card = i + 1}
    have hunion : {σ : Finset (Fin (2 * k)) | σ ∈ A ∧ σ.card = i + 1} = S₁ ∪ S₂ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, S₁, S₂]
      change (((∃ τ ∈ A₁.1, τ.map (leftEmb k) = σ) ∨
          (∃ τ ∈ A₂.1, τ.map (rightEmb k) = σ)) ∧ σ.card = i + 1) ↔
        (∃ τ, (τ ∈ A₁.1 ∧ τ.card = i + 1) ∧ τ.map (leftEmb k) = σ) ∨
        (∃ τ, (τ ∈ A₂.1 ∧ τ.card = i + 1) ∧ τ.map (rightEmb k) = σ)
      refine ⟨fun ⟨h, hc⟩ ↦ h.elim
          (fun ⟨τ, hτ, hEq⟩ ↦ Or.inl ⟨τ, ⟨hτ, by rw [← hEq, Finset.card_map] at hc; exact hc⟩, hEq⟩)
          (fun ⟨τ, hτ, hEq⟩ ↦
            Or.inr ⟨τ, ⟨hτ, by rw [← hEq, Finset.card_map] at hc; exact hc⟩, hEq⟩),
        fun h ↦ h.elim
          (fun ⟨τ, ⟨hτ, hc⟩, hEq⟩ ↦ ⟨Or.inl ⟨τ, hτ, hEq⟩, by rw [← hEq, Finset.card_map, hc]⟩)
          (fun ⟨τ, ⟨hτ, hc⟩, hEq⟩ ↦ ⟨Or.inr ⟨τ, hτ, hEq⟩, by rw [← hEq, Finset.card_map, hc]⟩)⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun σ h1 h2 ↦ by
      obtain ⟨τ₁, ⟨_, hc₁⟩, rfl⟩ := h1
      obtain ⟨τ₂, ⟨_, _⟩, hEq⟩ := h2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ₁.card)
      dsimp only at hEq
      have hm : leftEmb k v ∈ τ₂.map (rightEmb k) :=
        hEq ▸ Finset.mem_map_of_mem (leftEmb k) hv
      obtain ⟨w, _, hvw⟩ := Finset.mem_map.mp hm
      exact leftEmb_ne_rightEmb k v w hvw.symm
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Finset.map_injective (leftEmb k)),
      Set.ncard_image_of_injective _ (Finset.map_injective (rightEmb k))]
  have heB : ∀ i : ℕ, i ≤ r →
      externalFaceCount B i = externalFaceCount A₁.1 i + externalFaceCount A₂.1 i := fun i hi ↦ by
    rw [externalFaceCount_def, externalFaceCount_def, externalFaceCount_def]
    let E₁ : Set (Finset (Fin (2 * k))) :=
      (fun τ : Finset (Fin k) ↦ τ.map (leftEmb k)) '' {τ | IsExternalFace A₁.1 τ ∧ τ.card = i + 1}
    let E₂ : Set (Finset (Fin (2 * k))) :=
      (fun τ : Finset (Fin k) ↦ τ.map (rightEmb k)) '' {τ | IsExternalFace A₂.1 τ ∧ τ.card = i + 1}
    have hunion : {σ : Finset (Fin (2 * k)) | IsExternalFace B σ ∧ σ.card = i + 1} = E₁ ∪ E₂ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, E₁, E₂]
      refine ⟨fun ⟨hExt, hc⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hExtB σ hExt (by omega) with ⟨τ, hτExt, rfl⟩ | ⟨τ, hτExt, rfl⟩
        · exact Or.inl ⟨τ, ⟨hτExt, by simpa using hc⟩, rfl⟩
        · exact Or.inr ⟨τ, ⟨hτExt, by simpa using hc⟩, rfl⟩
      · rcases h with ⟨τ, ⟨hτExt, hc⟩, rfl⟩ | ⟨τ, ⟨hτExt, hc⟩, rfl⟩
        · refine ⟨⟨hτExt.1.map, fun hBσ ↦ hτExt.2.1 (hBσ.2.1 τ hτExt.1 Finset.Subset.rfl),
            fun ρ hρ hρne ↦ hAB (Or.inl ?_)⟩, by simpa using hc⟩
          let τ' := τ.filter fun v ↦ leftEmb k v ∈ ρ
          have himg : τ'.map (leftEmb k) = ρ := by
            ext x; simp only [τ', Finset.mem_map, Finset.mem_filter]
            refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hρ.1 hx)
            exact ⟨v, ⟨hv, hx⟩, rfl⟩
          have hτ'ne : τ'.Nonempty := by
            obtain ⟨x, hx⟩ := hρne
            obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
            exact ⟨v, hv⟩
          exact ⟨τ', hτExt.2.2 τ' (Finset.map_ssubset_map.mp (himg.symm ▸ hρ)) hτ'ne, himg⟩
        · refine ⟨⟨hτExt.1.map, fun hBσ ↦ hτExt.2.1 (hBσ.2.2 τ hτExt.1 Finset.Subset.rfl),
            fun ρ hρ hρne ↦ hAB (Or.inr ?_)⟩, by simpa using hc⟩
          let τ' := τ.filter fun v ↦ rightEmb k v ∈ ρ
          have himg : τ'.map (rightEmb k) = ρ := by
            ext x; simp only [τ', Finset.mem_map, Finset.mem_filter]
            refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hρ.1 hx)
            exact ⟨v, ⟨hv, hx⟩, rfl⟩
          have hτ'ne : τ'.Nonempty := by
            obtain ⟨x, hx⟩ := hρne
            obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
            exact ⟨v, hv⟩
          exact ⟨τ', hτExt.2.2 τ' (Finset.map_ssubset_map.mp (himg.symm ▸ hρ)) hτ'ne, himg⟩
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun σ h1 h2 ↦ by
      obtain ⟨τ₁, ⟨_, hc₁⟩, rfl⟩ := h1
      obtain ⟨τ₂, ⟨_, _⟩, hEq⟩ := h2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ₁.card)
      dsimp only at hEq
      have hm : leftEmb k v ∈ τ₂.map (rightEmb k) :=
        hEq ▸ Finset.mem_map_of_mem (leftEmb k) hv
      obtain ⟨w, _, hvw⟩ := Finset.mem_map.mp hm
      exact leftEmb_ne_rightEmb k v w hvw.symm
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Finset.map_injective (leftEmb k)),
      Set.ncard_image_of_injective _ (Finset.map_injective (rightEmb k))]
  rw [hevent, probEvent_Icc_eq hAB hB hExtCond, probWeight_def, probWeight_def]
  have hfp : (∏ i : Fin (r + 1), p i ^ A.faceCount i) =
      (∏ i : Fin (r + 1), p i ^ A₁.1.faceCount i) *
        (∏ i : Fin (r + 1), p i ^ A₂.1.faceCount i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfA i, pow_add]
  have hep : (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount B i) =
      (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount A₁.1 i) *
        (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount A₂.1 i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [heB i (Nat.le_of_lt_succ i.2), pow_add]
  rw [hfp, hep]
  ring

/-- Independence of events on the disjoint left and right halves of `Fin (2 * k)` under
`Y_r(2k; p)`, derived directly from Lemma 2.2 (`probEvent_Icc_eq`). -/
theorem probEvent_pullback_left_and_right {r k : ℕ} (p : Fin (r + 1) → ℝ)
    (E₁ E₂ : PreAbstractSimplicialComplex (Fin k) → Prop) :
    probEvent r (2 * k) p
        (fun Y ↦ E₁ (pullbackEmb (leftEmb k) Y) ∧ E₂ (pullbackEmb (rightEmb k) Y)) =
      probEvent r k p E₁ * probEvent r k p E₂ := by
  classical
  let projPair : SubcomplexSpace r (2 * k) → SubcomplexSpace r k × SubcomplexSpace r k :=
    fun Y ↦ (⟨pullbackEmb (leftEmb k) Y.1, pullbackEmb_le_ambientSkeleton (leftEmb k) Y.2⟩,
             ⟨pullbackEmb (rightEmb k) Y.1, pullbackEmb_le_ambientSkeleton (rightEmb k) Y.2⟩)
  let S_E₁ : Finset (SubcomplexSpace r k) := Finset.univ.filter fun A ↦ E₁ A.1
  let S_E₂ : Finset (SubcomplexSpace r k) := Finset.univ.filter fun A ↦ E₂ A.1
  let Dom : Finset (SubcomplexSpace r (2 * k)) := Finset.univ.filter fun Y ↦
    E₁ (pullbackEmb (leftEmb k) Y.1) ∧ E₂ (pullbackEmb (rightEmb k) Y.1)
  have hmaps : ∀ Y ∈ Dom, projPair Y ∈ S_E₁ ×ˢ S_E₂ := fun Y hY ↦ by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hY
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hLHS : probEvent r (2 * k) p
      (fun Y ↦ E₁ (pullbackEmb (leftEmb k) Y) ∧ E₂ (pullbackEmb (rightEmb k) Y)) =
      ∑ Y ∈ Dom, probWeight r (2 * k) p Y.1 := by
    rw [probEvent_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hY : E₁ (pullbackEmb (leftEmb k) Y.1) ∧ E₂ (pullbackEmb (rightEmb k) Y.1) <;>
      simp [hY]
  have hfib : ∀ P ∈ S_E₁ ×ˢ S_E₂,
      ∑ Y ∈ Dom.filter (fun Y ↦ projPair Y = P), probWeight r (2 * k) p Y.1 =
        probWeight r k p P.1.1 * probWeight r k p P.2.1 := by
    rintro ⟨A₁, A₂⟩ hP
    obtain ⟨hA1, hA2⟩ := Finset.mem_product.mp hP
    have hE1 : E₁ A₁.1 := (Finset.mem_filter.mp hA1).2
    have hE2 : E₂ A₂.1 := (Finset.mem_filter.mp hA2).2
    have hdom_fil : Dom.filter (fun Y ↦ projPair Y = (A₁, A₂)) =
        Finset.univ.filter (fun Y ↦ Y ∈ Dom ∧ projPair Y = (A₁, A₂)) := by
      ext Y; simp
    rw [hdom_fil, ← probEvent_pullback_eq_mul p A₁ A₂, probEvent_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : (Y ∈ Dom ∧ projPair Y = (A₁, A₂)) ↔
        (pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1) := by
      constructor
      · rintro ⟨_, hEq⟩
        exact ⟨congrArg (fun p ↦ p.1.1) hEq, congrArg (fun p ↦ p.2.1) hEq⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm ▸ hE1, h2.symm ▸ hE2⟩,
          Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
    by_cases hY : pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1
    · rw [ite_eq_left (hiff.mpr hY), Set.indicator_of_mem
        (show Y ∈ {Y : SubcomplexSpace r (2 * k) |
          pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1} from hY)]
    · rw [ite_eq_right (fun h ↦ hY (hiff.mp h)), Set.indicator_of_notMem
        (show Y ∉ {Y : SubcomplexSpace r (2 * k) |
          pullbackEmb (leftEmb k) Y.1 = A₁.1 ∧ pullbackEmb (rightEmb k) Y.1 = A₂.1} from hY)]
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hR1 : probEvent r k p E₁ = ∑ A ∈ S_E₁, probWeight r k p A.1 := by
    rw [probEvent_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ by by_cases hA : E₁ A.1 <;> simp [hA]
  have hR2 : probEvent r k p E₂ = ∑ A ∈ S_E₂, probWeight r k p A.1 := by
    rw [probEvent_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ by by_cases hA : E₂ A.1 <;> simp [hA]
  rw [hR1, hR2]


end ThinningAndDisjointHalves

end

end Papers.arxiv_1412_5805
