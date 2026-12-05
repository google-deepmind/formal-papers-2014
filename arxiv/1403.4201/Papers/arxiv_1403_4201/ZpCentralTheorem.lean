module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Felipe Gonçalves Fonseca, "Graded
   polynomial identities and central polynomials of matrices over an infinite integral domain",
   arXiv:1403.4201, https://arxiv.org/abs/1403.4201, DOI:
   https://doi.org/10.1007/s12215-014-0174-6. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_1403_4201.ZpCentralDiagonal

/-!
# Section 8 (Part 3B): Proof of Theorem 8.14 (`arXiv:1403.4201v1`)

Completes the proof of Theorem 8.14 (`main.tex:1249-1324`) under augmented
$T_{\mathbb{Z}_p}$-spaces:
`gradedCentralSpace K X (zmodCanonicalGrading K K p) = gradedTSpaceSpan K (zpCentralGenSet K X p)`.
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 4. Inclusions $T_{\mathbb{Z}_p}(M_p(K)) \le W$ and `zpSpaceV1 K X p ≤ W` -/

section ZpIdealJ1Inclusion

private lemma exists_augmentedGradedEndo_zmod_tuple {K X Idx : Type*} [CommRing K] {p : ℕ}
    (r : Idx → X × Multiplicative (ZMod p)) (hr_inj : Function.Injective r)
    (img : Idx → FreeAlgebra K (X × Multiplicative (ZMod p)))
    (himg_hom : ∀ i, img i ∈ gradedGrading K X (Multiplicative (ZMod p)) (Additive.ofMul (r i).2))
    (himg_aug : ∀ i, evalZeroAlgHom K (img i) = 0) :
    ∃ φ : gradedGrading K X (Multiplicative (ZMod p)) →ₐᵍ[K]
        gradedGrading K X (Multiplicative (ZMod p)),
      IsAugmentedGradedEndo φ ∧ ∀ i : Idx, φ (ι K (r i)) = img i := by
  classical
  let v : X × Multiplicative (ZMod p) → FreeAlgebra K (X × Multiplicative (ZMod p)) := fun q ↦
    if h : ∃ i : Idx, r i = q then img h.choose else ι K q
  have hv : IsGradedValuation (gradedGrading K X (Multiplicative (ZMod p))) v := fun x g ↦ by
    dsimp [v]; split_ifs with hex
    · have hg : (r hex.choose).2 = g := congrArg Prod.snd hex.choose_spec
      have hmem := himg_hom hex.choose; rwa [hg] at hmem
    · exact ι_mem_gradedGrading x g
  let φ := liftGradedAlgHom (gradedGrading K X (Multiplicative (ZMod p))) v hv
  refine ⟨φ, isAugmentedGradedEndo_iff.mpr fun q ↦ ?_, fun i ↦ ?_⟩
  · change evalZeroAlgHom K (liftGradedAlgHom _ v hv (ι K q)) = 0
    rw [liftGradedAlgHom_ι]; dsimp [v]; split_ifs with hex
    · exact himg_aug hex.choose
    · simp
  · change liftGradedAlgHom _ v hv (ι K (r i)) = img i
    rw [liftGradedAlgHom_ι]; have hex : ∃ j : Idx, r j = r i := ⟨i, rfl⟩
    dsimp [v]; rw [dite_eq_left hex, hr_inj hex.choose_spec]

private lemma exists_augmentedGradedEndo_zmod_with_words {K X : Type*} [CommRing K] [Infinite X]
    {p k : ℕ} (degs : Fin k → Multiplicative (ZMod p))
    (img : Fin k → FreeAlgebra K (X × Multiplicative (ZMod p)))
    (himg_hom : ∀ i, img i ∈ gradedGrading K X (Multiplicative (ZMod p)) (Additive.ofMul (degs i)))
    (himg_aug : ∀ i, evalZeroAlgHom K (img i) = 0)
    (w₁ w₂ : FreeMonoid (X × Multiplicative (ZMod p))) :
    let e := Infinite.natEmbedding X
    ∃ (z₁ z₂ : Option (X × Multiplicative (ZMod p)))
      (ψ : gradedGrading K X (Multiplicative (ZMod p)) →ₐᵍ[K]
        gradedGrading K X (Multiplicative (ZMod p))),
      IsAugmentedGradedEndo ψ ∧ (∀ i : Fin k, ψ (ι K (e i.1, degs i)) = img i) ∧
      ψ (zpOptVarPoly K z₁) = wordToPoly K w₁ ∧ ψ (zpOptVarPoly K z₂) = wordToPoly K w₂ := by
  classical
  let e := Infinite.natEmbedding X
  let optZ (w : FreeMonoid (X × Multiplicative (ZMod p))) (y : X) :
      Option (X × Multiplicative (ZMod p)) :=
    if w = 1 then none else some (y, FreeMonoid.gradedWordDeg _ w)
  let optImg (w : FreeMonoid (X × Multiplicative (ZMod p))) :
      FreeAlgebra K (X × Multiplicative (ZMod p)) :=
    if w = 1 then 0 else wordToPoly K w
  have hopt_aug : ∀ w, evalZeroAlgHom K (optImg w) = 0 := fun w ↦ by
    dsimp [optImg]; split_ifs with hw
    · simp
    · exact evalZeroAlgHom_wordToPoly_of_ne_one hw
  let q : Fin k ⊕ Bool → X × Multiplicative (ZMod p) := Sum.elim (fun i ↦ (e i.1, degs i))
    (fun b ↦ if b then (e k, FreeMonoid.gradedWordDeg _ w₁)
      else (e (k + 1), FreeMonoid.gradedWordDeg _ w₂))
  have hq_inj : Function.Injective q := by
    rintro (i₁ | ⟨_ | _⟩) (i₂ | ⟨_ | _⟩) hij <;> have hf := e.injective (congrArg Prod.fst hij) <;>
      first | exact congrArg Sum.inl (Fin.ext hf) | rfl | (exfalso; omega)
  let allImg : Fin k ⊕ Bool → FreeAlgebra K (X × Multiplicative (ZMod p)) :=
    Sum.elim img (fun b ↦ if b then optImg w₁ else optImg w₂)
  have hall_hom : ∀ j,
      allImg j ∈ gradedGrading K X (Multiplicative (ZMod p)) (Additive.ofMul (q j).2) := by
    rintro (i | b)
    · exact himg_hom i
    · cases b <;> dsimp [q, allImg, optImg] <;> split_ifs <;>
        first | exact Submodule.zero_mem _ | exact wordToPoly_mem_gradedGrading _
  have hall_aug : ∀ j, evalZeroAlgHom K (allImg j) = 0 := by
    rintro (i | b)
    · exact himg_aug i
    · cases b
      · exact hopt_aug w₂
      · exact hopt_aug w₁
  obtain ⟨ψ, hψ_aug, hψ_eq⟩ :=
    exists_augmentedGradedEndo_zmod_tuple q hq_inj allImg hall_hom hall_aug
  refine ⟨optZ w₁ (e k), optZ w₂ (e (k + 1)), ψ, hψ_aug, fun i ↦ hψ_eq (Sum.inl i), ?_, ?_⟩
  · dsimp [optZ]; split_ifs with hw
    · subst hw; simp
    · simpa [q, allImg, optImg, hw] using hψ_eq (Sum.inr true)
  · dsimp [optZ]; split_ifs with hw
    · subst hw; simp
    · simpa [q, allImg, optImg, hw] using hψ_eq (Sum.inr false)

private def zpIdealJ1GenWords (K X : Type*) [CommRing K] (p : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
  {f | ∃ (w₁ w₂ : FreeMonoid (X × Multiplicative (ZMod p)))
    (g : FreeAlgebra K (X × Multiplicative (ZMod p)))
    (_ : g ∈ commNeutralGenSet K X (Multiplicative (ZMod p)) ∪
      commTripleGenSet K X (Multiplicative (ZMod p)))
    (φ : gradedGrading K X (Multiplicative (ZMod p)) →ₐᵍ[K]
      gradedGrading K X (Multiplicative (ZMod p))),
    f = wordToPoly K w₁ * φ g * wordToPoly K w₂}

private lemma zpIdealJ1GenWords_homogeneous {K X : Type*} [CommRing K] {p : ℕ}
    {f : FreeAlgebra K (X × Multiplicative (ZMod p))} (hf : f ∈ zpIdealJ1GenWords K X p) :
    ∃ d : Additive (Multiplicative (ZMod p)),
      f ∈ gradedGrading K X (Multiplicative (ZMod p)) d := by
  rcases hf with ⟨w₁, w₂, g, hg, φ, rfl⟩
  rw [Set.mem_union, mem_commNeutralGenSet_iff, mem_commTripleGenSet_iff] at hg
  have hg_hom : ∃ d₀ : Additive (Multiplicative (ZMod p)),
      g ∈ gradedGrading K X (Multiplicative (ZMod p)) d₀ := by
    rcases hg with ⟨x₁, x₂, rfl⟩ | ⟨x₁, x₂, x₃, h, _, rfl⟩
    · have h0 : (Additive.ofMul (1 : Multiplicative (ZMod p)) + Additive.ofMul 1 :
          Additive (Multiplicative (ZMod p))) = 0 := Additive.toMul.injective (by simp)
      refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩ <;>
      · rw [← h0]; exact SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)
    · have hdeg : Additive.ofMul h + Additive.ofMul h⁻¹ + Additive.ofMul h =
          Additive.ofMul h := Additive.toMul.injective (by simp)
      refine ⟨Additive.ofMul h, Submodule.sub_mem _ ?_ ?_⟩ <;>
      · rw [← hdeg]; exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)) (ι_mem_gradedGrading _ _)
  rcases hg_hom with ⟨d₀, hd₀⟩
  exact ⟨Additive.ofMul (FreeMonoid.gradedWordDeg _ w₁) + d₀ +
      Additive.ofMul (FreeMonoid.gradedWordDeg _ w₂),
    SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (wordToPoly_mem_gradedGrading w₁) (GradedFunLike.map_mem φ hd₀))
      (wordToPoly_mem_gradedGrading w₂)⟩

private lemma zpIdealJ1_ideal_mem_mul {K X : Type*} [CommRing K] {p : ℕ}
    (r a : FreeAlgebra K (X × Multiplicative (ZMod p)))
    (ha : a ∈ Submodule.span K (zpIdealJ1GenWords K X p)) :
    r * a ∈ Submodule.span K (zpIdealJ1GenWords K X p) ∧
      a * r ∈ Submodule.span K (zpIdealJ1GenWords K X p) := by
  classical
  have hword : ∀ u : FreeMonoid (X × Multiplicative (ZMod p)),
      wordToPoly K u * a ∈ Submodule.span K (zpIdealJ1GenWords K X p) ∧
        a * wordToPoly K u ∈ Submodule.span K (zpIdealJ1GenWords K X p) := fun u ↦ by
    induction ha using Submodule.span_induction with
    | mem f hf => rcases hf with ⟨w₁, w₂, g, hg, φ, rfl⟩; exact
      ⟨Submodule.subset_span ⟨u * w₁, w₂, g, hg, φ, by simp [wordToPoly_mul, mul_assoc]⟩,
        Submodule.subset_span ⟨w₁, w₂ * u, g, hg, φ, by simp [wordToPoly_mul, mul_assoc]⟩⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      exact ⟨by rw [mul_add]; exact Submodule.add_mem _ ihx.1 ihy.1,
        by rw [add_mul]; exact Submodule.add_mem _ ihx.2 ihy.2⟩
    | smul c x _ ihx =>
      exact ⟨by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ihx.1,
        by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ihx.2⟩
  have hr : r = ∑ u ∈ (equivMonoidAlgebraFreeMonoid r).coeff.support,
      wordCoeff r u • wordToPoly K u := by
    simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι r
  conv_lhs => rw [hr]
  conv_rhs => rw [hr]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine ⟨Submodule.sum_mem _ fun u _ ↦ ?_, Submodule.sum_mem _ fun u _ ↦ ?_⟩
  · rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ _ (hword u).1
  · rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ (hword u).2

private def zpIdealJ1 (K X : Type*) [CommRing K] (p : ℕ) :
    TwoSidedIdeal (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
  TwoSidedIdeal.mk'
    (Submodule.span K (zpIdealJ1GenWords K X p) : Set (FreeAlgebra K (X × Multiplicative (ZMod p))))
    (Submodule.zero_mem _) (fun ha hb ↦ Submodule.add_mem _ ha hb)
    (fun ha ↦ Submodule.neg_mem _ ha)
    (fun ha ↦ (zpIdealJ1_ideal_mem_mul _ _ ha).1) (fun ha ↦ (zpIdealJ1_ideal_mem_mul _ _ ha).2)

private lemma mem_zpIdealJ1_iff {K X : Type*} [CommRing K] {p : ℕ}
    {f : FreeAlgebra K (X × Multiplicative (ZMod p))} :
    f ∈ zpIdealJ1 K X p ↔ f ∈ Submodule.span K (zpIdealJ1GenWords K X p) := by
  rw [← SetLike.mem_coe, zpIdealJ1, TwoSidedIdeal.coe_mk', SetLike.mem_coe]

private lemma idealJ1_zmod_le_zpIdealJ1 {K X : Type*} [CommRing K] {p : ℕ} :
    idealJ1 K X (Multiplicative (ZMod p)) ≤ zpIdealJ1 K X p := by
  classical
  rw [idealJ1_def, gradedTIdealSpan_le_iff]
  · intro g hg; rw [SetLike.mem_coe, mem_zpIdealJ1_iff]
    exact Submodule.subset_span ⟨1, 1, g, hg, GradedAlgHom.id K _, by simp⟩
  · refine ⟨fun γ f hf ↦ ?_, fun ψ f hf ↦ ?_⟩
    · rw [mem_zpIdealJ1_iff] at hf ⊢
      let H : Submodule K (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
        { carrier := {x | ∀ d : Additive (Multiplicative (ZMod p)),
            (DirectSum.decompose (gradedGrading K X (Multiplicative (ZMod p))) x d :
              FreeAlgebra K (X × Multiplicative (ZMod p))) ∈
                Submodule.span K (zpIdealJ1GenWords K X p)}
          zero_mem' d := by simp
          add_mem' ha hb d := by
            rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
            exact Submodule.add_mem _ (ha d) (hb d)
          smul_mem' c {a} ha d := by
            rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
            exact Submodule.smul_mem _ c (ha d) }
      have hspan : Submodule.span K (zpIdealJ1GenWords K X p) ≤ H := by
        rw [Submodule.span_le]; intro t ht d
        obtain ⟨d₀, hd₀⟩ := zpIdealJ1GenWords_homogeneous ht
        by_cases hdd : d = d₀
        · subst hdd
          rw [DirectSum.decompose_of_mem_same (gradedGrading K X (Multiplicative (ZMod p))) hd₀]
          exact Submodule.subset_span ht
        · rw [DirectSum.decompose_of_mem_ne (gradedGrading K X (Multiplicative (ZMod p)))
            hd₀ (Ne.symm hdd)]; exact Submodule.zero_mem _
      exact hspan hf γ
    · rw [mem_zpIdealJ1_iff] at hf ⊢
      induction hf using Submodule.span_induction with
      | mem t ht =>
        rcases ht with ⟨w₁, w₂, g, hg, φ, rfl⟩; rw [map_mul, map_mul]
        exact (zpIdealJ1_ideal_mem_mul _ _ (zpIdealJ1_ideal_mem_mul _ _
          (Submodule.subset_span ⟨1, 1, g, hg, ψ.comp φ, by simp⟩)).1).2
      | zero => simp
      | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx

private lemma zpIdealJ1GenWords_subset_gradedTSpaceSpan {K X : Type*} [CommRing K] [Infinite X]
    {p : ℕ} :
    zpIdealJ1GenWords K X p ⊆ (gradedTSpaceSpan K (zpCentralGenSet K X p) :
      Set (FreeAlgebra K (X × Multiplicative (ZMod p)))) := by
  classical
  rintro f ⟨w₁, w₂, g, hg, φ, rfl⟩
  rw [Set.mem_union, mem_commNeutralGenSet_iff, mem_commTripleGenSet_iff] at hg
  let e := Infinite.natEmbedding X
  rcases hg with ⟨x₁, x₂, rfl⟩ | ⟨x₁, x₂, x₃, h, hh, rfl⟩
  · let a₁ := φ (ι K (x₁, (1 : Multiplicative (ZMod p))))
    let a₂ := φ (ι K (x₂, (1 : Multiplicative (ZMod p))))
    let b₁ := a₁ - algebraMap K _ (evalZeroAlgHom K a₁)
    let b₂ := a₂ - algebraMap K _ (evalZeroAlgHom K a₂)
    have hcomm_sub : a₁ * a₂ - a₂ * a₁ = b₁ * b₂ - b₂ * b₁ := by
      have h3 : algebraMap K (FreeAlgebra K (X × Multiplicative (ZMod p))) (evalZeroAlgHom K a₁) *
          algebraMap K _ (evalZeroAlgHom K a₂) = algebraMap K _ (evalZeroAlgHom K a₂) *
          algebraMap K _ (evalZeroAlgHom K a₁) := by rw [← map_mul, mul_comm, map_mul]
      dsimp only [b₁, b₂]; rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
        (Algebra.commutes (evalZeroAlgHom K a₁) a₂).symm,
        (Algebra.commutes (evalZeroAlgHom K a₂) a₁).symm, h3]; abel
    have hb_hom : ∀ x : X, φ (ι K (x, (1 : Multiplicative (ZMod p)))) -
          algebraMap K _ (evalZeroAlgHom K (φ (ι K (x, (1 : Multiplicative (ZMod p)))))) ∈
        gradedGrading K X (Multiplicative (ZMod p)) 0 := fun x ↦ Submodule.sub_mem _
      (GradedFunLike.map_mem φ (ι_mem_gradedGrading x 1)) (SetLike.algebraMap_mem_graded _ _)
    obtain ⟨z₁, z₂, ψ, hψ_aug, hψ_eq, hw1, hw2⟩ := exists_augmentedGradedEndo_zmod_with_words
      (K := K) (p := p) (k := 2) (fun _ ↦ 1) (fun i ↦ if i = 0 then b₁ else b₂)
      (fun i ↦ by split_ifs <;> [exact hb_hom x₁; exact hb_hom x₂])
      (fun i ↦ by split_ifs <;> simp [b₁, b₂]) w₁ w₂
    have hψ0 : ψ (ι K (e 0, (1 : Multiplicative (ZMod p)))) = b₁ := by simpa using hψ_eq 0
    have hψ1 : ψ (ι K (e 1, (1 : Multiplicative (ZMod p)))) = b₂ := by simpa using hψ_eq 1
    have hgen : zpOptVarPoly K z₁ * (ι K (e 0, (1 : Multiplicative (ZMod p))) * ι K (e 1, 1) -
          ι K (e 1, 1) * ι K (e 0, 1)) * zpOptVarPoly K z₂ ∈ zpCentralGenSet K X p :=
      mem_zpCentralGenSet_iff.mpr (Or.inl ⟨z₁, z₂, e 0, e 1, rfl⟩)
    have himg := apply_mem_gradedTSpaceSpan hgen ψ hψ_aug
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, hw1, hw2, hψ0, hψ1, ← hcomm_sub] at himg
    simpa [map_sub, map_mul] using himg
  · have hh_add : Additive.ofMul h ≠ 0 := fun h0 ↦ hh (Additive.toMul.injective h0)
    have hh_inv : Additive.ofMul h⁻¹ ≠ 0 := fun h0 ↦
      hh (inv_eq_one.mp (Additive.toMul.injective h0))
    obtain ⟨z₁, z₂, ψ, hψ_aug, hψ_eq, hw1, hw2⟩ := exists_augmentedGradedEndo_zmod_with_words
      (K := K) (p := p) (k := 3) (fun i ↦ if i = 0 then h else if i = 1 then h⁻¹ else h)
      (fun i ↦ if i = 0 then φ (ι K (x₁, h)) else if i = 1 then φ (ι K (x₂, h⁻¹))
        else φ (ι K (x₃, h)))
      (fun i ↦ by split_ifs <;> exact GradedFunLike.map_mem φ (ι_mem_gradedGrading _ _))
      (fun i ↦ by
        split_ifs <;> refine evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero ?_
            (GradedFunLike.map_mem φ (ι_mem_gradedGrading _ _)) <;>
          first | exact hh_add | exact hh_inv) w₁ w₂
    have hψ0 : ψ (ι K (e 0, h)) = φ (ι K (x₁, h)) := by simpa using hψ_eq 0
    have hψ1 : ψ (ι K (e 1, h⁻¹)) = φ (ι K (x₂, h⁻¹)) := by simpa using hψ_eq 1
    have hψ2 : ψ (ι K (e 2, h)) = φ (ι K (x₃, h)) := by simpa using hψ_eq 2
    have hgen : zpOptVarPoly K z₁ * (ι K (e 0, h) * ι K (e 1, h⁻¹) * ι K (e 2, h) -
          ι K (e 2, h) * ι K (e 1, h⁻¹) * ι K (e 0, h)) * zpOptVarPoly K z₂ ∈
        zpCentralGenSet K X p :=
      mem_zpCentralGenSet_iff.mpr (Or.inr (Or.inl ⟨z₁, z₂, e 0, e 1, e 2, h, hh, rfl⟩))
    have himg := apply_mem_gradedTSpaceSpan hgen ψ hψ_aug
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_mul,
      hw1, hw2, hψ0, hψ1, hψ2] at himg
    simpa [map_sub, map_mul] using himg

/-- Under `[IsDomain K] [Infinite K] [Infinite X] [NeZero p]`, $T_{\mathbb{Z}_p}(M_p(K))$ is
contained in the $T_{\mathbb{Z}_p}$-space generated by `(8)–(11)`. -/
theorem gradedTIdeal_zmodCanonicalGrading_le_gradedTSpaceSpan_zpCentralGenSet
    {K X : Type*} [CommRing K] [IsDomain K] [Infinite K] [Infinite X] {p : ℕ} [NeZero p] :
    (gradedTIdeal K X (zmodCanonicalGrading K K p) :
        Set (FreeAlgebra K (X × Multiplicative (ZMod p)))) ⊆
      gradedTSpaceSpan K (zpCentralGenSet K X p) := by
  intro f hf
  rw [SetLike.mem_coe, gradedTIdeal_zmodCanonicalGrading_eq_idealJ1] at hf
  exact Submodule.span_le.mpr zpIdealJ1GenWords_subset_gradedTSpaceSpan
    (mem_zpIdealJ1_iff.mp (idealJ1_zmod_le_zpIdealJ1 hf))

/-- `zpSpaceV1 K X p` is contained in the $T_{\mathbb{Z}_p}$-space generated by `(8)–(11)`. -/
theorem zpSpaceV1_le_gradedTSpaceSpan_zpCentralGenSet {K X : Type*} [CommRing K] {p : ℕ} :
    zpSpaceV1 K X p ≤ gradedTSpaceSpan K (zpCentralGenSet K X p) := by
  rw [zpSpaceV1_def]
  exact gradedTSpaceSpan_mono fun f hf ↦ mem_zpCentralGenSet_iff.mpr (Or.inr (Or.inr (Or.inl hf)))

end ZpIdealJ1Inclusion

/-! ### 5. Proof of Repaired Theorem 8.14 -/

section Felipe23MainTheorem

private lemma genericWordEntryDeg_append_zmod {X G : Type*} [Group G] {n : ℕ}
    {gbar : Fin n → G} (hg : Function.Injective gbar) (l₁ l₂ : List (X × G)) {a : Fin n}
    (ha : a ∈ tupleIndexSet gbar ((l₁ ++ l₂).map Prod.snd)) :
    genericWordEntryDeg gbar (l₁ ++ l₂) a = genericWordEntryDeg gbar l₁ a +
      genericWordEntryDeg gbar l₂ (tupleIndexSeq gbar (l₁.map Prod.snd) a l₁.length) := by
  induction l₁ generalizing a with
  | nil => simp [tupleIndexSeq_zero hg]
  | cons p l₁ ih =>
    rw [List.cons_append, List.map_cons] at ha ⊢; rw [mem_tupleIndexSet_cons_iff] at ha
    have ha2' : singleNextIndex gbar p.2 a ∈ tupleIndexSet gbar ((l₁ ++ l₂).map Prod.snd) := ha.2
    have ha2 : singleNextIndex gbar p.2 a ∈
        tupleIndexSet gbar (l₁.map Prod.snd ++ l₂.map Prod.snd) := by
      simpa [List.map_append] using ha2'
    have ha₁_l₁ := ((mem_tupleIndexSet_append_iff hg).mp ha2).1
    rw [genericWordEntryDeg_cons hg p (l₁ ++ l₂) ha.1 ha2',
      genericWordEntryDeg_cons hg p l₁ ha.1 ha₁_l₁,
      ih ha2', List.length_cons, tupleIndexSeq_cons_succ hg ha.1 ha₁_l₁ (by simp), add_assoc]

private lemma cyclicShift_split_zmod_entry {X : Type*} {p : ℕ} [NeZero p]
    {w : FreeMonoid (X × Multiplicative (ZMod p))}
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w = 1)
    (r : Fin p → FreeMonoid (X × Multiplicative (ZMod p)))
    (hr_prod : w = (List.ofFn r).prod)
    (hcomp : IsCompleteSeq (fun i ↦ Multiplicative.toAdd
      (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (r i)))) :
    let k : Fin p → Fin p := fun t ↦
      zmodFin (completePrefixSum
        (fun i ↦ Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (r i)))
        t)
    Function.Injective k ∧
    ∀ t : Fin p,
      let w_t := (List.ofFn fun i : Fin p ↦ r (cyclicShiftFin t.1 i)).prod
      tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple w_t) (k t) w_t.toList.length = k t ∧
      genericWordEntryDeg (zmodCanonicalTuple p) w_t.toList (k t) =
        genericWordEntryDeg (zmodCanonicalTuple p) w.toList 0 := by
  intro k
  refine ⟨fun t₁ t₂ h ↦ hcomp.completePrefixSum_bijective.injective (zmodFin_injective h), ?_⟩
  intro t w_t
  let A : FreeMonoid (X × Multiplicative (ZMod p)) := ((List.ofFn r).take t.1).prod
  let B : FreeMonoid (X × Multiplicative (ZMod p)) := ((List.ofFn r).drop t.1).prod
  have hAB : w = A * B := by
    rw [hr_prod, ← List.prod_append, List.take_append_drop]
  have hw_t : w_t = B * A := by
    dsimp [w_t, A, B]
    have hlist : (List.ofFn fun i : Fin p ↦ r (cyclicShiftFin t.1 i)) =
        (List.ofFn r).drop t.1 ++ (List.ofFn r).take t.1 := by
      apply List.ext_getElem; · simp [Nat.le_of_lt t.2]
      · intro i hi1 _; have hi_p : i < p := by simpa using hi1
        by_cases hit : i < p - t.1
        · rw [List.getElem_append_left (by simp [hit]), List.getElem_drop,
            List.getElem_ofFn, List.getElem_ofFn]
          congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : i + t.1 < p), add_comm]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take,
            List.getElem_ofFn, List.getElem_ofFn]
          congr 1; ext
          have hmod : (i + t.1) % p = i - (p - t.1) := by
            rw [show i + t.1 = (i - (p - t.1)) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i - (p - t.1) < p)]
          simp [hmod]
    rw [hlist, List.prod_append]
  have hdegA : Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) A) =
      completePrefixSum
        (fun i ↦ Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (r i)))
        t := by
    have htake : (List.ofFn r).take t.1 =
        List.ofFn fun s : Fin t.1 ↦ r ⟨s.1, Nat.lt_trans s.2 t.2⟩ := by
      apply List.ext_getElem <;> simp [Nat.le_of_lt t.2]
    dsimp [A]; rw [htake, map_list_prod, List.map_ofFn, List.prod_ofFn,
      toAdd_prod, completePrefixSum_def]
    let eIio : Fin t.1 ≃ {s : Fin p // s ∈ Finset.Iio t} :=
      { toFun := fun s ↦ ⟨⟨s.1, Nat.lt_trans s.2 t.2⟩, Finset.mem_Iio.mpr s.2⟩
        invFun := fun s ↦ ⟨s.1.1, Fin.lt_def.mp (Finset.mem_Iio.mp s.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort (Finset.Iio t)]
    exact Fintype.sum_equiv eIio _ _ fun _ ↦ rfl
  have hkt : k t = tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple A) 0 A.toList.length := by
    rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
    have htake : (wordDegTuple A).take A.toList.length = wordDegTuple A := by
      rw [← length_wordDegTuple A]; exact List.take_length
    rw [htake, prod_wordDegTuple, hdegA]; dsimp [k]; rw [zmodFin_coe]; simp
  have hg := injective_zmodCanonicalTuple p
  have huniv : ∀ u : FreeMonoid (X × Multiplicative (ZMod p)) × Fin p,
      u.2 ∈ tupleIndexSet (zmodCanonicalTuple p) (wordDegTuple u.1) := fun u ↦ by
    rw [tupleIndexSet_zmodCanonicalTuple]; trivial
  have hdeg_BA : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (B * A) = 1 := by
    have h1 : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) A *
        FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) B = 1 := by
      rw [← map_mul, ← hAB, hwdeg]
    rw [map_mul, mul_comm]; exact h1
  have hAB_mem : (0 : Fin p) ∈ tupleIndexSet (zmodCanonicalTuple p)
      (wordDegTuple A ++ wordDegTuple B) := by
    rw [← wordDegTuple_mul, ← hAB]; exact huniv (w, 0)
  have hB_end : tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple B) (k t) B.toList.length =
      0 := by
    rw [hkt, ← length_wordDegTuple A, ← length_wordDegTuple B,
      ← tupleIndexSeq_append_add hg hAB_mem le_rfl, ← wordDegTuple_mul, ← hAB,
      length_wordDegTuple A, length_wordDegTuple B,
      show A.toList.length + B.toList.length = w.toList.length by
        rw [hAB, FreeMonoid.toList_mul, List.length_append],
      fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
    have htake : (wordDegTuple w).take w.toList.length = wordDegTuple w := by
      rw [← length_wordDegTuple w]; exact List.take_length
    rw [htake, prod_wordDegTuple, hwdeg, toAdd_one, add_zero, Fin.val_zero, Nat.cast_zero]
  refine ⟨?_, ?_⟩
  · rw [hw_t, fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
    have htake : (wordDegTuple (B * A)).take (B * A).toList.length = wordDegTuple (B * A) := by
      rw [← length_wordDegTuple (B * A)]; exact List.take_length
    rw [htake, prod_wordDegTuple, hdeg_BA, toAdd_one, add_zero]
  · rw [hw_t, FreeMonoid.toList_mul, genericWordEntryDeg_append_zmod hg B.toList A.toList
      (by rw [← FreeMonoid.toList_mul, ← wordDegTuple_def]; exact huniv (B * A, k t)),
      (wordDegTuple_def B).symm, hB_end, add_comm]
    conv_rhs => rw [hAB, FreeMonoid.toList_mul]
    rw [genericWordEntryDeg_append_zmod hg A.toList B.toList
      (by rw [← FreeMonoid.toList_mul, ← hAB, ← wordDegTuple_def]; exact huniv (w, 0)),
      (wordDegTuple_def A).symm, ← hkt]

private lemma gradedCentralSpace_generic_le_zpCentralSpan {K X : Type*} [CommRing K] [IsDomain K]
    [Infinite K] [Infinite X] {p : ℕ} [Fact p.Prime] :
    gradedCentralSpace K X (genericMatrixGrading K X (zmodCanonicalTuple p)) ≤
      gradedTSpaceSpan K (zpCentralGenSet K X p) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let W := gradedTSpaceSpan K (zpCentralGenSet K X p)
  let gbar := zmodCanonicalTuple p
  have hg := injective_zmodCanonicalTuple p
  have hW_le_C : W ≤ gradedCentralSpace K X (genericMatrixGrading K X gbar) := by
    rw [← gradedCentralSpace_matrix_eq_generic hg]
    exact gradedTSpaceSpan_zpCentralGenSet_le_gradedCentralSpace
  have hJ1_le_W : (idealJ1 K X (Multiplicative (ZMod p)) :
      Set (FreeAlgebra K (X × Multiplicative (ZMod p)))) ⊆ W := by
    rw [← gradedTIdeal_zmodCanonicalGrading_eq_idealJ1]
    exact gradedTIdeal_zmodCanonicalGrading_le_gradedTSpaceSpan_zpCentralGenSet
  have hV1_le_W : zpSpaceV1 K X p ≤ W := zpSpaceV1_le_gradedTSpaceSpan_zpCentralGenSet
  let P : ℕ → Prop := fun q ↦ ∀ f : FreeAlgebra K (X × Multiplicative (ZMod p)),
    (equivMonoidAlgebraFreeMonoid f).coeff.support.card ≤ q →
    f ∈ gradedCentralSpace K X (genericMatrixGrading K X gbar) → f ∈ W
  suffices hP : ∀ q : ℕ, P q from fun f hf ↦ hP _ f le_rfl hf
  intro q; induction q using Nat.strong_induction_on with | ind q ih =>
  intro f hcard hf
  set supp := (equivMonoidAlgebraFreeMonoid f).coeff.support
  rcases supp.eq_empty_or_nonempty with hempty | hsupp_ne
  · have hf0 : f = 0 := FreeAlgebra.ext fun w ↦ by
      rw [wordCoeff_zero, wordCoeff_def, ← Finsupp.notMem_support_iff]
      change w ∉ supp; rw [hempty]; exact Finset.notMem_empty w
    rw [hf0]; exact W.zero_mem
  · have h1_not_supp : (1 : FreeMonoid (X × Multiplicative (ZMod p))) ∉ supp := fun h1 ↦ by
      have hf0 := ((mem_gradedCentralSpace_generic_iff hg).mp hf).1
      rw [evalZeroAlgHom_eq_wordCoeff_one, wordCoeff_def] at hf0
      exact Finsupp.mem_support_iff.mp h1 hf0
    have ih_reduce : ∀ {g : FreeAlgebra K (X × Multiplicative (ZMod p))} {m : FreeMonoid _},
        m ∈ supp → g ∈ W → wordCoeff g m = wordCoeff f m →
        (∀ w ∉ supp, wordCoeff g w = 0) → f ∈ W := fun {g m} hm_supp hg_W h1 h2 ↦ by
      have hh_supp : (equivMonoidAlgebraFreeMonoid (f - g)).coeff.support ⊆ supp.erase m := by
        intro w hw; rw [Finsupp.mem_support_iff, ← wordCoeff_def] at hw
        refine Finset.mem_erase.mpr ⟨fun rfl_w ↦ hw (by simp [rfl_w, wordCoeff_sub, h1]), ?_⟩
        by_contra hnot; apply hw
        have hfw : wordCoeff f w = 0 := by
          rw [wordCoeff_def]; exact Finsupp.notMem_support_iff.mp hnot
        simp [wordCoeff_sub, hfw, h2 w hnot]
      have hh_card : (equivMonoidAlgebraFreeMonoid (f - g)).coeff.support.card < supp.card :=
        lt_of_le_of_lt (Finset.card_le_card hh_supp) (Finset.card_erase_lt_of_mem hm_supp)
      have hh_W := ih _ (lt_of_lt_of_le hh_card hcard) (f - g) le_rfl
        ((gradedCentralSpace K X (genericMatrixGrading K X gbar)).sub_mem hf (hW_le_C hg_W))
      rw [show f = (f - g) + g by abel]; exact W.add_mem hh_W hg_W
    by_cases hcaseA : ∃ m₁ ∈ supp,
        wordToPoly K m₁ ∈ gradedCentralSpace K X (zmodCanonicalGrading K K p)
    · rcases hcaseA with ⟨m₁, hm₁_supp, hm₁_C⟩
      have hm₁_ne1 : m₁ ≠ 1 := fun h1 ↦ h1_not_supp (h1 ▸ hm₁_supp)
      obtain ⟨u₁, hu₁_V1, hu₁_id⟩ :=
        wordToPoly_mem_zpSpaceV1_mod_gradedTIdeal_of_mem_gradedCentralSpace hm₁_ne1 hm₁_C
      have hu₁_W : u₁ ∈ W := hV1_le_W hu₁_V1
      have hdiff_W : wordToPoly K m₁ - u₁ ∈ W :=
        gradedTIdeal_zmodCanonicalGrading_le_gradedTSpaceSpan_zpCentralGenSet hu₁_id
      have hm₁_W : wordToPoly K m₁ ∈ W := by
        rw [show wordToPoly K m₁ = (wordToPoly K m₁ - u₁) + u₁ by abel]
        exact W.add_mem hdiff_W hu₁_W
      refine ih_reduce hm₁_supp (W.smul_mem (wordCoeff f m₁) hm₁_W)
        (by simp [wordCoeff_smul]) fun w hwnot ↦ ?_
      simp [wordCoeff_smul, wordCoeff_wordToPoly,
        show w.toList ≠ m₁.toList from fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm₁_supp)]
    · push Not at hcaseA
      by_cases hcaseB : ∃ m₁ ∈ supp, ∃ m₂ ∈ supp, m₁ ≠ m₂ ∧ ∃ a b : Fin p,
          evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
            evalGenericMatrix K X gbar (wordToPoly K m₂) a b ∧
          evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0
      · rcases hcaseB with ⟨m₁, hm₁_supp, m₂, hm₂_supp, hm₁₂, a, b, heq, hne⟩
        have hm₁₂_W : wordToPoly K m₁ - wordToPoly K m₂ ∈ W :=
          hJ1_le_W (wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq hg heq hne)
        have hne_list : m₁.toList ≠ m₂.toList := fun hl ↦ hm₁₂ (FreeMonoid.ext hl)
        refine ih_reduce hm₁_supp (W.smul_mem (wordCoeff f m₁) hm₁₂_W)
          (by simp [wordCoeff_sub, wordCoeff_smul, wordCoeff_wordToPoly, hne_list])
          fun w hwnot ↦ ?_
        simp [wordCoeff_sub, wordCoeff_smul, wordCoeff_wordToPoly,
          show w.toList ≠ m₁.toList from fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm₁_supp),
          show w.toList ≠ m₂.toList from fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm₂_supp)]
      · push Not at hcaseB
        have hscal := ((mem_gradedCentralSpace_generic_iff hg).mp hf).2
        rw [isScalarDiagMatrix_def] at hscal
        have hcond_of_ne : ∀ {w : FreeMonoid (X × Multiplicative (ZMod p))} {a b : Fin p},
            evalGenericMatrix K X gbar (wordToPoly K w) a b ≠ 0 →
            (a ∈ tupleIndexFinset gbar (wordDegTuple w) ∧
              tupleIndexSeq gbar (wordDegTuple w) a w.toList.length = b) ∧
            evalGenericMatrix K X gbar (wordToPoly K w) a b =
              MvPolynomial.monomial (genericWordEntryDeg gbar w.toList a) 1 := fun {w a b} hne ↦ by
          have hcond : a ∈ tupleIndexFinset gbar (wordDegTuple w) ∧
              tupleIndexSeq gbar (wordDegTuple w) a w.toList.length = b := by
            by_contra hnot
            rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot] at hne; exact hne rfl
          exact ⟨hcond, by
            rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hcond,
              genericWordEntryMonomial_def]⟩
        have hcoeff_ne : ∀ {w : FreeMonoid (X × Multiplicative (ZMod p))} {a b : Fin p}
            {d : GenericVar (Multiplicative (ZMod p)) X p →₀ ℕ},
            (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d ≠ 0 →
            genericWordEntryDeg gbar w.toList a = d ∧
            evalGenericMatrix K X gbar (wordToPoly K w) a b = MvPolynomial.monomial d 1 :=
          fun {w a b d} hne ↦ by
            have hnz : evalGenericMatrix K X gbar (wordToPoly K w) a b ≠ 0 := fun hz ↦
              hne (by simp [hz])
            have h1 := (hcond_of_ne hnz).2
            have hd : genericWordEntryDeg gbar w.toList a = d := by
              by_contra hne_d
              rw [h1, MvPolynomial.coeff_monomial, ite_eq_right hne_d] at hne; exact hne rfl
            exact ⟨hd, hd ▸ h1⟩
        have hf_exp : f = ∑ w ∈ supp, wordCoeff f w • wordToPoly K w := by
          simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι f
        have hf_coeff : ∀ (a b : Fin p) (d : GenericVar (Multiplicative (ZMod p)) X p →₀ ℕ),
            (evalGenericMatrix K X gbar f a b).coeff d = ∑ w ∈ supp, wordCoeff f w *
              (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d := fun a b d ↦ by
          conv_lhs => rw [hf_exp]
          simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
            MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
        have hcoeff_single : ∀ {m : FreeMonoid (X × Multiplicative (ZMod p))} (hm : m ∈ supp)
            {a b : Fin p} (hab : evalGenericMatrix K X gbar (wordToPoly K m) a b ≠ 0),
            (evalGenericMatrix K X gbar f a b).coeff (genericWordEntryDeg gbar m.toList a) =
              wordCoeff f m := fun {m} hm {a b} hab ↦ by
          have hm_entry := (hcond_of_ne hab).2
          rw [hf_coeff, Finset.sum_eq_single m]
          · rw [hm_entry, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
          · intro w hw hwm
            by_cases hw0 : (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff
                (genericWordEntryDeg gbar m.toList a) = 0
            · rw [hw0, mul_zero]
            · exfalso
              have hwm_eq := (hcoeff_ne hw0).2.trans hm_entry.symm
              exact hab (hwm_eq.symm.trans (hcaseB w hw m hm hwm a b hwm_eq))
          · intro hnot; exact False.elim (hnot hm)
        obtain ⟨m₀, hm₀_supp⟩ := hsupp_ne
        let b₀ : Fin p := tupleIndexSeq gbar (wordDegTuple m₀) 0 m₀.toList.length
        have hm₀_ab : evalGenericMatrix K X gbar (wordToPoly K m₀) 0 b₀ ≠ 0 := by
          rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left]
          · exact genericWordEntryMonomial_ne_zero _ _ _
          · exact ⟨mem_tupleIndexFinset_iff.mpr
              (by rw [tupleIndexSet_zmodCanonicalTuple]; trivial), rfl⟩
        have hm₀_c : wordCoeff f m₀ ≠ 0 := by
          simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hm₀_supp
        have hb₀ : (0 : Fin p) = b₀ := by
          by_contra hne_ab; have hfc := hcoeff_single hm₀_supp hm₀_ab
          rw [hscal.1 0 b₀ hne_ab, AddMonoidAlgebra.coeff_zero] at hfc; exact hm₀_c hfc.symm
        rw [← hb₀] at hm₀_ab
        set d₀ := genericWordEntryDeg gbar m₀.toList 0
        have hfd₀ : ∀ k : Fin p, (evalGenericMatrix K X gbar f k k).coeff d₀ = wordCoeff f m₀ :=
          fun k ↦ by rw [hscal.2 k 0]; exact hcoeff_single hm₀_supp hm₀_ab
        have hex_mk : ∀ k : Fin p, ∃ m_k ∈ supp,
            evalGenericMatrix K X gbar (wordToPoly K m_k) k k = MvPolynomial.monomial d₀ 1 ∧
            wordCoeff f m_k = wordCoeff f m₀ := fun k ↦ by
          have hne_coeff : (evalGenericMatrix K X gbar f k k).coeff d₀ ≠ 0 := by
            rw [hfd₀ k]; exact hm₀_c
          rw [hf_coeff] at hne_coeff
          obtain ⟨m_k, hm_k_supp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_coeff
          have hm_k_coeff : (evalGenericMatrix K X gbar (wordToPoly K m_k) k k).coeff d₀ ≠ 0 :=
            fun hz ↦ hterm (by rw [hz, mul_zero])
          obtain ⟨hm_k_deq, hm_k_entry⟩ := hcoeff_ne hm_k_coeff
          exact ⟨m_k, hm_k_supp, hm_k_entry, by
            rw [← hfd₀ k, ← hm_k_deq, hcoeff_single hm_k_supp (by rw [hm_k_entry]; simp)]⟩
        choose m_k hm_k_supp hm_k_entry hm_k_coeff using hex_mk
        have hdeg_one : ∀ w, ∀ k : Fin p,
            evalGenericMatrix K X gbar (wordToPoly K w) k k ≠ 0 →
            FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w = 1 := fun w k hne ↦ by
          have hcond := (hcond_of_ne hne).1
          rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe] at hcond
          have htake : (wordDegTuple w).take w.toList.length = wordDegTuple w := by
            rw [← length_wordDegTuple w]; exact List.take_length
          rw [htake, prod_wordDegTuple] at hcond
          exact Multiplicative.toAdd.injective (by simpa using (add_left_cancel
            (show (k.1 : ZMod p) + Multiplicative.toAdd
              (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w) = (k.1 : ZMod p) + 0 from
                by simpa using hcond.2)))
        let m₁ := m_k 0
        have hm₁_supp : m₁ ∈ supp := hm_k_supp 0
        have hm₁_ne1 : m₁ ≠ 1 := fun h1 ↦ h1_not_supp (h1 ▸ hm₁_supp)
        have hm₁_ne0 : evalGenericMatrix K X gbar (wordToPoly K m₁) 0 0 ≠ 0 := by
          rw [hm_k_entry 0]; simp
        have hm₁_deg := hdeg_one m₁ 0 hm₁_ne0
        have fins_sum_apply : ∀ {m : ℕ} (s : Finset (Fin m))
            (u : Fin m → GenericVar (Multiplicative (ZMod p)) X p →₀ ℕ) (v),
            (∑ r ∈ s, u r) v = ∑ r ∈ s, u r v := fun s u v ↦ by
          induction s using Finset.cons_induction <;> simp [*]
        have hm₁_range : Set.range (fun r : Fin m₁.toList.length ↦
            tupleIndexSeq gbar (wordDegTuple m₁) 0 r.1) = Set.univ := by
          rw [Set.eq_univ_iff_forall]; intro k
          have hmk_ne1 : m_k k ≠ 1 := fun h1 ↦ h1_not_supp (h1 ▸ hm_k_supp k)
          have hmk_len : 0 < (m_k k).toList.length := by
            by_contra h0
            exact hmk_ne1 (FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by omega)))
          have hmk_ne0 : evalGenericMatrix K X gbar (wordToPoly K (m_k k)) k k ≠ 0 := by
            rw [hm_k_entry k]; simp
          have hdeg_eq : genericWordEntryDeg gbar (m_k k).toList k =
              genericWordEntryDeg gbar m₁.toList 0 := by
            have h1 := (hcond_of_ne hmk_ne0).2; have h0 := (hcond_of_ne hm₁_ne0).2
            have heq_m : MvPolynomial.monomial (genericWordEntryDeg gbar (m_k k).toList k) (1 : K) =
                MvPolynomial.monomial (genericWordEntryDeg gbar m₁.toList 0) 1 := by
              rw [← h1, ← h0, hm_k_entry k, hm_k_entry 0]
            have hc := congrArg (fun P : Omega K X (Multiplicative (ZMod p)) p ↦
              P.coeff (genericWordEntryDeg gbar (m_k k).toList k)) heq_m
            rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
            by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hc; exact one_ne_zero hc
          let r₀ : Fin (m_k k).toList.length := ⟨0, hmk_len⟩
          let p₀ := (m_k k).toList.get r₀
          let v₀ : GenericVar (Multiplicative (ZMod p)) X p := (p₀.2, p₀.1, k)
          have h0v : (Finsupp.single (((m_k k).toList.get r₀).2, ((m_k k).toList.get r₀).1,
              tupleIndexSeq gbar ((m_k k).toList.map Prod.snd) k r₀.1) 1) v₀ = 1 := by
            change (Finsupp.single (p₀.2, p₀.1,
              tupleIndexSeq gbar ((m_k k).toList.map Prod.snd) k 0) 1) v₀ = 1
            rw [tupleIndexSeq_zero hg]; simp [v₀]
          have hpos : 0 < (genericWordEntryDeg gbar (m_k k).toList k) v₀ := by
            rw [genericWordEntryDeg_def, fins_sum_apply]
            have hle := Finset.single_le_sum (f := fun r : Fin (m_k k).toList.length ↦
              (Finsupp.single (((m_k k).toList.get r).2, ((m_k k).toList.get r).1,
                tupleIndexSeq gbar ((m_k k).toList.map Prod.snd) k r.1) 1) v₀)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
            omega
          rw [hdeg_eq, genericWordEntryDeg_def, fins_sum_apply] at hpos
          obtain ⟨r, _, hr_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          rw [Finsupp.single_apply] at hr_pos; split_ifs at hr_pos with heq_v
          · exact ⟨r, by
              simpa [wordDegTuple_def] using congrArg (fun p : GenericVar _ _ _ ↦ p.2.2) heq_v⟩
          · exact False.elim (hr_pos rfl)
        obtain ⟨r, hr_ne1, hr_prod, hcomplete⟩ :=
          exists_completeSeq_split_of_range_eq_univ hm₁_ne1 hm₁_deg hm₁_range
        obtain ⟨hkt_inj, hsplit⟩ := cyclicShift_split_zmod_entry hm₁_deg r hr_prod hcomplete
        let kt : Fin p → Fin p := fun t ↦ zmodFin (completePrefixSum
          (fun i ↦ Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (r i)))
          t)
        let e := Infinite.natEmbedding X
        let y : Fin p → X := fun i ↦ e i.1
        let d : Fin p → ZMod p := fun i ↦
          Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (r i))
        have hy_inj : Function.Injective fun i : Fin p ↦ (y i, Multiplicative.ofAdd (d i)) :=
          fun i j hij ↦ Fin.ext (e.injective (congrArg Prod.fst hij))
        have hcyc_mem : cyclicCompletePoly K y d ∈ zpCentralGenSet K X p :=
          mem_zpCentralGenSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨y, d, hcomplete, rfl⟩)))
        obtain ⟨φ, hφ_aug, hφ_eq⟩ := exists_augmentedGradedEndo_zmod_tuple
          (fun i : Fin p ↦ (y i, Multiplicative.ofAdd (d i))) hy_inj
          (fun i ↦ wordToPoly K (r i))
          (fun i ↦ by simpa [d] using wordToPoly_mem_gradedGrading (R := K) (r i))
          (fun i ↦ evalZeroAlgHom_wordToPoly_of_ne_one (hr_ne1 i))
        let w_shift : Fin p → FreeMonoid (X × Multiplicative (ZMod p)) := fun t ↦
          (List.ofFn fun i : Fin p ↦ r (cyclicShiftFin t.1 i)).prod
        have hphi_cyc :
            φ (cyclicCompletePoly K y d) = ∑ t : Fin p, wordToPoly K (w_shift t) := by
          rw [cyclicCompletePoly_eq_sum_fin, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [map_list_prod, List.map_map]
          have hmap : ((List.finRange p).map (φ ∘ fun i ↦ ι K (y (cyclicShiftFin t.1 i),
              Multiplicative.ofAdd (d (cyclicShiftFin t.1 i))))).prod =
              ((List.finRange p).map fun i ↦ wordToPoly K (r (cyclicShiftFin t.1 i))).prod :=
            congrArg List.prod (List.map_congr_left fun i _ ↦ hφ_eq (cyclicShiftFin t.1 i))
          have hprod : ∀ L : List (FreeMonoid (X × Multiplicative (ZMod p))),
              (L.map (wordToPoly K)).prod = wordToPoly K L.prod := fun L ↦ by
            induction L <;> simp [wordToPoly_mul, *]
          rw [hmap, show ((List.finRange p).map fun i ↦ wordToPoly K (r (cyclicShiftFin t.1 i))) =
              ((List.finRange p).map fun i ↦ r (cyclicShiftFin t.1 i)).map (wordToPoly K) from
              (List.map_map).symm, hprod, ← List.ofFn_eq_map]
        have hg_W : (∑ t : Fin p, wordToPoly K (w_shift t)) ∈ W := by
          rw [← hphi_cyc]; exact apply_mem_gradedTSpaceSpan hcyc_mem φ hφ_aug
        have hdiff_J1 : ∀ t : Fin p,
            wordToPoly K (w_shift t) - wordToPoly K (m_k (kt t)) ∈
              idealJ1 K X (Multiplicative (ZMod p)) := fun t ↦ by
          obtain ⟨ht_end, ht_deg⟩ := hsplit t
          have hm₁_e : evalGenericMatrix K X gbar (wordToPoly K m₁) 0 0 =
              genericWordEntryMonomial K gbar m₁.toList 0 := by
            rw [genericWordEntryMonomial_def]; exact (hcond_of_ne hm₁_ne0).2
          have heq_wt : evalGenericMatrix K X gbar (wordToPoly K (w_shift t)) (kt t) (kt t) =
              evalGenericMatrix K X gbar (wordToPoly K (m_k (kt t))) (kt t) (kt t) := by
            rw [evalGenericMatrix_wordToPoly_apply hg,
              ite_eq_left ⟨mem_tupleIndexFinset_iff.mpr
                (by rw [tupleIndexSet_zmodCanonicalTuple]; trivial), ht_end⟩,
              genericWordEntryMonomial_def, ht_deg, ← genericWordEntryMonomial_def, ← hm₁_e,
              hm_k_entry 0, hm_k_entry (kt t)]
          exact wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq hg heq_wt
            (by rw [heq_wt, hm_k_entry (kt t)]; simp)
        have hmk_sum_W : (∑ t : Fin p, wordToPoly K (m_k (kt t))) ∈ W := by
          have hsub_W : (∑ t : Fin p,
              (wordToPoly K (w_shift t) - wordToPoly K (m_k (kt t)))) ∈ W :=
            Submodule.sum_mem _ fun t _ ↦ hJ1_le_W (hdiff_J1 t)
          rw [show (∑ t : Fin p, wordToPoly K (m_k (kt t))) = (∑ t : Fin p, wordToPoly K
              (w_shift t)) - (∑ t : Fin p, (wordToPoly K (w_shift t) - wordToPoly K (m_k (kt t))))
            by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ by abel]
          exact W.sub_mem hg_W hsub_W
        have hmk_inj : Function.Injective fun t : Fin p ↦ m_k (kt t) := fun t₁ t₂ hmt ↦ by
          dsimp only at hmt; apply hkt_inj
          have h1 := hm_k_entry (kt t₁); have h2 := hm_k_entry (kt t₂)
          have hne_t : evalGenericMatrix K X gbar (wordToPoly K (m_k (kt t₁))) (kt t₁) (kt t₁) ≠
              0 := by rw [h1]; simp
          exact evalGenericMatrix_zmodCanonical_diag_inj'
            (fun h0 ↦ h1_not_supp (h0 ▸ hm_k_supp (kt t₁)))
            (hdeg_one _ (kt t₁) hne_t) (hcaseA (m_k (kt t₁)) (hm_k_supp (kt t₁)))
            (by rw [h1, hmt, h2])
        refine ih_reduce (hm_k_supp (kt 0)) (W.smul_mem (wordCoeff f m₁) hmk_sum_W) ?_
          fun w hwnot ↦ ?_
        · rw [wordCoeff_smul, wordCoeff_sum, smul_eq_mul]
          have hsum_c :
              (∑ t : Fin p, wordCoeff (wordToPoly K (m_k (kt t))) (m_k (kt 0))) = 1 := by
            rw [Finset.sum_eq_single (0 : Fin p) (fun t _ ht0 ↦ by
              rw [wordCoeff_wordToPoly, ite_eq_right]
              exact fun hl ↦ ht0 (hmk_inj (FreeMonoid.ext hl.symm)))
              (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
            simp
          rw [hsum_c, mul_one, hm_k_coeff (kt 0), ← hm_k_coeff 0]
        · rw [wordCoeff_smul, wordCoeff_sum, smul_eq_mul, Finset.sum_eq_zero, mul_zero]
          intro t _; rw [wordCoeff_wordToPoly, ite_eq_right]
          exact fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm_k_supp (kt t))

/-- **Theorem 8.14 (`main.tex:1249-1324`)**:
Over an infinite integral domain $K$, infinite alphabet $X$, and prime `p` (`[Fact p.Prime]`),
the $\mathbb{Z}_p$-graded central polynomials $C_{\mathbb{Z}_p}(M_p(K))$ coincide with the
augmented $T_{\mathbb{Z}_p}$-space generated by `(8)–(11)` (with Lemma 8.8's non-neutral guard
in `(10)` when $p > 2$ and optionally empty $z_1, z_2$ in `(8)–(9)`, matching the unital
$T_{\mathbb{Z}_p}$-space of literal `(8)–(9)` with repaired `(10)` and `(11)`). -/
theorem gradedCentralSpace_zmod_eq {K X : Type*} [CommRing K] [IsDomain K] [Infinite K]
    [Infinite X] {p : ℕ} [Fact p.Prime] :
    gradedCentralSpace K X (zmodCanonicalGrading K K p) =
      gradedTSpaceSpan K (zpCentralGenSet K X p) := by
  refine le_antisymm ?_ gradedTSpaceSpan_zpCentralGenSet_le_gradedCentralSpace
  rw [gradedCentralSpace_matrix_eq_generic (injective_zmodCanonicalTuple p)]
  exact gradedCentralSpace_generic_le_zpCentralSpan

end Felipe23MainTheorem

end Papers.arxiv_1403_4201
