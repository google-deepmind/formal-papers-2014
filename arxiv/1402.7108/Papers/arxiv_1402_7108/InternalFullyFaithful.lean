module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import PaperLib.CategoryTheory.FiberedCategory.InternalBicategory
public import Papers.arxiv_1402_7108.TwoSite

/-!
# Internal Full Faithfulness vs. Representable `ff` `1`-Arrows

This module connects the classical pullback-square definition of an internally fully faithful
functor (referenced in Example 2.3 of `arXiv:1402.7108v4`, `main.tex`, Section 2, lines 276–284)
to the representable `ff` `1`-arrow condition `IsFFOneArrow w` (`∀ A, (postcomp A w).Full ∧
(postcomp A w).Faithful`) used by `PaperLib`'s `internalCover` and `internalGroupoidCover`.

Even without binary products, the cone-level universal property `IsInternallyFullyFaithfulCone w`
is equivalent to `IsFFOneArrow w` in both `InternalCategory S` and `InternalGroupoid S`. Whenever
`S` has binary products (`[HasBinaryProducts S]`, so that both definitions are meaningful), the
pullback square `(w.map, prod.lift U.src U.tgt, prod.lift Z.src Z.tgt, prod.map w.obj w.obj)`
characterizes `IsFFOneArrow w`, and the pullback-square coverage classes `internalCoverPullback T`
and `internalGroupoidCoverPullback T` coincide strictly with `internalCover T` and
`internalGroupoidCover T`.

We also include a sanity bridge in `Type u`: a functor `p : E ⥤ B` between small categories is
full and faithful in the ordinary `1`-categorical sense if and only if its internal realization
`InternalFunctor.ofFunctor p` is internally fully faithful.

## Main declarations

- `Papers.arxiv_1402_7108.IsInternallyFullyFaithfulCone`: product-free universal-property
  formulation of an internally fully faithful functor in any ambient category `S`.
- `Papers.arxiv_1402_7108.IsInternallyFullyFaithful`: classical pullback-square definition of an
  internally fully faithful functor in a category `S` with binary products.
- `Papers.arxiv_1402_7108.isInternallyFullyFaithful_iff_cone`: equivalence between the pullback
  square and cone-level formulations when `S` has binary products.
- `Papers.arxiv_1402_7108.isInternallyFullyFaithfulCone_iff_isFFOneArrow`,
  `Papers.arxiv_1402_7108.isInternallyFullyFaithful_iff_isFFOneArrow`: equivalence with
  representable `ff` `1`-arrows in `InternalCategory S`.
- `Papers.arxiv_1402_7108.isInternallyFullyFaithfulCone_iff_isFFOneArrow_groupoid`,
  `Papers.arxiv_1402_7108.isInternallyFullyFaithful_iff_isFFOneArrow_groupoid`,
  `Papers.arxiv_1402_7108.isFFOneArrow_groupoid_iff_category`: corresponding equivalences in
  `InternalGroupoid S`.
- `Papers.arxiv_1402_7108.internalCoverPullback`,
  `Papers.arxiv_1402_7108.internalGroupoidCoverPullback`,
  `Papers.arxiv_1402_7108.internalCoverPullback_eq_internalCover`,
  `Papers.arxiv_1402_7108.internalGroupoidCoverPullback_eq_internalGroupoidCover`,
  `Papers.arxiv_1402_7108.isTwoSite_internalCoverPullback`,
  `Papers.arxiv_1402_7108.isTwoSite_internalGroupoidCoverPullback`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_internalCoverPullback_weakEquivalences`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_internalGroupoidCoverPullback_weakEquivalences`:
  the classical pullback-square coverages `J(T)` and equality with `internalCover T` and
  `internalGroupoidCover T`.
- `Papers.arxiv_1402_7108.isInternallyFullyFaithful_ofFunctor_iff`: bridge showing
  `IsInternallyFullyFaithful (InternalFunctor.ofFunctor p) ↔ p.Full ∧ p.Faithful` in `Type u`.

## Source correspondence

- Example 2.3 (`arXiv:1402.7108v4`, `main.tex`, Section 2, lines 276–284):
  `IsInternallyFullyFaithful`, `internalCoverPullback`, `internalGroupoidCoverPullback`,
  `internalCoverPullback_eq_internalCover`,
  `internalGroupoidCoverPullback_eq_internalGroupoidCover`,
  `isTwoSite_internalCoverPullback`, `isTwoSite_internalGroupoidCoverPullback`.
-/

@[expose] public section

namespace Papers.arxiv_1402_7108

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category
  CategoryTheory.Limits CategoryTheory.ConcreteCategory

/-! ### 1. Internal Full Faithfulness vs. Representable `ff` `1`-Arrows -/

section InternalFullyFaithful

universe v u

variable {S : Type u} [Category.{v} S]

/-- Product-free characterization of an internally fully faithful internal functor `w : U ⟶ Z`:
for every test object `W : S`, every pair of generalized objects `a, b : W ⟶ U.obj`, and every
generalized arrow `h : W ⟶ Z.mor` from `a ≫ w.obj` to `b ≫ w.obj`, there exists a unique lift
`k : W ⟶ U.mor` from `a` to `b` satisfying `k ≫ w.map = h`. -/
def IsInternallyFullyFaithfulCone {U Z : InternalCategory S} (w : U ⟶ Z) : Prop :=
  ∀ ⦃W : S⦄ (a b : W ⟶ U.obj) (h : W ⟶ Z.mor),
    h ≫ Z.src = a ≫ w.obj → h ≫ Z.tgt = b ≫ w.obj →
    ∃! k : W ⟶ U.mor, k ≫ U.src = a ∧ k ≫ U.tgt = b ∧ k ≫ w.map = h

/-- Definitional unfolding of `IsInternallyFullyFaithfulCone w`. -/
theorem isInternallyFullyFaithfulCone_def {U Z : InternalCategory S} (w : U ⟶ Z) :
    IsInternallyFullyFaithfulCone w =
      ∀ ⦃W : S⦄ (a b : W ⟶ U.obj) (h : W ⟶ Z.mor),
        h ≫ Z.src = a ≫ w.obj → h ≫ Z.tgt = b ≫ w.obj →
        ∃! k : W ⟶ U.mor, k ≫ U.src = a ∧ k ≫ U.tgt = b ∧ k ≫ w.map = h :=
  rfl

/-- Characterization of `IsInternallyFullyFaithfulCone w`. -/
@[simp, grind =]
theorem isInternallyFullyFaithfulCone_iff {U Z : InternalCategory S} (w : U ⟶ Z) :
    IsInternallyFullyFaithfulCone w ↔
      ∀ ⦃W : S⦄ (a b : W ⟶ U.obj) (h : W ⟶ Z.mor),
        h ≫ Z.src = a ≫ w.obj → h ≫ Z.tgt = b ≫ w.obj →
        ∃! k : W ⟶ U.mor, k ≫ U.src = a ∧ k ≫ U.tgt = b ∧ k ≫ w.map = h :=
  Iff.rfl

/-- Uniqueness principle for morphisms into `U.mor` along a cone-level internally fully faithful
internal functor `w : U ⟶ Z`. -/
theorem IsInternallyFullyFaithfulCone.hom_ext {U Z : InternalCategory S} {w : U ⟶ Z}
    (hw : IsInternallyFullyFaithfulCone w) {W : S} {k₁ k₂ : W ⟶ U.mor}
    (hsrc : k₁ ≫ U.src = k₂ ≫ U.src) (htgt : k₁ ≫ U.tgt = k₂ ≫ U.tgt)
    (hmap : k₁ ≫ w.map = k₂ ≫ w.map) : k₁ = k₂ := by
  have hs : (k₁ ≫ w.map) ≫ Z.src = (k₁ ≫ U.src) ≫ w.obj := by
    rw [Category.assoc, w.map_src, Category.assoc]
  have ht : (k₁ ≫ w.map) ≫ Z.tgt = (k₁ ≫ U.tgt) ≫ w.obj := by
    rw [Category.assoc, w.map_tgt, Category.assoc]
  obtain ⟨_, _, huniq⟩ := hw (k₁ ≫ U.src) (k₁ ≫ U.tgt) (k₁ ≫ w.map) hs ht
  exact (huniq k₁ ⟨rfl, rfl, rfl⟩).trans
    (huniq k₂ ⟨hsrc.symm, htgt.symm, hmap.symm⟩).symm

/-- Chosen unique lift `W ⟶ U.mor` of a generalized arrow `h : W ⟶ Z.mor` between `a ≫ w.obj`
and `b ≫ w.obj` along an internally fully faithful internal functor `w : U ⟶ Z`. -/
noncomputable def IsInternallyFullyFaithfulCone.lift {U Z : InternalCategory S}
    {w : U ⟶ Z} (hw : IsInternallyFullyFaithfulCone w) {W : S}
    (a b : W ⟶ U.obj) (h : W ⟶ Z.mor)
    (hs : h ≫ Z.src = a ≫ w.obj) (ht : h ≫ Z.tgt = b ≫ w.obj) : W ⟶ U.mor :=
  Classical.choose (hw a b h hs ht)

/-- Source of `hw.lift a b h hs ht` equals `a`. -/
theorem IsInternallyFullyFaithfulCone.lift_src {U Z : InternalCategory S} {w : U ⟶ Z}
    (hw : IsInternallyFullyFaithfulCone w) {W : S}
    (a b : W ⟶ U.obj) (h : W ⟶ Z.mor)
    (hs : h ≫ Z.src = a ≫ w.obj) (ht : h ≫ Z.tgt = b ≫ w.obj) :
    hw.lift a b h hs ht ≫ U.src = a :=
  (Classical.choose_spec (hw a b h hs ht)).1.1

/-- Target of `hw.lift a b h hs ht` equals `b`. -/
theorem IsInternallyFullyFaithfulCone.lift_tgt {U Z : InternalCategory S} {w : U ⟶ Z}
    (hw : IsInternallyFullyFaithfulCone w) {W : S}
    (a b : W ⟶ U.obj) (h : W ⟶ Z.mor)
    (hs : h ≫ Z.src = a ≫ w.obj) (ht : h ≫ Z.tgt = b ≫ w.obj) :
    hw.lift a b h hs ht ≫ U.tgt = b :=
  (Classical.choose_spec (hw a b h hs ht)).1.2.1

/-- Image of `hw.lift a b h hs ht` under `w.map` equals `h`. -/
theorem IsInternallyFullyFaithfulCone.lift_map {U Z : InternalCategory S} {w : U ⟶ Z}
    (hw : IsInternallyFullyFaithfulCone w) {W : S}
    (a b : W ⟶ U.obj) (h : W ⟶ Z.mor)
    (hs : h ≫ Z.src = a ≫ w.obj) (ht : h ≫ Z.tgt = b ≫ w.obj) :
    hw.lift a b h hs ht ≫ w.map = h :=
  (Classical.choose_spec (hw a b h hs ht)).1.2.2

/-- The classical hom-object square `(w.map, (U.src, U.tgt), (Z.src, Z.tgt), w.obj × w.obj)`
always commutes in a category with binary products. -/
theorem internalHomSquare_comm [HasBinaryProducts S] {U Z : InternalCategory S} (w : U ⟶ Z) :
    w.map ≫ prod.lift Z.src Z.tgt = prod.lift U.src U.tgt ≫ prod.map w.obj w.obj := by
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc, w.map_src]
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc, w.map_tgt]

/-- An internal functor `w : U ⟶ Z` in a category `S` with binary products is *internally fully
faithful* if `(w.map, prod.lift U.src U.tgt, prod.lift Z.src Z.tgt, prod.map w.obj w.obj)` is a
pullback square in `S`. -/
def IsInternallyFullyFaithful [HasBinaryProducts S] {U Z : InternalCategory S}
    (w : U ⟶ Z) : Prop :=
  IsPullback w.map (prod.lift U.src U.tgt) (prod.lift Z.src Z.tgt) (prod.map w.obj w.obj)

/-- Definitional unfolding of `IsInternallyFullyFaithful w`. -/
theorem isInternallyFullyFaithful_def [HasBinaryProducts S] {U Z : InternalCategory S}
    (w : U ⟶ Z) :
    IsInternallyFullyFaithful w =
      IsPullback w.map (prod.lift U.src U.tgt) (prod.lift Z.src Z.tgt) (prod.map w.obj w.obj) :=
  rfl

/-- Characterization of `IsInternallyFullyFaithful w`. -/
@[simp, grind =]
theorem isInternallyFullyFaithful_iff [HasBinaryProducts S] {U Z : InternalCategory S}
    (w : U ⟶ Z) :
    IsInternallyFullyFaithful w ↔
      IsPullback w.map (prod.lift U.src U.tgt) (prod.lift Z.src Z.tgt) (prod.map w.obj w.obj) :=
  Iff.rfl

/-- In a category with binary products, the pullback-square definition `IsInternallyFullyFaithful w`
is equivalent to the cone-level universal property `IsInternallyFullyFaithfulCone w`. -/
theorem isInternallyFullyFaithful_iff_cone [HasBinaryProducts S] {U Z : InternalCategory S}
    (w : U ⟶ Z) :
    IsInternallyFullyFaithful w ↔ IsInternallyFullyFaithfulCone w := by
  constructor
  · intro hpb W a b h hs ht
    have hcond : h ≫ prod.lift Z.src Z.tgt = prod.lift a b ≫ prod.map w.obj w.obj := by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc, hs]
      · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc, ht]
    refine ⟨hpb.lift h (prod.lift a b) hcond, ⟨?_, ?_, hpb.lift_fst _ _ _⟩, ?_⟩
    · have hfst := congrArg (· ≫ prod.fst) (hpb.lift_snd h (prod.lift a b) hcond)
      simpa only [Category.assoc, prod.lift_fst] using hfst
    · have hsnd := congrArg (· ≫ prod.snd) (hpb.lift_snd h (prod.lift a b) hcond)
      simpa only [Category.assoc, prod.lift_snd] using hsnd
    · intro k ⟨hks, hkt, hkm⟩
      apply hpb.hom_ext
      · rw [hkm, hpb.lift_fst]
      · rw [hpb.lift_snd]
        apply prod.hom_ext
        · simpa only [Category.assoc, prod.lift_fst] using hks
        · simpa only [Category.assoc, prod.lift_snd] using hkt
  · intro hcone
    refine ⟨⟨internalHomSquare_comm w⟩, ⟨PullbackCone.IsLimit.mk (internalHomSquare_comm w)
      (fun s ↦ hcone.lift (s.snd ≫ prod.fst) (s.snd ≫ prod.snd) s.fst
        (by
          have hfst := congrArg (· ≫ prod.fst) s.condition
          simpa only [Category.assoc, prod.lift_fst, prod.map_fst] using hfst)
        (by
          have hsnd := congrArg (· ≫ prod.snd) s.condition
          simpa only [Category.assoc, prod.lift_snd, prod.map_snd] using hsnd))
      (fun s ↦ hcone.lift_map _ _ _ _ _)
      (fun s ↦ prod.hom_ext
        (by simp only [Category.assoc, prod.lift_fst, hcone.lift_src])
        (by simp only [Category.assoc, prod.lift_snd, hcone.lift_tgt]))
      (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
    apply hcone.hom_ext
    · rw [hcone.lift_src]
      have hfst := congrArg (· ≫ prod.fst) hm₂
      simpa only [Category.assoc, prod.lift_fst] using hfst
    · rw [hcone.lift_tgt]
      have hsnd := congrArg (· ≫ prod.snd) hm₂
      simpa only [Category.assoc, prod.lift_snd] using hsnd
    · rw [hcone.lift_map]
      exact hm₁

private def discreteFunctor {W : S} {U : InternalCategory S} (c : W ⟶ U.obj) :
    InternalFunctor (InternalCategory.discrete W) U where
  obj := c
  map := c ≫ U.idMor
  map_src :=
    (Category.assoc c U.idMor U.src).trans <|
      (congrArg (c ≫ ·) U.id_src).trans <|
        (Category.comp_id c).trans (Category.id_comp c).symm
  map_tgt :=
    (Category.assoc c U.idMor U.tgt).trans <|
      (congrArg (c ≫ ·) U.id_tgt).trans <|
        (Category.comp_id c).trans (Category.id_comp c).symm
  idMor_map := Category.id_comp _
  compMor_map := by
    have hcomp : (c ≫ U.idMor) ≫ U.tgt = (c ≫ U.idMor) ≫ U.src := by
      rw [Category.assoc, U.id_tgt, Category.assoc, U.id_src]
    have hself : U.compGeneralized (c ≫ U.idMor) (c ≫ U.idMor) hcomp = c ≫ U.idMor :=
      (U.compGeneralized_congr rfl (by rw [Category.assoc, U.id_tgt_assoc]) _ _).trans
        (U.compGeneralized_id (c ≫ U.idMor))
    exact (Category.id_comp _).trans <| hself.symm.trans <|
      U.compGeneralized_congr (Category.id_comp _).symm (Category.id_comp _).symm _ _

private def discreteNatTrans {W : S} {U : InternalCategory S}
    {a b : W ⟶ U.obj} (h : W ⟶ U.mor) (hs : h ≫ U.src = a) (ht : h ≫ U.tgt = b) :
    InternalNatTrans (discreteFunctor a) (discreteFunctor b) where
  app := h
  app_src := hs
  app_tgt := ht
  naturality :=
    have hl : (discreteFunctor a).map = h ≫ U.src ≫ U.idMor :=
      (congrArg (· ≫ U.idMor) hs.symm).trans (Category.assoc h U.src U.idMor)
    have hr : (discreteFunctor b).map = h ≫ U.tgt ≫ U.idMor :=
      (congrArg (· ≫ U.idMor) ht.symm).trans (Category.assoc h U.tgt U.idMor)
    ((U.compGeneralized_congr hl (Category.id_comp h) _ _).trans
      (U.id_compGeneralized h)).trans
      ((U.compGeneralized_congr (Category.id_comp h) hr _ _).trans
        (U.compGeneralized_id h)).symm

private lemma postcomp_full_faithful_of_cone {U Z : InternalCategory S} (w : U ⟶ Z)
    (hw : IsInternallyFullyFaithfulCone w) (A : InternalCategory S) :
    (Bicategory.postcomp A w).Full ∧ (Bicategory.postcomp A w).Faithful := by
  constructor
  · refine ⟨fun {F G} (α : F ≫ w ⟶ G ≫ w) ↦ ?_⟩
    have hs : α.app ≫ Z.src = F.obj ≫ w.obj := α.app_src
    have ht : α.app ≫ Z.tgt = G.obj ≫ w.obj := α.app_tgt
    let k : A.obj ⟶ U.mor := hw.lift F.obj G.obj α.app hs ht
    have hks : k ≫ U.src = F.obj := hw.lift_src F.obj G.obj α.app hs ht
    have hkt : k ≫ U.tgt = G.obj := hw.lift_tgt F.obj G.obj α.app hs ht
    have hkm : k ≫ w.map = α.app := hw.lift_map F.obj G.obj α.app hs ht
    let η : F ⟶ G :=
      { app := k
        app_src := hks
        app_tgt := hkt
        naturality := hw.hom_ext
          (by simp only [InternalCategory.compGeneralized_src, Category.assoc, hks, F.map_src])
          (by simp only [InternalCategory.compGeneralized_tgt, Category.assoc, hkt, G.map_tgt])
          (by
            rw [w.compGeneralized_map, w.compGeneralized_map]
            have h₁ : (A.tgt ≫ k) ≫ w.map = A.tgt ≫ α.app := by rw [Category.assoc, hkm]
            have h₂ : (A.src ≫ k) ≫ w.map = A.src ≫ α.app := by rw [Category.assoc, hkm]
            exact (Z.compGeneralized_congr rfl h₁ _ _).trans <|
              α.naturality.trans (Z.compGeneralized_congr h₂.symm rfl _ _)) }
    exact ⟨η, InternalNatTrans.ext hkm⟩
  · refine ⟨fun {F G} η₁ η₂ h ↦ InternalNatTrans.ext ?_⟩
    exact hw.hom_ext (η₁.app_src.trans η₂.app_src.symm)
      (η₁.app_tgt.trans η₂.app_tgt.symm) (congrArg InternalNatTrans.app h)

private def discreteGroupoid (X : S) : InternalGroupoid S where
  toInternalCategory := InternalCategory.discrete X
  invMor := 𝟙 X
  inv_src := Category.comp_id _
  inv_tgt := Category.comp_id _
  inv_comp_mor :=
    ((IsPullback.id_horiz (𝟙 X)).lift_fst (𝟙 X) (𝟙 X) rfl).trans (Category.comp_id (𝟙 X)).symm
  comp_inv_mor :=
    ((IsPullback.id_horiz (𝟙 X)).lift_fst (𝟙 X) (𝟙 X) rfl).trans (Category.comp_id (𝟙 X)).symm

private lemma cone_of_postcomp_discrete {U Z : InternalCategory S} (w : U ⟶ Z)
    (hdisc : ∀ W : S,
      (Bicategory.postcomp (InternalCategory.discrete W) w).Full ∧
        (Bicategory.postcomp (InternalCategory.discrete W) w).Faithful) :
    IsInternallyFullyFaithfulCone w := by
  intro W a b h hs ht
  let F : InternalCategory.discrete W ⟶ U := discreteFunctor a
  let G : InternalCategory.discrete W ⟶ U := discreteFunctor b
  let α : F ≫ w ⟶ G ≫ w :=
    { app := h
      app_src := hs
      app_tgt := ht
      naturality :=
        have hl : (F ≫ w).map = h ≫ Z.src ≫ Z.idMor :=
          (Category.assoc a U.idMor w.map).trans <|
            (congrArg (a ≫ ·) w.idMor_map).trans <|
              (Category.assoc a w.obj Z.idMor).symm.trans <|
                (congrArg (· ≫ Z.idMor) hs.symm).trans (Category.assoc h Z.src Z.idMor)
        have hr : (G ≫ w).map = h ≫ Z.tgt ≫ Z.idMor :=
          (Category.assoc b U.idMor w.map).trans <|
            (congrArg (b ≫ ·) w.idMor_map).trans <|
              (Category.assoc b w.obj Z.idMor).symm.trans <|
                (congrArg (· ≫ Z.idMor) ht.symm).trans (Category.assoc h Z.tgt Z.idMor)
        ((Z.compGeneralized_congr hl (Category.id_comp h) _ _).trans
          (Z.id_compGeneralized h)).trans
          ((Z.compGeneralized_congr (Category.id_comp h) hr _ _).trans
            (Z.compGeneralized_id h)).symm }
  obtain ⟨η, hη⟩ := (hdisc W).1.map_surjective α
  have hη_app : η.app ≫ w.map = h := congrArg InternalNatTrans.app hη
  refine ⟨η.app, ⟨η.app_src, η.app_tgt, hη_app⟩, fun k ⟨hks, hkt, hkm⟩ ↦ ?_⟩
  let η' : F ⟶ G := discreteNatTrans k hks hkt
  have heq : (Bicategory.postcomp (InternalCategory.discrete W) w).map η' =
      (Bicategory.postcomp (InternalCategory.discrete W) w).map η :=
    InternalNatTrans.ext (hkm.trans hη_app.symm)
  exact congrArg InternalNatTrans.app ((hdisc W).2.map_injective heq)

/-- In `InternalCategory S` (with no limit hypotheses on `S`), an internal functor satisfies the
cone-level pullback property `IsInternallyFullyFaithfulCone w` if and only if it is representably
fully faithful (`IsFFOneArrow w`). -/
theorem isInternallyFullyFaithfulCone_iff_isFFOneArrow {U Z : InternalCategory S} (w : U ⟶ Z) :
    IsInternallyFullyFaithfulCone w ↔ IsFFOneArrow w where
  mp hw A := postcomp_full_faithful_of_cone w hw A
  mpr hff := cone_of_postcomp_discrete w fun W ↦ hff (InternalCategory.discrete W)

/-- In `InternalCategory S` with binary products `[HasBinaryProducts S]`, the classical
pullback-square definition `IsInternallyFullyFaithful w` is equivalent to the representable
`ff` `1`-arrow definition `IsFFOneArrow w`. -/
theorem isInternallyFullyFaithful_iff_isFFOneArrow [HasBinaryProducts S]
    {U Z : InternalCategory S} (w : U ⟶ Z) :
    IsInternallyFullyFaithful w ↔ IsFFOneArrow w :=
  (isInternallyFullyFaithful_iff_cone w).trans (isInternallyFullyFaithfulCone_iff_isFFOneArrow w)

/-- In `InternalGroupoid S` (with no limit hypotheses on `S`), an internal groupoid functor
satisfies `IsInternallyFullyFaithfulCone` if and only if it is an `ff` `1`-arrow in
`InternalGroupoid S`. -/
theorem isInternallyFullyFaithfulCone_iff_isFFOneArrow_groupoid {U Z : InternalGroupoid S}
    (w : U ⟶ Z) :
    IsInternallyFullyFaithfulCone (w : U.toInternalCategory ⟶ Z.toInternalCategory) ↔
      IsFFOneArrow (K := InternalGroupoid S) w where
  mp hw A :=
    postcomp_full_faithful_of_cone (w : U.toInternalCategory ⟶ Z.toInternalCategory)
      hw A.toInternalCategory
  mpr hff := cone_of_postcomp_discrete (w : U.toInternalCategory ⟶ Z.toInternalCategory)
    fun W ↦ hff (discreteGroupoid W)

/-- In `InternalGroupoid S` with binary products `[HasBinaryProducts S]`, the classical
pullback-square definition `IsInternallyFullyFaithful` is equivalent to the representable
`ff` `1`-arrow definition `IsFFOneArrow` in `InternalGroupoid S`. -/
theorem isInternallyFullyFaithful_iff_isFFOneArrow_groupoid [HasBinaryProducts S]
    {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ↔
      IsFFOneArrow (K := InternalGroupoid S) w :=
  (isInternallyFullyFaithful_iff_cone (w : U.toInternalCategory ⟶ Z.toInternalCategory)).trans
    (isInternallyFullyFaithfulCone_iff_isFFOneArrow_groupoid w)

/-- For any internal functor `w : U ⟶ Z` between internal groupoids, being an `ff` `1`-arrow in
`InternalGroupoid S` is equivalent to being an `ff` `1`-arrow in `InternalCategory S`. -/
theorem isFFOneArrow_groupoid_iff_category {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    IsFFOneArrow (K := InternalGroupoid S) w ↔
      IsFFOneArrow (K := InternalCategory S) (w : U.toInternalCategory ⟶ Z.toInternalCategory) :=
  (isInternallyFullyFaithfulCone_iff_isFFOneArrow_groupoid w).symm.trans
    (isInternallyFullyFaithfulCone_iff_isFFOneArrow
      (w : U.toInternalCategory ⟶ Z.toInternalCategory))

/-- Classical pullback-square definition of the internal-category coverage `J(T)` from
Example 2.3 (`arXiv:1402.7108v4`, `main.tex`, lines 276–284): internal functors whose hom square
is a pullback in `S` and whose object map belongs to `T`. -/
def internalCoverPullback [HasBinaryProducts S] (T : MorphismProperty S) :
    MorphismProperty (InternalCategory S) :=
  fun _ _ w ↦ IsInternallyFullyFaithful w ∧ T w.obj

/-- Definitional unfolding of `internalCoverPullback T w`. -/
theorem internalCoverPullback_def [HasBinaryProducts S] (T : MorphismProperty S)
    {U Z : InternalCategory S} (w : U ⟶ Z) :
    internalCoverPullback T w = (IsInternallyFullyFaithful w ∧ T w.obj) :=
  rfl

/-- Characterization of `internalCoverPullback T w`. -/
@[simp, grind =]
theorem internalCoverPullback_iff [HasBinaryProducts S] (T : MorphismProperty S)
    {U Z : InternalCategory S} (w : U ⟶ Z) :
    internalCoverPullback T w ↔ IsInternallyFullyFaithful w ∧ T w.obj :=
  Iff.rfl

/-- Classical pullback-square definition of the internal-groupoid coverage `J(T)` from
Example 2.3 (`arXiv:1402.7108v4`, `main.tex`, lines 276–284): internal groupoid functors whose
hom square is a pullback in `S` and whose object map belongs to `T`. -/
def internalGroupoidCoverPullback [HasBinaryProducts S] (T : MorphismProperty S) :
    MorphismProperty (InternalGroupoid S) :=
  fun U Z w ↦
    IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧ T w.obj

/-- Definitional unfolding of `internalGroupoidCoverPullback T w`. -/
theorem internalGroupoidCoverPullback_def [HasBinaryProducts S] (T : MorphismProperty S)
    {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    internalGroupoidCoverPullback T w =
      (IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧ T w.obj) :=
  rfl

/-- Characterization of `internalGroupoidCoverPullback T w`. -/
@[simp, grind =]
theorem internalGroupoidCoverPullback_iff [HasBinaryProducts S] (T : MorphismProperty S)
    {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    internalGroupoidCoverPullback T w ↔
      IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧ T w.obj :=
  Iff.rfl

/-- Whenever `S` has binary products, the pullback-square coverage `internalCoverPullback T`
coincides strictly with `PaperLib`'s representable coverage `internalCover T`. -/
theorem internalCoverPullback_eq_internalCover [HasBinaryProducts S]
    (T : MorphismProperty S) :
    internalCoverPullback T = internalCover T := by
  funext U Z w
  exact propext (and_congr_left fun _ ↦ isInternallyFullyFaithful_iff_isFFOneArrow w)

/-- Whenever `S` has binary products, the pullback-square groupoid coverage
`internalGroupoidCoverPullback T` coincides strictly with `PaperLib`'s representable coverage
`internalGroupoidCover T`. -/
theorem internalGroupoidCoverPullback_eq_internalGroupoidCover [HasBinaryProducts S]
    (T : MorphismProperty S) :
    internalGroupoidCoverPullback T = internalGroupoidCover T := by
  funext U Z w
  exact propext (and_congr_left fun _ ↦ isInternallyFullyFaithful_iff_isFFOneArrow_groupoid w)

/-- Whenever `S` has binary products, the weak equivalences of the pullback-square coverage
`internalCoverPullback T` coincide with the weak equivalences of `internalCover T`. -/
theorem weakEquivalences_internalCoverPullback_eq [HasBinaryProducts S]
    (T : MorphismProperty S) :
    weakEquivalences (internalCoverPullback T) = weakEquivalences (internalCover T) :=
  congrArg weakEquivalences (internalCoverPullback_eq_internalCover T)

/-- Whenever `S` has binary products, the weak equivalences of the pullback-square groupoid
coverage `internalGroupoidCoverPullback T` coincide with those of `internalGroupoidCover T`. -/
theorem weakEquivalences_internalGroupoidCoverPullback_eq [HasBinaryProducts S]
    (T : MorphismProperty S) :
    weakEquivalences (internalGroupoidCoverPullback T) =
      weakEquivalences (internalGroupoidCover T) :=
  congrArg weakEquivalences (internalGroupoidCoverPullback_eq_internalGroupoidCover T)

/-- `IsTwoSite` instance directly for the pullback-square internal-category coverage
`internalCoverPullback T`. -/
instance isTwoSite_internalCoverPullback [HasPullbacks S] [HasBinaryProducts S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    IsTwoSite (internalCoverPullback T) := by
  rw [internalCoverPullback_eq_internalCover]
  exact isTwoSite_internalCover T

/-- `IsTwoSite` instance directly for the pullback-square internal-groupoid coverage
`internalGroupoidCoverPullback T`. -/
instance isTwoSite_internalGroupoidCoverPullback [HasPullbacks S] [HasBinaryProducts S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    IsTwoSite (internalGroupoidCoverPullback T) := by
  rw [internalGroupoidCoverPullback_eq_internalGroupoidCover]
  exact isTwoSite_internalGroupoidCover T

/-- `InternalCategory S` admits a bicategory of fractions at the weak equivalences of the
pullback-square coverage `internalCoverPullback T`. -/
theorem hasBicategoryOfFractions_internalCoverPullback_weakEquivalences
    [HasPullbacks S] [HasBinaryProducts S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    HasBicategoryOfFractions (weakEquivalences (internalCoverPullback T)) :=
  inferInstance

/-- `InternalGroupoid S` admits a bicategory of fractions at the weak equivalences of the
pullback-square coverage `internalGroupoidCoverPullback T`. -/
theorem hasBicategoryOfFractions_internalGroupoidCoverPullback_weakEquivalences
    [HasPullbacks S] [HasBinaryProducts S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    HasBicategoryOfFractions (weakEquivalences (internalGroupoidCoverPullback T)) :=
  inferInstance

end InternalFullyFaithful

/-! ### 2. Small-Category Sanity Bridge in `Type u` -/

section SmallCategoryBridge

universe u

private lemma arrow_hom_eq_of_mk_eq {C : Type u} [SmallCategory C] {x y : C}
    {f g : x ⟶ y} (h : Arrow.mk f = Arrow.mk g) : f = g := by
  cases h; rfl

private lemma arrow_mk_eqToHom {C : Type u} [SmallCategory C] (a : Arrow C) {x y : C}
    (hx : a.left = x) (hy : a.right = y) :
    Arrow.mk (eqToHom hx.symm ≫ a.hom ≫ eqToHom hy) = a := by
  obtain ⟨l, r, f, rfl⟩ := Arrow.mk_surjective a
  change l = x at hx
  change r = y at hy
  subst hx hy
  simp

/-- A functor `p : E ⥤ B` between small categories in `Type u` is full and faithful in the
ordinary `1`-categorical sense if and only if its internal realization
`InternalFunctor.ofFunctor p` in `InternalCategory (Type u)` is internally fully faithful (in
the pullback-square sense). -/
theorem isInternallyFullyFaithful_ofFunctor_iff {E B : Type u} [SmallCategory E] [SmallCategory B]
    (p : E ⥤ B) :
    IsInternallyFullyFaithful (InternalFunctor.ofFunctor p) ↔ p.Full ∧ p.Faithful := by
  rw [isInternallyFullyFaithful_iff_cone]
  constructor
  · intro hcone
    constructor
    · refine ⟨fun {x y} g ↦ ?_⟩
      let a : PUnit.{u + 1} ⟶ E := ↾fun _ ↦ x
      let b : PUnit.{u + 1} ⟶ E := ↾fun _ ↦ y
      let h : PUnit.{u + 1} ⟶ Arrow B := ↾fun _ ↦ Arrow.mk g
      obtain ⟨k, ⟨hks, hkt, hkm⟩, -⟩ := hcone a b h rfl rfl
      have hkx : (k PUnit.unit).left = x := by
        simpa [types_comp_apply, TypeCat.ofHom_apply, a] using congr_hom hks PUnit.unit
      have hky : (k PUnit.unit).right = y := by
        simpa [types_comp_apply, TypeCat.ofHom_apply, b] using congr_hom hkt PUnit.unit
      have hkmap : Arrow.mk (p.map (k PUnit.unit).hom) = Arrow.mk g := by
        simpa [types_comp_apply, TypeCat.ofHom_apply, h] using congr_hom hkm PUnit.unit
      obtain ⟨l, r, m, hmk⟩ := Arrow.mk_surjective (k PUnit.unit)
      rw [hmk] at hkx hky hkmap
      change l = x at hkx
      change r = y at hky
      subst hkx hky
      exact ⟨m, arrow_hom_eq_of_mk_eq hkmap⟩
    · refine ⟨fun {x y} f₁ f₂ hmap ↦ ?_⟩
      let k₁ : PUnit.{u + 1} ⟶ Arrow E := ↾fun _ ↦ Arrow.mk f₁
      let k₂ : PUnit.{u + 1} ⟶ Arrow E := ↾fun _ ↦ Arrow.mk f₂
      have heq : k₁ = k₂ := hcone.hom_ext rfl rfl
        (ConcreteCategory.hom_ext _ _ fun _ ↦ by
          change Arrow.mk (p.map f₁) = Arrow.mk (p.map f₂)
          rw [hmap])
      exact arrow_hom_eq_of_mk_eq (congr_hom heq PUnit.unit)
  · rintro ⟨hpFull, hpFaith⟩ W a b h hs ht
    have : p.Full := hpFull
    have : p.Faithful := hpFaith
    let a' : W → E := a
    let b' : W → E := b
    let h' : W → Arrow B := h
    have hsrc (w : W) : (h' w).left = p.obj (a' w) := by exact congr_hom hs w
    have htgt (w : W) : (h' w).right = p.obj (b' w) := by exact congr_hom ht w
    let liftHom (w : W) : a' w ⟶ b' w :=
      p.preimage (eqToHom (hsrc w).symm ≫ (h' w).hom ≫ eqToHom (htgt w))
    let k : W ⟶ (InternalCategory.ofSmallCategory E).mor := ↾fun w ↦ Arrow.mk (liftHom w)
    refine ⟨k, ⟨rfl, rfl, ConcreteCategory.hom_ext _ _ fun w ↦ ?_⟩, fun k' ⟨hks, hkt, hkm⟩ ↦ ?_⟩
    · change Arrow.mk (p.map (liftHom w)) = h' w
      rw [Functor.map_preimage]
      exact arrow_mk_eqToHom (h' w) (hsrc w) (htgt w)
    · refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
      let kw : Arrow E := k' w
      have hsl : kw.left = a' w := by exact congr_hom hks w
      have htl : kw.right = b' w := by exact congr_hom hkt w
      have hmap : Arrow.mk (p.map kw.hom) = h' w := by exact congr_hom hkm w
      let m : a' w ⟶ b' w := eqToHom hsl.symm ≫ kw.hom ≫ eqToHom htl
      have hm_eq : Arrow.mk m = kw := arrow_mk_eqToHom kw hsl htl
      have hpm : Arrow.mk (p.map m) = Arrow.mk (p.map (liftHom w)) := by
        have h1 : Arrow.mk (p.map m) = h' w := by
          obtain ⟨l, r, f, hf⟩ := Arrow.mk_surjective kw
          have hsl' : l = a' w := by rw [hf] at hsl; exact hsl
          have htl' : r = b' w := by rw [hf] at htl; exact htl
          have hmap' : Arrow.mk (p.map f) = h' w := by rw [hf] at hmap; exact hmap
          subst hsl' htl'
          have hmf : m = f := arrow_hom_eq_of_mk_eq (hm_eq.trans hf)
          rwa [hmf]
        have h2 : Arrow.mk (p.map (liftHom w)) = h' w := by
          rw [Functor.map_preimage]
          exact arrow_mk_eqToHom (h' w) (hsrc w) (htgt w)
        exact h1.trans h2.symm
      change kw = Arrow.mk (liftHom w)
      rw [← hm_eq]
      exact congrArg Arrow.mk (p.map_injective (arrow_hom_eq_of_mk_eq hpm))

end SmallCategoryBridge

end Papers.arxiv_1402_7108
