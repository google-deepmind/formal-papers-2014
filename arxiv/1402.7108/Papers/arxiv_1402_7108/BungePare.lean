module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import PaperLib.CategoryTheory.FiberedCategory.InternalBicategory
public import Papers.arxiv_1402_7108.InternalFullyFaithful
public import Papers.arxiv_1402_7108.TwoSite

/-!
# Bunge–Paré Weak Equivalences (Roberts 2012, Lemma 4.13)

This module establishes the second claim cited in Example 2.3 of David Michael Roberts,
*On certain 2-categories admitting localisation by bicategories of fractions*
(`arXiv:1402.7108v4`, `main.tex`, Section 2, line 282), namely **Roberts (2012), Lemma 4.13**:
the `2`-site weak equivalences `weakEquivalences (internalCoverPullback T)` in
`InternalCategory S` and `weakEquivalences (internalGroupoidCoverPullback T)` in
`InternalGroupoid S` coincide with weak equivalences in the sense of Bunge–Paré (1979).

Specifically:
- Given an internal category/groupoid `Z` and an object morphism `p : V₀ ⟶ Z.obj`, we construct
  the **induced (full-image) pullback** internal category `inducedInternalCategory Z p` (and
  internal groupoid `inducedInternalGroupoid Z p`), whose canonical projection to `Z` is
  internally fully faithful in the pullback-square sense.
- For `InternalGroupoid S` (assuming `[HasPullbacks S] [HasBinaryProducts S]`), an internal
  functor `w : U ⟶ Z` belongs to `weakEquivalences (internalGroupoidCoverPullback T)` if and
  only if it is internally fully faithful (`IsInternallyFullyFaithful`) and its Bunge–Paré
  iso-comma projection `isoCommaProjGroupoid w : U₀ ×_{Z₀} Z₁ ⟶ Z₀` is `T`-locally split (admits
  a refinement `r : V₀ ⟶ U₀ ×_{Z₀} Z₁` with `r ≫ isoCommaProjGroupoid w ∈ T`).
- For `InternalCategory S` (assuming `[HasPullbacks S] [HasBinaryProducts S] [HasEqualizers S]`,
  in particular any finitely complete category `[HasFiniteLimits S]`), we construct the internal
  object of isomorphisms `internalIsoMor Z` and prove the same characterization using
  `isoCommaProj w : U₀ ×_{Z₀} Z_iso ⟶ Z₀`.
- In both settings, direct membership `T (isoCommaProj w)` (or `T (isoCommaProjGroupoid w)`)
  implies weak equivalence unconditionally, and when `T` is right-cancellable / saturated
  (`∀ r t, T (r ≫ t) → T t`, e.g. surjective functions in `Type`), it is an exact `↔`.

## Main declarations

- `Papers.arxiv_1402_7108.inducedInternalCategory`,
  `Papers.arxiv_1402_7108.inducedInternalCategoryProj`,
  `Papers.arxiv_1402_7108.isInternallyFullyFaithful_inducedInternalCategoryProj`,
  `Papers.arxiv_1402_7108.inducedInternalCategoryProj_mem_internalCoverPullback`: induced
  internal category `p^* Z` and its internally fully faithful projection to `Z`.
- `Papers.arxiv_1402_7108.inducedInternalGroupoid`,
  `Papers.arxiv_1402_7108.inducedInternalGroupoidProj`,
  `Papers.arxiv_1402_7108.inducedInternalGroupoidProj_mem_internalGroupoidCoverPullback`: induced
  internal groupoid `p^* Z` and its projection to `Z`.
- `Papers.arxiv_1402_7108.isoCommaProjGroupoid`,
  `Papers.arxiv_1402_7108.IsBungePareWeakEquivGroupoid`,
  `Papers.arxiv_1402_7108.weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare`,
  `Papers.arxiv_1402_7108.weakEquivalences_internalGroupoidCoverPullback_of_isoCommaProj_mem`,
  `Papers.arxiv_1402_7108.weakEquivalences_internalGroupoidCoverPullback_iff_of_cancel`:
  Bunge–Paré weak-equivalence characterization in `InternalGroupoid S`.
- `Papers.arxiv_1402_7108.internalIsoMor`,
  `Papers.arxiv_1402_7108.internalIsoHom`,
  `Papers.arxiv_1402_7108.internalIsoInv`,
  `Papers.arxiv_1402_7108.internalIsoSrc`,
  `Papers.arxiv_1402_7108.internalIsoTgt`,
  `Papers.arxiv_1402_7108.isoCommaProj`,
  `Papers.arxiv_1402_7108.IsBungePareWeakEquiv`,
  `Papers.arxiv_1402_7108.weakEquivalences_internalCoverPullback_iff_isBungePare`,
  `Papers.arxiv_1402_7108.weakEquivalences_internalCoverPullback_of_isoCommaProj_mem`,
  `Papers.arxiv_1402_7108.weakEquivalences_internalCoverPullback_iff_of_cancel`:
  internal object of isomorphisms and Bunge–Paré characterization in `InternalCategory S`.

## Source correspondence

- Example 2.3 / Roberts (2012), Lemma 4.13 (`arXiv:1402.7108v4`, `main.tex`, Section 2,
  line 282): `weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare`,
  `weakEquivalences_internalCoverPullback_iff_isBungePare`.
-/

@[expose] public section

namespace Papers.arxiv_1402_7108

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category
  CategoryTheory.Limits

/-! ### 1. Induced (Pullback) Internal Categories and Groupoids -/

section InducedInternal

universe v u

variable {S : Type u} [Category.{v} S] [HasPullbacks S] [HasBinaryProducts S]

/-- Source projection `p^* Z_1 ⟶ V₀` of the induced internal category `p^* Z`. -/
noncomputable abbrev inducedSrc (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p) ⟶ V₀ :=
  Limits.pullback.snd (prod.lift Z.src Z.tgt) (prod.map p p) ≫ prod.fst

/-- Target projection `p^* Z_1 ⟶ V₀` of the induced internal category `p^* Z`. -/
noncomputable abbrev inducedTgt (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p) ⟶ V₀ :=
  Limits.pullback.snd (prod.lift Z.src Z.tgt) (prod.map p p) ≫ prod.snd

/-- Compatibility of the first pullback projection with `Z.src`. -/
lemma induced_fst_src (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.src =
      inducedSrc Z p ≫ p := by
  have h := congrArg (· ≫ prod.fst)
    (Limits.pullback.condition (f := prod.lift Z.src Z.tgt) (g := prod.map p p))
  simpa only [Category.assoc, prod.lift_fst, prod.map_fst] using h

/-- Compatibility of the first pullback projection with `Z.tgt`. -/
lemma induced_fst_tgt (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.tgt =
      inducedTgt Z p ≫ p := by
  have h := congrArg (· ≫ prod.snd)
    (Limits.pullback.condition (f := prod.lift Z.src Z.tgt) (g := prod.map p p))
  simpa only [Category.assoc, prod.lift_snd, prod.map_snd] using h

/-- Composability in `Z` of the pair projecting from `p^* Z_2`. -/
lemma induced_composable (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    (Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)) ≫ Z.tgt =
      (Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)) ≫ Z.src := by
  calc
    (Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)) ≫ Z.tgt
        = Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫ inducedTgt Z p ≫ p := by
          rw [Category.assoc, induced_fst_tgt]
    _ = (Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫ inducedTgt Z p) ≫ p :=
          (Category.assoc _ _ _).symm
    _ = (Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p) ≫ inducedSrc Z p) ≫ p :=
          congrArg (· ≫ p) (Limits.pullback.condition (f := inducedTgt Z p) (g := inducedSrc Z p))
    _ = Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p) ≫ inducedSrc Z p ≫ p :=
          Category.assoc _ _ _
    _ = _ := by rw [← induced_fst_src, Category.assoc]

/-- Identity-assigning morphism `V₀ ⟶ p^* Z_1` of the induced internal category `p^* Z`. -/
noncomputable abbrev inducedIdMor (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    V₀ ⟶ Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p) :=
  Limits.pullback.lift (p ≫ Z.idMor) (prod.lift (𝟙 V₀) (𝟙 V₀)) (by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc,
        InternalCategory.id_src, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc,
        InternalCategory.id_tgt, Category.comp_id, Category.id_comp])

/-- Composition morphism of the induced internal category `p^* Z`. -/
noncomputable abbrev inducedCompMor (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    Limits.pullback (inducedTgt Z p) (inducedSrc Z p) ⟶
      Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p) :=
  Limits.pullback.lift
    (Z.compGeneralized
      (Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p))
      (Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p))
      (induced_composable Z p))
    (prod.lift
      (Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫ inducedSrc Z p)
      (Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p) ≫ inducedTgt Z p))
    (by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc,
          InternalCategory.compGeneralized_src, induced_fst_src]
      · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc,
          InternalCategory.compGeneralized_tgt, induced_fst_tgt])

private lemma induced_pair_compat (Z : InternalCategory S) {V₀ W : S} (p : V₀ ⟶ Z.obj)
    (a b : W ⟶ Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p))
    (hab : a ≫ inducedTgt Z p = b ≫ inducedSrc Z p) :
    (a ≫ Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)) ≫ Z.tgt =
      (b ≫ Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)) ≫ Z.src := by
  calc
    (a ≫ Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)) ≫ Z.tgt
        = (a ≫ inducedTgt Z p) ≫ p := by rw [Category.assoc, induced_fst_tgt, ← Category.assoc]
    _ = (b ≫ inducedSrc Z p) ≫ p := congrArg (· ≫ p) hab
    _ = _ := by rw [Category.assoc, ← induced_fst_src, ← Category.assoc]

private lemma induced_lift_comp_fst (Z : InternalCategory S) {V₀ W : S} (p : V₀ ⟶ Z.obj)
    (a b : W ⟶ Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p))
    (hab : a ≫ inducedTgt Z p = b ≫ inducedSrc Z p) :
    ((IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift a b hab ≫
        inducedCompMor Z p) ≫ Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) =
      Z.compGeneralized
        (a ≫ Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p))
        (b ≫ Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p))
        (induced_pair_compat Z p a b hab) := by
  rw [Category.assoc, Limits.pullback.lift_fst, Z.comp_compGeneralized]
  exact Z.compGeneralized_congr (by simp) (by simp) _ _

private lemma induced_lift_comp_snd (Z : InternalCategory S) {V₀ W : S} (p : V₀ ⟶ Z.obj)
    (a b : W ⟶ Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p))
    (hab : a ≫ inducedTgt Z p = b ≫ inducedSrc Z p) :
    ((IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift a b hab ≫
        inducedCompMor Z p) ≫ Limits.pullback.snd (prod.lift Z.src Z.tgt) (prod.map p p) =
      prod.lift (a ≫ inducedSrc Z p) (b ≫ inducedTgt Z p) := by
  rw [Category.assoc, Limits.pullback.lift_snd]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, IsPullback.lift_fst_assoc]
  · simp only [Category.assoc, prod.lift_snd, IsPullback.lift_snd_assoc]

/-- The induced (pullback / full-image) internal category `p^* Z` obtained by pulling back the
hom-object of an internal category `Z` along an object morphism `p : V₀ ⟶ Z.obj`. -/
@[simps!, implicit_reducible]
noncomputable def inducedInternalCategory (Z : InternalCategory S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    InternalCategory S where
  obj := V₀
  mor := Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p)
  compDom := Limits.pullback (inducedTgt Z p) (inducedSrc Z p)
  src := inducedSrc Z p
  tgt := inducedTgt Z p
  idMor := inducedIdMor Z p
  fst := Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p)
  snd := Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p)
  isPullback := IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)
  compMor := inducedCompMor Z p
  id_src := by simp [inducedIdMor, inducedSrc]
  id_tgt := by simp [inducedIdMor, inducedTgt]
  comp_src := by simp [inducedCompMor, inducedSrc]
  comp_tgt := by simp [inducedCompMor, inducedTgt]
  id_comp_mor := Limits.pullback.hom_ext
    (by
      rw [induced_lift_comp_fst]
      have hsrc : (inducedSrc Z p ≫ inducedIdMor Z p) ≫
            Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) =
          Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.src ≫ Z.idMor := by
        rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, ← induced_fst_src,
          Category.assoc]
      exact (Z.compGeneralized_congr hsrc (Category.id_comp _) _ _).trans
        (by rw [Z.id_compGeneralized, Category.id_comp]))
    (by
      rw [induced_lift_comp_snd]
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, Category.assoc,
          Limits.pullback.lift_snd_assoc, prod.lift_fst, Category.comp_id, Category.id_comp]
      · rw [prod.lift_snd, Category.id_comp, Category.id_comp])
  comp_id_mor := Limits.pullback.hom_ext
    (by
      rw [induced_lift_comp_fst]
      have htgt : (inducedTgt Z p ≫ inducedIdMor Z p) ≫
            Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) =
          Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.tgt ≫ Z.idMor := by
        rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, ← induced_fst_tgt,
          Category.assoc]
      exact (Z.compGeneralized_congr (Category.id_comp _) htgt _ _).trans
        (by rw [Z.compGeneralized_id, Category.id_comp]))
    (by
      rw [induced_lift_comp_snd]
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.id_comp, Category.id_comp]
      · rw [prod.lift_snd, Category.assoc, Category.assoc,
          Limits.pullback.lift_snd_assoc, prod.lift_snd, Category.comp_id, Category.id_comp])
  assoc_mor := fun {W} a b c hab hbc ↦ Limits.pullback.hom_ext
    (by
      exact (induced_lift_comp_fst Z p _ c _).trans <|
        (Z.compGeneralized_congr (induced_lift_comp_fst Z p a b hab) rfl _ _).trans <|
        (Z.compGeneralized_assoc _ _ _ (induced_pair_compat Z p a b hab)
          (induced_pair_compat Z p b c hbc)).trans <|
        (Z.compGeneralized_congr rfl (induced_lift_comp_fst Z p b c hbc).symm _ _).trans <|
        (induced_lift_comp_fst Z p a _ _).symm)
    (by
      have hl := induced_lift_comp_snd Z p
        ((IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift a b hab ≫
          inducedCompMor Z p) c
        (by rw [Category.assoc, (by simp [inducedCompMor, inducedTgt] :
            inducedCompMor Z p ≫ inducedTgt Z p =
              Limits.pullback.snd (inducedTgt Z p) (inducedSrc Z p) ≫ inducedTgt Z p),
          ← Category.assoc, IsPullback.lift_snd, hbc])
      have hr := induced_lift_comp_snd Z p a
        ((IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift b c hbc ≫
          inducedCompMor Z p)
        (by
          have hc : inducedCompMor Z p ≫ inducedSrc Z p =
              Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫ inducedSrc Z p := by
            simp [inducedCompMor, inducedSrc]
          have hf := (IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift_fst b c hbc
          calc
            a ≫ inducedTgt Z p = b ≫ inducedSrc Z p := hab
            _ = ((IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift b c hbc ≫
                  Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p)) ≫ inducedSrc Z p :=
                congrArg (· ≫ inducedSrc Z p) hf.symm
            _ = (IsPullback.of_hasPullback (inducedTgt Z p) (inducedSrc Z p)).lift b c hbc ≫
                  Limits.pullback.fst (inducedTgt Z p) (inducedSrc Z p) ≫ inducedSrc Z p :=
                Category.assoc _ _ _
            _ = _ := by rw [← hc, Category.assoc])
      rw [hl, hr]
      apply prod.hom_ext
      · rw [prod.lift_fst, prod.lift_fst]
        have hf := congrArg (· ≫ prod.fst) (induced_lift_comp_snd Z p a b hab)
        simpa only [inducedSrc, Category.assoc, prod.lift_fst] using hf
      · rw [prod.lift_snd, prod.lift_snd]
        have hs := congrArg (· ≫ prod.snd) (induced_lift_comp_snd Z p b c hbc)
        simpa only [inducedTgt, Category.assoc, prod.lift_snd] using hs.symm)

/-- The canonical projection internal functor `inducedInternalCategory Z p ⟶ Z`. -/
@[simps!, implicit_reducible]
noncomputable def inducedInternalCategoryProj (Z : InternalCategory S) {V₀ : S}
    (p : V₀ ⟶ Z.obj) : inducedInternalCategory Z p ⟶ Z where
  obj := p
  map := Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p)
  map_src := induced_fst_src Z p
  map_tgt := induced_fst_tgt Z p
  idMor_map := Limits.pullback.lift_fst _ _ _
  compMor_map := Limits.pullback.lift_fst _ _ _

/-- The canonical projection `inducedInternalCategoryProj Z p : p^* Z ⟶ Z` is internally fully
faithful (by definition of `p^* Z` as a pullback square). -/
theorem isInternallyFullyFaithful_inducedInternalCategoryProj (Z : InternalCategory S)
    {V₀ : S} (p : V₀ ⟶ Z.obj) :
    IsInternallyFullyFaithful (inducedInternalCategoryProj Z p) := by
  have hpb := IsPullback.of_hasPullback (prod.lift Z.src Z.tgt) (prod.map p p)
  have hsnd : prod.lift (inducedInternalCategory Z p).src (inducedInternalCategory Z p).tgt =
      Limits.pullback.snd (prod.lift Z.src Z.tgt) (prod.map p p) :=
    prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _)
  rw [isInternallyFullyFaithful_iff, hsnd]
  exact hpb

/-- Whenever `p : V₀ ⟶ Z.obj` belongs to `T`, the projection `inducedInternalCategoryProj Z p`
lies in `internalCoverPullback T`. -/
theorem inducedInternalCategoryProj_mem_internalCoverPullback (T : MorphismProperty S)
    (Z : InternalCategory S) {V₀ : S} {p : V₀ ⟶ Z.obj} (hp : T p) :
    internalCoverPullback T (inducedInternalCategoryProj Z p) :=
  ⟨isInternallyFullyFaithful_inducedInternalCategoryProj Z p, hp⟩

/-- Composition law for conjugated internal arrows: `(f1 ; f2 ; f3) ; (f4 ; f5 ; f6) =
f1 ; (f2 ; f5) ; f6` whenever the middle pair `f3 ; f4` cancels to the identity at `tgt f2`. -/
private lemma compGeneralized_conj_comp {S : Type u} [Category.{v} S]
    {Z : InternalCategory S} {W : S}
    (f1 f2 f3 f4 f5 f6 : W ⟶ Z.mor)
    (h12 : f1 ≫ Z.tgt = f2 ≫ Z.src) (h23 : f2 ≫ Z.tgt = f3 ≫ Z.src)
    (h34 : f3 ≫ Z.tgt = f4 ≫ Z.src) (h45 : f4 ≫ Z.tgt = f5 ≫ Z.src)
    (h56 : f5 ≫ Z.tgt = f6 ≫ Z.src) (h25 : f2 ≫ Z.tgt = f5 ≫ Z.src)
    (hmid : Z.compGeneralized f3 f4 h34 = f2 ≫ Z.tgt ≫ Z.idMor) :
    Z.compGeneralized
      (Z.compGeneralized (Z.compGeneralized f1 f2 h12) f3 (by rw [Z.compGeneralized_tgt, h23]))
      (Z.compGeneralized (Z.compGeneralized f4 f5 h45) f6 (by rw [Z.compGeneralized_tgt, h56]))
      (by rw [Z.compGeneralized_tgt, Z.compGeneralized_src, Z.compGeneralized_src, h34]) =
    Z.compGeneralized
      (Z.compGeneralized f1 (Z.compGeneralized f2 f5 h25) (by rw [Z.compGeneralized_src, h12]))
      f6 (by rw [Z.compGeneralized_tgt, Z.compGeneralized_tgt, h56]) := by
  have h12_3 : Z.compGeneralized f1 f2 h12 ≫ Z.tgt = f3 ≫ Z.src := by
    rw [Z.compGeneralized_tgt, h23]
  have h45_6 : Z.compGeneralized f4 f5 h45 ≫ Z.tgt = f6 ≫ Z.src := by
    rw [Z.compGeneralized_tgt, h56]
  have h3_45 : f3 ≫ Z.tgt = Z.compGeneralized f4 f5 h45 ≫ Z.src := by
    rw [Z.compGeneralized_src, h34]
  have h123_45 : Z.compGeneralized (Z.compGeneralized f1 f2 h12) f3 h12_3 ≫ Z.tgt =
      Z.compGeneralized f4 f5 h45 ≫ Z.src := by
    rw [Z.compGeneralized_tgt, h3_45]
  have h34_5 : Z.compGeneralized f3 f4 h34 ≫ Z.tgt = f5 ≫ Z.src := by
    rw [Z.compGeneralized_tgt, h45]
  have h2_34 : f2 ≫ Z.tgt = Z.compGeneralized f3 f4 h34 ≫ Z.src := by
    rw [Z.compGeneralized_src, h23]
  have h12_34 : Z.compGeneralized f1 f2 h12 ≫ Z.tgt =
      Z.compGeneralized f3 f4 h34 ≫ Z.src := by
    rw [Z.compGeneralized_tgt, h2_34]
  have h1_234 : f1 ≫ Z.tgt = Z.compGeneralized f2 (Z.compGeneralized f3 f4 h34) h2_34 ≫ Z.src := by
    rw [Z.compGeneralized_src, h12]
  have h12_5 : Z.compGeneralized f1 f2 h12 ≫ Z.tgt = f5 ≫ Z.src := by
    rw [Z.compGeneralized_tgt, h25]
  have hcancel : Z.compGeneralized f2 (Z.compGeneralized f3 f4 h34) h2_34 = f2 :=
    (Z.compGeneralized_congr rfl hmid _ _).trans (Z.compGeneralized_id f2)
  have hstep1 :
      Z.compGeneralized
        (Z.compGeneralized (Z.compGeneralized f1 f2 h12) f3 h12_3)
        (Z.compGeneralized (Z.compGeneralized f4 f5 h45) f6 h45_6)
        (by rw [Z.compGeneralized_tgt, Z.compGeneralized_src, Z.compGeneralized_src, h34]) =
      Z.compGeneralized
        (Z.compGeneralized
          (Z.compGeneralized (Z.compGeneralized f1 f2 h12) f3 h12_3)
          (Z.compGeneralized f4 f5 h45) h123_45)
        f6 (by rw [Z.compGeneralized_tgt, h45_6]) :=
    (Z.compGeneralized_assoc _ _ f6 h123_45 h45_6).symm
  have hstep2 :
      Z.compGeneralized
        (Z.compGeneralized (Z.compGeneralized f1 f2 h12) f3 h12_3)
        (Z.compGeneralized f4 f5 h45) h123_45 =
      Z.compGeneralized
        (Z.compGeneralized f1 f2 h12)
        (Z.compGeneralized f3 (Z.compGeneralized f4 f5 h45) h3_45)
        (by rw [Z.compGeneralized_tgt, Z.compGeneralized_src, h23]) :=
    Z.compGeneralized_assoc _ f3 _ h12_3 h3_45
  have hstep3 :
      Z.compGeneralized f3 (Z.compGeneralized f4 f5 h45) h3_45 =
        Z.compGeneralized (Z.compGeneralized f3 f4 h34) f5 h34_5 :=
    (Z.compGeneralized_assoc f3 f4 f5 h34 h45).symm
  have hstep4 :
      Z.compGeneralized
        (Z.compGeneralized f1 f2 h12)
        (Z.compGeneralized (Z.compGeneralized f3 f4 h34) f5 h34_5)
        (by rw [Z.compGeneralized_tgt, Z.compGeneralized_src, Z.compGeneralized_src, h23]) =
      Z.compGeneralized
        (Z.compGeneralized (Z.compGeneralized f1 f2 h12) (Z.compGeneralized f3 f4 h34) h12_34)
        f5 (by rw [Z.compGeneralized_tgt, h34_5]) :=
    (Z.compGeneralized_assoc _ _ f5 h12_34 h34_5).symm
  have hstep5 :
      Z.compGeneralized (Z.compGeneralized f1 f2 h12) (Z.compGeneralized f3 f4 h34) h12_34 =
        Z.compGeneralized f1 f2 h12 :=
    (Z.compGeneralized_assoc f1 f2 _ h12 h2_34).trans
      (Z.compGeneralized_congr rfl hcancel h1_234 h12)
  have hstep6 :
      Z.compGeneralized (Z.compGeneralized f1 f2 h12) f5 h12_5 =
        Z.compGeneralized f1 (Z.compGeneralized f2 f5 h25)
          (by rw [Z.compGeneralized_src, h12]) :=
    Z.compGeneralized_assoc f1 f2 f5 h12 h25
  have hall :
      Z.compGeneralized
        (Z.compGeneralized (Z.compGeneralized f1 f2 h12) f3 h12_3)
        (Z.compGeneralized f4 f5 h45) h123_45 =
      Z.compGeneralized f1 (Z.compGeneralized f2 f5 h25)
        (by rw [Z.compGeneralized_src, h12]) :=
    hstep2.trans <|
      (Z.compGeneralized_congr rfl hstep3 _ _).trans <|
        hstep4.trans <| (Z.compGeneralized_congr hstep5 rfl _ h12_5).trans hstep6
  exact hstep1.trans (Z.compGeneralized_congr hall rfl _ _)

/-- Helper reducing `s ≫ w ≅ inducedInternalCategoryProj Z p` to an internal isomorphism
witness `(u : V₀ ⟶ U.obj, α, β : V₀ ⟶ Z.mor)` when `w : U ⟶ Z` is internally fully faithful. -/
private theorem exists_split_inducedInternalCategory
    {U Z : InternalCategory S} {w : U ⟶ Z} (hw : IsInternallyFullyFaithfulCone w)
    {V₀ : S} (p : V₀ ⟶ Z.obj) (u : V₀ ⟶ U.obj) (α β : V₀ ⟶ Z.mor)
    (hαs : α ≫ Z.src = u ≫ w.obj) (hαt : α ≫ Z.tgt = p)
    (hβs : β ≫ Z.src = p) (hβt : β ≫ Z.tgt = u ≫ w.obj)
    (hαβ : Z.compGeneralized α β (hαt.trans hβs.symm) = u ≫ w.obj ≫ Z.idMor)
    (hβα : Z.compGeneralized β α (hβt.trans hαs.symm) = p ≫ Z.idMor) :
    ∃ s : inducedInternalCategory Z p ⟶ U,
      Nonempty (s ≫ w ≅ inducedInternalCategoryProj Z p) := by
  let V := inducedInternalCategory Z p
  let q : V ⟶ Z := inducedInternalCategoryProj Z p
  have h1 : (V.src ≫ α) ≫ Z.tgt = q.map ≫ Z.src :=
    (Category.assoc _ _ _).trans <|
      (congrArg (V.src ≫ ·) hαt).trans q.map_src.symm
  have h2 : Z.compGeneralized (V.src ≫ α) q.map h1 ≫ Z.tgt = (V.tgt ≫ β) ≫ Z.src :=
    (Z.compGeneralized_tgt _ _ _).trans <|
      q.map_tgt.trans <| (congrArg (V.tgt ≫ ·) hβs.symm).trans (Category.assoc _ _ _).symm
  let conj : V.mor ⟶ Z.mor :=
    Z.compGeneralized (Z.compGeneralized (V.src ≫ α) q.map h1) (V.tgt ≫ β) h2
  have hcs : conj ≫ Z.src = (V.src ≫ u) ≫ w.obj :=
    (Z.compGeneralized_src _ _ _).trans <|
      (Z.compGeneralized_src _ _ _).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (V.src ≫ ·) hαs).trans (Category.assoc _ _ _).symm
  have hct : conj ≫ Z.tgt = (V.tgt ≫ u) ≫ w.obj :=
    (Z.compGeneralized_tgt _ _ _).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (V.tgt ≫ ·) hβt).trans (Category.assoc _ _ _).symm
  let smap : V.mor ⟶ U.mor := hw.lift (V.src ≫ u) (V.tgt ≫ u) conj hcs hct
  have hs_src : smap ≫ U.src = V.src ≫ u := hw.lift_src _ _ _ hcs hct
  have hs_tgt : smap ≫ U.tgt = V.tgt ≫ u := hw.lift_tgt _ _ _ hcs hct
  have hs_map : smap ≫ w.map = conj := hw.lift_map _ _ _ hcs hct
  have hcomp_id : ∀ {W : S} (k : W ⟶ V₀),
      Z.compGeneralized (k ≫ β) (k ≫ α)
        ((Category.assoc k β Z.tgt).trans <| (congrArg (k ≫ ·) (hβt.trans hαs.symm)).trans
          (Category.assoc k α Z.src).symm) = k ≫ p ≫ Z.idMor := fun k ↦
    (Z.comp_compGeneralized k β α _).symm.trans (congrArg (k ≫ ·) hβα)
  have hid_src_eq : V.idMor ≫ V.src ≫ α = α :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ α) V.id_src).trans (Category.id_comp α)
  have hid_tgt_eq : V.idMor ≫ V.tgt ≫ β = β :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ β) V.id_tgt).trans (Category.id_comp β)
  have h_id_conj : V.idMor ≫ conj = (u ≫ U.idMor) ≫ w.map := by
    have hp_id : α ≫ Z.tgt = (p ≫ Z.idMor) ≫ Z.src := by
      rw [hαt, Category.assoc, Z.id_src, Category.comp_id]
    have hcomp_inner :
        V.idMor ≫ Z.compGeneralized (V.src ≫ α) q.map h1 =
          Z.compGeneralized α (p ≫ Z.idMor) hp_id :=
      (Z.comp_compGeneralized V.idMor (V.src ≫ α) q.map h1).trans <|
        Z.compGeneralized_congr hid_src_eq q.idMor_map _ hp_id
    have hcomp : V.idMor ≫ conj =
        Z.compGeneralized (Z.compGeneralized α (p ≫ Z.idMor) hp_id) β
          (by rw [Z.compGeneralized_tgt, Category.assoc, Z.id_tgt, Category.comp_id, hβs]) :=
      (Z.comp_compGeneralized V.idMor _ (V.tgt ≫ β) h2).trans <|
        Z.compGeneralized_congr hcomp_inner hid_tgt_eq _ _
    have hid : Z.compGeneralized α (p ≫ Z.idMor) hp_id = α :=
      (Z.compGeneralized_congr rfl ((congrArg (· ≫ Z.idMor) hαt.symm).trans
        (Category.assoc _ _ _)) _ _).trans (Z.compGeneralized_id α)
    exact hcomp.trans <| (Z.compGeneralized_congr hid rfl _ _).trans <|
      hαβ.trans <| (congrArg (u ≫ ·) w.idMor_map.symm).trans (Category.assoc _ _ _).symm
  have hqcomp : (V.fst ≫ q.map) ≫ Z.tgt = (V.snd ≫ q.map) ≫ Z.src :=
    (Category.assoc _ _ _).trans <| (congrArg (V.fst ≫ ·) q.map_tgt).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ p) V.isPullback.w).trans <|
          (Category.assoc _ _ _).trans <|
            (congrArg (V.snd ≫ ·) q.map_src.symm).trans (Category.assoc _ _ _).symm
  have hmid_compat :
      (V.fst ≫ V.tgt ≫ β) ≫ Z.tgt = (V.snd ≫ V.src ≫ α) ≫ Z.src :=
    (Category.assoc _ _ _).trans <| (congrArg (V.fst ≫ ·) (Category.assoc _ _ _)).trans <|
      (congrArg (fun x ↦ V.fst ≫ V.tgt ≫ x) hβt).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ u ≫ w.obj) V.isPullback.w).trans <|
            (Category.assoc _ _ _).trans <|
              (congrArg (fun x ↦ V.snd ≫ V.src ≫ x) hαs.symm).trans <|
                (congrArg (V.snd ≫ ·) (Category.assoc _ _ _).symm).trans
                  (Category.assoc _ _ _).symm
  have hmid :
      Z.compGeneralized (V.fst ≫ V.tgt ≫ β) (V.snd ≫ V.src ≫ α) hmid_compat =
        (V.fst ≫ q.map) ≫ Z.tgt ≫ Z.idMor := by
    have hswap1 : V.fst ≫ V.tgt ≫ β = (V.fst ≫ V.tgt) ≫ β := (Category.assoc _ _ _).symm
    have hswap2 : V.snd ≫ V.src ≫ α = (V.fst ≫ V.tgt) ≫ α :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ α) V.isPullback.w.symm)
    have hba : ((V.fst ≫ V.tgt) ≫ β) ≫ Z.tgt = ((V.fst ≫ V.tgt) ≫ α) ≫ Z.src :=
      (Category.assoc _ _ _).trans <|
        (congrArg ((V.fst ≫ V.tgt) ≫ ·) (hβt.trans hαs.symm)).trans (Category.assoc _ _ _).symm
    refine (Z.compGeneralized_congr hswap1 hswap2 hmid_compat hba).trans ?_
    refine (hcomp_id (V.fst ≫ V.tgt)).trans ?_
    exact (Category.assoc _ _ _).trans <|
      (congrArg (V.fst ≫ ·) (Category.assoc _ _ _).symm).trans <|
        (congrArg (fun x ↦ V.fst ≫ x ≫ Z.idMor) q.map_tgt.symm).trans <|
          (congrArg (V.fst ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  have h_conj_compat : (V.fst ≫ conj) ≫ Z.tgt = (V.snd ≫ conj) ≫ Z.src :=
    (Category.assoc _ _ _).trans <| (congrArg (V.fst ≫ ·) hct).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ w.obj) (Category.assoc _ _ _).symm).trans <|
          (congrArg (fun x ↦ (x ≫ u) ≫ w.obj) V.isPullback.w).trans <|
            (congrArg (· ≫ w.obj) (Category.assoc _ _ _)).trans <|
              (Category.assoc _ _ _).trans <|
                (congrArg (V.snd ≫ ·) hcs.symm).trans (Category.assoc _ _ _).symm
  have h_comp_conj :
      V.compMor ≫ conj =
        Z.compGeneralized (V.fst ≫ conj) (V.snd ≫ conj) h_conj_compat := by
    have h1_fst : (V.fst ≫ V.src ≫ α) ≫ Z.tgt = (V.fst ≫ q.map) ≫ Z.src :=
      (Category.assoc _ _ _).trans <| (congrArg (V.fst ≫ ·) h1).trans (Category.assoc _ _ _).symm
    have h2_snd : (V.snd ≫ q.map) ≫ Z.tgt = (V.snd ≫ V.tgt ≫ β) ≫ Z.src :=
      (Category.assoc _ _ _).trans <| (congrArg (V.snd ≫ ·) (q.map_tgt.trans <|
        (congrArg (V.tgt ≫ ·) hβs.symm).trans (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _).symm
    have hL1 : (V.fst ≫ V.src ≫ α) ≫ Z.tgt =
        Z.compGeneralized (V.fst ≫ q.map) (V.snd ≫ q.map) hqcomp ≫ Z.src :=
      h1_fst.trans (Z.compGeneralized_src _ _ hqcomp).symm
    have hL2 :
        Z.compGeneralized (V.fst ≫ V.src ≫ α)
            (Z.compGeneralized (V.fst ≫ q.map) (V.snd ≫ q.map) hqcomp) hL1 ≫ Z.tgt =
          (V.snd ≫ V.tgt ≫ β) ≫ Z.src :=
      (Z.compGeneralized_tgt _ _ _).trans <| (Z.compGeneralized_tgt _ _ _).trans h2_snd
    have hL_inner :
        V.compMor ≫ Z.compGeneralized (V.src ≫ α) q.map h1 =
          Z.compGeneralized (V.fst ≫ V.src ≫ α)
            (Z.compGeneralized (V.fst ≫ q.map) (V.snd ≫ q.map) hqcomp) hL1 :=
      (Z.comp_compGeneralized V.compMor (V.src ≫ α) q.map h1).trans <|
        Z.compGeneralized_congr
          ((Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ α) V.comp_src).trans (Category.assoc _ _ _))
          q.compMor_map _ hL1
    have hL : V.compMor ≫ conj =
        Z.compGeneralized
          (Z.compGeneralized (V.fst ≫ V.src ≫ α)
            (Z.compGeneralized (V.fst ≫ q.map) (V.snd ≫ q.map) hqcomp) hL1)
          (V.snd ≫ V.tgt ≫ β) hL2 :=
      (Z.comp_compGeneralized V.compMor _ (V.tgt ≫ β) h2).trans <|
        Z.compGeneralized_congr hL_inner
          ((Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ β) V.comp_tgt).trans (Category.assoc _ _ _)) _ hL2
    have h2_fst : (V.fst ≫ q.map) ≫ Z.tgt = (V.fst ≫ V.tgt ≫ β) ≫ Z.src :=
      (Category.assoc _ _ _).trans <| (congrArg (V.fst ≫ ·) (q.map_tgt.trans <|
        (congrArg (V.tgt ≫ ·) hβs.symm).trans (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _).symm
    have h1_snd : (V.snd ≫ V.src ≫ α) ≫ Z.tgt = (V.snd ≫ q.map) ≫ Z.src :=
      (Category.assoc _ _ _).trans <| (congrArg (V.snd ≫ ·) h1).trans (Category.assoc _ _ _).symm
    have hF : V.fst ≫ conj =
        Z.compGeneralized
          (Z.compGeneralized (V.fst ≫ V.src ≫ α) (V.fst ≫ q.map) h1_fst)
          (V.fst ≫ V.tgt ≫ β) (by rw [Z.compGeneralized_tgt]; exact h2_fst) :=
      (Z.comp_compGeneralized V.fst _ (V.tgt ≫ β) h2).trans <|
        Z.compGeneralized_congr (Z.comp_compGeneralized V.fst (V.src ≫ α) q.map h1) rfl _ _
    have hG : V.snd ≫ conj =
        Z.compGeneralized
          (Z.compGeneralized (V.snd ≫ V.src ≫ α) (V.snd ≫ q.map) h1_snd)
          (V.snd ≫ V.tgt ≫ β) (by rw [Z.compGeneralized_tgt]; exact h2_snd) :=
      (Z.comp_compGeneralized V.snd _ (V.tgt ≫ β) h2).trans <|
        Z.compGeneralized_congr (Z.comp_compGeneralized V.snd (V.src ≫ α) q.map h1) rfl _ _
    exact hL.trans <| (compGeneralized_conj_comp
      (V.fst ≫ V.src ≫ α) (V.fst ≫ q.map) (V.fst ≫ V.tgt ≫ β)
      (V.snd ≫ V.src ≫ α) (V.snd ≫ q.map) (V.snd ≫ V.tgt ≫ β)
      h1_fst h2_fst hmid_compat h1_snd h2_snd hqcomp hmid).symm.trans <|
        Z.compGeneralized_congr hF.symm hG.symm _ _
  let s : V ⟶ U :=
    { obj := u
      map := smap
      map_src := hs_src
      map_tgt := hs_tgt
      idMor_map := hw.hom_ext
        ((Category.assoc _ _ _).trans <| (congrArg (V.idMor ≫ ·) hs_src).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ u) V.id_src).trans <|
            (Category.id_comp u).trans <| (Category.comp_id u).symm.trans <|
              (congrArg (u ≫ ·) U.id_src.symm).trans (Category.assoc _ _ _).symm)
        ((Category.assoc _ _ _).trans <| (congrArg (V.idMor ≫ ·) hs_tgt).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ u) V.id_tgt).trans <|
            (Category.id_comp u).trans <| (Category.comp_id u).symm.trans <|
              (congrArg (u ≫ ·) U.id_tgt.symm).trans (Category.assoc _ _ _).symm)
        ((Category.assoc _ _ _).trans <| (congrArg (V.idMor ≫ ·) hs_map).trans h_id_conj)
      compMor_map := hw.hom_ext
        ((Category.assoc _ _ _).trans <| (congrArg (V.compMor ≫ ·) hs_src).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ u) V.comp_src).trans <|
            (Category.assoc _ _ _).trans <| (congrArg (V.fst ≫ ·) hs_src.symm).trans <|
              (Category.assoc _ _ _).symm.trans (U.compGeneralized_src _ _ _).symm)
        ((Category.assoc _ _ _).trans <| (congrArg (V.compMor ≫ ·) hs_tgt).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ u) V.comp_tgt).trans <|
            (Category.assoc _ _ _).trans <| (congrArg (V.snd ≫ ·) hs_tgt.symm).trans <|
              (Category.assoc _ _ _).symm.trans (U.compGeneralized_tgt _ _ _).symm)
        ((Category.assoc _ _ _).trans <| (congrArg (V.compMor ≫ ·) hs_map).trans <|
          h_comp_conj.trans <|
            (Z.compGeneralized_congr
              ((congrArg (V.fst ≫ ·) hs_map.symm).trans (Category.assoc _ _ _).symm)
              ((congrArg (V.snd ≫ ·) hs_map.symm).trans (Category.assoc _ _ _).symm) _ _).trans
              (w.compGeneralized_map _ _ _).symm) }
  let η : s ≫ w ⟶ q :=
    { app := α
      app_src := hαs
      app_tgt := hαt
      naturality := by
        have hdrop : Z.compGeneralized (V.tgt ≫ β) (V.tgt ≫ α)
            ((Category.assoc _ _ _).trans <|
              (congrArg (V.tgt ≫ ·) (hβt.trans hαs.symm)).trans (Category.assoc _ _ _).symm) =
            Z.compGeneralized (V.src ≫ α) q.map h1 ≫ Z.tgt ≫ Z.idMor :=
          (hcomp_id V.tgt).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ Z.idMor) q.map_tgt.symm).trans <|
                (congrArg (· ≫ Z.idMor) (Z.compGeneralized_tgt (V.src ≫ α) q.map h1).symm).trans
                  (Category.assoc _ _ _)
        exact (Z.compGeneralized_congr hs_map rfl _ _).trans <|
          (Z.compGeneralized_assoc _ _ _ _ _).trans <|
          (Z.compGeneralized_congr rfl hdrop _ _).trans (Z.compGeneralized_id _) }
  let ηInv : q ⟶ s ≫ w :=
    { app := β
      app_src := hβs
      app_tgt := hβt
      naturality := by
        have hba_src : (V.src ≫ β) ≫ Z.tgt = (V.src ≫ α) ≫ Z.src :=
          (Category.assoc _ _ _).trans <|
            (congrArg (V.src ≫ ·) (hβt.trans hαs.symm)).trans (Category.assoc _ _ _).symm
        have hqβ : q.map ≫ Z.tgt = (V.tgt ≫ β) ≫ Z.src :=
          q.map_tgt.trans <| (congrArg (V.tgt ≫ ·) hβs.symm).trans (Category.assoc _ _ _).symm
        have hhead : Z.compGeneralized (V.src ≫ β) (V.src ≫ α) hba_src =
            q.map ≫ Z.src ≫ Z.idMor :=
          (hcomp_id V.src).trans <| (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ Z.idMor) q.map_src.symm).trans (Category.assoc _ _ _)
        have hq_id_src : (q.map ≫ Z.src ≫ Z.idMor) ≫ Z.tgt = q.map ≫ Z.src := by
          rw [Category.assoc, Category.assoc, Z.id_tgt, Category.comp_id]
        have hba_q : Z.compGeneralized (V.src ≫ β) (V.src ≫ α) hba_src ≫ Z.tgt = q.map ≫ Z.src :=
          (Z.compGeneralized_tgt _ _ hba_src).trans h1
        have hba_inner : (V.src ≫ β) ≫ Z.tgt =
            Z.compGeneralized (V.src ≫ α) q.map h1 ≫ Z.src :=
          hba_src.trans (Z.compGeneralized_src _ _ h1).symm
        have hstep1 := Z.compGeneralized_congr (Z.id_compGeneralized q.map).symm rfl hqβ
          ((Z.compGeneralized_tgt _ q.map hq_id_src).trans hqβ)
        have hstep2 := Z.compGeneralized_congr
          (Z.compGeneralized_congr hhead.symm rfl hq_id_src hba_q) rfl
          ((Z.compGeneralized_tgt _ q.map hq_id_src).trans hqβ)
          ((Z.compGeneralized_tgt _ q.map hba_q).trans hqβ)
        have hstep3 := Z.compGeneralized_congr
          (Z.compGeneralized_assoc (V.src ≫ β) (V.src ≫ α) q.map hba_src h1) rfl
          ((Z.compGeneralized_tgt _ q.map hba_q).trans hqβ)
          ((Z.compGeneralized_tgt _ _ hba_inner).trans h2)
        have hstep4 := Z.compGeneralized_assoc (V.src ≫ β)
          (Z.compGeneralized (V.src ≫ α) q.map h1) (V.tgt ≫ β) hba_inner h2
        have hstep5 := Z.compGeneralized_congr rfl hs_map.symm
          (hba_inner.trans (Z.compGeneralized_src _ _ h2).symm)
          ((Category.assoc _ _ _).trans <| (congrArg (V.src ≫ ·) hβt).trans (s ≫ w).map_src.symm)
        exact hstep1.trans <| hstep2.trans <| hstep3.trans <| hstep4.trans hstep5 }
  exact ⟨s, ⟨{
    hom := η
    inv := ηInv
    hom_inv_id := InternalNatTrans.ext (hαβ.trans (Category.assoc u w.obj Z.idMor).symm)
    inv_hom_id := InternalNatTrans.ext hβα }⟩⟩

/-- Inversion morphism for `inducedInternalGroupoid Z p`. -/
noncomputable abbrev inducedInvMor (Z : InternalGroupoid S) {V₀ : S} (p : V₀ ⟶ Z.obj) :
    Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p) ⟶
      Limits.pullback (prod.lift Z.src Z.tgt) (prod.map p p) :=
  Limits.pullback.lift
    (Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.invMor)
    (prod.lift (inducedTgt Z.toInternalCategory p) (inducedSrc Z.toInternalCategory p))
    (by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc,
          Z.inv_src, induced_fst_tgt]
      · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc,
          Z.inv_tgt, induced_fst_src])

/-- The induced (pullback / full-image) internal groupoid `p^* Z` obtained by pulling back an
internal groupoid `Z` along an object morphism `p : V₀ ⟶ Z.obj`. -/
@[simps!, implicit_reducible]
noncomputable def inducedInternalGroupoid (Z : InternalGroupoid S) {V₀ : S}
    (p : V₀ ⟶ Z.obj) : InternalGroupoid S where
  toInternalCategory := inducedInternalCategory Z.toInternalCategory p
  invMor := inducedInvMor Z p
  inv_src := by simp [inducedInvMor, inducedSrc, inducedTgt]
  inv_tgt := by simp [inducedInvMor, inducedSrc, inducedTgt]
  inv_comp_mor := Limits.pullback.hom_ext
    (by
      change ((IsPullback.of_hasPullback _ _).lift _ _ _ ≫
          inducedCompMor Z.toInternalCategory p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) = _
      rw [induced_lift_comp_fst]
      have hfst : inducedInvMor Z p ≫
            Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) =
          Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.invMor :=
        Limits.pullback.lift_fst _ _ _
      refine (Z.compGeneralized_congr hfst (Category.id_comp _) _ _).trans <|
        (Z.inv_compGeneralized _).trans ?_
      change Limits.pullback.fst _ _ ≫ Z.tgt ≫ Z.idMor =
        (inducedTgt Z.toInternalCategory p ≫ inducedIdMor Z.toInternalCategory p) ≫
          Limits.pullback.fst _ _
      rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        induced_fst_tgt Z.toInternalCategory p, Category.assoc])
    (by
      have hi_src : inducedInvMor Z p ≫ inducedSrc Z.toInternalCategory p =
          inducedTgt Z.toInternalCategory p := by simp [inducedInvMor, inducedSrc, inducedTgt]
      have hi_tgt : inducedInvMor Z p ≫ inducedTgt Z.toInternalCategory p =
          inducedSrc Z.toInternalCategory p := by simp [inducedInvMor, inducedSrc, inducedTgt]
      refine (induced_lift_comp_snd Z.toInternalCategory p (inducedInvMor Z p) (𝟙 _)
        (hi_tgt.trans (Category.id_comp _).symm)).trans (prod.hom_ext ?_ ?_)
      · simp [hi_src, inducedIdMor, inducedSrc]
      · simp [inducedIdMor, inducedTgt])
  comp_inv_mor := Limits.pullback.hom_ext
    (by
      change ((IsPullback.of_hasPullback _ _).lift _ _ _ ≫
          inducedCompMor Z.toInternalCategory p) ≫
        Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) = _
      rw [induced_lift_comp_fst]
      have hsnd : inducedInvMor Z p ≫
            Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) =
          Limits.pullback.fst (prod.lift Z.src Z.tgt) (prod.map p p) ≫ Z.invMor :=
        Limits.pullback.lift_fst _ _ _
      refine (Z.compGeneralized_congr (Category.id_comp _) hsnd _ _).trans <|
        (Z.compGeneralized_inv _).trans ?_
      change Limits.pullback.fst _ _ ≫ Z.src ≫ Z.idMor =
        (inducedSrc Z.toInternalCategory p ≫ inducedIdMor Z.toInternalCategory p) ≫
          Limits.pullback.fst _ _
      rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        induced_fst_src Z.toInternalCategory p, Category.assoc])
    (by
      have hi_src : inducedInvMor Z p ≫ inducedSrc Z.toInternalCategory p =
          inducedTgt Z.toInternalCategory p := by simp [inducedInvMor, inducedSrc, inducedTgt]
      have hi_tgt : inducedInvMor Z p ≫ inducedTgt Z.toInternalCategory p =
          inducedSrc Z.toInternalCategory p := by simp [inducedInvMor, inducedSrc, inducedTgt]
      refine (induced_lift_comp_snd Z.toInternalCategory p (𝟙 _) (inducedInvMor Z p)
        ((Category.id_comp _).trans hi_src.symm)).trans (prod.hom_ext ?_ ?_)
      · simp [inducedIdMor, inducedSrc]
      · simp [hi_tgt, inducedIdMor, inducedTgt])

/-- The canonical projection functor `inducedInternalGroupoid Z p ⟶ Z`. -/
noncomputable def inducedInternalGroupoidProj (Z : InternalGroupoid S) {V₀ : S}
    (p : V₀ ⟶ Z.obj) : inducedInternalGroupoid Z p ⟶ Z :=
  inducedInternalCategoryProj Z.toInternalCategory p

/-- Whenever `p : V₀ ⟶ Z.obj` belongs to `T`, `inducedInternalGroupoidProj Z p` lies in
`internalGroupoidCoverPullback T`. -/
theorem inducedInternalGroupoidProj_mem_internalGroupoidCoverPullback
    (T : MorphismProperty S) (Z : InternalGroupoid S) {V₀ : S} {p : V₀ ⟶ Z.obj} (hp : T p) :
    internalGroupoidCoverPullback T (inducedInternalGroupoidProj Z p) :=
  ⟨isInternallyFullyFaithful_inducedInternalCategoryProj Z.toInternalCategory p, hp⟩

end InducedInternal

/-! ### 2. Bunge–Paré Weak Equivalences: `InternalGroupoid S` -/

section BungePareGroupoid

universe v u

variable {S : Type u} [Category.{v} S] [HasPullbacks S] [HasBinaryProducts S]

/-- For an internal groupoid functor `w : U ⟶ Z`, the Bunge–Paré iso-comma projection
`U₀ ×_{Z₀} Z₁ ⟶ Z₀` mapping `(u, α : w₀(u) → z)` to `z = tgt(α)`. -/
noncomputable def isoCommaProjGroupoid {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    Limits.pullback w.obj Z.src ⟶ Z.obj :=
  Limits.pullback.snd w.obj Z.src ≫ Z.tgt

/-- An internal functor `w : U ⟶ Z` in `InternalGroupoid S` is a *Bunge–Paré weak equivalence*
relative to `T : MorphismProperty S` if `w` is internally fully faithful and its iso-comma
projection `isoCommaProjGroupoid w : U₀ ×_{Z₀} Z₁ ⟶ Z₀` is `T`-locally split (i.e., admits a
refinement `r : V₀ ⟶ U₀ ×_{Z₀} Z₁` with `r ≫ isoCommaProjGroupoid w ∈ T`). -/
def IsBungePareWeakEquivGroupoid (T : MorphismProperty S) {U Z : InternalGroupoid S}
    (w : U ⟶ Z) : Prop :=
  IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧
    ∃ (V₀ : S) (r : V₀ ⟶ Limits.pullback w.obj Z.src),
      T (r ≫ isoCommaProjGroupoid w)

/-- Definitional unfolding of `IsBungePareWeakEquivGroupoid T w`. -/
theorem isBungePareWeakEquivGroupoid_def (T : MorphismProperty S) {U Z : InternalGroupoid S}
    (w : U ⟶ Z) :
    IsBungePareWeakEquivGroupoid T w =
      (IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧
        ∃ (V₀ : S) (r : V₀ ⟶ Limits.pullback w.obj Z.src),
          T (r ≫ isoCommaProjGroupoid w)) :=
  rfl

/-- Characterization of `IsBungePareWeakEquivGroupoid T w`. -/
@[simp, grind =]
theorem isBungePareWeakEquivGroupoid_iff (T : MorphismProperty S) {U Z : InternalGroupoid S}
    (w : U ⟶ Z) :
    IsBungePareWeakEquivGroupoid T w ↔
      IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧
        ∃ (V₀ : S) (r : V₀ ⟶ Limits.pullback w.obj Z.src),
          T (r ≫ isoCommaProjGroupoid w) :=
  Iff.rfl

/-- **Roberts (2012), Lemma 4.13 (groupoid case)**: for any morphism property `T` on a category
`S` with pullbacks and binary products, the weak equivalences in `InternalGroupoid S` for the
pullback-square coverage `internalGroupoidCoverPullback T` coincide with the Bunge–Paré weak
equivalences `IsBungePareWeakEquivGroupoid T`. -/
theorem weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare
    (T : MorphismProperty S) {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    weakEquivalences (internalGroupoidCoverPullback T) w ↔
      IsBungePareWeakEquivGroupoid T w := by
  constructor
  · rintro ⟨hff, V, q, s, hq, ⟨e⟩⟩
    have hsrc_w : s.obj ≫ w.obj = e.hom.app ≫ Z.src := e.hom.app_src.symm
    refine ⟨(isInternallyFullyFaithful_iff_isFFOneArrow_groupoid w).mpr hff, V.obj,
      Limits.pullback.lift s.obj e.hom.app hsrc_w, ?_⟩
    have hcomp : Limits.pullback.lift s.obj e.hom.app hsrc_w ≫
        isoCommaProjGroupoid w = q.obj :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ Z.tgt) (Limits.pullback.lift_snd s.obj e.hom.app hsrc_w)).trans
          e.hom.app_tgt
    rw [hcomp]
    exact hq.2
  · rintro ⟨hff, V₀, r, hr⟩
    refine ⟨(isInternallyFullyFaithful_iff_isFFOneArrow_groupoid w).mp hff, ?_⟩
    let p : V₀ ⟶ Z.obj := r ≫ isoCommaProjGroupoid w
    let u : V₀ ⟶ U.obj := r ≫ Limits.pullback.fst w.obj Z.src
    let α : V₀ ⟶ Z.mor := r ≫ Limits.pullback.snd w.obj Z.src
    let β : V₀ ⟶ Z.mor := α ≫ Z.invMor
    have hαs : α ≫ Z.src = u ≫ w.obj := by
      dsimp only [α, u]
      rw [Category.assoc, Category.assoc, Limits.pullback.condition]
    have hαt : α ≫ Z.tgt = p := Category.assoc _ _ _
    have hβs : β ≫ Z.src = p := by
      dsimp only [β]
      rw [Category.assoc, Z.inv_src, hαt]
    have hβt : β ≫ Z.tgt = u ≫ w.obj := by
      dsimp only [β]
      rw [Category.assoc, Z.inv_tgt, hαs]
    have hαβ : Z.compGeneralized α β (hαt.trans hβs.symm) = u ≫ w.obj ≫ Z.idMor :=
      (Z.compGeneralized_inv α).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ Z.idMor) hαs).trans (Category.assoc _ _ _)
    have hβα : Z.compGeneralized β α (hβt.trans hαs.symm) = p ≫ Z.idMor :=
      (Z.inv_compGeneralized α).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.idMor) hαt)
    obtain ⟨s, ⟨e⟩⟩ := exists_split_inducedInternalCategory
      ((isInternallyFullyFaithful_iff_cone
        (w : U.toInternalCategory ⟶ Z.toInternalCategory)).mp hff)
      p u α β hαs hαt hβs hβt hαβ hβα
    exact ⟨inducedInternalGroupoid Z p, inducedInternalGroupoidProj Z p, s,
      inducedInternalGroupoidProj_mem_internalGroupoidCoverPullback T Z hr, ⟨e⟩⟩

/-- Any internally fully faithful internal groupoid functor whose Bunge–Paré iso-comma projection
`isoCommaProjGroupoid w` directly lies in `T` is a weak equivalence for
`internalGroupoidCoverPullback T`. -/
theorem weakEquivalences_internalGroupoidCoverPullback_of_isoCommaProj_mem
    (T : MorphismProperty S) {U Z : InternalGroupoid S} (w : U ⟶ Z)
    (hff : IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory))
    (hess : T (isoCommaProjGroupoid w)) :
    weakEquivalences (internalGroupoidCoverPullback T) w :=
  (weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare T w).mpr
    ⟨hff, Limits.pullback w.obj Z.src, 𝟙 _, by rwa [Category.id_comp]⟩

/-- When `T` is right-cancellable (`T (r ≫ t) → T t`, e.g. surjective maps in `Type` or regular
epimorphisms), `w` is a weak equivalence in `InternalGroupoid S` if and only if `w` is internally
fully faithful and `isoCommaProjGroupoid w ∈ T`. -/
theorem weakEquivalences_internalGroupoidCoverPullback_iff_of_cancel
    (T : MorphismProperty S)
    (hcancel : ∀ ⦃A B C : S⦄ (r : A ⟶ B) (t : B ⟶ C), T (r ≫ t) → T t)
    {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    weakEquivalences (internalGroupoidCoverPullback T) w ↔
      IsInternallyFullyFaithful (w : U.toInternalCategory ⟶ Z.toInternalCategory) ∧
        T (isoCommaProjGroupoid w) := by
  rw [weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare]
  refine and_congr_right fun _ ↦ ⟨?_, fun ht ↦ ⟨_, 𝟙 _, by rwa [Category.id_comp]⟩⟩
  rintro ⟨_, r, hr⟩
  exact hcancel r (isoCommaProjGroupoid w) hr

/-- Corollary of `weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare` phrased
directly for `PaperLib`'s `internalGroupoidCover T`. -/
theorem weakEquivalences_internalGroupoidCover_iff_isBungePare
    (T : MorphismProperty S) {U Z : InternalGroupoid S} (w : U ⟶ Z) :
    weakEquivalences (internalGroupoidCover T) w ↔ IsBungePareWeakEquivGroupoid T w := by
  rw [← internalGroupoidCoverPullback_eq_internalGroupoidCover]
  exact weakEquivalences_internalGroupoidCoverPullback_iff_isBungePare T w

end BungePareGroupoid

/-! ### 3. Bunge–Paré Weak Equivalences: `InternalCategory S` -/

section BungePareCategory

universe v u

variable {S : Type u} [Category.{v} S] [HasPullbacks S] [HasBinaryProducts S]

/-- Object of antiparallel morphism pairs `(α, β)` inside `Z₁ × Z₁` with `tgt(α) = src(β)` and
`src(α) = tgt(β)`. -/
noncomputable abbrev internalOppPair (Z : InternalCategory S) : S :=
  Limits.pullback (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt)

/-- First projection compatibility for `internalOppPair Z`. -/
lemma internalOppPair_tgt_src (Z : InternalCategory S) :
    Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫ Z.tgt =
      Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫ Z.src := by
  have h := congrArg (· ≫ prod.fst)
    (Limits.pullback.condition (f := prod.lift Z.tgt Z.src) (g := prod.lift Z.src Z.tgt))
  simpa only [Category.assoc, prod.lift_fst] using h

/-- Second projection compatibility for `internalOppPair Z`. -/
lemma internalOppPair_src_tgt (Z : InternalCategory S) :
    Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫ Z.src =
      Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫ Z.tgt := by
  have h := congrArg (· ≫ prod.snd)
    (Limits.pullback.condition (f := prod.lift Z.tgt Z.src) (g := prod.lift Z.src Z.tgt))
  simpa only [Category.assoc, prod.lift_snd] using h

/-- Parallel composition map `(α, β) ↦ (α ; β, β ; α)` used to cut out `internalIsoMor Z`. -/
noncomputable def internalIsoEqLeft (Z : InternalCategory S) :
    internalOppPair Z ⟶ Z.mor ⨯ Z.mor :=
  prod.lift
    (Z.compGeneralized
      (Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
      (Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
      (internalOppPair_tgt_src Z))
    (Z.compGeneralized
      (Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
      (Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
      (internalOppPair_src_tgt Z).symm)

/-- Parallel identity map `(α, β) ↦ (id_{src α}, id_{tgt α})` used to cut out
`internalIsoMor Z`. -/
noncomputable def internalIsoEqRight (Z : InternalCategory S) :
    internalOppPair Z ⟶ Z.mor ⨯ Z.mor :=
  prod.lift
    (Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫ Z.src ≫ Z.idMor)
    (Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫ Z.tgt ≫ Z.idMor)

variable [HasEqualizers S]

/-- The internal object of isomorphisms `Z_iso` of an internal category `Z` in a category `S`
with pullbacks, binary products, and equalizers (in particular any finitely complete category):
pairs `(α, β)` of antiparallel morphisms in `Z₁` satisfying `α ; β = e(s(α))` and
`β ; α = e(t(α))`. -/
noncomputable abbrev internalIsoMor (Z : InternalCategory S) : S :=
  Limits.equalizer (internalIsoEqLeft Z) (internalIsoEqRight Z)

/-- The forward arrow `α : internalIsoMor Z ⟶ Z.mor` of an internal isomorphism. -/
noncomputable def internalIsoHom (Z : InternalCategory S) : internalIsoMor Z ⟶ Z.mor :=
  Limits.equalizer.ι (internalIsoEqLeft Z) (internalIsoEqRight Z) ≫
    Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt)

/-- The inverse arrow `β : internalIsoMor Z ⟶ Z.mor` of an internal isomorphism. -/
noncomputable def internalIsoInv (Z : InternalCategory S) : internalIsoMor Z ⟶ Z.mor :=
  Limits.equalizer.ι (internalIsoEqLeft Z) (internalIsoEqRight Z) ≫
    Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt)

/-- The source projection `internalIsoMor Z ⟶ Z.obj`. -/
noncomputable def internalIsoSrc (Z : InternalCategory S) : internalIsoMor Z ⟶ Z.obj :=
  internalIsoHom Z ≫ Z.src

/-- The target projection `internalIsoMor Z ⟶ Z.obj`. -/
noncomputable def internalIsoTgt (Z : InternalCategory S) : internalIsoMor Z ⟶ Z.obj :=
  internalIsoHom Z ≫ Z.tgt

private lemma internalIsoInv_src (Z : InternalCategory S) :
    internalIsoInv Z ≫ Z.src = internalIsoTgt Z := by
  dsimp only [internalIsoInv, internalIsoTgt, internalIsoHom]
  rw [Category.assoc, Category.assoc, internalOppPair_tgt_src Z]

private lemma internalIsoInv_tgt (Z : InternalCategory S) :
    internalIsoInv Z ≫ Z.tgt = internalIsoSrc Z := by
  dsimp only [internalIsoInv, internalIsoSrc, internalIsoHom]
  rw [Category.assoc, Category.assoc, internalOppPair_src_tgt Z]

private lemma internalIsoHom_comp_inv (Z : InternalCategory S) :
    Z.compGeneralized (internalIsoHom Z) (internalIsoInv Z)
      (by rw [internalIsoInv_src]; rfl) = internalIsoSrc Z ≫ Z.idMor := by
  have heq :
      Limits.equalizer.ι (internalIsoEqLeft Z) (internalIsoEqRight Z) ≫
        (internalIsoEqLeft Z ≫ prod.fst) =
      Limits.equalizer.ι (internalIsoEqLeft Z) (internalIsoEqRight Z) ≫
        (internalIsoEqRight Z ≫ prod.fst) := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ prod.fst)
      (Limits.equalizer.condition (internalIsoEqLeft Z) (internalIsoEqRight Z))
  have hl : internalIsoEqLeft Z ≫ prod.fst =
      Z.compGeneralized
        (Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
        (Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
        (internalOppPair_tgt_src Z) := prod.lift_fst _ _
  have hr : internalIsoEqRight Z ≫ prod.fst =
      Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫
        Z.src ≫ Z.idMor := prod.lift_fst _ _
  rw [hl, hr] at heq
  exact (Z.comp_compGeneralized _ _ _ (internalOppPair_tgt_src Z)).symm.trans <|
    heq.trans <| (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm

private lemma internalIsoInv_comp_hom (Z : InternalCategory S) :
    Z.compGeneralized (internalIsoInv Z) (internalIsoHom Z)
      (internalIsoInv_tgt Z) = internalIsoTgt Z ≫ Z.idMor := by
  have heq :
      Limits.equalizer.ι (internalIsoEqLeft Z) (internalIsoEqRight Z) ≫
        (internalIsoEqLeft Z ≫ prod.snd) =
      Limits.equalizer.ι (internalIsoEqLeft Z) (internalIsoEqRight Z) ≫
        (internalIsoEqRight Z ≫ prod.snd) := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ prod.snd)
      (Limits.equalizer.condition (internalIsoEqLeft Z) (internalIsoEqRight Z))
  have hl : internalIsoEqLeft Z ≫ prod.snd =
      Z.compGeneralized
        (Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
        (Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt))
        (internalOppPair_src_tgt Z).symm := prod.lift_snd _ _
  have hr : internalIsoEqRight Z ≫ prod.snd =
      Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) ≫
        Z.tgt ≫ Z.idMor := prod.lift_snd _ _
  rw [hl, hr] at heq
  exact (Z.comp_compGeneralized _ _ _ (internalOppPair_src_tgt Z).symm).symm.trans <|
    heq.trans <| (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm

private noncomputable def internalIsoLift {Z : InternalCategory S} {W : S}
    (α β : W ⟶ Z.mor) (ht : α ≫ Z.tgt = β ≫ Z.src) (hs : α ≫ Z.src = β ≫ Z.tgt)
    (hαβ : Z.compGeneralized α β ht = α ≫ Z.src ≫ Z.idMor)
    (hβα : Z.compGeneralized β α hs.symm = α ≫ Z.tgt ≫ Z.idMor) :
    W ⟶ internalIsoMor Z :=
  let pair : W ⟶ internalOppPair Z :=
    Limits.pullback.lift α β (prod.hom_ext
      (by simp only [Category.assoc, prod.lift_fst, ht])
      (by simp only [Category.assoc, prod.lift_snd, hs]))
  have hfst : pair ≫ Limits.pullback.fst (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) = α :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : pair ≫ Limits.pullback.snd (prod.lift Z.tgt Z.src) (prod.lift Z.src Z.tgt) = β :=
    Limits.pullback.lift_snd _ _ _
  Limits.equalizer.lift pair (by
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, internalIsoEqLeft, prod.lift_fst,
        internalIsoEqRight, prod.lift_fst, Z.comp_compGeneralized]
      refine (Z.compGeneralized_congr hfst hsnd _ ht).trans ?_
      rw [hαβ, ← hfst, Category.assoc]
    · rw [Category.assoc, Category.assoc, internalIsoEqLeft, prod.lift_snd,
        internalIsoEqRight, prod.lift_snd, Z.comp_compGeneralized]
      refine (Z.compGeneralized_congr hsnd hfst _ hs.symm).trans ?_
      rw [hβα, ← hfst, Category.assoc])

/-- For an internal functor `w : U ⟶ Z` in `InternalCategory S`, the Bunge–Paré iso-comma
projection `U₀ ×_{Z₀} Z_iso ⟶ Z₀` sending `(u, (α, β) : w₀(u) ≅ z)` to `z = tgt(α)`. -/
noncomputable def isoCommaProj {U Z : InternalCategory S} (w : U ⟶ Z) :
    Limits.pullback w.obj (internalIsoSrc Z) ⟶ Z.obj :=
  Limits.pullback.snd w.obj (internalIsoSrc Z) ≫ internalIsoTgt Z

/-- An internal functor `w : U ⟶ Z` in `InternalCategory S` is a *Bunge–Paré weak equivalence*
relative to `T : MorphismProperty S` if `w` is internally fully faithful and its iso-comma
projection `isoCommaProj w : U₀ ×_{Z₀} Z_iso ⟶ Z₀` is `T`-locally split (i.e., admits a
refinement `r : V₀ ⟶ U₀ ×_{Z₀} Z_iso` with `r ≫ isoCommaProj w ∈ T`). -/
def IsBungePareWeakEquiv (T : MorphismProperty S) {U Z : InternalCategory S}
    (w : U ⟶ Z) : Prop :=
  IsInternallyFullyFaithful w ∧
    ∃ (V₀ : S) (r : V₀ ⟶ Limits.pullback w.obj (internalIsoSrc Z)),
      T (r ≫ isoCommaProj w)

/-- Definitional unfolding of `IsBungePareWeakEquiv T w`. -/
theorem isBungePareWeakEquiv_def (T : MorphismProperty S) {U Z : InternalCategory S}
    (w : U ⟶ Z) :
    IsBungePareWeakEquiv T w =
      (IsInternallyFullyFaithful w ∧
        ∃ (V₀ : S) (r : V₀ ⟶ Limits.pullback w.obj (internalIsoSrc Z)),
          T (r ≫ isoCommaProj w)) :=
  rfl

/-- Characterization of `IsBungePareWeakEquiv T w`. -/
@[simp, grind =]
theorem isBungePareWeakEquiv_iff (T : MorphismProperty S) {U Z : InternalCategory S}
    (w : U ⟶ Z) :
    IsBungePareWeakEquiv T w ↔
      IsInternallyFullyFaithful w ∧
        ∃ (V₀ : S) (r : V₀ ⟶ Limits.pullback w.obj (internalIsoSrc Z)),
          T (r ≫ isoCommaProj w) :=
  Iff.rfl

/-- **Roberts (2012), Lemma 4.13 (`InternalCategory S` case)**: for any morphism property `T` on
a category `S` with pullbacks, binary products, and equalizers (in particular any finitely
complete site `[HasFiniteLimits S]`), the weak equivalences in `InternalCategory S` for the
pullback-square coverage `internalCoverPullback T` coincide with the Bunge–Paré weak equivalences
`IsBungePareWeakEquiv T`. -/
theorem weakEquivalences_internalCoverPullback_iff_isBungePare
    (T : MorphismProperty S) {U Z : InternalCategory S} (w : U ⟶ Z) :
    weakEquivalences (internalCoverPullback T) w ↔ IsBungePareWeakEquiv T w := by
  constructor
  · rintro ⟨hff, V, q, s, hq, ⟨e⟩⟩
    have ht : e.hom.app ≫ Z.tgt = e.inv.app ≫ Z.src :=
      e.hom.app_tgt.trans e.inv.app_src.symm
    have hs : e.hom.app ≫ Z.src = e.inv.app ≫ Z.tgt :=
      e.hom.app_src.trans e.inv.app_tgt.symm
    have hαβ : Z.compGeneralized e.hom.app e.inv.app ht = e.hom.app ≫ Z.src ≫ Z.idMor := by
      have h := congrArg InternalNatTrans.app e.hom_inv_id
      change Z.compGeneralized e.hom.app e.inv.app _ = (s.obj ≫ w.obj) ≫ Z.idMor at h
      have hsrc : e.hom.app ≫ Z.src = s.obj ≫ w.obj := e.hom.app_src
      exact h.trans ((congrArg (· ≫ Z.idMor) hsrc.symm).trans (Category.assoc _ _ _))
    have hβα : Z.compGeneralized e.inv.app e.hom.app hs.symm = e.hom.app ≫ Z.tgt ≫ Z.idMor := by
      have h := congrArg InternalNatTrans.app e.inv_hom_id
      change Z.compGeneralized e.inv.app e.hom.app _ = q.obj ≫ Z.idMor at h
      have htgt : e.hom.app ≫ Z.tgt = q.obj := e.hom.app_tgt
      exact h.trans ((congrArg (· ≫ Z.idMor) htgt.symm).trans (Category.assoc _ _ _))
    let isoL : V.obj ⟶ internalIsoMor Z :=
      internalIsoLift e.hom.app e.inv.app ht hs hαβ hβα
    have hiso_hom : isoL ≫ internalIsoHom Z = e.hom.app := by
      dsimp only [isoL, internalIsoLift, internalIsoHom]
      rw [Limits.equalizer.lift_ι_assoc, Limits.pullback.lift_fst]
    have hsrc_eq : s.obj ≫ w.obj = isoL ≫ internalIsoSrc Z := by
      rw [internalIsoSrc, ← Category.assoc, hiso_hom, e.hom.app_src]
      rfl
    refine ⟨(isInternallyFullyFaithful_iff_isFFOneArrow w).mpr hff, V.obj,
      Limits.pullback.lift s.obj isoL hsrc_eq, ?_⟩
    change T (Limits.pullback.lift s.obj isoL hsrc_eq ≫
      Limits.pullback.snd w.obj (internalIsoSrc Z) ≫ internalIsoTgt Z)
    rw [Limits.pullback.lift_snd_assoc, internalIsoTgt, ← Category.assoc, hiso_hom, e.hom.app_tgt]
    exact hq.2
  · rintro ⟨hff, V₀, r, hr⟩
    refine ⟨(isInternallyFullyFaithful_iff_isFFOneArrow w).mp hff, ?_⟩
    let p : V₀ ⟶ Z.obj := r ≫ isoCommaProj w
    let u : V₀ ⟶ U.obj := r ≫ Limits.pullback.fst w.obj (internalIsoSrc Z)
    let k : V₀ ⟶ internalIsoMor Z := r ≫ Limits.pullback.snd w.obj (internalIsoSrc Z)
    let α : V₀ ⟶ Z.mor := k ≫ internalIsoHom Z
    let β : V₀ ⟶ Z.mor := k ≫ internalIsoInv Z
    have hαs : α ≫ Z.src = u ≫ w.obj := by
      change (k ≫ internalIsoHom Z) ≫ Z.src = u ≫ w.obj
      rw [Category.assoc, ← internalIsoSrc, Category.assoc, Category.assoc,
        Limits.pullback.condition]
    have hαt : α ≫ Z.tgt = p := by
      dsimp only [α, k, p, isoCommaProj, internalIsoTgt]
      rw [Category.assoc, Category.assoc]
    have hβs : β ≫ Z.src = p := by
      dsimp only [β]
      rw [Category.assoc, internalIsoInv_src]
      exact Category.assoc _ _ _
    have hβt : β ≫ Z.tgt = u ≫ w.obj := by
      dsimp only [β]
      rw [Category.assoc, internalIsoInv_tgt]
      change k ≫ internalIsoHom Z ≫ Z.src = u ≫ w.obj
      rw [← Category.assoc]
      exact hαs
    have hαβ : Z.compGeneralized α β (hαt.trans hβs.symm) = u ≫ w.obj ≫ Z.idMor := by
      have hsub := Z.comp_compGeneralized k (internalIsoHom Z) (internalIsoInv Z)
        (by rw [internalIsoInv_src]; rfl)
      rw [internalIsoHom_comp_inv] at hsub
      refine hsub.symm.trans ?_
      rw [← Category.assoc]
      change (k ≫ internalIsoHom Z ≫ Z.src) ≫ Z.idMor = u ≫ w.obj ≫ Z.idMor
      rw [← Category.assoc, hαs, Category.assoc]
    have hβα : Z.compGeneralized β α (hβt.trans hαs.symm) = p ≫ Z.idMor := by
      have hsub := Z.comp_compGeneralized k (internalIsoInv Z) (internalIsoHom Z)
        (internalIsoInv_tgt Z)
      rw [internalIsoInv_comp_hom] at hsub
      exact hsub.symm.trans (by
        dsimp only [k, p, isoCommaProj]
        rw [Category.assoc, Category.assoc, Category.assoc])
    obtain ⟨s, ⟨e⟩⟩ := exists_split_inducedInternalCategory
      ((isInternallyFullyFaithful_iff_cone w).mp hff)
      p u α β hαs hαt hβs hβt hαβ hβα
    exact ⟨inducedInternalCategory Z p, inducedInternalCategoryProj Z p, s,
      inducedInternalCategoryProj_mem_internalCoverPullback T Z hr, ⟨e⟩⟩

/-- Any internally fully faithful internal functor whose Bunge–Paré iso-comma projection
`isoCommaProj w` directly lies in `T` is a weak equivalence for `internalCoverPullback T`. -/
theorem weakEquivalences_internalCoverPullback_of_isoCommaProj_mem
    (T : MorphismProperty S) {U Z : InternalCategory S} (w : U ⟶ Z)
    (hff : IsInternallyFullyFaithful w)
    (hess : T (isoCommaProj w)) :
    weakEquivalences (internalCoverPullback T) w :=
  (weakEquivalences_internalCoverPullback_iff_isBungePare T w).mpr
    ⟨hff, Limits.pullback w.obj (internalIsoSrc Z), 𝟙 _, by rwa [Category.id_comp]⟩

/-- When `T` is right-cancellable (`T (r ≫ t) → T t`, e.g. surjective maps in `Type` or regular
epimorphisms), `w` is a weak equivalence in `InternalCategory S` if and only if `w` is internally
fully faithful and `isoCommaProj w ∈ T`. -/
theorem weakEquivalences_internalCoverPullback_iff_of_cancel
    (T : MorphismProperty S)
    (hcancel : ∀ ⦃A B C : S⦄ (r : A ⟶ B) (t : B ⟶ C), T (r ≫ t) → T t)
    {U Z : InternalCategory S} (w : U ⟶ Z) :
    weakEquivalences (internalCoverPullback T) w ↔
      IsInternallyFullyFaithful w ∧ T (isoCommaProj w) := by
  rw [weakEquivalences_internalCoverPullback_iff_isBungePare]
  refine and_congr_right fun _ ↦ ⟨?_, fun ht ↦ ⟨_, 𝟙 _, by rwa [Category.id_comp]⟩⟩
  rintro ⟨_, r, hr⟩
  exact hcancel r (isoCommaProj w) hr

/-- Corollary of `weakEquivalences_internalCoverPullback_iff_isBungePare` phrased directly for
`PaperLib`'s `internalCover T`. -/
theorem weakEquivalences_internalCover_iff_isBungePare
    (T : MorphismProperty S) {U Z : InternalCategory S} (w : U ⟶ Z) :
    weakEquivalences (internalCover T) w ↔ IsBungePareWeakEquiv T w := by
  rw [← internalCoverPullback_eq_internalCover]
  exact weakEquivalences_internalCoverPullback_iff_isBungePare T w

end BungePareCategory

end Papers.arxiv_1402_7108
