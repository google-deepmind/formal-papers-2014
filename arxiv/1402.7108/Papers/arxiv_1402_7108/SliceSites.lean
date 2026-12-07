module

public import PaperLib.CategoryTheory.Bicategory.LaxSlice
public import PaperLib.CategoryTheory.FiberedCategory.InternalBicategory
public import Papers.arxiv_1402_7108.LocalEssentialSmallness
public import Papers.arxiv_1402_7108.TwoSite

/-!
# Slice `2`-Sites, Their Bicategories of Fractions, and Condition WISC

This module formalizes the local essential smallness corollary for `2`-sites, the slice coverages
`J_X` on the lax slice `2`-category `LaxSlice K X` and the pseudo-slice `2`-category
`PseudoSlice K X`, the `2`-site structures and bicategories of fractions for
`LaxSlice (InternalCategory S) X`, `PseudoSlice (InternalCategory S) X`, and
`PseudoSlice (InternalGroupoid S) X`, and the preservation of Roberts's condition WISC (weakly
initial slice sets) from `J` to `J_X` yielding local essential smallness of the resulting slice
localizations, together with a concrete non-`(2,1)` witness on
`LaxSlice (InternalCategory Type) X`.

## Main declarations

- `Papers.arxiv_1402_7108.essentiallySmall_fraction_weakEquivalences`: for any locally
  essentially small `2`-site `(K, J)` admitting a locally small cofinal subclass `V` of `J`, every
  hom-category `Fraction (weakEquivalences J) x y` is essentially small.
- `Papers.arxiv_1402_7108.laxSliceCover`, `Papers.arxiv_1402_7108.pseudoSliceCover`: the
  slice coverage `J_X` on `LaxSlice K X` (requiring `J w.left` and `IsIso w.tri`) and on
  `PseudoSlice K X` (requiring `J w.left`), with `_def` and `_iff` lemmas.
- `Papers.arxiv_1402_7108.locallyEssentiallySmall_laxSlice_internalCategory`,
  `Papers.arxiv_1402_7108.locallyEssentiallySmall_pseudoSlice_internalCategory`,
  `Papers.arxiv_1402_7108.locallyEssentiallySmall_pseudoSlice_internalGroupoid`: local essential
  smallness of the three internal slice `2`-categories when the ambient category `S` is locally
  small.
- `Papers.arxiv_1402_7108.isTwoSite_laxSlice_internalCategory`,
  `Papers.arxiv_1402_7108.isTwoSite_pseudoSlice_internalCategory`,
  `Papers.arxiv_1402_7108.isTwoSite_pseudoSlice_internalGroupoid`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_laxSlice_internalCategory`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_pseudoSlice_internalCategory`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_pseudoSlice_internalGroupoid`: the `2`-site
  structures and bicategories of fractions at `weakEquivalences J_X` for
  `LaxSlice (InternalCategory S) X`, `PseudoSlice (InternalCategory S) X`, and
  `PseudoSlice (InternalGroupoid S) X`.
- `Papers.arxiv_1402_7108.HasWeaklyInitialSliceSet`,
  `Papers.arxiv_1402_7108.isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet`,
  `Papers.arxiv_1402_7108.hasWeaklyInitialSliceSet_iff_exists_isLocallySmallCofinalIn`,
  `Papers.arxiv_1402_7108.hasWeaklyInitialSliceSet_laxSliceCover`,
  `Papers.arxiv_1402_7108.hasWeaklyInitialSliceSet_pseudoSliceCover`,
  `Papers.arxiv_1402_7108.exists_isLocallySmallCofinalIn_weakEquivalences_laxSliceCover`,
  `Papers.arxiv_1402_7108.exists_isLocallySmallCofinalIn_weakEquivalences_pseudoSliceCover`,
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_laxSlice_internalCategory_of_wisc`,
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_pseudoSlice_internalCategory_of_wisc`,
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_pseudoSlice_internalGroupoid_of_wisc`:
  condition WISC, its equivalence with the existence of a locally small cofinal subclass, its
  lifting from `J` to `J_X`, and local essential smallness of the slice localizations.
- `Papers.arxiv_1402_7108.hasWeaklyInitialSliceSet_internalCover_surjective_type`,
  `Papers.arxiv_1402_7108.exists_nonInvertible_laxSlice_internalCategory_twoSite`: concrete
  non-`(2,1)` witness on `LaxSlice (InternalCategory Type) X` with surjective covers jointly
  inhabiting `IsTwoSite`, `HasBicategoryOfFractions`, `HasWeaklyInitialSliceSet`, and
  `EssentiallySmall` fraction hom-categories.

## Source correspondence

- Corollary 3.3 (`arXiv:1402.7108v4`, `main.tex`, Section 3, lines 674–676):
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_weakEquivalences`.
- Slice `2`-categories `Cat(S)/_l X`, `Cat(S)/X`, `Gpd(S)/X`, their slice coverages `J_X`, and
  local smallness (`arXiv:1402.7108v4`, `main.tex`, Section 3, lines 701–713):
  `Papers.arxiv_1402_7108.laxSliceCover`, `Papers.arxiv_1402_7108.pseudoSliceCover`,
  `Papers.arxiv_1402_7108.locallyEssentiallySmall_laxSlice_internalCategory`,
  `Papers.arxiv_1402_7108.locallyEssentiallySmall_pseudoSlice_internalCategory`,
  `Papers.arxiv_1402_7108.locallyEssentiallySmall_pseudoSlice_internalGroupoid`.
- Proposition 3.5 and Eq. (3.1) (`arXiv:1402.7108v4`, `main.tex`, Section 3, lines 715–766):
  `Papers.arxiv_1402_7108.isTwoSite_laxSlice_internalCategory`,
  `Papers.arxiv_1402_7108.isTwoSite_pseudoSlice_internalCategory`,
  `Papers.arxiv_1402_7108.isTwoSite_pseudoSlice_internalGroupoid`.
- Corollary 3.6 (`arXiv:1402.7108v4`, `main.tex`, Section 3, lines 768–770):
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_laxSlice_internalCategory`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_pseudoSlice_internalCategory`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_pseudoSlice_internalGroupoid`.
- WISC cofinality and local essential smallness of slice localizations (following Corollary 3.6,
  `arXiv:1402.7108v4`, `main.tex`, Section 3, line 772; and non-`(2,1)` discussion following
  Remark 3.7, lines 783–784):
  `Papers.arxiv_1402_7108.HasWeaklyInitialSliceSet`,
  `Papers.arxiv_1402_7108.isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet`,
  `Papers.arxiv_1402_7108.hasWeaklyInitialSliceSet_laxSliceCover`,
  `Papers.arxiv_1402_7108.hasWeaklyInitialSliceSet_pseudoSliceCover`,
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_laxSlice_internalCategory_of_wisc`,
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_pseudoSlice_internalCategory_of_wisc`,
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_pseudoSlice_internalGroupoid_of_wisc`,
  `Papers.arxiv_1402_7108.exists_nonInvertible_laxSlice_internalCategory_twoSite`.
-/

@[expose] public section

namespace Papers.arxiv_1402_7108

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category
  CategoryTheory.Limits CategoryTheory.ConcreteCategory

universe w' w v u

/-! ### 1. Local Essential Smallness of `2`-Site Localizations -/

section TwoSiteLocalEssentialSmallness

/-- Given a `w'`-locally essentially small `2`-site `(K, J)` such that `J` admits a `w'`-locally
small cofinal subclass `V`, every hom-category `Fraction (weakEquivalences J) x y` of the
localization at `weakEquivalences J` is `w'`-essentially small. -/
theorem essentiallySmall_fraction_weakEquivalences {K : Type u} [Bicategory.{w, v} K]
    [LocallyEssentiallySmall.{w'} K] (J : MorphismProperty K) [IsTwoSite J]
    (V : MorphismProperty K) (hV : IsLocallySmallCofinalIn.{w'} V J) (x y : K) :
    EssentiallySmall.{w'} (Fraction (weakEquivalences J) x y) :=
  essentiallySmall_fraction_of_cofinal_subset hV (isCofinalIn_weakEquivalences J) x y

end TwoSiteLocalEssentialSmallness

/-! ### 2. Slice Coverages `J_X` and Local Essential Smallness of Internal Slices -/

section SliceCoverages

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- For a morphism property `J` on a strict `2`-category `K` and an object `X : K`, the slice
coverage `laxSliceCover J` on `LaxSlice K X` consists of `1`-morphisms `w : U ⟶ Z` whose underlying
`1`-morphism `w.left` lies in `J` and whose lax triangle `2`-morphism `w.tri` is invertible. -/
def laxSliceCover (J : MorphismProperty K) : MorphismProperty (LaxSlice K X) :=
  fun _ _ w ↦ J w.left ∧ IsIso w.tri

/-- Definitional unfolding of `laxSliceCover J w`. -/
theorem laxSliceCover_def (J : MorphismProperty K) {U Z : LaxSlice K X} (w : U ⟶ Z) :
    laxSliceCover (X := X) J w = (J w.left ∧ IsIso w.tri) :=
  rfl

/-- Characterization of `laxSliceCover J w`. -/
@[simp, grind =]
theorem laxSliceCover_iff (J : MorphismProperty K) {U Z : LaxSlice K X} (w : U ⟶ Z) :
    laxSliceCover (X := X) J w ↔ J w.left ∧ IsIso w.tri :=
  Iff.rfl

/-- For a morphism property `J` on a strict `2`-category `K` and an object `X : K`, the slice
coverage `pseudoSliceCover J` on `PseudoSlice K X` consists of `1`-morphisms `w : U ⟶ Z` whose
underlying `1`-morphism `w.left` lies in `J` (the triangle `w.tri` being invertible by definition
of `PseudoSlice`). -/
def pseudoSliceCover (J : MorphismProperty K) : MorphismProperty (PseudoSlice K X) :=
  fun _ _ w ↦ J w.left

/-- Definitional unfolding of `pseudoSliceCover J w`. -/
theorem pseudoSliceCover_def (J : MorphismProperty K) {U Z : PseudoSlice K X} (w : U ⟶ Z) :
    pseudoSliceCover (X := X) J w = J w.left :=
  rfl

/-- Characterization of `pseudoSliceCover J w`. -/
@[simp, grind =]
theorem pseudoSliceCover_iff (J : MorphismProperty K) {U Z : PseudoSlice K X} (w : U ⟶ Z) :
    pseudoSliceCover (X := X) J w ↔ J w.left :=
  Iff.rfl

end SliceCoverages

section InternalSliceSmallness

variable {S : Type u} [Category.{v} S]

/-- When `S` is `w`-locally small, the lax slice `2`-category `LaxSlice (InternalCategory S) X` is
`w`-locally essentially small (every hom-category has `w`-small object and morphism types). -/
instance locallyEssentiallySmall_laxSlice_internalCategory [LocallySmall.{w} S]
    (X : InternalCategory S) :
    LocallyEssentiallySmall.{w} (LaxSlice (InternalCategory S) X) where
  essentiallySmall_hom Z₁ Z₂ := by
    have : Small.{w} (Z₁.left ⟶ Z₂.left) := small_internalFunctor Z₁.left Z₂.left
    exact essentiallySmall_hom_laxSlice Z₁ Z₂

/-- When `S` is `w`-locally small, the pseudo-slice `2`-category
`PseudoSlice (InternalCategory S) X` is `w`-locally essentially small (every hom-category has
`w`-small object and morphism types). -/
instance locallyEssentiallySmall_pseudoSlice_internalCategory [LocallySmall.{w} S]
    (X : InternalCategory S) :
    LocallyEssentiallySmall.{w} (PseudoSlice (InternalCategory S) X) where
  essentiallySmall_hom Z₁ Z₂ := by
    have : Small.{w} (Z₁.left ⟶ Z₂.left) := small_internalFunctor Z₁.left Z₂.left
    exact essentiallySmall_hom_pseudoSlice Z₁ Z₂

/-- When `S` is `w`-locally small, the pseudo-slice `2`-category
`PseudoSlice (InternalGroupoid S) X` is `w`-locally essentially small (every hom-category has
`w`-small object and morphism types). -/
instance locallyEssentiallySmall_pseudoSlice_internalGroupoid [LocallySmall.{w} S]
    (X : InternalGroupoid S) :
    LocallyEssentiallySmall.{w} (PseudoSlice (InternalGroupoid S) X) where
  essentiallySmall_hom Z₁ Z₂ := by
    have : Small.{w} (Z₁.left ⟶ Z₂.left) := small_internalGroupoidHom Z₁.left Z₂.left
    exact essentiallySmall_hom_pseudoSlice Z₁ Z₂

end InternalSliceSmallness

/-! ### 3. Internal Slice `2`-Sites and Their Bicategories of Fractions -/

section InternalSliceSites

variable {S : Type u} [Category.{v} S] [HasPullbacks S]
  (T : MorphismProperty S) [IsSingletonPretopology T]

/-- For any singleton pretopology `T` on a category `S` with pullbacks and any internal category
`X : InternalCategory S`, the slice class `laxSliceCover (internalCover T)` makes
`LaxSlice (InternalCategory S) X` into a `2`-site. -/
instance isTwoSite_laxSlice_internalCategory (X : InternalCategory S) :
    IsTwoSite (laxSliceCover (X := X) (internalCover T)) where
  id_mem Z := ⟨internalCover_id T Z.left, by rw [LaxSlice.id_tri]; infer_instance⟩
  comp_mem {_ _ _} {f g} hf hg :=
    ⟨internalCover_comp T hf.1 hg.1, by
      have : IsIso f.tri := hf.2
      have : IsIso g.tri := hg.2
      rw [LaxSlice.comp_tri]
      infer_instance⟩
  pullback_exists {_ _ Y} q f hq := by
    have : IsIso q.tri := hq.2
    let w' := InternalCategory.pullbackSnd q.left f.left
    let f' := InternalCategory.pullbackFst q.left f.left
    have sq : f' ≫ q.left = w' ≫ f.left := InternalCategory.pullback_condition q.left f.left
    exact ⟨LaxSlice.liftPullbackObj (Y := Y) w', LaxSlice.liftPullbackSnd w',
      LaxSlice.liftPullbackFst q f w' f' sq,
      ⟨internalCover_pullbackSnd T f.left hq.1, LaxSlice.isIso_liftPullbackSnd_tri w'⟩,
      ⟨eqToIso (LaxSlice.liftPullback_condition q f w' f' sq)⟩⟩
  isFF {_ _} {q} hq A := by
    have : IsIso q.tri := hq.2
    exact LaxSlice.postcomp_fullyFaithful q hq.1.1 A

/-- For any singleton pretopology `T` on a category `S` with pullbacks and any internal category
`X : InternalCategory S`, the slice class `pseudoSliceCover (internalCover T)` makes
`PseudoSlice (InternalCategory S) X` into a `2`-site. -/
instance isTwoSite_pseudoSlice_internalCategory (X : InternalCategory S) :
    IsTwoSite (pseudoSliceCover (X := X) (internalCover T)) where
  id_mem Z := internalCover_id T Z.left
  comp_mem {_ _ _} {_ _} hf hg := internalCover_comp T hf hg
  pullback_exists {_ _ Y} q f hq := by
    let w' := InternalCategory.pullbackSnd q.left f.left
    let f' := InternalCategory.pullbackFst q.left f.left
    have sq : f' ≫ q.left = w' ≫ f.left := InternalCategory.pullback_condition q.left f.left
    exact ⟨PseudoSlice.liftPullbackObj (Y := Y) w', PseudoSlice.liftPullbackSnd w',
      PseudoSlice.liftPullbackFst q f w' f' sq,
      internalCover_pullbackSnd T f.left hq,
      ⟨eqToIso (PseudoSlice.liftPullback_condition q f w' f' sq)⟩⟩
  isFF {_ _} {q} hq A := PseudoSlice.postcomp_fullyFaithful q hq.1 A

/-- For any singleton pretopology `T` on a category `S` with pullbacks and any internal groupoid
`X : InternalGroupoid S`, the slice class `pseudoSliceCover (internalGroupoidCover T)` makes
`PseudoSlice (InternalGroupoid S) X` into a `2`-site. -/
instance isTwoSite_pseudoSlice_internalGroupoid (X : InternalGroupoid S) :
    IsTwoSite (pseudoSliceCover (X := X) (internalGroupoidCover T)) where
  id_mem Z := internalGroupoidCover_id T Z.left
  comp_mem {_ _ _} {_ _} hf hg := internalGroupoidCover_comp T hf hg
  pullback_exists {_ _ Y} q f hq := by
    let w' := InternalGroupoid.pullbackSnd q.left f.left
    let f' := InternalGroupoid.pullbackFst q.left f.left
    have sq : f' ≫ q.left = w' ≫ f.left := InternalGroupoid.pullback_condition q.left f.left
    exact ⟨PseudoSlice.liftPullbackObj (Y := Y) w', PseudoSlice.liftPullbackSnd w',
      PseudoSlice.liftPullbackFst q f w' f' sq,
      internalGroupoidCover_pullbackSnd T f.left hq,
      ⟨eqToIso (PseudoSlice.liftPullback_condition q f w' f' sq)⟩⟩
  isFF {_ _} {q} hq A := PseudoSlice.postcomp_fullyFaithful q hq.1 A

/-- The lax slice `2`-category `LaxSlice (InternalCategory S) X` admits a bicategory of fractions
at `weakEquivalences (laxSliceCover (internalCover T))`. -/
theorem hasBicategoryOfFractions_laxSlice_internalCategory (X : InternalCategory S) :
    HasBicategoryOfFractions
      (weakEquivalences (laxSliceCover (X := X) (internalCover T))) :=
  inferInstance

/-- The pseudo-slice `2`-category `PseudoSlice (InternalCategory S) X` admits a bicategory of
fractions at `weakEquivalences (pseudoSliceCover (internalCover T))`. -/
theorem hasBicategoryOfFractions_pseudoSlice_internalCategory (X : InternalCategory S) :
    HasBicategoryOfFractions
      (weakEquivalences (pseudoSliceCover (X := X) (internalCover T))) :=
  inferInstance

/-- The pseudo-slice `2`-category `PseudoSlice (InternalGroupoid S) X` admits a bicategory of
fractions at `weakEquivalences (pseudoSliceCover (internalGroupoidCover T))`. -/
theorem hasBicategoryOfFractions_pseudoSlice_internalGroupoid (X : InternalGroupoid S) :
    HasBicategoryOfFractions
      (weakEquivalences (pseudoSliceCover (X := X) (internalGroupoidCover T))) :=
  inferInstance

end InternalSliceSites

/-! ### 4. Condition WISC and Local Essential Smallness of Slice Localizations -/

section WISC

/-- A morphism property `J` on a bicategory `K` satisfies condition *WISC* (`w'`-weakly initial
slice sets) if for every object `x : K`, the slice of `J`-arrows with codomain `x` admits a
`w'`-small family `q : ∀ i : I, u i ⟶ x` of `J`-arrows such that every `f : z ⟶ x` in `J` factors
up to `2`-isomorphism as `s ≫ f ≅ q i` for some `i : I` and `s : u i ⟶ z`. -/
@[pp_with_univ]
def HasWeaklyInitialSliceSet {K : Type u} [Bicategory.{w, v} K]
    (J : MorphismProperty K) : Prop :=
  ∀ x : K, ∃ (I : Type w') (u : I → K) (q : ∀ i, u i ⟶ x),
    (∀ i, J (q i)) ∧
      ∀ ⦃z : K⦄ (f : z ⟶ x), J f → ∃ (i : I) (s : u i ⟶ z), Nonempty (s ≫ f ≅ q i)

/-- Definitional unfolding of `HasWeaklyInitialSliceSet.{w'} J`. -/
theorem hasWeaklyInitialSliceSet_def {K : Type u} [Bicategory.{w, v} K]
    (J : MorphismProperty K) :
    HasWeaklyInitialSliceSet.{w'} J =
      ∀ x : K, ∃ (I : Type w') (u : I → K) (q : ∀ i, u i ⟶ x),
        (∀ i, J (q i)) ∧
          ∀ ⦃z : K⦄ (f : z ⟶ x), J f → ∃ (i : I) (s : u i ⟶ z), Nonempty (s ≫ f ≅ q i) :=
  rfl

/-- Characterization of `HasWeaklyInitialSliceSet.{w'} J`. -/
@[simp, grind =]
theorem hasWeaklyInitialSliceSet_iff {K : Type u} [Bicategory.{w, v} K]
    (J : MorphismProperty K) :
    HasWeaklyInitialSliceSet.{w'} J ↔
      ∀ x : K, ∃ (I : Type w') (u : I → K) (q : ∀ i, u i ⟶ x),
        (∀ i, J (q i)) ∧
          ∀ ⦃z : K⦄ (f : z ⟶ x), J f → ∃ (i : I) (s : u i ⟶ z), Nonempty (s ≫ f ≅ q i) :=
  Iff.rfl

/-- If `J` satisfies condition WISC (`HasWeaklyInitialSliceSet.{w'} J`), then `J` admits a
`w'`-locally small cofinal subclass `V`. -/
theorem isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet {K : Type u} [Bicategory.{w, v} K]
    {J : MorphismProperty K} (hJ : HasWeaklyInitialSliceSet.{w'} J) :
    ∃ V : MorphismProperty K, IsLocallySmallCofinalIn.{w'} V J := by
  let Ix : K → Type w' := fun x ↦ (hJ x).choose
  let ux : ∀ x : K, Ix x → K := fun x ↦ (hJ x).choose_spec.choose
  let qx : ∀ (x : K) (i : Ix x), ux x i ⟶ x := fun x ↦ (hJ x).choose_spec.choose_spec.choose
  have hqx : ∀ x : K, (∀ i : Ix x, J (qx x i)) ∧
      ∀ ⦃z : K⦄ (f : z ⟶ x), J f → ∃ (i : Ix x) (s : ux x i ⟶ z), Nonempty (s ≫ f ≅ qx x i) :=
    fun x ↦ (hJ x).choose_spec.choose_spec.choose_spec
  let V : MorphismProperty K := fun z x g ↦
    ∃ i : Ix x, ux x i = z ∧ HEq g (qx x i)
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · intro z x g ⟨i, hz, hg⟩
    subst hz
    cases eq_of_heq hg
    exact (hqx x).1 i
  · intro z x f hf
    obtain ⟨i, s, ⟨e⟩⟩ := (hqx x).2 f hf
    exact ⟨ux x i, qx x i, s, ⟨i, rfl, HEq.rfl⟩, ⟨e⟩⟩
  · intro y
    refine small_of_surjective
      (f := fun i : Ix y ↦ (⟨ux y i, ⟨qx y i, ⟨i, rfl, HEq.rfl⟩⟩⟩ : Σ z : K, { g : z ⟶ y // V g }))
      ?_
    rintro ⟨z, ⟨g, ⟨i, hz, hg⟩⟩⟩
    subst hz
    cases eq_of_heq hg
    exact ⟨i, rfl⟩

/-- Condition WISC (`HasWeaklyInitialSliceSet.{w'} J`) is equivalent to the existence of a
`w'`-locally small cofinal subclass `V` of `J`. -/
theorem hasWeaklyInitialSliceSet_iff_exists_isLocallySmallCofinalIn
    {K : Type u} [Bicategory.{w, v} K] (J : MorphismProperty K) :
    HasWeaklyInitialSliceSet.{w'} J ↔
      ∃ V : MorphismProperty K, IsLocallySmallCofinalIn.{w'} V J := by
  refine ⟨isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet, fun ⟨V, hV⟩ x ↦ ?_⟩
  have : Small.{w'} (Σ z : K, { g : z ⟶ x // V g }) := hV.2 x
  let eS := equivShrink.{w'} (Σ z : K, { g : z ⟶ x // V g })
  refine ⟨Shrink.{w'} (Σ z : K, { g : z ⟶ x // V g }),
    fun i ↦ (eS.symm i).1, fun i ↦ (eS.symm i).2.1,
    fun i ↦ hV.1.1 _ (eS.symm i).2.2, fun {z} f hf ↦ ?_⟩
  obtain ⟨z', g, s, hg, ⟨e⟩⟩ := hV.1.2 f hf
  let p : Σ a : K, { k : a ⟶ x // V k } := ⟨z', ⟨g, hg⟩⟩
  refine ⟨eS p, ?_⟩
  change ∃ s' : (eS.symm (eS p)).1 ⟶ z, Nonempty (s' ≫ f ≅ (eS.symm (eS p)).2.1)
  rw [eS.symm_apply_apply p]
  exact ⟨s, ⟨e⟩⟩

/-- Every `w'`-locally essentially small `2`-site `(K, J)` satisfying
`HasWeaklyInitialSliceSet.{w'} J` has `w'`-essentially small localization hom-categories
`Fraction (weakEquivalences J) x y`. -/
theorem essentiallySmall_fraction_weakEquivalences_of_wisc
    {K : Type u} [Bicategory.{w, v} K] [LocallyEssentiallySmall.{w'} K]
    {J : MorphismProperty K} [IsTwoSite J] (hJ : HasWeaklyInitialSliceSet.{w'} J) (x y : K) :
    EssentiallySmall.{w'} (Fraction (weakEquivalences J) x y) := by
  obtain ⟨V, hV⟩ := isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet hJ
  exact essentiallySmall_fraction_weakEquivalences J V hV x y

/-- If `J` satisfies condition WISC (`HasWeaklyInitialSliceSet.{w'} J`) on a strict `2`-category
`K`, then `laxSliceCover J` satisfies `HasWeaklyInitialSliceSet.{w'}` on `LaxSlice K X`. -/
theorem hasWeaklyInitialSliceSet_laxSliceCover {K : Type u} [Bicategory.{w, v} K]
    [Bicategory.Strict K] {X : K} {J : MorphismProperty K}
    (hJ : HasWeaklyInitialSliceSet.{w'} J) :
    HasWeaklyInitialSliceSet.{w'} (laxSliceCover (X := X) J) := by
  intro Z
  obtain ⟨I, u, q, hq, hinit⟩ := hJ Z.left
  refine ⟨I, fun i ↦ LaxSlice.liftPullbackObj (Y := Z) (q i),
    fun i ↦ LaxSlice.liftPullbackSnd (Y := Z) (q i),
    fun i ↦ ⟨hq i, LaxSlice.isIso_liftPullbackSnd_tri (q i)⟩,
    fun {W} w hw ↦ ?_⟩
  have : IsIso w.tri := hw.2
  obtain ⟨i, s₀, ⟨e⟩⟩ := hinit w.left hw.1
  let s : LaxSlice.liftPullbackObj (Y := Z) (q i) ⟶ W :=
    { left := s₀
      tri := (s₀ ◁ inv w.tri) ≫ (α_ s₀ w.left Z.hom).inv ≫ (e.hom ▷ Z.hom) }
  refine ⟨i, s, ⟨LaxSlice.isoMk e ?_⟩⟩
  change (e.hom ▷ Z.hom) ≫ 𝟙 (q i ≫ Z.hom) =
    (α_ s₀ w.left Z.hom).hom ≫ (s₀ ◁ w.tri) ≫
      (s₀ ◁ inv w.tri) ≫ (α_ s₀ w.left Z.hom).inv ≫ (e.hom ▷ Z.hom)
  rw [Category.comp_id, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

/-- If `J` satisfies condition WISC (`HasWeaklyInitialSliceSet.{w'} J`) on a strict `2`-category
`K`, then `pseudoSliceCover J` satisfies `HasWeaklyInitialSliceSet.{w'}` on `PseudoSlice K X`. -/
theorem hasWeaklyInitialSliceSet_pseudoSliceCover {K : Type u} [Bicategory.{w, v} K]
    [Bicategory.Strict K] {X : K} {J : MorphismProperty K}
    (hJ : HasWeaklyInitialSliceSet.{w'} J) :
    HasWeaklyInitialSliceSet.{w'} (pseudoSliceCover (X := X) J) := by
  intro Z
  obtain ⟨I, u, q, hq, hinit⟩ := hJ Z.left
  refine ⟨I, fun i ↦ PseudoSlice.liftPullbackObj (Y := Z) (q i),
    fun i ↦ PseudoSlice.liftPullbackSnd (Y := Z) (q i),
    fun i ↦ hq i,
    fun {W} w hw ↦ ?_⟩
  obtain ⟨i, s₀, ⟨e⟩⟩ := hinit w.left hw
  let s : PseudoSlice.liftPullbackObj (Y := Z) (q i) ⟶ W :=
    { left := s₀
      tri := whiskerLeftIso s₀ w.tri.symm ≪≫
        (α_ s₀ w.left Z.hom).symm ≪≫ whiskerRightIso e Z.hom }
  refine ⟨i, s, ⟨PseudoSlice.isoMk e ?_⟩⟩
  change (e.hom ▷ Z.hom) ≫ 𝟙 (q i ≫ Z.hom) =
    (α_ s₀ w.left Z.hom).hom ≫ (s₀ ◁ w.tri.hom) ≫
      (s₀ ◁ w.tri.inv) ≫ (α_ s₀ w.left Z.hom).inv ≫ (e.hom ▷ Z.hom)
  rw [Category.comp_id, ← whiskerLeft_comp_assoc, w.tri.hom_inv_id, whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

/-- When `(LaxSlice K X, laxSliceCover J)` is a `2`-site and `J` satisfies WISC, the weak
equivalences `weakEquivalences (laxSliceCover J)` admit a `w'`-locally small cofinal subclass. -/
theorem exists_isLocallySmallCofinalIn_weakEquivalences_laxSliceCover
    {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}
    {J : MorphismProperty K} [IsTwoSite (laxSliceCover (X := X) J)]
    (hJ : HasWeaklyInitialSliceSet.{w'} J) :
    ∃ V : MorphismProperty (LaxSlice K X),
      IsLocallySmallCofinalIn.{w'} V (weakEquivalences (laxSliceCover (X := X) J)) := by
  obtain ⟨V, hV⟩ :=
    isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet (hasWeaklyInitialSliceSet_laxSliceCover hJ)
  exact ⟨V, hV.trans_isCofinalIn (isCofinalIn_weakEquivalences _)⟩

/-- When `(PseudoSlice K X, pseudoSliceCover J)` is a `2`-site and `J` satisfies WISC, the weak
equivalences `weakEquivalences (pseudoSliceCover J)` admit a `w'`-locally small cofinal subclass. -/
theorem exists_isLocallySmallCofinalIn_weakEquivalences_pseudoSliceCover
    {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}
    {J : MorphismProperty K} [IsTwoSite (pseudoSliceCover (X := X) J)]
    (hJ : HasWeaklyInitialSliceSet.{w'} J) :
    ∃ V : MorphismProperty (PseudoSlice K X),
      IsLocallySmallCofinalIn.{w'} V (weakEquivalences (pseudoSliceCover (X := X) J)) := by
  obtain ⟨V, hV⟩ :=
    isLocallySmallCofinalIn_of_hasWeaklyInitialSliceSet
      (hasWeaklyInitialSliceSet_pseudoSliceCover hJ)
  exact ⟨V, hV.trans_isCofinalIn (isCofinalIn_weakEquivalences _)⟩

/-- If `S` is `w'`-locally small with pullbacks, `T` is a singleton pretopology on `S`, and
`internalCover T` satisfies `HasWeaklyInitialSliceSet.{w'}`, then every hom-category of the
localization of `LaxSlice (InternalCategory S) X` at
`weakEquivalences (laxSliceCover (internalCover T))` is `w'`-essentially small. -/
theorem essentiallySmall_fraction_laxSlice_internalCategory_of_wisc
    {S : Type u} [Category.{v} S] [HasPullbacks S] [LocallySmall.{w'} S]
    {T : MorphismProperty S} [IsSingletonPretopology T]
    (hJ : HasWeaklyInitialSliceSet.{w'} (internalCover T))
    (X : InternalCategory S) (Y Z : LaxSlice (InternalCategory S) X) :
    EssentiallySmall.{w'}
      (Fraction (weakEquivalences (laxSliceCover (X := X) (internalCover T))) Y Z) :=
  essentiallySmall_fraction_weakEquivalences_of_wisc
    (hasWeaklyInitialSliceSet_laxSliceCover hJ) Y Z

/-- If `S` is `w'`-locally small with pullbacks, `T` is a singleton pretopology on `S`, and
`internalCover T` satisfies `HasWeaklyInitialSliceSet.{w'}`, then every hom-category of the
localization of `PseudoSlice (InternalCategory S) X` at
`weakEquivalences (pseudoSliceCover (internalCover T))` is `w'`-essentially small. -/
theorem essentiallySmall_fraction_pseudoSlice_internalCategory_of_wisc
    {S : Type u} [Category.{v} S] [HasPullbacks S] [LocallySmall.{w'} S]
    {T : MorphismProperty S} [IsSingletonPretopology T]
    (hJ : HasWeaklyInitialSliceSet.{w'} (internalCover T))
    (X : InternalCategory S) (Y Z : PseudoSlice (InternalCategory S) X) :
    EssentiallySmall.{w'}
      (Fraction (weakEquivalences (pseudoSliceCover (X := X) (internalCover T))) Y Z) :=
  essentiallySmall_fraction_weakEquivalences_of_wisc
    (hasWeaklyInitialSliceSet_pseudoSliceCover hJ) Y Z

/-- If `S` is `w'`-locally small with pullbacks, `T` is a singleton pretopology on `S`, and
`internalGroupoidCover T` satisfies `HasWeaklyInitialSliceSet.{w'}`, then every hom-category of the
localization of `PseudoSlice (InternalGroupoid S) X` at
`weakEquivalences (pseudoSliceCover (internalGroupoidCover T))` is `w'`-essentially small. -/
theorem essentiallySmall_fraction_pseudoSlice_internalGroupoid_of_wisc
    {S : Type u} [Category.{v} S] [HasPullbacks S] [LocallySmall.{w'} S]
    {T : MorphismProperty S} [IsSingletonPretopology T]
    (hJ : HasWeaklyInitialSliceSet.{w'} (internalGroupoidCover T))
    (X : InternalGroupoid S) (Y Z : PseudoSlice (InternalGroupoid S) X) :
    EssentiallySmall.{w'}
      (Fraction (weakEquivalences (pseudoSliceCover (X := X) (internalGroupoidCover T))) Y Z) :=
  essentiallySmall_fraction_weakEquivalences_of_wisc
    (hasWeaklyInitialSliceSet_pseudoSliceCover hJ) Y Z

end WISC

/-! ### 5. Concrete Non-`(2,1)` Witness on `LaxSlice (InternalCategory Type) X` -/

section NonTwoOneWitness

attribute [local instance] isSingletonPretopology_surjective_type

private noncomputable abbrev unitCatInternal : InternalCategory Type where
  obj := PUnit
  mor := PUnit
  compDom := PUnit
  src := ↾fun _ ↦ PUnit.unit
  tgt := ↾fun _ ↦ PUnit.unit
  idMor := ↾fun _ ↦ PUnit.unit
  fst := ↾fun _ ↦ PUnit.unit
  snd := ↾fun _ ↦ PUnit.unit
  isPullback :=
    { w := rfl
      isLimit' := ⟨PullbackCone.IsLimit.mk rfl
        (fun _ ↦ ↾fun _ ↦ PUnit.unit)
        (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
        (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
        (fun _ _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩ }
  compMor := ↾fun _ ↦ PUnit.unit
  id_src := rfl
  id_tgt := rfl
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  comp_id_mor := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  assoc_mor := fun {_} _ _ _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

private noncomputable abbrev ptInternalFunctor (C : InternalCategory Type) (x : C.obj) :
    unitCatInternal ⟶ C where
  obj := ↾fun _ : PUnit ↦ x
  map := ↾fun _ : PUnit ↦ C.idMor x
  map_src := ConcreteCategory.hom_ext _ _ fun _ ↦ congr_hom C.id_src x
  map_tgt := ConcreteCategory.hom_ext _ _ fun _ ↦ congr_hom C.id_tgt x
  idMor_map := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  compMor_map := by
    let a : PUnit ⟶ C.mor := ↾fun _ : PUnit ↦ C.idMor x
    have ha : a ≫ C.src ≫ C.idMor = a :=
      ConcreteCategory.hom_ext _ _ fun _ ↦
        congrArg C.idMor (congr_hom C.id_src x)
    exact ((C.compGeneralized_congr ha.symm rfl _ _).trans (C.id_compGeneralized a)).symm

private noncomputable def ptInternalNatTrans (C : InternalCategory Type) (m : C.mor) {x y : C.obj}
    (hx : C.src m = x) (hy : C.tgt m = y) :
    ptInternalFunctor C x ⟶ ptInternalFunctor C y where
  app := ↾fun _ : PUnit ↦ m
  app_src := ConcreteCategory.hom_ext _ _ fun _ ↦ hx
  app_tgt := ConcreteCategory.hom_ext _ _ fun _ ↦ hy
  naturality := by
    let am : PUnit ⟶ C.mor := ↾fun _ : PUnit ↦ m
    have h₁ : (ptInternalFunctor C x).map = am ≫ C.src ≫ C.idMor :=
      ConcreteCategory.hom_ext _ _ fun _ ↦ congrArg C.idMor hx.symm
    have h₂ : (ptInternalFunctor C y).map = am ≫ C.tgt ≫ C.idMor :=
      ConcreteCategory.hom_ext _ _ fun _ ↦ congrArg C.idMor hy.symm
    exact (C.compGeneralized_congr h₁ rfl _ _).trans
      ((C.id_compGeneralized am).trans
        ((C.compGeneralized_id am).symm.trans (C.compGeneralized_congr rfl h₂.symm _ _)))

private lemma ptInternalFunctor_comp {W Z : InternalCategory Type} (w : W ⟶ Z) (x : W.obj) :
    ptInternalFunctor W x ≫ w = ptInternalFunctor Z (w.obj x) :=
  InternalFunctor.ext
    (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
    (ConcreteCategory.hom_ext _ _ fun _ ↦ congr_hom w.idMor_map x)

/-- On `InternalCategory Type`, the cover class `internalCover Surjective` induced by surjective
functions satisfies `HasWeaklyInitialSliceSet.{0}` (every slice over `Z` has the singleton `{𝟙 Z}`
as a weakly initial set). -/
theorem hasWeaklyInitialSliceSet_internalCover_surjective_type :
    HasWeaklyInitialSliceSet.{0}
      (internalCover (fun _ _ f ↦ Function.Surjective f : MorphismProperty Type)) := by
  let T : MorphismProperty Type := fun _ _ f ↦ Function.Surjective f
  intro Z
  refine ⟨PUnit.{1}, fun _ ↦ Z, fun _ ↦ 𝟙 Z, fun _ ↦ internalCover_id T Z, fun {W} w hw ↦ ?_⟩
  let s₀ : Z.obj → W.obj := Function.surjInv hw.2
  have hs₀ : ∀ z : Z.obj, w.obj (s₀ z) = z := Function.surjInv_eq hw.2
  have w_inj : ∀ {m₁ m₂ : W.mor},
      W.src m₁ = W.src m₂ → W.tgt m₁ = W.tgt m₂ → w.map m₁ = w.map m₂ → m₁ = m₂ := by
    intro m₁ m₂ hs ht hm
    let η₁ : ptInternalFunctor W (W.src m₁) ⟶ ptInternalFunctor W (W.tgt m₁) :=
      ptInternalNatTrans W m₁ rfl rfl
    let η₂ : ptInternalFunctor W (W.src m₁) ⟶ ptInternalFunctor W (W.tgt m₁) :=
      ptInternalNatTrans W m₂ hs.symm ht.symm
    have hηw : η₁ ▷ w = η₂ ▷ w :=
      InternalNatTrans.ext (ConcreteCategory.hom_ext _ _ fun _ ↦ hm)
    exact congr_hom (congrArg InternalNatTrans.app
      ((hw.1 unitCatInternal).2.map_injective hηw)) PUnit.unit
  let liftMor : ∀ n : Z.mor,
      { m : W.mor // W.src m = s₀ (Z.src n) ∧ W.tgt m = s₀ (Z.tgt n) ∧ w.map m = n } := fun n ↦ by
    have hx : ptInternalFunctor W (s₀ (Z.src n)) ≫ w = ptInternalFunctor Z (Z.src n) :=
      (ptInternalFunctor_comp w (s₀ (Z.src n))).trans
        (congrArg (ptInternalFunctor Z) (hs₀ (Z.src n)))
    have hy : ptInternalFunctor W (s₀ (Z.tgt n)) ≫ w = ptInternalFunctor Z (Z.tgt n) :=
      (ptInternalFunctor_comp w (s₀ (Z.tgt n))).trans
        (congrArg (ptInternalFunctor Z) (hs₀ (Z.tgt n)))
    let α : ptInternalFunctor W (s₀ (Z.src n)) ≫ w ⟶ ptInternalFunctor W (s₀ (Z.tgt n)) ≫ w :=
      eqToHom hx ≫ ptInternalNatTrans Z n rfl rfl ≫ eqToHom hy.symm
    let hsurj := (hw.1 unitCatInternal).1.map_surjective α
    let β := hsurj.choose
    have hβ : β ▷ w = α := hsurj.choose_spec
    refine ⟨β.app PUnit.unit, congr_hom β.app_src PUnit.unit, congr_hom β.app_tgt PUnit.unit, ?_⟩
    have happ := congr_hom (congrArg InternalNatTrans.app hβ) PUnit.unit
    rwa [InternalCategory.whiskerRight_app,
      InternalNatTrans.eqToHom_comp_comp_eqToHom_app hx hy.symm] at happ
  let s₁ : Z.mor → W.mor := fun n ↦ (liftMor n).1
  have hs₁_src : ∀ n, W.src (s₁ n) = s₀ (Z.src n) := fun n ↦ (liftMor n).2.1
  have hs₁_tgt : ∀ n, W.tgt (s₁ n) = s₀ (Z.tgt n) := fun n ↦ (liftMor n).2.2.1
  have hs₁_map : ∀ n, w.map (s₁ n) = n := fun n ↦ (liftMor n).2.2.2
  have hs₁_w : (↾s₁ : Z.mor ⟶ W.mor) ≫ w.map = 𝟙 Z.mor :=
    ConcreteCategory.hom_ext _ _ hs₁_map
  let s : Z ⟶ W :=
    { obj := ↾s₀
      map := ↾s₁
      map_src := ConcreteCategory.hom_ext _ _ hs₁_src
      map_tgt := ConcreteCategory.hom_ext _ _ hs₁_tgt
      idMor_map := ConcreteCategory.hom_ext _ _ fun z ↦ w_inj
        (by
          have hz₁ := congr_hom Z.id_src z
          have hw₁ := congr_hom W.id_src (s₀ z)
          simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply] at hz₁ hw₁ ⊢
          rw [hs₁_src, hz₁, hw₁])
        (by
          have hz₁ := congr_hom Z.id_tgt z
          have hw₁ := congr_hom W.id_tgt (s₀ z)
          simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply] at hz₁ hw₁ ⊢
          rw [hs₁_tgt, hz₁, hw₁])
        (by
          have hwm := congr_hom w.idMor_map (s₀ z)
          simp only [types_comp_apply, TypeCat.ofHom_apply] at hwm ⊢
          rw [hs₁_map, hwm, hs₀])
      compMor_map := by
        have hcomp_eq : Z.compGeneralized Z.fst Z.snd Z.isPullback.w = Z.compMor := by
          rw [InternalCategory.compGeneralized_def]
          have hid : Z.isPullback.lift Z.fst Z.snd Z.isPullback.w = 𝟙 Z.compDom :=
            Z.isPullback.hom_ext (by simp) (by simp)
          rw [hid, Category.id_comp]
        have hcompat : (Z.fst ≫ ↾s₁) ≫ W.tgt = (Z.snd ≫ ↾s₁) ≫ W.src := by
          rw [Category.assoc, show (↾s₁ : Z.mor ⟶ W.mor) ≫ W.tgt = Z.tgt ≫ ↾s₀ from
              ConcreteCategory.hom_ext _ _ hs₁_tgt,
            ← Category.assoc, Z.isPullback.w, Category.assoc,
            ← show (↾s₁ : Z.mor ⟶ W.mor) ≫ W.src = Z.src ≫ ↾s₀ from
              ConcreteCategory.hom_ext _ _ hs₁_src, Category.assoc]
        have hw_rhs :
            W.compGeneralized (Z.fst ≫ ↾s₁) (Z.snd ≫ ↾s₁) hcompat ≫ w.map = Z.compMor := by
          rw [w.compGeneralized_map]
          exact (Z.compGeneralized_congr
            (by rw [Category.assoc, hs₁_w, Category.comp_id])
            (by rw [Category.assoc, hs₁_w, Category.comp_id]) _ _).trans hcomp_eq
        refine ConcreteCategory.hom_ext _ _ fun q ↦ w_inj ?_ ?_ ?_
        · have hsrc_rhs := congr_hom
            (W.compGeneralized_src (Z.fst ≫ ↾s₁) (Z.snd ≫ ↾s₁) hcompat) q
          have hzc := congr_hom Z.comp_src q
          simp only [InternalCategory.compGeneralized_def, types_comp_apply,
            TypeCat.ofHom_apply] at hsrc_rhs hzc ⊢
          rw [hs₁_src, hzc, hsrc_rhs, hs₁_src]
        · have htgt_rhs := congr_hom
            (W.compGeneralized_tgt (Z.fst ≫ ↾s₁) (Z.snd ≫ ↾s₁) hcompat) q
          have hzc := congr_hom Z.comp_tgt q
          simp only [InternalCategory.compGeneralized_def, types_comp_apply,
            TypeCat.ofHom_apply] at htgt_rhs hzc ⊢
          rw [hs₁_tgt, hzc, htgt_rhs, hs₁_tgt]
        · have hmap_rhs := congr_hom hw_rhs q
          simp only [InternalCategory.compGeneralized_def, types_comp_apply,
            TypeCat.ofHom_apply] at hmap_rhs ⊢
          rw [hs₁_map, hmap_rhs] }
  have hsw : s ≫ w = 𝟙 Z :=
    InternalFunctor.ext (ConcreteCategory.hom_ext _ _ hs₀) hs₁_w
  exact ⟨PUnit.unit, s, ⟨eqToIso hsw⟩⟩

private abbrev SliceWalkMor : Type := { p : Bool × Bool // p.1 ≤ p.2 }

private noncomputable abbrev sliceWalkSrc : SliceWalkMor ⟶ Bool := ↾fun p ↦ p.1.1

private noncomputable abbrev sliceWalkTgt : SliceWalkMor ⟶ Bool := ↾fun p ↦ p.1.2

private lemma sliceWalkPullback :
    IsPullback
      (↾fun q : Types.PullbackObj sliceWalkTgt sliceWalkSrc ↦ q.1.1)
      (↾fun q : Types.PullbackObj sliceWalkTgt sliceWalkSrc ↦ q.1.2)
      sliceWalkTgt sliceWalkSrc where
  w := (Types.pullbackCone sliceWalkTgt sliceWalkSrc).condition
  isLimit' := ⟨(Types.pullbackLimitCone sliceWalkTgt sliceWalkSrc).isLimit⟩

private lemma sliceWalk_lift_fst {W : Type} (a b : W ⟶ SliceWalkMor)
    (hab : a ≫ sliceWalkTgt = b ≫ sliceWalkSrc) (w : W) :
    (sliceWalkPullback.lift a b hab w).1.1 = a w := by
  have h := congr_hom (sliceWalkPullback.lift_fst a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma sliceWalk_lift_snd {W : Type} (a b : W ⟶ SliceWalkMor)
    (hab : a ≫ sliceWalkTgt = b ≫ sliceWalkSrc) (w : W) :
    (sliceWalkPullback.lift a b hab w).1.2 = b w := by
  have h := congr_hom (sliceWalkPullback.lift_snd a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private noncomputable abbrev walkingArrowCatInternal : InternalCategory Type where
  obj := Bool
  mor := SliceWalkMor
  compDom := Types.PullbackObj sliceWalkTgt sliceWalkSrc
  src := sliceWalkSrc
  tgt := sliceWalkTgt
  idMor := ↾fun b : Bool ↦ ⟨(b, b), le_rfl⟩
  fst := ↾fun q ↦ q.1.1
  snd := ↾fun q ↦ q.1.2
  isPullback := sliceWalkPullback
  compMor := ↾fun q ↦ ⟨(q.1.1.1.1, q.1.2.1.2), by
    have h₁ : q.1.1.1.1 ≤ q.1.1.1.2 := q.1.1.2
    have h₂ : q.1.2.1.1 ≤ q.1.2.1.2 := q.1.2.2
    have hq : q.1.1.1.2 = q.1.2.1.1 := q.2
    exact le_trans h₁ (hq ▸ h₂)⟩
  id_src := rfl
  id_tgt := rfl
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    apply Subtype.ext
    simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply,
      sliceWalk_lift_fst, sliceWalk_lift_snd]
  comp_id_mor := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    apply Subtype.ext
    simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply,
      sliceWalk_lift_fst, sliceWalk_lift_snd]
  assoc_mor := fun {_} _ _ _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
    apply Subtype.ext
    simp only [types_comp_apply, TypeCat.ofHom_apply, sliceWalk_lift_fst, sliceWalk_lift_snd]

/-- Concrete non-`(2,1)` witness on `LaxSlice (InternalCategory Type) X` for the singleton
pretopology of surjective functions: there exists an internal category `X : InternalCategory Type`
for which `LaxSlice (InternalCategory Type) X` is a `0`-locally essentially small `2`-site admitting
a bicategory of fractions with `0`-essentially small localization hom-categories, strictly
containing `PseudoSlice` (via a `1`-morphism with non-invertible lax triangle) and possessing a
non-invertible `2`-morphism. -/
theorem exists_nonInvertible_laxSlice_internalCategory_twoSite :
    let T : MorphismProperty Type := fun _ _ f ↦ Function.Surjective f
    ∃ X : InternalCategory Type,
      IsTwoSite (laxSliceCover (X := X) (internalCover T)) ∧
        HasBicategoryOfFractions
          (weakEquivalences (laxSliceCover (X := X) (internalCover T))) ∧
        LocallyEssentiallySmall.{0} (LaxSlice (InternalCategory Type) X) ∧
        (∀ Y Z : LaxSlice (InternalCategory Type) X,
          EssentiallySmall.{0}
            (Fraction (weakEquivalences (laxSliceCover (X := X) (internalCover T))) Y Z)) ∧
        (∃ (Y Z : LaxSlice (InternalCategory Type) X) (f : Y ⟶ Z), ¬ IsIso f.tri) ∧
        (∃ (Y Z : LaxSlice (InternalCategory Type) X) (F G : Y ⟶ Z) (α : F ⟶ G),
          ¬ IsIso α) := by
  let T : MorphismProperty Type := fun _ _ f ↦ Function.Surjective f
  let X := walkingArrowCatInternal
  let cFalse := ptInternalFunctor X false
  let cTrue := ptInternalFunctor X true
  let α₀₁ : cFalse ⟶ cTrue :=
    ptInternalNatTrans X ⟨(false, true), by decide⟩ rfl rfl
  have hnotIso : ¬ IsIso α₀₁ := fun hIso ↦ by
    let β : cTrue ⟶ cFalse := inv α₀₁
    have hsrc : (β.app PUnit.unit).1.1 = true := by
      have h := congr_hom β.app_src PUnit.unit
      exact h
    have htgt : (β.app PUnit.unit).1.2 = false := by
      have h := congr_hom β.app_tgt PUnit.unit
      exact h
    have hle : (β.app PUnit.unit).1.1 ≤ (β.app PUnit.unit).1.2 := (β.app PUnit.unit).2
    rw [hsrc, htgt] at hle
    exact Bool.noConfusion (hle rfl)
  refine ⟨X, isTwoSite_laxSlice_internalCategory T X,
    hasBicategoryOfFractions_laxSlice_internalCategory T X,
    locallyEssentiallySmall_laxSlice_internalCategory.{0} X,
    essentiallySmall_fraction_laxSlice_internalCategory_of_wisc
      hasWeaklyInitialSliceSet_internalCover_surjective_type X, ?_, ?_⟩
  · let Y : LaxSlice (InternalCategory Type) X := ⟨unitCatInternal, cTrue⟩
    let Z : LaxSlice (InternalCategory Type) X := ⟨unitCatInternal, cFalse⟩
    let f : Y ⟶ Z := { left := 𝟙 unitCatInternal, tri := (λ_ cFalse).hom ≫ α₀₁ }
    refine ⟨Y, Z, f, fun htri ↦ hnotIso ?_⟩
    have : IsIso f.tri := htri
    have h_eq : α₀₁ = (λ_ cFalse).inv ≫ f.tri := by simp [f]
    rw [h_eq]
    infer_instance
  · let Y : LaxSlice (InternalCategory Type) X := ⟨unitCatInternal, cTrue⟩
    let Z : LaxSlice (InternalCategory Type) X := ⟨X, 𝟙 X⟩
    let F : Y ⟶ Z := { left := cFalse, tri := (ρ_ cFalse).hom ≫ α₀₁ }
    let G : Y ⟶ Z := { left := cTrue, tri := (ρ_ cTrue).hom }
    let α : F ⟶ G :=
      { left := α₀₁
        w := by
          change (α₀₁ ▷ 𝟙 X) ≫ (ρ_ cTrue).hom = (ρ_ cFalse).hom ≫ α₀₁
          rw [Bicategory.whiskerRight_id, Category.assoc, Category.assoc, Iso.inv_hom_id]
          exact congrArg ((ρ_ cFalse).hom ≫ ·) (Category.comp_id α₀₁) }
    refine ⟨Y, Z, F, G, α, fun hIso ↦ hnotIso ?_⟩
    have : IsIso α := hIso
    exact ⟨⟨(inv α).left,
      congrArg LaxSlice.TwoHom.left (IsIso.hom_inv_id (f := α)),
      congrArg LaxSlice.TwoHom.left (IsIso.inv_hom_id (f := α))⟩⟩

end NonTwoOneWitness

end Papers.arxiv_1402_7108
