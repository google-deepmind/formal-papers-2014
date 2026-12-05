module

public import PaperLib.CategoryTheory.Bicategory.Fractions.Basic
public import PaperLib.CategoryTheory.FiberedCategory.InternalBicategory
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Papers.arxiv_1402_7108.TwoSite

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Basic

/-!
# The `fpqc` Counterexample to Local Small Cofinality on Internal Groupoids of Schemes

This module formalizes Example 3.4 (`arXiv:1402.7108v2`, `main.tex`, Section 3): although
`InternalGroupoid Scheme.{u}` is `u`-locally essentially small and both the faithful-flat
quasi-compact morphism class `fpqcMorphism` (`Flat ⊓ Surjective ⊓ QuasiCompact`) and the
Vistoli-style singleton `fpqc` class `fpqcSingleton` (singleton coverings in Mathlib's
`Scheme.fpqcPrecoverage`) form singleton pretopologies inducing `2`-sites on
`InternalGroupoid Scheme.{u}`, neither `internalGroupoidCover` nor `weakEquivalences` admits a
`u`-locally small cofinal subclass. The proof establishes Stacks Project Tag `022A` unconditionally
in every universe `u` via transcendental field extensions `FractionRing (MvPolynomial (Set Ω) k)`
and Cantor's theorem, and lifts `1`-categorical coverings to `InternalGroupoid Scheme.{u}` via
Čech groupoids `cechInternalGroupoid` over discrete internal groupoids `discreteInternalGroupoid`.

## Main declarations

- `Papers.arxiv_1402_7108.discreteInternalGroupoid`,
  `Papers.arxiv_1402_7108.cechInternalGroupoid`,
  `Papers.arxiv_1402_7108.cechInternalGroupoidProj`,
  `Papers.arxiv_1402_7108.cechInternalGroupoidProj_postcomp_fullyFaithful`,
  `Papers.arxiv_1402_7108.cechInternalGroupoidProj_mem_internalGroupoidCover`: discrete internal
  groupoids, Čech kernel-pair groupoids `Y ×_X Y ⇉ Y`, and representably fully faithful covering
  projections `cechInternalGroupoid f ⟶ discreteInternalGroupoid X`.
- `Papers.arxiv_1402_7108.fpqcMorphism`,
  `Papers.arxiv_1402_7108.isSingletonPretopology_fpqcMorphism`,
  `Papers.arxiv_1402_7108.fpqcSingleton`,
  `Papers.arxiv_1402_7108.isSingletonPretopology_fpqcSingleton`,
  `Papers.arxiv_1402_7108.spec_algebraMap_mem_fpqcMorphism`: singleton `fpqc` pretopologies on
  `Scheme.{u}` (both EGA's `Flat ⊓ Surjective ⊓ QuasiCompact` and Vistoli's singleton
  `Scheme.fpqcPrecoverage` coverings) and membership of field-extension `Spec` maps.
- `Papers.arxiv_1402_7108.not_exists_locallySmall_cofinal_fpqcMorphism`: Stacks Project Tag
  `022A` showing no `u`-locally small subclass of surjective scheme morphisms is cofinal for
  `fpqcMorphism.{u}`.
- `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqc`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_weakEquivalences_fpqc`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqcSingleton`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_weakEquivalences_fpqcSingleton`:
  nonexistence of `u`-locally small cofinal subclasses for `J(fpqc)` and `W_{J(fpqc)}` on
  `InternalGroupoid Scheme.{u}`.

## Source correspondence

- Example 3.4 (`arXiv:1402.7108v2`, `main.tex`, Section 3, lines 680–684; Stacks Project
  Tag `022A`):
  `Papers.arxiv_1402_7108.fpqcMorphism`,
  `Papers.arxiv_1402_7108.isSingletonPretopology_fpqcMorphism`,
  `Papers.arxiv_1402_7108.fpqcSingleton`,
  `Papers.arxiv_1402_7108.isSingletonPretopology_fpqcSingleton`,
  `Papers.arxiv_1402_7108.not_exists_locallySmall_cofinal_fpqcMorphism`,
  `Papers.arxiv_1402_7108.locallyEssentiallySmall_internalGroupoid_scheme`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqc`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_weakEquivalences_fpqc`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqcSingleton`,
  `Papers.arxiv_1402_7108.not_exists_locallySmallCofinalIn_weakEquivalences_fpqcSingleton`.
-/

@[expose] public section

namespace Papers.arxiv_1402_7108

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category
  CategoryTheory.Limits AlgebraicGeometry

/-! ### 1. Discrete and Čech Internal Groupoids -/

section CechInternalGroupoid

universe v u

variable {S : Type u} [Category.{v} S]

/-- The discrete internal groupoid on an object `X : S`, whose object and morphism objects are `X`
and all structure morphisms are `𝟙 X`. -/
@[simps, implicit_reducible]
def discreteInternalGroupoid (X : S) : InternalGroupoid S where
  obj := X
  mor := X
  compDom := X
  src := 𝟙 X
  tgt := 𝟙 X
  idMor := 𝟙 X
  fst := 𝟙 X
  snd := 𝟙 X
  isPullback := IsPullback.id_horiz (𝟙 X)
  compMor := 𝟙 X
  id_src := Category.comp_id _
  id_tgt := Category.comp_id _
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := (InternalCategory.discrete X).id_comp_mor
  comp_id_mor := (InternalCategory.discrete X).comp_id_mor
  assoc_mor := (InternalCategory.discrete X).assoc_mor
  invMor := 𝟙 X
  inv_src := Category.comp_id _
  inv_tgt := Category.comp_id _
  inv_comp_mor := by
    rw [InternalCategory.compGeneralized_def]
    exact (IsPullback.id_horiz (𝟙 X)).lift_fst (𝟙 X) (𝟙 X) rfl |>
      fun h ↦ h.trans (Category.comp_id (𝟙 X)).symm
  comp_inv_mor := by
    rw [InternalCategory.compGeneralized_def]
    exact (IsPullback.id_horiz (𝟙 X)).lift_fst (𝟙 X) (𝟙 X) rfl |>
      fun h ↦ h.trans (Category.comp_id (𝟙 X)).symm

/-- Definitional unfolding of `discreteInternalGroupoid X`. -/
theorem discreteInternalGroupoid_def (X : S) :
    discreteInternalGroupoid X =
      { obj := X
        mor := X
        compDom := X
        src := 𝟙 X
        tgt := 𝟙 X
        idMor := 𝟙 X
        fst := 𝟙 X
        snd := 𝟙 X
        isPullback := IsPullback.id_horiz (𝟙 X)
        compMor := 𝟙 X
        id_src := Category.comp_id _
        id_tgt := Category.comp_id _
        comp_src := rfl
        comp_tgt := rfl
        id_comp_mor := (discreteInternalGroupoid X).id_comp_mor
        comp_id_mor := (discreteInternalGroupoid X).comp_id_mor
        assoc_mor := (discreteInternalGroupoid X).assoc_mor
        invMor := 𝟙 X
        inv_src := Category.comp_id _
        inv_tgt := Category.comp_id _
        inv_comp_mor := (discreteInternalGroupoid X).inv_comp_mor
        comp_inv_mor := (discreteInternalGroupoid X).comp_inv_mor } :=
  rfl

/-- Any `2`-morphism between `1`-morphisms into `discreteInternalGroupoid X` forces strict equality
of the underlying object morphisms. -/
theorem obj_eq_of_hom_discreteInternalGroupoid {H : InternalGroupoid S} {X : S}
    {F G : H ⟶ discreteInternalGroupoid X} (α : F ⟶ G) :
    F.obj = G.obj := by
  have hsrc : α.app = F.obj := (Category.comp_id α.app).symm.trans α.app_src
  have htgt : α.app = G.obj := (Category.comp_id α.app).symm.trans α.app_tgt
  exact hsrc.symm.trans htgt

section WithPullbacks

variable [HasPullbacks S] {Y X : S}

/-- The Čech (kernel-pair) internal groupoid `Y ×_X Y ⇉ Y` associated to a morphism `f : Y ⟶ X`
in a category `S` with pullbacks. -/
@[simps, implicit_reducible]
noncomputable def cechInternalGroupoid (f : Y ⟶ X) : InternalGroupoid S where
  obj := Y
  mor := Limits.pullback f f
  compDom := Limits.pullback (Limits.pullback.snd f f) (Limits.pullback.fst f f)
  src := Limits.pullback.fst f f
  tgt := Limits.pullback.snd f f
  idMor := Limits.pullback.lift (𝟙 Y) (𝟙 Y) rfl
  fst := Limits.pullback.fst (Limits.pullback.snd f f) (Limits.pullback.fst f f)
  snd := Limits.pullback.snd (Limits.pullback.snd f f) (Limits.pullback.fst f f)
  isPullback := IsPullback.of_hasPullback (Limits.pullback.snd f f) (Limits.pullback.fst f f)
  compMor :=
    Limits.pullback.lift
      (Limits.pullback.fst (Limits.pullback.snd f f) (Limits.pullback.fst f f) ≫
        Limits.pullback.fst f f)
      (Limits.pullback.snd (Limits.pullback.snd f f) (Limits.pullback.fst f f) ≫
        Limits.pullback.snd f f)
      (by
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
          Limits.pullback.condition, Category.assoc, Limits.pullback.condition, Category.assoc])
  id_src := Limits.pullback.lift_fst _ _ _
  id_tgt := Limits.pullback.lift_snd _ _ _
  comp_src := Limits.pullback.lift_fst _ _ _
  comp_tgt := Limits.pullback.lift_snd _ _ _
  id_comp_mor := Limits.pullback.hom_ext (by simp) (by simp)
  comp_id_mor := Limits.pullback.hom_ext (by simp) (by simp)
  assoc_mor := fun {_} _ _ _ _ _ ↦ Limits.pullback.hom_ext (by simp) (by simp)
  invMor := Limits.pullback.lift (Limits.pullback.snd f f) (Limits.pullback.fst f f)
    Limits.pullback.condition.symm
  inv_src := Limits.pullback.lift_fst _ _ _
  inv_tgt := Limits.pullback.lift_snd _ _ _
  inv_comp_mor := Limits.pullback.hom_ext
    (by simp [InternalCategory.compGeneralized_def])
    (by simp [InternalCategory.compGeneralized_def])
  comp_inv_mor := Limits.pullback.hom_ext
    (by simp [InternalCategory.compGeneralized_def])
    (by simp [InternalCategory.compGeneralized_def])

/-- Definitional unfolding of `cechInternalGroupoid f`. -/
theorem cechInternalGroupoid_def (f : Y ⟶ X) :
    cechInternalGroupoid f =
      { obj := Y
        mor := Limits.pullback f f
        compDom := Limits.pullback (Limits.pullback.snd f f) (Limits.pullback.fst f f)
        src := Limits.pullback.fst f f
        tgt := Limits.pullback.snd f f
        idMor := Limits.pullback.lift (𝟙 Y) (𝟙 Y) rfl
        fst := Limits.pullback.fst (Limits.pullback.snd f f) (Limits.pullback.fst f f)
        snd := Limits.pullback.snd (Limits.pullback.snd f f) (Limits.pullback.fst f f)
        isPullback := IsPullback.of_hasPullback (Limits.pullback.snd f f) (Limits.pullback.fst f f)
        compMor := (cechInternalGroupoid f).compMor
        id_src := (cechInternalGroupoid f).id_src
        id_tgt := (cechInternalGroupoid f).id_tgt
        comp_src := (cechInternalGroupoid f).comp_src
        comp_tgt := (cechInternalGroupoid f).comp_tgt
        id_comp_mor := (cechInternalGroupoid f).id_comp_mor
        comp_id_mor := (cechInternalGroupoid f).comp_id_mor
        assoc_mor := (cechInternalGroupoid f).assoc_mor
        invMor := (cechInternalGroupoid f).invMor
        inv_src := (cechInternalGroupoid f).inv_src
        inv_tgt := (cechInternalGroupoid f).inv_tgt
        inv_comp_mor := (cechInternalGroupoid f).inv_comp_mor
        comp_inv_mor := (cechInternalGroupoid f).comp_inv_mor } :=
  rfl

/-- The canonical projection `1`-morphism `cechInternalGroupoid f ⟶ discreteInternalGroupoid X`
induced by `f : Y ⟶ X`. -/
@[simps, implicit_reducible]
noncomputable def cechInternalGroupoidProj (f : Y ⟶ X) :
    cechInternalGroupoid f ⟶ discreteInternalGroupoid X where
  obj := f
  map := Limits.pullback.fst f f ≫ f
  map_src := Category.comp_id _
  map_tgt := (Category.comp_id _).trans Limits.pullback.condition
  idMor_map := by
    change Limits.pullback.lift (𝟙 Y) (𝟙 Y) rfl ≫ (Limits.pullback.fst f f ≫ f) = f ≫ 𝟙 X
    rw [Limits.pullback.lift_fst_assoc, Category.id_comp, Category.comp_id]
  compMor_map := by
    have hcond :
        ((cechInternalGroupoid f).fst ≫ Limits.pullback.fst f f ≫ f) ≫ 𝟙 X =
          ((cechInternalGroupoid f).snd ≫ Limits.pullback.fst f f ≫ f) ≫ 𝟙 X := by
      simp only [cechInternalGroupoid_fst, cechInternalGroupoid_snd, Category.comp_id]
      rw [Limits.pullback.condition, ← Category.assoc, Limits.pullback.condition,
        Category.assoc, Limits.pullback.condition]
    have hlift := (IsPullback.id_horiz (𝟙 X)).lift_fst
      ((cechInternalGroupoid f).fst ≫ Limits.pullback.fst f f ≫ f)
      ((cechInternalGroupoid f).snd ≫ Limits.pullback.fst f f ≫ f) hcond
    exact (Limits.pullback.lift_fst_assoc _ _ _ f).trans
      ((Category.assoc _ _ _).trans hlift.symm)

/-- Definitional unfolding of `cechInternalGroupoidProj f`. -/
theorem cechInternalGroupoidProj_def (f : Y ⟶ X) :
    cechInternalGroupoidProj f =
      { obj := f
        map := Limits.pullback.fst f f ≫ f
        map_src := (cechInternalGroupoidProj f).map_src
        map_tgt := (cechInternalGroupoidProj f).map_tgt
        idMor_map := (cechInternalGroupoidProj f).idMor_map
        compMor_map := (cechInternalGroupoidProj f).compMor_map } :=
  rfl

/-- Postcomposition with `cechInternalGroupoidProj f` is full and faithful for every internal
groupoid `A : InternalGroupoid S`. -/
theorem cechInternalGroupoidProj_postcomp_fullyFaithful (f : Y ⟶ X) (A : InternalGroupoid S) :
    (postcomp A (cechInternalGroupoidProj f)).Full ∧
      (postcomp A (cechInternalGroupoidProj f)).Faithful := by
  constructor
  · refine ⟨fun {g₁ g₂} β ↦ ?_⟩
    have hobj : g₁.obj ≫ f = g₂.obj ≫ f :=
      obj_eq_of_hom_discreteInternalGroupoid β
    let η : g₁ ⟶ g₂ :=
      { app := Limits.pullback.lift g₁.obj g₂.obj hobj
        app_src := Limits.pullback.lift_fst _ _ _
        app_tgt := Limits.pullback.lift_snd _ _ _
        naturality := Limits.pullback.hom_ext
          (by
            simp only [InternalCategory.compGeneralized_def, cechInternalGroupoid_compMor]
            simpa using g₁.map_src)
          (by
            simp only [InternalCategory.compGeneralized_def, cechInternalGroupoid_compMor]
            simpa using g₂.map_tgt.symm) }
    refine ⟨η, InternalNatTrans.ext ?_⟩
    change Limits.pullback.lift g₁.obj g₂.obj hobj ≫ (Limits.pullback.fst f f ≫ f) = β.app
    rw [Limits.pullback.lift_fst_assoc]
    exact ((Category.comp_id β.app).symm.trans β.app_src).symm
  · refine ⟨fun {g₁ g₂} η₁ η₂ _ ↦ InternalNatTrans.ext ?_⟩
    exact Limits.pullback.hom_ext
      (η₁.app_src.trans η₂.app_src.symm)
      (η₁.app_tgt.trans η₂.app_tgt.symm)

/-- Whenever `f : Y ⟶ X` belongs to `T`, its Čech groupoid projection belongs to
`internalGroupoidCover T`. -/
theorem cechInternalGroupoidProj_mem_internalGroupoidCover
    {T : MorphismProperty S} {f : Y ⟶ X} (hf : T f) :
    internalGroupoidCover T (cechInternalGroupoidProj f) :=
  ⟨cechInternalGroupoidProj_postcomp_fullyFaithful f, hf⟩

end WithPullbacks

end CechInternalGroupoid

/-! ### 2. Singleton `fpqc` Pretopologies on `Scheme` -/

section FpqcPretopologies

universe u

/-- The class of faithfully flat and quasi-compact (`fpqc`) morphisms of schemes:
`Flat ⊓ Surjective ⊓ QuasiCompact`. -/
def fpqcMorphism : MorphismProperty Scheme.{u} :=
  (@Flat ⊓ @Surjective ⊓ @QuasiCompact : MorphismProperty Scheme.{u})

/-- Definitional unfolding of `fpqcMorphism`. -/
theorem fpqcMorphism_def :
    fpqcMorphism.{u} = (@Flat ⊓ @Surjective ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
  rfl

/-- Characterization of `fpqcMorphism f`. -/
@[simp, grind =]
theorem fpqcMorphism_iff {Y X : Scheme.{u}} (f : Y ⟶ X) :
    fpqcMorphism f ↔ (Flat f ∧ Surjective f) ∧ QuasiCompact f :=
  Iff.rfl

/-- `fpqcMorphism` forms a singleton pretopology on `Scheme.{u}`. -/
instance isSingletonPretopology_fpqcMorphism : IsSingletonPretopology fpqcMorphism.{u} where
  id_mem _ := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  comp_mem {_ _ _ f g} hf hg := by
    have := hf.1.1; have := hf.1.2; have := hf.2
    have := hg.1.1; have := hg.1.2; have := hg.2
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  hasPullback _ _ _ := inferInstance
  pullback_mem {_ _ _ _ _ _ _ _} hpb ht :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Flat) hpb ht.1.1,
      MorphismProperty.of_isPullback (P := @Surjective) hpb ht.1.2⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) hpb ht.2⟩

/-- The Vistoli-style singleton `fpqc` morphism property on `Scheme.{u}`: morphisms `f : Y ⟶ X`
whose singleton presieve belongs to Mathlib's `Scheme.fpqcPrecoverage X` (flat surjective maps such
that every affine open of `X` is covered by finitely many images of quasi-compact opens of `Y`). -/
def fpqcSingleton : MorphismProperty Scheme.{u} :=
  fun _ X f ↦ Presieve.singleton f ∈ Scheme.fpqcPrecoverage X

/-- Definitional unfolding of `fpqcSingleton`. -/
theorem fpqcSingleton_def :
    fpqcSingleton.{u} = fun _ X f ↦ Presieve.singleton f ∈ Scheme.fpqcPrecoverage X :=
  rfl

/-- Characterization of `fpqcSingleton f`. -/
@[simp, grind =]
theorem fpqcSingleton_iff {Y X : Scheme.{u}} (f : Y ⟶ X) :
    fpqcSingleton f ↔ Presieve.singleton f ∈ Scheme.fpqcPrecoverage X :=
  Iff.rfl

/-- `fpqcSingleton` forms a singleton pretopology on `Scheme.{u}`. -/
instance isSingletonPretopology_fpqcSingleton : IsSingletonPretopology fpqcSingleton.{u} where
  id_mem X := Precoverage.mem_coverings_of_isIso (𝟙 X)
  comp_mem {_ _ _ f g} hf hg := by
    rw [fpqcSingleton_iff] at hf hg ⊢
    rw [← Presieve.ofArrows_pUnit.{0}] at hf hg
    have hcomp := Precoverage.comp_mem_coverings (J := Scheme.fpqcPrecoverage)
      (fun _ : PUnit.{1} ↦ g) hg (fun _ (_ : PUnit.{1}) ↦ f) (fun _ ↦ hf)
    have : Unique (Σ _ : PUnit.{1}, PUnit.{1}) := ⟨⟨⟨⟨⟩, ⟨⟩⟩⟩, fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl⟩
    rwa [Presieve.ofArrows_of_unique] at hcomp
  hasPullback _ _ _ := inferInstance
  pullback_mem {_ _ _ _ fst snd t f} hpb ht := by
    rw [fpqcSingleton_iff] at ht ⊢
    rw [← Presieve.ofArrows_pUnit.{0}] at ht
    have hmem := Precoverage.mem_coverings_of_isPullback (J := Scheme.fpqcPrecoverage)
      (fun _ : PUnit.{1} ↦ t) ht f (fun _ ↦ snd) (fun _ ↦ fst) (fun _ ↦ hpb.flip)
    rwa [Presieve.ofArrows_of_unique] at hmem

/-- Every faithfully flat quasi-compact morphism belongs to `fpqcSingleton`. -/
theorem fpqcMorphism_le_fpqcSingleton : fpqcMorphism.{u} ≤ fpqcSingleton.{u} := by
  intro _ _ f ⟨⟨_, _⟩, _⟩
  exact Scheme.Hom.singleton_mem_fpqcPrecoverage f

/-- Every morphism in `fpqcSingleton` is surjective. -/
theorem fpqcSingleton_le_surjective : fpqcSingleton.{u} ≤ @Surjective := by
  intro _ _ _ hf
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨_, _, ⟨⟨⟩⟩, y, hy⟩ := hf.2.1 x
  exact ⟨y, hy⟩

/-- For any field extension `K / k` in universe `u`, the induced affine morphism
`Spec K ⟶ Spec k` belongs to `fpqcMorphism`. -/
theorem spec_algebraMap_mem_fpqcMorphism {k K : Type u} [Field k] [Field K] [Algebra k K] :
    fpqcMorphism (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  refine ⟨⟨?_, ?_⟩, inferInstance⟩
  · rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · exact ⟨fun _ ↦ ⟨(default : PrimeSpectrum K), Subsingleton.elim _ _⟩⟩

end FpqcPretopologies

/-! ### 3. Stacks Project Tag 022A and Nonexistence of Locally Small Cofinal Classes -/

section Counterexample

universe u

private theorem not_exists_locallySmall_cofinal_fpqcMorphism_of_field
    (k : Type u) [Field k] (V : MorphismProperty Scheme.{u})
    (hVsurj : ∀ ⦃Y X : Scheme.{u}⦄ (g : Y ⟶ X), V g → Surjective g)
    (hVcof : ∀ ⦃Y X : Scheme.{u}⦄ (f : Y ⟶ X), fpqcMorphism f →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (s : Z ⟶ Y), V g ∧ s ≫ f = g)
    (hVsmall : ∀ X : Scheme.{u}, Small.{u} (Σ Z : Scheme.{u}, { g : Z ⟶ X // V g })) :
    False := by
  let X : Scheme.{u} := Spec (CommRingCat.of k)
  have : Small.{u} (Σ Z : Scheme.{u}, { g : Z ⟶ X // V g }) := hVsmall X
  let SV : Type u := Shrink.{u} (Σ Z : Scheme.{u}, { g : Z ⟶ X // V g })
  let eS : (Σ Z : Scheme.{u}, { g : Z ⟶ X // V g }) ≃ SV := equivShrink _
  let ZOf (a : SV) : Scheme.{u} := (eS.symm a).1
  let Ω : Type u := Σ (a : SV), Σ (z : ZOf a), (ZOf a).presheaf.stalk z
  let K : Type u := FractionRing (MvPolynomial (Set Ω) k)
  let f : Spec (CommRingCat.of K) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap k K))
  obtain ⟨Z, g, s, hg, -⟩ := hVcof f spec_algebraMap_mem_fpqcMorphism
  let a₀ : SV := eS ⟨Z, ⟨g, hg⟩⟩
  have hZ : ZOf a₀ = Z := congrArg Sigma.fst (eS.symm_apply_apply ⟨Z, ⟨g, hg⟩⟩)
  let isoZ : ZOf a₀ ≅ Z := eqToIso hZ
  have : Surjective g := hVsurj g hg
  have hsurj_g : Surjective (isoZ.hom ≫ g) := inferInstance
  obtain ⟨z, -⟩ := hsurj_g.surj (default : PrimeSpectrum k)
  let s' : ZOf a₀ ⟶ Spec (CommRingCat.of K) := isoZ.hom ≫ s
  let ψ : CommRingCat.of K ⟶ (ZOf a₀).presheaf.stalk z :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ s'.appTop ≫ (ZOf a₀).presheaf.germ ⊤ z trivial
  let emb : Set Ω → Ω := fun i ↦
    ⟨a₀, z, ψ.hom (algebraMap (MvPolynomial (Set Ω) k) K (MvPolynomial.X i))⟩
  have hemb : Function.Injective emb := by
    intro i j hij
    have h₁ : (⟨z, ψ.hom (algebraMap (MvPolynomial (Set Ω) k) K (MvPolynomial.X i))⟩ :
        Σ w : ZOf a₀, (ZOf a₀).presheaf.stalk w) =
        ⟨z, ψ.hom (algebraMap (MvPolynomial (Set Ω) k) K (MvPolynomial.X j))⟩ :=
      eq_of_heq (Sigma.mk.inj hij).2
    have h₂ : ψ.hom (algebraMap (MvPolynomial (Set Ω) k) K (MvPolynomial.X i)) =
        ψ.hom (algebraMap (MvPolynomial (Set Ω) k) K (MvPolynomial.X j)) :=
      eq_of_heq (Sigma.mk.inj h₁).2
    exact MvPolynomial.X_injective
      (IsFractionRing.injective (MvPolynomial (Set Ω) k) K (ψ.hom.injective h₂))
  have hle : Cardinal.mk (Set Ω) ≤ Cardinal.mk Ω := Cardinal.mk_le_of_injective hemb
  rw [Cardinal.mk_set] at hle
  exact not_lt_of_ge hle (Cardinal.cantor (Cardinal.mk Ω))

/-- **Stacks Project Tag 022A**: No `u`-locally small class `V` of surjective morphisms in
`Scheme.{u}` is cofinal for `fpqcMorphism.{u}`. -/
theorem not_exists_locallySmall_cofinal_fpqcMorphism
    (V : MorphismProperty Scheme.{u})
    (hVsurj : ∀ ⦃Y X : Scheme.{u}⦄ (g : Y ⟶ X), V g → Surjective g)
    (hVcof : ∀ ⦃Y X : Scheme.{u}⦄ (f : Y ⟶ X), fpqcMorphism f →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (s : Z ⟶ Y), V g ∧ s ≫ f = g)
    (hVsmall : ∀ X : Scheme.{u}, Small.{u} (Σ Z : Scheme.{u}, { g : Z ⟶ X // V g })) :
    False :=
  not_exists_locallySmall_cofinal_fpqcMorphism_of_field (ULift.{u} ℚ) V hVsurj hVcof hVsmall

/-- `InternalGroupoid Scheme.{u}` is `u`-locally essentially small. -/
instance locallyEssentiallySmall_internalGroupoid_scheme :
    LocallyEssentiallySmall.{u} (InternalGroupoid Scheme.{u}) where
  essentiallySmall_hom := essentiallySmall_hom_internalGroupoid

/-- For any singleton pretopology `T` on `Scheme.{u}` with `fpqcMorphism.{u} ≤ T` and
`T ≤ @Surjective`, the weak-equivalence class `weakEquivalences (internalGroupoidCover T)` on
`InternalGroupoid Scheme.{u}` admits no `u`-locally small cofinal subclass. -/
theorem not_exists_locallySmallCofinalIn_weakEquivalences_of_between_fpqc
    (T : MorphismProperty Scheme.{u}) [IsSingletonPretopology T]
    (hfpqc : fpqcMorphism.{u} ≤ T) (hsurj : T ≤ @Surjective) :
    ¬ ∃ V : MorphismProperty (InternalGroupoid Scheme.{u}),
      IsLocallySmallCofinalIn.{u} V (weakEquivalences (internalGroupoidCover T)) := by
  rintro ⟨V, ⟨hVle, hVcof⟩, hVsmall⟩
  let V₁ : MorphismProperty Scheme.{u} := fun Z X g ↦
    ∃ p : Σ C : InternalGroupoid Scheme.{u}, { G : C ⟶ discreteInternalGroupoid X // V G },
      (⟨p.1.obj, p.2.1.obj⟩ : Σ W : Scheme.{u}, (W ⟶ X)) = ⟨Z, g⟩
  refine not_exists_locallySmall_cofinal_fpqcMorphism V₁ ?_ ?_ ?_
  · rintro Z X g ⟨⟨C, ⟨G, hG⟩⟩, hp⟩
    cases hp
    obtain ⟨U, Q, S, hQ, ⟨α⟩⟩ := (hVle G hG).2
    have hSG : S.obj ≫ G.obj = Q.obj := obj_eq_of_hom_discreteInternalGroupoid α.hom
    have hQsurj : Surjective Q.obj := hsurj Q.obj hQ.2
    rw [← hSG] at hQsurj
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨u, hu⟩ := hQsurj.surj x
    exact ⟨S.obj u, by rwa [Scheme.Hom.comp_apply] at hu⟩
  · intro Y X f hf
    have hmem : weakEquivalences (internalGroupoidCover T) (cechInternalGroupoidProj f) :=
      le_weakEquivalences (internalGroupoidCover T) _
        (cechInternalGroupoidProj_mem_internalGroupoidCover (hfpqc f hf))
    obtain ⟨C, G, S, hG, ⟨α⟩⟩ := hVcof (cechInternalGroupoidProj f) hmem
    refine ⟨C.obj, G.obj, S.obj, ⟨⟨C, ⟨G, hG⟩⟩, rfl⟩, ?_⟩
    exact obj_eq_of_hom_discreteInternalGroupoid α.hom
  · intro X
    have : Small.{u}
        (Σ C : InternalGroupoid Scheme.{u}, { G : C ⟶ discreteInternalGroupoid X // V G }) :=
      hVsmall (discreteInternalGroupoid X)
    refine small_of_surjective
      (f := fun p :
          Σ C : InternalGroupoid Scheme.{u}, { G : C ⟶ discreteInternalGroupoid X // V G } ↦
        (⟨p.1.obj, ⟨p.2.1.obj, ⟨p, rfl⟩⟩⟩ : Σ Z : Scheme.{u}, { g : Z ⟶ X // V₁ g })) ?_
    rintro ⟨Z, ⟨g, ⟨p, hp⟩⟩⟩
    cases hp
    exact ⟨p, rfl⟩

/-- The `fpqc` weak-equivalence class `weakEquivalences (internalGroupoidCover fpqcMorphism.{u})`
on `InternalGroupoid Scheme.{u}` admits no `u`-locally small cofinal subclass, showing that
`(InternalGroupoid Scheme.{u}, internalGroupoidCover fpqcMorphism.{u})` fails the locally small
cofinality hypothesis of `essentiallySmall_fraction`. -/
theorem not_exists_locallySmallCofinalIn_weakEquivalences_fpqc :
    ¬ ∃ V : MorphismProperty (InternalGroupoid Scheme.{u}),
      IsLocallySmallCofinalIn.{u} V
        (weakEquivalences (internalGroupoidCover fpqcMorphism.{u})) :=
  not_exists_locallySmallCofinalIn_weakEquivalences_of_between_fpqc fpqcMorphism.{u}
    le_rfl (fun _ _ _ hf ↦ hf.1.2)

/-- The `fpqc` `2`-site coverage `internalGroupoidCover fpqcMorphism.{u}` on
`InternalGroupoid Scheme.{u}` admits no `u`-locally small cofinal subclass. -/
theorem not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqc :
    ¬ ∃ V : MorphismProperty (InternalGroupoid Scheme.{u}),
      IsLocallySmallCofinalIn.{u} V (internalGroupoidCover fpqcMorphism.{u}) := by
  rintro ⟨V, hV⟩
  exact not_exists_locallySmallCofinalIn_weakEquivalences_fpqc
    ⟨V, hV.trans_isCofinalIn (isCofinalIn_weakEquivalences _)⟩

/-- For Vistoli's singleton `fpqc` pretopology `fpqcSingleton`, the weak-equivalence class
`weakEquivalences (internalGroupoidCover fpqcSingleton.{u})` on `InternalGroupoid Scheme.{u}`
admits no `u`-locally small cofinal subclass. -/
theorem not_exists_locallySmallCofinalIn_weakEquivalences_fpqcSingleton :
    ¬ ∃ V : MorphismProperty (InternalGroupoid Scheme.{u}),
      IsLocallySmallCofinalIn.{u} V
        (weakEquivalences (internalGroupoidCover fpqcSingleton.{u})) :=
  not_exists_locallySmallCofinalIn_weakEquivalences_of_between_fpqc fpqcSingleton.{u}
    fpqcMorphism_le_fpqcSingleton fpqcSingleton_le_surjective

/-- For Vistoli's singleton `fpqc` pretopology `fpqcSingleton`, the `2`-site coverage
`internalGroupoidCover fpqcSingleton.{u}` on `InternalGroupoid Scheme.{u}` admits no `u`-locally
small cofinal subclass. -/
theorem not_exists_locallySmallCofinalIn_internalGroupoidCover_fpqcSingleton :
    ¬ ∃ V : MorphismProperty (InternalGroupoid Scheme.{u}),
      IsLocallySmallCofinalIn.{u} V (internalGroupoidCover fpqcSingleton.{u}) := by
  rintro ⟨V, hV⟩
  exact not_exists_locallySmallCofinalIn_weakEquivalences_fpqcSingleton
    ⟨V, hV.trans_isCofinalIn (isCofinalIn_weakEquivalences _)⟩

end Counterexample

end Papers.arxiv_1402_7108
