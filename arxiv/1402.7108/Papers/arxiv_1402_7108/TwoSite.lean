module

public import PaperLib.CategoryTheory.Bicategory.Fractions.Basic
public import PaperLib.CategoryTheory.Bicategory.Homotopy
public import PaperLib.CategoryTheory.FiberedCategory.InternalBicategory

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# 2-Sites, Weak Equivalences, and Bicategories of Fractions

This module formalizes fully faithful `1`-arrows, `2`-sites (fully faithful singleton coverages),
locally split `1`-arrows, weak equivalences, the theorem that every `2`-site admits a bicategory of
fractions at its weak equivalences, and the internal-category and internal-groupoid `2`-site
examples (including a concrete non-`(2,1)` witness on `InternalCategory Type`).

## Main declarations

- `Papers.arxiv_1402_7108.IsFFOneArrow`: representable full faithfulness of a `1`-morphism
  `q : u ⟶ x` (`∀ z, (postcomp z q).Full ∧ (postcomp z q).Faithful`), with `isFFOneArrow_def`,
  `isFFOneArrow_iff`, `isFFOneArrow_id`, `isFFOneArrow_comp`, `isFFOneArrow_of_iso`,
  `isFFOneArrow_of_isEquivalence`, `IsFFOneArrow.preimage`, `IsFFOneArrow.whiskerRight_preimage`,
  `IsFFOneArrow.whiskerRight_injective`, and `IsFFOneArrow.isIso_of_isIso_whiskerRight`.
- `Papers.arxiv_1402_7108.IsTwoSite`: class packaging a fully faithful singleton coverage
  `J : MorphismProperty K` on a bicategory `K`.
- `Papers.arxiv_1402_7108.IsLocallySplit`: `J`-local splitting of a `1`-morphism, with
  `isLocallySplit_def`, `isLocallySplit_iff`, `isLocallySplit_of_mem`,
  `isLocallySplit_of_isEquivalence`, `isLocallySplit_comp`, and `isLocallySplit_of_iso`.
- `Papers.arxiv_1402_7108.weakEquivalences`: the class `W_J` of weak equivalences (representably
  fully faithful and `J`-locally split `1`-morphisms), with `weakEquivalences_def`,
  `weakEquivalences_iff`, `le_weakEquivalences`, and `isCofinalIn_weakEquivalences`.
- `Papers.arxiv_1402_7108.hasBicategoryOfFractions_weakEquivalences`: every `2`-site `(K, J)`
  admits a bicategory of fractions at `weakEquivalences J` (`BF1`–`BF4`).
- `Papers.arxiv_1402_7108.isTwoSite_internalCover`,
  `Papers.arxiv_1402_7108.isTwoSite_internalGroupoidCover`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_internalCover_weakEquivalences`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_internalGroupoidCover_weakEquivalences`,
  `Papers.arxiv_1402_7108.exists_nonInvertible_twoCell_internalCategory_twoSite`: internal
  category and internal groupoid `2`-sites from any singleton pretopology on a category with
  pullbacks, together with a concrete non-`(2,1)` witness on `InternalCategory Type`.

## Source correspondence

- Definition 2.1 (`arXiv:1402.7108v2`, `main.tex`, Section 2):
  `Papers.arxiv_1402_7108.IsFFOneArrow`, `Papers.arxiv_1402_7108.IsTwoSite`.
- Definition 2.2 (`arXiv:1402.7108v2`, `main.tex`, Section 2):
  `Papers.arxiv_1402_7108.IsLocallySplit`, `Papers.arxiv_1402_7108.weakEquivalences`,
  `Papers.arxiv_1402_7108.le_weakEquivalences`,
  `Papers.arxiv_1402_7108.isCofinalIn_weakEquivalences`.
- Example 2.3 (`arXiv:1402.7108v2`, `main.tex`, Section 2):
  `Papers.arxiv_1402_7108.isTwoSite_internalCover`,
  `Papers.arxiv_1402_7108.isTwoSite_internalGroupoidCover`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_internalCover_weakEquivalences`,
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_internalGroupoidCover_weakEquivalences`,
  `Papers.arxiv_1402_7108.exists_nonInvertible_twoCell_internalCategory_twoSite`.
- Theorem 3.1 and Eq. (2.1) (`arXiv:1402.7108v2`, `main.tex`, Section 3):
  `Papers.arxiv_1402_7108.hasBicategoryOfFractions_weakEquivalences`.
-/

@[expose] public section

namespace Papers.arxiv_1402_7108

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category
  CategoryTheory.Limits CategoryTheory.ConcreteCategory

universe w v u

/-! ### 1. Representably Fully Faithful `1`-Arrows -/

section FFOneArrows

variable {K : Type u} [Bicategory.{w, v} K]

/-- A `1`-morphism `q : u ⟶ x` in a bicategory `K` is an *ff `1`-arrow* (representably fully
faithful) if postcomposition `postcomp z q : (z ⟶ u) ⥤ (z ⟶ x)` is full and faithful for every
object `z : K`. -/
def IsFFOneArrow {u x : K} (q : u ⟶ x) : Prop :=
  ∀ z : K, (postcomp z q).Full ∧ (postcomp z q).Faithful

/-- Definitional unfolding of `IsFFOneArrow q`. -/
theorem isFFOneArrow_def {u x : K} (q : u ⟶ x) :
    IsFFOneArrow q = ∀ z : K, (postcomp z q).Full ∧ (postcomp z q).Faithful :=
  rfl

/-- Characterization of `IsFFOneArrow q`. -/
@[simp, grind =]
theorem isFFOneArrow_iff {u x : K} (q : u ⟶ x) :
    IsFFOneArrow q ↔ ∀ z : K, (postcomp z q).Full ∧ (postcomp z q).Faithful :=
  Iff.rfl

/-- Every identity `1`-morphism is an ff `1`-arrow. -/
theorem isFFOneArrow_id (x : K) : IsFFOneArrow (𝟙 x) := by
  intro z
  constructor
  · refine ⟨fun {f g} (α : f ≫ 𝟙 x ⟶ g ≫ 𝟙 x) ↦ ⟨(ρ_ f).inv ≫ α ≫ (ρ_ g).hom, ?_⟩⟩
    change ((ρ_ f).inv ≫ α ≫ (ρ_ g).hom) ▷ 𝟙 x = α
    rw [whiskerRight_id, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  · refine ⟨fun {f g} η θ h ↦ ?_⟩
    change η ▷ 𝟙 x = θ ▷ 𝟙 x at h
    rw [whiskerRight_id, whiskerRight_id] at h
    have h' := congrArg (fun k ↦ (ρ_ f).inv ≫ k ≫ (ρ_ g).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'

/-- Horizontal composites of ff `1`-arrows are ff `1`-arrows. -/
theorem isFFOneArrow_comp {u v x : K} {p : u ⟶ v} {q : v ⟶ x}
    (hp : IsFFOneArrow p) (hq : IsFFOneArrow q) : IsFFOneArrow (p ≫ q) := by
  intro z
  constructor
  · refine ⟨fun {f g} (γ : f ≫ (p ≫ q) ⟶ g ≫ (p ≫ q)) ↦ ?_⟩
    let γ' : (f ≫ p) ≫ q ⟶ (g ≫ p) ≫ q := (α_ f p q).hom ≫ γ ≫ (α_ g p q).inv
    obtain ⟨β, hβ⟩ := (hq z).1.map_surjective γ'
    obtain ⟨η, hη⟩ := (hp z).1.map_surjective β
    refine ⟨η, ?_⟩
    change η ▷ (p ≫ q) = γ
    have hη' : η ▷ p = β := hη
    have hβ' : β ▷ q = γ' := hβ
    rw [whiskerRight_comp, hη', hβ']
    dsimp only [γ']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  · refine ⟨fun {f g} η θ h ↦ ?_⟩
    change η ▷ (p ≫ q) = θ ▷ (p ≫ q) at h
    rw [whiskerRight_comp, whiskerRight_comp] at h
    have h' := congrArg (fun k ↦ (α_ f p q).hom ≫ k ≫ (α_ g p q).inv) h
    have h₁ : (η ▷ p) ▷ q = (θ ▷ p) ▷ q := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'
    exact (hp z).2.map_injective ((hq z).2.map_injective h₁)

/-- FF `1`-arrows are closed under `2`-isomorphism. -/
theorem isFFOneArrow_of_iso {u x : K} {p q : u ⟶ x} (hp : IsFFOneArrow p) (e : p ≅ q) :
    IsFFOneArrow q := by
  intro z
  constructor
  · refine ⟨fun {f g} (α : f ≫ q ⟶ g ≫ q) ↦ ?_⟩
    let α' : f ≫ p ⟶ g ≫ p := (f ◁ e.hom) ≫ α ≫ (g ◁ e.inv)
    obtain ⟨β, hβ⟩ := (hp z).1.map_surjective α'
    refine ⟨β, ?_⟩
    change β ▷ q = α
    have hβ' : β ▷ p = α' := hβ
    have hx := whisker_exchange β e.hom
    have h₁ : (f ◁ e.hom) ≫ (β ▷ q) = (f ◁ e.hom) ≫ α := by
      calc
        (f ◁ e.hom) ≫ (β ▷ q) = (β ▷ p) ≫ (g ◁ e.hom) := hx
        _ = (f ◁ e.hom) ≫ α ≫ (g ◁ e.inv) ≫ (g ◁ e.hom) := by
          rw [hβ']
          simp only [α', Category.assoc]
        _ = (f ◁ e.hom) ≫ α := by
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    exact (cancel_epi (f ◁ e.hom)).mp h₁
  · refine ⟨fun {f g} η θ h ↦ ?_⟩
    change η ▷ q = θ ▷ q at h
    have h' : (η ▷ p) ≫ (g ◁ e.hom) = (θ ▷ p) ≫ (g ◁ e.hom) := by
      rw [← whisker_exchange, ← whisker_exchange, h]
    exact (hp z).2.map_injective ((cancel_mono (g ◁ e.hom)).mp h')

/-- Every internal equivalence in a bicategory is an ff `1`-arrow. -/
theorem isFFOneArrow_of_isEquivalence {u x : K} {q : u ⟶ x} (hq : IsEquivalence q) :
    IsFFOneArrow q := by
  intro z
  have : (postcomp z q).IsEquivalence := postcomp_isEquivalence z q
  exact ⟨inferInstance, inferInstance⟩

namespace IsFFOneArrow

/-- Chosen preimage `f ⟶ g` of a `2`-morphism `α : f ≫ q ⟶ g ≫ q` along an ff `1`-arrow `q`. -/
noncomputable def preimage {z u x : K} {q : u ⟶ x} (hq : IsFFOneArrow q)
    {f g : z ⟶ u} (α : f ≫ q ⟶ g ≫ q) : f ⟶ g :=
  Classical.choose ((hq z).1.map_surjective α)

/-- Right whiskering `hq.preimage α` by `q` recovers `α`. -/
@[simp]
theorem whiskerRight_preimage {z u x : K} {q : u ⟶ x} (hq : IsFFOneArrow q)
    {f g : z ⟶ u} (α : f ≫ q ⟶ g ≫ q) :
    hq.preimage α ▷ q = α :=
  Classical.choose_spec ((hq z).1.map_surjective α)

/-- Right whiskering by an ff `1`-arrow `q` is injective on `2`-morphisms. -/
theorem whiskerRight_injective {z u x : K} {q : u ⟶ x} (hq : IsFFOneArrow q)
    {f g : z ⟶ u} {β₁ β₂ : f ⟶ g} (h : β₁ ▷ q = β₂ ▷ q) : β₁ = β₂ :=
  (hq z).2.map_injective h

/-- Right whiskering by an ff `1`-arrow reflects isomorphisms of `2`-morphisms. -/
theorem isIso_of_isIso_whiskerRight {z u x : K} {q : u ⟶ x} (hq : IsFFOneArrow q)
    {f g : z ⟶ u} (β : f ⟶ g) (h : IsIso (β ▷ q)) : IsIso β := by
  refine ⟨⟨hq.preimage (inv (β ▷ q)), ?_, ?_⟩⟩
  · apply hq.whiskerRight_injective
    rw [comp_whiskerRight, whiskerRight_preimage, IsIso.hom_inv_id, id_whiskerRight]
  · apply hq.whiskerRight_injective
    rw [comp_whiskerRight, whiskerRight_preimage, IsIso.inv_hom_id, id_whiskerRight]

end IsFFOneArrow

end FFOneArrows

/-! ### 2. `2`-Sites, Local Splitting, and Weak Equivalences -/

section TwoSiteAndWeakEquivalences

variable {K : Type u} [Bicategory.{w, v} K]

/-- A *fully faithful singleton coverage* (or *`2`-site* structure) on a bicategory `K` is a class
`J : MorphismProperty K` of `1`-morphisms containing identities, closed under composition, admitting
`2`-commutative squares along arbitrary `1`-morphisms with opposite leg in `J`, and consisting of
representably fully faithful `1`-arrows. -/
class IsTwoSite (J : MorphismProperty K) : Prop where
  /-- Every identity `1`-morphism belongs to `J`. -/
  id_mem : ∀ x : K, J (𝟙 x)
  /-- `J` is closed under horizontal composition. -/
  comp_mem : ∀ ⦃x y z : K⦄ {f : x ⟶ y} {g : y ⟶ z}, J f → J g → J (f ≫ g)
  /-- Every cospan with one leg `q ∈ J` completes to a `2`-commutative square whose opposite leg
  belongs to `J`. -/
  pullback_exists : ∀ ⦃u x y : K⦄ (q : u ⟶ x) (f : y ⟶ x), J q →
    ∃ (v : K) (k : v ⟶ y) (h : v ⟶ u), J k ∧ Nonempty (h ≫ q ≅ k ≫ f)
  /-- Every `1`-morphism in `J` is an ff `1`-arrow. -/
  isFF : ∀ ⦃u x : K⦄ {q : u ⟶ x}, J q → IsFFOneArrow q

/-- A `1`-morphism `f : x ⟶ y` is *`J`-locally split* if there exist a `1`-morphism `q : u ⟶ y` in
`J` and a `1`-morphism `s : u ⟶ x` with `s ≫ f ≅ q`. -/
def IsLocallySplit (J : MorphismProperty K) {x y : K} (f : x ⟶ y) : Prop :=
  ∃ (u : K) (q : u ⟶ y) (s : u ⟶ x), J q ∧ Nonempty (s ≫ f ≅ q)

/-- Definitional unfolding of `IsLocallySplit J f`. -/
theorem isLocallySplit_def (J : MorphismProperty K) {x y : K} (f : x ⟶ y) :
    IsLocallySplit J f =
      (∃ (u : K) (q : u ⟶ y) (s : u ⟶ x), J q ∧ Nonempty (s ≫ f ≅ q)) :=
  rfl

/-- Characterization of `IsLocallySplit J f`. -/
@[simp, grind =]
theorem isLocallySplit_iff (J : MorphismProperty K) {x y : K} (f : x ⟶ y) :
    IsLocallySplit J f ↔ ∃ (u : K) (q : u ⟶ y) (s : u ⟶ x), J q ∧ Nonempty (s ≫ f ≅ q) :=
  Iff.rfl

/-- Every `1`-morphism in `J` is `J`-locally split. -/
theorem isLocallySplit_of_mem {J : MorphismProperty K} {x y : K} {f : x ⟶ y} (hf : J f) :
    IsLocallySplit J f :=
  ⟨x, f, 𝟙 x, hf, ⟨λ_ f⟩⟩

/-- Every internal equivalence is `J`-locally split whenever `J` contains all identities (in
particular for every `2`-site `J`). -/
theorem isLocallySplit_of_isEquivalence (J : MorphismProperty K) [IsTwoSite J]
    {x y : K} {f : x ⟶ y} (hf : IsEquivalence f) : IsLocallySplit J f :=
  ⟨y, 𝟙 y, IsEquivalence.inv f, IsTwoSite.id_mem y, ⟨(IsEquivalence.asEquivalence f).counit⟩⟩

/-- Horizontal composites of `J`-locally split `1`-morphisms are `J`-locally split in a `2`-site. -/
theorem isLocallySplit_comp {J : MorphismProperty K} [IsTwoSite J]
    {x y z : K} {f : x ⟶ y} {g : y ⟶ z}
    (hf : IsLocallySplit J f) (hg : IsLocallySplit J g) :
    IsLocallySplit J (f ≫ g) := by
  obtain ⟨u, q, t, hq, ⟨eq_⟩⟩ := hf
  obtain ⟨v, p, s, hp, ⟨ep⟩⟩ := hg
  obtain ⟨w, k, h, hk, ⟨e⟩⟩ := IsTwoSite.pullback_exists q s hq
  refine ⟨w, k ≫ p, h ≫ t, IsTwoSite.comp_mem hk hp, ⟨?_⟩⟩
  exact (α_ h t (f ≫ g)).trans <|
    ((α_ t f g).symm |> whiskerLeftIso h).trans <|
    (whiskerLeftIso h (whiskerRightIso eq_ g)).trans <|
    ((α_ h q g).symm).trans <|
    (whiskerRightIso e g).trans <|
    (α_ k s g).trans <|
    whiskerLeftIso k ep

/-- `J`-local splitting is closed under `2`-isomorphism. -/
theorem isLocallySplit_of_iso {J : MorphismProperty K} {x y : K} {f g : x ⟶ y}
    (hf : IsLocallySplit J f) (e : f ≅ g) : IsLocallySplit J g := by
  obtain ⟨u, q, s, hq, ⟨eq_⟩⟩ := hf
  exact ⟨u, q, s, hq, ⟨whiskerLeftIso s e.symm ≪≫ eq_⟩⟩

/-- The class `W_J` of *weak equivalences* associated to `J : MorphismProperty K`: `1`-morphisms
that are both representably fully faithful (`IsFFOneArrow`) and `J`-locally split
(`IsLocallySplit J`). -/
def weakEquivalences (J : MorphismProperty K) : MorphismProperty K :=
  fun _ _ f ↦ IsFFOneArrow f ∧ IsLocallySplit J f

/-- Definitional unfolding of `weakEquivalences J f`. -/
theorem weakEquivalences_def (J : MorphismProperty K) {x y : K} (f : x ⟶ y) :
    weakEquivalences J f = (IsFFOneArrow f ∧ IsLocallySplit J f) :=
  rfl

/-- Characterization of `weakEquivalences J f`. -/
@[simp, grind =]
theorem weakEquivalences_iff (J : MorphismProperty K) {x y : K} (f : x ⟶ y) :
    weakEquivalences J f ↔ IsFFOneArrow f ∧ IsLocallySplit J f :=
  Iff.rfl

/-- Every covering `1`-morphism in a `2`-site `J` is a weak equivalence. -/
theorem le_weakEquivalences (J : MorphismProperty K) [IsTwoSite J] :
    J ≤ weakEquivalences J :=
  fun _ _ _ hf ↦ ⟨IsTwoSite.isFF hf, isLocallySplit_of_mem hf⟩

/-- In any `2`-site `(K, J)`, the coverage `J` is cofinal in `weakEquivalences J`. -/
theorem isCofinalIn_weakEquivalences (J : MorphismProperty K) [IsTwoSite J] :
    IsCofinalIn J (weakEquivalences J) :=
  ⟨le_weakEquivalences J, fun _ _ _ hf ↦ hf.2⟩

end TwoSiteAndWeakEquivalences

/-! ### 3. Bicategories of Fractions for `2`-Sites -/

section BicategoryOfFractions

variable {K : Type u} [Bicategory.{w, v} K]

/-- Every `2`-site `(K, J)` admits a bicategory of fractions at its class `weakEquivalences J` of
weak equivalences. -/
instance hasBicategoryOfFractions_weakEquivalences (J : MorphismProperty K) [IsTwoSite J] :
    HasBicategoryOfFractions (weakEquivalences J) where
  bf1 {_ _} f hf :=
    ⟨isFFOneArrow_of_isEquivalence hf, isLocallySplit_of_isEquivalence J hf⟩
  bf2_comp {_ _ _ _ _} hf hg :=
    ⟨isFFOneArrow_comp hf.1 hg.1, isLocallySplit_comp hf.2 hg.2⟩
  bf2_iso {_ _ _ _} hf := fun ⟨e⟩ ↦
    ⟨isFFOneArrow_of_iso hf.1 e, isLocallySplit_of_iso hf.2 e⟩
  bf3 {a' a c} w f hw := by
    obtain ⟨u, q, s, hq, ⟨eq_⟩⟩ := hw.2
    obtain ⟨p, v, h, hv, ⟨e⟩⟩ := IsTwoSite.pullback_exists q f hq
    refine ⟨p, v, h ≫ s, le_weakEquivalences J _ hv, ⟨?_⟩⟩
    exact α_ h s w ≪≫ whiskerLeftIso h eq_ ≪≫ e
  bf4 {x y z} f g w hw α := by
    let β₀ : f ⟶ g := hw.1.preimage α
    have hβ₀ : β₀ ▷ w = α := hw.1.whiskerRight_preimage α
    let β : 𝟙 x ≫ f ⟶ 𝟙 x ≫ g := (λ_ f).hom ≫ β₀ ≫ (λ_ g).inv
    refine ⟨x, 𝟙 x, β, le_weakEquivalences J _ (IsTwoSite.id_mem x), ?_, ?_, ?_⟩
    · dsimp only [β]
      rw [id_whiskerLeft, ← hβ₀]
      simp only [comp_whiskerRight, Category.assoc]
      bicategory
    · intro hα
      have : IsIso (β₀ ▷ w) := by rwa [hβ₀]
      have : IsIso β₀ := hw.1.isIso_of_isIso_whiskerRight β₀ inferInstance
      dsimp only [β]
      infer_instance
    · intro t' v' β' hv' hβ'
      have hβ'_eq : β' = v' ◁ β₀ := by
        apply hw.1.whiskerRight_injective
        have h₁ : (v' ◁ β₀) ▷ w = (α_ v' f w).hom ≫ (v' ◁ (β₀ ▷ w)) ≫ (α_ v' g w).inv := by
          bicategory
        rw [h₁, hβ₀, hβ']
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      let ε : v' ≫ 𝟙 x ≅ 𝟙 t' ≫ v' := ρ_ v' ≪≫ (λ_ v').symm
      refine ⟨t', v', 𝟙 t', ε,
        ⟨isFFOneArrow_comp hv'.1 (isFFOneArrow_id x),
          isLocallySplit_comp hv'.2 (isLocallySplit_of_mem (IsTwoSite.id_mem x))⟩,
        ⟨isFFOneArrow_comp (isFFOneArrow_id t') hv'.1,
          isLocallySplit_comp (isLocallySplit_of_mem (IsTwoSite.id_mem t')) hv'.2⟩, ?_⟩
      dsimp only [ε, β]
      rw [hβ'_eq]
      simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      bicategory

end BicategoryOfFractions

/-! ### 4. Internal Category and Internal Groupoid `2`-Sites -/

section InternalExamples

variable {S : Type u} [Category.{v} S]

/-- For any singleton pretopology `T` on a category `S` with pullbacks, the class `internalCover T`
makes `InternalCategory S` into a `2`-site. -/
instance isTwoSite_internalCover [HasPullbacks S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    IsTwoSite (internalCover T) where
  id_mem := internalCover_id T
  comp_mem := fun {_ _ _ _ _} h₁ h₂ ↦ internalCover_comp T h₁ h₂
  pullback_exists := fun {_ _ _} q f hq ↦
    ⟨InternalCategory.pullback q f, InternalCategory.pullbackSnd q f,
      InternalCategory.pullbackFst q f, internalCover_pullbackSnd T f hq,
      ⟨eqToIso (InternalCategory.pullback_condition q f)⟩⟩
  isFF := fun {_ _ _} hq ↦ hq.1

/-- For any singleton pretopology `T` on a category `S` with pullbacks, the class
`internalGroupoidCover T` makes `InternalGroupoid S` into a `2`-site. -/
instance isTwoSite_internalGroupoidCover [HasPullbacks S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    IsTwoSite (internalGroupoidCover T) where
  id_mem := internalGroupoidCover_id T
  comp_mem := fun {_ _ _ _ _} h₁ h₂ ↦ internalGroupoidCover_comp T h₁ h₂
  pullback_exists := fun {_ _ _} q f hq ↦
    ⟨InternalGroupoid.pullback q f, InternalGroupoid.pullbackSnd q f,
      InternalGroupoid.pullbackFst q f, internalGroupoidCover_pullbackSnd T f hq,
      ⟨eqToIso (InternalGroupoid.pullback_condition q f)⟩⟩
  isFF := fun {_ _ _} hq ↦ hq.1

/-- `InternalCategory S` admits a bicategory of fractions at `weakEquivalences (internalCover T)`
for any singleton pretopology `T` on a category `S` with pullbacks. -/
theorem hasBicategoryOfFractions_internalCover_weakEquivalences [HasPullbacks S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    HasBicategoryOfFractions (weakEquivalences (internalCover T)) :=
  inferInstance

/-- `InternalGroupoid S` admits a bicategory of fractions at
`weakEquivalences (internalGroupoidCover T)` for any singleton pretopology `T` on a category `S`
with pullbacks. -/
theorem hasBicategoryOfFractions_internalGroupoidCover_weakEquivalences [HasPullbacks S]
    (T : MorphismProperty S) [IsSingletonPretopology T] :
    HasBicategoryOfFractions (weakEquivalences (internalGroupoidCover T)) :=
  inferInstance

end InternalExamples

/-! ### 5. Non-`(2,1)` Witness on `InternalCategory Type` -/

section NonTwoOneWitness

/-- The arrow set of the walking arrow category on `Bool`, consisting of pairs `(a, b)` with
`a ≤ b` (so `false → true` is the unique non-identity morphism). -/
private abbrev WalkMor : Type := { p : Bool × Bool // p.1 ≤ p.2 }

private def walkSrc : WalkMor ⟶ Bool := ↾fun p ↦ p.1.1

private def walkTgt : WalkMor ⟶ Bool := ↾fun p ↦ p.1.2

private lemma walkPullbackIsPullback :
    IsPullback
      (↾fun q : Types.PullbackObj walkTgt walkSrc ↦ q.1.1)
      (↾fun q : Types.PullbackObj walkTgt walkSrc ↦ q.1.2)
      walkTgt walkSrc where
  w := (Types.pullbackCone walkTgt walkSrc).condition
  isLimit' := ⟨(Types.pullbackLimitCone walkTgt walkSrc).isLimit⟩

private lemma walk_lift_fst {W : Type} (a b : W ⟶ WalkMor)
    (hab : a ≫ walkTgt = b ≫ walkSrc) (w : W) :
    (walkPullbackIsPullback.lift a b hab w).1.1 = a w := by
  have h := congr_hom (walkPullbackIsPullback.lift_fst a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma walk_lift_snd {W : Type} (a b : W ⟶ WalkMor)
    (hab : a ≫ walkTgt = b ≫ walkSrc) (w : W) :
    (walkPullbackIsPullback.lift a b hab w).1.2 = b w := by
  have h := congr_hom (walkPullbackIsPullback.lift_snd a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

/-- The walking arrow category `0 → 1` as an object of `InternalCategory Type`. -/
private def walkingArrowInternalCategory : InternalCategory Type where
  obj := Bool
  mor := WalkMor
  compDom := Types.PullbackObj walkTgt walkSrc
  src := walkSrc
  tgt := walkTgt
  idMor := ↾fun b : Bool ↦ ⟨(b, b), le_rfl⟩
  fst := ↾fun q ↦ q.1.1
  snd := ↾fun q ↦ q.1.2
  isPullback := walkPullbackIsPullback
  compMor := ↾fun q ↦ ⟨(q.1.1.1.1, q.1.2.1.2), by
    have h₁ : q.1.1.1.1 ≤ q.1.1.1.2 := q.1.1.2
    have h₂ : q.1.2.1.1 ≤ q.1.2.1.2 := q.1.2.2
    have hq : q.1.1.1.2 = q.1.2.1.1 := q.2
    exact le_trans h₁ (hq ▸ h₂)⟩
  id_src := rfl
  id_tgt := rfl
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, hab⟩ ↦ by
    apply Subtype.ext
    simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply, walk_lift_fst, walk_lift_snd]
    rfl
  comp_id_mor := ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, hab⟩ ↦ by
    apply Subtype.ext
    simp only [types_comp_apply, types_id_apply, TypeCat.ofHom_apply, walk_lift_fst, walk_lift_snd]
    rfl
  assoc_mor := fun {W} a b c hab hbc ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
    apply Subtype.ext
    simp only [types_comp_apply, TypeCat.ofHom_apply, walk_lift_fst, walk_lift_snd]

/-- The terminal internal category `1` in `InternalCategory Type`. -/
private def unitInternalCategory : InternalCategory Type where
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

/-- The `2`-site `(InternalCategory Type, internalCover surjective)` admits a bicategory of
fractions at its weak equivalences and is genuinely not a `(2,1)`-category: there exists a
non-invertible `2`-morphism between `1`-morphisms in `InternalCategory Type`. -/
theorem exists_nonInvertible_twoCell_internalCategory_twoSite :
    let T : MorphismProperty Type := fun _ _ f ↦ Function.Surjective f
    IsTwoSite (internalCover T) ∧
      HasBicategoryOfFractions (weakEquivalences (internalCover T)) ∧
      ∃ (X Y : InternalCategory Type) (F G : X ⟶ Y) (α : F ⟶ G), ¬ IsIso α := by
  let T : MorphismProperty Type := fun _ _ f ↦ Function.Surjective f
  have : IsSingletonPretopology T := isSingletonPretopology_surjective_type
  have hSite : IsTwoSite (internalCover T) := isTwoSite_internalCover T
  have hFrac : HasBicategoryOfFractions (weakEquivalences (internalCover T)) :=
    hasBicategoryOfFractions_weakEquivalences (internalCover T)
  refine ⟨hSite, hFrac, unitInternalCategory, walkingArrowInternalCategory, ?_⟩
  let F : unitInternalCategory ⟶ walkingArrowInternalCategory :=
    { obj := ↾fun _ ↦ false
      map := ↾fun _ ↦ ⟨(false, false), le_rfl⟩
      map_src := rfl
      map_tgt := rfl
      idMor_map := rfl
      compMor_map := ConcreteCategory.hom_ext _ _ fun _ ↦ by
        apply Subtype.ext
        let a : PUnit ⟶ WalkMor := ↾fun _ ↦ ⟨(false, false), le_rfl⟩
        have ha : a ≫ walkTgt = a ≫ walkSrc := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        change (false, false) =
          ((walkPullbackIsPullback.lift a a ha PUnit.unit).1.1.1.1,
            (walkPullbackIsPullback.lift a a ha PUnit.unit).1.2.1.2)
        rw [walk_lift_fst, walk_lift_snd]
        rfl }
  let G : unitInternalCategory ⟶ walkingArrowInternalCategory :=
    { obj := ↾fun _ ↦ true
      map := ↾fun _ ↦ ⟨(true, true), le_rfl⟩
      map_src := rfl
      map_tgt := rfl
      idMor_map := rfl
      compMor_map := ConcreteCategory.hom_ext _ _ fun _ ↦ by
        apply Subtype.ext
        let a : PUnit ⟶ WalkMor := ↾fun _ ↦ ⟨(true, true), le_rfl⟩
        have ha : a ≫ walkTgt = a ≫ walkSrc := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        change (true, true) =
          ((walkPullbackIsPullback.lift a a ha PUnit.unit).1.1.1.1,
            (walkPullbackIsPullback.lift a a ha PUnit.unit).1.2.1.2)
        rw [walk_lift_fst, walk_lift_snd]
        rfl }
  let α : F ⟶ G :=
    { app := ↾fun _ ↦ ⟨(false, true), by decide⟩
      app_src := rfl
      app_tgt := rfl
      naturality := ConcreteCategory.hom_ext _ _ fun _ ↦ by
        apply Subtype.ext
        let af : PUnit ⟶ WalkMor := ↾fun _ ↦ ⟨(false, false), le_rfl⟩
        let ag : PUnit ⟶ WalkMor := ↾fun _ ↦ ⟨(true, true), le_rfl⟩
        let aα : PUnit ⟶ WalkMor := ↾fun _ ↦ ⟨(false, true), by decide⟩
        have h₁ : af ≫ walkTgt = aα ≫ walkSrc := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        have h₂ : aα ≫ walkTgt = ag ≫ walkSrc := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        change ((walkPullbackIsPullback.lift af aα h₁ PUnit.unit).1.1.1.1,
            (walkPullbackIsPullback.lift af aα h₁ PUnit.unit).1.2.1.2) =
          ((walkPullbackIsPullback.lift aα ag h₂ PUnit.unit).1.1.1.1,
            (walkPullbackIsPullback.lift aα ag h₂ PUnit.unit).1.2.1.2)
        rw [walk_lift_fst, walk_lift_snd, walk_lift_fst, walk_lift_snd]
        rfl }
  refine ⟨F, G, α, fun hIso ↦ ?_⟩
  let β : G ⟶ F := inv α
  have hsrc : (β.app PUnit.unit).1.1 = true := by
    have h := congr_hom β.app_src PUnit.unit
    exact h
  have htgt : (β.app PUnit.unit).1.2 = false := by
    have h := congr_hom β.app_tgt PUnit.unit
    exact h
  have hle : (β.app PUnit.unit).1.1 ≤ (β.app PUnit.unit).1.2 := (β.app PUnit.unit).2
  rw [hsrc, htgt] at hle
  exact Bool.noConfusion (hle rfl)

end NonTwoOneWitness

end Papers.arxiv_1402_7108
