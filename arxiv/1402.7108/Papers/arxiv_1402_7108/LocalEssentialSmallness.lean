module

public import PaperLib.CategoryTheory.Bicategory.Fractions.Basic

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Local Essential Smallness of Bicategories of Fractions

This module establishes Tommasini's normal-form lemma for `2`-cells in a bicategory of fractions
and deduces local essential smallness of the hom-categories `Fraction W x y` whenever the ambient
bicategory is locally essentially small and `W` admits a locally small cofinal subclass.

## Main declarations

- `Papers.arxiv_1402_7108.twoCellRepOfFiller`: `2`-cell representative obtained by
  precomposing a chosen cospan filler `(v, p₁, p₂, α)` along a morphism `q' : v' ⟶ v` in `W`.
- `Papers.arxiv_1402_7108.exists_twoCell_rep_of_filler`: Tommasini's normal-form lemma showing
  that every `2`-cell between fractions is represented by precomposing a fixed BF3 cospan filler
  along some `q' ∈ W`.
- `Papers.arxiv_1402_7108.fractionIsoOfForwardIso`: replacing the forward leg of a fraction by
  an isomorphic `1`-morphism produces an isomorphic fraction.
- `Papers.arxiv_1402_7108.small_skeleton_fraction`: the skeleton of `Fraction W x y` is
  `w'`-small under local essential smallness and a `w'`-locally small cofinal subclass of `W`.
- `Papers.arxiv_1402_7108.locallySmall_fraction`: each hom-category `Fraction W x y` is
  `w'`-locally small under the same hypotheses.
- `Papers.arxiv_1402_7108.essentiallySmall_fraction`: every hom-category `Fraction W x y` is
  `w'`-essentially small when `K` is `w'`-locally essentially small and `W` admits a `w'`-locally
  small cofinal subclass.
- `Papers.arxiv_1402_7108.essentiallySmall_fraction_of_cofinal_subset`: corollary for a cofinal
  subclass `J` of `W` that itself admits a `w'`-locally small cofinal subclass `V`.

## Source correspondence

- Lemma 2.5 (`arXiv:1402.7108v4`, `main.tex`, Section 2):
  `Papers.arxiv_1402_7108.twoCellRepOfFiller`,
  `Papers.arxiv_1402_7108.exists_twoCell_rep_of_filler`.
- Proposition 3.2 (`arXiv:1402.7108v4`, `main.tex`, Section 3):
  `Papers.arxiv_1402_7108.essentiallySmall_fraction` (via
  `Papers.arxiv_1402_7108.small_skeleton_fraction` and
  `Papers.arxiv_1402_7108.locallySmall_fraction`).
- Corollary 3.3 (`arXiv:1402.7108v4`, `main.tex`, Section 3):
  `Papers.arxiv_1402_7108.essentiallySmall_fraction_of_cofinal_subset`.
-/

@[expose] public section

namespace Papers.arxiv_1402_7108

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category

universe w' w v u

/-! ### 1. Tommasini's Normal-Form Lemma for `2`-Cells -/

section TommasiniLemma

variable {K : Type u} [Bicategory.{w, v} K]

/-- The `2`-cell representative obtained by precomposing a chosen cospan filler
`(v, p₁, p₂, α)` along `q' : v' ⟶ v` with `hq' : W q'` and equipping it with a forward `2`-cell
`β : (q' ≫ p₁) ≫ F₁.f ⟶ (q' ≫ p₂) ≫ F₂.f`. -/
def twoCellRepOfFiller {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {x y : K} {F₁ F₂ : Fraction W x y}
    {v : K} (p₁ : v ⟶ F₁.u) (p₂ : v ⟶ F₂.u)
    (hp₁ : W (p₁ ≫ F₁.w)) (hp₂ : W (p₂ ≫ F₂.w))
    (α : p₁ ≫ F₁.w ≅ p₂ ≫ F₂.w)
    {v' : K} (q' : v' ⟶ v) (hq' : W q')
    (β : (q' ≫ p₁) ≫ F₁.f ⟶ (q' ≫ p₂) ≫ F₂.f) : TwoCellRep F₁ F₂ where
  v := v'
  p₁ := q' ≫ p₁
  p₂ := q' ≫ p₂
  hp₁ := HasBicategoryOfFractions.bf2_iso (HasBicategoryOfFractions.bf2_comp hq' hp₁)
    ⟨(α_ q' p₁ F₁.w).symm⟩
  hp₂ := HasBicategoryOfFractions.bf2_iso (HasBicategoryOfFractions.bf2_comp hq' hp₂)
    ⟨(α_ q' p₂ F₂.w).symm⟩
  α := α_ q' p₁ F₁.w ≪≫ whiskerLeftIso q' α ≪≫ (α_ q' p₂ F₂.w).symm
  β := β

/-- Given fractions `F₁ F₂ : Fraction W x y` and a chosen cospan filler
`(v, p₁, p₂, α)` with `p₁ ≫ F₁.w ∈ W` and `p₂ ≫ F₂.w ∈ W`, every `2`-cell `φ : F₁ ⟶ F₂` is
represented by precomposing the chosen filler along some `q' : v' ⟶ v` in `W` together with a
forward `2`-cell `β : (q' ≫ p₁) ≫ F₁.f ⟶ (q' ≫ p₂) ≫ F₂.f`. -/
theorem exists_twoCell_rep_of_filler {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {x y : K} {F₁ F₂ : Fraction W x y}
    (v : K) (p₁ : v ⟶ F₁.u) (p₂ : v ⟶ F₂.u)
    (hp₁ : W (p₁ ≫ F₁.w)) (hp₂ : W (p₂ ≫ F₂.w))
    (α : p₁ ≫ F₁.w ≅ p₂ ≫ F₂.w) (φ : F₁ ⟶ F₂) :
    ∃ (v' : K) (q' : v' ⟶ v) (hq' : W q') (β : (q' ≫ p₁) ≫ F₁.f ⟶ (q' ≫ p₂) ≫ F₂.f),
      φ = TwoCell.mk (twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α q' hq' β) := by
  refine Quotient.inductionOn φ fun r ↦ ?_
  obtain ⟨t₁, a₁, b₁, hb₁, ⟨θ₁⟩⟩ :=
    HasBicategoryOfFractions.exists_cospan_iso F₁.hw r.p₁ p₁ r.hp₁
  let Φ : (a₁ ≫ r.p₂) ≫ F₂.w ≅ (b₁ ≫ p₂) ≫ F₂.w :=
    α_ a₁ r.p₂ F₂.w ≪≫ whiskerLeftIso a₁ r.α.symm ≪≫ (α_ a₁ r.p₁ F₁.w).symm ≪≫
      whiskerRightIso θ₁ F₁.w ≪≫ α_ b₁ p₁ F₁.w ≪≫ whiskerLeftIso b₁ α ≪≫
      (α_ b₁ p₂ F₂.w).symm
  obtain ⟨v', m, δ₀, hm, hcompat, hδiso, -⟩ :=
    HasBicategoryOfFractions.bf4 (a₁ ≫ r.p₂) (b₁ ≫ p₂) F₂.w F₂.hw Φ.hom
  have : IsIso δ₀ := hδiso Φ.isIso_hom
  let δ : m ≫ (a₁ ≫ r.p₂) ≅ m ≫ (b₁ ≫ p₂) := asIso δ₀
  let q' : v' ⟶ v := m ≫ b₁
  have hq' : W q' := HasBicategoryOfFractions.bf2_comp hm hb₁
  let q : v' ⟶ r.v := m ≫ a₁
  let γ₁ : 𝟙 v' ≫ (q' ≫ p₁) ≅ q ≫ r.p₁ :=
    λ_ (q' ≫ p₁) ≪≫ α_ m b₁ p₁ ≪≫ whiskerLeftIso m θ₁.symm ≪≫ (α_ m a₁ r.p₁).symm
  let γ₂ : q ≫ r.p₂ ≅ 𝟙 v' ≫ (q' ≫ p₂) :=
    α_ m a₁ r.p₂ ≪≫ δ ≪≫ (α_ m b₁ p₂).symm ≪≫ (λ_ (q' ≫ p₂)).symm
  let β : (q' ≫ p₁) ≫ F₁.f ⟶ (q' ≫ p₂) ≫ F₂.f :=
    (λ_ ((q' ≫ p₁) ≫ F₁.f)).inv ≫ (α_ (𝟙 v') (q' ≫ p₁) F₁.f).inv ≫
      γ₁.hom ▷ F₁.f ≫ (α_ q r.p₁ F₁.f).hom ≫ q ◁ r.β ≫
      (α_ q r.p₂ F₂.f).inv ≫ γ₂.hom ▷ F₂.f ≫ (α_ (𝟙 v') (q' ≫ p₂) F₂.f).hom ≫
      (λ_ ((q' ≫ p₂) ≫ F₂.f)).hom
  let r' : TwoCellRep F₁ F₂ := twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α q' hq' β
  refine ⟨v', q', hq', β, ?_⟩
  change TwoCell.mk r = TwoCell.mk r'
  rw [TwoCell.mk_eq_iff]
  have hq'w : W (𝟙 v' ≫ (r'.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso r'.hp₁ ⟨(λ_ (r'.p₁ ≫ F₁.w)).symm⟩
  have hqw : W (q ≫ (r.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso hq'w
      ⟨(α_ (𝟙 v') r'.p₁ F₁.w).symm ≪≫ whiskerRightIso γ₁ F₁.w ≪≫ α_ q r.p₁ F₁.w⟩
  refine ⟨v', q, 𝟙 v', γ₁, γ₂, hqw, hq'w, ?_, ?_⟩
  · have hδ : δ.hom ▷ F₂.w =
        (α_ m (a₁ ≫ r.p₂) F₂.w).hom ≫ m ◁ Φ.hom ≫ (α_ m (b₁ ≫ p₂) F₂.w).inv := by
      rw [← cancel_epi (α_ m (a₁ ≫ r.p₂) F₂.w).inv, ← cancel_mono (α_ m (b₁ ≫ p₂) F₂.w).hom]
      simpa [δ, Category.assoc] using hcompat.symm
    have hqα : q ◁ r.α.hom =
        (α_ m a₁ (r.p₁ ≫ F₁.w)).hom ≫ m ◁ a₁ ◁ r.α.hom ≫ (α_ m a₁ (r.p₂ ≫ F₂.w)).inv := by
      simp [q]
    have hq'α : q' ◁ α.hom =
        (α_ m b₁ (p₁ ≫ F₁.w)).hom ≫ m ◁ b₁ ◁ α.hom ≫ (α_ m b₁ (p₂ ≫ F₂.w)).inv := by
      simp [q']
    have hcancel_r : ∀ {z₀ : v' ⟶ x} {m₀ : m ≫ a₁ ≫ r.p₁ ≫ F₁.w ⟶ z₀},
        m ◁ a₁ ◁ r.α.hom ≫ m ◁ a₁ ◁ r.α.inv ≫ m₀ = m₀ := by
      intro z₀ m₀
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
        whiskerLeft_id, Category.id_comp]
    have hcancel_θ : ∀ {z₀ : v' ⟶ x} {m₀ : m ≫ (b₁ ≫ p₁) ≫ F₁.w ⟶ z₀},
        m ◁ (θ₁.inv ▷ F₁.w) ≫ m ◁ (θ₁.hom ▷ F₁.w) ≫ m₀ = m₀ := by
      intro z₀ m₀
      rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
        whiskerLeft_id, Category.id_comp]
    dsimp only [r', twoCellRepOfFiller, γ₁, γ₂]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc]
    rw [hδ, hqα, hq'α]
    dsimp only [Φ]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      whiskerLeft_comp, Category.assoc]
    have hmove : (α_ m a₁ (r.p₁ ≫ F₁.w)).hom ≫ m ◁ a₁ ◁ r.α.hom ≫
        (α_ m a₁ (r.p₂ ≫ F₂.w)).inv ≫ (α_ (m ≫ a₁) r.p₂ F₂.w).inv ≫
        (α_ m a₁ r.p₂).hom ▷ F₂.w ≫ (α_ m (a₁ ≫ r.p₂) F₂.w).hom ≫
        m ◁ (α_ a₁ r.p₂ F₂.w).hom = (α_ m a₁ (r.p₁ ≫ F₁.w)).hom ≫ m ◁ a₁ ◁ r.α.hom := by
      bicategory
    rw [reassoc_of% hmove, hcancel_r]
    have hmove2 : (m ◁ θ₁.inv) ▷ F₁.w ≫ (α_ m a₁ r.p₁).inv ▷ F₁.w ≫
        (α_ (m ≫ a₁) r.p₁ F₁.w).hom ≫ (α_ m a₁ (r.p₁ ≫ F₁.w)).hom ≫
        m ◁ (α_ a₁ r.p₁ F₁.w).inv =
        (α_ m (b₁ ≫ p₁) F₁.w).hom ≫ m ◁ (θ₁.inv ▷ F₁.w) := by
      rw [← cancel_epi (α_ m (b₁ ≫ p₁) F₁.w).inv]
      simp only [Iso.inv_hom_id_assoc]
      have hnat : (α_ m (b₁ ≫ p₁) F₁.w).inv ≫ (m ◁ θ₁.inv) ▷ F₁.w =
          m ◁ (θ₁.inv ▷ F₁.w) ≫ (α_ m (a₁ ≫ r.p₁) F₁.w).inv := by
        simp
      rw [reassoc_of% hnat]
      bicategory
    rw [reassoc_of% hmove2, hcancel_θ]
    bicategory
  · dsimp only [r', twoCellRepOfFiller, β]
    simp only [id_whiskerLeft, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]

end TommasiniLemma

/-! ### 2. Local Essential Smallness of `Fraction W x y` -/

section LocalEssentialSmallness

variable {K : Type u} [Bicategory.{w, v} K]

private lemma twoCellRel_forward_comp_inv {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {x y : K} (F : Fraction W x y) {f' : F.u ⟶ y} (e : F.f ≅ f') :
    TwoCellRel
      (TwoCellRep.comp (F₂ := ⟨F.u, F.w, f', F.hw⟩)
        { v := F.u, p₁ := 𝟙 F.u, p₂ := 𝟙 F.u
          hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
          hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
          α := Iso.refl (𝟙 F.u ≫ F.w), β := 𝟙 F.u ◁ e.hom }
        { v := F.u, p₁ := 𝟙 F.u, p₂ := 𝟙 F.u
          hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
          hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
          α := Iso.refl (𝟙 F.u ≫ F.w), β := 𝟙 F.u ◁ e.inv })
      (TwoCellRep.id F) := by
  let r : TwoCellRep F ⟨F.u, F.w, f', F.hw⟩ :=
    { v := F.u, p₁ := 𝟙 F.u, p₂ := 𝟙 F.u
      hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      α := Iso.refl (𝟙 F.u ≫ F.w), β := 𝟙 F.u ◁ e.hom }
  let r' : TwoCellRep ⟨F.u, F.w, f', F.hw⟩ F :=
    { v := F.u, p₁ := 𝟙 F.u, p₂ := 𝟙 F.u
      hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      α := Iso.refl (𝟙 F.u ≫ F.w), β := 𝟙 F.u ◁ e.inv }
  have hw : W (𝟙 F.u ≫ (𝟙 F.u ≫ F.w)) :=
    HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm ≪≫ (λ_ (𝟙 F.u ≫ F.w)).symm⟩
  let c := TwoCellRep.compOfWitness r r' (𝟙 F.u) (𝟙 F.u) (Iso.refl (𝟙 F.u ≫ 𝟙 F.u)) hw
  have h1 : TwoCellRel (r.comp r') c := by
    let ex := TwoCellRep.exists_comp_witness r r'
    let spec := ex.choose_spec.choose_spec.choose_spec
    exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl r) (TwoCellRel.refl r')
      ex.choose_spec.choose ex.choose_spec.choose_spec.choose (Classical.choice spec.2)
      (HasBicategoryOfFractions.bf2_comp spec.1 r'.hp₁)
      (𝟙 F.u) (𝟙 F.u) (Iso.refl (𝟙 F.u ≫ 𝟙 F.u)) hw
  have hc : W (𝟙 F.u ≫ (c.p₁ ≫ F.w)) :=
    HasBicategoryOfFractions.bf2_iso c.hp₁ ⟨(λ_ (c.p₁ ≫ F.w)).symm⟩
  refine TwoCellRel.trans h1 ⟨F.u, 𝟙 F.u, 𝟙 F.u,
    λ_ (𝟙 F.u) ≪≫ (λ_ (𝟙 F.u)).symm ≪≫ (λ_ (𝟙 F.u ≫ 𝟙 F.u)).symm,
    λ_ (𝟙 F.u ≫ 𝟙 F.u) ≪≫ λ_ (𝟙 F.u) ≪≫ (λ_ (𝟙 F.u)).symm, hc, hw, ?_, ?_⟩
  · change 𝟙 F.u ◁ 𝟙 (𝟙 F.u ≫ F.w) =
      (α_ (𝟙 F.u) (𝟙 F.u) F.w).inv ≫
        (λ_ (𝟙 F.u) ≪≫ (λ_ (𝟙 F.u)).symm ≪≫ (λ_ (𝟙 F.u ≫ 𝟙 F.u)).symm).hom ▷ F.w ≫
        (α_ (𝟙 F.u) (𝟙 F.u ≫ 𝟙 F.u) F.w).hom ≫
        𝟙 F.u ◁ (α_ (𝟙 F.u) (𝟙 F.u) F.w ≪≫ whiskerLeftIso (𝟙 F.u) (Iso.refl (𝟙 F.u ≫ F.w)) ≪≫
          (α_ (𝟙 F.u) (𝟙 F.u) F.w).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 F.u ≫ 𝟙 F.u)) F.w ≪≫
          α_ (𝟙 F.u) (𝟙 F.u) F.w ≪≫ whiskerLeftIso (𝟙 F.u) (Iso.refl (𝟙 F.u ≫ F.w)) ≪≫
          (α_ (𝟙 F.u) (𝟙 F.u) F.w).symm).hom ≫
        (α_ (𝟙 F.u) (𝟙 F.u ≫ 𝟙 F.u) F.w).inv ≫
        (λ_ (𝟙 F.u ≫ 𝟙 F.u) ≪≫ λ_ (𝟙 F.u) ≪≫ (λ_ (𝟙 F.u)).symm).hom ▷ F.w ≫
        (α_ (𝟙 F.u) (𝟙 F.u) F.w).hom
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    bicategory
  · have hβ : c.β = 𝟙 ((𝟙 F.u ≫ 𝟙 F.u) ≫ F.f) := by
      change (α_ (𝟙 F.u) (𝟙 F.u) F.f).hom ≫ 𝟙 F.u ◁ (𝟙 F.u ◁ e.hom) ≫
        (α_ (𝟙 F.u) (𝟙 F.u) f').inv ≫ (Iso.refl (𝟙 F.u ≫ 𝟙 F.u)).hom ▷ f' ≫
        (α_ (𝟙 F.u) (𝟙 F.u) f').hom ≫ 𝟙 F.u ◁ (𝟙 F.u ◁ e.inv) ≫
        (α_ (𝟙 F.u) (𝟙 F.u) F.f).inv = 𝟙 ((𝟙 F.u ≫ 𝟙 F.u) ≫ F.f)
      simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
        whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
    rw [hβ]
    change 𝟙 F.u ◁ 𝟙 (𝟙 F.u ≫ F.f) =
      (α_ (𝟙 F.u) (𝟙 F.u) F.f).inv ≫
        (λ_ (𝟙 F.u) ≪≫ (λ_ (𝟙 F.u)).symm ≪≫ (λ_ (𝟙 F.u ≫ 𝟙 F.u)).symm).hom ▷ F.f ≫
        (α_ (𝟙 F.u) (𝟙 F.u ≫ 𝟙 F.u) F.f).hom ≫
        𝟙 F.u ◁ 𝟙 ((𝟙 F.u ≫ 𝟙 F.u) ≫ F.f) ≫
        (α_ (𝟙 F.u) (𝟙 F.u ≫ 𝟙 F.u) F.f).inv ≫
        (λ_ (𝟙 F.u ≫ 𝟙 F.u) ≪≫ λ_ (𝟙 F.u) ≪≫ (λ_ (𝟙 F.u)).symm).hom ▷ F.f ≫
        (α_ (𝟙 F.u) (𝟙 F.u) F.f).hom
    simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
    bicategory

/-- Replacing the forward leg `F.f` of a fraction by an isomorphic `1`-morphism produces an
isomorphic fraction in `Fraction W x y`. -/
noncomputable def fractionIsoOfForwardIso {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {x y : K} (F : Fraction W x y) {f' : F.u ⟶ y} (e : F.f ≅ f') :
    F ≅ ⟨F.u, F.w, f', F.hw⟩ where
  hom := TwoCell.mk
    { v := F.u
      p₁ := 𝟙 F.u
      p₂ := 𝟙 F.u
      hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      α := Iso.refl (𝟙 F.u ≫ F.w)
      β := 𝟙 F.u ◁ e.hom }
  inv := TwoCell.mk
    { v := F.u
      p₁ := 𝟙 F.u
      p₂ := 𝟙 F.u
      hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
      α := Iso.refl (𝟙 F.u ≫ F.w)
      β := 𝟙 F.u ◁ e.inv }
  hom_inv_id := by
    rw [Fraction.comp_eq, Fraction.id_eq, TwoCell.mk_eq_iff]
    exact twoCellRel_forward_comp_inv F e
  inv_hom_id := by
    rw [Fraction.comp_eq, Fraction.id_eq, TwoCell.mk_eq_iff]
    exact twoCellRel_forward_comp_inv ⟨F.u, F.w, f', F.hw⟩ e.symm

/-- If `K` is `w'`-locally essentially small and `V` is a `w'`-locally small cofinal subclass of
`W`, then the skeleton of `Fraction W x y` is `w'`-small. -/
theorem small_skeleton_fraction [LocallyEssentiallySmall.{w'} K]
    {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {V : MorphismProperty K} (hV : IsLocallySmallCofinalIn.{w'} V W) (x y : K) :
    Small.{w'} (Skeleton (Fraction W x y)) := by
  have : Small.{w'} (Σ t : K, { g : t ⟶ x // V g }) := hV.2 x
  let I := Σ (p : Σ t : K, { g : t ⟶ x // V g }), SmallModel.{w'} (p.1 ⟶ y)
  have : Small.{w'} I := small_sigma _
  let Φ : I → Skeleton (Fraction W x y) := fun ⟨⟨t, ⟨g, hg⟩⟩, m⟩ ↦
    toSkeleton ⟨t, g, (equivSmallModel.{w'} (t ⟶ y)).inverse.obj m, hV.1.1 g hg⟩
  refine small_of_surjective (f := Φ) fun S ↦ ?_
  induction S using Quotient.ind with
  | _ F =>
    obtain ⟨t, g, s, hg, ⟨e⟩⟩ := hV.1.2 F.w F.hw
    let F' : Fraction W x y := ⟨t, g, s ≫ F.f, hV.1.1 g hg⟩
    let iso₁ : F ≅ F' := Fraction.isoOfPrecomp F s g (hV.1.1 g hg) e
    let E := equivSmallModel.{w'} (t ⟶ y)
    let m : SmallModel.{w'} (t ⟶ y) := E.functor.obj (s ≫ F.f)
    let iso₂ : F' ≅ ⟨t, g, E.inverse.obj m, hV.1.1 g hg⟩ :=
      fractionIsoOfForwardIso F' (E.unitIso.app (s ≫ F.f))
    refine ⟨⟨⟨t, ⟨g, hg⟩⟩, m⟩, ?_⟩
    exact Quotient.sound ⟨(iso₁.trans iso₂).symm⟩

private lemma twoCellRel_ofFiller_of_iso {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {x y : K} {F₁ F₂ : Fraction W x y}
    {v : K} (p₁ : v ⟶ F₁.u) (p₂ : v ⟶ F₂.u)
    (hp₁ : W (p₁ ≫ F₁.w)) (hp₂ : W (p₂ ≫ F₂.w))
    (α : p₁ ≫ F₁.w ≅ p₂ ≫ F₂.w)
    {v' v₀ : K} (q' : v' ⟶ v) (hq' : W q')
    (β : (q' ≫ p₁) ≫ F₁.f ⟶ (q' ≫ p₂) ≫ F₂.f)
    (r : v₀ ⟶ v) (hr : W r) (s : v₀ ⟶ v') (ϕ : s ≫ q' ≅ r) :
    ∃ γ : (r ≫ p₁) ≫ F₁.f ⟶ (r ≫ p₂) ≫ F₂.f,
      TwoCellRel (twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α q' hq' β)
        (twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α r hr γ) := by
  let γ₁ : 𝟙 v₀ ≫ (r ≫ p₁) ≅ s ≫ (q' ≫ p₁) :=
    λ_ (r ≫ p₁) ≪≫ whiskerRightIso ϕ.symm p₁ ≪≫ α_ s q' p₁
  let γ₂ : s ≫ (q' ≫ p₂) ≅ 𝟙 v₀ ≫ (r ≫ p₂) :=
    (α_ s q' p₂).symm ≪≫ whiskerRightIso ϕ p₂ ≪≫ (λ_ (r ≫ p₂)).symm
  let γ : (r ≫ p₁) ≫ F₁.f ⟶ (r ≫ p₂) ≫ F₂.f :=
    (λ_ ((r ≫ p₁) ≫ F₁.f)).inv ≫ (α_ (𝟙 v₀) (r ≫ p₁) F₁.f).inv ≫
      γ₁.hom ▷ F₁.f ≫ (α_ s (q' ≫ p₁) F₁.f).hom ≫ s ◁ β ≫
      (α_ s (q' ≫ p₂) F₂.f).inv ≫ γ₂.hom ▷ F₂.f ≫
      (α_ (𝟙 v₀) (r ≫ p₂) F₂.f).hom ≫ (λ_ ((r ≫ p₂) ≫ F₂.f)).hom
  let rep₁ := twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α q' hq' β
  let rep₂ := twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α r hr γ
  have hrw : W (𝟙 v₀ ≫ (rep₂.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso rep₂.hp₁ ⟨(λ_ (rep₂.p₁ ≫ F₁.w)).symm⟩
  have hsw : W (s ≫ (rep₁.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso hrw
      ⟨(α_ (𝟙 v₀) rep₂.p₁ F₁.w).symm ≪≫ whiskerRightIso γ₁ F₁.w ≪≫ α_ s rep₁.p₁ F₁.w⟩
  refine ⟨γ, v₀, s, 𝟙 v₀, γ₁, γ₂, hsw, hrw, ?_, ?_⟩
  · have hx : ϕ.inv ▷ (p₁ ≫ F₁.w) ≫ (s ≫ q') ◁ α.hom ≫ ϕ.hom ▷ (p₂ ≫ F₂.w) = r ◁ α.hom := by
      rw [← whisker_exchange_assoc]
      simp
    have hsα : s ◁ q' ◁ α.hom =
        (α_ s q' (p₁ ≫ F₁.w)).inv ≫ (s ≫ q') ◁ α.hom ≫ (α_ s q' (p₂ ≫ F₂.w)).hom := by
      simp
    dsimp only [rep₁, rep₂, twoCellRepOfFiller, γ₁, γ₂]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [hsα, ← hx]
    simp only [id_whiskerLeft, Category.assoc]
    bicategory
  · dsimp only [rep₁, rep₂, twoCellRepOfFiller, γ]
    simp only [id_whiskerLeft, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- If `K` is `w'`-locally essentially small and `V` is a `w'`-locally small cofinal subclass of
`W`, then every hom-category `Fraction W x y` is `w'`-locally small. -/
theorem locallySmall_fraction [LocallyEssentiallySmall.{w'} K]
    {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {V : MorphismProperty K} (hV : IsLocallySmallCofinalIn.{w'} V W) (x y : K) :
    LocallySmall.{w'} (Fraction W x y) := by
  refine ⟨fun F₁ F₂ ↦ ?_⟩
  obtain ⟨v, p₂, p₁, hp₂_w, ⟨α⟩⟩ := HasBicategoryOfFractions.bf3 F₁.w F₂.w F₁.hw
  have hp₂ : W (p₂ ≫ F₂.w) := HasBicategoryOfFractions.bf2_comp hp₂_w F₂.hw
  have hp₁ : W (p₁ ≫ F₁.w) := HasBicategoryOfFractions.bf2_iso hp₂ ⟨α.symm⟩
  have : Small.{w'} (Σ v₀ : K, { r : v₀ ⟶ v // V r }) := hV.2 v
  let J := Σ (vr : Σ v₀ : K, { r : v₀ ⟶ v // V r }),
    ((vr.2.1 ≫ p₁) ≫ F₁.f ⟶ (vr.2.1 ≫ p₂) ≫ F₂.f)
  have : Small.{w'} J := small_sigma _
  let Ψ : J → (F₁ ⟶ F₂) := fun ⟨⟨_, ⟨r, hr⟩⟩, γ⟩ ↦
    TwoCell.mk (twoCellRepOfFiller p₁ p₂ hp₁ hp₂ α r (hV.1.1 r hr) γ)
  refine small_of_surjective (f := Ψ) fun φ ↦ ?_
  obtain ⟨v', q', hq', β, rfl⟩ := exists_twoCell_rep_of_filler v p₁ p₂ hp₁ hp₂ α φ
  obtain ⟨v₀, r, s, hr, ⟨ϕ⟩⟩ := hV.1.2 q' hq'
  obtain ⟨γ, hrel⟩ := twoCellRel_ofFiller_of_iso p₁ p₂ hp₁ hp₂ α q' hq' β r (hV.1.1 r hr) s ϕ
  refine ⟨⟨⟨v₀, ⟨r, hr⟩⟩, γ⟩, ?_⟩
  exact (TwoCell.mk_eq_iff _ _).2 hrel.symm

/-- If `K` is `w'`-locally essentially small and `W` admits a bicategory of fractions with a
`w'`-locally small cofinal subclass `V`, then every hom-category `Fraction W x y` is
`w'`-essentially small. -/
theorem essentiallySmall_fraction [LocallyEssentiallySmall.{w'} K]
    {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {V : MorphismProperty K} (hV : IsLocallySmallCofinalIn.{w'} V W) (x y : K) :
    EssentiallySmall.{w'} (Fraction W x y) :=
  (essentiallySmall_iff (Fraction W x y)).2
    ⟨small_skeleton_fraction hV x y, locallySmall_fraction hV x y⟩

/-- If `K` is `w'`-locally essentially small, `W` admits a bicategory of fractions, `J` is cofinal
in `W`, and `V` is a `w'`-locally small cofinal subclass of `J`, then every hom-category
`Fraction W x y` is `w'`-essentially small. -/
theorem essentiallySmall_fraction_of_cofinal_subset [LocallyEssentiallySmall.{w'} K]
    {W : MorphismProperty K} [HasBicategoryOfFractions W]
    {V J : MorphismProperty K} (hVJ : IsLocallySmallCofinalIn.{w'} V J)
    (hJW : IsCofinalIn J W) (x y : K) :
    EssentiallySmall.{w'} (Fraction W x y) :=
  essentiallySmall_fraction (hVJ.trans_isCofinalIn hJW) x y

end LocalEssentialSmallness

end Papers.arxiv_1402_7108
