module

public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic

/-!
# Preorders, Meet Semi-Lattices, Heyting Preorders, Indexed Preorders, and Triposes

Formalization of Sections 4.1, 4.3, and 4.4 of Walter Ferrer Santos, Jonas Frey,
Mauricio Guillermo, Octavio Malherbe, and Alexandre Miquel, *Ordered combinatory algebras and
realizability* (`main.tex`, `arXiv:1410.5034v1`).

## Main declarations

- **Preorders, equivalences, and adjunctions (Section 4.1)**:
  - `PreorderIso`, `preorderIso_def`, `preorderIso_iff`, `PreorderIso.refl`, `PreorderIso.symm`,
    `PreorderIso.trans`, `PreorderIso.le_left_iff`, `PreorderIso.le_right_iff`,
    `OrderHom.map_preorderIso`: preorder isomorphism ($d \le d' \wedge d' \le d$) and preservation
    by monotone maps.
  - `IsPreorderEquiv`, `isPreorderEquiv_def`, `PreorderEquivalence`, `PreorderEquivalent`,
    `isPreorderEquiv_iff`: preorder equivalences and their characterization as order-reflecting,
    essentially surjective monotone maps.
  - `IsPreorderAdjoint`, `isPreorderAdjoint_def`, `isPreorderAdjoint_iff_galoisConnection`,
    `isPreorderAdjoint_unique_right`, `isPreorderAdjoint_unique_left`: adjunctions between
    preorders, equivalence with `GaloisConnection`, and uniqueness up to isomorphism.
- **Meet semi-lattices and Heyting preorders (Section 4.1)**:
  - `MeetPreorder`, `MeetPreorder.ofSemilatticeInf`, `MeetPreorder.meet_mono`,
    `MeetPreorder.meetOrderHom`, `MeetPreorder.diagOrderHom`,
    `MeetPreorder.diagOrderHom_isPreorderAdjoint_meetOrderHom`, `MeetPreorderHom`,
    `MeetPreorderHom.id`, `MeetPreorderHom.comp`: preordered meet semi-lattices, adjunction between
    the diagonal map and binary meet, and meet-preserving monotone maps.
  - `HeytingPreorder`, `HeytingPreorder.ofGeneralizedHeytingAlgebra`, `HeytingPreorder.himp_mono`,
    `HeytingPreorderHom`, `HeytingPreorderHom.id`, `HeytingPreorderHom.comp`: Heyting preorders,
    mixed monotonicity of Heyting implication, and Heyting preorder morphisms.
- **Indexed preorders and indexed monotone maps (Section 4.3)**:
  - `IndexedPreorder`, `IndexedMeetPreorder`, `IndexedMeetPreorder.toIndexedPreorder`,
    `IndexedHeytingPreorder`, `IndexedHeytingPreorder.toIndexedMeetPreorder`,
    `IndexedHeytingPreorder.toIndexedPreorder`: indexed preorders, indexed meet semi-lattices, and
    indexed Heyting preorders.
  - `IndexedMonotoneMap`, `IndexedMonotoneMap.id`, `IndexedMonotoneMap.comp`, `IsIndexedEquiv`,
    `IndexedEquivalence`, `IndexedEquivalent`, `isIndexedEquiv_iff`: pseudo-natural indexed monotone
    maps, pointwise preorder on maps, indexed equivalences, and their levelwise characterization.
- **Triposes and transport along equivalence (Section 4.4)**:
  - `IsPullbackSquare`, `IsPullbackSquare.comm`, `IsPullbackSquare.existsUnique`,
    `isPullbackSquare_iff_comm_and_iff_existsUnique`, `Tripos`: pullback squares of types, triposes
    with universal quantification, Beck–Chevalley, and generic predicates.
  - `IndexedHeytingPreorder.ofIndexedEquiv`, `Tripos.ofIndexedEquiv`,
    `Tripos.ofIndexedEquiv_toIndexedPreorder`: transport of indexed Heyting preorder and tripos
    structures along an equivalence of indexed preorders.
  - `Tripos.powerSet`: canonical power-set tripos witness.
  - `remark_pullback_biconditional_not_comm`,
    `remark_pullback_biconditional_fails_powerSet_beckChevalley`: counterexample to the bare
    biconditional pullback phrasing when square commutativity is omitted.

## Source correspondence

- `main.tex` (`arXiv:1410.5034v1`):
  - Section 4.1 (Definitions 4.1–4.2, Remark 4.3, Definition 4.4, Remark 4.5, Definitions 4.6–4.7
    with `(HI)`, Remarks 4.8, lines 1118–1229): `PreorderIso`, `IsPreorderEquiv`,
    `PreorderEquivalence`, `IsPreorderAdjoint`, `isPreorderEquiv_iff` (Remark 4.3),
    `isPreorderAdjoint_iff_galoisConnection`, `isPreorderAdjoint_unique_right`,
    `isPreorderAdjoint_unique_left`, `MeetPreorder`, `MeetPreorder.ofSemilatticeInf`,
    `MeetPreorder.meetOrderHom`, `MeetPreorder.diagOrderHom`,
    `MeetPreorder.diagOrderHom_isPreorderAdjoint_meetOrderHom`, `MeetPreorderHom`,
    `HeytingPreorder` (Definition 4.7, `(HI)`),
    `HeytingPreorder.ofGeneralizedHeytingAlgebra`, `HeytingPreorder.himp_mono`,
    `HeytingPreorderHom`.
  - Section 4.3 (Definition 4.17, Remarks 4.18, Definition 4.19 with equation `(4.2)`,
    Remarks 4.20, Definition 4.21, Lemma 4.22, lines 1386–1477): `IndexedPreorder`,
    `IndexedMeetPreorder`, `IndexedHeytingPreorder`, `IndexedMonotoneMap` (equation `(4.2)`),
    `IsIndexedEquiv`, `IndexedEquivalence`, `IndexedEquivalent`, `isIndexedEquiv_iff` (Lemma 4.22).
  - Section 4.4 (Definition 4.23 with equation `(4.3)`, Remark 4.24, Lemma 4.25,
    lines 1478–1536): `IsPullbackSquare`, `isPullbackSquare_iff_comm_and_iff_existsUnique`,
    `Tripos` (Definition 4.23, equation `(4.3)`), `Tripos.ofIndexedEquiv` (Lemma 4.25),
    `Tripos.powerSet`.

## Formalization notes

- **Section 4.4, Remark 4.24(2) (lines 1508–1512)**: The remark states that for the square in
  equation `(4.3)` to be a pullback means explicitly
  $\forall j \in J,\, k \in K,\; f(j) = g(k) \Leftrightarrow (\exists! x \in P,\; p(x) = j \wedge
  q(x) = k)$. When square commutativity $f \circ p = g \circ q$ is not assumed separately, the
  converse implication $(\exists! x, \dots) \Rightarrow f(j) = g(k)$ can hold vacuously on
  multi-element fibers while $f(p(x)) \ne g(q(x))$ (`remark_pullback_biconditional_not_comm`),
  causing Beck–Chevalley to fail even for the power-set tripos
  (`remark_pullback_biconditional_fails_powerSet_beckChevalley`). `IsPullbackSquare` includes
  commutativity explicitly, and `isPullbackSquare_iff_comm_and_iff_existsUnique` proves equivalence
  with the conjunction of commutativity and the printed biconditional. See
  `Papers/arxiv-1410.5034/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u v w v₁ v₂ v₃

section Preorders

/-- Two elements `d` and `d'` of a preorder are isomorphic when `d ≤ d'` and `d' ≤ d`. -/
def PreorderIso {D : Type*} [Preorder D] (d d' : D) : Prop :=
  d ≤ d' ∧ d' ≤ d

/-- Definitional unfolding of `PreorderIso`. -/
theorem preorderIso_def {D : Type*} [Preorder D] (d d' : D) :
    PreorderIso d d' = (d ≤ d' ∧ d' ≤ d) := rfl

/-- Characterization of preorder isomorphism as mutual inequality. -/
@[simp, grind =]
theorem preorderIso_iff {D : Type*} [Preorder D] {d d' : D} :
    PreorderIso d d' ↔ d ≤ d' ∧ d' ≤ d := Iff.rfl

/-- Reflexivity of preorder isomorphism. -/
@[refl]
theorem PreorderIso.refl {D : Type*} [Preorder D] (d : D) : PreorderIso d d :=
  ⟨le_rfl, le_rfl⟩

/-- Symmetry of preorder isomorphism. -/
@[symm]
theorem PreorderIso.symm {D : Type*} [Preorder D] {d d' : D} (h : PreorderIso d d') :
    PreorderIso d' d :=
  ⟨h.2, h.1⟩

/-- Transitivity of preorder isomorphism. -/
@[trans]
theorem PreorderIso.trans {D : Type*} [Preorder D] {d₁ d₂ d₃ : D}
    (h₁ : PreorderIso d₁ d₂) (h₂ : PreorderIso d₂ d₃) : PreorderIso d₁ d₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Replacing the left argument of `≤` along a `PreorderIso`. -/
theorem PreorderIso.le_left_iff {D : Type*} [Preorder D] {a b c : D} (h : PreorderIso a b) :
    a ≤ c ↔ b ≤ c :=
  ⟨fun hac ↦ h.2.trans hac, fun hbc ↦ h.1.trans hbc⟩

/-- Replacing the right argument of `≤` along a `PreorderIso`. -/
theorem PreorderIso.le_right_iff {D : Type*} [Preorder D] {a b c : D} (h : PreorderIso b c) :
    a ≤ b ↔ a ≤ c :=
  ⟨fun hab ↦ hab.trans h.1, fun hac ↦ hac.trans h.2⟩

/-- Monotone maps preserve preorder isomorphism. -/
theorem OrderHom.map_preorderIso {C D : Type*} [Preorder C] [Preorder D] (f : C →o D)
    {c c' : C} (h : PreorderIso c c') : PreorderIso (f c) (f c') :=
  ⟨f.mono h.1, f.mono h.2⟩

/-- A monotone map `f : C →o D` is an equivalence of preorders when it admits a monotone weak
inverse `g : D →o C` with `g ∘ f ≅ id` and `f ∘ g ≅ id`. -/
def IsPreorderEquiv {C D : Type*} [Preorder C] [Preorder D] (f : C →o D) : Prop :=
  ∃ g : D →o C, PreorderIso (g.comp f) OrderHom.id ∧ PreorderIso (f.comp g) OrderHom.id

/-- Definitional unfolding of `IsPreorderEquiv`. -/
theorem isPreorderEquiv_def {C D : Type*} [Preorder C] [Preorder D] (f : C →o D) :
    IsPreorderEquiv f =
      (∃ g : D →o C, PreorderIso (g.comp f) OrderHom.id ∧ PreorderIso (f.comp g) OrderHom.id) :=
  rfl

/-- A bundled equivalence between preorders `C` and `D`, consisting of monotone maps `toFun` and
`invFun` that are mutually inverse up to preorder isomorphism. -/
@[ext]
structure PreorderEquivalence (C D : Type*) [Preorder C] [Preorder D] where
  /-- Forward monotone map of the equivalence. -/
  toFun : C →o D
  /-- Weak-inverse monotone map of the equivalence. -/
  invFun : D →o C
  /-- Left inverse condition up to preorder isomorphism. -/
  left_inv : PreorderIso (invFun.comp toFun) OrderHom.id
  /-- Right inverse condition up to preorder isomorphism. -/
  right_inv : PreorderIso (toFun.comp invFun) OrderHom.id

/-- Identity equivalence on a preorder. -/
def PreorderEquivalence.refl (C : Type*) [Preorder C] : PreorderEquivalence C C where
  toFun := OrderHom.id
  invFun := OrderHom.id
  left_inv := PreorderIso.refl OrderHom.id
  right_inv := PreorderIso.refl OrderHom.id

/-- Inverse of a preorder equivalence. -/
def PreorderEquivalence.symm {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) : PreorderEquivalence D C where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of preorder equivalences. -/
def PreorderEquivalence.trans {C D E : Type*} [Preorder C] [Preorder D] [Preorder E]
    (e₁ : PreorderEquivalence C D) (e₂ : PreorderEquivalence D E) :
    PreorderEquivalence C E where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := by
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · exact (e₁.invFun.mono (e₂.left_inv.1 (e₁.toFun c))).trans (e₁.left_inv.1 c)
    · exact (e₁.left_inv.2 c).trans (e₁.invFun.mono (e₂.left_inv.2 (e₁.toFun c)))
  right_inv := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · exact (e₂.toFun.mono (e₁.right_inv.1 (e₂.invFun x))).trans (e₂.right_inv.1 x)
    · exact (e₂.right_inv.2 x).trans (e₂.toFun.mono (e₁.right_inv.2 (e₂.invFun x)))

/-- Forward map of `PreorderEquivalence.refl`. -/
@[simp, grind =]
theorem PreorderEquivalence.refl_toFun (C : Type*) [Preorder C] :
    (PreorderEquivalence.refl C).toFun = OrderHom.id := rfl

/-- Weak-inverse map of `PreorderEquivalence.refl`. -/
@[simp, grind =]
theorem PreorderEquivalence.refl_invFun (C : Type*) [Preorder C] :
    (PreorderEquivalence.refl C).invFun = OrderHom.id := rfl

/-- Forward map of `PreorderEquivalence.symm`. -/
@[simp, grind =]
theorem PreorderEquivalence.symm_toFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) : e.symm.toFun = e.invFun := rfl

/-- Weak-inverse map of `PreorderEquivalence.symm`. -/
@[simp, grind =]
theorem PreorderEquivalence.symm_invFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) : e.symm.invFun = e.toFun := rfl

/-- Forward map of `PreorderEquivalence.trans`. -/
@[simp, grind =]
theorem PreorderEquivalence.trans_toFun {C D E : Type*} [Preorder C] [Preorder D] [Preorder E]
    (e₁ : PreorderEquivalence C D) (e₂ : PreorderEquivalence D E) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := rfl

/-- Weak-inverse map of `PreorderEquivalence.trans`. -/
@[simp, grind =]
theorem PreorderEquivalence.trans_invFun {C D E : Type*} [Preorder C] [Preorder D] [Preorder E]
    (e₁ : PreorderEquivalence C D) (e₂ : PreorderEquivalence D E) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := rfl

/-- Pointwise left-inverse isomorphism for a preorder equivalence. -/
theorem PreorderEquivalence.invFun_toFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) (c : C) : PreorderIso (e.invFun (e.toFun c)) c :=
  ⟨e.left_inv.1 c, e.left_inv.2 c⟩

/-- Pointwise right-inverse isomorphism for a preorder equivalence. -/
theorem PreorderEquivalence.toFun_invFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) (d : D) : PreorderIso (e.toFun (e.invFun d)) d :=
  ⟨e.right_inv.1 d, e.right_inv.2 d⟩

/-- The forward map of a preorder equivalence is a preorder equivalence predicate witness. -/
theorem PreorderEquivalence.isPreorderEquiv {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) : IsPreorderEquiv e.toFun :=
  ⟨e.invFun, e.left_inv, e.right_inv⟩

/-- Forward maps of a preorder equivalence reflect and preserve the preorder. -/
theorem PreorderEquivalence.toFun_le_iff {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) {c c' : C} : e.toFun c ≤ e.toFun c' ↔ c ≤ c' :=
  ⟨fun h ↦ (e.left_inv.2 c).trans ((e.invFun.mono h).trans (e.left_inv.1 c')),
    fun h ↦ e.toFun.mono h⟩

/-- Weak-inverse maps of a preorder equivalence reflect and preserve the preorder. -/
theorem PreorderEquivalence.invFun_le_iff {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) {d d' : D} : e.invFun d ≤ e.invFun d' ↔ d ≤ d' :=
  e.symm.toFun_le_iff

/-- Two preorders `C` and `D` are equivalent when there exists a preorder equivalence between
them. -/
def PreorderEquivalent (C D : Type*) [Preorder C] [Preorder D] : Prop :=
  Nonempty (PreorderEquivalence C D)

/-- Definitional unfolding of `PreorderEquivalent`. -/
theorem preorderEquivalent_def (C D : Type*) [Preorder C] [Preorder D] :
    PreorderEquivalent C D = Nonempty (PreorderEquivalence C D) := rfl

/-- Two preorders are equivalent iff there exists a monotone map satisfying `IsPreorderEquiv`. -/
theorem preorderEquivalent_iff_exists (C D : Type*) [Preorder C] [Preorder D] :
    PreorderEquivalent C D ↔ ∃ f : C →o D, IsPreorderEquiv f :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toFun, e.isPreorderEquiv⟩,
    fun ⟨f, g, h₁, h₂⟩ ↦ ⟨⟨f, g, h₁, h₂⟩⟩⟩

/-- For monotone maps `f : C →o D` and `g : D →o C`, `f` is left adjoint to `g` (equivalently
`g` is right adjoint to `f`) when `id ≤ g ∘ f` and `f ∘ g ≤ id`. -/
def IsPreorderAdjoint {C D : Type*} [Preorder C] [Preorder D] (f : C →o D) (g : D →o C) :
    Prop :=
  OrderHom.id ≤ g.comp f ∧ f.comp g ≤ OrderHom.id

/-- Definitional unfolding of `IsPreorderAdjoint`. -/
theorem isPreorderAdjoint_def {C D : Type*} [Preorder C] [Preorder D] (f : C →o D) (g : D →o C) :
    IsPreorderAdjoint f g = (OrderHom.id ≤ g.comp f ∧ f.comp g ≤ OrderHom.id) := rfl

/-- A monotone map is an equivalence of preorders iff it is order-reflecting and essentially
surjective. -/
theorem isPreorderEquiv_iff {C D : Type*} [Preorder C] [Preorder D] {f : C →o D} :
    IsPreorderEquiv f ↔
      (∀ c c' : C, f c ≤ f c' → c ≤ c') ∧ (∀ d : D, ∃ c : C, PreorderIso (f c) d) := by
  constructor
  · rintro ⟨g, hgf, hfg⟩
    refine ⟨fun c c' hcc' ↦ ?_, fun d ↦ ⟨g d, hfg.1 d, hfg.2 d⟩⟩
    exact (hgf.2 c).trans ((g.mono hcc').trans (hgf.1 c'))
  · rintro ⟨href, hsurj⟩
    let gFun : D → C := fun d ↦ Classical.choose (hsurj d)
    have hgSpec : ∀ d : D, PreorderIso (f (gFun d)) d :=
      fun d ↦ Classical.choose_spec (hsurj d)
    have hgMono : Monotone gFun := fun d₁ d₂ hd ↦
      href _ _ ((hgSpec d₁).1.trans (hd.trans (hgSpec d₂).2))
    let g : D →o C := ⟨gFun, hgMono⟩
    refine ⟨g, ⟨fun c ↦ href _ _ (hgSpec (f c)).1, fun c ↦ href _ _ (hgSpec (f c)).2⟩,
      ⟨fun d ↦ (hgSpec d).1, fun d ↦ (hgSpec d).2⟩⟩

/-- Construct a `PreorderEquivalence` from a proof of `IsPreorderEquiv`. -/
noncomputable def IsPreorderEquiv.toEquivalence {C D : Type*} [Preorder C] [Preorder D]
    {f : C →o D} (hf : IsPreorderEquiv f) : PreorderEquivalence C D where
  toFun := f
  invFun := Classical.choose hf
  left_inv := (Classical.choose_spec hf).1
  right_inv := (Classical.choose_spec hf).2

/-- Underlying forward map of `IsPreorderEquiv.toEquivalence`. -/
@[simp, grind =]
theorem IsPreorderEquiv.toEquivalence_toFun {C D : Type*} [Preorder C] [Preorder D]
    {f : C →o D} (hf : IsPreorderEquiv f) : hf.toEquivalence.toFun = f := rfl

/-- Unit-counit adjunction between monotone maps is equivalent to a Galois connection. -/
@[simp, grind =]
theorem isPreorderAdjoint_iff_galoisConnection {C D : Type*} [Preorder C] [Preorder D]
    (f : C →o D) (g : D →o C) : IsPreorderAdjoint f g ↔ GaloisConnection f g := by
  constructor
  · rintro ⟨hunit, hcounit⟩ c d
    exact ⟨fun hcd ↦ (hunit c).trans (g.mono hcd), fun hcd ↦ (f.mono hcd).trans (hcounit d)⟩
  · intro hgc
    exact ⟨fun c ↦ (hgc c (f c)).mp le_rfl, fun d ↦ (hgc (g d) d).mpr le_rfl⟩

/-- The forward and weak-inverse maps of a preorder equivalence form a left/right adjoint pair. -/
theorem PreorderEquivalence.isPreorderAdjoint_toFun_invFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) : IsPreorderAdjoint e.toFun e.invFun :=
  ⟨e.left_inv.2, e.right_inv.1⟩

/-- The weak-inverse and forward maps of a preorder equivalence form a left/right adjoint pair. -/
theorem PreorderEquivalence.isPreorderAdjoint_invFun_toFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) : IsPreorderAdjoint e.invFun e.toFun :=
  ⟨e.right_inv.2, e.left_inv.1⟩

/-- Adjunction characterization `e.toFun c ≤ d ↔ c ≤ e.invFun d` for a preorder equivalence. -/
theorem PreorderEquivalence.toFun_le_iff_le_invFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) {c : C} {d : D} : e.toFun c ≤ d ↔ c ≤ e.invFun d :=
  (isPreorderAdjoint_iff_galoisConnection e.toFun e.invFun).mp
    e.isPreorderAdjoint_toFun_invFun c d

/-- Adjunction characterization `e.invFun d ≤ c ↔ d ≤ e.toFun c` for a preorder equivalence. -/
theorem PreorderEquivalence.invFun_le_iff_le_toFun {C D : Type*} [Preorder C] [Preorder D]
    (e : PreorderEquivalence C D) {d : D} {c : C} : e.invFun d ≤ c ↔ d ≤ e.toFun c :=
  (isPreorderAdjoint_iff_galoisConnection e.invFun e.toFun).mp
    e.isPreorderAdjoint_invFun_toFun d c

/-- Right adjoints to a monotone map are unique up to preorder isomorphism. -/
theorem isPreorderAdjoint_unique_right {C D : Type*} [Preorder C] [Preorder D] {f : C →o D}
    {g g' : D →o C} (hg : IsPreorderAdjoint f g) (hg' : IsPreorderAdjoint f g') :
    PreorderIso g g' := by
  rw [isPreorderAdjoint_iff_galoisConnection] at hg hg'
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · exact (hg' (g d) d).mp ((hg (g d) d).mpr le_rfl)
  · exact (hg (g' d) d).mp ((hg' (g' d) d).mpr le_rfl)

/-- Left adjoints to a monotone map are unique up to preorder isomorphism. -/
theorem isPreorderAdjoint_unique_left {C D : Type*} [Preorder C] [Preorder D] {f f' : C →o D}
    {g : D →o C} (hf : IsPreorderAdjoint f g) (hf' : IsPreorderAdjoint f' g) :
    PreorderIso f f' := by
  rw [isPreorderAdjoint_iff_galoisConnection] at hf hf'
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · exact (hf c (f' c)).mpr ((hf' c (f' c)).mp le_rfl)
  · exact (hf' c (f c)).mpr ((hf c (f c)).mp le_rfl)

end Preorders

section MeetAndHeytingPreorders

/-- A preordered meet semi-lattice: a preorder equipped with a binary meet operation and a top
element, without requiring antisymmetry. -/
structure MeetPreorder where
  /-- Underlying type of the meet semi-lattice preorder. -/
  carrier : Type u
  /-- Preorder instance on the carrier. -/
  [instPreorder : Preorder carrier]
  /-- Binary meet operation. -/
  meet : carrier → carrier → carrier
  /-- Greatest (top) element. -/
  top : carrier
  /-- Meet is below its left argument. -/
  meet_le_left : ∀ a b : carrier, meet a b ≤ a
  /-- Meet is below its right argument. -/
  meet_le_right : ∀ a b : carrier, meet a b ≤ b
  /-- Universal lower bound property of the binary meet. -/
  le_meet : ∀ a b c : carrier, c ≤ a → c ≤ b → c ≤ meet a b
  /-- Every element is below `top`. -/
  le_top : ∀ a : carrier, a ≤ top

attribute [scoped instance] MeetPreorder.instPreorder

namespace MeetPreorder

/-- Monotonicity of binary meet in both arguments. -/
theorem meet_mono {D : MeetPreorder.{u}} {a₁ a₂ b₁ b₂ : D.carrier}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : D.meet a₁ b₁ ≤ D.meet a₂ b₂ :=
  D.le_meet a₂ b₂ (D.meet a₁ b₁) ((D.meet_le_left a₁ b₁).trans ha)
    ((D.meet_le_right a₁ b₁).trans hb)

/-- Congruence of binary meet under preorder isomorphism. -/
theorem meet_preorderIso {D : MeetPreorder.{u}} {a₁ a₂ b₁ b₂ : D.carrier}
    (ha : PreorderIso a₁ a₂) (hb : PreorderIso b₁ b₂) :
    PreorderIso (D.meet a₁ b₁) (D.meet a₂ b₂) :=
  ⟨meet_mono ha.1 hb.1, meet_mono ha.2 hb.2⟩

/-- Binary meet bundled as a monotone map from `D.carrier × D.carrier` to `D.carrier`. -/
def meetOrderHom (D : MeetPreorder.{u}) : D.carrier × D.carrier →o D.carrier where
  toFun p := D.meet p.1 p.2
  monotone' _ _ h := meet_mono h.1 h.2

/-- Evaluation of `meetOrderHom` on a pair. -/
@[simp, grind =]
theorem meetOrderHom_apply (D : MeetPreorder.{u}) (p : D.carrier × D.carrier) :
    D.meetOrderHom p = D.meet p.1 p.2 := rfl

/-- Diagonal map `d ↦ (d, d)` bundled as a monotone map from `D.carrier` to
`D.carrier × D.carrier`. -/
def diagOrderHom (D : MeetPreorder.{u}) : D.carrier →o D.carrier × D.carrier :=
  OrderHom.diag

/-- Evaluation of `diagOrderHom` on an element. -/
@[simp, grind =]
theorem diagOrderHom_apply (D : MeetPreorder.{u}) (d : D.carrier) :
    D.diagOrderHom d = (d, d) := rfl

/-- The diagonal monotone map is left adjoint to the binary meet monotone map. -/
theorem diagOrderHom_isPreorderAdjoint_meetOrderHom (D : MeetPreorder.{u}) :
    IsPreorderAdjoint D.diagOrderHom D.meetOrderHom := by
  rw [isPreorderAdjoint_iff_galoisConnection]
  intro d p
  exact ⟨fun h ↦ D.le_meet p.1 p.2 d h.1 h.2,
    fun h ↦ ⟨h.trans (D.meet_le_left p.1 p.2), h.trans (D.meet_le_right p.1 p.2)⟩⟩

/-- Canonical `MeetPreorder` induced by a Mathlib `SemilatticeInf` with `OrderTop`. -/
def ofSemilatticeInf (α : Type u) [SemilatticeInf α] [OrderTop α] : MeetPreorder.{u} where
  carrier := α
  meet := (· ⊓ ·)
  top := ⊤
  meet_le_left _ _ := inf_le_left
  meet_le_right _ _ := inf_le_right
  le_meet _ _ _ := le_inf
  le_top _ := OrderTop.le_top _

@[grind =]
theorem ofSemilatticeInf_carrier (α : Type u) [SemilatticeInf α] [OrderTop α] :
    (ofSemilatticeInf α).carrier = α := rfl

@[simp, grind =]
theorem ofSemilatticeInf_meet (α : Type u) [SemilatticeInf α] [OrderTop α] (a b : α) :
    (ofSemilatticeInf α).meet a b = a ⊓ b := rfl

@[simp, grind =]
theorem ofSemilatticeInf_top (α : Type u) [SemilatticeInf α] [OrderTop α] :
    (ofSemilatticeInf α).top = (⊤ : α) := rfl

end MeetPreorder

/-- A meet-preserving monotone map between preordered meet semi-lattices, preserving binary meets
and `top` up to preorder isomorphism. -/
@[ext]
structure MeetPreorderHom (D : MeetPreorder.{u}) (E : MeetPreorder.{v}) where
  /-- Underlying monotone map between the carrier preorders. -/
  toOrderHom : D.carrier →o E.carrier
  /-- Preservation of binary meets up to preorder isomorphism. -/
  map_meet : ∀ a b : D.carrier,
    PreorderIso (toOrderHom (D.meet a b)) (E.meet (toOrderHom a) (toOrderHom b))
  /-- Preservation of the top element up to preorder isomorphism. -/
  map_top : PreorderIso (toOrderHom D.top) E.top

/-- `FunLike` instance viewing a `MeetPreorderHom` as a function between carriers. -/
instance MeetPreorderHom.instFunLike (D : MeetPreorder.{u}) (E : MeetPreorder.{v}) :
    FunLike (MeetPreorderHom D E) D.carrier E.carrier where
  coe f := f.toOrderHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Evaluation of the underlying `OrderHom` of a `MeetPreorderHom`. -/
@[simp]
theorem MeetPreorderHom.toOrderHom_apply {D : MeetPreorder.{u}} {E : MeetPreorder.{v}}
    (f : MeetPreorderHom D E) (a : D.carrier) : f.toOrderHom a = f a := rfl

/-- Monotonicity of a `MeetPreorderHom`. -/
theorem MeetPreorderHom.mono {D : MeetPreorder.{u}} {E : MeetPreorder.{v}}
    (f : MeetPreorderHom D E) {a b : D.carrier} (h : a ≤ b) : f a ≤ f b :=
  f.toOrderHom.mono h

/-- Identity morphism of preordered meet semi-lattices. -/
def MeetPreorderHom.id (D : MeetPreorder.{u}) : MeetPreorderHom D D where
  toOrderHom := OrderHom.id
  map_meet a b := PreorderIso.refl (D.meet a b)
  map_top := PreorderIso.refl D.top

/-- Underlying monotone map of `MeetPreorderHom.id`. -/
@[simp, grind =]
theorem MeetPreorderHom.id_toOrderHom (D : MeetPreorder.{u}) :
    (MeetPreorderHom.id D).toOrderHom = OrderHom.id := rfl

/-- Pointwise evaluation of `MeetPreorderHom.id`. -/
@[simp, grind =]
theorem MeetPreorderHom.id_apply (D : MeetPreorder.{u}) (a : D.carrier) :
    MeetPreorderHom.id D a = a := rfl

/-- Composition of morphisms of preordered meet semi-lattices. -/
def MeetPreorderHom.comp {D : MeetPreorder.{u}} {E : MeetPreorder.{v}} {F : MeetPreorder.{w}}
    (g : MeetPreorderHom E F) (f : MeetPreorderHom D E) : MeetPreorderHom D F where
  toOrderHom := g.toOrderHom.comp f.toOrderHom
  map_meet a b :=
    (OrderHom.map_preorderIso g.toOrderHom (f.map_meet a b)).trans
      (g.map_meet (f.toOrderHom a) (f.toOrderHom b))
  map_top :=
    (OrderHom.map_preorderIso g.toOrderHom f.map_top).trans g.map_top

/-- Underlying monotone map of `MeetPreorderHom.comp`. -/
@[simp, grind =]
theorem MeetPreorderHom.comp_toOrderHom {D : MeetPreorder.{u}} {E : MeetPreorder.{v}}
    {F : MeetPreorder.{w}} (g : MeetPreorderHom E F) (f : MeetPreorderHom D E) :
    (g.comp f).toOrderHom = g.toOrderHom.comp f.toOrderHom := rfl

/-- Pointwise evaluation of `MeetPreorderHom.comp`. -/
@[simp, grind =]
theorem MeetPreorderHom.comp_apply {D : MeetPreorder.{u}} {E : MeetPreorder.{v}}
    {F : MeetPreorder.{w}} (g : MeetPreorderHom E F) (f : MeetPreorderHom D E) (a : D.carrier) :
    g.comp f a = g (f a) := rfl

/-- A Heyting preorder: a preordered meet semi-lattice equipped with a Heyting implication binary
operation right adjoint to binary meet. -/
structure HeytingPreorder extends MeetPreorder.{u} where
  /-- Heyting implication operation. -/
  himp : carrier → carrier → carrier
  /-- Heyting adjunction characterizing implication in terms of binary meet. -/
  meet_le_iff : ∀ a b c : carrier, meet a b ≤ c ↔ a ≤ himp b c

namespace HeytingPreorder

/-- Canonical `HeytingPreorder` induced by a Mathlib `GeneralizedHeytingAlgebra`. -/
def ofGeneralizedHeytingAlgebra (α : Type u) [GeneralizedHeytingAlgebra α] :
    HeytingPreorder.{u} where
  carrier := α; meet := (· ⊓ ·); top := ⊤
  meet_le_left _ _ := inf_le_left; meet_le_right _ _ := inf_le_right
  le_meet _ _ _ := le_inf; le_top _ := OrderTop.le_top _
  himp := (· ⇨ ·); meet_le_iff _ _ _ := le_himp_iff.symm

@[grind =] theorem ofGeneralizedHeytingAlgebra_carrier (α : Type u) [GeneralizedHeytingAlgebra α] :
    (ofGeneralizedHeytingAlgebra α).carrier = α := rfl
@[simp, grind =] theorem ofGeneralizedHeytingAlgebra_himp (α : Type u)
    [GeneralizedHeytingAlgebra α] (a b : α) : (ofGeneralizedHeytingAlgebra α).himp a b = a ⇨ b :=
  rfl

/-- Modus ponens inequality for Heyting implication. -/
theorem meet_himp_le {A : HeytingPreorder.{u}} (a b : A.carrier) :
    A.meet (A.himp a b) a ≤ b :=
  (A.meet_le_iff (A.himp a b) a b).mpr le_rfl

/-- Heyting implication is antitone in its first argument and monotone in its second argument. -/
theorem himp_mono {A : HeytingPreorder.{u}} {a₁ a₂ b₁ b₂ : A.carrier}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : A.himp a₁ b₁ ≤ A.himp a₂ b₂ := by
  rw [← A.meet_le_iff]
  exact (MeetPreorder.meet_mono le_rfl ha).trans ((meet_himp_le a₁ b₁).trans hb)

/-- Congruence of Heyting implication under preorder isomorphism. -/
theorem himp_preorderIso {A : HeytingPreorder.{u}} {a₁ a₂ b₁ b₂ : A.carrier}
    (ha : PreorderIso a₁ a₂) (hb : PreorderIso b₁ b₂) :
    PreorderIso (A.himp a₁ b₁) (A.himp a₂ b₂) :=
  ⟨himp_mono ha.2 hb.1, himp_mono ha.1 hb.2⟩

end HeytingPreorder

/-- A morphism of Heyting preorders: a meet-preserving monotone map that also preserves Heyting
implication up to preorder isomorphism. -/
@[ext]
structure HeytingPreorderHom (A : HeytingPreorder.{u}) (B : HeytingPreorder.{v})
    extends MeetPreorderHom A.toMeetPreorder B.toMeetPreorder where
  /-- Preservation of Heyting implication up to preorder isomorphism. -/
  map_himp : ∀ a b : A.carrier,
    PreorderIso (toOrderHom (A.himp a b)) (B.himp (toOrderHom a) (toOrderHom b))

/-- `FunLike` instance viewing a `HeytingPreorderHom` as a function between carriers. -/
instance HeytingPreorderHom.instFunLike (A : HeytingPreorder.{u}) (B : HeytingPreorder.{v}) :
    FunLike (HeytingPreorderHom A B) A.carrier B.carrier where
  coe f := f.toOrderHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Evaluation of the underlying `MeetPreorderHom` of a `HeytingPreorderHom`. -/
@[simp]
theorem HeytingPreorderHom.toMeetPreorderHom_apply {A : HeytingPreorder.{u}}
    {B : HeytingPreorder.{v}} (f : HeytingPreorderHom A B) (a : A.carrier) :
    f.toMeetPreorderHom a = f a := rfl

/-- Monotonicity of a `HeytingPreorderHom`. -/
theorem HeytingPreorderHom.mono {A : HeytingPreorder.{u}} {B : HeytingPreorder.{v}}
    (f : HeytingPreorderHom A B) {a b : A.carrier} (h : a ≤ b) : f a ≤ f b :=
  f.toOrderHom.mono h

/-- Identity morphism of Heyting preorders. -/
def HeytingPreorderHom.id (A : HeytingPreorder.{u}) : HeytingPreorderHom A A where
  __ := MeetPreorderHom.id A.toMeetPreorder
  map_himp a b := PreorderIso.refl (A.himp a b)

/-- Underlying meet-preorder morphism of `HeytingPreorderHom.id`. -/
@[simp, grind =]
theorem HeytingPreorderHom.id_toMeetPreorderHom (A : HeytingPreorder.{u}) :
    (HeytingPreorderHom.id A).toMeetPreorderHom = MeetPreorderHom.id A.toMeetPreorder := rfl

/-- Pointwise evaluation of `HeytingPreorderHom.id`. -/
@[simp, grind =]
theorem HeytingPreorderHom.id_apply (A : HeytingPreorder.{u}) (a : A.carrier) :
    HeytingPreorderHom.id A a = a := rfl

/-- Composition of morphisms of Heyting preorders. -/
def HeytingPreorderHom.comp {A : HeytingPreorder.{u}} {B : HeytingPreorder.{v}}
    {C : HeytingPreorder.{w}} (g : HeytingPreorderHom B C) (f : HeytingPreorderHom A B) :
    HeytingPreorderHom A C where
  __ := g.toMeetPreorderHom.comp f.toMeetPreorderHom
  map_himp a b :=
    (OrderHom.map_preorderIso g.toOrderHom (f.map_himp a b)).trans
      (g.map_himp (f.toOrderHom a) (f.toOrderHom b))

/-- Underlying meet-preorder morphism of `HeytingPreorderHom.comp`. -/
@[simp, grind =]
theorem HeytingPreorderHom.comp_toMeetPreorderHom {A : HeytingPreorder.{u}}
    {B : HeytingPreorder.{v}} {C : HeytingPreorder.{w}} (g : HeytingPreorderHom B C)
    (f : HeytingPreorderHom A B) :
    (g.comp f).toMeetPreorderHom = g.toMeetPreorderHom.comp f.toMeetPreorderHom := rfl

/-- Pointwise evaluation of `HeytingPreorderHom.comp`. -/
@[simp, grind =]
theorem HeytingPreorderHom.comp_apply {A : HeytingPreorder.{u}} {B : HeytingPreorder.{v}}
    {C : HeytingPreorder.{w}} (g : HeytingPreorderHom B C) (f : HeytingPreorderHom A B)
    (a : A.carrier) : g.comp f a = g (f a) := rfl

end MeetAndHeytingPreorders

section IndexedPreorders

/-- An indexed preorder over types in `Type u`: a contravariant functor assigning a preorder
fiber `fiber I` to each type `I : Type u` and a monotone reindexing map `reindex f` to each
function `f : J → I`. -/
structure IndexedPreorder where
  /-- Fiber type of predicates on `I`. -/
  fiber : Type u → Type v
  /-- Preorder instance on each fiber. -/
  [instPreorder : ∀ I : Type u, Preorder (fiber I)]
  /-- Contravariant reindexing monotone map along `f : J → I`. -/
  reindex : ∀ {I J : Type u}, (J → I) → (fiber I →o fiber J)
  /-- Reindexing along the identity is the identity monotone map. -/
  reindex_id : ∀ I : Type u, reindex (id : I → I) = OrderHom.id
  /-- Contravariant functoriality of reindexing under function composition. -/
  reindex_comp : ∀ {I J K : Type u} (g : K → J) (f : J → I),
    reindex (f ∘ g) = (reindex g).comp (reindex f)

attribute [scoped instance] IndexedPreorder.instPreorder

/-- Pointwise identity reindexing for an `IndexedPreorder`. -/
@[simp, grind =]
theorem IndexedPreorder.reindex_id_apply (D : IndexedPreorder.{u, v}) (I : Type u)
    (φ : D.fiber I) : D.reindex id φ = φ := by
  rw [D.reindex_id I]
  rfl

/-- Pointwise composition reindexing for an `IndexedPreorder`. -/
@[simp, grind =]
theorem IndexedPreorder.reindex_comp_apply (D : IndexedPreorder.{u, v}) {I J K : Type u}
    (g : K → J) (f : J → I) (φ : D.fiber I) :
    D.reindex (f ∘ g) φ = D.reindex g (D.reindex f φ) := by
  rw [D.reindex_comp g f]
  rfl

/-- An indexed meet semi-lattice over types in `Type u`. -/
structure IndexedMeetPreorder where
  /-- Fiber preordered meet semi-lattice at each index type `I`. -/
  fiber : Type u → MeetPreorder.{v}
  /-- Contravariant reindexing meet-preserving monotone map along `f : J → I`. -/
  reindex : ∀ {I J : Type u}, (J → I) → MeetPreorderHom (fiber I) (fiber J)
  /-- Reindexing along the identity is the identity morphism. -/
  reindex_id : ∀ I : Type u, reindex (id : I → I) = MeetPreorderHom.id (fiber I)
  /-- Contravariant functoriality of reindexing under function composition. -/
  reindex_comp : ∀ {I J K : Type u} (g : K → J) (f : J → I),
    reindex (f ∘ g) = (reindex g).comp (reindex f)

/-- Underlying indexed preorder of an `IndexedMeetPreorder`. -/
def IndexedMeetPreorder.toIndexedPreorder (M : IndexedMeetPreorder.{u, v}) :
    IndexedPreorder.{u, v} where
  fiber I := (M.fiber I).carrier
  instPreorder I := (M.fiber I).instPreorder
  reindex f := (M.reindex f).toOrderHom
  reindex_id I := by rw [M.reindex_id I, MeetPreorderHom.id_toOrderHom]
  reindex_comp g f := by rw [M.reindex_comp g f, MeetPreorderHom.comp_toOrderHom]

/-- Fiber of `M.toIndexedPreorder`. -/
@[simp, grind =]
theorem IndexedMeetPreorder.toIndexedPreorder_fiber (M : IndexedMeetPreorder.{u, v})
    (I : Type u) : M.toIndexedPreorder.fiber I = (M.fiber I).carrier := rfl

/-- Reindexing map of `M.toIndexedPreorder`. -/
@[simp, grind =]
theorem IndexedMeetPreorder.toIndexedPreorder_reindex (M : IndexedMeetPreorder.{u, v})
    {I J : Type u} (f : J → I) : M.toIndexedPreorder.reindex f = (M.reindex f).toOrderHom := rfl

/-- Pointwise identity reindexing for an `IndexedMeetPreorder`. -/
@[simp, grind =]
theorem IndexedMeetPreorder.reindex_id_apply (M : IndexedMeetPreorder.{u, v}) (I : Type u)
    (φ : (M.fiber I).carrier) : M.reindex id φ = φ := by
  rw [M.reindex_id I, MeetPreorderHom.id_apply]

/-- Pointwise composition reindexing for an `IndexedMeetPreorder`. -/
@[simp, grind =]
theorem IndexedMeetPreorder.reindex_comp_apply (M : IndexedMeetPreorder.{u, v}) {I J K : Type u}
    (g : K → J) (f : J → I) (φ : (M.fiber I).carrier) :
    M.reindex (f ∘ g) φ = M.reindex g (M.reindex f φ) := by
  rw [M.reindex_comp g f, MeetPreorderHom.comp_apply]

/-- An indexed Heyting preorder over types in `Type u`. -/
structure IndexedHeytingPreorder where
  /-- Fiber Heyting preorder at each index type `I`. -/
  fiber : Type u → HeytingPreorder.{v}
  /-- Contravariant reindexing Heyting preorder morphism along `f : J → I`. -/
  reindex : ∀ {I J : Type u}, (J → I) → HeytingPreorderHom (fiber I) (fiber J)
  /-- Reindexing along the identity is the identity morphism. -/
  reindex_id : ∀ I : Type u, reindex (id : I → I) = HeytingPreorderHom.id (fiber I)
  /-- Contravariant functoriality of reindexing under function composition. -/
  reindex_comp : ∀ {I J K : Type u} (g : K → J) (f : J → I),
    reindex (f ∘ g) = (reindex g).comp (reindex f)

/-- Underlying indexed meet semi-lattice of an `IndexedHeytingPreorder`. -/
def IndexedHeytingPreorder.toIndexedMeetPreorder (H : IndexedHeytingPreorder.{u, v}) :
    IndexedMeetPreorder.{u, v} where
  fiber I := (H.fiber I).toMeetPreorder
  reindex f := (H.reindex f).toMeetPreorderHom
  reindex_id I := by rw [H.reindex_id I, HeytingPreorderHom.id_toMeetPreorderHom]
  reindex_comp g f := by rw [H.reindex_comp g f, HeytingPreorderHom.comp_toMeetPreorderHom]

/-- Underlying indexed preorder of an `IndexedHeytingPreorder`. -/
def IndexedHeytingPreorder.toIndexedPreorder (H : IndexedHeytingPreorder.{u, v}) :
    IndexedPreorder.{u, v} :=
  H.toIndexedMeetPreorder.toIndexedPreorder

/-- Fiber of `H.toIndexedMeetPreorder`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.toIndexedMeetPreorder_fiber (H : IndexedHeytingPreorder.{u, v})
    (I : Type u) : H.toIndexedMeetPreorder.fiber I = (H.fiber I).toMeetPreorder := rfl

/-- Reindexing map of `H.toIndexedMeetPreorder`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.toIndexedMeetPreorder_reindex (H : IndexedHeytingPreorder.{u, v})
    {I J : Type u} (f : J → I) :
    H.toIndexedMeetPreorder.reindex f = (H.reindex f).toMeetPreorderHom := rfl

/-- Fiber of `H.toIndexedPreorder`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.toIndexedPreorder_fiber (H : IndexedHeytingPreorder.{u, v})
    (I : Type u) : H.toIndexedPreorder.fiber I = (H.fiber I).carrier := rfl

/-- Reindexing map of `H.toIndexedPreorder`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.toIndexedPreorder_reindex (H : IndexedHeytingPreorder.{u, v})
    {I J : Type u} (f : J → I) :
    H.toIndexedPreorder.reindex f = (H.reindex f).toOrderHom := rfl

/-- Pointwise identity reindexing for an `IndexedHeytingPreorder`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.reindex_id_apply (H : IndexedHeytingPreorder.{u, v}) (I : Type u)
    (φ : (H.fiber I).carrier) : H.reindex id φ = φ := by
  rw [H.reindex_id I, HeytingPreorderHom.id_apply]

/-- Pointwise composition reindexing for an `IndexedHeytingPreorder`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.reindex_comp_apply (H : IndexedHeytingPreorder.{u, v})
    {I J K : Type u} (g : K → J) (f : J → I) (φ : (H.fiber I).carrier) :
    H.reindex (f ∘ g) φ = H.reindex g (H.reindex f φ) := by
  rw [H.reindex_comp g f, HeytingPreorderHom.comp_apply]

/-- An indexed monotone map between indexed preorders: a family of fiberwise monotone maps that is
pseudo-natural up to preorder isomorphism with respect to reindexing. -/
@[ext]
structure IndexedMonotoneMap (D : IndexedPreorder.{u, v}) (E : IndexedPreorder.{u, w}) where
  /-- Component monotone map at each index type `I`. -/
  app : ∀ I : Type u, D.fiber I →o E.fiber I
  /-- Pseudo-naturality up to preorder isomorphism along reindexing. -/
  naturality : ∀ {I J : Type u} (f : J → I) (φ : D.fiber I),
    PreorderIso (app J (D.reindex f φ)) (E.reindex f (app I φ))

/-- Identity indexed monotone map on an indexed preorder. -/
def IndexedMonotoneMap.id (D : IndexedPreorder.{u, v}) : IndexedMonotoneMap D D where
  app _ := OrderHom.id
  naturality f φ := PreorderIso.refl (D.reindex f φ)

/-- Component evaluation of `IndexedMonotoneMap.id`. -/
@[simp, grind =]
theorem IndexedMonotoneMap.id_app (D : IndexedPreorder.{u, v}) (I : Type u) :
    (IndexedMonotoneMap.id D).app I = OrderHom.id := rfl

/-- Composition of indexed monotone maps. -/
def IndexedMonotoneMap.comp {D : IndexedPreorder.{u, v₁}} {E : IndexedPreorder.{u, v₂}}
    {F : IndexedPreorder.{u, v₃}} (τ : IndexedMonotoneMap E F) (σ : IndexedMonotoneMap D E) :
    IndexedMonotoneMap D F where
  app I := (τ.app I).comp (σ.app I)
  naturality f φ :=
    (OrderHom.map_preorderIso (τ.app _) (σ.naturality f φ)).trans
      (τ.naturality f (σ.app _ φ))

/-- Component evaluation of `IndexedMonotoneMap.comp`. -/
@[simp, grind =]
theorem IndexedMonotoneMap.comp_app {D : IndexedPreorder.{u, v₁}} {E : IndexedPreorder.{u, v₂}}
    {F : IndexedPreorder.{u, v₃}} (τ : IndexedMonotoneMap E F) (σ : IndexedMonotoneMap D E)
    (I : Type u) : (τ.comp σ).app I = (τ.app I).comp (σ.app I) := rfl

/-- Pointwise preorder on indexed monotone maps: `σ ≤ τ` iff `σ.app I ≤ τ.app I` for all `I`. -/
instance IndexedMonotoneMap.instPreorder (D : IndexedPreorder.{u, v}) (E : IndexedPreorder.{u, w}) :
    Preorder (IndexedMonotoneMap D E) where
  le σ τ := ∀ I : Type u, σ.app I ≤ τ.app I
  le_refl σ _ := le_rfl
  le_trans _ _ _ h₁ h₂ I := (h₁ I).trans (h₂ I)

/-- Definitional unfolding of inequality on indexed monotone maps. -/
theorem IndexedMonotoneMap.le_def {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (σ τ : IndexedMonotoneMap D E) : (σ ≤ τ) = (∀ I : Type u, σ.app I ≤ τ.app I) := rfl

/-- Characterization of inequality on indexed monotone maps. -/
@[simp, grind =]
theorem IndexedMonotoneMap.le_iff {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    {σ τ : IndexedMonotoneMap D E} : σ ≤ τ ↔ ∀ I : Type u, σ.app I ≤ τ.app I := Iff.rfl

/-- An indexed monotone map `σ : D → E` is an equivalence when it has an indexed monotone weak
inverse `τ : E → D` with `τ ∘ σ ≅ id` and `σ ∘ τ ≅ id`. -/
def IsIndexedEquiv {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (σ : IndexedMonotoneMap D E) : Prop :=
  ∃ τ : IndexedMonotoneMap E D,
    PreorderIso (τ.comp σ) (IndexedMonotoneMap.id D) ∧
      PreorderIso (σ.comp τ) (IndexedMonotoneMap.id E)

/-- Definitional unfolding of `IsIndexedEquiv`. -/
theorem isIndexedEquiv_def {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (σ : IndexedMonotoneMap D E) :
    IsIndexedEquiv σ =
      (∃ τ : IndexedMonotoneMap E D,
        PreorderIso (τ.comp σ) (IndexedMonotoneMap.id D) ∧
          PreorderIso (σ.comp τ) (IndexedMonotoneMap.id E)) := rfl

/-- A bundled equivalence between indexed preorders `D` and `E`. -/
@[ext]
structure IndexedEquivalence (D : IndexedPreorder.{u, v}) (E : IndexedPreorder.{u, w}) where
  /-- Forward indexed monotone map. -/
  toFun : IndexedMonotoneMap D E
  /-- Weak-inverse indexed monotone map. -/
  invFun : IndexedMonotoneMap E D
  /-- Left inverse condition up to preorder isomorphism. -/
  left_inv : PreorderIso (invFun.comp toFun) (IndexedMonotoneMap.id D)
  /-- Right inverse condition up to preorder isomorphism. -/
  right_inv : PreorderIso (toFun.comp invFun) (IndexedMonotoneMap.id E)

/-- Identity equivalence on an indexed preorder. -/
def IndexedEquivalence.refl (D : IndexedPreorder.{u, v}) : IndexedEquivalence D D where
  toFun := IndexedMonotoneMap.id D
  invFun := IndexedMonotoneMap.id D
  left_inv := PreorderIso.refl (IndexedMonotoneMap.id D)
  right_inv := PreorderIso.refl (IndexedMonotoneMap.id D)

/-- Inverse of an indexed preorder equivalence. -/
def IndexedEquivalence.symm {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) : IndexedEquivalence E D where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of indexed preorder equivalences. -/
def IndexedEquivalence.trans {D : IndexedPreorder.{u, v₁}} {E : IndexedPreorder.{u, v₂}}
    {F : IndexedPreorder.{u, v₃}} (e₁ : IndexedEquivalence D E) (e₂ : IndexedEquivalence E F) :
    IndexedEquivalence D F where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := by
    refine ⟨fun I d ↦ ?_, fun I d ↦ ?_⟩
    · exact ((e₁.invFun.app I).mono (e₂.left_inv.1 I (e₁.toFun.app I d))).trans
        (e₁.left_inv.1 I d)
    · exact (e₁.left_inv.2 I d).trans
        ((e₁.invFun.app I).mono (e₂.left_inv.2 I (e₁.toFun.app I d)))
  right_inv := by
    refine ⟨fun I f ↦ ?_, fun I f ↦ ?_⟩
    · exact ((e₂.toFun.app I).mono (e₁.right_inv.1 I (e₂.invFun.app I f))).trans
        (e₂.right_inv.1 I f)
    · exact (e₂.right_inv.2 I f).trans
        ((e₂.toFun.app I).mono (e₁.right_inv.2 I (e₂.invFun.app I f)))

/-- Levelwise preorder equivalence induced at each index type `I`. -/
def IndexedEquivalence.levelwise {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) (I : Type u) : PreorderEquivalence (D.fiber I) (E.fiber I) where
  toFun := e.toFun.app I
  invFun := e.invFun.app I
  left_inv := ⟨fun φ ↦ e.left_inv.1 I φ, fun φ ↦ e.left_inv.2 I φ⟩
  right_inv := ⟨fun ψ ↦ e.right_inv.1 I ψ, fun ψ ↦ e.right_inv.2 I ψ⟩

/-- Forward map of `IndexedEquivalence.refl`. -/
@[simp, grind =]
theorem IndexedEquivalence.refl_toFun (D : IndexedPreorder.{u, v}) :
    (IndexedEquivalence.refl D).toFun = IndexedMonotoneMap.id D := rfl

/-- Weak-inverse map of `IndexedEquivalence.refl`. -/
@[simp, grind =]
theorem IndexedEquivalence.refl_invFun (D : IndexedPreorder.{u, v}) :
    (IndexedEquivalence.refl D).invFun = IndexedMonotoneMap.id D := rfl

/-- Forward map of `IndexedEquivalence.symm`. -/
@[simp, grind =]
theorem IndexedEquivalence.symm_toFun {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) : e.symm.toFun = e.invFun := rfl

/-- Weak-inverse map of `IndexedEquivalence.symm`. -/
@[simp, grind =]
theorem IndexedEquivalence.symm_invFun {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) : e.symm.invFun = e.toFun := rfl

/-- Forward map of `IndexedEquivalence.trans`. -/
@[simp, grind =]
theorem IndexedEquivalence.trans_toFun {D : IndexedPreorder.{u, v₁}}
    {E : IndexedPreorder.{u, v₂}} {F : IndexedPreorder.{u, v₃}}
    (e₁ : IndexedEquivalence D E) (e₂ : IndexedEquivalence E F) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := rfl

/-- Weak-inverse map of `IndexedEquivalence.trans`. -/
@[simp, grind =]
theorem IndexedEquivalence.trans_invFun {D : IndexedPreorder.{u, v₁}}
    {E : IndexedPreorder.{u, v₂}} {F : IndexedPreorder.{u, v₃}}
    (e₁ : IndexedEquivalence D E) (e₂ : IndexedEquivalence E F) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := rfl

/-- Forward map of `IndexedEquivalence.levelwise`. -/
@[simp, grind =]
theorem IndexedEquivalence.levelwise_toFun {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} (e : IndexedEquivalence D E) (I : Type u) :
    (e.levelwise I).toFun = e.toFun.app I := rfl

/-- Weak-inverse map of `IndexedEquivalence.levelwise`. -/
@[simp, grind =]
theorem IndexedEquivalence.levelwise_invFun {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} (e : IndexedEquivalence D E) (I : Type u) :
    (e.levelwise I).invFun = e.invFun.app I := rfl

/-- Pointwise left-inverse isomorphism for an indexed equivalence. -/
theorem IndexedEquivalence.invFun_toFun {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) (I : Type u) (φ : D.fiber I) :
    PreorderIso (e.invFun.app I (e.toFun.app I φ)) φ :=
  (e.levelwise I).invFun_toFun φ

/-- Pointwise right-inverse isomorphism for an indexed equivalence. -/
theorem IndexedEquivalence.toFun_invFun {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) (I : Type u) (ψ : E.fiber I) :
    PreorderIso (e.toFun.app I (e.invFun.app I ψ)) ψ :=
  (e.levelwise I).toFun_invFun ψ

/-- Forward maps of an indexed equivalence reflect and preserve fiber inequalities. -/
theorem IndexedEquivalence.toFun_le_iff {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) {I : Type u} {φ φ' : D.fiber I} :
    e.toFun.app I φ ≤ e.toFun.app I φ' ↔ φ ≤ φ' :=
  (e.levelwise I).toFun_le_iff

/-- Weak-inverse maps of an indexed equivalence reflect and preserve fiber inequalities. -/
theorem IndexedEquivalence.invFun_le_iff {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    (e : IndexedEquivalence D E) {I : Type u} {ψ ψ' : E.fiber I} :
    e.invFun.app I ψ ≤ e.invFun.app I ψ' ↔ ψ ≤ ψ' :=
  (e.levelwise I).invFun_le_iff

/-- Levelwise adjunction `e.toFun.app I φ ≤ ψ ↔ φ ≤ e.invFun.app I ψ`. -/
theorem IndexedEquivalence.toFun_le_iff_le_invFun {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} (e : IndexedEquivalence D E) {I : Type u}
    {φ : D.fiber I} {ψ : E.fiber I} :
    e.toFun.app I φ ≤ ψ ↔ φ ≤ e.invFun.app I ψ :=
  (e.levelwise I).toFun_le_iff_le_invFun

/-- Levelwise adjunction `e.invFun.app I ψ ≤ φ ↔ ψ ≤ e.toFun.app I φ`. -/
theorem IndexedEquivalence.invFun_le_iff_le_toFun {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} (e : IndexedEquivalence D E) {I : Type u}
    {ψ : E.fiber I} {φ : D.fiber I} :
    e.invFun.app I ψ ≤ φ ↔ ψ ≤ e.toFun.app I φ :=
  (e.levelwise I).invFun_le_iff_le_toFun

/-- The forward indexed map of an `IndexedEquivalence` satisfies `IsIndexedEquiv`. -/
theorem IndexedEquivalence.isIndexedEquiv {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} (e : IndexedEquivalence D E) : IsIndexedEquiv e.toFun :=
  ⟨e.invFun, e.left_inv, e.right_inv⟩

/-- Two indexed preorders `D` and `E` are equivalent when there exists an `IndexedEquivalence`
between them. -/
def IndexedEquivalent (D : IndexedPreorder.{u, v}) (E : IndexedPreorder.{u, w}) : Prop :=
  Nonempty (IndexedEquivalence D E)

/-- Definitional unfolding of `IndexedEquivalent`. -/
theorem indexedEquivalent_def (D : IndexedPreorder.{u, v}) (E : IndexedPreorder.{u, w}) :
    IndexedEquivalent D E = Nonempty (IndexedEquivalence D E) := rfl

/-- Two indexed preorders are equivalent iff there exists an indexed monotone map satisfying
`IsIndexedEquiv`. -/
theorem indexedEquivalent_iff_exists (D : IndexedPreorder.{u, v}) (E : IndexedPreorder.{u, w}) :
    IndexedEquivalent D E ↔ ∃ σ : IndexedMonotoneMap D E, IsIndexedEquiv σ :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toFun, e.isIndexedEquiv⟩, fun ⟨σ, τ, h₁, h₂⟩ ↦ ⟨⟨σ, τ, h₁, h₂⟩⟩⟩

/-- An indexed monotone map is an equivalence iff each component `σ.app I` is order-reflecting
and essentially surjective. -/
theorem isIndexedEquiv_iff {D : IndexedPreorder.{u, v}} {E : IndexedPreorder.{u, w}}
    {σ : IndexedMonotoneMap D E} :
    IsIndexedEquiv σ ↔
      ∀ I : Type u, (∀ φ ψ : D.fiber I, σ.app I φ ≤ σ.app I ψ → φ ≤ ψ) ∧
        (∀ ψ : E.fiber I, ∃ φ : D.fiber I, PreorderIso (σ.app I φ) ψ) := by
  constructor
  · rintro ⟨τ, hτσ, hστ⟩ I
    rw [← isPreorderEquiv_iff]
    exact ⟨τ.app I, ⟨fun φ ↦ hτσ.1 I φ, fun φ ↦ hτσ.2 I φ⟩,
      ⟨fun ψ ↦ hστ.1 I ψ, fun ψ ↦ hστ.2 I ψ⟩⟩
  · intro hI
    have hcomp : ∀ I : Type u, IsPreorderEquiv (σ.app I) :=
      fun I ↦ isPreorderEquiv_iff.mpr (hI I)
    let τApp : ∀ I : Type u, E.fiber I →o D.fiber I := fun I ↦ (hcomp I).toEquivalence.invFun
    have hleft : ∀ (I : Type u) (φ : D.fiber I), PreorderIso (τApp I (σ.app I φ)) φ :=
      fun I φ ↦ (hcomp I).toEquivalence.invFun_toFun φ
    have hright : ∀ (I : Type u) (ψ : E.fiber I), PreorderIso (σ.app I (τApp I ψ)) ψ :=
      fun I ψ ↦ (hcomp I).toEquivalence.toFun_invFun ψ
    have hnat : ∀ {I J : Type u} (f : J → I) (ψ : E.fiber I),
        PreorderIso (τApp J (E.reindex f ψ)) (D.reindex f (τApp I ψ)) := by
      intro I J f ψ
      have hσ : PreorderIso (σ.app J (τApp J (E.reindex f ψ)))
          (σ.app J (D.reindex f (τApp I ψ))) := by
        refine (hright J (E.reindex f ψ)).trans ?_
        refine PreorderIso.trans ?_ (σ.naturality f (τApp I ψ)).symm
        exact OrderHom.map_preorderIso (E.reindex f) (hright I ψ).symm
      exact ⟨(hI J).1 _ _ hσ.1, (hI J).1 _ _ hσ.2⟩
    let τ : IndexedMonotoneMap E D := ⟨τApp, hnat⟩
    exact ⟨τ, ⟨fun I φ ↦ (hleft I φ).1, fun I φ ↦ (hleft I φ).2⟩,
      ⟨fun I ψ ↦ (hright I ψ).1, fun I ψ ↦ (hright I ψ).2⟩⟩

/-- Construct an `IndexedEquivalence` from a proof of `IsIndexedEquiv`. -/
noncomputable def IsIndexedEquiv.toEquivalence {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} {σ : IndexedMonotoneMap D E} (hσ : IsIndexedEquiv σ) :
    IndexedEquivalence D E where
  toFun := σ
  invFun := Classical.choose hσ
  left_inv := (Classical.choose_spec hσ).1
  right_inv := (Classical.choose_spec hσ).2

/-- Underlying forward map of `IsIndexedEquiv.toEquivalence`. -/
@[simp, grind =]
theorem IsIndexedEquiv.toEquivalence_toFun {D : IndexedPreorder.{u, v}}
    {E : IndexedPreorder.{u, w}} {σ : IndexedMonotoneMap D E} (hσ : IsIndexedEquiv σ) :
    hσ.toEquivalence.toFun = σ := rfl

end IndexedPreorders

section Triposes

/-- A commutative square `(p, q, f, g)` of types and functions is a pullback square when
`f (p x) = g (q x)` for all `x : P` and every matching pair `(j, k)` with `f j = g k` arises
from a unique `x : P`. -/
def IsPullbackSquare {P J K I : Type u} (p : P → J) (q : P → K) (f : J → I) (g : K → I) :
    Prop :=
  (∀ x : P, f (p x) = g (q x)) ∧ ∀ (j : J) (k : K), f j = g k → ∃! x : P, p x = j ∧ q x = k

/-- Definitional unfolding of `IsPullbackSquare`. -/
theorem isPullbackSquare_def {P J K I : Type u} (p : P → J) (q : P → K) (f : J → I) (g : K → I) :
    IsPullbackSquare p q f g =
      ((∀ x : P, f (p x) = g (q x)) ∧
        ∀ (j : J) (k : K), f j = g k → ∃! x : P, p x = j ∧ q x = k) := rfl

/-- Characterization of a pullback square. -/
@[simp, grind =]
theorem isPullbackSquare_iff {P J K I : Type u} {p : P → J} {q : P → K} {f : J → I}
    {g : K → I} :
    IsPullbackSquare p q f g ↔
      (∀ x : P, f (p x) = g (q x)) ∧
        ∀ (j : J) (k : K), f j = g k → ∃! x : P, p x = j ∧ q x = k := Iff.rfl

/-- Commutativity of a pullback square. -/
theorem IsPullbackSquare.comm {P J K I : Type u} {p : P → J} {q : P → K} {f : J → I} {g : K → I}
    (h : IsPullbackSquare p q f g) (x : P) : f (p x) = g (q x) :=
  h.1 x

/-- Unique-witness condition of a pullback square. -/
theorem IsPullbackSquare.existsUnique {P J K I : Type u} {p : P → J} {q : P → K} {f : J → I}
    {g : K → I} (h : IsPullbackSquare p q f g) {j : J} {k : K} (hjk : f j = g k) :
    ∃! x : P, p x = j ∧ q x = k :=
  h.2 j k hjk

/-- Biconditional unique-witness characterization for a pullback square. -/
theorem IsPullbackSquare.iff_existsUnique {P J K I : Type u} {p : P → J} {q : P → K} {f : J → I}
    {g : K → I} (h : IsPullbackSquare p q f g) (j : J) (k : K) :
    f j = g k ↔ ∃! x : P, p x = j ∧ q x = k :=
  ⟨h.existsUnique, fun ⟨x, ⟨hp, hq⟩, _⟩ ↦ hp ▸ hq ▸ h.comm x⟩

/-- Biconditional existence characterization for a pullback square. -/
theorem IsPullbackSquare.iff_exists {P J K I : Type u} {p : P → J} {q : P → K} {f : J → I}
    {g : K → I} (h : IsPullbackSquare p q f g) (j : J) (k : K) :
    f j = g k ↔ ∃ x : P, p x = j ∧ q x = k :=
  ⟨fun hjk ↦ let ⟨x, hx, _⟩ := h.existsUnique hjk; ⟨x, hx⟩,
    fun ⟨x, hp, hq⟩ ↦ hp ▸ hq ▸ h.comm x⟩

/-- Equivalence between `IsPullbackSquare` and the conjunction of square commutativity with the
unique-witness biconditional. -/
theorem isPullbackSquare_iff_comm_and_iff_existsUnique {P J K I : Type u} {p : P → J}
    {q : P → K} {f : J → I} {g : K → I} :
    IsPullbackSquare p q f g ↔
      (∀ x : P, f (p x) = g (q x)) ∧
        ∀ (j : J) (k : K), f j = g k ↔ ∃! x : P, p x = j ∧ q x = k :=
  ⟨fun h ↦ ⟨h.comm, h.iff_existsUnique⟩, fun ⟨hc, hb⟩ ↦ ⟨hc, fun j k hjk ↦ (hb j k).mp hjk⟩⟩

/-- A tripos over types in `Type u`: an indexed Heyting preorder equipped with right adjoint
universal quantification along every function, satisfying the Beck–Chevalley condition for
pullback squares, and possessing a generic predicate. -/
structure Tripos extends IndexedHeytingPreorder.{u, v} where
  /-- Universal quantification along `f : J → I` as a monotone map `fiber J →o fiber I`. -/
  forallQuant : ∀ {J I : Type u}, (J → I) → ((fiber J).carrier →o (fiber I).carrier)
  /-- Universal quantification `forallQuant f` is right adjoint to reindexing `reindex f`. -/
  adj_forall : ∀ {J I : Type u} (f : J → I),
    IsPreorderAdjoint (reindex f).toOrderHom (forallQuant f)
  /-- Beck–Chevalley condition: `∀_q (p^* φ) ≅ g^* (∀_f φ)` for every pullback square. -/
  beckChevalley : ∀ {P J K I : Type u} {p : P → J} {q : P → K} {f : J → I} {g : K → I},
    IsPullbackSquare p q f g → ∀ φ : (fiber J).carrier,
      PreorderIso (forallQuant q ((reindex p).toOrderHom φ))
        ((reindex g).toOrderHom (forallQuant f φ))
  /-- Object of propositions classifying all predicates up to isomorphism. -/
  PropObj : Type u
  /-- Generic predicate on `PropObj`. -/
  genericPred : (fiber PropObj).carrier
  /-- Every predicate `φ` on `I` is isomorphic to a reindexing of `genericPred`. -/
  isGeneric : ∀ (I : Type u) (φ : (fiber I).carrier),
    ∃ χ : I → PropObj, PreorderIso φ ((reindex χ).toOrderHom genericPred)

namespace Tripos

/-- Galois connection form of universal quantification adjunction in a tripos. -/
theorem galoisConnection_forall (T : Tripos.{u, v}) {J I : Type u} (f : J → I) :
    GaloisConnection (T.reindex f).toOrderHom (T.forallQuant f) :=
  (isPreorderAdjoint_iff_galoisConnection _ _).mp (T.adj_forall f)

/-- Adjunction characterization `f^* φ ≤ ψ ↔ φ ≤ ∀_f ψ` in a tripos. -/
theorem reindex_le_iff_le_forallQuant (T : Tripos.{u, v}) {J I : Type u} (f : J → I)
    (φ : (T.fiber I).carrier) (ψ : (T.fiber J).carrier) :
    (T.reindex f).toOrderHom φ ≤ ψ ↔ φ ≤ T.forallQuant f ψ :=
  T.galoisConnection_forall f φ ψ

end Tripos

/-- Fiber Heyting preorder obtained by transporting along an indexed equivalence. -/
def IndexedHeytingPreorder.equivFiber {D : IndexedPreorder.{u, v}}
    (H : IndexedHeytingPreorder.{u, w}) (e : IndexedEquivalence D H.toIndexedPreorder)
    (I : Type u) : HeytingPreorder.{v} where
  carrier := D.fiber I
  instPreorder := D.instPreorder I
  meet φ ψ := e.invFun.app I ((H.fiber I).meet (e.toFun.app I φ) (e.toFun.app I ψ))
  top := e.invFun.app I (H.fiber I).top
  meet_le_left _ _ := (e.invFun_le_iff_le_toFun).mpr ((H.fiber I).meet_le_left _ _)
  meet_le_right _ _ := (e.invFun_le_iff_le_toFun).mpr ((H.fiber I).meet_le_right _ _)
  le_meet _ _ _ hθφ hθψ :=
    (e.toFun_le_iff_le_invFun).mp
      ((H.fiber I).le_meet _ _ _ ((e.toFun.app I).mono hθφ) ((e.toFun.app I).mono hθψ))
  le_top _ := (e.toFun_le_iff_le_invFun).mp ((H.fiber I).le_top _)
  himp φ ψ := e.invFun.app I ((H.fiber I).himp (e.toFun.app I φ) (e.toFun.app I ψ))
  meet_le_iff _ _ _ :=
    (e.invFun_le_iff_le_toFun (I := I)).trans
      (((H.fiber I).meet_le_iff _ _ _).trans
        (e.toFun_le_iff_le_invFun (I := I)))

/-- Reindexing Heyting morphism obtained by transporting along an indexed equivalence. -/
def IndexedHeytingPreorder.equivReindex {D : IndexedPreorder.{u, v}}
    (H : IndexedHeytingPreorder.{u, w}) (e : IndexedEquivalence D H.toIndexedPreorder)
    {I J : Type u} (f : J → I) :
    HeytingPreorderHom (IndexedHeytingPreorder.equivFiber H e I)
      (IndexedHeytingPreorder.equivFiber H e J) where
  toOrderHom := D.reindex f
  map_meet φ ψ := by
    refine (e.invFun.naturality f _).symm.trans ?_
    refine (OrderHom.map_preorderIso (e.invFun.app J)
      ((H.reindex f).map_meet (e.toFun.app I φ) (e.toFun.app I ψ))).trans ?_
    exact OrderHom.map_preorderIso (e.invFun.app J)
      (MeetPreorder.meet_preorderIso (e.toFun.naturality f φ).symm
        (e.toFun.naturality f ψ).symm)
  map_top :=
    (e.invFun.naturality f _).symm.trans
      (OrderHom.map_preorderIso (e.invFun.app J) (H.reindex f).map_top)
  map_himp φ ψ := by
    refine (e.invFun.naturality f _).symm.trans ?_
    refine (OrderHom.map_preorderIso (e.invFun.app J)
      ((H.reindex f).map_himp (e.toFun.app I φ) (e.toFun.app I ψ))).trans ?_
    exact OrderHom.map_preorderIso (e.invFun.app J)
      (HeytingPreorder.himp_preorderIso (e.toFun.naturality f φ).symm
        (e.toFun.naturality f ψ).symm)

/-- Transport an `IndexedHeytingPreorder` structure `H` onto an equivalent indexed preorder `D`
along an `IndexedEquivalence D H.toIndexedPreorder`, keeping the underlying `IndexedPreorder`
definitionally equal to `D`. -/
def IndexedHeytingPreorder.ofIndexedEquiv {D : IndexedPreorder.{u, v}}
    (H : IndexedHeytingPreorder.{u, w}) (e : IndexedEquivalence D H.toIndexedPreorder) :
    IndexedHeytingPreorder.{u, v} where
  fiber := IndexedHeytingPreorder.equivFiber H e
  reindex := IndexedHeytingPreorder.equivReindex H e
  reindex_id I := by
    apply DFunLike.ext
    intro φ
    exact congrArg (fun h : D.fiber I →o D.fiber I ↦ h φ) (D.reindex_id I)
  reindex_comp g f := by
    apply DFunLike.ext
    intro φ
    exact congrArg (fun h : D.fiber _ →o D.fiber _ ↦ h φ) (D.reindex_comp g f)

/-- Underlying `IndexedPreorder` of `IndexedHeytingPreorder.ofIndexedEquiv H e`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.ofIndexedEquiv_toIndexedPreorder {D : IndexedPreorder.{u, v}}
    (H : IndexedHeytingPreorder.{u, w}) (e : IndexedEquivalence D H.toIndexedPreorder) :
    (IndexedHeytingPreorder.ofIndexedEquiv H e).toIndexedPreorder = D := rfl

/-- Fiber carrier of `IndexedHeytingPreorder.ofIndexedEquiv H e`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.ofIndexedEquiv_fiber_carrier {D : IndexedPreorder.{u, v}}
    (H : IndexedHeytingPreorder.{u, w}) (e : IndexedEquivalence D H.toIndexedPreorder)
    (I : Type u) :
    ((IndexedHeytingPreorder.ofIndexedEquiv H e).fiber I).carrier = D.fiber I := rfl

/-- Underlying monotone reindexing map of `IndexedHeytingPreorder.ofIndexedEquiv H e`. -/
@[simp, grind =]
theorem IndexedHeytingPreorder.ofIndexedEquiv_reindex_toOrderHom {D : IndexedPreorder.{u, v}}
    (H : IndexedHeytingPreorder.{u, w}) (e : IndexedEquivalence D H.toIndexedPreorder)
    {I J : Type u} (f : J → I) :
    ((IndexedHeytingPreorder.ofIndexedEquiv H e).reindex f).toOrderHom = D.reindex f := rfl

namespace Tripos

/-- Transport a tripos structure `T` onto an equivalent indexed preorder `D` along an
`IndexedEquivalence D T.toIndexedPreorder`, keeping the underlying `IndexedPreorder` equal
to `D`. -/
def ofIndexedEquiv {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) : Tripos.{u, v} where
  toIndexedHeytingPreorder :=
    IndexedHeytingPreorder.ofIndexedEquiv T.toIndexedHeytingPreorder e
  forallQuant {J I} f :=
    { toFun := fun φ ↦ e.invFun.app I (T.forallQuant f (e.toFun.app J φ))
      monotone' := fun _ _ h ↦
        (e.invFun.app I).mono ((T.forallQuant f).mono ((e.toFun.app J).mono h)) }
  adj_forall {J I} f := by
    rw [isPreorderAdjoint_iff_galoisConnection]
    intro φ ψ
    have h₁ : ((IndexedHeytingPreorder.equivReindex T.toIndexedHeytingPreorder e f).toOrderHom
        φ ≤ ψ) ↔ (e.toFun.app J (D.reindex f φ) ≤ e.toFun.app J ψ) :=
      e.toFun_le_iff.symm
    have h₂ : (e.toFun.app J (D.reindex f φ) ≤ e.toFun.app J ψ) ↔
        ((T.reindex f).toOrderHom (e.toFun.app I φ) ≤ e.toFun.app J ψ) :=
      (e.toFun.naturality f φ).le_left_iff
    have h₃ : ((T.reindex f).toOrderHom (e.toFun.app I φ) ≤ e.toFun.app J ψ) ↔
        (e.toFun.app I φ ≤ T.forallQuant f (e.toFun.app J ψ)) :=
      T.reindex_le_iff_le_forallQuant f _ _
    exact h₁.trans (h₂.trans (h₃.trans e.toFun_le_iff_le_invFun))
  beckChevalley {P J K I p q f g} hpb φ := by
    refine PreorderIso.trans ?_ (e.invFun.naturality g (T.forallQuant f (e.toFun.app J φ)))
    refine OrderHom.map_preorderIso (e.invFun.app K) ?_
    refine PreorderIso.trans ?_ (T.beckChevalley hpb (e.toFun.app J φ))
    exact OrderHom.map_preorderIso (T.forallQuant q) (e.toFun.naturality p φ)
  PropObj := T.PropObj
  genericPred := e.invFun.app T.PropObj T.genericPred
  isGeneric I φ := by
    obtain ⟨χ, hχ⟩ := T.isGeneric I (e.toFun.app I φ)
    have h₁ : PreorderIso (e.invFun.app I (e.toFun.app I φ))
        (e.invFun.app I ((T.reindex χ).toOrderHom T.genericPred)) :=
      OrderHom.map_preorderIso (e.invFun.app I) hχ
    have h₂ : PreorderIso (e.invFun.app I ((T.reindex χ).toOrderHom T.genericPred))
        (D.reindex χ (e.invFun.app T.PropObj T.genericPred)) :=
      e.invFun.naturality χ T.genericPred
    exact ⟨χ, (e.invFun_toFun I φ).symm.trans (h₁.trans h₂)⟩

/-- The underlying `IndexedPreorder` of `Tripos.ofIndexedEquiv T e` is `D`. -/
@[simp, grind =]
theorem ofIndexedEquiv_toIndexedPreorder {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) :
    (ofIndexedEquiv T e).toIndexedPreorder = D := rfl

/-- Fiber carrier of `Tripos.ofIndexedEquiv T e`. -/
@[grind =]
theorem ofIndexedEquiv_fiber_carrier {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) (I : Type u) :
    ((ofIndexedEquiv T e).fiber I).carrier = D.fiber I := rfl

/-- Top element of `Tripos.ofIndexedEquiv T e` at fiber `I`. -/
@[simp, grind =]
theorem ofIndexedEquiv_top {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) (I : Type u) :
    ((ofIndexedEquiv T e).fiber I).top = e.invFun.app I (T.fiber I).top := rfl

/-- Binary meet in `Tripos.ofIndexedEquiv T e` at fiber `I`. -/
@[simp, grind =]
theorem ofIndexedEquiv_meet {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) (I : Type u) (φ ψ : D.fiber I) :
    ((ofIndexedEquiv T e).fiber I).meet φ ψ =
      e.invFun.app I ((T.fiber I).meet (e.toFun.app I φ) (e.toFun.app I ψ)) := rfl

/-- Heyting implication in `Tripos.ofIndexedEquiv T e` at fiber `I`. -/
@[simp, grind =]
theorem ofIndexedEquiv_himp {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) (I : Type u) (φ ψ : D.fiber I) :
    ((ofIndexedEquiv T e).fiber I).himp φ ψ =
      e.invFun.app I ((T.fiber I).himp (e.toFun.app I φ) (e.toFun.app I ψ)) := rfl

/-- Universal quantification in `Tripos.ofIndexedEquiv T e`. -/
@[simp, grind =]
theorem ofIndexedEquiv_forallQuant_apply {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) {J I : Type u} (f : J → I)
    (φ : D.fiber J) :
    (ofIndexedEquiv T e).forallQuant f φ =
      e.invFun.app I (T.forallQuant f (e.toFun.app J φ)) := rfl

/-- Proposition object of `Tripos.ofIndexedEquiv T e`. -/
@[simp, grind =]
theorem ofIndexedEquiv_propObj {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) :
    (ofIndexedEquiv T e).PropObj = T.PropObj := rfl

/-- Underlying monotone reindexing map of `Tripos.ofIndexedEquiv T e`. -/
@[simp, grind =]
theorem ofIndexedEquiv_reindex_toOrderHom {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) {I J : Type u} (f : J → I) :
    ((ofIndexedEquiv T e).reindex f).toOrderHom = D.reindex f := rfl

/-- Pointwise reindexing in `Tripos.ofIndexedEquiv T e`. -/
@[simp, grind =]
theorem ofIndexedEquiv_reindex_apply {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) {I J : Type u} (f : J → I)
    (φ : D.fiber I) :
    (ofIndexedEquiv T e).reindex f φ = D.reindex f φ := rfl

/-- Generic predicate of `Tripos.ofIndexedEquiv T e`. -/
@[simp, grind =]
theorem ofIndexedEquiv_genericPred {D : IndexedPreorder.{u, v}} (T : Tripos.{u, w})
    (e : IndexedEquivalence D T.toIndexedPreorder) :
    (ofIndexedEquiv T e).genericPred = e.invFun.app T.PropObj T.genericPred := rfl

/-- Canonical power-set tripos `Set` over `Type u`, with fibers `Set I`, reindexing by preimage,
universal quantification `{i | ∀ j, f j = i → j ∈ s}`, and proposition object `ULift.{u} Prop`. -/
def powerSet : Tripos.{u, u} where
  fiber I :=
    { carrier := Set I
      instPreorder := inferInstance
      meet := (· ∩ ·)
      top := Set.univ
      meet_le_left := fun _ _ ↦ Set.inter_subset_left
      meet_le_right := fun _ _ ↦ Set.inter_subset_right
      le_meet := fun _ _ _ ↦ Set.subset_inter
      le_top := fun _ ↦ Set.subset_univ _
      himp := (· ⇨ ·)
      meet_le_iff := fun _ _ _ ↦ le_himp_iff.symm }
  reindex f :=
    { toOrderHom := ⟨Set.preimage f, fun _ _ h _ hx ↦ h hx⟩
      map_meet := fun a b ↦ PreorderIso.refl (f ⁻¹' (a ∩ b))
      map_top := PreorderIso.refl Set.univ
      map_himp := fun a b ↦ PreorderIso.refl (f ⁻¹' (a ⇨ b)) }
  reindex_id I := by
    ext a x
    rfl
  reindex_comp g f := by
    ext a x
    rfl
  forallQuant {J I} f :=
    { toFun := fun s ↦ {i : I | ∀ j : J, f j = i → j ∈ s}
      monotone' := fun _ _ h _ hi j hj ↦ h (hi j hj) }
  adj_forall {J I} f := by
    rw [isPreorderAdjoint_iff_galoisConnection]
    intro a b
    exact ⟨fun h _ hi j hj ↦ h (by change f j ∈ a; rw [hj]; exact hi),
      fun h j hj ↦ h hj j rfl⟩
  beckChevalley {P J K I p q f g} hpb φ := by
    refine ⟨fun k hk j hj ↦ ?_, fun k hk x hx ↦ ?_⟩
    · obtain ⟨x, ⟨hp, hq⟩, _⟩ := hpb.existsUnique hj
      exact hp ▸ hk x hq
    · exact hk (p x) (hx ▸ hpb.comm x)
  PropObj := ULift.{u} Prop
  genericPred := {p : ULift.{u} Prop | p.down}
  isGeneric I φ := ⟨fun i ↦ ULift.up (i ∈ φ), PreorderIso.refl φ⟩

/-- Fiber carrier of `Tripos.powerSet`. -/
@[grind =]
theorem powerSet_fiber_carrier (I : Type u) :
    (powerSet.{u}.fiber I).carrier = Set I := rfl

/-- Binary meet in `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_meet (I : Type u) (a b : Set I) :
    (powerSet.{u}.fiber I).meet a b = a ∩ b := rfl

/-- Top element in `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_top (I : Type u) :
    (powerSet.{u}.fiber I).top = Set.univ := rfl

/-- Heyting implication in `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_himp (I : Type u) (a b : Set I) :
    (powerSet.{u}.fiber I).himp a b = a ⇨ b := rfl

/-- Reindexing in `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_reindex_apply {I J : Type u} (f : J → I) (a : Set I) :
    (powerSet.{u}.reindex f) a = f ⁻¹' a := rfl

/-- Universal quantification in `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_forallQuant_apply {J I : Type u} (f : J → I) (s : Set J) :
    powerSet.{u}.forallQuant f s = {i : I | ∀ j : J, f j = i → j ∈ s} := rfl

/-- Proposition object of `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_propObj : powerSet.{u}.PropObj = ULift.{u} Prop := rfl

/-- Generic predicate of `Tripos.powerSet`. -/
@[simp, grind =]
theorem powerSet_genericPred :
    powerSet.{u}.genericPred = {p : ULift.{u} Prop | p.down} := rfl

end Tripos

/-- Counterexample showing that the bare biconditional
`∀ j k, f j = g k ↔ ∃! x, p x = j ∧ q x = k` does not imply commutativity `∀ x, f (p x) = g (q x)`
when `(p, q)` is not jointly injective. -/
theorem remark_pullback_biconditional_not_comm :
    ∃ (P J K I : Type u) (p : P → J) (q : P → K) (f : J → I) (g : K → I),
      (∀ (j : J) (k : K), f j = g k ↔ ∃! x : P, p x = j ∧ q x = k) ∧
        ∃ x : P, f (p x) ≠ g (q x) := by
  refine ⟨ULift.{u} Bool, PUnit.{u + 1}, PUnit.{u + 1}, ULift.{u} Bool,
    fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit,
    fun _ ↦ ULift.up true, fun _ ↦ ULift.up false, ?_, ULift.up true, ?_⟩
  · intro _ _
    constructor
    · intro h
      have htf : true = false := congrArg ULift.down h
      cases htf
    · rintro ⟨x, _, huniq⟩
      have ht : ULift.up true = x := huniq (ULift.up true) ⟨rfl, rfl⟩
      have hf : ULift.up false = x := huniq (ULift.up false) ⟨rfl, rfl⟩
      have htf : true = false := congrArg ULift.down (ht.trans hf.symm)
      cases htf
  · intro h
    have htf : true = false := congrArg ULift.down h
    cases htf

/-- Counterexample showing that the power-set Beck–Chevalley condition fails on a square
satisfying only the bare biconditional `∀ j k, f j = g k ↔ ∃! x, p x = j ∧ q x = k`
without commutativity. -/
theorem remark_pullback_biconditional_fails_powerSet_beckChevalley :
    ∃ (P J K I : Type u) (p : P → J) (q : P → K) (f : J → I) (g : K → I),
      (∀ (j : J) (k : K), f j = g k ↔ ∃! x : P, p x = j ∧ q x = k) ∧
        ∃ φ : (Tripos.powerSet.{u}.fiber J).carrier,
          ¬ PreorderIso
            (Tripos.powerSet.{u}.forallQuant q ((Tripos.powerSet.{u}.reindex p) φ))
            ((Tripos.powerSet.{u}.reindex g) (Tripos.powerSet.{u}.forallQuant f φ)) := by
  refine ⟨ULift.{u} Bool, PUnit.{u + 1}, PUnit.{u + 1}, ULift.{u} Bool,
    fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit,
    fun _ ↦ ULift.up true, fun _ ↦ ULift.up false, ?_, (∅ : Set PUnit.{u + 1}), ?_⟩
  · intro _ _
    constructor
    · intro h
      have htf : true = false := congrArg ULift.down h
      cases htf
    · rintro ⟨x, _, huniq⟩
      have ht : ULift.up true = x := huniq (ULift.up true) ⟨rfl, rfl⟩
      have hf : ULift.up false = x := huniq (ULift.up false) ⟨rfl, rfl⟩
      have htf : true = false := congrArg ULift.down (ht.trans hf.symm)
      cases htf
  · intro h
    have huniv : PUnit.unit ∈
        (show Set PUnit.{u + 1} from
          (Tripos.powerSet.{u}.reindex (fun _ : PUnit.{u + 1} ↦ ULift.up false))
            (Tripos.powerSet.{u}.forallQuant (fun _ : PUnit.{u + 1} ↦ ULift.up true)
              (∅ : Set PUnit.{u + 1}))) := by
      simp only [Tripos.powerSet_reindex_apply, Tripos.powerSet_forallQuant_apply]
      intro _ hj
      have htf : true = false := congrArg ULift.down hj
      cases htf
    have hempty : PUnit.unit ∈
        (show Set PUnit.{u + 1} from
          Tripos.powerSet.{u}.forallQuant (fun _ : ULift.{u} Bool ↦ PUnit.unit)
            ((Tripos.powerSet.{u}.reindex (fun _ : ULift.{u} Bool ↦ PUnit.unit))
              (∅ : Set PUnit.{u + 1}))) :=
      h.2 huniv
    simp only [Tripos.powerSet_forallQuant_apply, Tripos.powerSet_reindex_apply] at hempty
    exact hempty (ULift.up true) trivial

end Triposes

end Papers.arxiv_1410_5034
