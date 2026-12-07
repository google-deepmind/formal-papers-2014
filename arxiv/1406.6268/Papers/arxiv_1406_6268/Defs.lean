module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain

import Mathlib.Data.Fintype.Powerset

/-!
# Simplicial Schemas, Display Maps, and Standard Simplices

Formalization of Section 2.1 (Section 2, Section 2.1) of Forssell, Gylterud, and Spivak,
*Type theoretical databases* (`arXiv:1406.6268v3`,
`database-model.tex`, lines 196–245), defining based posets, finite
simplicial complexes, simplicial schemas, the category $\mathbb{S}$, display maps, and the standard
$n$-simplices $\Delta_n$ with face maps $d_i^n$.

## Main declarations

* **Based posets (Definition 1, items 1–2)**:
  - `Papers.«arxiv-1406.6268».basisDown`, `Papers.«arxiv-1406.6268».posetLevel`: the generator
    downset $B_{\le x}$ and dimension levels $X_n$.
  - `Papers.«arxiv-1406.6268».IsBasedPoset`, `IsBasedPoset.eq_of_isBasedPoset`,
    `IsBasedPoset.basisSet_eq_singleton`, `IsBasedPoset.mem_basis_iff_minimal`,
    `IsBasedPoset.posetLevel_zero_eq_basis`, `IsBasedPoset.exists_empty_subset_no_basis_eq`.
* **Finite simplicial complexes (Definition 1, item 3) and Mathlib bridge**:
  - `Papers.«arxiv-1406.6268».IsSimplicialComplex`, `IsSimplicialComplex.basis`,
    `IsSimplicialComplex.level`, `IsSimplicialComplex.level_zero_eq_basis`.
  - `IsSimplicialComplex.toAbstractSimplicialComplex`,
    `IsSimplicialComplex.orderIsoAbstractSimplicialComplex`,
    `IsSimplicialComplex.instIsSimplicialComplexSubtypeMem`,
    `IsSimplicialComplex.basis_abstractSimplicialComplex`.
* **Simplicial schemas and category $\mathbb{S}$ (Definition 1, items 4–5)**:
  - `Papers.«arxiv-1406.6268».SimplicialSchema`, `Papers.«arxiv-1406.6268».IsAttr`,
    `Papers.«arxiv-1406.6268».attrs`, `Papers.«arxiv-1406.6268».dimLevel`,
    `Papers.«arxiv-1406.6268».dimLevel_zero_eq_isAttr`,
    `Papers.«arxiv-1406.6268».le_iff_attrs_subset`,
    `Papers.«arxiv-1406.6268».nonempty_attrs`,
    `Papers.«arxiv-1406.6268».attrs_singleton_of_isAttr`,
    `Papers.«arxiv-1406.6268».existsUnique_of_nonempty_subset_attrs`,
    `Papers.«arxiv-1406.6268».isAttr_iff_isMax`.
  - `Papers.«arxiv-1406.6268».SimplicialSchemaHom`, `SimplicialSchemaHom.toFunctor`,
    `SimplicialSchemaHom.ext_on_attr`, `SimplicialSchemaHom.ofMapAttrs`, and `Category` on
    `SimplicialSchema`.
* **Display maps (Definition 1, item 6)**:
  - `Papers.«arxiv-1406.6268».IsDisplay`, `IsDisplay.id`, `IsDisplay.comp`, `IsDisplay.of_isIso`,
    `Papers.«arxiv-1406.6268».isDisplay_iff_injOn_attrs`,
    `Papers.«arxiv-1406.6268».isDisplay_iff_bijective_upper`, `IsDisplay.upperOrderIso`,
    `IsDisplay.attrsEquiv`.
* **Standard $n$-simplices $\Delta_n$ and face maps $d_i^n$**:
  - `Papers.«arxiv-1406.6268».simplexSchema`, `Papers.«arxiv-1406.6268».faceMap`,
    `Papers.«arxiv-1406.6268».faceMap_eq_image_δ`,
    `Papers.«arxiv-1406.6268».isDisplay_faceMap`,
    `Papers.«arxiv-1406.6268».faceMap_comp_faceMap`,
    `Papers.«arxiv-1406.6268».faceMap_comp_faceMap_nat`,
    `Papers.«arxiv-1406.6268».nonempty_simplexSchema_and_display_faceMap`.

## Source correspondence

* Definition 1(1) (`1(a)`–`1(c)`, lines 203–212): `IsBasedPoset`, `eq_of_isBasedPoset`.
* Definition 1(2) (line 214): `posetLevel`, `posetLevel_zero_eq_basis`.
* Definition 1(3) (line 216): `IsSimplicialComplex` (requiring `Y.Nonempty` as
  clarified in prose on line 233 of the source).
* Definition 1(4) (lines 221–223): `SimplicialSchema`, `IsAttr`, `attrs`, `dimLevel`.
* Definition 1(5) (line 225): `SimplicialSchemaHom`, `ext_on_attr`, `Category`.
* Definition 1(6) (lines 227–228): `IsDisplay`, `isDisplay_iff_bijective_upper`,
  `IsDisplay.upperOrderIso`.
* Section 2.1 paragraph after Definition 1: `simplexSchema`, `faceMap`, `faceMap_comp_faceMap`.

## Formalization Notes

1. **Empty subset in Definition 1(3) (line 216)**: The formal statement of item 3
   writes `$Y \subseteq B_{\le x}$` without `$Y \ne \emptyset$`, although line 233 explicitly
   clarifies "any (nonempty) subset". Because item `1(c)` requires `$B_{\le y} \ne \emptyset$` for
   every `$y \in X$`, `$Y = \emptyset$` can never satisfy `$B_{\le y} = Y$`
   (`IsBasedPoset.exists_empty_subset_no_basis_eq`). `IsSimplicialComplex` enforces `Y.Nonempty`.
2. **Simplicial identity indices (lines 236, 1085–1088, 1678–1681)**: The
   source writes `$d^{n+1}_i \circ d^n_j = d^{n+1}_{j-1} \circ d^n_i$` for `$i < j$` (and
   `$j \le n + 2$`), swapping the inner and outer face indices (note `$d^n_{n+2}$` is not even
   defined when `$j = n + 2$`). The true cosimplicial identity in categorical composition order is
   `faceMap n i ≫ faceMap (n + 1) j = faceMap n (j.pred h.ne_zero) ≫ faceMap (n + 1) i.castSucc`
   for `i.castSucc < j`, i.e., `$d^{n+1}_j \circ d^n_i = d^{n+1}_i \circ d^n_{j-1}$` for `$i < j$`
   (`faceMap_comp_faceMap`, `faceMap_comp_faceMap_nat`).
-/

public section

namespace Papers.arxiv_1406_6268

open CategoryTheory

universe u

scoped instance instFiniteFinset {ι : Type*} [Finite ι] : Finite (Finset ι) := by
  cases nonempty_fintype ι
  exact inferInstance

/-! ### 1. Based posets -/

/-- The subset `B_{≤ x} = {z ∈ B | z ≤ x}` of generators in `B` lying below `x`. -/
@[expose] def basisDown {X : Type*} [LE X] (B : Set X) (x : X) : Set X :=
  {z ∈ B | z ≤ x}

/-- Definitional equation for `basisDown`. -/
theorem basisDown_def {X : Type*} [LE X] (B : Set X) (x : X) :
    basisDown B x = {z ∈ B | z ≤ x} := rfl

@[simp, grind =]
theorem mem_basisDown {X : Type*} [LE X] {B : Set X} {x z : X} :
    z ∈ basisDown B x ↔ z ∈ B ∧ z ≤ x := Iff.rfl

/-- `basisDown B` is monotone in `x`. -/
theorem basisDown_mono {X : Type*} [Preorder X] {B : Set X} {x y : X} (h : x ≤ y) :
    basisDown B x ⊆ basisDown B y :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans h⟩

/-- **Definition 1(2)** (`database-model.tex`, Section 2.1, line 214):
the `n`-th level `X_n = {x ∈ X | |B_{≤ x}| = n + 1}` of a poset `X` relative to `B`. -/
@[expose] noncomputable def posetLevel {X : Type*} [LE X] (B : Set X) (n : ℕ) : Set X :=
  {x : X | (basisDown B x).ncard = n + 1}

/-- Definitional equation for `posetLevel`. -/
theorem posetLevel_def {X : Type*} [LE X] (B : Set X) (n : ℕ) :
    posetLevel B n = {x : X | (basisDown B x).ncard = n + 1} := rfl

@[simp, grind =]
theorem mem_posetLevel {X : Type*} [LE X] {B : Set X} {n : ℕ} {x : X} :
    x ∈ posetLevel B n ↔ (basisDown B x).ncard = n + 1 := Iff.rfl

/-- **Definition 1(1)** (`database-model.tex`, Section 2.1,
lines 203–212): a subset `B` of a partial order `X` is a *basis* of `X` if `≤` is characterized by
inclusion of `B`-downsets, `B` is an antichain, and every `x : X` has at least one generator in
`B`. -/
@[mk_iff]
structure IsBasedPoset {X : Type*} [PartialOrder X] (B : Set X) : Prop where
  /-- Order in `X` is equivalent to inclusion of `B`-downsets. -/
  le_iff_basis_subset : ∀ x y : X, x ≤ y ↔ {z ∈ B | z ≤ x} ⊆ {z ∈ B | z ≤ y}
  /-- No two distinct elements of `B` are comparable. -/
  isAntichain : IsAntichain (· ≤ ·) B
  /-- Every element of `X` has at least one generator in `B`. -/
  nonempty_gen : ∀ x : X, ({z ∈ B | z ≤ x}).Nonempty

namespace IsBasedPoset

variable {X : Type*} [PartialOrder X] {B C : Set X}

/-- Reformulation of `le_iff_basis_subset` in terms of `basisDown`. -/
theorem le_iff_basisDown (hB : IsBasedPoset B) {x y : X} :
    x ≤ y ↔ basisDown B x ⊆ basisDown B y :=
  hB.le_iff_basis_subset x y

/-- Two elements of a based poset are equal iff they have the same `B`-downset. -/
theorem eq_iff_basisDown_eq (hB : IsBasedPoset B) {x y : X} :
    x = y ↔ basisDown B x = basisDown B y := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff, hB.le_iff_basisDown, hB.le_iff_basisDown]

/-- For any basis element `b ∈ B`, its generator downset `B_{≤ b}` is `{b}`. -/
theorem basisSet_eq_singleton (hB : IsBasedPoset B) {b : X} (hb : b ∈ B) :
    {z ∈ B | z ≤ b} = {b} := by
  ext z
  exact ⟨fun ⟨hz, hzb⟩ ↦ hB.isAntichain.eq hz hb hzb, fun h ↦ by subst h; exact ⟨hb, le_rfl⟩⟩

/-- An element belongs to the basis `B` iff it is minimal in `X`. -/
theorem mem_basis_iff_minimal (hB : IsBasedPoset B) {b : X} :
    b ∈ B ↔ IsMin b := by
  refine ⟨fun hb y hyb ↦ ?_, fun hmin ↦ ?_⟩
  · obtain ⟨z, hzB, hzy⟩ := hB.nonempty_gen y
    have hzb : z = b := hB.isAntichain.eq hzB hb (hzy.trans hyb)
    exact hzb ▸ hzy
  · obtain ⟨z, hzB, hzb⟩ := hB.nonempty_gen b
    exact (le_antisymm (hmin hzb) hzb) ▸ hzB

/-- A based poset has a unique basis. -/
theorem eq_of_isBasedPoset (hB : IsBasedPoset B) (hC : IsBasedPoset C) : B = C := by
  ext b
  rw [hB.mem_basis_iff_minimal, hC.mem_basis_iff_minimal]

/-- Level zero `X_0 = {x ∈ X | |B_{≤ x}| = 1}` coincides with the basis `B`. -/
theorem posetLevel_zero_eq_basis (hB : IsBasedPoset B) : posetLevel B 0 = B := by
  ext x
  simp only [mem_posetLevel, zero_add, Set.ncard_eq_one]
  refine ⟨?_, fun hx ↦ ⟨x, hB.basisSet_eq_singleton hx⟩⟩
  rintro ⟨b, hxb⟩
  have hb : b ∈ B ∧ b ≤ x := show b ∈ basisDown B x from hxb ▸ Set.mem_singleton b
  have hxa : basisDown B x = basisDown B b := by
    rw [hxb, basisDown_def, hB.basisSet_eq_singleton hb.1]
  exact (hB.eq_iff_basisDown_eq.mpr hxa) ▸ hb.1

/-- Taking `Y = ∅` inside `B_{≤ x}` cannot satisfy `B_{≤ y} = Y` because `B_{≤ y}` is nonempty
for every `y : X`. -/
theorem exists_empty_subset_no_basis_eq (hB : IsBasedPoset B) (x : X) :
    ∃ Y : Set X, Y = ∅ ∧ Y ⊆ {z ∈ B | z ≤ x} ∧ ¬ ∃ y : X, {z ∈ B | z ≤ y} = Y :=
  ⟨∅, rfl, Set.empty_subset _, fun ⟨y, hy⟩ ↦ (hB.nonempty_gen y).ne_empty hy⟩

end IsBasedPoset

/-! ### 2. Finite simplicial complexes and bridge to `AbstractSimplicialComplex` -/

/-- **Definition 1(3)** (`database-model.tex`, Section 2.1,
line 216): a finite poset `X` is a *simplicial complex* if it admits a basis `B` such that every
nonempty subset `Y ⊆ B_{≤ x}` is realized as `B_{≤ y}` for some `y : X` (requiring `Y.Nonempty`
per Definition 1(1c), confirmed at line 233). -/
@[mk_iff]
class IsSimplicialComplex (X : Type*) [PartialOrder X] [Finite X] : Prop where
  /-- `X` admits a basis whose nonempty downset-subsets are realized by elements of `X`. -/
  exists_basis : ∃ B : Set X, IsBasedPoset B ∧
    ∀ (x : X) (Y : Set X), Y.Nonempty → Y ⊆ {z ∈ B | z ≤ x} → ∃ y : X, {z ∈ B | z ≤ y} = Y

namespace IsSimplicialComplex

section Basic

variable (X : Type*) [PartialOrder X] [Finite X] [IsSimplicialComplex X]

/-- The canonical (unique) basis of a finite simplicial complex poset `X`. -/
noncomputable def basis : Set X :=
  Classical.choose (IsSimplicialComplex.exists_basis (X := X))

/-- Specification of `IsSimplicialComplex.basis X`: it is a basis of `X` and realizes every
nonempty subset of `B_{≤ x}`. -/
theorem basis_spec :
    IsBasedPoset (basis X) ∧
      ∀ (x : X) (Y : Set X), Y.Nonempty → Y ⊆ {z ∈ basis X | z ≤ x} →
        ∃ y : X, {z ∈ basis X | z ≤ y} = Y :=
  Classical.choose_spec (IsSimplicialComplex.exists_basis (X := X))

/-- `IsSimplicialComplex.basis X` is a basis of `X`. -/
theorem isBasedPoset_basis : IsBasedPoset (basis X) :=
  (basis_spec X).1

/-- Any basis of `X` equals `IsSimplicialComplex.basis X`. -/
theorem basis_unique {B : Set X} (hB : IsBasedPoset B) : B = basis X :=
  hB.eq_of_isBasedPoset (isBasedPoset_basis X)

/-- Every nonempty subset `Y ⊆ B_{≤ x}` is `B_{≤ y}` for a unique `y : X`. -/
theorem existsUnique_eq_basisDown {x : X} {Y : Set X} (hY : Y.Nonempty)
    (hYx : Y ⊆ basisDown (basis X) x) : ∃! y : X, basisDown (basis X) y = Y := by
  obtain ⟨y, hy⟩ := (basis_spec X).2 x Y hY hYx
  exact ⟨y, hy, fun y' hy' ↦ (isBasedPoset_basis X).eq_iff_basisDown_eq.mpr (hy'.trans hy.symm)⟩

/-- The `n`-th level `X_n = {x ∈ X | |B_{≤ x}| = n + 1}` of a simplicial complex `X`. -/
@[expose] noncomputable def level (n : ℕ) : Set X :=
  posetLevel (basis X) n

/-- Definitional equation for `IsSimplicialComplex.level`. -/
theorem level_def (n : ℕ) : level X n = posetLevel (basis X) n := rfl

/-- Level zero `X_0` of a simplicial complex equals its basis `basis X`. -/
theorem level_zero_eq_basis : level X 0 = basis X :=
  (isBasedPoset_basis X).posetLevel_zero_eq_basis

/-- In a simplicial complex `X`, `Y = ∅ ⊆ B_{≤ x}` cannot satisfy `B_{≤ y} = Y`. -/
theorem exists_empty_subset_no_basis_eq (x : X) :
    ∃ Y : Set X, Y = ∅ ∧ Y ⊆ {z ∈ basis X | z ≤ x} ∧ ¬ ∃ y : X, {z ∈ basis X | z ≤ y} = Y :=
  (isBasedPoset_basis X).exists_empty_subset_no_basis_eq x

end Basic

/-- Transfer `IsSimplicialComplex` backwards along an order isomorphism `e : X ≃o Y`. -/
theorem of_orderIso {X Y : Type*} [PartialOrder X] [Finite X] [PartialOrder Y] [Finite Y]
    (e : X ≃o Y) [IsSimplicialComplex Y] : IsSimplicialComplex X := by
  refine ⟨⟨e ⁻¹' basis Y, ?_, ?_⟩⟩
  · refine ⟨fun x y ↦ ?_, ?_, fun x ↦ ?_⟩
    · rw [← e.map_rel_iff, (isBasedPoset_basis Y).le_iff_basis_subset]
      refine ⟨fun h z ⟨hzB, hzx⟩ ↦ ?_, fun h w ⟨hwB, hwx⟩ ↦ ?_⟩
      · have hmem : e z ∈ {w ∈ basis Y | w ≤ e y} := h ⟨hzB, e.map_rel_iff.mpr hzx⟩
        exact ⟨hmem.1, e.map_rel_iff.mp hmem.2⟩
      · obtain ⟨z, rfl⟩ := e.surjective w
        have hmem : z ∈ {z ∈ e ⁻¹' basis Y | z ≤ y} := h ⟨hwB, e.map_rel_iff.mp hwx⟩
        exact ⟨hmem.1, e.map_rel_iff.mpr hmem.2⟩
    · intro a ha b hb hne hab
      exact (isBasedPoset_basis Y).isAntichain ha hb (fun heq ↦ hne (e.injective heq))
        (e.map_rel_iff.mpr hab)
    · obtain ⟨z, hzB, hzx⟩ := (isBasedPoset_basis Y).nonempty_gen (e x)
      exact ⟨e.symm z, by simpa using hzB, e.map_rel_iff.mp (by simpa using hzx)⟩
  · intro x Z hZ hZx
    have hZ'x : e '' Z ⊆ {z ∈ basis Y | z ≤ e x} := by
      rintro _ ⟨a, ha, rfl⟩; exact ⟨(hZx ha).1, e.map_rel_iff.mpr (hZx ha).2⟩
    obtain ⟨w, hw⟩ := (basis_spec Y).2 (e x) (e '' Z) (hZ.image e) hZ'x
    refine ⟨e.symm w, ?_⟩
    ext a
    have hiff : e a ∈ {z ∈ basis Y | z ≤ w} ↔ e a ∈ e '' Z := by rw [hw]
    have hle : e a ≤ w ↔ a ≤ e.symm w := by
      simpa using e.map_rel_iff (a := a) (b := e.symm w)
    simp only [Set.mem_sep_iff] at hiff
    rw [hle, e.injective.mem_set_image] at hiff
    exact hiff

/-- Canonical Mathlib `AbstractSimplicialComplex` associated to a finite simplicial complex poset
`X`, with vertex set `basis X` and faces `{B_{≤ x} | x : X}`. -/
noncomputable def toAbstractSimplicialComplex (X : Type*) [PartialOrder X] [Finite X]
    [IsSimplicialComplex X] : AbstractSimplicialComplex (basis X) where
  faces := Set.range (fun x : X ↦ (Set.toFinite {b : basis X | b.1 ≤ x}).toFinset)
  isRelLowerSet_faces := by
    classical
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, fun τ hτx hτne ↦ ?_⟩
    · obtain ⟨z, hzB, hzx⟩ := (isBasedPoset_basis X).nonempty_gen x
      exact ⟨⟨z, hzB⟩, (Set.Finite.mem_toFinset _).mpr hzx⟩
    · let Y : Set X := Subtype.val '' (τ : Set (basis X))
      have hYne : Y.Nonempty := (Finset.coe_nonempty.mpr hτne).image Subtype.val
      have hYx : Y ⊆ {z ∈ basis X | z ≤ x} := by
        rintro _ ⟨b, hbτ, rfl⟩
        exact ⟨b.2, (Set.Finite.mem_toFinset _).mp (hτx hbτ)⟩
      obtain ⟨y, hy⟩ := (basis_spec X).2 x Y hYne hYx
      refine ⟨y, ?_⟩
      ext b
      rw [Set.Finite.mem_toFinset]
      have hmem : b.1 ∈ {z ∈ basis X | z ≤ y} ↔ b.1 ∈ Y := by rw [hy]
      simpa [Y, b.2, Subtype.coe_injective.mem_set_image] using hmem
  singleton_mem b := by
    classical
    refine ⟨b.1, ?_⟩
    ext c
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    have hs := (isBasedPoset_basis X).basisSet_eq_singleton b.2
    have hmem : c.1 ∈ {z ∈ basis X | z ≤ b.1} ↔ c.1 ∈ ({b.1} : Set X) := by rw [hs]
    simpa [c.2, Subtype.ext_iff] using hmem

/-- Membership in `toAbstractSimplicialComplex X` means being the basis finset of some `x : X`. -/
theorem mem_toAbstractSimplicialComplex_iff {X : Type*} [PartialOrder X] [Finite X]
    [IsSimplicialComplex X] {σ : Finset (basis X)} :
    σ ∈ toAbstractSimplicialComplex X ↔
      ∃ x : X, (Set.toFinite {b : basis X | b.1 ≤ x}).toFinset = σ :=
  Iff.rfl

/-- Canonical order isomorphism between a finite simplicial complex poset `X` and the face poset
of `toAbstractSimplicialComplex X` ordered by finset inclusion. -/
noncomputable def orderIsoAbstractSimplicialComplex (X : Type*) [PartialOrder X] [Finite X]
    [IsSimplicialComplex X] :
    X ≃o {σ : Finset (basis X) // σ ∈ toAbstractSimplicialComplex X} where
  toFun x := ⟨(Set.toFinite {b : basis X | b.1 ≤ x}).toFinset, x, rfl⟩
  invFun σ := Classical.choose (mem_toAbstractSimplicialComplex_iff.mp σ.2)
  left_inv x := by
    have hmem : (Set.toFinite {b : basis X | b.1 ≤ x}).toFinset ∈
        toAbstractSimplicialComplex X := ⟨x, rfl⟩
    have hchoose := Classical.choose_spec (mem_toAbstractSimplicialComplex_iff.mp hmem)
    apply (isBasedPoset_basis X).eq_iff_basisDown_eq.mpr
    ext z
    simp only [mem_basisDown]
    refine ⟨fun ⟨hzB, hzx⟩ ↦ ?_, fun ⟨hzB, hzx⟩ ↦ ?_⟩
    · exact ⟨hzB, (Set.Finite.mem_toFinset _).mp (hchoose ▸
        (Set.Finite.mem_toFinset _).mpr hzx : (⟨z, hzB⟩ : basis X) ∈ _)⟩
    · exact ⟨hzB, (Set.Finite.mem_toFinset _).mp (hchoose.symm ▸
        (Set.Finite.mem_toFinset _).mpr hzx : (⟨z, hzB⟩ : basis X) ∈ _)⟩
  right_inv σ := Subtype.ext (Classical.choose_spec (mem_toAbstractSimplicialComplex_iff.mp σ.2))
  map_rel_iff' {x y} := by
    change (Set.toFinite {b : basis X | b.1 ≤ x}).toFinset ⊆
        (Set.toFinite {b : basis X | b.1 ≤ y}).toFinset ↔ x ≤ y
    rw [(isBasedPoset_basis X).le_iff_basis_subset]
    refine ⟨fun h z ⟨hzB, hzx⟩ ↦ ?_, fun h b hb ↦ ?_⟩
    · exact ⟨hzB, (Set.Finite.mem_toFinset _).mp
        (h ((Set.Finite.mem_toFinset _).mpr hzx : (⟨z, hzB⟩ : basis X) ∈ _))⟩
    · exact (Set.Finite.mem_toFinset _).mpr (h ⟨b.2, (Set.Finite.mem_toFinset _).mp hb⟩).2

@[simp, grind =]
theorem mem_orderIsoAbstractSimplicialComplex_apply {X : Type*} [PartialOrder X] [Finite X]
    [IsSimplicialComplex X] {x : X} {b : basis X} :
    b ∈ (orderIsoAbstractSimplicialComplex X x).1 ↔ b.1 ≤ x :=
  Set.Finite.mem_toFinset _

private theorem isBasedPoset_singletons {ι : Type*} (K : AbstractSimplicialComplex ι) :
    IsBasedPoset {σ : {σ : Finset ι // σ ∈ K} | ∃ v : ι, σ.1 = {v}} := by
  refine ⟨fun σ τ ↦ ?_, ?_, fun σ ↦ ?_⟩
  · refine ⟨fun hστ ρ ⟨hρB, hρσ⟩ ↦ ⟨hρB, hρσ.trans hστ⟩, fun h v hvσ ↦ ?_⟩
    have hmem : (⟨{v}, K.singleton_mem v⟩ : {σ : Finset ι // σ ∈ K}) ∈
        {ρ | (∃ w : ι, ρ.1 = {w}) ∧ ρ ≤ σ} := ⟨⟨v, rfl⟩, Finset.singleton_subset_iff.mpr hvσ⟩
    exact Finset.singleton_subset_iff.mp (h hmem).2
  · rintro ρ₁ ⟨v₁, hv₁⟩ ρ₂ ⟨v₂, hv₂⟩ hne hle
    exact hne (Subtype.ext (hv₁.trans
      ((Finset.singleton_subset_singleton.mp (hv₁ ▸ hv₂ ▸ (show ρ₁.1 ⊆ ρ₂.1 from hle))) ▸
        hv₂.symm)))
  · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces σ.2).1
    exact ⟨⟨{v}, K.singleton_mem v⟩, ⟨v, rfl⟩, Finset.singleton_subset_iff.mpr hv⟩

/-- Any finite Mathlib `AbstractSimplicialComplex ι` induces a finite simplicial complex poset on
its face subtype `{σ : Finset ι // σ ∈ K}` ordered by inclusion. -/
instance instIsSimplicialComplexSubtypeMem {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    IsSimplicialComplex {σ : Finset ι // σ ∈ K} where
  exists_basis := by
    classical
    refine ⟨{σ : {σ : Finset ι // σ ∈ K} | ∃ v : ι, σ.1 = {v}}, isBasedPoset_singletons K, ?_⟩
    intro σ Y hYne hYσ
    let τ : Finset ι :=
      σ.1.filter (fun v ↦ (⟨{v}, K.singleton_mem v⟩ : {σ : Finset ι // σ ∈ K}) ∈ Y)
    have hτ_ne : τ.Nonempty := by
      obtain ⟨ρ, hρY⟩ := hYne
      obtain ⟨⟨v, hv⟩, hρσ⟩ := hYσ hρY
      have hvσ : v ∈ σ.1 := Finset.singleton_subset_iff.mp (hv ▸ hρσ)
      exact ⟨v, Finset.mem_filter.mpr
        ⟨hvσ, (Subtype.ext hv.symm : (⟨{v}, K.singleton_mem v⟩ : _) = ρ) ▸ hρY⟩⟩
    refine ⟨⟨τ, (K.isRelLowerSet_faces σ.2).2 (Finset.filter_subset _ _) hτ_ne⟩, ?_⟩
    ext ρ
    simp only [Set.mem_sep_iff]
    refine ⟨?_, fun hρY ↦ ?_⟩
    · rintro ⟨⟨v, hv⟩, hρτ⟩
      have hvτ : v ∈ τ := Finset.singleton_subset_iff.mp (hv ▸ (hρτ : ρ.1 ⊆ τ))
      exact (Subtype.ext hv : ρ = ⟨{v}, K.singleton_mem v⟩) ▸ (Finset.mem_filter.mp hvτ).2
    · obtain ⟨⟨v, hv⟩, hρσ⟩ := hYσ hρY
      refine ⟨⟨v, hv⟩, fun x hx ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp (hv ▸ hx)
      exact Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp (hv ▸ hρσ),
        (Subtype.ext hv.symm :
          (⟨{x}, K.singleton_mem x⟩ : {σ : Finset ι // σ ∈ K}) = ρ) ▸ hρY⟩

/-- The basis of `{σ : Finset ι // σ ∈ K}` consists precisely of the singleton faces `{v}`. -/
theorem basis_abstractSimplicialComplex {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    basis {σ : Finset ι // σ ∈ K} = {σ : {σ : Finset ι // σ ∈ K} | ∃ v : ι, σ.1 = {v}} :=
  (basis_unique _ (isBasedPoset_singletons K)).symm

end IsSimplicialComplex

/-! ### 3. Simplicial schemas -/

/-- **Definition 1(4)** (`database-model.tex`, Section 2.1,
lines 221–223): a *simplicial schema* is a finite poset `X` whose order dual `Xᵒᵈ` is a
simplicial complex. Viewing `X` as a category via its preorder structure
(`Preorder.smallCategory`), an arrow `x ⟶ y` (`homOfLE`) expresses `x ≤ y` in `X`, equivalently
`toDual y ≤ toDual x` in `Xᵒᵈ` (a projection from a relation `x` to a sub-relation or attribute
`y`). -/
structure SimplicialSchema.{v} where
  /-- The underlying carrier type of attributes and relations of the schema. -/
  carrier : Type v
  /-- The schema partial order, where `x ≤ y` gives the categorical arrow `x ⟶ y`. -/
  [partialOrder : PartialOrder carrier]
  /-- Finiteness of the schema poset. -/
  [finite : Finite carrier]
  /-- The order dual of `carrier` is a finite simplicial complex. -/
  isSimplicialComplex_dual : IsSimplicialComplex carrierᵒᵈ

instance : CoeSort SimplicialSchema.{u} (Type u) := ⟨SimplicialSchema.carrier⟩

/-- Partial order instance on the carrier of a simplicial schema `X`. -/
instance instPartialOrderSimplicialSchema (X : SimplicialSchema.{u}) : PartialOrder X.carrier :=
  X.partialOrder

/-- Finiteness instance on the carrier of a simplicial schema `X`. -/
@[expose] instance instFiniteSimplicialSchema (X : SimplicialSchema.{u}) : Finite X.carrier :=
  X.finite

/-- The order dual `Xᵒᵈ` of a simplicial schema `X` is a simplicial complex. -/
instance instIsSimplicialComplexOrderDual (X : SimplicialSchema.{u}) : IsSimplicialComplex Xᵒᵈ :=
  X.isSimplicialComplex_dual

/-- Predicate characterizing the *attributes* (0-dimensional elements) of a simplicial schema `X`,
namely the elements corresponding to the basis of the complex `Xᵒᵈ`. -/
@[expose] def IsAttr (X : SimplicialSchema.{u}) (A : X) : Prop :=
  OrderDual.toDual A ∈ IsSimplicialComplex.basis Xᵒᵈ

/-- Definitional equation for `IsAttr`. -/
theorem isAttr_def (X : SimplicialSchema.{u}) (A : X) :
    IsAttr X A ↔ OrderDual.toDual A ∈ IsSimplicialComplex.basis Xᵒᵈ := Iff.rfl

/-- The set `B_{≤ x}` of attributes of `X` admitting a projection arrow `x ⟶ A` (i.e. `x ≤ A`
in `X`, equivalently `toDual A ≤ toDual x` in `Xᵒᵈ`). -/
@[expose] def attrs (X : SimplicialSchema.{u}) (x : X) : Set X :=
  {A : X | IsAttr X A ∧ x ≤ A}

/-- Definitional equation for `attrs`. -/
theorem attrs_def (X : SimplicialSchema.{u}) (x : X) :
    attrs X x = {A : X | IsAttr X A ∧ x ≤ A} := rfl

@[simp, grind =]
theorem mem_attrs {X : SimplicialSchema.{u}} {x A : X} :
    A ∈ attrs X x ↔ IsAttr X A ∧ x ≤ A := Iff.rfl

/-- The `n`-th dimension level `X_n = {x ∈ X | |attrs X x| = n + 1}` of a simplicial schema `X`.
Elements of `X_0` are attributes and elements of `X_{n + 1}` are `(n + 2)`-ary relations. -/
@[expose] noncomputable def dimLevel (X : SimplicialSchema.{u}) (n : ℕ) : Set X :=
  {x : X | (attrs X x).ncard = n + 1}

/-- Definitional equation for `dimLevel`. -/
theorem dimLevel_def (X : SimplicialSchema.{u}) (n : ℕ) :
    dimLevel X n = {x : X | (attrs X x).ncard = n + 1} := rfl

@[simp, grind =]
theorem mem_dimLevel {X : SimplicialSchema.{u}} {n : ℕ} {x : X} :
    x ∈ dimLevel X n ↔ (attrs X x).ncard = n + 1 := Iff.rfl

private theorem toDual_image_attrs (X : SimplicialSchema.{u}) (x : X) :
    OrderDual.toDual '' attrs X x =
      basisDown (IsSimplicialComplex.basis Xᵒᵈ) (OrderDual.toDual x) := by
  ext z
  obtain ⟨A, rfl⟩ := OrderDual.toDual.surjective z
  simp [IsAttr]

private theorem ncard_attrs_eq_ncard_basisDown (X : SimplicialSchema.{u}) (x : X) :
    (attrs X x).ncard = (basisDown (IsSimplicialComplex.basis Xᵒᵈ) (OrderDual.toDual x)).ncard := by
  rw [← toDual_image_attrs, Set.ncard_image_of_injective _ OrderDual.toDual.injective]

/-- Dimension level zero `X_0` of a simplicial schema coincides with its set of attributes. -/
theorem dimLevel_zero_eq_isAttr (X : SimplicialSchema.{u}) :
    dimLevel X 0 = {A : X | IsAttr X A} := by
  ext A
  rw [mem_dimLevel, ncard_attrs_eq_ncard_basisDown]
  change OrderDual.toDual A ∈ IsSimplicialComplex.level Xᵒᵈ 0 ↔ _
  rw [IsSimplicialComplex.level_zero_eq_basis, ← isAttr_def, Set.mem_ofPred_eq]

/-- An element `A : X` lies in `dimLevel X 0` iff it is an attribute of `X`. -/
theorem mem_dimLevel_zero_iff {X : SimplicialSchema.{u}} {A : X} :
    A ∈ dimLevel X 0 ↔ IsAttr X A := by
  rw [dimLevel_zero_eq_isAttr, Set.mem_ofPred_eq]

/-- In a simplicial schema `X`, `x ≤ y` (an arrow `x ⟶ y`) holds iff `attrs X y ⊆ attrs X x`. -/
theorem le_iff_attrs_subset (X : SimplicialSchema.{u}) {x y : X} :
    x ≤ y ↔ attrs X y ⊆ attrs X x := by
  rw [← OrderDual.toDual_le_toDual, (IsSimplicialComplex.isBasedPoset_basis Xᵒᵈ).le_iff_basisDown,
    ← toDual_image_attrs, ← toDual_image_attrs,
    Set.image_subset_image_iff OrderDual.toDual.injective]

/-- Two elements of a simplicial schema are equal iff they have the same set of attributes. -/
theorem eq_iff_attrs_eq (X : SimplicialSchema.{u}) {x y : X} :
    x = y ↔ attrs X x = attrs X y := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff, le_iff_attrs_subset, le_iff_attrs_subset,
    and_comm]

/-- Every element of a simplicial schema has at least one attribute. -/
theorem nonempty_attrs (X : SimplicialSchema.{u}) (x : X) : (attrs X x).Nonempty := by
  obtain ⟨z, hzB, hzx⟩ := (IsSimplicialComplex.isBasedPoset_basis Xᵒᵈ).nonempty_gen
    (OrderDual.toDual x)
  exact ⟨OrderDual.ofDual z, hzB, hzx⟩

/-- The attribute set of an attribute `A` is the singleton `{A}`. -/
theorem attrs_singleton_of_isAttr {X : SimplicialSchema.{u}} {A : X} (hA : IsAttr X A) :
    attrs X A = {A} := by
  apply OrderDual.toDual.injective.image_injective
  rw [toDual_image_attrs, basisDown_def,
    (IsSimplicialComplex.isBasedPoset_basis Xᵒᵈ).basisSet_eq_singleton hA, Set.image_singleton]

/-- Any nonempty subset `Y ⊆ attrs X x` determines a unique element `y : X` with `attrs X y = Y`. -/
theorem existsUnique_of_nonempty_subset_attrs {X : SimplicialSchema.{u}} {x : X} {Y : Set X}
    (hY : Y.Nonempty) (hYx : Y ⊆ attrs X x) : ∃! y : X, attrs X y = Y := by
  have hY' : (OrderDual.toDual '' Y).Nonempty := hY.image OrderDual.toDual
  have hY'x : OrderDual.toDual '' Y ⊆
      basisDown (IsSimplicialComplex.basis Xᵒᵈ) (OrderDual.toDual x) := by
    rw [← toDual_image_attrs]
    exact Set.image_mono hYx
  obtain ⟨z, hz, hzu⟩ := IsSimplicialComplex.existsUnique_eq_basisDown Xᵒᵈ hY' hY'x
  refine ⟨OrderDual.ofDual z, ?_, fun y hy ↦ ?_⟩
  · apply OrderDual.toDual.injective.image_injective
    simpa [toDual_image_attrs] using hz
  · apply OrderDual.toDual.injective
    apply hzu (OrderDual.toDual y)
    rw [← toDual_image_attrs, hy]

/-- An element of a simplicial schema is an attribute iff it is maximal in `X`. -/
theorem isAttr_iff_isMax {X : SimplicialSchema.{u}} {A : X} :
    IsAttr X A ↔ IsMax A := by
  rw [isAttr_def, (IsSimplicialComplex.isBasedPoset_basis Xᵒᵈ).mem_basis_iff_minimal,
    isMin_toDual_iff]

/-! ### 4. Morphisms of simplicial schemas and the category `SimplicialSchema` -/

/-- **Definition 1(5)** (`database-model.tex`, Section 2.1,
line 225): a morphism of simplicial schemas `f : X → Y` is a monotone map (equivalently a functor
on the associated preorder categories) whose induced map on `Xᵒᵈ → Yᵒᵈ` preserves attribute
downsets: `f '' attrs X x = attrs Y (f x)` for all `x : X`. -/
@[ext]
structure SimplicialSchemaHom (X Y : SimplicialSchema.{u}) where
  /-- The underlying function on objects. -/
  toFun : X → Y
  /-- Monotonicity with respect to the schema partial order (functoriality). -/
  monotone' : Monotone toFun
  /-- Preservation of attribute sets (`f(B_{≤ x}) = C_{≤ f(x)}`). -/
  map_attrs' : ∀ x : X, toFun '' attrs X x = attrs Y (toFun x)

namespace SimplicialSchemaHom

section Basic

variable {X Y : SimplicialSchema.{u}}

instance : FunLike (SimplicialSchemaHom X Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[expose] instance : OrderHomClass (SimplicialSchemaHom X Y) X Y where
  map_rel f _ _ h := f.monotone' h

@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : Monotone f) (ha : ∀ x : X, f '' attrs X x = attrs Y (f x)) :
    ⇑(mk f hf ha) = f := rfl

/-- Underlying monotone map property of a `SimplicialSchemaHom`. -/
protected theorem monotone (f : SimplicialSchemaHom X Y) : Monotone f :=
  f.monotone'

/-- Preservation of attribute sets along a `SimplicialSchemaHom`. -/
@[simp, grind =]
theorem map_attrs (f : SimplicialSchemaHom X Y) (x : X) :
    f '' attrs X x = attrs Y (f x) :=
  f.map_attrs' x

/-- View a morphism of simplicial schemas as a functor between the associated preorder
categories. -/
@[expose] def toFunctor (f : SimplicialSchemaHom X Y) : X ⥤ Y :=
  f.monotone.functor

@[simp, grind =]
theorem toFunctor_obj (f : SimplicialSchemaHom X Y) (x : X) :
    f.toFunctor.obj x = f x := rfl

end Basic

end SimplicialSchemaHom

/-- The category $\mathbb{S}$ of simplicial schemas and based poset morphisms. -/
instance instCategorySimplicialSchema : Category SimplicialSchema.{u} where
  Hom X Y := SimplicialSchemaHom X Y
  id X :=
    { toFun := id
      monotone' := monotone_id
      map_attrs' := fun x ↦ Set.image_id (attrs X x) }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      monotone' := g.monotone'.comp f.monotone'
      map_attrs' := fun x ↦ by
        rw [Set.image_comp, f.map_attrs', g.map_attrs']
        rfl }

/-- Concrete category coercion: view any morphism `f : X ⟶ Y` in `SimplicialSchema` as a
`FunLike` and `OrderHomClass`. -/
instance instFunLikeHom {X Y : SimplicialSchema.{u}} : FunLike (X ⟶ Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

instance instOrderHomClassHom {X Y : SimplicialSchema.{u}} : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ h := f.monotone' h

namespace SimplicialSchemaHom

@[ext]
theorem hom_ext {X Y : SimplicialSchema.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem id_apply (X : SimplicialSchema.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp, grind =]
theorem comp_apply {X Y Z : SimplicialSchema.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- The functor attached to the identity schema morphism is the identity functor. -/
@[simp]
theorem toFunctor_id (X : SimplicialSchema.{u}) : toFunctor (𝟙 X) = 𝟭 X :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- The functor attached to a composite of schema morphisms is the composite of their functors. -/
@[simp]
theorem toFunctor_comp {X Y Z : SimplicialSchema.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toFunctor (f ≫ g) = toFunctor f ⋙ toFunctor g :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Schema morphisms preserve attribute sets (`f '' attrs X x = attrs Y (f x)`). -/
@[simp, grind =]
theorem hom_map_attrs {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (x : X) :
    f '' attrs X x = attrs Y (f x) := f.map_attrs' x

/-- Monotonicity of a morphism `f : X ⟶ Y` in `SimplicialSchema`. -/
theorem hom_monotone {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) : Monotone f := f.monotone'

/-- Schema morphisms map attributes to attributes. -/
theorem map_isAttr {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) {A : X} (hA : IsAttr X A) :
    IsAttr Y (f A) := by
  have hmem : f A ∈ f '' attrs X A := Set.mem_image_of_mem f ⟨hA, le_rfl⟩
  rw [hom_map_attrs] at hmem
  exact hmem.1

/-- Two morphisms of simplicial schemas that agree on all attributes are equal. -/
theorem ext_on_attr {X Y : SimplicialSchema.{u}} {f g : X ⟶ Y}
    (h : ∀ A : X, IsAttr X A → f A = g A) : f = g := by
  ext x
  rw [eq_iff_attrs_eq Y, ← hom_map_attrs, ← hom_map_attrs]
  exact Set.image_congr fun A hAx ↦ h A hAx.1

/-- Construct a morphism of simplicial schemas solely from a map preserving attribute sets;
monotonicity follows automatically from `x ≤ y ↔ attrs X y ⊆ attrs X x`. -/
@[expose] def ofMapAttrs {X Y : SimplicialSchema.{u}} (f : X → Y)
    (hf : ∀ x : X, f '' attrs X x = attrs Y (f x)) : X ⟶ Y where
  toFun := f
  monotone' _ _ hxy :=
    (le_iff_attrs_subset Y).mpr <| by
      rw [← hf, ← hf]; exact Set.image_mono ((le_iff_attrs_subset X).mp hxy)
  map_attrs' := hf

@[simp, grind =]
theorem coe_ofMapAttrs {X Y : SimplicialSchema.{u}} (f : X → Y)
    (hf : ∀ x : X, f '' attrs X x = attrs Y (f x)) : ⇑(ofMapAttrs f hf) = f := rfl

end SimplicialSchemaHom

/-! ### 5. Display maps -/

/-- **Definition 1(6)** (`database-model.tex`, Section 2.1,
lines 227–228): a morphism `f : X ⟶ Y` of simplicial schemas is a *display map* if it preserves
dimension, i.e., sends `X_n` into `Y_n` for every `n : ℕ`. -/
@[expose] def IsDisplay {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (x : X), x ∈ dimLevel X n → f x ∈ dimLevel Y n

/-- Definitional characterization of `IsDisplay`. -/
theorem isDisplay_def {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    IsDisplay f ↔ ∀ (n : ℕ) (x : X), x ∈ dimLevel X n → f x ∈ dimLevel Y n := Iff.rfl

/-- Characterization of `IsDisplay` by preservation of attribute cardinalities. -/
@[simp, grind =]
theorem isDisplay_iff {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    IsDisplay f ↔ ∀ x : X, (attrs Y (f x)).ncard = (attrs X x).ncard := by
  refine ⟨fun hf x ↦ ?_, fun hf n x hx ↦ ?_⟩
  · have hpos : 0 < (attrs X x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (nonempty_attrs X x)
    have hx : x ∈ dimLevel X ((attrs X x).ncard - 1) := by
      rw [mem_dimLevel, Nat.sub_add_cancel hpos]
    simpa [mem_dimLevel, Nat.sub_add_cancel hpos] using hf ((attrs X x).ncard - 1) x hx
  · rw [mem_dimLevel, hf x]; exact hx

/-- Identity morphisms are display maps. -/
theorem IsDisplay.id (X : SimplicialSchema.{u}) : IsDisplay (𝟙 X) := fun _ _ hx ↦ hx

/-- Display maps are closed under composition. -/
theorem IsDisplay.comp {X Y Z : SimplicialSchema.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsDisplay f) (hg : IsDisplay g) : IsDisplay (f ≫ g) :=
  fun n x hx ↦ hg n (f x) (hf n x hx)

/-- Every isomorphism of simplicial schemas is a display map. -/
theorem IsDisplay.of_isIso {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) [IsIso f] :
    IsDisplay f := by
  rw [isDisplay_iff]
  intro x
  rw [← SimplicialSchemaHom.hom_map_attrs]
  refine Set.ncard_image_of_injective _ fun a b hab ↦ ?_
  have h : (f ≫ inv f) a = (f ≫ inv f) b := by simp only [SimplicialSchemaHom.comp_apply, hab]
  simpa using h

/-- A schema morphism `f : X ⟶ Y` is a display map iff `f` is injective on `attrs X x` for
every `x : X`. -/
theorem isDisplay_iff_injOn_attrs {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    IsDisplay f ↔ ∀ x : X, Set.InjOn f (attrs X x) := by
  rw [isDisplay_iff]
  exact forall_congr' fun x ↦ by
    rw [← SimplicialSchemaHom.hom_map_attrs, Set.ncard_image_iff (Set.toFinite _)]

/-- A schema morphism `f : X ⟶ Y` is a display map iff for every `x : X`, the induced map on
upper sets `{y : X // x ≤ y} → {z : Y // f x ≤ z}` (corresponding to `↓ x → ↓ f(x)` in `Xᵒᵈ`)
is bijective. -/
theorem isDisplay_iff_bijective_upper {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    IsDisplay f ↔ ∀ x : X, Function.Bijective
      (fun y : {y : X // x ≤ y} ↦
        (⟨f y.1, SimplicialSchemaHom.hom_monotone f y.2⟩ : {z : Y // f x ≤ z})) := by
  constructor
  · intro hf x
    have hinj := (isDisplay_iff_injOn_attrs f).mp hf x
    constructor
    · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
      have hfy : f y₁ = f y₂ := congrArg Subtype.val heq
      have himg : f '' attrs X y₁ = f '' attrs X y₂ := by
        rw [SimplicialSchemaHom.hom_map_attrs, SimplicialSchemaHom.hom_map_attrs, hfy]
      have hsub₁ : attrs X y₁ ⊆ attrs X x := (le_iff_attrs_subset X).mp hy₁
      have hsub₂ : attrs X y₂ ⊆ attrs X x := (le_iff_attrs_subset X).mp hy₂
      have hattrs : attrs X y₁ = attrs X y₂ := by
        ext A
        refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
        · obtain ⟨B, hB, hBA⟩ := himg ▸ Set.mem_image_of_mem f hA
          exact (hinj (hsub₁ hA) (hsub₂ hB) hBA.symm) ▸ hB
        · obtain ⟨B, hB, hBA⟩ := himg.symm ▸ Set.mem_image_of_mem f hA
          exact (hinj (hsub₂ hA) (hsub₁ hB) hBA.symm) ▸ hB
      exact Subtype.ext ((eq_iff_attrs_eq X).mpr hattrs)
    · rintro ⟨z, hz⟩
      have hzx : attrs Y z ⊆ f '' attrs X x := by
        rw [SimplicialSchemaHom.hom_map_attrs]; exact (le_iff_attrs_subset Y).mp hz
      let S : Set X := {A ∈ attrs X x | f A ∈ attrs Y z}
      have hSne : S.Nonempty := by
        obtain ⟨B, hBz⟩ := nonempty_attrs Y z
        obtain ⟨A, hAx, hAB⟩ := hzx hBz
        exact ⟨A, hAx, hAB ▸ hBz⟩
      obtain ⟨y, hy, -⟩ := existsUnique_of_nonempty_subset_attrs hSne (Set.sep_subset _ _)
      have hfy : f y = z := by
        rw [eq_iff_attrs_eq Y, ← SimplicialSchemaHom.hom_map_attrs, hy]
        ext B
        refine ⟨?_, fun hBz ↦ ?_⟩
        · rintro ⟨A, ⟨_, hAz⟩, rfl⟩; exact hAz
        · obtain ⟨A, hAx, hAB⟩ := hzx hBz; exact ⟨A, ⟨hAx, hAB ▸ hBz⟩, hAB⟩
      exact ⟨⟨y, (le_iff_attrs_subset X).mpr (hy ▸ Set.sep_subset _ _)⟩, Subtype.ext hfy⟩
  · intro hbij
    rw [isDisplay_iff_injOn_attrs]
    intro x A₁ hA₁ A₂ hA₂ heq
    exact congrArg Subtype.val
      ((hbij x).1 (a₁ := ⟨A₁, hA₁.2⟩) (a₂ := ⟨A₂, hA₂.2⟩) (Subtype.ext heq))

/-- For a display map `f : X ⟶ Y` and `x : X`, the canonical map on upper sets
`{y : X // x ≤ y} → {z : Y // f x ≤ z}` is an order isomorphism. -/
@[expose] noncomputable def IsDisplay.upperOrderIso {X Y : SimplicialSchema.{u}} {f : X ⟶ Y}
    (hf : IsDisplay f) (x : X) :
    {y : X // x ≤ y} ≃o {z : Y // f x ≤ z} :=
  Equiv.toOrderIso
    (Equiv.ofBijective
      (fun y : {y : X // x ≤ y} ↦
        (⟨f y.1, SimplicialSchemaHom.hom_monotone f y.2⟩ : {z : Y // f x ≤ z}))
      ((isDisplay_iff_bijective_upper f).mp hf x))
    (fun {_ _} h ↦ SimplicialSchemaHom.hom_monotone f h)
    (fun {z₁ z₂} h ↦ by
      have hinj := (isDisplay_iff_injOn_attrs f).mp hf x
      set e := Equiv.ofBijective
        (fun y : {y : X // x ≤ y} ↦
          (⟨f y.1, SimplicialSchemaHom.hom_monotone f y.2⟩ : {z : Y // f x ≤ z}))
        ((isDisplay_iff_bijective_upper f).mp hf x)
      change (e.symm z₁).1 ≤ (e.symm z₂).1
      rw [le_iff_attrs_subset X]
      intro A hA
      have hsub : attrs Y (e (e.symm z₂)).1 ⊆ attrs Y (e (e.symm z₁)).1 := by
        simp only [Equiv.apply_symm_apply]
        exact (le_iff_attrs_subset Y).mp h
      change attrs Y (f (e.symm z₂).1) ⊆ attrs Y (f (e.symm z₁).1) at hsub
      rw [← SimplicialSchemaHom.hom_map_attrs, ← SimplicialSchemaHom.hom_map_attrs] at hsub
      obtain ⟨B, hB, hBA⟩ := hsub (Set.mem_image_of_mem f hA)
      exact (hinj ((le_iff_attrs_subset X).mp (e.symm z₁).2 hB)
        ((le_iff_attrs_subset X).mp (e.symm z₂).2 hA) hBA) ▸ hB)

@[simp, grind =]
theorem IsDisplay.upperOrderIso_apply {X Y : SimplicialSchema.{u}} {f : X ⟶ Y}
    (hf : IsDisplay f) (x : X) (y : {y : X // x ≤ y}) :
    (hf.upperOrderIso x y).1 = f y.1 := rfl

/-- For a display map `f : X ⟶ Y` and `x : X`, `f` restricts to a bijection
`attrs X x ≃ attrs Y (f x)`. -/
@[expose] noncomputable def IsDisplay.attrsEquiv {X Y : SimplicialSchema.{u}} {f : X ⟶ Y}
    (hf : IsDisplay f) (x : X) : attrs X x ≃ attrs Y (f x) :=
  Equiv.ofBijective
    (fun A ↦ ⟨f A.1, by rw [← SimplicialSchemaHom.hom_map_attrs]; exact Set.mem_image_of_mem f A.2⟩)
    ⟨fun A₁ A₂ h ↦ Subtype.ext ((isDisplay_iff_injOn_attrs f).mp hf x A₁.2 A₂.2
        (congrArg Subtype.val h)),
      fun ⟨b, hb⟩ ↦ by
        rw [← SimplicialSchemaHom.hom_map_attrs] at hb
        obtain ⟨A, hAx, hAb⟩ := hb
        exact ⟨⟨A, hAx⟩, Subtype.ext hAb⟩⟩

@[simp, grind =]
theorem IsDisplay.attrsEquiv_apply {X Y : SimplicialSchema.{u}} {f : X ⟶ Y}
    (hf : IsDisplay f) (x : X) (A : attrs X x) :
    (hf.attrsEquiv x A).1 = f A.1 := rfl

/-! ### 6. Standard `n`-simplices `Δ_n` and face maps `d_i^n` -/

/-- The standard `n`-simplex `Δ_n` as a simplicial schema: nonempty subsets of `Fin (n + 1)`
ordered by reverse inclusion (`s ≤ t ↔ t.1 ⊆ s.1`). -/
@[expose] def simplexSchema (n : ℕ) : SimplicialSchema.{0} :=
  let po : PartialOrder {s : Finset (Fin (n + 1)) // s.Nonempty} :=
    { le := fun s t ↦ t.1 ⊆ s.1
      lt := fun s t ↦ t.1 ⊆ s.1 ∧ ¬ s.1 ⊆ t.1
      le_refl := fun _ ↦ Finset.Subset.rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₂.trans h₁
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (h₂.antisymm h₁) }
  { carrier := {s : Finset (Fin (n + 1)) // s.Nonempty}
    partialOrder := po
    finite := inferInstance
    isSimplicialComplex_dual :=
      @IsSimplicialComplex.of_orderIso
        ({s : Finset (Fin (n + 1)) // s.Nonempty})ᵒᵈ
        {σ : Finset (Fin (n + 1)) // σ ∈ (⊤ : AbstractSimplicialComplex (Fin (n + 1)))}
        (@OrderDual.instPartialOrder _ po) inferInstance (Subtype.partialOrder _) inferInstance
        ⟨{ toFun := fun s ↦ ⟨(OrderDual.ofDual s).1, (OrderDual.ofDual s).2⟩
           invFun := fun σ ↦ OrderDual.toDual ⟨σ.1, σ.2⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl }, fun {_ _} ↦ Iff.rfl⟩
        (IsSimplicialComplex.instIsSimplicialComplexSubtypeMem
          (⊤ : AbstractSimplicialComplex (Fin (n + 1)))) }

@[simp, grind =]
theorem simplexSchema_le_iff {n : ℕ} (s t : simplexSchema n) :
    s ≤ t ↔ t.1 ⊆ s.1 := Iff.rfl

/-- An element of `simplexSchema n` is an attribute iff it is a singleton `{i}`. -/
theorem isAttr_simplexSchema_iff {n : ℕ} {s : simplexSchema n} :
    IsAttr (simplexSchema n) s ↔ ∃ i : Fin (n + 1), s.1 = {i} := by
  rw [isAttr_iff_isMax]
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := s.2
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj ↦ ?_⟩⟩
    exact Finset.mem_singleton.mp
      (hmax (b := ⟨{i}, Finset.singleton_nonempty i⟩) (Finset.singleton_subset_iff.mpr hi) hj)
  · rintro ⟨i, hi⟩ t hst k hk
    obtain ⟨j, hj⟩ := t.2
    have hji : j = i := Finset.mem_singleton.mp (hi ▸ hst hj)
    have hki : k = i := Finset.mem_singleton.mp (hi ▸ hk)
    exact (hki.trans hji.symm) ▸ hj

/-- The attribute set `attrs (simplexSchema n) s` consists of all singletons `{i}` with `i ∈ s`. -/
theorem attrs_simplexSchema {n : ℕ} (s : simplexSchema n) :
    attrs (simplexSchema n) s = {a : simplexSchema n | ∃ i ∈ s.1, a.1 = {i}} := by
  ext a
  simp only [mem_attrs, isAttr_simplexSchema_iff, simplexSchema_le_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, hi⟩, has⟩
    exact ⟨i, has (hi ▸ Finset.mem_singleton_self i), hi⟩
  · rintro ⟨i, his, hi⟩
    exact ⟨⟨i, hi⟩, hi ▸ Finset.singleton_subset_iff.mpr his⟩

/-- Cardinality of `attrs (simplexSchema n) s` equals the cardinality of the underlying finset. -/
@[simp, grind =]
theorem ncard_attrs_simplexSchema {n : ℕ} (s : simplexSchema n) :
    (attrs (simplexSchema n) s).ncard = s.1.card := by
  let g : Fin (n + 1) → simplexSchema n := fun i ↦ ⟨{i}, Finset.singleton_nonempty i⟩
  have hg_inj : Function.Injective g := fun i j hij ↦
    Finset.singleton_inj.mp (congrArg Subtype.val hij)
  have hattrs : attrs (simplexSchema n) s = g '' (s.1 : Set (Fin (n + 1))) := by
    ext a
    rw [attrs_simplexSchema]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, his, ha⟩; exact ⟨i, his, Subtype.ext ha.symm⟩
    · rintro ⟨i, his, rfl⟩; exact ⟨i, his, rfl⟩
  rw [hattrs, Set.ncard_image_of_injective _ hg_inj, Set.ncard_coe_finset]

/-- Dimension level `k` of `simplexSchema n` consists of faces of cardinality `k + 1`. -/
theorem dimLevel_simplexSchema {n k : ℕ} :
    dimLevel (simplexSchema n) k = {s : simplexSchema n | s.1.card = k + 1} := by
  ext s
  rw [mem_dimLevel, ncard_attrs_simplexSchema, Set.mem_ofPred_eq]

/-- Membership in `dimLevel (simplexSchema n) k` means having cardinality `k + 1`. -/
theorem mem_dimLevel_simplexSchema_iff {n k : ℕ} {s : simplexSchema n} :
    s ∈ dimLevel (simplexSchema n) k ↔ s.1.card = k + 1 := by
  rw [dimLevel_simplexSchema, Set.mem_ofPred_eq]

/-- The `i`-th face map `d_i^n : Δ_n ⟶ Δ_{n + 1}` induced by `Fin.succAbove i`. -/
@[expose] def faceMap (n : ℕ) (i : Fin (n + 2)) : simplexSchema n ⟶ simplexSchema (n + 1) where
  toFun s := ⟨s.1.image (Fin.succAbove i), s.2.image _⟩
  monotone' _ _ h := Finset.image_subset_image h
  map_attrs' s := by
    let fs : simplexSchema (n + 1) := ⟨s.1.image (Fin.succAbove i), s.2.image _⟩
    change (fun t : simplexSchema n ↦ (⟨t.1.image (Fin.succAbove i), t.2.image _⟩ :
      simplexSchema (n + 1))) '' attrs (simplexSchema n) s = attrs (simplexSchema (n + 1)) fs
    rw [attrs_simplexSchema s, attrs_simplexSchema fs]
    ext b
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨k, hks, ha⟩, rfl⟩
      exact ⟨Fin.succAbove i k, Finset.mem_image_of_mem _ hks, by simp [ha]⟩
    · rintro ⟨l, hl, hb⟩
      obtain ⟨k, hks, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨⟨{k}, Finset.singleton_nonempty k⟩, ⟨k, hks, rfl⟩, Subtype.ext (by simp [hb])⟩

@[simp, grind =]
theorem faceMap_apply (n : ℕ) (i : Fin (n + 2)) (s : simplexSchema n) :
    (faceMap n i s).1 = s.1.image (Fin.succAbove i) := rfl

/-- Connection between `faceMap n i` and Mathlib's `SimplexCategory.δ i`: the underlying finset
map is image under `(SimplexCategory.δ i).toOrderHom`. -/
theorem faceMap_eq_image_δ (n : ℕ) (i : Fin (n + 2)) (s : simplexSchema n) :
    (faceMap n i s).1 = s.1.image (SimplexCategory.δ i).toOrderHom := rfl

/-- Every face map `d_i^n : Δ_n ⟶ Δ_{n + 1}` is a display map. -/
theorem isDisplay_faceMap (n : ℕ) (i : Fin (n + 2)) : IsDisplay (faceMap n i) := by
  intro k s hs
  rw [mem_dimLevel_simplexSchema_iff] at hs ⊢
  rw [faceMap_apply, Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  exact hs

/-- Repaired cosimplicial face identity (`database-model.tex`,
Section 2.1 line 236, Section 3.6 lines 1085–1088, Appendix Part 2 lines 1678–1681): for
`i : Fin (n + 2)` and `j : Fin (n + 3)` with `i.castSucc < j`, `faceMap n i ≫ faceMap (n + 1) j`
equals `faceMap n (j.pred h.ne_zero) ≫ faceMap (n + 1) i.castSucc`. -/
theorem faceMap_comp_faceMap {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 3)} (h : i.castSucc < j) :
    faceMap n i ≫ faceMap (n + 1) j =
      faceMap n (j.pred h.ne_zero) ≫ faceMap (n + 1) i.castSucc := by
  have hδ : (SimplexCategory.δ i ≫ SimplexCategory.δ j).toOrderHom =
      (SimplexCategory.δ (j.pred h.ne_zero) ≫ SimplexCategory.δ i.castSucc).toOrderHom :=
    congrArg SimplexCategory.Hom.toOrderHom (SimplexCategory.δ_comp_δ' h)
  ext s
  apply Subtype.ext
  change (s.1.image (Fin.succAbove i)).image (Fin.succAbove j) =
    (s.1.image (Fin.succAbove (j.pred h.ne_zero))).image (Fin.succAbove i.castSucc)
  rw [Finset.image_image, Finset.image_image]
  congr 1; funext k
  exact congrArg (fun f : Fin (n + 1) →o Fin (n + 3) ↦ f k) hδ

/-- `ℕ`-indexed form of the repaired cosimplicial face identity for `i < j ≤ n + 2`. -/
theorem faceMap_comp_faceMap_nat {n i j : ℕ} (hij : i < j) (hjn : j ≤ n + 2) :
    faceMap n ⟨i, by omega⟩ ≫ faceMap (n + 1) ⟨j, by omega⟩ =
      faceMap n ⟨j - 1, by omega⟩ ≫ faceMap (n + 1) ⟨i, by omega⟩ := by
  have hlt : (⟨i, by omega⟩ : Fin (n + 2)).castSucc < ⟨j, by omega⟩ := hij
  have hj : (⟨j - 1, by omega⟩ : Fin (n + 2)) =
      (⟨j, by omega⟩ : Fin (n + 3)).pred hlt.ne_zero := by ext; simp
  rw [show (⟨i, by omega⟩ : Fin (n + 3)) = (⟨i, by omega⟩ : Fin (n + 2)).castSucc from rfl, hj]
  exact faceMap_comp_faceMap hlt

/-- Non-vacuity sanity check: `simplexSchema n` is inhabited for all `n`, `faceMap n i` is a
display map, and `simplexSchema 2` possesses non-degenerate `2`-dimensional faces. -/
theorem nonempty_simplexSchema_and_display_faceMap (n : ℕ) (i : Fin (n + 2)) :
    Nonempty (simplexSchema n) ∧ IsDisplay (faceMap n i) ∧
      (∃ x : simplexSchema 2, x ∈ dimLevel (simplexSchema 2) 2) := by
  refine ⟨⟨(⟨Finset.univ, Finset.univ_nonempty⟩ : simplexSchema n)⟩, isDisplay_faceMap n i, ?_⟩
  let x : simplexSchema 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
  exact ⟨x, by rw [mem_dimLevel_simplexSchema_iff, Finset.card_univ, Fintype.card_fin]⟩

end Papers.arxiv_1406_6268
