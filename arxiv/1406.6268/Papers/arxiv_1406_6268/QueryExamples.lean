module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v1 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.NaturalJoinExamples
public import Papers.arxiv_1406_6268.TypeTheory

/-!
# Type-Theoretic Schema, Instance Introduction, and Query Examples

Formalization of Section 3.8 (Examples 3–5, lines 1119–1208) of Forssell, Gylterud, and
Spivak, *Type theoretical
databases* (`arXiv:1406.6268v1`, `database-model.tex`), building on
the 2-horn schema `hornSchema`, instance `hornInstance`, and natural join `naturalJoinInstance`
constructed in `Papers.«arxiv-1406.6268».Examples` and
`Papers.«arxiv-1406.6268».NaturalJoinExamples`.

## Main declarations

* **Schema specification and eliminator `rec_S` (Example 2, lines 1126–1153)**:
  - `Papers.«arxiv-1406.6268».Examples.introAttrA`, `introAttrB`, `introAttrC`, `introRelR`,
    `introRelQ`: schema introduction terms in `hornAsDelta2Instance`.
  - `introRelR_face1`, `introRelR_face0`, `introRelQ_face1`, `introRelQ_face0`: boundary equations
    identifying faces of `R` and `Q` with `A`, `B`, `C`.
  - `hornLiftA`, `hornLiftB`, `hornLiftC`, `hornLiftR`, `hornLiftQ`: context lifts into
    `elementsSchema hornAsDelta2Instance`.
  - `HornElimInput`, `recHorn`, `recHornInv`, `recHornEquiv`, `recHorn_ext`, and computation rules
    `recHorn_comp_A`–`recHorn_comp_Q`.
* **Instance introduction (Example 3, lines 1154–1185)**:
  - `introValA`, `introValA'`, `introValB`, `introValD`, `introValC`, `introValE`,
    `introRowR0`, `introRowR1`, `introRowQ0`, `introRowQ1`.
  - The eight boundary equations (`introRow_r0_face1`–`introRow_q1_face0`) and the two compressed
    join equations (`introRow_r0_face0_eq_r1_face0`, `introRow_q0_face1_eq_r0_face0`).
* **Type-theoretic queries (Example 4, lines 1189–1208)**:
  - `queryInput1`, `queryInput2`, `queryResult1`, `queryResult2`, `queryResult1_ne_queryResult2`,
    `queryResult_exhaustive`, and `ncard_trm_naturalJoin`.

## Formalization Notes

1. **Face-index typo for `C` in Example 2 (line 1134)**: On line 1134 of `database-model.tex`,
   the right-hand boundary judgement for attribute `C` writes `S[d_2 \circ d_0]`. Since `d_2 \circ
   d_0` maps `{0}` to `{1}` whereas `C` sits at `{2} = (d_0^1 \circ d_0^0)({0})`, the intended
   type is `S[d_0 \circ d_0]` (`introRelQ_face0`).
2. **Type-index typos in Example 3 (lines 1161, 1163–1168)**: The right-hand boundary equations
   repeat `I[(d_2 \circ d_1).S][...]` and `[A↑]` across rows belonging to `B` (`d_2 \circ d_0`,
   `[B↑]`) and `C` (`d_0 \circ d_0`, `[C↑]`). The formalized equations use the matching face
   compositions and attribute terms.
-/

public section

namespace Papers.arxiv_1406_6268.Examples

open Papers.arxiv_1406_6268 CategoryTheory

/-- Unique object `{0}` of `simplexSchema 0`. -/
@[expose] def v0Delta0 : simplexSchema 0 := ⟨{0}, Finset.singleton_nonempty 0⟩
/-- Attribute `{0}` of `simplexSchema 1`. -/
@[expose] def v0Delta1 : simplexSchema 1 := ⟨{0}, Finset.singleton_nonempty 0⟩
/-- Attribute `{1}` of `simplexSchema 1`. -/
@[expose] def v1Delta1 : simplexSchema 1 := ⟨{1}, Finset.singleton_nonempty 1⟩
/-- Edge `{0, 1}` of `simplexSchema 1`. -/
@[expose] def edgeDelta1 : simplexSchema 1 := ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩

/-- Every object of `simplexSchema 0` equals `v0Delta0`. -/
theorem simplex0_eq (s : simplexSchema 0) : s = v0Delta0 := by
  apply Subtype.ext; obtain ⟨i, hi⟩ := s.2; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
  ext j; have hj0 : j = 0 := Fin.eq_zero j; subst hj0
  simp only [Finset.mem_singleton, v0Delta0, hi]

/-- Case split on the three faces of `simplexSchema 1`. -/
theorem delta01_face_cases (s : simplexSchema 1) :
    s = v0Delta1 ∨ s = v1Delta1 ∨ s = edgeDelta1 := by
  rcases s with ⟨t, ht⟩
  have hsub : t = {0} ∨ t = {1} ∨ t = {0, 1} :=
    (by decide : ∀ u : Finset (Fin 2), u.Nonempty → u = {0} ∨ u = {1} ∨ u = {0, 1}) t ht
  rcases hsub with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Simplicial identity `d_2 ∘ d_0 = d_0 ∘ d_1` from `Δ_0` to `Δ_2`. -/
theorem faceMap_d20_eq_d01 :
    faceMap 0 0 ≫ faceMap 1 2 = faceMap 0 1 ≫ faceMap 1 0 := by
  ext s; apply Subtype.ext; rw [simplex0_eq s]
  rw [SimplicialSchemaHom.comp_apply, SimplicialSchemaHom.comp_apply,
    faceMap_apply, faceMap_apply, faceMap_apply, faceMap_apply]
  decide

/-- `(d_2 ∘ d_1)(s) = {0}` on `Δ_0`. -/
theorem faceMap_d21_eq (s : simplexSchema 0) : (faceMap 0 1 ≫ faceMap 1 2) s = s0 := by
  rw [simplex0_eq s]; apply Subtype.ext
  rw [SimplicialSchemaHom.comp_apply, faceMap_apply, faceMap_apply]; decide
/-- `(d_2 ∘ d_0)(s) = {1}` on `Δ_0`. -/
theorem faceMap_d20_eq (s : simplexSchema 0) : (faceMap 0 0 ≫ faceMap 1 2) s = s1 := by
  rw [simplex0_eq s]; apply Subtype.ext
  rw [SimplicialSchemaHom.comp_apply, faceMap_apply, faceMap_apply]; decide
/-- `(d_0 ∘ d_0)(s) = {2}` on `Δ_0`. -/
theorem faceMap_d00_eq (s : simplexSchema 0) : (faceMap 0 0 ≫ faceMap 1 0) s = s2 := by
  rw [simplex0_eq s]; apply Subtype.ext
  rw [SimplicialSchemaHom.comp_apply, faceMap_apply, faceMap_apply]; decide

/-- `d_2^1({0}) = {0}`. -/
theorem faceMap_12_v0 : faceMap 1 2 v0Delta1 = s0 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_2^1({1}) = {1}`. -/
theorem faceMap_12_v1 : faceMap 1 2 v1Delta1 = s1 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_2^1({0, 1}) = {0, 1}`. -/
theorem faceMap_12_edge : faceMap 1 2 edgeDelta1 = s01 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_0^1({0}) = {1}`. -/
theorem faceMap_10_v0 : faceMap 1 0 v0Delta1 = s1 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_0^1({1}) = {2}`. -/
theorem faceMap_10_v1 : faceMap 1 0 v1Delta1 = s2 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_0^1({0, 1}) = {1, 2}`. -/
theorem faceMap_10_edge : faceMap 1 0 edgeDelta1 = s12 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_1^0({0}) = {0}`. -/
theorem faceMap_01_v0 : faceMap 0 1 v0Delta0 = v0Delta1 := by
  apply Subtype.ext; rw [faceMap_apply]; decide
/-- `d_0^0({0}) = {1}`. -/
theorem faceMap_00_v0 : faceMap 0 0 v0Delta0 = v1Delta1 := by
  apply Subtype.ext; rw [faceMap_apply]; decide

/-- Canonical unit inhabitant of `hornAsDelta2Instance.obj.obj s` when `s = t`. -/
@[expose] def hornDelta2UnitAt {s t : simplexSchema 2} (hst : s = t)
    (ht : HornDelta2Carrier (delta2OrderIso t) = PUnit) : hornAsDelta2Instance.obj.obj s :=
  cast (by rw [hst, hornAsDelta2Instance_obj_obj]; exact ht.symm) PUnit.unit

/-- Introduction term for attribute `A` in `S[d_2 ∘ d_1]` (§3.8 Example 2). -/
@[expose] def introAttrA : Trm (substInstance (faceMap 0 1 ≫ faceMap 1 2) hornAsDelta2Instance) :=
  Trm.mk (fun s ↦ hornDelta2UnitAt (faceMap_d21_eq s) hornDelta2Carrier_s0)
    fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Introduction term for attribute `B` in `S[d_2 ∘ d_0]` (§3.8 Example 2). -/
@[expose] def introAttrB : Trm (substInstance (faceMap 0 0 ≫ faceMap 1 2) hornAsDelta2Instance) :=
  Trm.mk (fun s ↦ hornDelta2UnitAt (faceMap_d20_eq s) hornDelta2Carrier_s1)
    fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Introduction term for attribute `C` in `S[d_0 ∘ d_0]` (§3.8 Example 2, repaired index). -/
@[expose] def introAttrC : Trm (substInstance (faceMap 0 0 ≫ faceMap 1 0) hornAsDelta2Instance) :=
  Trm.mk (fun s ↦ hornDelta2UnitAt (faceMap_d00_eq s) hornDelta2Carrier_s2)
    fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Decidable equality on `simplexSchema 1`. -/
@[expose] def decidableEqSimplex1 (s t : simplexSchema 1) : Decidable (s = t) :=
  decidable_of_iff (s.1 = t.1) Subtype.ext_iff.symm

/-- Introduction term for binary relation `R` in `S[d_2]` (§3.8 Example 2). -/
@[expose] def introRelR : Trm (substInstance (faceMap 1 2) hornAsDelta2Instance) :=
  Trm.mk
    (fun s ↦
      let _ := decidableEqSimplex1 s v0Delta1
      let _ := decidableEqSimplex1 s v1Delta1
      if h0 : s = v0Delta1 then hornDelta2UnitAt (h0 ▸ faceMap_12_v0) hornDelta2Carrier_s0
      else if h1 : s = v1Delta1 then hornDelta2UnitAt (h1 ▸ faceMap_12_v1) hornDelta2Carrier_s1
      else hornDelta2UnitAt ((delta01_face_cases s).resolve_left h0 |>.resolve_left h1 ▸
        faceMap_12_edge) hornDelta2Carrier_s01)
    fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Introduction term for binary relation `Q` in `S[d_0]` (§3.8 Example 2). -/
@[expose] def introRelQ : Trm (substInstance (faceMap 1 0) hornAsDelta2Instance) :=
  Trm.mk
    (fun s ↦
      let _ := decidableEqSimplex1 s v0Delta1
      let _ := decidableEqSimplex1 s v1Delta1
      if h0 : s = v0Delta1 then hornDelta2UnitAt (h0 ▸ faceMap_10_v0) hornDelta2Carrier_s1
      else if h1 : s = v1Delta1 then hornDelta2UnitAt (h1 ▸ faceMap_10_v1) hornDelta2Carrier_s2
      else hornDelta2UnitAt ((delta01_face_cases s).resolve_left h0 |>.resolve_left h1 ▸
        faceMap_10_edge) hornDelta2Carrier_s12)
    fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Boundary equation `R[d_1] ≡ A` in `S[d_2 ∘ d_1]`. -/
theorem introRelR_face1 :
    substTrm (faceMap 0 1) introRelR ≫
        eqToHom (substInstance_comp (faceMap 0 1) (faceMap 1 2) hornAsDelta2Instance).symm =
      introAttrA :=
  Trm.ext fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Boundary equation `R[d_0] ≡ B` in `S[d_2 ∘ d_0]`. -/
theorem introRelR_face0 :
    substTrm (faceMap 0 0) introRelR ≫
        eqToHom (substInstance_comp (faceMap 0 0) (faceMap 1 2) hornAsDelta2Instance).symm =
      introAttrB :=
  Trm.ext fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Boundary equation `Q[d_1] ≡ B` in `S[d_0 ∘ d_1] ≡ S[d_2 ∘ d_0]`. -/
theorem introRelQ_face1 :
    substTrm (faceMap 0 1) introRelQ ≫
        eqToHom (by rw [← substInstance_comp, ← faceMap_d20_eq_d01, substInstance_comp]) =
      introAttrB :=
  Trm.ext fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Boundary equation `Q[d_0] ≡ C` in `S[d_0 ∘ d_0]` (repaired face index from line 1134). -/
theorem introRelQ_face0 :
    substTrm (faceMap 0 0) introRelQ ≫
        eqToHom (substInstance_comp (faceMap 0 0) (faceMap 1 0) hornAsDelta2Instance).symm =
      introAttrC :=
  Trm.ext fun _ ↦ @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _

/-- Context morphism `Δ_0 ⟶ ∫_{Δ_2} S` selecting `A` (`((d_2 ∘ d_1).S) ∘ A↑`). -/
@[expose] def hornLiftA : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance :=
  sectionHom introAttrA ≫ liftHom (faceMap 0 1 ≫ faceMap 1 2) hornAsDelta2Instance
/-- Context morphism `Δ_0 ⟶ ∫_{Δ_2} S` selecting `B` (`((d_2 ∘ d_0).S) ∘ B↑`). -/
@[expose] def hornLiftB : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance :=
  sectionHom introAttrB ≫ liftHom (faceMap 0 0 ≫ faceMap 1 2) hornAsDelta2Instance
/-- Context morphism `Δ_0 ⟶ ∫_{Δ_2} S` selecting `C` (`((d_0 ∘ d_0).S) ∘ C↑`). -/
@[expose] def hornLiftC : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance :=
  sectionHom introAttrC ≫ liftHom (faceMap 0 0 ≫ faceMap 1 0) hornAsDelta2Instance
/-- Context morphism `Δ_1 ⟶ ∫_{Δ_2} S` selecting `R` (`(d_2.S) ∘ R↑`). -/
@[expose] def hornLiftR : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance :=
  sectionHom introRelR ≫ liftHom (faceMap 1 2) hornAsDelta2Instance
/-- Context morphism `Δ_1 ⟶ ∫_{Δ_2} S` selecting `Q` (`(d_0.S) ∘ Q↑`). -/
@[expose] def hornLiftQ : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance :=
  sectionHom introRelQ ≫ liftHom (faceMap 1 0) hornAsDelta2Instance

@[simp] theorem hornLiftA_apply (s : simplexSchema 0) :
    hornLiftA s = hornSchemaIsoElements.hom attrA :=
  SchemaElem.ext' (by
    change (faceMap 0 1 ≫ faceMap 1 2) s = s0
    exact faceMap_d21_eq s)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftB_apply (s : simplexSchema 0) :
    hornLiftB s = hornSchemaIsoElements.hom attrB :=
  SchemaElem.ext' (by
    change (faceMap 0 0 ≫ faceMap 1 2) s = s1
    exact faceMap_d20_eq s)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftC_apply (s : simplexSchema 0) :
    hornLiftC s = hornSchemaIsoElements.hom attrC :=
  SchemaElem.ext' (by
    change (faceMap 0 0 ≫ faceMap 1 0) s = s2
    exact faceMap_d00_eq s)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftR_edge : hornLiftR edgeDelta1 = hornSchemaIsoElements.hom relR :=
  SchemaElem.ext' (by change faceMap 1 2 edgeDelta1 = s01; exact faceMap_12_edge)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftR_v0 : hornLiftR v0Delta1 = hornSchemaIsoElements.hom attrA :=
  SchemaElem.ext' (by change faceMap 1 2 v0Delta1 = s0; exact faceMap_12_v0)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftR_v1 : hornLiftR v1Delta1 = hornSchemaIsoElements.hom attrB :=
  SchemaElem.ext' (by change faceMap 1 2 v1Delta1 = s1; exact faceMap_12_v1)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftQ_edge : hornLiftQ edgeDelta1 = hornSchemaIsoElements.hom relQ :=
  SchemaElem.ext' (by change faceMap 1 0 edgeDelta1 = s12; exact faceMap_10_edge)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftQ_v0 : hornLiftQ v0Delta1 = hornSchemaIsoElements.hom attrB :=
  SchemaElem.ext' (by change faceMap 1 0 v0Delta1 = s1; exact faceMap_10_v0)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
@[simp] theorem hornLiftQ_v1 : hornLiftQ v1Delta1 = hornSchemaIsoElements.hom attrC :=
  SchemaElem.ext' (by change faceMap 1 0 v1Delta1 = s2; exact faceMap_10_v1)
    (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)

/-- Compatibility `d_1 ≫ hornLiftR = hornLiftA`. -/
theorem faceMap_01_comp_hornLiftR : faceMap 0 1 ≫ hornLiftR = hornLiftA := by
  ext s; rw [SimplicialSchemaHom.comp_apply, simplex0_eq s, faceMap_01_v0,
    hornLiftR_v0, hornLiftA_apply]
/-- Compatibility `d_0 ≫ hornLiftR = hornLiftB`. -/
theorem faceMap_00_comp_hornLiftR : faceMap 0 0 ≫ hornLiftR = hornLiftB := by
  ext s; rw [SimplicialSchemaHom.comp_apply, simplex0_eq s, faceMap_00_v0,
    hornLiftR_v1, hornLiftB_apply]
/-- Compatibility `d_1 ≫ hornLiftQ = hornLiftB`. -/
theorem faceMap_01_comp_hornLiftQ : faceMap 0 1 ≫ hornLiftQ = hornLiftB := by
  ext s; rw [SimplicialSchemaHom.comp_apply, simplex0_eq s, faceMap_01_v0,
    hornLiftQ_v0, hornLiftB_apply]
/-- Compatibility `d_0 ≫ hornLiftQ = hornLiftC`. -/
theorem faceMap_00_comp_hornLiftQ : faceMap 0 0 ≫ hornLiftQ = hornLiftC := by
  ext s; rw [SimplicialSchemaHom.comp_apply, simplex0_eq s, faceMap_00_v0,
    hornLiftQ_v1, hornLiftC_apply]

/-- Input data for the dependent eliminator `recHorn` (`S-elim`) into `K : RelCat` over
`elementsSchema hornAsDelta2Instance` (§3.8 Example 2, line 1144). -/
structure HornElimInput (K : RelCat (elementsSchema hornAsDelta2Instance)) : Type where
  /-- Component at `A : Δ_0 → ∫_{Δ_2} S`. -/ valA : Trm (substInstance hornLiftA K)
  /-- Component at `B : Δ_0 → ∫_{Δ_2} S`. -/ valB : Trm (substInstance hornLiftB K)
  /-- Component at `C : Δ_0 → ∫_{Δ_2} S`. -/ valC : Trm (substInstance hornLiftC K)
  /-- Component at `R : Δ_1 → ∫_{Δ_2} S`. -/ valR : Trm (substInstance hornLiftR K)
  /-- Component at `Q : Δ_1 → ∫_{Δ_2} S`. -/ valQ : Trm (substInstance hornLiftQ K)
  /-- Compatibility `r[d_1] ≡ a`. -/
  faceRA : substTrm (faceMap 0 1) valR ≫
    eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftR]) = valA
  /-- Compatibility `r[d_0] ≡ b`. -/
  faceRB : substTrm (faceMap 0 0) valR ≫
    eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftR]) = valB
  /-- Compatibility `q[d_1] ≡ b`. -/
  faceQB : substTrm (faceMap 0 1) valQ ≫
    eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftQ]) = valB
  /-- Compatibility `q[d_0] ≡ c`. -/
  faceQC : substTrm (faceMap 0 0) valQ ≫
    eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftQ]) = valC

@[ext] theorem HornElimInput.ext {K : RelCat (elementsSchema hornAsDelta2Instance)}
    {i₁ i₂ : HornElimInput K}
    (hA : i₁.valA = i₂.valA) (hB : i₁.valB = i₂.valB) (hC : i₁.valC = i₂.valC)
    (hR : i₁.valR = i₂.valR) (hQ : i₁.valQ = i₂.valQ) : i₁ = i₂ := by
  cases i₁; cases i₂; subst hA hB hC hR hQ; rfl

/-- Evaluation of `substTrm f t ≫ eqToHom _` at `z : Z`. -/
theorem substTrm_comp_eqToHom_app {Z X Y : SimplicialSchema.{0}} {f : Z ⟶ X} {g : X ⟶ Y}
    {h : Z ⟶ Y} (hc : f ≫ g = h) {K : RelCat Y} (t : Trm (substInstance g K)) (z : Z) :
    Trm.app ((substTrm f t ≫ eqToHom (by rw [← substInstance_comp, hc])) :
        Trm (substInstance h K)) z =
      K.obj.map (eqToHom (congrArg (fun φ : Z ⟶ Y ↦ φ z) hc)) (t.app (f z)) := by
  subst hc
  have aux : ∀ {J₁ J₂ : RelCat Z} (hJ : J₁ = J₂) (t' : Trm J₁),
      Trm.app (t' ≫ eqToHom hJ) z =
        cast (congrArg (fun J : RelCat Z ↦ (J.obj.obj z : Type)) hJ) (t'.app z) := by
    rintro _ _ rfl t'; rfl
  have aux2 : ∀ (u : K.obj.obj ((f ≫ g) z)),
      cast (congrArg (fun J : RelCat Z ↦ (J.obj.obj z : Type))
        (substInstance_comp f g K).symm) u =
        K.obj.map (eqToHom (rfl : (f ≫ g) z = (f ≫ g) z)) u := by
    intro u; rw [rel_map_eqToHom_self]; exact eq_of_heq (cast_heq _ _)
  exact (aux _ (substTrm f t)).trans (aux2 (t.app (f z)))

/-- Helper building `hornElemValOn` by matching on `HornObj`. -/
@[expose] def hornElimValOnOpt {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) (x : hornSchema) :
    (u : HornObj) → hornOrderIsoHornObj x = u → K.obj.obj (hornSchemaIsoElements.hom x)
  | .attrA, hu => K.obj.map (eqToHom (by
      have h : x = attrA := hornOrderIsoHornObj.injective hu
      subst h; exact hornLiftA_apply v0Delta0)) (inp.valA.app v0Delta0)
  | .attrB, hu => K.obj.map (eqToHom (by
      have h : x = attrB := hornOrderIsoHornObj.injective hu
      subst h; exact hornLiftB_apply v0Delta0)) (inp.valB.app v0Delta0)
  | .attrC, hu => K.obj.map (eqToHom (by
      have h : x = attrC := hornOrderIsoHornObj.injective hu
      subst h; exact hornLiftC_apply v0Delta0)) (inp.valC.app v0Delta0)
  | .relR, hu => K.obj.map (eqToHom (by
      have h : x = relR := hornOrderIsoHornObj.injective hu
      subst h; exact hornLiftR_edge)) (inp.valR.app edgeDelta1)
  | .relQ, hu => K.obj.map (eqToHom (by
      have h : x = relQ := hornOrderIsoHornObj.injective hu
      subst h; exact hornLiftQ_edge)) (inp.valQ.app edgeDelta1)

/-- Fiber value of `HornElimInput` at `hornSchemaIsoElements.hom x`. -/
@[expose] noncomputable def hornElimValOn {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) (x : hornSchema) : K.obj.obj (hornSchemaIsoElements.hom x) :=
  hornElimValOnOpt inp x (hornOrderIsoHornObj x) rfl

/-- Shared naturality step along a face inclusion `f : Δ_0 ⟶ Δ_1`. -/
theorem hornElim_edge_nat {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (f : simplexSchema 0 ⟶ simplexSchema 1)
    (lift1 : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance)
    (lift0 : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance)
    (hcomp : f ≫ lift1 = lift0)
    (v1 : Trm (substInstance lift1 K)) (v0 : Trm (substInstance lift0 K))
    (hface : substTrm f v1 ≫ eqToHom (by rw [← substInstance_comp, hcomp]) = v0)
    (hle1 : edgeDelta1 ≤ f v0Delta0)
    {e₁ e₀ : elementsSchema hornAsDelta2Instance}
    (he₁ : lift1 edgeDelta1 = e₁) (he₀ : lift0 v0Delta0 = e₀) (hle : e₁ ≤ e₀) :
    K.obj.map (homOfLE hle) (K.obj.map (eqToHom he₁) (v1.app edgeDelta1)) =
      K.obj.map (eqToHom he₀) (v0.app v0Delta0) := by
  let x1 : K.obj.obj (lift1 edgeDelta1) := v1.app edgeDelta1
  have h1 := rel_map_comp_eq K.obj (Subsingleton.elim (eqToHom he₁ ≫ homOfLE hle)
    (homOfLE (lift1.monotone hle1) ≫ eqToHom (congrArg (fun φ ↦ φ v0Delta0) hcomp) ≫
      eqToHom he₀)) x1
  have h2 : (substInstance lift1 K).obj.map (homOfLE hle1) x1 = v1.app (f v0Delta0) :=
    v1.naturality hle1
  have h3 : K.obj.map (eqToHom (congrArg (fun φ ↦ φ v0Delta0) hcomp)) (v1.app (f v0Delta0)) =
      v0.app v0Delta0 := by
    rw [← substTrm_comp_eqToHom_app hcomp v1 v0Delta0]
    exact congrArg (fun t : Trm (substInstance lift0 K) ↦ t.app v0Delta0) hface
  calc
    K.obj.map (homOfLE hle) (K.obj.map (eqToHom he₁) x1)
      = K.obj.map (homOfLE (lift1.monotone hle1) ≫ eqToHom (congrArg (fun φ ↦ φ v0Delta0) hcomp) ≫
          eqToHom he₀) x1 := h1
    _ = K.obj.map (eqToHom he₀) (K.obj.map (eqToHom (congrArg (fun φ ↦ φ v0Delta0) hcomp))
          ((substInstance lift1 K).obj.map (homOfLE hle1) x1)) := by
          rw [← rel_map_comp_eq K.obj rfl, ← rel_map_comp_eq K.obj rfl]; rfl
    _ = K.obj.map (eqToHom he₀) (v0.app v0Delta0) := by rw [h2, h3]

/-- Evaluation of `hornElimValOn` at `attrA`. -/
theorem hornElimValOn_attrA {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) :
    hornElimValOn inp attrA =
      K.obj.map (eqToHom (hornLiftA_apply v0Delta0)) (inp.valA.app v0Delta0) := rfl

/-- Evaluation of `hornElimValOn` at `attrB`. -/
theorem hornElimValOn_attrB {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) :
    hornElimValOn inp attrB =
      K.obj.map (eqToHom (hornLiftB_apply v0Delta0)) (inp.valB.app v0Delta0) := rfl

/-- Evaluation of `hornElimValOn` at `attrC`. -/
theorem hornElimValOn_attrC {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) :
    hornElimValOn inp attrC =
      K.obj.map (eqToHom (hornLiftC_apply v0Delta0)) (inp.valC.app v0Delta0) := rfl

/-- Evaluation of `hornElimValOn` at `relR`. -/
theorem hornElimValOn_relR {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) :
    hornElimValOn inp relR =
      K.obj.map (eqToHom hornLiftR_edge) (inp.valR.app edgeDelta1) := rfl

/-- Evaluation of `hornElimValOn` at `relQ`. -/
theorem hornElimValOn_relQ {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) :
    hornElimValOn inp relQ =
      K.obj.map (eqToHom hornLiftQ_edge) (inp.valQ.app edgeDelta1) := rfl

/-- `{0, 1} ≤ {0}` in `simplexSchema 1`. -/
theorem edgeDelta1_le_v0Delta1 : edgeDelta1 ≤ v0Delta1 :=
  (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1} ≤ {1}` in `simplexSchema 1`. -/
theorem edgeDelta1_le_v1Delta1 : edgeDelta1 ≤ v1Delta1 :=
  (simplexSchema_le_iff _ _).mpr (by decide)

/-- Naturality of `hornElimValOn` along `x₁ ≤ x₂` in `hornSchema`. -/
theorem hornElimValOn_nat {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) {x₁ x₂ : hornSchema} (h₁₂ : x₁ ≤ x₂) :
    K.obj.map (homOfLE (hornSchemaIsoElements.hom.monotone h₁₂)) (hornElimValOn inp x₁) =
      hornElimValOn inp x₂ := by
  rcases horn_cases x₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases horn_cases x₂ with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd (hornOrderIsoHornObj.monotone h₁₂) (by
        simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
          hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]
        decide)
    | (rw [Subsingleton.elim (homOfLE (hornSchemaIsoElements.hom.monotone h₁₂)) (𝟙 _)]
       exact ConcreteCategory.congr_hom (K.obj.map_id _) _)
    | (rw [hornElimValOn_relR, hornElimValOn_attrA]
       exact hornElim_edge_nat (faceMap 0 1) hornLiftR hornLiftA faceMap_01_comp_hornLiftR
         inp.valR inp.valA inp.faceRA (by rw [faceMap_01_v0]; exact edgeDelta1_le_v0Delta1)
         hornLiftR_edge (hornLiftA_apply v0Delta0) _)
    | (rw [hornElimValOn_relR, hornElimValOn_attrB]
       exact hornElim_edge_nat (faceMap 0 0) hornLiftR hornLiftB faceMap_00_comp_hornLiftR
         inp.valR inp.valB inp.faceRB (by rw [faceMap_00_v0]; exact edgeDelta1_le_v1Delta1)
         hornLiftR_edge (hornLiftB_apply v0Delta0) _)
    | (rw [hornElimValOn_relQ, hornElimValOn_attrB]
       exact hornElim_edge_nat (faceMap 0 1) hornLiftQ hornLiftB faceMap_01_comp_hornLiftQ
         inp.valQ inp.valB inp.faceQB (by rw [faceMap_01_v0]; exact edgeDelta1_le_v0Delta1)
         hornLiftQ_edge (hornLiftB_apply v0Delta0) _)
    | (rw [hornElimValOn_relQ, hornElimValOn_attrC]
       exact hornElim_edge_nat (faceMap 0 0) hornLiftQ hornLiftC faceMap_00_comp_hornLiftQ
         inp.valQ inp.valC inp.faceQC (by rw [faceMap_00_v0]; exact edgeDelta1_le_v1Delta1)
         hornLiftQ_edge (hornLiftC_apply v0Delta0) _)

/-- Eliminator `rec_S` (`S-elim`, line 1145): constructs a full tuple in `Trm K` from any
`HornElimInput K`. -/
@[expose] noncomputable def recHorn {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) : Trm K :=
  Trm.mk
    (fun e ↦ K.obj.map (eqToHom (DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e))
      (hornElimValOn inp (hornSchemaIsoElements.inv e)))
    fun {e₁ e₂} h ↦ by
      have hcomp := rel_map_comp_eq K.obj (Subsingleton.elim
        (eqToHom (DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e₁) ≫ homOfLE h)
        (homOfLE (hornSchemaIsoElements.hom.monotone (hornSchemaIsoElements.inv.monotone h)) ≫
          eqToHom (DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e₂)))
        (hornElimValOn inp (hornSchemaIsoElements.inv e₁))
      rw [hcomp, ← rel_map_comp_eq K.obj rfl,
        hornElimValOn_nat inp (hornSchemaIsoElements.inv.monotone h)]

/-- Inverse map of `recHorn` extracting `HornElimInput K` from `t : Trm K`. -/
@[expose] def recHornInv {K : RelCat (elementsSchema hornAsDelta2Instance)} (t : Trm K) :
    HornElimInput K where
  valA := substTrm hornLiftA t
  valB := substTrm hornLiftB t
  valC := substTrm hornLiftC t
  valR := substTrm hornLiftR t
  valQ := substTrm hornLiftQ t
  faceRA := Trm.ext fun s ↦ by
    rw [substTrm_comp_eqToHom_app faceMap_01_comp_hornLiftR]
    change K.obj.map (eqToHom _) (t.app ((faceMap 0 1 ≫ hornLiftR) s)) = t.app (hornLiftA s)
    have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂),
        K.obj.map (eqToHom he) (t.app e₁) = t.app e₂ := by
      rintro _ _ rfl; exact rel_map_eqToHom_self K.obj rfl _
    exact aux _
  faceRB := Trm.ext fun s ↦ by
    rw [substTrm_comp_eqToHom_app faceMap_00_comp_hornLiftR]
    change K.obj.map (eqToHom _) (t.app ((faceMap 0 0 ≫ hornLiftR) s)) = t.app (hornLiftB s)
    have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂),
        K.obj.map (eqToHom he) (t.app e₁) = t.app e₂ := by
      rintro _ _ rfl; exact rel_map_eqToHom_self K.obj rfl _
    exact aux _
  faceQB := Trm.ext fun s ↦ by
    rw [substTrm_comp_eqToHom_app faceMap_01_comp_hornLiftQ]
    change K.obj.map (eqToHom _) (t.app ((faceMap 0 1 ≫ hornLiftQ) s)) = t.app (hornLiftB s)
    have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂),
        K.obj.map (eqToHom he) (t.app e₁) = t.app e₂ := by
      rintro _ _ rfl; exact rel_map_eqToHom_self K.obj rfl _
    exact aux _
  faceQC := Trm.ext fun s ↦ by
    rw [substTrm_comp_eqToHom_app faceMap_00_comp_hornLiftQ]
    change K.obj.map (eqToHom _) (t.app ((faceMap 0 0 ≫ hornLiftQ) s)) = t.app (hornLiftC s)
    have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂),
        K.obj.map (eqToHom he) (t.app e₁) = t.app e₂ := by
      rintro _ _ rfl; exact rel_map_eqToHom_self K.obj rfl _
    exact aux _

private theorem recHorn_attr_eq {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) (x : hornSchema)
    (lift : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance)
    (hlift : lift v0Delta0 = hornSchemaIsoElements.hom x)
    {val0 : K.obj.obj (lift v0Delta0)}
    (hval : hornElimValOn inp x = K.obj.map (eqToHom hlift) val0) :
    (recHorn inp).app (lift v0Delta0) = val0 := by
  dsimp only [recHorn, Trm.app_mk]
  have h1 : hornSchemaIsoElements.inv (lift v0Delta0) = x := by
    rw [hlift]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x
  have aux : ∀ {x' : hornSchema} (hx : x' = x) (hm : hornSchemaIsoElements.hom x' = lift v0Delta0),
      K.obj.map (eqToHom hm) (hornElimValOn inp x') = val0 := by
    rintro _ rfl hm; rw [hval]
    exact (rel_map_comp_eq K.obj (Subsingleton.elim (eqToHom hlift ≫ eqToHom hm)
      (eqToHom rfl)) val0).trans (rel_map_eqToHom_self K.obj rfl val0)
  exact aux h1 (by rw [h1]; exact hlift.symm)

/-- Computation rule on `A`: `(recHorn inp)[A↑] = inp.valA`. -/
@[simp] theorem recHorn_comp_A {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) : substTrm hornLiftA (recHorn inp) = inp.valA := by
  refine Trm.ext fun s ↦ ?_
  rw [substTrm_app, simplex0_eq s]
  exact recHorn_attr_eq inp attrA hornLiftA (hornLiftA_apply v0Delta0) (hornElimValOn_attrA inp)

/-- Computation rule on `B`: `(recHorn inp)[B↑] = inp.valB`. -/
@[simp] theorem recHorn_comp_B {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) : substTrm hornLiftB (recHorn inp) = inp.valB := by
  refine Trm.ext fun s ↦ ?_
  rw [substTrm_app, simplex0_eq s]
  exact recHorn_attr_eq inp attrB hornLiftB (hornLiftB_apply v0Delta0) (hornElimValOn_attrB inp)

/-- Computation rule on `C`: `(recHorn inp)[C↑] = inp.valC`. -/
@[simp] theorem recHorn_comp_C {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) : substTrm hornLiftC (recHorn inp) = inp.valC := by
  refine Trm.ext fun s ↦ ?_
  rw [substTrm_app, simplex0_eq s]
  exact recHorn_attr_eq inp attrC hornLiftC (hornLiftC_apply v0Delta0) (hornElimValOn_attrC inp)

private theorem substHornLiftR_ext {K : RelCat (elementsSchema hornAsDelta2Instance)}
    {t₁ t₂ : Trm (substInstance hornLiftR K)}
    (h1 : substTrm (faceMap 0 1) t₁ = substTrm (faceMap 0 1) t₂)
    (h0 : substTrm (faceMap 0 0) t₁ = substTrm (faceMap 0 0) t₂) : t₁ = t₂ := by
  refine Trm.ext_on_attr fun s hs ↦ ?_
  rw [isAttr_simplexSchema_iff] at hs
  obtain ⟨i, hi⟩ := hs
  fin_cases i
  · have hs0 : s = v0Delta1 := Subtype.ext hi
    rw [hs0, ← faceMap_01_v0]
    exact congrArg (fun u : Trm (substInstance (faceMap 0 1) (substInstance hornLiftR K)) ↦
      u.app v0Delta0) h1
  · have hs1 : s = v1Delta1 := Subtype.ext hi
    rw [hs1, ← faceMap_00_v0]
    exact congrArg (fun u : Trm (substInstance (faceMap 0 0) (substInstance hornLiftR K)) ↦
      u.app v0Delta0) h0

private theorem substHornLiftQ_ext {K : RelCat (elementsSchema hornAsDelta2Instance)}
    {t₁ t₂ : Trm (substInstance hornLiftQ K)}
    (h1 : substTrm (faceMap 0 1) t₁ = substTrm (faceMap 0 1) t₂)
    (h0 : substTrm (faceMap 0 0) t₁ = substTrm (faceMap 0 0) t₂) : t₁ = t₂ := by
  refine Trm.ext_on_attr fun s hs ↦ ?_
  rw [isAttr_simplexSchema_iff] at hs
  obtain ⟨i, hi⟩ := hs
  fin_cases i
  · have hs0 : s = v0Delta1 := Subtype.ext hi
    rw [hs0, ← faceMap_01_v0]
    exact congrArg (fun u : Trm (substInstance (faceMap 0 1) (substInstance hornLiftQ K)) ↦
      u.app v0Delta0) h1
  · have hs1 : s = v1Delta1 := Subtype.ext hi
    rw [hs1, ← faceMap_00_v0]
    exact congrArg (fun u : Trm (substInstance (faceMap 0 0) (substInstance hornLiftQ K)) ↦
      u.app v0Delta0) h0

private theorem horn_subst_face_eq {K : RelCat (elementsSchema hornAsDelta2Instance)}
    {f : simplexSchema 0 ⟶ simplexSchema 1}
    {lift1 : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance}
    {lift0 : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance}
    (hcomp : f ≫ lift1 = lift0)
    {t : Trm K} {v0 : Trm (substInstance lift0 K)}
    (hsub : substTrm lift0 t = v0)
    {v1 : Trm (substInstance lift1 K)}
    (hface : substTrm f v1 ≫ eqToHom (by rw [← substInstance_comp, hcomp]) = v0) :
    substTrm f (substTrm lift1 t) = substTrm f v1 := by
  have h1 : substTrm f (substTrm lift1 t) ≫ eqToHom (by rw [← substInstance_comp, hcomp]) = v0 := by
    refine Trm.ext fun s ↦ ?_
    rw [substTrm_comp_eqToHom_app hcomp, ← hsub]
    change K.obj.map (eqToHom _) (t.app ((f ≫ lift1) s)) = t.app (lift0 s)
    have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂),
        K.obj.map (eqToHom he) (t.app e₁) = t.app e₂ := by
      rintro _ _ rfl; exact rel_map_eqToHom_self K.obj rfl _
    exact aux _
  exact (cancel_mono (eqToHom (by rw [← substInstance_comp, hcomp]))).mp (h1.trans hface.symm)

/-- Computation rule on `R`: `(recHorn inp)[R↑] = inp.valR`. -/
@[simp] theorem recHorn_comp_R {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) : substTrm hornLiftR (recHorn inp) = inp.valR :=
  substHornLiftR_ext
    (horn_subst_face_eq faceMap_01_comp_hornLiftR (recHorn_comp_A inp) inp.faceRA)
    (horn_subst_face_eq faceMap_00_comp_hornLiftR (recHorn_comp_B inp) inp.faceRB)

/-- Computation rule on `Q`: `(recHorn inp)[Q↑] = inp.valQ`. -/
@[simp] theorem recHorn_comp_Q {K : RelCat (elementsSchema hornAsDelta2Instance)}
    (inp : HornElimInput K) : substTrm hornLiftQ (recHorn inp) = inp.valQ :=
  substHornLiftQ_ext
    (horn_subst_face_eq faceMap_01_comp_hornLiftQ (recHorn_comp_B inp) inp.faceQB)
    (horn_subst_face_eq faceMap_00_comp_hornLiftQ (recHorn_comp_C inp) inp.faceQC)

private theorem horn_attr_elements_cases {e : elementsSchema hornAsDelta2Instance}
    (he : IsAttr (elementsSchema hornAsDelta2Instance) e) :
    e = hornLiftA v0Delta0 ∨ e = hornLiftB v0Delta0 ∨ e = hornLiftC v0Delta0 := by
  have hobj : hornSchemaIsoElements.inv e = attrA ∨ hornSchemaIsoElements.inv e = attrB ∨
      hornSchemaIsoElements.inv e = attrC := by
    rw [← isAttr_hornSchema_iff]
    exact hornSchemaIsoElements.inv.map_isAttr he
  rcases hobj with h | h | h
  · refine Or.inl ?_
    rw [hornLiftA_apply, ← h]; exact (DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e).symm
  · refine Or.inr (Or.inl ?_)
    rw [hornLiftB_apply, ← h]; exact (DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e).symm
  · refine Or.inr (Or.inr ?_)
    rw [hornLiftC_apply, ← h]; exact (DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e).symm

/-- Universal property of `S` (§3.8 Example 2, line 1148): `HornElimInput K ≃ Trm K`. -/
@[expose] noncomputable def recHornEquiv (K : RelCat (elementsSchema hornAsDelta2Instance)) :
    HornElimInput K ≃ Trm K where
  toFun := recHorn
  invFun := recHornInv
  left_inv inp := by
    ext <;> simp only [recHornInv, recHorn_comp_A, recHorn_comp_B, recHorn_comp_C,
      recHorn_comp_R, recHorn_comp_Q]
  right_inv t := by
    refine Trm.ext_on_attr fun e he ↦ ?_
    rcases horn_attr_elements_cases he with rfl | rfl | rfl
    · exact congrArg (fun u : Trm (substInstance hornLiftA K) ↦ u.app v0Delta0)
        (recHorn_comp_A (recHornInv t))
    · exact congrArg (fun u : Trm (substInstance hornLiftB K) ↦ u.app v0Delta0)
        (recHorn_comp_B (recHornInv t))
    · exact congrArg (fun u : Trm (substInstance hornLiftC K) ↦ u.app v0Delta0)
        (recHorn_comp_C (recHornInv t))

/-- Uniqueness principle for `recHorn` (§3.8 line 1148). -/
theorem recHorn_ext {K : RelCat (elementsSchema hornAsDelta2Instance)} {t₁ t₂ : Trm K}
    (hA : substTrm hornLiftA t₁ = substTrm hornLiftA t₂)
    (hB : substTrm hornLiftB t₁ = substTrm hornLiftB t₂)
    (hC : substTrm hornLiftC t₁ = substTrm hornLiftC t₂) : t₁ = t₂ := by
  refine Trm.ext_on_attr fun e he ↦ ?_
  rcases horn_attr_elements_cases he with rfl | rfl | rfl
  · exact congrArg (fun u : Trm (substInstance hornLiftA K) ↦ u.app v0Delta0) hA
  · exact congrArg (fun u : Trm (substInstance hornLiftB K) ↦ u.app v0Delta0) hB
  · exact congrArg (fun u : Trm (substInstance hornLiftC K) ↦ u.app v0Delta0) hC

/-! #### Example 3: Instance `I` introduction (§3.8, lines 1154–1185) -/

/-- Element of `(substInstance lift hornFibredInstance).obj.obj s` coerced from
`HornCarrier (hornOrderIsoHornObj x)`. -/
@[expose] noncomputable def hornFibredAtLift {Z : SimplicialSchema.{0}}
    {lift : Z ⟶ elementsSchema hornAsDelta2Instance} {s : Z} {x : hornSchema}
    (hs : lift s = hornSchemaIsoElements.hom x) (v : HornCarrier (hornOrderIsoHornObj x)) :
    ((substInstance lift hornFibredInstance).obj.obj s : Type) :=
  toFibred (by
    change hornSchemaIsoElements.inv (lift s) = x
    rw [hs]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x) v

/-- Constant attribute term in `Trm (substInstance lift hornFibredInstance)`. -/
@[expose]
noncomputable def mkHornAttrVal {lift : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance}
    {x : hornSchema} (hlift : ∀ s, lift s = hornSchemaIsoElements.hom x)
    (v : HornCarrier (hornOrderIsoHornObj x)) :
    Trm (substInstance lift hornFibredInstance) :=
  Trm.mk (fun s ↦ hornFibredAtLift (hlift s) v) fun {s₁ s₂} h ↦ by
    have hs : s₁ = s₂ := (simplex0_eq s₁).trans (simplex0_eq s₂).symm
    subst hs
    rw [Subsingleton.elim (homOfLE h) (𝟙 s₁)]
    exact ConcreteCategory.congr_hom ((substInstance lift hornFibredInstance).obj.map_id s₁) _

/-- Introduction term `a` of `I` in `I[(d_2 ∘ d_1).S][A↑]`. -/
@[expose] noncomputable def introValA : Trm (substInstance hornLiftA hornFibredInstance) :=
  mkHornAttrVal hornLiftA_apply (ValA.a : HornCarrier (hornOrderIsoHornObj attrA))
/-- Introduction term `a'` of `I` in `I[(d_2 ∘ d_1).S][A↑]`. -/
@[expose] noncomputable def introValA' : Trm (substInstance hornLiftA hornFibredInstance) :=
  mkHornAttrVal hornLiftA_apply (ValA.a' : HornCarrier (hornOrderIsoHornObj attrA))
/-- Introduction term `b` of `I` in `I[(d_2 ∘ d_0).S][B↑]`. -/
@[expose] noncomputable def introValB : Trm (substInstance hornLiftB hornFibredInstance) :=
  mkHornAttrVal hornLiftB_apply (ValB.b : HornCarrier (hornOrderIsoHornObj attrB))
/-- Introduction term `d` of `I` in `I[(d_2 ∘ d_0).S][B↑]`. -/
@[expose] noncomputable def introValD : Trm (substInstance hornLiftB hornFibredInstance) :=
  mkHornAttrVal hornLiftB_apply (ValB.d : HornCarrier (hornOrderIsoHornObj attrB))
/-- Introduction term `c` of `I` in `I[(d_0 ∘ d_0).S][C↑]`. -/
@[expose] noncomputable def introValC : Trm (substInstance hornLiftC hornFibredInstance) :=
  mkHornAttrVal hornLiftC_apply (ValC.c : HornCarrier (hornOrderIsoHornObj attrC))
/-- Introduction term `e` of `I` in `I[(d_0 ∘ d_0).S][C↑]`. -/
@[expose] noncomputable def introValE : Trm (substInstance hornLiftC hornFibredInstance) :=
  mkHornAttrVal hornLiftC_apply (ValC.e : HornCarrier (hornOrderIsoHornObj attrC))

/-- Value of row `r : RowR` over `s : simplexSchema 1` along `hornLiftR`. -/
@[expose] noncomputable def hornRelRVal (r : RowR) (s : simplexSchema 1) :
    ((substInstance hornLiftR hornFibredInstance).obj.obj s : Type) :=
  let _ := decidableEqSimplex1 s v0Delta1
  let _ := decidableEqSimplex1 s v1Delta1
  if h0 : s = v0Delta1 then
    hornFibredAtLift (h0 ▸ hornLiftR_v0)
      (show HornCarrier (hornOrderIsoHornObj attrA) from rowRToA r)
  else if h1 : s = v1Delta1 then
    hornFibredAtLift (h1 ▸ hornLiftR_v1)
      (show HornCarrier (hornOrderIsoHornObj attrB) from rowRToB r)
  else
    hornFibredAtLift ((delta01_face_cases s).resolve_left h0 |>.resolve_left h1 ▸ hornLiftR_edge)
      (show HornCarrier (hornOrderIsoHornObj relR) from r)

/-- Value of row `q : RowQ` over `s : simplexSchema 1` along `hornLiftQ`. -/
@[expose] noncomputable def hornRelQVal (q : RowQ) (s : simplexSchema 1) :
    ((substInstance hornLiftQ hornFibredInstance).obj.obj s : Type) :=
  let _ := decidableEqSimplex1 s v0Delta1
  let _ := decidableEqSimplex1 s v1Delta1
  if h0 : s = v0Delta1 then
    hornFibredAtLift (h0 ▸ hornLiftQ_v0)
      (show HornCarrier (hornOrderIsoHornObj attrB) from rowQToB q)
  else if h1 : s = v1Delta1 then
    hornFibredAtLift (h1 ▸ hornLiftQ_v1)
      (show HornCarrier (hornOrderIsoHornObj attrC) from rowQToC q)
  else
    hornFibredAtLift ((delta01_face_cases s).resolve_left h0 |>.resolve_left h1 ▸ hornLiftQ_edge)
      (show HornCarrier (hornOrderIsoHornObj relQ) from q)

/-- Evaluation of `hornRelRVal r` at `{0}`. -/
theorem hornRelRVal_v0 (r : RowR) :
    hornRelRVal r v0Delta1 =
      hornFibredAtLift hornLiftR_v0
        (show HornCarrier (hornOrderIsoHornObj attrA) from rowRToA r) := by
  dsimp only [hornRelRVal]; rw [dite_eq_left rfl]
/-- Evaluation of `hornRelRVal r` at `{1}`. -/
theorem hornRelRVal_v1 (r : RowR) :
    hornRelRVal r v1Delta1 =
      hornFibredAtLift hornLiftR_v1
        (show HornCarrier (hornOrderIsoHornObj attrB) from rowRToB r) := by
  dsimp only [hornRelRVal]
  have hne : v1Delta1 ≠ v0Delta1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  rw [dite_eq_right hne, dite_eq_left rfl]
/-- Evaluation of `hornRelRVal r` at `{0, 1}`. -/
theorem hornRelRVal_edge (r : RowR) :
    hornRelRVal r edgeDelta1 =
      hornFibredAtLift hornLiftR_edge (show HornCarrier (hornOrderIsoHornObj relR) from r) := by
  dsimp only [hornRelRVal]
  have hne0 : edgeDelta1 ≠ v0Delta1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have hne1 : edgeDelta1 ≠ v1Delta1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  rw [dite_eq_right hne0, dite_eq_right hne1]

/-- Evaluation of `hornRelQVal q` at `{0}`. -/
theorem hornRelQVal_v0 (q : RowQ) :
    hornRelQVal q v0Delta1 =
      hornFibredAtLift hornLiftQ_v0
        (show HornCarrier (hornOrderIsoHornObj attrB) from rowQToB q) := by
  dsimp only [hornRelQVal]; rw [dite_eq_left rfl]
/-- Evaluation of `hornRelQVal q` at `{1}`. -/
theorem hornRelQVal_v1 (q : RowQ) :
    hornRelQVal q v1Delta1 =
      hornFibredAtLift hornLiftQ_v1
        (show HornCarrier (hornOrderIsoHornObj attrC) from rowQToC q) := by
  dsimp only [hornRelQVal]
  have hne : v1Delta1 ≠ v0Delta1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  rw [dite_eq_right hne, dite_eq_left rfl]
/-- Evaluation of `hornRelQVal q` at `{0, 1}`. -/
theorem hornRelQVal_edge (q : RowQ) :
    hornRelQVal q edgeDelta1 =
      hornFibredAtLift hornLiftQ_edge (show HornCarrier (hornOrderIsoHornObj relQ) from q) := by
  dsimp only [hornRelQVal]
  have hne0 : edgeDelta1 ≠ v0Delta1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have hne1 : edgeDelta1 ≠ v1Delta1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  rw [dite_eq_right hne0, dite_eq_right hne1]

/-- Identity map action on `substInstance lift hornFibredInstance` over `simplexSchema 1`. -/
theorem subst_hornFibred_id_map
    {lift : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance}
    (s : simplexSchema 1) (h : s ≤ s) (v : (substInstance lift hornFibredInstance).obj.obj s) :
    (substInstance lift hornFibredInstance).obj.map (homOfLE h) v = v := by
  rw [Subsingleton.elim (homOfLE h) (𝟙 s)]
  exact ConcreteCategory.congr_hom ((substInstance lift hornFibredInstance).obj.map_id s) v

private theorem hornFibred_lift_map_aux {e₁ e₂ : elementsSchema hornAsDelta2Instance}
    (he : e₁ ≤ e₂) {x₁ x₂ : hornSchema} (hx : x₁ ≤ x₂)
    (v₁ : HornCarrier (hornOrderIsoHornObj x₁)) (v₂ : HornCarrier (hornOrderIsoHornObj x₂))
    (hinv₁ : hornSchemaIsoElements.inv e₁ = x₁) (hinv₂ : hornSchemaIsoElements.inv e₂ = x₂)
    (hmap : hornMap (hornOrderIsoHornObj.monotone hx) v₁ = v₂) :
    hornFibredInstance.obj.map (homOfLE he) (toFibred hinv₁ v₁) = toFibred hinv₂ v₂ := by
  subst hinv₁ hinv₂
  apply fromFibred_inj rfl
  rw [fromFibred_map he rfl rfl, fromFibred_toFibred, fromFibred_toFibred]
  exact hmap

private theorem hornFibred_lift_map
    {lift : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance}
    {s₁ s₂ : simplexSchema 1} (h : s₁ ≤ s₂) {x₁ x₂ : hornSchema} (hx : x₁ ≤ x₂)
    (hs₁ : lift s₁ = hornSchemaIsoElements.hom x₁)
    (hs₂ : lift s₂ = hornSchemaIsoElements.hom x₂)
    (v₁ : HornCarrier (hornOrderIsoHornObj x₁))
    (v₂ : HornCarrier (hornOrderIsoHornObj x₂))
    (hmap : hornMap (hornOrderIsoHornObj.monotone hx) v₁ = v₂) :
    (substInstance lift hornFibredInstance).obj.map (homOfLE h) (hornFibredAtLift hs₁ v₁) =
      hornFibredAtLift hs₂ v₂ := by
  have hinv₁ : hornSchemaIsoElements.inv (lift s₁) = x₁ := by
    rw [hs₁]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x₁
  have hinv₂ : hornSchemaIsoElements.inv (lift s₂) = x₂ := by
    rw [hs₂]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x₂
  change hornFibredInstance.obj.map (lift.toFunctor.map (homOfLE h)) (toFibred hinv₁ v₁) =
    toFibred hinv₂ v₂
  rw [Subsingleton.elim (lift.toFunctor.map (homOfLE h)) (homOfLE (lift.monotone h))]
  exact hornFibred_lift_map_aux (lift.monotone h) hx v₁ v₂ hinv₁ hinv₂ hmap

/-- Construct a `Trm (substInstance hornLiftR hornFibredInstance)` from `r : RowR`. -/
@[expose]
noncomputable def mkHornRelR (r : RowR) : Trm (substInstance hornLiftR hornFibredInstance) :=
  Trm.mk (hornRelRVal r) fun {s₁ s₂} h ↦ by
    rcases delta01_face_cases s₁ with rfl | rfl | rfl <;>
      rcases delta01_face_cases s₂ with rfl | rfl | rfl
    · exact subst_hornFibred_id_map _ h _
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · exact subst_hornFibred_id_map _ h _
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · rw [hornRelRVal_edge, hornRelRVal_v0]
      exact hornFibred_lift_map h relR_le_attrA hornLiftR_edge hornLiftR_v0 r (rowRToA r)
        (by cases r <;> rfl)
    · rw [hornRelRVal_edge, hornRelRVal_v1]
      exact hornFibred_lift_map h relR_le_attrB hornLiftR_edge hornLiftR_v1 r (rowRToB r)
        (by cases r <;> rfl)
    · exact subst_hornFibred_id_map _ h _

/-- Construct a `Trm (substInstance hornLiftQ hornFibredInstance)` from `q : RowQ`. -/
@[expose]
noncomputable def mkHornRelQ (q : RowQ) : Trm (substInstance hornLiftQ hornFibredInstance) :=
  Trm.mk (hornRelQVal q) fun {s₁ s₂} h ↦ by
    rcases delta01_face_cases s₁ with rfl | rfl | rfl <;>
      rcases delta01_face_cases s₂ with rfl | rfl | rfl
    · exact subst_hornFibred_id_map _ h _
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · exact subst_hornFibred_id_map _ h _
    · exact absurd ((simplexSchema_le_iff _ _).mp h) (by decide)
    · rw [hornRelQVal_edge, hornRelQVal_v0]
      exact hornFibred_lift_map h relQ_le_attrB hornLiftQ_edge hornLiftQ_v0 q (rowQToB q)
        (by cases q <;> rfl)
    · rw [hornRelQVal_edge, hornRelQVal_v1]
      exact hornFibred_lift_map h relQ_le_attrC hornLiftQ_edge hornLiftQ_v1 q (rowQToC q)
        (by cases q <;> rfl)
    · exact subst_hornFibred_id_map _ h _

/-- Introduction term `r_0` of `I` in `I[d_2.S][R↑]`. -/
@[expose] noncomputable def introRowR0 : Trm (substInstance hornLiftR hornFibredInstance) :=
  mkHornRelR RowR.r1
/-- Introduction term `r_1` of `I` in `I[d_2.S][R↑]`. -/
@[expose] noncomputable def introRowR1 : Trm (substInstance hornLiftR hornFibredInstance) :=
  mkHornRelR RowR.r2
/-- Introduction term `q_0` of `I` in `I[d_0.S][Q↑]`. -/
@[expose] noncomputable def introRowQ0 : Trm (substInstance hornLiftQ hornFibredInstance) :=
  mkHornRelQ RowQ.q1
/-- Introduction term `q_1` of `I` in `I[d_0.S][Q↑]`. -/
@[expose] noncomputable def introRowQ1 : Trm (substInstance hornLiftQ hornFibredInstance) :=
  mkHornRelQ RowQ.q2

private theorem horn_row_face_attr {f : simplexSchema 0 ⟶ simplexSchema 1}
    {lift1 : simplexSchema 1 ⟶ elementsSchema hornAsDelta2Instance}
    {lift0 : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance}
    (hcomp : f ≫ lift1 = lift0) (t1 : Trm (substInstance lift1 hornFibredInstance))
    (t0 : Trm (substInstance lift0 hornFibredInstance))
    (hmatch : HEq (t1.app (f v0Delta0)) (t0.app v0Delta0)) :
    substTrm f t1 ≫ eqToHom (by rw [← substInstance_comp, hcomp]) = t0 := by
  refine Trm.ext fun s ↦ ?_
  rw [simplex0_eq s, substTrm_comp_eqToHom_app hcomp]
  have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂)
      {u₁ : hornFibredInstance.obj.obj e₁} {u₂ : hornFibredInstance.obj.obj e₂}
      (hu : HEq u₁ u₂), hornFibredInstance.obj.map (eqToHom he) u₁ = u₂ := by
    rintro _ _ rfl _ _ rfl; exact rel_map_eqToHom_self hornFibredInstance.obj rfl _
  exact aux _ hmatch

private theorem hornFibredAtLift_heq {Z₁ Z₂ : SimplicialSchema.{0}}
    {lift₁ : Z₁ ⟶ elementsSchema hornAsDelta2Instance}
    {lift₂ : Z₂ ⟶ elementsSchema hornAsDelta2Instance}
    {s₁ : Z₁} {s₂ : Z₂} {x : hornSchema}
    (hs₁ : lift₁ s₁ = hornSchemaIsoElements.hom x)
    (hs₂ : lift₂ s₂ = hornSchemaIsoElements.hom x)
    {v₁ v₂ : HornCarrier (hornOrderIsoHornObj x)} (hv : v₁ = v₂) :
    HEq (hornFibredAtLift hs₁ v₁) (hornFibredAtLift hs₂ v₂) := by
  subst hv; dsimp only [hornFibredAtLift]
  have aux : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance} (he : e₁ = e₂)
      (h₁ : hornSchemaIsoElements.inv e₁ = x) (h₂ : hornSchemaIsoElements.inv e₂ = x),
      HEq (toFibred h₁ v₁) (toFibred h₂ v₁) := by
    rintro _ _ rfl h₁ h₂
    have h₁₂ : h₁ = h₂ := Subsingleton.elim _ _
    subst h₁₂; rfl
  exact aux (hs₁.trans hs₂.symm)
    (by rw [hs₁]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)
    (by rw [hs₂]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)

/-- Boundary equation `r_0[d_1] ≡ a` (§3.8 Example 3, line 1160). -/
theorem introRow_r0_face1 : substTrm (faceMap 0 1) introRowR0 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftR]) = introValA :=
  horn_row_face_attr faceMap_01_comp_hornLiftR introRowR0 introValA (by
    dsimp [introRowR0, mkHornRelR, introValA, mkHornAttrVal]
    rw [faceMap_01_v0, hornRelRVal_v0]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `r_0[d_0] ≡ b` (§3.8 Example 3, line 1161). -/
theorem introRow_r0_face0 : substTrm (faceMap 0 0) introRowR0 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftR]) = introValB :=
  horn_row_face_attr faceMap_00_comp_hornLiftR introRowR0 introValB (by
    dsimp [introRowR0, mkHornRelR, introValB, mkHornAttrVal]
    rw [faceMap_00_v0, hornRelRVal_v1]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `r_1[d_1] ≡ a'` (§3.8 Example 3, line 1162). -/
theorem introRow_r1_face1 : substTrm (faceMap 0 1) introRowR1 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftR]) = introValA' :=
  horn_row_face_attr faceMap_01_comp_hornLiftR introRowR1 introValA' (by
    dsimp [introRowR1, mkHornRelR, introValA', mkHornAttrVal]
    rw [faceMap_01_v0, hornRelRVal_v0]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `r_1[d_0] ≡ b` (§3.8 Example 3, line 1163). -/
theorem introRow_r1_face0 : substTrm (faceMap 0 0) introRowR1 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftR]) = introValB :=
  horn_row_face_attr faceMap_00_comp_hornLiftR introRowR1 introValB (by
    dsimp [introRowR1, mkHornRelR, introValB, mkHornAttrVal]
    rw [faceMap_00_v0, hornRelRVal_v1]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `q_0[d_1] ≡ b` (§3.8 Example 3, line 1164). -/
theorem introRow_q0_face1 : substTrm (faceMap 0 1) introRowQ0 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftQ]) = introValB :=
  horn_row_face_attr faceMap_01_comp_hornLiftQ introRowQ0 introValB (by
    dsimp [introRowQ0, mkHornRelQ, introValB, mkHornAttrVal]
    rw [faceMap_01_v0, hornRelQVal_v0]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `q_0[d_0] ≡ c` (§3.8 Example 3, line 1165). -/
theorem introRow_q0_face0 : substTrm (faceMap 0 0) introRowQ0 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftQ]) = introValC :=
  horn_row_face_attr faceMap_00_comp_hornLiftQ introRowQ0 introValC (by
    dsimp [introRowQ0, mkHornRelQ, introValC, mkHornAttrVal]
    rw [faceMap_00_v0, hornRelQVal_v1]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `q_1[d_1] ≡ d` (§3.8 Example 3, line 1166). -/
theorem introRow_q1_face1 : substTrm (faceMap 0 1) introRowQ1 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftQ]) = introValD :=
  horn_row_face_attr faceMap_01_comp_hornLiftQ introRowQ1 introValD (by
    dsimp [introRowQ1, mkHornRelQ, introValD, mkHornAttrVal]
    rw [faceMap_01_v0, hornRelQVal_v0]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Boundary equation `q_1[d_0] ≡ e` (§3.8 Example 3, line 1167). -/
theorem introRow_q1_face0 : substTrm (faceMap 0 0) introRowQ1 ≫
    eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftQ]) = introValE :=
  horn_row_face_attr faceMap_00_comp_hornLiftQ introRowQ1 introValE (by
    dsimp [introRowQ1, mkHornRelQ, introValE, mkHornAttrVal]
    rw [faceMap_00_v0, hornRelQVal_v1]
    exact hornFibredAtLift_heq _ _ rfl)

/-- Compressed join equation `r_0[d_0] ≡ r_1[d_0]` (line 1178). -/
theorem introRow_r0_face0_eq_r1_face0 :
    substTrm (faceMap 0 0) introRowR0 = substTrm (faceMap 0 0) introRowR1 :=
  (cancel_mono (eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftR]))).mp
    (introRow_r0_face0.trans introRow_r1_face0.symm)

/-- Compressed join equation `q_0[d_1] ≡ r_0[d_0]` (line 1179). -/
theorem introRow_q0_face1_eq_r0_face0 :
    substTrm (faceMap 0 1) introRowQ0 ≫
        eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftQ,
          ← faceMap_00_comp_hornLiftR, substInstance_comp]) =
      substTrm (faceMap 0 0) introRowR0 := by
  refine (cancel_mono (eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftR]))).mp ?_
  have hassoc : (substTrm (faceMap 0 1) introRowQ0 ≫
      (eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftQ,
        ← faceMap_00_comp_hornLiftR, substInstance_comp]) :
      substInstance (faceMap 0 1) (substInstance hornLiftQ hornFibredInstance) ⟶
        substInstance (faceMap 0 0) (substInstance hornLiftR hornFibredInstance))) ≫
      eqToHom (by rw [← substInstance_comp, faceMap_00_comp_hornLiftR]) =
      substTrm (faceMap 0 1) introRowQ0 ≫
        eqToHom (by rw [← substInstance_comp, faceMap_01_comp_hornLiftQ]) := by
    have hcomp : ∀ {A B C D : RelCat (simplexSchema 0)} (f : A ⟶ B) (h1 : B = C) (h2 : C = D)
        (h3 : B = D), (f ≫ eqToHom h1) ≫ eqToHom h2 = f ≫ eqToHom h3 := by
      rintro A B _ _ f rfl rfl h3; simp only [eqToHom_refl, Category.comp_id]
    exact hcomp _ _ _ _
  exact hassoc.trans (introRow_q0_face1.trans introRow_r0_face0.symm)

/-! #### Example 4: Type-theoretic queries (§3.8, lines 1189–1208) -/

/-- First query input `(a, b, c, r_0, q_0)` (§3.8 Example 4). -/
@[expose] noncomputable def queryInput1 : HornElimInput hornFibredInstance where
  valA := introValA
  valB := introValB
  valC := introValC
  valR := introRowR0
  valQ := introRowQ0
  faceRA := introRow_r0_face1
  faceRB := introRow_r0_face0
  faceQB := introRow_q0_face1
  faceQC := introRow_q0_face0

/-- Second query input `(a', b, c, r_1, q_0)` (§3.8 Example 4). -/
@[expose] noncomputable def queryInput2 : HornElimInput hornFibredInstance where
  valA := introValA'
  valB := introValB
  valC := introValC
  valR := introRowR1
  valQ := introRowQ0
  faceRA := introRow_r1_face1
  faceRB := introRow_r1_face0
  faceQB := introRow_q0_face1
  faceQC := introRow_q0_face0

/-- **Example 5** (`database-model.tex`, Section 3.8, lines 1189–1208):
first query result `λ (rec_S a b c r_0 q_0)` representing `⟨a, b, c⟩`. -/
@[expose] noncomputable def queryResult1 : Trm naturalJoinInstance := lambdaPi (recHorn queryInput1)
/-- Second query result `λ (rec_S a' b c r_1 q_0)` representing `⟨a', b, c⟩`. -/
@[expose] noncomputable def queryResult2 : Trm naturalJoinInstance := lambdaPi (recHorn queryInput2)

/-- The two query results `queryResult1` and `queryResult2` are distinct. -/
theorem queryResult1_ne_queryResult2 : queryResult1 ≠ queryResult2 := by
  intro h
  have happ : appPi queryResult1 = appPi queryResult2 := congrArg appPi h
  rw [queryResult1, queryResult2, appPi_lambdaPi, appPi_lambdaPi] at happ
  have hA := congrArg (substTrm hornLiftA) happ
  rw [recHorn_comp_A, recHorn_comp_A] at hA
  have h1 : hornSchemaIsoElements.inv (hornLiftA v0Delta0) = attrA := by
    rw [hornLiftA_apply]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id attrA
  have hval := congrArg (fun u : Trm (substInstance hornLiftA hornFibredInstance) ↦
    fromFibred h1 (u.app v0Delta0)) hA
  have ha1 : queryInput1.valA.app v0Delta0 =
      toFibred h1 (ValA.a : HornCarrier (hornOrderIsoHornObj attrA)) := rfl
  have ha2 : queryInput2.valA.app v0Delta0 =
      toFibred h1 (ValA.a' : HornCarrier (hornOrderIsoHornObj attrA)) := rfl
  have hval' : fromFibred h1 (toFibred h1 (ValA.a : HornCarrier (hornOrderIsoHornObj attrA))) =
      fromFibred h1 (toFibred h1 (ValA.a' : HornCarrier (hornOrderIsoHornObj attrA))) := by
    rw [← ha1, ← ha2]; exact hval
  have heq : (ValA.a : HornCarrier (hornOrderIsoHornObj attrA)) = ValA.a' :=
    (fromFibred_toFibred h1 h1 _).symm.trans (hval'.trans (fromFibred_toFibred h1 h1 _))
  cases heq

private theorem subst_attr_eq_of_uH {u : Trm hornFibredInstance}
    {lift : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance} {x : hornSchema}
    (hlift : ∀ s, lift s = hornSchemaIsoElements.hom x)
    (val : Trm (substInstance lift hornFibredInstance))
    (hu : Trm.app (substTrm hornSchemaIsoElements.hom u ≫ substHornFibredIso.hom) x =
      fromFibred (by
          change hornSchemaIsoElements.inv (lift v0Delta0) = x
          rw [hlift v0Delta0]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)
        (val.app v0Delta0))
    (hconst : ∀ s, val.app s = cast (by
        change (hornFibredInstance.obj.obj (lift v0Delta0) : Type) =
          (hornFibredInstance.obj.obj (lift s) : Type)
        rw [hlift s, hlift v0Delta0]) (val.app v0Delta0)) :
    substTrm lift u = val := by
  refine Trm.ext fun s ↦ ?_
  rw [substTrm_app]
  have hu0 : substHornFibredIso.hom.hom.app x (u.app (hornSchemaIsoElements.hom x)) =
      fromFibred (by
          change hornSchemaIsoElements.inv (lift v0Delta0) = x
          rw [hlift v0Delta0]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)
        (val.app v0Delta0) := hu
  rw [substHornFibredIso_app_val] at hu0
  have hu' : fromFibred (DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)
      (u.app (hornSchemaIsoElements.hom x)) =
      fromFibred (by
          change hornSchemaIsoElements.inv (lift v0Delta0) = x
          rw [hlift v0Delta0]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)
        (val.app v0Delta0) := hu0
  have aux : ∀ {e : elementsSchema hornAsDelta2Instance} (he : e = hornSchemaIsoElements.hom x)
      (h1 : hornSchemaIsoElements.inv e = x)
      (h2 : hornSchemaIsoElements.inv (hornSchemaIsoElements.hom x) = x)
      (a : hornFibredInstance.obj.obj (hornSchemaIsoElements.hom x))
      (b : hornFibredInstance.obj.obj e),
      fromFibred h2 a = fromFibred h1 b →
      a = cast (congrArg (fun w ↦ (hornFibredInstance.obj.obj w : Type)) he) b := by
    rintro _ rfl h1 h2 a b h
    exact fromFibred_inj h2 h
  have hu'' := aux (hlift v0Delta0) _ _ _ _ hu'
  have hs := hlift s
  have hv := hconst s
  have aux2 : ∀ {e₁ e₂ : elementsSchema hornAsDelta2Instance}
      (he₁ : e₁ = hornSchemaIsoElements.hom x)
      (he₂ : e₂ = hornSchemaIsoElements.hom x) (a₁ : hornFibredInstance.obj.obj e₁)
      (a₂ : hornFibredInstance.obj.obj e₂)
      (ha : u.app (hornSchemaIsoElements.hom x) =
        cast (congrArg (fun w ↦ (hornFibredInstance.obj.obj w : Type)) he₂) a₂)
      (hb : a₁ = cast (congrArg (fun w ↦ (hornFibredInstance.obj.obj w : Type))
        (he₂.trans he₁.symm)) a₂),
      u.app e₁ = a₁ := by
    rintro _ _ rfl rfl a₁ a₂ ha rfl; exact ha
  exact aux2 hs (hlift v0Delta0) _ _ hu'' hv

private theorem mkHornAttrVal_const {lift : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance}
    {x : hornSchema} (hlift : ∀ s, lift s = hornSchemaIsoElements.hom x)
    (v : HornCarrier (hornOrderIsoHornObj x)) (s : simplexSchema 0) :
    (mkHornAttrVal hlift v).app s =
      cast (by
        change (hornFibredInstance.obj.obj (lift v0Delta0) : Type) =
          (hornFibredInstance.obj.obj (lift s) : Type)
        rw [hlift s, hlift v0Delta0]) ((mkHornAttrVal hlift v).app v0Delta0) := by
  have hs : s = v0Delta0 := simplex0_eq s
  subst hs; rfl

/-- Exhaustive classification: every element of `Trm naturalJoinInstance` is either
`queryResult1` or `queryResult2`. -/
theorem queryResult_exhaustive (t : Trm naturalJoinInstance) :
    t = queryResult1 ∨ t = queryResult2 := by
  let u : Trm hornFibredInstance := appPi t
  have ht : t = lambdaPi u := by
    have h1 : appXi (lambdaXi u) = appXi (t ≫ (piProdIsoXiProd _ _).hom) := appXi_lambdaXi u
    have h2 : lambdaXi u = t ≫ (piProdIsoXiProd _ _).hom := by
      refine Trm.ext fun s ↦ xiProd_ext fun y hsy a ↦ ?_
      have h3 := congrArg (fun w : Trm hornFibredInstance ↦ w.app (SchemaElem.mk' y a)) h1
      change xiProdVal ((lambdaXi u).app y) ⟨y, le_rfl⟩ a =
        xiProdVal (Trm.app (t ≫ (piProdIsoXiProd _ _).hom) y) ⟨y, le_rfl⟩ a at h3
      have h4 := congrArg
        (fun c : XiElem hornAsDelta2Instance hornFibredInstance y ↦ c.1 ⟨y, le_rfl⟩ a)
        (Trm.naturality (t ≫ (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance).hom) hsy)
      change xiProdVal ((xiProd hornAsDelta2Instance hornFibredInstance).obj.map (homOfLE hsy)
        (Trm.app (t ≫ (piProdIsoXiProd _ _).hom) s)) ⟨y, le_rfl⟩ a =
        xiProdVal (Trm.app (t ≫ (piProdIsoXiProd _ _).hom) y) ⟨y, le_rfl⟩ a at h4
      rw [xiProd_obj_map_apply] at h4
      change xiProdVal ((lambdaXi u).app s) ⟨y, hsy⟩ a =
        xiProdVal (Trm.app (t ≫ (piProdIsoXiProd _ _).hom) s) ⟨y, hsy⟩ a
      rw [lambdaXi_app_apply]
      exact (h3.trans h4.symm)
    have h3 : (lambdaPi u : Trm naturalJoinInstance) ≫ (piProdIsoXiProd _ _).hom =
        t ≫ (piProdIsoXiProd _ _).hom := by
      have hassoc : ((lambdaXi u : Trm (xiProd hornAsDelta2Instance hornFibredInstance)) ≫
          (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance).inv : Trm naturalJoinInstance) ≫
          (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance).hom =
          lambdaXi u ≫ (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance).inv ≫
          (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance).hom := Category.assoc _ _ _
      change ((lambdaXi u : Trm (xiProd hornAsDelta2Instance hornFibredInstance)) ≫
        (piProdIsoXiProd _ _).inv : Trm naturalJoinInstance) ≫ (piProdIsoXiProd _ _).hom = _
      rw [hassoc, Iso.inv_hom_id]
      exact (Category.comp_id (lambdaXi u)).trans h2
    exact ((cancel_mono (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance).hom).mp h3).symm
  let uH : Trm hornInstance := substTrm hornSchemaIsoElements.hom u ≫ substHornFibredIso.hom
  have aux_intro : ∀ {lift : simplexSchema 0 ⟶ elementsSchema hornAsDelta2Instance}
      {x : hornSchema} (hlift : ∀ s, lift s = hornSchemaIsoElements.hom x)
      (v : HornCarrier (hornOrderIsoHornObj x)),
      fromFibred (by
          change hornSchemaIsoElements.inv (lift v0Delta0) = x
          rw [hlift v0Delta0]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)
        ((mkHornAttrVal hlift v).app v0Delta0) = v := by
    intro lift x hlift v
    change fromFibred _ (toFibred (by
      change hornSchemaIsoElements.inv (lift v0Delta0) = x
      rw [hlift v0Delta0]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x) v) = v
    rw [fromFibred_toFibred]
    rfl
  rcases hornInstance_trm_eq_iff uH with hu1 | hu2
  · refine Or.inl (ht.trans (congrArg lambdaPi (recHorn_ext ?_ ?_ ?_)))
    · rw [recHorn_comp_A]
      refine subst_attr_eq_of_uH hornLiftA_apply introValA ?_
        (mkHornAttrVal_const hornLiftA_apply _)
      exact (congrArg (fun w : Trm hornInstance ↦ w.app attrA) hu1).trans
        (hornFullTuple1_attrA.trans (aux_intro hornLiftA_apply ValA.a).symm)
    · rw [recHorn_comp_B]
      refine subst_attr_eq_of_uH hornLiftB_apply introValB ?_
        (mkHornAttrVal_const hornLiftB_apply _)
      exact (congrArg (fun w : Trm hornInstance ↦ w.app attrB) hu1).trans
        (hornFullTuple1_attrB.trans (aux_intro hornLiftB_apply ValB.b).symm)
    · rw [recHorn_comp_C]
      refine subst_attr_eq_of_uH hornLiftC_apply introValC ?_
        (mkHornAttrVal_const hornLiftC_apply _)
      exact (congrArg (fun w : Trm hornInstance ↦ w.app attrC) hu1).trans
        (hornFullTuple1_attrC.trans (aux_intro hornLiftC_apply ValC.c).symm)
  · refine Or.inr (ht.trans (congrArg lambdaPi (recHorn_ext ?_ ?_ ?_)))
    · rw [recHorn_comp_A]
      refine subst_attr_eq_of_uH hornLiftA_apply introValA' ?_
        (mkHornAttrVal_const hornLiftA_apply _)
      exact (congrArg (fun w : Trm hornInstance ↦ w.app attrA) hu2).trans
        (hornFullTuple2_attrA.trans (aux_intro hornLiftA_apply ValA.a').symm)
    · rw [recHorn_comp_B]
      refine subst_attr_eq_of_uH hornLiftB_apply introValB ?_
        (mkHornAttrVal_const hornLiftB_apply _)
      exact (congrArg (fun w : Trm hornInstance ↦ w.app attrB) hu2).trans
        (hornFullTuple2_attrB.trans (aux_intro hornLiftB_apply ValB.b).symm)
    · rw [recHorn_comp_C]
      refine subst_attr_eq_of_uH hornLiftC_apply introValC ?_
        (mkHornAttrVal_const hornLiftC_apply _)
      exact (congrArg (fun w : Trm hornInstance ↦ w.app attrC) hu2).trans
        (hornFullTuple2_attrC.trans (aux_intro hornLiftC_apply ValC.c).symm)

/-- `naturalJoinInstance` (`Π_S I`) has precisely `2` full tuples (`queryResult1` and
`queryResult2`). -/
theorem ncard_trm_naturalJoin : Nat.card (Trm naturalJoinInstance) = 2 := by
  have heq : Trm naturalJoinInstance ≃ Bool :=
    { toFun := fun t ↦ by classical exact decide (t = queryResult1)
      invFun := fun b ↦ if b then queryResult1 else queryResult2
      left_inv := fun t ↦ by
        classical
        rcases queryResult_exhaustive t with rfl | rfl
        · simp only [decide_true, ↓reduceIte]
        · simp only [queryResult1_ne_queryResult2.symm, decide_false, Bool.false_eq_true,
            ↓reduceIte]
      right_inv := fun b ↦ by
        classical
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, queryResult1_ne_queryResult2.symm,
            decide_false]
        · simp only [↓reduceIte, decide_true] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

end Papers.arxiv_1406_6268.Examples
