module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.TypeFormers

/-!
# Counterexample Witnesses and Repaired Statements for Source Discrepancies

Formal counterexamples on genuine simplicial schemas and relational instances, paired with the
sharp repaired theorems, documenting statement discrepancies in Forssell, Gylterud, and Spivak,
*Type theoretical databases* (`arXiv:1406.6268v3`, `database-model.tex`).

## Main declarations

* **Simplicial face identity (lines 236, 1085–1088, 1678–1681)**:
  `erratum_simplicial_identity_counterexample`, `erratum_simplicial_identity_repaired`.
* **Display maps and tuple-form pullback (Lemma 3 / Lemma 8)**:
  `swapDelta1`, `isDisplay_swapDelta1`, `literalSwapInstance`, `erratum_lemma3_swap_counterexample`,
  `simplexAttrNums`, `erratum_lemma3_domain_counterexample`, `erratum_lemma3_repaired`.
* **Dependent product substitution (Lemma 5 / Lemma 9 & Theorem 1)**:
  `piWitnessFiber`, `piWitnessTrm`, `piSubstLhsSet`, `piSubstRhsSet`,
  `erratum_pi_subst_strict_eq_counterexample`, `erratum_pi_subst_repaired`.
* **Empty-subset condition and `0` vs `1` context extension**:
  `erratum_empty_subset_simplicial_complex`, `erratum_zero_vs_one_elements_ne`.

## Source correspondence

* §2.1 line 236, §3.6 lines 1075–1088, Appendix Part 2 lines
  1668–1681: `erratum_simplicial_identity_counterexample`, `erratum_simplicial_identity_repaired`.
* §2.3 lines 471–481 (Lemma 3), Appendix Part 1 lines
  1261–1266: `swapDelta1`, `isDisplay_swapDelta1`, `literalSwapInstance`,
  `erratum_lemma3_swap_counterexample`, `erratum_lemma3_domain_counterexample`,
  `erratum_lemma3_repaired`.
* §2.3 lines 488–536 (Lemma 5), §3.4 lines 920–923, §3.7 lines 1104–1110
  (Theorem 1), Appendix Part 1 lines 1269–1296 (Lemma 9), Appendix Part 2 lines 1513–1516:
  `piWitnessFiber`, `erratum_pi_subst_strict_eq_counterexample`, `erratum_pi_subst_repaired`.
* §2.1 line 216 (Definition 1(3)) and §3.5 line 1066 / Appendix Part 2 line 1659
  (`1-elimination`): `erratum_empty_subset_simplicial_complex`, `erratum_zero_vs_one_elements_ne`.

## Formalization Notes

1. **Cosimplicial identity (lines 236, 1085–1088, 1678–1681)**: $d^{n+1}_i \circ d^n_j =
   d^{n+1}_{j-1} \circ d^n_i$ fails at $n = 0, i = 0, j = 1$ (`{1} ≠ {2}`); repaired as
   $d^{n+1}_j \circ d^n_i = d^{n+1}_i \circ d^n_{j-1}$.
2. **Display pullback (Lemma 3 / Appendix Part 1 Lemma 8)**: `swapDelta1` breaks literal
   attribute evaluation (`true ≠ false`) and `faceMap 1 0` shifts `{0, 1}` to `{1, 2}`; repaired via
   bijective tuple reindexing (`erratum_lemma3_repaired`).
3. **$\Pi$-substitution (Lemma 5 / Appendix Part 1 Lemma 9)**: $(\Pi_J G)[f]$ and
   $\Pi_{J[f]} G[\tilde{f}]$ have disjoint literal tuple sets along `swapDelta1` and distinct
   attribute domains along `faceMap 1 0`; repaired via `piProdSubstIso`
   (`erratum_pi_subst_repaired`).
4. **Empty subsets & `1-elimination`**: Definition 1(3) omits $Y \ne \emptyset$, and
   `1-elimination` writes $\Gamma.0$ instead of $\Gamma.1$.
-/

public section

namespace Papers.arxiv_1406_6268.Errata
open Papers.arxiv_1406_6268 CategoryTheory
universe u

/-! ### 1. Erratum 1: Cosimplicial face identity -/

/-- Counterexample to $d^{n+1}_i \circ d^n_j = d^{n+1}_{j-1} \circ d^n_i$ at $n = 0, i = 0, j = 1$
on `simplexSchema 0` (`{1} ≠ {2}`), plus $j = n + 2 \notin \mathrm{Fin}(n + 2)$. -/
theorem erratum_simplicial_identity_counterexample :
    faceMap 0 1 ≫ faceMap 1 0 ≠ faceMap 0 0 ≫ faceMap 1 0 ∧
      ((faceMap 0 1 ≫ faceMap 1 0) (⟨{0}, Finset.singleton_nonempty 0⟩ : simplexSchema 0)).1 =
        {1} ∧
      ((faceMap 0 0 ≫ faceMap 1 0) (⟨{0}, Finset.singleton_nonempty 0⟩ : simplexSchema 0)).1 =
        {2} ∧ ∀ n : ℕ, ¬ ∃ j : Fin (n + 2), j.val = n + 2 := by
  let v₀ : simplexSchema 0 := ⟨{0}, Finset.singleton_nonempty 0⟩
  have hL : ((faceMap 0 1 ≫ faceMap 1 0) v₀).1 = {1} := by
    rw [SimplicialSchemaHom.comp_apply, faceMap_apply, faceMap_apply]; decide
  have hR : ((faceMap 0 0 ≫ faceMap 1 0) v₀).1 = {2} := by
    rw [SimplicialSchemaHom.comp_apply, faceMap_apply, faceMap_apply]; decide
  refine ⟨fun hEq ↦ ?_, hL, hR, fun n ⟨j, hj⟩ ↦ by have := j.isLt; omega⟩
  have h12 : ({1} : Finset (Fin 3)) = {2} :=
    hL.symm.trans ((congrArg (fun f : simplexSchema 0 ⟶ simplexSchema 2 ↦ (f v₀).1) hEq).trans hR)
  exact absurd h12 (by decide)

/-- Repaired cosimplicial face identity ($d^{n+1}_j \circ d^n_i = d^{n+1}_i \circ d^n_{j-1}$). -/
theorem erratum_simplicial_identity_repaired {n i j : ℕ} (hij : i < j) (hjn : j ≤ n + 2) :
    faceMap n ⟨i, by omega⟩ ≫ faceMap (n + 1) ⟨j, by omega⟩ =
      faceMap n ⟨j - 1, by omega⟩ ≫ faceMap (n + 1) ⟨i, by omega⟩ :=
  faceMap_comp_faceMap_nat hij hjn

/-! ### 2. Erratum 2: Display maps and literal tuple-form pullback -/

/-- Attribute `{0}` of `simplexSchema 1`. -/
@[expose] def v0Delta1 : simplexSchema 1 := ⟨{0}, Finset.singleton_nonempty 0⟩
/-- Definitional equation for `v0Delta1`. -/
theorem v0Delta1_def : v0Delta1 = ⟨{0}, Finset.singleton_nonempty 0⟩ := rfl
/-- Attribute `{1}` of `simplexSchema 1`. -/
@[expose] def v1Delta1 : simplexSchema 1 := ⟨{1}, Finset.singleton_nonempty 1⟩
/-- Definitional equation for `v1Delta1`. -/
theorem v1Delta1_def : v1Delta1 = ⟨{1}, Finset.singleton_nonempty 1⟩ := rfl
/-- Binary relation `{0, 1}` of `simplexSchema 1`. -/
@[expose] def edgeDelta1 : simplexSchema 1 := ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩
/-- Definitional equation for `edgeDelta1`. -/
theorem edgeDelta1_def : edgeDelta1 = ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩ := rfl
/-- `v0Delta1` is an attribute of `simplexSchema 1`. -/
theorem isAttr_v0Delta1 : IsAttr (simplexSchema 1) v0Delta1 := isAttr_simplexSchema_iff.mpr ⟨0, rfl⟩
/-- `v1Delta1` is an attribute of `simplexSchema 1`. -/
theorem isAttr_v1Delta1 : IsAttr (simplexSchema 1) v1Delta1 := isAttr_simplexSchema_iff.mpr ⟨1, rfl⟩
/-- `edgeDelta1` lies below every element of `simplexSchema 1`. -/
theorem edgeDelta1_le (s : simplexSchema 1) : edgeDelta1 ≤ s := by
  rw [simplexSchema_le_iff]; intro i _; fin_cases i <;> simp [edgeDelta1_def]
/-- Attribute `{0}` viewed in `attrs (simplexSchema 1) edgeDelta1`. -/
@[expose, reducible] def v0EdgeAttr : attrs (simplexSchema 1) edgeDelta1 :=
  ⟨v0Delta1, mem_attrs.mpr ⟨isAttr_v0Delta1, edgeDelta1_le v0Delta1⟩⟩
/-- Attribute `{1}` viewed in `attrs (simplexSchema 1) edgeDelta1`. -/
@[expose, reducible] def v1EdgeAttr : attrs (simplexSchema 1) edgeDelta1 :=
  ⟨v1Delta1, mem_attrs.mpr ⟨isAttr_v1Delta1, edgeDelta1_le v1Delta1⟩⟩

/-- Automorphism of `simplexSchema 1` swapping `{0} ↔ {1}` while fixing `{0, 1}`. -/
@[expose] def swapDelta1 : simplexSchema 1 ⟶ simplexSchema 1 where
  toFun s := ⟨s.1.image (Equiv.swap (0 : Fin 2) 1), s.2.image _⟩
  monotone' _ _ h := Finset.image_subset_image h
  map_attrs' s := by
    let fs : simplexSchema 1 := ⟨s.1.image (Equiv.swap (0 : Fin 2) 1), s.2.image _⟩
    change (fun t : simplexSchema 1 ↦
      (⟨t.1.image (Equiv.swap (0 : Fin 2) 1), t.2.image _⟩ : simplexSchema 1)) ''
        attrs (simplexSchema 1) s = attrs (simplexSchema 1) fs
    rw [attrs_simplexSchema s, attrs_simplexSchema fs]
    ext b; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨k, hks, ha⟩, rfl⟩
      exact ⟨Equiv.swap (0 : Fin 2) 1 k, Finset.mem_image_of_mem _ hks, by simp [ha]⟩
    · rintro ⟨l, hl, hb⟩
      obtain ⟨k, hks, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨⟨{k}, Finset.singleton_nonempty k⟩, ⟨k, hks, rfl⟩, Subtype.ext (by simp [hb])⟩

/-- Definitional equation for `swapDelta1`. -/
theorem swapDelta1_def (s : simplexSchema 1) :
    swapDelta1 s = ⟨s.1.image (Equiv.swap (0 : Fin 2) 1), s.2.image _⟩ := rfl
@[simp, grind =] theorem swapDelta1_apply_val (s : simplexSchema 1) :
    (swapDelta1 s).1 = s.1.image (Equiv.swap (0 : Fin 2) 1) := rfl
@[simp] theorem swapDelta1_comp_swapDelta1 : swapDelta1 ≫ swapDelta1 = 𝟙 (simplexSchema 1) := by
  ext s; apply Subtype.ext; rw [SimplicialSchemaHom.comp_apply, SimplicialSchemaHom.id_apply,
    swapDelta1_apply_val, swapDelta1_apply_val]; ext i; fin_cases i <;> simp
@[simp] theorem swapDelta1_v0Delta1 : swapDelta1 v0Delta1 = v1Delta1 := by
  apply Subtype.ext; rw [swapDelta1_apply_val, v0Delta1_def, v1Delta1_def]; decide
@[simp] theorem swapDelta1_v1Delta1 : swapDelta1 v1Delta1 = v0Delta1 := by
  apply Subtype.ext; rw [swapDelta1_apply_val, v0Delta1_def, v1Delta1_def]; decide
@[simp] theorem swapDelta1_edgeDelta1 : swapDelta1 edgeDelta1 = edgeDelta1 := by
  apply Subtype.ext; rw [swapDelta1_apply_val, edgeDelta1_def]; decide
/-- Bundled automorphism `simplexSchema 1 ≅ simplexSchema 1` induced by `swapDelta1`. -/
@[expose] def swapDelta1Iso : simplexSchema 1 ≅ simplexSchema 1 where
  hom := swapDelta1; inv := swapDelta1
  hom_inv_id := swapDelta1_comp_swapDelta1; inv_hom_id := swapDelta1_comp_swapDelta1
/-- The vertex-swapping morphism `swapDelta1` is a display morphism. -/
theorem isDisplay_swapDelta1 : IsDisplay swapDelta1 :=
  @IsDisplay.of_isIso _ _ swapDelta1 swapDelta1Iso.isIso_hom
/-- Every face `s` of `simplexSchema 1` with `(s.1.card == 2) = false` is an attribute. -/
theorem isAttr_of_card_beq_two_false {s : simplexSchema 1} (hs : (s.1.card == 2) = false) :
    IsAttr (simplexSchema 1) s := by
  have hpos : 0 < s.1.card := Finset.card_pos.mpr s.2
  have hle : s.1.card ≤ 2 := by simpa using Finset.card_le_univ s.1
  have hne : s.1.card ≠ 2 := by simpa using hs
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : s.1.card = 1)
  exact isAttr_simplexSchema_iff.mpr ⟨i, hi⟩
/-- Every attribute of `simplexSchema 1` satisfies `(s.1.card == 2) = false`. -/
theorem card_beq_two_false_of_isAttr {s : simplexSchema 1} (hs : IsAttr (simplexSchema 1) s) :
    (s.1.card == 2) = false := by
  obtain ⟨i, hi⟩ := isAttr_simplexSchema_iff.mp hs; rw [hi, Finset.card_singleton]; rfl
/-- No attribute of `simplexSchema 1` lies below a 2-element face. -/
theorem not_card_beq_two_of_le {s t : simplexSchema 1} (hst : s ≤ t)
    (hs : (s.1.card == 2) = false) (ht : (t.1.card == 2) = true) : False := by
  have hle : s.1.card ≤ 2 := by simpa using Finset.card_le_univ s.1
  have hs' : s.1.card ≠ 2 := by simpa using hs
  have ht' : t.1.card = 2 := by simpa using ht
  have hts : t.1.card ≤ s.1.card := Finset.card_le_card hst; omega
/-- Maximality consequence for faces of `simplexSchema 1` with `(s.1.card == 2) = false`. -/
theorem eq_of_le_of_card_beq_false {s t : simplexSchema 1} (hst : s ≤ t)
    (hs : (s.1.card == 2) = false) : s = t :=
  le_antisymm hst ((isAttr_iff_isMax.mp (isAttr_of_card_beq_two_false hs)) hst)
/-- Asymmetric attribute-indexed Boolean function on `attrs (simplexSchema 1) edgeDelta1`. -/
@[expose] def asymmetricEdgeRow (A : attrs (simplexSchema 1) edgeDelta1) : Bool :=
  decide ((1 : Fin 2) ∈ A.1.1)
/-- Definitional equation for `asymmetricEdgeRow`. -/
theorem asymmetricEdgeRow_def (A : attrs (simplexSchema 1) edgeDelta1) :
    asymmetricEdgeRow A = decide ((1 : Fin 2) ∈ A.1.1) := rfl
@[simp, grind =] theorem asymmetricEdgeRow_v0 : asymmetricEdgeRow v0EdgeAttr = false := rfl
@[simp, grind =] theorem asymmetricEdgeRow_v1 : asymmetricEdgeRow v1EdgeAttr = true := rfl
/-- Unique inhabitant instance for `{t // t = asymmetricEdgeRow}`. -/
instance instUniqueAsymmetricRowSubtype :
    Unique {t : (A : attrs (simplexSchema 1) edgeDelta1) → Bool // t = asymmetricEdgeRow} where
  default := ⟨asymmetricEdgeRow, rfl⟩; uniq t := Subtype.ext t.2

/-- Carrier family placing `R` at `{0, 1}` (`true`) and `Bool` at attributes (`false`). -/
@[expose, reducible] def Delta1Carrier (R : Type) : Bool → Type | true => R | false => Bool
/-- Finiteness of `Delta1Carrier R b` for every finite `R` and `b : Bool`. -/
instance instFiniteDelta1Carrier (R : Type) [Finite R] : ∀ b : Bool, Finite (Delta1Carrier R b)
  | true => inferInstance | false => inferInstance
/-- Projection map on `Delta1Carrier R` determined by attribute projections `proj`. -/
@[expose] def delta1CarrierMap {R : Type} (proj : attrs (simplexSchema 1) edgeDelta1 → R → Bool)
    {s t : simplexSchema 1} (hst : s ≤ t) : ∀ (bs bt : Bool), (s.1.card == 2) = bs →
      (t.1.card == 2) = bt → Delta1Carrier R bs → Delta1Carrier R bt
  | true, true, _, _, r => r
  | true, false, _, hbt, r =>
      proj ⟨t, mem_attrs.mpr ⟨isAttr_of_card_beq_two_false hbt, edgeDelta1_le t⟩⟩ r
  | false, true, hbs, hbt, _ => False.elim (not_card_beq_two_of_le hst hbs hbt)
  | false, false, _, _, b => b
/-- Identity law for `delta1CarrierMap`. -/
theorem delta1CarrierMap_id {R : Type} (proj : attrs (simplexSchema 1) edgeDelta1 → R → Bool)
    {s : simplexSchema 1} : ∀ (b : Bool) (hb : (s.1.card == 2) = b) (x : Delta1Carrier R b),
      delta1CarrierMap proj le_rfl b b hb hb x = x | true, _, _ => rfl | false, _, _ => rfl
/-- Composition law for `delta1CarrierMap`. -/
theorem delta1CarrierMap_comp {R : Type} (proj : attrs (simplexSchema 1) edgeDelta1 → R → Bool)
    {r s t : simplexSchema 1} (hf : r ≤ s) (hg : s ≤ t) : ∀ (br bs bt : Bool)
      (hr : (r.1.card == 2) = br) (hs : (s.1.card == 2) = bs) (ht : (t.1.card == 2) = bt)
      (x : Delta1Carrier R br), delta1CarrierMap proj (hf.trans hg) br bt hr ht x =
        delta1CarrierMap proj hg bs bt hs ht (delta1CarrierMap proj hf br bs hr hs x)
  | true, true, true, _, _, _, _ => rfl | true, true, false, _, _, _, _ => rfl
  | true, false, false, _, hs, _, _ => by
      have hst : s = t := eq_of_le_of_card_beq_false hg hs; subst hst; rfl
  | false, false, false, _, _, _, _ => rfl
  | _, false, true, _, hs, ht, _ => False.elim (not_card_beq_two_of_le hg hs ht)
  | false, true, _, hr, hs, _, _ => False.elim (not_card_beq_two_of_le hf hr hs)
/-- Joint attribute-separation helper for `Delta1Carrier R` when `R` is a subsingleton. -/
theorem delta1Carrier_sep {R : Type} [Subsingleton R]
    (proj : attrs (simplexSchema 1) edgeDelta1 → R → Bool) {s : simplexSchema 1} :
    ∀ (bs : Bool) (hs : (s.1.card == 2) = bs) (a b : Delta1Carrier R bs),
      (IsAttr (simplexSchema 1) s → delta1CarrierMap proj le_rfl bs bs hs hs a =
        delta1CarrierMap proj le_rfl bs bs hs hs b) → a = b
  | true, _, a, b, _ => Subsingleton.elim a b
  | false, hs, _, _, hab => hab (isAttr_of_card_beq_two_false hs)
/-- Read off the `Bool` value of `Delta1Carrier R b` when `b = false`. -/
@[expose] def delta1CarrierToBool : ∀ {R : Type} {b : Bool}, b = false → Delta1Carrier R b → Bool
  | _, false, _, x => x
/-- Construct a relational instance on `simplexSchema 1` with `Bool` at attributes and `R` at
`{0, 1}`. -/
@[expose] def mkDelta1Instance (R : Type) [Finite R] [Subsingleton R]
    (proj : attrs (simplexSchema 1) edgeDelta1 → R → Bool) : RelCat (simplexSchema 1) :=
  RelCat.mk
    { obj := fun s ↦ FintypeCat.of (Delta1Carrier R (s.1.card == 2))
      map := fun {s t} f ↦
        FintypeCat.homMk (delta1CarrierMap proj f.le (s.1.card == 2) (t.1.card == 2) rfl rfl)
      map_id := fun s ↦ FintypeCat.hom_ext _ _ (delta1CarrierMap_id proj (s.1.card == 2) rfl)
      map_comp := fun {r s t} f g ↦ FintypeCat.hom_ext _ _
        (delta1CarrierMap_comp proj f.le g.le (r.1.card == 2) (s.1.card == 2)
          (t.1.card == 2) rfl rfl rfl) }
    (fun s a b hab ↦ delta1Carrier_sep proj (s.1.card == 2) rfl a b fun hs ↦ hab s hs le_rfl)

/-- Relational instance on `simplexSchema 1` literally in attribute-evaluation tuple form. -/
@[expose] def literalSwapInstance : RelCat (simplexSchema 1) :=
  mkDelta1Instance {t : (A : attrs (simplexSchema 1) edgeDelta1) → Bool // t = asymmetricEdgeRow}
    fun A r ↦ r.1 A

/-- Counterexample showing that pullback along the display automorphism `swapDelta1` breaks literal
attribute-evaluation tuple form (`true ≠ false` at `{0}` on `edgeDelta1`). -/
theorem erratum_lemma3_swap_counterexample :
    IsDisplay swapDelta1 ∧
      (∀ (A : attrs (simplexSchema 1) edgeDelta1) (t : literalSwapInstance.obj.obj edgeDelta1),
        delta1CarrierToBool (card_beq_two_false_of_isAttr A.2.1)
          (literalSwapInstance.obj.map (homOfLE A.2.2) t) = t.1 A) ∧
      ∃ t₀ : (substInstance swapDelta1 literalSwapInstance).obj.obj edgeDelta1,
        (substInstance swapDelta1 literalSwapInstance).obj.map (homOfLE v0EdgeAttr.2.2) t₀ = true ∧
          t₀.1 v0EdgeAttr = false ∧
          (substInstance swapDelta1 literalSwapInstance).obj.map (homOfLE v0EdgeAttr.2.2) t₀ ≠
            t₀.1 v0EdgeAttr := by
  refine ⟨isDisplay_swapDelta1, fun A t ↦ ?_, ?_⟩
  · have aux : ∀ (b : Bool) (hb : (A.1.1.card == 2) = b) (hbf : b = false),
        delta1CarrierToBool hbf (delta1CarrierMap (fun B r ↦ r.1 B) A.2.2 true b rfl hb t) =
          t.1 A := by rintro _ hb rfl; rfl
    exact aux (A.1.1.card == 2) rfl (card_beq_two_false_of_isAttr A.2.1)
  · have hv : (substInstance swapDelta1 literalSwapInstance).obj.map (homOfLE v0EdgeAttr.2.2)
        ⟨asymmetricEdgeRow, rfl⟩ = true := by
      change decide ((1 : Fin 2) ∈ (swapDelta1 v0Delta1).1) = true
      rw [swapDelta1_v0Delta1, v1Delta1_def]; decide
    exact ⟨⟨asymmetricEdgeRow, rfl⟩, hv, rfl, fun hEq ↦ Bool.noConfusion (hv.symm.trans hEq)⟩

/-- Set of natural-number attribute indices appearing in `attrs (simplexSchema n) s`. -/
@[expose] def simplexAttrNums {n : ℕ} (s : simplexSchema n) : Set ℕ :=
  {k : ℕ | ∃ A ∈ attrs (simplexSchema n) s, ∃ i : Fin (n + 1), A.1 = {i} ∧ i.val = k}
/-- Definitional equation for `simplexAttrNums`. -/
theorem simplexAttrNums_def {n : ℕ} (s : simplexSchema n) :
    simplexAttrNums s =
      {k : ℕ | ∃ A ∈ attrs (simplexSchema n) s, ∃ i : Fin (n + 1), A.1 = {i} ∧ i.val = k} := rfl
@[simp, grind =] theorem mem_simplexAttrNums {n : ℕ} {s : simplexSchema n} {k : ℕ} :
    k ∈ simplexAttrNums s ↔ ∃ i ∈ s.1, i.val = k := by
  rw [simplexAttrNums_def]; simp only [attrs_simplexSchema, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, ⟨j, hjs, hAj⟩, i, hAi, rfl⟩
    exact ⟨i, (Finset.singleton_inj.mp (hAi.symm.trans hAj)) ▸ hjs, rfl⟩
  · rintro ⟨i, his, rfl⟩
    exact ⟨⟨{i}, Finset.singleton_nonempty i⟩, ⟨i, his, rfl⟩, i, rfl, rfl⟩

/-- Domain mismatch along `faceMap 1 0 : simplexSchema 1 ⟶ simplexSchema 2` (`{0, 1}` vs
`{1, 2}`). -/
theorem erratum_lemma3_domain_counterexample :
    IsDisplay (faceMap 1 0) ∧ (faceMap 1 0 edgeDelta1).1 = {1, 2} ∧
      v0Delta1 ∈ attrs (simplexSchema 1) edgeDelta1 ∧
      (⟨{0}, Finset.singleton_nonempty 0⟩ : simplexSchema 2) ∉
        attrs (simplexSchema 2) (faceMap 1 0 edgeDelta1) ∧
      (⟨{2}, Finset.singleton_nonempty 2⟩ : simplexSchema 2) ∈
        attrs (simplexSchema 2) (faceMap 1 0 edgeDelta1) ∧
      simplexAttrNums edgeDelta1 ≠ simplexAttrNums (faceMap 1 0 edgeDelta1) := by
  let u0 : simplexSchema 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
  let u2 : simplexSchema 2 := ⟨{2}, Finset.singleton_nonempty 2⟩
  have hface : (faceMap 1 0 edgeDelta1).1 = {1, 2} := by
    rw [faceMap_apply, edgeDelta1_def]; decide
  refine ⟨isDisplay_faceMap 1 0, hface, v0EdgeAttr.2, ?_, ?_, ?_⟩
  · change u0 ∉ attrs (simplexSchema 2) (faceMap 1 0 edgeDelta1)
    rw [attrs_simplexSchema, Set.mem_ofPred_eq]; rintro ⟨i, hi, h0⟩; rw [hface] at hi
    have hi0 : i = 0 := Finset.singleton_inj.mp h0.symm; subst hi0; exact absurd hi (by decide)
  · change u2 ∈ attrs (simplexSchema 2) (faceMap 1 0 edgeDelta1)
    rw [attrs_simplexSchema, Set.mem_ofPred_eq]; exact ⟨2, by rw [hface]; decide, rfl⟩
  · intro hEq
    have h0mem : 0 ∈ simplexAttrNums edgeDelta1 :=
      mem_simplexAttrNums.mpr ⟨0, by rw [edgeDelta1_def]; decide, rfl⟩
    rw [hEq, mem_simplexAttrNums, hface] at h0mem
    rcases h0mem with ⟨i, hi, hi0⟩; fin_cases i <;> simp at hi hi0
/-- Repaired display-tuplification theorem (`isDisplay_iff_bijective_tupleReindex`). -/
theorem erratum_lemma3_repaired {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    IsDisplay f ↔ ∀ (J : RelCat Y) (x : X), Function.Bijective
      (fun (t : (B : attrs Y (f x)) → J.obj.obj B.1) (A : attrs X x) ↦ t ⟨f A.1, by
        rw [← SimplicialSchemaHom.hom_map_attrs]; exact Set.mem_image_of_mem f A.2⟩) :=
  isDisplay_iff_bijective_tupleReindex f

/-! ### 3. Erratum 3: Strict equality vs. canonical isomorphism in `Π`-substitution -/

/-- Relational instance `G` on `elementsSchema (terminalInstance (simplexSchema 1))` with
`G(⟨{0}, ()⟩) = Bool`, `G(⟨{1}, ()⟩) = Bool`, and `G(⟨{0, 1}, ()⟩) = PUnit`. -/
@[expose] def piWitnessFiber : RelCat (elementsSchema (terminalInstance (simplexSchema 1))) :=
  substInstance (elementsProj (terminalInstance (simplexSchema 1)))
    (mkDelta1Instance PUnit fun A _ ↦ asymmetricEdgeRow A)
/-- Component helper for `piWitnessTrm`. -/
@[expose] def piFiberVal (s : simplexSchema 1) : ∀ b : Bool, Delta1Carrier PUnit b
  | true => PUnit.unit | false => decide ((1 : Fin 2) ∈ s.1)
/-- Unique full tuple of `piWitnessFiber` (`()` at `{0, 1}`, `false` at `{0}`, `true` at `{1}`). -/
@[expose] def piWitnessTrm : Trm piWitnessFiber :=
  substTrm (elementsProj (terminalInstance (simplexSchema 1))) <|
    Trm.mk (fun s ↦ piFiberVal s (s.1.card == 2)) fun {s₁ s₂} h ↦ by
      have hnat : ∀ (b₁ b₂ : Bool) (h₁ : (s₁.1.card == 2) = b₁) (h₂ : (s₂.1.card == 2) = b₂),
          delta1CarrierMap (fun A _ ↦ asymmetricEdgeRow A) h b₁ b₂ h₁ h₂ (piFiberVal s₁ b₁) =
            piFiberVal s₂ b₂ := by
        intro b₁ b₂ h₁ h₂; cases b₁ <;> cases b₂
        · have h12 : s₁ = s₂ := eq_of_le_of_card_beq_false h h₁
          simp [delta1CarrierMap, piFiberVal, h12]
        · exact False.elim (not_card_beq_two_of_le h h₁ h₂)
        · rfl
        · rfl
      exact hnat (s₁.1.card == 2) (s₂.1.card == 2) rfl rfl
/-- `swapDelta1.toFunctor.obj edgeDelta1` lies below every attribute of `edgeDelta1`. -/
theorem swapEdge_le_attr (A : attrs (simplexSchema 1) edgeDelta1) :
    swapDelta1.toFunctor.obj edgeDelta1 ≤ A.1 := by
  rw [SimplicialSchemaHom.toFunctor_obj, swapDelta1_edgeDelta1]; exact A.2.2
/-- Attribute `{0}` viewed in `attrs (simplexSchema 1) (swapDelta1.toFunctor.obj edgeDelta1)`. -/
@[expose, reducible]
def v0SwapEdgeAttr : attrs (simplexSchema 1) (swapDelta1.toFunctor.obj edgeDelta1) :=
  ⟨v0Delta1, mem_attrs.mpr ⟨isAttr_v0Delta1, swapEdge_le_attr v0EdgeAttr⟩⟩
/-- Literal tuple set of `(substInstance swapDelta1 (piProd J G)).obj.obj edgeDelta1`. -/
@[expose] def piSubstLhsSet : Set ((A : attrs (simplexSchema 1) edgeDelta1) → PUnit.{1} → Bool) :=
  Set.range fun (t : (substInstance swapDelta1
      (piProd (terminalInstance (simplexSchema 1)) piWitnessFiber)).obj.obj edgeDelta1)
    (A : attrs (simplexSchema 1) edgeDelta1) (u : PUnit.{1}) ↦
    delta1CarrierToBool (card_beq_two_false_of_isAttr A.2.1)
      (xiProdVal (tuplifyCoord t ⟨A.1, mem_attrs.mpr ⟨A.2.1, swapEdge_le_attr A⟩⟩) ⟨A.1, le_rfl⟩ u)
/-- Literal tuple set of `(piProd (substInstance swapDelta1 J) (substInstance (liftHom swapDelta1 J)
G)).obj.obj edgeDelta1`. -/
@[expose] def piSubstRhsSet : Set ((A : attrs (simplexSchema 1) edgeDelta1) → PUnit.{1} → Bool) :=
  Set.range fun (s : (piProd (substInstance swapDelta1 (terminalInstance (simplexSchema 1)))
      (substInstance (liftHom swapDelta1 (terminalInstance (simplexSchema 1)))
        piWitnessFiber)).obj.obj edgeDelta1)
    (A : attrs (simplexSchema 1) edgeDelta1) (u : PUnit.{1}) ↦
    delta1CarrierToBool (card_beq_two_false_of_isAttr
      (SimplicialSchemaHom.map_isAttr swapDelta1 A.2.1))
      (xiProdVal (tuplifyCoord s A) ⟨A.1, le_rfl⟩ u)

private theorem lhs_tuplifyCoord_v0
    (t : (substInstance swapDelta1
      (piProd (terminalInstance (simplexSchema 1)) piWitnessFiber)).obj.obj edgeDelta1) :
    xiProdVal (tuplifyCoord t v0SwapEdgeAttr) ⟨v0SwapEdgeAttr.1, le_rfl⟩ PUnit.unit = false := by
  let J := terminalInstance (simplexSchema 1); let x₀ := swapDelta1.toFunctor.obj edgeDelta1
  let c := (tuplifyIso (xiProd J piWitnessFiber)).inv.hom.app x₀ t
  have hcoord : tuplifyCoord t v0SwapEdgeAttr =
      (xiProd J piWitnessFiber).obj.map (homOfLE v0SwapEdgeAttr.2.2) c := by
    rw [← tupleMap_tuplifyIso_inv (xiProd J piWitnessFiber) x₀ t, tupleMap_def]
  have hstep : xiProdVal (tuplifyCoord t v0SwapEdgeAttr) ⟨v0SwapEdgeAttr.1, le_rfl⟩ PUnit.unit =
      xiProdVal c ⟨v0SwapEdgeAttr.1, v0SwapEdgeAttr.2.2⟩ PUnit.unit :=
    congrArg (fun q ↦ xiProdVal q ⟨v0SwapEdgeAttr.1, le_rfl⟩ PUnit.unit) hcoord
  have hunit : xiProdVal c ⟨x₀, le_rfl⟩ PUnit.unit = PUnit.unit := rfl
  have hnat := c.2 le_rfl v0SwapEdgeAttr.2.2 PUnit.unit
  change piWitnessFiber.obj.map (schemaElemHom J v0SwapEdgeAttr.2.2 PUnit.unit)
      (xiProdVal c ⟨x₀, le_rfl⟩ PUnit.unit) =
    xiProdVal c ⟨v0SwapEdgeAttr.1, v0SwapEdgeAttr.2.2⟩ PUnit.unit at hnat
  rw [hunit] at hnat; refine hstep.trans (hnat.symm.trans ?_)
  change decide ((1 : Fin 2) ∈ v0Delta1.1) = false; rw [v0Delta1_def]; decide

private theorem rhs_tuplifyCoord_v0
    (s : (piProd (substInstance swapDelta1 (terminalInstance (simplexSchema 1)))
      (substInstance (liftHom swapDelta1 (terminalInstance (simplexSchema 1)))
        piWitnessFiber)).obj.obj edgeDelta1) :
    xiProdVal (tuplifyCoord s v0EdgeAttr) ⟨v0EdgeAttr.1, le_rfl⟩ PUnit.unit = true := by
  let J' := substInstance swapDelta1 (terminalInstance (simplexSchema 1))
  let G' := substInstance (liftHom swapDelta1 (terminalInstance (simplexSchema 1))) piWitnessFiber
  let d := (tuplifyIso (xiProd J' G')).inv.hom.app edgeDelta1 s
  have hcoord : tuplifyCoord s v0EdgeAttr =
      (xiProd J' G').obj.map (homOfLE v0EdgeAttr.2.2) d := by
    rw [← tupleMap_tuplifyIso_inv (xiProd J' G') edgeDelta1 s, tupleMap_def]
  have hstep : xiProdVal (tuplifyCoord s v0EdgeAttr) ⟨v0EdgeAttr.1, le_rfl⟩ PUnit.unit =
      xiProdVal d ⟨v0EdgeAttr.1, v0EdgeAttr.2.2⟩ PUnit.unit :=
    congrArg (fun q ↦ xiProdVal q ⟨v0EdgeAttr.1, le_rfl⟩ PUnit.unit) hcoord
  have hunit : xiProdVal d ⟨edgeDelta1, le_rfl⟩ PUnit.unit = PUnit.unit := rfl
  have hnat := d.2 le_rfl v0EdgeAttr.2.2 PUnit.unit
  change G'.obj.map (schemaElemHom J' v0EdgeAttr.2.2 PUnit.unit)
      (xiProdVal d ⟨edgeDelta1, le_rfl⟩ PUnit.unit) =
    xiProdVal d ⟨v0EdgeAttr.1, v0EdgeAttr.2.2⟩ PUnit.unit at hnat
  rw [hunit] at hnat; refine hstep.trans (hnat.symm.trans ?_)
  change decide ((1 : Fin 2) ∈ (swapDelta1 v0Delta1).1) = true
  rw [swapDelta1_v0Delta1, v1Delta1_def]; decide

/-- Counterexample refuting strict equality in dependent-product substitution along display maps:
along `swapDelta1`, `piSubstLhsSet` and `piSubstRhsSet` are nonempty, disjoint, and distinct; no
equality `substInstance swapDelta1 (piProd J G) = piProd (substInstance swapDelta1 J)
(substInstance (liftHom swapDelta1 J) G)` preserves `tuplifyCoord` evaluation at `v0Delta1`; and
along `faceMap 1 0` the attribute domains `{1, 2}` and `{0, 1}` are distinct. -/
theorem erratum_pi_subst_strict_eq_counterexample :
    piSubstLhsSet.Nonempty ∧ piSubstRhsSet.Nonempty ∧ Disjoint piSubstLhsSet piSubstRhsSet ∧
      piSubstLhsSet ≠ piSubstRhsSet ∧
      (¬ ∃ h : substInstance swapDelta1
            (piProd (terminalInstance (simplexSchema 1)) piWitnessFiber) =
            piProd (substInstance swapDelta1 (terminalInstance (simplexSchema 1)))
              (substInstance (liftHom swapDelta1 (terminalInstance (simplexSchema 1)))
                piWitnessFiber),
          ∀ t,
            xiProdVal (tuplifyCoord ((eqToHom h).hom.app edgeDelta1 t) v0EdgeAttr)
              ⟨v0Delta1, le_rfl⟩ PUnit.unit =
            xiProdVal (tuplifyCoord t v0SwapEdgeAttr) ⟨v0Delta1, le_rfl⟩ PUnit.unit) ∧
      simplexAttrNums (faceMap 1 0 edgeDelta1) ≠ simplexAttrNums edgeDelta1 := by
  let J := terminalInstance (simplexSchema 1)
  let t₀ := (substTrm swapDelta1 (lambdaPi piWitnessTrm)).app edgeDelta1
  let s₀ := (lambdaPi (substTrm (liftHom swapDelta1 J) piWitnessTrm)).app edgeDelta1
  have hLne : piSubstLhsSet.Nonempty := ⟨_, t₀, rfl⟩
  have hRne : piSubstRhsSet.Nonempty := ⟨_, s₀, rfl⟩
  have hDisj : Disjoint piSubstLhsSet piSubstRhsSet := by
    rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    have hEq := congrFun (congrFun hs v0EdgeAttr) PUnit.unit
    have h1 : delta1CarrierToBool (R := PUnit)
        (card_beq_two_false_of_isAttr (SimplicialSchemaHom.map_isAttr swapDelta1 v0EdgeAttr.2.1))
        (xiProdVal (tuplifyCoord s v0EdgeAttr) ⟨v0EdgeAttr.1, le_rfl⟩ PUnit.unit) = true :=
      rhs_tuplifyCoord_v0 s
    have h2 : delta1CarrierToBool (R := PUnit) (card_beq_two_false_of_isAttr v0EdgeAttr.2.1)
        (xiProdVal (tuplifyCoord t v0SwapEdgeAttr) ⟨v0SwapEdgeAttr.1, le_rfl⟩ PUnit.unit) =
        false := lhs_tuplifyCoord_v0 t
    exact Bool.noConfusion (h1.symm.trans (hEq.trans h2))
  refine ⟨hLne, hRne, hDisj, fun hEq ↦ ?_, ?_, erratum_lemma3_domain_counterexample.2.2.2.2.2.symm⟩
  · obtain ⟨φ, hφ⟩ := hLne; exact Set.disjoint_left.mp hDisj hφ (hEq ▸ hφ)
  · rintro ⟨h, hcoh⟩
    have hv := hcoh t₀
    rw [rhs_tuplifyCoord_v0 ((eqToHom h).hom.app edgeDelta1 t₀), lhs_tuplifyCoord_v0 t₀] at hv
    exact Bool.noConfusion hv

/-- Repaired dependent-product substitution theorem via `piProdSubstIso` and
`piProdSubstIso_lambdaPi`. -/
theorem erratum_pi_subst_repaired {Z X : SimplicialSchema.{u}} {f : Z ⟶ X} (hf : IsDisplay f)
    (J : RelCat X) (G : RelCat (elementsSchema J)) :
    Nonempty (substInstance f (piProd J G) ≅
        piProd (substInstance f J) (substInstance (liftHom f J) G)) ∧
      ∀ t : Trm G, substTrm f (lambdaPi t) ≫ (piProdSubstIso hf J G).hom =
        lambdaPi (substTrm (liftHom f J) t) :=
  ⟨⟨piProdSubstIso hf J G⟩, piProdSubstIso_lambdaPi hf J G⟩

/-! ### 4. Erratum 4: Empty-subset witness and `0` vs `1` context extension -/

/-- Concrete witness on `(simplexSchema 0)ᵒᵈ` that `Y = ∅ ⊆ B_{≤ x}` admits no `y` with
`B_{≤ y} = Y`. -/
theorem erratum_empty_subset_simplicial_complex :
    IsSimplicialComplex (simplexSchema 0)ᵒᵈ ∧
      ∃ (x : (simplexSchema 0)ᵒᵈ) (Y : Set (simplexSchema 0)ᵒᵈ), Y = ∅ ∧
        Y ⊆ {z ∈ IsSimplicialComplex.basis (simplexSchema 0)ᵒᵈ | z ≤ x} ∧
        ¬ ∃ y : (simplexSchema 0)ᵒᵈ,
            {z ∈ IsSimplicialComplex.basis (simplexSchema 0)ᵒᵈ | z ≤ y} = Y :=
  let x₀ : (simplexSchema 0)ᵒᵈ :=
    OrderDual.toDual (⟨{0}, Finset.singleton_nonempty 0⟩ : simplexSchema 0)
  ⟨inferInstance, x₀, IsSimplicialComplex.exists_empty_subset_no_basis_eq (simplexSchema 0)ᵒᵈ x₀⟩

/-- Concrete witness on `simplexSchema 0` distinguishing `Γ.0` from `Γ.1`. -/
theorem erratum_zero_vs_one_elements_ne :
    IsEmpty (elementsSchema (zeroInstance (simplexSchema 0))) ∧
      Nonempty (elementsSchema (terminalInstance (simplexSchema 0))) ∧
      elementsSchema (zeroInstance (simplexSchema 0)) ≠
        elementsSchema (terminalInstance (simplexSchema 0)) := by
  let e₀ : elementsSchema (terminalInstance (simplexSchema 0)) :=
    SchemaElem.mk' ⟨{0}, Finset.singleton_nonempty 0⟩ PUnit.unit
  exact ⟨isEmpty_elementsSchema_zeroInstance (simplexSchema 0), ⟨e₀⟩, fun hEq ↦
    (isEmpty_elementsSchema_zeroInstance (simplexSchema 0)).false (eqToHom hEq.symm e₀)⟩

end Papers.arxiv_1406_6268.Errata
