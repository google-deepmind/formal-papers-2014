module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2521.Defs
public import Papers.arxiv_1401_2521.Asymptotics
public import Papers.arxiv_1401_2521.ForestDefs
public import Papers.arxiv_1401_2521.ForestProb

/-! # Labeled-Forest Gluing, Conditional Probabilities, and Section 4 Counterexamples
Formalizes Section 4 gluing (`main.tex:246–254, 345–416`), repaired Lemma 7
(`\label{forest_cond_prob}`, Eq. (4)), disjoint specialization, Remark 4, and Section 4
discrepancy counterexamples in Attila Deák, *Limits of Random Trees* (`arXiv:1401.2521v1`). -/

public section
namespace Papers.arxiv_1401_2521
open scoped Nat
open MeasureTheory Filter Asymptotics

/-! ### 1. Canonical Union Domain and Labeled-Forest Gluing -/

section GluingDefs
variable {n m₁ m₂ : ℕ}
section
variable (s₁ : Fin m₁ ↪ Fin n) (s₂ : Fin m₂ ↪ Fin n)
/-- Union of the image vertex sets of `s₁` and `s₂` inside `Fin n`. -/
@[expose] def gluedVerts : Finset (Fin n) := Finset.univ.image s₁ ∪ Finset.univ.image s₂
theorem gluedVerts_def : gluedVerts s₁ s₂ = Finset.univ.image s₁ ∪ Finset.univ.image s₂ := rfl
theorem card_gluedVerts_le : (gluedVerts s₁ s₂).card ≤ m₁ + m₂ :=
  (Finset.card_union_le _ _).trans_eq (by simp [Finset.card_image_of_injective _ s₁.injective,
    Finset.card_image_of_injective _ s₂.injective])
/-- Canonical order-preserving embedding of `Fin (gluedVerts s₁ s₂).card` onto `gluedVerts`. -/
@[expose] def gluedEmb : Fin (gluedVerts s₁ s₂).card ↪ Fin n :=
  ((gluedVerts s₁ s₂).orderEmbOfFin rfl).toEmbedding
theorem gluedEmb_def :
    gluedEmb s₁ s₂ = ((gluedVerts s₁ s₂).orderEmbOfFin rfl).toEmbedding := rfl
@[simp] theorem range_gluedEmb : Set.range (gluedEmb s₁ s₂) = (gluedVerts s₁ s₂ : Set (Fin n)) :=
  gluedEmb_def s₁ s₂ ▸ Finset.range_orderEmbOfFin _ rfl
theorem gluedEmb_mem (a : Fin (gluedVerts s₁ s₂).card) :
    gluedEmb s₁ s₂ a ∈ gluedVerts s₁ s₂ := gluedEmb_def s₁ s₂ ▸ Finset.orderEmbOfFin_mem _ rfl a
end
@[simp] theorem mem_gluedVerts {s₁ : Fin m₁ ↪ Fin n} {s₂ : Fin m₂ ↪ Fin n} {v : Fin n} :
    v ∈ gluedVerts s₁ s₂ ↔ (∃ i, s₁ i = v) ∨ (∃ j, s₂ j = v) := by rw [gluedVerts_def]; simp
theorem exists_gluedEmb_eq_left (s₁ : Fin m₁ ↪ Fin n) (s₂ : Fin m₂ ↪ Fin n) (i : Fin m₁) :
    ∃ a, gluedEmb s₁ s₂ a = s₁ i := Set.mem_range.mp (by rw [range_gluedEmb]; simp)
theorem exists_gluedEmb_eq_right (s₁ : Fin m₁ ↪ Fin n) (s₂ : Fin m₂ ↪ Fin n) (j : Fin m₂) :
    ∃ a, gluedEmb s₁ s₂ a = s₂ j := Set.mem_range.mp (by rw [range_gluedEmb]; simp)
/-- Union graph of `F₁` (via `s₁`) and `F₂` (via `s₂`) on `gluedVerts`. -/
@[expose] def gluedGraph (F₁ : SimpleGraph (Fin m₁)) (s₁ : Fin m₁ ↪ Fin n)
    (F₂ : SimpleGraph (Fin m₂)) (s₂ : Fin m₂ ↪ Fin n) :
    SimpleGraph (Fin (gluedVerts s₁ s₂).card) where
  Adj a b := (∃ i j, s₁ i = gluedEmb s₁ s₂ a ∧ s₁ j = gluedEmb s₁ s₂ b ∧ F₁.Adj i j) ∨
    (∃ i j, s₂ i = gluedEmb s₁ s₂ a ∧ s₂ j = gluedEmb s₁ s₂ b ∧ F₂.Adj i j)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨i, j, ha, hb, hij⟩ ↦ .inl ⟨j, i, hb, ha, hij.symm⟩)
    (fun ⟨i, j, ha, hb, hij⟩ ↦ .inr ⟨j, i, hb, ha, hij.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun ⟨_, _, ha, hb, hij⟩ ↦ hij.ne (s₁.injective (ha.trans hb.symm)))
    (fun ⟨_, _, ha, hb, hij⟩ ↦ hij.ne (s₂.injective (ha.trans hb.symm)))⟩
theorem gluedGraph_adj {F₁ : SimpleGraph (Fin m₁)} {s₁ : Fin m₁ ↪ Fin n}
    {F₂ : SimpleGraph (Fin m₂)} {s₂ : Fin m₂ ↪ Fin n} (a b : Fin (gluedVerts s₁ s₂).card) :
    (gluedGraph F₁ s₁ F₂ s₂).Adj a b ↔
      (∃ i j, s₁ i = gluedEmb s₁ s₂ a ∧ s₁ j = gluedEmb s₁ s₂ b ∧ F₁.Adj i j) ∨
        (∃ i j, s₂ i = gluedEmb s₁ s₂ a ∧ s₂ j = gluedEmb s₁ s₂ b ∧ F₂.Adj i j) := Iff.rfl
private lemma isAcyclic_right_of_gluedGraph {F₁ : SimpleGraph (Fin m₁)} {s₁ : Fin m₁ ↪ Fin n}
    {F₂ : SimpleGraph (Fin m₂)} {s₂ : Fin m₂ ↪ Fin n}
    (hG : (gluedGraph F₁ s₁ F₂ s₂).IsAcyclic) : F₂.IsAcyclic :=
  let hf j := (exists_gluedEmb_eq_right s₁ s₂ j).choose_spec
  fun _ _ hc ↦ hG _ (hc.map (f := ⟨fun j ↦ (exists_gluedEmb_eq_right s₁ s₂ j).choose,
    fun {i j} hij ↦ (gluedGraph_adj _ _).mpr (.inr ⟨i, j, (hf i).symm, (hf j).symm, hij⟩)⟩)
    fun i j h ↦ s₂.injective ((hf i).symm.trans ((congrArg (gluedEmb s₁ s₂) h).trans (hf j))))
section
variable (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ) (s₁ : Fin m₁ ↪ Fin n)
variable (F₂ : SimpleGraph (Fin m₂)) (r₂ : Fin m₂ → ℕ) (s₂ : Fin m₂ ↪ Fin n)
/-- Target total degree in `T` prescribed at vertex `a` of `gluedVerts`. -/
@[expose] noncomputable def gluedTargetDeg (a : Fin (gluedVerts s₁ s₂).card) : ℕ :=
  if h₁ : ∃ i, s₁ i = gluedEmb s₁ s₂ a then (F₁.neighborSet h₁.choose).ncard + r₁ h₁.choose
  else if h₂ : ∃ j, s₂ j = gluedEmb s₁ s₂ a then (F₂.neighborSet h₂.choose).ncard + r₂ h₂.choose
  else 0
theorem gluedTargetDeg_def : gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ = fun a ↦
    if h₁ : ∃ i, s₁ i = gluedEmb s₁ s₂ a then (F₁.neighborSet h₁.choose).ncard + r₁ h₁.choose
    else if h₂ : ∃ j, s₂ j = gluedEmb s₁ s₂ a then
      (F₂.neighborSet h₂.choose).ncard + r₂ h₂.choose else 0 := rfl
/-- Repaired gluing-validity predicate (`main.tex:252–253`). -/
@[expose] def IsValidGluing : Prop := (gluedGraph F₁ s₁ F₂ s₂).IsAcyclic ∧
  (∀ i j, s₁ i = s₂ j → (F₁.neighborSet i).ncard + r₁ i = (F₂.neighborSet j).ncard + r₂ j) ∧
  (∀ a, ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard ≤ gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a)
theorem isValidGluing_def : IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂ ↔ (gluedGraph F₁ s₁ F₂ s₂).IsAcyclic ∧
    (∀ i j, s₁ i = s₂ j → (F₁.neighborSet i).ncard + r₁ i = (F₂.neighborSet j).ncard + r₂ j) ∧
    (∀ a, ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard ≤
      gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a) := Iff.rfl
/-- True remainder degrees of the glued forest: target degree minus merged forest degree. -/
@[expose] noncomputable def gluedRemDeg : Fin (gluedVerts s₁ s₂).card → ℕ :=
  fun a ↦ gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a - ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard
theorem gluedRemDeg_def : gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ = fun a ↦ gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a
    - ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard := rfl
@[simp] theorem gluedRemDeg_apply (a : Fin (gluedVerts s₁ s₂).card) :
    gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a = gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a -
      ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard := rfl
end
section
variable {F₁ : SimpleGraph (Fin m₁)} {r₁ : Fin m₁ → ℕ} {s₁ : Fin m₁ ↪ Fin n}
variable {F₂ : SimpleGraph (Fin m₂)} {r₂ : Fin m₂ → ℕ} {s₂ : Fin m₂ ↪ Fin n}
theorem gluedTargetDeg_eq_left {a : Fin (gluedVerts s₁ s₂).card} {i : Fin m₁}
    (hi : s₁ i = gluedEmb s₁ s₂ a) :
    gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a = (F₁.neighborSet i).ncard + r₁ i := by
  have h : ∃ i', s₁ i' = gluedEmb s₁ s₂ a := ⟨i, hi⟩
  rw [gluedTargetDeg_def]; dsimp; rw [dite_eq_left h, s₁.injective (h.choose_spec.trans hi.symm)]
theorem gluedTargetDeg_eq_right_of_not_mem {a : Fin (gluedVerts s₁ s₂).card}
    (hnot : ∀ i, s₁ i ≠ gluedEmb s₁ s₂ a) {j : Fin m₂} (hj : s₂ j = gluedEmb s₁ s₂ a) :
    gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a = (F₂.neighborSet j).ncard + r₂ j := by
  have h₁ : ¬ ∃ i, s₁ i = gluedEmb s₁ s₂ a := fun ⟨i, hi⟩ ↦ hnot i hi
  have h₂ : ∃ j', s₂ j' = gluedEmb s₁ s₂ a := ⟨j, hj⟩; rw [gluedTargetDeg_def]; dsimp
  rw [dite_eq_right h₁, dite_eq_left h₂, s₂.injective (h₂.choose_spec.trans hj.symm)]
theorem gluedTargetDeg_eq_right_of_agree (hagree : ∀ i j, s₁ i = s₂ j →
      (F₁.neighborSet i).ncard + r₁ i = (F₂.neighborSet j).ncard + r₂ j)
    {a : Fin (gluedVerts s₁ s₂).card} {j : Fin m₂} (hj : s₂ j = gluedEmb s₁ s₂ a) :
    gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a = (F₂.neighborSet j).ncard + r₂ j := by
  by_cases h₁ : ∃ i, s₁ i = gluedEmb s₁ s₂ a
  · obtain ⟨i, hi⟩ := h₁; rw [gluedTargetDeg_eq_left hi, hagree i j (hi.trans hj.symm)]
  · push Not at h₁; exact gluedTargetDeg_eq_right_of_not_mem h₁ hj
theorem gluedRemDeg_add_ncard_eq_of_isValidGluing (hval : IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂)
    (a : Fin (gluedVerts s₁ s₂).card) : ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard +
      gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a = gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ a :=
  Nat.add_sub_of_le ((isValidGluing_def _ _ _ _ _ _).mp hval |>.2.2 a)
end
end GluingDefs

/-! ### 2. Exact Equivalence and Repaired Lemma 7 (`\label{forest_cond_prob}`) -/

section GluingEquivalence
variable {n m₁ m₂ : ℕ} {F₁ : SimpleGraph (Fin m₁)} {r₁ : Fin m₁ → ℕ} {s₁ : Fin m₁ ↪ Fin n}
variable {F₂ : SimpleGraph (Fin m₂)} {r₂ : Fin m₂ → ℕ} {s₂ : Fin m₂ ↪ Fin n}
/-- Under `IsValidGluing`, simultaneous occurrence in `T` equals occurrence of the glued forest. -/
theorem hasLabeledForest_and_iff_of_isValidGluing (hval : IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂)
    (T : LabeledTree n) : (HasLabeledForest F₁ r₁ s₁ T ∧ HasLabeledForest F₂ r₂ s₂ T) ↔
      HasLabeledForest (gluedGraph F₁ s₁ F₂ s₂) (gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂)
        (gluedEmb s₁ s₂) T := by
  have hag := ((isValidGluing_def _ _ _ _ _ _).mp hval).2.1; simp only [hasLabeledForest_def]
  have hs := gluedRemDeg_add_ncard_eq_of_isValidGluing hval
  refine ⟨fun ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩⟩ ↦ ⟨fun a b h ↦ (gluedGraph_adj a b).mp h |>.elim
      (fun ⟨i, j, hi, hj, e⟩ ↦ hi ▸ hj ▸ a₁ i j e) fun ⟨i, j, hi, hj, e⟩ ↦ hi ▸ hj ▸ a₂ i j e,
    fun a ↦ by rw [hs a]; rcases mem_gluedVerts.mp (gluedEmb_mem s₁ s₂ a) with ⟨i, h⟩ | ⟨j, h⟩
               exacts [by rw [gluedTargetDeg_eq_left h, ← h, d₁ i],
                 by rw [gluedTargetDeg_eq_right_of_agree hag h, ← h, d₂ j]]⟩, fun ⟨ha, hd⟩ ↦ ?_⟩
  let L := exists_gluedEmb_eq_left s₁ s₂; let R := exists_gluedEmb_eq_right s₁ s₂
  exact ⟨⟨fun i j e ↦ let ⟨a, ha'⟩ := L i; let ⟨b, hb'⟩ := L j
      ha' ▸ hb' ▸ ha a b ((gluedGraph_adj a b).mpr (.inl ⟨i, j, ha'.symm, hb'.symm, e⟩)),
    fun i ↦ let ⟨a, h⟩ := L i; by rw [← h, hd a, hs a, gluedTargetDeg_eq_left h.symm]⟩,
    ⟨fun i j e ↦ let ⟨a, ha'⟩ := R i; let ⟨b, hb'⟩ := R j
      ha' ▸ hb' ▸ ha a b ((gluedGraph_adj a b).mpr (.inr ⟨i, j, ha'.symm, hb'.symm, e⟩)),
    fun j ↦ let ⟨a, h⟩ := R j; by
      rw [← h, hd a, hs a, gluedTargetDeg_eq_right_of_agree hag h.symm]⟩⟩
/-- When `IsValidGluing` fails, no tree `T` witnesses both labeled forests simultaneously. -/
theorem not_hasLabeledForest_and_of_not_isValidGluing (hnval : ¬ IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂) :
    ∀ T : LabeledTree n, ¬ (HasLabeledForest F₁ r₁ s₁ T ∧ HasLabeledForest F₂ r₂ s₂ T) := by
  intro T ⟨h₁, h₂⟩; apply hnval; rw [isValidGluing_def]
  have hadj a b (h : (gluedGraph F₁ s₁ F₂ s₂).Adj a b) :
      T.1.Adj (gluedEmb s₁ s₂ a) (gluedEmb s₁ s₂ b) := (gluedGraph_adj a b).mp h |>.elim
    (fun ⟨i, j, hi, hj, e⟩ ↦ hi ▸ hj ▸ h₁.1 i j e) fun ⟨i, j, hi, hj, e⟩ ↦ hi ▸ hj ▸ h₂.1 i j e
  refine ⟨fun _ _ c ↦ T.2.isAcyclic _ (c.map (f := ⟨gluedEmb s₁ s₂, @hadj⟩)
    (gluedEmb s₁ s₂).injective), fun i j e ↦ by rw [← h₁.2 i, ← h₂.2 j, e], fun a ↦ ?_⟩
  have hle : ((gluedGraph F₁ s₁ F₂ s₂).neighborSet a).ncard ≤ treeDeg T (gluedEmb s₁ s₂ a) := by
    rw [treeDeg_def, ← Set.ncard_image_of_injective _ (gluedEmb s₁ s₂).injective]
    exact Set.ncard_le_ncard (by rintro v ⟨b, hb, rfl⟩; exact hadj a b hb) (Set.toFinite _)
  by_cases hm : ∃ i, s₁ i = gluedEmb s₁ s₂ a
  · obtain ⟨i, hi⟩ := hm; rw [gluedTargetDeg_eq_left hi, ← h₁.2 i, hi]; exact hle
  · push Not at hm; rcases mem_gluedVerts.mp (gluedEmb_mem s₁ s₂ a) with ⟨i, hi⟩ | ⟨j, hj⟩
    exacts [absurd hi (hm i), by
      rw [gluedTargetDeg_eq_right_of_not_mem hm hj, ← h₂.2 j, hj]; exact hle]
theorem deakTreeMeasure_real_hasLabeledForest_inter_eq_zero_of_not_isValidGluing (hn : 2 ≤ n)
    (hnval : ¬ IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂) : (deakTreeMeasure n hn).real
      ({T | HasLabeledForest F₁ r₁ s₁ T} ∩ {T | HasLabeledForest F₂ r₂ s₂ T}) = 0 := by
  rw [show ({T | HasLabeledForest F₁ r₁ s₁ T} ∩ {T | HasLabeledForest F₂ r₂ s₂ T}) = ∅ from
    Set.ext fun T ↦ by simp [not_hasLabeledForest_and_of_not_isValidGluing hnval T]]
  exact measureReal_empty
theorem deakTreeMeasure_real_hasLabeledForest_inter_of_isValidGluing (hn : 2 ≤ n)
    (hval : IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂) (hm₁₂ : (gluedVerts s₁ s₂).card < n)
    (hR₁₂ : (∑ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a) + (gluedVerts s₁ s₂).card + 2 ≤
      n + 2 * Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent) :
    (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
        {T | HasLabeledForest F₂ r₂ s₂ T}) = forestBinomFactor n (gluedVerts s₁ s₂).card
          (Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent)
          (∑ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a) *
        (forestConst (gluedGraph F₁ s₁ F₂ s₂) (gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂) : ℝ) := by
  rw [show ({T | HasLabeledForest F₁ r₁ s₁ T} ∩ {T | HasLabeledForest F₂ r₂ s₂ T}) =
      {T | HasLabeledForest (gluedGraph F₁ s₁ F₂ s₂) (gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂)
        (gluedEmb s₁ s₂) T} from Set.ext (hasLabeledForest_and_iff_of_isValidGluing hval)]
  exact deakTreeMeasure_real_hasLabeledForest hn hm₁₂ _
    ((isValidGluing_def _ _ _ _ _ _).mp hval).1 _ _ hR₁₂
/-- **Repaired Lemma 7** (`\label{forest_cond_prob}`, Eq. (4)). -/
theorem deakTreeMeasure_real_hasLabeledForest_cond (hn : 2 ≤ n)
    (hval : IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂) (hm₁₂ : (gluedVerts s₁ s₂).card < n) (hm₂ : m₂ < n)
    (hR₁₂ : (∑ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a) + (gluedVerts s₁ s₂).card + 2 ≤
      n + 2 * Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent)
    (hpos₂ : 0 < (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ s₂ T}) :
    (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
        {T | HasLabeledForest F₂ r₂ s₂ T}) /
      (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ s₂ T} =
      (forestBinomFactor n (gluedVerts s₁ s₂).card
          (Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent)
          (∑ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a) /
        forestBinomFactor n m₂ (Nat.card F₂.ConnectedComponent) (∑ j, r₂ j)) *
        ((forestConst (gluedGraph F₁ s₁ F₂ s₂) (gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂) : ℝ) /
          (forestConst F₂ r₂ : ℝ)) := by
  have hF₂ := isAcyclic_right_of_gluedGraph ((isValidGluing_def _ _ _ _ _ _).mp hval).1
  have hR₂ : (∑ j, r₂ j) + m₂ + 2 ≤ n + 2 * Nat.card F₂.ConnectedComponent := by
    by_contra! h
    linarith [deakTreeMeasure_real_hasLabeledForest_eq_zero_of_lt hn hm₂ F₂ hF₂ r₂ s₂ h]
  rw [deakTreeMeasure_real_hasLabeledForest_inter_of_isValidGluing hn hval hm₁₂ hR₁₂,
    deakTreeMeasure_real_hasLabeledForest hn hm₂ F₂ hF₂ r₂ s₂ hR₂, mul_div_mul_comm]
end GluingEquivalence

/-! ### 3. Disjoint Specialization (`Disjoint (Set.range s₁) (Set.range s₂)`) -/

section DisjointGluing
variable {n m₁ m₂ : ℕ}
/-- Explicit graph isomorphism `(F₁ ⊕g F₂) ≃g gluedGraph F₁ s₁ F₂ s₂` for disjoint embeddings. -/
noncomputable def gluedSumIsoOfDisjoint (F₁ : SimpleGraph (Fin m₁)) (s₁ : Fin m₁ ↪ Fin n)
    (F₂ : SimpleGraph (Fin m₂)) (s₂ : Fin m₂ ↪ Fin n)
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) : (F₁ ⊕g F₂) ≃g gluedGraph F₁ s₁ F₂ s₂ :=
  let f := Sum.elim (fun i ↦ (exists_gluedEmb_eq_left s₁ s₂ i).choose)
    (fun j ↦ (exists_gluedEmb_eq_right s₁ s₂ j).choose)
  have hf x : gluedEmb s₁ s₂ (f x) = Sum.elim s₁ s₂ x := by
    cases x <;> simp [f, (exists_gluedEmb_eq_left _ _ _).choose_spec,
      (exists_gluedEmb_eq_right _ _ _).choose_spec]
  have hd a b : s₁ a ≠ s₂ b := fun h ↦ Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨b, h.symm⟩
  have hd' a b : s₂ a ≠ s₁ b := (hd b a).symm
  { toEquiv := Equiv.ofBijective f ⟨fun x y h ↦ by
        have hxy : Sum.elim s₁ s₂ x = Sum.elim s₁ s₂ y := by rw [← hf x, ← hf y, h]
        rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
        exacts [congrArg Sum.inl (s₁.injective hxy), absurd hxy (hd i₁ j₂),
          absurd hxy (hd' j₁ i₂), congrArg Sum.inr (s₂.injective hxy)],
      fun a ↦ by rcases mem_gluedVerts.mp (gluedEmb_mem s₁ s₂ a) with ⟨i, hi⟩ | ⟨j, hj⟩
                 exacts [⟨.inl i, (gluedEmb s₁ s₂).injective ((hf (.inl i)).trans hi)⟩,
                   ⟨.inr j, (gluedEmb s₁ s₂).injective ((hf (.inr j)).trans hj)⟩]⟩
    map_rel_iff' := fun {x y} ↦ by
      change (gluedGraph F₁ s₁ F₂ s₂).Adj (f x) (f y) ↔ (F₁ ⊕g F₂).Adj x y
      rw [gluedGraph_adj, hf, hf]; cases x <;> cases y <;> simp [s₁.injective.eq_iff,
        s₂.injective.eq_iff, hd, hd'] }
private lemma ncard_neighborSet_gluedSumIso {F₁ : SimpleGraph (Fin m₁)} {s₁ : Fin m₁ ↪ Fin n}
    {F₂ : SimpleGraph (Fin m₂)} {s₂ : Fin m₂ ↪ Fin n}
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) (x : Fin m₁ ⊕ Fin m₂) :
    ((gluedGraph F₁ s₁ F₂ s₂).neighborSet (gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj x)).ncard =
      Sum.elim (fun i ↦ (F₁.neighborSet i).ncard)
        (fun j ↦ (F₂.neighborSet j).ncard) x := by
  classical
  rw [SimpleGraph.ncard_neighborSet, (gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj).degree_eq x,
    ← SimpleGraph.ncard_neighborSet]; cases x <;> simp [SimpleGraph.neighborSet_sum_inl,
    SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
private lemma gluedTargetDeg_gluedSumIso {F₁ : SimpleGraph (Fin m₁)} {r₁ : Fin m₁ → ℕ}
    {s₁ : Fin m₁ ↪ Fin n} {F₂ : SimpleGraph (Fin m₂)} {r₂ : Fin m₂ → ℕ} {s₂ : Fin m₂ ↪ Fin n}
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) (x : Fin m₁ ⊕ Fin m₂) :
    gluedTargetDeg F₁ r₁ s₁ F₂ r₂ s₂ (gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj x) =
      Sum.elim (fun i ↦ (F₁.neighborSet i).ncard + r₁ i)
        (fun j ↦ (F₂.neighborSet j).ncard + r₂ j) x := by
  rcases x with i | j
  · exact gluedTargetDeg_eq_left (exists_gluedEmb_eq_left s₁ s₂ i).choose_spec.symm
  · have hj := (exists_gluedEmb_eq_right s₁ s₂ j).choose_spec.symm
    exact gluedTargetDeg_eq_right_of_not_mem (fun i hi ↦
      Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, (hi.trans hj.symm).symm⟩) hj
theorem isValidGluing_of_disjoint {F₁ : SimpleGraph (Fin m₁)} (hF₁ : F₁.IsAcyclic)
    (r₁ : Fin m₁ → ℕ) {s₁ : Fin m₁ ↪ Fin n} {F₂ : SimpleGraph (Fin m₂)} (hF₂ : F₂.IsAcyclic)
    (r₂ : Fin m₂ → ℕ) {s₂ : Fin m₂ ↪ Fin n} (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) :
    IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂ := by
  let e := gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj; rw [isValidGluing_def]
  refine ⟨(isAcyclic_sum_iff.mpr ⟨hF₁, hF₂⟩).embedding e.symm.toEmbedding,
    fun i j hij ↦ absurd ⟨j, hij.symm⟩ (Set.disjoint_left.mp hdisj ⟨i, rfl⟩), fun a ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective a; rw [ncard_neighborSet_gluedSumIso, gluedTargetDeg_gluedSumIso]
  cases x <;> exact Nat.le_add_right _ _
theorem card_gluedVerts_of_disjoint {s₁ : Fin m₁ ↪ Fin n} {s₂ : Fin m₂ ↪ Fin n}
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) : (gluedVerts s₁ s₂).card = m₁ + m₂ := by
  simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr
    (gluedSumIsoOfDisjoint (⊥ : SimpleGraph (Fin m₁)) s₁ ⊥ s₂ hdisj).toEquiv).symm
theorem card_connectedComponent_gluedGraph_of_disjoint (F₁ : SimpleGraph (Fin m₁))
    (s₁ : Fin m₁ ↪ Fin n) (F₂ : SimpleGraph (Fin m₂)) (s₂ : Fin m₂ ↪ Fin n)
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) :
    Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent =
      Nat.card F₁.ConnectedComponent + Nat.card F₂.ConnectedComponent := by
  rw [Nat.card_congr ((gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj).symm.connectedComponentEquiv.trans
    (connectedComponentSumEquiv F₁ F₂)), Nat.card_sum]
section
variable (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ) (s₁ : Fin m₁ ↪ Fin n)
variable (F₂ : SimpleGraph (Fin m₂)) (r₂ : Fin m₂ → ℕ) (s₂ : Fin m₂ ↪ Fin n)
theorem gluedRemDeg_gluedSumIsoOfDisjoint (hdisj : Disjoint (Set.range s₁) (Set.range s₂))
    (x : Fin m₁ ⊕ Fin m₂) : gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂
      (gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj x) = Sum.elim r₁ r₂ x := by
  rw [gluedRemDeg_apply, gluedTargetDeg_gluedSumIso, ncard_neighborSet_gluedSumIso]
  cases x <;> simp
theorem gluedGraph_iso_sum_of_disjoint (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) :
    ∃ e : (gluedGraph F₁ s₁ F₂ s₂) ≃g (F₁ ⊕g F₂),
      ∀ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a = Sum.elim r₁ r₂ (e a) :=
  ⟨(gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj).symm, fun a ↦ by
    simpa using gluedRemDeg_gluedSumIsoOfDisjoint F₁ r₁ s₁ F₂ r₂ s₂ hdisj
      ((gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj).symm a)⟩
theorem sum_gluedRemDeg_of_disjoint (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) :
    ∑ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a = (∑ i, r₁ i) + (∑ j, r₂ j) := by
  rw [← Fintype.sum_equiv (gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj).toEquiv (Sum.elim r₁ r₂)
    _ (fun x ↦ (gluedRemDeg_gluedSumIsoOfDisjoint F₁ r₁ s₁ F₂ r₂ s₂ hdisj x).symm),
    Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
/-- **Remark 3** (`main.tex:367`): for disjoint embeddings, `forestConst` factors
multiplicatively. -/
theorem forestConst_gluedGraph_of_disjoint (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) :
    forestConst (gluedGraph F₁ s₁ F₂ s₂) (gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂) =
      forestConst F₁ r₁ * forestConst F₂ r₂ := by
  rw [← forestConst_disjointUnion F₁ F₂ r₁ r₂]
  exact (forestConst_iso (gluedSumIsoOfDisjoint F₁ s₁ F₂ s₂ hdisj)
    (fun x ↦ (gluedRemDeg_gluedSumIsoOfDisjoint _ _ _ _ _ _ hdisj x).symm)).symm
end
theorem deakTreeMeasure_real_hasLabeledForest_inter_of_disjoint (hn : 2 ≤ n)
    (F₁ : SimpleGraph (Fin m₁)) (hF₁ : F₁.IsAcyclic) (r₁ : Fin m₁ → ℕ) (s₁ : Fin m₁ ↪ Fin n)
    (F₂ : SimpleGraph (Fin m₂)) (hF₂ : F₂.IsAcyclic) (r₂ : Fin m₂ → ℕ) (s₂ : Fin m₂ ↪ Fin n)
    (hdisj : Disjoint (Set.range s₁) (Set.range s₂)) (hm : m₁ + m₂ < n)
    (hR : (∑ i, r₁ i) + (∑ j, r₂ j) + (m₁ + m₂) + 2 ≤
      n + 2 * (Nat.card F₁.ConnectedComponent + Nat.card F₂.ConnectedComponent)) :
    (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
        {T | HasLabeledForest F₂ r₂ s₂ T}) =
      forestBinomFactor n (m₁ + m₂)
          (Nat.card F₁.ConnectedComponent + Nat.card F₂.ConnectedComponent)
          ((∑ i, r₁ i) + (∑ j, r₂ j)) * (forestConst F₁ r₁ : ℝ) * (forestConst F₂ r₂ : ℝ) := by
  have hc := card_gluedVerts_of_disjoint hdisj
  have hs := sum_gluedRemDeg_of_disjoint F₁ r₁ s₁ F₂ r₂ s₂ hdisj
  have hcc := card_connectedComponent_gluedGraph_of_disjoint F₁ s₁ F₂ s₂ hdisj
  rw [deakTreeMeasure_real_hasLabeledForest_inter_of_isValidGluing hn
      (isValidGluing_of_disjoint hF₁ r₁ hF₂ r₂ hdisj) (by rwa [hc]) (by rw [hs, hcc, hc]; exact hR),
    forestConst_gluedGraph_of_disjoint _ _ _ _ _ _ hdisj, hcc, hs, hc, Nat.cast_mul, mul_assoc]
end DisjointGluing

/-! ### 4. Pattern Invariance and Remark 4 Asymptotic Bounds -/

section Remark4Bounds
section
variable {n m m₁ m₂ : ℕ}
private lemma exists_gluedEmb_trans (p₁ : Fin m₁ ↪ Fin m) (p₂ : Fin m₂ ↪ Fin m)
    (σ : Fin m ↪ Fin n) (a : Fin (gluedVerts (p₁.trans σ) (p₂.trans σ)).card) :
    ∃ b, σ (gluedEmb p₁ p₂ b) = gluedEmb (p₁.trans σ) (p₂.trans σ) a := by
  rcases mem_gluedVerts.mp (gluedEmb_mem (p₁.trans σ) (p₂.trans σ) a) with ⟨i, h⟩ | ⟨j, h⟩
  exacts [let ⟨b, hb⟩ := exists_gluedEmb_eq_left p₁ p₂ i; ⟨b, by simp [hb, ← h]⟩,
    let ⟨b, hb⟩ := exists_gluedEmb_eq_right p₁ p₂ j; ⟨b, by simp [hb, ← h]⟩]
/-- Post-composing a gluing pattern `(p₁, p₂)` by `σ : Fin m ↪ Fin n` preserves `gluedGraph`. -/
noncomputable def gluedGraphTransIso (F₁ : SimpleGraph (Fin m₁)) (p₁ : Fin m₁ ↪ Fin m)
    (F₂ : SimpleGraph (Fin m₂)) (p₂ : Fin m₂ ↪ Fin m) (σ : Fin m ↪ Fin n) :
    gluedGraph F₁ (p₁.trans σ) F₂ (p₂.trans σ) ≃g gluedGraph F₁ p₁ F₂ p₂ :=
  let f a := (exists_gluedEmb_trans p₁ p₂ σ a).choose
  have hf a : σ (gluedEmb p₁ p₂ (f a)) = gluedEmb (p₁.trans σ) (p₂.trans σ) a :=
    (exists_gluedEmb_trans p₁ p₂ σ a).choose_spec
  { toEquiv := Equiv.ofBijective f ⟨fun _ _ h ↦ (gluedEmb _ _).injective (by rw [← hf, ← hf, h]),
      fun b ↦ have ⟨a, ha⟩ : ∃ a, gluedEmb (p₁.trans σ) (p₂.trans σ) a = σ (gluedEmb p₁ p₂ b) :=
        Set.mem_range.mp (by rw [range_gluedEmb]; rcases mem_gluedVerts.mp (gluedEmb_mem p₁ p₂ b)
          with ⟨i, h⟩ | ⟨j, h⟩ <;> simp [← h])
        ⟨a, (gluedEmb p₁ p₂).injective (σ.injective ((hf a).trans ha))⟩⟩
    map_rel_iff' := fun {a b} ↦ by
      change (gluedGraph F₁ p₁ F₂ p₂).Adj (f a) (f b) ↔ _
      simp only [gluedGraph_adj, Function.Embedding.trans_apply]
      constructor <;> rintro (⟨i, j, hi, hj, e⟩ | ⟨i, j, hi, hj, e⟩)
      exacts [.inl ⟨i, j, by rw [hi, hf], by rw [hj, hf], e⟩, .inr ⟨i, j, by rw [hi, hf],
          by rw [hj, hf], e⟩, .inl ⟨i, j, σ.injective (hi.trans (hf a).symm),
          σ.injective (hj.trans (hf b).symm), e⟩, .inr ⟨i, j, σ.injective (hi.trans (hf a).symm),
          σ.injective (hj.trans (hf b).symm), e⟩] }
theorem card_gluedVerts_trans (p₁ : Fin m₁ ↪ Fin m) (p₂ : Fin m₂ ↪ Fin m) (σ : Fin m ↪ Fin n) :
    (gluedVerts (p₁.trans σ) (p₂.trans σ)).card = (gluedVerts p₁ p₂).card := by
  simpa [Fintype.card_fin] using Fintype.card_congr
    (gluedGraphTransIso (⊥ : SimpleGraph (Fin m₁)) p₁ ⊥ p₂ σ).toEquiv
theorem card_connectedComponent_gluedGraph_trans (F₁ : SimpleGraph (Fin m₁))
    (p₁ : Fin m₁ ↪ Fin m) (F₂ : SimpleGraph (Fin m₂)) (p₂ : Fin m₂ ↪ Fin m) (σ : Fin m ↪ Fin n) :
    Nat.card (gluedGraph F₁ (p₁.trans σ) F₂ (p₂.trans σ)).ConnectedComponent =
      Nat.card (gluedGraph F₁ p₁ F₂ p₂).ConnectedComponent :=
  Nat.card_congr (gluedGraphTransIso F₁ p₁ F₂ p₂ σ).connectedComponentEquiv
section
variable (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ) (p₁ : Fin m₁ ↪ Fin m)
variable (F₂ : SimpleGraph (Fin m₂)) (r₂ : Fin m₂ → ℕ) (p₂ : Fin m₂ ↪ Fin m) (σ : Fin m ↪ Fin n)
private lemma gluedTargetDeg_trans_eq (a : Fin (gluedVerts (p₁.trans σ) (p₂.trans σ)).card) :
    gluedTargetDeg F₁ r₁ (p₁.trans σ) F₂ r₂ (p₂.trans σ) a =
      gluedTargetDeg F₁ r₁ p₁ F₂ r₂ p₂ (gluedGraphTransIso F₁ p₁ F₂ p₂ σ a) := by
  let b := (exists_gluedEmb_trans p₁ p₂ σ a).choose
  have ha : σ (gluedEmb p₁ p₂ b) = gluedEmb (p₁.trans σ) (p₂.trans σ) a :=
    (exists_gluedEmb_trans p₁ p₂ σ a).choose_spec
  change _ = gluedTargetDeg F₁ r₁ p₁ F₂ r₂ p₂ b
  by_cases h₁ : ∃ i, (p₁.trans σ) i = gluedEmb (p₁.trans σ) (p₂.trans σ) a
  · obtain ⟨i, hi⟩ := h₁
    have hi' : p₁ i = gluedEmb p₁ p₂ b :=
      σ.injective (by rw [← Function.Embedding.trans_apply, hi, ← ha])
    rw [gluedTargetDeg_eq_left hi, gluedTargetDeg_eq_left hi']
  · push Not at h₁; have h₁' i (hi : p₁ i = _) : False :=
      h₁ i (by rw [Function.Embedding.trans_apply, hi, ha])
    rcases mem_gluedVerts.mp (gluedEmb_mem (p₁.trans σ) (p₂.trans σ) a) with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact absurd hi (h₁ i)
    · have hj' : p₂ j = gluedEmb p₁ p₂ b :=
        σ.injective (by rw [← Function.Embedding.trans_apply, hj, ← ha])
      rw [gluedTargetDeg_eq_right_of_not_mem h₁ hj, gluedTargetDeg_eq_right_of_not_mem h₁' hj']
private lemma gluedRemDeg_trans_eq (a : Fin (gluedVerts (p₁.trans σ) (p₂.trans σ)).card) :
    gluedRemDeg F₁ r₁ (p₁.trans σ) F₂ r₂ (p₂.trans σ) a =
      gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂ (gluedGraphTransIso F₁ p₁ F₂ p₂ σ a) := by
  classical
  rw [gluedRemDeg_apply, gluedRemDeg_apply, gluedTargetDeg_trans_eq, SimpleGraph.ncard_neighborSet,
    SimpleGraph.ncard_neighborSet, (gluedGraphTransIso F₁ p₁ F₂ p₂ σ).degree_eq a]
theorem isValidGluing_trans_iff :
    IsValidGluing F₁ r₁ (p₁.trans σ) F₂ r₂ (p₂.trans σ) ↔ IsValidGluing F₁ r₁ p₁ F₂ r₂ p₂ := by
  classical
  let e := gluedGraphTransIso F₁ p₁ F₂ p₂ σ; simp only [isValidGluing_def]
  refine and_congr ⟨fun h ↦ h.embedding e.symm.toEmbedding, fun h ↦ h.embedding e.toEmbedding⟩
    (and_congr ⟨fun h i j hij ↦ h i j (by simp [hij]), fun h i j hij ↦ h i j (σ.injective hij)⟩
      ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩)
  · obtain ⟨a, rfl⟩ := e.surjective b; rw [SimpleGraph.ncard_neighborSet, e.degree_eq a,
      ← SimpleGraph.ncard_neighborSet, ← gluedTargetDeg_trans_eq]; exact h a
  · rw [SimpleGraph.ncard_neighborSet, ← e.degree_eq a, ← SimpleGraph.ncard_neighborSet,
      gluedTargetDeg_trans_eq]; exact h (e a)
theorem sum_gluedRemDeg_trans : ∑ a, gluedRemDeg F₁ r₁ (p₁.trans σ) F₂ r₂ (p₂.trans σ) a =
    ∑ b, gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂ b := Fintype.sum_equiv
  (gluedGraphTransIso F₁ p₁ F₂ p₂ σ).toEquiv _ _ (gluedRemDeg_trans_eq F₁ r₁ p₁ F₂ r₂ p₂ σ)
theorem forestConst_gluedGraph_trans :
    forestConst (gluedGraph F₁ (p₁.trans σ) F₂ (p₂.trans σ))
        (gluedRemDeg F₁ r₁ (p₁.trans σ) F₂ r₂ (p₂.trans σ)) =
      forestConst (gluedGraph F₁ p₁ F₂ p₂) (gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂) :=
  forestConst_iso (gluedGraphTransIso F₁ p₁ F₂ p₂ σ) (gluedRemDeg_trans_eq F₁ r₁ p₁ F₂ r₂ p₂ σ)
end
end

private lemma two_mul_cc_plus_le {m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (h : forestConst F r ≠ 0) : 2 * Nat.card F.ConnectedComponent ≤ (∑ i, r i) + m := by
  simpa only [Fintype.card_fin] using
    two_mul_card_connectedComponent_le_of_forestConst_ne_zero F r h
private lemma forestBinomFactor_pos {n m c R : ℕ} (hn : 2 ≤ n) (hm : m < n)
    (hR : R + m + 2 ≤ n + 2 * c) : 0 < forestBinomFactor n m c R := by
  rw [forestBinomFactor_def]
  have := Nat.choose_pos (by omega : n + 2 * c - R - m - 2 ≤ 3 * n + 2 * c - R - 3 * m - 3)
  have := Nat.choose_pos (by omega : n - 2 ≤ 3 * n - 3); positivity
private lemma exists_pos_const_le_forestBinomFactor {m c R : ℕ} (hcm : c ≤ m)
    (hRmc : 2 * c ≤ R + m) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      c₀ * (n : ℝ) ^ ((c : ℤ) - m) ≤ forestBinomFactor n m c R := by
  obtain ⟨C, N₀, hN₀⟩ := forestBinomFactor_asymptotic_two_terms hcm hRmc
  set L : ℝ := (4 : ℝ) ^ m / (3 : ℝ) ^ (R + 3 * m - 2 * c); set K := forestLinearCoeff m c R
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (L * |K| + |C|) / L + 1)
  refine ⟨L / 2, by positivity, max N₀ (max N₁ 2), by omega, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set p := (n : ℝ) ^ ((c : ℤ) - m); have hp : 0 < p := zpow_pos hnpos _
  have h2 : (n : ℝ) ^ ((c : ℤ) - m - 2) ≤ p * (n : ℝ)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hnpos.ne', ← zpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by decide)) hp.le
  have hK : -(L * |K| * (p * (n : ℝ)⁻¹)) ≤ L * p * (K / n) := by
    rw [show -(L * |K| * (p * (n : ℝ)⁻¹)) = L * p * (-|K| / n) by ring]; gcongr; exact neg_abs_le K
  have hC : C * (n : ℝ) ^ ((c : ℤ) - m - 2) ≤ |C| * (p * (n : ℝ)⁻¹) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (by gcongr)
  have hle : (L * |K| + |C|) * (n : ℝ)⁻¹ ≤ L / 2 := by
    have hlt : 2 * (L * |K| + |C|) / L < n :=
      (lt_add_one _).trans (hN₁.trans_le (Nat.cast_le.mpr (by omega)))
    rw [← div_eq_mul_inv, div_le_iff₀ hnpos]
    nlinarith [(div_lt_iff₀ (by positivity : 0 < L)).mp hlt]
  nlinarith [(abs_sub_le_iff.mp (hN₀ n (le_trans (le_max_left _ _) hn))).2,
    mul_le_mul_of_nonneg_right hle hp.le]
private lemma deakTreeMeasure_real_pattern_inter {n m m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ) (p₁ : Fin m₁ ↪ Fin m) (F₂ : SimpleGraph (Fin m₂))
    (r₂ : Fin m₂ → ℕ) (p₂ : Fin m₂ ↪ Fin m) (σ : Fin m ↪ Fin n)
    (hval : IsValidGluing F₁ r₁ p₁ F₂ r₂ p₂) (hm : (gluedVerts p₁ p₂).card < n)
    (hR : (∑ a, gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂ a) + (gluedVerts p₁ p₂).card + 2 ≤
      n + 2 * Nat.card (gluedGraph F₁ p₁ F₂ p₂).ConnectedComponent) :
    (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ (p₁.trans σ) T} ∩
        {T | HasLabeledForest F₂ r₂ (p₂.trans σ) T}) = forestBinomFactor n (gluedVerts p₁ p₂).card
          (Nat.card (gluedGraph F₁ p₁ F₂ p₂).ConnectedComponent)
          (∑ a, gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂ a) *
        (forestConst (gluedGraph F₁ p₁ F₂ p₂) (gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂) : ℝ) := by
  rw [deakTreeMeasure_real_hasLabeledForest_inter_of_isValidGluing hn
      ((isValidGluing_trans_iff _ _ _ _ _ _ σ).mpr hval) (by rwa [card_gluedVerts_trans])
      (by rwa [sum_gluedRemDeg_trans, card_connectedComponent_gluedGraph_trans,
        card_gluedVerts_trans]), card_connectedComponent_gluedGraph_trans,
    sum_gluedRemDeg_trans, forestConst_gluedGraph_trans, card_gluedVerts_trans]

/-- **Remark 4** (`\label{cond_exp_order}`): uniform-in-`σ` pattern conditional bound. -/
theorem exists_const_pattern_cond_le {m m₁ m₂ : ℕ} (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ)
    (p₁ : Fin m₁ ↪ Fin m) (F₂ : SimpleGraph (Fin m₂)) (r₂ : Fin m₂ → ℕ) (p₂ : Fin m₂ ↪ Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ (p₁.trans σ) T} ∩
          {T | HasLabeledForest F₂ r₂ (p₂.trans σ) T}) /
        (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ (p₂.trans σ) T} ≤
        C * (n : ℝ) ^ ((m₂ : ℤ) - ((gluedVerts p₁ p₂).card : ℤ) +
          (Nat.card (gluedGraph F₁ p₁ F₂ p₂).ConnectedComponent : ℤ) -
          (Nat.card F₂.ConnectedComponent : ℤ)) := by
  by_cases hval : IsValidGluing F₁ r₁ p₁ F₂ r₂ p₂
  swap
  · exact ⟨0, le_rfl, 2, le_rfl, fun n hn _ σ ↦ by rw [zero_mul,
      deakTreeMeasure_real_hasLabeledForest_inter_eq_zero_of_not_isValidGluing hn
        fun h ↦ hval ((isValidGluing_trans_iff _ _ _ _ _ _ σ).mp h), zero_div]⟩
  let g := gluedGraph F₁ p₁ F₂ p₂; let r₁₂ := gluedRemDeg F₁ r₁ p₁ F₂ r₂ p₂
  let m₁₂ := (gluedVerts p₁ p₂).card; let c₁₂ := Nat.card g.ConnectedComponent
  let R₁₂ := ∑ a, r₁₂ a; let c₂ := Nat.card F₂.ConnectedComponent; let R₂ := ∑ j, r₂ j
  have hF₂ := isAcyclic_right_of_gluedGraph ((isValidGluing_def _ _ _ _ _ _).mp hval).1
  by_cases hH : forestConst g r₁₂ = 0 ∨ forestConst F₂ r₂ = 0
  · refine ⟨0, le_rfl, max (R₁₂ + m₁₂ + 2) (max (R₂ + m₂ + 2) 2), by omega, fun n hn _ σ ↦ ?_⟩
    rcases hH with h | h
    · rw [deakTreeMeasure_real_pattern_inter hn F₁ r₁ p₁ F₂ r₂ p₂ σ hval (by change m₁₂ < n; omega)
        (by change R₁₂ + m₁₂ + 2 ≤ n + 2 * c₁₂; omega), show forestConst g r₁₂ = 0 from h]; simp
    · rw [deakTreeMeasure_real_hasLabeledForest hn (by omega) F₂ hF₂ r₂ _ (by omega), h]; simp
  push Not at hH; obtain ⟨hH₁₂, hH₂⟩ := hH
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp (forestBinomFactor_isBigO (card_connectedComponent_le g)
    (two_mul_cc_plus_le g r₁₂ hH₁₂)); obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC₁
  obtain ⟨c₀, hc₀, N₂, hN₂, hc₀_le⟩ := exists_pos_const_le_forestBinomFactor
    (card_connectedComponent_le F₂) (two_mul_cc_plus_le F₂ r₂ hH₂)
  refine ⟨max C₁ 0 * ((forestConst g r₁₂ : ℝ) / (c₀ * (forestConst F₂ r₂ : ℝ))), by positivity,
    max N₁ (max N₂ (max (R₁₂ + m₁₂ + 2) (max (R₂ + m₂ + 2) 2))), by omega, fun n hn _ σ ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [deakTreeMeasure_real_pattern_inter hn F₁ r₁ p₁ F₂ r₂ p₂ σ hval (by change m₁₂ < n; omega)
      (by change R₁₂ + m₁₂ + 2 ≤ n + 2 * c₁₂; omega),
    deakTreeMeasure_real_hasLabeledForest hn (by omega) F₂ hF₂ r₂ _ (by omega), mul_div_mul_comm]
  have hb := hN₁ n (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos _)] at hb
  have hnum : forestBinomFactor n m₁₂ c₁₂ R₁₂ ≤ max C₁ 0 * (n : ℝ) ^ ((c₁₂ : ℤ) - m₁₂) :=
    (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  refine (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum (mul_pos hc₀
    (zpow_pos hnpos _)) (hc₀_le n (by omega))) (by positivity)).trans_eq ?_
  rw [show (n : ℝ) ^ ((m₂ : ℤ) - m₁₂ + c₁₂ - c₂) = (n : ℝ) ^ ((c₁₂ : ℤ) - m₁₂) /
    (n : ℝ) ^ ((c₂ : ℤ) - m₂) by rw [← zpow_sub₀ hnpos.ne']; congr 1; ring]; ring

/-- Product-form pattern-uniform bound corresponding to `exists_const_pattern_cond_le`. -/
theorem exists_const_pattern_inter_le {m m₁ m₂ : ℕ} (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ)
    (p₁ : Fin m₁ ↪ Fin m) (F₂ : SimpleGraph (Fin m₂)) (r₂ : Fin m₂ → ℕ) (p₂ : Fin m₂ ↪ Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ (p₁.trans σ) T} ∩
          {T | HasLabeledForest F₂ r₂ (p₂.trans σ) T}) ≤
        C * (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ (p₂.trans σ) T} *
          (n : ℝ) ^ ((m₂ : ℤ) - ((gluedVerts p₁ p₂).card : ℤ) +
            (Nat.card (gluedGraph F₁ p₁ F₂ p₂).ConnectedComponent : ℤ) -
            (Nat.card F₂.ConnectedComponent : ℤ)) := by
  obtain ⟨C, hC, N, hN, hbound⟩ := exists_const_pattern_cond_le F₁ r₁ p₁ F₂ r₂ p₂
  refine ⟨C, hC, N, hN, fun n hn hnN σ ↦ ?_⟩
  by_cases h0 : (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ (p₂.trans σ) T} = 0
  · rw [h0, mul_zero, zero_mul]; exact (measureReal_mono Set.inter_subset_right).trans h0.le
  · have hb := hbound n hn hnN σ
    rwa [div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)), mul_right_comm] at hb

/-- Asymptotic `=O[atTop]` statement of **Remark 4** (`\label{cond_exp_order}`). -/
theorem pattern_cond_exp_isBigO {m m₁ m₂ : ℕ} (F₁ : SimpleGraph (Fin m₁)) (r₁ : Fin m₁ → ℕ)
    (p₁ : Fin m₁ ↪ Fin m) (F₂ : SimpleGraph (Fin m₂)) (r₂ : Fin m₂ → ℕ) (p₂ : Fin m₂ ↪ Fin m)
    (σ : ∀ n, Fin m ↪ Fin n) :
    (fun n : ℕ ↦ if hn : 2 ≤ n then
        (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ (p₁.trans (σ n)) T} ∩
            {T | HasLabeledForest F₂ r₂ (p₂.trans (σ n)) T}) /
          (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ (p₂.trans (σ n)) T}
      else 0) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((m₂ : ℤ) - ((gluedVerts p₁ p₂).card : ℤ) +
        (Nat.card (gluedGraph F₁ p₁ F₂ p₂).ConnectedComponent : ℤ) -
        (Nat.card F₂.ConnectedComponent : ℤ)) := by
  obtain ⟨C, _, N, _, hbound⟩ := exists_const_pattern_cond_le F₁ r₁ p₁ F₂ r₂ p₂
  refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨max N 2, fun n hn ↦ ?_⟩⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [dite_eq_left hn2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    measureReal_nonneg measureReal_nonneg), abs_of_pos (zpow_pos hnpos _)]
  exact hbound n hn2 (le_trans (le_max_left _ _) hn) (σ n)

/-- Uniform-in-`(s₁, s₂)` conditional-minus-unconditional product bound for disjoint forests. -/
theorem exists_const_glued_inter_sub_mul_le {m₁ m₂ : ℕ} (F₁ : SimpleGraph (Fin m₁))
    (hF₁ : F₁.IsAcyclic) (r₁ : Fin m₁ → ℕ) (F₂ : SimpleGraph (Fin m₂)) (hF₂ : F₂.IsAcyclic)
    (r₂ : Fin m₂ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      ∀ (s₁ : Fin m₁ ↪ Fin n) (s₂ : Fin m₂ ↪ Fin n), Disjoint (Set.range s₁) (Set.range s₂) →
        |(deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
              {T | HasLabeledForest F₂ r₂ s₂ T}) -
            (deakTreeMeasure n hn).real {T | HasLabeledForest F₁ r₁ s₁ T} *
              (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ s₂ T}| ≤
          C * (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ s₂ T} *
            (n : ℝ) ^ ((Nat.card F₁.ConnectedComponent : ℤ) - (m₁ : ℤ) - 1) := by
  let c₁ := Nat.card F₁.ConnectedComponent; let c₂ := Nat.card F₂.ConnectedComponent
  let R₁ := ∑ i : Fin m₁, r₁ i; let R₂ := ∑ j : Fin m₂, r₂ j
  by_cases hH : forestConst F₁ r₁ = 0 ∨ forestConst F₂ r₂ = 0
  · refine ⟨0, le_rfl, R₁ + R₂ + m₁ + m₂ + 3, by omega, fun n hn _ s₁ s₂ hdisj ↦ ?_⟩
    rw [deakTreeMeasure_real_hasLabeledForest_inter_of_disjoint hn F₁ hF₁ r₁ s₁ F₂ hF₂ r₂ s₂
        hdisj (by omega) (by omega),
      deakTreeMeasure_real_hasLabeledForest hn (by omega) F₁ hF₁ r₁ s₁ (by omega),
      deakTreeMeasure_real_hasLabeledForest hn (by omega) F₂ hF₂ r₂ s₂ (by omega)]
    rcases hH with h | h <;> simp [h]
  push Not at hH; obtain ⟨hH₁, hH₂⟩ := hH
  obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp (forestBinomFactor_cond_sub_isBigO
    (card_connectedComponent_le F₁) (two_mul_cc_plus_le F₁ r₁ hH₁)
    (card_connectedComponent_le F₂) (two_mul_cc_plus_le F₂ r₂ hH₂))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  refine ⟨max C₀ 0 * (forestConst F₁ r₁ : ℝ), by positivity, max N₀ (R₁ + R₂ + m₁ + m₂ + 3),
    by omega, fun n hn hnN s₁ s₂ hdisj ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [deakTreeMeasure_real_hasLabeledForest_inter_of_disjoint hn F₁ hF₁ r₁ s₁ F₂ hF₂ r₂ s₂
      hdisj (by omega) (by omega),
    deakTreeMeasure_real_hasLabeledForest hn (by omega) F₁ hF₁ r₁ s₁ (by omega),
    deakTreeMeasure_real_hasLabeledForest hn (by omega) F₂ hF₂ r₂ s₂ (by omega)]
  have hf₂_pos : 0 < forestBinomFactor n m₂ c₂ R₂ := forestBinomFactor_pos hn (by omega) (by omega)
  let f₁₂ := forestBinomFactor n (m₁ + m₂) (c₁ + c₂) (R₁ + R₂)
  let f₁ := forestBinomFactor n m₁ c₁ R₁; let f₂ := forestBinomFactor n m₂ c₂ R₂
  rw [show f₁₂ * (forestConst F₁ r₁ : ℝ) * (forestConst F₂ r₂ : ℝ) -
      f₁ * (forestConst F₁ r₁ : ℝ) * (f₂ * (forestConst F₂ r₂ : ℝ)) = (forestConst F₁ r₁ : ℝ) *
      (f₂ * (forestConst F₂ r₂ : ℝ)) * (f₁₂ / f₂ - f₁) by
        dsimp only [f₁₂, f₁, f₂]; field_simp [hf₂_pos.ne'],
    abs_mul, abs_of_nonneg (by positivity)]
  have hb := hN₀ n (le_trans (le_max_left _ _) hnN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos _)] at hb
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (zpow_pos hnpos _).le)) (by positivity)).trans_eq (by ring)

/-- **Remark 4** (`\label{cond_exp_diff_order}`): uniform quotient difference bound. -/
theorem exists_const_glued_cond_sub_le {m₁ m₂ : ℕ} (F₁ : SimpleGraph (Fin m₁)) (hF₁ : F₁.IsAcyclic)
    (r₁ : Fin m₁ → ℕ) (F₂ : SimpleGraph (Fin m₂)) (hF₂ : F₂.IsAcyclic) (r₂ : Fin m₂ → ℕ)
    (hH₂ : forestConst F₂ r₂ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      ∀ (s₁ : Fin m₁ ↪ Fin n) (s₂ : Fin m₂ ↪ Fin n), Disjoint (Set.range s₁) (Set.range s₂) →
        |(deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
                {T | HasLabeledForest F₂ r₂ s₂ T}) /
              (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ s₂ T} -
            (deakTreeMeasure n hn).real {T | HasLabeledForest F₁ r₁ s₁ T}| ≤
          C * (n : ℝ) ^ ((Nat.card F₁.ConnectedComponent : ℤ) - (m₁ : ℤ) - 1) := by
  obtain ⟨C, hC, N, _, hbound⟩ := exists_const_glued_inter_sub_mul_le F₁ hF₁ r₁ F₂ hF₂ r₂
  have hRmc₂ := two_mul_cc_plus_le F₂ r₂ hH₂
  refine ⟨C, hC, max N ((∑ j, r₂ j) + m₂ + 2), by omega, fun n hn hnN s₁ s₂ hdisj ↦ ?_⟩
  have hP₂_pos : 0 < (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ s₂ T} := by
    rw [deakTreeMeasure_real_hasLabeledForest hn (by omega) F₂ hF₂ r₂ s₂ (by omega)]
    exact mul_pos (forestBinomFactor_pos hn (by omega) (by omega))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH₂))
  rw [← mul_div_cancel_right₀ ((deakTreeMeasure n hn).real {T | HasLabeledForest F₁ r₁ s₁ T})
      hP₂_pos.ne', ← sub_div, abs_div, abs_of_pos hP₂_pos, div_le_iff₀ hP₂_pos]
  exact (hbound n hn (le_trans (le_max_left _ _) hnN) s₁ s₂ hdisj).trans_eq (by ring)

/-- Asymptotic `=O[atTop]` statement of **Remark 4** (`\label{cond_exp_diff_order}`). -/
theorem disjoint_forest_cond_sub_isBigO {m₁ m₂ : ℕ} (F₁ : SimpleGraph (Fin m₁)) (hF₁ : F₁.IsAcyclic)
    (r₁ : Fin m₁ → ℕ) (F₂ : SimpleGraph (Fin m₂)) (hF₂ : F₂.IsAcyclic) (r₂ : Fin m₂ → ℕ)
    (hH₂ : forestConst F₂ r₂ ≠ 0) (s₁ : ∀ n, Fin m₁ ↪ Fin n) (s₂ : ∀ n, Fin m₂ ↪ Fin n)
    (hdisj : ∀ᶠ n in atTop, Disjoint (Set.range (s₁ n)) (Set.range (s₂ n))) :
    (fun n : ℕ ↦ if hn : 2 ≤ n then
        (deakTreeMeasure n hn).real ({T | HasLabeledForest F₁ r₁ (s₁ n) T} ∩
            {T | HasLabeledForest F₂ r₂ (s₂ n) T}) /
          (deakTreeMeasure n hn).real {T | HasLabeledForest F₂ r₂ (s₂ n) T} -
        (deakTreeMeasure n hn).real {T | HasLabeledForest F₁ r₁ (s₁ n) T}
      else 0) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((Nat.card F₁.ConnectedComponent : ℤ) - (m₁ : ℤ) - 1) := by
  obtain ⟨C, _, N, _, hbound⟩ := exists_const_glued_cond_sub_le F₁ hF₁ r₁ F₂ hF₂ r₂ hH₂
  refine isBigO_iff.mpr ⟨C, ?_⟩; filter_upwards [hdisj, eventually_ge_atTop (max N 2)] with n hd hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [dite_eq_left hn2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos _)]
  exact hbound n hn2 (le_trans (le_max_left _ _) hn) (s₁ n) (s₂ n) hd
end Remark4Bounds

/-! ### 5. Section 4 Counterexamples -/

section NoteWitnesses
/-- The `n^{deg - 1}` coefficient written in Remark 4 (`main.tex:387–390`) for `P(n; x₁..x₆)`. -/
@[expose] noncomputable def deakPolyPCoeff (x₁ x₂ x₃ x₄ x₅ x₆ : ℝ) : ℝ :=
  (x₁ + x₄ + x₂ + x₅ - x₃ - x₆ + 3) * (x₁ - x₄ + x₂ - x₅ - x₃ + x₆) / 2 +
    (2 * (x₂ + x₅) - x₃ - x₆ + 1) * (2 * (x₂ - x₅) - x₃ + x₆) / 4
theorem deakPolyPCoeff_def (x₁ x₂ x₃ x₄ x₅ x₆ : ℝ) : deakPolyPCoeff x₁ x₂ x₃ x₄ x₅ x₆ =
    (x₁ + x₄ + x₂ + x₅ - x₃ - x₆ + 3) * (x₁ - x₄ + x₂ - x₅ - x₃ + x₆) / 2 +
      (2 * (x₂ + x₅) - x₃ - x₆ + 1) * (2 * (x₂ - x₅) - x₃ + x₆) / 4 := rfl
private def errS1 : Fin 2 ↪ Fin 6 := ⟨![0, 1], by decide⟩
private def errS2 : Fin 2 ↪ Fin 6 := ⟨![0, 2], by decide⟩
private abbrev errK : SimpleGraph (Fin 2) := ⊤
private abbrev errG := gluedGraph errK errS1 errK errS2
private lemma errGluedVerts_eq : gluedVerts errS1 errS2 = ({0, 1, 2} : Finset (Fin 6)) := by decide
private lemma errV_eq : (gluedVerts errS1 errS2).card = 3 := by rw [errGluedVerts_eq]; decide
private lemma errGluedEmb_eq (a : Fin (gluedVerts errS1 errS2).card) :
    (gluedEmb errS1 errS2 a : ℕ) = a.1 := by
  have hc := errV_eq; rw [gluedEmb_def]; let e := (gluedVerts errS1 errS2).orderEmbOfFin rfl
  have hm i : (e i : ℕ) ≤ 2 := by
    have h : e i ∈ ({0, 1, 2} : Finset (Fin 6)) :=
      errGluedVerts_eq ▸ Finset.orderEmbOfFin_mem _ rfl _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h; omega
  have h01 : (e ⟨0, by omega⟩ : ℕ) < e ⟨1, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by decide))
  have h12 : (e ⟨1, by omega⟩ : ℕ) < e ⟨2, by omega⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by decide))
  have h2 := hm ⟨2, by omega⟩; rcases a with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    [change (e ⟨0, _⟩ : ℕ) = 0; change (e ⟨1, _⟩ : ℕ) = 1; change (e ⟨2, _⟩ : ℕ) = 2] <;> omega
private lemma errG_adj (a b : Fin (gluedVerts errS1 errS2).card) :
    errG.Adj a b ↔ (a.1 = 0 ∧ b.1 ≠ 0) ∨ (b.1 = 0 ∧ a.1 ≠ 0) := by
  have ha := errGluedEmb_eq a; have hb := errGluedEmb_eq b; have hc := errV_eq; rw [gluedGraph_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, j, hi, hj, hij⟩ | ⟨i, j, hi, hj, hij⟩) <;>
      have hi' := (congrArg Fin.val hi).trans ha <;> have hj' := (congrArg Fin.val hj).trans hb <;>
      fin_cases i <;> fin_cases j <;> simp [errS1, errS2] at hi' hj' hij <;> omega
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> [rcases (by omega : b.1 = 1 ∨ b.1 = 2) with h | h;
      rcases (by omega : a.1 = 1 ∨ a.1 = 2) with h | h]
    exacts [.inl ⟨0, 1, Fin.ext (ha.trans h0).symm, Fin.ext (hb.trans h).symm, by decide⟩,
      .inr ⟨0, 1, Fin.ext (ha.trans h0).symm, Fin.ext (hb.trans h).symm, by decide⟩,
      .inl ⟨1, 0, Fin.ext (ha.trans h).symm, Fin.ext (hb.trans h0).symm, by decide⟩,
      .inr ⟨1, 0, Fin.ext (ha.trans h).symm, Fin.ext (hb.trans h0).symm, by decide⟩]
private lemma isTree_of_edgeSet {m : ℕ} {G : SimpleGraph (Fin m)} (hconn : G.Connected)
    (s : Finset (Sym2 (Fin m))) (hed : G.edgeSet = s) (hc : s.card + 1 = m) : G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, hed, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.card_fin]; exact ⟨hconn, hc⟩
private lemma errG_isTree : errG.IsTree := by
  have hc := errV_eq; let v0 : Fin (gluedVerts errS1 errS2).card := ⟨0, by omega⟩
  let _ : Nonempty (Fin (gluedVerts errS1 errS2).card) := ⟨v0⟩
  refine isTree_of_edgeSet (SimpleGraph.Connected.mk fun a b ↦ ?_)
    {s(v0, ⟨1, by omega⟩), s(v0, ⟨2, by omega⟩)} ?_ ?_
  · have hr (x : Fin (gluedVerts errS1 errS2).card) : errG.Reachable v0 x :=
      if h0 : x.1 = 0 then by rw [show x = v0 from Fin.ext h0]
      else SimpleGraph.Adj.reachable ((errG_adj v0 x).mpr (.inl ⟨rfl, h0⟩))
    exact (hr a).symm.trans (hr b)
  · ext e; obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩ := Quot.exists_rep e
    simp only [SimpleGraph.mem_edgeSet, errG_adj, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]; dsimp only [v0]; omega
  · rw [Finset.card_pair (by simp [Fin.ext_iff]), hc]
private lemma errK_isTree : errK.IsTree := isTree_of_edgeSet (SimpleGraph.Connected.mk fun a b ↦
    have h (x : Fin 2) : errK.Reachable 0 x := by
      fin_cases x; exacts [.refl _, SimpleGraph.Adj.reachable (by decide)]
    (h a).symm.trans (h b)) {s(0, 1)}
  (by ext e; obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e; fin_cases a <;> fin_cases b <;> simp)
  (by decide)
private lemma errG_deg (a : Fin (gluedVerts errS1 errS2).card) :
    (errG.neighborSet a).ncard = if a.1 = 0 then 2 else 1 := by
  have hc := errV_eq; rcases a with ⟨k, hk⟩; have hk3 : k < 3 := hc ▸ hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | hk0
  · rw [show errG.neighborSet ⟨0, hk⟩ = {⟨1, by omega⟩, ⟨2, by omega⟩} from Set.ext fun ⟨x, hx⟩ ↦
      by have hx3 : x < 3 := hc ▸ hx; simp [errG_adj, Fin.ext_iff]; omega,
      Set.ncard_pair (by simp [Fin.ext_iff])]; rfl
  · rw [show errG.neighborSet ⟨k, hk⟩ = {⟨0, by omega⟩} from Set.ext fun ⟨x, hx⟩ ↦ by
      simp [errG_adj, Fin.ext_iff]; omega, Set.ncard_singleton]; simp [show k ≠ 0 by omega]
private lemma errK_deg (i : Fin 2) : (errK.neighborSet i).ncard = 1 := by
  rw [SimpleGraph.ncard_neighborSet]; fin_cases i <;> decide
private lemma cc_card_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    Nat.card G.ConnectedComponent = 1 :=
  let _ : Unique G.ConnectedComponent := ⟨⟨G.connectedComponentMk hG.connected.nonempty.some⟩,
    fun C ↦ Quot.inductionOn C fun v ↦ Quot.sound (hG.connected v _)⟩; Nat.card_unique
private lemma err_cc12 : Nat.card errG.ConnectedComponent = 1 := cc_card_of_isTree errG_isTree
private lemma err_cc2 : Nat.card errK.ConnectedComponent = 1 := cc_card_of_isTree errK_isTree
private lemma err_sum_if (r : Fin (gluedVerts errS1 errS2).card → ℕ) (c0 c1 : ℕ)
    (hr : ∀ a, r a = if a.1 = 0 then c0 else c1) : ∑ a, r a = c0 + 2 * c1 := by
  rw [Fintype.sum_equiv (Fin.castOrderIso errV_eq).toEquiv r
    (fun i : Fin 3 ↦ if i.1 = 0 then c0 else c1) hr, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero,
    OfNat.ofNat_ne_zero]; ring
private lemma err_forestConst_eq (r : Fin (gluedVerts errS1 errS2).card → ℕ) (c0 c1 : ℕ)
    (hr : ∀ a, r a = if a.1 = 0 then c0 else c1) : forestConst errG r =
      (c0 + 2 * c1) * (((2 + c0)! / (c0)!) * ((1 + c1)! / (c1)!) ^ 2) := by
  rw [forestConst_of_isTree errG_isTree, err_sum_if r c0 c1 hr,
    Fintype.prod_equiv (Fin.castOrderIso errV_eq).toEquiv
      (fun a ↦ ((errG.neighborSet a).ncard + r a)! / (r a)!)
      (fun i : Fin 3 ↦ if i.1 = 0 then (2 + c0)! / (c0)! else (1 + c1)! / (c1)!)
      (fun a ↦ by rw [errG_deg a, hr a]; by_cases h0 : a.1 = 0 <;> simp [h0]), Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero,
    OfNat.ofNat_ne_zero]; ring
private lemma errGlued_not_valid : ¬ IsValidGluing errK ![0, 1] errS1 errK ![0, 1] errS2 := by
  intro hval; let a0 : Fin (gluedVerts errS1 errS2).card := ⟨0, by rw [errV_eq]; decide⟩
  have hdeg : ((gluedGraph errK errS1 errK errS2).neighborSet a0).ncard = 2 := by
    simpa [a0] using errG_deg a0
  have htdeg : gluedTargetDeg errK ![0, 1] errS1 errK ![0, 1] errS2 a0 = 1 := by
    rw [gluedTargetDeg_eq_left (i := 0) (Fin.ext (by rw [errGluedEmb_eq]; rfl)), errK_deg 0]; rfl
  have hle := ((isValidGluing_def _ _ _ _ _ _).mp hval).2.2 a0; omega
private lemma err_k2_prob (r : Fin 2 → ℕ) (hR : ∑ j, r j ≤ 3) :
    (deakTreeMeasure 6 (by decide)).real {T | HasLabeledForest errK r errS2 T} =
      forestBinomFactor 6 2 1 (∑ j, r j) * (forestConst errK r : ℝ) := by
  rw [deakTreeMeasure_real_hasLabeledForest (by decide) (by decide) errK errK_isTree.isAcyclic
    r errS2 (by rw [err_cc2]; omega), err_cc2]

/-- **Formalization Note 3 witness** (`main.tex:252–253`): on `n = 6`, `F₁ = F₂ = K₂`,
`r₁ = r₂ = ![0, 1]`, Deák's Eq. (4) RHS is `2/15 > 0`, yet `IsValidGluing` fails and the true
joint probability is `0`. -/
theorem exists_gluing_eq_remDeg_false_pos :
    ∃ (F₁ : SimpleGraph (Fin 2)) (r₁ : Fin 2 → ℕ) (s₁ : Fin 2 ↪ Fin 6) (F₂ : SimpleGraph (Fin 2))
      (r₂ : Fin 2 → ℕ) (s₂ : Fin 2 ↪ Fin 6) (r_deak : Fin (gluedVerts s₁ s₂).card → ℕ),
      F₁.IsAcyclic ∧ F₂.IsAcyclic ∧ (gluedGraph F₁ s₁ F₂ s₂).IsAcyclic ∧
        (∀ i j, s₁ i = s₂ j → r₁ i = r₂ j) ∧ (∀ a i, s₁ i = gluedEmb s₁ s₂ a → r_deak a = r₁ i) ∧
        (∀ a j, s₂ j = gluedEmb s₁ s₂ a → r_deak a = r₂ j) ∧
        0 < (deakTreeMeasure 6 (by decide)).real {T | HasLabeledForest F₂ r₂ s₂ T} ∧
        (forestBinomFactor 6 (gluedVerts s₁ s₂).card
            (Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent) (∑ a, r_deak a) /
          forestBinomFactor 6 2 (Nat.card F₂.ConnectedComponent) (∑ j, r₂ j)) *
          ((forestConst (gluedGraph F₁ s₁ F₂ s₂) r_deak : ℝ) / (forestConst F₂ r₂ : ℝ)) = 2 / 15 ∧
        ¬ IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂ ∧
        (∀ T : LabeledTree 6, ¬ (HasLabeledForest F₁ r₁ s₁ T ∧ HasLabeledForest F₂ r₂ s₂ T)) ∧
        (deakTreeMeasure 6 (by decide)).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
            {T | HasLabeledForest F₂ r₂ s₂ T}) /
          (deakTreeMeasure 6 (by decide)).real {T | HasLabeledForest F₂ r₂ s₂ T} = 0 := by
  let r : Fin 2 → ℕ := ![0, 1]
  let r_deak : Fin (gluedVerts errS1 errS2).card → ℕ := fun a ↦ if a.1 = 0 then 0 else 1
  have hR2 : ∑ j : Fin 2, r j = 1 := by simp [r]
  have hH2 : forestConst errK r = 2 := by rw [forestConst_of_isTree errK_isTree]; simp [r]
  refine ⟨errK, r, errS1, errK, r, errS2, r_deak, errK_isTree.isAcyclic, errK_isTree.isAcyclic,
    errG_isTree.isAcyclic, ?_, ?_, ?_, ?_, ?_, errGlued_not_valid,
    not_hasLabeledForest_and_of_not_isValidGluing errGlued_not_valid, ?_⟩
  · intro i j hij; have h := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [errS1, errS2, r] at h ⊢
  · intro a i hi; have h := (errGluedEmb_eq a).symm.trans (congrArg Fin.val hi).symm
    fin_cases i <;> simp [r_deak, r, errS1] at h ⊢ <;> simp [h]
  · intro a j hj; have h := (errGluedEmb_eq a).symm.trans (congrArg Fin.val hj).symm
    fin_cases j <;> simp [r_deak, r, errS2] at h ⊢ <;> simp [h]
  · rw [err_k2_prob r (by omega), hR2, hH2, forestBinomFactor_def]; norm_num [Nat.choose]
  · rw [err_cc12, err_cc2, err_sum_if r_deak 0 1 fun _ ↦ rfl, hR2,
      show forestConst errG r_deak = 16 by rw [err_forestConst_eq _ 0 1 fun _ ↦ rfl]; decide,
      hH2, errV_eq, forestBinomFactor_def, forestBinomFactor_def]; norm_num [Nat.choose]
  · rw [deakTreeMeasure_real_hasLabeledForest_inter_eq_zero_of_not_isValidGluing
      (by decide) errGlued_not_valid, zero_div]

/-- **Formalization Note 4 witness** (`main.tex:349`): on `n = 6`, `F₁ = F₂ = K₂`,
`r₁ = r₂ = ![1, 1]`, true `(R, H, cond) = (2, 16, 1/9)` vs. Deák's `(3, 72, 1/12)`. -/
theorem exists_gluing_valid_ne_sum_remDeg :
    ∃ (F₁ : SimpleGraph (Fin 2)) (r₁ : Fin 2 → ℕ) (s₁ : Fin 2 ↪ Fin 6) (F₂ : SimpleGraph (Fin 2))
      (r₂ : Fin 2 → ℕ) (s₂ : Fin 2 ↪ Fin 6) (r_deak : Fin (gluedVerts s₁ s₂).card → ℕ),
      IsValidGluing F₁ r₁ s₁ F₂ r₂ s₂ ∧ (∀ a i, s₁ i = gluedEmb s₁ s₂ a → r_deak a = r₁ i) ∧
        (∀ a j, s₂ j = gluedEmb s₁ s₂ a → r_deak a = r₂ j) ∧
        ∑ a, gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂ a = 2 ∧
        forestConst (gluedGraph F₁ s₁ F₂ s₂) (gluedRemDeg F₁ r₁ s₁ F₂ r₂ s₂) = 16 ∧
        ∑ a, r_deak a = 3 ∧ forestConst (gluedGraph F₁ s₁ F₂ s₂) r_deak = 72 ∧
        (deakTreeMeasure 6 (by decide)).real ({T | HasLabeledForest F₁ r₁ s₁ T} ∩
            {T | HasLabeledForest F₂ r₂ s₂ T}) /
          (deakTreeMeasure 6 (by decide)).real {T | HasLabeledForest F₂ r₂ s₂ T} = 1 / 9 ∧
        (forestBinomFactor 6 (gluedVerts s₁ s₂).card
            (Nat.card (gluedGraph F₁ s₁ F₂ s₂).ConnectedComponent) (∑ a, r_deak a) /
          forestBinomFactor 6 2 (Nat.card F₂.ConnectedComponent) (∑ j, r₂ j)) *
          ((forestConst (gluedGraph F₁ s₁ F₂ s₂) r_deak : ℝ) /
            (forestConst F₂ r₂ : ℝ)) = 1 / 12 := by
  let r : Fin 2 → ℕ := fun _ ↦ 1; let r_deak : Fin (gluedVerts errS1 errS2).card → ℕ := fun _ ↦ 1
  have hagree : ∀ i j, errS1 i = errS2 j →
      (errK.neighborSet i).ncard + r i = (errK.neighborSet j).ncard + r j :=
    fun _ _ _ ↦ by rw [errK_deg, errK_deg]
  have htdeg a : gluedTargetDeg errK r errS1 errK r errS2 a = 2 := by
    rcases mem_gluedVerts.mp (gluedEmb_mem errS1 errS2 a) with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [gluedTargetDeg_eq_left hi, errK_deg]; rfl
    · rw [gluedTargetDeg_eq_right_of_agree hagree hj, errK_deg]; rfl
  have hr_true a : gluedRemDeg errK r errS1 errK r errS2 a = if a.1 = 0 then 0 else 1 := by
    rw [gluedRemDeg_apply, htdeg a, errG_deg a]; split_ifs <;> rfl
  have hval : IsValidGluing errK r errS1 errK r errS2 := by
    rw [isValidGluing_def]; refine ⟨errG_isTree.isAcyclic, hagree, fun a ↦ ?_⟩
    rw [errG_deg a, htdeg a]; split_ifs <;> decide
  have hsum_true := err_sum_if _ 0 1 hr_true
  have hsum_deak : ∑ a, r_deak a = 3 := by simp [r_deak, errV_eq]
  have hH_true : forestConst errG (gluedRemDeg errK r errS1 errK r errS2) = 16 := by
    rw [err_forestConst_eq _ 0 1 hr_true]; decide
  have hH_deak : forestConst errG r_deak = 72 := by
    rw [err_forestConst_eq _ 1 1 fun _ ↦ by simp [r_deak]]; decide
  have hH2 : forestConst errK r = 8 := by rw [forestConst_of_isTree errK_isTree]; simp [r]
  have hR2 : ∑ j : Fin 2, r j = 2 := by simp [r]
  refine ⟨errK, r, errS1, errK, r, errS2, r_deak, hval, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    hsum_true, hH_true, hsum_deak, hH_deak, ?_, ?_⟩
  · rw [deakTreeMeasure_real_hasLabeledForest_cond (by decide) hval (by rw [errV_eq]; decide)
        (by decide) (by rw [hsum_true, err_cc12, errV_eq]; decide)
        (by rw [err_k2_prob r (by omega), hR2, hH2, forestBinomFactor_def]; norm_num [Nat.choose]),
      err_cc12, err_cc2, hsum_true, hR2, hH_true, hH2, errV_eq, forestBinomFactor_def,
      forestBinomFactor_def]; norm_num [Nat.choose]
  · rw [err_cc12, err_cc2, hsum_deak, hR2, hH_deak, hH2, errV_eq, forestBinomFactor_def,
      forestBinomFactor_def]; norm_num [Nat.choose]

/-- **Formalization Note 5 witness** (`main.tex:387–390`): at `(3, 3, 1, 2, 2, 1)`, true `n³`
coefficient is `-29/2`, whereas Remark 4's `deakPolyPCoeff` gives `31/2`. -/
theorem remark4_poly_P_ne :
    (∀ n ≥ 10, forestBinomFactor n 3 1 3 / forestBinomFactor n 2 1 2 = (4 / (3 : ℝ) ^ 4) *
        (((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n : ℝ) - 5 / 2) * ((n : ℝ) - 3)) /
        (((n : ℝ) - 3) * (((n : ℝ) - 3) * ((n : ℝ) - 10 / 3) * ((n : ℝ) - 11 / 3) *
          ((n : ℝ) - 4)))) ∧
      (∀ x : ℝ, (x - 4) * (x - 5) * (x - 5 / 2) * (x - 3) =
        x ^ 4 - (29 / 2 : ℝ) * x ^ 3 + 77 * x ^ 2 - (355 / 2 : ℝ) * x + 150) ∧
      deakPolyPCoeff 3 3 1 2 2 1 = 31 / 2 ∧ deakPolyPCoeff 3 3 1 2 2 1 - 29 / 2 = 1 ∧
      deakPolyPCoeff 3 3 1 2 2 1 ≠ 29 / 2 := by
  refine ⟨fun n hn ↦ ?_, fun x ↦ by ring, ?_, ?_, ?_⟩
  · rw [forestBinomFactor_eq_prod (by decide) (by decide) (by omega) (by omega),
      forestBinomFactor_eq_prod (by decide) (by decide) (by omega) (by omega)]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, Nat.sub_zero]
    have hc : ∀ {a b : ℕ}, b ≤ a → ((a - b : ℕ) : ℝ) = (a : ℝ) - b := fun h ↦ Nat.cast_sub h
    simp only [show ∀ a b c : ℕ, a - b - c = a - (b + c) from fun a b c ↦ Nat.sub_sub a b c,
      Nat.reduceAdd, hc (by omega : 2 ≤ n), hc (by omega : 3 ≤ n), hc (by omega : 4 ≤ n),
      hc (by omega : 5 ≤ n), hc (by omega : 1 ≤ 2 * n), hc (by omega : 2 ≤ 2 * n),
      hc (by omega : 3 ≤ 2 * n), hc (by omega : 4 ≤ 2 * n), hc (by omega : 5 ≤ 2 * n),
      hc (by omega : 6 ≤ 2 * n), hc (by omega : 3 ≤ 3 * n), hc (by omega : 4 ≤ 3 * n),
      hc (by omega : 5 ≤ 3 * n), hc (by omega : 6 ≤ 3 * n), hc (by omega : 7 ≤ 3 * n),
      hc (by omega : 8 ≤ 3 * n), hc (by omega : 9 ≤ 3 * n), hc (by omega : 10 ≤ 3 * n),
      hc (by omega : 11 ≤ 3 * n), hc (by omega : 12 ≤ 3 * n)]
    have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have hne : ∀ c ≤ (5 : ℝ), (n : ℝ) - c ≠ 0 := fun c hc ↦ by linarith
    have h2n : ∀ c ≤ (6 : ℝ), 2 * (n : ℝ) - c ≠ 0 := fun c hc ↦ by linarith
    have hq : ∀ c ≤ (12 : ℝ), 3 * (n : ℝ) - c ≠ 0 := fun c hc ↦ by linarith
    push_cast; rw [div_div_div_eq, div_eq_div_iff]
    · ring
    · simp [hne 2 (by norm_num), hne 3 (by norm_num),
        h2n 1 (by norm_num), h2n 2 (by norm_num), h2n 3 (by norm_num), h2n 4 (by norm_num),
        hq 3 (by norm_num), hq 4 (by norm_num), hq 5 (by norm_num), hq 6 (by norm_num),
        hq 7 (by norm_num), hq 8 (by norm_num), hq 9 (by norm_num), hq 10 (by norm_num),
        hq 11 (by norm_num), hq 12 (by norm_num)]
    · simp [hne 3 (by norm_num), hne 4 (by norm_num),
        hne (10 / 3) (by norm_num), hne (11 / 3) (by norm_num)]
  all_goals (rw [deakPolyPCoeff_def]; norm_num)
end NoteWitnesses
end Papers.arxiv_1401_2521
