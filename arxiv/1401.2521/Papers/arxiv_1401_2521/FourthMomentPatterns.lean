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
public import Papers.arxiv_1401_2521.ForestDefs
public import Papers.arxiv_1401_2521.ForestProb
public import Papers.arxiv_1401_2521.Gluing

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Finite-Family Gluing and Overlap Potential for Fourth-Moment Bounds

Provides polymorphic finite-family labeled-forest gluing, pattern invariance under ambient
embeddings, the uniform family intersection bound, the overlap graph component bound, the inductive
potential bound on vertex minus component counts, and the disjoint block covariance estimate
supporting Lemma 5 (`\label{4th_moment_bound}`) in Attila Deák, *Limits of Random Trees*
(`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».familyVerts`, `Papers.«arxiv-1401.2521».familyEmb`,
  `Papers.«arxiv-1401.2521».familyGraph`, `Papers.«arxiv-1401.2521».familyTargetDeg`,
  `Papers.«arxiv-1401.2521».IsValidFamilyGluing`, `Papers.«arxiv-1401.2521».familyRemDeg`
- `Papers.«arxiv-1401.2521».hasLabeledForest_forall_iff_of_isValidFamilyGluing`,
  `Papers.«arxiv-1401.2521».not_hasLabeledForest_forall_of_not_isValidFamilyGluing`,
  `Papers.«arxiv-1401.2521».exists_const_family_inter_le`
- `Papers.«arxiv-1401.2521».overlapGraph`,
  `Papers.«arxiv-1401.2521».card_connectedComponent_familyGraph_le_overlapGraph`,
  `Papers.«arxiv-1401.2521».card_familyVerts_sub_card_connectedComponent_le`,
  `Papers.«arxiv-1401.2521».card_familyVerts_le_add_card_connectedComponent`
- `Papers.«arxiv-1401.2521».exists_const_family_disjoint_cov_le`
-/

public section

namespace Papers.arxiv_1401_2521

open MeasureTheory

/-! ### 1. Finite-Family Vertex Union, Gluing Graph, and Target Degrees -/

section FamilyGluingDefs

variable {n k : ℕ} {ι : Type*} [Fintype ι]

/-- Union of the image vertex sets of a finite family of embeddings `p : ι → Fin k ↪ Fin n`. -/
def familyVerts (p : ι → Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion fun a ↦ Finset.univ.image (p a)

theorem familyVerts_def (p : ι → Fin k ↪ Fin n) :
    familyVerts p = Finset.univ.biUnion fun a ↦ Finset.univ.image (p a) := by
  rfl

@[simp]
theorem mem_familyVerts {p : ι → Fin k ↪ Fin n} {v : Fin n} :
    v ∈ familyVerts p ↔ ∃ a i, p a i = v := by
  simp [familyVerts_def]

/-- Total number of vertices in `familyVerts p` is at most `Fintype.card ι * k`. -/
theorem card_familyVerts_le (p : ι → Fin k ↪ Fin n) :
    (familyVerts p).card ≤ Fintype.card ι * k := by
  calc (familyVerts p).card
      ≤ ∑ a : ι, (Finset.univ.image (p a)).card := Finset.card_biUnion_le
    _ = ∑ _a : ι, k :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.card_image_of_injective _ (p a).injective, Finset.card_univ, Fintype.card_fin]
    _ = Fintype.card ι * k := by simp

/-- Canonical order-preserving embedding of `Fin (familyVerts p).card` onto `familyVerts p`. -/
def familyEmb (p : ι → Fin k ↪ Fin n) : Fin (familyVerts p).card ↪ Fin n :=
  ((familyVerts p).orderEmbOfFin rfl).toEmbedding

theorem familyEmb_def (p : ι → Fin k ↪ Fin n) :
    familyEmb p = ((familyVerts p).orderEmbOfFin rfl).toEmbedding := by
  rfl

@[simp]
theorem range_familyEmb (p : ι → Fin k ↪ Fin n) :
    Set.range (familyEmb p) = (familyVerts p : Set (Fin n)) :=
  familyEmb_def p ▸ Finset.range_orderEmbOfFin _ rfl

theorem familyEmb_mem (p : ι → Fin k ↪ Fin n) (u : Fin (familyVerts p).card) :
    familyEmb p u ∈ familyVerts p :=
  familyEmb_def p ▸ Finset.orderEmbOfFin_mem _ rfl u

theorem exists_familyEmb_eq (p : ι → Fin k ↪ Fin n) (a : ι) (i : Fin k) :
    ∃ u, familyEmb p u = p a i :=
  Set.mem_range.mp (by rw [range_familyEmb]; exact mem_familyVerts.mpr ⟨a, i, rfl⟩)

/-- Union graph obtained by gluing copies of `F` along a family of embeddings `p`. -/
def familyGraph (F : SimpleGraph (Fin k)) (p : ι → Fin k ↪ Fin n) :
    SimpleGraph (Fin (familyVerts p).card) where
  Adj u v := ∃ a i j, p a i = familyEmb p u ∧ p a j = familyEmb p v ∧ F.Adj i j
  symm := ⟨fun _ _ ⟨a, i, j, hu, hv, hij⟩ ↦ ⟨a, j, i, hv, hu, hij.symm⟩⟩
  loopless := ⟨fun _ ⟨a, _, _, hu, hv, hij⟩ ↦ hij.ne ((p a).injective (hu.trans hv.symm))⟩

theorem familyGraph_adj (F : SimpleGraph (Fin k)) (p : ι → Fin k ↪ Fin n)
    (u v : Fin (familyVerts p).card) :
    (familyGraph F p).Adj u v ↔
      ∃ a i j, p a i = familyEmb p u ∧ p a j = familyEmb p v ∧ F.Adj i j := by
  rfl

/-- Prescribed target total degree in `T` at vertex `u` of `familyVerts p`. -/
noncomputable def familyTargetDeg (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin n) (u : Fin (familyVerts p).card) : ℕ :=
  let h : ∃ a i, p a i = familyEmb p u := mem_familyVerts.mp (familyEmb_mem p u)
  let i := h.choose_spec.choose
  (F.neighborSet i).ncard + r i

theorem familyTargetDeg_def (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin n) :
    familyTargetDeg F r p = fun u ↦
      let h : ∃ a i, p a i = familyEmb p u := mem_familyVerts.mp (familyEmb_mem p u)
      let i := h.choose_spec.choose
      (F.neighborSet i).ncard + r i := by
  rfl

private lemma exists_pair_familyTargetDeg_eq (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin n) (u : Fin (familyVerts p).card) :
    ∃ a i, p a i = familyEmb p u ∧ familyTargetDeg F r p u = (F.neighborSet i).ncard + r i := by
  let h : ∃ a i, p a i = familyEmb p u := mem_familyVerts.mp (familyEmb_mem p u)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, by rfl⟩

theorem familyTargetDeg_eq_of_agree {F : SimpleGraph (Fin k)} {r : Fin k → ℕ}
    {p : ι → Fin k ↪ Fin n}
    (hagree : ∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂)
    {u : Fin (familyVerts p).card} {a : ι} {i : Fin k} (hi : p a i = familyEmb p u) :
    familyTargetDeg F r p u = (F.neighborSet i).ncard + r i := by
  obtain ⟨a₀, i₀, h₀, hdeg⟩ := exists_pair_familyTargetDeg_eq F r p u
  exact hdeg.trans (hagree a₀ i₀ a i (h₀.trans hi.symm))

/-- Validity predicate for gluing a family of labeled forests `(F, r)` along `p`: the union graph
is acyclic, overlapping vertices prescribe matching target degrees, and glued degrees do not exceed
the target degrees. -/
def IsValidFamilyGluing (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin n) : Prop :=
  (familyGraph F p).IsAcyclic ∧
    (∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂) ∧
    (∀ u, ((familyGraph F p).neighborSet u).ncard ≤ familyTargetDeg F r p u)

theorem isValidFamilyGluing_def (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin n) :
    IsValidFamilyGluing F r p ↔
      (familyGraph F p).IsAcyclic ∧
        (∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
          (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂) ∧
        (∀ u, ((familyGraph F p).neighborSet u).ncard ≤ familyTargetDeg F r p u) := by
  rfl

/-- True remainder degrees of the glued family forest: target degree minus merged graph degree. -/
noncomputable def familyRemDeg (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin n) (u : Fin (familyVerts p).card) : ℕ :=
  familyTargetDeg F r p u - ((familyGraph F p).neighborSet u).ncard

theorem familyRemDeg_def (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin n) :
    familyRemDeg F r p = fun u ↦
      familyTargetDeg F r p u - ((familyGraph F p).neighborSet u).ncard := by
  rfl

@[simp]
theorem familyRemDeg_apply (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin n)
    (u : Fin (familyVerts p).card) :
    familyRemDeg F r p u =
      familyTargetDeg F r p u - ((familyGraph F p).neighborSet u).ncard := by
  rfl

theorem familyRemDeg_add_ncard_eq_of_isValidFamilyGluing {F : SimpleGraph (Fin k)} {r : Fin k → ℕ}
    {p : ι → Fin k ↪ Fin n} (hval : IsValidFamilyGluing F r p)
    (u : Fin (familyVerts p).card) :
    ((familyGraph F p).neighborSet u).ncard + familyRemDeg F r p u =
      familyTargetDeg F r p u :=
  Nat.add_sub_of_le ((isValidFamilyGluing_def F r p).mp hval |>.2.2 u)

end FamilyGluingDefs

/-! ### 2. Family Equivalence, Pattern Invariance, and Uniform Family Bound -/

section FamilyGluingEquiv

variable {n m k : ℕ} {ι : Type*} [Fintype ι]

private lemma ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun w ↦ ⟨e w.1, e.map_rel_iff.mpr w.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, e.map_rel_iff.mp (by
        have hw : H.Adj (e v) w.1 := w.2
        simpa only [e.apply_symm_apply] using hw)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }

/-- Under `IsValidFamilyGluing`, simultaneous occurrence of `(F, r)` at every `p a` in `T` is
equivalent to occurrence of the glued forest `(familyGraph F p, familyRemDeg F r p)`. -/
theorem hasLabeledForest_forall_iff_of_isValidFamilyGluing {F : SimpleGraph (Fin k)}
    {r : Fin k → ℕ} {p : ι → Fin k ↪ Fin n} (hval : IsValidFamilyGluing F r p)
    (T : LabeledTree n) :
    (∀ a : ι, HasLabeledForest F r (p a) T) ↔
      HasLabeledForest (familyGraph F p) (familyRemDeg F r p) (familyEmb p) T := by
  have hag := ((isValidFamilyGluing_def F r p).mp hval).2.1
  have hs := familyRemDeg_add_ncard_eq_of_isValidFamilyGluing hval
  simp only [hasLabeledForest_def]
  refine ⟨fun hT ↦ ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩, fun ⟨hadj, hdeg⟩ a ↦ ⟨fun i j hij ↦ ?_, ?_⟩⟩
  · obtain ⟨a, i, j, hu, hv, hij⟩ := (familyGraph_adj F p u v).mp huv
    exact hu ▸ hv ▸ (hT a).1 i j hij
  · obtain ⟨a, i, hi⟩ := mem_familyVerts.mp (familyEmb_mem p u)
    rw [hs u, familyTargetDeg_eq_of_agree hag hi, ← hi, (hT a).2 i]
  · obtain ⟨u, hu⟩ := exists_familyEmb_eq p a i
    obtain ⟨v, hv⟩ := exists_familyEmb_eq p a j
    exact hu ▸ hv ▸ hadj u v ((familyGraph_adj F p u v).mpr ⟨a, i, j, hu.symm, hv.symm, hij⟩)
  · intro i
    obtain ⟨u, hu⟩ := exists_familyEmb_eq p a i
    rw [← hu, hdeg u, hs u, familyTargetDeg_eq_of_agree hag hu.symm]

/-- When `IsValidFamilyGluing` fails, no labeled tree `T` contains `(F, r)` at all `p a`. -/
theorem not_hasLabeledForest_forall_of_not_isValidFamilyGluing {F : SimpleGraph (Fin k)}
    {r : Fin k → ℕ} {p : ι → Fin k ↪ Fin n} (hnval : ¬ IsValidFamilyGluing F r p) :
    ∀ T : LabeledTree n, ¬ ∀ a : ι, HasLabeledForest F r (p a) T := by
  intro T hT
  apply hnval
  rw [isValidFamilyGluing_def]
  have hadj : ∀ u v, (familyGraph F p).Adj u v →
      T.1.Adj (familyEmb p u) (familyEmb p v) := by
    intro u v huv
    obtain ⟨a, i, j, hu, hv, hij⟩ := (familyGraph_adj F p u v).mp huv
    exact hu ▸ hv ▸ (hT a).1 i j hij
  refine ⟨fun _ _ c ↦ T.2.isAcyclic _ (c.map (f := ⟨familyEmb p, @hadj⟩)
      (familyEmb p).injective), fun a₁ i₁ a₂ i₂ hij ↦ ?_, fun u ↦ ?_⟩
  · rw [← (hT a₁).2 i₁, ← (hT a₂).2 i₂, hij]
  · obtain ⟨a₀, i₀, h₀, hdeg⟩ := exists_pair_familyTargetDeg_eq F r p u
    rw [hdeg, ← (hT a₀).2 i₀, h₀, treeDeg_def,
      ← Set.ncard_image_of_injective _ (familyEmb p).injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro v ⟨w, hw, rfl⟩
    exact hadj u w hw

theorem deakTreeMeasure_real_hasLabeledForest_forall_eq_zero_of_not_isValidFamilyGluing
    (hn : 2 ≤ n) {F : SimpleGraph (Fin k)} {r : Fin k → ℕ} {p : ι → Fin k ↪ Fin n}
    (hnval : ¬ IsValidFamilyGluing F r p) :
    (deakTreeMeasure n hn).real {T | ∀ a : ι, HasLabeledForest F r (p a) T} = 0 := by
  rw [show {T | ∀ a : ι, HasLabeledForest F r (p a) T} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun T ↦
      not_hasLabeledForest_forall_of_not_isValidFamilyGluing hnval T]
  exact measureReal_empty

private lemma exists_familyEmb_trans (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n)
    (u : Fin (familyVerts fun a ↦ (p a).trans σ).card) :
    ∃ v, σ (familyEmb p v) = familyEmb (fun a ↦ (p a).trans σ) u := by
  obtain ⟨a, i, hi⟩ := mem_familyVerts.mp (familyEmb_mem (fun a ↦ (p a).trans σ) u)
  obtain ⟨v, hv⟩ := exists_familyEmb_eq p a i
  exact ⟨v, by simpa [hv] using hi⟩

/-- Post-composing a family pattern `p` by `σ : Fin m ↪ Fin n` preserves `familyGraph`. -/
noncomputable def familyGraphTransIso (F : SimpleGraph (Fin k)) (p : ι → Fin k ↪ Fin m)
    (σ : Fin m ↪ Fin n) :
    familyGraph F (fun a ↦ (p a).trans σ) ≃g familyGraph F p :=
  let f u := (exists_familyEmb_trans p σ u).choose
  have hf u : σ (familyEmb p (f u)) = familyEmb (fun a ↦ (p a).trans σ) u :=
    (exists_familyEmb_trans p σ u).choose_spec
  { toEquiv := Equiv.ofBijective f
      ⟨fun _ _ h ↦ (familyEmb _).injective (by rw [← hf, ← hf, h]),
       fun v ↦ by
         obtain ⟨a, i, hi⟩ := mem_familyVerts.mp (familyEmb_mem p v)
         have hmem : σ (familyEmb p v) ∈ familyVerts (fun a ↦ (p a).trans σ) :=
           mem_familyVerts.mpr ⟨a, i, by simp [hi]⟩
         obtain ⟨u, hu⟩ := (Set.mem_range (f := familyEmb (fun a ↦ (p a).trans σ))).mp
           (by rw [range_familyEmb]; exact hmem)
         exact ⟨u, (familyEmb p).injective (σ.injective ((hf u).trans hu))⟩⟩
    map_rel_iff' := fun {u₁ u₂} ↦ by
      change (familyGraph F p).Adj (f u₁) (f u₂) ↔
        (familyGraph F (fun a ↦ (p a).trans σ)).Adj u₁ u₂
      simp only [familyGraph_adj, Function.Embedding.trans_apply]
      constructor <;> rintro ⟨a, i, j, h₁, h₂, hij⟩
      · exact ⟨a, i, j, by rw [h₁, hf], by rw [h₂, hf], hij⟩
      · exact ⟨a, i, j, σ.injective (h₁.trans (hf u₁).symm),
          σ.injective (h₂.trans (hf u₂).symm), hij⟩ }

theorem familyEmb_familyGraphTransIso (F : SimpleGraph (Fin k)) (p : ι → Fin k ↪ Fin m)
    (σ : Fin m ↪ Fin n) (u : Fin (familyVerts fun a ↦ (p a).trans σ).card) :
    σ (familyEmb p (familyGraphTransIso F p σ u)) = familyEmb (fun a ↦ (p a).trans σ) u :=
  (exists_familyEmb_trans p σ u).choose_spec

theorem card_familyVerts_trans (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n) :
    (familyVerts fun a ↦ (p a).trans σ).card = (familyVerts p).card := by
  have h := Nat.card_congr
    (familyGraphTransIso (⊥ : SimpleGraph (Fin k)) p σ).toEquiv
  simpa only [Nat.card_fin] using h

theorem card_connectedComponent_familyGraph_trans (F : SimpleGraph (Fin k))
    (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n) :
    Nat.card (familyGraph F (fun a ↦ (p a).trans σ)).ConnectedComponent =
      Nat.card (familyGraph F p).ConnectedComponent :=
  Nat.card_congr (familyGraphTransIso F p σ).connectedComponentEquiv

private lemma familyTargetDeg_trans_eq (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n)
    (hagree : ∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂)
    (u : Fin (familyVerts fun a ↦ (p a).trans σ).card) :
    familyTargetDeg F r (fun a ↦ (p a).trans σ) u =
      familyTargetDeg F r p (familyGraphTransIso F p σ u) := by
  obtain ⟨a, i, hi⟩ := mem_familyVerts.mp (familyEmb_mem (fun a ↦ (p a).trans σ) u)
  have hi' : p a i = familyEmb p (familyGraphTransIso F p σ u) :=
    σ.injective (by
      rw [familyEmb_familyGraphTransIso, ← Function.Embedding.trans_apply]
      exact hi)
  have hagreeσ : ∀ a₁ i₁ a₂ i₂, (p a₁).trans σ i₁ = (p a₂).trans σ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂ :=
    fun a₁ i₁ a₂ i₂ h ↦ hagree a₁ i₁ a₂ i₂ (σ.injective h)
  rw [familyTargetDeg_eq_of_agree hagreeσ hi, familyTargetDeg_eq_of_agree hagree hi']

theorem familyRemDeg_trans_eq (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n)
    (hagree : ∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂)
    (u : Fin (familyVerts fun a ↦ (p a).trans σ).card) :
    familyRemDeg F r (fun a ↦ (p a).trans σ) u =
      familyRemDeg F r p (familyGraphTransIso F p σ u) := by
  rw [familyRemDeg_apply, familyRemDeg_apply, familyTargetDeg_trans_eq F r p σ hagree u,
    ncard_neighborSet_iso (familyGraphTransIso F p σ) u]

theorem isValidFamilyGluing_trans_iff (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n) :
    IsValidFamilyGluing F r (fun a ↦ (p a).trans σ) ↔ IsValidFamilyGluing F r p := by
  let e := familyGraphTransIso F p σ
  simp only [isValidFamilyGluing_def]
  constructor
  · rintro ⟨ha, hagreeσ, hdeg⟩
    have hagree : ∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
        (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂ :=
      fun a₁ i₁ a₂ i₂ h ↦ hagreeσ a₁ i₁ a₂ i₂ (by simp [h])
    refine ⟨ha.embedding e.symm.toEmbedding, hagree, fun v ↦ ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [← ncard_neighborSet_iso e u, ← familyTargetDeg_trans_eq F r p σ hagree u]
    exact hdeg u
  · rintro ⟨ha, hagree, hdeg⟩
    have hagreeσ : ∀ a₁ i₁ a₂ i₂, (p a₁).trans σ i₁ = (p a₂).trans σ i₂ →
        (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂ :=
      fun a₁ i₁ a₂ i₂ h ↦ hagree a₁ i₁ a₂ i₂ (σ.injective h)
    refine ⟨ha.embedding e.toEmbedding, hagreeσ, fun u ↦ ?_⟩
    rw [ncard_neighborSet_iso e u, familyTargetDeg_trans_eq F r p σ hagree u]
    exact hdeg (e u)

theorem sum_familyRemDeg_trans (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n)
    (hagree : ∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂) :
    ∑ u, familyRemDeg F r (fun a ↦ (p a).trans σ) u = ∑ v, familyRemDeg F r p v :=
  Fintype.sum_equiv (familyGraphTransIso F p σ).toEquiv _ _
    (familyRemDeg_trans_eq F r p σ hagree)

theorem forestConst_familyGraph_trans (F : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (p : ι → Fin k ↪ Fin m) (σ : Fin m ↪ Fin n)
    (hagree : ∀ a₁ i₁ a₂ i₂, p a₁ i₁ = p a₂ i₂ →
      (F.neighborSet i₁).ncard + r i₁ = (F.neighborSet i₂).ncard + r i₂) :
    forestConst (familyGraph F (fun a ↦ (p a).trans σ))
        (familyRemDeg F r (fun a ↦ (p a).trans σ)) =
      forestConst (familyGraph F p) (familyRemDeg F r p) :=
  forestConst_iso (familyGraphTransIso F p σ) (familyRemDeg_trans_eq F r p σ hagree)

theorem hasLabeledForest_forall_trans_iff_of_isValidFamilyGluing
    {F : SimpleGraph (Fin k)} {r : Fin k → ℕ} {p : ι → Fin k ↪ Fin m}
    (hval : IsValidFamilyGluing F r p) (σ : Fin m ↪ Fin n) (T : LabeledTree n) :
    (∀ a : ι, HasLabeledForest F r ((p a).trans σ) T) ↔
      HasLabeledForest (familyGraph F p) (familyRemDeg F r p) ((familyEmb p).trans σ) T := by
  have hvalσ := (isValidFamilyGluing_trans_iff F r p σ).mpr hval
  have hagree := ((isValidFamilyGluing_def F r p).mp hval).2.1
  rw [hasLabeledForest_forall_iff_of_isValidFamilyGluing hvalσ T]
  let e := familyGraphTransIso F p σ
  have hmap : ∀ u, familyEmb (fun a ↦ (p a).trans σ) u = ((familyEmb p).trans σ) (e u) :=
    fun u ↦ (familyEmb_familyGraphTransIso F p σ u).symm
  simp only [hasLabeledForest_def]
  constructor
  · rintro ⟨hadj, hdeg⟩
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨u₁, rfl⟩ := e.surjective v₁
      obtain ⟨u₂, rfl⟩ := e.surjective v₂
      rw [← hmap u₁, ← hmap u₂]
      exact hadj u₁ u₂ (e.map_rel_iff.mp hv)
    · obtain ⟨u, rfl⟩ := e.surjective v
      rw [← hmap u, hdeg u, ← familyRemDeg_trans_eq F r p σ hagree u,
        ← ncard_neighborSet_iso e u]
  · rintro ⟨hadj, hdeg⟩
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun u ↦ ?_⟩
    · rw [hmap u₁, hmap u₂]
      exact hadj (e u₁) (e u₂) (e.map_rel_iff.mpr hu)
    · rw [hmap u, hdeg (e u), ← familyRemDeg_trans_eq F r p σ hagree u,
        ← ncard_neighborSet_iso e u]

/-- Uniform-in-`σ` upper bound on the probability that all embedded copies `(p a).trans σ` of
`(F, r)` occur simultaneously in a random tree `T ~ Π_n`. -/
theorem exists_const_family_inter_le
    (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      (deakTreeMeasure n hn).real {T | ∀ a : ι, HasLabeledForest F r ((p a).trans σ) T} ≤
        C * (n : ℝ) ^ ((Nat.card (familyGraph F p).ConnectedComponent : ℤ) -
          ((familyVerts p).card : ℤ)) := by
  by_cases hval : IsValidFamilyGluing F r p
  · have hg : (familyGraph F p).IsAcyclic := ((isValidFamilyGluing_def F r p).mp hval).1
    obtain ⟨C, hC, N, hN, hbound⟩ :=
      exists_const_hasLabeledForest_le (familyGraph F p) hg (familyRemDeg F r p)
    refine ⟨C, hC, N, hN, fun n hn hnN σ ↦ ?_⟩
    rw [show {T | ∀ a : ι, HasLabeledForest F r ((p a).trans σ) T} =
        {T | HasLabeledForest (familyGraph F p) (familyRemDeg F r p) ((familyEmb p).trans σ) T}
      from Set.ext (hasLabeledForest_forall_trans_iff_of_isValidFamilyGluing hval σ)]
    exact hbound n hn hnN ((familyEmb p).trans σ)
  · refine ⟨0, le_rfl, 2, le_rfl, fun n hn _ σ ↦ ?_⟩
    have hnvalσ : ¬ IsValidFamilyGluing F r (fun a ↦ (p a).trans σ) :=
      fun h ↦ hval ((isValidFamilyGluing_trans_iff F r p σ).mp h)
    rw [deakTreeMeasure_real_hasLabeledForest_forall_eq_zero_of_not_isValidFamilyGluing hn hnvalσ,
      zero_mul]

end FamilyGluingEquiv

/-! ### 3. Overlap Graph and Inductive Potential Bound -/

section OverlapPotential

/-- Overlap graph on index type `ι`: two distinct indices are adjacent iff their embedding
ranges in `Fin m` intersect. -/
def overlapGraph {m k : ℕ} {ι : Type*} (p : ι → Fin k ↪ Fin m) : SimpleGraph ι where
  Adj a b := a ≠ b ∧ ¬ Disjoint (Set.range (p a)) (Set.range (p b))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun hd ↦ h hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem overlapGraph_adj {m k : ℕ} {ι : Type*} (p : ι → Fin k ↪ Fin m) (a b : ι) :
    (overlapGraph p).Adj a b ↔ a ≠ b ∧ ¬ Disjoint (Set.range (p a)) (Set.range (p b)) := by
  rfl

theorem overlapGraph_restrict {m k : ℕ} {ι : Type*} (p : ι → Fin k ↪ Fin m) (J : Finset ι) :
    overlapGraph (fun j : J ↦ p j.1) = (overlapGraph p).induce J := by
  ext a b
  simp only [overlapGraph_adj, SimpleGraph.induce_adj, ne_eq, Subtype.coe_inj]

/-- If `F` is a tree, the glued family graph `familyGraph F p` has at most as many connected
components as `overlapGraph p`. -/
theorem card_connectedComponent_familyGraph_le_overlapGraph {m k : ℕ} {ι : Type*} [Fintype ι]
    {F : SimpleGraph (Fin k)} (hF : F.IsTree) (p : ι → Fin k ↪ Fin m) :
    Nat.card (familyGraph F p).ConnectedComponent ≤
      Nat.card (overlapGraph p).ConnectedComponent := by
  classical
  have hsame : ∀ a i j u v,
      familyEmb p u = p a i → familyEmb p v = p a j → (familyGraph F p).Reachable u v := by
    intro a i j u v hu hv
    let f : Fin k → Fin (familyVerts p).card := fun x ↦ (exists_familyEmb_eq p a x).choose
    have hf : ∀ x, familyEmb p (f x) = p a x :=
      fun x ↦ (exists_familyEmb_eq p a x).choose_spec
    let hhom : F →g familyGraph F p :=
      ⟨f, fun {_ _} hij ↦ (familyGraph_adj F p _ _).mpr ⟨a, _, _, (hf _).symm, (hf _).symm, hij⟩⟩
    have hru : f i = u := (familyEmb p).injective ((hf i).trans hu.symm)
    have hrv : f j = v := (familyEmb p).injective ((hf j).trans hv.symm)
    have hreach : (familyGraph F p).Reachable (f i) (f j) := (hF.connected i j).map hhom
    rwa [hru, hrv] at hreach
  let i₀ : Fin k := hF.connected.nonempty.some
  let base (a : ι) : Fin (familyVerts p).card := (exists_familyEmb_eq p a i₀).choose
  have hbase (a : ι) : familyEmb p (base a) = p a i₀ :=
    (exists_familyEmb_eq p a i₀).choose_spec
  have hreach_adj : ∀ {a b : ι}, (overlapGraph p).Adj a b →
      (familyGraph F p).Reachable (base a) (base b) := by
    intro a b hadj
    obtain ⟨_, hndisj⟩ := (overlapGraph_adj p a b).mp hadj
    obtain ⟨v, ⟨i, hi⟩, ⟨j, hj⟩⟩ := Set.not_disjoint_iff.mp hndisj
    obtain ⟨w, hw⟩ := exists_familyEmb_eq p a i
    have hwb : familyEmb p w = p b j := hw.trans (hi.trans hj.symm)
    exact (hsame a i₀ i (base a) w (hbase a) hw).trans
      (hsame b j i₀ w (base b) hwb (hbase b))
  have hreach : ∀ {a b : ι}, (overlapGraph p).Reachable a b →
      (familyGraph F p).Reachable (base a) (base b) := by
    intro a b ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hreach_adj hadj).trans ih
  let φ : (overlapGraph p).ConnectedComponent → (familyGraph F p).ConnectedComponent :=
    Quot.lift (fun a ↦ (familyGraph F p).connectedComponentMk (base a))
      fun _ _ h ↦ Quot.sound (hreach h)
  have hsurj : Function.Surjective φ := by
    intro C
    obtain ⟨u, rfl⟩ := Quot.exists_rep C
    obtain ⟨a, i, hi⟩ := mem_familyVerts.mp (familyEmb_mem p u)
    refine ⟨(overlapGraph p).connectedComponentMk a, ?_⟩
    exact Quot.sound (hsame a i₀ i (base a) u (hbase a) hi.symm)
  let _ : Fintype (familyGraph F p).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (overlapGraph p).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective φ hsurj

private def overlapsComp {m k : ℕ} {ι : Type*} (p : ι → Fin k ↪ Fin m)
    (J : Finset ι) (d : ι) (C : ((overlapGraph p).induce J).ConnectedComponent) : Prop :=
  ∃ x : J, ((overlapGraph p).induce J).connectedComponentMk x = C ∧ (overlapGraph p).Adj d x.1

private lemma card_familyVerts_insert {m k : ℕ} {ι : Type*} [DecidableEq ι]
    (p : ι → Fin k ↪ Fin m) (d : ι) (J : Finset ι) :
    (familyVerts fun j : ↥(insert d J) ↦ p j.1).card +
        (Finset.univ.image (p d) ∩ familyVerts fun j : J ↦ p j.1).card =
      k + (familyVerts fun j : J ↦ p j.1).card := by
  have hunion : familyVerts (fun j : ↥(insert d J) ↦ p j.1) =
      Finset.univ.image (p d) ∪ familyVerts (fun j : J ↦ p j.1) := by
    ext v
    simp only [mem_familyVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨j, hj, i, hi⟩
      rcases Finset.mem_insert.mp hj with rfl | hjJ
      · exact .inl ⟨i, hi⟩
      · exact .inr ⟨j, hjJ, i, hi⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj, i, hi⟩)
      · exact ⟨d, Finset.mem_insert_self d J, i, hi⟩
      · exact ⟨j, Finset.mem_insert_of_mem hj, i, hi⟩
  have hcard : (Finset.univ.image (p d)).card = k := by
    rw [Finset.card_image_of_injective _ (p d).injective, Finset.card_univ, Fintype.card_fin]
  rw [hunion, Finset.card_union_add_card_inter, hcard]

private lemma card_overlapsComp_le_card_inter {m k : ℕ} {ι : Type*}
    (p : ι → Fin k ↪ Fin m) (d : ι) (J : Finset ι) :
    let _ : Fintype ((overlapGraph p).induce J).ConnectedComponent := Fintype.ofFinite _
    (@Finset.filter _ (overlapsComp p J d) (Classical.decPred _) Finset.univ).card ≤
      (Finset.univ.image (p d) ∩ familyVerts fun j : J ↦ p j.1).card := by
  classical
  let _ : Fintype ((overlapGraph p).induce J).ConnectedComponent := Fintype.ofFinite _
  let S := @Finset.filter _ (overlapsComp p J d) (Classical.decPred _) Finset.univ
  let B := Finset.univ.image (p d) ∩ familyVerts fun j : J ↦ p j.1
  have hpick : ∀ C : S, ∃ v ∈ B, ∃ x : J,
      ((overlapGraph p).induce J).connectedComponentMk x = C.1 ∧ v ∈ Set.range (p x.1) := by
    intro C
    obtain ⟨x, hxC, hadj⟩ := (Finset.mem_filter.mp C.2).2
    obtain ⟨_, hndisj⟩ := (overlapGraph_adj p d x.1).mp hadj
    obtain ⟨v, ⟨i, hi⟩, ⟨j, hj⟩⟩ := Set.not_disjoint_iff.mp hndisj
    refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩,
      mem_familyVerts.mpr ⟨x, j, hj⟩⟩, x, hxC, j, hj⟩
  let f (C : S) : B := ⟨(hpick C).choose, (hpick C).choose_spec.1⟩
  have hinj : Function.Injective f := by
    intro C₁ C₂ heq
    obtain ⟨x₁, hx₁, hv₁⟩ := (hpick C₁).choose_spec.2
    obtain ⟨x₂, hx₂, hv₂⟩ := (hpick C₂).choose_spec.2
    have hv : (f C₁).1 = (f C₂).1 := congrArg Subtype.val heq
    apply Subtype.ext
    rw [← hx₁, ← hx₂]
    by_cases hxeq : x₁ = x₂
    · rw [hxeq]
    · have hadj : ((overlapGraph p).induce J).Adj x₁ x₂ :=
        ⟨fun h ↦ hxeq (Subtype.ext h), Set.not_disjoint_iff.mpr ⟨(f C₁).1, hv₁, hv ▸ hv₂⟩⟩
      exact Quot.sound hadj.reachable
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card B := Fintype.card_le_of_injective f hinj
    _ = B.card := Fintype.card_coe B

private lemma walk_avoid_insert_mem {m k : ℕ} {ι : Type*} [DecidableEq ι]
    (p : ι → Fin k ↪ Fin m) (d : ι) (J : Finset ι) :
    ∀ {u v : ↥(insert d J)}
      (w : ((overlapGraph p).induce (insert d J : Finset ι)).Walk u v),
      (⟨d, Finset.mem_insert_self d J⟩ : ↥(insert d J)) ∉ w.support →
        ∃ hu : u.1 ∈ J, ∃ hv : v.1 ∈ J,
          ((overlapGraph p).induce J).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩
  | u, _, .nil, hnot => by
    have hud : u.1 ≠ d := fun h ↦
      hnot ((Subtype.ext h : u = ⟨d, Finset.mem_insert_self d J⟩) ▸
        SimpleGraph.Walk.start_mem_support _)
    have hu : u.1 ∈ J := (Finset.mem_insert.mp u.2).resolve_left hud
    exact ⟨hu, hu, SimpleGraph.Reachable.refl _⟩
  | u, v, .cons hadj rest, hnot => by
    have hud : u.1 ≠ d := fun h ↦
      hnot ((Subtype.ext h : u = ⟨d, Finset.mem_insert_self d J⟩) ▸
        SimpleGraph.Walk.start_mem_support _)
    have hu : u.1 ∈ J := (Finset.mem_insert.mp u.2).resolve_left hud
    have hnot' : (⟨d, Finset.mem_insert_self d J⟩ : ↥(insert d J)) ∉ rest.support :=
      fun h ↦ hnot (SimpleGraph.Walk.support_subset_support_cons _ _ h)
    obtain ⟨hz, hv, hrest⟩ := walk_avoid_insert_mem p d J rest hnot'
    have hadjJ : ((overlapGraph p).induce J).Adj ⟨u.1, hu⟩ ⟨_, hz⟩ := hadj
    exact ⟨hu, hv, hadjJ.reachable.trans hrest⟩

private noncomputable def connectedComponentInsertEquiv {m k : ℕ} {ι : Type*} [DecidableEq ι]
    (p : ι → Fin k ↪ Fin m) {d : ι} {J : Finset ι} (hd : d ∉ J) :
    ((overlapGraph p).induce (insert d J : Finset ι)).ConnectedComponent ≃
      ({C : ((overlapGraph p).induce J).ConnectedComponent // ¬ overlapsComp p J d C} ⊕
        Unit) :=
  let G := overlapGraph p
  let G_J := G.induce J
  let G_ins := G.induce (insert d J : Finset ι)
  let d_ins : ↥(insert d J) := ⟨d, Finset.mem_insert_self d J⟩
  let Cd : G_ins.ConnectedComponent := G_ins.connectedComponentMk d_ins
  let incl : G_J →g G_ins := ⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun h ↦ h⟩
  let mapC : G_J.ConnectedComponent → G_ins.ConnectedComponent :=
    Quot.lift (fun x ↦ G_ins.connectedComponentMk (incl x)) fun _ _ h ↦ Quot.sound (h.map incl)
  let _ : DecidableEq G_ins.ConnectedComponent := Classical.decEq _
  have reach_avoid : ∀ {u v : ↥(insert d J)},
      G_ins.connectedComponentMk u ≠ Cd → G_ins.Reachable u v →
        ∃ hu : u.1 ∈ J, ∃ hv : v.1 ∈ J, G_J.Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    intro u v hne ⟨w⟩
    refine walk_avoid_insert_mem p d J w fun hmem ↦ hne ?_
    exact Quot.sound (SimpleGraph.Reachable.trans ⟨w.takeUntil d_ins hmem⟩
      (SimpleGraph.Reachable.refl _))
  have mapC_eq_iff : ∀ C : G_J.ConnectedComponent, mapC C = Cd ↔ overlapsComp p J d C := by
    intro C
    obtain ⟨x, rfl⟩ := Quot.exists_rep C
    constructor
    · intro hEq
      have hr : G_ins.Reachable d_ins (incl x) :=
        SimpleGraph.ConnectedComponent.eq.mp hEq.symm
      obtain ⟨w⟩ := hr
      have hpath : ∀ {v₀ : ↥(insert d J)} (hv₀ : d_ins ≠ v₀) (q : G_ins.Walk d_ins v₀),
          q.support.Nodup → ∃ y : ↥(insert d J), G_ins.Adj d_ins y ∧
            ∃ hy : y.1 ∈ J, ∃ hv : v₀.1 ∈ J, G_J.Reachable ⟨y.1, hy⟩ ⟨v₀.1, hv⟩ := by
        intro v₀ hv₀ q hnodup
        cases q with
        | nil => exact absurd rfl hv₀
        | @cons _ z _ hadj rest =>
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          obtain ⟨hz, hv, hrest⟩ := walk_avoid_insert_mem p d J rest hnodup.1
          exact ⟨z, hadj, hz, hv, hrest⟩
      have hne : d_ins ≠ incl x := fun h ↦ hd (by
        have h' : d = x.1 := congrArg Subtype.val h
        rw [h']; exact x.2)
      obtain ⟨y, hadj, hy, _, hrest⟩ := hpath hne w.toPath.val w.toPath.isPath.support_nodup
      exact ⟨⟨y.1, hy⟩, Quot.sound hrest, hadj⟩
    · rintro ⟨y, hy, hadj⟩
      rw [← hy]
      have hadj' : G_ins.Adj d_ins (incl y) := hadj
      exact Quot.sound hadj'.reachable.symm
  let toFun (K : G_ins.ConnectedComponent) :
      {C : G_J.ConnectedComponent // ¬ overlapsComp p J d C} ⊕ Unit :=
    if hK : K = Cd then .inr ()
    else
      let u := Quot.out K
      have huK : G_ins.connectedComponentMk u = K := Quot.out_eq K
      have huJ : u.1 ∈ J :=
        (reach_avoid (huK.symm ▸ hK) (SimpleGraph.Reachable.refl u)).1
      let C := G_J.connectedComponentMk ⟨u.1, huJ⟩
      have hnot : ¬ overlapsComp p J d C := by
        rw [← mapC_eq_iff C]
        have hmap : mapC C = K := by
          have hsub : incl ⟨u.1, huJ⟩ = u := Subtype.ext rfl
          change G_ins.connectedComponentMk (incl ⟨u.1, huJ⟩) = K
          rw [hsub]; exact huK
        exact hmap.symm ▸ hK
      .inl ⟨C, hnot⟩
  { toFun := toFun
    invFun := Sum.elim (fun C ↦ mapC C.1) (fun _ ↦ Cd)
    left_inv := fun K ↦ by
      dsimp only [toFun]
      by_cases hK : K = Cd
      · simp [hK]
      · simp only [hK, ↓reduceDIte, Sum.elim_inl]
        have hmap_coe : ∀ (u : ↥(insert d J)) (hu : u.1 ∈ J),
            mapC (G_J.connectedComponentMk ⟨u.1, hu⟩) = G_ins.connectedComponentMk u :=
          fun u hu ↦ congrArg G_ins.connectedComponentMk (Subtype.ext rfl)
        exact (hmap_coe _ _).trans (Quot.out_eq K)
    right_inv := fun z ↦ by
      rcases z with ⟨C, hnot⟩ | ⟨⟩
      · have hne : mapC C ≠ Cd := fun h ↦ hnot ((mapC_eq_iff C).mp h)
        dsimp only [toFun, Sum.elim_inl]
        rw [dite_eq_right hne]
        congr 1
        apply Subtype.ext
        obtain ⟨x, rfl⟩ := Quot.exists_rep C
        let u := Quot.out (mapC (G_J.connectedComponentMk x))
        have hu_eq : G_ins.connectedComponentMk u = mapC (G_J.connectedComponentMk x) :=
          Quot.out_eq _
        have hr : G_ins.Reachable u (incl x) := SimpleGraph.ConnectedComponent.eq.mp hu_eq
        have hne' : G_ins.connectedComponentMk u ≠ Cd := by rw [hu_eq]; exact hne
        obtain ⟨_, _, hJ⟩ := reach_avoid hne' hr
        exact Quot.sound hJ
      · dsimp only [toFun, Sum.elim_inr]; exact dite_eq_left rfl }

private lemma potential_insert_le {m k : ℕ} {ι : Type*} [DecidableEq ι]
    (p : ι → Fin k ↪ Fin m) {d : ι} {J : Finset ι} (hd : d ∉ J) :
    ((familyVerts fun j : ↥(insert d J) ↦ p j.1).card : ℤ) -
        (Nat.card ((overlapGraph p).induce (insert d J : Finset ι)).ConnectedComponent : ℤ) ≤
      ((familyVerts fun j : J ↦ p j.1).card : ℤ) -
        (Nat.card ((overlapGraph p).induce J).ConnectedComponent : ℤ) + ((k : ℤ) - 1) := by
  classical
  let _ : Fintype ((overlapGraph p).induce J).ConnectedComponent := Fintype.ofFinite _
  let S := Finset.univ.filter (overlapsComp p J d)
  let S_not := Finset.univ.filter (fun C ↦ ¬ overlapsComp p J d C)
  have hdisj : Disjoint S_not S := Finset.disjoint_left.mpr fun C h₁ h₂ ↦
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hunion : S_not ∪ S = Finset.univ := by
    ext C
    simp only [S_not, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em']
  have hSnot : Nat.card {C : ((overlapGraph p).induce J).ConnectedComponent //
      ¬ overlapsComp p J d C} = S_not.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S_not]
    exact Fintype.card_congr
      ⟨fun C ↦ ⟨C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩⟩,
       fun C ↦ ⟨C.1, (Finset.mem_filter.mp C.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcomp_sum :
      Nat.card {C : ((overlapGraph p).induce J).ConnectedComponent // ¬ overlapsComp p J d C} +
        S.card = Nat.card ((overlapGraph p).induce J).ConnectedComponent := by
    rw [hSnot, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have heq := Nat.card_congr (connectedComponentInsertEquiv p hd)
  rw [Nat.card_sum, @Nat.card_unique Unit _] at heq
  have hcard_c :
      Nat.card ((overlapGraph p).induce (insert d J : Finset ι)).ConnectedComponent + S.card =
        Nat.card ((overlapGraph p).induce J).ConnectedComponent + 1 := by omega
  have hcard_v := card_familyVerts_insert p d J
  have hcard_inter : S.card ≤
      (Finset.univ.image (p d) ∩ familyVerts fun j : J ↦ p j.1).card := by
    convert card_overlapsComp_le_card_inter p d J
  omega

private lemma familyVerts_congr_set {m k : ℕ} {ι : Type*} (p : ι → Fin k ↪ Fin m)
    {A B : Finset ι} (h : A = B) :
    (familyVerts fun j : A ↦ p j).card = (familyVerts fun j : B ↦ p j).card := by
  subst h; rfl

private lemma induce_connectedComponent_congr {ι : Type*} (G : SimpleGraph ι)
    {A B : Finset ι} (h : A = B) :
    Nat.card (G.induce A).ConnectedComponent = Nat.card (G.induce B).ConnectedComponent := by
  subst h; rfl

/-- Inductive potential bound on `(familyVerts (p|_K)).card - c(overlapGraph p|_K)` for any
nested subsets `J ⊆ K : Finset ι` (including `J = ∅`). -/
theorem card_familyVerts_sub_card_connectedComponent_le {m k : ℕ} {ι : Type*}
    (p : ι → Fin k ↪ Fin m) {J K : Finset ι} (hJK : J ⊆ K) :
    ((familyVerts fun j : K ↦ p j).card : ℤ) -
        (Nat.card ((overlapGraph p).induce K).ConnectedComponent : ℤ) ≤
      ((familyVerts fun j : J ↦ p j).card : ℤ) -
        (Nat.card ((overlapGraph p).induce J).ConnectedComponent : ℤ) +
        ((K.card - J.card : ℕ) : ℤ) * ((k : ℤ) - 1) := by
  classical
  have hstep : ∀ D : Finset ι, Disjoint D J →
      ((familyVerts fun j : ↥(J ∪ D) ↦ p j).card : ℤ) -
          (Nat.card ((overlapGraph p).induce (J ∪ D : Finset ι)).ConnectedComponent : ℤ) ≤
        ((familyVerts fun j : J ↦ p j).card : ℤ) -
          (Nat.card ((overlapGraph p).induce J).ConnectedComponent : ℤ) +
          (D.card : ℤ) * ((k : ℤ) - 1) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      rw [familyVerts_congr_set p (Finset.union_empty J),
        induce_connectedComponent_congr (overlapGraph p) (Finset.union_empty J)]
      simp
    | @insert d D hd ih =>
      intro hdisj
      have hdisjD : Disjoint D J := (Finset.disjoint_insert_left.mp hdisj).2
      have hdJ : d ∉ J := (Finset.disjoint_insert_left.mp hdisj).1
      have hdJD : d ∉ J ∪ D := by simp [hdJ, hd]
      have hunion : J ∪ insert d D = insert d (J ∪ D) := Finset.union_insert _ _ _
      rw [familyVerts_congr_set p hunion,
        induce_connectedComponent_congr (overlapGraph p) hunion,
        Finset.card_insert_of_notMem hd]
      have h1 := potential_insert_le p hdJD
      have h2 := ih hdisjD
      push_cast
      linarith
  have hK : J ∪ (K \ J) = K := Finset.union_sdiff_of_subset hJK
  have hcard : K.card - J.card = (K \ J).card := Finset.card_sdiff_of_subset hJK ▸ rfl
  rw [← familyVerts_congr_set p hK, ← induce_connectedComponent_congr (overlapGraph p) hK, hcard]
  exact hstep (K \ J) disjoint_sdiff_self_left

/-- Global vertex-component bound `(familyVerts p).card + |ι| ≤ |ι| * k + c(overlapGraph p)`. -/
theorem card_familyVerts_le_add_card_connectedComponent {m k : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Fin k ↪ Fin m) :
    (familyVerts p).card + Fintype.card ι ≤
      Fintype.card ι * k + Nat.card (overlapGraph p).ConnectedComponent := by
  classical
  have hpot := card_familyVerts_sub_card_connectedComponent_le p
    (Finset.empty_subset (Finset.univ : Finset ι))
  have hV_empty : (familyVerts fun j : (∅ : Finset ι) ↦ p j).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨⟨j, hj⟩, _⟩ := mem_familyVerts.mp hv
    exact Finset.notMem_empty j hj
  have hc_empty :
      Nat.card ((overlapGraph p).induce (∅ : Finset ι)).ConnectedComponent = 0 := by
    let _ : IsEmpty ((overlapGraph p).induce (∅ : Finset ι)).ConnectedComponent :=
      ⟨fun C ↦ Quot.inductionOn C fun x ↦ Finset.notMem_empty x.1 x.2⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have hV_univ : (familyVerts fun j : (Finset.univ : Finset ι) ↦ p j).card =
      (familyVerts p).card := by
    congr 1
    ext v
    simp
  have hc_univ :
      Nat.card ((overlapGraph p).induce (Finset.univ : Finset ι)).ConnectedComponent =
        Nat.card (overlapGraph p).ConnectedComponent := by
    refine Nat.card_congr (SimpleGraph.Iso.connectedComponentEquiv ?_)
    exact ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun {_ _} ↦ Iff.rfl⟩
  rw [hV_empty, hc_empty, hV_univ, hc_univ, Finset.card_empty, Finset.card_univ,
    Nat.sub_zero] at hpot
  zify
  linarith

end OverlapPotential

/-! ### 4. Disjoint Block-Gluing Covariance Estimate -/

section DisjointBlockCov

/-- Uniform-in-`σ` covariance bound between two subfamilies `J₁, J₂ : Finset ι` whose vertex
unions `familyVerts (p|_{J₁})` and `familyVerts (p|_{J₂})` are disjoint in `Fin m`. -/
theorem exists_const_family_disjoint_cov_le {m k : ℕ} {ι : Type*}
    (F : SimpleGraph (Fin k)) (r : Fin k → ℕ) (p : ι → Fin k ↪ Fin m) (J₁ J₂ : Finset ι)
    (hdisj : Disjoint (familyVerts fun a : J₁ ↦ p a.1) (familyVerts fun b : J₂ ↦ p b.1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → ∀ σ : Fin m ↪ Fin n,
      |(deakTreeMeasure n hn).real
            ({T | ∀ a ∈ J₁, HasLabeledForest F r ((p a).trans σ) T} ∩
              {T | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T}) -
          (deakTreeMeasure n hn).real
            {T | ∀ a ∈ J₁, HasLabeledForest F r ((p a).trans σ) T} *
          (deakTreeMeasure n hn).real
            {T | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T}| ≤
        C * (deakTreeMeasure n hn).real
              {T | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T} *
          (n : ℝ) ^ ((Nat.card (familyGraph F fun a : J₁ ↦ p a.1).ConnectedComponent : ℤ) -
            ((familyVerts fun a : J₁ ↦ p a.1).card : ℤ) - 1) := by
  let p₁ : J₁ → Fin k ↪ Fin m := fun a ↦ p a.1
  let p₂ : J₂ → Fin k ↪ Fin m := fun b ↦ p b.1
  have hsub₁ : ∀ {n : ℕ} (σ : Fin m ↪ Fin n), {T : LabeledTree n | ∀ a ∈ J₁,
      HasLabeledForest F r ((p a).trans σ) T} =
      {T : LabeledTree n | ∀ a : J₁, HasLabeledForest F r ((p₁ a).trans σ) T} := by
    intro n σ; ext T; simp [p₁]
  have hsub₂ : ∀ {n : ℕ} (σ : Fin m ↪ Fin n), {T : LabeledTree n | ∀ b ∈ J₂,
      HasLabeledForest F r ((p b).trans σ) T} =
      {T : LabeledTree n | ∀ b : J₂, HasLabeledForest F r ((p₂ b).trans σ) T} := by
    intro n σ; ext T; simp [p₂]
  by_cases hval : IsValidFamilyGluing F r p₁ ∧ IsValidFamilyGluing F r p₂
  · obtain ⟨hval₁, hval₂⟩ := hval
    have hg₁ : (familyGraph F p₁).IsAcyclic := ((isValidFamilyGluing_def F r p₁).mp hval₁).1
    have hg₂ : (familyGraph F p₂).IsAcyclic := ((isValidFamilyGluing_def F r p₂).mp hval₂).1
    obtain ⟨C, hC, N, hN, hbound⟩ := exists_const_glued_inter_sub_mul_le
      (familyGraph F p₁) hg₁ (familyRemDeg F r p₁)
      (familyGraph F p₂) hg₂ (familyRemDeg F r p₂)
    refine ⟨C, hC, N, hN, fun n hn hnN σ ↦ ?_⟩
    have hdisjσ : Disjoint (Set.range ((familyEmb p₁).trans σ))
        (Set.range ((familyEmb p₂).trans σ)) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u, rfl⟩ ⟨v, huv⟩
      have heq := σ.injective huv.symm
      exact Finset.disjoint_left.mp hdisj
        (familyEmb_mem p₁ u) (heq ▸ familyEmb_mem p₂ v)
    have hE₁ : {T : LabeledTree n | ∀ a ∈ J₁, HasLabeledForest F r ((p a).trans σ) T} =
        {T | HasLabeledForest (familyGraph F p₁) (familyRemDeg F r p₁)
          ((familyEmb p₁).trans σ) T} := by
      rw [hsub₁]; exact Set.ext (hasLabeledForest_forall_trans_iff_of_isValidFamilyGluing hval₁ σ)
    have hE₂ : {T : LabeledTree n | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T} =
        {T | HasLabeledForest (familyGraph F p₂) (familyRemDeg F r p₂)
          ((familyEmb p₂).trans σ) T} := by
      rw [hsub₂]; exact Set.ext (hasLabeledForest_forall_trans_iff_of_isValidFamilyGluing hval₂ σ)
    rw [hE₁, hE₂]
    exact hbound n hn hnN ((familyEmb p₁).trans σ) ((familyEmb p₂).trans σ) hdisjσ
  · refine ⟨0, le_rfl, 2, le_rfl, fun n hn _ σ ↦ ?_⟩
    have hzero : (deakTreeMeasure n hn).real
          ({T | ∀ a ∈ J₁, HasLabeledForest F r ((p a).trans σ) T} ∩
            {T | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T}) = 0 ∧
        (deakTreeMeasure n hn).real
            {T | ∀ a ∈ J₁, HasLabeledForest F r ((p a).trans σ) T} *
          (deakTreeMeasure n hn).real
            {T | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T} = 0 := by
      rw [not_and_or] at hval
      rcases hval with hn₁ | hn₂
      · have hn₁σ : ¬ IsValidFamilyGluing F r (fun a : J₁ ↦ (p₁ a).trans σ) :=
          fun h ↦ hn₁ ((isValidFamilyGluing_trans_iff F r p₁ σ).mp h)
        have hE : {T : LabeledTree n | ∀ a ∈ J₁, HasLabeledForest F r ((p a).trans σ) T} = ∅ := by
          rw [hsub₁]
          exact Set.eq_empty_iff_forall_notMem.mpr fun T ↦
            not_hasLabeledForest_forall_of_not_isValidFamilyGluing hn₁σ T
        rw [hE, Set.empty_inter, measureReal_empty, zero_mul]
        exact ⟨rfl, rfl⟩
      · have hn₂σ : ¬ IsValidFamilyGluing F r (fun b : J₂ ↦ (p₂ b).trans σ) :=
          fun h ↦ hn₂ ((isValidFamilyGluing_trans_iff F r p₂ σ).mp h)
        have hE : {T : LabeledTree n | ∀ b ∈ J₂, HasLabeledForest F r ((p b).trans σ) T} = ∅ := by
          rw [hsub₂]
          exact Set.eq_empty_iff_forall_notMem.mpr fun T ↦
            not_hasLabeledForest_forall_of_not_isValidFamilyGluing hn₂σ T
        rw [hE, Set.inter_empty, measureReal_empty, mul_zero]
        exact ⟨rfl, rfl⟩
    rw [hzero.1, hzero.2, sub_self, abs_zero, zero_mul, zero_mul]

end DisjointBlockCov

end Papers.arxiv_1401_2521
