module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1409_6142.OrbitTree

/-!
# Reduction Edge, Liftability Inheritance, and Orbital Words

This module formalizes Section 5.2 of Klimann–Picantin–Savchuk (`arXiv:1409.6142v1`):
existence and uniqueness of the reduction edge `e₂` and reduction orbit `𝒪₂` at the connection
degree `cd(A)` (Definition 16), general liftability inheritance across levels, the 2-extension
dichotomy at vertices below `cd(A)` (Lemma 17), `e₂`-liftable paths and orbital words
(Definitions 18–19), common orbital successors (Lemma 20), full-orbit suffix realization
(Lemma 21), and infinitely many occurrences of every state in any orbital subtree (Proposition 22).

## Main declarations

* `Papers.«arxiv-1409.6142».Mealy.HasReductionEdge`, `reductionOrbit`, `reductionEdge`,
  `minorOrbit`, `minorEdge`, `IsReversible.splitVertex_outgoing_dichotomy`
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.isLiftableTo_of_isLiftableTo_of_level_le`,
  `OrbitEdge.eq_of_isLiftableTo_of_level_eq`,
  `IsReversible.isLiftableTo_reductionEdge_or_minorEdge`
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.outgoingFinset_two_extends` (Lemma 17)
* `Papers.«arxiv-1409.6142».Mealy.IsE2LiftableFinPath`, `IsE2LiftableBranch`, `IsOrbital`,
  `IsReversible.isOrbital_iff_forall_factor`, `IsReversible.isOrbital_of_infix`,
  `IsReversible.natCard_orbital_extensions_eq_two`
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.exists_common_orbital_suffix` (Lemma 20)
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.exists_word_mem_supp_with_suffix` (Lemma 21)
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.infinite_orbital_extensions_ending_with`
  (Proposition 22)

## Source correspondence

* `arXiv:1409.6142v1`, Section 5.2: Definition 16 (`e₂` and `𝒪₂`), Lemma 17, Definition 18,
  Definition 19, Lemma 20, Lemma 21, and Proposition 22.

## Formalization notes

* `arXiv:1409.6142v1`, Definition 19 (`3statenonBurnside.tex:1515-1516`), writes *"all its length
  `cd(A)` factors belong to the reduction orbit `𝒪₂`"*, whereas `𝒪₂` consists of words of length
  `cd(A) + 1` (as correctly stated in lines 1522 and 1582–1583). Here `IsOrbital` is defined
  faithfully via `e₂`-liftable paths and proven equivalent to all length-`(cd(A) + 1)` factors
  belonging to `𝒪₂`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1409_6142
namespace Mealy

variable {Q X : Type*}

private theorem orbitEdge_eq_of_termVertex_eq {A : Mealy Q X} {e₁ e₂ : A.OrbitEdge}
    (h : e₁.termVertex = e₂.termVertex) : e₁ = e₂ := by
  rcases e₁ with ⟨n₁, s₁, d₁, p₁⟩; rcases e₂ with ⟨n₂, s₂, d₂, p₂⟩
  rw [OrbitEdge.termVertex_def, OrbitEdge.termVertex_def] at h
  injection h with hn hd; cases Nat.succ.inj hn; cases hd; subst p₁ p₂; rfl

private theorem orbitEdge_eq_of_level_eq_of_dst_eq {A : Mealy Q X} {e₁ e₂ : A.OrbitEdge}
    (hl : e₁.level = e₂.level) (hd : HEq e₁.dst e₂.dst) : e₁ = e₂ := by
  refine orbitEdge_eq_of_termVertex_eq ?_
  rw [OrbitEdge.termVertex_def, OrbitEdge.termVertex_def, OrbitVertex.mk.injEq]
  exact ⟨congrArg Nat.succ hl, hd⟩

private theorem finset_eq_of_subset_of_sum_eq {α : Type*} {S T : Finset α}
    {f : α → ℕ} (hsub : S ⊆ T) (hsum : ∑ x ∈ S, f x = ∑ x ∈ T, f x)
    (hpos : ∀ x ∈ T, 1 ≤ f x) : T = S := by
  classical
  ext x; refine ⟨fun hx ↦ by_contra fun hnx ↦ ?_, fun hx ↦ hsub hx⟩
  have hle := Finset.sum_le_sum_of_subset (Finset.subset_erase.mpr ⟨hsub, hnx⟩) (f := f)
  have hadd := Finset.add_sum_erase T f hx
  have := hpos x hx; omega

/-! ### 1. Reduction Edge `e₂`, Minor Edge `e₁`, and Dichotomy at `Λ(A)` -/

/-- A Mealy automaton `A` admits a reduction edge at level `d` if some edge at level `d` has
label `2`. -/
def HasReductionEdge (A : Mealy Q X) (d : ℕ) : Prop :=
  ∃ D : (A.pow (d + 1)).Component, (OrbitEdge.mkOfDst A D).label = 2

theorem hasReductionEdge_def (A : Mealy Q X) (d : ℕ) :
    A.HasReductionEdge d =
      ∃ D : (A.pow (d + 1)).Component, (OrbitEdge.mkOfDst A D).label = 2 := by rfl

@[grind =] theorem hasReductionEdge_iff (A : Mealy Q X) (d : ℕ) :
    A.HasReductionEdge d ↔
      ∃ D : (A.pow (d + 1)).Component, (OrbitEdge.mkOfDst A D).label = 2 := by rfl

theorem hasReductionEdge_iff_exists_edge (A : Mealy Q X) (d : ℕ) :
    A.HasReductionEdge d ↔ ∃ e : A.OrbitEdge, e.level = d ∧ e.label = 2 := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨OrbitEdge.mkOfDst A D, OrbitEdge.mkOfDst_level A D, hD⟩,
    fun ⟨e, hel, hlab⟩ ↦ ?_⟩
  rcases e with ⟨_, _, D, ep⟩; dsimp only at hel; subst hel; subst ep
  refine ⟨D, ?_⟩
  rwa [OrbitEdge.mkOfDst_def]

/-- The reduction orbit `𝒪₂(A)` at level `d + 1` chosen from `hRed : A.HasReductionEdge d`. -/
noncomputable def reductionOrbit (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    (A.pow (d + 1)).Component :=
  Classical.choose ((A.hasReductionEdge_iff d).mp hRed)

theorem reductionOrbit_def (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    A.reductionOrbit d hRed = Classical.choose ((A.hasReductionEdge_iff d).mp hRed) := by rfl

/-- The reduction edge `e₂` at level `d` ending at `A.reductionOrbit d hRed`. -/
noncomputable def reductionEdge (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    A.OrbitEdge :=
  ⟨d, A.componentParent (A.reductionOrbit d hRed), A.reductionOrbit d hRed, rfl⟩

theorem reductionEdge_def (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    A.reductionEdge d hRed =
      ⟨d, A.componentParent (A.reductionOrbit d hRed), A.reductionOrbit d hRed, rfl⟩ := by rfl

theorem reductionEdge_eq_mkOfDst (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    A.reductionEdge d hRed = OrbitEdge.mkOfDst A (A.reductionOrbit d hRed) := by
  rw [reductionEdge_def, OrbitEdge.mkOfDst_def]

@[simp, grind =] theorem reductionEdge_level (A : Mealy Q X) (d : ℕ)
    (hRed : A.HasReductionEdge d) : (A.reductionEdge d hRed).level = d := by rfl

theorem reductionEdge_dst_eq (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    HEq (A.reductionEdge d hRed).dst (A.reductionOrbit d hRed) := by
  rw [reductionEdge_def]

theorem reductionEdge_dst_supp_eq (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) :
    HEq (A.reductionEdge d hRed).dst.supp (A.reductionOrbit d hRed).supp := by
  rw [reductionEdge_def]

theorem mem_reductionEdge_dst_supp_iff (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (v : List.Vector Q (d + 1)) :
    v ∈ ((A.reductionEdge_level d hRed ▸ (A.reductionEdge d hRed).dst :
      (A.pow (d + 1)).Component)).supp ↔ v ∈ (A.reductionOrbit d hRed).supp := by
  have hrec : ∀ {m : ℕ} (hm : m = d) (D : (A.pow (m + 1)).Component),
      HEq D (A.reductionOrbit d hRed) →
        (hm ▸ D : (A.pow (d + 1)).Component) = A.reductionOrbit d hRed := by
    rintro _ rfl D hD; exact eq_of_heq hD
  rw [hrec (A.reductionEdge_level d hRed) (A.reductionEdge d hRed).dst
    (A.reductionEdge_dst_eq d hRed)]

@[simp, grind =] theorem reductionEdge_label (A : Mealy Q X) (d : ℕ)
    (hRed : A.HasReductionEdge d) : (A.reductionEdge d hRed).label = 2 := by
  rw [A.reductionEdge_eq_mkOfDst d hRed]
  exact Classical.choose_spec ((A.hasReductionEdge_iff d).mp hRed)

theorem IsReversible.eq_reductionEdge_of_level_eq_of_label_eq_two [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd_conn : (A.pow d).IsConnected) (hRed : A.HasReductionEdge d) {e : A.OrbitEdge}
    (hel : e.level = d) (hlab : e.label = 2) : e = A.reductionEdge d hRed := by
  refine hRev.outgoing_edge_eq_of_label_eq_two hCard ?_ hlab (A.reductionEdge_label d hRed)
  exact (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn (by simp [hel])).trans
    (A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn (by simp)).symm

/-- Size of the reduction orbit `𝒪₂` equals `2 * Nat.card Q ^ d`. -/
theorem IsReversible.natCard_reductionOrbit_supp [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) {d : ℕ} (hd_conn : (A.pow d).IsConnected)
    (hRed : A.HasReductionEdge d) :
    Nat.card (A.reductionOrbit d hRed).supp = 2 * Nat.card Q ^ d := by
  have hdst := hRev.natCard_dst_eq_mul_label (A.reductionEdge d hRed)
  have hlab := A.reductionEdge_label d hRed
  rw [A.reductionEdge_def d hRed] at hdst hlab
  have hsrc : A.componentParent (A.reductionOrbit d hRed) = A.splitVertex hd_conn :=
    A.component_eq_splitVertex hd_conn _
  dsimp only at hdst hlab
  rw [hlab, hsrc, A.natCard_supp_splitVertex hd_conn, mul_comm] at hdst
  exact hdst

private theorem outgoing_splitVertex_cases [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) :
    (∀ e ∈ A.outgoingFinset (A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1),
        e.label = 1) ∨
      ∃ e₂ e₁ : A.OrbitEdge,
        e₂.initVertex = A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1 ∧
        e₁.initVertex = A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1 ∧
        e₂.label = 2 ∧ e₁.label = 1 ∧
        ∀ e : A.OrbitEdge,
          e ∈ A.outgoingFinset (A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1) ↔
            e = e₂ ∨ e = e₁ := by
  classical
  have _ : Nonempty Q := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Q)).1
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  let V := A.splitOrbitVertex hd_conn
  let S := A.outgoingFinset V
  have hsum : ∑ e ∈ S, e.label = 3 := hCard ▸ hRev.sum_outgoing_labels_eq_card V
  have hmem_bd : ∀ e ∈ S, e.label = 1 ∨ e.label = 2 := fun e he ↦ by
    have h1 := hRev.one_le_label e
    have hinit : e.initVertex = V := (A.mem_outgoingFinset V e).mp he
    have h2 : e.label < 3 := hCard ▸ hRev.label_lt_card_of_connectionDegree_le hd (by
      rw [← OrbitEdge.initVertex_level, hinit, splitOrbitVertex_level])
    omega
  by_cases hex2 : ∃ e₂ ∈ S, e₂.label = 2
  · obtain ⟨e₂, he₂S, he₂_lab⟩ := hex2
    have hS1 : ∑ e ∈ S.erase e₂, e.label = 1 := by
      have hadd := Finset.add_sum_erase S OrbitEdge.label he₂S
      omega
    have hne : (S.erase e₂).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hS1; omega
    obtain ⟨e₁, he₁S⟩ := hne
    have he₁_mem : e₁ ∈ S := Finset.mem_of_mem_erase he₁S
    have he₁_lab : e₁.label = 1 := by
      have hle : e₁.label ≤ ∑ e ∈ S.erase e₂, e.label :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he₁S
      have h1 := hRev.one_le_label e₁
      omega
    have hsub : {e₁} = S.erase e₂ := by
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he₁S)
      by_contra hlt
      have hgt : 2 ≤ (S.erase e₂).card := by
        rw [Finset.card_singleton] at hlt; omega
      have hcard_le : (S.erase e₂).card ≤ ∑ e ∈ S.erase e₂, e.label := by
        simpa using Finset.sum_le_sum (s := S.erase e₂) fun e he ↦
          hRev.one_le_label e
      omega
    refine Or.inr ⟨e₂, e₁, (A.mem_outgoingFinset V e₂).mp he₂S,
      (A.mem_outgoingFinset V e₁).mp he₁_mem, he₂_lab, he₁_lab, fun e ↦ ?_⟩
    change e ∈ S ↔ _
    rw [← Finset.insert_erase he₂S, ← hsub, Finset.mem_insert, Finset.mem_singleton]
  · refine Or.inl fun e he ↦ ?_
    rcases hmem_bd e he with h1 | h2
    · exact h1
    · exact absurd ⟨e, he, h2⟩ hex2

/-- Dichotomy for the outgoing edges of `Λ(A)` in a 3-state reversible automaton with
`A.connectionDegree = (d : ℕ∞)`: either `A` has no reduction edge and every edge exiting `Λ(A)`
has label `1`, or `A` has a unique reduction edge `e₂` (label `2`) and one minor edge `e₁`
(label `1`). -/
theorem IsReversible.splitVertex_outgoing_dichotomy [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) :
    (¬ A.HasReductionEdge d ∧
        ∀ e ∈ A.outgoingFinset (A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1),
          e.label = 1) ∨
      ∃ hRed : A.HasReductionEdge d, ∃ e₁ : A.OrbitEdge,
        e₁.initVertex = A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1 ∧
        e₁.label = 1 ∧
        ∀ e : A.OrbitEdge,
          e ∈ A.outgoingFinset (A.splitOrbitVertex (A.connectionDegree_eq_coe_iff.mp hd).1) ↔
            e = A.reductionEdge d hRed ∨ e = e₁ := by
  classical
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  rcases outgoing_splitVertex_cases hRev hCard hd with hAll | ⟨e₂, e₁, h2i, h1i, h2l, h1l, hset⟩
  · refine Or.inl ⟨fun hRed ↦ ?_, hAll⟩
    have hmem : A.reductionEdge d hRed ∈ A.outgoingFinset (A.splitOrbitVertex hd_conn) := by
      rw [A.mem_outgoingFinset]
      exact A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn (by simp)
    have := hAll _ hmem; rw [A.reductionEdge_label] at this; omega
  · have hRed : A.HasReductionEdge d :=
      (A.hasReductionEdge_iff_exists_edge d).mpr ⟨e₂, by
        rw [← OrbitEdge.initVertex_level, h2i, splitOrbitVertex_level], h2l⟩
    have he₂_eq : e₂ = A.reductionEdge d hRed :=
      hRev.eq_reductionEdge_of_level_eq_of_label_eq_two hCard hd_conn hRed
        (by rw [← OrbitEdge.initVertex_level, h2i, splitOrbitVertex_level]) h2l
    subst he₂_eq; exact Or.inr ⟨hRed, e₁, h1i, h1l, hset⟩

/-- If a 3-state invertible-reversible automaton with finite connection degree has no reduction
edge, then it generates a finite group. -/
theorem IsReversible.finite_generatedGroup_of_not_hasReductionEdge [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3)
    {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hNo : ¬ A.HasReductionEdge d) :
    Finite (A.generatedGroup hInv) := by
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  rcases hRev.splitVertex_outgoing_dichotomy hCard hd with ⟨_, hAll⟩ | ⟨hRed, _⟩
  · exact A.finite_generatedGroup_of_splitVertex_labels_eq_one hInv hRev hd_conn
      fun e he ↦ hAll e ((A.mem_outgoingFinset _ e).mpr he)
  · exact absurd hRed hNo

/-- Existence and uniqueness of the minor component `𝒪₁` at level `d + 1` when
`A.HasReductionEdge d`. -/
theorem IsReversible.existsUnique_minorOrbit [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) :
    ∃! D : (A.pow (d + 1)).Component, (OrbitEdge.mkOfDst A D).label = 1 := by
  classical
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  rcases hRev.splitVertex_outgoing_dichotomy hCard hd with ⟨hNo, _⟩ | ⟨hRed', e₁, h1i, h1l, hset⟩
  · exact absurd hRed hNo
  · have he₁_lvl : e₁.level = d := by rw [← OrbitEdge.initVertex_level, h1i, splitOrbitVertex_level]
    rcases e₁ with ⟨el, esrc, D₁, ep⟩; dsimp only at he₁_lvl; subst he₁_lvl
    refine ⟨D₁, ?_, fun D hD ↦ ?_⟩
    · dsimp only
      have hmk : OrbitEdge.mkOfDst A D₁ = ⟨el, esrc, D₁, ep⟩ := by
        rw [OrbitEdge.mkOfDst_def]; subst ep; rfl
      rwa [hmk]
    · dsimp only at hD
      have hmem : OrbitEdge.mkOfDst A D ∈ A.outgoingFinset (A.splitOrbitVertex hd_conn) := by
        rw [A.mem_outgoingFinset]
        exact A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn (by simp)
      rw [hset] at hmem
      rcases hmem with heq | heq
      · have hlab := congrArg OrbitEdge.label heq
        rw [A.reductionEdge_label] at hlab; rw [hlab] at hD; omega
      · have hdst_heq : HEq (OrbitEdge.mkOfDst A D).dst D₁ := by rw [heq]
        have hmk_dst : HEq (OrbitEdge.mkOfDst A D).dst D := by rw [OrbitEdge.mkOfDst_def]
        exact eq_of_heq (hmk_dst.symm.trans hdst_heq)

/-- The unique minor orbit `𝒪₁` of label `1` at level `d + 1` when `A.HasReductionEdge d`. -/
noncomputable def minorOrbit [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) : (A.pow (d + 1)).Component :=
  Classical.choose (hRev.existsUnique_minorOrbit hCard hd hRed).exists

/-- The unique minor edge `e₁` of label `1` at level `d` when `A.HasReductionEdge d`. -/
noncomputable def minorEdge [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) : A.OrbitEdge :=
  let D := A.minorOrbit hRev hCard hd hRed
  ⟨d, A.componentParent D, D, rfl⟩

theorem minorEdge_def [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) :
    A.minorEdge hRev hCard hd hRed =
      ⟨d, A.componentParent (A.minorOrbit hRev hCard hd hRed),
        A.minorOrbit hRev hCard hd hRed, rfl⟩ := by rfl

theorem minorEdge_eq_mkOfDst [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) :
    A.minorEdge hRev hCard hd hRed =
      OrbitEdge.mkOfDst A (A.minorOrbit hRev hCard hd hRed) := by
  rw [minorEdge_def, OrbitEdge.mkOfDst_def]

@[simp, grind =] theorem minorEdge_level [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) : (A.minorEdge hRev hCard hd hRed).level = d := by rfl

theorem minorEdge_dst_eq [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) :
    HEq (A.minorEdge hRev hCard hd hRed).dst (A.minorOrbit hRev hCard hd hRed) := by
  rw [minorEdge_def]

@[simp, grind =] theorem minorEdge_label [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) : (A.minorEdge hRev hCard hd hRed).label = 1 := by
  rw [A.minorEdge_eq_mkOfDst hRev hCard hd hRed]
  exact Classical.choose_spec (hRev.existsUnique_minorOrbit hCard hd hRed).exists

theorem minorEdge_ne_reductionEdge [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) :
    A.minorEdge hRev hCard hd hRed ≠ A.reductionEdge d hRed := fun heq ↦ by
  have h1 := A.minorEdge_label hRev hCard hd hRed
  rw [heq, A.reductionEdge_label] at h1; omega

theorem IsReversible.eq_reductionEdge_or_minorEdge [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    {e : A.OrbitEdge} (hel : e.level = d) :
    e = A.reductionEdge d hRed ∨ e = A.minorEdge hRev hCard hd hRed := by
  classical
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  rcases hRev.splitVertex_outgoing_dichotomy hCard hd with ⟨hNo, _⟩ | ⟨hRed', e₁, h1i, h1l, hset⟩
  · exact absurd hRed hNo
  · have he₁_lvl : e₁.level = d := by rw [← OrbitEdge.initVertex_level, h1i, splitOrbitVertex_level]
    have he₁_eq : e₁ = A.minorEdge hRev hCard hd hRed := by
      rcases e₁ with ⟨el, esrc, D₁, ep⟩; dsimp only at he₁_lvl; subst he₁_lvl
      have huniq : D₁ = A.minorOrbit hRev hCard hd hRed :=
        (hRev.existsUnique_minorOrbit hCard hd hRed).unique
          (by
            have hmk : OrbitEdge.mkOfDst A D₁ = ⟨el, esrc, D₁, ep⟩ := by
              rw [OrbitEdge.mkOfDst_def]; subst ep; rfl
            rwa [hmk])
          (Classical.choose_spec (hRev.existsUnique_minorOrbit hCard hd hRed).exists)
      subst huniq; subst ep; rfl
    have he_mem : e ∈ A.outgoingFinset (A.splitOrbitVertex hd_conn) := by
      rw [A.mem_outgoingFinset]
      exact A.orbitVertex_eq_splitOrbitVertex_of_level_eq hd_conn (by simp [hel])
    rw [hset] at he_mem
    rcases he_mem with rfl | rfl
    · exact Or.inl (hRev.eq_reductionEdge_of_level_eq_of_label_eq_two hCard hd_conn hRed hel
        (A.reductionEdge_label d hRed'))
    · exact Or.inr he₁_eq

/-! ### 2. General Liftability Inheritance and Lemma 17 -/

/-- Two liftable edges from `e` to the same level must coincide. -/
theorem OrbitEdge.eq_of_isLiftableTo_of_level_eq {A : Mealy Q X} {e f₁ f₂ : A.OrbitEdge}
    (hf₁ : e.IsLiftableTo f₁) (hf₂ : e.IsLiftableTo f₂) (hl : f₁.level = f₂.level) :
    f₁ = f₂ := by
  rw [OrbitEdge.isLiftableTo_iff] at hf₁ hf₂
  obtain ⟨w, hw⟩ := (A.pow (e.level + 1)).component_supp_nonempty e.dst
  obtain ⟨v₁, hv₁, p₁, hp₁⟩ := hf₁ w hw
  obtain ⟨v₂, hv₂, p₂, hp₂⟩ := hf₂ w hw
  have hlen1 : p₁.length + (f₁.level + 1) = e.level + 1 := by
    have := congrArg List.length hp₁; simpa [v₁.toList_length, w.toList_length] using this
  have hlen2 : p₂.length + (f₂.level + 1) = e.level + 1 := by
    have := congrArg List.length hp₂; simpa [v₂.toList_length, w.toList_length] using this
  have hp_len : p₁.length = p₂.length := by omega
  have hv_list : v₁.toList = v₂.toList := by
    have hdrop := congrArg (List.drop p₁.length) (hp₁.trans hp₂.symm)
    rwa [List.drop_left' rfl, List.drop_left' hp_len.symm] at hdrop
  let v₁' : List.Vector Q (f₂.level + 1) := ⟨v₁.toList, by rw [v₁.toList_length, hl]⟩
  have hv₂' : v₁' ∈ f₂.dst.supp := by
    rwa [show v₁' = v₂ from List.Vector.eq v₁' v₂ hv_list]
  have hd : HEq f₁.dst f₂.dst := by
    rcases f₁ with ⟨l₁, s₁, d₁, _⟩; rcases f₂ with ⟨l₂, s₂, d₂, _⟩
    dsimp only at hl hv₁ hv₂' ⊢; subst hl
    have h1 := (A.pow (l₁ + 1)).componentOf_eq_of_mem_supp hv₁
    have h2 := (A.pow (l₁ + 1)).componentOf_eq_of_mem_supp hv₂'
    have hv_eq : v₁ = v₁' := List.Vector.eq v₁ v₁' rfl
    rw [hv_eq] at h1
    exact heq_of_eq (h1.symm.trans h2)
  exact orbitEdge_eq_of_level_eq_of_dst_eq hl hd

/-- In a reversible automaton `A`, if some word in `⊥(f)` admits a word in `⊥(g)` as a suffix,
then `f` is liftable to `g`. -/
theorem IsReversible.isLiftableTo_of_exists_suffix {A : Mealy Q X} (hRev : A.IsReversible)
    {f g : A.OrbitEdge} {v : List.Vector Q (f.level + 1)} (hv : v ∈ f.dst.supp)
    {u : List.Vector Q (g.level + 1)} (hu : u ∈ g.dst.supp) (hsuf : u.toList <:+ v.toList) :
    f.IsLiftableTo g := by
  rw [OrbitEdge.isLiftableTo_iff]
  intro z hz
  obtain ⟨pfx, hpfx⟩ := hsuf
  have hreach : (A.pow (f.level + 1)).underlyingGraph.Reachable v z := by
    rw [← (A.pow (f.level + 1)).componentOf_eq_iff,
      (A.pow (f.level + 1)).componentOf_eq_of_mem_supp hv,
      (A.pow (f.level + 1)).componentOf_eq_of_mem_supp hz]
  obtain ⟨τ, hτ, hτz⟩ := (hRev.pow_reachable_iff_mem_orbit_dual (f.level + 1) v z).mp hreach
  have hτ_rest : τ.restrict pfx ∈ A.dual.generatedGroup hRev.dual_isInvertible :=
    TreeAut.isSelfSimilar_iff.mp (A.dual.isSelfSimilar_generatedGroup _) τ hτ pfx
  let u' : List.Vector Q (g.level + 1) :=
    TreeAut.levelHom (g.level + 1) (τ.restrict pfx) u
  have hu'_supp : u' ∈ g.dst.supp := by
    rw [← (A.pow (g.level + 1)).componentOf_eq_of_mem_supp hu,
      (A.pow (g.level + 1)).mem_supp_componentOf_iff]
    exact (hRev.pow_reachable_iff_mem_orbit_dual (g.level + 1) u u').mpr
      ⟨τ.restrict pfx, hτ_rest, rfl⟩
  have hz_eq : z.toList = τ pfx ++ u'.toList := by
    have hl := congrArg List.Vector.toList hτz
    rw [TreeAut.levelHom_toList, ← hpfx, TreeAut.apply_append] at hl
    dsimp only [u']; rw [TreeAut.levelHom_toList]; exact hl.symm
  exact ⟨u', hu'_supp, ⟨τ pfx, hz_eq.symm⟩⟩

/-- **Liftability inheritance**: if `h` is liftable to both `f` and `g` and `g.level ≤ f.level`,
then `f` is liftable to `g`. -/
theorem IsReversible.isLiftableTo_of_isLiftableTo_of_level_le {A : Mealy Q X}
    (hRev : A.IsReversible) {h f g : A.OrbitEdge} (hf : h.IsLiftableTo f)
    (hg : h.IsLiftableTo g) (hl : g.level ≤ f.level) : f.IsLiftableTo g := by
  rw [OrbitEdge.isLiftableTo_iff] at hf hg
  obtain ⟨w, hw⟩ := (A.pow (h.level + 1)).component_supp_nonempty h.dst
  obtain ⟨vf, hvf, pf, hpf⟩ := hf w hw
  obtain ⟨vg, hvg, pg, hpg⟩ := hg w hw
  have hlenf : pf.length + (f.level + 1) = h.level + 1 := by
    have := congrArg List.length hpf; simpa [vf.toList_length, w.toList_length] using this
  have hleng : pg.length + (g.level + 1) = h.level + 1 := by
    have := congrArg List.length hpg; simpa [vg.toList_length, w.toList_length] using this
  have hle_p : pf.length ≤ pg.length := by omega
  let qfx := pg.drop pf.length
  have hsuf : qfx ++ vg.toList = vf.toList := by
    have hdrop := congrArg (List.drop pf.length) (hpf.trans hpg.symm)
    rw [List.drop_left' rfl, List.drop_append_of_le_length hle_p] at hdrop
    exact hdrop.symm
  exact hRev.isLiftableTo_of_exists_suffix hvf hvg ⟨qfx, hsuf⟩

/-- Every edge `e` at level `≥ d` in a 3-state reversible automaton with reduction edge `e₂` is
liftable either to `e₂` or to `e₁`, and never to both. -/
theorem IsReversible.isLiftableTo_reductionEdge_or_minorEdge [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    {e : A.OrbitEdge} (he : d ≤ e.level) :
    Xor (e.IsLiftableTo (A.reductionEdge d hRed))
      (e.IsLiftableTo (A.minorEdge hRev hCard hd hRed)) := by
  obtain ⟨f, hfl, hef⟩ := hRev.exists_edge_isLiftableTo_at_level e he
  have hnot_both : ¬ (e.IsLiftableTo (A.reductionEdge d hRed) ∧
      e.IsLiftableTo (A.minorEdge hRev hCard hd hRed)) := by
    rintro ⟨h2, h1⟩
    have heq := OrbitEdge.eq_of_isLiftableTo_of_level_eq h2 h1 rfl
    exact A.minorEdge_ne_reductionEdge hRev hCard hd hRed heq.symm
  rcases hRev.eq_reductionEdge_or_minorEdge hCard hd hRed hfl with rfl | rfl
  · exact Or.inl ⟨hef, fun h1 ↦ hnot_both ⟨hef, h1⟩⟩
  · exact Or.inr ⟨hef, fun h2 ↦ hnot_both ⟨h2, hef⟩⟩

/-- Every vertex `V` at level `≥ d` in a 3-state reversible automaton with reduction edge `e₂` has
either:
1. one outgoing `e₂`-liftable edge of label `2` and one non-`e₂`-liftable edge of label `1`, or
2. two outgoing `e₂`-liftable edges of label `1` each and one non-`e₂`-liftable edge of label `1`.
-/
theorem IsReversible.outgoingFinset_two_extends [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    {V : A.OrbitVertex} (hV : d ≤ V.level) :
    (∃ f₂ f₁ : A.OrbitEdge, f₂ ≠ f₁ ∧
        f₂.IsLiftableTo (A.reductionEdge d hRed) ∧ ¬ f₁.IsLiftableTo (A.reductionEdge d hRed) ∧
        f₂.label = 2 ∧ f₁.label = 1 ∧
        ∀ e : A.OrbitEdge, e ∈ A.outgoingFinset V ↔ e = f₂ ∨ e = f₁) ∨
      (∃ f₂ f₂' f₁ : A.OrbitEdge, f₂ ≠ f₂' ∧ f₂ ≠ f₁ ∧ f₂' ≠ f₁ ∧
        f₂.IsLiftableTo (A.reductionEdge d hRed) ∧
        f₂'.IsLiftableTo (A.reductionEdge d hRed) ∧
        ¬ f₁.IsLiftableTo (A.reductionEdge d hRed) ∧
        f₂.label = 1 ∧ f₂'.label = 1 ∧ f₁.label = 1 ∧
        ∀ e : A.OrbitEdge, e ∈ A.outgoingFinset V ↔ e = f₂ ∨ e = f₂' ∨ e = f₁) := by
  classical
  let e₂ := A.reductionEdge d hRed
  let e₁ := A.minorEdge hRev hCard hd hRed
  rcases V with ⟨m, C⟩; dsimp only at hV
  obtain ⟨u, hu⟩ := (A.pow m).component_supp_nonempty C
  let k := m - d
  have hkd : k + d = m := Nat.sub_add_cancel hV
  let u_suf : List.Vector Q d := ⟨u.toList.drop k, by simp [u.toList_length]; omega⟩
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  have hu_suf_split : u_suf ∈ (A.splitVertex hd_conn).supp := by
    rw [A.supp_splitVertex]; trivial
  have he₂_src : A.componentParent (A.reductionOrbit d hRed) = A.splitVertex hd_conn :=
    A.component_eq_splitVertex hd_conn _
  have he₁_src : A.componentParent (A.minorOrbit hRev hCard hd hRed) = A.splitVertex hd_conn :=
    A.component_eq_splitVertex hd_conn _
  let _ : Fintype Q := Fintype.ofFinite Q
  let fib2 : Finset Q := Finset.univ.filter fun x ↦ vecSnoc u_suf x ∈ (A.reductionOrbit d hRed).supp
  let fib1 : Finset Q :=
    Finset.univ.filter fun x ↦ vecSnoc u_suf x ∈ (A.minorOrbit hRev hCard hd hRed).supp
  have hfib2_card : fib2.card = 2 := by
    let e₂' : A.OrbitEdge :=
      ⟨d, A.componentParent (A.reductionOrbit d hRed), A.reductionOrbit d hRed, rfl⟩
    have hc := hRev.label_eq_natCard_fiber e₂' (by
      change u_suf ∈ (A.componentParent (A.reductionOrbit d hRed)).supp
      rw [he₂_src]; exact hu_suf_split)
    have hlab : e₂'.label = 2 := by
      rw [show e₂' = e₂ from (A.reductionEdge_def d hRed).symm, A.reductionEdge_label]
    rw [hlab] at hc
    change 2 = Nat.card {x : Q | vecSnoc u_suf x ∈ (A.reductionOrbit d hRed).supp} at hc
    rw [← Nat.card_eq_finsetCard, hc]; apply Nat.card_congr
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hfib1_card : fib1.card = 1 := by
    let e₁' : A.OrbitEdge :=
      ⟨d, A.componentParent (A.minorOrbit hRev hCard hd hRed),
        A.minorOrbit hRev hCard hd hRed, rfl⟩
    have hc := hRev.label_eq_natCard_fiber e₁' (by
      change u_suf ∈ (A.componentParent (A.minorOrbit hRev hCard hd hRed)).supp
      rw [he₁_src]; exact hu_suf_split)
    have hlab : e₁'.label = 1 := by
      rw [show e₁' = e₁ from (A.minorEdge_def hRev hCard hd hRed).symm,
        A.minorEdge_label hRev hCard hd hRed]
    rw [hlab] at hc
    change 1 =
      Nat.card {x : Q | vecSnoc u_suf x ∈ (A.minorOrbit hRev hCard hd hRed).supp} at hc
    rw [← Nat.card_eq_finsetCard, hc]; apply Nat.card_congr
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < fib2.card)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < fib1.card)
  let edgeOf : Q → A.OrbitEdge := fun x ↦
    ⟨m, C, (A.pow (m + 1)).componentOf (vecSnoc u x), by
      rw [componentParent_componentOf, vecInit_vecSnoc, (A.pow m).componentOf_eq_of_mem_supp hu]⟩
  have hmemS : ∀ x : Q, edgeOf x ∈ A.outgoingFinset ⟨m, C⟩ := fun x ↦ by
    rw [A.mem_outgoingFinset, OrbitEdge.initVertex_def]
  have hl2 : ∀ {x : Q}, x ∈ fib2 → (edgeOf x).IsLiftableTo e₂ := fun {x} hx ↦ by
    dsimp only [e₂]; rw [A.reductionEdge_def d hRed]
    refine hRev.isLiftableTo_of_exists_suffix
      ((A.pow (m + 1)).self_mem_supp_componentOf (vecSnoc u x))
      (Finset.mem_filter.mp hx).2 ⟨u.toList.take k, ?_⟩
    change u.toList.take k ++ (vecSnoc u_suf x).toList = (vecSnoc u x).toList
    rw [toList_vecSnoc, toList_vecSnoc, ← List.append_assoc,
      show u.toList.take k ++ u_suf.toList = u.toList from List.take_append_drop k u.toList]
  have hl1 : ∀ {x : Q}, x ∈ fib1 → (edgeOf x).IsLiftableTo e₁ := fun {x} hx ↦ by
    dsimp only [e₁]; rw [A.minorEdge_def hRev hCard hd hRed]
    refine hRev.isLiftableTo_of_exists_suffix
      ((A.pow (m + 1)).self_mem_supp_componentOf (vecSnoc u x))
      (Finset.mem_filter.mp hx).2 ⟨u.toList.take k, ?_⟩
    change u.toList.take k ++ (vecSnoc u_suf x).toList = (vecSnoc u x).toList
    rw [toList_vecSnoc, toList_vecSnoc, ← List.append_assoc,
      show u.toList.take k ++ u_suf.toList = u.toList from List.take_append_drop k u.toList]
  have hnot2_0 : ¬ (edgeOf x₀).IsLiftableTo e₂ := fun h2 ↦
    ((hRev.isLiftableTo_reductionEdge_or_minorEdge hCard hd hRed (by simp [edgeOf, hV])).elim
      (fun h ↦ h.2 (hl1 hx₀)) (fun h ↦ h.2 h2))
  have hf₁ : (edgeOf x₁).IsLiftableTo e₂ := hl2 hx₁
  have hf₂ : (edgeOf x₂).IsLiftableTo e₂ := hl2 hx₂
  have hne₁₀ : edgeOf x₁ ≠ edgeOf x₀ := fun h ↦ hnot2_0 (h ▸ hf₁)
  have hne₂₀ : edgeOf x₂ ≠ edgeOf x₀ := fun h ↦ hnot2_0 (h ▸ hf₂)
  have hsum : ∑ e ∈ A.outgoingFinset ⟨m, C⟩, e.label = 3 :=
    hCard ▸ hRev.sum_outgoing_labels_eq_card ⟨m, C⟩
  by_cases h12 : edgeOf x₁ = edgeOf x₂
  · have hsub_fib : ({x₁, x₂} : Finset Q) ⊆
        Finset.univ.filter fun x ↦ vecSnoc u x ∈ (edgeOf x₁).dst.supp := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa using (A.pow (m + 1)).self_mem_supp_componentOf (vecSnoc u x)
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hmem2 : vecSnoc u x ∈ (edgeOf x).dst.supp :=
          (A.pow (m + 1)).self_mem_supp_componentOf (vecSnoc u x)
        change vecSnoc u x ∈ ((A.pow (m + 1)).componentOf (vecSnoc u x)).supp at hmem2
        have hdst_eq : (A.pow (m + 1)).componentOf (vecSnoc u x₁) =
            (A.pow (m + 1)).componentOf (vecSnoc u x) := by
          have : HEq (edgeOf x₁).dst (edgeOf x).dst := by rw [h12]
          exact eq_of_heq this
        change vecSnoc u x ∈ ((A.pow (m + 1)).componentOf (vecSnoc u x₁)).supp
        rwa [hdst_eq]
    have h2le : 2 ≤ (edgeOf x₁).label := by
      rw [hRev.label_eq_natCard_fiber (edgeOf x₁) hu]
      have hcard_eq : Nat.card {x : Q | vecSnoc u x ∈ (edgeOf x₁).dst.supp} =
          (Finset.univ.filter fun x ↦ vecSnoc u x ∈ (edgeOf x₁).dst.supp).card := by
        rw [← Nat.card_eq_finsetCard]; apply Nat.card_congr
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [hcard_eq]; exact (Finset.card_pair hx₁₂).symm.trans_le (Finset.card_le_card hsub_fib)
    have hpair : ({edgeOf x₁, edgeOf x₀} : Finset A.OrbitEdge) ⊆ A.outgoingFinset ⟨m, C⟩ := by
      intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · exact hmemS x₁
      · rw [Finset.mem_singleton.mp he']; exact hmemS x₀
    have hle_sum := Finset.sum_le_sum_of_subset hpair (f := OrbitEdge.label)
    rw [Finset.sum_pair hne₁₀, hsum] at hle_sum
    have := hRev.one_le_label (edgeOf x₀)
    have hlab1 : (edgeOf x₁).label = 2 := by omega
    have hlab0 : (edgeOf x₀).label = 1 := by omega
    have hset : A.outgoingFinset ⟨m, C⟩ = {edgeOf x₁, edgeOf x₀} :=
      finset_eq_of_subset_of_sum_eq hpair (by rw [Finset.sum_pair hne₁₀, hsum, hlab1, hlab0])
        fun e _ ↦ hRev.one_le_label e
    refine Or.inl ⟨edgeOf x₁, edgeOf x₀, hne₁₀, hf₁, hnot2_0, hlab1, hlab0, fun e ↦ ?_⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton]
  · have htri : ({edgeOf x₁, edgeOf x₂, edgeOf x₀} : Finset A.OrbitEdge) ⊆
        A.outgoingFinset ⟨m, C⟩ := fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hmemS x₁
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · exact hmemS x₂
        · rw [Finset.mem_singleton.mp he'']; exact hmemS x₀
    have hsum_tri : ∑ e ∈ ({edgeOf x₁, edgeOf x₂, edgeOf x₀} : Finset A.OrbitEdge), e.label =
        (edgeOf x₁).label + (edgeOf x₂).label + (edgeOf x₀).label := by
      rw [Finset.sum_insert (by simp [h12, hne₁₀]), Finset.sum_pair hne₂₀]; omega
    have hle_sum := Finset.sum_le_sum_of_subset htri (f := OrbitEdge.label)
    rw [hsum_tri, hsum] at hle_sum
    have := hRev.one_le_label (edgeOf x₁)
    have := hRev.one_le_label (edgeOf x₂)
    have := hRev.one_le_label (edgeOf x₀)
    have hset : A.outgoingFinset ⟨m, C⟩ = {edgeOf x₁, edgeOf x₂, edgeOf x₀} :=
      finset_eq_of_subset_of_sum_eq htri (by rw [hsum_tri, hsum]; omega)
        fun e _ ↦ hRev.one_le_label e
    refine Or.inr ⟨edgeOf x₁, edgeOf x₂, edgeOf x₀, h12, hne₁₀, hne₂₀, hf₁, hf₂, hnot2_0,
      by omega, by omega, by omega, fun e ↦ ?_⟩
    rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

/-! ### 3. `e₂`-Liftable Paths and Orbital Words (Definitions 18–19) -/

/-- A finite initial path `p` is *`e₂`-liftable* if every edge of `p` at level `≥ d` is liftable
to the reduction edge `e₂`. -/
def IsE2LiftableFinPath (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (p : A.OrbitFinPath) : Prop :=
  p.IsInitial ∧ ∀ i : ℕ, ∀ hi : i < p.edges.length, d ≤ i →
    (p.edges[i]).IsLiftableTo (A.reductionEdge d hRed)

@[grind =] theorem isE2LiftableFinPath_iff (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (p : A.OrbitFinPath) :
    A.IsE2LiftableFinPath d hRed p ↔
      p.IsInitial ∧ ∀ i : ℕ, ∀ hi : i < p.edges.length, d ≤ i →
        (p.edges[i]).IsLiftableTo (A.reductionEdge d hRed) := by rfl

/-- An infinite branch `b` is *`e₂`-liftable* if every edge of `b` at level `≥ d` is liftable to
the reduction edge `e₂`. -/
def IsE2LiftableBranch (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (b : A.OrbitInfPath) : Prop :=
  b.IsBranch ∧ ∀ n : ℕ, d ≤ n → (b.edges n).IsLiftableTo (A.reductionEdge d hRed)

@[grind =] theorem isE2LiftableBranch_iff (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (b : A.OrbitInfPath) :
    A.IsE2LiftableBranch d hRed b ↔
      b.IsBranch ∧ ∀ n : ℕ, d ≤ n → (b.edges n).IsLiftableTo (A.reductionEdge d hRed) := by rfl

theorem isE2LiftableBranch_iff_forall_prefixPath (A : Mealy Q X) (d : ℕ)
    (hRed : A.HasReductionEdge d) (b : A.OrbitInfPath) :
    A.IsE2LiftableBranch d hRed b ↔
      ∀ m : ℕ, A.IsE2LiftableFinPath d hRed (b.prefixPath m) := by
  rw [isE2LiftableBranch_iff]
  refine ⟨fun ⟨hb, he⟩ m ↦ ?_, fun hm ↦ ?_⟩
  · refine ⟨by simpa [OrbitFinPath.isInitial_iff, OrbitInfPath.isBranch_iff] using hb,
      fun i hi hdi ↦ ?_⟩
    have him : i < m := by simpa using hi
    simpa [OrbitInfPath.prefixPath_edges] using he i hdi
  · refine ⟨by simpa [OrbitFinPath.isInitial_iff, OrbitInfPath.isBranch_iff] using (hm 0).1,
      fun n hdn ↦ ?_⟩
    have hpre := (hm (n + 1)).2 n (by simp) hdn
    have hedge : (b.prefixPath (n + 1)).edges[n]'(by simp) = b.edges n := by
      simp only [OrbitInfPath.prefixPath_edges, List.getElem_ofFn]
    rwa [← hedge]

/-- A finite word `w : List Q` is *orbital* if `A.pathOfWord w` is an `e₂`-liftable path. -/
def IsOrbital (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) (w : List Q) : Prop :=
  A.IsE2LiftableFinPath d hRed (A.pathOfWord w)

theorem isOrbital_def (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d) (w : List Q) :
    A.IsOrbital d hRed w = A.IsE2LiftableFinPath d hRed (A.pathOfWord w) := by rfl

@[grind =] theorem isOrbital_iff (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (w : List Q) :
    A.IsOrbital d hRed w ↔ A.IsE2LiftableFinPath d hRed (A.pathOfWord w) := by rfl

/-- Any word of length at most `d` is vacuously orbital. -/
theorem isOrbital_of_length_le (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    {w : List Q} (hw : w.length ≤ d) : A.IsOrbital d hRed w := by
  refine ⟨A.isInitial_pathOfWord w, fun i hi hdi ↦ ?_⟩
  change i < (A.pathOfWord w).length at hi; rw [A.length_pathOfWord] at hi; omega

private theorem vector_take_drop_eq_length_succ (w : List Q) {i d : ℕ}
    (hi : i + (d + 1) ≤ w.length) : ((w.drop i).take (d + 1)).length = d + 1 := by
  rw [List.length_take, List.length_drop]; omega

private theorem drop_take_suffix_take (w : List Q) {i d : ℕ} (hi : i + (d + 1) ≤ w.length) :
    w.take i ++ (w.drop i).take (d + 1) = w.take (i + d + 1) := by
  conv_rhs =>
    rw [← List.take_append_drop i w, List.take_append,
      List.take_of_length_le (show (w.take i).length ≤ i + d + 1 by simp; omega),
      List.length_take_of_le (by omega : i ≤ w.length),
      show i + d + 1 - i = d + 1 by omega]

/-- Factor characterization of orbital words: for reversible `A`, `w` is orbital if and only if
every length-`(d + 1)` factor of `w` lies in `A.reductionOrbit d hRed`. -/
theorem IsReversible.isOrbital_iff_forall_factor {A : Mealy Q X} (hRev : A.IsReversible)
    (d : ℕ) (hRed : A.HasReductionEdge d) (w : List Q) :
    A.IsOrbital d hRed w ↔
      ∀ (f : List Q) (hf : f.length = d + 1), f <:+: w →
        (A.pow (d + 1)).componentOf ⟨f, hf⟩ = A.reductionOrbit d hRed := by
  rw [isOrbital_iff, isE2LiftableFinPath_iff, and_iff_right (A.isInitial_pathOfWord w)]
  constructor
  · intro horb f hflen ⟨p, s, hps⟩
    let i := p.length
    have hi : i + (d + 1) ≤ w.length := by
      have := congrArg List.length hps; simp only [List.length_append, hflen] at this; omega
    have hf_eq : f = (w.drop i).take (d + 1) := by
      have := congrArg (List.take (d + 1) ∘ List.drop i) hps
      dsimp only [Function.comp_def] at this
      rw [List.append_assoc, List.drop_left' rfl, List.take_left' hflen] at this; exact this
    have hk : i + d < (A.pathOfWord w).edges.length := by
      change i + d < (A.pathOfWord w).length; rw [A.length_pathOfWord]; omega
    have hlift := horb (i + d) hk (by omega)
    rw [A.getElem_edges_pathOfWord w (i + d) hk, OrbitEdge.mkOfDst_def,
      A.reductionEdge_def d hRed, OrbitEdge.isLiftableTo_iff] at hlift
    let w₀ : List.Vector Q (i + d + 1) := ⟨w.take (i + d + 1), by simp; omega⟩
    obtain ⟨v, hv, hvw⟩ := hlift w₀ ((A.pow (i + d + 1)).self_mem_supp_componentOf w₀)
    have hv_eq : v.toList = f := by
      obtain ⟨qfx, hqfx⟩ := hvw
      have hq_tot := congrArg List.length hqfx
      simp only [List.length_append, v.toList_length] at hq_tot
      have hw₀_len : w₀.toList.length = i + d + 1 := w₀.toList_length
      have hlen_q : qfx.length = i := by omega
      have h1 := congrArg (List.drop i) hqfx
      have hw₀_eq : w₀.toList = w.take (i + d + 1) := rfl
      rw [List.drop_left' hlen_q, hw₀_eq, ← drop_take_suffix_take w hi,
        List.drop_left' (by simp [List.length_take]; omega), ← hf_eq] at h1
      exact h1
    apply (A.pow (d + 1)).componentOf_eq_of_mem_supp
    have hvec : (⟨f, hflen⟩ : List.Vector Q (d + 1)) = v := List.Vector.eq _ _ hv_eq.symm
    exact hvec ▸ hv
  · intro hfac k hk hdk
    change k < (A.pathOfWord w).length at hk; rw [A.length_pathOfWord] at hk
    let i := k - d
    have hi : i + (d + 1) ≤ w.length := by omega
    have hik : i + d + 1 = k + 1 := by omega
    let f := (w.drop i).take (d + 1)
    have hf_len : f.length = d + 1 := vector_take_drop_eq_length_succ w hi
    have hf_inf : f <:+: w := ⟨w.take i, w.drop (i + d + 1), by
      rw [drop_take_suffix_take w hi, show i + d + 1 = i + (d + 1) from Nat.add_assoc i d 1,
        List.take_append_drop]⟩
    have hf_orb : (A.pow (d + 1)).componentOf ⟨f, hf_len⟩ = A.reductionOrbit d hRed :=
      hfac f hf_len hf_inf
    have hk' : k < (A.pathOfWord w).edges.length := by
      change k < (A.pathOfWord w).length; rw [A.length_pathOfWord]; exact hk
    rw [A.getElem_edges_pathOfWord w k hk', OrbitEdge.mkOfDst_def, A.reductionEdge_def d hRed]
    let w₀ : List.Vector Q (k + 1) := ⟨w.take (k + 1), by simp; omega⟩
    let v₀ : List.Vector Q (d + 1) := ⟨f, hf_len⟩
    have hv₀ : v₀ ∈ (A.reductionOrbit d hRed).supp := by
      rw [← hf_orb]; exact (A.pow (d + 1)).self_mem_supp_componentOf v₀
    refine hRev.isLiftableTo_of_exists_suffix
      ((A.pow (k + 1)).self_mem_supp_componentOf w₀) hv₀ ⟨w.take i, ?_⟩
    change w.take i ++ v₀.toList = w₀.toList
    change w.take i ++ f = w.take (k + 1)
    rw [← hik]; exact drop_take_suffix_take w hi

/-- Any factor of an orbital word is orbital. -/
theorem IsReversible.isOrbital_of_infix {A : Mealy Q X} (hRev : A.IsReversible) {d : ℕ}
    (hRed : A.HasReductionEdge d) {u w : List Q} (h : u <:+: w) (hw : A.IsOrbital d hRed w) :
    A.IsOrbital d hRed u := by
  rw [hRev.isOrbital_iff_forall_factor d hRed] at hw ⊢
  intro f hflen hfu; exact hw f hflen (hfu.trans h)

/-- Any prefix of an orbital word is orbital. -/
theorem IsReversible.isOrbital_of_prefix {A : Mealy Q X} (hRev : A.IsReversible) {d : ℕ}
    (hRed : A.HasReductionEdge d) {u w : List Q} (h : u <+: w) (hw : A.IsOrbital d hRed w) :
    A.IsOrbital d hRed u := hRev.isOrbital_of_infix hRed h.isInfix hw

/-- Any suffix of an orbital word is orbital. -/
theorem IsReversible.isOrbital_of_suffix {A : Mealy Q X} (hRev : A.IsReversible) {d : ℕ}
    (hRed : A.HasReductionEdge d) {u w : List Q} (h : u <:+ w) (hw : A.IsOrbital d hRed w) :
    A.IsOrbital d hRed u := hRev.isOrbital_of_infix hRed h.isInfix hw

/-- Strictly `(d + 1)`-testable splicing: if `u ++ r` and `r ++ v` are orbital with
`d ≤ r.length`, then `u ++ r ++ v` is orbital. -/
theorem IsReversible.isOrbital_append_of_overlap {A : Mealy Q X} (hRev : A.IsReversible)
    {d : ℕ} (hRed : A.HasReductionEdge d) {u r v : List Q} (hr : d ≤ r.length)
    (hur : A.IsOrbital d hRed (u ++ r)) (hrv : A.IsOrbital d hRed (r ++ v)) :
    A.IsOrbital d hRed (u ++ r ++ v) := by
  rw [hRev.isOrbital_iff_forall_factor d hRed] at hur hrv ⊢
  intro f hflen ⟨p, s, hps⟩
  have hlen_tot := congrArg List.length hps
  simp only [List.length_append, hflen] at hlen_tot
  by_cases hp : p.length + (d + 1) ≤ (u ++ r).length
  · refine hur f hflen ⟨p, (u ++ r).drop (p.length + (d + 1)), ?_⟩
    have heq_take := congrArg (List.take (p.length + (d + 1))) hps
    have htake_l : (p ++ f ++ s).take (p.length + (d + 1)) = p ++ f := by
      rw [List.take_append_of_le_length (by simp [hflen]),
        List.take_of_length_le (by simp [hflen])]
    have htake_r : (u ++ r ++ v).take (p.length + (d + 1)) = (u ++ r).take (p.length + (d + 1)) :=
      List.take_append_of_le_length hp
    rw [htake_l, htake_r] at heq_take
    rw [heq_take, List.take_append_drop]
  · have hp_ge : u.length ≤ p.length := by simp only [List.length_append] at hp; omega
    let p' := p.drop u.length
    have hps' := congrArg (List.drop u.length) hps
    rw [List.append_assoc u r v, List.drop_left' rfl,
      List.append_assoc p f s, List.drop_append_of_le_length hp_ge, ← List.append_assoc] at hps'
    exact hrv f hflen ⟨p', s, hps'⟩

/-- Exact 2-extension property: for any orbital word `u` of length `≥ d`, there exist exactly `2`
states `x : Q` for which `u ++ [x]` is orbital. -/
theorem IsReversible.natCard_orbital_extensions_eq_two [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) {u : List Q} (hu_len : d ≤ u.length)
    (hu_orb : A.IsOrbital d hRed u) :
    Nat.card {x : Q | A.IsOrbital d hRed (u ++ [x])} = 2 := by
  classical
  let k := u.length - d
  let u_suf : List.Vector Q d := ⟨u.drop k, by simp [k]; omega⟩
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  have hu_suf_src : u_suf ∈ (A.splitVertex hd_conn).supp := by
    rw [A.supp_splitVertex]; trivial
  have he₂_src : A.componentParent (A.reductionOrbit d hRed) = A.splitVertex hd_conn :=
    A.component_eq_splitVertex hd_conn _
  have hiff : ∀ x : Q, A.IsOrbital d hRed (u ++ [x]) ↔
      vecSnoc u_suf x ∈ (A.reductionOrbit d hRed).supp := fun x ↦ by
    constructor
    · intro hux
      rw [hRev.isOrbital_iff_forall_factor d hRed] at hux
      have hlen_x : (u_suf.toList ++ [x]).length = d + 1 := by simp [u_suf, k]; omega
      have hfac := hux (u_suf.toList ++ [x]) hlen_x ⟨u.take k, [], by
        rw [List.append_nil, ← List.append_assoc,
          show u.take k ++ u_suf.toList = u from List.take_append_drop k u]⟩
      rw [← hfac]
      convert (A.pow (d + 1)).self_mem_supp_componentOf ⟨u_suf.toList ++ [x], hlen_x⟩ using 2
      exact iff_of_eq (congrArg (· ∈ _) (List.Vector.eq _ _ (by rw [toList_vecSnoc]; rfl)))
    · intro hsnoc
      rw [hRev.isOrbital_iff_forall_factor d hRed] at hu_orb ⊢
      intro f hflen ⟨p, s, hps⟩
      by_cases hs : s = []
      · subst hs; simp only [List.append_nil] at hps
        have hpf : p.length = k := by
          have := congrArg List.length hps
          simp only [List.length_append, List.length_singleton, hflen] at this
          simp only [k]; omega
        have hf_eq : f = (vecSnoc u_suf x).toList := by
          have hdrop := congrArg (List.drop k) hps.symm
          rw [List.drop_left' hpf, List.drop_append_of_le_length (by omega : k ≤ u.length)]
            at hdrop
          rw [toList_vecSnoc]; exact hdrop.symm
        rw [← (A.pow (d + 1)).componentOf_eq_of_mem_supp hsnoc]
        congr 1; exact List.Vector.eq _ _ hf_eq
      · have hdrop_eq := List.dropLast_append_getLast hs
        have hps' : u ++ [x] = (p ++ f ++ s.dropLast) ++ [s.getLast hs] := by
          rw [← hps, List.append_assoc (p ++ f) s.dropLast [s.getLast hs], hdrop_eq]
        have hu_eq : u = p ++ f ++ s.dropLast :=
          List.append_inj_left' hps' (by simp)
        exact hu_orb f hflen ⟨p, s.dropLast, hu_eq.symm⟩
  let e₀ : A.OrbitEdge :=
    ⟨d, A.componentParent (A.reductionOrbit d hRed), A.reductionOrbit d hRed, rfl⟩
  have hc := hRev.label_eq_natCard_fiber e₀ (by
    change u_suf ∈ (A.componentParent (A.reductionOrbit d hRed)).supp
    rw [he₂_src]; exact hu_suf_src)
  have he₀ : e₀ = A.reductionEdge d hRed := (A.reductionEdge_def d hRed).symm
  have hlab : e₀.label = 2 := by rw [he₀, A.reductionEdge_label]
  rw [hlab] at hc
  change 2 = Nat.card {x : Q | vecSnoc u_suf x ∈ (A.reductionOrbit d hRed).supp} at hc
  rw [hc]; apply Nat.card_congr
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hiff x).mp hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, (hiff x).mpr hx⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Non-orbital words have zero orbital 1-letter extensions. -/
theorem IsReversible.natCard_orbital_extensions_eq_zero_of_not_isOrbital {A : Mealy Q X}
    (hRev : A.IsReversible) {d : ℕ} (hRed : A.HasReductionEdge d)
    {u : List Q} (hnu : ¬ A.IsOrbital d hRed u) :
    Nat.card {x : Q | A.IsOrbital d hRed (u ++ [x])} = 0 := by
  have hno : ∀ x : Q, ¬ A.IsOrbital d hRed (u ++ [x]) := fun x hx ↦
    hnu (hRev.isOrbital_of_prefix hRed (List.prefix_append u [x]) hx)
  have hEmpty : IsEmpty {x : Q | A.IsOrbital d hRed (u ++ [x])} := ⟨fun ⟨x, hx⟩ ↦ hno x hx⟩
  exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

/-- Any orbital word `u` in a 3-state reversible automaton with reduction edge admits at least two
distinct 1-letter orbital extensions. -/
theorem IsReversible.exists_two_orbital_extensions [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    {u : List Q} (hu : A.IsOrbital d hRed u) :
    ∃ x₁ x₂ : Q, x₁ ≠ x₂ ∧ A.IsOrbital d hRed (u ++ [x₁]) ∧ A.IsOrbital d hRed (u ++ [x₂]) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let S : Finset Q := Finset.univ.filter fun x ↦ A.IsOrbital d hRed (u ++ [x])
  have hle : 2 ≤ S.card := by
    by_cases hu_len : d ≤ u.length
    · have h2 := hRev.natCard_orbital_extensions_eq_two hd hRed hu_len hu
      have hcard_eq : S.card = Nat.card {x : Q | A.IsOrbital d hRed (u ++ [x])} := by
        rw [← Nat.card_eq_finsetCard]; apply Nat.card_congr
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      omega
    · have hS_eq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          A.isOrbital_of_length_le d hRed (by simp; omega)⟩
      rw [hS_eq, Finset.card_univ, ← Nat.card_eq_fintype_card, hCard]; omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact ⟨x₁, x₂, hx₁₂, (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2⟩

/-! ### 4. Lemmas 20–21 and Proposition 22 -/

/-- For any two orbital words `u, v` and any `n : ℕ`, there exists a common word `r` of length `n`
such that `u ++ r` and `v ++ r` are both orbital. -/
theorem IsReversible.exists_common_orbital_suffix [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    {u v : List Q} (hu : A.IsOrbital d hRed u) (hv : A.IsOrbital d hRed v) (n : ℕ) :
    ∃ r : List Q, r.length = n ∧ A.IsOrbital d hRed (u ++ r) ∧ A.IsOrbital d hRed (v ++ r) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  induction n with
  | zero => exact ⟨[], rfl, by simpa using hu, by simpa using hv⟩
  | succ n ih =>
    obtain ⟨r, hrlen, hur, hvr⟩ := ih
    obtain ⟨x₁, x₂, hx₁₂, hux₁, hux₂⟩ := hRev.exists_two_orbital_extensions hCard hd hRed hur
    obtain ⟨y₁, y₂, hy₁₂, hvy₁, hvy₂⟩ := hRev.exists_two_orbital_extensions hCard hd hRed hvr
    let Su : Finset Q := {x₁, x₂}
    let Sv : Finset Q := {y₁, y₂}
    have hnonempty : (Su ∩ Sv).Nonempty := by
      by_contra hdisj
      have hdisj' : Disjoint Su Sv := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hdisj)
      have hcard_u : (Su ∪ Sv).card ≤ Fintype.card Q := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_pair hx₁₂, Finset.card_pair hy₁₂,
        ← Nat.card_eq_fintype_card, hCard] at hcard_u
      omega
    obtain ⟨z, hz⟩ := hnonempty
    obtain ⟨hzu, hzv⟩ := Finset.mem_inter.mp hz
    have horb_u : A.IsOrbital d hRed (u ++ (r ++ [z])) := by
      rw [← List.append_assoc]
      rcases Finset.mem_insert.mp hzu with rfl | hzu'
      exacts [hux₁, (Finset.mem_singleton.mp hzu') ▸ hux₂]
    have horb_v : A.IsOrbital d hRed (v ++ (r ++ [z])) := by
      rw [← List.append_assoc]
      rcases Finset.mem_insert.mp hzv with rfl | hzv'
      exacts [hvy₁, (Finset.mem_singleton.mp hzv') ▸ hvy₂]
    exact ⟨r ++ [z], by simp [hrlen], horb_u, horb_v⟩

/-- For an invertible-reversible automaton `A` with `(A.pow d).IsConnected`, `x : Q`, and
`u : List.Vector Q d`, every `v : List.Vector Q d` appears as the length-`d` suffix of some word
in the connected component of `x :: u.toList`. -/
theorem IsReversible.exists_word_mem_supp_with_suffix [Finite Q] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) {d : ℕ} (hd_conn : (A.pow d).IsConnected)
    (x : Q) (u v : List.Vector Q d) :
    ∃ w ∈ ((A.pow (d + 1)).componentOf ⟨x :: u.toList, by simp [u.toList_length]⟩).supp,
      w.toList.drop 1 = v.toList := by
  obtain ⟨s, hs⟩ := (hRev.pow_reachable_iff_exists_dual_prodWord d u v).mp (hd_conn.reachable u v)
  let t : List X := (A.stateToTreeAut hInv x)⁻¹ s
  have hpt : A.prodState x t = s := by
    dsimp only [t]; rw [← A.stateToTreeAut_apply hInv x, TreeAut.apply_inv_self]
  let xu : List.Vector Q (d + 1) := ⟨x :: u.toList, by simp [u.toList_length]⟩
  let w : List.Vector Q (d + 1) := (A.pow (d + 1)).transitionWord xu t
  refine ⟨w, ?_, ?_⟩
  · change w ∈ ((A.pow (d + 1)).componentOf xu).supp
    rw [(A.pow (d + 1)).mem_supp_componentOf_iff]
    exact (A.pow (d + 1)).reachable_transitionWord xu t
  · change ((A.pow (d + 1)).transitionWord xu t).toList.drop 1 = v.toList
    rw [toList_pow_transitionWord, show xu.toList = x :: u.toList from rfl,
      A.dual_prodWord_cons_state, hpt, hs, List.drop_succ_cons, List.drop_zero]

private theorem injective_of_surjective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hcard : Nat.card α = Nat.card β) (hsurj : Function.Surjective f) :
    Function.Injective f := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  exact ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩).1

/-- For any orbital word `u` and any state `z : Q`, there are infinitely many words `w : List Q`
such that `u ++ w ++ [z]` is orbital. -/
theorem IsReversible.infinite_orbital_extensions_ending_with [Finite Q] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    {u : List Q} (hu : A.IsOrbital d hRed u) (z : Q) :
    {w : List Q | A.IsOrbital d hRed (u ++ w ++ [z])}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S : Finset (List Q) := hfin.toFinset
  let M := S.sup List.length + 1
  obtain ⟨r, _, hr_orb, _⟩ := hRev.exists_common_orbital_suffix hCard hd hRed hu hu (M + d)
  let u₀ := u ++ r
  have hno_z : ∀ w : List Q, ¬ A.IsOrbital d hRed (u₀ ++ w ++ [z]) := fun w hw ↦ by
    have hmem : r ++ w ∈ S := hfin.mem_toFinset.mpr
      (by simpa only [Set.mem_ofPred_eq, u₀, List.append_assoc] using hw)
    have hle := Finset.le_sup (f := List.length) hmem
    simp only [List.length_append] at hle; omega
  have hpair_eq : ∃ x y : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ q : Q, q = x ∨ q = y ∨ q = z := by
    let _ : Fintype Q := Fintype.ofFinite Q
    have hc : (Finset.univ.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hCard]
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase z).card)
    have hpair : ({x, y} : Finset Q) = Finset.univ.erase z :=
      Finset.eq_of_subset_of_card_le (fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        exacts [hx, (Finset.mem_singleton.mp hq') ▸ hy]) (by rw [Finset.card_pair hxy, hc])
    refine ⟨x, y, hxy, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1, fun q ↦ ?_⟩
    by_cases hqz : q = z
    · exact Or.inr (Or.inr hqz)
    · have hq : q ∈ ({x, y} : Finset Q) := hpair ▸ Finset.mem_erase.mpr ⟨hqz, Finset.mem_univ q⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      exacts [Or.inl rfl, Or.inr (Or.inl (Finset.mem_singleton.mp hq'))]
  obtain ⟨x, y, hxy, hxz, hyz, hcov⟩ := hpair_eq
  have hxy_ext : ∀ s : List Bool, A.IsOrbital d hRed (u₀ ++ s.map fun b ↦ if b then x else y) := by
    intro s; induction s using List.reverseRecOn with
    | nil => simpa [u₀] using hr_orb
    | append_singleton s b ih =>
      let w := u₀ ++ s.map fun b ↦ if b then x else y
      obtain ⟨q₁, q₂, hq₁₂, hq₁, hq₂⟩ :=
        hRev.exists_two_orbital_extensions hCard hd hRed ih
      have hne_z₁ : q₁ ≠ z := fun heq ↦ hno_z (s.map fun b ↦ if b then x else y)
        (by simpa [w, heq, List.append_assoc] using hq₁)
      have hne_z₂ : q₂ ≠ z := fun heq ↦ hno_z (s.map fun b ↦ if b then x else y)
        (by simpa [w, heq, List.append_assoc] using hq₂)
      have hboth : A.IsOrbital d hRed (w ++ [x]) ∧ A.IsOrbital d hRed (w ++ [y]) := by
        rcases hcov q₁ with rfl | rfl | rfl <;> rcases hcov q₂ with rfl | rfl | rfl
        all_goals first | exact absurd rfl hq₁₂ | exact absurd rfl hne_z₁ |
          exact absurd rfl hne_z₂ | exact ⟨hq₁, hq₂⟩ | exact ⟨hq₂, hq₁⟩
      rw [List.map_append, List.map_singleton, ← List.append_assoc]
      cases b; exacts [hboth.2, hboth.1]
  have hxy_suf : ∀ s : List Bool, A.IsOrbital d hRed (s.map fun b ↦ if b then x else y) :=
    fun s ↦ hRev.isOrbital_of_suffix hRed (List.suffix_append _ _) (hxy_ext s)
  let d' := d - 1
  have hd_eq : d' + 1 = d := Nat.sub_add_cancel hd_pos
  let v : List Q := List.replicate d' x
  have hv_len : v.length = d' := List.length_replicate
  have hlen_ab : ∀ a b : Q, ([a] ++ v ++ [b]).length = d + 1 := fun a b ↦ by
    simp [hv_len]; omega
  have hv_orb : ∀ a b : Q, (a = x ∨ a = y) → (b = x ∨ b = y) →
      (A.pow (d + 1)).componentOf ⟨[a] ++ v ++ [b], hlen_ab a b⟩ = A.reductionOrbit d hRed :=
    fun a b ha hb ↦ by
      let bs : List Bool := [a == x] ++ List.replicate d' true ++ [b == x]
      have hmap : bs.map (fun t ↦ if t then x else y) = [a] ++ v ++ [b] := by
        simp only [bs, List.map_append, List.map_singleton, List.map_replicate, ↓reduceIte, v]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hxy.symm]
      have horb := hxy_suf bs; rw [hmap] at horb
      exact (hRev.isOrbital_iff_forall_factor d hRed _).mp horb ([a] ++ v ++ [b])
        (hlen_ab a b) List.infix_rfl
  have hnot_orb_z : ∀ a : Q, a = x ∨ a = y →
      (A.pow (d + 1)).componentOf ⟨[a] ++ v ++ [z], hlen_ab a z⟩ ≠ A.reductionOrbit d hRed :=
    fun a ha hcomp ↦ by
      let u_a : List.Vector Q d := ⟨a :: v, by simp [hv_len]; omega⟩
      have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
      have hu_a_src : u_a ∈ (A.splitVertex hd_conn).supp := by
        rw [A.supp_splitVertex]; trivial
      have he₂_src : A.componentParent (A.reductionOrbit d hRed) = A.splitVertex hd_conn :=
        A.component_eq_splitVertex hd_conn _
      let _ : Fintype Q := Fintype.ofFinite Q
      let F : Finset Q := Finset.univ.filter fun q ↦ vecSnoc u_a q ∈ (A.reductionOrbit d hRed).supp
      have hmem : ∀ q : Q,
          (A.pow (d + 1)).componentOf ⟨[a] ++ v ++ [q], hlen_ab a q⟩ = A.reductionOrbit d hRed →
            q ∈ F := fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hq]; convert (A.pow (d + 1)).self_mem_supp_componentOf ⟨[a] ++ v ++ [q], hlen_ab a q⟩
          using 2
        exact iff_of_eq (congrArg (· ∈ _) (List.Vector.eq _ _ (by rw [toList_vecSnoc]; rfl)))⟩
      have htri : ({x, y, z} : Finset Q) ⊆ F := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with hqx | hq'
        · rw [hqx]; exact hmem x (hv_orb a x ha (Or.inl rfl))
        · rcases Finset.mem_insert.mp hq' with hqy | hq''
          · rw [hqy]; exact hmem y (hv_orb a y ha (Or.inr rfl))
          · rw [Finset.mem_singleton.mp hq'']; exact hmem z hcomp
      have hF_card : F.card = 2 := by
        let e₀ : A.OrbitEdge :=
          ⟨d, A.componentParent (A.reductionOrbit d hRed), A.reductionOrbit d hRed, rfl⟩
        have hc := hRev.label_eq_natCard_fiber e₀ (by
          change u_a ∈ (A.componentParent (A.reductionOrbit d hRed)).supp
          rw [he₂_src]; exact hu_a_src)
        have he₀ : e₀ = A.reductionEdge d hRed := (A.reductionEdge_def d hRed).symm
        have hlab : e₀.label = 2 := by rw [he₀, A.reductionEdge_label]
        rw [hlab] at hc
        change 2 = Nat.card {x : Q | vecSnoc u_a x ∈ (A.reductionOrbit d hRed).supp} at hc
        rw [← Nat.card_eq_finsetCard, hc]; apply Nat.card_congr
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩,
          fun ⟨q, hq⟩ ↦ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have h3 : ({x, y, z} : Finset Q).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      have := Finset.card_le_card htri; omega
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  let e₁ := A.minorEdge hRev hCard hd hRed
  let D₁ := A.minorOrbit hRev hCard hd hRed
  have he₁_eq : ∀ a : Q, a = x ∨ a = y →
      (A.pow (d + 1)).componentOf ⟨[a] ++ v ++ [z], hlen_ab a z⟩ = D₁ := fun a ha ↦ by
    let D_a := (A.pow (d + 1)).componentOf ⟨[a] ++ v ++ [z], hlen_ab a z⟩
    let edge_a := OrbitEdge.mkOfDst A D_a
    have hl : edge_a.level = d := OrbitEdge.mkOfDst_level _ _
    rcases hRev.eq_reductionEdge_or_minorEdge hCard hd hRed hl with h2 | h1
    · have h2d : HEq edge_a.dst (A.reductionEdge d hRed).dst := by rw [h2]
      have hda : HEq edge_a.dst D_a := by dsimp only [edge_a]; rw [OrbitEdge.mkOfDst_def]
      exact absurd (eq_of_heq (hda.symm.trans (h2d.trans (A.reductionEdge_dst_eq d hRed))))
        (hnot_orb_z a ha)
    · have h1d : HEq edge_a.dst e₁.dst := by rw [h1]
      have hda : HEq edge_a.dst D_a := by dsimp only [edge_a]; rw [OrbitEdge.mkOfDst_def]
      exact eq_of_heq (hda.symm.trans (h1d.trans (A.minorEdge_dst_eq hRev hCard hd hRed)))
  have hcard_e₁ : Nat.card D₁.supp = Nat.card Q ^ d := by
    have hdst := hRev.natCard_dst_eq_mul_label e₁
    have hlab := A.minorEdge_label hRev hCard hd hRed
    dsimp only [e₁] at hdst; rw [A.minorEdge_def hRev hCard hd hRed] at hdst hlab
    have hsrc : A.componentParent D₁ = A.splitVertex hd_conn := A.component_eq_splitVertex hd_conn _
    dsimp only at hdst hlab; rw [hlab, hsrc, A.natCard_supp_splitVertex hd_conn, mul_one] at hdst
    exact hdst
  let vz : List.Vector Q d := ⟨v ++ [z], by simp [hv_len, hd_eq]⟩
  let dropOne : D₁.supp → List.Vector Q d :=
    fun w ↦ ⟨w.1.toList.drop 1, by simp [w.1.toList_length]⟩
  have hsurj : Function.Surjective dropOne := fun w₀ ↦ by
    have hcomp_eq : (A.pow (d + 1)).componentOf ⟨x :: vz.toList, by simp [vz.toList_length]⟩ =
        D₁ := by
      rw [← he₁_eq x (Or.inl rfl)]
      congr 1
    obtain ⟨w, hw, hwdrop⟩ := hRev.exists_word_mem_supp_with_suffix hInv hd_conn x vz w₀
    change w ∈ ((A.pow (d + 1)).componentOf ⟨x :: vz.toList, by simp [vz.toList_length]⟩).supp at hw
    rw [hcomp_eq] at hw
    exact ⟨⟨w, hw⟩, List.Vector.eq _ _ hwdrop⟩
  have _ : Finite (List.Vector Q (d + 1)) := Finite.of_equiv _ (Equiv.vectorEquivFin Q (d + 1)).symm
  have _ : Finite (List.Vector Q d) := Finite.of_equiv _ (Equiv.vectorEquivFin Q d).symm
  have hcard_eq : Nat.card D₁.supp = Nat.card (List.Vector Q d) := by
    rw [hcard_e₁, Nat.card_congr (Equiv.vectorEquivFin Q d), Nat.card_fun, Nat.card_fin]
  have hinj : Function.Injective dropOne := injective_of_surjective_of_natCard_eq hcard_eq hsurj
  let wx : List.Vector Q (d + 1) := ⟨x :: vz.toList, by simp [vz.toList_length]⟩
  let wy : List.Vector Q (d + 1) := ⟨y :: vz.toList, by simp [vz.toList_length]⟩
  have hwx : wx ∈ D₁.supp := by
    have hcomp : (A.pow (d + 1)).componentOf ⟨[x] ++ v ++ [z], hlen_ab x z⟩ = D₁ :=
      he₁_eq x (Or.inl rfl)
    have hvec : wx = ⟨[x] ++ v ++ [z], hlen_ab x z⟩ := List.Vector.eq _ _ (by simp [wx, vz])
    rw [← hcomp, hvec]
    exact (A.pow (d + 1)).self_mem_supp_componentOf _
  have hwy : wy ∈ D₁.supp := by
    have hcomp : (A.pow (d + 1)).componentOf ⟨[y] ++ v ++ [z], hlen_ab y z⟩ = D₁ :=
      he₁_eq y (Or.inr rfl)
    have hvec : wy = ⟨[y] ++ v ++ [z], hlen_ab y z⟩ := List.Vector.eq _ _ (by simp [wy, vz])
    rw [← hcomp, hvec]
    exact (A.pow (d + 1)).self_mem_supp_componentOf _
  have heq_xy := hinj (a₁ := ⟨wx, hwx⟩) (a₂ := ⟨wy, hwy⟩) (List.Vector.eq _ _ rfl)
  exact hxy (List.cons.inj (congrArg (fun p : D₁.supp ↦ p.1.toList) heq_xy)).1

/-- For any orbital word `u` and any state `z : Q` of a 3-state invertible-reversible automaton
with positive finite connection degree and a reduction edge, some `u ++ w ++ [z]` is orbital. -/
theorem IsReversible.exists_orbital_extension_ending_with [Finite Q] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    {u : List Q} (hu : A.IsOrbital d hRed u) (z : Q) :
    ∃ w : List Q, A.IsOrbital d hRed (u ++ w ++ [z]) :=
  (hRev.infinite_orbital_extensions_ending_with hInv hCard hd hd_pos hRed hu z).nonempty

end Mealy
end Papers.arxiv_1409_6142

end
