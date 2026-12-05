module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fern Y. Hunt, "Optimal Spread in Network
   Consensus Models", arXiv:1401.6963, https://arxiv.org/abs/1401.6963. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1401_6963.VertexCoverAndRank

/-!
# Greedoid Closure of Optimal and Near-Optimal Sets

This module formalizes Section 3 (`\label{S:closure}`) of Fern Y. Hunt's
*Optimal Spread in Network Consensus Models* (`arXiv:1401.6963`):

* **Greedoid chain properties** (remarks after Definition 1, `\label{D:greedoid}`): repeated
  single-element deletion under **G2** reaches `\emptyset`, and repeated single-element
  augmentation under **G1** + **G3** builds any feasible set from `\emptyset`.
* **Lemma 2** (`\label{L:paving}`): superlevel sets `\mathcal{P} = \{X \subseteq V :
  F(X) \ge \bar{c}\}` (and strict superlevel sets `F(X) > \bar{c}`) satisfy paving closure
  `IsPavingComplement`, proved via supermodularity of `F` and Lemma 1.
* **Lemma 3** (`\label{L:upextend}`, Korte–Lovász–Schrader / Björner–Ziegler): the complement
  `\mathcal{S} = 2^V \setminus \mathcal{P}` of any paving-closed family `\mathcal{P}` satisfies
  greedoid augmentation **G3**.
* **Proposition 1** (`\label{P:upextend}`): the near-optimal class `L_{c, K}` satisfies **G3**
  (proved from Lemmas 2 and 3 together with cardinality truncation), fails **G2** whenever
  nonempty, and has minimum cardinality `m` characterized by `c_{m-1} < c \le c_m` where
  `c_n = \max_{|X| \le n} \rho(X)`.

All proofs rely solely on standard Lean axioms.
-/

public section

open Finset
open Cslib.Probability Cslib.Probability.MarkovChain
open scoped ENNReal

namespace Papers.arxiv_1401_6963

/-! ### 1. Greedoid Chain Properties (Section 3, Remarks after Definition 1) -/

section GreedoidChains

variable {E : Type*} [DecidableEq E]

/-- Repeated single-element deletion under **G2** (`\label{access}`): any feasible set `X` in a
greedoid can be reached from `\emptyset` by a chain of feasible single-element insertions (read
in reverse, `X` reduces one element at a time to `\emptyset`). -/
theorem Greedoid.exists_accessible_chain (G : Greedoid E) {X : Finset E} (hX : X ∈ G.feasible) :
    ∃ f : Fin (X.card + 1) → Finset E,
      f 0 = ∅ ∧ f (Fin.last X.card) = X ∧
      (∀ i, f i ∈ G.feasible) ∧
      ∀ i : Fin X.card, ∃ a, a ∉ f i.castSucc ∧ f i.succ = insert a (f i.castSucc) := by
  suffices h : ∀ n (Y : Finset E), Y.card = n → Y ∈ G.feasible →
      ∃ f : Fin (n + 1) → Finset E,
        f 0 = ∅ ∧ f (Fin.last n) = Y ∧
        (∀ i, f i ∈ G.feasible) ∧
        ∀ i : Fin n, ∃ a, a ∉ f i.castSucc ∧ f i.succ = insert a (f i.castSucc) by
    exact h X.card X rfl hX
  intro n
  induction n with
  | zero =>
    intro Y hYcard hY
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp hYcard
    subst hY0
    refine ⟨fun _ ↦ ∅, rfl, rfl, fun _ ↦ hasGreedoidG1_iff.mp G.empty_mem, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro Y hYcard hY
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haY, herase⟩ := G.accessible hY hYne
    have hcard' : (Y.erase a).card = n := by
      rw [Finset.card_erase_of_mem haY, hYcard]
      omega
    obtain ⟨f, hf0, hflast, hff, hfstep⟩ := ih (Y.erase a) hcard' herase
    refine ⟨Fin.snoc f Y, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf0]
    · rw [Fin.snoc_last]
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact hY
      · rw [Fin.snoc_castSucc]
        exact hff j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · refine ⟨a, ?_, ?_⟩
        · rw [Fin.snoc_castSucc, hflast]
          exact Finset.notMem_erase a Y
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hflast]
          exact (Finset.insert_erase haY).symm
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hfstep j

/-- Repeated single-element augmentation under **G1** + **G3**: starting from `\emptyset`, every
set `X ∈ ℱ` can be built up one element at a time inside `ℱ`. -/
theorem exists_augment_chain_of_G1_G3 {ℱ : Set (Finset E)} (h1 : HasGreedoidG1 ℱ)
    (h3 : HasGreedoidG3 ℱ) {X : Finset E} (hX : X ∈ ℱ) :
    ∃ f : Fin (X.card + 1) → Finset E,
      f 0 = ∅ ∧ f (Fin.last X.card) = X ∧
      (∀ i, f i ∈ ℱ) ∧
      ∀ i : Fin X.card, ∃ a ∈ X, a ∉ f i.castSucc ∧ f i.succ = insert a (f i.castSucc) := by
  suffices h : ∀ k, k ≤ X.card →
      ∃ f : Fin (k + 1) → Finset E,
        f 0 = ∅ ∧ f (Fin.last k) ⊆ X ∧ (f (Fin.last k)).card = k ∧
        (∀ i, f i ∈ ℱ) ∧
        ∀ i : Fin k, ∃ a ∈ X, a ∉ f i.castSucc ∧ f i.succ = insert a (f i.castSucc) by
    obtain ⟨f, hf0, hfsub, hfcard, hff, hfstep⟩ := h X.card le_rfl
    exact ⟨f, hf0, Finset.eq_of_subset_of_card_le hfsub hfcard.ge, hff, hfstep⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ ↦ ∅, rfl, Finset.empty_subset X, Finset.card_empty,
      fun _ ↦ hasGreedoidG1_iff.mp h1, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨f, hf0, hfsub, hfcard, hff, hfstep⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : (f (Fin.last k)).card < X.card := by omega
    obtain ⟨a, ha, hmem⟩ := h3 hX (hff (Fin.last k)) hlt
    have haX : a ∈ X := (Finset.mem_sdiff.mp ha).1
    have haf : a ∉ f (Fin.last k) := (Finset.mem_sdiff.mp ha).2
    let Y := insert a (f (Fin.last k))
    refine ⟨Fin.snoc f Y, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf0]
    · rw [Fin.snoc_last]
      exact Finset.insert_subset haX hfsub
    · rw [Fin.snoc_last]
      simpa [Y, Finset.card_insert_of_notMem haf] using hfcard
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact hmem
      · rw [Fin.snoc_castSucc]
        exact hff j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · refine ⟨a, haX, ?_, ?_⟩
        · rw [Fin.snoc_castSucc]
          exact haf
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hfstep j

end GreedoidChains

/-! ### 2. Lemma 2 (`\label{L:paving}`): Paving Closure of Superlevel Sets of `F` -/

section LemmaTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma exists_insert_of_card_inter_eq_sub_one {A B : Finset V}
    (hcard : A.card = B.card) (hinter : (A ∩ B).card = A.card - 1) (hpos : 0 < A.card) :
    ∃ a b : V, a ≠ b ∧ a ∉ A ∩ B ∧ b ∉ A ∩ B ∧
      A = insert a (A ∩ B) ∧ B = insert b (A ∩ B) := by
  have hAsdiff : (A \ (A ∩ B)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hinter]
    omega
  have hBsdiff : (B \ (A ∩ B)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hinter, ← hcard]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hAsdiff
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBsdiff
  have ha_mem : a ∈ A \ (A ∩ B) := ha ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ B \ (A ∩ B) := hb ▸ Finset.mem_singleton_self b
  have haA : a ∈ A := (Finset.mem_sdiff.mp ha_mem).1
  have haNot : a ∉ A ∩ B := (Finset.mem_sdiff.mp ha_mem).2
  have hbB : b ∈ B := (Finset.mem_sdiff.mp hb_mem).1
  have hbNot : b ∉ A ∩ B := (Finset.mem_sdiff.mp hb_mem).2
  have hab : a ≠ b := fun h ↦ haNot (Finset.mem_inter.mpr ⟨haA, h ▸ hbB⟩)
  have hAeq : A = insert a (A ∩ B) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxA
      by_cases hx : x ∈ A ∩ B
      · exact Or.inr hx
      · have : x ∈ ({a} : Finset V) := ha ▸ Finset.mem_sdiff.mpr ⟨hxA, hx⟩
        exact Or.inl (Finset.mem_singleton.mp this)
    · rintro (rfl | hx)
      · exact haA
      · exact (Finset.mem_inter.mp hx).1
  have hBeq : B = insert b (A ∩ B) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxB
      by_cases hx : x ∈ A ∩ B
      · exact Or.inr hx
      · have : x ∈ ({b} : Finset V) := hb ▸ Finset.mem_sdiff.mpr ⟨hxB, hx⟩
        exact Or.inl (Finset.mem_singleton.mp this)
    · rintro (rfl | hx)
      · exact hbB
      · exact (Finset.mem_inter.mp hx).2
  exact ⟨a, b, hab, haNot, hbNot, hAeq, hBeq⟩

private lemma spreadObjectiveENN_le_inter_of_card_inter {P : MarkovChain V} {A B : Finset V}
    (hcard : A.card = B.card) (hinter : (A ∩ B).card = A.card - 1) :
    spreadObjectiveENN P A ≤ spreadObjectiveENN P (A ∩ B) := by
  by_cases h0 : A.card = 0
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    subst hA0
    simp
  · obtain ⟨a, b, _, _, _, hAeq, hBeq⟩ :=
      exists_insert_of_card_inter_eq_sub_one hcard hinter (Nat.pos_of_ne_zero h0)
    have hsup := spreadObjectiveENN_supermodular P A B
    have hunion : A ∪ B = insert a B := by
      ext x
      rw [Finset.mem_union, Finset.mem_insert, hAeq, hBeq]
      simp only [Finset.mem_insert, Finset.mem_inter]
      tauto
    have hmono : spreadObjectiveENN P (A ∪ B) ≤ spreadObjectiveENN P B := by
      rw [hunion]
      exact spreadObjectiveENN_insert_le P B a
    by_cases hBtop : spreadObjectiveENN P B = ⊤
    · have hXtop : spreadObjectiveENN P (A ∩ B) = ⊤ :=
        eq_top_iff.mpr (hBtop.ge.trans (spreadObjectiveENN_anti P Finset.inter_subset_right))
      rw [hXtop]
      exact le_top
    · have hstep : spreadObjectiveENN P A + spreadObjectiveENN P B ≤
          spreadObjectiveENN P (A ∩ B) + spreadObjectiveENN P B := by
        calc spreadObjectiveENN P A + spreadObjectiveENN P B
            ≤ spreadObjectiveENN P (A ∪ B) + spreadObjectiveENN P (A ∩ B) := hsup
          _ ≤ spreadObjectiveENN P B + spreadObjectiveENN P (A ∩ B) :=
            add_le_add_left hmono _
          _ = spreadObjectiveENN P (A ∩ B) + spreadObjectiveENN P B := add_comm _ _
      exact (ENNReal.add_le_add_iff_right hBtop).mp hstep

/-- **Lemma 2** (`\label{L:paving}`) in `ℝ≥0∞`: for any threshold `c̄ : ℝ≥0∞`, the superlevel set
`𝒫 = {X ⊆ V | c̄ ≤ spreadObjectiveENN P X}` satisfies paving closure `IsPavingComplement 𝒫`. -/
theorem isPavingComplement_superlevel_enn (P : MarkovChain V) (cBar : ℝ≥0∞) :
    IsPavingComplement {X : Finset V | cBar ≤ spreadObjectiveENN P X} := fun _ _ hA _ hc hi ↦
  hA.trans (spreadObjectiveENN_le_inter_of_card_inter hc hi)

/-- Strict superlevel variant of **Lemma 2** (`\label{L:paving}`) in `ℝ≥0∞`:
`{X ⊆ V | c̄ < spreadObjectiveENN P X}` satisfies `IsPavingComplement`. -/
theorem isPavingComplement_superlevel_enn_gt (P : MarkovChain V) (cBar : ℝ≥0∞) :
    IsPavingComplement {X : Finset V | cBar < spreadObjectiveENN P X} := fun _ _ hA _ hc hi ↦
  hA.trans_le (spreadObjectiveENN_le_inter_of_card_inter hc hi)

/-- **Lemma 2** (`\label{L:paving}`) in `ℝ`: for an irreducible chain `P` and `c̄ > 0`, if
`A, B` satisfy `F(A) ≥ c̄`, `F(B) ≥ c̄`, `|A| = |B|`, `|A ∩ B| = |A| - 1`, and `(A ∩ B).Nonempty`,
then `F(A ∩ B) ≥ c̄` (following the paper's supermodularity + Lemma 1 proof). -/
theorem paving_closure_real {P : MarkovChain V} (hP : IsIrreducible P) {cBar : ℝ}
    {A B : Finset V} (hA : cBar ≤ spreadObjective P A) (hcard : A.card = B.card)
    (hinter : (A ∩ B).card = A.card - 1) (hAB : (A ∩ B).Nonempty) :
    cBar ≤ spreadObjective P (A ∩ B) := by
  have hpos : 0 < A.card := Finset.card_pos.mpr (hAB.mono Finset.inter_subset_left)
  obtain ⟨a, b, _, _, _, hAeq, hBeq⟩ :=
    exists_insert_of_card_inter_eq_sub_one hcard hinter hpos
  have hsup := spreadObjective_supermodular hP hAB
  have hBne : B.Nonempty := hAB.mono Finset.inter_subset_right
  have hunion : A ∪ B = insert a B := by
    ext x
    rw [Finset.mem_union, Finset.mem_insert, hAeq, hBeq]
    simp only [Finset.mem_insert, Finset.mem_inter]
    tauto
  have hmono : spreadObjective P (A ∪ B) ≤ spreadObjective P B := by
    rw [hunion]
    exact spreadObjective_insert_le hP hBne a
  linarith

end LemmaTwo

/-! ### 3. Lemma 3 (`\label{L:upextend}`): Complement of a Paving-Closed Family Has G3 -/

section LemmaThree

variable {E : Type*} [DecidableEq E]

/-- **Lemma 3** (`\label{L:upextend}`, Korte–Lovász–Schrader / Björner–Ziegler): if `PSet`
satisfies the paving-closure condition of Lemma 2, then its complement `PSetᶜ` satisfies
greedoid property **G3**. -/
theorem hasGreedoidG3_compl_of_isPavingComplement {PSet : Set (Finset E)}
    (hPSet : IsPavingComplement PSet) :
    HasGreedoidG3 PSetᶜ := by
  intro A B hA hB hlt
  by_contra hnot
  push Not at hnot
  have hdiff_ne : (A \ B).Nonempty := by
    by_contra hemp
    have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hemp)
    exact hlt.not_ge (Finset.card_le_card hsub)
  have hdiff_pos : 0 < (A \ B).card := Finset.card_pos.mpr hdiff_ne
  by_cases h1 : (A \ B).card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have ha_mem : a ∈ A \ B := ha ▸ Finset.mem_singleton_self a
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha_mem).1
    have hcardA : A.card = (A ∩ B).card + 1 := by
      have h := Finset.card_sdiff_add_card_inter A B
      omega
    have hcardB : B.card = (B \ A).card + (A ∩ B).card := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
    have hBA0 : (B \ A).card = 0 := by omega
    have hBA : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hBA0)
    have hAeq : A = insert a B := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · intro hxA
        by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · have hx : x ∈ ({a} : Finset E) := ha ▸ Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
          exact Or.inl (Finset.mem_singleton.mp hx)
      · rintro (rfl | hxB)
        · exact haA
        · exact hBA hxB
    have hmemP : insert a B ∈ PSet := by
      simpa using hnot a ha_mem
    exact hA (hAeq ▸ hmemP)
  · have hgt1 : 1 < (A \ B).card := by omega
    obtain ⟨a, ha, a', ha', haa'⟩ := Finset.one_lt_card.mp hgt1
    have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
    have ha'B : a' ∉ B := (Finset.mem_sdiff.mp ha').2
    have hXa : insert a B ∈ PSet := by simpa using hnot a ha
    have hXa' : insert a' B ∈ PSet := by simpa using hnot a' ha'
    have hcards : (insert a B).card = (insert a' B).card := by
      rw [Finset.card_insert_of_notMem haB, Finset.card_insert_of_notMem ha'B]
    have hinter_eq : insert a B ∩ insert a' B = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, rfl | hx'⟩
        · exact absurd rfl haa'
        · exact hx'
        · exact hx
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, Or.inr hx⟩
    have hinter_card : (insert a B ∩ insert a' B).card = (insert a B).card - 1 := by
      rw [hinter_eq, Finset.card_insert_of_notMem haB]
      omega
    have hBP : B ∈ PSet := hinter_eq ▸ hPSet hXa hXa' hcards hinter_card
    exact hB hBP

/-- Cardinality truncation preserves greedoid axiom **G3**: if `SSet` satisfies **G3**, then so does
`{A ∈ SSet | A.card ≤ K}`. -/
theorem hasGreedoidG3_inter_card_le {SSet : Set (Finset E)} (hS : HasGreedoidG3 SSet) (K : ℕ) :
    HasGreedoidG3 {A : Finset E | A ∈ SSet ∧ A.card ≤ K} := by
  intro X Y ⟨hX, hXK⟩ ⟨hY, _⟩ hlt
  obtain ⟨x, hx, hmem⟩ := hS hX hY hlt
  have hxY : x ∉ Y := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, hx, hmem, ?_⟩
  rw [Finset.card_insert_of_notMem hxY]
  omega

end LemmaThree

/-! ### 4. Proposition 1 (`\label{P:upextend}`) and Post-Proposition Properties -/

section PropositionOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 1** (`\label{P:upextend}`): for an irreducible finite Markov chain `P` with
`F_{\min} < F_{\max}`, the class `L_{c, K}` of optimal and near-optimal sets satisfies greedoid
property **G3** (proved via Lemma 2, Lemma 3, and cardinality truncation). -/
theorem hasGreedoidG3_nearOptimalClass [Nonempty V] {P : MarkovChain V} (hP : IsIrreducible P)
    {c : ℝ} {K : ℕ} (hgap : fMin P K < fMax P K) :
    HasGreedoidG3 (nearOptimalClass P c K : Set (Finset V)) := by
  by_cases hc1 : c ≤ 1
  · let cBar : ℝ := fMax P K - c * (fMax P K - fMin P K)
    have hcBar_nonneg : 0 ≤ cBar := by
      have hmin0 : 0 ≤ fMin P K := fMin_nonneg P K
      have hdiff : 0 < fMax P K - fMin P K := sub_pos.mpr hgap
      have hmul : c * (fMax P K - fMin P K) ≤ 1 * (fMax P K - fMin P K) :=
        mul_le_mul_of_nonneg_right hc1 hdiff.le
      linarith
    let PSet : Set (Finset V) := {X : Finset V | ENNReal.ofReal cBar < spreadObjectiveENN P X}
    have hG3_trunc : HasGreedoidG3 {A : Finset V | A ∈ PSetᶜ ∧ A.card ≤ K} :=
      hasGreedoidG3_inter_card_le
        (hasGreedoidG3_compl_of_isPavingComplement
          (isPavingComplement_superlevel_enn_gt P (ENNReal.ofReal cBar))) K
    have heq : (nearOptimalClass P c K : Set (Finset V)) =
        {A : Finset V | A ∈ PSetᶜ ∧ A.card ≤ K} := by
      ext A
      simp only [SetLike.mem_coe, mem_nearOptimalClass, Set.mem_ofPred_eq, Set.mem_compl_iff,
        PSet, not_lt]
      by_cases hAne : A.Nonempty
      · rw [← ofReal_spreadObjective hP hAne,
          ENNReal.ofReal_le_ofReal_iff hcBar_nonneg, rankFn_of_nonempty P K hAne,
          le_div_iff₀ (sub_pos.mpr hgap)]
        refine ⟨fun ⟨_, hcard, hrank⟩ ↦ ⟨by linarith, hcard⟩,
          fun ⟨hle, hcard⟩ ↦ ⟨hAne, hcard, by linarith⟩⟩
      · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
        subst hA0
        have htop : ¬ spreadObjectiveENN P ∅ ≤ ENNReal.ofReal cBar := by
          rw [spreadObjectiveENN_empty P]
          exact not_le_of_gt ENNReal.ofReal_lt_top
        simp [htop]
    rw [heq]
    exact hG3_trunc
  · intro X _ hX _ _
    obtain ⟨hXne, hXK, hXrank⟩ := mem_nearOptimalClass.mp hX
    have hle1 : rankFn P K X ≤ 1 := rankFn_le_one P hgap (mem_nonemptySubsetsLe.mpr ⟨hXne, hXK⟩)
    linarith

/-- **Failure of **G2** on `L_{c, K}` (Section 3, after Proposition 1)**: whenever `1 ≤ K`,
`F_{\min} < F_{\max}`, and `c ≤ 1`, `L_{c, K}` is nonempty and fails **G2**, because no element
can be deleted from a minimum-cardinality member of `L_{c, K}` while remaining in `L_{c, K}`. -/
theorem not_hasGreedoidG2_nearOptimalClass [Nonempty V] (P : MarkovChain V) {c : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hgap : fMin P K < fMax P K) (hc1 : c ≤ 1) :
    ¬ HasGreedoidG2 (nearOptimalClass P c K : Set (Finset V)) := by
  intro hG2
  have hne : (nearOptimalClass P c K).Nonempty := nearOptimalClass_nonempty P hK hgap hc1
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (nearOptimalClass P c K) Finset.card hne
  have hAne : A.Nonempty := (mem_nearOptimalClass.mp hA).1
  obtain ⟨a, haA, herase⟩ := hG2 hA hAne
  have hle : A.card ≤ (A.erase a).card := hmin (A.erase a) herase
  have hlt : (A.erase a).card < A.card := Finset.card_erase_lt_of_mem haA
  omega

/-- The maximum rank `c_n = \max \{\rho(X) : \emptyset \ne X \subseteq V, |X| \le n\}` over
nonempty subsets of cardinality at most `n` (with `c_0 = 0`, matching `\rho(\emptyset) = 0`),
used after Proposition 1 in Section 3. -/
noncomputable def maxRankOfCardLe (P : MarkovChain V) (K n : ℕ) : ℝ :=
  if h : (nonemptySubsetsLe V n).Nonempty then
    (nonemptySubsetsLe V n).sup' h (rankFn P K)
  else 0

/-- **Minimum cardinality characterization (Section 3, after Proposition 1)**: if `1 ≤ m ≤ K` and
`c_{m-1} < c ≤ c_m` (where `c_n = maxRankOfCardLe P K n`), then `m` is the exact minimum
cardinality of sets in `L_{c, K}`. -/
theorem minCard_nearOptimalClass_eq [Nonempty V] (P : MarkovChain V) {c : ℝ} {K m : ℕ}
    (hm1 : 1 ≤ m) (hmK : m ≤ K) (hc_gt : maxRankOfCardLe P K (m - 1) < c)
    (hc_le : c ≤ maxRankOfCardLe P K m) :
    (∃ A ∈ nearOptimalClass P c K, A.card = m) ∧
      ∀ A ∈ nearOptimalClass P c K, m ≤ A.card := by
  have hlower : ∀ A ∈ nearOptimalClass P c K, m ≤ A.card := by
    intro A hA
    by_contra hlt
    have hcard : A.card ≤ m - 1 := by omega
    obtain ⟨hAne, _, hArank⟩ := mem_nearOptimalClass.mp hA
    have hAmem : A ∈ nonemptySubsetsLe V (m - 1) := mem_nonemptySubsetsLe.mpr ⟨hAne, hcard⟩
    have hne : (nonemptySubsetsLe V (m - 1)).Nonempty := ⟨A, hAmem⟩
    have hle : rankFn P K A ≤ maxRankOfCardLe P K (m - 1) := by
      rw [maxRankOfCardLe, dite_eq_left hne]
      exact Finset.le_sup' (rankFn P K) hAmem
    linarith
  refine ⟨?_, hlower⟩
  have hne_m : (nonemptySubsetsLe V m).Nonempty := nonemptySubsetsLe_nonempty (V := V) hm1
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image (nonemptySubsetsLe V m) (rankFn P K) hne_m
  have hAeq : rankFn P K A = maxRankOfCardLe P K m := by
    rw [maxRankOfCardLe, dite_eq_left hne_m]
    exact le_antisymm (Finset.le_sup' (rankFn P K) hAmem)
      (Finset.sup'_le hne_m _ fun B hB ↦ hAmax B hB)
  obtain ⟨hAne, hAcard⟩ := mem_nonemptySubsetsLe.mp hAmem
  have hAin : A ∈ nearOptimalClass P c K :=
    mem_nearOptimalClass.mpr ⟨hAne, hAcard.trans hmK, hc_le.trans_eq hAeq.symm⟩
  exact ⟨A, hAin, le_antisymm hAcard (hlower A hAin)⟩

end PropositionOne

end Papers.arxiv_1401_6963
