module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Felipe Gonçalves Fonseca, "Graded
   polynomial identities and central polynomials of matrices over an infinite integral domain",
   arXiv:1403.4201, https://arxiv.org/abs/1403.4201, DOI:
   https://doi.org/10.1007/s12215-014-0174-6. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1403_4201.GradedIdentities

/-!
# Section 5: Type 1-Monomial Identities of $R$ (`arXiv:1403.4201v1`)

This module formalizes Section 5 (`main.tex:467-648`) of Luís Felipe Gonçalves Fonseca, *Graded
polynomial identities and central polynomials of matrices over an infinite integral domain*
(`arXiv:1403.4201v1`):

1. **Support finset, cardinality $s$, and bound $\lambda$ (`main.tex:471-472`)**:
   - `supportFinset`, `supportCard`, and `lambdaBound`.
2. **Sequence sets $\mathcal{S}$, $\mathcal{A}$ and Remark 5.3 (`main.tex:481-488`)**:
   - `boundedSeqSet`, `seqS`, `seqA`, and `card_seqS` ($|\mathcal{S}| = \sum_{i=1}^s s^i$).
3. **Type 2, 3, and 4 monomials (Def 5.4–5.5) and Corollary 5.6 (`\label{tec2}`,
   `main.tex:489-522`)**:
   - `IsTypeTwoMonomial`, `IsTypeThreeMonomial`, `IsTypeFourMonomial`, and
     `isTypeFourMonomial_of_isTypeOneMonomial`.
4. **Pigeonhole Lemma 5.7 and Lemma 5.8 (`\label{felipe9.42}`,
   `main.tex:524-569`)**:
   - `exists_count_ge_of_multiset_card`, `exists_typeTwo_witness_le_lambda`, and
     `isTypeTwoMonomial_of_length_ge_lambda`.
5. **Definition 5.9 (`idealU`) and Lemmas 5.10–5.11 (`\label{felipe9.45}`,
   `main.tex:571-647`)**:
   - `boundedMultilinearTypeOneSet`, `idealU`, reduction of all multilinear and arbitrary Type
     1-monomial identities of $R$ to those of length $\le \lambda$.
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Support finset, constants $s$ and $\lambda$, and $\mathcal{S}, \mathcal{A}$ -/

section SupportAndBounds

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

/-- The finite support set $\{g_i^{-1} g_j \mid i, j \in \widehat{n}\} \subseteq G$
(`main.tex:471`). -/
def supportFinset (gbar : Fin n → G) : Finset G :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ (gbar p.1)⁻¹ * gbar p.2

/-- Definitional characterization of `supportFinset`. -/
theorem supportFinset_def (gbar : Fin n → G) :
    supportFinset gbar =
      (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ (gbar p.1)⁻¹ * gbar p.2 := by rfl

/-- Membership characterization for `supportFinset`. -/
@[simp]
theorem mem_supportFinset_iff {gbar : Fin n → G} {h : G} :
    h ∈ supportFinset gbar ↔ ∃ i j : Fin n, (gbar i)⁻¹ * gbar j = h := by
  simp [supportFinset_def]

/-- When `n ≠ 0`, `1 ∈ supportFinset gbar`. -/
theorem one_mem_supportFinset [NeZero n] (gbar : Fin n → G) :
    (1 : G) ∈ supportFinset gbar :=
  mem_supportFinset_iff.mpr ⟨0, 0, inv_mul_cancel (gbar 0)⟩

/-- As a set, `supportFinset gbar` equals `gradingSupport (elementaryGrading K S gbar)` for any
nontrivial algebra `S`. -/
theorem supportFinset_coe_eq_elementary {S : Type*} [Semiring S] [Algebra K S] [Nontrivial S]
    (gbar : Fin n → G) :
    (supportFinset gbar : Set G) = gradingSupport (elementaryGrading K S gbar) := by
  ext h
  rw [Finset.mem_coe, mem_supportFinset_iff, mem_gradingSupport_elementaryGrading_iff]

/-- As a set, `supportFinset gbar` equals `gradingSupport (genericMatrixGrading K X gbar)` when
`K` is nontrivial and `X` is nonempty. -/
theorem supportFinset_coe_eq_generic [Nontrivial K] [Nonempty X] (gbar : Fin n → G) :
    (supportFinset gbar : Set G) = gradingSupport (genericMatrixGrading K X gbar) := by
  rw [gradingSupport_genericMatrixGrading_eq]
  exact supportFinset_coe_eq_elementary (K := K) (S := K) gbar

/-- The support cardinality $s = |\mathrm{Supp}_G(R)|$ (`main.tex:471`). -/
def supportCard (gbar : Fin n → G) : ℕ :=
  (supportFinset gbar).card

/-- Definitional characterization of `supportCard`. -/
theorem supportCard_def (gbar : Fin n → G) :
    supportCard gbar = (supportFinset gbar).card := by rfl

/-- When `n ≠ 0`, `1 ≤ supportCard gbar`. -/
theorem one_le_supportCard [NeZero n] (gbar : Fin n → G) :
    1 ≤ supportCard gbar :=
  Finset.card_pos.mpr ⟨1, one_mem_supportFinset gbar⟩

/-- When `n ≠ 0`, `((supportFinset gbar).erase 1).card = supportCard gbar - 1`. -/
theorem card_erase_one_supportFinset [NeZero n] (gbar : Fin n → G) :
    ((supportFinset gbar).erase 1).card = supportCard gbar - 1 :=
  Finset.card_erase_of_mem (one_mem_supportFinset gbar)

/-- The length bound $\lambda = (s + 1)\bigl((s + 1)\sum_{i=1}^s (s - 1)^i + 1\bigr)$
(`main.tex:472`). -/
def lambdaBound (s : ℕ) : ℕ :=
  (s + 1) * ((s + 1) * (∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i) + 1)

/-- Definitional characterization of `lambdaBound`. -/
theorem lambdaBound_def (s : ℕ) :
    lambdaBound s = (s + 1) * ((s + 1) * (∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i) + 1) := by rfl

/-- The finite set of non-empty lists of length `1 ≤ l.length ≤ kmax` with entries in `T`. -/
def boundedSeqSet (T : Finset G) (kmax : ℕ) : Finset (List G) :=
  (Finset.Icc 1 kmax).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦ T).image List.ofFn

omit [Group G] in
/-- Definitional characterization of `boundedSeqSet`. -/
theorem boundedSeqSet_def (T : Finset G) (kmax : ℕ) :
    boundedSeqSet T kmax =
      (Finset.Icc 1 kmax).biUnion fun k ↦
        (Fintype.piFinset fun _ : Fin k ↦ T).image List.ofFn := by rfl

omit [Group G] in
/-- Membership characterization for `boundedSeqSet`. -/
@[simp]
theorem mem_boundedSeqSet_iff {T : Finset G} {kmax : ℕ} {l : List G} :
    l ∈ boundedSeqSet T kmax ↔ 1 ≤ l.length ∧ l.length ≤ kmax ∧ ∀ g ∈ l, g ∈ T := by
  rw [boundedSeqSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hl⟩
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_image] at hl
    rcases hl with ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    refine ⟨by simpa using hk.1, by simpa using hk.2, fun g hg ↦ ?_⟩
    rw [List.mem_ofFn] at hg
    rcases hg with ⟨i, rfl⟩
    exact hf i
  · rintro ⟨h1, hmax, hmem⟩
    refine ⟨l.length, Finset.mem_Icc.mpr ⟨h1, hmax⟩, Finset.mem_image.mpr ?_⟩
    refine ⟨fun i : Fin l.length ↦ l[i.1], ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact hmem _ (List.getElem_mem i.2)
    · apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp

omit [Group G] in
/-- Cardinality of `boundedSeqSet T kmax`: `∑ i ∈ Finset.Icc 1 kmax, T.card ^ i`. -/
theorem card_boundedSeqSet (T : Finset G) (kmax : ℕ) :
    (boundedSeqSet T kmax).card = ∑ i ∈ Finset.Icc 1 kmax, T.card ^ i := by
  rw [boundedSeqSet_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_image] at hl₁ hl₂
    rcases hl₁ with ⟨f₁, _, rfl⟩
    rcases hl₂ with ⟨f₂, _, heq⟩
    have hlen := congrArg List.length heq
    simp only [List.length_ofFn] at hlen
    exact hne hlen.symm

/-- Definition 5.2 (`main.tex:481-483`): $\mathcal{S}$, the set of all non-empty sequences with
elements in `S` of length `< S.card + 1` (i.e. `1 ≤ l.length ≤ S.card`). -/
def seqS (S : Finset G) : Finset (List G) :=
  boundedSeqSet S S.card

omit [Group G] in
/-- Definitional characterization of `seqS`. -/
theorem seqS_def (S : Finset G) :
    seqS S = boundedSeqSet S S.card := by rfl

omit [Group G] in
/-- Membership characterization for `seqS`. -/
@[simp]
theorem mem_seqS_iff {S : Finset G} {l : List G} :
    l ∈ seqS S ↔ 1 ≤ l.length ∧ l.length ≤ S.card ∧ ∀ g ∈ l, g ∈ S :=
  mem_boundedSeqSet_iff

omit [Group G] in
/-- **Remark 5.3 (`main.tex:486-488`)**: $|\mathcal{S}| = \sum_{i=1}^s s^i$. -/
theorem card_seqS (S : Finset G) :
    (seqS S).card = ∑ i ∈ Finset.Icc 1 S.card, S.card ^ i :=
  card_boundedSeqSet S S.card

/-- Definition 5.2 (`main.tex:483-485`): $\mathcal{A}$, the subset of sequences in $\mathcal{S}$
whose product is `1`. -/
def seqA (S : Finset G) : Finset (List G) :=
  (seqS S).filter fun l ↦ l.prod = 1

/-- Definitional characterization of `seqA`. -/
theorem seqA_def (S : Finset G) :
    seqA S = (seqS S).filter fun l ↦ l.prod = 1 := by rfl

/-- Membership characterization for `seqA`. -/
@[simp]
theorem mem_seqA_iff {S : Finset G} {l : List G} :
    l ∈ seqA S ↔ l ∈ seqS S ∧ l.prod = 1 := by
  simp [seqA_def]

end SupportAndBounds

/-! ### 2. Word-slice concatenation, Type 2/3/4 monomials, and Corollary 5.6 -/

section SlicesAndTypes

variable {X G : Type*} [Monoid G]

omit [Monoid G] in
/-- Splitting a word `w` into three slices around `[k, l]` when `1 ≤ k`, `k ≤ l + 1`, and
`l ≤ w.toList.length`. -/
theorem wordSlice_split (w : FreeMonoid (X × G)) {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l + 1) (hl : l ≤ w.toList.length) :
    wordSlice w 1 (k - 1) * wordSlice w k l * wordSlice w (l + 1) w.toList.length = w := by
  have h1 : wordSlice w 1 (k - 1) * wordSlice w k l = wordSlice w 1 l := by
    have hkm : k - 1 + 1 = k := by omega
    conv_lhs => rw [← hkm]
    exact wordSlice_mul_wordSlice w le_rfl (by omega) (by omega)
  rw [h1]
  exact (wordSlice_mul_wordSlice w le_rfl (by omega) hl).trans (wordSlice_one_length w)

omit [Monoid G] in
/-- The `wordDegTuple` of `wordSlice w k l`. -/
theorem wordDegTuple_wordSlice (w : FreeMonoid (X × G)) (k l : ℕ) :
    wordDegTuple (wordSlice w k l) = ((wordDegTuple w).drop (k - 1)).take (l + 1 - k) := by
  rw [wordDegTuple_def, wordDegTuple_def, toList_wordSlice, List.map_take, List.map_drop]

/-- In a group `G`, if two prefixes `wordSlice w 1 k` and `wordSlice w 1 l` (`k ≤ l`) have the
same $G$-degree, then the middle slice `wordSlice w (k + 1) l` has $G$-degree `1`. -/
theorem gradedWordDeg_wordSlice_eq_one_of_prefix_eq {G : Type*} [Group G]
    (w : FreeMonoid (X × G)) {k l : ℕ} (hkl : k ≤ l)
    (heq : FreeMonoid.gradedWordDeg G (wordSlice w 1 k) =
      FreeMonoid.gradedWordDeg G (wordSlice w 1 l)) :
    FreeMonoid.gradedWordDeg G (wordSlice w (k + 1) l) = 1 := by
  have hmul : wordSlice w 1 k * wordSlice w (k + 1) l = wordSlice w 1 l :=
    wordSlice_mul_wordSlice w le_rfl (by omega) hkl
  have hdeg : FreeMonoid.gradedWordDeg G (wordSlice w 1 k) *
      FreeMonoid.gradedWordDeg G (wordSlice w (k + 1) l) =
      FreeMonoid.gradedWordDeg G (wordSlice w 1 l) := by
    rw [← map_mul, hmul]
  rw [heq] at hdeg
  exact mul_left_cancel (a := FreeMonoid.gradedWordDeg G (wordSlice w 1 l))
    (by simpa using hdeg)

/-- **Definition 5.4 (`main.tex:489-501`)**: `w` is a Type 2-monomial if it decomposes into five
parts around indices `1 ≤ p₁ < p₁ + a < p₂ < p₂ + a ≤ w.toList.length` with `0 < a`, where
the slices `[p₁, p₁ + a]`, `[p₁ + a + 1, p₂ - 1]`, and `[p₂, p₂ + a]` all have degree `1` and the
two `[p₁, p₁ + a]` and `[p₂, p₂ + a]` blocks have the same degree tuple `h(·)`. -/
def IsTypeTwoMonomial (w : FreeMonoid (X × G)) : Prop :=
  ∃ a p₁ p₂ : ℕ, 0 < a ∧ 1 ≤ p₁ ∧ p₁ + a < p₂ ∧ p₂ + a ≤ w.toList.length ∧
    FreeMonoid.gradedWordDeg G (wordSlice w p₁ (p₁ + a)) = 1 ∧
    FreeMonoid.gradedWordDeg G (wordSlice w (p₁ + a + 1) (p₂ - 1)) = 1 ∧
    FreeMonoid.gradedWordDeg G (wordSlice w p₂ (p₂ + a)) = 1 ∧
    wordDegTuple (wordSlice w p₁ (p₁ + a)) = wordDegTuple (wordSlice w p₂ (p₂ + a))

/-- Definitional characterization of `IsTypeTwoMonomial`. -/
theorem isTypeTwoMonomial_def (w : FreeMonoid (X × G)) :
    IsTypeTwoMonomial w =
      ∃ a p₁ p₂ : ℕ, 0 < a ∧ 1 ≤ p₁ ∧ p₁ + a < p₂ ∧ p₂ + a ≤ w.toList.length ∧
        FreeMonoid.gradedWordDeg G (wordSlice w p₁ (p₁ + a)) = 1 ∧
        FreeMonoid.gradedWordDeg G (wordSlice w (p₁ + a + 1) (p₂ - 1)) = 1 ∧
        FreeMonoid.gradedWordDeg G (wordSlice w p₂ (p₂ + a)) = 1 ∧
        wordDegTuple (wordSlice w p₁ (p₁ + a)) = wordDegTuple (wordSlice w p₂ (p₂ + a)) := by
  rfl

/-- Characterization of `IsTypeTwoMonomial`. -/
@[simp]
theorem isTypeTwoMonomial_iff {w : FreeMonoid (X × G)} :
    IsTypeTwoMonomial w ↔
      ∃ a p₁ p₂ : ℕ, 0 < a ∧ 1 ≤ p₁ ∧ p₁ + a < p₂ ∧ p₂ + a ≤ w.toList.length ∧
        FreeMonoid.gradedWordDeg G (wordSlice w p₁ (p₁ + a)) = 1 ∧
        FreeMonoid.gradedWordDeg G (wordSlice w (p₁ + a + 1) (p₂ - 1)) = 1 ∧
        FreeMonoid.gradedWordDeg G (wordSlice w p₂ (p₂ + a)) = 1 ∧
        wordDegTuple (wordSlice w p₁ (p₁ + a)) = wordDegTuple (wordSlice w p₂ (p₂ + a)) := by
  rfl

/-- **Definition 5.5 (`main.tex:503-507`)**: `w` is a Type 3-monomial if it has no proper subword
of $G$-degree `1`. -/
def IsTypeThreeMonomial (w : FreeMonoid (X × G)) : Prop :=
  ∀ u : FreeMonoid (X × G), IsProperSubword u w → FreeMonoid.gradedWordDeg G u ≠ 1

/-- Definitional characterization of `IsTypeThreeMonomial`. -/
theorem isTypeThreeMonomial_def (w : FreeMonoid (X × G)) :
    IsTypeThreeMonomial w =
      ∀ u : FreeMonoid (X × G), IsProperSubword u w → FreeMonoid.gradedWordDeg G u ≠ 1 := by
  rfl

/-- Characterization of `IsTypeThreeMonomial`. -/
@[simp]
theorem isTypeThreeMonomial_iff {w : FreeMonoid (X × G)} :
    IsTypeThreeMonomial w ↔
      ∀ u : FreeMonoid (X × G), IsProperSubword u w → FreeMonoid.gradedWordDeg G u ≠ 1 := by
  rfl

/-- **Definition 5.5 (`main.tex:506`)**: `w` is a Type 4-monomial if it is not a Type 3-monomial
(i.e. it possesses a proper subword of $G$-degree `1`). -/
def IsTypeFourMonomial (w : FreeMonoid (X × G)) : Prop :=
  ¬ IsTypeThreeMonomial w

/-- Definitional characterization of `IsTypeFourMonomial`. -/
theorem isTypeFourMonomial_def (w : FreeMonoid (X × G)) :
    IsTypeFourMonomial w = ¬ IsTypeThreeMonomial w := by rfl

/-- Characterization of `IsTypeFourMonomial` as existence of a proper subword of degree `1`. -/
@[simp]
theorem isTypeFourMonomial_iff {w : FreeMonoid (X × G)} :
    IsTypeFourMonomial w ↔
      ∃ u : FreeMonoid (X × G), IsProperSubword u w ∧ FreeMonoid.gradedWordDeg G u = 1 := by
  rw [isTypeFourMonomial_def, isTypeThreeMonomial_iff]
  push Not
  rfl

end SlicesAndTypes

section Corollary55

variable {K X G : Type*} [CommRing K] [Group G]

/-- Quantitative form of **Corollary 5.6 (`\label{tec2}`, `main.tex:509-522`)**:
if `w` is a Type 1-monomial relative to a finite set `S : Finset G`, has no letters of $G$-degree
`1`, and satisfies `S.card < w.toList.length`, then `w` contains a slice `wordSlice w k l` of
$G$-degree `1` with `2 ≤ k < l ≤ S.card + 1` (hence length `≤ S.card`). -/
theorem exists_wordSlice_deg_one_le_card {S : Finset G} {w : FreeMonoid (X × G)}
    (hw : IsTypeOneMonomial (S : Set G) w) (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1)
    (hlen : S.card < w.toList.length) :
    ∃ k l : ℕ, 2 ≤ k ∧ k < l ∧ l ≤ S.card + 1 ∧
      FreeMonoid.gradedWordDeg G (wordSlice w k l) = 1 := by
  classical
  rw [isTypeOneMonomial_iff] at hw
  let β : Fin (S.card + 1) → S := fun t ↦
    ⟨FreeMonoid.gradedWordDeg G (wordSlice w 1 (t.1 + 1)), by
      have hsub : IsSubword (wordSlice w 1 (t.1 + 1)) w := isSubword_wordSlice w 1 (t.1 + 1)
      have hne : wordSlice w 1 (t.1 + 1) ≠ 1 :=
        wordSlice_ne_one le_rfl (Nat.le_add_left 1 t.1) (by omega)
      exact Finset.mem_coe.mp (hw _ hsub hne)⟩
  have hcard : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_self S.card
  obtain ⟨t₁, t₂, hne_t, hβ⟩ := Fintype.exists_ne_map_eq_of_card_lt β hcard
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · have hgt : t₂ < t₁ := lt_of_le_of_ne (not_lt.mp hlt) hne_t.symm
    exact this t₂ t₁ hne_t.symm hβ.symm hgt
  have heq : FreeMonoid.gradedWordDeg G (wordSlice w 1 (t₁.1 + 1)) =
      FreeMonoid.gradedWordDeg G (wordSlice w 1 (t₂.1 + 1)) :=
    congrArg Subtype.val hβ
  have hdeg1 : FreeMonoid.gradedWordDeg G (wordSlice w (t₁.1 + 2) (t₂.1 + 1)) = 1 :=
    gradedWordDeg_wordSlice_eq_one_of_prefix_eq w (by omega) heq
  have hlt2 : t₁.1 + 2 < t₂.1 + 1 := by
    by_contra hle
    have heq_idx : t₁.1 + 2 = t₂.1 + 1 := by omega
    have hsing : wordSlice w (t₁.1 + 2) (t₂.1 + 1) =
        FreeMonoid.of (w.toList[t₁.1 + 1]'(by omega)) := by
      rw [← heq_idx]
      exact wordSlice_singleton (by omega) (by omega)
    rw [hsing, FreeMonoid.gradedWordDeg_of] at hdeg1
    exact hno1 _ (List.getElem_mem (by omega)) hdeg1
  exact ⟨t₁.1 + 2, t₂.1 + 1, by omega, hlt2, by omega, hdeg1⟩

/-- **Corollary 5.6 (`\label{tec2}`, `main.tex:509-513`)** for any finite support `S : Finset G`:
any Type 1-monomial without variables of $G$-degree `1` of length `> S.card` is a Type 4-monomial.
-/
theorem isTypeFourMonomial_of_isTypeOneMonomial_finset {S : Finset G} {w : FreeMonoid (X × G)}
    (hw : IsTypeOneMonomial (S : Set G) w) (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1)
    (hlen : S.card < w.toList.length) :
    IsTypeFourMonomial w := by
  obtain ⟨k, l, hk, hkl, hl, hdeg1⟩ := exists_wordSlice_deg_one_le_card hw hno1 hlen
  rw [isTypeFourMonomial_iff]
  refine ⟨wordSlice w k l, ?_, hdeg1⟩
  exact isProperSubword_wordSlice (by omega) (by omega) (by omega) (Or.inl (by omega))

/-- **Corollary 5.6 (`\label{tec2}`, `main.tex:509-513`)** for `R`:
if `w` is a Type 1-monomial for `genericMatrixGrading K X gbar` without degree-`1` letters and
`supportCard gbar < w.toList.length`, then `w` is a Type 4-monomial. -/
theorem isTypeFourMonomial_of_isTypeOneMonomial [DecidableEq G] [Nontrivial K] {n : ℕ}
    {gbar : Fin n → G} {w : FreeMonoid (X × G)}
    (hw : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1) (hlen : supportCard gbar < w.toList.length) :
    IsTypeFourMonomial w := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exfalso
    have hpos : 0 < w.toList.length := lt_of_le_of_lt (Nat.zero_le _) hlen
    cases h : w.toList with
    | nil => simp [h] at hpos
    | cons p _ => exact IsEmpty.elim hX p.1
  · rw [← supportFinset_coe_eq_generic (K := K) (X := X) gbar] at hw
    rw [supportCard_def] at hlen
    exact isTypeFourMonomial_of_isTypeOneMonomial_finset hw hno1 hlen

end Corollary55

/-! ### 3. Pigeonhole Lemma 5.7 and Lemma 5.8 -/

section Lemma56And57

private theorem multiset_card_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (S : Multiset α) :
    S.card = ∑ x : α, S.count x := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, ih]
    simp_rw [Multiset.count_cons, Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa
      simp [hxa]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))

/-- General Pigeonhole Principle for multisets over a finite type `α`: if
`(k + 1) * Fintype.card α + 1 ≤ S.card`, some element `x : α` has multiplicity `≥ k + 2`. -/
theorem exists_count_ge_of_multiset_card {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (S : Multiset α) (hS : (k + 1) * Fintype.card α + 1 ≤ S.card) :
    ∃ x : α, k + 2 ≤ S.count x := by
  by_contra! hle
  have hsum : S.card ≤ Fintype.card α * (k + 1) := by
    rw [multiset_card_eq_sum_count]
    calc
      ∑ x : α, S.count x ≤ ∑ _ : α, (k + 1) :=
        Finset.sum_le_sum fun x _ ↦ Nat.le_of_lt_succ (hle x)
      _ = Fintype.card α * (k + 1) := by simp
  have hmul : Fintype.card α * (k + 1) = (k + 1) * Fintype.card α := mul_comm _ _
  omega

/-- **Lemma 5.7 (`\label{tec4}`, `main.tex:524-533`)**:
if `S` is a multiset of elements from `Fin (∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i)` with
`|S| ≥ (s + 1) * (∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i) + 1`, some index repeats at least `s + 2`
times in `S`. -/
theorem exists_count_ge_seqBound (s : ℕ)
    (S : Multiset (Fin (∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i)))
    (hS : (s + 1) * (∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i) + 1 ≤ S.card) :
    ∃ i : Fin (∑ j ∈ Finset.Icc 1 s, (s - 1) ^ j), s + 2 ≤ S.count i :=
  exists_count_ge_of_multiset_card s S (by simpa [Fintype.card_fin] using hS)

/-- Finset-fiber version of the multiset Pigeonhole Principle: for `f : ι → α` with
`(k + 1) * Fintype.card α + 1 ≤ Fintype.card ι`, some `x : α` has fiber of cardinality `≥ k + 2`.
-/
theorem exists_card_fiber_ge_of_card_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (k : ℕ) (f : ι → α) (hcard : (k + 1) * Fintype.card α + 1 ≤ Fintype.card ι) :
    ∃ x : α, k + 2 ≤ (Finset.univ.filter fun i : ι ↦ f i = x).card := by
  by_contra! hle
  have htot : Fintype.card ι = ∑ x : α, (Finset.univ.filter fun i : ι ↦ f i = x).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
  have hsum : Fintype.card ι ≤ Fintype.card α * (k + 1) := by
    rw [htot]
    calc
      ∑ x : α, (Finset.univ.filter fun i : ι ↦ f i = x).card ≤ ∑ _ : α, (k + 1) :=
        Finset.sum_le_sum fun x _ ↦ Nat.le_of_lt_succ (hle x)
      _ = Fintype.card α * (k + 1) := by simp
  have hmul : Fintype.card α * (k + 1) = (k + 1) * Fintype.card α := mul_comm _ _
  omega

/-- Quantitative witness form of **Lemma 5.8 (`\label{felipe9.42}`, `main.tex:535-569`)**:
any Type 1-monomial `w` relative to `supportFinset gbar` without variables of degree `1` and of
length `≥ lambdaBound (supportCard gbar)` admits a Type 2-monomial witness `(a, p₁, p₂)` inside
the prefix of length `lambdaBound (supportCard gbar)` with `2 ≤ p₁`. -/
theorem exists_typeTwo_witness_le_lambda {X G : Type*} [DecidableEq G] [Group G] {n : ℕ}
    [NeZero n] (gbar : Fin n → G) {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (supportFinset gbar : Set G) w)
    (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1)
    (hlen : lambdaBound (supportCard gbar) ≤ w.toList.length) :
    ∃ a p₁ p₂ : ℕ, 0 < a ∧ 2 ≤ p₁ ∧ p₁ + a < p₂ ∧ p₂ + a ≤ lambdaBound (supportCard gbar) ∧
      FreeMonoid.gradedWordDeg G (wordSlice w p₁ (p₁ + a)) = 1 ∧
      FreeMonoid.gradedWordDeg G (wordSlice w (p₁ + a + 1) (p₂ - 1)) = 1 ∧
      FreeMonoid.gradedWordDeg G (wordSlice w p₂ (p₂ + a)) = 1 ∧
      wordDegTuple (wordSlice w p₁ (p₁ + a)) = wordDegTuple (wordSlice w p₂ (p₂ + a)) := by
  let S := supportFinset gbar
  let s := supportCard gbar
  have hs_eq : s = S.card := supportCard_def gbar
  let T := boundedSeqSet (S.erase 1) s
  let aBlocks := (s + 1) * T.card + 1
  have hTcard : T.card = ∑ i ∈ Finset.Icc 1 s, (s - 1) ^ i := by
    rw [show T = boundedSeqSet (S.erase 1) s from rfl, card_boundedSeqSet,
      show (S.erase 1).card = s - 1 from card_erase_one_supportFinset gbar]
  have hlam : lambdaBound s = (s + 1) * aBlocks := by
    rw [lambdaBound_def, show aBlocks = (s + 1) * T.card + 1 from rfl, hTcard]
  have hblock : ∀ j : Fin aBlocks, ∃ k l : ℕ,
      2 ≤ k ∧ k < l ∧ l ≤ s + 1 ∧
        FreeMonoid.gradedWordDeg G
          (wordSlice w (j.1 * (s + 1) + k) (j.1 * (s + 1) + l)) = 1 := by
    intro j
    let mj := wordSlice w (j.1 * (s + 1) + 1) ((j.1 + 1) * (s + 1))
    have hb : (j.1 + 1) * (s + 1) ≤ w.toList.length := by
      calc
        (j.1 + 1) * (s + 1) ≤ aBlocks * (s + 1) := Nat.mul_le_mul_right _ j.2
        _ = lambdaBound s := by rw [hlam, Nat.mul_comm]
        _ ≤ w.toList.length := hlen
    have hmj_len : mj.toList.length = s + 1 := by
      rw [length_wordSlice (by omega) (by nlinarith) hb]
      have hadd : (j.1 + 1) * (s + 1) = j.1 * (s + 1) + (s + 1) := by ring
      omega
    have hmj_sub : IsSubword mj w := isSubword_wordSlice w _ _
    have hmj_t1 : IsTypeOneMonomial (S : Set G) mj := hw1.of_isSubword hmj_sub
    have hmj_no1 : ∀ p ∈ mj.toList, p.2 ≠ 1 := by
      intro p hp
      rcases isSubword_iff_isInfix.mp hmj_sub with ⟨l₁, l₂, hl⟩
      have hpw : p ∈ w.toList := by
        rw [← hl, List.mem_append, List.mem_append]
        exact Or.inl (Or.inr hp)
      exact hno1 p hpw
    obtain ⟨k, l, hk, hkl, hl, hdeg⟩ :=
      exists_wordSlice_deg_one_le_card hmj_t1 hmj_no1 (by rw [hmj_len, ← hs_eq]; omega)
    have hl' : l ≤ s + 1 := by omega
    have hbound : j.1 * (s + 1) + 1 - 1 + l ≤ (j.1 + 1) * (s + 1) := by
      rw [Nat.add_sub_cancel]
      calc
        j.1 * (s + 1) + l ≤ j.1 * (s + 1) + (s + 1) := Nat.add_le_add_left hl' _
        _ = (j.1 + 1) * (s + 1) := by ring
    have hws : wordSlice mj k l = wordSlice w (j.1 * (s + 1) + k) (j.1 * (s + 1) + l) := by
      have h1 := wordSlice_wordSlice w (k := j.1 * (s + 1) + 1) (l := (j.1 + 1) * (s + 1))
        (k' := k) (l' := l) (by omega) (by omega) (by omega) hbound
      have hadd1 : j.1 * (s + 1) + 1 - 1 + k = j.1 * (s + 1) + k := by omega
      have hadd2 : j.1 * (s + 1) + 1 - 1 + l = j.1 * (s + 1) + l := by omega
      rwa [hadd1, hadd2] at h1
    rw [hws] at hdeg
    exact ⟨k, l, hk, hkl, hl', hdeg⟩
  choose kfn lfn hkfn hklfn hlfn hdegfn using hblock
  let uStart : Fin aBlocks → ℕ := fun j ↦ j.1 * (s + 1) + kfn j
  let uEnd : Fin aBlocks → ℕ := fun j ↦ j.1 * (s + 1) + lfn j
  let uWord : Fin aBlocks → FreeMonoid (X × G) := fun j ↦ wordSlice w (uStart j) (uEnd j)
  have hu_mem : ∀ j : Fin aBlocks, wordDegTuple (uWord j) ∈ T := by
    intro j
    rw [mem_boundedSeqSet_iff]
    have hEnd_le : uEnd j ≤ w.toList.length := by
      calc
        uEnd j ≤ (j.1 + 1) * (s + 1) := by
          dsimp [uEnd]
          calc
            j.1 * (s + 1) + lfn j ≤ j.1 * (s + 1) + (s + 1) := Nat.add_le_add_left (hlfn j) _
            _ = (j.1 + 1) * (s + 1) := by ring
        _ ≤ aBlocks * (s + 1) := Nat.mul_le_mul_right _ j.2
        _ = lambdaBound s := by rw [hlam, Nat.mul_comm]
        _ ≤ w.toList.length := hlen
    have hu_len : (wordDegTuple (uWord j)).length = lfn j + 1 - kfn j := by
      have hk_le : uStart j ≤ uEnd j + 1 := by dsimp [uStart, uEnd]; have := hklfn j; omega
      have hk1 : 1 ≤ uStart j := by dsimp [uStart]; have := hkfn j; omega
      rw [length_wordDegTuple, length_wordSlice hk1 hk_le hEnd_le]
      dsimp [uStart, uEnd]
      omega
    refine ⟨by have := hklfn j; omega, by have := hkfn j; have := hlfn j; omega, fun g hg ↦ ?_⟩
    rw [wordDegTuple_def, List.mem_map] at hg
    rcases hg with ⟨p, hp, rfl⟩
    have hpw : p ∈ w.toList := by
      rcases isSubword_iff_isInfix.mp (isSubword_wordSlice w (uStart j) (uEnd j)) with
        ⟨l₁, l₂, hl⟩
      rw [← hl, List.mem_append, List.mem_append]
      exact Or.inl (Or.inr hp)
    refine Finset.mem_erase.mpr ⟨hno1 p hpw, ?_⟩
    exact Finset.mem_coe.mp (mem_of_mem_toList_of_isTypeOneMonomial hw1 hpw)
  let fT : Fin aBlocks → T := fun j ↦ ⟨wordDegTuple (uWord j), hu_mem j⟩
  have hcard_fT : (s + 1) * Fintype.card T + 1 ≤ Fintype.card (Fin aBlocks) := by
    rw [Fintype.card_coe, Fintype.card_fin]
  obtain ⟨t₀, ht₀⟩ := exists_card_fiber_ge_of_card_le s fT hcard_fT
  let J : Finset (Fin aBlocks) := Finset.univ.filter fun j ↦ fT j = t₀
  have hJ_card : s + 2 ≤ J.card := ht₀
  have hpref_mem : ∀ j : Fin aBlocks,
      FreeMonoid.gradedWordDeg G (wordSlice w 1 (uStart j - 1)) ∈ S := by
    intro j
    have hk_pos : 2 ≤ uStart j := by dsimp [uStart]; have := hkfn j; omega
    have hEnd_le : uStart j - 1 ≤ w.toList.length := by
      calc
        uStart j - 1 ≤ uEnd j := by dsimp [uStart, uEnd]; have := hklfn j; omega
        _ ≤ (j.1 + 1) * (s + 1) := by
          dsimp [uEnd]
          calc
            j.1 * (s + 1) + lfn j ≤ j.1 * (s + 1) + (s + 1) := Nat.add_le_add_left (hlfn j) _
            _ = (j.1 + 1) * (s + 1) := by ring
        _ ≤ aBlocks * (s + 1) := Nat.mul_le_mul_right _ j.2
        _ = lambdaBound s := by rw [hlam, Nat.mul_comm]
        _ ≤ w.toList.length := hlen
    have hne : wordSlice w 1 (uStart j - 1) ≠ 1 :=
      wordSlice_ne_one le_rfl (by omega) hEnd_le
    rw [isTypeOneMonomial_iff] at hw1
    exact Finset.mem_coe.mp (hw1 _ (isSubword_wordSlice w 1 (uStart j - 1)) hne)
  let β : J → S := fun j ↦ ⟨FreeMonoid.gradedWordDeg G (wordSlice w 1 (uStart j.1 - 1)),
    hpref_mem j.1⟩
  have hcard_β : Fintype.card S < Fintype.card J := by
    rw [Fintype.card_coe, Fintype.card_coe, ← hs_eq]
    omega
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hne_j, hβ⟩ := Fintype.exists_ne_map_eq_of_card_lt β hcard_β
  wlog hlt_j : j₁ < j₂ generalizing j₁ j₂
  · have hne_j' : j₁ ≠ j₂ := fun heq ↦ hne_j (Subtype.ext heq)
    have hgt_j : j₂ < j₁ := lt_of_le_of_ne (not_lt.mp hlt_j) hne_j'.symm
    exact this j₂ hj₂ j₁ hj₁ (Ne.symm hne_j) hβ.symm hgt_j
  have htup : wordDegTuple (uWord j₁) = wordDegTuple (uWord j₂) := by
    have h1 : fT j₁ = t₀ := (Finset.mem_filter.mp hj₁).2
    have h2 : fT j₂ = t₀ := (Finset.mem_filter.mp hj₂).2
    exact congrArg Subtype.val (h1.trans h2.symm)
  have hlen_u : (uWord j₁).toList.length = (uWord j₂).toList.length := by
    have := congrArg List.length htup
    simpa [length_wordDegTuple] using this
  have hEnd₁ : uEnd j₁ ≤ w.toList.length := by
    calc
      uEnd j₁ ≤ (j₁.1 + 1) * (s + 1) := by
        dsimp [uEnd]
        calc
          j₁.1 * (s + 1) + lfn j₁ ≤ j₁.1 * (s + 1) + (s + 1) := Nat.add_le_add_left (hlfn j₁) _
          _ = (j₁.1 + 1) * (s + 1) := by ring
      _ ≤ aBlocks * (s + 1) := Nat.mul_le_mul_right _ j₁.2
      _ = lambdaBound s := by rw [hlam, Nat.mul_comm]
      _ ≤ w.toList.length := hlen
  have hEnd₂ : uEnd j₂ ≤ lambdaBound s := by
    calc
      uEnd j₂ ≤ (j₂.1 + 1) * (s + 1) := by
        dsimp [uEnd]
        calc
          j₂.1 * (s + 1) + lfn j₂ ≤ j₂.1 * (s + 1) + (s + 1) := Nat.add_le_add_left (hlfn j₂) _
          _ = (j₂.1 + 1) * (s + 1) := by ring
      _ ≤ aBlocks * (s + 1) := Nat.mul_le_mul_right _ j₂.2
      _ = lambdaBound s := by rw [hlam, Nat.mul_comm]
  have hEnd₂_w : uEnd j₂ ≤ w.toList.length := hEnd₂.trans hlen
  have hlen₁ : (uWord j₁).toList.length = uEnd j₁ + 1 - uStart j₁ :=
    length_wordSlice (by dsimp [uStart]; have := hkfn j₁; omega)
      (by dsimp [uStart, uEnd]; have := hklfn j₁; omega) hEnd₁
  have hlen₂ : (uWord j₂).toList.length = uEnd j₂ + 1 - uStart j₂ :=
    length_wordSlice (by dsimp [uStart]; have := hkfn j₂; omega)
      (by dsimp [uStart, uEnd]; have := hklfn j₂; omega) hEnd₂_w
  let a := uEnd j₁ - uStart j₁
  let p₁ := uStart j₁
  let p₂ := uStart j₂
  have ha_pos : 0 < a := by dsimp [a, uStart, uEnd]; have := hklfn j₁; omega
  have hp₁_ge : 2 ≤ p₁ := by dsimp [p₁, uStart]; have := hkfn j₁; omega
  have he₁ : p₁ + a = uEnd j₁ := by dsimp [p₁, a, uStart, uEnd]; have := hklfn j₁; omega
  have he₂ : p₂ + a = uEnd j₂ := by
    have hdiff : uEnd j₁ + 1 - uStart j₁ = uEnd j₂ + 1 - uStart j₂ :=
      hlen₁.symm.trans (hlen_u.trans hlen₂)
    have hs1 : uStart j₁ < uEnd j₁ := by
      dsimp [uStart, uEnd]
      exact Nat.add_lt_add_left (hklfn j₁) _
    have hs2 : uStart j₂ < uEnd j₂ := by
      dsimp [uStart, uEnd]
      exact Nat.add_lt_add_left (hklfn j₂) _
    dsimp [p₂, a, uStart, uEnd] at *
    omega
  have hp₁_lt_p₂ : p₁ + a < p₂ := by
    have hle1 : uEnd j₁ ≤ (j₁.1 + 1) * (s + 1) := by
      dsimp [uEnd]
      calc
        j₁.1 * (s + 1) + lfn j₁ ≤ j₁.1 * (s + 1) + (s + 1) := Nat.add_le_add_left (hlfn j₁) _
        _ = (j₁.1 + 1) * (s + 1) := by ring
    have hle2 : (j₁.1 + 1) * (s + 1) ≤ j₂.1 * (s + 1) :=
      Nat.mul_le_mul_right _ (Fin.lt_def.mp hlt_j)
    have hle3 : j₂.1 * (s + 1) < p₂ := by dsimp [p₂, uStart]; have := hkfn j₂; omega
    omega
  have hdegB : FreeMonoid.gradedWordDeg G (wordSlice w p₁ (p₁ + a)) = 1 := by
    rw [he₁]; exact hdegfn j₁
  have hdegD : FreeMonoid.gradedWordDeg G (wordSlice w p₂ (p₂ + a)) = 1 := by
    rw [he₂]; exact hdegfn j₂
  have hdegC : FreeMonoid.gradedWordDeg G (wordSlice w (p₁ + a + 1) (p₂ - 1)) = 1 := by
    refine gradedWordDeg_wordSlice_eq_one_of_prefix_eq w (by omega) ?_
    have hmul1 : wordSlice w 1 (p₁ - 1) * wordSlice w (p₁ - 1 + 1) (p₁ + a) =
        wordSlice w 1 (p₁ + a) :=
      wordSlice_mul_wordSlice w le_rfl (by omega) (by omega)
    rw [show p₁ - 1 + 1 = p₁ by omega] at hmul1
    have hdeg1 : FreeMonoid.gradedWordDeg G (wordSlice w 1 (p₁ + a)) =
        FreeMonoid.gradedWordDeg G (wordSlice w 1 (p₁ - 1)) := by
      rw [← hmul1, map_mul, hdegB, mul_one]
    exact hdeg1.trans (congrArg Subtype.val hβ)
  refine ⟨a, p₁, p₂, ha_pos, hp₁_ge, hp₁_lt_p₂, ?_, hdegB, hdegC, hdegD, ?_⟩
  · rwa [he₂]
  · simpa [uWord, p₁, p₂, he₁, he₂] using htup

/-- **Lemma 5.8 (`\label{felipe9.42}`, `main.tex:535-539`)**:
any multilinear Type 1-monomial relative to `supportFinset gbar` without variables of $G$-degree
`1` whose length is `≥ lambdaBound (supportCard gbar)` is a Type 2-monomial. -/
theorem isTypeTwoMonomial_of_length_ge_lambda {X G : Type*} [DecidableEq G] [Group G] {n : ℕ}
    [NeZero n] (gbar : Fin n → G) {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (supportFinset gbar : Set G) w)
    (_hw_ml : IsMultilinearWord w) (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1)
    (hlen : lambdaBound (supportCard gbar) ≤ w.toList.length) :
    IsTypeTwoMonomial w := by
  obtain ⟨a, p₁, p₂, ha, hp₁, hp₁₂, hp₂, hB, hC, hD, htup⟩ :=
    exists_typeTwo_witness_le_lambda gbar hw1 hno1 hlen
  exact ⟨a, p₁, p₂, ha, by omega, hp₁₂, hp₂.trans hlen, hB, hC, hD, htup⟩

/-- **Lemma 5.8 (`\label{felipe9.42}`, `main.tex:535-539`)** for `R`:
any multilinear Type 1-monomial for `genericMatrixGrading K X gbar` without variables of
$G$-degree `1` and of length `≥ lambdaBound (supportCard gbar)` is a Type 2-monomial. -/
theorem isTypeTwoMonomial_of_length_ge_lambda_generic {K X G : Type*} [CommRing K] [Nontrivial K]
    [DecidableEq G] [Group G] {n : ℕ} [NeZero n] (gbar : Fin n → G) {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hw_ml : IsMultilinearWord w) (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1)
    (hlen : lambdaBound (supportCard gbar) ≤ w.toList.length) :
    IsTypeTwoMonomial w := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exfalso
    have hlam_pos : 0 < lambdaBound (supportCard gbar) := by
      rw [lambdaBound_def]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hpos : 0 < w.toList.length := lt_of_lt_of_le hlam_pos hlen
    cases h : w.toList with
    | nil => simp [h] at hpos
    | cons p _ => exact IsEmpty.elim hX p.1
  · rw [← supportFinset_coe_eq_generic (K := K) (X := X) gbar] at hw1
    exact isTypeTwoMonomial_of_length_ge_lambda gbar hw1 hw_ml hno1 hlen

end Lemma56And57

/-! ### 4. Definition 5.9 (`idealU`) and Lemmas 5.10–5.11 (`\label{felipe9.45}`, `9.55`) -/

section IdealUAndReduction

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

variable (K X) in
/-- Generator set `(4)` (`main.tex:585-586`): the multilinear Type 1-monomial identities of $R$
whose ordinary degrees are `≤ lambdaBound (supportCard gbar)`. -/
def boundedMultilinearTypeOneSet (gbar : Fin n → G) : Set (FreeAlgebra K (X × G)) :=
  {f | ∃ w : FreeMonoid (X × G),
    IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w ∧
    IsMultilinearWord w ∧ w ≠ 1 ∧ w.toList.length ≤ lambdaBound (supportCard gbar) ∧
    wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ∧
    f = wordToPoly K w}

/-- Definitional characterization of `boundedMultilinearTypeOneSet`. -/
theorem boundedMultilinearTypeOneSet_def (gbar : Fin n → G) :
    boundedMultilinearTypeOneSet K X gbar =
      {f | ∃ w : FreeMonoid (X × G),
        IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w ∧
        IsMultilinearWord w ∧ w ≠ 1 ∧ w.toList.length ≤ lambdaBound (supportCard gbar) ∧
        wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ∧
        f = wordToPoly K w} := by rfl

/-- Membership characterization for `boundedMultilinearTypeOneSet`. -/
@[simp]
theorem mem_boundedMultilinearTypeOneSet_iff {gbar : Fin n → G} {f : FreeAlgebra K (X × G)} :
    f ∈ boundedMultilinearTypeOneSet K X gbar ↔
      ∃ w : FreeMonoid (X × G),
        IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w ∧
        IsMultilinearWord w ∧ w ≠ 1 ∧ w.toList.length ≤ lambdaBound (supportCard gbar) ∧
        wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ∧
        f = wordToPoly K w := by rfl

variable (K X) in
/-- **Definition 5.9 (`main.tex:571-588`)**: The $T_G$-ideal $U$ generated by `(1)`, `(2)`, `(3)`,
and `(4)`. -/
def idealU (gbar : Fin n → G) : TwoSidedIdeal (FreeAlgebra K (X × G)) :=
  gradedTIdealSpan K
    (commNeutralGenSet K X G ∪ commTripleGenSet K X G ∪
      zeroComponentGenSet K X (elementaryGrading K K gbar) ∪
      boundedMultilinearTypeOneSet K X gbar)

/-- Definitional characterization of `idealU`. -/
theorem idealU_def (gbar : Fin n → G) :
    idealU K X gbar =
      gradedTIdealSpan K
        (commNeutralGenSet K X G ∪ commTripleGenSet K X G ∪
          zeroComponentGenSet K X (elementaryGrading K K gbar) ∪
          boundedMultilinearTypeOneSet K X gbar) := by rfl

/-- `idealU` is a $T_G$-ideal. -/
theorem isGradedTIdeal_idealU (gbar : Fin n → G) :
    FreeAlgebra.IsGradedTIdeal (idealU K X gbar) :=
  isGradedTIdeal_gradedTIdealSpan _

/-- `idealJ K X gbar ≤ idealU K X gbar`. -/
theorem idealJ_le_idealU (gbar : Fin n → G) :
    idealJ K X gbar ≤ idealU K X gbar := by
  rw [idealJ_def, idealU_def]
  exact gradedTIdealSpan_mono Set.subset_union_left

/-- `gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) ≤ idealU K X gbar`. -/
theorem gradedTIdealSpan_typeOne_le_idealU (gbar : Fin n → G) :
    gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) ≤ idealU K X gbar := by
  rw [idealU_def]
  exact gradedTIdealSpan_mono Set.subset_union_right

/-- `idealU K X gbar ≤ gradedTIdeal K X (genericMatrixGrading K X gbar)` for injective `gbar`. -/
theorem idealU_le_gradedTIdeal_generic {gbar : Fin n → G} (hg : Function.Injective gbar) :
    idealU K X gbar ≤ gradedTIdeal K X (genericMatrixGrading K X gbar) := by
  rw [idealU_def, gradedTIdealSpan_le_iff isGradedTIdeal_gradedTIdeal]
  refine Set.union_subset ?_ ?_
  · have hJ := idealJ_le_gradedTIdeal_generic (K := K) (X := X) hg
    rw [idealJ_def, gradedTIdealSpan_le_iff isGradedTIdeal_gradedTIdeal] at hJ
    exact hJ
  · rintro _ ⟨w, _, _, _, _, hmem, rfl⟩
    exact hmem

/-- `idealU K X gbar ≤ gradedTIdeal K X (elementaryGrading K K gbar)` for injective `gbar`. -/
theorem idealU_le_gradedTIdeal_matrix {gbar : Fin n → G} (hg : Function.Injective gbar) :
    idealU K X gbar ≤ gradedTIdeal K X (elementaryGrading K K gbar) :=
  (idealU_le_gradedTIdeal_generic hg).trans (gradedTIdeal_generic_le_matrix hg)

/-- Under `[NeZero n]` and `[Nontrivial K]`, the empty word `1` does not belong to `T_G(R)`. -/
theorem ne_one_of_wordToPoly_mem_gradedTIdeal_generic [NeZero n] [Nontrivial K]
    {gbar : Fin n → G} {w : FreeMonoid (X × G)}
    (hw : wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    w ≠ 1 := by
  rintro rfl
  rw [wordToPoly_one, mem_gradedTIdeal_iff, satisfiesGradedPoly_iff] at hw
  have h1 := hw (genericValuation K X gbar) (isGradedValuation_genericValuation gbar)
  rw [map_one] at h1
  have h00 : (1 : Omega K X G n) = 0 := by
    have := congr_fun (congr_fun (congrArg Subtype.val h1) 0) 0
    simp at this
  exact one_ne_zero h00

omit [DecidableEq G] in
private lemma gradedWordDeg_ofList_eq_one_of_forall {L : List (X × G)}
    (h : ∀ q ∈ L, q.2 = 1) :
    FreeMonoid.gradedWordDeg G (FreeMonoid.ofList L) = 1 := by
  rw [FreeMonoid.gradedWordDeg_ofList]
  induction L with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, h r List.mem_cons_self, one_mul]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

private lemma exists_gradedSubst_from_deleteNeutral_list (L : List (X × G))
    (hnd : L.Nodup) (hne : L.filter (fun p ↦ decide (p.2 ≠ 1)) ≠ []) :
    ∃ v : X × G → FreeAlgebra K (X × G),
      GradedAlgebra.IsGradedValuation (FreeAlgebra.gradedGrading K X G) v ∧
      (∀ p : X × G, p ∉ L → v p = FreeAlgebra.ι K p) ∧
      FreeAlgebra.lift K v
          (wordToPoly K (FreeMonoid.ofList (L.filter (fun p ↦ decide (p.2 ≠ 1))))) =
        wordToPoly K (FreeMonoid.ofList L) := by
  classical
  induction L with
  | nil => simp at hne
  | cons p L' ih =>
    have hnd' : L'.Nodup := (List.nodup_cons.mp hnd).2
    have hp_not : p ∉ L' := (List.nodup_cons.mp hnd).1
    by_cases hp1 : p.2 = 1
    · have hfilt : (p :: L').filter (fun q : X × G ↦ decide (q.2 ≠ 1)) =
          L'.filter (fun q : X × G ↦ decide (q.2 ≠ 1)) := by
        simp [hp1]
      rw [hfilt] at hne ⊢
      obtain ⟨v', hv', hv'_fix, hv'_eq⟩ := ih hnd' hne
      obtain ⟨q₀, rest, hq₀⟩ := List.exists_cons_of_ne_nil hne
      let v : X × G → FreeAlgebra K (X × G) := fun q ↦
        if q = q₀ then FreeAlgebra.ι K p * v' q₀ else v' q
      have hv : GradedAlgebra.IsGradedValuation (FreeAlgebra.gradedGrading K X G) v := by
        intro x g
        dsimp [v]
        split_ifs with heq
        · have hp_eq : p = (p.1, (1 : G)) := Prod.ext rfl hp1
          have hdeg1 : FreeAlgebra.ι K p ∈ FreeAlgebra.gradedGrading K X G 0 := by
            rw [hp_eq]
            simpa using FreeAlgebra.ι_mem_gradedGrading (R := K) (G := G) p.1 (1 : G)
          have hdeg2 : v' q₀ ∈ FreeAlgebra.gradedGrading K X G (Additive.ofMul g) := by
            have hq₀_eq : q₀ = (x, g) := heq.symm
            rw [hq₀_eq]
            exact hv' x g
          simpa only [zero_add] using SetLike.GradedMul.mul_mem hdeg1 hdeg2
        · exact hv' x g
      have hv_fix : ∀ q, q ∉ p :: L' → v q = FreeAlgebra.ι K q := by
        intro q hq
        have hqL' : q ∉ L' := fun h ↦ hq (List.mem_cons_of_mem _ h)
        have hq₀ : q ≠ q₀ := by
          rintro rfl
          have hmem : q ∈ L'.filter (fun r : X × G ↦ decide (r.2 ≠ 1)) := by
            rw [hq₀]; exact List.mem_cons_self
          exact hqL' (List.mem_of_mem_filter hmem)
        dsimp [v]
        rw [ite_eq_right hq₀]
        exact hv'_fix q hqL'
      have hnd_filt : (L'.filter (fun q : X × G ↦ decide (q.2 ≠ 1))).Nodup := hnd'.filter _
      rw [hq₀] at hnd_filt
      have hq₀_not_rest : q₀ ∉ rest := (List.nodup_cons.mp hnd_filt).1
      have hrest_eq : (rest.map v).prod = (rest.map v').prod := by
        congr 1
        refine List.map_congr_left fun r hr ↦ ?_
        have hr_ne : r ≠ q₀ := fun h ↦ hq₀_not_rest (h ▸ hr)
        dsimp [v]
        exact ite_eq_right hr_ne
      refine ⟨v, hv, hv_fix, ?_⟩
      rw [hq₀, lift_wordToPoly, FreeMonoid.toList_ofList, List.map_cons, List.prod_cons]
      have hvq₀ : v q₀ = FreeAlgebra.ι K p * v' q₀ := by simp [v]
      rw [hvq₀, hrest_eq, mul_assoc]
      have hL' : v' q₀ * (rest.map v').prod = wordToPoly K (FreeMonoid.ofList L') := by
        have hv'_word := hv'_eq
        rw [hq₀, lift_wordToPoly, FreeMonoid.toList_ofList, List.map_cons,
          List.prod_cons] at hv'_word
        exact hv'_word
      rw [hL', FreeMonoid.ofList_cons, wordToPoly_mul, wordToPoly_of]
    · have hfilt : (p :: L').filter (fun q : X × G ↦ decide (q.2 ≠ 1)) =
          p :: L'.filter (fun q : X × G ↦ decide (q.2 ≠ 1)) := by
        simp [hp1]
      rw [hfilt]
      by_cases hL' : L'.filter (fun q : X × G ↦ decide (q.2 ≠ 1)) = []
      · rw [hL']
        have hL'_deg1 : FreeMonoid.gradedWordDeg G (FreeMonoid.ofList L') = 1 := by
          refine gradedWordDeg_ofList_eq_one_of_forall fun q hq ↦ ?_
          by_contra hq1
          have := List.filter_eq_nil_iff.mp hL' q hq
          simp [hq1] at this
        let v : X × G → FreeAlgebra K (X × G) := fun q ↦
          if q = p then FreeAlgebra.ι K p * wordToPoly K (FreeMonoid.ofList L')
          else FreeAlgebra.ι K q
        have hv : GradedAlgebra.IsGradedValuation (FreeAlgebra.gradedGrading K X G) v := by
          intro x g
          dsimp [v]
          split_ifs with heq
          · have hdeg1 : FreeAlgebra.ι K p ∈
                FreeAlgebra.gradedGrading K X G (Additive.ofMul g) := by
              have hp_eq : p = (x, g) := heq.symm
              rw [hp_eq]
              exact FreeAlgebra.ι_mem_gradedGrading x g
            have hdeg2 : wordToPoly K (FreeMonoid.ofList L') ∈
                FreeAlgebra.gradedGrading K X G 0 := by
              simpa [hL'_deg1] using
                wordToPoly_mem_gradedGrading (R := K) (FreeMonoid.ofList L')
            simpa only [add_zero] using SetLike.GradedMul.mul_mem hdeg1 hdeg2
          · exact FreeAlgebra.ι_mem_gradedGrading x g
        refine ⟨v, hv, fun q hq ↦ ?_, ?_⟩
        · have hqp : q ≠ p := fun h ↦ hq (h ▸ List.mem_cons_self)
          dsimp [v]
          rw [ite_eq_right hqp]
        · rw [lift_wordToPoly, FreeMonoid.toList_ofList]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            v, ↓reduceIte]
          rw [FreeMonoid.ofList_cons, wordToPoly_mul, wordToPoly_of]
      · obtain ⟨v', hv', hv'_fix, hv'_eq⟩ := ih hnd' hL'
        refine ⟨v', hv', fun q hq ↦ hv'_fix q (fun h ↦ hq (List.mem_cons_of_mem _ h)), ?_⟩
        rw [FreeMonoid.ofList_cons, wordToPoly_mul, wordToPoly_of, map_mul,
          FreeAlgebra.lift_ι_apply, hv'_fix p hp_not, hv'_eq, FreeMonoid.ofList_cons,
          wordToPoly_mul, wordToPoly_of]

/-- For any multilinear word `w` with `deleteNeutralVars w ≠ 1`, `wordToPoly K w` belongs to any
$T_G$-ideal containing `wordToPoly K (deleteNeutralVars w)`. -/
theorem wordToPoly_mem_gradedTIdealSpan_deleteNeutralVars {w : FreeMonoid (X × G)}
    (hw_ml : IsMultilinearWord w) (hne : deleteNeutralVars w ≠ 1) :
    wordToPoly K w ∈ gradedTIdealSpan K {wordToPoly K (deleteNeutralVars w)} := by
  have hfilt_ne : w.toList.filter (fun p : X × G ↦ decide (p.2 ≠ 1)) ≠ [] := by
    intro heq
    apply hne
    apply FreeMonoid.ext
    simpa [deleteNeutralVars_def] using heq
  obtain ⟨v, hv, _, heval⟩ :=
    exists_gradedSubst_from_deleteNeutral_list (K := K) w.toList (isMultilinearWord_iff.mp hw_ml)
      hfilt_ne
  let φ := FreeAlgebra.liftGradedAlgHom (FreeAlgebra.gradedGrading K X G) v hv
  have himg := apply_mem_gradedTIdealSpan (K := K)
    (Set.mem_singleton (wordToPoly K (deleteNeutralVars w))) φ
  have hphi : φ (wordToPoly K (deleteNeutralVars w)) = wordToPoly K w := by
    change FreeAlgebra.lift K v (wordToPoly K (deleteNeutralVars w)) = wordToPoly K w
    rw [deleteNeutralVars_def]
    simpa [FreeMonoid.ofList_toList] using heval
  rwa [hphi] at himg

omit [DecidableEq G] in
private lemma isSubword_erase_deg_one {u L B R : FreeMonoid (X × G)}
    (hB : FreeMonoid.gradedWordDeg G B = 1) (hsub : IsSubword u (L * R)) (hne : u ≠ 1) :
    ∃ v : FreeMonoid (X × G), IsSubword v (L * B * R) ∧ v ≠ 1 ∧
      FreeMonoid.gradedWordDeg G v = FreeMonoid.gradedWordDeg G u := by
  rcases isSubword_iff_isInfix.mp hsub with ⟨a, b, hab⟩
  rw [FreeMonoid.toList_mul] at hab
  have hab' : a ++ (u.toList ++ b) = L.toList ++ R.toList := by
    simpa [List.append_assoc] using hab
  rcases List.append_eq_append_iff.mp hab' with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · rcases List.append_eq_append_iff.mp hm2 with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · refine ⟨u, ?_, hne, rfl⟩
      rw [isSubword_iff_isInfix]
      refine ⟨a, k ++ B.toList ++ R.toList, ?_⟩
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, hm1, hk1]
      simp [List.append_assoc]
    · refine ⟨FreeMonoid.ofList m * B * FreeMonoid.ofList k, ?_, ?_, ?_⟩
      · rw [isSubword_iff_isInfix]
        refine ⟨a, b, ?_⟩
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, hm1, hk2]
        simp [List.append_assoc]
      · intro h0
        have hlen := congrArg (List.length ∘ FreeMonoid.toList) h0
        simp only [Function.comp_apply, FreeMonoid.toList_mul,
          FreeMonoid.toList_one, List.length_append, List.length_nil] at hlen
        have hu_nil : u.toList = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hk1, List.length_append]; omega)
        exact hne (FreeMonoid.ext hu_nil)
      · rw [map_mul, map_mul, hB, mul_one, ← map_mul, ← FreeMonoid.ofList_append, ← hk1,
          FreeMonoid.ofList_toList]
  · refine ⟨u, ?_, hne, rfl⟩
    rw [isSubword_iff_isInfix]
    refine ⟨L.toList ++ B.toList ++ m, b, ?_⟩
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, hm2]
    simp [List.append_assoc]

omit [DecidableEq G] in
private lemma isTypeOneMonomial_erase_deg_one {S : Set G} {L B R : FreeMonoid (X × G)}
    (hB : FreeMonoid.gradedWordDeg G B = 1) (hw : IsTypeOneMonomial S (L * B * R)) :
    IsTypeOneMonomial S (L * R) := by
  rw [isTypeOneMonomial_iff] at hw ⊢
  intro u hu hne
  obtain ⟨v, hv_sub, hv_ne, hv_deg⟩ := isSubword_erase_deg_one hB hu hne
  rw [← hv_deg]
  exact hw v hv_sub hv_ne

private lemma nodup_erase_middle {α : Type*} {l₁ l₂ l₃ : List α}
    (h : (l₁ ++ l₂ ++ l₃).Nodup) : (l₁ ++ l₃).Nodup := by
  rw [List.nodup_append] at h ⊢
  rcases h with ⟨h12, h3, hdisj⟩
  rw [List.nodup_append] at h12
  refine ⟨h12.1, h3, fun a ha₁ ha₃ ↦ hdisj a ?_ ha₃⟩
  exact List.mem_append.mpr (Or.inl ha₁)

private lemma wordToPoly_mem_typeOne_of_no_deg_one [NeZero n] [Nontrivial K] [Nonempty X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hw_ml : IsMultilinearWord w) (hno1 : ∀ p ∈ w.toList, p.2 ≠ 1)
    (hmem : wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    wordToPoly K w ∈ gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) := by
  let P : ℕ → Prop := fun q ↦
    ∀ w : FreeMonoid (X × G), w.toList.length = q →
      IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w →
      IsMultilinearWord w → (∀ p ∈ w.toList, p.2 ≠ 1) →
      wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) →
      wordToPoly K w ∈ gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar)
  suffices hP : ∀ q : ℕ, P q from hP w.toList.length w rfl hw1 hw_ml hno1 hmem
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
  intro w hq hw1 hw_ml hno1 hmem
  have hne_w : w ≠ 1 := ne_one_of_wordToPoly_mem_gradedTIdeal_generic hmem
  by_cases hle : w.toList.length ≤ lambdaBound (supportCard gbar)
  · exact subset_gradedTIdealSpan ⟨w, hw1, hw_ml, hne_w, hle, hmem, rfl⟩
  · have hgt : lambdaBound (supportCard gbar) < w.toList.length := Nat.lt_of_not_ge hle
    have hw1_fin : IsTypeOneMonomial (supportFinset gbar : Set G) w := by
      rwa [supportFinset_coe_eq_generic (K := K) (X := X) gbar]
    obtain ⟨a, p₁, p₂, ha, hp₁, hp₁₂, hp₂, hdegB, hdegC, hdegD, htup⟩ :=
      exists_typeTwo_witness_le_lambda gbar hw1_fin hno1 hgt.le
    have hp₂_w : p₂ + a < w.toList.length := lt_of_le_of_lt hp₂ hgt
    let A := wordSlice w 1 (p₁ - 1)
    let B := wordSlice w p₁ (p₁ + a)
    let C := wordSlice w (p₁ + a + 1) (p₂ - 1)
    let D := wordSlice w p₂ (p₂ + a)
    let E := wordSlice w (p₂ + a + 1) w.toList.length
    let R_tail := wordSlice w (p₁ + a + 1) w.toList.length
    have hR_tail : R_tail = C * D * E := by
      have hCD : C * D = wordSlice w (p₁ + a + 1) (p₂ + a) := by
        have hmul : wordSlice w (p₁ + a + 1) (p₂ - 1) *
            wordSlice w (p₂ - 1 + 1) (p₂ + a) = wordSlice w (p₁ + a + 1) (p₂ + a) :=
          wordSlice_mul_wordSlice w (by omega) (by omega) (by omega)
        rwa [show p₂ - 1 + 1 = p₂ by omega] at hmul
      have hCDE : wordSlice w (p₁ + a + 1) (p₂ + a) * E = R_tail :=
        wordSlice_mul_wordSlice w (by omega) (by omega) hp₂_w.le
      rw [hCD, hCDE]
    have hw_split : w = A * B * R_tail := by
      have hAB : A * B = wordSlice w 1 (p₁ + a) := by
        have hmul : wordSlice w 1 (p₁ - 1) * wordSlice w (p₁ - 1 + 1) (p₁ + a) =
            wordSlice w 1 (p₁ + a) :=
          wordSlice_mul_wordSlice w le_rfl (by omega) (by omega)
        rwa [show p₁ - 1 + 1 = p₁ by omega] at hmul
      have hABR : wordSlice w 1 (p₁ + a) * R_tail = w :=
        (wordSlice_mul_wordSlice w le_rfl (by omega) (by omega)).trans (wordSlice_one_length w)
      rw [hAB, hABR]
    let what := A * R_tail
    have hB_len : B.toList.length = a + 1 := by
      rw [length_wordSlice (by omega) (by omega) (by omega)]
      omega
    have hwhat_len : what.toList.length < w.toList.length := by
      have h1 : w.toList.length = A.toList.length + B.toList.length + R_tail.toList.length := by
        conv_lhs => rw [hw_split, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
        simp [List.length_append, add_assoc]
      have h2 : what.toList.length = A.toList.length + R_tail.toList.length := by
        simp [what, FreeMonoid.toList_mul]
      omega
    have hwhat_ml : IsMultilinearWord what := by
      rw [isMultilinearWord_iff] at hw_ml ⊢
      rw [hw_split, FreeMonoid.toList_mul, FreeMonoid.toList_mul] at hw_ml
      exact nodup_erase_middle hw_ml
    have hwhat_no1 : ∀ p ∈ what.toList, p.2 ≠ 1 := by
      intro p hp
      have hpw : p ∈ w.toList := by
        rw [hw_split, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
        rw [FreeMonoid.toList_mul, List.mem_append] at hp
        rcases hp with hp | hp <;> simp [hp]
      exact hno1 p hpw
    have hwhat_t1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) what :=
      isTypeOneMonomial_erase_deg_one hdegB (hw_split ▸ hw1)
    have hwhat_mem : wordToPoly K what ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) := by
      rw [wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty hg]
      rw [Set.eq_empty_iff_forall_notMem]
      intro k₀ hk₀
      have hk₀' : k₀ ∈ tupleIndexSet gbar (wordDegTuple A ++ wordDegTuple R_tail) := by
        simpa [what, wordDegTuple_mul] using hk₀
      obtain ⟨hkA, hkR⟩ := (mem_tupleIndexSet_append_iff hg).mp hk₀'
      set k₁ := tupleIndexSeq gbar (wordDegTuple A) k₀ (wordDegTuple A).length
      have hkR' : k₁ ∈ tupleIndexSet gbar
          (wordDegTuple C ++ (wordDegTuple D ++ wordDegTuple E)) := by
        simpa [hR_tail, wordDegTuple_mul, List.append_assoc] using hkR
      obtain ⟨hkC, hkDE⟩ := (mem_tupleIndexSet_append_iff hg).mp hkR'
      set k₂ := tupleIndexSeq gbar (wordDegTuple C) k₁ (wordDegTuple C).length
      have hkD : k₂ ∈ tupleIndexSet gbar (wordDegTuple D) :=
        ((mem_tupleIndexSet_append_iff hg).mp hkDE).1
      have hk₂_eq : k₂ = k₁ := by
        apply hg
        rw [gbar_tupleIndexSeq_length hkC, prod_wordDegTuple, hdegC, mul_one]
      rw [hk₂_eq, ← htup] at hkD
      have hseqB : tupleIndexSeq gbar (wordDegTuple B) k₁ (wordDegTuple B).length = k₁ := by
        apply hg
        rw [gbar_tupleIndexSeq_length hkD, prod_wordDegTuple, hdegB, mul_one]
      have hkBR : k₁ ∈ tupleIndexSet gbar (wordDegTuple B ++ wordDegTuple R_tail) :=
        (mem_tupleIndexSet_append_iff hg).mpr ⟨hkD, hseqB.symm ▸ hkR⟩
      have hkw : k₀ ∈ tupleIndexSet gbar (wordDegTuple w) := by
        rw [hw_split, wordDegTuple_mul, wordDegTuple_mul, List.append_assoc]
        exact (mem_tupleIndexSet_append_iff hg).mpr ⟨hkA, hkBR⟩
      have hempty :=
        (wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty hg w).mp hmem
      rw [hempty] at hkw
      exact hkw
    have hwhat_span : wordToPoly K what ∈
        gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) :=
      ih what.toList.length (hq ▸ hwhat_len) what rfl hwhat_t1 hwhat_ml hwhat_no1 hwhat_mem
    have hA_ne : A ≠ 1 := by
      intro hA1
      have hlenA : A.toList.length = p₁ - 1 :=
        length_wordSlice le_rfl (by omega) (by omega)
      rw [hA1, FreeMonoid.toList_one, List.length_nil] at hlenA
      omega
    have hA_ne_nil : A.toList ≠ [] := fun h ↦ hA_ne (FreeMonoid.ext h)
    let p₀ := A.toList.getLast hA_ne_nil
    let A' := FreeMonoid.ofList A.toList.dropLast
    have hA_eq : A = A' * FreeMonoid.of p₀ := by
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of]
      exact (List.dropLast_append_getLast hA_ne_nil).symm
    have hp₀_not_A' : p₀ ∉ A'.toList := by
      intro hp₀
      have hw_nd : w.toList.Nodup := isMultilinearWord_iff.mp hw_ml
      rw [hw_split, hA_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        FreeMonoid.toList_of] at hw_nd
      have h_nd : (A'.toList ++ [p₀]).Nodup :=
        (List.nodup_append.mp (List.nodup_append.mp hw_nd).1).1
      exact (List.nodup_append.mp h_nd).2.2 p₀ hp₀ p₀ List.mem_cons_self rfl
    have hp₀_not_R : p₀ ∉ R_tail.toList := by
      intro hp₀
      have hw_nd : w.toList.Nodup := isMultilinearWord_iff.mp hw_ml
      rw [hw_split, hA_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        FreeMonoid.toList_of] at hw_nd
      have h_nd := List.nodup_append.mp hw_nd
      exact h_nd.2.2 p₀
        (by rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr List.mem_cons_self))
        p₀ hp₀ rfl
    have hrep_deg : FreeAlgebra.ι K p₀ * wordToPoly K B ∈
        FreeAlgebra.gradedGrading K X G (Additive.ofMul p₀.2) := by
      have h1 : FreeAlgebra.ι K p₀ ∈ FreeAlgebra.gradedGrading K X G (Additive.ofMul p₀.2) :=
        FreeAlgebra.ι_mem_gradedGrading p₀.1 p₀.2
      have h2 : wordToPoly K B ∈ FreeAlgebra.gradedGrading K X G 0 := by
        simpa [B, hdegB] using wordToPoly_mem_gradedGrading (R := K) B
      simpa only [add_zero] using SetLike.GradedMul.mul_mem h1 h2
    let φ := gradedSubstSingle (K := K) p₀.1 p₀.2 (FreeAlgebra.ι K p₀ * wordToPoly K B) hrep_deg
    have himg := (isGradedTIdeal_gradedTIdealSpan (K := K)
      (boundedMultilinearTypeOneSet K X gbar)).map_mem φ hwhat_span
    have hphi : φ (wordToPoly K what) = wordToPoly K w := by
      rw [show what = A' * FreeMonoid.of p₀ * R_tail by simp [what, hA_eq],
        wordToPoly_mul, wordToPoly_mul, wordToPoly_of, map_mul, map_mul,
        gradedSubstSingle_wordToPoly_of_notMem p₀.1 p₀.2 _ hrep_deg hp₀_not_A',
        gradedSubstSingle_wordToPoly_of_notMem p₀.1 p₀.2 _ hrep_deg hp₀_not_R,
        gradedSubstSingle_ι_self]
      rw [hw_split, hA_eq, wordToPoly_mul, wordToPoly_mul, wordToPoly_mul, wordToPoly_of]
      simp only [mul_assoc]
    rwa [hphi] at himg

/-- **Lemma 5.10 (`\label{felipe9.45}`, `main.tex:594-639`)**:
every multilinear Type 1-monomial identity of $R$ (in particular of length `> λ`) follows from
the bounded multilinear Type 1-monomial identities `(4)`. -/
theorem wordToPoly_mem_gradedTIdealSpan_typeOne_of_multilinear [NeZero n] [Nontrivial K]
    [Nonempty X] {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hw_ml : IsMultilinearWord w)
    (_hlen : lambdaBound (supportCard gbar) < w.toList.length)
    (hmem : wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    wordToPoly K w ∈ gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) := by
  let wbar := deleteNeutralVars w
  have hwbar_t1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) wbar :=
    hw1.deleteNeutralVars
  have hwbar_ml : IsMultilinearWord wbar := hw_ml.deleteNeutralVars
  have hwbar_no1 : ∀ p ∈ wbar.toList, p.2 ≠ 1 :=
    fun p hp ↦ snd_ne_one_of_mem_deleteNeutralVars hp
  have hwbar_mem : wordToPoly K wbar ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) :=
    (wordToPoly_mem_gradedTIdeal_iff_deleteNeutralVars hg w).mp hmem
  have hwbar_ne : wbar ≠ 1 := ne_one_of_wordToPoly_mem_gradedTIdeal_generic hwbar_mem
  have hwbar_span : wordToPoly K wbar ∈
      gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) :=
    wordToPoly_mem_typeOne_of_no_deg_one hg hwbar_t1 hwbar_ml hwbar_no1 hwbar_mem
  have hsub_w := wordToPoly_mem_gradedTIdealSpan_deleteNeutralVars (K := K) hw_ml hwbar_ne
  have hle : gradedTIdealSpan K {wordToPoly K wbar} ≤
      gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) :=
    (gradedTIdealSpan_le_iff (isGradedTIdeal_gradedTIdealSpan _)).mpr
      (Set.singleton_subset_iff.mpr hwbar_span)
  exact hle hsub_w

/-- Unconditional form of Lemma 5.10 (covering both `≤ λ` and `> λ`):
every multilinear Type 1-monomial identity of $R$ belongs to `gradedTIdealSpan K (4)`. -/
theorem wordToPoly_mem_gradedTIdealSpan_typeOne_of_multilinear' [NeZero n] [Nontrivial K]
    [Nonempty X] {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hw_ml : IsMultilinearWord w)
    (hmem : wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    wordToPoly K w ∈ gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) := by
  by_cases hle : w.toList.length ≤ lambdaBound (supportCard gbar)
  · exact subset_gradedTIdealSpan
      ⟨w, hw1, hw_ml, ne_one_of_wordToPoly_mem_gradedTIdeal_generic hmem, hle, hmem, rfl⟩
  · exact wordToPoly_mem_gradedTIdealSpan_typeOne_of_multilinear hg hw1 hw_ml (by omega) hmem

omit [DecidableEq G] in
/-- `IsTypeOneMonomial` depends only on the degree tuple `wordDegTuple`. -/
theorem isTypeOneMonomial_of_wordDegTuple_eq {S : Set G} {u v : FreeMonoid (X × G)}
    (hdeg : wordDegTuple u = wordDegTuple v) (hu : IsTypeOneMonomial S u) :
    IsTypeOneMonomial S v := by
  rw [isTypeOneMonomial_iff] at hu ⊢
  intro s hs hne
  obtain ⟨k, l, hk, hkl, hl, rfl⟩ := exists_wordSlice_of_isSubword hs hne
  have hlen : u.toList.length = v.toList.length := by
    have := congrArg List.length hdeg
    simpa [length_wordDegTuple] using this
  have hdeg_slice : FreeMonoid.gradedWordDeg G (wordSlice v k l) =
      FreeMonoid.gradedWordDeg G (wordSlice u k l) := by
    rw [← prod_wordDegTuple, ← prod_wordDegTuple, wordDegTuple_wordSlice,
      wordDegTuple_wordSlice, hdeg]
  rw [hdeg_slice]
  exact hu (wordSlice u k l) (isSubword_wordSlice u k l)
    (wordSlice_ne_one hk hkl (hlen ▸ hl))

/-- **Lemma 5.11 (`\label{felipe9.55}`, `main.tex:641-647`)**:
every Type 1-monomial identity of $R$ follows from `(4)`. -/
theorem wordToPoly_mem_gradedTIdealSpan_typeOne [NeZero n] [Nontrivial K] [Infinite X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hmem : wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    wordToPoly K w ∈ gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) := by
  classical
  let e : ℕ → X := Infinite.natEmbedding X
  let r := w.toList.length
  let mapIdx : Fin r → X × G := fun i ↦ (e i.1, w.toList[i.1].2)
  have hmapIdx_inj : Function.Injective mapIdx := fun i j hij ↦
    Fin.ext ((Infinite.natEmbedding X).injective (congrArg Prod.fst hij))
  let w_ml := FreeMonoid.ofList ((List.finRange r).map mapIdx)
  have hdeg_eq : wordDegTuple w_ml = wordDegTuple w := by
    rw [wordDegTuple_ofList, wordDegTuple_def, List.map_map]
    apply List.ext_getElem
    · simp [r]
    · intro i hi1 hi2
      simp [r, mapIdx]
  have hw_ml_t1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w_ml :=
    isTypeOneMonomial_of_wordDegTuple_eq hdeg_eq.symm hw1
  have hw_ml_nodup : IsMultilinearWord w_ml := by
    rw [isMultilinearWord_iff, FreeMonoid.toList_ofList]
    exact (List.nodup_finRange r).map hmapIdx_inj
  have hw_ml_mem : wordToPoly K w_ml ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) :=
    (wordToPoly_mem_gradedTIdeal_iff_of_wordDegTuple_eq hg hdeg_eq).mpr hmem
  have hw_ml_span : wordToPoly K w_ml ∈
      gradedTIdealSpan K (boundedMultilinearTypeOneSet K X gbar) :=
    wordToPoly_mem_gradedTIdealSpan_typeOne_of_multilinear' hg hw_ml_t1 hw_ml_nodup hw_ml_mem
  let v : X × G → FreeAlgebra K (X × G) := fun p ↦
    if h : ∃ i : Fin r, mapIdx i = p then FreeAlgebra.ι K (w.toList[h.choose.1])
    else FreeAlgebra.ι K p
  have hv : GradedAlgebra.IsGradedValuation (FreeAlgebra.gradedGrading K X G) v := by
    intro x g
    dsimp [v]
    split_ifs with hex
    · have hdeg : (w.toList[hex.choose.1]).2 = g := by
        have := congrArg Prod.snd hex.choose_spec
        simpa [mapIdx] using this
      convert FreeAlgebra.ι_mem_gradedGrading (R := K) (G := G)
        (w.toList[hex.choose.1]).1 (w.toList[hex.choose.1]).2
      exact hdeg.symm
    · exact FreeAlgebra.ι_mem_gradedGrading x g
  let φ := FreeAlgebra.liftGradedAlgHom (FreeAlgebra.gradedGrading K X G) v hv
  have himg := (isGradedTIdeal_gradedTIdealSpan (K := K)
    (boundedMultilinearTypeOneSet K X gbar)).map_mem φ hw_ml_span
  have hphi : φ (wordToPoly K w_ml) = wordToPoly K w := by
    change FreeAlgebra.lift K v (wordToPoly K w_ml) = wordToPoly K w
    rw [show w_ml = FreeMonoid.ofList ((List.finRange r).map mapIdx) from rfl,
      lift_wordToPoly, FreeMonoid.toList_ofList, List.map_map]
    have hlist : (List.finRange r).map (v ∘ mapIdx) =
        w.toList.map (FreeAlgebra.ι K) := by
      apply List.ext_getElem
      · simp [r]
      · intro i hi1 hi2
        have hi_lt : i < r := by simpa [r] using hi2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.cast_mk]
        have hex : ∃ j : Fin r, mapIdx j = mapIdx ⟨i, hi_lt⟩ := ⟨⟨i, hi_lt⟩, rfl⟩
        have hc : hex.choose = ⟨i, hi_lt⟩ := hmapIdx_inj hex.choose_spec
        dsimp [v]
        rw [dite_eq_left hex]
        exact congrArg (fun j : Fin r ↦ FreeAlgebra.ι K w.toList[j.1]) hc
    rw [hlist, ← wordToPoly_def]
  rwa [hphi] at himg

/-- Corollary of Lemma 5.11: every Type 1-monomial identity of $R$ belongs to
`idealU K X gbar`. -/
theorem wordToPoly_mem_idealU_of_isTypeOneMonomial [NeZero n] [Nontrivial K] [Infinite X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)}
    (hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w)
    (hmem : wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    wordToPoly K w ∈ idealU K X gbar :=
  gradedTIdealSpan_typeOne_le_idealU gbar
    (wordToPoly_mem_gradedTIdealSpan_typeOne hg hw1 hmem)

end IdealUAndReduction

end Papers.arxiv_1403_4201
