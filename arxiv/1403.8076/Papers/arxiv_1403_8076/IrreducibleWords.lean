module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Qiu and Yuqun Chen,
   "Gröbner-Shirshov basis for the finitely presented algebras defined by permutation
   relations of symmetric type", arXiv:1403.8076 (v1), https://arxiv.org/abs/1403.8076.
   Original paper copyright (c) 2014 Jianjun Qiu, Yuqun Chen, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1403_8076.Defs

import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Irreducible Words of $\widetilde{S}$ and Word-Invariant Linear Independence

This module characterizes the set of $\widetilde{S}$-irreducible words
`MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)` and establishes the linear independence of
their residue classes modulo the initial defining ideal `TwoSidedIdeal.span (symInitSet k n)` for
Jianjun Qiu and Yuqun Chen, *Gröbner-Shirshov basis for the finitely presented algebras defined by
permutation relations of symmetric type* (`arXiv:1403.8076v1`):

1. **Unique permutation subword and exact set characterization of $\mathrm{Irr}(\widetilde{S})$**:
   for $n = 1$, $\widetilde{S} = \emptyset$ (`symGSBasis_one`); for $2 \leq n$, every canonical word
   $x_1^{m_1} \mathbf{x}_\varepsilon x_2^{m_2} \cdots x_n^{m_n}$ admits a unique permutation factor
   (`eq_of_canonicalPermWord_eq_mul_permWord_mul`). Combining both inclusions yields the exact
   decomposition `shirshovIrreducibles_symGSBasis_eq`:
   $$\mathrm{Irr}(\widetilde{S}) =
     \Bigl(X^* \setminus \bigcup_{\sigma \in \mathrm{Sym}_n} X^* \{\mathbf{x}_\sigma\} X^*\Bigr)
     \cup \{x_1^{m_1} \mathbf{x}_\varepsilon x_2^{m_2} \cdots x_n^{m_n} \mid m_i \geq 0\}$$
   over any nontrivial commutative ring `k` and positive `n`.
2. **Combinatorial word invariant and linear independence modulo $\mathrm{Id}(S)$**: the invariant
   `symWordInvariant` ($\nu : X^* \to X^* \sqcup \mathbb{N}^n$) sends permutation-free words to
   themselves on the left summand and sends words containing a permutation factor to their
   letter-multiplicity function on the right summand. It is invariant under homogeneous permutation
   replacements $a \mathbf{x}_\sigma b \leftrightarrow a \mathbf{x}_\varepsilon b$
   (`symWordInvariant_mul_permWord_mul`), injective on `permFreeWords n ∪ canonicalPermWords n`
   (`injOn_symWordInvariant`), and extends `k`-linearly to `symWordInvariantLinearMap` vanishing on
   `TwoSidedIdeal.span (symInitSet k n)`
   (`symWordInvariantLinearMap_eq_zero_of_mem_span_symInitSet`), yielding linear independence of the
   candidate normal-form cosets modulo $\mathrm{Id}(S)$
   (`linearIndependent_permFree_union_canonical_mod_symInitSet`).

## Main declarations

- `Papers.«arxiv-1403.8076».symGSBasis_one`,
  `Papers.«arxiv-1403.8076».eq_of_canonicalPermWord_eq_mul_permWord_mul`: degeneracy of
  `symGSBasis k 1` and uniqueness of the permutation factor inside `canonicalPermWord m` for
  $2 \leq n$.
- `Papers.«arxiv-1403.8076».permFreeWords_subset_shirshovIrreducibles_symGSBasis`,
  `Papers.«arxiv-1403.8076».canonicalPermWords_subset_shirshovIrreducibles_symGSBasis`,
  `Papers.«arxiv-1403.8076».shirshovIrreducibles_symGSBasis_subset`,
  `Papers.«arxiv-1403.8076».shirshovIrreducibles_symGSBasis_eq`,
  `Papers.«arxiv-1403.8076».shirshovIrreducibles_symGSBasis_field_eq`: exact combinatorial
  characterization of $\mathrm{Irr}(\widetilde{S})$.
- `Papers.«arxiv-1403.8076».symWordInvariant`,
  `Papers.«arxiv-1403.8076».symWordInvariant_mul_permWord_mul`,
  `Papers.«arxiv-1403.8076».injOn_symWordInvariant`: combinatorial invariant separating normal-form
  words modulo homogeneous permutation relations.
- `Papers.«arxiv-1403.8076».symWordInvariantLinearMap`,
  `Papers.«arxiv-1403.8076».symWordInvariantLinearMap_eq_zero_of_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».linearIndependent_permFree_union_canonical_mod_symInitSet`,
  `Papers.«arxiv-1403.8076».linearIndependent_shirshovIrreducibles_symGSBasis_mod_symInitSet`:
  linear extension vanishing on $\mathrm{Id}(S)$ and `k`-linear independence of irreducible-word
  cosets modulo `TwoSidedIdeal.span (symInitSet k n)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1403.8076v1`):

- Section 3 (candidate Gröbner–Shirshov basis $\widetilde{S}$, lines 244–264, and normal-form set
  $\mathrm{Irr}(\widetilde{S})$ and $\mathbf{k}$-linear basis characterization in Corollary 3.3,
  lines 711–722):
  `Papers.«arxiv-1403.8076».shirshovIrreducibles_symGSBasis_eq`,
  `Papers.«arxiv-1403.8076».shirshovIrreducibles_symGSBasis_field_eq`,
  `Papers.«arxiv-1403.8076».symWordInvariant`,
  `Papers.«arxiv-1403.8076».linearIndependent_permFree_union_canonical_mod_symInitSet`,
  `Papers.«arxiv-1403.8076».linearIndependent_shirshovIrreducibles_symGSBasis_mod_symInitSet`.
-/

public section

namespace Papers.arxiv_1403_8076

/-! ### 1. Degenerate `n = 1` case and unique permutation subword of `canonicalPermWord` -/

section UniquePermSubword

open scoped FreeMonoid.DegLex

/-- When `n = 1`, all five polynomial families in `symGSBasis k 1` are empty. -/
@[simp]
theorem symGSBasis_one (k : Type*) [Ring k] : symGSBasis k 1 = ∅ := by
  ext p
  rw [mem_symGSBasis_iff, mem_symType1Set_iff, mem_symType2Set_iff, mem_symType3Set_iff,
    mem_symType4Set_iff, mem_symType5Set_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨σ, hσ, _⟩
    exact hσ (Subsingleton.elim σ 1)
  · rintro ⟨i, hi, _⟩
    exact hi (Subsingleton.elim i 0)
  · rintro ⟨i, _, hi, _, _⟩
    exact hi (Subsingleton.elim i 0)
  · rintro ⟨u, hu_len, hu_ne, _, _⟩
    match hl : u.toList with
    | [] => simp [hl] at hu_len
    | a :: _ => exact hu_ne a (by simp [hl]) (Subsingleton.elim a 0)
  · rintro ⟨u, hu_len, hu_ne, _⟩
    match hl : u.toList with
    | [] => simp [hl] at hu_len
    | a :: _ => exact hu_ne a (by simp [hl]) (Subsingleton.elim a 0)

private lemma getElem_toList_canonicalPermWord_eq_zero_iff {n : ℕ} [NeZero n] (m : Fin n → ℕ)
    {k : ℕ} (hk : k < (canonicalPermWord m).toList.length) :
    (canonicalPermWord m).toList[k] = 0 ↔ k ≤ m 0 := by
  have hn_pos : 0 < n := NeZero.pos n
  have hlist : (canonicalPermWord m).toList =
      (List.replicate (m 0) (0 : Fin n) ++ (idPermWord n).toList) ++ (tailPowWord m).toList := by
    rw [canonicalPermWord_def, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_genWord_pow]
  have hlen_left : (List.replicate (m 0) (0 : Fin n) ++ (idPermWord n).toList).length =
      m 0 + n := by simp
  by_cases hkm : k < m 0
  · refine iff_of_true ?_ hkm.le
    simp only [hlist]
    rw [List.getElem_append_left (by rw [hlen_left]; omega),
      List.getElem_append_left (by simp [hkm]), List.getElem_replicate]
  · by_cases hkn : k < m 0 + n
    · simp only [hlist]
      rw [List.getElem_append_left (by rw [hlen_left]; exact hkn),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      rw [getElem_toList_idPermWord (k - m 0) (by simp; omega)]
      simp only [Fin.ext_iff, Fin.val_zero]
      omega
    · refine iff_of_false ?_ (by omega)
      have hmem : (canonicalPermWord m).toList[k] ∈ (tailPowWord m).toList := by
        simp only [hlist]
        rw [List.getElem_append_right (by rw [hlen_left]; omega)]
        exact List.getElem_mem _
      exact ne_zero_of_mem_toList_tailPowWord m _ hmem

/-- For `2 ≤ n`, the identity factor `idPermWord n` at prefix offset `m 0` is the unique
permutation subword occurring inside `canonicalPermWord m`. -/
theorem eq_of_canonicalPermWord_eq_mul_permWord_mul {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (m : Fin n → ℕ) {a b : FreeMonoid (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : canonicalPermWord m = a * permWord σ * b) :
    a = genWord 0 ^ m 0 ∧ σ = 1 ∧ b = tailPowWord m := by
  have hlist : (canonicalPermWord m).toList =
      a.toList ++ ((permWord σ).toList ++ b.toList) := by
    rw [h, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc]
  have hlen_cw : (canonicalPermWord m).toList.length =
      a.toList.length + n + b.toList.length := by
    rw [h, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append, List.length_append,
      length_toList_permWord]
  have ha_le : a.toList.length ≤ m 0 := by
    obtain ⟨j, hj, hj0⟩ := List.getElem_of_mem (mem_toList_permWord σ 0)
    have hkj : a.toList.length + j < (canonicalPermWord m).toList.length := by
      rw [length_toList_permWord] at hj; omega
    have hget : (canonicalPermWord m).toList[a.toList.length + j] = 0 := by
      simp only [hlist]
      rw [List.getElem_append_right (Nat.le_add_right _ _),
        List.getElem_append_left (by simpa using hj)]
      simpa using hj0
    have hle := (getElem_toList_canonicalPermWord_eq_zero_iff m hkj).mp hget
    omega
  have ha_eq_len : a.toList.length = m 0 := by
    by_contra hne
    have ha_lt : a.toList.length < m 0 := lt_of_le_of_ne ha_le hne
    have h0_lt : a.toList.length < (canonicalPermWord m).toList.length := by omega
    have h1_lt : a.toList.length + 1 < (canonicalPermWord m).toList.length := by omega
    have hp0 : (permWord σ).toList[0]'(by simp; omega) = 0 := by
      have hget : (canonicalPermWord m).toList[a.toList.length] =
          (permWord σ).toList[0]'(by simp; omega) := by
        simp only [hlist]
        rw [List.getElem_append_right le_rfl,
          List.getElem_append_left (by simp; omega)]
        simp
      exact hget.symm.trans ((getElem_toList_canonicalPermWord_eq_zero_iff m h0_lt).mpr ha_le)
    have hp1 : (permWord σ).toList[1]'(by simp; omega) = 0 := by
      have hget : (canonicalPermWord m).toList[a.toList.length + 1] =
          (permWord σ).toList[1]'(by simp; omega) := by
        simp only [hlist]
        rw [List.getElem_append_right (Nat.le_add_right _ _),
          List.getElem_append_left (by simp; omega)]
        simp
      exact hget.symm.trans ((getElem_toList_canonicalPermWord_eq_zero_iff m h1_lt).mpr ha_lt)
    have hinj := ((nodup_toList_permWord σ).getElem_inj_iff
      (hi := by simp; omega) (hj := by simp; omega)).mp (hp0.trans hp1.symm)
    omega
  have hcanon : (canonicalPermWord m).toList =
      (genWord 0 ^ m 0).toList ++ ((idPermWord n).toList ++ (tailPowWord m).toList) := by
    rw [canonicalPermWord_def, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc]
  obtain ⟨ha_list, hrest⟩ := List.append_inj (hlist.symm.trans hcanon)
    (by rw [ha_eq_len, length_toList_genWord_pow])
  obtain ⟨hσ_list, hb_list⟩ := List.append_inj hrest
    (by rw [length_toList_permWord, length_toList_idPermWord])
  exact ⟨FreeMonoid.ext ha_list,
    permWord_eq_idPermWord_iff.mp (FreeMonoid.ext hσ_list),
    FreeMonoid.ext hb_list⟩

end UniquePermSubword

/-! ### 2. Exact set characterization of $\mathrm{Irr}(\widetilde{S})$ -/

section IrreducibleCharacterization

open scoped FreeMonoid.DegLex

/-- Every permutation-free word in `permFreeWords n` is irreducible with respect to
`symGSBasis k n`. -/
theorem permFreeWords_subset_shirshovIrreducibles_symGSBasis
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    permFreeWords n ⊆ MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) := by
  intro w hw
  rw [MonoidAlgebra.mem_shirshovIrreducibles_iff]
  intro s hsS hs a b heq
  have hw_free := mem_permFreeWords_iff.mp hw
  rcases (exists_eq_leadingWord_mem_symGSBasis_iff k).mp ⟨s, hsS, hs, rfl⟩ with
    ⟨σ, _, hlead⟩ | ⟨i, _, hlead⟩ | ⟨i, m, _, _, hlead⟩ | ⟨u, _, _, _, hlead⟩ | ⟨u, _, _, hlead⟩
  · rw [hlead] at heq
    exact hw_free σ a b heq
  · rw [hlead, ← permWord_one n, ← mul_assoc] at heq
    exact hw_free 1 (a * genWord i) b heq
  · rw [hlead, ← permWord_one n, ← mul_assoc, ← mul_assoc] at heq
    exact hw_free 1 (a * genWord i * genWord 0 ^ m) b heq
  · rw [hlead, ← permWord_one n] at heq
    exact hw_free 1 a (u * b) (by simpa [mul_assoc] using heq)
  · rw [hlead, ← permWord_one n] at heq
    exact hw_free 1 a (u * genWord 0 * b) (by simpa [mul_assoc] using heq)

/-- Every canonical normal-form word in `canonicalPermWords n` is irreducible with respect to
`symGSBasis k n`. -/
theorem canonicalPermWords_subset_shirshovIrreducibles_symGSBasis
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    canonicalPermWords n ⊆ MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) := by
  by_cases hn : 2 ≤ n
  · intro w hw
    rcases mem_canonicalPermWords_iff.mp hw with ⟨m, rfl⟩
    rw [MonoidAlgebra.mem_shirshovIrreducibles_iff]
    intro s hsS hs p q heq
    rcases (exists_eq_leadingWord_mem_symGSBasis_iff k).mp ⟨s, hsS, hs, rfl⟩ with
      ⟨σ, hσ, hlead⟩ | ⟨i, hi, hlead⟩ | ⟨i, m', hi, _, hlead⟩ |
        ⟨u, _, _, hu_lt, hlead⟩ | ⟨u, _, _, hlead⟩
    · rw [hlead] at heq
      exact hσ (eq_of_canonicalPermWord_eq_mul_permWord_mul hn m heq).2.1
    · rw [hlead, ← permWord_one n, ← mul_assoc] at heq
      have hp := (eq_of_canonicalPermWord_eq_mul_permWord_mul hn m heq).1
      have hmem : i ∈ (genWord 0 ^ m 0).toList := by
        rw [← hp, FreeMonoid.toList_mul, toList_genWord]
        simp
      rw [toList_genWord_pow] at hmem
      exact hi (List.mem_replicate.mp hmem).2
    · rw [hlead, ← permWord_one n] at heq
      have heq' : canonicalPermWord m = (p * genWord i * genWord 0 ^ m') * permWord 1 * q := by
        simpa [mul_assoc] using heq
      have hp := (eq_of_canonicalPermWord_eq_mul_permWord_mul hn m heq').1
      have hmem : i ∈ (genWord 0 ^ m 0).toList := by
        rw [← hp, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_genWord]
        simp
      rw [toList_genWord_pow] at hmem
      exact hi (List.mem_replicate.mp hmem).2
    · rw [hlead, ← permWord_one n] at heq
      have heq' : canonicalPermWord m = p * permWord 1 * (u * q) := by
        simpa [mul_assoc] using heq
      have hq := (eq_of_canonicalPermWord_eq_mul_permWord_mul hn m heq').2.2
      have hpw : List.Pairwise (· ≤ ·) (u.toList ++ q.toList) := by
        rw [← FreeMonoid.toList_mul, hq]
        exact pairwise_le_toList_tailPowWord m
      exact (FreeMonoid.sortWord_lt_self_iff_not_pairwise.mp hu_lt)
        (List.pairwise_append.mp hpw).1
    · rw [hlead, ← permWord_one n] at heq
      have heq' : canonicalPermWord m = p * permWord 1 * (u * genWord 0 * q) := by
        simpa [mul_assoc] using heq
      have hq := (eq_of_canonicalPermWord_eq_mul_permWord_mul hn m heq').2.2
      have hmem : (0 : Fin n) ∈ (tailPowWord m).toList := by
        rw [← hq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_genWord]
        simp
      exact ne_zero_of_mem_toList_tailPowWord m 0 hmem rfl
  · have hn1 : n = 1 := by
      have h0 : n ≠ 0 := NeZero.ne n
      omega
    subst hn1
    simp [symGSBasis_one]

private lemma eq_genWord_zero_pow_or_exists_last_ne_zero {n : ℕ} [NeZero n] :
    ∀ p : FreeMonoid (Fin n),
      p = genWord 0 ^ p.toList.length ∨
        ∃ (p' : FreeMonoid (Fin n)) (i : Fin n) (r : ℕ),
          i ≠ 0 ∧ p = p' * genWord i * genWord 0 ^ r := by
  intro p
  rw [← FreeMonoid.ofList_toList p]
  induction p.toList using List.reverseRecOn with
  | nil =>
    left
    simp
  | append_singleton xs a ih =>
    have hmul : FreeMonoid.ofList (xs ++ [a]) = FreeMonoid.ofList xs * genWord a := by
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
        toList_genWord]
    by_cases ha : a = 0
    · subst ha
      rcases ih with hxs | ⟨p', i, r, hi, hxs⟩
      · left
        rw [hmul, hxs, List.length_append, List.length_singleton, pow_succ]
      · right
        refine ⟨p', i, r + 1, hi, ?_⟩
        rw [hmul, hxs, pow_succ, ← mul_assoc]
    · right
      exact ⟨FreeMonoid.ofList xs, a, 0, ha, by simp [hmul]⟩

private lemma forall_ne_zero_or_exists_first_eq_zero {n : ℕ} [NeZero n] :
    ∀ q : FreeMonoid (Fin n),
      (∀ a ∈ q.toList, a ≠ 0) ∨
        ∃ u q' : FreeMonoid (Fin n),
          (∀ a ∈ u.toList, a ≠ 0) ∧ q = u * genWord 0 * q' := by
  intro q
  rw [← FreeMonoid.ofList_toList q]
  induction q.toList with
  | nil =>
    left
    simp
  | cons a xs ih =>
    have hmul : FreeMonoid.ofList (a :: xs) = genWord a * FreeMonoid.ofList xs := by
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, toList_genWord,
        FreeMonoid.toList_ofList, List.singleton_append]
    by_cases ha : a = 0
    · subst ha
      right
      exact ⟨1, FreeMonoid.ofList xs, by simp, by simp [hmul]⟩
    · rcases ih with hxs | ⟨u, q', hu, hxs⟩
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hxs x hx
      · right
        refine ⟨genWord a * u, q', ?_, by simp [hmul, hxs, mul_assoc]⟩
        intro x hx
        rw [FreeMonoid.toList_mul, toList_genWord, List.singleton_append, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact hu x hx

/-- Every `symGSBasis k n`-irreducible word lies in `permFreeWords n ∪ canonicalPermWords n`. -/
theorem shirshovIrreducibles_symGSBasis_subset
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) ⊆
      permFreeWords n ∪ canonicalPermWords n := by
  intro w hw
  by_cases hw_free : w ∈ permFreeWords n
  · exact Or.inl hw_free
  · right
    rw [mem_permFreeWords_iff] at hw_free
    push Not at hw_free
    obtain ⟨σ, p, q, rfl⟩ := hw_free
    have hw_irr := MonoidAlgebra.mem_shirshovIrreducibles_iff.mp hw
    have hσ : σ = 1 := by
      by_contra hσ
      have hs := symType1Poly_ne_zero k hσ
      exact hw_irr (symType1Poly k σ) (symType1Poly_mem_symGSBasis hσ) hs p q
        (by rw [leadingWord_symType1Poly k hs])
    subst hσ
    rw [permWord_one] at hw_irr ⊢
    by_cases hn : 2 ≤ n
    · have hp : p = genWord 0 ^ p.toList.length := by
        rcases eq_genWord_zero_pow_or_exists_last_ne_zero p with hp | ⟨p', i, r, hi, rfl⟩
        · exact hp
        · cases r with
          | zero =>
            have hs := symType2Poly_ne_zero k hi
            exact False.elim <| hw_irr (symType2Poly k i) (symType2Poly_mem_symGSBasis hi) hs p' q
              (by rw [leadingWord_symType2Poly k hi hs]; simp [mul_assoc])
          | succ r =>
            have hs := symType3Poly_ne_zero k hi (r + 1)
            exact False.elim <| hw_irr (symType3Poly k i (r + 1))
              (symType3Poly_mem_symGSBasis hi (Nat.succ_pos r)) hs p' q
              (by rw [leadingWord_symType3Poly k hi (r + 1) hs]; simp [mul_assoc])
      have hq_ne : ∀ a ∈ q.toList, a ≠ 0 := by
        rcases forall_ne_zero_or_exists_first_eq_zero q with hq | ⟨u, q', hu_ne, rfl⟩
        · exact hq
        · by_cases hu1 : u = 1
          · subst hu1
            have hcyc : cyclicPerm n ≠ 1 := cyclicPerm_ne_one hn
            have hs := symType1Poly_ne_zero k hcyc
            have hw_eq : p * idPermWord n * (1 * genWord 0 * q') =
                (p * genWord 0) * (symType1Poly k (cyclicPerm n)).leadingWord hs * q' := by
              rw [leadingWord_symType1Poly k hs, one_mul, mul_assoc p (genWord 0),
                genWord_zero_mul_permWord_cyclicPerm n]
              simp [mul_assoc]
            exact False.elim <| hw_irr (symType1Poly k (cyclicPerm n))
              (symType1Poly_mem_symGSBasis hcyc) hs (p * genWord 0) q' hw_eq
          · have hu_len : 1 ≤ u.toList.length :=
              Nat.one_le_iff_ne_zero.mpr <| List.length_eq_zero_iff.not.mpr fun h0 ↦
                hu1 (FreeMonoid.ext h0)
            have hs := symType5Poly_ne_zero k hu_len hu_ne
            exact False.elim <| hw_irr (symType5Poly k n u)
              (symType5Poly_mem_symGSBasis hu_len hu_ne) hs p q'
              (by rw [leadingWord_symType5Poly k hs]; simp [mul_assoc])
      have hq_pw : List.Pairwise (· ≤ ·) q.toList := by
        by_contra hnp
        have hu_lt : FreeMonoid.sortWord q < q :=
          FreeMonoid.sortWord_lt_self_iff_not_pairwise.mpr hnp
        have hs := symType4Poly_ne_zero k hu_lt
        exact hw_irr (symType4Poly k n q) (symType4Poly_mem_symGSBasis hq_ne hu_lt) hs p 1
          (by rw [leadingWord_symType4Poly k hs, mul_one, mul_assoc])
      let m : Fin n → ℕ := fun i ↦ if i = 0 then p.toList.length else q.toList.count i
      have hperm : q.toList.Perm (tailPowWord m).toList := by
        refine List.perm_iff_count.mpr fun i ↦ ?_
        rw [count_toList_tailPowWord]
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte]
          exact List.count_eq_zero.mpr fun h0 ↦ hq_ne 0 h0 rfl
        · simp [m, hi]
      have hq_eq : q = tailPowWord m := by
        rw [← FreeMonoid.sortWord_eq_self_iff.mpr hq_pw, FreeMonoid.sortWord_eq_of_perm hperm,
          sortWord_tailPowWord]
      refine mem_canonicalPermWords_iff.mpr ⟨m, ?_⟩
      rw [canonicalPermWord_def, hq_eq, show m 0 = p.toList.length by simp [m], ← hp]
    · have hn1 : n = 1 := by
        have h0 : n ≠ 0 := NeZero.ne n
        omega
      subst hn1
      let m : Fin 1 → ℕ := fun _ ↦ p.toList.length + q.toList.length
      refine mem_canonicalPermWords_iff.mpr ⟨m, FreeMonoid.ext ?_⟩
      have htail_nil : (tailPowWord m).toList = [] := by
        rw [toList_tailPowWord]
        rfl
      refine List.ext_getElem ?_ fun _ _ _ ↦ Subsingleton.elim _ _
      rw [canonicalPermWord_def]
      simp only [FreeMonoid.toList_mul, List.length_append, toList_genWord_pow,
        List.length_replicate, length_toList_idPermWord, htail_nil, List.length_nil, m]
      omega

/-- Over any nontrivial commutative ring `k` and positive `n`, the set of
`symGSBasis k n`-irreducible words is the union of `permFreeWords n` and `canonicalPermWords n`. -/
theorem shirshovIrreducibles_symGSBasis_eq
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) =
      permFreeWords n ∪ canonicalPermWords n :=
  Set.Subset.antisymm (shirshovIrreducibles_symGSBasis_subset k n)
    (Set.union_subset (permFreeWords_subset_shirshovIrreducibles_symGSBasis k n)
      (canonicalPermWords_subset_shirshovIrreducibles_symGSBasis k n))

/-- Field specialization of `shirshovIrreducibles_symGSBasis_eq`: over any field `k` and positive
`n`, $\mathrm{Irr}(\widetilde{S})$ equals `permFreeWords n ∪ canonicalPermWords n`. -/
theorem shirshovIrreducibles_symGSBasis_field_eq
    (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) =
      permFreeWords n ∪ canonicalPermWords n :=
  shirshovIrreducibles_symGSBasis_eq k n

end IrreducibleCharacterization

/-! ### 3. Word invariant $\nu$ and linear independence modulo $\mathrm{Id}(S)$ -/

noncomputable section WordInvariant

open scoped FreeMonoid.DegLex

/-- Combinatorial invariant $\nu : X^* \to X^* \sqcup \mathbb{N}^n$ sending permutation-free words
to themselves on the left summand and sending words containing a permutation subword to their
letter-multiplicity function on the right summand. -/
def symWordInvariant {n : ℕ} (w : FreeMonoid (Fin n)) :
    FreeMonoid (Fin n) ⊕ (Fin n → ℕ) := by
  classical exact if w ∈ permFreeWords n then Sum.inl w else Sum.inr (fun i ↦ w.toList.count i)

lemma symWordInvariant_def {n : ℕ} (w : FreeMonoid (Fin n)) [Decidable (w ∈ permFreeWords n)] :
    symWordInvariant w =
      if w ∈ permFreeWords n then Sum.inl w else Sum.inr (fun i ↦ w.toList.count i) := by
  rw [symWordInvariant]
  congr

@[simp, grind =]
lemma symWordInvariant_of_mem_permFreeWords {n : ℕ} {w : FreeMonoid (Fin n)}
    (hw : w ∈ permFreeWords n) :
    symWordInvariant w = Sum.inl w := by
  simp [symWordInvariant, hw]

@[simp, grind =]
lemma symWordInvariant_of_notMem_permFreeWords {n : ℕ} {w : FreeMonoid (Fin n)}
    (hw : w ∉ permFreeWords n) :
    symWordInvariant w = Sum.inr (fun i ↦ w.toList.count i) := by
  simp [symWordInvariant, hw]

@[simp, grind =]
lemma symWordInvariant_canonicalPermWord {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    symWordInvariant (canonicalPermWord m) = Sum.inr (fun i ↦ m i + 1) := by
  rw [symWordInvariant_of_notMem_permFreeWords (canonicalPermWord_notMem_permFreeWords m)]
  simp

/-- Replacing any permutation factor `permWord σ` inside `a * permWord σ * b` by `idPermWord n`
preserves `symWordInvariant`. -/
theorem symWordInvariant_mul_permWord_mul {n : ℕ} (a b : FreeMonoid (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    symWordInvariant (a * permWord σ * b) = symWordInvariant (a * idPermWord n * b) := by
  have h₁ : a * permWord σ * b ∉ permFreeWords n := fun h ↦
    mem_permFreeWords_iff.mp h σ a b rfl
  have h₂ : a * idPermWord n * b ∉ permFreeWords n := fun h ↦
    mem_permFreeWords_iff.mp h 1 a b (by rw [permWord_one])
  rw [symWordInvariant_of_notMem_permFreeWords h₁, symWordInvariant_of_notMem_permFreeWords h₂]
  congr 1
  ext i
  simp only [FreeMonoid.toList_mul, List.count_append, count_toList_permWord,
    count_toList_idPermWord]

/-- For positive `n`, `symWordInvariant` is injective on `permFreeWords n ∪ canonicalPermWords n`.
-/
theorem injOn_symWordInvariant (n : ℕ) [NeZero n] :
    Set.InjOn (symWordInvariant (n := n)) (permFreeWords n ∪ canonicalPermWords n) := by
  rintro u (hu | hu) v (hv | hv) h
  · rw [symWordInvariant_of_mem_permFreeWords hu, symWordInvariant_of_mem_permFreeWords hv] at h
    exact Sum.inl.inj h
  · rcases mem_canonicalPermWords_iff.mp hv with ⟨m₂, rfl⟩
    rw [symWordInvariant_of_mem_permFreeWords hu, symWordInvariant_canonicalPermWord] at h
    exact nomatch h
  · rcases mem_canonicalPermWords_iff.mp hu with ⟨m₁, rfl⟩
    rw [symWordInvariant_canonicalPermWord, symWordInvariant_of_mem_permFreeWords hv] at h
    exact nomatch h
  · rcases mem_canonicalPermWords_iff.mp hu with ⟨m₁, rfl⟩
    rcases mem_canonicalPermWords_iff.mp hv with ⟨m₂, rfl⟩
    rw [symWordInvariant_canonicalPermWord, symWordInvariant_canonicalPermWord] at h
    have hcount := Sum.inr.inj h
    congr 1
    ext i
    have hi := congr_fun hcount i
    omega

/-- `k`-linear extension of `symWordInvariant` from `MonoidAlgebra k (FreeMonoid (Fin n))` to the
free finitely supported `k`-module `(FreeMonoid (Fin n) ⊕ (Fin n → ℕ)) →₀ k`. -/
def symWordInvariantLinearMap (k : Type*) [Semiring k] (n : ℕ) :
    MonoidAlgebra k (FreeMonoid (Fin n)) →ₗ[k] (FreeMonoid (Fin n) ⊕ (Fin n → ℕ)) →₀ k :=
  Finsupp.lmapDomain k k (symWordInvariant (n := n)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma symWordInvariantLinearMap_def (k : Type*) [Semiring k] (n : ℕ) :
    symWordInvariantLinearMap k n =
      Finsupp.lmapDomain k k (symWordInvariant (n := n)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap := by
  rfl

@[simp, grind =]
lemma symWordInvariantLinearMap_single {k : Type*} [Semiring k] {n : ℕ}
    (w : FreeMonoid (Fin n)) (c : k) :
    symWordInvariantLinearMap k n (MonoidAlgebra.single w c) =
      Finsupp.single (symWordInvariant w) c := by
  simp [symWordInvariantLinearMap]

/-- `symWordInvariantLinearMap` vanishes on every two-sided word multiple of a Type-1 binomial
`symType1Poly k σ`. -/
theorem symWordInvariantLinearMap_mul_symType1Poly_mul {k : Type*} [Ring k] {n : ℕ}
    (a b : FreeMonoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    symWordInvariantLinearMap k n
      (MonoidAlgebra.single a 1 * symType1Poly k σ * MonoidAlgebra.single b 1) = 0 := by
  rw [symType1Poly_def, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, mul_one, map_sub,
    symWordInvariantLinearMap_single, symWordInvariantLinearMap_single,
    symWordInvariant_mul_permWord_mul, sub_self]

private lemma symWordInvariantLinearMap_mul_symType1Poly_mul_poly {k : Type*} [Ring k] {n : ℕ}
    (p q : MonoidAlgebra k (FreeMonoid (Fin n))) (σ : Equiv.Perm (Fin n)) :
    symWordInvariantLinearMap k n (p * symType1Poly k σ * q) = 0 := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [add_mul, add_mul, map_add, ihx, ihy, add_zero]
  | single a c₁ =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y ihx ihy => rw [mul_add, map_add, ihx, ihy, add_zero]
    | single b c₂ =>
      rw [symType1Poly_def, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_one, map_sub,
        symWordInvariantLinearMap_single, symWordInvariantLinearMap_single,
        symWordInvariant_mul_permWord_mul, sub_self]

/-- `symWordInvariantLinearMap k n` vanishes on the entire two-sided ideal
`TwoSidedIdeal.span (symInitSet k n)`. -/
theorem symWordInvariantLinearMap_eq_zero_of_mem_span_symInitSet {k : Type*} [Ring k] {n : ℕ}
    {f : MonoidAlgebra k (FreeMonoid (Fin n))} (hf : f ∈ TwoSidedIdeal.span (symInitSet k n)) :
    symWordInvariantLinearMap k n f = 0 := by
  suffices h : ∀ p q : MonoidAlgebra k (FreeMonoid (Fin n)),
      symWordInvariantLinearMap k n (p * f * q) = 0 by
    simpa using h 1 1
  refine TwoSidedIdeal.span_induction
    (p := fun x _ ↦ ∀ p q : MonoidAlgebra k (FreeMonoid (Fin n)),
      symWordInvariantLinearMap k n (p * x * q) = 0)
    (fun x hx p q ↦ ?_)
    (fun p q ↦ by simp)
    (fun x y _ _ ihx ihy p q ↦ by rw [mul_add, add_mul, map_add, ihx, ihy, add_zero])
    (fun x _ ih p q ↦ by rw [mul_neg, neg_mul, map_neg, ih, neg_zero])
    (fun a x _ ih p q ↦ by rw [← mul_assoc p a x]; exact ih (p * a) q)
    (fun b x _ ih p q ↦ by rw [← mul_assoc p x b, mul_assoc (p * x) b q]; exact ih p (b * q))
    hf
  rcases mem_symInitSet_iff.mp hx with ⟨σ, _, rfl⟩
  exact symWordInvariantLinearMap_mul_symType1Poly_mul_poly p q σ

/-- Over any commutative ring `k` and positive `n`, the cosets of
`permFreeWords n ∪ canonicalPermWords n` are `k`-linearly independent in the quotient algebra
`MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symInitSet k n)`. -/
theorem linearIndependent_permFree_union_canonical_mod_symInitSet
    (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    LinearIndependent k
      (fun u : ↥(permFreeWords n ∪ canonicalPermWords n) ↦
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n))
          (MonoidAlgebra.single u.1 1)) := by
  set I := TwoSidedIdeal.span (symInitSet k n)
  let π : MonoidAlgebra k (FreeMonoid (Fin n)) →ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ I) :=
    Ideal.Quotient.mkₐ k I.asIdeal
  have hπ : ∀ a : MonoidAlgebra k (FreeMonoid (Fin n)),
      π a = TwoSidedIdeal.Quotient.mk I a := fun a ↦ by
    change (Ideal.Quotient.mkₐ k I.asIdeal a : MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ I) = _
    rw [Ideal.Quotient.mkₐ_eq_mk, TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
  have hinj : Function.Injective
      (fun u : ↥(permFreeWords n ∪ canonicalPermWords n) ↦ symWordInvariant u.1) :=
    fun u₁ u₂ h ↦ Subtype.ext (injOn_symWordInvariant n u₁.2 u₂.2 h)
  have hli_target : LinearIndependent k
      (fun u : ↥(permFreeWords n ∪ canonicalPermWords n) ↦
        Finsupp.single (symWordInvariant u.1) (1 : k)) := by
    have hbasis : LinearIndependent k
        (fun x : FreeMonoid (Fin n) ⊕ (Fin n → ℕ) ↦ Finsupp.single x (1 : k)) := by
      simpa using (Finsupp.basisSingleOne :
        Module.Basis (FreeMonoid (Fin n) ⊕ (Fin n → ℕ)) k _).linearIndependent
    exact hbasis.comp _ hinj
  rw [linearIndependent_iff]
  intro c hc
  rw [Finsupp.linearCombination_apply] at hc
  let P : MonoidAlgebra k (FreeMonoid (Fin n)) :=
    c.sum fun u r ↦ r • MonoidAlgebra.single u.1 1
  have hP_mem : P ∈ I := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← hπ P]
    simp only [P, Finsupp.sum, map_sum, map_smul]
    simpa only [Finsupp.sum, hπ] using hc
  have hP_inv : symWordInvariantLinearMap k n P = 0 :=
    symWordInvariantLinearMap_eq_zero_of_mem_span_symInitSet hP_mem
  refine linearIndependent_iff.mp hli_target c ?_
  rw [Finsupp.linearCombination_apply]
  simpa only [P, Finsupp.sum, map_sum, map_smul, symWordInvariantLinearMap_single] using hP_inv

/-- Over any nontrivial commutative ring `k` and positive `n`, the `symGSBasis k n`-irreducible
word cosets are `k`-linearly independent modulo `TwoSidedIdeal.span (symInitSet k n)`. -/
theorem linearIndependent_shirshovIrreducibles_symGSBasis_mod_symInitSet
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    LinearIndependent k
      (fun u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) ↦
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n))
          (MonoidAlgebra.single u.1 1)) := by
  rw [shirshovIrreducibles_symGSBasis_eq k n]
  exact linearIndependent_permFree_union_canonical_mod_symInitSet k n

end WordInvariant

end Papers.arxiv_1403_8076
end
