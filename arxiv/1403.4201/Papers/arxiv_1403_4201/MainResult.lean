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

public import Papers.arxiv_1403_4201.TypeOneMonomials

/-!
# Section 6: Main Results on $G$-Graded Identities of $R$ and $M_n(K)$ (`arXiv:1403.4201v1`)

This module formalizes Section 6 (`main.tex:649-876`) of Luís Felipe Gonçalves Fonseca, *Graded
polynomial identities and central polynomials of matrices over an infinite integral domain*
(`arXiv:1403.4201v1`):

1. **Lemma 6.1 (`\label{felipe5.5}`, `main.tex:655-751`)**:
   - `wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq`: two monomials sharing the same nonzero
     entry at position `(a, b)` under `evalGenericMatrix` are congruent modulo `idealJ1`.
2. **Lemma 6.2 (`\label{silva2}`, `main.tex:753-772`) and Lemma 6.3 (`\label{felipe6}`,
   `main.tex:774-802`)**:
   - `wordToPoly_notMem_gradedTIdeal_generic_of_fintype` (no monomial identity for finite `G`),
   - `gradedTIdeal_eq_of_monomials_subset` (shared minimal-support reduction),
   - `gradedTIdeal_generic_eq_idealJ1_of_no_monomial` ($T_G(R) = J_1$ when $R$ has no monomial
     identities), and **Corollary 6.4 (`main.tex:804-819`)** for $\mathbb{Z}_n$-gradings.
3. **Lemma 6.5 (`main.tex:825-829`), Corollary 6.6 (`\label{felipe7}`, `main.tex:831-834`),
   Lemma 6.7 (`\label{silva3}`, `main.tex:839-842`), and Corollary 6.8 (`main.tex:844-862`)**:
   - non-vanishing of Type 1-monomials in $T_{\mathbb{Z}}(M_n(K))$, $T_G(R) = J$ when $R$ has no
     Type 1-monomial identity, and basis `(1)`, `(2)`, `(3)` for $T_{\mathbb{Z}}(M_n(K))$.
4. **Theorem 6.9 (`main.tex:866-875`)**:
   - `gradedTIdeal_generic_eq_idealU` ($T_G(R) = U$) and `gradedTIdeal_matrix_eq_idealU`
     ($T_G(M_n(K)) = U$ over an infinite integral domain $K$).
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Lemma 6.1: Monomials with a shared nonzero generic entry -/

section Lemma61

private lemma nontrivial_of_evalGenericMatrix_ne_zero {K X G : Type*} [CommRing K]
    [DecidableEq G] [Group G] {n : ℕ} {gbar : Fin n → G} {f : FreeAlgebra K (X × G)}
    {a b : Fin n} (hne : evalGenericMatrix K X gbar f a b ≠ 0) :
    Nontrivial K := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hne
  have h10 : (1 : Omega K X G n) = 0 := by
    have h0 := congrArg (algebraMap K (Omega K X G n)) (Subsingleton.elim (1 : K) 0)
    simpa using h0
  calc
    evalGenericMatrix K X gbar f a b = evalGenericMatrix K X gbar f a b * 1 := (mul_one _).symm
    _ = evalGenericMatrix K X gbar f a b * 0 := by rw [h10]
    _ = 0 := mul_zero _

private lemma exists_equiv_of_sum_finsupp_single_eq {α : Type*}
    {r s : ℕ} (f : Fin r → α) (g : Fin s → α)
    (h : (∑ i : Fin r, Finsupp.single (f i) (1 : ℕ)) = ∑ j : Fin s, Finsupp.single (g j) 1) :
    ∃ e : Fin r ≃ Fin s, ∀ i : Fin r, g (e i) = f i := by
  classical
  have hsum_apply : ∀ {m : ℕ} (s : Finset (Fin m)) (u : Fin m → (α →₀ ℕ)) (x : α),
      (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x := by
    intro m s u x
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
  have hfib : ∀ x : α,
      Fintype.card {i : Fin r // f i = x} = Fintype.card {j : Fin s // g j = x} := by
    intro x
    have hcard_f : Fintype.card {i : Fin r // f i = x} =
        (∑ i : Fin r, Finsupp.single (f i) (1 : ℕ)) x := by
      rw [hsum_apply, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finsupp.single_apply, eq_comm]
    have hcard_g : Fintype.card {j : Fin s // g j = x} =
        (∑ j : Fin s, Finsupp.single (g j) (1 : ℕ)) x := by
      rw [hsum_apply, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Finsupp.single_apply, eq_comm]
    rw [hcard_f, hcard_g, h]
  let φ : ∀ x : α, {i : Fin r // f i = x} ≃ {j : Fin s // g j = x} := fun x ↦
    Classical.choice (Fintype.card_eq.mp (hfib x))
  let e : Fin r ≃ Fin s :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun i ↦ ?_⟩
  exact (φ (f i) ⟨i, rfl⟩).2

private lemma genericWordEntryDeg_eq_of_evalGenericMatrix_eq {K X G : Type*} [CommRing K]
    [DecidableEq G] [Group G] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    {m n' : FreeMonoid (X × G)} {a b : Fin n}
    (heq : evalGenericMatrix K X gbar (wordToPoly K m) a b =
      evalGenericMatrix K X gbar (wordToPoly K n') a b)
    (hne : evalGenericMatrix K X gbar (wordToPoly K m) a b ≠ 0) :
    (a ∈ tupleIndexFinset gbar (wordDegTuple m) ∧
      tupleIndexSeq gbar (wordDegTuple m) a m.toList.length = b) ∧
    (a ∈ tupleIndexFinset gbar (wordDegTuple n') ∧
      tupleIndexSeq gbar (wordDegTuple n') a n'.toList.length = b) ∧
    genericWordEntryDeg gbar m.toList a = genericWordEntryDeg gbar n'.toList a := by
  have hK : Nontrivial K := nontrivial_of_evalGenericMatrix_ne_zero hne
  have hm : a ∈ tupleIndexFinset gbar (wordDegTuple m) ∧
      tupleIndexSeq gbar (wordDegTuple m) a m.toList.length = b := by
    by_contra hnot
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot] at hne
    exact hne rfl
  have hn' : a ∈ tupleIndexFinset gbar (wordDegTuple n') ∧
      tupleIndexSeq gbar (wordDegTuple n') a n'.toList.length = b := by
    by_contra hnot
    have hne' : evalGenericMatrix K X gbar (wordToPoly K n') a b ≠ 0 := heq ▸ hne
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot] at hne'
    exact hne' rfl
  have hmono : genericWordEntryMonomial K gbar m.toList a =
      genericWordEntryMonomial K gbar n'.toList a := by
    rw [evalGenericMatrix_wordToPoly_apply hg, evalGenericMatrix_wordToPoly_apply hg,
      ite_eq_left hm, ite_eq_left hn'] at heq
    exact heq
  have hdeg : genericWordEntryDeg gbar m.toList a = genericWordEntryDeg gbar n'.toList a := by
    classical
    have hc := congrArg (fun P : Omega K X G n ↦ P.coeff (genericWordEntryDeg gbar m.toList a))
      hmono
    rw [genericWordEntryMonomial_def, genericWordEntryMonomial_def,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    by_cases hdeq : genericWordEntryDeg gbar n'.toList a = genericWordEntryDeg gbar m.toList a
    · exact hdeq.symm
    · rw [ite_eq_right hdeq] at hc
      exact False.elim (one_ne_zero hc)
  exact ⟨hm, hn', hdeg⟩

private lemma exists_perm_letters_and_seq_of_eval_eq {K X G : Type*} [CommRing K]
    [DecidableEq G] [Group G] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    {m n' : FreeMonoid (X × G)} {a b : Fin n}
    (heq : evalGenericMatrix K X gbar (wordToPoly K m) a b =
      evalGenericMatrix K X gbar (wordToPoly K n') a b)
    (hne : evalGenericMatrix K X gbar (wordToPoly K m) a b ≠ 0) :
    ∃ e : Fin m.toList.length ≃ Fin n'.toList.length,
      (∀ i : Fin m.toList.length, n'.toList.get (e i) = m.toList.get i) ∧
      (∀ i : Fin m.toList.length,
        tupleIndexSeq gbar (wordDegTuple n') a (e i).1 =
          tupleIndexSeq gbar (wordDegTuple m) a i.1) := by
  classical
  obtain ⟨_, _, hdeg⟩ := genericWordEntryDeg_eq_of_evalGenericMatrix_eq hg heq hne
  rw [genericWordEntryDeg_def, genericWordEntryDeg_def] at hdeg
  simp only [← wordDegTuple_def] at hdeg
  let f : Fin m.toList.length → GenericVar G X n := fun i ↦
    ((m.toList.get i).2, (m.toList.get i).1, tupleIndexSeq gbar (wordDegTuple m) a i.1)
  let g : Fin n'.toList.length → GenericVar G X n := fun j ↦
    ((n'.toList.get j).2, (n'.toList.get j).1, tupleIndexSeq gbar (wordDegTuple n') a j.1)
  obtain ⟨e, he⟩ := exists_equiv_of_sum_finsupp_single_eq f g hdeg
  refine ⟨e, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := he i
    have h1 := congrArg (fun p : GenericVar G X n ↦ p.2.1) hi
    have h2 := congrArg Prod.fst hi
    exact Prod.ext h1 h2
  · exact congrArg (fun p : GenericVar G X n ↦ p.2.2) (he i)

private lemma gbar_tupleIndexSeq_slice {G X : Type*} [Group G] {n : ℕ}
    {gbar : Fin n → G} (w : FreeMonoid (X × G)) {a : Fin n}
    (ha : a ∈ tupleIndexSet gbar (wordDegTuple w))
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q + 1) (hq : q ≤ w.toList.length) :
    FreeMonoid.gradedWordDeg G (wordSlice w p q) =
      (gbar (tupleIndexSeq gbar (wordDegTuple w) a (p - 1)))⁻¹ *
        gbar (tupleIndexSeq gbar (wordDegTuple w) a q) := by
  have hp1 : p - 1 ≤ (wordDegTuple w).length := by rw [length_wordDegTuple]; omega
  have hq1 : q ≤ (wordDegTuple w).length := by rw [length_wordDegTuple]; exact hq
  rw [gbar_tupleIndexSeq ha hp1, gbar_tupleIndexSeq ha hq1]
  have hmul : wordSlice w 1 (p - 1) * wordSlice w p q = wordSlice w 1 q := by
    have h1 := wordSlice_mul_wordSlice w le_rfl (by omega : 1 ≤ (p - 1) + 1)
      (by omega : p - 1 ≤ q)
    rwa [show (p - 1) + 1 = p by omega] at h1
  have hdeg_mul := congrArg (FreeMonoid.gradedWordDeg G) hmul
  rw [map_mul] at hdeg_mul
  have htake : ∀ k : ℕ, FreeMonoid.gradedWordDeg G (wordSlice w 1 k) =
      ((wordDegTuple w).take k).prod := by
    intro k
    rw [← prod_wordDegTuple, wordDegTuple_wordSlice]
    simp
  rw [htake (p - 1), htake q] at hdeg_mul
  rw [← hdeg_mul]
  group

private lemma gbar_tupleIndexSeq_succ {G X : Type*} [Group G] {n : ℕ}
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    (w : FreeMonoid (X × G)) {a : Fin n}
    (ha : a ∈ tupleIndexSet gbar (wordDegTuple w))
    {k : ℕ} (hk : k < w.toList.length) :
    gbar (tupleIndexSeq gbar (wordDegTuple w) a (k + 1)) =
      gbar (tupleIndexSeq gbar (wordDegTuple w) a k) * (w.toList[k]).2 := by
  have hsucc := tupleIndexSeq_succ hg ha (by simpa [length_wordDegTuple] using hk)
  have hget : (wordDegTuple w)[k]'(by rw [length_wordDegTuple]; exact hk) = w.toList[k].2 := by
    simp [wordDegTuple_def]
  rw [hsucc.2, gbar_singleNextIndex hsucc.1, hget]

private lemma multilinear_case1_step {K X G : Type*} [CommRing K] [DecidableEq G] [Group G]
    {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar) {r' : ℕ}
    (ih : ∀ m₁ n₁ : FreeMonoid (X × G), m₁.toList.length ≤ r' →
      IsMultilinearWord m₁ → m₁.toList.Perm n₁.toList → ∀ a b : Fin n,
        evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
          evalGenericMatrix K X gbar (wordToPoly K n₁) a b →
        evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0 →
        wordToPoly K m₁ - wordToPoly K n₁ ∈ idealJ1 K X G)
    {m₁ n₁ : FreeMonoid (X × G)} (hm_len : m₁.toList.length = r' + 1)
    (hm_ml : IsMultilinearWord m₁) (hm_perm : m₁.toList.Perm n₁.toList)
    (hhead : m₁.toList[0]'(by omega) =
      n₁.toList[0]'(by rw [← hm_perm.length_eq, hm_len]; omega))
    {a b : Fin n}
    (heq : evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
      evalGenericMatrix K X gbar (wordToPoly K n₁) a b)
    (hne : evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0) :
    wordToPoly K m₁ - wordToPoly K n₁ ∈ idealJ1 K X G := by
  have hn_len : n₁.toList.length = r' + 1 := hm_perm.length_eq.symm.trans hm_len
  let p₀ := m₁.toList[0]'(by omega)
  let m₂ := FreeMonoid.ofList m₁.toList.tail
  let n₂ := FreeMonoid.ofList n₁.toList.tail
  have hm_ne : m₁.toList ≠ [] := by intro h; simp [h] at hm_len
  rcases List.exists_cons_of_ne_nil hm_ne with ⟨x, xs, hx⟩
  have hm_cons : m₁.toList = p₀ :: m₂.toList := by
    have hp0 : p₀ = x := by simp [p₀, hx]
    have hm2 : m₂.toList = xs := by simp [m₂, hx]
    rw [hx, hp0, hm2]
  have hn_ne : n₁.toList ≠ [] := by intro h; simp [h] at hn_len
  rcases List.exists_cons_of_ne_nil hn_ne with ⟨y, ys, hy⟩
  have hn_cons : n₁.toList = p₀ :: n₂.toList := by
    have hp0 : p₀ = y := by simpa [p₀, hy] using hhead
    have hn2 : n₂.toList = ys := by simp [n₂, hy]
    rw [hy, hp0, hn2]
  have hm_eq : m₁ = FreeMonoid.of p₀ * m₂ := FreeMonoid.ext (by simp [hm_cons])
  have hn_eq : n₁ = FreeMonoid.of p₀ * n₂ := FreeMonoid.ext (by simp [hn_cons])
  have htail := same_entry_tail_of_same_first_var hg p₀ m₂ n₂
    (by simpa [← hm_eq, ← hn_eq] using heq) (by simpa [← hm_eq] using hne)
  have hm₂_len : m₂.toList.length ≤ r' := by
    have h1 := congrArg List.length hm_cons
    simp only [List.length_cons, hm_len] at h1
    omega
  have hm₂_ml : IsMultilinearWord m₂ := by
    rw [isMultilinearWord_iff] at hm_ml ⊢
    rw [hm_cons] at hm_ml
    exact (List.nodup_cons.mp hm_ml).2
  have hm₂_perm : m₂.toList.Perm n₂.toList := by
    classical
    rw [hm_cons, hn_cons] at hm_perm
    rw [List.perm_iff_count]
    intro x
    have hcnt := hm_perm.count_eq x
    simp only [List.count_cons] at hcnt
    omega
  have hih := ih m₂ n₂ hm₂_len hm₂_ml hm₂_perm (singleNextIndex gbar p₀.2 a) b htail.1 htail.2
  rw [hm_eq, hn_eq, wordToPoly_mul, wordToPoly_mul, wordToPoly_of, ← mul_sub]
  exact (idealJ1 K X G).mul_mem_left _ _ hih

private lemma multilinear_eval_sub_mem_idealJ1 {K X G : Type*} [CommRing K] [DecidableEq G]
    [Group G] [Infinite X] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    (r : ℕ) :
    ∀ m₁ n₁ : FreeMonoid (X × G), m₁.toList.length ≤ r →
      IsMultilinearWord m₁ → m₁.toList.Perm n₁.toList → ∀ a b : Fin n,
        evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
          evalGenericMatrix K X gbar (wordToPoly K n₁) a b →
        evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0 →
        wordToPoly K m₁ - wordToPoly K n₁ ∈ idealJ1 K X G := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
  intro m₁ n₁ hmr hm_ml hm_perm a b heq hne
  rcases Nat.eq_zero_or_pos m₁.toList.length with hm0 | hm_pos
  · have hm_nil : m₁.toList = [] := List.eq_nil_of_length_eq_zero hm0
    have hn_nil : n₁.toList = [] :=
      List.eq_nil_of_length_eq_zero (hm_perm.length_eq.symm.trans hm0)
    have hm1 : m₁ = 1 := FreeMonoid.ext hm_nil
    have hn1 : n₁ = 1 := FreeMonoid.ext hn_nil
    rw [hm1, hn1, sub_self]
    exact (idealJ1 K X G).zero_mem
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    have hm_len : m₁.toList.length = r' + 1 := hr'
    have hn_len : n₁.toList.length = r' + 1 := hm_perm.length_eq.symm.trans hm_len
    have ih_r' : ∀ u v : FreeMonoid (X × G), u.toList.length ≤ r' →
        IsMultilinearWord u → u.toList.Perm v.toList → ∀ a' b' : Fin n,
          evalGenericMatrix K X gbar (wordToPoly K u) a' b' =
            evalGenericMatrix K X gbar (wordToPoly K v) a' b' →
          evalGenericMatrix K X gbar (wordToPoly K u) a' b' ≠ 0 →
          wordToPoly K u - wordToPoly K v ∈ idealJ1 K X G :=
      fun u v hu ↦ ih r' (by omega) u v hu
    by_cases hhead : m₁.toList[0]'(by omega) = n₁.toList[0]'(by omega)
    · exact multilinear_case1_step hg ih_r' hm_len hm_ml hm_perm hhead heq hne
    · obtain ⟨hm_cond, hn_cond, _⟩ := genericWordEntryDeg_eq_of_evalGenericMatrix_eq hg heq hne
      have ha_m : a ∈ tupleIndexSet gbar (wordDegTuple m₁) :=
        mem_tupleIndexFinset_iff.mp hm_cond.1
      have ha_n : a ∈ tupleIndexSet gbar (wordDegTuple n₁) :=
        mem_tupleIndexFinset_iff.mp hn_cond.1
      obtain ⟨e, he_let, he_seq⟩ := exists_perm_letters_and_seq_of_eval_eq hg heq hne
      let σ : Equiv.Perm (Fin (r' + 1)) :=
        (finCongr hm_len.symm).trans (e.trans (finCongr hn_len))
      have hσ_let : ∀ j : Fin (r' + 1),
          n₁.toList[j.1]'(by omega) = m₁.toList[(σ.symm j).1]'(by omega) := by
        intro j
        let i : Fin m₁.toList.length := e.symm ((finCongr hn_len).symm j)
        have hσ_symm : (σ.symm j).1 = i.1 := rfl
        have hej : (e i).1 = j.1 := by simp [i]
        have hget := he_let i
        rw [List.get_eq_getElem, List.get_eq_getElem] at hget
        simpa [hσ_symm, hej] using hget
      have hσ_seq : ∀ j : Fin (r' + 1),
          tupleIndexSeq gbar (wordDegTuple n₁) a j.1 =
            tupleIndexSeq gbar (wordDegTuple m₁) a (σ.symm j).1 := by
        intro j
        let i : Fin m₁.toList.length := e.symm ((finCongr hn_len).symm j)
        have hσ_symm : (σ.symm j).1 = i.1 := rfl
        have hej : (e i).1 = j.1 := by simp [i]
        simpa [hσ_symm, hej] using he_seq i
      let k₂ : Fin (r' + 1) := σ (0 : Fin (r' + 1))
      have hk₂_pos : 0 < k₂.1 := by
        by_contra h0
        have hk₂_0 : k₂ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have hcontra := hσ_let k₂
        have h0' : (σ.symm k₂).1 = 0 := by simp [k₂]
        simp only [h0'] at hcontra
        simp only [hk₂_0, Fin.val_zero] at hcontra
        exact hhead hcontra.symm
      let S : Finset (Fin (r' + 1)) :=
        Finset.univ.filter fun u : Fin (r' + 1) ↦ (σ u).1 < k₂.1
      have hS_ne : S.Nonempty := by
        refine ⟨σ.symm 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hk₂_pos
      let u₀ : Fin (r' + 1) := S.min' hS_ne
      have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hS_ne
      have hu₀_lt : (σ u₀).1 < k₂.1 := (Finset.mem_filter.mp hu₀_mem).2
      have hu₀_pos : 0 < u₀.1 := by
        by_contra h0
        have hu₀_0 : u₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hu₀_0] at hu₀_lt
        exact Nat.lt_irrefl _ hu₀_lt
      let t : ℕ := u₀.1 - 1
      have ht_lt : t < r' := by omega
      let tFin : Fin (r' + 1) := ⟨t, by omega⟩
      have htFin_lt : tFin < u₀ := Fin.lt_def.mpr (by dsimp [tFin, t]; omega)
      have htFin_not : tFin ∉ S := fun hm ↦
        not_le_of_gt htFin_lt (Finset.min'_le S tFin hm)
      have hk₂_le : k₂.1 ≤ (σ tFin).1 := by
        by_contra! hlt
        exact htFin_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      let k₁ : ℕ := (σ u₀).1
      let k₃ : ℕ := (σ tFin).1
      have hk₁_lt_k₂ : k₁ < k₂.1 := hu₀_lt
      have hk₂_le_k₃ : k₂.1 ≤ k₃ := hk₂_le
      have hk₃_le_r' : k₃ ≤ r' := Nat.le_of_lt_succ (σ tFin).2
      let A := wordSlice n₁ 1 k₁
      let B := wordSlice n₁ (k₁ + 1) k₂.1
      let C := wordSlice n₁ (k₂.1 + 1) (k₃ + 1)
      let D := wordSlice n₁ (k₃ + 2) (r' + 1)
      have hABCD : A * B * C * D = n₁ := by
        have hAB : A * B = wordSlice n₁ 1 k₂.1 :=
          wordSlice_mul_wordSlice n₁ le_rfl (by omega : 1 ≤ k₁ + 1) hk₁_lt_k₂.le
        have hABC : A * B * C = wordSlice n₁ 1 (k₃ + 1) := by
          rw [hAB]
          exact wordSlice_mul_wordSlice n₁ le_rfl (by omega : 1 ≤ k₂.1 + 1) (by omega)
        rw [hABC]
        have h1 : wordSlice n₁ 1 (k₃ + 1) * D = wordSlice n₁ 1 (r' + 1) :=
          wordSlice_mul_wordSlice n₁ le_rfl (by omega) (by omega)
        rwa [← hn_len, wordSlice_one_length] at h1
      have hseq_k₁ : tupleIndexSeq gbar (wordDegTuple n₁) a k₁ =
          tupleIndexSeq gbar (wordDegTuple m₁) a (t + 1) := by
        have h1 := hσ_seq (σ u₀)
        rw [Equiv.symm_apply_apply] at h1
        simpa [k₁, show u₀.1 = t + 1 by omega] using h1
      have hseq_k₂ : tupleIndexSeq gbar (wordDegTuple n₁) a k₂.1 = a := by
        have h1 := hσ_seq k₂
        rw [show σ.symm k₂ = 0 by simp [k₂]] at h1
        simpa [tupleIndexSeq_zero hg] using h1
      have hseq_k₃1 : gbar (tupleIndexSeq gbar (wordDegTuple n₁) a (k₃ + 1)) =
          gbar (tupleIndexSeq gbar (wordDegTuple m₁) a (t + 1)) := by
        rw [gbar_tupleIndexSeq_succ hg n₁ ha_n (by omega),
          gbar_tupleIndexSeq_succ hg m₁ ha_m (by omega)]
        have hk₃_seq := hσ_seq (σ tFin)
        rw [Equiv.symm_apply_apply] at hk₃_seq
        have hk₃_let := hσ_let (σ tFin)
        simp only [Equiv.symm_apply_apply] at hk₃_let
        have h1 : tupleIndexSeq gbar (wordDegTuple n₁) a k₃ =
            tupleIndexSeq gbar (wordDegTuple m₁) a t := hk₃_seq
        have h2 : (n₁.toList[k₃]'(by omega)).2 = (m₁.toList[t]'(by omega)).2 :=
          congrArg Prod.snd hk₃_let
        rw [h1, h2]
      have hdegA : FreeMonoid.gradedWordDeg G A =
          (gbar a)⁻¹ * gbar (tupleIndexSeq gbar (wordDegTuple m₁) a (t + 1)) := by
        have h1 := gbar_tupleIndexSeq_slice n₁ ha_n le_rfl (by omega : 1 ≤ k₁ + 1) (by omega)
        simpa [A, tupleIndexSeq_zero hg, hseq_k₁] using h1
      have hdegB : FreeMonoid.gradedWordDeg G B = (FreeMonoid.gradedWordDeg G A)⁻¹ := by
        have h1 := gbar_tupleIndexSeq_slice n₁ ha_n (by omega : 1 ≤ k₁ + 1)
          (by omega : k₁ + 1 ≤ k₂.1 + 1) (by omega)
        simp only [Nat.add_sub_cancel, hseq_k₁, hseq_k₂] at h1
        rw [h1, hdegA]
        group
      have hdegC : FreeMonoid.gradedWordDeg G C = FreeMonoid.gradedWordDeg G A := by
        have h1 := gbar_tupleIndexSeq_slice n₁ ha_n (by omega : 1 ≤ k₂.1 + 1)
          (by omega : k₂.1 + 1 ≤ k₃ + 1 + 1) (by omega)
        simp only [Nat.add_sub_cancel, hseq_k₂, hseq_k₃1] at h1
        exact h1.trans hdegA.symm
      let h := FreeMonoid.gradedWordDeg G A
      have hA_mem : wordToPoly K A ∈ FreeAlgebra.gradedGrading K X G (Additive.ofMul h) :=
        wordToPoly_mem_gradedGrading A
      have hB_mem : wordToPoly K B ∈ FreeAlgebra.gradedGrading K X G (Additive.ofMul h⁻¹) := by
        simpa [hdegB] using wordToPoly_mem_gradedGrading B
      have hC_mem : wordToPoly K C ∈ FreeAlgebra.gradedGrading K X G (Additive.ofMul h) := by
        simpa [hdegC] using wordToPoly_mem_gradedGrading C
      have htriple := triple_mul_sub_mem_idealJ1 (K := K) hA_mem hB_mem hC_mem
      let n₁' := C * B * A * D
      have hn_sub : wordToPoly K n₁ - wordToPoly K n₁' ∈ idealJ1 K X G := by
        have hmul := (idealJ1 K X G).mul_mem_right _ (wordToPoly K D) htriple
        simpa [← hABCD, n₁', wordToPoly_mul, sub_mul] using hmul
      have hn'_eval : evalGenericMatrix K X gbar (wordToPoly K n₁') =
          evalGenericMatrix K X gbar (wordToPoly K n₁) := by
        have hmem_T : wordToPoly K n₁ - wordToPoly K n₁' ∈
            gradedTIdeal K X (genericMatrixGrading K X gbar) :=
          idealJ1_le_gradedTIdeal_generic hg hn_sub
        rw [mem_gradedTIdeal_genericMatrixGrading_iff hg, map_sub, sub_eq_zero] at hmem_T
        exact hmem_T.symm
      have hn'_perm : m₁.toList.Perm n₁'.toList := by
        have hperm_abc : (A.toList ++ B.toList ++ C.toList).Perm
            (C.toList ++ B.toList ++ A.toList) := by
          have h1 : (A.toList ++ B.toList ++ C.toList).Perm
              (C.toList ++ (A.toList ++ B.toList)) := List.perm_append_comm
          have h2 : (A.toList ++ B.toList).Perm (B.toList ++ A.toList) := List.perm_append_comm
          have h3 : (C.toList ++ (A.toList ++ B.toList)).Perm
              (C.toList ++ (B.toList ++ A.toList)) := h2.append_left C.toList
          simpa [List.append_assoc] using h1.trans h3
        have hn_n' : n₁.toList.Perm n₁'.toList := by
          rw [← hABCD]
          simpa [n₁', FreeMonoid.toList_mul, List.append_assoc] using
            hperm_abc.append_right D.toList
        exact hm_perm.trans hn_n'
      have hC_len : 0 < C.toList.length := by
        rw [length_wordSlice (by omega) (by omega) (by omega)]
        omega
      have hn'_head : m₁.toList[0]'(by omega) =
          n₁'.toList[0]'(by rw [← hn'_perm.length_eq, hm_len]; omega) := by
        have hC_get : C.toList[0] = n₁.toList[k₂.1]'(by omega) := by
          simp [C, toList_wordSlice]
        have hn'_get : n₁'.toList[0]'(by rw [← hn'_perm.length_eq, hm_len]; omega) =
            C.toList[0] := by
          simp [n₁', FreeMonoid.toList_mul, List.append_assoc, List.getElem_append_left hC_len]
        have hk₂_let : n₁.toList[k₂.1]'(by omega) = m₁.toList[0]'(by omega) := by
          simpa [k₂] using hσ_let k₂
        rw [hn'_get, hC_get, hk₂_let]
      have hm_n' := multilinear_case1_step hg ih_r' hm_len hm_ml hn'_perm hn'_head
        (by rw [hn'_eval, heq]) hne
      have hres := (idealJ1 K X G).add_mem hm_n' ((idealJ1 K X G).neg_mem hn_sub)
      simpa using hres

/-- **Lemma 6.1 (`\label{felipe5.5}`, `main.tex:655-751`)**:
If two monomials $m$ and $n'$ satisfy
$m(A_1, \dots, A_q)_{a,b} = n'(A_1, \dots, A_q)_{a,b} \neq 0$
at the same matrix entry $(a, b)$, then $m - n' \in J_1$. -/
theorem wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq {K X G : Type*} [CommRing K]
    [DecidableEq G] [Group G] [Infinite X] {n : ℕ} {gbar : Fin n → G}
    (hg : Function.Injective gbar) {m n' : FreeMonoid (X × G)} {a b : Fin n}
    (heq : evalGenericMatrix K X gbar (wordToPoly K m) a b =
      evalGenericMatrix K X gbar (wordToPoly K n') a b)
    (hne : evalGenericMatrix K X gbar (wordToPoly K m) a b ≠ 0) :
    wordToPoly K m - wordToPoly K n' ∈ idealJ1 K X G := by
  classical
  have hK : Nontrivial K := nontrivial_of_evalGenericMatrix_ne_zero hne
  obtain ⟨hm_cond, hn_cond, _⟩ := genericWordEntryDeg_eq_of_evalGenericMatrix_eq hg heq hne
  obtain ⟨e, he_let, he_seq⟩ := exists_perm_letters_and_seq_of_eval_eq hg heq hne
  let emb : ℕ → X := Infinite.natEmbedding X
  let r := m.toList.length
  let mlFun : Fin r → X × G := fun i ↦ (emb i.1, (m.toList.get i).2)
  have hml_inj : Function.Injective mlFun := fun i j hij ↦
    Fin.ext ((Infinite.natEmbedding X).injective (congrArg Prod.fst hij))
  let m₁ : FreeMonoid (X × G) := FreeMonoid.ofList ((List.finRange r).map mlFun)
  let n₁ : FreeMonoid (X × G) :=
    FreeMonoid.ofList ((List.finRange n'.toList.length).map fun j ↦ mlFun (e.symm j))
  have hm₁_ml : IsMultilinearWord m₁ := by
    rw [isMultilinearWord_iff, FreeMonoid.toList_ofList]
    exact (List.nodup_finRange r).map hml_inj
  have hm₁_perm : m₁.toList.Perm n₁.toList := by
    rw [FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]
    have hfin_perm : (List.finRange r).Perm ((List.finRange n'.toList.length).map e.symm) := by
      rw [List.perm_iff_count]
      intro i
      have hnd1 : (List.finRange r).Nodup := List.nodup_finRange r
      have hnd2 : ((List.finRange n'.toList.length).map e.symm).Nodup :=
        (List.nodup_finRange _).map e.symm.injective
      have hmem1 : i ∈ List.finRange r := List.mem_finRange i
      have hmem2 : i ∈ (List.finRange n'.toList.length).map e.symm :=
        List.mem_map.mpr ⟨e i, List.mem_finRange _, by simp⟩
      have h1_le := List.nodup_iff_count_le_one.mp hnd1 i
      have h1_pos := List.count_pos_iff.mpr hmem1
      have h2_le := List.nodup_iff_count_le_one.mp hnd2 i
      have h2_pos := List.count_pos_iff.mpr hmem2
      omega
    simpa [Function.comp_def] using hfin_perm.map mlFun
  have hm₁_deg : wordDegTuple m₁ = wordDegTuple m := by
    rw [wordDegTuple_ofList, wordDegTuple_def, List.map_map]
    apply List.ext_getElem
    · simp [r]
    · intro i hi1 hi2
      simp [r, mlFun]
  have hn₁_deg : wordDegTuple n₁ = wordDegTuple n' := by
    rw [wordDegTuple_ofList, wordDegTuple_def, List.map_map]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hj_lt : j < n'.toList.length := by simpa using hj2
      have hlet := he_let (e.symm ⟨j, hj_lt⟩)
      rw [Equiv.apply_symm_apply] at hlet
      simpa [mlFun] using (congrArg Prod.snd hlet).symm
  have hm₁_eval : evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
      genericWordEntryMonomial K gbar m₁.toList a := by
    have hm₁_len : m₁.toList.length = m.toList.length := by simp [m₁, r]
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left]
    rw [hm₁_deg, hm₁_len]
    exact hm_cond
  have hn₁_eval : evalGenericMatrix K X gbar (wordToPoly K n₁) a b =
      genericWordEntryMonomial K gbar n₁.toList a := by
    have hn₁_len : n₁.toList.length = n'.toList.length := by simp [n₁]
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left]
    rw [hn₁_deg, hn₁_len]
    exact hn_cond
  have hdeg_ml : genericWordEntryDeg gbar m₁.toList a =
      genericWordEntryDeg gbar n₁.toList a := by
    rw [genericWordEntryDeg_def, genericWordEntryDeg_def]
    have hlen₁ : m₁.toList.length = r := by simp [m₁]
    have hlen₂ : n₁.toList.length = n'.toList.length := by simp [n₁]
    have hsum₁ : (∑ i : Fin m₁.toList.length, Finsupp.single ((m₁.toList.get i).2,
        (m₁.toList.get i).1, tupleIndexSeq gbar (m₁.toList.map Prod.snd) a i.1) 1) =
        ∑ i : Fin r, Finsupp.single ((mlFun i).2, (mlFun i).1,
          tupleIndexSeq gbar (wordDegTuple m) a i.1) 1 := by
      refine Finset.sum_equiv (finCongr hlen₁) (fun _ ↦ by simp) fun i _ ↦ ?_
      have hseq_eq : tupleIndexSeq gbar (m₁.toList.map Prod.snd) a i.1 =
          tupleIndexSeq gbar (wordDegTuple m) a i.1 := by
        rw [← wordDegTuple_def, hm₁_deg]
      have hget_eq : m₁.toList.get i = mlFun (finCongr hlen₁ i) := by
        simp only [m₁, FreeMonoid.toList_ofList, List.get_eq_getElem, List.getElem_map,
          List.getElem_finRange, Fin.cast_mk]
        exact congrArg mlFun (Fin.ext rfl)
      rw [hget_eq, hseq_eq]
      rfl
    have hsum₂ : (∑ j : Fin n₁.toList.length, Finsupp.single ((n₁.toList.get j).2,
        (n₁.toList.get j).1, tupleIndexSeq gbar (n₁.toList.map Prod.snd) a j.1) 1) =
        ∑ j : Fin n'.toList.length, Finsupp.single ((mlFun (e.symm j)).2, (mlFun (e.symm j)).1,
          tupleIndexSeq gbar (wordDegTuple m) a (e.symm j).1) 1 := by
      refine Finset.sum_equiv (finCongr hlen₂) (fun _ ↦ by simp) fun j _ ↦ ?_
      have hj' := he_seq (e.symm (finCongr hlen₂ j))
      rw [Equiv.apply_symm_apply] at hj'
      have hseq_eq : tupleIndexSeq gbar (n₁.toList.map Prod.snd) a j.1 =
          tupleIndexSeq gbar (wordDegTuple m) a (e.symm (finCongr hlen₂ j)).1 := by
        rw [← wordDegTuple_def, hn₁_deg]
        simpa using hj'
      have hget_eq : n₁.toList.get j = mlFun (e.symm (finCongr hlen₂ j)) := by
        simp only [n₁, FreeMonoid.toList_ofList, List.get_eq_getElem, List.getElem_map,
          List.getElem_finRange, Fin.cast_mk]
        exact congrArg (fun x ↦ mlFun (e.symm x)) (Fin.ext rfl)
      rw [hget_eq, hseq_eq]
    rw [hsum₁, hsum₂]
    exact (Equiv.sum_comp e.symm fun i ↦ Finsupp.single ((mlFun i).2, (mlFun i).1,
      tupleIndexSeq gbar (wordDegTuple m) a i.1) 1).symm
  have hm₁n₁_eq : evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
      evalGenericMatrix K X gbar (wordToPoly K n₁) a b := by
    rw [hm₁_eval, hn₁_eval, genericWordEntryMonomial_def, genericWordEntryMonomial_def, hdeg_ml]
  have hm₁_ne : evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0 := by
    rw [hm₁_eval]
    exact genericWordEntryMonomial_ne_zero gbar m₁.toList a
  have hJ1_ml := multilinear_eval_sub_mem_idealJ1 hg m₁.toList.length m₁ n₁ le_rfl hm₁_ml
    hm₁_perm a b hm₁n₁_eq hm₁_ne
  let v : X × G → FreeAlgebra K (X × G) := fun p ↦
    if h : ∃ i : Fin r, mlFun i = p then FreeAlgebra.ι K (m.toList.get h.choose)
    else FreeAlgebra.ι K p
  have hv : IsGradedValuation (FreeAlgebra.gradedGrading K X G) v := by
    intro x g
    dsimp [v]
    split_ifs with hex
    · have hdeg : (m.toList.get hex.choose).2 = g := by
        have := congrArg Prod.snd hex.choose_spec
        simpa [mlFun] using this
      convert FreeAlgebra.ι_mem_gradedGrading (R := K) (G := G)
        (m.toList.get hex.choose).1 (m.toList.get hex.choose).2
      exact hdeg.symm
    · exact FreeAlgebra.ι_mem_gradedGrading x g
  let φ := FreeAlgebra.liftGradedAlgHom (FreeAlgebra.gradedGrading K X G) v hv
  have himg := (isGradedTIdeal_idealJ1 (K := K) (X := X) G).map_mem φ hJ1_ml
  have hv_ml : ∀ i : Fin r, v (mlFun i) = FreeAlgebra.ι K (m.toList.get i) := by
    intro i
    have hex : ∃ j : Fin r, mlFun j = mlFun i := ⟨i, rfl⟩
    dsimp [v]
    rw [dite_eq_left hex, hml_inj hex.choose_spec]
  have hphi_m : φ (wordToPoly K m₁) = wordToPoly K m := by
    change FreeAlgebra.lift K v (wordToPoly K m₁) = wordToPoly K m
    rw [show m₁ = FreeMonoid.ofList ((List.finRange r).map mlFun) from rfl,
      lift_wordToPoly, FreeMonoid.toList_ofList, List.map_map]
    have hlist : (List.finRange r).map (v ∘ mlFun) = m.toList.map (FreeAlgebra.ι K) := by
      apply List.ext_getElem
      · simp [r]
      · intro i hi1 hi2
        have hi_lt : i < r := by simpa [r] using hi2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.cast_mk]
        simpa [List.get_eq_getElem] using hv_ml ⟨i, hi_lt⟩
    rw [hlist, ← wordToPoly_def]
  have hphi_n : φ (wordToPoly K n₁) = wordToPoly K n' := by
    change FreeAlgebra.lift K v (wordToPoly K n₁) = wordToPoly K n'
    rw [show n₁ = FreeMonoid.ofList ((List.finRange n'.toList.length).map
        fun j ↦ mlFun (e.symm j)) from rfl,
      lift_wordToPoly, FreeMonoid.toList_ofList, List.map_map]
    have hlist :
        (List.finRange n'.toList.length).map (v ∘ fun j ↦ mlFun (e.symm j)) =
          n'.toList.map (FreeAlgebra.ι K) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        have hj_lt : j < n'.toList.length := by simpa using hj2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.cast_mk]
        rw [hv_ml (e.symm ⟨j, hj_lt⟩)]
        have hlet := he_let (e.symm ⟨j, hj_lt⟩)
        rw [Equiv.apply_symm_apply] at hlet
        simpa [List.get_eq_getElem] using congrArg (FreeAlgebra.ι K) hlet.symm
    rw [hlist, ← wordToPoly_def]
  rw [map_sub, hphi_m, hphi_n] at himg
  exact himg

end Lemma61

/-! ### 2. Lemmas 6.2–6.3, shared reduction, and Cor. 6.4 -/

section Lemma62And63

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

omit [DecidableEq G] in
/-- For a finite group `G` of order `n` and injective `gbar : Fin n → G`, `tupleIndexSet gbar l`
is all of `Fin n`. -/
theorem tupleIndexSet_eq_univ_of_fintype [Fintype G] {gbar : Fin n → G}
    (hg : Function.Injective gbar) (hcard : Fintype.card G = n) (l : List G) :
    tupleIndexSet gbar l = Set.univ := by
  have hsurj : Function.Surjective gbar :=
    ((Fintype.bijective_iff_injective_and_card gbar).mpr
      ⟨hg, by rw [Fintype.card_fin, hcard]⟩).2
  ext k
  simp only [mem_tupleIndexSet_iff, Set.mem_univ, iff_true]
  intro i _
  rcases hsurj (gbar k * (l.take i).prod) with ⟨j, hj⟩
  exact ⟨j, hj⟩

/-- **Lemma 6.2 (`\label{silva2}`, `main.tex:753-772`)** for $R$:
if `G` is a finite group of order `n`, then $R$ satisfies no $G$-graded monomial identity. -/
theorem wordToPoly_notMem_gradedTIdeal_generic_of_fintype [Fintype G] [Nontrivial K]
    {gbar : Fin n → G} (hg : Function.Injective gbar) (hcard : Fintype.card G = n)
    (w : FreeMonoid (X × G)) :
    wordToPoly K w ∉ gradedTIdeal K X (genericMatrixGrading K X gbar) := by
  rw [wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty hg,
    tupleIndexSet_eq_univ_of_fintype hg hcard]
  have hpos : 0 < n := hcard ▸ Fintype.card_pos
  have hne : (Set.univ : Set (Fin n)).Nonempty := ⟨⟨0, hpos⟩, Set.mem_univ _⟩
  exact hne.ne_empty

omit [DecidableEq G] in
/-- **Lemma 6.2 (`\label{silva2}`, `main.tex:753-772`)** for $M_n(K)$:
if `G` is a finite group of order `n`, then $M_n(K)$ satisfies no $G$-graded monomial identity. -/
theorem wordToPoly_notMem_gradedTIdeal_matrix_of_fintype [Fintype G] [Nontrivial K]
    {gbar : Fin n → G} (hg : Function.Injective gbar) (hcard : Fintype.card G = n)
    (w : FreeMonoid (X × G)) :
    wordToPoly K w ∉ gradedTIdeal K X (elementaryGrading K K gbar) := by
  classical
  rw [← wordToPoly_mem_gradedTIdeal_generic_iff_matrix hg]
  exact wordToPoly_notMem_gradedTIdeal_generic_of_fintype hg hcard w

private lemma algebraMap_genericMatrixSubalgebra_injective [NeZero n] (gbar : Fin n → G) :
    Function.Injective (algebraMap K (genericMatrixSubalgebra K X gbar)) := by
  intro c₁ c₂ heq
  have h00 := congr_fun (congr_fun (congrArg Subtype.val heq) 0) 0
  have hval : ∀ c : K,
      ((algebraMap K (genericMatrixSubalgebra K X gbar) c :
        Matrix (Fin n) (Fin n) (Omega K X G n)) 0 0).coeff 0 = c := by
    intro c
    change ((algebraMap K (Matrix (Fin n) (Fin n) (Omega K X G n)) c) 0 0).coeff 0 = c
    simp [Algebra.algebraMap_eq_smul_one]
  have h00c := congrArg (fun P : Omega K X G n ↦ P.coeff 0) h00
  rw [hval c₁, hval c₂] at h00c
  exact h00c

/-- **Shared minimal-support reduction** for Lemmas 6.3, 6.7, and Theorem 6.9:
if `I` is a two-sided ideal with `idealJ1 K X G ≤ I ≤ T_G(R)` containing every non-empty monomial
identity of $R$, then $T_G(R) = I$. -/
theorem gradedTIdeal_eq_of_monomials_subset [NeZero n] [Infinite X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {I : TwoSidedIdeal (FreeAlgebra K (X × G))}
    (hJ1_le : idealJ1 K X G ≤ I)
    (hI_le : I ≤ gradedTIdeal K X (genericMatrixGrading K X gbar))
    (hmono : ∀ w : FreeMonoid (X × G), w ≠ 1 →
      wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) → wordToPoly K w ∈ I) :
    gradedTIdeal K X (genericMatrixGrading K X gbar) = I := by
  classical
  refine le_antisymm ?_ hI_le
  let P : ℕ → Prop := fun q ↦
    ∀ f : FreeAlgebra K (X × G),
      (equivMonoidAlgebraFreeMonoid f).coeff.support.card ≤ q →
      f ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) → f ∈ I
  suffices hP : ∀ q : ℕ, P q by
    intro f hf
    exact hP (equivMonoidAlgebraFreeMonoid f).coeff.support.card f le_rfl hf
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
  intro f hcard hf
  set supp := (equivMonoidAlgebraFreeMonoid f).coeff.support
  rcases supp.eq_empty_or_nonempty with hempty | ⟨m₁, hm₁_supp⟩
  · have hf0 : f = 0 := by
      apply FreeAlgebra.ext
      intro w
      rw [wordCoeff_zero, wordCoeff_def, ← Finsupp.notMem_support_iff]
      change w ∉ supp
      rw [hempty]
      exact Finset.notMem_empty w
    rw [hf0]
    exact I.zero_mem
  · have h1_not_supp : (1 : FreeMonoid (X × G)) ∉ supp := by
      intro h1
      have h0 := evalZeroAlgHom_eq_zero_of_satisfiesGradedPoly
        (algebraMap_genericMatrixSubalgebra_injective (K := K) (X := X) gbar)
        (mem_gradedTIdeal_iff.mp hf)
      rw [evalZeroAlgHom_eq_wordCoeff_one, wordCoeff_def] at h0
      exact Finsupp.mem_support_iff.mp h1 h0
    have hm₁_ne : m₁ ≠ 1 := fun h ↦ h1_not_supp (h ▸ hm₁_supp)
    set c₁ := wordCoeff f m₁
    have hc₁_ne : c₁ ≠ 0 := by
      simpa [c₁, wordCoeff_def] using Finsupp.mem_support_iff.mp hm₁_supp
    have smul_mem_I : ∀ (c : K) {g : FreeAlgebra K (X × G)}, g ∈ I → c • g ∈ I := by
      intro c g hgI
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ _ hgI
    by_cases hm₁_mem : wordToPoly K m₁ ∈ gradedTIdeal K X (genericMatrixGrading K X gbar)
    · have hm₁_I : wordToPoly K m₁ ∈ I := hmono m₁ hm₁_ne hm₁_mem
      let h := f - c₁ • wordToPoly K m₁
      have hh_mem : h ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) :=
        (gradedTIdeal K X (genericMatrixGrading K X gbar)).sub_mem hf
          (hI_le (smul_mem_I c₁ hm₁_I))
      have hh_supp : (equivMonoidAlgebraFreeMonoid h).coeff.support ⊆ supp.erase m₁ := by
        intro w hw
        rw [Finsupp.mem_support_iff, ← wordCoeff_def] at hw
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · rintro rfl
          apply hw
          simp [h, c₁, wordCoeff_sub, wordCoeff_smul]
        · by_contra hnot
          apply hw
          have hwm₁ : w ≠ m₁ := fun heq ↦ hnot (heq ▸ hm₁_supp)
          have hfw : wordCoeff f w = 0 := by
            rw [wordCoeff_def]
            exact Finsupp.notMem_support_iff.mp hnot
          simp [h, wordCoeff_sub, wordCoeff_smul, hfw, wordCoeff_wordToPoly,
            show w.toList ≠ m₁.toList from fun hl ↦ hwm₁ (FreeMonoid.ext hl)]
      have hh_card : (equivMonoidAlgebraFreeMonoid h).coeff.support.card < supp.card :=
        lt_of_le_of_lt (Finset.card_le_card hh_supp) (Finset.card_erase_lt_of_mem hm₁_supp)
      have hh_I := ih (equivMonoidAlgebraFreeMonoid h).coeff.support.card
        (lt_of_lt_of_le hh_card hcard) h le_rfl hh_mem
      have hsum : f = h + c₁ • wordToPoly K m₁ := by simp [h]
      rw [hsum]
      exact I.add_mem hh_I (smul_mem_I c₁ hm₁_I)
    · have hm₁_eval : evalGenericMatrix K X gbar (wordToPoly K m₁) ≠ 0 := by
        rw [ne_eq, ← mem_gradedTIdeal_genericMatrixGrading_iff hg]
        exact hm₁_mem
      have hex_ab : ∃ a b : Fin n, evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0 := by
        by_contra! hall
        exact hm₁_eval (Matrix.ext fun a b ↦ hall a b)
      rcases hex_ab with ⟨a, b, hab⟩
      have hm₁_cond : a ∈ tupleIndexFinset gbar (wordDegTuple m₁) ∧
          tupleIndexSeq gbar (wordDegTuple m₁) a m₁.toList.length = b := by
        by_contra hnot
        rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot] at hab
        exact hab rfl
      set d₁ := genericWordEntryDeg gbar m₁.toList a
      have hm₁_entry : evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
          MvPolynomial.monomial d₁ 1 := by
        rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm₁_cond,
          genericWordEntryMonomial_def]
      have hf_zero : (evalGenericMatrix K X gbar f a b).coeff d₁ = 0 := by
        rw [mem_gradedTIdeal_genericMatrixGrading_iff hg] at hf
        rw [hf, Matrix.zero_apply, AddMonoidAlgebra.coeff_zero]
        rfl
      have hf_expand : f = ∑ w ∈ supp, wordCoeff f w • wordToPoly K w := by
        simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι f
      have hf_coeff_sum :
          (∑ w ∈ supp,
            wordCoeff f w * (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d₁) = 0 := by
        rw [← hf_zero]
        conv_rhs => rw [hf_expand]
        rw [map_sum, Matrix.sum_apply, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_smul, Matrix.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [← Finset.add_sum_erase supp _ hm₁_supp] at hf_coeff_sum
      have hm₁_coeff : wordCoeff f m₁ *
          (evalGenericMatrix K X gbar (wordToPoly K m₁) a b).coeff d₁ = c₁ := by
        rw [hm₁_entry, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
      have hrest_ne :
          (∑ w ∈ supp.erase m₁,
            wordCoeff f w * (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d₁) ≠ 0 := by
        intro hz
        rw [hm₁_coeff, hz, add_zero] at hf_coeff_sum
        exact hc₁_ne hf_coeff_sum
      obtain ⟨m₂, hm₂_mem, hm₂_term_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest_ne
      have hm₂_coeff_ne : (evalGenericMatrix K X gbar (wordToPoly K m₂) a b).coeff d₁ ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hm₂_term_ne
        exact hm₂_term_ne rfl
      have hm₂_cond : a ∈ tupleIndexFinset gbar (wordDegTuple m₂) ∧
          tupleIndexSeq gbar (wordDegTuple m₂) a m₂.toList.length = b := by
        by_contra hnot
        rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot,
          AddMonoidAlgebra.coeff_zero] at hm₂_coeff_ne
        exact hm₂_coeff_ne rfl
      have hm₂_d_eq : genericWordEntryDeg gbar m₂.toList a = d₁ := by
        by_contra hne
        rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm₂_cond,
          genericWordEntryMonomial_def, MvPolynomial.coeff_monomial,
          ite_eq_right hne] at hm₂_coeff_ne
        exact hm₂_coeff_ne rfl
      have hm₁m₂_eq : evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
          evalGenericMatrix K X gbar (wordToPoly K m₂) a b := by
        rw [hm₁_entry, evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm₂_cond,
          genericWordEntryMonomial_def, hm₂_d_eq]
      have hm₁m₂_J1 := wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq hg hm₁m₂_eq hab
      have hm₁m₂_I : wordToPoly K m₁ - wordToPoly K m₂ ∈ I := hJ1_le hm₁m₂_J1
      let h := f - c₁ • (wordToPoly K m₁ - wordToPoly K m₂)
      have hh_mem : h ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) :=
        (gradedTIdeal K X (genericMatrixGrading K X gbar)).sub_mem hf
          (hI_le (smul_mem_I c₁ hm₁m₂_I))
      have hm₂_ne_m₁ : m₂ ≠ m₁ := (Finset.mem_erase.mp hm₂_mem).1
      have hm₂_supp : m₂ ∈ supp := (Finset.mem_erase.mp hm₂_mem).2
      have hne_list : m₁.toList ≠ m₂.toList := fun hl ↦ hm₂_ne_m₁ (FreeMonoid.ext hl.symm)
      have hh_supp : (equivMonoidAlgebraFreeMonoid h).coeff.support ⊆ supp.erase m₁ := by
        intro w hw
        rw [Finsupp.mem_support_iff, ← wordCoeff_def] at hw
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · rintro rfl
          apply hw
          simp [h, c₁, wordCoeff_sub, wordCoeff_smul, wordCoeff_wordToPoly, hne_list]
        · by_contra hnot
          apply hw
          have hwm₁ : w ≠ m₁ := fun heq ↦ hnot (heq ▸ hm₁_supp)
          have hwm₂ : w ≠ m₂ := fun heq ↦ hnot (heq ▸ hm₂_supp)
          have hfw : wordCoeff f w = 0 := by
            rw [wordCoeff_def]
            exact Finsupp.notMem_support_iff.mp hnot
          simp [h, wordCoeff_sub, wordCoeff_smul, hfw, wordCoeff_wordToPoly,
            show w.toList ≠ m₁.toList from fun hl ↦ hwm₁ (FreeMonoid.ext hl),
            show w.toList ≠ m₂.toList from fun hl ↦ hwm₂ (FreeMonoid.ext hl)]
      have hh_card : (equivMonoidAlgebraFreeMonoid h).coeff.support.card < supp.card :=
        lt_of_le_of_lt (Finset.card_le_card hh_supp) (Finset.card_erase_lt_of_mem hm₁_supp)
      have hh_I := ih (equivMonoidAlgebraFreeMonoid h).coeff.support.card
        (lt_of_lt_of_le hh_card hcard) h le_rfl hh_mem
      have hsum : f = h + c₁ • (wordToPoly K m₁ - wordToPoly K m₂) := by simp [h]
      rw [hsum]
      exact I.add_mem hh_I (smul_mem_I c₁ hm₁m₂_I)

/-- **Lemma 6.3 (`\label{felipe6}`, `main.tex:774-802`)**:
If $R$ does not satisfy any non-empty monomial identity, then $T_G(R) = J_1$. -/
theorem gradedTIdeal_generic_eq_idealJ1_of_no_monomial [NeZero n] [Infinite X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    (hnomono : ∀ w : FreeMonoid (X × G), w ≠ 1 →
      wordToPoly K w ∉ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    gradedTIdeal K X (genericMatrixGrading K X gbar) = idealJ1 K X G :=
  gradedTIdeal_eq_of_monomials_subset hg le_rfl (idealJ1_le_gradedTIdeal_generic hg)
    fun w hw hmem ↦ False.elim (hnomono w hw hmem)

/-- **Corollary 6.4 (`main.tex:804-819`)** for $R$ with the canonical $\mathbb{Z}_n$-grading. -/
theorem gradedTIdeal_generic_zmodCanonical_eq_idealJ1 [Nontrivial K] [Infinite X] [NeZero n] :
    gradedTIdeal K X (genericMatrixGrading K X (zmodCanonicalTuple n)) =
      idealJ1 K X (Multiplicative (ZMod n)) := by
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  exact gradedTIdeal_generic_eq_idealJ1_of_no_monomial (injective_zmodCanonicalTuple n)
    fun w _ ↦ wordToPoly_notMem_gradedTIdeal_generic_of_fintype
      (injective_zmodCanonicalTuple n) hcard w

/-- **Corollary 6.4 (`main.tex:804-819`)**:
Over an infinite integral domain $K$, the $\mathbb{Z}_n$-graded polynomial identities of
$M_n(K)$ (with the canonical $\mathbb{Z}_n$-grading) are generated as a $T_{\mathbb{Z}_n}$-ideal
by `(1)` and `(2)` (`idealJ1`). -/
theorem gradedTIdeal_zmodCanonicalGrading_eq_idealJ1 [IsDomain K] [Infinite K] [Infinite X]
    [NeZero n] :
    gradedTIdeal K X (zmodCanonicalGrading K K n) = idealJ1 K X (Multiplicative (ZMod n)) := by
  rw [gradedTIdeal_matrix_eq_generic (injective_zmodCanonicalTuple n)]
  exact gradedTIdeal_generic_zmodCanonical_eq_idealJ1

/-- **Corollary 6.4 (`main.tex:804-819`)** (explicit generators `(1)` and `(2)`):
over an infinite integral domain $K$, $T_{\mathbb{Z}_n}(M_n(K))$ is generated as a
$T_{\mathbb{Z}_n}$-ideal by `(1)` and `(2)`. -/
theorem gradedTIdeal_zmodCanonicalGrading_eq_span [IsDomain K] [Infinite K] [Infinite X]
    [NeZero n] :
    gradedTIdeal K X (zmodCanonicalGrading K K n) =
      gradedTIdealSpan K
        (commNeutralGenSet K X (Multiplicative (ZMod n)) ∪
          commTripleGenSet K X (Multiplicative (ZMod n))) := by
  rw [gradedTIdeal_zmodCanonicalGrading_eq_idealJ1, idealJ1_def]

end Lemma62And63

/-! ### 3. Type 1-monomials for $\mathbb{Z}$-gradings (Lemma 6.5, Cor. 6.6), Lemma 6.7, Cor. 6.8
-/

section ZGradingAndSilvasThree

variable {K X : Type*} [CommRing K] {n : ℕ}

private lemma mem_gradingSupport_intCanonical_iff [Nontrivial K] (h : Multiplicative ℤ) :
    h ∈ gradingSupport (intCanonicalGrading K K n) ↔
      ∃ i j : Fin n, (j.1 : ℤ) - (i.1 : ℤ) = Multiplicative.toAdd h := by
  rw [mem_gradingSupport_elementaryGrading_iff]
  refine exists₂_congr fun i j ↦ ?_
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv,
    intCanonicalTuple_def, intCanonicalTuple_def, toAdd_ofAdd, toAdd_ofAdd,
    neg_add_eq_sub]

private lemma exists_seq_intCanonical_of_isTypeOneMonomial [Nontrivial K]
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hw1 : IsTypeOneMonomial (gradingSupport (intCanonicalGrading K K n)) w) (hw_ne : w ≠ 1) :
    ∃ r : ℕ → Fin n, ∀ (k : ℕ) (hk : k < w.toList.length),
      ((r (k + 1)).1 : ℤ) - ((r k).1 : ℤ) = Multiplicative.toAdd (w.toList[k].2) := by
  have hlen_pos : 0 < w.toList.length := by
    cases h : w.toList with
    | nil => exact absurd (FreeMonoid.ext h) hw_ne
    | cons _ _ => simp
  have hn_pos : 0 < n := by
    have hp := mem_of_mem_toList_of_isTypeOneMonomial hw1 (List.getElem_mem hlen_pos)
    rw [mem_gradingSupport_intCanonical_iff] at hp
    rcases hp with ⟨i, _, _⟩
    exact Fin.pos i
  let S : ℕ → ℤ := fun k ↦
    Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ) (wordSlice w 1 k))
  have hS_diff : ∀ i j : ℕ, i < j → j ≤ w.toList.length →
      ∃ a b : Fin n, (b.1 : ℤ) - (a.1 : ℤ) = S j - S i := by
    intro i j hij hj
    have hmul : wordSlice w 1 i * wordSlice w (i + 1) j = wordSlice w 1 j :=
      wordSlice_mul_wordSlice w le_rfl (by omega) hij.le
    have hdeg_sum : S j - S i =
        Multiplicative.toAdd
          (FreeMonoid.gradedWordDeg (Multiplicative ℤ) (wordSlice w (i + 1) j)) := by
      dsimp [S]
      rw [← hmul, map_mul, toAdd_mul, add_sub_cancel_left]
    have hsub_ne : wordSlice w (i + 1) j ≠ 1 :=
      wordSlice_ne_one (by omega) (by omega) hj
    have hmem := (isTypeOneMonomial_iff.mp hw1) (wordSlice w (i + 1) j)
      (isSubword_wordSlice w (i + 1) j) hsub_ne
    rw [mem_gradingSupport_intCanonical_iff, ← hdeg_sum] at hmem
    exact hmem
  let T : Finset ℤ := (Finset.range (w.toList.length + 1)).image S
  have hT_ne : T.Nonempty := ⟨S 0, Finset.mem_image_of_mem S (Finset.mem_range.mpr (by omega))⟩
  let m₀ : ℤ := T.min' hT_ne
  have hm₀_mem : m₀ ∈ T := Finset.min'_mem T hT_ne
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.mem_image.mp hm₀_mem
  have hk₀_le : k₀ ≤ w.toList.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk₀_mem)
  have hbounds : ∀ k ≤ w.toList.length, 0 ≤ S k - m₀ ∧ S k - m₀ < n := by
    intro k hk
    have hle : m₀ ≤ S k := Finset.min'_le T (S k)
      (Finset.mem_image_of_mem S (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    refine ⟨sub_nonneg.mpr hle, ?_⟩
    rcases lt_trichotomy k₀ k with hlt | rfl | hgt
    · obtain ⟨a, b, hab⟩ := hS_diff k₀ k hlt hk
      rw [← hk₀_eq, ← hab]
      have ha : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
      have hb : (b.1 : ℤ) < n := Int.ofNat_lt.mpr b.2
      omega
    · rw [← hk₀_eq, sub_self]
      exact Int.natCast_pos.mpr hn_pos
    · obtain ⟨a, b, hab⟩ := hS_diff k k₀ hgt hk₀_le
      have hsub : S k - m₀ = (a.1 : ℤ) - (b.1 : ℤ) := by
        rw [← hk₀_eq]
        omega
      rw [hsub]
      have ha : (a.1 : ℤ) < n := Int.ofNat_lt.mpr a.2
      have hb : (0 : ℤ) ≤ b.1 := Int.natCast_nonneg _
      omega
  let r : ℕ → Fin n := fun k ↦
    if hk : k ≤ w.toList.length then ⟨(S k - m₀).toNat, by have := hbounds k hk; omega⟩
    else ⟨0, hn_pos⟩
  refine ⟨r, fun k hk ↦ ?_⟩
  have hle₁ : k ≤ w.toList.length := hk.le
  have hle₂ : k + 1 ≤ w.toList.length := hk
  have hr₁ : ((r k).1 : ℤ) = S k - m₀ := by
    simp only [r, dite_eq_left hle₁]
    have := (hbounds k hle₁).1
    omega
  have hr₂ : ((r (k + 1)).1 : ℤ) = S (k + 1) - m₀ := by
    simp only [r, dite_eq_left hle₂]
    have := (hbounds (k + 1) hle₂).1
    omega
  have hslice : wordSlice w 1 k * wordSlice w (k + 1) (k + 1) = wordSlice w 1 (k + 1) :=
    wordSlice_mul_wordSlice w le_rfl (by omega) (by omega)
  have hsing : wordSlice w (k + 1) (k + 1) = FreeMonoid.of (w.toList[k]) := by
    simpa using wordSlice_singleton (w := w) (k := k + 1) (by omega) hk
  have hS_step : S (k + 1) - S k = Multiplicative.toAdd (w.toList[k].2) := by
    dsimp [S]
    rw [← hslice, hsing, map_mul, FreeMonoid.gradedWordDeg_of, toAdd_mul, add_sub_cancel_left]
  rw [hr₁, hr₂]
  omega

/-- **Lemma 6.5 (`main.tex:825-829`)**:
Any multilinear non-empty Type 1-monomial for `intCanonicalGrading K K n` does not belong to
$T_{\mathbb{Z}}(M_n(K))$. -/
theorem wordToPoly_notMem_gradedTIdeal_intCanonical_of_multilinear [Nontrivial K]
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hw1 : IsTypeOneMonomial (gradingSupport (intCanonicalGrading K K n)) w)
    (hw_ml : IsMultilinearWord w) (hw_ne : w ≠ 1) :
    wordToPoly K w ∉ gradedTIdeal K X (intCanonicalGrading K K n) := by
  classical
  obtain ⟨r, hr⟩ := exists_seq_intCanonical_of_isTypeOneMonomial hw1 hw_ne
  let v : X × Multiplicative ℤ → Matrix (Fin n) (Fin n) K := fun p ↦
    if h : ∃ k : Fin w.toList.length, w.toList[k.1] = p then
      Matrix.single (r h.choose.1) (r (h.choose.1 + 1)) 1
    else 0
  have hv : IsGradedValuation (intCanonicalGrading K K n) v := by
    intro x g
    dsimp [v]
    split_ifs with hex
    · have hdeg : (intCanonicalTuple n (r hex.choose.1))⁻¹ *
          intCanonicalTuple n (r (hex.choose.1 + 1)) = g := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_inv, intCanonicalTuple_def, intCanonicalTuple_def,
          toAdd_ofAdd, toAdd_ofAdd, neg_add_eq_sub, hr hex.choose.1 hex.choose.2,
          congrArg Prod.snd hex.choose_spec]
      have hmem := single_mem_elementaryGrading (K := K) (intCanonicalTuple n)
        (r hex.choose.1) (r (hex.choose.1 + 1)) (1 : K)
      rwa [hdeg] at hmem
    · exact (intCanonicalGrading K K n _).zero_mem
  have hv_k : ∀ k : Fin w.toList.length,
      v (w.toList[k.1]) = Matrix.single (r k.1) (r (k.1 + 1)) 1 := by
    intro k
    have hex : ∃ j : Fin w.toList.length, w.toList[j.1] = w.toList[k.1] := ⟨k, rfl⟩
    dsimp [v]
    rw [dite_eq_left hex]
    have hnd : w.toList.Nodup := isMultilinearWord_iff.mp hw_ml
    have hj_eq : hex.choose = k := (List.nodup_iff_injective_getElem.mp hnd) hex.choose_spec
    rw [hj_eq]
  have hprod : ∀ m : ℕ, 1 ≤ m → m ≤ w.toList.length →
      ((w.toList.take m).map v).prod = Matrix.single (r 0) (r m) (1 : K) := by
    intro m hm1 hm_le
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.take_add_one, List.map_append, List.prod_append, List.getElem?_eq_getElem hm_le,
        Option.toList_some, List.map_singleton, List.prod_singleton,
        show v w.toList[m] = Matrix.single (r m) (r (m + 1)) 1 from hv_k ⟨m, hm_le⟩]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · rw [ih hm_pos (Nat.le_of_lt hm_le), Matrix.single_mul_single_same, one_mul]
  intro hmem
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff] at hmem
  have h0 := hmem v hv
  have hlen_pos : 1 ≤ w.toList.length := by
    cases h : w.toList with
    | nil => exact absurd (FreeMonoid.ext h) hw_ne
    | cons _ _ => simp
  have heval : FreeAlgebra.lift K v (wordToPoly K w) =
      Matrix.single (r 0) (r w.toList.length) (1 : K) := by
    rw [lift_wordToPoly]
    simpa using hprod w.toList.length hlen_pos le_rfl
  rw [heval] at h0
  have h10 : (1 : K) = 0 := by
    simpa using congr_fun (congr_fun h0 (r 0)) (r w.toList.length)
  exact one_ne_zero h10

/-- Non-empty `tupleIndexSet` for a Type 1-monomial under the canonical $\mathbb{Z}$-grading. -/
theorem tupleIndexSet_intCanonical_nonempty_of_isTypeOneMonomial [Nontrivial K]
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hw1 : IsTypeOneMonomial (gradingSupport (intCanonicalGrading K K n)) w) (hw_ne : w ≠ 1) :
    (tupleIndexSet (intCanonicalTuple n) (wordDegTuple w)).Nonempty := by
  obtain ⟨r, hr⟩ := exists_seq_intCanonical_of_isTypeOneMonomial hw1 hw_ne
  refine ⟨r 0, ?_⟩
  rw [mem_tupleIndexSet_iff]
  intro i hi
  rw [length_wordDegTuple] at hi
  refine ⟨r i, ?_⟩
  apply Multiplicative.toAdd.injective
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < w.toList.length := hi
    have ih' := ih hi'.le
    simp only [toAdd_mul, intCanonicalTuple_def, toAdd_ofAdd, wordDegTuple_def] at ih' ⊢
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi'),
      Option.toList_some, List.prod_append, List.prod_singleton, List.getElem_map,
      toAdd_mul, ← add_assoc, ← ih', ← hr i hi']
    ring

/-- **Corollary 6.6 (`\label{felipe7}`, `main.tex:831-834`)** for $R$:
no non-empty Type 1-monomial for the canonical $\mathbb{Z}$-grading belongs to
$T_{\mathbb{Z}}(R)$. -/
theorem wordToPoly_notMem_gradedTIdeal_generic_intCanonical [Nontrivial K]
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hw1 : IsTypeOneMonomial (gradingSupport (intCanonicalGrading K K n)) w) (hw_ne : w ≠ 1) :
    wordToPoly K w ∉ gradedTIdeal K X (genericMatrixGrading K X (intCanonicalTuple n)) := by
  rw [wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty
    (injective_intCanonicalTuple n)]
  exact (tupleIndexSet_intCanonical_nonempty_of_isTypeOneMonomial hw1 hw_ne).ne_empty

/-- **Corollary 6.6 (`\label{felipe7}`, `main.tex:831-834`)** for $M_n(K)$:
no non-empty Type 1-monomial for `intCanonicalGrading K K n` belongs to
$T_{\mathbb{Z}}(M_n(K))$. -/
theorem wordToPoly_notMem_gradedTIdeal_intCanonical [Nontrivial K]
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hw1 : IsTypeOneMonomial (gradingSupport (intCanonicalGrading K K n)) w) (hw_ne : w ≠ 1) :
    wordToPoly K w ∉ gradedTIdeal K X (intCanonicalGrading K K n) := by
  rw [← wordToPoly_mem_gradedTIdeal_generic_iff_matrix (injective_intCanonicalTuple n)]
  exact wordToPoly_notMem_gradedTIdeal_generic_intCanonical hw1 hw_ne

/-- **Lemma 6.7 (`\label{silva3}`, `main.tex:839-842`)**:
If $R$ does not satisfy any non-empty Type 1-monomial identity, then $T_G(R) = J$. -/
theorem gradedTIdeal_generic_eq_idealJ_of_no_typeOne {G : Type*} [DecidableEq G] [Group G]
    [NeZero n] [Infinite X] {gbar : Fin n → G} (hg : Function.Injective gbar)
    (hnot1 : ∀ w : FreeMonoid (X × G), w ≠ 1 →
      IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w →
      wordToPoly K w ∉ gradedTIdeal K X (genericMatrixGrading K X gbar)) :
    gradedTIdeal K X (genericMatrixGrading K X gbar) = idealJ K X gbar := by
  refine gradedTIdeal_eq_of_monomials_subset hg (idealJ1_le_idealJ gbar)
    (idealJ_le_gradedTIdeal_generic hg) fun w hw hmem ↦ ?_
  by_cases hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w
  · exact False.elim (hnot1 w hw hw1 hmem)
  · exact wordToPoly_mem_idealJ_of_not_isTypeOneMonomial hw1

/-- Explicit characterization of the degree-zero component generator set `(3)` for
`intCanonicalGrading K K n`: `x_1` with `n ≤ |α(x_1)|`. -/
theorem zeroComponentGenSet_intCanonicalGrading_eq [Nontrivial K] :
    zeroComponentGenSet K X (intCanonicalGrading K K n) =
      {f | ∃ (x : X) (h : Multiplicative ℤ),
        n ≤ (Multiplicative.toAdd h).natAbs ∧ f = FreeAlgebra.ι K (x, h)} := by
  ext f
  simp only [mem_zeroComponentGenSet_iff, Set.mem_ofPred_eq]
  have hiff : ∀ h : Multiplicative ℤ,
      intCanonicalGrading K K n (Additive.ofMul h) = ⊥ ↔
        n ≤ (Multiplicative.toAdd h).natAbs := by
    intro h
    rw [← not_ne_iff, ← mem_gradingSupport_iff, mem_gradingSupport_intCanonical_iff]
    suffices hsupp : (∃ i j : Fin n, (j.1 : ℤ) - (i.1 : ℤ) = Multiplicative.toAdd h) ↔
        (Multiplicative.toAdd h).natAbs < n by
      rw [hsupp, not_lt]
    constructor
    · rintro ⟨i, j, hij⟩
      have hi : (i.1 : ℤ) < n := Int.ofNat_lt.mpr i.2
      have hj : (j.1 : ℤ) < n := Int.ofNat_lt.mpr j.2
      have hi0 : (0 : ℤ) ≤ i.1 := Int.natCast_nonneg _
      have hj0 : (0 : ℤ) ≤ j.1 := Int.natCast_nonneg _
      omega
    · intro hlt
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlt
      by_cases hnonneg : 0 ≤ Multiplicative.toAdd h
      · refine ⟨⟨0, hn⟩, ⟨(Multiplicative.toAdd h).natAbs, hlt⟩, ?_⟩
        simp [Int.natAbs_of_nonneg hnonneg]
      · refine ⟨⟨(Multiplicative.toAdd h).natAbs, hlt⟩, ⟨0, hn⟩, ?_⟩
        have hneg : Multiplicative.toAdd h < 0 := lt_of_not_ge hnonneg
        simp [Int.ofNat_natAbs_of_nonpos hneg.le]
  simp only [hiff]

/-- **Corollary 6.8 (`main.tex:844-862`)** (ideal $J$ form):
over an infinite integral domain $K$, $T_{\mathbb{Z}}(M_n(K)) = J$. -/
theorem gradedTIdeal_intCanonicalGrading_eq_idealJ [IsDomain K] [Infinite K] [Infinite X]
    [NeZero n] :
    gradedTIdeal K X (intCanonicalGrading K K n) = idealJ K X (intCanonicalTuple n) := by
  rw [gradedTIdeal_matrix_eq_generic (injective_intCanonicalTuple n)]
  refine gradedTIdeal_generic_eq_idealJ_of_no_typeOne (injective_intCanonicalTuple n)
    fun w hw hw1 hmem ↦ ?_
  rw [gradingSupport_genericMatrixGrading_eq] at hw1
  rw [wordToPoly_mem_gradedTIdeal_generic_iff_matrix (injective_intCanonicalTuple n)] at hmem
  exact wordToPoly_notMem_gradedTIdeal_intCanonical hw1 hw hmem

/-- **Corollary 6.8 (`main.tex:844-862`)** (explicit generators `(1)`, `(2)`, `(3)`):
over an infinite integral domain $K$, $T_{\mathbb{Z}}(M_n(K))$ is generated as a
$T_{\mathbb{Z}}$-ideal by `(1)`, `(2)`, and `x_1` with `n ≤ |α(x_1)|`. -/
theorem gradedTIdeal_intCanonicalGrading_eq_span [IsDomain K] [Infinite K] [Infinite X]
    [NeZero n] :
    gradedTIdeal K X (intCanonicalGrading K K n) =
      gradedTIdealSpan K
        (commNeutralGenSet K X (Multiplicative ℤ) ∪
          commTripleGenSet K X (Multiplicative ℤ) ∪
          {f | ∃ (x : X) (h : Multiplicative ℤ),
            n ≤ (Multiplicative.toAdd h).natAbs ∧ f = FreeAlgebra.ι K (x, h)}) := by
  rw [gradedTIdeal_intCanonicalGrading_eq_idealJ, idealJ_def,
    zeroComponentGenSet_intCanonicalGrading_eq]

end ZGradingAndSilvasThree

/-! ### 4. Theorem 6.9 (`main.tex:866-875`): Main classification $T_G(R) = T_G(M_n(K)) = U$
-/

section MainTheorem

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

/-- **Theorem 6.9 (`main.tex:866-875`, part 1)**:
For any group $G$, $T_G(R) = U$. -/
theorem gradedTIdeal_generic_eq_idealU [NeZero n] [Nontrivial K] [Infinite X]
    {gbar : Fin n → G} (hg : Function.Injective gbar) :
    gradedTIdeal K X (genericMatrixGrading K X gbar) = idealU K X gbar := by
  refine gradedTIdeal_eq_of_monomials_subset hg
    ((idealJ1_le_idealJ gbar).trans (idealJ_le_idealU gbar))
    (idealU_le_gradedTIdeal_generic hg) fun w _ hmem ↦ ?_
  by_cases hw1 : IsTypeOneMonomial (gradingSupport (genericMatrixGrading K X gbar)) w
  · exact wordToPoly_mem_idealU_of_isTypeOneMonomial hg hw1 hmem
  · exact idealJ_le_idealU gbar (wordToPoly_mem_idealJ_of_not_isTypeOneMonomial hw1)

/-- **Theorem 6.9 (`main.tex:866-875`, part 2)**:
For any group $G$ and any infinite integral domain $K$, $T_G(M_n(K)) = U$. -/
theorem gradedTIdeal_matrix_eq_idealU [IsDomain K] [Infinite K] [Infinite X] [NeZero n]
    {gbar : Fin n → G} (hg : Function.Injective gbar) :
    gradedTIdeal K X (elementaryGrading K K gbar) = idealU K X gbar :=
  (gradedTIdeal_matrix_eq_generic hg).trans (gradedTIdeal_generic_eq_idealU hg)

end MainTheorem

end Papers.arxiv_1403_4201
