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

/-!
# Ideal Equality and Semigroup-Algebra Presentations for Symmetric-Type Permutation Algebras

This module formalizes the ideal equivalence and presentation isomorphisms of Jianjun Qiu and
Yuqun Chen, *Gröbner-Shirshov basis for the finitely presented algebras defined by permutation
relations of symmetric type* (`arXiv:1403.8076v1`), establishing that the candidate
Gröbner–Shirshov basis $\widetilde{S}$ generates the same two-sided ideal as the initial
permutation binomial set $S$ for all $n \geq 1$:

1. **Centrality of $\mathbf{x}_\varepsilon$ and permutation invariance modulo $\mathrm{Id}(S)$**:
   every Type-1 binomial $\mathbf{x}_\sigma - \mathbf{x}_\varepsilon$ (including $\sigma = 1$) and
   every Type-2 commutator $x_i \mathbf{x}_\varepsilon - \mathbf{x}_\varepsilon x_i$ lies in
   `TwoSidedIdeal.span (symInitSet k n)`, making $\mathbf{x}_\varepsilon$ (`idPermWord n`) central
   modulo `symInitSet k n` (`single_mul_idPermWord_sub_mem_span_symInitSet`). Adjacent letter swaps
   and arbitrary `List.Perm` word rearrangements right-multiplying `idPermWord n` preserve cosets
   modulo `symInitSet k n` (`idPermWord_mul_sub_mem_span_symInitSet_of_perm`).
2. **Ideal equality $\mathrm{Id}(\widetilde{S}) = \mathrm{Id}(S)$**: Types 3, 4, and 5 follow
   directly from centrality and permutation invariance next to `idPermWord n`, yielding
   `symGSBasis_subset_span_symInitSet` and `twoSidedIdeal_span_symGSBasis_eq_symInitSet` over any
   commutative ring `k` (and `twoSidedIdeal_span_symGSBasis_eq_symInitSet_field` over any field).
3. **Canonical semigroup-algebra isomorphisms**: explicit `k`-algebra equivalences (`≃ₐ[k]`)
   identifying $\mathbf{k}[S_n(\mathrm{Sym}_n)]$, $\mathbf{k}\langle X \mid S \rangle$, and
   $\mathbf{k}\langle X \mid \widetilde{S} \rangle$ over commutative rings and fields.

## Main declarations

- `Papers.«arxiv-1403.8076».symType1Poly_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».symType2Poly_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».single_mul_idPermWord_sub_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».idPermWord_mul_genWord_swap_sub_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».idPermWord_mul_sub_mem_span_symInitSet_of_perm`: centrality of
  `idPermWord n` and `List.Perm` invariance next to `idPermWord n` modulo `symInitSet k n`.
- `Papers.«arxiv-1403.8076».symType3Poly_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».symType4Poly_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».symType5Poly_mem_span_symInitSet`,
  `Papers.«arxiv-1403.8076».symGSBasis_subset_span_symInitSet`,
  `Papers.«arxiv-1403.8076».twoSidedIdeal_span_symGSBasis_eq_symInitSet`,
  `Papers.«arxiv-1403.8076».twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet`,
  `Papers.«arxiv-1403.8076».twoSidedIdeal_span_symGSBasis_eq_symInitSet_field`: membership of all
  five families of $\widetilde{S}$ in $\mathrm{Id}(S)$ and equality of generated two-sided ideals.
- `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivInitQuotient`,
  `Papers.«arxiv-1403.8076».symInitQuotientAlgEquivGSQuotient`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivGSQuotient`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivInitQuotientField`,
  `Papers.«arxiv-1403.8076».symInitQuotientAlgEquivGSQuotientField`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivGSQuotientField`: canonical `k`-algebra
  isomorphisms $\mathbf{k}[S_n(\mathrm{Sym}_n)] \simeq_k \mathbf{k}\langle X \mid S \rangle
  \simeq_k \mathbf{k}\langle X \mid \widetilde{S} \rangle$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1403.8076v1`):

- Section 3, Lemma 3.1 ($\mathbf{k}[S_n(\mathrm{Sym}_n)] = \mathbf{k}\langle X \mid S \rangle =
  \mathbf{k}\langle X \mid \widetilde{S} \rangle$):
  `Papers.«arxiv-1403.8076».symGSBasis_subset_span_symInitSet`,
  `Papers.«arxiv-1403.8076».twoSidedIdeal_span_symGSBasis_eq_symInitSet`,
  `Papers.«arxiv-1403.8076».twoSidedIdeal_span_symGSBasis_eq_symInitSet_field`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivInitQuotient`,
  `Papers.«arxiv-1403.8076».symInitQuotientAlgEquivGSQuotient`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivGSQuotient`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivInitQuotientField`,
  `Papers.«arxiv-1403.8076».symInitQuotientAlgEquivGSQuotientField`,
  `Papers.«arxiv-1403.8076».symMonoidAlgebraAlgEquivGSQuotientField`.
-/

public section

namespace Papers.arxiv_1403_8076

/-! ### 1. Centrality of `idPermWord n`, permutation invariance, and ideal equality -/

section IdealEquality

/-- Every Type-1 binomial `symType1Poly k σ` (including `σ = 1`, where the binomial vanishes)
belongs to the two-sided ideal generated by `symInitSet k n`. -/
theorem symType1Poly_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    symType1Poly k σ ∈ TwoSidedIdeal.span (symInitSet k n) := by
  by_cases hσ : σ = 1
  · subst hσ; rw [symType1Poly_one]; exact TwoSidedIdeal.zero_mem _
  · exact TwoSidedIdeal.subset_span (symType1Poly_mem_symInitSet hσ)

/-- Every generator commutator `symType2Poly k i` ($x_i \mathbf{x}_\varepsilon -
\mathbf{x}_\varepsilon x_i$, for every `i : Fin n`) belongs to the two-sided ideal generated by
`symInitSet k n`. -/
theorem symType2Poly_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ} (i : Fin n) :
    symType2Poly k i ∈ TwoSidedIdeal.span (symInitSet k n) := by
  let r : List (Fin n) := (List.finRange n).erase i
  have hp₁ : (i :: r).Perm (List.finRange n) := (List.perm_cons_erase (List.mem_finRange i)).symm
  have hp₂ : (r ++ [i]).Perm (List.finRange n) := List.perm_append_comm.trans hp₁
  obtain ⟨σ₁, hσ₁⟩ := (exists_eq_permWord_iff_perm (u := FreeMonoid.ofList (i :: r))).mpr hp₁
  obtain ⟨σ₂, hσ₂⟩ := (exists_eq_permWord_iff_perm (u := FreeMonoid.ofList (r ++ [i]))).mpr hp₂
  have hword : permWord σ₁ * genWord i = genWord i * permWord σ₂ := by
    rw [← hσ₁, ← hσ₂]
    apply FreeMonoid.ext
    simp [FreeMonoid.toList_mul, toList_genWord]
  have hid : symType2Poly k i =
      symType1Poly k σ₁ * MonoidAlgebra.single (genWord i) 1 -
        MonoidAlgebra.single (genWord i) 1 * symType1Poly k σ₂ := by
    rw [symType2Poly_def, symType1Poly_def, symType1Poly_def, sub_mul, mul_sub]
    simp only [MonoidAlgebra.single_mul_single, one_mul, hword]
    abel
  rw [hid]
  exact TwoSidedIdeal.sub_mem _
    (TwoSidedIdeal.mul_mem_right _ _ _ (symType1Poly_mem_span_symInitSet σ₁))
    (TwoSidedIdeal.mul_mem_left _ _ _ (symType1Poly_mem_span_symInitSet σ₂))

private lemma single_ofList_mul_idPermWord_sub_mem {k : Type*} [CommRing k] {n : ℕ} :
    ∀ l : List (Fin n),
      MonoidAlgebra.single (FreeMonoid.ofList l * idPermWord n) (1 : k) -
        MonoidAlgebra.single (idPermWord n * FreeMonoid.ofList l) 1 ∈
          TwoSidedIdeal.span (symInitSet k n)
  | [] => by simp
  | i :: l => by
    let v : FreeMonoid (Fin n) := FreeMonoid.ofList l
    have hcons : FreeMonoid.ofList (i :: l) = genWord i * v := by
      apply FreeMonoid.ext; simp [v, toList_genWord]
    rw [hcons]
    have h₁ := TwoSidedIdeal.mul_mem_left (TwoSidedIdeal.span (symInitSet k n))
      (MonoidAlgebra.single (genWord i) 1) _ (single_ofList_mul_idPermWord_sub_mem l)
    have h₂ := TwoSidedIdeal.mul_mem_right (TwoSidedIdeal.span (symInitSet k n))
      _ (MonoidAlgebra.single v 1) (symType2Poly_mem_span_symInitSet (k := k) i)
    have hsum := TwoSidedIdeal.add_mem _ h₁ h₂
    have heq : MonoidAlgebra.single (genWord i) (1 : k) *
          (MonoidAlgebra.single (v * idPermWord n) 1 -
            MonoidAlgebra.single (idPermWord n * v) 1) +
        symType2Poly k i * MonoidAlgebra.single v 1 =
      MonoidAlgebra.single ((genWord i * v) * idPermWord n) 1 -
        MonoidAlgebra.single (idPermWord n * (genWord i * v)) 1 := by
      rw [symType2Poly_def, mul_sub, sub_mul]
      simp only [MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
      abel
    rwa [heq] at hsum

/-- Centrality of `idPermWord n` modulo `symInitSet k n`: for every word `u : FreeMonoid (Fin n)`,
the commutator `single (u * idPermWord n) 1 - single (idPermWord n * u) 1` lies in
`TwoSidedIdeal.span (symInitSet k n)`. -/
theorem single_mul_idPermWord_sub_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ}
    (u : FreeMonoid (Fin n)) :
    MonoidAlgebra.single (u * idPermWord n) (1 : k) -
      MonoidAlgebra.single (idPermWord n * u) 1 ∈ TwoSidedIdeal.span (symInitSet k n) := by
  simpa using single_ofList_mul_idPermWord_sub_mem (k := k) u.toList

/-- Adjacent generator swap right-multiplying `idPermWord n` modulo `symInitSet k n`: for all
`a b : Fin n`, `single (idPermWord n * genWord a * genWord b) 1 -
single (idPermWord n * genWord b * genWord a) 1` belongs to
`TwoSidedIdeal.span (symInitSet k n)`. -/
theorem idPermWord_mul_genWord_swap_sub_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ}
    (a b : Fin n) :
    MonoidAlgebra.single (idPermWord n * genWord a * genWord b) (1 : k) -
      MonoidAlgebra.single (idPermWord n * genWord b * genWord a) 1 ∈
        TwoSidedIdeal.span (symInitSet k n) := by
  by_cases hab : a = b
  · subst hab; rw [sub_self]; exact TwoSidedIdeal.zero_mem _
  · let l₁ : List (Fin n) := (List.finRange n).erase a
    let r : List (Fin n) := l₁.erase b
    have hb_mem : b ∈ l₁ := (List.mem_erase_of_ne (Ne.symm hab)).mpr (List.mem_finRange b)
    have hp₁ : (a :: b :: r).Perm (List.finRange n) :=
      ((List.perm_cons_erase hb_mem).symm.cons a).trans
        (List.perm_cons_erase (List.mem_finRange a)).symm
    have hp₂ : (r ++ [b, a]).Perm (List.finRange n) :=
      List.perm_append_comm.trans ((List.Perm.swap a b r).trans hp₁)
    obtain ⟨σ₁, hσ₁⟩ :=
      (exists_eq_permWord_iff_perm (u := FreeMonoid.ofList (a :: b :: r))).mpr hp₁
    obtain ⟨σ₂, hσ₂⟩ :=
      (exists_eq_permWord_iff_perm (u := FreeMonoid.ofList (r ++ [b, a]))).mpr hp₂
    have hword : permWord σ₁ * genWord b * genWord a = genWord a * genWord b * permWord σ₂ := by
      rw [← hσ₁, ← hσ₂]
      apply FreeMonoid.ext
      simp [FreeMonoid.toList_mul, toList_genWord]
    have h₁ : MonoidAlgebra.single (genWord a * genWord b * idPermWord n) (1 : k) -
        MonoidAlgebra.single (idPermWord n * genWord b * genWord a) 1 ∈
          TwoSidedIdeal.span (symInitSet k n) := by
      have hmem := TwoSidedIdeal.sub_mem _
        (TwoSidedIdeal.mul_mem_right _ _ (MonoidAlgebra.single (genWord b * genWord a) 1)
          (symType1Poly_mem_span_symInitSet (k := k) σ₁))
        (TwoSidedIdeal.mul_mem_left _ (MonoidAlgebra.single (genWord a * genWord b) 1) _
          (symType1Poly_mem_span_symInitSet (k := k) σ₂))
      have heq : symType1Poly k σ₁ * MonoidAlgebra.single (genWord b * genWord a) 1 -
            MonoidAlgebra.single (genWord a * genWord b) 1 * symType1Poly k σ₂ =
          MonoidAlgebra.single (genWord a * genWord b * idPermWord n) (1 : k) -
            MonoidAlgebra.single (idPermWord n * genWord b * genWord a) 1 := by
        rw [symType1Poly_def, symType1Poly_def, sub_mul, mul_sub]
        simp only [MonoidAlgebra.single_mul_single, one_mul, ← mul_assoc, hword]
        abel
      rwa [heq] at hmem
    have h₂ := single_mul_idPermWord_sub_mem_span_symInitSet (k := k) (genWord a * genWord b)
    have hdiff := TwoSidedIdeal.sub_mem _ h₁ h₂
    have heq₂ : (MonoidAlgebra.single (genWord a * genWord b * idPermWord n) (1 : k) -
          MonoidAlgebra.single (idPermWord n * genWord b * genWord a) 1) -
        (MonoidAlgebra.single (genWord a * genWord b * idPermWord n) 1 -
          MonoidAlgebra.single (idPermWord n * (genWord a * genWord b)) 1) =
      MonoidAlgebra.single (idPermWord n * genWord a * genWord b) 1 -
        MonoidAlgebra.single (idPermWord n * genWord b * genWord a) 1 := by
      simp only [mul_assoc]; abel
    rwa [heq₂] at hdiff

private lemma idPermWord_mul_ofList_sub_mem_of_perm {k : Type*} [CommRing k] {n : ℕ}
    {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    MonoidAlgebra.single (idPermWord n * FreeMonoid.ofList l₁) (1 : k) -
      MonoidAlgebra.single (idPermWord n * FreeMonoid.ofList l₂) 1 ∈
        TwoSidedIdeal.span (symInitSet k n) := by
  induction hp with
  | nil => rw [sub_self]; exact TwoSidedIdeal.zero_mem _
  | @cons x t₁ t₂ _ ih =>
    let u : FreeMonoid (Fin n) := FreeMonoid.ofList t₁
    let v : FreeMonoid (Fin n) := FreeMonoid.ofList t₂
    have hcons₁ : FreeMonoid.ofList (x :: t₁) = genWord x * u := by
      apply FreeMonoid.ext; simp [u, toList_genWord]
    have hcons₂ : FreeMonoid.ofList (x :: t₂) = genWord x * v := by
      apply FreeMonoid.ext; simp [v, toList_genWord]
    rw [hcons₁, hcons₂]
    have h₁ := TwoSidedIdeal.mul_mem_right (TwoSidedIdeal.span (symInitSet k n))
      _ (MonoidAlgebra.single u 1) (symType2Poly_mem_span_symInitSet (k := k) x)
    have h₂ := TwoSidedIdeal.mul_mem_left (TwoSidedIdeal.span (symInitSet k n))
      (MonoidAlgebra.single (genWord x) 1) _ ih
    have h₃ := TwoSidedIdeal.mul_mem_right (TwoSidedIdeal.span (symInitSet k n))
      _ (MonoidAlgebra.single v 1) (symType2Poly_mem_span_symInitSet (k := k) x)
    have hcomb := TwoSidedIdeal.add_mem _
      (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.neg_mem _ h₁) h₂) h₃
    have heq : -(symType2Poly k x * MonoidAlgebra.single u (1 : k)) +
          MonoidAlgebra.single (genWord x) 1 *
            (MonoidAlgebra.single (idPermWord n * u) 1 -
              MonoidAlgebra.single (idPermWord n * v) 1) +
          symType2Poly k x * MonoidAlgebra.single v 1 =
        MonoidAlgebra.single (idPermWord n * (genWord x * u)) 1 -
          MonoidAlgebra.single (idPermWord n * (genWord x * v)) 1 := by
      rw [symType2Poly_def, sub_mul, sub_mul, mul_sub]
      simp only [MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
      abel
    rwa [heq] at hcomb
  | swap x y l =>
    let w : FreeMonoid (Fin n) := FreeMonoid.ofList l
    have hs₁ : FreeMonoid.ofList (y :: x :: l) = genWord y * genWord x * w := by
      apply FreeMonoid.ext; simp [w, toList_genWord]
    have hs₂ : FreeMonoid.ofList (x :: y :: l) = genWord x * genWord y * w := by
      apply FreeMonoid.ext; simp [w, toList_genWord]
    rw [hs₁, hs₂]
    have hmem := TwoSidedIdeal.mul_mem_right (TwoSidedIdeal.span (symInitSet k n))
      _ (MonoidAlgebra.single w 1)
      (idPermWord_mul_genWord_swap_sub_mem_span_symInitSet (k := k) y x)
    have heq : (MonoidAlgebra.single (idPermWord n * genWord y * genWord x) (1 : k) -
          MonoidAlgebra.single (idPermWord n * genWord x * genWord y) 1) *
        MonoidAlgebra.single w 1 =
      MonoidAlgebra.single (idPermWord n * (genWord y * genWord x * w)) 1 -
        MonoidAlgebra.single (idPermWord n * (genWord x * genWord y * w)) 1 := by
      rw [sub_mul]
      simp only [MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    rwa [heq] at hmem
  | trans _ _ ih₁ ih₂ =>
    have hsum := TwoSidedIdeal.add_mem _ ih₁ ih₂
    rwa [sub_add_sub_cancel] at hsum

/-- Permutation invariance right-multiplying `idPermWord n` modulo `symInitSet k n`: whenever
`u.toList.Perm v.toList`, `single (idPermWord n * u) 1 - single (idPermWord n * v) 1` belongs to
`TwoSidedIdeal.span (symInitSet k n)`. -/
theorem idPermWord_mul_sub_mem_span_symInitSet_of_perm {k : Type*} [CommRing k] {n : ℕ}
    {u v : FreeMonoid (Fin n)} (h : u.toList.Perm v.toList) :
    MonoidAlgebra.single (idPermWord n * u) (1 : k) -
      MonoidAlgebra.single (idPermWord n * v) 1 ∈ TwoSidedIdeal.span (symInitSet k n) := by
  simpa using idPermWord_mul_ofList_sub_mem_of_perm (k := k) h

/-- Every Type-3 binomial `symType3Poly k i m` ($x_i x_1^m \mathbf{x}_\varepsilon -
x_1^m \mathbf{x}_\varepsilon x_i$) belongs to `TwoSidedIdeal.span (symInitSet k n)`. -/
theorem symType3Poly_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ} [NeZero n]
    (i : Fin n) (m : ℕ) :
    symType3Poly k i m ∈ TwoSidedIdeal.span (symInitSet k n) := by
  rw [symType3Poly_def]
  have h₁ := single_mul_idPermWord_sub_mem_span_symInitSet (k := k) (genWord i * genWord 0 ^ m)
  have hp : (genWord i * genWord (0 : Fin n) ^ m).toList.Perm
      (genWord 0 ^ m * genWord i).toList := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    exact List.perm_append_comm
  have h₂ := idPermWord_mul_sub_mem_span_symInitSet_of_perm (k := k) hp
  have h₃ := TwoSidedIdeal.mul_mem_right (TwoSidedIdeal.span (symInitSet k n))
    _ (MonoidAlgebra.single (genWord i) 1)
    (single_mul_idPermWord_sub_mem_span_symInitSet (k := k) (genWord (0 : Fin n) ^ m))
  have hcomb := TwoSidedIdeal.sub_mem _ (TwoSidedIdeal.add_mem _ h₁ h₂) h₃
  have heq : (MonoidAlgebra.single (genWord i * genWord 0 ^ m * idPermWord n) (1 : k) -
        MonoidAlgebra.single (idPermWord n * (genWord i * genWord 0 ^ m)) 1) +
      (MonoidAlgebra.single (idPermWord n * (genWord i * genWord 0 ^ m)) 1 -
        MonoidAlgebra.single (idPermWord n * (genWord 0 ^ m * genWord i)) 1) -
      (MonoidAlgebra.single (genWord 0 ^ m * idPermWord n) 1 -
        MonoidAlgebra.single (idPermWord n * genWord 0 ^ m) 1) *
        MonoidAlgebra.single (genWord i) 1 =
    MonoidAlgebra.single (genWord i * genWord 0 ^ m * idPermWord n) 1 -
      MonoidAlgebra.single (genWord 0 ^ m * idPermWord n * genWord i) 1 := by
    rw [sub_mul]
    simp only [MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    abel
  rwa [heq] at hcomb

/-- Every Type-4 binomial `symType4Poly k n u` ($\mathbf{x}_\varepsilon u -
\mathbf{x}_\varepsilon \underline{u}$) belongs to `TwoSidedIdeal.span (symInitSet k n)`. -/
theorem symType4Poly_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ}
    (u : FreeMonoid (Fin n)) :
    symType4Poly k n u ∈ TwoSidedIdeal.span (symInitSet k n) := by
  rw [symType4Poly_def]
  exact idPermWord_mul_sub_mem_span_symInitSet_of_perm (FreeMonoid.perm_toList_sortWord u).symm

/-- Every Type-5 binomial `symType5Poly k n u` ($\mathbf{x}_\varepsilon u x_1 -
x_1 \mathbf{x}_\varepsilon u$) belongs to `TwoSidedIdeal.span (symInitSet k n)`. -/
theorem symType5Poly_mem_span_symInitSet {k : Type*} [CommRing k] {n : ℕ} [NeZero n]
    (u : FreeMonoid (Fin n)) :
    symType5Poly k n u ∈ TwoSidedIdeal.span (symInitSet k n) := by
  rw [symType5Poly_def]
  have hp : (u * genWord (0 : Fin n)).toList.Perm (genWord 0 * u).toList := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    exact List.perm_append_comm
  have h₁ := idPermWord_mul_sub_mem_span_symInitSet_of_perm (k := k) hp
  have h₂ := TwoSidedIdeal.mul_mem_right (TwoSidedIdeal.span (symInitSet k n))
    _ (MonoidAlgebra.single u 1) (symType2Poly_mem_span_symInitSet (k := k) (0 : Fin n))
  have hcomb := TwoSidedIdeal.sub_mem _ h₁ h₂
  have heq : (MonoidAlgebra.single (idPermWord n * (u * genWord 0)) (1 : k) -
        MonoidAlgebra.single (idPermWord n * (genWord 0 * u)) 1) -
      symType2Poly k (0 : Fin n) * MonoidAlgebra.single u 1 =
    MonoidAlgebra.single (idPermWord n * u * genWord 0) 1 -
      MonoidAlgebra.single (genWord 0 * idPermWord n * u) 1 := by
    rw [symType2Poly_def, sub_mul]
    simp only [MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    abel
  rwa [heq] at hcomb

/-- Over any commutative ring `k` and `n ≥ 1` (`[NeZero n]`), every polynomial in the candidate
Gröbner–Shirshov basis `symGSBasis k n` ($\widetilde{S}$) belongs to the two-sided ideal generated
by `symInitSet k n` ($S$). -/
theorem symGSBasis_subset_span_symInitSet (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    symGSBasis k n ⊆
      (TwoSidedIdeal.span (symInitSet k n) : Set (MonoidAlgebra k (FreeMonoid (Fin n)))) := by
  intro p hp
  rcases mem_symGSBasis_iff.mp hp with h₁ | h₂ | h₃ | h₄ | h₅
  · rcases mem_symType1Set_iff.mp h₁ with ⟨σ, _, rfl⟩
    exact symType1Poly_mem_span_symInitSet σ
  · rcases mem_symType2Set_iff.mp h₂ with ⟨i, _, rfl⟩
    exact symType2Poly_mem_span_symInitSet i
  · rcases mem_symType3Set_iff.mp h₃ with ⟨i, m, _, _, rfl⟩
    exact symType3Poly_mem_span_symInitSet i m
  · rcases mem_symType4Set_iff.mp h₄ with ⟨u, _, _, _, rfl⟩
    exact symType4Poly_mem_span_symInitSet u
  · rcases mem_symType5Set_iff.mp h₅ with ⟨u, _, _, rfl⟩
    exact symType5Poly_mem_span_symInitSet u

/-- Over any commutative ring `k` and `n ≥ 1` (`[NeZero n]`), `symGSBasis k n` ($\widetilde{S}$)
and `symInitSet k n` ($S$) generate the same two-sided ideal in
`MonoidAlgebra k (FreeMonoid (Fin n))`. -/
theorem twoSidedIdeal_span_symGSBasis_eq_symInitSet (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    TwoSidedIdeal.span (symGSBasis k n) = TwoSidedIdeal.span (symInitSet k n) :=
  le_antisymm
    (TwoSidedIdeal.span_le.mpr (symGSBasis_subset_span_symInitSet k n))
    (TwoSidedIdeal.span_le.mpr ((symInitSet_subset_symGSBasis k n).trans TwoSidedIdeal.subset_span))

/-- Over any commutative ring `k` and `n ≥ 1` (`[NeZero n]`), `symGSBasis k n` ($\widetilde{S}$)
and `MonoidAlgebra.presentedMonoidRelSet k (symPermRel n)` generate the same two-sided ideal in
`MonoidAlgebra k (FreeMonoid (Fin n))`. -/
theorem twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet (k : Type*) [CommRing k] (n : ℕ)
    [NeZero n] :
    TwoSidedIdeal.span (symGSBasis k n) =
      TwoSidedIdeal.span (MonoidAlgebra.presentedMonoidRelSet k (symPermRel n)) :=
  (twoSidedIdeal_span_symGSBasis_eq_symInitSet k n).trans
    (twoSidedIdeal_span_symInitSet_eq_presentedMonoidRelSet k n)

/-- Field specialization of `twoSidedIdeal_span_symGSBasis_eq_symInitSet`: over any field `k` and
`n ≥ 1` (`[NeZero n]`), `symGSBasis k n` and `symInitSet k n` generate the same two-sided ideal. -/
theorem twoSidedIdeal_span_symGSBasis_eq_symInitSet_field (k : Type*) [Field k] (n : ℕ)
    [NeZero n] :
    TwoSidedIdeal.span (symGSBasis k n) = TwoSidedIdeal.span (symInitSet k n) :=
  twoSidedIdeal_span_symGSBasis_eq_symInitSet k n

end IdealEquality

/-! ### 2. Canonical `k`-algebra isomorphisms for $\mathbf{k}[S_n(\mathrm{Sym}_n)]$ -/

noncomputable section AlgEquiv

private def twoSidedQuotAlgEquivOfEq {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {I J : TwoSidedIdeal A} (h : I = J) :
    (A ⧸ I) ≃ₐ[R] (A ⧸ J) :=
  AlgEquiv.ofRingEquiv (f := TwoSidedIdeal.quotEquivOfEq h) fun r ↦ by
    have hI : algebraMap R (A ⧸ I) r = TwoSidedIdeal.Quotient.mk I (algebraMap R A r) := by
      change (algebraMap R (A ⧸ I.asIdeal) r : A ⧸ I) = _
      rw [← (Ideal.Quotient.mkₐ R I.asIdeal).commutes r, Ideal.Quotient.mkₐ_eq_mk,
        TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
    have hJ : algebraMap R (A ⧸ J) r = TwoSidedIdeal.Quotient.mk J (algebraMap R A r) := by
      change (algebraMap R (A ⧸ J.asIdeal) r : A ⧸ J) = _
      rw [← (Ideal.Quotient.mkₐ R J.asIdeal).commutes r, Ideal.Quotient.mkₐ_eq_mk,
        TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
    rw [hI, hJ, TwoSidedIdeal.quotEquivOfEq_mk]

@[simp]
private lemma twoSidedQuotAlgEquivOfEq_mk {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {I J : TwoSidedIdeal A} (h : I = J) (a : A) :
    twoSidedQuotAlgEquivOfEq (R := R) h (TwoSidedIdeal.Quotient.mk I a) =
      TwoSidedIdeal.Quotient.mk J a := by
  simp [twoSidedQuotAlgEquivOfEq]

@[simp]
private lemma twoSidedQuotAlgEquivOfEq_symm_mk {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {I J : TwoSidedIdeal A} (h : I = J) (a : A) :
    (twoSidedQuotAlgEquivOfEq (R := R) h).symm (TwoSidedIdeal.Quotient.mk J a) =
      TwoSidedIdeal.Quotient.mk I a := by
  simp [twoSidedQuotAlgEquivOfEq]

private lemma span_presentedMonoidRelSet_univ_eq_symInitSet (k : Type*) [CommRing k] (n : ℕ) :
    TwoSidedIdeal.span
        (MonoidAlgebra.presentedMonoidRelSet k
          (permRel (Set.univ : Set (Equiv.Perm (Fin n))))) =
      TwoSidedIdeal.span (symInitSet k n) := by
  rw [← symPermRel_def, ← twoSidedIdeal_span_symInitSet_eq_presentedMonoidRelSet]

/-- Canonical `k`-algebra isomorphism $\mathbf{k}[S_n(\mathrm{Sym}_n)] \simeq_k
\mathbf{k}\langle X \mid S \rangle$ between `MonoidAlgebra k (SymPermMonoid n)` and the quotient of
`MonoidAlgebra k (FreeMonoid (Fin n))` by `TwoSidedIdeal.span (symInitSet k n)`. -/
def symMonoidAlgebraAlgEquivInitQuotient (k : Type*) [CommRing k] (n : ℕ) :
    MonoidAlgebra k (SymPermMonoid n) ≃ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symInitSet k n)) :=
  (MonoidAlgebra.monoidAlgebraPresentedMonoidAlgEquiv k
    (permRel (Set.univ : Set (Equiv.Perm (Fin n))))).trans
    (twoSidedQuotAlgEquivOfEq (span_presentedMonoidRelSet_univ_eq_symInitSet k n))

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivInitQuotient_single (k : Type*) [CommRing k] (n : ℕ)
    (u : FreeMonoid (Fin n)) (c : k) :
    symMonoidAlgebraAlgEquivInitQuotient k n
        (MonoidAlgebra.single
          (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n))
        (MonoidAlgebra.single u c) := by
  simp [symMonoidAlgebraAlgEquivInitQuotient]

lemma symMonoidAlgebraAlgEquivInitQuotient_single_of (k : Type*) [CommRing k] (n : ℕ)
    (i : Fin n) (c : k) :
    symMonoidAlgebraAlgEquivInitQuotient k n
        (MonoidAlgebra.single
          (PresentedMonoid.of (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) i) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n))
        (MonoidAlgebra.single (genWord i) c) := by
  rw [← symMonoidAlgebraAlgEquivInitQuotient_single, genWord_def]
  rfl

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivInitQuotient_symm_mk (k : Type*) [CommRing k] (n : ℕ)
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    (symMonoidAlgebraAlgEquivInitQuotient k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n)) a) =
      MonoidAlgebra.mapDomain
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n))))) a := by
  simp [symMonoidAlgebraAlgEquivInitQuotient]

lemma symMonoidAlgebraAlgEquivInitQuotient_symm_mk_single (k : Type*) [CommRing k] (n : ℕ)
    (u : FreeMonoid (Fin n)) (c : k) :
    (symMonoidAlgebraAlgEquivInitQuotient k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n))
          (MonoidAlgebra.single u c)) =
      MonoidAlgebra.single
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) c := by
  simp

/-- Canonical `k`-algebra isomorphism $\mathbf{k}\langle X \mid S \rangle \simeq_k
\mathbf{k}\langle X \mid \widetilde{S} \rangle$ induced by
`twoSidedIdeal_span_symGSBasis_eq_symInitSet`. -/
def symInitQuotientAlgEquivGSQuotient (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symInitSet k n)) ≃ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)) :=
  twoSidedQuotAlgEquivOfEq (twoSidedIdeal_span_symGSBasis_eq_symInitSet k n).symm

@[simp, grind =]
lemma symInitQuotientAlgEquivGSQuotient_mk (k : Type*) [CommRing k] (n : ℕ) [NeZero n]
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    symInitQuotientAlgEquivGSQuotient k n
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n)) a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n)) a := by
  simp [symInitQuotientAlgEquivGSQuotient]

@[simp, grind =]
lemma symInitQuotientAlgEquivGSQuotient_symm_mk (k : Type*) [CommRing k] (n : ℕ) [NeZero n]
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    (symInitQuotientAlgEquivGSQuotient k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n)) a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n)) a := by
  simp [symInitQuotientAlgEquivGSQuotient]

/-- Canonical `k`-algebra isomorphism $\mathbf{k}[S_n(\mathrm{Sym}_n)] \simeq_k
\mathbf{k}\langle X \mid \widetilde{S} \rangle$ between `MonoidAlgebra k (SymPermMonoid n)` and the
quotient of `MonoidAlgebra k (FreeMonoid (Fin n))` by `TwoSidedIdeal.span (symGSBasis k n)`. -/
def symMonoidAlgebraAlgEquivGSQuotient (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    MonoidAlgebra k (SymPermMonoid n) ≃ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)) :=
  (symMonoidAlgebraAlgEquivInitQuotient k n).trans (symInitQuotientAlgEquivGSQuotient k n)

lemma symMonoidAlgebraAlgEquivGSQuotient_def (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    symMonoidAlgebraAlgEquivGSQuotient k n =
      (symMonoidAlgebraAlgEquivInitQuotient k n).trans (symInitQuotientAlgEquivGSQuotient k n) := by
  rfl

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivGSQuotient_single (k : Type*) [CommRing k] (n : ℕ) [NeZero n]
    (u : FreeMonoid (Fin n)) (c : k) :
    symMonoidAlgebraAlgEquivGSQuotient k n
        (MonoidAlgebra.single
          (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
        (MonoidAlgebra.single u c) := by
  simp [symMonoidAlgebraAlgEquivGSQuotient_def]

lemma symMonoidAlgebraAlgEquivGSQuotient_single_of (k : Type*) [CommRing k] (n : ℕ) [NeZero n]
    (i : Fin n) (c : k) :
    symMonoidAlgebraAlgEquivGSQuotient k n
        (MonoidAlgebra.single
          (PresentedMonoid.of (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) i) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
        (MonoidAlgebra.single (genWord i) c) := by
  rw [← symMonoidAlgebraAlgEquivGSQuotient_single, genWord_def]
  rfl

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivGSQuotient_symm_mk (k : Type*) [CommRing k] (n : ℕ) [NeZero n]
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    (symMonoidAlgebraAlgEquivGSQuotient k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n)) a) =
      MonoidAlgebra.mapDomain
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n))))) a := by
  simp [symMonoidAlgebraAlgEquivGSQuotient_def]

lemma symMonoidAlgebraAlgEquivGSQuotient_symm_mk_single (k : Type*) [CommRing k] (n : ℕ)
    [NeZero n] (u : FreeMonoid (Fin n)) (c : k) :
    (symMonoidAlgebraAlgEquivGSQuotient k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
          (MonoidAlgebra.single u c)) =
      MonoidAlgebra.single
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) c := by
  simp

/-! #### Field specializations -/

/-- Field specialization of `symMonoidAlgebraAlgEquivInitQuotient`: canonical `k`-algebra
isomorphism $\mathbf{k}[S_n(\mathrm{Sym}_n)] \simeq_k \mathbf{k}\langle X \mid S \rangle$ over any
field `k`. -/
def symMonoidAlgebraAlgEquivInitQuotientField (k : Type*) [Field k] (n : ℕ) :
    MonoidAlgebra k (SymPermMonoid n) ≃ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symInitSet k n)) :=
  symMonoidAlgebraAlgEquivInitQuotient k n

lemma symMonoidAlgebraAlgEquivInitQuotientField_def (k : Type*) [Field k] (n : ℕ) :
    symMonoidAlgebraAlgEquivInitQuotientField k n = symMonoidAlgebraAlgEquivInitQuotient k n := by
  rfl

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivInitQuotientField_single (k : Type*) [Field k] (n : ℕ)
    (u : FreeMonoid (Fin n)) (c : k) :
    symMonoidAlgebraAlgEquivInitQuotientField k n
        (MonoidAlgebra.single
          (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n))
        (MonoidAlgebra.single u c) := by
  rw [symMonoidAlgebraAlgEquivInitQuotientField_def]
  exact symMonoidAlgebraAlgEquivInitQuotient_single k n u c

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivInitQuotientField_symm_mk (k : Type*) [Field k] (n : ℕ)
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    (symMonoidAlgebraAlgEquivInitQuotientField k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n)) a) =
      MonoidAlgebra.mapDomain
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n))))) a := by
  rw [symMonoidAlgebraAlgEquivInitQuotientField_def]
  exact symMonoidAlgebraAlgEquivInitQuotient_symm_mk k n a

/-- Field specialization of `symInitQuotientAlgEquivGSQuotient`: canonical `k`-algebra isomorphism
$\mathbf{k}\langle X \mid S \rangle \simeq_k \mathbf{k}\langle X \mid \widetilde{S} \rangle$ over
any field `k` and `n ≥ 1` (`[NeZero n]`). -/
def symInitQuotientAlgEquivGSQuotientField (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symInitSet k n)) ≃ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)) :=
  symInitQuotientAlgEquivGSQuotient k n

lemma symInitQuotientAlgEquivGSQuotientField_def (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    symInitQuotientAlgEquivGSQuotientField k n = symInitQuotientAlgEquivGSQuotient k n := by
  rfl

@[simp, grind =]
lemma symInitQuotientAlgEquivGSQuotientField_mk (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    symInitQuotientAlgEquivGSQuotientField k n
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n)) a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n)) a := by
  rw [symInitQuotientAlgEquivGSQuotientField_def, symInitQuotientAlgEquivGSQuotient_mk]

@[simp, grind =]
lemma symInitQuotientAlgEquivGSQuotientField_symm_mk (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    (symInitQuotientAlgEquivGSQuotientField k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n)) a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symInitSet k n)) a := by
  rw [symInitQuotientAlgEquivGSQuotientField_def, symInitQuotientAlgEquivGSQuotient_symm_mk]

/-- Field specialization of `symMonoidAlgebraAlgEquivGSQuotient`: canonical `k`-algebra isomorphism
$\mathbf{k}[S_n(\mathrm{Sym}_n)] \simeq_k \mathbf{k}\langle X \mid \widetilde{S} \rangle$ over any
field `k` and `n ≥ 1` (`[NeZero n]`). -/
def symMonoidAlgebraAlgEquivGSQuotientField (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    MonoidAlgebra k (SymPermMonoid n) ≃ₐ[k]
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)) :=
  symMonoidAlgebraAlgEquivGSQuotient k n

lemma symMonoidAlgebraAlgEquivGSQuotientField_def (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    symMonoidAlgebraAlgEquivGSQuotientField k n = symMonoidAlgebraAlgEquivGSQuotient k n := by
  rfl

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivGSQuotientField_single (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (u : FreeMonoid (Fin n)) (c : k) :
    symMonoidAlgebraAlgEquivGSQuotientField k n
        (MonoidAlgebra.single
          (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) c) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
        (MonoidAlgebra.single u c) := by
  rw [symMonoidAlgebraAlgEquivGSQuotientField_def]
  exact symMonoidAlgebraAlgEquivGSQuotient_single k n u c

@[simp, grind =]
lemma symMonoidAlgebraAlgEquivGSQuotientField_symm_mk (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (a : MonoidAlgebra k (FreeMonoid (Fin n))) :
    (symMonoidAlgebraAlgEquivGSQuotientField k n).symm
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n)) a) =
      MonoidAlgebra.mapDomain
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n))))) a := by
  rw [symMonoidAlgebraAlgEquivGSQuotientField_def]
  exact symMonoidAlgebraAlgEquivGSQuotient_symm_mk k n a

end AlgEquiv

end Papers.arxiv_1403_8076
end
