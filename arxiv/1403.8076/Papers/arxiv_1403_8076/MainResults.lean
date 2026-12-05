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

public import Papers.arxiv_1403_8076.IdealEq
public import Papers.arxiv_1403_8076.IrreducibleWords

/-!
# Gröbner–Shirshov Basis and Normal Forms for Symmetric-Type Permutation Algebras

This module establishes the main theorem, composition-triviality consequences, semigroup-algebra
bases, canonical monoid normal forms, word-problem characterization, and non-degeneracy witnesses
of Jianjun Qiu and Yuqun Chen, *Gröbner-Shirshov basis for the finitely presented algebras defined
by permutation relations of symmetric type* (`arXiv:1403.8076v1`):

1. **Gröbner–Shirshov basis theorem (Theorem 3.2)**: transferring linear independence of
   `MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)` from `TwoSidedIdeal.span (symInitSet k n)`
   to `TwoSidedIdeal.span (symGSBasis k n)` (`linearIndependent_shirshovIrreducibles_symGSBasis`)
   and applying the Bokut–Shirshov Composition-Diamond Lemma yields
   `isGrobnerShirshovBasis_symGSBasis` over any nontrivial commutative ring `k` and its field
   specialization `isGrobnerShirshovBasis_symGSBasis_field`. Conversely, for `3 ≤ n`, the initial
   binomial set `symInitSet k n` itself is not a Gröbner–Shirshov basis
   (`not_isGrobnerShirshovBasis_symInitSet_of_three_le`,
   `not_isGrobnerShirshovBasis_symInitSet_three`), confirming that Shirshov completion is required.
2. **Triviality of all $i \wedge j$ compositions and leading-word divisibility (Section 4)**:
   every intersection composition (`isTrivialMod_intersectionComp_symGSBasis`,
   `isTrivialMod_intersectionComp_symTypeFamily`) and every inclusion composition
   (`isTrivialMod_inclusionComp_symGSBasis`, `isTrivialMod_inclusionComp_symTypeFamily`) across the
   five polynomial families `symTypeFamily k n` ($1 \leq i, j \leq 5$) is trivial modulo
   `(symGSBasis k n, w)`, and every nonzero element of $\mathrm{Id}(S) = \mathrm{Id}(\widetilde{S})$
   has leading word divisible by the leading word of some $s \in \widetilde{S}$
   (`exists_leadingWord_eq_mul_of_mem_span_symGSBasis`,
   `exists_leadingWord_eq_mul_of_mem_span_symInitSet`).
3. **Semigroup-algebra bases, monoid normal forms, and the word problem (Corollary 3.3)**:
   explicit free module bases for $\mathbf{k}\langle X \mid \widetilde{S} \rangle$
   (`basisSymGSQuotient`, `basisSymGSQuotientField`) and $\mathbf{k}[S_n(\mathrm{Sym}_n)]$ indexed
   both by $\mathrm{Irr}(\widetilde{S})$ (`basisSymPermMonoidAlgebra`,
   `basisSymPermMonoidAlgebraField`) and by `↥(permFreeWords n ∪ canonicalPermWords n)`
   (`basisSymPermMonoidAlgebraExplicit`, `basisSymPermMonoidAlgebraExplicitField`), normal-form
   bijections (`bijective_mk_shirshovIrreducibles_symGSBasis`,
   `shirshovIrreduciblesEquivSymPermMonoid`, `bijective_mk_permFree_union_canonical`,
   `normalFormEquivSymPermMonoid`, `existsUnique_normalForm_symPermMonoid`), and the exact
   word-problem criterion `symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq`.
4. **Intended-domain witnesses ($n = 3$, $k = \mathbb{Q}$)**: simultaneous nonemptiness of all five
   families of $\widetilde{S}$ at $n = 3$ over $\mathbb{Q}$ (`nonempty_all_five_families_three`),
   non-commutativity of $S_3(\mathrm{Sym}_3)$ on degree-2 words (`symPermRel_three_of_mul_ne_comm`),
   and collapse of degree-3 permutation words (`symPermRel_three_perm_collapse`).

## Main declarations

- `Papers.«arxiv-1403.8076».linearIndependent_shirshovIrreducibles_symGSBasis`,
  `Papers.«arxiv-1403.8076».isGrobnerShirshovBasis_symGSBasis`,
  `Papers.«arxiv-1403.8076».isGrobnerShirshovBasis_symGSBasis_field`,
  `Papers.«arxiv-1403.8076».not_isGrobnerShirshovBasis_symInitSet_of_three_le`,
  `Papers.«arxiv-1403.8076».not_isGrobnerShirshovBasis_symInitSet_three`: Theorem 3.2 and necessity
  of Shirshov completion for `3 ≤ n`.
- `Papers.«arxiv-1403.8076».symTypeFamily`,
  `Papers.«arxiv-1403.8076».isTrivialMod_intersectionComp_symGSBasis`,
  `Papers.«arxiv-1403.8076».isTrivialMod_inclusionComp_symGSBasis`,
  `Papers.«arxiv-1403.8076».isTrivialMod_intersectionComp_symTypeFamily`,
  `Papers.«arxiv-1403.8076».isTrivialMod_inclusionComp_symTypeFamily`,
  `Papers.«arxiv-1403.8076».exists_leadingWord_eq_mul_of_mem_span_symGSBasis`,
  `Papers.«arxiv-1403.8076».exists_leadingWord_eq_mul_of_mem_span_symInitSet`: Section 4 Appendix
  composition triviality for all pairs $i \wedge j$ and leading-word divisibility.
- `Papers.«arxiv-1403.8076».basisSymGSQuotient`,
  `Papers.«arxiv-1403.8076».basisSymGSQuotientField`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebra`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebraField`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebraExplicit`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebraExplicitField`: Corollary 3.3 linear bases.
- `Papers.«arxiv-1403.8076».bijective_mk_shirshovIrreducibles_symGSBasis`,
  `Papers.«arxiv-1403.8076».shirshovIrreduciblesEquivSymPermMonoid`,
  `Papers.«arxiv-1403.8076».bijective_mk_permFree_union_canonical`,
  `Papers.«arxiv-1403.8076».normalFormEquivSymPermMonoid`,
  `Papers.«arxiv-1403.8076».existsUnique_normalForm_symPermMonoid`,
  `Papers.«arxiv-1403.8076».symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq`,
  `Papers.«arxiv-1403.8076».symPermMonoid_mk_eq_mk_iff`: Corollary 3.3 canonical normal forms and
  word-problem solution for $S_n(\mathrm{Sym}_n)$.
- `Papers.«arxiv-1403.8076».nonempty_all_five_families_three`,
  `Papers.«arxiv-1403.8076».symPermRel_three_of_mul_ne_comm`,
  `Papers.«arxiv-1403.8076».symPermMonoid_three_mul_ne_comm`,
  `Papers.«arxiv-1403.8076».symPermRel_three_perm_collapse`: $n = 3$ witnesses over $\mathbb{Q}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1403.8076v1`):

- Section 3, Theorem 3.2 (lines 397–400):
  `Papers.«arxiv-1403.8076».isGrobnerShirshovBasis_symGSBasis`,
  `Papers.«arxiv-1403.8076».isGrobnerShirshovBasis_symGSBasis_field`.
- Section 3 (proof of Theorem 3.2, lines 402–706) and Section 4 Appendix (lines 724–1251):
  `Papers.«arxiv-1403.8076».symTypeFamily`,
  `Papers.«arxiv-1403.8076».isTrivialMod_intersectionComp_symGSBasis`,
  `Papers.«arxiv-1403.8076».isTrivialMod_inclusionComp_symGSBasis`,
  `Papers.«arxiv-1403.8076».isTrivialMod_intersectionComp_symTypeFamily`,
  `Papers.«arxiv-1403.8076».isTrivialMod_inclusionComp_symTypeFamily`,
  `Papers.«arxiv-1403.8076».exists_leadingWord_eq_mul_of_mem_span_symGSBasis`.
- Section 3, Corollary 3.3 (lines 711–722):
  `Papers.«arxiv-1403.8076».basisSymGSQuotient`,
  `Papers.«arxiv-1403.8076».basisSymGSQuotientField`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebra`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebraField`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebraExplicit`,
  `Papers.«arxiv-1403.8076».basisSymPermMonoidAlgebraExplicitField`,
  `Papers.«arxiv-1403.8076».bijective_mk_shirshovIrreducibles_symGSBasis`,
  `Papers.«arxiv-1403.8076».shirshovIrreduciblesEquivSymPermMonoid`,
  `Papers.«arxiv-1403.8076».bijective_mk_permFree_union_canonical`,
  `Papers.«arxiv-1403.8076».normalFormEquivSymPermMonoid`,
  `Papers.«arxiv-1403.8076».existsUnique_normalForm_symPermMonoid`,
  `Papers.«arxiv-1403.8076».symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq`.
-/

public section

namespace Papers.arxiv_1403_8076

open scoped FreeMonoid.DegLex

/-! ### 1. Linear independence modulo $\mathrm{Id}(\widetilde{S})$ and Theorem 3.2 -/

section Theorem32

/-- Over any nontrivial commutative ring `k` and positive `n`, the cosets of
`MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)` are `k`-linearly independent in the quotient
algebra `MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)`. -/
theorem linearIndependent_shirshovIrreducibles_symGSBasis
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    LinearIndependent k
      (fun u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) ↦
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
          (MonoidAlgebra.single u.1 1)) := by
  let e := (symInitQuotientAlgEquivGSQuotient k n).toLinearEquiv
  rw [linearIndependent_iff]
  intro c hc
  apply linearIndependent_iff.mp
    (linearIndependent_shirshovIrreducibles_symGSBasis_mod_symInitSet k n) c
  apply e.injective
  rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hc
  rw [map_smul]
  exact congr_arg (c u • ·) (symInitQuotientAlgEquivGSQuotient_mk k n (MonoidAlgebra.single u.1 1))

/-- Under the degree-lexicographic order `FreeMonoid.DegLex`, `symGSBasis k n` ($\widetilde{S}$) is
a Gröbner–Shirshov basis in `MonoidAlgebra k (FreeMonoid (Fin n))` over any nontrivial commutative
ring `k` and positive `n`. -/
theorem isGrobnerShirshovBasis_symGSBasis
    (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    MonoidAlgebra.IsGrobnerShirshovBasis (symGSBasis k n) :=
  MonoidAlgebra.isGrobnerShirshovBasis_of_linearIndependent_shirshovIrreducibles
    (FreeMonoid.DegLex.isMonomialOrder (Fin n))
    (isMonicSet_symGSBasis k n)
    (linearIndependent_shirshovIrreducibles_symGSBasis k n)

/-- Under the degree-lexicographic order `FreeMonoid.DegLex`, `symGSBasis k n` ($\widetilde{S}$) is
a Gröbner–Shirshov basis in $\mathbf{k}\langle X \rangle$ over any field `k` and positive `n`. -/
theorem isGrobnerShirshovBasis_symGSBasis_field
    (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    MonoidAlgebra.IsGrobnerShirshovBasis (symGSBasis k n) :=
  isGrobnerShirshovBasis_symGSBasis k n

/-- For `3 ≤ n` over any nontrivial commutative ring `k`, the initial defining binomial set
`symInitSet k n` ($S = \{\mathbf{x}_\sigma - \mathbf{x}_\varepsilon \mid \sigma \neq 1\}$) is not a
Gröbner–Shirshov basis under `FreeMonoid.DegLex`: the Type-2 commutator
$x_2 \mathbf{x}_\varepsilon - \mathbf{x}_\varepsilon x_2 \in \mathrm{Id}(S)$ is nonzero, yet its
leading word $x_2 \mathbf{x}_\varepsilon$ contains no non-identity permutation subword. -/
theorem not_isGrobnerShirshovBasis_symInitSet_of_three_le
    (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ} (hn : 3 ≤ n) :
    ¬ MonoidAlgebra.IsGrobnerShirshovBasis (symInitSet k n) := by
  have : NeZero n := ⟨by omega⟩
  intro hGS
  let x₂ : Fin n := ⟨1, by omega⟩
  have hx₂ : x₂ ≠ 0 := by simp [x₂, Fin.ext_iff]
  have hf_mem : symType2Poly k x₂ ∈ TwoSidedIdeal.span (symInitSet k n) :=
    symType2Poly_mem_span_symInitSet x₂
  have hf_ne : symType2Poly k x₂ ≠ 0 := symType2Poly_ne_zero k hx₂
  have hlead_all := (MonoidAlgebra.isGrobnerShirshovBasis_iff_forall_leadingWord_mem_span
    (FreeMonoid.DegLex.isMonomialOrder (Fin n)) (isMonicSet_symInitSet k n)).mp hGS
  obtain ⟨s, hsS, hs, a, b, heq⟩ := hlead_all (symType2Poly k x₂) hf_mem hf_ne
  rcases mem_symInitSet_iff.mp hsS with ⟨σ, hσ, rfl⟩
  rw [leadingWord_symType2Poly k hx₂ hf_ne, leadingWord_symType1Poly k hs] at heq
  have hlist := congr_arg FreeMonoid.toList heq
  simp only [FreeMonoid.toList_mul, toList_genWord, toList_idPermWord, List.singleton_append]
    at hlist
  have hlen := congr_arg List.length hlist
  simp only [List.length_cons, List.length_finRange, List.length_append, length_toList_permWord]
    at hlen
  rcases (show a.toList.length = 1 ∧ b.toList.length = 0 ∨
      a.toList.length = 0 ∧ b.toList.length = 1 by omega) with ⟨ha1, hb0⟩ | ⟨ha0, hb1⟩
  · have hb_nil : b.toList = [] := List.length_eq_zero_iff.mp hb0
    rw [hb_nil, List.append_nil] at hlist
    have hlist' : [x₂] ++ List.finRange n = a.toList ++ (permWord σ).toList := hlist
    have hperm_eq : List.finRange n = (permWord σ).toList :=
      (List.append_inj hlist' (by rw [List.length_singleton, ha1])).2
    exact hσ (permWord_eq_idPermWord_iff.mp
      (FreeMonoid.ext (hperm_eq.symm.trans (toList_idPermWord n).symm)))
  · have ha_nil : a.toList = [] := List.length_eq_zero_iff.mp ha0
    rw [ha_nil, List.nil_append] at hlist
    have h0 : (permWord σ).toList[0]'(by simp; omega) = x₂ := by
      have hget := congrArg (fun l : List (Fin n) ↦ l[0]?) hlist
      rw [List.getElem?_cons_zero, List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at hget
      exact (Option.some.inj hget).symm
    have h2 : (permWord σ).toList[2]'(by simp; omega) = x₂ := by
      have hget := congrArg (fun l : List (Fin n) ↦ l[2]?) hlist
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp; omega),
        List.getElem_finRange, List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at hget
      exact (Option.some.inj hget).symm
    have hinj := ((nodup_toList_permWord σ).getElem_inj_iff
      (hi := by simp; omega) (hj := by simp; omega)).mp (h0.trans h2.symm)
    omega

/-- At `n = 3` over any nontrivial commutative ring `k`, `symInitSet k 3` is not a
Gröbner–Shirshov basis under `FreeMonoid.DegLex`. -/
theorem not_isGrobnerShirshovBasis_symInitSet_three (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ MonoidAlgebra.IsGrobnerShirshovBasis (symInitSet k 3) :=
  not_isGrobnerShirshovBasis_symInitSet_of_three_le k le_rfl

end Theorem32

/-! ### 2. Section 4 Appendix: triviality of all $i \wedge j$ compositions in $\widetilde{S}$ -/

noncomputable section Compositions

/-- Indexed family $S_1, S_2, S_3, S_4, S_5$ (`Fin 5`) of the five polynomial subsets comprising
`symGSBasis k n` ($\widetilde{S}$). -/
def symTypeFamily (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    Fin 5 → Set (MonoidAlgebra k (FreeMonoid (Fin n)))
  | ⟨0, _⟩ => symType1Set k n
  | ⟨1, _⟩ => symType2Set k n
  | ⟨2, _⟩ => symType3Set k n
  | ⟨3, _⟩ => symType4Set k n
  | ⟨4, _⟩ => symType5Set k n

lemma symTypeFamily_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] (idx : Fin 5) :
    symTypeFamily k n idx = match idx with
      | ⟨0, _⟩ => symType1Set k n
      | ⟨1, _⟩ => symType2Set k n
      | ⟨2, _⟩ => symType3Set k n
      | ⟨3, _⟩ => symType4Set k n
      | ⟨4, _⟩ => symType5Set k n := by rfl

@[simp, grind =] lemma symTypeFamily_zero (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symTypeFamily k n 0 = symType1Set k n := by rfl

@[simp, grind =] lemma symTypeFamily_one (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symTypeFamily k n 1 = symType2Set k n := by rfl

@[simp, grind =] lemma symTypeFamily_two (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symTypeFamily k n 2 = symType3Set k n := by rfl

@[simp, grind =] lemma symTypeFamily_three (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symTypeFamily k n 3 = symType4Set k n := by rfl

@[simp, grind =] lemma symTypeFamily_four (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symTypeFamily k n 4 = symType5Set k n := by rfl

/-- Each of the five families `symTypeFamily k n idx` is contained in `symGSBasis k n`. -/
theorem symTypeFamily_subset_symGSBasis (k : Type*) [Ring k] (n : ℕ) [NeZero n] (idx : Fin 5) :
    symTypeFamily k n idx ⊆ symGSBasis k n := by
  intro p hp
  rw [mem_symGSBasis_iff]
  match idx with
  | ⟨0, _⟩ => exact Or.inl hp
  | ⟨1, _⟩ => exact Or.inr (Or.inl hp)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl hp))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr hp)))

/-- The union of `symTypeFamily k n idx` over `idx : Fin 5` equals `symGSBasis k n`. -/
theorem iUnion_symTypeFamily_eq_symGSBasis (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    (⋃ idx : Fin 5, symTypeFamily k n idx) = symGSBasis k n := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (symTypeFamily_subset_symGSBasis k n)
  · intro p hp
    rw [Set.mem_iUnion]
    rcases mem_symGSBasis_iff.mp hp with h₁ | h₂ | h₃ | h₄ | h₅
    · exact ⟨0, h₁⟩
    · exact ⟨1, h₂⟩
    · exact ⟨2, h₃⟩
    · exact ⟨3, h₄⟩
    · exact ⟨4, h₅⟩

/-- Every intersection composition $(f, g)_w = f b - a g$ of polynomials $f, g \in \widetilde{S}$
with ambiguity $w = \bar{f} b = a \bar{g}$ and $|w| < |\bar{f}| + |\bar{g}|$ is trivial modulo
$(\widetilde{S}, w)$. -/
theorem isTrivialMod_intersectionComp_symGSBasis
    {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n]
    {f : MonoidAlgebra k (FreeMonoid (Fin n))} (hfS : f ∈ symGSBasis k n) (hf : f ≠ 0)
    {g : MonoidAlgebra k (FreeMonoid (Fin n))} (hgS : g ∈ symGSBasis k n) (hg : g ≠ 0)
    {w a b : FreeMonoid (Fin n)}
    (hw₁ : w = f.leadingWord hf * b) (hw₂ : w = a * g.leadingWord hg)
    (hlen : w.toList.length <
      (f.leadingWord hf).toList.length + (g.leadingWord hg).toList.length) :
    MonoidAlgebra.IsTrivialMod (symGSBasis k n) w
      (MonoidAlgebra.intersectionComp f g a b) :=
  (isGrobnerShirshovBasis_symGSBasis k n).intersection_trivial hfS hf hgS hg hw₁ hw₂ hlen

/-- Every inclusion composition $(f, g)_w = f - a g b$ of polynomials $f, g \in \widetilde{S}$
with ambiguity $w = \bar{f} = a \bar{g} b$ is trivial modulo $(\widetilde{S}, w)$. -/
theorem isTrivialMod_inclusionComp_symGSBasis
    {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n]
    {f : MonoidAlgebra k (FreeMonoid (Fin n))} (hfS : f ∈ symGSBasis k n) (hf : f ≠ 0)
    {g : MonoidAlgebra k (FreeMonoid (Fin n))} (hgS : g ∈ symGSBasis k n) (hg : g ≠ 0)
    {w a b : FreeMonoid (Fin n)}
    (hw₁ : w = f.leadingWord hf) (hw₂ : w = a * g.leadingWord hg * b) :
    MonoidAlgebra.IsTrivialMod (symGSBasis k n) w
      (MonoidAlgebra.inclusionComp f g a b) :=
  (isGrobnerShirshovBasis_symGSBasis k n).inclusion_trivial hfS hf hgS hg hw₁ hw₂

/-- For every pair of family indices `idx₁ idx₂ : Fin 5` and polynomials
`f ∈ symTypeFamily k n idx₁`, `g ∈ symTypeFamily k n idx₂`, every intersection composition
$(f, g)_w$ is trivial modulo `(symGSBasis k n, w)`. -/
theorem isTrivialMod_intersectionComp_symTypeFamily
    {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n] {idx₁ idx₂ : Fin 5}
    {f : MonoidAlgebra k (FreeMonoid (Fin n))} (hfS : f ∈ symTypeFamily k n idx₁) (hf : f ≠ 0)
    {g : MonoidAlgebra k (FreeMonoid (Fin n))} (hgS : g ∈ symTypeFamily k n idx₂) (hg : g ≠ 0)
    {w a b : FreeMonoid (Fin n)}
    (hw₁ : w = f.leadingWord hf * b) (hw₂ : w = a * g.leadingWord hg)
    (hlen : w.toList.length <
      (f.leadingWord hf).toList.length + (g.leadingWord hg).toList.length) :
    MonoidAlgebra.IsTrivialMod (symGSBasis k n) w
      (MonoidAlgebra.intersectionComp f g a b) :=
  isTrivialMod_intersectionComp_symGSBasis
    (symTypeFamily_subset_symGSBasis k n idx₁ hfS) hf
    (symTypeFamily_subset_symGSBasis k n idx₂ hgS) hg hw₁ hw₂ hlen

/-- For every pair of family indices `idx₁ idx₂ : Fin 5` and polynomials
`f ∈ symTypeFamily k n idx₁`, `g ∈ symTypeFamily k n idx₂`, every inclusion composition $(f, g)_w$
is trivial modulo `(symGSBasis k n, w)`. -/
theorem isTrivialMod_inclusionComp_symTypeFamily
    {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n] {idx₁ idx₂ : Fin 5}
    {f : MonoidAlgebra k (FreeMonoid (Fin n))} (hfS : f ∈ symTypeFamily k n idx₁) (hf : f ≠ 0)
    {g : MonoidAlgebra k (FreeMonoid (Fin n))} (hgS : g ∈ symTypeFamily k n idx₂) (hg : g ≠ 0)
    {w a b : FreeMonoid (Fin n)}
    (hw₁ : w = f.leadingWord hf) (hw₂ : w = a * g.leadingWord hg * b) :
    MonoidAlgebra.IsTrivialMod (symGSBasis k n) w
      (MonoidAlgebra.inclusionComp f g a b) :=
  isTrivialMod_inclusionComp_symGSBasis
    (symTypeFamily_subset_symGSBasis k n idx₁ hfS) hf
    (symTypeFamily_subset_symGSBasis k n idx₂ hgS) hg hw₁ hw₂

/-- Leading-word divisibility in $\mathrm{Id}(\widetilde{S})$: every nonzero polynomial
`f ∈ TwoSidedIdeal.span (symGSBasis k n)` has leading word $\bar{f} = a \bar{s} b$ for some
`s ∈ symGSBasis k n` and `a, b : FreeMonoid (Fin n)`. -/
theorem exists_leadingWord_eq_mul_of_mem_span_symGSBasis
    {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n]
    {f : MonoidAlgebra k (FreeMonoid (Fin n))}
    (hfI : f ∈ TwoSidedIdeal.span (symGSBasis k n)) (hf : f ≠ 0) :
    ∃ s ∈ symGSBasis k n, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid (Fin n),
      f.leadingWord hf = a * s.leadingWord hs * b :=
  (MonoidAlgebra.isGrobnerShirshovBasis_iff_forall_leadingWord_mem_span
    (FreeMonoid.DegLex.isMonomialOrder (Fin n)) (isMonicSet_symGSBasis k n)).mp
      (isGrobnerShirshovBasis_symGSBasis k n) f hfI hf

/-- Leading-word divisibility in $\mathrm{Id}(S) = \mathrm{Id}(\widetilde{S})$: every nonzero
polynomial `f ∈ TwoSidedIdeal.span (symInitSet k n)` has leading word $\bar{f} = a \bar{s} b$ for
some `s ∈ symGSBasis k n` and `a, b : FreeMonoid (Fin n)`. -/
theorem exists_leadingWord_eq_mul_of_mem_span_symInitSet
    {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n]
    {f : MonoidAlgebra k (FreeMonoid (Fin n))}
    (hfI : f ∈ TwoSidedIdeal.span (symInitSet k n)) (hf : f ≠ 0) :
    ∃ s ∈ symGSBasis k n, ∃ hs : s ≠ 0, ∃ a b : FreeMonoid (Fin n),
      f.leadingWord hf = a * s.leadingWord hs * b := by
  rw [← twoSidedIdeal_span_symGSBasis_eq_symInitSet k n] at hfI
  exact exists_leadingWord_eq_mul_of_mem_span_symGSBasis hfI hf

end Compositions

/-! ### 3. Corollary 3.3: semigroup-algebra bases, canonical normal forms, and word problem -/

noncomputable section AlgebraBases

/-- Canonical `k`-linear basis of the quotient algebra
`MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)` indexed by
`MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)`. -/
def basisSymGSQuotient (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    Module.Basis (MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) k
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)) :=
  (isGrobnerShirshovBasis_symGSBasis k n).basisQuotient
    (FreeMonoid.DegLex.isMonomialOrder (Fin n))

lemma basisSymGSQuotient_def (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    basisSymGSQuotient k n =
      (isGrobnerShirshovBasis_symGSBasis k n).basisQuotient
        (FreeMonoid.DegLex.isMonomialOrder (Fin n)) := by rfl

@[simp, grind =]
lemma basisSymGSQuotient_apply (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n]
    (u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) :
    basisSymGSQuotient k n u =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
        (MonoidAlgebra.single u.1 1) := by
  rw [basisSymGSQuotient_def, MonoidAlgebra.IsGrobnerShirshovBasis.basisQuotient_apply]

/-- Over any nontrivial commutative ring `k` and positive `n`, the projected
`symGSBasis k n`-irreducible words form a free `k`-module basis of
`MonoidAlgebra k (SymPermMonoid n)`. -/
def basisSymPermMonoidAlgebra (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    Module.Basis (MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) k
      (MonoidAlgebra k (SymPermMonoid n)) :=
  (basisSymGSQuotient k n).map (symMonoidAlgebraAlgEquivGSQuotient k n).symm.toLinearEquiv

lemma basisSymPermMonoidAlgebra_def (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    basisSymPermMonoidAlgebra k n =
      (basisSymGSQuotient k n).map
        (symMonoidAlgebraAlgEquivGSQuotient k n).symm.toLinearEquiv := by rfl

@[simp, grind =]
lemma basisSymPermMonoidAlgebra_apply (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n]
    (u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) :
    basisSymPermMonoidAlgebra k n u =
      MonoidAlgebra.single
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1) 1 := by
  rw [basisSymPermMonoidAlgebra_def, Module.Basis.map_apply, basisSymGSQuotient_apply]
  exact symMonoidAlgebraAlgEquivGSQuotient_symm_mk_single k n u.1 1

/-- Over any nontrivial commutative ring `k` and positive `n`, the projected words from
`permFreeWords n ∪ canonicalPermWords n` form a free `k`-module basis of
`MonoidAlgebra k (SymPermMonoid n)` whose index type does not depend on `k`. -/
def basisSymPermMonoidAlgebraExplicit (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) [NeZero n] :
    Module.Basis ↥(permFreeWords n ∪ canonicalPermWords n) k
      (MonoidAlgebra k (SymPermMonoid n)) :=
  (basisSymPermMonoidAlgebra k n).reindex
    (Equiv.subtypeEquivRight fun u ↦ Set.ext_iff.mp (shirshovIrreducibles_symGSBasis_eq k n) u)

lemma basisSymPermMonoidAlgebraExplicit_def (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ)
    [NeZero n] :
    basisSymPermMonoidAlgebraExplicit k n =
      (basisSymPermMonoidAlgebra k n).reindex
        (Equiv.subtypeEquivRight fun u ↦
          Set.ext_iff.mp (shirshovIrreducibles_symGSBasis_eq k n) u) := by rfl

@[simp, grind =]
lemma basisSymPermMonoidAlgebraExplicit_apply (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ)
    [NeZero n] (u : ↥(permFreeWords n ∪ canonicalPermWords n)) :
    basisSymPermMonoidAlgebraExplicit k n u =
      MonoidAlgebra.single
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1) 1 := by
  rw [basisSymPermMonoidAlgebraExplicit_def, Module.Basis.reindex_apply,
    basisSymPermMonoidAlgebra_apply]
  rfl

end AlgebraBases

noncomputable section FieldBasesAndNormalForms

/-- Field specialization of `basisSymGSQuotient`: `k`-linear basis of
$\mathbf{k}\langle X \mid \widetilde{S} \rangle$ over any field `k`. -/
def basisSymGSQuotientField (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    Module.Basis (MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) k
      (MonoidAlgebra k (FreeMonoid (Fin n)) ⧸ TwoSidedIdeal.span (symGSBasis k n)) :=
  basisSymGSQuotient k n

lemma basisSymGSQuotientField_def (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    basisSymGSQuotientField k n = basisSymGSQuotient k n := by rfl

@[simp, grind =]
lemma basisSymGSQuotientField_apply (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) :
    basisSymGSQuotientField k n u =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span (symGSBasis k n))
        (MonoidAlgebra.single u.1 1) := by
  rw [basisSymGSQuotientField_def, basisSymGSQuotient_apply]

/-- Field specialization of `basisSymPermMonoidAlgebra`: `k`-linear basis of
$\mathbf{k}[S_n(\mathrm{Sym}_n)]$ indexed by $\mathrm{Irr}(\widetilde{S})$ over any field `k`. -/
def basisSymPermMonoidAlgebraField (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    Module.Basis (MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) k
      (MonoidAlgebra k (SymPermMonoid n)) :=
  basisSymPermMonoidAlgebra k n

lemma basisSymPermMonoidAlgebraField_def (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    basisSymPermMonoidAlgebraField k n = basisSymPermMonoidAlgebra k n := by rfl

@[simp, grind =]
lemma basisSymPermMonoidAlgebraField_apply (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) :
    basisSymPermMonoidAlgebraField k n u =
      MonoidAlgebra.single
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1) 1 := by
  rw [basisSymPermMonoidAlgebraField_def, basisSymPermMonoidAlgebra_apply]

/-- Field specialization of `basisSymPermMonoidAlgebraExplicit`: `k`-linear basis of
$\mathbf{k}[S_n(\mathrm{Sym}_n)]$ indexed by `↥(permFreeWords n ∪ canonicalPermWords n)` over any
field `k`. -/
def basisSymPermMonoidAlgebraExplicitField (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    Module.Basis ↥(permFreeWords n ∪ canonicalPermWords n) k
      (MonoidAlgebra k (SymPermMonoid n)) :=
  basisSymPermMonoidAlgebraExplicit k n

lemma basisSymPermMonoidAlgebraExplicitField_def (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    basisSymPermMonoidAlgebraExplicitField k n = basisSymPermMonoidAlgebraExplicit k n := by rfl

@[simp, grind =]
lemma basisSymPermMonoidAlgebraExplicitField_apply (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (u : ↥(permFreeWords n ∪ canonicalPermWords n)) :
    basisSymPermMonoidAlgebraExplicitField k n u =
      MonoidAlgebra.single
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1) 1 := by
  rw [basisSymPermMonoidAlgebraExplicitField_def, basisSymPermMonoidAlgebraExplicit_apply]

/-- Over any commutative ring `k` and positive `n`, `symGSBasis k n` generates the same two-sided
ideal as `MonoidAlgebra.presentedMonoidRelSet k (permRel Set.univ)` presenting
`SymPermMonoid n`. -/
theorem twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet_univ
    (k : Type*) [CommRing k] (n : ℕ) [NeZero n] :
    TwoSidedIdeal.span (symGSBasis k n) =
      TwoSidedIdeal.span
        (MonoidAlgebra.presentedMonoidRelSet k
          (permRel (Set.univ : Set (Equiv.Perm (Fin n))))) := by
  rw [← symPermRel_def]
  exact twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet k n

/-- For any field `k` and positive `n`, the canonical quotient projection maps
`MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)` bijectively onto `SymPermMonoid n`. -/
theorem bijective_mk_shirshovIrreducibles_symGSBasis
    (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    Function.Bijective
      (fun u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) ↦
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1 :
          SymPermMonoid n)) :=
  (isGrobnerShirshovBasis_symGSBasis_field k n).bijective_presentedMonoidMk
    (FreeMonoid.DegLex.isMonomialOrder (Fin n))
    (twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet_univ k n)

/-- Canonical normal-form equivalence $\mathrm{Irr}(\widetilde{S}) \simeq S_n(\mathrm{Sym}_n)$
between `MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)` and `SymPermMonoid n` over any field
`k` and positive `n`. -/
def shirshovIrreduciblesEquivSymPermMonoid (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    MonoidAlgebra.shirshovIrreducibles (symGSBasis k n) ≃ SymPermMonoid n :=
  (isGrobnerShirshovBasis_symGSBasis_field k n).equivPresentedMonoid
    (FreeMonoid.DegLex.isMonomialOrder (Fin n))
    (twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet_univ k n)

lemma shirshovIrreduciblesEquivSymPermMonoid_def (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    shirshovIrreduciblesEquivSymPermMonoid k n =
      (isGrobnerShirshovBasis_symGSBasis_field k n).equivPresentedMonoid
        (FreeMonoid.DegLex.isMonomialOrder (Fin n))
        (twoSidedIdeal_span_symGSBasis_eq_presentedMonoidRelSet_univ k n) := by rfl

@[simp, grind =]
lemma shirshovIrreduciblesEquivSymPermMonoid_apply (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) :
    shirshovIrreduciblesEquivSymPermMonoid k n u =
      PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1 := by
  rw [shirshovIrreduciblesEquivSymPermMonoid_def,
    MonoidAlgebra.IsGrobnerShirshovBasis.equivPresentedMonoid_apply]

@[simp, grind =]
lemma shirshovIrreduciblesEquivSymPermMonoid_symm_mk (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (u : MonoidAlgebra.shirshovIrreducibles (symGSBasis k n)) :
    (shirshovIrreduciblesEquivSymPermMonoid k n).symm
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1) = u := by
  rw [shirshovIrreduciblesEquivSymPermMonoid_def,
    MonoidAlgebra.IsGrobnerShirshovBasis.equivPresentedMonoid_symm_mk]

@[simp, grind =]
lemma mk_shirshovIrreduciblesEquivSymPermMonoid_symm (k : Type*) [Field k] (n : ℕ) [NeZero n]
    (g : SymPermMonoid n) :
    PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n))))
        ((shirshovIrreduciblesEquivSymPermMonoid k n).symm g).1 = g := by
  rw [← shirshovIrreduciblesEquivSymPermMonoid_apply k n]
  exact (shirshovIrreduciblesEquivSymPermMonoid k n).apply_symm_apply g

/-- Purely monoid-theoretic normal-form bijection for $S_n(\mathrm{Sym}_n)$: for every positive
`n`, the canonical quotient projection maps `↥(permFreeWords n ∪ canonicalPermWords n)` bijectively
onto `SymPermMonoid n`. -/
theorem bijective_mk_permFree_union_canonical (n : ℕ) [NeZero n] :
    Function.Bijective
      (fun u : ↥(permFreeWords n ∪ canonicalPermWords n) ↦
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1 :
          SymPermMonoid n)) := by
  let eSet : ↥(permFreeWords n ∪ canonicalPermWords n) ≃
      MonoidAlgebra.shirshovIrreducibles (symGSBasis ℚ n) :=
    (Equiv.subtypeEquivRight fun u ↦
      Set.ext_iff.mp (shirshovIrreducibles_symGSBasis_field_eq ℚ n) u).symm
  exact (bijective_mk_shirshovIrreducibles_symGSBasis ℚ n).comp eSet.bijective

/-- Purely monoid-theoretic normal-form equivalence between
`↥(permFreeWords n ∪ canonicalPermWords n)` and `SymPermMonoid n` for every positive `n`. -/
def normalFormEquivSymPermMonoid (n : ℕ) [NeZero n] :
    ↥(permFreeWords n ∪ canonicalPermWords n) ≃ SymPermMonoid n :=
  Equiv.ofBijective
    (fun u : ↥(permFreeWords n ∪ canonicalPermWords n) ↦
      PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1)
    (bijective_mk_permFree_union_canonical n)

lemma normalFormEquivSymPermMonoid_def (n : ℕ) [NeZero n] :
    normalFormEquivSymPermMonoid n =
      Equiv.ofBijective
        (fun u : ↥(permFreeWords n ∪ canonicalPermWords n) ↦
          PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1)
        (bijective_mk_permFree_union_canonical n) := by rfl

@[simp, grind =]
lemma normalFormEquivSymPermMonoid_apply (n : ℕ) [NeZero n]
    (u : ↥(permFreeWords n ∪ canonicalPermWords n)) :
    normalFormEquivSymPermMonoid n u =
      PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1 := by
  rw [normalFormEquivSymPermMonoid_def, Equiv.ofBijective_apply]

@[simp, grind =]
lemma normalFormEquivSymPermMonoid_symm_mk (n : ℕ) [NeZero n]
    (u : ↥(permFreeWords n ∪ canonicalPermWords n)) :
    (normalFormEquivSymPermMonoid n).symm
        (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u.1) = u := by
  rw [← normalFormEquivSymPermMonoid_apply n u]
  exact (normalFormEquivSymPermMonoid n).symm_apply_apply u

@[simp, grind =]
lemma mk_normalFormEquivSymPermMonoid_symm (n : ℕ) [NeZero n] (g : SymPermMonoid n) :
    PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n))))
        ((normalFormEquivSymPermMonoid n).symm g).1 = g := by
  rw [← normalFormEquivSymPermMonoid_apply n]
  exact (normalFormEquivSymPermMonoid n).apply_symm_apply g

/-- Unique canonical normal form for elements of $S_n(\mathrm{Sym}_n)$ (`SymPermMonoid n`),
answering the Cedó–Jespers–Okniński normal-form problem for $H = \mathrm{Sym}_n$: every
`g : SymPermMonoid n` is represented by a unique word in
`permFreeWords n ∪ canonicalPermWords n`. -/
theorem existsUnique_normalForm_symPermMonoid (n : ℕ) [NeZero n] (g : SymPermMonoid n) :
    ∃! u : FreeMonoid (Fin n),
      (u ∈ permFreeWords n ∨ u ∈ canonicalPermWords n) ∧
        PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u = g := by
  let u₀ := (normalFormEquivSymPermMonoid n).symm g
  refine ⟨u₀.1, ⟨u₀.2, mk_normalFormEquivSymPermMonoid_symm n g⟩, fun u ⟨hu, hmk⟩ ↦ ?_⟩
  subst hmk
  exact congr_arg Subtype.val (normalFormEquivSymPermMonoid_symm_mk n ⟨u, hu⟩).symm

private lemma symWordInvariant_eq_of_permRel_univ_mk_eq {n : ℕ} {u v : FreeMonoid (Fin n)}
    (h : PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u =
      PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) v) :
    symWordInvariant u = symWordInvariant v := by
  have hsingle :
      MonoidAlgebra.single
          (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u) (1 : ℚ) =
        MonoidAlgebra.single
          (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) v) 1 := by
    rw [h]
  have hquot := congr_arg (symMonoidAlgebraAlgEquivInitQuotient ℚ n) hsingle
  rw [symMonoidAlgebraAlgEquivInitQuotient_single, symMonoidAlgebraAlgEquivInitQuotient_single]
    at hquot
  have hmem : MonoidAlgebra.single u (1 : ℚ) - MonoidAlgebra.single v 1 ∈
      TwoSidedIdeal.span (symInitSet ℚ n) :=
    TwoSidedIdeal.Quotient.eq.mp hquot
  have hlin := symWordInvariantLinearMap_eq_zero_of_mem_span_symInitSet hmem
  rw [map_sub, symWordInvariantLinearMap_single, symWordInvariantLinearMap_single, sub_eq_zero]
    at hlin
  exact (Finsupp.single_left_inj (one_ne_zero : (1 : ℚ) ≠ 0)).mp hlin

/-- Exact word-problem invariant theorem for $S_n(\mathrm{Sym}_n)$: for positive `n`, two words
`u, v : FreeMonoid (Fin n)` represent the same element under `symPermRel n` if and only if
`symWordInvariant u = symWordInvariant v`. -/
theorem symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq {n : ℕ} [NeZero n]
    {u v : FreeMonoid (Fin n)} :
    PresentedMonoid.mk (symPermRel n) u = PresentedMonoid.mk (symPermRel n) v ↔
      symWordInvariant u = symWordInvariant v := by
  rw [symPermRel_def]
  refine ⟨symWordInvariant_eq_of_permRel_univ_mk_eq, fun hinv ↦ ?_⟩
  let u₀ := (normalFormEquivSymPermMonoid n).symm
    (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u)
  let v₀ := (normalFormEquivSymPermMonoid n).symm
    (PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) v)
  have hu : PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u₀.1 =
      PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) u :=
    mk_normalFormEquivSymPermMonoid_symm n _
  have hv : PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) v₀.1 =
      PresentedMonoid.mk (permRel (Set.univ : Set (Equiv.Perm (Fin n)))) v :=
    mk_normalFormEquivSymPermMonoid_symm n _
  have hu_inv : symWordInvariant u₀.1 = symWordInvariant u :=
    symWordInvariant_eq_of_permRel_univ_mk_eq hu
  have hv_inv : symWordInvariant v₀.1 = symWordInvariant v :=
    symWordInvariant_eq_of_permRel_univ_mk_eq hv
  have huv₀ : u₀.1 = v₀.1 :=
    injOn_symWordInvariant n u₀.2 v₀.2 (hu_inv.trans (hinv.trans hv_inv.symm))
  rw [← hu, ← hv, huv₀]

/-- Explicit combinatorial solution to the word problem in $S_n(\mathrm{Sym}_n)$: two words
`u, v : FreeMonoid (Fin n)` project to the same element under `symPermRel n` if and only if either
`u ∈ permFreeWords n` and `u = v`, or both `u, v ∉ permFreeWords n` and `u` and `v` have equal
letter multiplicities at every generator `i : Fin n`. -/
theorem symPermMonoid_mk_eq_mk_iff {n : ℕ} [NeZero n] {u v : FreeMonoid (Fin n)} :
    PresentedMonoid.mk (symPermRel n) u = PresentedMonoid.mk (symPermRel n) v ↔
      (u ∈ permFreeWords n ∧ u = v) ∨
        (u ∉ permFreeWords n ∧ v ∉ permFreeWords n ∧
          ∀ i : Fin n, u.toList.count i = v.toList.count i) := by
  rw [symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq]
  by_cases hu : u ∈ permFreeWords n <;> by_cases hv : v ∈ permFreeWords n
  · simp [hu, hv]
  · simp only [symWordInvariant_of_mem_permFreeWords hu,
      symWordInvariant_of_notMem_permFreeWords hv, reduceCtorEq, hu, hv, not_true_eq_false,
      false_and, or_false, true_and, false_iff]
    rintro rfl
    exact hv hu
  · simp [hu, hv]
  · simp [hu, hv, funext_iff]

end FieldBasesAndNormalForms

/-! ### 4. Non-degenerate intended-domain witnesses (`n = 3`, `k = ℚ`) -/

section Witnesses

/-- Every word strictly shorter than `n` contains no permutation subword of length `n` and hence
belongs to `permFreeWords n`. -/
theorem mem_permFreeWords_of_length_lt {n : ℕ} {w : FreeMonoid (Fin n)}
    (hw : w.toList.length < n) : w ∈ permFreeWords n := by
  rw [mem_permFreeWords_iff]
  intro σ a b heq
  have hlen := congr_arg (fun u : FreeMonoid (Fin n) ↦ u.toList.length) heq
  simp only [FreeMonoid.toList_mul, List.length_append, length_toList_permWord] at hlen
  omega

/-- At `n = 3` over `ℚ` (the smallest rank at which Type-4 unsorted-tail relations exist), all five
polynomial families `symType1Set ℚ 3`..`symType5Set ℚ 3` in $\widetilde{S}$ are simultaneously
nonempty. -/
theorem nonempty_all_five_families_three :
    (symType1Set ℚ 3).Nonempty ∧
    (symType2Set ℚ 3).Nonempty ∧
    (symType3Set ℚ 3).Nonempty ∧
    (symType4Set ℚ 3).Nonempty ∧
    (symType5Set ℚ 3).Nonempty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨symType1Poly ℚ (cyclicPerm 3),
      mem_symType1Set_iff.mpr ⟨cyclicPerm 3, cyclicPerm_ne_one (by omega : 2 ≤ 3), rfl⟩⟩
  · exact ⟨symType2Poly ℚ (1 : Fin 3), mem_symType2Set_iff.mpr ⟨1, by decide, rfl⟩⟩
  · exact ⟨symType3Poly ℚ (1 : Fin 3) 1, mem_symType3Set_iff.mpr ⟨1, 1, by decide, le_rfl, rfl⟩⟩
  · let u : FreeMonoid (Fin 3) := genWord 2 * genWord 1
    have hu_list : u.toList = [2, 1] := by
      rw [FreeMonoid.toList_mul, toList_genWord, toList_genWord]
      rfl
    have hu_ne : ∀ a ∈ u.toList, a ≠ 0 := by rw [hu_list]; decide
    have hu_lt : FreeMonoid.sortWord u < u := by
      rw [FreeMonoid.sortWord_lt_self_iff_not_pairwise, hu_list]
      decide
    exact ⟨symType4Poly ℚ 3 u, symType4Poly_mem_symType4Set hu_ne hu_lt⟩
  · exact ⟨symType5Poly ℚ 3 (genWord 1),
      mem_symType5Set_iff.mpr ⟨genWord 1, by simp [toList_genWord], by simp [toList_genWord], rfl⟩⟩

/-- Non-commutativity of $S_3(\mathrm{Sym}_3)$ in degree 2: the products $x_1 x_2$ and $x_2 x_1$
remain distinct in `PresentedMonoid (symPermRel 3)` because both words have length $2 < 3$ and thus
lie in `permFreeWords 3`. -/
theorem symPermRel_three_of_mul_ne_comm :
    PresentedMonoid.of (symPermRel 3) 0 * PresentedMonoid.of (symPermRel 3) 1 ≠
      PresentedMonoid.of (symPermRel 3) 1 * PresentedMonoid.of (symPermRel 3) 0 := by
  change PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 0) *
      PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 1) ≠
    PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 1) *
      PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 0)
  rw [← genWord_def, ← genWord_def, ← map_mul, ← map_mul, ne_eq,
    symPermMonoid_mk_eq_mk_iff_symWordInvariant_eq]
  have h01 : (genWord (0 : Fin 3) * genWord 1) ∈ permFreeWords 3 :=
    mem_permFreeWords_of_length_lt (by simp [FreeMonoid.toList_mul, toList_genWord])
  have h10 : (genWord (1 : Fin 3) * genWord 0) ∈ permFreeWords 3 :=
    mem_permFreeWords_of_length_lt (by simp [FreeMonoid.toList_mul, toList_genWord])
  rw [symWordInvariant_of_mem_permFreeWords h01, symWordInvariant_of_mem_permFreeWords h10]
  intro hEq
  have hlist := congr_arg FreeMonoid.toList (Sum.inl.inj hEq)
  simp only [FreeMonoid.toList_mul, toList_genWord] at hlist
  revert hlist
  decide

/-- Degree-3 permutation collapse in $S_3(\mathrm{Sym}_3)$: $x_3 x_2 x_1 = x_1 x_2 x_3$ holds in
`PresentedMonoid (symPermRel 3)`. -/
theorem symPermRel_three_perm_collapse :
    PresentedMonoid.of (symPermRel 3) 2 * PresentedMonoid.of (symPermRel 3) 1 *
        PresentedMonoid.of (symPermRel 3) 0 =
      PresentedMonoid.of (symPermRel 3) 0 * PresentedMonoid.of (symPermRel 3) 1 *
        PresentedMonoid.of (symPermRel 3) 2 := by
  change PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 2) *
      PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 1) *
      PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 0) =
    PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 0) *
      PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 1) *
      PresentedMonoid.mk (symPermRel 3) (FreeMonoid.of 2)
  rw [← genWord_def, ← genWord_def, ← genWord_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  have hlhs : genWord (2 : Fin 3) * genWord 1 * genWord 0 = permWord (Equiv.swap 0 2) :=
    FreeMonoid.ext (by
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_genWord, toList_genWord,
        toList_genWord, toList_permWord]
      decide)
  have hrhs : genWord (0 : Fin 3) * genWord 1 * genWord 2 = idPermWord 3 :=
    FreeMonoid.ext (by
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_genWord, toList_genWord,
        toList_genWord, toList_idPermWord]
      decide)
  rw [hlhs, hrhs]
  exact symPermMonoid_mk_permWord (Equiv.swap 0 2)

/-- `SymPermMonoid 3` ($S_3(\mathrm{Sym}_3)$) is non-commutative: its first two generators do not
commute. -/
theorem symPermMonoid_three_mul_ne_comm :
    ∃ a b : SymPermMonoid 3, a * b ≠ b * a := by
  let r := permRel (Set.univ : Set (Equiv.Perm (Fin 3)))
  refine ⟨PresentedMonoid.of r 0, PresentedMonoid.of r 1, fun h ↦ ?_⟩
  have hmk : PresentedMonoid.mk r (FreeMonoid.of 0 * FreeMonoid.of 1) =
      PresentedMonoid.mk r (FreeMonoid.of 1 * FreeMonoid.of 0) := by
    rw [map_mul, map_mul]
    exact h
  rw [show r = symPermRel 3 from (symPermRel_def 3).symm, map_mul, map_mul] at hmk
  exact symPermRel_three_of_mul_ne_comm hmk

end Witnesses

end Papers.arxiv_1403_8076
end
