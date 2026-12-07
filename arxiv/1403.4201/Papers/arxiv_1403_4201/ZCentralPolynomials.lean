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

public import Papers.arxiv_1403_4201.MainResult
public import Papers.arxiv_1403_4201.ZpCentralBasic

/-!
# Section 9: $\mathbb{Z}$-Graded Central Polynomials of $M_n(K)$ (`arXiv:1403.4201v6`)

Formalizes Section 9 (`main.tex:1326-1384`) of Fonseca (*arXiv:1403.4201v6*):
1. **Lemma 9.1 (`\label{felipe20}`, `main.tex:1332-1360`)**:
   `evalGenericMatrix_intCanonical_diag_of_ne_zero`, `evalGenericMatrix_intCanonical_diag_inj`,
   and `evalGenericMatrix_intCanonical_entry_inj`.
2. **Theorem 9.2 (`main.tex:1366-1383`)**:
   `zCyclicCompletePoly` (generator `(15)`), `zCyclicCompletePoly_mem_gradedCentralSpace`,
   augmented-endomorphism witness `z_central_literal_false` (`zCentralGenSetLiteral`) with
   `standingHypotheses_z_inhabited`, and `gradedCentralSpace_int_eq` (`zCentralGenSet`)
   via `exists_int_completeSeq_split`.
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Lemma 9.1: Pairwise distinct generic entries -/

section Lemma91

private lemma genericWordEntryDeg_eq_of_monomial_eq {K X G : Type*} [CommRing K] [Nontrivial K]
    [Group G] {n : ℕ} {gbar : Fin n → G} {l₁ l₂ : List (X × G)} {a b : Fin n}
    (hmono : genericWordEntryMonomial K gbar l₁ a = genericWordEntryMonomial K gbar l₂ b) :
    genericWordEntryDeg gbar l₁ a = genericWordEntryDeg gbar l₂ b := by
  classical
  have hc := congrArg (fun P : Omega K X G n ↦ P.coeff (genericWordEntryDeg gbar l₁ a)) hmono
  rw [genericWordEntryMonomial_def, genericWordEntryMonomial_def,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
  by_cases hdeq : genericWordEntryDeg gbar l₂ b = genericWordEntryDeg gbar l₁ a
  · exact hdeq.symm
  · rw [ite_eq_right hdeq] at hc; exact False.elim (one_ne_zero hc)

private lemma evalGenericMatrix_cond_of_ne_zero {K X G : Type*} [CommRing K] [DecidableEq G]
    [Group G] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)} {a b : Fin n}
    (hne : evalGenericMatrix K X gbar (wordToPoly K w) a b ≠ 0) :
    a ∈ tupleIndexFinset gbar (wordDegTuple w) ∧
      tupleIndexSeq gbar (wordDegTuple w) a w.toList.length = b := by
  by_contra hnot
  rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot] at hne; exact hne rfl

/-- Under `intCanonicalTuple n`, a neutral $\mathbb{Z}$-graded word can only have non-zero generic
matrix entries on the main diagonal. -/
theorem evalGenericMatrix_intCanonical_diag_of_ne_zero {K X : Type*} [CommRing K] {n : ℕ}
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative ℤ) w = 1) {a b : Fin n}
    (hne : evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) a b ≠ 0) :
    a = b := by
  classical
  have hcond := evalGenericMatrix_cond_of_ne_zero (injective_intCanonicalTuple n) hne
  have hg := gbar_tupleIndexSeq_length (mem_tupleIndexFinset_iff.mp hcond.1)
  rw [length_wordDegTuple, hcond.2, prod_wordDegTuple, hwdeg, mul_one] at hg
  exact (injective_intCanonicalTuple n hg).symm

/-- **Lemma 9.1 (`\label{felipe20}`, `main.tex:1332-1360`)**:
For any non-empty neutral $\mathbb{Z}$-graded monomial $w \ne 1$ over a nontrivial commutative
ring $K$, all non-zero diagonal entries of
`evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w)` are pairwise distinct. -/
theorem evalGenericMatrix_intCanonical_diag_inj {K X : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {w : FreeMonoid (X × Multiplicative ℤ)} (hw : w ≠ 1)
    (_hwdeg : FreeMonoid.gradedWordDeg (Multiplicative ℤ) w = 1) {a b : Fin n}
    (ha : evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) a a ≠ 0)
    (heq : evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) a a =
      evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) b b) :
    a = b := by
  classical
  have ha_cond := evalGenericMatrix_cond_of_ne_zero (injective_intCanonicalTuple n) ha
  have hb_cond := evalGenericMatrix_cond_of_ne_zero (injective_intCanonicalTuple n) (heq ▸ ha)
  have hdeg : genericWordEntryDeg (intCanonicalTuple n) w.toList a =
      genericWordEntryDeg (intCanonicalTuple n) w.toList b := by
    apply genericWordEntryDeg_eq_of_monomial_eq (K := K)
    rwa [evalGenericMatrix_wordToPoly_apply (injective_intCanonicalTuple n),
      evalGenericMatrix_wordToPoly_apply (injective_intCanonicalTuple n),
      ite_eq_left ha_cond, ite_eq_left hb_cond] at heq
  let weight (d : GenericVar (Multiplicative ℤ) X n →₀ ℕ) : ℤ :=
    d.sum fun p e ↦ (e : ℤ) * (p.2.2.1 : ℤ)
  have hweight_add : ∀ d₁ d₂, weight (d₁ + d₂) = weight d₁ + weight d₂ := fun _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
  have hweight_sum : ∀ {m : ℕ} (g : Fin m → GenericVar (Multiplicative ℤ) X n),
      weight (∑ r : Fin m, Finsupp.single (g r) 1) = ∑ r : Fin m, ((g r).2.2.1 : ℤ) := by
    intro m g
    suffices ∀ s : Finset (Fin m),
        weight (∑ r ∈ s, Finsupp.single (g r) 1) = ∑ r ∈ s, ((g r).2.2.1 : ℤ) from this _
    intro s; induction s using Finset.cons_induction with
    | empty => simp [weight]
    | cons a s _ ih =>
      rw [Finset.sum_cons, hweight_add, ih, Finset.sum_cons]; congr 1; simp [weight]
  have hsum_k : ∀ {k : Fin n}, k ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple w) →
      (∑ r : Fin w.toList.length,
        ((tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) k r.1).1 : ℤ)) =
        (w.toList.length : ℤ) * (k.1 : ℤ) + ∑ r : Fin w.toList.length,
          Multiplicative.toAdd (((wordDegTuple w).take r.1).prod) := fun {k} hk ↦ by
    calc ∑ r : Fin w.toList.length,
          ((tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) k r.1).1 : ℤ) =
        ∑ r : Fin w.toList.length,
          ((k.1 : ℤ) + Multiplicative.toAdd (((wordDegTuple w).take r.1).prod)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr_le : r.1 ≤ (wordDegTuple w).length := by rw [length_wordDegTuple]; exact r.2.le
          simpa [intCanonicalTuple_def, toAdd_mul] using
            congrArg Multiplicative.toAdd (gbar_tupleIndexSeq hk hr_le)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have hwa := congrArg weight hdeg
  rw [genericWordEntryDeg_def, genericWordEntryDeg_def, hweight_sum, hweight_sum] at hwa
  simp only [← wordDegTuple_def] at hwa
  rw [hsum_k (mem_tupleIndexFinset_iff.mp ha_cond.1),
    hsum_k (mem_tupleIndexFinset_iff.mp hb_cond.1)] at hwa
  have hlen_ne : (w.toList.length : ℤ) ≠ 0 := fun h0 ↦
    hw (FreeMonoid.ext (List.eq_nil_of_length_eq_zero (Int.ofNat.inj h0)))
  exact Fin.ext (Int.ofNat.inj (Int.eq_of_mul_eq_mul_left hlen_ne (add_right_cancel hwa)))

/-- Full matrix-entry form of **Lemma 9.1**:
for `w ≠ 1` of $\mathbb{Z}$-degree `0`, any two equal non-zero entries of
`evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w)` occur at the same position. -/
theorem evalGenericMatrix_intCanonical_entry_inj {K X : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {w : FreeMonoid (X × Multiplicative ℤ)} (hw : w ≠ 1)
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative ℤ) w = 1) {a₁ b₁ a₂ b₂ : Fin n}
    (h1 : evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) a₁ b₁ ≠ 0)
    (heq : evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) a₁ b₁ =
      evalGenericMatrix K X (intCanonicalTuple n) (wordToPoly K w) a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hab₁ := evalGenericMatrix_intCanonical_diag_of_ne_zero hwdeg h1
  have hab₂ := evalGenericMatrix_intCanonical_diag_of_ne_zero hwdeg (heq ▸ h1)
  subst hab₁ hab₂
  have ha := evalGenericMatrix_intCanonical_diag_inj hw hwdeg h1 heq; exact ⟨ha, ha⟩

end Lemma91

/-! ### 2. Generators `(12)–(15)` for Theorem 9.2 and Centrality Inclusion -/

section ZCentralGenerators

/-- Optional variable factor in `(12)–(14)`, mapping `none` to `1` and `some p` to `ι K p`. -/
noncomputable def optVarPoly (K : Type*) {X G : Type*} [CommSemiring K]
    (z : Option (X × G)) : FreeAlgebra K (X × G) := z.elim 1 (ι K)

/-- Definitional expansion of `optVarPoly`. -/
theorem optVarPoly_def (K : Type*) {X G : Type*} [CommSemiring K] (z : Option (X × G)) :
    optVarPoly K z = z.elim 1 (ι K) := by rfl

/-- Evaluating `optVarPoly` on `none` gives `1`. -/
@[simp] theorem optVarPoly_none (K : Type*) {X G : Type*} [CommSemiring K] :
    optVarPoly K (none : Option (X × G)) = 1 := by rfl

/-- Evaluating `optVarPoly` on `some p` gives `FreeAlgebra.ι K p`. -/
@[simp] theorem optVarPoly_some (K : Type*) {X G : Type*} [CommSemiring K] (p : X × G) :
    optVarPoly K (some p) = ι K p := by rfl

/-- Every `optVarPoly K z` is homogeneous in `FreeAlgebra.gradedGrading K X G`. -/
theorem optVarPoly_mem_gradedGrading {K X G : Type*} [CommRing K] [Monoid G]
    (z : Option (X × G)) : ∃ g : Additive G, optVarPoly K z ∈ gradedGrading K X G g := by
  cases z with
  | none => exact ⟨0, SetLike.one_mem_graded _⟩
  | some p => exact ⟨Additive.ofMul p.2, ι_mem_gradedGrading p.1 p.2⟩

/-- Generator `(15)` (`main.tex:1377-1380`): the $\mathbb{Z}$-graded cyclic complete polynomial
$\sum_{\sigma \in H_n} x_{\sigma(1)} \cdots x_{\sigma(n)}$ associated with variables
`x : Fin n → X` and integer degrees `d : Fin n → ℤ`. -/
noncomputable def zCyclicCompletePoly (K : Type*) {X : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → X) (d : Fin n → ℤ) : FreeAlgebra K (X × Multiplicative ℤ) :=
  (@Finset.univ (cyclicPermSubgroup n) (Fintype.ofFinite _)).sum fun σ ↦
    ((List.finRange n).map fun i ↦ ι K (x (σ.1 i), Multiplicative.ofAdd (d (σ.1 i)))).prod

/-- Definitional expansion of `zCyclicCompletePoly`. -/
theorem zCyclicCompletePoly_def (K : Type*) {X : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → X) (d : Fin n → ℤ) :
    zCyclicCompletePoly K x d =
      (@Finset.univ (cyclicPermSubgroup n) (Fintype.ofFinite _)).sum fun σ ↦
        ((List.finRange n).map fun i ↦
          ι K (x (σ.1 i), Multiplicative.ofAdd (d (σ.1 i)))).prod := by rfl

private lemma zCyclicCompletePoly_eq_sum_subtype {K X : Type*} [CommRing K] {n : ℕ}
    [Fintype (cyclicPermSubgroup n)] (x : Fin n → X) (d : Fin n → ℤ) :
    zCyclicCompletePoly K x d = ∑ σ : cyclicPermSubgroup n, ((List.finRange n).map fun i ↦
      ι K (x (σ.1 i), Multiplicative.ofAdd (d (σ.1 i)))).prod := by
  rw [zCyclicCompletePoly_def]; exact Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl

/-- Expansion of `zCyclicCompletePoly` as a sum over cyclic shifts `t : Fin n` when `[NeZero n]`.
-/
theorem zCyclicCompletePoly_eq_sum_fin {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (x : Fin n → X) (d : Fin n → ℤ) :
    zCyclicCompletePoly K x d = ∑ t : Fin n, ((List.finRange n).map fun i ↦
      ι K (x (cyclicShiftFin t.1 i), Multiplicative.ofAdd (d (cyclicShiftFin t.1 i)))).prod := by
  classical
  rw [zCyclicCompletePoly_eq_sum_subtype]
  exact (Fintype.sum_equiv (cyclicShiftFinEquivCyclicPermSubgroup n) _ _ fun _ ↦ by simp).symm

/-- Every `zCyclicCompletePoly K x d` is homogeneous of $\mathbb{Z}$-degree `∑ i : Fin n, d i`. -/
theorem zCyclicCompletePoly_mem_gradedGrading {K X : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → X) (d : Fin n → ℤ) :
    zCyclicCompletePoly K x d ∈ gradedGrading K X (Multiplicative ℤ)
        (Additive.ofMul (Multiplicative.ofAdd (∑ i : Fin n, d i))) := by
  classical
  rw [zCyclicCompletePoly_eq_sum_subtype]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  have hmem := list_prod_map_ι_mem_gradedGrading (R := K) (X := X) (G := Multiplicative ℤ)
    ((List.finRange n).map fun i ↦ (x (σ.1 i), Multiplicative.ofAdd (d (σ.1 i))))
  have hdeg : Additive.ofMul (FreeMonoid.gradedWordDeg (Multiplicative ℤ)
      (FreeMonoid.ofList ((List.finRange n).map fun i ↦
        (x (σ.1 i), Multiplicative.ofAdd (d (σ.1 i)))))) =
      Additive.ofMul (Multiplicative.ofAdd (∑ i : Fin n, d i)) := by
    rw [FreeMonoid.gradedWordDeg_ofList, List.map_map]
    change Additive.ofMul (((List.finRange n).map fun i ↦
      Multiplicative.ofAdd (d (σ.1 i))).prod) = _
    rw [← Fin.prod_univ_def, ← ofAdd_sum, Equiv.sum_comp σ.1 d]
  rw [List.map_map] at hmem; rwa [hdeg] at hmem

/-- When `[NeZero n]`, `zCyclicCompletePoly K x d` has zero constant term. -/
theorem evalZeroAlgHom_zCyclicCompletePoly {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (x : Fin n → X) (d : Fin n → ℤ) : evalZeroAlgHom K (zCyclicCompletePoly K x d) = 0 := by
  rw [zCyclicCompletePoly_eq_sum_fin, map_sum, Finset.sum_eq_zero]; intro t _
  let w : FreeMonoid (X × Multiplicative ℤ) := FreeMonoid.ofList ((List.finRange n).map fun i ↦
    (x (cyclicShiftFin t.1 i), Multiplicative.ofAdd (d (cyclicShiftFin t.1 i))))
  have hw1 : w ≠ 1 := fun hw ↦ by
    have hlen := congr_arg (fun u : FreeMonoid (X × Multiplicative ℤ) ↦ u.toList.length) hw
    simp [w, NeZero.ne n] at hlen
  have hpoly : ((List.finRange n).map fun i ↦
      ι K (x (cyclicShiftFin t.1 i), Multiplicative.ofAdd (d (cyclicShiftFin t.1 i)))).prod =
      wordToPoly K w := by rw [wordToPoly_ofList, List.map_map]; rfl
  rw [hpoly]; exact evalZeroAlgHom_wordToPoly_of_ne_one hw1

/-- Projecting `intCanonicalGrading K S n` modulo $n$ lands inside `zmodCanonicalGrading K S n`.
-/
theorem intCanonicalGrading_le_zmodCanonicalGrading {K S : Type*} [CommRing K] [Semiring S]
    [Algebra K S] (n : ℕ) (k : ℤ) :
    intCanonicalGrading K S n (Additive.ofMul (Multiplicative.ofAdd k)) ≤
      zmodCanonicalGrading K S n (Additive.ofMul (Multiplicative.ofAdd (k : ZMod n))) := by
  intro M hM; rw [mem_elementaryGrading_iff] at hM ⊢; intro a b hab; apply hM a b; intro heq
  apply hab; have h1 := congr_arg Multiplicative.toAdd heq
  simp only [intCanonicalTuple_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toMul_ofMul] at h1
  apply Multiplicative.toAdd.injective
  simp only [zmodCanonicalTuple_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toMul_ofMul]
  simpa using congr_arg (Int.cast : ℤ → ZMod n) h1

/-- **Centrality of `(15)` (`main.tex:1377-1380`)**:
For `[NeZero n]`, if `(d i : ZMod n)` is a complete sequence of $\mathbb{Z}_n$, then
`zCyclicCompletePoly K x d` is a $\mathbb{Z}$-graded central polynomial of $M_n(K)$. -/
theorem zCyclicCompletePoly_mem_gradedCentralSpace {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (x : Fin n → X) {d : Fin n → ℤ} (hd : IsCompleteSeq (fun i ↦ (d i : ZMod n))) :
    zCyclicCompletePoly K x d ∈ gradedCentralSpace K X (intCanonicalGrading K K n) := by
  classical
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  refine ⟨evalZeroAlgHom_zCyclicCompletePoly x d, fun v hv ↦ ?_⟩
  let v' : Fin n × Multiplicative (ZMod n) → Matrix (Fin n) (Fin n) K := fun p ↦
    if p.2 = Multiplicative.ofAdd (d p.1 : ZMod n) then
      v (x p.1, Multiplicative.ofAdd (d p.1)) else 0
  have hv' : IsGradedValuation (zmodCanonicalGrading K K n) v' := fun i g ↦ by
    dsimp [v']; split_ifs with hg
    · subst hg; exact intCanonicalGrading_le_zmodCanonicalGrading n (d i)
        (hv (x i) (Multiplicative.ofAdd (d i)))
    · exact Submodule.zero_mem _
  have heq : FreeAlgebra.lift K v (zCyclicCompletePoly K x d) =
      FreeAlgebra.lift K v' (cyclicCompletePoly K (X := Fin n) id fun i ↦ (d i : ZMod n)) := by
    rw [zCyclicCompletePoly_eq_sum_fin, cyclicCompletePoly_eq_sum_fin, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [map_list_prod, List.map_map]; congr 1
    refine List.map_congr_left fun i _ ↦ ?_; simp [v']
  rw [heq]
  have hcent := cyclicCompletePoly_mem_gradedCentralSpace (K := K) (X := Fin n) id hd
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff] at hcent; exact hcent.2 v' hv'

private lemma intCanonicalGrading_eq_bot_of_le_natAbs {K S : Type*} [CommRing K] [Semiring S]
    [Algebra K S] {n : ℕ} {h : Multiplicative ℤ} (hn : n ≤ (Multiplicative.toAdd h).natAbs) :
    intCanonicalGrading K S n (Additive.ofMul h) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro M hM; rw [mem_elementaryGrading_iff] at hM
  apply Matrix.ext; intro a b; rw [Matrix.zero_apply]; apply hM a b; intro heq
  have h1 := congr_arg Multiplicative.toAdd heq
  simp only [intCanonicalTuple_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toMul_ofMul] at h1
  have ha : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _; have hb : (0 : ℤ) ≤ b.1 := Int.natCast_nonneg _
  have ha' : (a.1 : ℤ) < n := Int.ofNat_lt.mpr a.2; have hb' : (b.1 : ℤ) < n := Int.ofNat_lt.mpr b.2
  omega

/-- Literal generating set `(12)–(15)` of `main.tex:1369-1382`, where `z₁, z₂` are literally
required to be single graded variables in `X × Multiplicative ℤ` (`main.tex:1382`). -/
def zCentralGenSetLiteral (K X : Type*) [CommRing K] (n : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative ℤ)) :=
  {f | (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ x₁ x₂ : X, f = ι K z₁ *
        (ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) * ι K z₂) ∨
      (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ (x₁ x₂ x₃ : X) (h : Multiplicative ℤ), h ≠ 1 ∧
        f = ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * ι K z₂) ∨
      (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ (x₁ : X) (h : Multiplicative ℤ),
        n ≤ (Multiplicative.toAdd h).natAbs ∧ f = ι K z₁ * ι K (x₁, h) * ι K z₂) ∨
      (∃ (x : Fin n → X) (d : Fin n → ℤ), IsCompleteSeq (fun i ↦ (d i : ZMod n)) ∧
        (∀ i, (d i).natAbs < n) ∧ f = zCyclicCompletePoly K x d)}

/-- Definitional expansion of `zCentralGenSetLiteral`. -/
theorem zCentralGenSetLiteral_def (K X : Type*) [CommRing K] (n : ℕ) :
    zCentralGenSetLiteral K X n =
      {f | (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ x₁ x₂ : X, f = ι K z₁ *
            (ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
            ι K z₂) ∨
          (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ (x₁ x₂ x₃ : X) (h : Multiplicative ℤ), h ≠ 1 ∧
            f = ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
              ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * ι K z₂) ∨
          (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ (x₁ : X) (h : Multiplicative ℤ),
            n ≤ (Multiplicative.toAdd h).natAbs ∧ f = ι K z₁ * ι K (x₁, h) * ι K z₂) ∨
          (∃ (x : Fin n → X) (d : Fin n → ℤ), IsCompleteSeq (fun i ↦ (d i : ZMod n)) ∧
            (∀ i, (d i).natAbs < n) ∧ f = zCyclicCompletePoly K x d)} := by rfl

/-- Membership characterization for `zCentralGenSetLiteral`. -/
@[simp] theorem mem_zCentralGenSetLiteral_iff {K X : Type*} [CommRing K] {n : ℕ}
    {f : FreeAlgebra K (X × Multiplicative ℤ)} :
    f ∈ zCentralGenSetLiteral K X n ↔
      (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ x₁ x₂ : X, f = ι K z₁ *
        (ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) * ι K z₂) ∨
      (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ (x₁ x₂ x₃ : X) (h : Multiplicative ℤ), h ≠ 1 ∧
        f = ι K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * ι K z₂) ∨
      (∃ z₁ z₂ : X × Multiplicative ℤ, ∃ (x₁ : X) (h : Multiplicative ℤ),
        n ≤ (Multiplicative.toAdd h).natAbs ∧ f = ι K z₁ * ι K (x₁, h) * ι K z₂) ∨
      (∃ (x : Fin n → X) (d : Fin n → ℤ), IsCompleteSeq (fun i ↦ (d i : ZMod n)) ∧
        (∀ i, (d i).natAbs < n) ∧ f = zCyclicCompletePoly K x d) := by rfl

/-- Generating set `(12)–(15)` of `main.tex:1369-1382`, allowing `z₁, z₂` in `(12)–(14)` to be
optionally empty (`z₁, z₂ : Option (X × Multiplicative ℤ)`) under augmented
$T_{\mathbb{Z}}$-spaces. -/
def zCentralGenSet (K X : Type*) [CommRing K] (n : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative ℤ)) :=
  {f | (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ x₁ x₂ : X, f = optVarPoly K z₁ *
        (ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
        optVarPoly K z₂) ∨
      (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ (x₁ x₂ x₃ : X) (h : Multiplicative ℤ),
        h ≠ 1 ∧ f = optVarPoly K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * optVarPoly K z₂) ∨
      (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ (x₁ : X) (h : Multiplicative ℤ),
        n ≤ (Multiplicative.toAdd h).natAbs ∧ f = optVarPoly K z₁ * ι K (x₁, h) * optVarPoly K z₂) ∨
      (∃ (x : Fin n → X) (d : Fin n → ℤ), IsCompleteSeq (fun i ↦ (d i : ZMod n)) ∧
        (∀ i, (d i).natAbs < n) ∧ f = zCyclicCompletePoly K x d)}

/-- Definitional expansion of `zCentralGenSet`. -/
theorem zCentralGenSet_def (K X : Type*) [CommRing K] (n : ℕ) :
    zCentralGenSet K X n =
      {f | (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ x₁ x₂ : X, f = optVarPoly K z₁ *
            (ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
            optVarPoly K z₂) ∨
          (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ (x₁ x₂ x₃ : X) (h : Multiplicative ℤ),
            h ≠ 1 ∧ f = optVarPoly K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
              ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * optVarPoly K z₂) ∨
          (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ (x₁ : X) (h : Multiplicative ℤ),
            n ≤ (Multiplicative.toAdd h).natAbs ∧
            f = optVarPoly K z₁ * ι K (x₁, h) * optVarPoly K z₂) ∨
          (∃ (x : Fin n → X) (d : Fin n → ℤ), IsCompleteSeq (fun i ↦ (d i : ZMod n)) ∧
            (∀ i, (d i).natAbs < n) ∧ f = zCyclicCompletePoly K x d)} := by rfl

/-- Membership characterization for `zCentralGenSet`. -/
@[simp] theorem mem_zCentralGenSet_iff {K X : Type*} [CommRing K] {n : ℕ}
    {f : FreeAlgebra K (X × Multiplicative ℤ)} :
    f ∈ zCentralGenSet K X n ↔
      (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ x₁ x₂ : X, f = optVarPoly K z₁ *
        (ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) - ι K (x₂, 1) * ι K (x₁, 1)) *
        optVarPoly K z₂) ∨
      (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ (x₁ x₂ x₃ : X) (h : Multiplicative ℤ),
        h ≠ 1 ∧ f = optVarPoly K z₁ * (ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h)) * optVarPoly K z₂) ∨
      (∃ z₁ z₂ : Option (X × Multiplicative ℤ), ∃ (x₁ : X) (h : Multiplicative ℤ),
        n ≤ (Multiplicative.toAdd h).natAbs ∧ f = optVarPoly K z₁ * ι K (x₁, h) * optVarPoly K z₂) ∨
      (∃ (x : Fin n → X) (d : Fin n → ℤ), IsCompleteSeq (fun i ↦ (d i : ZMod n)) ∧
        (∀ i, (d i).natAbs < n) ∧ f = zCyclicCompletePoly K x d) := by rfl

private lemma satisfiesGradedCentralPoly_mul_around_of_mem_gradedTIdeal
    {K X : Type*} [CommRing K] {n : ℕ} {m : FreeAlgebra K (X × Multiplicative ℤ)}
    (hm_id : m ∈ gradedTIdeal K X (intCanonicalGrading K K n))
    (hm0 : evalZeroAlgHom K m = 0) (z₁ z₂ : Option (X × Multiplicative ℤ)) :
    optVarPoly K z₁ * m * optVarPoly K z₂ ∈
      gradedCentralSpace K X (intCanonicalGrading K K n) := by
  rw [mem_gradedCentralSpace_iff]
  refine SatisfiesGradedCentralPoly.of_satisfiesGradedPoly
    (by rw [map_mul, map_mul, hm0, mul_zero, zero_mul]) ?_
  rw [← mem_gradedTIdeal_iff]
  exact (gradedTIdeal K X (intCanonicalGrading K K n)).mul_mem_right _ _
    ((gradedTIdeal K X (intCanonicalGrading K K n)).mul_mem_left _ _ hm_id)

private lemma mul_around_mem_gradedGrading {K X G : Type*} [CommRing K] [Monoid G]
    (z₁ z₂ : Option (X × G)) {m : FreeAlgebra K (X × G)} {g : Additive G}
    (hm : m ∈ gradedGrading K X G g) :
    ∃ d : Additive G, optVarPoly K z₁ * m * optVarPoly K z₂ ∈ gradedGrading K X G d := by
  obtain ⟨g₁, hg₁⟩ := optVarPoly_mem_gradedGrading (K := K) z₁
  obtain ⟨g₂, hg₂⟩ := optVarPoly_mem_gradedGrading (K := K) z₂
  exact ⟨g₁ + g + g₂, SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hg₁ hm) hg₂⟩

/-- For `[NeZero n]`, every polynomial in the $T_{\mathbb{Z}}$-space generated by `(12)–(15)` is a
$\mathbb{Z}$-graded central polynomial of $M_n(K)$. -/
theorem gradedTSpaceSpan_zCentralGenSet_le_gradedCentralSpace {K X : Type*} [CommRing K]
    {n : ℕ} [NeZero n] :
    gradedTSpaceSpan K (zCentralGenSet K X n) ≤
      gradedCentralSpace K X (intCanonicalGrading K K n) := by
  refine gradedTSpaceSpan_le_gradedCentralSpace_of_homogeneous fun f hf ↦ ?_
  rw [mem_zCentralGenSet_iff] at hf
  rcases hf with ⟨z₁, z₂, x₁, x₂, rfl⟩ | ⟨z₁, z₂, x₁, x₂, x₃, h, hh, rfl⟩ |
      ⟨z₁, z₂, x₁, h, hn, rfl⟩ | ⟨x, d, hd, _, rfl⟩
  · have hid := commNeutralGenSet_subset_gradedTIdeal_elementary (K := K) (X := X)
      (S := K) (injective_intCanonicalTuple n) (mem_commNeutralGenSet_iff.mpr ⟨x₁, x₂, rfl⟩)
    have h0 : (Additive.ofMul (1 : Multiplicative ℤ) + Additive.ofMul (1 : Multiplicative ℤ) :
        Additive (Multiplicative ℤ)) = 0 := by apply Additive.toMul.injective; simp
    have hhom : ι K (x₁, (1 : Multiplicative ℤ)) * ι K (x₂, 1) -
          ι K (x₂, 1) * ι K (x₁, 1) ∈ gradedGrading K X (Multiplicative ℤ) 0 := by
      refine Submodule.sub_mem _ ?_ ?_ <;>
      · rw [← h0]; exact SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)
    exact ⟨satisfiesGradedCentralPoly_mul_around_of_mem_gradedTIdeal hid (by simp) z₁ z₂,
      mul_around_mem_gradedGrading z₁ z₂ hhom⟩
  · have hid := commTripleGenSet_subset_gradedTIdeal_elementary (K := K) (X := X)
      (S := K) (injective_intCanonicalTuple n)
      (mem_commTripleGenSet_iff.mpr ⟨x₁, x₂, x₃, h, hh, rfl⟩)
    have hdeg : Additive.ofMul h + Additive.ofMul h⁻¹ + Additive.ofMul h = Additive.ofMul h := by
      apply Additive.toMul.injective; simp
    have hhom : ι K (x₁, h) * ι K (x₂, h⁻¹) * ι K (x₃, h) -
          ι K (x₃, h) * ι K (x₂, h⁻¹) * ι K (x₁, h) ∈
        gradedGrading K X (Multiplicative ℤ) (Additive.ofMul h) := by
      refine Submodule.sub_mem _ ?_ ?_ <;>
      · rw [← hdeg]; exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)) (ι_mem_gradedGrading _ _)
    exact ⟨satisfiesGradedCentralPoly_mul_around_of_mem_gradedTIdeal hid (by simp) z₁ z₂,
      mul_around_mem_gradedGrading z₁ z₂ hhom⟩
  · have hid : ι K (x₁, h) ∈ gradedTIdeal K X (intCanonicalGrading K K n) := by
      rw [← grade_eq_bot_iff_ι_mem_gradedTIdeal]; exact intCanonicalGrading_eq_bot_of_le_natAbs hn
    exact ⟨satisfiesGradedCentralPoly_mul_around_of_mem_gradedTIdeal hid (by simp) z₁ z₂,
      mul_around_mem_gradedGrading z₁ z₂ (ι_mem_gradedGrading x₁ h)⟩
  · exact ⟨zCyclicCompletePoly_mem_gradedCentralSpace x hd, _,
      zCyclicCompletePoly_mem_gradedGrading x d⟩

end ZCentralGenerators

/-! ### 3. Augmented-Endomorphism Witness for Theorem 9.2 (`main.tex:1366-1383`) and Non-Vacuity -/

section DisproofAndNonVacuity

private def augSqSubmodule (K X G : Type*) [CommRing K] :
    Submodule K (FreeAlgebra K (X × G)) where
  carrier := {f | ∀ w : FreeMonoid (X × G), wordCoeff f w ≠ 0 → 2 ≤ w.toList.length}
  zero_mem' w hw := absurd (wordCoeff_zero w) hw
  add_mem' {a b} ha hb w hw := by
    rw [wordCoeff_add] at hw
    by_cases hwa : wordCoeff a w = 0
    · exact hb w fun hwb ↦ hw (by rw [hwa, hwb, add_zero])
    · exact ha w hwa
  smul_mem' c {a} ha w hw := by
    rw [wordCoeff_smul, smul_eq_mul] at hw; exact ha w fun hwa ↦ hw (by rw [hwa, mul_zero])

private lemma mul_mem_augSqSubmodule {K X G : Type*} [CommRing K] {u v : FreeAlgebra K (X × G)}
    (hu : evalZeroAlgHom K u = 0) (hv : evalZeroAlgHom K v = 0) :
    u * v ∈ augSqSubmodule K X G := by
  classical
  intro w hw
  rw [wordCoeff_def, map_mul equivMonoidAlgebraFreeMonoid u v, MonoidAlgebra.coeff_mul,
    Finsupp.sum] at hw
  obtain ⟨a, ha_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [Finsupp.sum] at hsum_ne
  obtain ⟨b, hb_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hab : a * b = w := by by_contra hne; simp [hne] at hterm_ne
  have hlen1 : ∀ {z : FreeAlgebra K (X × G)} {c : FreeMonoid (X × G)},
      evalZeroAlgHom K z = 0 → c ∈ (equivMonoidAlgebraFreeMonoid z).coeff.support →
      1 ≤ c.toList.length := fun {z c} hz hc ↦ by
    have hc1 : c ≠ 1 := fun rfl_c ↦ by
      subst rfl_c; rw [evalZeroAlgHom_eq_wordCoeff_one, wordCoeff_def] at hz
      exact Finsupp.mem_support_iff.mp hc hz
    cases h : c.toList with | nil => exact absurd (FreeMonoid.ext h) hc1 | cons _ _ => simp
  rw [← hab, FreeMonoid.toList_mul, List.length_append]
  have ha_len := hlen1 hu ha_mem; have hb_len := hlen1 hv hb_mem; omega

private lemma isGradedTSpace_augSqSubmodule {K X G : Type*} [CommRing K] [DecidableEq G]
    [Group G] : IsGradedTSpace (augSqSubmodule K X G) := by
  classical
  rw [isGradedTSpace_iff]
  have exp_eq : ∀ f : FreeAlgebra K (X × G),
      f = ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
        wordCoeff f w • wordToPoly K w := fun f ↦ by
    simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι f
  have coe_sum_apply : ∀ (s : Finset (FreeMonoid (X × G)))
      (u : FreeMonoid (X × G) → FreeAlgebra K (X × G)) (g : Additive G),
      (DirectSum.decompose (gradedGrading K X G) (∑ w ∈ s, u w) g : FreeAlgebra K (X × G)) =
        ∑ w ∈ s, (DirectSum.decompose (gradedGrading K X G) (u w) g :
          FreeAlgebra K (X × G)) := fun s u g ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, ih, Finset.sum_cons]
  refine ⟨fun g f hf ↦ ?_, fun φ hφ f hf ↦ ?_⟩
  · have hdecomp : (DirectSum.decompose (gradedGrading K X G) f g : FreeAlgebra K (X × G)) =
        ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
          if Additive.ofMul (FreeMonoid.gradedWordDeg G w) = g then
            wordCoeff f w • wordToPoly K w else 0 := by
      conv_lhs => rw [exp_eq f, coe_sum_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      by_cases hwg : Additive.ofMul (FreeMonoid.gradedWordDeg G w) = g
      · subst hwg; rw [DirectSum.decompose_of_mem_same (gradedGrading K X G)
          (wordToPoly_mem_gradedGrading w), ite_eq_left rfl]
      · rw [DirectSum.decompose_of_mem_ne (gradedGrading K X G)
          (wordToPoly_mem_gradedGrading w) hwg, ite_eq_right hwg]; simp
    rw [hdecomp]; refine Submodule.sum_mem _ fun w hw ↦ ?_; split_ifs with hwg
    · refine Submodule.smul_mem _ _ fun u hu ↦ ?_; rw [wordCoeff_wordToPoly] at hu
      have huw : u.toList = w.toList := by by_contra hne; simp [hne] at hu
      rw [huw]; exact hf w (by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw)
    · exact Submodule.zero_mem _
  · rw [exp_eq f, map_sum]; refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    have hw_len := hf w (by simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw)
    rcases h1 : w.toList with _ | ⟨p₁, _ | ⟨p₂, tail⟩⟩
    · simp [h1] at hw_len
    · simp [h1] at hw_len
    · have hw_eq : w = FreeMonoid.of p₁ * FreeMonoid.ofList (p₂ :: tail) :=
        FreeMonoid.ext (by simp [h1])
      rw [hw_eq, wordToPoly_mul, wordToPoly_of, map_mul]
      exact mul_mem_augSqSubmodule ((isAugmentedGradedEndo_iff.mp hφ) p₁) (by
        rw [wordToPoly_ofList, List.map_cons, List.prod_cons, map_mul, map_mul,
          (isAugmentedGradedEndo_iff.mp hφ) p₂, zero_mul])

/-- **Augmented-endomorphism convention witness for Theorem 9.2 (`main.tex:1366-1383`)**:
Under `Defs.lean`'s augmented $G$-graded endomorphism definition of `IsGradedTSpace`
(`IsAugmentedGradedEndo`), requiring non-empty single variables `z₁, z₂ ∈ ⋃_{i ∈ ℤ} X_i`
(`main.tex:1382`) forces every monomial in `gradedTSpaceSpan K (zCentralGenSetLiteral K X n)`
to have length `≥ 2` for `2 ≤ n`, omitting length-`1` central variables `ι K (x₀, ofAdd n)`.
By contrast, for all `n ≥ 2`, `C_ℤ(M_n(K))` is invariant under all unital $\mathbb{Z}$-graded
endomorphisms and sending `z₁, z₂ ∈ X_0` to `1` recovers unmultiplied `(12)–(14)` directly;
augmentation + optional `z₁, z₂` is used uniformly so `C_ℤ(M_1(K))` stays a $T_{\mathbb{Z}}$-space
at `n = 1` (witnessed at `(ℤ, ℕ, 2)` by `standingHypotheses_z_inhabited`). -/
theorem z_central_literal_false {K X : Type*} [CommRing K] [IsDomain K] [Infinite X]
    {n : ℕ} (hn : 2 ≤ n) :
    gradedTSpaceSpan K (zCentralGenSetLiteral K X n) ≠
      gradedCentralSpace K X (intCanonicalGrading K K n) := by
  have hsub : gradedTSpaceSpan K (zCentralGenSetLiteral K X n) ≤
      augSqSubmodule K X (Multiplicative ℤ) := by
    rw [gradedTSpaceSpan_le_iff isGradedTSpace_augSqSubmodule]; intro f hf
    rw [mem_zCentralGenSetLiteral_iff] at hf
    rcases hf with ⟨z₁, z₂, x₁, x₂, rfl⟩ | ⟨z₁, z₂, x₁, x₂, x₃, h, _, rfl⟩ |
        ⟨z₁, z₂, x₁, h, _, rfl⟩ | ⟨x, d, _, _, rfl⟩
    · rw [mul_assoc]; exact mul_mem_augSqSubmodule (by simp) (by simp)
    · rw [mul_assoc]; exact mul_mem_augSqSubmodule (by simp) (by simp)
    · rw [mul_assoc]; exact mul_mem_augSqSubmodule (by simp) (by simp)
    · classical
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [zCyclicCompletePoly_eq_sum_subtype]; refine Submodule.sum_mem _ fun σ _ ↦ ?_
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
        List.finRange_succ, List.map_cons, List.prod_cons]
      exact mul_mem_augSqSubmodule (by simp) (by simp [map_mul, evalZeroAlgHom_ι])
  obtain ⟨x₀⟩ := Infinite.nonempty (α := X)
  let p₀ : X × Multiplicative ℤ := (x₀, Multiplicative.ofAdd (n : ℤ))
  have hmemC : ι K p₀ ∈ gradedCentralSpace K X (intCanonicalGrading K K n) := by
    rw [mem_gradedCentralSpace_iff]
    refine SatisfiesGradedCentralPoly.of_satisfiesGradedPoly (by simp) ?_
    rw [← mem_gradedTIdeal_iff, ← grade_eq_bot_iff_ι_mem_gradedTIdeal]
    exact intCanonicalGrading_eq_bot_of_le_natAbs (by simp)
  have hnot : ι K p₀ ∉ gradedTSpaceSpan K (zCentralGenSetLiteral K X n) := fun hmem ↦ by
    have hlen := hsub hmem (FreeMonoid.of p₀) (by simp); simp at hlen
  intro heq; rw [heq] at hnot; exact hnot hmemC

/-- Non-vacuity witness showing that `(ℤ, ℕ, 2)` satisfies all standing hypotheses of
`z_central_literal_false` and `gradedCentralSpace_int_eq`. -/
theorem standingHypotheses_z_inhabited :
    Nonempty (CommRing ℤ) ∧ IsDomain ℤ ∧ Infinite ℤ ∧ Infinite ℕ ∧ NeZero 2 ∧ 2 ≤ 2 :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, inferInstance, le_rfl⟩

end DisproofAndNonVacuity

/-! ### 4. Inclusion $J \subseteq \langle (12), (13), (14), (15) \rangle^{T_{\mathbb{Z}}}$ -/

section IdealJInclusion

private lemma exists_augmentedGradedEndo_tuple {K X G Idx : Type*} [CommRing K] [DecidableEq G]
    [Group G] (p : Idx → X × G) (hp_inj : Function.Injective p)
    (img : Idx → FreeAlgebra K (X × G))
    (himg_hom : ∀ i, img i ∈ gradedGrading K X G (Additive.ofMul (p i).2))
    (himg_aug : ∀ i, evalZeroAlgHom K (img i) = 0) :
    ∃ φ : gradedGrading K X G →ₐᵍ[K] gradedGrading K X G,
      IsAugmentedGradedEndo φ ∧ ∀ i : Idx, φ (ι K (p i)) = img i := by
  classical
  let v : X × G → FreeAlgebra K (X × G) := fun q ↦
    if h : ∃ i : Idx, p i = q then img h.choose else ι K q
  have hv : IsGradedValuation (gradedGrading K X G) v := fun x g ↦ by
    dsimp [v]; split_ifs with hex
    · have hg : (p hex.choose).2 = g := congrArg Prod.snd hex.choose_spec
      have hmem := himg_hom hex.choose; rwa [hg] at hmem
    · exact ι_mem_gradedGrading x g
  let φ := liftGradedAlgHom (gradedGrading K X G) v hv
  refine ⟨φ, isAugmentedGradedEndo_iff.mpr fun q ↦ ?_, fun i ↦ ?_⟩
  · change evalZeroAlgHom K (liftGradedAlgHom (gradedGrading K X G) v hv (ι K q)) = 0
    rw [liftGradedAlgHom_ι]; dsimp [v]; split_ifs with hex
    · exact himg_aug hex.choose
    · simp
  · change liftGradedAlgHom (gradedGrading K X G) v hv (ι K (p i)) = img i
    rw [liftGradedAlgHom_ι]; have hex : ∃ j : Idx, p j = p i := ⟨i, rfl⟩
    dsimp [v]; rw [dite_eq_left hex, hp_inj hex.choose_spec]

private lemma exists_augmentedGradedEndo_with_words {K X : Type*} [CommRing K] [Infinite X]
    {k : ℕ} (degs : Fin k → Multiplicative ℤ) (img : Fin k → FreeAlgebra K (X × Multiplicative ℤ))
    (himg_hom : ∀ i, img i ∈ gradedGrading K X (Multiplicative ℤ) (Additive.ofMul (degs i)))
    (himg_aug : ∀ i, evalZeroAlgHom K (img i) = 0)
    (w₁ w₂ : FreeMonoid (X × Multiplicative ℤ)) :
    let e := Infinite.natEmbedding X
    ∃ (z₁ z₂ : Option (X × Multiplicative ℤ))
      (ψ : gradedGrading K X (Multiplicative ℤ) →ₐᵍ[K] gradedGrading K X (Multiplicative ℤ)),
      IsAugmentedGradedEndo ψ ∧ (∀ i : Fin k, ψ (ι K (e i.1, degs i)) = img i) ∧
      ψ (optVarPoly K z₁) = wordToPoly K w₁ ∧ ψ (optVarPoly K z₂) = wordToPoly K w₂ := by
  classical
  let e := Infinite.natEmbedding X
  let optZ (w : FreeMonoid (X × Multiplicative ℤ)) (y : X) : Option (X × Multiplicative ℤ) :=
    if w = 1 then none else some (y, FreeMonoid.gradedWordDeg _ w)
  let optImg (w : FreeMonoid (X × Multiplicative ℤ)) : FreeAlgebra K (X × Multiplicative ℤ) :=
    if w = 1 then 0 else wordToPoly K w
  have hopt_aug : ∀ w, evalZeroAlgHom K (optImg w) = 0 := fun w ↦ by
    dsimp [optImg]; split_ifs with hw
    · simp
    · exact evalZeroAlgHom_wordToPoly_of_ne_one hw
  let p : Fin k ⊕ Bool → X × Multiplicative ℤ := Sum.elim (fun i ↦ (e i.1, degs i))
    (fun b ↦ if b then (e k, FreeMonoid.gradedWordDeg _ w₁)
      else (e (k + 1), FreeMonoid.gradedWordDeg _ w₂))
  have hp_inj : Function.Injective p := by
    rintro (i₁ | ⟨_ | _⟩) (i₂ | ⟨_ | _⟩) hij <;> have hf := e.injective (congrArg Prod.fst hij) <;>
      first | exact congrArg Sum.inl (Fin.ext hf) | rfl | (exfalso; omega)
  let allImg : Fin k ⊕ Bool → FreeAlgebra K (X × Multiplicative ℤ) :=
    Sum.elim img (fun b ↦ if b then optImg w₁ else optImg w₂)
  have hall_hom : ∀ j,
      allImg j ∈ gradedGrading K X (Multiplicative ℤ) (Additive.ofMul (p j).2) := by
    rintro (i | b)
    · exact himg_hom i
    · cases b <;> dsimp [p, allImg, optImg] <;> split_ifs <;>
        first | exact Submodule.zero_mem _ | exact wordToPoly_mem_gradedGrading _
  have hall_aug : ∀ j, evalZeroAlgHom K (allImg j) = 0 := by
    rintro (i | b)
    · exact himg_aug i
    · cases b
      · exact hopt_aug w₂
      · exact hopt_aug w₁
  obtain ⟨ψ, hψ_aug, hψ_eq⟩ := exists_augmentedGradedEndo_tuple p hp_inj allImg hall_hom hall_aug
  refine ⟨optZ w₁ (e k), optZ w₂ (e (k + 1)), ψ, hψ_aug, fun i ↦ hψ_eq (Sum.inl i), ?_, ?_⟩
  · dsimp [optZ]; split_ifs with hw
    · subst hw; simp
    · simpa [p, allImg, optImg, hw] using hψ_eq (Sum.inr true)
  · dsimp [optZ]; split_ifs with hw
    · subst hw; simp
    · simpa [p, allImg, optImg, hw] using hψ_eq (Sum.inr false)

private def zIdealJGenWords (K X : Type*) [CommRing K] (n : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative ℤ)) :=
  {f | ∃ (w₁ w₂ : FreeMonoid (X × Multiplicative ℤ))
    (g : FreeAlgebra K (X × Multiplicative ℤ))
    (_ : g ∈ commNeutralGenSet K X (Multiplicative ℤ) ∪
      commTripleGenSet K X (Multiplicative ℤ) ∪
      zeroComponentGenSet K X (intCanonicalGrading K K n))
    (φ : gradedGrading K X (Multiplicative ℤ) →ₐᵍ[K] gradedGrading K X (Multiplicative ℤ)),
    f = wordToPoly K w₁ * φ g * wordToPoly K w₂}

private lemma zIdealJGenWords_homogeneous {K X : Type*} [CommRing K] {n : ℕ}
    {f : FreeAlgebra K (X × Multiplicative ℤ)} (hf : f ∈ zIdealJGenWords K X n) :
    ∃ d : Additive (Multiplicative ℤ), f ∈ gradedGrading K X (Multiplicative ℤ) d := by
  rcases hf with ⟨w₁, w₂, g, hg, φ, rfl⟩
  rw [Set.mem_union, Set.mem_union, mem_commNeutralGenSet_iff, mem_commTripleGenSet_iff,
    mem_zeroComponentGenSet_iff] at hg
  have hg_hom : ∃ d₀ : Additive (Multiplicative ℤ),
      g ∈ gradedGrading K X (Multiplicative ℤ) d₀ := by
    rcases hg with (⟨x₁, x₂, rfl⟩ | ⟨x₁, x₂, x₃, h, _, rfl⟩) | ⟨x, h, _, rfl⟩
    · have h0 : (Additive.ofMul (1 : Multiplicative ℤ) + Additive.ofMul (1 : Multiplicative ℤ) :
          Additive (Multiplicative ℤ)) = 0 := Additive.toMul.injective (by simp)
      refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩ <;>
      · rw [← h0]; exact SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)
    · have hdeg : Additive.ofMul h + Additive.ofMul h⁻¹ + Additive.ofMul h =
          Additive.ofMul h := Additive.toMul.injective (by simp)
      refine ⟨Additive.ofMul h, Submodule.sub_mem _ ?_ ?_⟩ <;>
      · rw [← hdeg]; exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
          (ι_mem_gradedGrading _ _) (ι_mem_gradedGrading _ _)) (ι_mem_gradedGrading _ _)
    · exact ⟨Additive.ofMul h, ι_mem_gradedGrading x h⟩
  rcases hg_hom with ⟨d₀, hd₀⟩
  exact ⟨Additive.ofMul (FreeMonoid.gradedWordDeg _ w₁) + d₀ +
      Additive.ofMul (FreeMonoid.gradedWordDeg _ w₂),
    SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (wordToPoly_mem_gradedGrading w₁) (GradedFunLike.map_mem φ hd₀))
      (wordToPoly_mem_gradedGrading w₂)⟩

private lemma zIdealJ_ideal_mem_mul {K X : Type*} [CommRing K] {n : ℕ}
    (r a : FreeAlgebra K (X × Multiplicative ℤ))
    (ha : a ∈ Submodule.span K (zIdealJGenWords K X n)) :
    r * a ∈ Submodule.span K (zIdealJGenWords K X n) ∧
      a * r ∈ Submodule.span K (zIdealJGenWords K X n) := by
  classical
  have hword : ∀ u : FreeMonoid (X × Multiplicative ℤ),
      wordToPoly K u * a ∈ Submodule.span K (zIdealJGenWords K X n) ∧
        a * wordToPoly K u ∈ Submodule.span K (zIdealJGenWords K X n) := fun u ↦ by
    induction ha using Submodule.span_induction with
    | mem f hf => rcases hf with ⟨w₁, w₂, g, hg, φ, rfl⟩; exact
      ⟨Submodule.subset_span ⟨u * w₁, w₂, g, hg, φ, by simp [wordToPoly_mul, mul_assoc]⟩,
        Submodule.subset_span ⟨w₁, w₂ * u, g, hg, φ, by simp [wordToPoly_mul, mul_assoc]⟩⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      exact ⟨by rw [mul_add]; exact Submodule.add_mem _ ihx.1 ihy.1,
        by rw [add_mul]; exact Submodule.add_mem _ ihx.2 ihy.2⟩
    | smul c x _ ihx =>
      exact ⟨by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ihx.1,
        by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c ihx.2⟩
  have hr : r = ∑ u ∈ (equivMonoidAlgebraFreeMonoid r).coeff.support,
      wordCoeff r u • wordToPoly K u := by
    simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι r
  conv_lhs => rw [hr]
  conv_rhs => rw [hr]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine ⟨Submodule.sum_mem _ fun u _ ↦ ?_, Submodule.sum_mem _ fun u _ ↦ ?_⟩
  · rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ _ (hword u).1
  · rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ (hword u).2

private def zIdealJ (K X : Type*) [CommRing K] (n : ℕ) :
    TwoSidedIdeal (FreeAlgebra K (X × Multiplicative ℤ)) :=
  TwoSidedIdeal.mk'
    (Submodule.span K (zIdealJGenWords K X n) : Set (FreeAlgebra K (X × Multiplicative ℤ)))
    (Submodule.zero_mem _) (fun ha hb ↦ Submodule.add_mem _ ha hb)
    (fun ha ↦ Submodule.neg_mem _ ha)
    (fun ha ↦ (zIdealJ_ideal_mem_mul _ _ ha).1) (fun ha ↦ (zIdealJ_ideal_mem_mul _ _ ha).2)

private lemma mem_zIdealJ_iff {K X : Type*} [CommRing K] {n : ℕ}
    {f : FreeAlgebra K (X × Multiplicative ℤ)} :
    f ∈ zIdealJ K X n ↔ f ∈ Submodule.span K (zIdealJGenWords K X n) := by
  rw [← SetLike.mem_coe, zIdealJ, TwoSidedIdeal.coe_mk', SetLike.mem_coe]

private lemma idealJ_intCanonical_le_zIdealJ {K X : Type*} [CommRing K] {n : ℕ} :
    idealJ K X (intCanonicalTuple n) ≤ zIdealJ K X n := by
  classical
  rw [idealJ_def, gradedTIdealSpan_le_iff]
  · intro g hg; rw [SetLike.mem_coe, mem_zIdealJ_iff]
    exact Submodule.subset_span ⟨1, 1, g, hg, GradedAlgHom.id K _, by simp⟩
  · refine ⟨fun γ f hf ↦ ?_, fun ψ f hf ↦ ?_⟩
    · rw [mem_zIdealJ_iff] at hf ⊢
      let H : Submodule K (FreeAlgebra K (X × Multiplicative ℤ)) :=
        { carrier := {x | ∀ d : Additive (Multiplicative ℤ),
            (DirectSum.decompose (gradedGrading K X (Multiplicative ℤ)) x d :
              FreeAlgebra K (X × Multiplicative ℤ)) ∈ Submodule.span K (zIdealJGenWords K X n)}
          zero_mem' d := by simp
          add_mem' ha hb d := by
            rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
            exact Submodule.add_mem _ (ha d) (hb d)
          smul_mem' c {a} ha d := by
            rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
            exact Submodule.smul_mem _ c (ha d) }
      have hspan : Submodule.span K (zIdealJGenWords K X n) ≤ H := by
        rw [Submodule.span_le]; intro t ht d
        obtain ⟨d₀, hd₀⟩ := zIdealJGenWords_homogeneous ht
        by_cases hdd : d = d₀
        · subst hdd
          rw [DirectSum.decompose_of_mem_same (gradedGrading K X (Multiplicative ℤ)) hd₀]
          exact Submodule.subset_span ht
        · rw [DirectSum.decompose_of_mem_ne (gradedGrading K X (Multiplicative ℤ))
            hd₀ (Ne.symm hdd)]; exact Submodule.zero_mem _
      exact hspan hf γ
    · rw [mem_zIdealJ_iff] at hf ⊢
      induction hf using Submodule.span_induction with
      | mem t ht =>
        rcases ht with ⟨w₁, w₂, g, hg, φ, rfl⟩; rw [map_mul, map_mul]
        exact (zIdealJ_ideal_mem_mul _ _ (zIdealJ_ideal_mem_mul _ _
          (Submodule.subset_span ⟨1, 1, g, hg, ψ.comp φ, by simp⟩)).1).2
      | zero => simp
      | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
      | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx

private lemma zIdealJGenWords_subset_gradedTSpaceSpan {K X : Type*} [CommRing K] [Infinite X]
    {n : ℕ} [NeZero n] :
    zIdealJGenWords K X n ⊆ (gradedTSpaceSpan K (zCentralGenSet K X n) :
      Set (FreeAlgebra K (X × Multiplicative ℤ))) := by
  classical
  rintro f ⟨w₁, w₂, g, hg, φ, rfl⟩
  rw [Set.mem_union, Set.mem_union, mem_commNeutralGenSet_iff, mem_commTripleGenSet_iff,
    mem_zeroComponentGenSet_iff] at hg
  let e := Infinite.natEmbedding X
  rcases hg with (⟨x₁, x₂, rfl⟩ | ⟨x₁, x₂, x₃, h, hh, rfl⟩) | ⟨x₁, h, hbot, rfl⟩
  · let a₁ := φ (ι K (x₁, (1 : Multiplicative ℤ)))
    let a₂ := φ (ι K (x₂, (1 : Multiplicative ℤ)))
    let b₁ := a₁ - algebraMap K _ (evalZeroAlgHom K a₁)
    let b₂ := a₂ - algebraMap K _ (evalZeroAlgHom K a₂)
    have hcomm_sub : a₁ * a₂ - a₂ * a₁ = b₁ * b₂ - b₂ * b₁ := by
      have h3 : algebraMap K (FreeAlgebra K (X × Multiplicative ℤ)) (evalZeroAlgHom K a₁) *
          algebraMap K _ (evalZeroAlgHom K a₂) = algebraMap K _ (evalZeroAlgHom K a₂) *
          algebraMap K _ (evalZeroAlgHom K a₁) := by rw [← map_mul, mul_comm, map_mul]
      dsimp only [b₁, b₂]; rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
        (Algebra.commutes (evalZeroAlgHom K a₁) a₂).symm,
        (Algebra.commutes (evalZeroAlgHom K a₂) a₁).symm, h3]; abel
    have hb_hom : ∀ x : X, φ (ι K (x, (1 : Multiplicative ℤ))) -
          algebraMap K _ (evalZeroAlgHom K (φ (ι K (x, (1 : Multiplicative ℤ))))) ∈
        gradedGrading K X (Multiplicative ℤ) 0 := fun x ↦ Submodule.sub_mem _
      (GradedFunLike.map_mem φ (ι_mem_gradedGrading x 1)) (SetLike.algebraMap_mem_graded _ _)
    obtain ⟨z₁, z₂, ψ, hψ_aug, hψ_eq, hw1, hw2⟩ := exists_augmentedGradedEndo_with_words
      (K := K) (k := 2) (fun _ ↦ 1) (fun i ↦ if i = 0 then b₁ else b₂)
      (fun i ↦ by split_ifs <;> [exact hb_hom x₁; exact hb_hom x₂])
      (fun i ↦ by split_ifs <;> simp [b₁, b₂]) w₁ w₂
    have hψ0 : ψ (ι K (e 0, (1 : Multiplicative ℤ))) = b₁ := by simpa using hψ_eq 0
    have hψ1 : ψ (ι K (e 1, (1 : Multiplicative ℤ))) = b₂ := by simpa using hψ_eq 1
    have hgen : optVarPoly K z₁ * (ι K (e 0, (1 : Multiplicative ℤ)) * ι K (e 1, 1) -
          ι K (e 1, 1) * ι K (e 0, 1)) * optVarPoly K z₂ ∈ zCentralGenSet K X n :=
      mem_zCentralGenSet_iff.mpr (Or.inl ⟨z₁, z₂, e 0, e 1, rfl⟩)
    have himg := apply_mem_gradedTSpaceSpan hgen ψ hψ_aug
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, hw1, hw2, hψ0, hψ1, ← hcomm_sub] at himg
    simpa [map_sub, map_mul] using himg
  · have hh_add : Additive.ofMul h ≠ 0 := fun h0 ↦ hh (Additive.toMul.injective h0)
    have hh_inv : Additive.ofMul h⁻¹ ≠ 0 := fun h0 ↦
      hh (inv_eq_one.mp (Additive.toMul.injective h0))
    obtain ⟨z₁, z₂, ψ, hψ_aug, hψ_eq, hw1, hw2⟩ := exists_augmentedGradedEndo_with_words
      (K := K) (k := 3) (fun i ↦ if i = 0 then h else if i = 1 then h⁻¹ else h)
      (fun i ↦ if i = 0 then φ (ι K (x₁, h)) else if i = 1 then φ (ι K (x₂, h⁻¹))
        else φ (ι K (x₃, h)))
      (fun i ↦ by split_ifs <;> exact GradedFunLike.map_mem φ (ι_mem_gradedGrading _ _))
      (fun i ↦ by
        split_ifs <;> refine evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero ?_
            (GradedFunLike.map_mem φ (ι_mem_gradedGrading _ _)) <;>
          first | exact hh_add | exact hh_inv) w₁ w₂
    have hψ0 : ψ (ι K (e 0, h)) = φ (ι K (x₁, h)) := by simpa using hψ_eq 0
    have hψ1 : ψ (ι K (e 1, h⁻¹)) = φ (ι K (x₂, h⁻¹)) := by simpa using hψ_eq 1
    have hψ2 : ψ (ι K (e 2, h)) = φ (ι K (x₃, h)) := by simpa using hψ_eq 2
    have hgen : optVarPoly K z₁ * (ι K (e 0, h) * ι K (e 1, h⁻¹) * ι K (e 2, h) -
          ι K (e 2, h) * ι K (e 1, h⁻¹) * ι K (e 0, h)) * optVarPoly K z₂ ∈
        zCentralGenSet K X n :=
      mem_zCentralGenSet_iff.mpr (Or.inr (Or.inl ⟨z₁, z₂, e 0, e 1, e 2, h, hh, rfl⟩))
    have himg := apply_mem_gradedTSpaceSpan hgen ψ hψ_aug
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_mul,
      hw1, hw2, hψ0, hψ1, hψ2] at himg
    simpa [map_sub, map_mul] using himg
  · rcases subsingleton_or_nontrivial K with hK | hK
    · rw [SetLike.mem_coe, ← one_smul K (wordToPoly K w₁ * φ (ι K (x₁, h)) * wordToPoly K w₂),
        hK.elim (1 : K) 0, zero_smul]; exact Submodule.zero_mem _
    · have hmem3 := mem_zeroComponentGenSet_iff.mpr ⟨x₁, h, hbot, rfl⟩
      rw [zeroComponentGenSet_intCanonicalGrading_eq (K := K) (X := X) (n := n),
        Set.mem_ofPred_eq] at hmem3
      rcases hmem3 with ⟨y₁, h', hn_le, heq_ι⟩
      have hh' : h = h' := by simpa using congrArg Prod.snd (ι_injective (R := K) heq_ι)
      rw [← hh'] at hn_le
      have hh_add : Additive.ofMul h ≠ 0 := fun h0 ↦ by
        have h1 : h = 1 := Additive.toMul.injective h0
        rw [h1, toAdd_one, Int.natAbs_zero] at hn_le
        exact absurd hn_le (Nat.not_le_of_gt (NeZero.pos n))
      obtain ⟨z₁, z₂, ψ, hψ_aug, hψ_eq, hw1, hw2⟩ := exists_augmentedGradedEndo_with_words
        (K := K) (k := 1) (fun _ ↦ h) (fun _ ↦ φ (ι K (x₁, h)))
        (fun _ ↦ GradedFunLike.map_mem φ (ι_mem_gradedGrading x₁ h))
        (fun _ ↦ evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero hh_add
          (GradedFunLike.map_mem φ (ι_mem_gradedGrading x₁ h))) w₁ w₂
      have hgen : optVarPoly K z₁ * ι K (e 0, h) * optVarPoly K z₂ ∈ zCentralGenSet K X n :=
        mem_zCentralGenSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨z₁, z₂, e 0, h, hn_le, rfl⟩)))
      have himg := apply_mem_gradedTSpaceSpan hgen ψ hψ_aug
      have h0 : ψ (ι K (e 0, h)) = φ (ι K (x₁, h)) := by simpa [e] using hψ_eq 0
      rw [map_mul, map_mul, hw1, hw2, h0] at himg; exact himg

/-- Under `[NeZero n]` and `[Infinite X]`, the ideal `idealJ K X (intCanonicalTuple n)` is
contained in `gradedTSpaceSpan K (zCentralGenSet K X n)`. -/
theorem mem_gradedTSpaceSpan_zCentralGenSet_of_mem_idealJ {K X : Type*} [CommRing K]
    [Infinite X] {n : ℕ} [NeZero n] {f : FreeAlgebra K (X × Multiplicative ℤ)}
    (hf : f ∈ idealJ K X (intCanonicalTuple n)) :
    f ∈ gradedTSpaceSpan K (zCentralGenSet K X n) :=
  Submodule.span_le.mpr zIdealJGenWords_subset_gradedTSpaceSpan
    (mem_zIdealJ_iff.mp (idealJ_intCanonical_le_zIdealJ hf))

/-- Under `[NeZero n] [IsDomain K] [Infinite K] [Infinite X]`, every $\mathbb{Z}$-graded
polynomial identity of $M_n(K)$ belongs to `gradedTSpaceSpan K (zCentralGenSet K X n)`. -/
theorem mem_gradedTSpaceSpan_zCentralGenSet_of_mem_gradedTIdeal {K X : Type*} [CommRing K]
    [IsDomain K] [Infinite K] [Infinite X] {n : ℕ} [NeZero n]
    {f : FreeAlgebra K (X × Multiplicative ℤ)}
    (hf : f ∈ gradedTIdeal K X (intCanonicalGrading K K n)) :
    f ∈ gradedTSpaceSpan K (zCentralGenSet K X n) := by
  rw [gradedTIdeal_intCanonicalGrading_eq_idealJ] at hf
  exact mem_gradedTSpaceSpan_zCentralGenSet_of_mem_idealJ hf

end IdealJInclusion

/-! ### 5. $\mathbb{Z}$-Complete-Sequence Splitting and Proof of Theorem 9.2 -/

section MainTheorem

private lemma flatten_slice_take_z {α : Type*} (L : List α) (cut : ℕ → ℕ)
    (h0 : cut 0 = 0) (hmono : Monotone cut) :
    ∀ k : ℕ, (List.ofFn fun t : Fin k ↦ (L.take (cut (t.1 + 1))).drop (cut t.1)).flatten =
      L.take (cut k) := fun k ↦ by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have htake : L.take (cut k) = (L.take (cut (k + 1))).take (cut k) := by
      rw [List.take_take, Nat.min_eq_left (hmono (Nat.le_succ k))]
    conv_lhs => rw [htake]; exact List.take_append_drop (cut k) (L.take (cut (k + 1)))

private lemma genericWordEntryDeg_append {X G : Type*} [Group G] {n : ℕ}
    {gbar : Fin n → G} (hg : Function.Injective gbar) (l₁ l₂ : List (X × G)) {a : Fin n}
    (ha : a ∈ tupleIndexSet gbar ((l₁ ++ l₂).map Prod.snd)) :
    genericWordEntryDeg gbar (l₁ ++ l₂) a = genericWordEntryDeg gbar l₁ a +
      genericWordEntryDeg gbar l₂ (tupleIndexSeq gbar (l₁.map Prod.snd) a l₁.length) := by
  induction l₁ generalizing a with
  | nil => simp [tupleIndexSeq_zero hg]
  | cons p l₁ ih =>
    rw [List.cons_append, List.map_cons] at ha ⊢; rw [mem_tupleIndexSet_cons_iff] at ha
    have ha2' : singleNextIndex gbar p.2 a ∈ tupleIndexSet gbar ((l₁ ++ l₂).map Prod.snd) := ha.2
    have ha2 : singleNextIndex gbar p.2 a ∈
        tupleIndexSet gbar (l₁.map Prod.snd ++ l₂.map Prod.snd) := by
      simpa [List.map_append] using ha2'
    have ha₁_l₁ := ((mem_tupleIndexSet_append_iff hg).mp ha2).1
    rw [genericWordEntryDeg_cons hg p (l₁ ++ l₂) ha.1 ha2',
      genericWordEntryDeg_cons hg p l₁ ha.1 ha₁_l₁,
      ih ha2', List.length_cons, tupleIndexSeq_cons_succ hg ha.1 ha₁_l₁ (by simp), add_assoc]

private lemma cyclicShift_split_entry_eq {X : Type*} {n : ℕ} [NeZero n]
    {w : FreeMonoid (X × Multiplicative ℤ)}
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative ℤ) w = 1)
    (h0_mem : (0 : Fin n) ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple w))
    {cut : ℕ → ℕ} (hcut0 : cut 0 = 0) (hcut_n : cut n = w.toList.length)
    (hcut_mono : Monotone cut) (hcut_le_q : ∀ t : ℕ, cut t ≤ w.toList.length)
    (r : Fin n → FreeMonoid (X × Multiplicative ℤ))
    (hr_def : ∀ t : Fin n,
      r t = FreeMonoid.ofList ((w.toList.take (cut (t.1 + 1))).drop (cut t.1)))
    (t : Fin n) :
    let k := tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) 0 (cut t.1)
    let w_t := (List.ofFn fun i : Fin n ↦ r (cyclicShiftFin t.1 i)).prod
    k ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple w_t) ∧
      tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w_t) k w_t.toList.length = k ∧
      genericWordEntryDeg (intCanonicalTuple n) w_t.toList k =
        genericWordEntryDeg (intCanonicalTuple n) w.toList 0 := by
  intro k w_t
  let A : FreeMonoid (X × Multiplicative ℤ) := FreeMonoid.ofList (w.toList.take (cut t.1))
  let B : FreeMonoid (X × Multiplicative ℤ) := FreeMonoid.ofList (w.toList.drop (cut t.1))
  have hAB : w = A * B := FreeMonoid.ext (by simp [A, B])
  have hw_t : w_t = B * A := by
    dsimp [w_t]
    have hlist : (List.ofFn fun i : Fin n ↦ r (cyclicShiftFin t.1 i)) =
        (List.ofFn r).drop t.1 ++ (List.ofFn r).take t.1 := by
      apply List.ext_getElem; · simp [Nat.le_of_lt t.2]
      · intro i hi1 _; have hi_n : i < n := by simpa using hi1
        by_cases hit : i < n - t.1
        · rw [List.getElem_append_left (by simp [hit]), List.getElem_drop,
            List.getElem_ofFn, List.getElem_ofFn]
          congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : i + t.1 < n), add_comm]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take,
            List.getElem_ofFn, List.getElem_ofFn]
          congr 1; ext
          have hmod : (i + t.1) % n = i - (n - t.1) := by
            rw [show i + t.1 = (i - (n - t.1)) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i - (n - t.1) < n)]
          simp [hmod]
    have htake_prod : ((List.ofFn r).take t.1).prod = A := by
      have htl : (List.ofFn r).take t.1 =
          List.ofFn fun j : Fin t.1 ↦ r ⟨j.1, Nat.lt_trans j.2 t.2⟩ := by
        apply List.ext_getElem <;> simp [Nat.le_of_lt t.2]
      apply FreeMonoid.ext; rw [htl, FreeMonoid.toList_prod, List.map_ofFn]
      simpa [A, Function.comp_def, hr_def] using
        flatten_slice_take_z w.toList cut hcut0 hcut_mono t.1
    have hdrop_prod : ((List.ofFn r).drop t.1).prod = B := by
      have hprod := congrArg List.prod (List.take_append_drop t.1 (List.ofFn r))
      rw [List.prod_append, htake_prod] at hprod
      have hflat : (List.ofFn r).prod = w := by
        apply FreeMonoid.ext; rw [FreeMonoid.toList_prod, List.map_ofFn]
        have hf := flatten_slice_take_z w.toList cut hcut0 hcut_mono n
        rw [hcut_n, List.take_length] at hf; simpa [Function.comp_def, hr_def] using hf
      rw [hflat, hAB] at hprod; exact mul_left_cancel hprod
    rw [hlist, List.prod_append, hdrop_prod, htake_prod]
  have hkt : k = tupleIndexSeq (intCanonicalTuple n) (wordDegTuple A) 0
      (wordDegTuple A).length := by
    simp [k, tupleIndexSeq_def, A, wordDegTuple_def, List.map_take, List.take_take,
      Nat.min_eq_left (hcut_le_q t.1)]
  have hg := injective_intCanonicalTuple n
  have hAB_mem : (0 : Fin n) ∈ tupleIndexSet (intCanonicalTuple n)
      (wordDegTuple A ++ wordDegTuple B) := by rwa [← wordDegTuple_mul, ← hAB]
  have hAB_split := (mem_tupleIndexSet_append_iff hg).mp hAB_mem
  have hB_mem : k ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple B) := hkt ▸ hAB_split.2
  have hAB_end : tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) 0 w.toList.length = 0 := by
    apply hg; have h1 := gbar_tupleIndexSeq_length h0_mem
    rwa [length_wordDegTuple, prod_wordDegTuple, hwdeg, mul_one] at h1
  have hB_end : tupleIndexSeq (intCanonicalTuple n) (wordDegTuple B) k B.toList.length = 0 := by
    rw [hkt, ← length_wordDegTuple B, ← tupleIndexSeq_append_add hg hAB_mem le_rfl,
      ← wordDegTuple_mul, ← hAB, length_wordDegTuple A, length_wordDegTuple B,
      show A.toList.length + B.toList.length = w.toList.length by
        rw [hAB, FreeMonoid.toList_mul, List.length_append]]; exact hAB_end
  have hBA_mem : k ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple (B * A)) := by
    rw [wordDegTuple_mul, mem_tupleIndexSet_append_iff hg]
    exact ⟨hB_mem, by simpa [length_wordDegTuple, hB_end] using hAB_split.1⟩
  have hBA_end : tupleIndexSeq (intCanonicalTuple n) (wordDegTuple (B * A)) k
      (B * A).toList.length = k := by
    rw [FreeMonoid.toList_mul, List.length_append, wordDegTuple_mul,
      ← length_wordDegTuple B, ← length_wordDegTuple A,
      tupleIndexSeq_append_add hg (by rwa [← wordDegTuple_mul]) (by simp),
      length_wordDegTuple, hB_end, ← hkt]
  have h0_mem_map : (0 : Fin n) ∈ tupleIndexSet (intCanonicalTuple n)
      ((A.toList ++ B.toList).map Prod.snd) := by
    rwa [← FreeMonoid.toList_mul, ← hAB, ← wordDegTuple_def]
  have hBA_mem_map : k ∈ tupleIndexSet (intCanonicalTuple n)
      ((B.toList ++ A.toList).map Prod.snd) := by rwa [← FreeMonoid.toList_mul, ← wordDegTuple_def]
  rw [hw_t]; refine ⟨hBA_mem, hBA_end, ?_⟩
  rw [FreeMonoid.toList_mul, genericWordEntryDeg_append hg B.toList A.toList hBA_mem_map,
    (wordDegTuple_def B).symm, hB_end, add_comm]
  conv_rhs => rw [hAB, FreeMonoid.toList_mul]
  rw [genericWordEntryDeg_append hg A.toList B.toList h0_mem_map,
    (wordDegTuple_def A).symm, ← length_wordDegTuple A, ← hkt]

/-- **$\mathbb{Z}$-grading analogue of Lemma 8.4 (`\label{felipe14.6}`, `main.tex:1362-1364`)**:
For `[NeZero n]`, if `w ≠ 1` has $\mathbb{Z}$-degree `0`, `0 ∈ tupleIndexSet (intCanonicalTuple n)
(wordDegTuple w)`, and `tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) 0` attains every
index of `Fin n`, then `w` factors into `n` non-empty subwords `r : Fin n → FreeMonoid _` whose
$\mathbb{Z}$-degrees have absolute value `< n` and reduce modulo $n$ to a complete sequence, and
whose cyclic shifts hit diagonal entries `(k t, k t)` (`k` injective) with the exact same
`genericWordEntryDeg` as `w` at `(0, 0)`. -/
theorem exists_int_completeSeq_split {X : Type*} {n : ℕ} [NeZero n]
    {w : FreeMonoid (X × Multiplicative ℤ)} (hw : w ≠ 1)
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative ℤ) w = 1)
    (h0_mem : (0 : Fin n) ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple w))
    (hrange : Set.range (fun r : Fin w.toList.length ↦
      tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) 0 r.1) = Set.univ) :
    ∃ (r : Fin n → FreeMonoid (X × Multiplicative ℤ)) (k : Fin n → Fin n),
      (∀ i, r i ≠ 1) ∧ w = (List.ofFn r).prod ∧
      (∀ i, (Multiplicative.toAdd
        (FreeMonoid.gradedWordDeg (Multiplicative ℤ) (r i))).natAbs < n) ∧
      IsCompleteSeq (fun i ↦
        Int.cast (Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ) (r i)))) ∧
      Function.Injective k ∧
      (∀ t : Fin n,
        let w_t := (List.ofFn fun i : Fin n ↦ r (cyclicShiftFin t.1 i)).prod
        k t ∈ tupleIndexSet (intCanonicalTuple n) (wordDegTuple w_t) ∧
        tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w_t) (k t) w_t.toList.length = k t ∧
        genericWordEntryDeg (intCanonicalTuple n) w_t.toList (k t) =
          genericWordEntryDeg (intCanonicalTuple n) w.toList 0) := by
  classical
  let q := w.toList.length
  have hq : 0 < q := by
    by_contra h0; exact hw (FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by omega)))
  let s : Fin q → Fin n := fun i ↦ tupleIndexSeq (intCanonicalTuple n) (wordDegTuple w) 0 i.1
  have hs0 : s ⟨0, hq⟩ = 0 := by simp [s, tupleIndexSeq_zero (injective_intCanonicalTuple n)]
  have hpick : ∀ b : Fin n, ∃ i : Fin q, s i = b := fun b ↦
    have hb : b ∈ Set.range s := hrange ▸ Set.mem_univ b; hb
  choose pick hpick_spec using hpick
  let R : Finset (Fin q) := insert ⟨0, hq⟩ ((Finset.univ.erase (0 : Fin n)).image pick)
  have h0not : (⟨0, hq⟩ : Fin q) ∉ (Finset.univ.erase (0 : Fin n)).image pick := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro b hb0 hpick0; apply hb0; rw [← hpick_spec b, hpick0, hs0]
  have hinj_pick : Set.InjOn pick (Finset.univ.erase (0 : Fin n) : Finset (Fin n)) :=
    fun b₁ _ b₂ _ hb ↦ by rw [← hpick_spec b₁, ← hpick_spec b₂, hb]
  have hRcard : R.card = n := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn hinj_pick,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ, Fintype.card_fin]
    have hn : 0 < n := NeZero.pos n; omega
  have hs_injOn : Set.InjOn s R := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · rfl
    · rcases Finset.mem_image.mp hy' with ⟨b, hb, rfl⟩
      exact absurd ((hs0.symm.trans hxy).trans (hpick_spec b)).symm (Finset.mem_erase.mp hb).1
    · rcases Finset.mem_image.mp hx' with ⟨b₁, hb₁, rfl⟩
      exact absurd ((hpick_spec b₁).symm.trans (hxy.trans hs0)) (Finset.mem_erase.mp hb₁).1
    · rcases Finset.mem_image.mp hx' with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨b₂, _, rfl⟩
      rw [(hpick_spec b₁).symm.trans (hxy.trans (hpick_spec b₂))]
  let rSeq : Fin n ↪o Fin q := R.orderEmbOfFin hRcard
  have hrSeq_mem : ∀ t : Fin n, rSeq t ∈ R := fun t ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin R hRcard]; exact Set.mem_range_self t
  have hrSeq0 : rSeq 0 = ⟨0, hq⟩ := by
    have hmem0 : (⟨0, hq⟩ : Fin q) ∈ Set.range rSeq := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := hmem0
    have hj0 : j = 0 := by
      by_contra hne
      have hlt' := rSeq.strictMono
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)) : (0 : Fin n) < j)
      rw [hj] at hlt'; exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt')
    rwa [hj0] at hj
  let cut : ℕ → ℕ := fun t ↦ if ht : t < n then (rSeq ⟨t, ht⟩).1 else q
  have hcut0 : cut 0 = 0 := by simp [cut, NeZero.pos n, hrSeq0]
  have hcut_n : cut n = q := by simp [cut]
  have hcut_lt : ∀ t : ℕ, t < n → cut t < cut (t + 1) := fun t ht ↦ by
    by_cases ht1 : t + 1 < n
    · simp only [cut, ht, ht1, ↓reduceDIte]; exact rSeq.strictMono (by simp [Fin.lt_def])
    · simp only [cut, ht, ht1, ↓reduceDIte]; exact (rSeq ⟨t, ht⟩).2
  have hcut_mono : Monotone cut := monotone_nat_of_le_succ fun t ↦ by
    by_cases ht : t < n
    · exact Nat.le_of_lt (hcut_lt t ht)
    · have h1 : ¬ t + 1 < n := by omega
      simp only [cut, ht, h1, ↓reduceDIte, le_rfl]
  have hcut_le_q : ∀ t : ℕ, cut t ≤ q := fun t ↦ by
    by_cases ht : t < n
    · exact Nat.le_of_lt (by simp [cut, ht])
    · simp [cut, ht]
  let r : Fin n → FreeMonoid (X × Multiplicative ℤ) := fun t ↦
    FreeMonoid.ofList ((w.toList.take (cut (t.1 + 1))).drop (cut t.1))
  let k : Fin n → Fin n := fun t ↦ s (rSeq t)
  refine ⟨r, k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hr1
    have hlen := congr_arg
      (fun u : FreeMonoid (X × Multiplicative ℤ) ↦ u.toList.length) hr1
    have hlen' : ((w.toList.take (cut (t.1 + 1))).drop (cut t.1)).length =
        cut (t.1 + 1) - cut t.1 := by
      rw [List.length_drop, List.length_take, Nat.min_eq_left (hcut_le_q (t.1 + 1))]
    have hlt := hcut_lt t.1 t.2; simp only [r, FreeMonoid.toList_one, List.length_nil] at hlen
    omega
  · apply FreeMonoid.ext; rw [FreeMonoid.toList_prod, List.map_ofFn]
    have hflat := flatten_slice_take_z w.toList cut hcut0 hcut_mono n
    rw [hcut_n, List.take_length] at hflat; exact hflat.symm
  · have hpref : ∀ m ≤ q, 0 ≤ Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ)
          (FreeMonoid.ofList (w.toList.take m))) ∧
        Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ)
          (FreeMonoid.ofList (w.toList.take m))) < n := fun m hm ↦ by
      have hg := congrArg Multiplicative.toAdd
        (gbar_tupleIndexSeq h0_mem (by simpa [length_wordDegTuple] using hm))
      simp only [intCanonicalTuple_def, toAdd_mul, toAdd_ofAdd, Fin.val_zero, Nat.cast_zero,
        zero_add, wordDegTuple_def, ← List.map_take] at hg
      rw [← FreeMonoid.gradedWordDeg_ofList] at hg; rw [← hg]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Fin.isLt _)⟩
    intro t
    have hmul : FreeMonoid.ofList (w.toList.take (cut t.1)) * r t =
        FreeMonoid.ofList (w.toList.take (cut (t.1 + 1))) := by
      apply FreeMonoid.ext
      have htake : w.toList.take (cut t.1) = (w.toList.take (cut (t.1 + 1))).take (cut t.1) := by
        rw [List.take_take, Nat.min_eq_left (hcut_mono (Nat.le_succ _))]
      simp only [r, FreeMonoid.toList_mul]; conv_lhs => rw [htake]
      exact List.take_append_drop (cut t.1) (w.toList.take (cut (t.1 + 1)))
    have hdeg := congrArg (fun u ↦ Multiplicative.toAdd
      (FreeMonoid.gradedWordDeg (Multiplicative ℤ) u)) hmul
    rw [map_mul, toAdd_mul] at hdeg
    have h1 := hpref (cut (t.1 + 1)) (hcut_le_q (t.1 + 1))
    have h2 := hpref (cut t.1) (hcut_le_q t.1); omega
  · let γ : Fin n → ZMod n := fun i ↦
      Int.cast (Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ) (r i)))
    have hsum_prefix : ∀ j : Fin n,
        ∑ i ∈ Finset.Iic j, γ i =
          (Int.cast (Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ)
            (FreeMonoid.ofList (w.toList.take (cut (j.1 + 1)))))) : ZMod n) := fun j ↦ by
      have hslice_eq := flatten_slice_take_z w.toList cut hcut0 hcut_mono (j.1 + 1)
      let eIic : Fin (j.1 + 1) ≃ {i : Fin n // i ∈ Finset.Iic j} :=
        { toFun := fun t ↦ ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_of_lt j.2)⟩,
            Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp t.2))⟩
          invFun := fun i ↦ ⟨i.1.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp i.2))⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Finset.sum_coe_sort (Finset.Iic j), (Fintype.sum_equiv eIic _ _ fun _ ↦ rfl).symm,
        ← hslice_eq, FreeMonoid.gradedWordDeg_ofList, List.map_flatten, List.prod_flatten,
        List.map_ofFn, List.ofFn_eq_map, List.map_map, ← Fin.prod_univ_def, toAdd_prod,
        Int.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [γ, r, eIic, FreeMonoid.gradedWordDeg_ofList]
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hIic_last : Finset.Iic last = Finset.univ := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, last]; omega
    have hsum : ∑ i : Fin n, γ i = 0 := by
      rw [← hIic_last, hsum_prefix last, show cut (last.1 + 1) = q by
        rw [show last.1 + 1 = n from Nat.sub_add_cancel (NeZero.pos n), hcut_n],
        List.take_length, FreeMonoid.ofList_toList, hwdeg]; simp
    rw [isCompleteSeq_iff_surjective]; refine ⟨hsum, fun z ↦ ?_⟩
    let target : Fin n := zmodFin z
    have htarget_mem : ∃ u : Fin n, s (rSeq u) = target := by
      by_cases htk : target = 0
      · exact ⟨0, by rw [hrSeq0, hs0, htk]⟩
      · have hmemt : pick target ∈ Set.range rSeq := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pick
            (Finset.mem_erase.mpr ⟨htk, Finset.mem_univ _⟩)))
        obtain ⟨u, hu⟩ := hmemt
        exact ⟨u, by rw [hu, hpick_spec target]⟩
    obtain ⟨u, hu⟩ := htarget_mem
    have hsu : ((s (rSeq u)).1 : ZMod n) = z := by rw [hu, zmodFin_coe]
    have hseq_u : ((s (rSeq u)).1 : ℤ) =
        Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ)
          (FreeMonoid.ofList (w.toList.take (rSeq u).1))) := by
      have hg := congrArg Multiplicative.toAdd (gbar_tupleIndexSeq h0_mem (i := (rSeq u).1)
        (by rw [length_wordDegTuple]; exact (rSeq u).2.le))
      simp only [s, intCanonicalTuple_def, toAdd_mul, toAdd_ofAdd, Fin.val_zero, Nat.cast_zero,
        zero_add, wordDegTuple_def, ← List.map_take] at hg ⊢
      rwa [← FreeMonoid.gradedWordDeg_ofList] at hg
    have hseq_uz : (Int.cast (Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ)
        (FreeMonoid.ofList (w.toList.take (rSeq u).1)))) : ZMod n) = z := by
      simpa [← hsu] using (congrArg (Int.cast : ℤ → ZMod n) hseq_u).symm
    by_cases hu0 : u = 0
    · subst hu0; rw [hrSeq0] at hseq_uz
      simp only [List.take_zero, FreeMonoid.ofList_nil, map_one, toAdd_one,
        Int.cast_zero] at hseq_uz
      exact ⟨last, by dsimp only; rw [hIic_last, hsum, hseq_uz]⟩
    · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu0)
      let j : Fin n := ⟨u.1 - 1, by omega⟩
      have hcut_u : cut (j.1 + 1) = (rSeq u).1 := by
        simp only [cut, show j.1 + 1 < n by dsimp [j]; omega, ↓reduceDIte]
        exact congr_arg Fin.val (congr_arg rSeq (Fin.ext (Nat.sub_add_cancel hu_pos)))
      exact ⟨j, by dsimp only; rw [hsum_prefix j, hcut_u, hseq_uz]⟩
  · intro t₁ t₂ ht; exact rSeq.injective (hs_injOn (hrSeq_mem t₁) (hrSeq_mem t₂) ht)
  · intro t; simpa [k, s, cut, t.2] using
      cyclicShift_split_entry_eq hwdeg h0_mem hcut0 hcut_n hcut_mono hcut_le_q r (fun _ ↦ rfl) t

private lemma evalGenericMatrix_coeff_ne_zero {K X G : Type*} [CommRing K] [DecidableEq G]
    [Group G] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)} {a b : Fin n} {d : GenericVar G X n →₀ ℕ}
    (hne : (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d ≠ 0) :
    (a ∈ tupleIndexFinset gbar (wordDegTuple w) ∧
      tupleIndexSeq gbar (wordDegTuple w) a w.toList.length = b) ∧
    genericWordEntryDeg gbar w.toList a = d ∧
    evalGenericMatrix K X gbar (wordToPoly K w) a b = MvPolynomial.monomial d 1 := by
  classical
  have hcond : a ∈ tupleIndexFinset gbar (wordDegTuple w) ∧
      tupleIndexSeq gbar (wordDegTuple w) a w.toList.length = b := by
    by_contra hnot
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot,
      AddMonoidAlgebra.coeff_zero] at hne; exact hne rfl
  have hdeq : genericWordEntryDeg gbar w.toList a = d := by
    by_contra hne_d
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hcond,
      genericWordEntryMonomial_def, MvPolynomial.coeff_monomial, ite_eq_right hne_d] at hne
    exact hne rfl
  exact ⟨hcond, hdeq, by
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hcond, genericWordEntryMonomial_def,
      hdeq]⟩

private lemma gradedWordDeg_eq_one_of_diag_ne_zero {K X G : Type*} [CommRing K] [DecidableEq G]
    [Group G] {n : ℕ} {gbar : Fin n → G} (hg : Function.Injective gbar)
    {w : FreeMonoid (X × G)} {a : Fin n}
    (hne : evalGenericMatrix K X gbar (wordToPoly K w) a a ≠ 0) :
    FreeMonoid.gradedWordDeg G w = 1 := by
  have hcond := evalGenericMatrix_cond_of_ne_zero hg hne
  have hg_len := gbar_tupleIndexSeq_length (mem_tupleIndexFinset_iff.mp hcond.1)
  rw [length_wordDegTuple, hcond.2, prod_wordDegTuple] at hg_len
  exact mul_left_cancel (a := gbar a) (by simpa using hg_len.symm)

private lemma gradedCentralSpace_generic_le_zCentralSpan {K X : Type*} [CommRing K]
    [IsDomain K] [Infinite K] [Infinite X] {n : ℕ} [NeZero n] :
    gradedCentralSpace K X (genericMatrixGrading K X (intCanonicalTuple n)) ≤
      gradedTSpaceSpan K (zCentralGenSet K X n) := by
  classical
  let W := gradedTSpaceSpan K (zCentralGenSet K X n)
  let gbar := intCanonicalTuple n
  have hg := injective_intCanonicalTuple n
  have hW_le_C : W ≤ gradedCentralSpace K X (genericMatrixGrading K X gbar) := by
    rw [← gradedCentralSpace_matrix_eq_generic hg]
    exact gradedTSpaceSpan_zCentralGenSet_le_gradedCentralSpace
  let P : ℕ → Prop := fun q ↦ ∀ f : FreeAlgebra K (X × Multiplicative ℤ),
    (equivMonoidAlgebraFreeMonoid f).coeff.support.card ≤ q →
    f ∈ gradedCentralSpace K X (genericMatrixGrading K X gbar) → f ∈ W
  suffices hP : ∀ q : ℕ, P q from fun f hf ↦ hP _ f le_rfl hf
  intro q; induction q using Nat.strong_induction_on with | ind q ih =>
  intro f hcard hf
  set supp := (equivMonoidAlgebraFreeMonoid f).coeff.support
  rcases supp.eq_empty_or_nonempty with hempty | hsupp_ne
  · have hf0 : f = 0 := FreeAlgebra.ext fun w ↦ by
      rw [wordCoeff_zero, wordCoeff_def, ← Finsupp.notMem_support_iff]
      change w ∉ supp; rw [hempty]; exact Finset.notMem_empty w
    rw [hf0]; exact W.zero_mem
  · have h1_not_supp : (1 : FreeMonoid (X × Multiplicative ℤ)) ∉ supp := fun h1 ↦ by
      have hf0 := ((mem_gradedCentralSpace_generic_iff hg).mp hf).1
      rw [evalZeroAlgHom_eq_wordCoeff_one, wordCoeff_def] at hf0
      exact Finsupp.mem_support_iff.mp h1 hf0
    have ih_reduce : ∀ {g : FreeAlgebra K (X × Multiplicative ℤ)} {m : FreeMonoid _},
        m ∈ supp → g ∈ W → wordCoeff g m = wordCoeff f m →
        (∀ w ∉ supp, wordCoeff g w = 0) → f ∈ W := fun {g m} hm_supp hg_W h1 h2 ↦ by
      have hh_supp : (equivMonoidAlgebraFreeMonoid (f - g)).coeff.support ⊆ supp.erase m := by
        intro w hw; rw [Finsupp.mem_support_iff, ← wordCoeff_def] at hw
        refine Finset.mem_erase.mpr ⟨fun rfl_w ↦ hw (by simp [rfl_w, wordCoeff_sub, h1]), ?_⟩
        by_contra hnot; apply hw
        have hfw : wordCoeff f w = 0 := by
          rw [wordCoeff_def]; exact Finsupp.notMem_support_iff.mp hnot
        simp [wordCoeff_sub, hfw, h2 w hnot]
      have hh_card : (equivMonoidAlgebraFreeMonoid (f - g)).coeff.support.card < supp.card :=
        lt_of_le_of_lt (Finset.card_le_card hh_supp) (Finset.card_erase_lt_of_mem hm_supp)
      have hh_W := ih _ (lt_of_lt_of_le hh_card hcard) (f - g) le_rfl
        ((gradedCentralSpace K X (genericMatrixGrading K X gbar)).sub_mem hf (hW_le_C hg_W))
      rw [show f = (f - g) + g by abel]; exact W.add_mem hh_W hg_W
    by_cases hcaseA : ∃ m₁ ∈ supp, evalGenericMatrix K X gbar (wordToPoly K m₁) = 0
    · rcases hcaseA with ⟨m₁, hm₁_supp, hm₁_zero⟩
      have hm₁_W : wordToPoly K m₁ ∈ W := mem_gradedTSpaceSpan_zCentralGenSet_of_mem_gradedTIdeal
        (by rw [gradedTIdeal_matrix_eq_generic hg, mem_gradedTIdeal_genericMatrixGrading_iff hg]
            exact hm₁_zero)
      refine ih_reduce hm₁_supp (W.smul_mem (wordCoeff f m₁) hm₁_W)
        (by simp [wordCoeff_smul]) fun w hwnot ↦ ?_
      simp [wordCoeff_smul, wordCoeff_wordToPoly,
        show w.toList ≠ m₁.toList from fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm₁_supp)]
    · push Not at hcaseA
      by_cases hcaseB : ∃ m₁ ∈ supp, ∃ m₂ ∈ supp, m₁ ≠ m₂ ∧ ∃ a b : Fin n,
          evalGenericMatrix K X gbar (wordToPoly K m₁) a b =
            evalGenericMatrix K X gbar (wordToPoly K m₂) a b ∧
          evalGenericMatrix K X gbar (wordToPoly K m₁) a b ≠ 0
      · rcases hcaseB with ⟨m₁, hm₁_supp, m₂, hm₂_supp, hm₁₂, a, b, heq, hne⟩
        have hm₁₂_W : wordToPoly K m₁ - wordToPoly K m₂ ∈ W :=
          mem_gradedTSpaceSpan_zCentralGenSet_of_mem_idealJ (idealJ1_le_idealJ gbar
            (wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq hg heq hne))
        have hne_list : m₁.toList ≠ m₂.toList := fun hl ↦ hm₁₂ (FreeMonoid.ext hl)
        refine ih_reduce hm₁_supp (W.smul_mem (wordCoeff f m₁) hm₁₂_W)
          (by simp [wordCoeff_sub, wordCoeff_smul, wordCoeff_wordToPoly, hne_list])
          fun w hwnot ↦ ?_
        simp [wordCoeff_sub, wordCoeff_smul, wordCoeff_wordToPoly,
          show w.toList ≠ m₁.toList from fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm₁_supp),
          show w.toList ≠ m₂.toList from fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm₂_supp)]
      · push Not at hcaseB
        have hscal := ((mem_gradedCentralSpace_generic_iff hg).mp hf).2
        rw [isScalarDiagMatrix_def] at hscal
        have hf_exp : f = ∑ w ∈ supp, wordCoeff f w • wordToPoly K w := by
          simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι f
        have hf_coeff : ∀ (a b : Fin n) (d : GenericVar (Multiplicative ℤ) X n →₀ ℕ),
            (evalGenericMatrix K X gbar f a b).coeff d = ∑ w ∈ supp, wordCoeff f w *
              (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d := fun a b d ↦ by
          conv_lhs => rw [hf_exp]
          simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
            MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
        have hcoeff_single : ∀ {m : FreeMonoid (X × Multiplicative ℤ)} (hm : m ∈ supp)
            {a b : Fin n} (hab : evalGenericMatrix K X gbar (wordToPoly K m) a b ≠ 0),
            (evalGenericMatrix K X gbar f a b).coeff (genericWordEntryDeg gbar m.toList a) =
              wordCoeff f m := fun {m} hm {a b} hab ↦ by
          have hm_cond := evalGenericMatrix_cond_of_ne_zero hg hab
          have hm_entry : evalGenericMatrix K X gbar (wordToPoly K m) a b =
              MvPolynomial.monomial (genericWordEntryDeg gbar m.toList a) 1 := by
            rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm_cond,
              genericWordEntryMonomial_def]
          rw [hf_coeff, Finset.sum_eq_single m]
          · rw [hm_entry, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
          · intro w hw hwm
            by_cases hw0 : (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff
                (genericWordEntryDeg gbar m.toList a) = 0
            · rw [hw0, mul_zero]
            · exfalso
              have hwm_eq := (evalGenericMatrix_coeff_ne_zero hg hw0).2.2.trans hm_entry.symm
              exact hab (hwm_eq.symm.trans (hcaseB w hw m hm hwm a b hwm_eq))
          · intro hnot; exact False.elim (hnot hm)
        obtain ⟨m₀, hm₀_supp⟩ := hsupp_ne
        obtain ⟨a₀, b₀, hm₀_ab⟩ : ∃ a₀ b₀ : Fin n,
            evalGenericMatrix K X gbar (wordToPoly K m₀) a₀ b₀ ≠ 0 := by
          by_contra! hall; exact hcaseA m₀ hm₀_supp (Matrix.ext fun a b ↦ hall a b)
        have hm₀_c : wordCoeff f m₀ ≠ 0 := by
          simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hm₀_supp
        have ha₀b₀ : a₀ = b₀ := by
          by_contra hne_ab; have hfc := hcoeff_single hm₀_supp hm₀_ab
          rw [hscal.1 a₀ b₀ hne_ab, AddMonoidAlgebra.coeff_zero] at hfc; exact hm₀_c hfc.symm
        subst ha₀b₀
        set d₀ := genericWordEntryDeg gbar m₀.toList a₀
        have hfd₀ : ∀ k : Fin n, (evalGenericMatrix K X gbar f k k).coeff d₀ = wordCoeff f m₀ :=
          fun k ↦ by rw [hscal.2 k a₀]; exact hcoeff_single hm₀_supp hm₀_ab
        have hex_mk : ∀ k : Fin n, ∃ m_k ∈ supp,
            evalGenericMatrix K X gbar (wordToPoly K m_k) k k = MvPolynomial.monomial d₀ 1 ∧
            wordCoeff f m_k = wordCoeff f m₀ := fun k ↦ by
          have hne_coeff : (evalGenericMatrix K X gbar f k k).coeff d₀ ≠ 0 := by
            rw [hfd₀ k]; exact hm₀_c
          rw [hf_coeff] at hne_coeff
          obtain ⟨m_k, hm_k_supp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_coeff
          have hm_k_coeff : (evalGenericMatrix K X gbar (wordToPoly K m_k) k k).coeff d₀ ≠ 0 :=
            fun hz ↦ hterm (by rw [hz, mul_zero])
          obtain ⟨_, hm_k_deq, hm_k_entry⟩ := evalGenericMatrix_coeff_ne_zero hg hm_k_coeff
          exact ⟨m_k, hm_k_supp, hm_k_entry, by
            rw [← hfd₀ k, ← hm_k_deq, hcoeff_single hm_k_supp (by rw [hm_k_entry]; simp)]⟩
        choose m_k hm_k_supp hm_k_entry hm_k_coeff using hex_mk
        let m₁ := m_k 0
        have hm₁_supp : m₁ ∈ supp := hm_k_supp 0
        have hm₁_ne1 : m₁ ≠ 1 := fun h1 ↦ h1_not_supp (h1 ▸ hm₁_supp)
        have hm₁_ne0 : evalGenericMatrix K X gbar (wordToPoly K m₁) 0 0 ≠ 0 := by
          rw [hm_k_entry 0]; simp
        have hm₁_cond := evalGenericMatrix_cond_of_ne_zero hg hm₁_ne0
        have hm₁_deg := gradedWordDeg_eq_one_of_diag_ne_zero hg hm₁_ne0
        have fins_sum_apply : ∀ {m : ℕ} (s : Finset (Fin m))
            (u : Fin m → GenericVar (Multiplicative ℤ) X n →₀ ℕ) (v),
            (∑ r ∈ s, u r) v = ∑ r ∈ s, u r v := fun s u v ↦ by
          induction s using Finset.cons_induction <;> simp [*]
        have hm₁_range : Set.range (fun r : Fin m₁.toList.length ↦
            tupleIndexSeq gbar (wordDegTuple m₁) 0 r.1) = Set.univ := by
          rw [Set.eq_univ_iff_forall]; intro k
          have hmk_ne1 : m_k k ≠ 1 := fun h1 ↦ h1_not_supp (h1 ▸ hm_k_supp k)
          have hmk_len : 0 < (m_k k).toList.length := by
            by_contra h0
            exact hmk_ne1 (FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by omega)))
          have hmk_cond := evalGenericMatrix_cond_of_ne_zero hg
            (show evalGenericMatrix K X gbar (wordToPoly K (m_k k)) k k ≠ 0 by
              rw [hm_k_entry k]; simp)
          have hdeg_eq : genericWordEntryDeg gbar (m_k k).toList k =
              genericWordEntryDeg gbar m₁.toList 0 := by
            apply genericWordEntryDeg_eq_of_monomial_eq (K := K)
            have he1 := hm_k_entry k; have he0 := hm_k_entry 0
            rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hmk_cond] at he1
            rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm₁_cond] at he0
            exact he1.trans he0.symm
          let r₀ : Fin (m_k k).toList.length := ⟨0, hmk_len⟩
          let p₀ := (m_k k).toList.get r₀
          let v₀ : GenericVar (Multiplicative ℤ) X n := (p₀.2, p₀.1, k)
          have h0v : (Finsupp.single (((m_k k).toList.get r₀).2, ((m_k k).toList.get r₀).1,
              tupleIndexSeq gbar ((m_k k).toList.map Prod.snd) k r₀.1) 1) v₀ = 1 := by
            change (Finsupp.single (p₀.2, p₀.1,
              tupleIndexSeq gbar ((m_k k).toList.map Prod.snd) k 0) 1) v₀ = 1
            rw [tupleIndexSeq_zero hg]; simp [v₀]
          have hpos : 0 < (genericWordEntryDeg gbar (m_k k).toList k) v₀ := by
            rw [genericWordEntryDeg_def, fins_sum_apply]
            have hle := Finset.single_le_sum (f := fun r : Fin (m_k k).toList.length ↦
              (Finsupp.single (((m_k k).toList.get r).2, ((m_k k).toList.get r).1,
                tupleIndexSeq gbar ((m_k k).toList.map Prod.snd) k r.1) 1) v₀)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
            omega
          rw [hdeg_eq, genericWordEntryDeg_def, fins_sum_apply] at hpos
          obtain ⟨r, _, hr_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          rw [Finsupp.single_apply] at hr_pos; split_ifs at hr_pos with heq_v
          · exact ⟨r, by
              simpa [wordDegTuple_def] using congrArg (fun p : GenericVar _ _ _ ↦ p.2.2) heq_v⟩
          · exact False.elim (hr_pos rfl)
        obtain ⟨r, kt, hr_ne1, _, hr_abs, hcomplete, hkt_inj, hsplit⟩ :=
          exists_int_completeSeq_split hm₁_ne1 hm₁_deg
            (mem_tupleIndexFinset_iff.mp hm₁_cond.1) hm₁_range
        let e := Infinite.natEmbedding X
        let y : Fin n → X := fun i ↦ e i.1
        let d : Fin n → ℤ := fun i ↦
          Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative ℤ) (r i))
        have hy_inj : Function.Injective fun i : Fin n ↦ (y i, Multiplicative.ofAdd (d i)) :=
          fun i j hij ↦ Fin.ext (e.injective (congrArg Prod.fst hij))
        have hcyc_mem : zCyclicCompletePoly K y d ∈ zCentralGenSet K X n :=
          mem_zCentralGenSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨y, d, hcomplete, hr_abs, rfl⟩)))
        obtain ⟨φ, hφ_aug, hφ_eq⟩ := exists_augmentedGradedEndo_tuple
          (fun i : Fin n ↦ (y i, Multiplicative.ofAdd (d i))) hy_inj
          (fun i ↦ wordToPoly K (r i))
          (fun i ↦ by simpa [d] using wordToPoly_mem_gradedGrading (R := K) (r i))
          (fun i ↦ evalZeroAlgHom_wordToPoly_of_ne_one (hr_ne1 i))
        let w_shift : Fin n → FreeMonoid (X × Multiplicative ℤ) := fun t ↦
          (List.ofFn fun i : Fin n ↦ r (cyclicShiftFin t.1 i)).prod
        have hphi_cyc :
            φ (zCyclicCompletePoly K y d) = ∑ t : Fin n, wordToPoly K (w_shift t) := by
          rw [zCyclicCompletePoly_eq_sum_fin, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [map_list_prod, List.map_map]
          have hmap : ((List.finRange n).map (φ ∘ fun i ↦ ι K (y (cyclicShiftFin t.1 i),
              Multiplicative.ofAdd (d (cyclicShiftFin t.1 i))))).prod =
              ((List.finRange n).map fun i ↦ wordToPoly K (r (cyclicShiftFin t.1 i))).prod :=
            congrArg List.prod (List.map_congr_left fun i _ ↦ hφ_eq (cyclicShiftFin t.1 i))
          have hprod : ∀ L : List (FreeMonoid (X × Multiplicative ℤ)),
              (L.map (wordToPoly K)).prod = wordToPoly K L.prod := fun L ↦ by
            induction L <;> simp [wordToPoly_mul, *]
          rw [hmap, show ((List.finRange n).map fun i ↦ wordToPoly K (r (cyclicShiftFin t.1 i))) =
              ((List.finRange n).map fun i ↦ r (cyclicShiftFin t.1 i)).map (wordToPoly K) from
              (List.map_map).symm, hprod, ← List.ofFn_eq_map]
        have hg_W : (∑ t : Fin n, wordToPoly K (w_shift t)) ∈ W := by
          rw [← hphi_cyc]; exact apply_mem_gradedTSpaceSpan hcyc_mem φ hφ_aug
        have hdiff_J1 : ∀ t : Fin n,
            wordToPoly K (w_shift t) - wordToPoly K (m_k (kt t)) ∈
              idealJ1 K X (Multiplicative ℤ) := fun t ↦ by
          obtain ⟨ht_mem, ht_end, ht_deg⟩ := hsplit t
          have hm₁_e : evalGenericMatrix K X gbar (wordToPoly K m₁) 0 0 =
              genericWordEntryMonomial K gbar m₁.toList 0 := by
            rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm₁_cond]
          have heq_wt : evalGenericMatrix K X gbar (wordToPoly K (w_shift t)) (kt t) (kt t) =
              evalGenericMatrix K X gbar (wordToPoly K (m_k (kt t))) (kt t) (kt t) := by
            rw [evalGenericMatrix_wordToPoly_apply hg,
              ite_eq_left ⟨mem_tupleIndexFinset_iff.mpr ht_mem, ht_end⟩,
              genericWordEntryMonomial_def, ht_deg, ← genericWordEntryMonomial_def, ← hm₁_e,
              hm_k_entry 0, hm_k_entry (kt t)]
          exact wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq hg heq_wt
            (by rw [heq_wt, hm_k_entry (kt t)]; simp)
        have hmk_sum_W : (∑ t : Fin n, wordToPoly K (m_k (kt t))) ∈ W := by
          have hsub_W : (∑ t : Fin n,
              (wordToPoly K (w_shift t) - wordToPoly K (m_k (kt t)))) ∈ W :=
            Submodule.sum_mem _ fun t _ ↦ mem_gradedTSpaceSpan_zCentralGenSet_of_mem_idealJ
              (idealJ1_le_idealJ gbar (hdiff_J1 t))
          rw [show (∑ t : Fin n, wordToPoly K (m_k (kt t))) = (∑ t : Fin n, wordToPoly K
              (w_shift t)) - (∑ t : Fin n, (wordToPoly K (w_shift t) - wordToPoly K (m_k (kt t))))
            by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ by abel]
          exact W.sub_mem hg_W hsub_W
        have hmk_inj : Function.Injective fun t : Fin n ↦ m_k (kt t) := fun t₁ t₂ hmt ↦ by
          dsimp only at hmt; apply hkt_inj
          have h1 := hm_k_entry (kt t₁); have h2 := hm_k_entry (kt t₂)
          have hne_t : evalGenericMatrix K X gbar (wordToPoly K (m_k (kt t₁))) (kt t₁) (kt t₁) ≠
              0 := by rw [h1]; simp
          exact evalGenericMatrix_intCanonical_diag_inj (fun h0 ↦ h1_not_supp
            (h0 ▸ hm_k_supp (kt t₁))) (gradedWordDeg_eq_one_of_diag_ne_zero hg hne_t) hne_t
            (by rw [h1, hmt, h2])
        refine ih_reduce (hm_k_supp (kt 0)) (W.smul_mem (wordCoeff f m₁) hmk_sum_W) ?_
          fun w hwnot ↦ ?_
        · rw [wordCoeff_smul, wordCoeff_sum, smul_eq_mul]
          have hsum_c :
              (∑ t : Fin n, wordCoeff (wordToPoly K (m_k (kt t))) (m_k (kt 0))) = 1 := by
            rw [Finset.sum_eq_single (0 : Fin n) (fun t _ ht0 ↦ by
              rw [wordCoeff_wordToPoly, ite_eq_right]
              exact fun hl ↦ ht0 (hmk_inj (FreeMonoid.ext hl.symm)))
              (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
            simp
          rw [hsum_c, mul_one, hm_k_coeff (kt 0), ← hm_k_coeff 0]
        · rw [wordCoeff_smul, wordCoeff_sum, smul_eq_mul, Finset.sum_eq_zero, mul_zero]
          intro t _; rw [wordCoeff_wordToPoly, ite_eq_right]
          exact fun hl ↦ hwnot (FreeMonoid.ext hl ▸ hm_k_supp (kt t))

/-- **Theorem 9.2 (`main.tex:1366-1383`)**:
Over an infinite integral domain $K$ with infinite variable set $X$ and `[NeZero n]`, the
$\mathbb{Z}$-graded central polynomials $C_{\mathbb{Z}}(M_n(K))$ coincide with the augmented
$T_{\mathbb{Z}}$-space generated by `(12)–(15)` with optionally empty $z_1, z_2$ in `(12)–(14)`
(coinciding for $n \ge 2$ with the unital $T_{\mathbb{Z}}$-space of literal `(12)–(15)`, and
uniformly including $n = 1$). -/
theorem gradedCentralSpace_int_eq {K X : Type*} [CommRing K] [IsDomain K] [Infinite K]
    [Infinite X] {n : ℕ} [NeZero n] :
    gradedCentralSpace K X (intCanonicalGrading K K n) =
      gradedTSpaceSpan K (zCentralGenSet K X n) := by
  refine le_antisymm ?_ gradedTSpaceSpan_zCentralGenSet_le_gradedCentralSpace
  rw [gradedCentralSpace_matrix_eq_generic (injective_intCanonicalTuple n)]
  exact gradedCentralSpace_generic_le_zCentralSpan

end MainTheorem

end Papers.arxiv_1403_4201
