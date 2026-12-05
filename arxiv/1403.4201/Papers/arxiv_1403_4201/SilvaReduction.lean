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

public import Papers.arxiv_1403_4201.SilvaModel

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Section 3 (Part 2): Specialization, Multi-Homogeneity, and Infinite-Domain Reduction

This module completes Section 3 (`main.tex:323-390`) of Luís Felipe Gonçalves Fonseca, *Graded
polynomial identities and central polynomials of matrices over an infinite integral domain*
(`arXiv:1403.4201v1`):

1. **Definition 3.3 (`main.tex:323-328`)**: Generic evaluations `evalGeneric`, `evalGenericMatrix`
   and universal specialization `specializationHom`, `lift_eq_map_evalGenericMatrix`,
   `mem_gradedTIdeal_genericMatrixGrading_iff`.
2. **Lemma 3.4 (`\label{felipe5}`, `main.tex:332-345`), Remark 3.5 (`\label{silva4}`,
   `main.tex:347-351`), and Remark 3.6 (`\label{silva5}`, `main.tex:353-356`)**:
   left cancellation (`same_entry_tail_of_same_first_var`), degree-tuple invariance of monomial
   identities (`wordToPoly_mem_gradedTIdeal_iff_of_wordDegTuple_eq`), and equivalence
   $m \in T_G(R) \iff m \in T_G(M_n(K))$ (`wordToPoly_mem_gradedTIdeal_generic_iff_matrix`).
3. **Lemmas 3.7, 3.8, and 3.9 (`\label{felipe3}`,
   `main.tex:361-377`)**: multi-homogeneity of $T_G(R)$ and $C_G(R)$
   (`multidegreePart_mem_gradedTIdeal_generic`, `multidegreePart_mem_gradedCentralSpace_generic`),
   and equality of multidegrees from a shared nonzero generic-matrix entry
   (`wordMultidegree_eq_of_same_nonzero_entry`).
4. **Lemma 3.10 (`\label{felipe2}`, `main.tex:382-385`) and Corollary 3.11 (`\label{felipe11}`,
   `main.tex:387-390`)**: $T_G(M_n(K)) = T_G(R)$ (`gradedTIdeal_matrix_eq_generic`) and
   $C_G(M_n(K)) = C_G(R)$ (`gradedCentralSpace_matrix_eq_generic`) over an infinite integral
   domain $K$.
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Definition 3.3: Generic evaluation $f(A_1, \dots, A_n)$ and universal specialization -/

section GenericEvaluation

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

variable (K X) in
/-- The canonical graded valuation $(x, h) \mapsto A_x^h \in R_h$ into the generic matrix
algebra $R$ (`main.tex:323-328`). -/
noncomputable def genericValuation (gbar : Fin n → G) :
    X × G → genericMatrixSubalgebra K X gbar :=
  fun p ↦ genericMatrixElem K X gbar p.2 p.1

/-- `genericValuation` is a $G$-graded valuation into `genericMatrixGrading K X gbar`. -/
theorem isGradedValuation_genericValuation (gbar : Fin n → G) :
    IsGradedValuation (genericMatrixGrading K X gbar) (genericValuation K X gbar) := by
  intro x h
  exact genericMatrixElem_mem_genericMatrixGrading gbar h x

variable (K X) in
/-- The matrix-valued generic valuation $(x, h) \mapsto A_x^h \in M_n(\Omega)_h$. -/
noncomputable def genericMatrixValuation (gbar : Fin n → G) :
    X × G → Matrix (Fin n) (Fin n) (Omega K X G n) :=
  fun p ↦ genericMatrix K gbar p.2 p.1

/-- `genericMatrixValuation` is a $G$-graded valuation into
`elementaryGrading K (Omega K X G n) gbar`. -/
theorem isGradedValuation_genericMatrixValuation (gbar : Fin n → G) :
    IsGradedValuation (elementaryGrading K (Omega K X G n) gbar)
      (genericMatrixValuation K X gbar) := by
  intro x h
  exact genericMatrix_mem_elementaryGrading gbar h x

variable (K X) in
/-- Definition 3.3 (`main.tex:323-328`): Evaluation $f \mapsto f(A_1, \dots, A_n) \in R$ of a
graded polynomial $f \in K\langle X \times G \rangle$ on the generic matrices in $R$. -/
noncomputable def evalGeneric (gbar : Fin n → G) :
    FreeAlgebra K (X × G) →ₐ[K] genericMatrixSubalgebra K X gbar :=
  FreeAlgebra.lift K (genericValuation K X gbar)

/-- Definitional expansion of `evalGeneric`. -/
theorem evalGeneric_def (gbar : Fin n → G) :
    evalGeneric K X gbar = FreeAlgebra.lift K (genericValuation K X gbar) := by rfl

variable (K X) in
/-- Definition 3.3 (`main.tex:323-328`): Matrix-valued evaluation
$f \mapsto f(A_1, \dots, A_n) \in M_n(\Omega)$ of $f \in K\langle X \times G \rangle$ on the
generic matrices. -/
noncomputable def evalGenericMatrix (gbar : Fin n → G) :
    FreeAlgebra K (X × G) →ₐ[K] Matrix (Fin n) (Fin n) (Omega K X G n) :=
  FreeAlgebra.lift K (genericMatrixValuation K X gbar)

/-- Definitional expansion of `evalGenericMatrix`. -/
theorem evalGenericMatrix_def (gbar : Fin n → G) :
    evalGenericMatrix K X gbar = FreeAlgebra.lift K (genericMatrixValuation K X gbar) := by rfl

/-- Coercing `evalGeneric K X gbar f` from $R$ to $M_n(\Omega)$ gives
`evalGenericMatrix K X gbar f`. -/
@[simp]
theorem coe_evalGeneric (gbar : Fin n → G) (f : FreeAlgebra K (X × G)) :
    (evalGeneric K X gbar f : Matrix (Fin n) (Fin n) (Omega K X G n)) =
      evalGenericMatrix K X gbar f := by
  have hhom :
      (genericMatrixSubalgebra K X gbar).val.comp (evalGeneric K X gbar) =
        evalGenericMatrix K X gbar := by
    apply FreeAlgebra.hom_ext
    funext ⟨x, h⟩
    simp [evalGeneric_def, evalGenericMatrix_def, genericValuation, genericMatrixValuation]
  exact AlgHom.congr_fun hhom f

/-- On a generator `(x, h)`, `evalGenericMatrix` returns `genericMatrix K gbar h x`. -/
@[simp]
theorem evalGenericMatrix_ι (gbar : Fin n → G) (x : X) (h : G) :
    evalGenericMatrix K X gbar (FreeAlgebra.ι K (x, h)) = genericMatrix K gbar h x :=
  FreeAlgebra.lift_ι_apply (genericMatrixValuation K X gbar) (x, h)

/-- On a word `wordToPoly K w`, `evalGenericMatrix` is the product of generic matrices along `w`.
-/
theorem evalGenericMatrix_wordToPoly (gbar : Fin n → G) (w : FreeMonoid (X × G)) :
    evalGenericMatrix K X gbar (wordToPoly K w) =
      (w.toList.map fun p : X × G ↦ genericMatrix K gbar p.2 p.1).prod := by
  rw [evalGenericMatrix_def, lift_wordToPoly]
  rfl

/-- Entrywise formula for `evalGenericMatrix K X gbar (wordToPoly K w)` from Lemma 3.2. -/
theorem evalGenericMatrix_wordToPoly_apply {gbar : Fin n → G} (hg : Function.Injective gbar)
    (w : FreeMonoid (X × G)) (a b : Fin n) :
    evalGenericMatrix K X gbar (wordToPoly K w) a b =
      if a ∈ tupleIndexFinset gbar (wordDegTuple w) ∧
          tupleIndexSeq gbar (wordDegTuple w) a w.toList.length = b then
        genericWordEntryMonomial K gbar w.toList a
      else 0 := by
  rw [evalGenericMatrix_wordToPoly, genericMatrix_list_prod_apply hg, wordDegTuple_def]

/-- Given any commutative $K$-algebra $S$ and any $G$-graded valuation
$v : X \times G \to M_n(S)$, `specializationHom gbar v : Omega K X G n →ₐ[K] S` maps each variable
$y_{h, x}^k$ to the entry $(v(x, h))_{k, s_h^k} \in S$. -/
noncomputable def specializationHom {S : Type*} [CommRing S] [Algebra K S]
    (gbar : Fin n → G) (v : X × G → Matrix (Fin n) (Fin n) S) :
    Omega K X G n →ₐ[K] S :=
  MvPolynomial.aeval (fun p : GenericVar G X n ↦
    v (p.2.1, p.1) p.2.2 (singleNextIndex gbar p.1 p.2.2))

omit [DecidableEq G] in
/-- Action of `specializationHom gbar v` on an indeterminate `MvPolynomial.X (h, x, k)`. -/
@[simp]
theorem specializationHom_X {S : Type*} [CommRing S] [Algebra K S]
    (gbar : Fin n → G) (v : X × G → Matrix (Fin n) (Fin n) S)
    (h : G) (x : X) (k : Fin n) :
    specializationHom gbar v (MvPolynomial.X (h, x, k) : Omega K X G n) =
      v (x, h) k (singleNextIndex gbar h k) := by
  simp [specializationHom]

/-- Universal specialization of a generic matrix $A_x^h$: for any $G$-graded valuation
$v : X \times G \to M_n(S)$ (with $\overline{g}$ injective), applying `specializationHom gbar v`
entrywise to $A_x^h$ yields $v(x, h)$. -/
theorem map_specializationHom_genericMatrix {S : Type*} [CommRing S] [Algebra K S]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {v : X × G → Matrix (Fin n) (Fin n) S}
    (hv : IsGradedValuation (elementaryGrading K S gbar) v)
    (h : G) (x : X) :
    (genericMatrix K gbar h x).map (specializationHom gbar v) = v (x, h) := by
  ext a b
  rw [Matrix.map_apply, genericMatrix_apply hg]
  by_cases hab : gbar b = gbar a * h
  · have ha : a ∈ singleIndexSet gbar h := mem_singleIndexSet_iff.mpr ⟨b, hab⟩
    have hsb : singleNextIndex gbar h a = b :=
      (singleNextIndex_eq_iff hg ha).mpr hab
    rw [ite_eq_left hab, specializationHom_X, hsb]
  · rw [ite_eq_right hab, map_zero]
    have hvh : v (x, h) ∈ elementaryGrading K S gbar (Additive.ofMul h) := hv x h
    rw [mem_elementaryGrading_iff] at hvh
    have hne : (gbar a)⁻¹ * gbar b ≠ h := fun heq ↦
      hab ((gbar_eq_mul_iff_inv_mul_eq gbar h a b).mpr heq)
    exact (hvh a b hne).symm

/-- **Universal Specialization Formula for Silva's Generic Model**:
For any commutative $K$-algebra $S$, any injective tuple $\overline{g} : \mathrm{Fin}\; n \to G$,
any $G$-graded valuation $v : X \times G \to M_n(S)$, and any $f \in K\langle X \times G \rangle$,
$$\mathrm{FreeAlgebra.lift}\; K\; v\; f =
  (\mathrm{evalGenericMatrix}\; K\; X\; \overline{g}\; f).\mathrm{map}\;
  (\mathrm{specializationHom}\; \overline{g}\; v).$$ -/
theorem lift_eq_map_evalGenericMatrix {S : Type*} [CommRing S] [Algebra K S]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {v : X × G → Matrix (Fin n) (Fin n) S}
    (hv : IsGradedValuation (elementaryGrading K S gbar) v)
    (f : FreeAlgebra K (X × G)) :
    FreeAlgebra.lift K v f =
      (evalGenericMatrix K X gbar f).map (specializationHom gbar v) := by
  have hhom :
      FreeAlgebra.lift K v =
        (specializationHom gbar v).mapMatrix.comp (evalGenericMatrix K X gbar) := by
    apply FreeAlgebra.hom_ext
    funext ⟨x, h⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply,
      AlgHom.mapMatrix_apply, evalGenericMatrix_ι]
    exact (map_specializationHom_genericMatrix hg hv h x).symm
  exact AlgHom.congr_fun hhom f

/-- Universal specialization formula for any $G$-graded valuation $v : X \times G \to R$ into the
generic matrix algebra $R \le M_n(\Omega)$. -/
theorem lift_genericMatrixSubalgebra_eq_map_evalGenericMatrix
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {v : X × G → genericMatrixSubalgebra K X gbar}
    (hv : IsGradedValuation (genericMatrixGrading K X gbar) v)
    (f : FreeAlgebra K (X × G)) :
    (FreeAlgebra.lift K v f : Matrix (Fin n) (Fin n) (Omega K X G n)) =
      (evalGenericMatrix K X gbar f).map
        (specializationHom gbar
          (fun p ↦ (v p : Matrix (Fin n) (Fin n) (Omega K X G n)))) := by
  have hv' :
      IsGradedValuation (elementaryGrading K (Omega K X G n) gbar)
        (fun p ↦ (v p : Matrix (Fin n) (Fin n) (Omega K X G n))) := by
    intro x h
    exact (Subalgebra.mem_grading_iff _ _).mp (hv x h)
  have hcomp :
      (genericMatrixSubalgebra K X gbar).val.comp (FreeAlgebra.lift K v) =
        FreeAlgebra.lift K (fun p ↦ (v p : Matrix (Fin n) (Fin n) (Omega K X G n))) := by
    apply FreeAlgebra.hom_ext
    funext p
    simp
  have hval := AlgHom.congr_fun hcomp f
  change (FreeAlgebra.lift K v f : Matrix (Fin n) (Fin n) (Omega K X G n)) = _ at hval
  rw [hval]
  exact lift_eq_map_evalGenericMatrix hg hv' f

/-- A polynomial $f \in K\langle X \times G \rangle$ is a $G$-graded identity of $R$ if and only
if $f(A_1, \dots, A_n) = 0$ on the generic matrices (`main.tex:323-328`). -/
theorem mem_gradedTIdeal_genericMatrixGrading_iff
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {f : FreeAlgebra K (X × G)} :
    f ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ↔
      evalGenericMatrix K X gbar f = 0 := by
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  constructor
  · intro hf
    have h0 := hf (genericValuation K X gbar) (isGradedValuation_genericValuation gbar)
    rw [← coe_evalGeneric]
    exact congr_arg Subtype.val h0
  · intro hf v hv
    apply Subtype.ext
    rw [Subalgebra.coe_zero,
      lift_genericMatrixSubalgebra_eq_map_evalGenericMatrix hg hv f, hf,
      Matrix.map_zero _ (map_zero _)]

/-- `main.tex:379`: Observe that $T_G(R) \subseteq T_G(M_n(K))$. -/
theorem gradedTIdeal_generic_le_matrix
    {gbar : Fin n → G} (hg : Function.Injective gbar) :
    gradedTIdeal K X (genericMatrixGrading K X gbar) ≤
      gradedTIdeal K X (elementaryGrading K K gbar) := by
  intro f hf
  rw [mem_gradedTIdeal_genericMatrixGrading_iff hg] at hf
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  intro v hv
  rw [lift_eq_map_evalGenericMatrix hg hv f, hf, Matrix.map_zero _ (map_zero _)]

private lemma isGradedValuation_evalSpecialization (gbar : Fin n → G)
    (c : GenericVar G X n → K) :
    IsGradedValuation (elementaryGrading K K gbar)
      (fun p : X × G ↦ (genericMatrix K gbar p.2 p.1).map (MvPolynomial.eval c)) := by
  intro x g
  rw [mem_elementaryGrading_iff]
  intro i j hij
  have hgm := genericMatrix_mem_elementaryGrading (K := K) (X := X) gbar g x
  rw [mem_elementaryGrading_iff] at hgm
  change MvPolynomial.eval c (genericMatrix K gbar g x i j) = 0
  rw [hgm i j hij, map_zero]

private lemma lift_evalSpecialization (gbar : Fin n → G) (c : GenericVar G X n → K)
    (f : FreeAlgebra K (X × G)) :
    FreeAlgebra.lift K
        (fun p : X × G ↦ (genericMatrix K gbar p.2 p.1).map (MvPolynomial.eval c)) f =
      (evalGenericMatrix K X gbar f).map (MvPolynomial.eval c) := by
  have hhom :
      FreeAlgebra.lift K
          (fun p : X × G ↦ (genericMatrix K gbar p.2 p.1).map (MvPolynomial.eval c)) =
        (MvPolynomial.aeval c : Omega K X G n →ₐ[K] K).mapMatrix.comp
          (evalGenericMatrix K X gbar) := by
    apply FreeAlgebra.hom_ext
    funext ⟨x, g⟩
    simp [evalGenericMatrix_ι, MvPolynomial.aeval_eq_eval]
  exact AlgHom.congr_fun hhom f

end GenericEvaluation

/-! ### 2. Lemma 3.4, Remark 3.5,
Remark 3.6 -/

section MonomialProperties

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

/-- **Lemma 3.4 (`\label{felipe5}`, `main.tex:332-345`)**:
Let $M = x \cdot m$ and $N = x \cdot n$ be two monomials starting with the same variable $x$, and
let $m, n$ be obtained from $M, N$ by deleting the first variable. If $M(A_1, \dots, A_q)$ and
$N(A_1, \dots, A_q)$ have the same non-zero entry at the same position $(a, b)$, then
$m(A_1, \dots, A_q)$ and $n(A_1, \dots, A_q)$ also have the same non-zero entry at the same
position (namely $(s_{\alpha(x)}^a, b)$). -/
theorem same_entry_tail_of_same_first_var
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    (p : X × G) (m m' : FreeMonoid (X × G)) {a b : Fin n}
    (heq :
      evalGenericMatrix K X gbar (wordToPoly K (FreeMonoid.of p * m)) a b =
        evalGenericMatrix K X gbar (wordToPoly K (FreeMonoid.of p * m')) a b)
    (hne : evalGenericMatrix K X gbar (wordToPoly K (FreeMonoid.of p * m)) a b ≠ 0) :
    evalGenericMatrix K X gbar (wordToPoly K m) (singleNextIndex gbar p.2 a) b =
      evalGenericMatrix K X gbar (wordToPoly K m') (singleNextIndex gbar p.2 a) b ∧
      evalGenericMatrix K X gbar (wordToPoly K m) (singleNextIndex gbar p.2 a) b ≠ 0 := by
  have hmul : ∀ w : FreeMonoid (X × G),
      evalGenericMatrix K X gbar (wordToPoly K (FreeMonoid.of p * w)) =
        genericMatrix K gbar p.2 p.1 * evalGenericMatrix K X gbar (wordToPoly K w) := by
    intro w
    rw [wordToPoly_mul, map_mul, wordToPoly_of, evalGenericMatrix_ι]
  rw [hmul m, Matrix.mul_apply] at heq hne
  rw [hmul m', Matrix.mul_apply] at heq
  have ha : a ∈ singleIndexSet gbar p.2 := by
    by_contra hna
    apply hne
    rw [Finset.sum_eq_zero]
    intro j _
    have h0 : genericMatrix K gbar p.2 p.1 a j = 0 := by
      rw [genericMatrix_apply hg, ite_eq_right]
      intro hj
      exact hna (mem_singleIndexSet_iff.mpr ⟨j, hj⟩)
    rw [h0, zero_mul]
  have hrow : ∀ M : Matrix (Fin n) (Fin n) (Omega K X G n),
      (∑ j : Fin n, genericMatrix K gbar p.2 p.1 a j * M j b) =
        MvPolynomial.X (p.2, p.1, a) * M (singleNextIndex gbar p.2 a) b := by
    intro M
    rw [Finset.sum_eq_single (singleNextIndex gbar p.2 a)]
    · rw [genericMatrix_apply hg, ite_eq_left (gbar_singleNextIndex ha)]
    · intro j _ hne_j
      have h0 : genericMatrix K gbar p.2 p.1 a j = 0 := by
        rw [genericMatrix_apply hg, ite_eq_right]
        intro hj
        exact hne_j ((singleNextIndex_eq_iff hg ha).mpr hj).symm
      rw [h0, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hrow] at heq hne
  rw [hrow] at heq
  refine ⟨MvPolynomial.isRegular_X.left heq, ?_⟩
  intro h0
  rw [h0, mul_zero] at hne
  exact hne rfl

/-- Characterization of monomial identities in $T_G(R)$: over nontrivial $K$, a monomial $m$
belongs to $T_G(R)$ if and only if its associated index set $L_{h(m)}$ is empty. -/
theorem wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty [Nontrivial K]
    {gbar : Fin n → G} (hg : Function.Injective gbar) (w : FreeMonoid (X × G)) :
    wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ↔
      tupleIndexSet gbar (wordDegTuple w) = ∅ := by
  rw [mem_gradedTIdeal_genericMatrixGrading_iff hg]
  constructor
  · intro hzero
    rw [Set.eq_empty_iff_forall_notMem]
    intro a ha
    have hentry := congr_fun (congr_fun hzero a)
      (tupleIndexSeq gbar (wordDegTuple w) a w.toList.length)
    rw [evalGenericMatrix_wordToPoly_apply hg,
      ite_eq_left ⟨mem_tupleIndexFinset_iff.mpr ha, rfl⟩,
      Matrix.zero_apply] at hentry
    exact genericWordEntryMonomial_ne_zero gbar w.toList a hentry
  · intro hempty
    ext a b
    rw [evalGenericMatrix_wordToPoly_apply hg, Matrix.zero_apply, ite_eq_right]
    rintro ⟨ha, _⟩
    rw [mem_tupleIndexFinset_iff, hempty] at ha
    exact ha

/-- **Remark 3.5 (`\label{silva4}`, `main.tex:347-351`)**:
If $m_1$ and $m_2$ are two monomials such that $h(m_1) = h(m_2)$, then
$m_1 \in T_G(R) \iff m_2 \in T_G(R)$. -/
theorem wordToPoly_mem_gradedTIdeal_iff_of_wordDegTuple_eq
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {m₁ m₂ : FreeMonoid (X × G)} (hh : wordDegTuple m₁ = wordDegTuple m₂) :
    wordToPoly K m₁ ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ↔
      wordToPoly K m₂ ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · simp [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff, Subsingleton.eq_zero]
  · rw [wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty hg,
      wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty hg, hh]

/-- **Remark 3.6 (`\label{silva5}`, `main.tex:353-356`)**:
For any monomial $m$, $m \in T_G(R) \iff m \in T_G(M_n(K))$. -/
theorem wordToPoly_mem_gradedTIdeal_generic_iff_matrix
    {gbar : Fin n → G} (hg : Function.Injective gbar) (w : FreeMonoid (X × G)) :
    wordToPoly K w ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) ↔
      wordToPoly K w ∈ gradedTIdeal K X (elementaryGrading K K gbar) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · simp [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff, Subsingleton.eq_zero]
  refine ⟨fun h ↦ gradedTIdeal_generic_le_matrix hg h, fun h ↦ ?_⟩
  rw [wordToPoly_mem_gradedTIdeal_generic_iff_tupleIndexSet_eq_empty hg,
    Set.eq_empty_iff_forall_notMem]
  intro a ha
  let c : GenericVar G X n → K := fun _ ↦ 1
  have hval0 := (mem_gradedTIdeal_iff.mp h) _ (isGradedValuation_evalSpecialization gbar c)
  rw [lift_evalSpecialization gbar c (wordToPoly K w)] at hval0
  have hmat := congr_fun (congr_fun hval0 a)
    (tupleIndexSeq gbar (wordDegTuple w) a w.toList.length)
  rw [Matrix.map_apply, evalGenericMatrix_wordToPoly_apply hg,
    ite_eq_left ⟨mem_tupleIndexFinset_iff.mpr ha, rfl⟩,
    genericWordEntryMonomial_def, MvPolynomial.eval_monomial, Matrix.zero_apply, one_mul] at hmat
  have hprod1 : (genericWordEntryDeg gbar w.toList a).prod (fun _ e ↦ (1 : K) ^ e) = 1 := by
    simp [Finsupp.prod]
  rw [hprod1] at hmat
  exact one_ne_zero hmat

end MonomialProperties

/-! ### 3. Center of $R$ and $M_n(K)$, Lemmas 3.7–3.10, and Corollary 3.11 -/

section MultiHomogeneityAndInfiniteDomain

variable {K X G : Type*} [CommRing K] [DecidableEq G] [Group G] {n : ℕ}

omit [DecidableEq G] in
/-- A matrix $M \in M_n(S)$ is a scalar diagonal matrix if all off-diagonal entries are zero and
all diagonal entries are equal. -/
def IsScalarDiagMatrix {S : Type*} [Zero S] (M : Matrix (Fin n) (Fin n) S) : Prop :=
  (∀ i j : Fin n, i ≠ j → M i j = 0) ∧ ∀ i j : Fin n, M i i = M j j

omit [DecidableEq G] in
/-- Definitional expansion of `IsScalarDiagMatrix`. -/
theorem isScalarDiagMatrix_def {S : Type*} [Zero S] (M : Matrix (Fin n) (Fin n) S) :
    IsScalarDiagMatrix M =
      ((∀ i j : Fin n, i ≠ j → M i j = 0) ∧ ∀ i j : Fin n, M i i = M j j) := by rfl

omit [DecidableEq G] in
/-- Any matrix satisfying `IsScalarDiagMatrix` lies in the center of $M_n(S)$. -/
theorem mem_center_matrix_of_isScalarDiagMatrix {S : Type*} [CommRing S] [Algebra K S]
    {M : Matrix (Fin n) (Fin n) S} (hM : IsScalarDiagMatrix M) :
    M ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) S) := by
  rw [Subalgebra.mem_center_iff]
  intro N
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [hM.2 i j, mul_comm]
    · intro k _ hki
      rw [hM.1 i k hki.symm, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  · intro k _ hkj
    rw [hM.1 k j hkj, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ _))

omit [DecidableEq G] in
/-- A matrix $M \in M_n(S)$ lies in the center of $M_n(S)$ if and only if
`IsScalarDiagMatrix M` holds. -/
theorem mem_center_matrix_iff_isScalarDiagMatrix {S : Type*} [CommRing S] [Algebra K S]
    {M : Matrix (Fin n) (Fin n) S} :
    M ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) S) ↔ IsScalarDiagMatrix M := by
  refine ⟨fun hM ↦ ?_, mem_center_matrix_of_isScalarDiagMatrix⟩
  rw [Subalgebra.mem_center_iff] at hM
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have h1 := congr_fun (congr_fun (hM (Matrix.single j j 1)) i) j
    have hL : (Matrix.single j j (1 : S) * M) i j = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      intro k _
      simp [hij.symm]
    have hR : (M * Matrix.single j j (1 : S)) i j = M i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ _))
    rw [hL, hR] at h1
    exact h1.symm
  · have h1 := congr_fun (congr_fun (hM (Matrix.single i j 1)) i) j
    have hL : (Matrix.single i j (1 : S) * M) i j = M j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ _))
    have hR : (M * Matrix.single i j (1 : S)) i j = M i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    rw [hL, hR] at h1
    exact h1.symm

omit [DecidableEq G] in
/-- In `MvPolynomial σ K` over any commutative ring $K$, multiplication by $X(v_1) - X(v_2)$
has zero kernel whenever $v_1 \ne v_2$. -/
private theorem eq_zero_of_mul_X_sub_X_eq_zero {σ : Type*} {v₁ v₂ : σ} (hne : v₁ ≠ v₂)
    {P : MvPolynomial σ K}
    (hP : P * (MvPolynomial.X v₁ - MvPolynomial.X v₂) = 0) :
    P = 0 := by
  classical
  by_contra hP0
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  obtain ⟨d, hd, hmax⟩ := P.support.exists_maximalFor (fun e ↦ e v₁) hsupp
  have hcoeff :
      ((MvPolynomial.X v₁ - MvPolynomial.X v₂) * P).coeff (Finsupp.single v₁ 1 + d) = 0 := by
    rw [mul_comm, hP]
    simp
  rw [sub_mul] at hcoeff
  change (MvPolynomial.X v₁ * P).coeff (Finsupp.single v₁ 1 + d) -
    (MvPolynomial.X v₂ * P).coeff (Finsupp.single v₁ 1 + d) = 0 at hcoeff
  rw [MvPolynomial.coeff_X_mul, sub_eq_zero] at hcoeff
  have hright :
      (MvPolynomial.X v₂ * P).coeff (Finsupp.single v₁ 1 + d) = 0 := by
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with hv₂
    · apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      have hle : ((Finsupp.single v₁ 1 + d - Finsupp.single v₂ 1 : σ →₀ ℕ)) v₁ ≤ d v₁ := by
        by_contra! hlt
        exact Nat.not_le_of_gt hlt (hmax hmem (Nat.le_of_lt hlt))
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne] at hle
      omega
    · rfl
  rw [hright] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff

/-- When $X$ is nonempty and $\overline{g}$ is injective, any matrix $M \in M_n(\Omega)$
commuting with all generic matrices $A_x^h \in R$ satisfies `IsScalarDiagMatrix M`. -/
theorem isScalarDiagMatrix_of_comm_genericMatrix [Nonempty X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {M : Matrix (Fin n) (Fin n) (Omega K X G n)}
    (hcomm : ∀ (h : G) (x : X), genericMatrix K gbar h x * M = M * genericMatrix K gbar h x) :
    IsScalarDiagMatrix M := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  have hdiag : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
    intro i j hij
    have h1 := congr_fun (congr_fun (hcomm 1 x₀) i) j
    have hleft :
        (genericMatrix K gbar 1 x₀ * M) i j = MvPolynomial.X (1, x₀, i) * M i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [genericMatrix_apply hg]
      · intro k _ hki
        have h0 : genericMatrix K gbar 1 x₀ i k = 0 := by
          rw [genericMatrix_apply hg, mul_one, ite_eq_right (fun h ↦ hki (hg h))]
        rw [h0, zero_mul]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    have hright :
        (M * genericMatrix K gbar 1 x₀) i j = M i j * MvPolynomial.X (1, x₀, j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [genericMatrix_apply hg]
      · intro k _ hkj
        have h0 : genericMatrix K gbar 1 x₀ k j = 0 := by
          rw [genericMatrix_apply hg, mul_one, ite_eq_right (fun h ↦ hkj (hg h).symm)]
        rw [h0, mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ _))
    rw [hleft, hright, mul_comm (MvPolynomial.X (1, x₀, i))] at h1
    have hsub : M i j * (MvPolynomial.X (1, x₀, i) - MvPolynomial.X (1, x₀, j)) = 0 := by
      rw [mul_sub, h1, sub_self]
    refine eq_zero_of_mul_X_sub_X_eq_zero ?_ hsub
    intro heq
    exact hij (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
  refine ⟨hdiag, fun i j ↦ ?_⟩
  let h := (gbar i)⁻¹ * gbar j
  have h2 := congr_fun (congr_fun (hcomm h x₀) i) j
  have hleft :
      (genericMatrix K gbar h x₀ * M) i j = MvPolynomial.X (h, x₀, i) * M j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [genericMatrix_apply hg, ite_eq_left (by simp [h])]
    · intro k _ hkj
      rw [hdiag k j hkj, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  have hright :
      (M * genericMatrix K gbar h x₀) i j = M i i * MvPolynomial.X (h, x₀, i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [genericMatrix_apply hg, ite_eq_left (by simp [h])]
    · intro k _ hki
      rw [hdiag i k hki.symm, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  rw [hleft, hright, mul_comm (M i i)] at h2
  exact (MvPolynomial.isRegular_X.left h2).symm

/-- An element $m \in R$ lies in the center $Z(R)$ if and only if its underlying matrix satisfies
`IsScalarDiagMatrix`. -/
theorem mem_center_genericMatrixSubalgebra_iff [Nonempty X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {m : genericMatrixSubalgebra K X gbar} :
    m ∈ Subalgebra.center K (genericMatrixSubalgebra K X gbar) ↔
      IsScalarDiagMatrix (m : Matrix (Fin n) (Fin n) (Omega K X G n)) := by
  constructor
  · intro hm
    rw [Subalgebra.mem_center_iff] at hm
    refine isScalarDiagMatrix_of_comm_genericMatrix hg fun h x ↦ ?_
    have hsub := congr_arg Subtype.val (hm (genericMatrixElem K X gbar h x))
    simpa [Subalgebra.coe_mul, coe_genericMatrixElem] using hsub
  · intro hm
    rw [Subalgebra.mem_center_iff]
    intro b
    apply Subtype.ext
    have hcent := mem_center_matrix_of_isScalarDiagMatrix (K := K) hm
    rw [Subalgebra.mem_center_iff] at hcent
    exact hcent (b : Matrix (Fin n) (Fin n) (Omega K X G n))

omit [DecidableEq G] [Group G] in
private lemma eq_zero_of_isEmpty_of_evalZeroAlgHom_eq_zero [IsEmpty X]
    {f : FreeAlgebra K (X × G)} (hf0 : evalZeroAlgHom K f = 0) :
    f = 0 := by
  apply FreeAlgebra.ext
  intro w
  rw [wordCoeff_zero]
  cases h : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext h
    rwa [hw1, ← evalZeroAlgHom_eq_wordCoeff_one]
  | cons p ps =>
    exact IsEmpty.elim ‹IsEmpty X› p.1

/-- Universal characterization of $C_G(R)$: when $\overline{g}$ is injective,
$f \in C_G(R)$ if and only if $f$ has zero constant term and $f(A_1, \dots, A_n)$ is a scalar
diagonal matrix. -/
theorem mem_gradedCentralSpace_generic_iff
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {f : FreeAlgebra K (X × G)} :
    f ∈ gradedCentralSpace K X (genericMatrixGrading K X gbar) ↔
      evalZeroAlgHom K f = 0 ∧ IsScalarDiagMatrix (evalGenericMatrix K X gbar f) := by
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  constructor
  · rintro ⟨hf0, hcent⟩
    refine ⟨hf0, ?_⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · have hf_eq : f = 0 := eq_zero_of_isEmpty_of_evalZeroAlgHom_eq_zero hf0
      subst hf_eq
      rw [map_zero]
      exact ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have h1 := hcent (genericValuation K X gbar) (isGradedValuation_genericValuation gbar)
      rw [mem_center_genericMatrixSubalgebra_iff hg] at h1
      rw [← evalGeneric_def, coe_evalGeneric] at h1
      exact h1
  · rintro ⟨hf0, hscal⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · have hf_eq : f = 0 := eq_zero_of_isEmpty_of_evalZeroAlgHom_eq_zero hf0
      subst hf_eq
      refine ⟨map_zero _, fun v _ ↦ by rw [map_zero]; exact Subalgebra.zero_mem _⟩
    · refine ⟨hf0, fun v hv ↦ ?_⟩
      rw [mem_center_genericMatrixSubalgebra_iff hg,
        lift_genericMatrixSubalgebra_eq_map_evalGenericMatrix hg hv f]
      refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
      · rw [Matrix.map_apply, hscal.1 i j hij, map_zero]
      · rw [Matrix.map_apply, Matrix.map_apply, hscal.2 i j]

omit [DecidableEq G] in
/-- Projecting an indeterminate index $(h, x, k) \in G \times X \times \mathrm{Fin}\; n$ to the
free variable $(x, h) \in X \times G$. -/
def genericVarToFreeVar (p : GenericVar G X n) : X × G :=
  (p.2.1, p.1)

omit [DecidableEq G] [Group G] in
private lemma wordMultidegree_ofList (l : List (X × G)) :
    FreeMonoid.wordMultidegree (FreeMonoid.ofList l) =
      (l.map fun x ↦ Finsupp.single x 1).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [FreeMonoid.ofList_cons, FreeMonoid.wordMultidegree_mul, FreeMonoid.wordMultidegree_of,
      ih, List.map_cons, List.sum_cons]

omit [DecidableEq G] in
/-- Projecting the monomial exponent `genericWordEntryDeg gbar w.toList a` along
`genericVarToFreeVar` recovers the multidegree `FreeMonoid.wordMultidegree w` of the word $w$. -/
theorem mapDomain_genericWordEntryDeg (gbar : Fin n → G) (w : FreeMonoid (X × G)) (a : Fin n) :
    Finsupp.mapDomain genericVarToFreeVar (genericWordEntryDeg gbar w.toList a) =
      FreeMonoid.wordMultidegree w := by
  classical
  rw [← FreeMonoid.ofList_toList w, wordMultidegree_ofList, FreeMonoid.toList_ofList,
    genericWordEntryDeg_def]
  let φ : (GenericVar G X n →₀ ℕ) →+ ((X × G) →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom genericVarToFreeVar
  change φ (∑ r : Fin w.toList.length, _) = _
  rw [map_sum]
  simp only [φ, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  change (∑ r : Fin w.toList.length, Finsupp.single (w.toList.get r) 1) = _
  rw [← List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  change List.map ((fun x ↦ Finsupp.single x 1) ∘ w.toList.get) (List.finRange w.toList.length) = _
  rw [← List.map_map, List.map_get_finRange]

/-- Every non-zero coefficient `(evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d` has
projected multidegree `Finsupp.mapDomain genericVarToFreeVar d = FreeMonoid.wordMultidegree w`.
-/
theorem mapDomain_eq_wordMultidegree_of_coeff_evalGenericMatrix_wordToPoly_ne_zero
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    (w : FreeMonoid (X × G)) (a b : Fin n) {d : GenericVar G X n →₀ ℕ}
    (hcoeff : (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d ≠ 0) :
    Finsupp.mapDomain genericVarToFreeVar d = FreeMonoid.wordMultidegree w := by
  classical
  rw [evalGenericMatrix_wordToPoly_apply hg] at hcoeff
  split_ifs at hcoeff with hcond
  · rw [genericWordEntryMonomial_def, MvPolynomial.coeff_monomial] at hcoeff
    split_ifs at hcoeff with hd
    · subst hd
      exact mapDomain_genericWordEntryDeg gbar w a
    · exact False.elim (hcoeff rfl)
  · simp at hcoeff

/-- For $f \in K\langle X \times G \rangle$, multidegree $D : (X \times G) \to_0 \mathbb{N}$,
matrix entry $(a, b)$, and exponent $d : \mathrm{GenericVar}\; G\; X\; n \to_0 \mathbb{N}$,
the coefficient of $d$ in `evalGenericMatrix K X gbar (multidegreePart f D) a b` equals the
coefficient of $d$ in `evalGenericMatrix K X gbar f a b` when
`Finsupp.mapDomain genericVarToFreeVar d = D`, and $0$ otherwise. -/
theorem coeff_evalGenericMatrix_multidegreePart [DecidableEq X]
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    (f : FreeAlgebra K (X × G)) (D : (X × G) →₀ ℕ) (a b : Fin n)
    (d : GenericVar G X n →₀ ℕ) :
    (evalGenericMatrix K X gbar (multidegreePart f D) a b).coeff d =
      if Finsupp.mapDomain genericVarToFreeVar d = D then
        (evalGenericMatrix K X gbar f a b).coeff d
      else 0 := by
  have expand : ∀ g : FreeAlgebra K (X × G),
      (equivMonoidAlgebraFreeMonoid g).coeff.support ⊆
        (equivMonoidAlgebraFreeMonoid f).coeff.support →
      (evalGenericMatrix K X gbar g a b).coeff d =
        ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
          wordCoeff g w *
            (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d := by
    intro g hsupp
    have hg_sum :
        g = ∑ w ∈ (equivMonoidAlgebraFreeMonoid g).coeff.support,
          wordCoeff g w • wordToPoly K w := by
      simpa [wordToPoly_def] using eq_sum_wordCoeff_list_prod_map_ι g
    conv_lhs => rw [hg_sum]
    rw [map_sum, Matrix.sum_apply, MvPolynomial.coeff_sum]
    simp only [map_smul, Matrix.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    refine Finset.sum_subset hsupp fun w _ hwnot ↦ ?_
    rw [wordCoeff_def]
    rw [Finsupp.notMem_support_iff.mp hwnot, zero_mul]
  have hsupp_part :
      (equivMonoidAlgebraFreeMonoid (multidegreePart f D)).coeff.support ⊆
        (equivMonoidAlgebraFreeMonoid f).coeff.support := by
    intro w hw
    rw [Finsupp.mem_support_iff, ← wordCoeff_def, wordCoeff_multidegreePart] at hw
    split_ifs at hw with hD
    · rwa [Finsupp.mem_support_iff, ← wordCoeff_def]
    · exact False.elim (hw rfl)
  rw [expand (multidegreePart f D) hsupp_part, expand f Finset.Subset.rfl]
  by_cases hD : Finsupp.mapDomain genericVarToFreeVar d = D
  · rw [ite_eq_left hD]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hcoeff :
        (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d = 0
    · rw [hcoeff, mul_zero, mul_zero]
    · have hwD : FreeMonoid.wordMultidegree w = D := by
        rw [← hD, mapDomain_eq_wordMultidegree_of_coeff_evalGenericMatrix_wordToPoly_ne_zero
          hg w a b hcoeff]
      rw [wordCoeff_multidegreePart, ite_eq_left hwD]
  · rw [ite_eq_right hD]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hcoeff :
        (evalGenericMatrix K X gbar (wordToPoly K w) a b).coeff d = 0
    · rw [hcoeff, mul_zero]
    · have hwD : FreeMonoid.wordMultidegree w ≠ D := by
        rw [← mapDomain_eq_wordMultidegree_of_coeff_evalGenericMatrix_wordToPoly_ne_zero
          hg w a b hcoeff]
        exact hD
      rw [wordCoeff_multidegreePart, ite_eq_right hwD, zero_mul]

/-- **Lemma 3.7 (`\label{felipe3}`, `main.tex:361-364`)**:
Let $f \in T_G(R)$. Then all multi-homogeneous components of $f$ are elements of $T_G(R)$. -/
theorem multidegreePart_mem_gradedTIdeal_generic
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {f : FreeAlgebra K (X × G)}
    (hf : f ∈ gradedTIdeal K X (genericMatrixGrading K X gbar))
    (D : (X × G) →₀ ℕ) :
    multidegreePart f D ∈ gradedTIdeal K X (genericMatrixGrading K X gbar) := by
  classical
  rw [mem_gradedTIdeal_genericMatrixGrading_iff hg] at hf ⊢
  apply Matrix.ext
  intro a b
  apply MvPolynomial.ext
  intro d
  rw [coeff_evalGenericMatrix_multidegreePart hg f D a b d, hf, Matrix.zero_apply]
  simp

/-- **Lemma 3.8 (`\label{felipe12}`, `main.tex:366-369`)**:
Let $f \in C_G(R)$. Then all multi-homogeneous components of $f$ are elements of $C_G(R)$. -/
theorem multidegreePart_mem_gradedCentralSpace_generic
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {f : FreeAlgebra K (X × G)}
    (hf : f ∈ gradedCentralSpace K X (genericMatrixGrading K X gbar))
    (D : (X × G) →₀ ℕ) :
    multidegreePart f D ∈ gradedCentralSpace K X (genericMatrixGrading K X gbar) := by
  classical
  rw [mem_gradedCentralSpace_generic_iff hg] at hf ⊢
  rcases hf with ⟨hf0, hscal⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [evalZeroAlgHom_eq_wordCoeff_one] at hf0 ⊢
    rw [wordCoeff_multidegreePart]
    split_ifs
    · exact hf0
    · rfl
  · intro i j hij
    apply MvPolynomial.ext
    intro d
    rw [coeff_evalGenericMatrix_multidegreePart hg f D i j d, hscal.1 i j hij]
    simp
  · intro i j
    apply MvPolynomial.ext
    intro d
    rw [coeff_evalGenericMatrix_multidegreePart hg f D i i d,
      coeff_evalGenericMatrix_multidegreePart hg f D j j d, hscal.2 i j]

/-- **Lemma 3.9 (`\label{felipe4}`, `main.tex:371-377`)**:
Let $m$ and $n$ be two monomials such that the matrices $m(A_1, \dots, A_q)$ and
$n(A_1, \dots, A_q)$ have, at some position $(a, b)$, the same non-zero entry. Then $m$ and $n$
have the same multidegree (so $m - n$ is a multi-homogeneous polynomial). -/
theorem wordMultidegree_eq_of_same_nonzero_entry
    {gbar : Fin n → G} (hg : Function.Injective gbar)
    {m m' : FreeMonoid (X × G)} {a b : Fin n}
    (heq :
      evalGenericMatrix K X gbar (wordToPoly K m) a b =
        evalGenericMatrix K X gbar (wordToPoly K m') a b)
    (hne : evalGenericMatrix K X gbar (wordToPoly K m) a b ≠ 0) :
    FreeMonoid.wordMultidegree m = FreeMonoid.wordMultidegree m' := by
  have hm :
      a ∈ tupleIndexFinset gbar (wordDegTuple m) ∧
        tupleIndexSeq gbar (wordDegTuple m) a m.toList.length = b := by
    by_contra hnot
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_right hnot] at hne
    exact hne rfl
  have hcoeff_m :
      (evalGenericMatrix K X gbar (wordToPoly K m) a b).coeff
        (genericWordEntryDeg gbar m.toList a) ≠ 0 := by
    classical
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm, genericWordEntryMonomial_def,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
    intro h10
    apply hne
    rw [evalGenericMatrix_wordToPoly_apply hg, ite_eq_left hm, genericWordEntryMonomial_def,
      h10, map_zero]
  have hcoeff_m' :
      (evalGenericMatrix K X gbar (wordToPoly K m') a b).coeff
        (genericWordEntryDeg gbar m.toList a) ≠ 0 := by
    rwa [← heq]
  have hd_m :=
    mapDomain_eq_wordMultidegree_of_coeff_evalGenericMatrix_wordToPoly_ne_zero hg m a b hcoeff_m
  have hd_m' :=
    mapDomain_eq_wordMultidegree_of_coeff_evalGenericMatrix_wordToPoly_ne_zero hg m' a b hcoeff_m'
  exact hd_m.symm.trans hd_m'

/-- **Lemma 3.10 (`\label{felipe2}`, `main.tex:382-385`)**:
Let $K$ be an infinite integral domain. Then $T_G(M_n(K)) = T_G(R)$. -/
theorem gradedTIdeal_matrix_eq_generic [IsDomain K] [Infinite K]
    {gbar : Fin n → G} (hg : Function.Injective gbar) :
    gradedTIdeal K X (elementaryGrading K K gbar) =
      gradedTIdeal K X (genericMatrixGrading K X gbar) := by
  refine le_antisymm ?_ (gradedTIdeal_generic_le_matrix hg)
  intro f hf
  rw [mem_gradedTIdeal_genericMatrixGrading_iff hg]
  apply Matrix.ext
  intro a b
  rw [Matrix.zero_apply]
  apply MvPolynomial.funext
  intro c
  rw [map_zero]
  have hval0 := (mem_gradedTIdeal_iff.mp hf) _ (isGradedValuation_evalSpecialization gbar c)
  rw [lift_evalSpecialization gbar c f] at hval0
  exact congr_fun (congr_fun hval0 a) b

/-- **Corollary 3.11 (`\label{felipe11}`, `main.tex:387-390`)**:
Let $K$ be an infinite integral domain. Then $C_G(M_n(K)) = C_G(R)$. -/
theorem gradedCentralSpace_matrix_eq_generic [IsDomain K] [Infinite K]
    {gbar : Fin n → G} (hg : Function.Injective gbar) :
    gradedCentralSpace K X (elementaryGrading K K gbar) =
      gradedCentralSpace K X (genericMatrixGrading K X gbar) := by
  ext f
  rw [mem_gradedCentralSpace_generic_iff hg, mem_gradedCentralSpace_iff,
    satisfiesGradedCentralPoly_iff]
  constructor
  · rintro ⟨hf0, hcent⟩
    refine ⟨hf0, ?_, ?_⟩
    · intro i j hij
      apply MvPolynomial.funext
      intro c
      rw [map_zero]
      have hvc := hcent _ (isGradedValuation_evalSpecialization gbar c)
      rw [mem_center_matrix_iff_isScalarDiagMatrix, lift_evalSpecialization gbar c f] at hvc
      exact hvc.1 i j hij
    · intro i j
      apply MvPolynomial.funext
      intro c
      have hvc := hcent _ (isGradedValuation_evalSpecialization gbar c)
      rw [mem_center_matrix_iff_isScalarDiagMatrix, lift_evalSpecialization gbar c f] at hvc
      exact hvc.2 i j
  · rintro ⟨hf0, hscal⟩
    refine ⟨hf0, fun v hv ↦ ?_⟩
    rw [mem_center_matrix_iff_isScalarDiagMatrix, lift_eq_map_evalGenericMatrix hg hv f]
    refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · rw [Matrix.map_apply, hscal.1 i j hij, map_zero]
    · rw [Matrix.map_apply, Matrix.map_apply, hscal.2 i j]

end MultiHomogeneityAndInfiniteDomain

end Papers.arxiv_1403_4201
