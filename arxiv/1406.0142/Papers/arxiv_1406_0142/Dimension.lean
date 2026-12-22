module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_0142.TopSets
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dimension of harmonic multilinear spaces and Frankl–Graham basis (§2)

* `IsHarmonic.two_mul_totalDegree_le`: **Lemma 2.1 (part 1)**, every harmonic multilinear
  polynomial in `n` variables over `ℝ` has degree at most `n / 2`.
* `finrank_harmonicHomogeneousSubspace` and `finrank_harmonicDegLeSubspace`: **Lemma 2.1 (part 2)**,
  `dim Ĥ_{n,d} = C(n, d) - C(n, d - 1)` and `dim H_{n,d} = C(n, d)` for `2d ≤ n`.
* `linearIndependent_chiAB_topSets`, `basisFranklGraham`: **Lemma 2.3 (basis)**,
  `{χ_{φ(B),B} : B ∈ B_{n,d}}` is a basis of `Ĥ_{n,d}`.
* `linearIndependent_chiB_topSets`, `span_chiB_topSets`: `{χ_B : B ∈ B_{n,d}}` is linearly
  independent and spans `Ĥ_{n,d}`.
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_1406_0142

variable {n d : ℕ}

/-! ### Subspaces of multilinear and harmonic polynomials -/

/-- The subspace of multilinear homogeneous polynomials of degree `d` in `n` variables over `ℝ`. -/
noncomputable def multilinearHomogeneousSubspace (n d : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  carrier := {P | IsMultilinear P ∧ P.IsHomogeneous d}
  zero_mem' := ⟨isMultilinear_zero, isHomogeneous_zero _ _ d⟩
  add_mem' hP hQ := ⟨isMultilinear_add hP.1 hQ.1, hP.2.add hQ.2⟩
  smul_mem' c _ hP := ⟨isMultilinear_smul c hP.1, by rw [smul_eq_C_mul]; exact hP.2.C_mul c⟩

/-- The subspace `Ĥ_{n,d}` of harmonic multilinear homogeneous polynomials of degree `d`. -/
noncomputable def harmonicHomogeneousSubspace (n d : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  carrier := {P | IsHarmonic P ∧ P.IsHomogeneous d}
  zero_mem' := ⟨isHarmonic_zero, isHomogeneous_zero _ _ d⟩
  add_mem' hP hQ := ⟨isHarmonic_add hP.1 hQ.1, hP.2.add hQ.2⟩
  smul_mem' c _ hP := ⟨isHarmonic_smul c hP.1, by rw [smul_eq_C_mul]; exact hP.2.C_mul c⟩

/-- The subspace `H_{n,d}` of harmonic multilinear polynomials of degree at most `d`. -/
noncomputable def harmonicDegLeSubspace (n d : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  carrier := {P | IsHarmonic P ∧ P.totalDegree ≤ d}
  zero_mem' := ⟨isHarmonic_zero, by simp⟩
  add_mem' hP hQ := ⟨isHarmonic_add hP.1 hQ.1, (totalDegree_add _ _).trans (max_le hP.2 hQ.2)⟩
  smul_mem' c _ hP := ⟨isHarmonic_smul c hP.1, (totalDegree_smul_le c _).trans hP.2⟩

/-- The subspace `H_n` of all harmonic multilinear polynomials. -/
noncomputable def harmonicSubspace (n : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  carrier := {P | IsHarmonic P}
  zero_mem' := isHarmonic_zero
  add_mem' hP hQ := isHarmonic_add hP hQ
  smul_mem' c _ hP := isHarmonic_smul c hP

theorem mem_multilinearHomogeneousSubspace {P : MvPolynomial (Fin n) ℝ} :
    P ∈ multilinearHomogeneousSubspace n d ↔ IsMultilinear P ∧ P.IsHomogeneous d := Iff.rfl

theorem mem_harmonicHomogeneousSubspace {P : MvPolynomial (Fin n) ℝ} :
    P ∈ harmonicHomogeneousSubspace n d ↔ IsHarmonic P ∧ P.IsHomogeneous d := Iff.rfl

theorem mem_harmonicDegLeSubspace {P : MvPolynomial (Fin n) ℝ} :
    P ∈ harmonicDegLeSubspace n d ↔ IsHarmonic P ∧ P.totalDegree ≤ d := Iff.rfl

theorem mem_harmonicSubspace {P : MvPolynomial (Fin n) ℝ} :
    P ∈ harmonicSubspace n ↔ IsHarmonic P := Iff.rfl

/-! ### Monomial basis of `multilinearHomogeneousSubspace` -/

/-- The squarefree monomial `∏ i ∈ S, X i`. -/
noncomputable def subsetMonomial {R : Type*} [CommRing R] (S : Finset (Fin n)) :
    MvPolynomial (Fin n) R :=
  ∏ i ∈ S, X i

/-- The exponent vector `∑ i ∈ S, Finsupp.single i 1` of `subsetMonomial S`. -/
noncomputable def subsetFinsupp (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

theorem subsetFinsupp_apply (S : Finset (Fin n)) (i : Fin n) :
    subsetFinsupp S i = if i ∈ S then 1 else 0 := by
  classical
  simp [subsetFinsupp, Finsupp.single_apply]

theorem subsetMonomial_eq_monomial {R : Type*} [CommRing R] (S : Finset (Fin n)) :
    (subsetMonomial S : MvPolynomial (Fin n) R) = monomial (subsetFinsupp S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetMonomial, subsetFinsupp]
  | insert a s ha ih =>
    rw [subsetMonomial, prod_insert ha]
    change X a * subsetMonomial s = monomial (subsetFinsupp (insert a s)) 1
    rw [ih, subsetFinsupp, subsetFinsupp, sum_insert ha, X, monomial_mul_monomial, one_mul]

theorem subsetFinsupp_injective : Function.Injective (subsetFinsupp (n := n)) := by
  intro S T h
  ext i
  have := DFunLike.congr_fun h i
  simp only [subsetFinsupp_apply] at this
  split_ifs at this <;> simp_all

theorem subsetMonomial_isMultilinear (S : Finset (Fin n)) :
    IsMultilinear (subsetMonomial S : MvPolynomial (Fin n) ℝ) := by
  rw [isMultilinear_def]
  intro i
  rw [subsetMonomial_eq_monomial]
  by_cases hi : i ∈ S <;> simp [degreeOf_monomial_eq, subsetFinsupp_apply, hi]

theorem subsetMonomial_isHomogeneous (S : Finset (Fin n)) :
    (subsetMonomial S : MvPolynomial (Fin n) ℝ).IsHomogeneous #S := by
  have h := IsHomogeneous.prod S (fun i ↦ (X i : MvPolynomial (Fin n) ℝ)) (fun _ ↦ 1)
    (fun _ _ ↦ isHomogeneous_X _ _)
  simpa [subsetMonomial] using h

theorem subsetMonomial_mem (S : {S : Finset (Fin n) // #S = d}) :
    (subsetMonomial S.1 : MvPolynomial (Fin n) ℝ) ∈ multilinearHomogeneousSubspace n d := by
  rcases S with ⟨S, rfl⟩
  exact ⟨subsetMonomial_isMultilinear S, subsetMonomial_isHomogeneous S⟩

/-- If `P ∈ multilinearHomogeneousSubspace n d`, every monomial `s ∈ P.support` is `subsetFinsupp S`
for `S = s.support` with `#S = d`. -/
theorem eq_subsetFinsupp_of_mem {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ multilinearHomogeneousSubspace n d) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    s = subsetFinsupp s.support ∧ #s.support = d := by
  have hdeg : ∀ i, s i ≤ 1 := fun i ↦ by
    have := (isMultilinear_def P).mp hP.1 i
    have hle : s i ≤ degreeOf i P := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m i) hs
    omega
  have hs_eq : s = subsetFinsupp s.support := by
    ext i
    rw [subsetFinsupp_apply]
    by_cases hi : i ∈ s.support
    · have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle := hdeg i
      simp [hi]; omega
    · simp [Finsupp.notMem_support_iff.mp hi, hi]
  have hcard : #s.support = d := by
    have hsum := hP.2 (mem_support_iff.mp hs)
    rw [Finsupp.weight_apply] at hsum
    calc #s.support = ∑ _ ∈ s.support, 1 := by simp
      _ = ∑ i ∈ s.support, s i := by
          refine sum_congr rfl fun i hi ↦ ?_
          have := DFunLike.congr_fun hs_eq i
          simp only [subsetFinsupp_apply, hi, ↓reduceIte] at this
          exact this.symm
      _ = d := by simpa [Finsupp.sum] using hsum
  exact ⟨hs_eq, hcard⟩

/-- The monomial basis of `multilinearHomogeneousSubspace n d` indexed by `d`-subsets. -/
noncomputable def multilinearBasis (n d : ℕ) :
    Module.Basis {S : Finset (Fin n) // #S = d} ℝ (multilinearHomogeneousSubspace n d) :=
  Module.Basis.mk
    (v := fun S ↦ ⟨subsetMonomial S.1, subsetMonomial_mem S⟩)
    (by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h0 : (∑ S ∈ s, c S • (subsetMonomial S.1 : MvPolynomial (Fin n) ℝ)) = 0 := by
        simpa using congrArg Subtype.val hc
      have hcoeff := congrArg (fun P : MvPolynomial (Fin n) ℝ ↦ P.coeff (subsetFinsupp i.1)) h0
      simp only [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
      have hsum : (∑ S ∈ s, (c S • (subsetMonomial S.1 : MvPolynomial (Fin n) ℝ)).coeff
          (subsetFinsupp i.1)) = c i := by
        rw [Finset.sum_eq_single i]
        · simp [subsetMonomial_eq_monomial]
        · intro S _ hSi
          have hne : subsetFinsupp S.1 ≠ subsetFinsupp i.1 :=
            fun h ↦ hSi (Subtype.ext (subsetFinsupp_injective h))
          simp [subsetMonomial_eq_monomial, coeff_monomial, hne]
        · intro hi'; exact absurd hi hi'
      linarith)
    (by
      intro ⟨P, hP⟩ _
      have hP_eq : P = ∑ S : {S : Finset (Fin n) // #S = d},
          P.coeff (subsetFinsupp S.1) • subsetMonomial S.1 := by
        conv_lhs => rw [P.as_sum]
        have hsub : P.support ⊆ Finset.univ.image
            (fun S : {S : Finset (Fin n) // #S = d} ↦ subsetFinsupp S.1) := by
          intro s hs
          obtain ⟨hseq, hcard⟩ := eq_subsetFinsupp_of_mem hP hs
          rw [hseq]
          exact mem_image_of_mem _ (mem_univ (⟨s.support, hcard⟩ : {S : Finset (Fin n) // #S = d}))
        rw [Finset.sum_subset hsub (fun s _ hnot ↦ by
          simp [MvPolynomial.notMem_support_iff.mp hnot])]
        refine (Finset.sum_image (f := fun x : Fin n →₀ ℕ ↦ (monomial x) (P.coeff x))
            (g := fun S : {S : Finset (Fin n) // #S = d} ↦ subsetFinsupp S.1)
            (fun S₁ _ S₂ _ h ↦ Subtype.ext (subsetFinsupp_injective h))).trans ?_
        refine sum_congr rfl fun S _ ↦ ?_
        rw [subsetMonomial_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun S ↦ P.coeff (subsetFinsupp S.1), Subtype.ext ?_⟩
      simpa using hP_eq.symm)

theorem finrank_multilinearHomogeneousSubspace (n d : ℕ) :
    Module.finrank ℝ (multilinearHomogeneousSubspace n d) = n.choose d := by
  rw [Module.finrank_eq_card_basis (multilinearBasis n d)]
  have h : #{S : Finset (Fin n) | #S = d} = n.choose d := by
    rw [show ({S : Finset (Fin n) | #S = d} : Finset (Finset (Fin n))) =
        (univ : Finset (Fin n)).powersetCard d from by ext; simp]
    simp
  simp [Fintype.card_subtype]

/-! ### Lemma 2.1: Degree bound and dimension of `Ĥ_{n,d}` and `H_{n,d}` -/

theorem support_homogeneousComponent_subset {P : MvPolynomial (Fin n) ℝ} (k : ℕ) :
    (homogeneousComponent k P).support ⊆ P.support := by
  intro s hs
  rw [mem_support_iff, coeff_homogeneousComponent] at hs
  split_ifs at hs with h
  · exact mem_support_iff.mpr hs
  · exact absurd rfl hs

theorem homogeneousComponent_isMultilinear {P : MvPolynomial (Fin n) ℝ}
    (hP : IsMultilinear P) (k : ℕ) : IsMultilinear (homogeneousComponent k P) := by
  rw [isMultilinear_def] at hP ⊢
  intro i
  calc degreeOf i (homogeneousComponent k P)
      ≤ degreeOf i P := by
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun s hs ↦ Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m i) ?_
        exact support_homogeneousComponent_subset k hs
    _ ≤ 1 := hP i

theorem pderiv_homogeneousComponent (i : Fin n) (k : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    pderiv i (homogeneousComponent (k + 1) P) = homogeneousComponent k (pderiv i P) := by
  ext s
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
  have hwt : Finsupp.degree (s + Finsupp.single i 1) = Finsupp.degree s + 1 := by
    rw [map_add]; simp
  rw [hwt]
  split_ifs with h1 h2 h2 <;> simp_all

theorem laplacian_homogeneousComponent {P : MvPolynomial (Fin n) ℝ} (k : ℕ) :
    laplacian (homogeneousComponent k P) =
      if k = 0 then 0 else homogeneousComponent (k - 1) (laplacian P) := by
  rcases k with _ | k
  · simp [homogeneousComponent_zero, laplacian_C]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [laplacian_def, laplacian_def, map_sum]
    refine sum_congr rfl fun i _ ↦ pderiv_homogeneousComponent i k P

theorem homogeneousComponent_isHarmonic {P : MvPolynomial (Fin n) ℝ}
    (hP : IsHarmonic P) (k : ℕ) : IsHarmonic (homogeneousComponent k P) := by
  rw [isHarmonic_def] at hP ⊢
  refine ⟨homogeneousComponent_isMultilinear hP.1 k, ?_⟩
  rw [laplacian_homogeneousComponent]
  split_ifs
  · rfl
  · rw [hP.2, map_zero]

theorem pderiv_subsetMonomial (i : Fin n) (S : Finset (Fin n)) :
    pderiv i (subsetMonomial S : MvPolynomial (Fin n) ℝ) =
      if i ∈ S then subsetMonomial (S.erase i) else 0 := by
  classical
  split_ifs with hi
  · rw [subsetMonomial, ← mul_prod_erase S _ hi, Derivation.leibniz]
    have h0 : pderiv i (∏ j ∈ S.erase i, (X j : MvPolynomial (Fin n) ℝ)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      have hsub := vars_prod (s := S.erase i) (f := fun j ↦ (X j : MvPolynomial (Fin n) ℝ)) hmem
      simp only [mem_biUnion, vars_X, mem_singleton] at hsub
      obtain ⟨j, hj, rfl⟩ := hsub
      exact notMem_erase _ _ hj
    simp [h0, subsetMonomial]
  · apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have hsub := vars_prod (s := S) (f := fun j ↦ (X j : MvPolynomial (Fin n) ℝ)) hmem
    simp only [mem_biUnion, vars_X, mem_singleton] at hsub
    obtain ⟨j, hj, rfl⟩ := hsub
    exact hi hj

theorem laplacian_subsetMonomial (S : Finset (Fin n)) :
    laplacian (subsetMonomial S : MvPolynomial (Fin n) ℝ) =
      ∑ i ∈ S, subsetMonomial (S.erase i) := by
  rw [laplacian_def]
  simp only [pderiv_subsetMonomial, Finset.sum_ite_mem, Finset.univ_inter]

theorem polynomial_eval_aeval (f : Fin n → Polynomial ℝ) (P : MvPolynomial (Fin n) ℝ) (x : ℝ) :
    Polynomial.eval x (aeval f P) = eval (fun i ↦ Polynomial.eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Evaluating a multilinear polynomial `P` of pure degree `d` at `y + t • 1` is constant in `t`
when `laplacian P = 0` (proof of Lemma 2.1). -/
theorem eval_add_const_eq_of_isHarmonic {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicHomogeneousSubspace n d) (y : Fin n → ℝ) :
    eval (fun i ↦ y i + 1) P = eval y P := by
  let f : Fin n → Polynomial ℝ := fun i ↦ Polynomial.X + Polynomial.C (y i)
  let Q : Polynomial ℝ := aeval f P
  have hderiv : Polynomial.derivative Q = 0 := by
    have hchain : ∀ R : MvPolynomial (Fin n) ℝ,
        Polynomial.derivative (aeval f R) = aeval f (laplacian R) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp [laplacian_C]
      | add p q hp hq => simp [map_add, hp, hq, laplacian_add]
      | mul_X p i hp =>
        have hlap : laplacian (p * X i) = laplacian p * X i + p := by
          rw [laplacian_mul, laplacian_def]
          simp [pderiv_X, Pi.single_apply, mul_comm]
          ring
        rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one, hlap, map_add,
          map_mul, aeval_X]
    rw [hchain, ((isHarmonic_def P).mp hP.1).2, map_zero]
  have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have h0 : Q.eval 0 = eval y P := by
    rw [polynomial_eval_aeval]; simp [f]
  have h1 : Q.eval 1 = eval (fun i ↦ y i + 1) P := by
    rw [polynomial_eval_aeval]; simp [f, add_comm]
  rw [← h1, ← h0, hconst, Polynomial.eval_C, Polynomial.eval_C]

/-- **Lemma 2.1 (part 1).** Every nonzero harmonic multilinear homogeneous polynomial of degree `d`
satisfies `2 * d ≤ n`. -/
theorem IsHarmonic.two_mul_le_of_isHomogeneous {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicHomogeneousSubspace n d) (hne : P ≠ 0) : 2 * d ≤ n := by
  obtain ⟨s, hs⟩ := support_nonempty.mpr hne
  have hmult := ((isHarmonic_def P).mp hP.1).1
  obtain ⟨hseq, hcard⟩ := eq_subsetFinsupp_of_mem ⟨hmult, hP.2⟩ hs
  let S := s.support
  let y : Fin n → ℝ := fun i ↦ if i ∈ S then -1 else 0
  have heval_y : eval y P = (-1 : ℝ) ^ d * P.coeff s := by
    rw [eval_eq']
    rw [Finset.sum_eq_single s]
    · have hprod : (∏ i : Fin n, y i ^ s i) = (-1 : ℝ) ^ d := by
        rw [← Finset.prod_subset (subset_univ s.support)
          (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
        calc ∏ i ∈ s.support, y i ^ s i
            = ∏ _ ∈ s.support, (-1 : ℝ) := by
                refine prod_congr rfl fun i hi ↦ ?_
                have hsi := DFunLike.congr_fun hseq i
                simp only [subsetFinsupp_apply, hi, ↓reduceIte] at hsi
                dsimp only [y]
                simp only [S, hi, ↓reduceIte, hsi, pow_one]
          _ = (-1 : ℝ) ^ d := by simp [hcard]
      rw [hprod, mul_comm]
    · intro t ht hts
      obtain ⟨hteq, _⟩ := eq_subsetFinsupp_of_mem ⟨hmult, hP.2⟩ ht
      have hne_supp : t.support ≠ s.support := fun h ↦ hts (by rw [hteq, hseq, h])
      have hex : ∃ i ∈ t.support, i ∉ s.support := by
        by_contra hsub
        push Not at hsub
        exact hne_supp (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨i, hit, his⟩ := hex
      have hprod0 : (∏ j : Fin n, y j ^ t j) = 0 := by
        refine prod_eq_zero (mem_univ i) ?_
        have hti := DFunLike.congr_fun hteq i
        simp only [subsetFinsupp_apply, hit, ↓reduceIte] at hti
        dsimp only [y]
        simp only [S, his, ↓reduceIte, hti, pow_one]
      rw [hprod0, mul_zero]
    · intro hs'; exact absurd hs hs'
  have heval_y1 := eval_add_const_eq_of_isHarmonic hP y
  rw [heval_y] at heval_y1
  have hne0 : eval (fun i ↦ y i + 1) P ≠ 0 := by
    rw [heval_y1]
    exact mul_ne_zero (pow_ne_zero d (by norm_num)) (mem_support_iff.mp hs)
  rw [eval_eq'] at hne0
  obtain ⟨t, ht, ht0⟩ := exists_ne_zero_of_sum_ne_zero hne0
  obtain ⟨hteq, _⟩ := eq_subsetFinsupp_of_mem ⟨hmult, hP.2⟩ ht
  have hdisj : Disjoint t.support S := by
    rw [Finset.disjoint_left]
    intro i hit hiS
    apply ht0
    have hprod0 : (∏ j : Fin n, (y j + 1) ^ t j) = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      have hti := DFunLike.congr_fun hteq i
      simp only [subsetFinsupp_apply, hit, ↓reduceIte] at hti
      dsimp only [y]
      simp only [hiS, ↓reduceIte, hti, pow_one, neg_add_cancel]
    rw [hprod0, mul_zero]
  have hcard_le := card_le_univ (t.support ∪ S)
  rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcard_le
  have hS_card : #S = d := hcard
  have ht_card : #t.support = d := (eq_subsetFinsupp_of_mem ⟨hmult, hP.2⟩ ht).2
  omega

/-- **Lemma 2.1 (part 1).** Every harmonic multilinear polynomial `P` in `n` variables over `ℝ`
satisfies `2 * P.totalDegree ≤ n`. -/
theorem IsHarmonic.two_mul_totalDegree_le {P : MvPolynomial (Fin n) ℝ}
    (hP : IsHarmonic P) : 2 * P.totalDegree ≤ n := by
  by_cases h0 : P = 0
  · simp [h0]
  obtain ⟨s, hs, hdeg⟩ := Finset.exists_max_image P.support (fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e)
    (support_nonempty.mpr h0)
  have hdeg_eq : P.totalDegree = s.sum fun _ e ↦ e := by
    rw [MvPolynomial.totalDegree]
    exact le_antisymm (Finset.sup_le fun t ht ↦ hdeg t ht)
      (Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e) hs)
  have hcomp : homogeneousComponent P.totalDegree P ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) ℝ ↦ Q.coeff s) h
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hwt : Finsupp.degree s = P.totalDegree := by
      rw [hdeg_eq]; rfl
    simp only [hwt, ↓reduceIte] at hcoeff
    exact mem_support_iff.mp hs hcoeff
  have hmem : homogeneousComponent P.totalDegree P ∈ harmonicHomogeneousSubspace n P.totalDegree :=
    ⟨homogeneousComponent_isHarmonic hP _, homogeneousComponent_isHomogeneous _ _⟩
  exact IsHarmonic.two_mul_le_of_isHomogeneous hmem hcomp

/-! ### Lemma 2.1 (part 2): Dimensions of `Ĥ_{n,d}` and `H_{n,d}` -/

/-- The Laplacian as a linear map `MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ`. -/
noncomputable def laplacianLM (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := laplacian
  map_add' := laplacian_add
  map_smul' c P := by
    simp only [RingHom.id_apply, laplacian_def, smul_eq_C_mul, Derivation.leibniz, pderiv_C,
      smul_eq_mul, mul_zero, add_zero, ← Finset.mul_sum]

theorem degreeOf_pderiv_le (i j : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    degreeOf i (pderiv j P) ≤ degreeOf i P := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hs
  have hne : s + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    simp [h0] at hs
  have hle := Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m i) hne
  calc s i ≤ s i + (Finsupp.single j 1 : Fin n →₀ ℕ) i := Nat.le_add_right _ _
    _ = (s + Finsupp.single j 1 : Fin n →₀ ℕ) i := by simp
    _ ≤ P.support.sup fun m ↦ m i := hle

theorem isHomogeneous_pderiv (j : Fin n) {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous (d + 1)) : (pderiv j P).IsHomogeneous d := by
  intro s hs
  have hne : s + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [coeff_pderiv] at hs
    simp [h0] at hs
  have hwt := hP (mem_support_iff.mp hne)
  have hadd : (s + Finsupp.single j 1).weight 1 = s.weight 1 + 1 := by
    rw [map_add]; simp [Finsupp.weight_apply]
  omega

theorem laplacian_mapsTo_multilinear (n d : ℕ) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ multilinearHomogeneousSubspace n (d + 1)) :
    laplacian P ∈ multilinearHomogeneousSubspace n d := by
  refine ⟨?_, ?_⟩
  · rw [isMultilinear_def]
    intro i
    rw [laplacian_def]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    calc degreeOf i (pderiv j P) ≤ degreeOf i P := degreeOf_pderiv_le i j P
      _ ≤ 1 := (isMultilinear_def P).mp hP.1 i
  · rw [laplacian_def]
    refine IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_pderiv j hP.2

/-- Restriction of `laplacianLM` from `multilinearHomogeneousSubspace n (d + 1)` to
`multilinearHomogeneousSubspace n d`. -/
noncomputable def laplacianStepLM (n d : ℕ) :
    multilinearHomogeneousSubspace n (d + 1) →ₗ[ℝ] multilinearHomogeneousSubspace n d where
  toFun P := ⟨laplacian P.1, laplacian_mapsTo_multilinear n d P.2⟩
  map_add' P Q := Subtype.ext (laplacian_add P.1 Q.1)
  map_smul' c P := Subtype.ext ((laplacianLM n).map_smul c P.1)

theorem laplacian_sum_powerset (S : Finset (Fin n)) (a b : ℕ) :
    laplacian (∑ A ∈ S.powersetCard a, ∑ B ∈ Sᶜ.powersetCard b,
        (subsetMonomial (A ∪ B) : MvPolynomial (Fin n) ℝ)) =
      (if a = 0 then 0 else ((#S - (a - 1) : ℕ) : ℝ) •
        ∑ A' ∈ S.powersetCard (a - 1), ∑ B ∈ Sᶜ.powersetCard b,
          (subsetMonomial (A' ∪ B) : MvPolynomial (Fin n) ℝ)) +
      (if b = 0 then 0 else ((#Sᶜ - (b - 1) : ℕ) : ℝ) •
        ∑ A ∈ S.powersetCard a, ∑ B' ∈ Sᶜ.powersetCard (b - 1),
          (subsetMonomial (A ∪ B') : MvPolynomial (Fin n) ℝ)) := by
  rw [laplacian_sum]
  simp_rw [laplacian_sum, laplacian_subsetMonomial]
  have hsplit : ∀ A ∈ S.powersetCard a, ∀ B ∈ Sᶜ.powersetCard b,
      (∑ i ∈ A ∪ B, (subsetMonomial ((A ∪ B).erase i) : MvPolynomial (Fin n) ℝ)) =
      (∑ i ∈ A, subsetMonomial ((A.erase i) ∪ B)) +
      (∑ i ∈ B, subsetMonomial (A ∪ (B.erase i))) := by
    intro A hA B hB
    have hAS := (mem_powersetCard.mp hA).1
    have hBS := (mem_powersetCard.mp hB).1
    have hdisj : Disjoint A B := disjoint_compl_right.mono hAS hBS
    rw [sum_union hdisj]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      congr 1; ext x; simp only [mem_erase, mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, h⟩) Or.inr,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩)
          (fun h ↦ ⟨fun heq ↦ Finset.disjoint_left.mp hdisj (heq ▸ hi) h, Or.inr h⟩)⟩
    · refine sum_congr rfl fun i hi ↦ ?_
      congr 1; ext x; simp only [mem_erase, mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr ⟨h1, h⟩),
        fun h ↦ h.elim (fun h ↦ ⟨fun heq ↦ Finset.disjoint_right.mp hdisj (heq ▸ hi) h, Or.inl h⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
  have h0 : (∑ A ∈ S.powersetCard a, ∑ B ∈ Sᶜ.powersetCard b,
      ∑ i ∈ A ∪ B, (subsetMonomial ((A ∪ B).erase i) : MvPolynomial (Fin n) ℝ)) =
      ∑ A ∈ S.powersetCard a, ∑ B ∈ Sᶜ.powersetCard b,
        ((∑ i ∈ A, (subsetMonomial ((A.erase i) ∪ B) : MvPolynomial (Fin n) ℝ)) +
         (∑ i ∈ B, (subsetMonomial (A ∪ (B.erase i)) : MvPolynomial (Fin n) ℝ))) :=
    sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ hsplit A hA B hB
  rw [h0]
  simp_rw [sum_add_distrib]
  congr 1
  · rcases a with _ | a'
    · simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [sum_comm]
      have hcomm : (∑ x ∈ Sᶜ.powersetCard b, ∑ y ∈ S.powersetCard a',
          (subsetMonomial (y ∪ x) : MvPolynomial (Fin n) ℝ)) =
          ∑ y ∈ S.powersetCard a', ∑ x ∈ Sᶜ.powersetCard b,
            (subsetMonomial (y ∪ x) : MvPolynomial (Fin n) ℝ) := sum_comm
      rw [← hcomm, Finset.smul_sum]
      refine sum_congr rfl fun B _ ↦ ?_
      have h1 : (∑ A ∈ S.powersetCard (a' + 1),
          ∑ i ∈ A, (subsetMonomial (A.erase i ∪ B) : MvPolynomial (Fin n) ℝ)) =
          ∑ x ∈ (S.powersetCard (a' + 1)).sigma (fun A ↦ A),
            (subsetMonomial (x.1.erase x.2 ∪ B) : MvPolynomial (Fin n) ℝ) := by
        rw [sum_sigma']
      have h2 : (∑ A' ∈ S.powersetCard a',
            ((#S - a' : ℕ) : ℝ) • (subsetMonomial (A' ∪ B) : MvPolynomial (Fin n) ℝ)) =
          ∑ y ∈ (S.powersetCard a').sigma (fun A' ↦ S \ A'),
            (subsetMonomial (y.fst ∪ B) : MvPolynomial (Fin n) ℝ) := by
        rw [← sum_sigma' (S.powersetCard a') (fun A' ↦ S \ A')
          (fun A' _ ↦ (subsetMonomial (A' ∪ B) : MvPolynomial (Fin n) ℝ))]
        refine sum_congr rfl fun A' hA' ↦ ?_
        have hA'S := (mem_powersetCard.mp hA').1
        have hA'c := (mem_powersetCard.mp hA').2
        rw [sum_const, card_sdiff_of_subset hA'S, hA'c, nsmul_eq_mul, Algebra.smul_def]
        simp
      rw [Finset.smul_sum, h1, h2]
      refine sum_bij (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨A, i⟩ hx
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hx ⊢
        obtain ⟨⟨hAS, hAc⟩, hiA⟩ := hx
        exact ⟨⟨(erase_subset i A).trans hAS, by rw [card_erase_of_mem hiA, hAc]; rfl⟩,
          hAS hiA, notMem_erase i A⟩
      · rintro ⟨A₁, i₁⟩ hx₁ ⟨A₂, i₂⟩ hx₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hA, rfl⟩ := heq
        have hi₁ : i₁ ∈ A₁ := (mem_sigma.mp hx₁).2
        have hi₂ : i₁ ∈ A₂ := (mem_sigma.mp hx₂).2
        have : A₁ = A₂ := by rw [← insert_erase hi₁, hA, insert_erase hi₂]
        subst this; rfl
      · rintro ⟨A', i⟩ hy
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hy
        obtain ⟨⟨hA'S, hA'c⟩, hiS, hiA'⟩ := hy
        refine ⟨⟨insert i A', i⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_powersetCard]
          exact ⟨⟨insert_subset_iff.mpr ⟨hiS, hA'S⟩, by rw [card_insert_of_notMem hiA', hA'c]⟩,
            mem_insert_self i A'⟩
        · simp [erase_insert hiA']
      · intro x _; rfl
  · rcases b with _ | b'
    · simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.smul_sum]
      refine sum_congr rfl fun A _ ↦ ?_
      have h1 : (∑ B ∈ Sᶜ.powersetCard (b' + 1),
          ∑ i ∈ B, (subsetMonomial (A ∪ B.erase i) : MvPolynomial (Fin n) ℝ)) =
          ∑ x ∈ (Sᶜ.powersetCard (b' + 1)).sigma (fun B ↦ B),
            (subsetMonomial (A ∪ x.1.erase x.2) : MvPolynomial (Fin n) ℝ) := by
        rw [sum_sigma']
      have h2 : (∑ B' ∈ Sᶜ.powersetCard b',
            ((#Sᶜ - b' : ℕ) : ℝ) • (subsetMonomial (A ∪ B') : MvPolynomial (Fin n) ℝ)) =
          ∑ y ∈ (Sᶜ.powersetCard b').sigma (fun B' ↦ Sᶜ \ B'),
            (subsetMonomial (A ∪ y.fst) : MvPolynomial (Fin n) ℝ) := by
        rw [← sum_sigma' (Sᶜ.powersetCard b') (fun B' ↦ Sᶜ \ B')
          (fun B' _ ↦ (subsetMonomial (A ∪ B') : MvPolynomial (Fin n) ℝ))]
        refine sum_congr rfl fun B' hB' ↦ ?_
        have hB'S := (mem_powersetCard.mp hB').1
        have hB'c := (mem_powersetCard.mp hB').2
        rw [sum_const, card_sdiff_of_subset hB'S, hB'c, nsmul_eq_mul, Algebra.smul_def]
        simp
      rw [h1, h2]
      refine sum_bij (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨B, i⟩ hx
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hx ⊢
        obtain ⟨⟨hBS, hBc⟩, hiB⟩ := hx
        exact ⟨⟨(erase_subset i B).trans hBS, by rw [card_erase_of_mem hiB, hBc]; rfl⟩,
          hBS hiB, notMem_erase i B⟩
      · rintro ⟨B₁, i₁⟩ hx₁ ⟨B₂, i₂⟩ hx₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hB, rfl⟩ := heq
        have hi₁ : i₁ ∈ B₁ := (mem_sigma.mp hx₁).2
        have hi₂ : i₁ ∈ B₂ := (mem_sigma.mp hx₂).2
        have : B₁ = B₂ := by rw [← insert_erase hi₁, hB, insert_erase hi₂]
        subst this; rfl
      · rintro ⟨B', i⟩ hy
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hy
        obtain ⟨⟨hB'S, hB'c⟩, hiS, hiB'⟩ := hy
        refine ⟨⟨insert i B', i⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_powersetCard]
          exact ⟨⟨insert_subset_iff.mpr ⟨hiS, hB'S⟩, by rw [card_insert_of_notMem hiB', hB'c]⟩,
            mem_insert_self i B'⟩
        · simp [erase_insert hiB']
      · intro x _; rfl

theorem laplacianStepLM_surjective (h : 2 * (d + 1) ≤ n) :
    Function.Surjective (laplacianStepLM n d) := by
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  intro ⟨Q, hQ⟩
  have hspan : (⟨Q, hQ⟩ : multilinearHomogeneousSubspace n d) ∈
      Submodule.span ℝ (Set.range (multilinearBasis n d)) := by
    rw [(multilinearBasis n d).span_eq]; trivial
  generalize (⟨Q, hQ⟩ : multilinearHomogeneousSubspace n d) = x at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, rfl⟩ := hx
    let E : ℕ → ℕ → MvPolynomial (Fin n) ℝ := fun a b ↦
      ((((#S.1).choose a * (#S.1ᶜ).choose b : ℕ) : ℝ)⁻¹) •
        ∑ A ∈ S.1.powersetCard a, ∑ B ∈ S.1ᶜ.powersetCard b,
          (subsetMonomial (A ∪ B) : MvPolynomial (Fin n) ℝ)
    let P : MvPolynomial (Fin n) ℝ :=
      ((d + 1 : ℝ)⁻¹) • ∑ t ∈ Icc 1 (d + 1),
        ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ)) • E (d + 1 - t) t
    have hP_mem : P ∈ multilinearHomogeneousSubspace n (d + 1) := by
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht ↦ ?_)
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun A hA ↦ ?_))
      refine Submodule.sum_mem _ fun B hB ↦ ?_
      have hAS := (mem_powersetCard.mp hA).1
      have hAc := (mem_powersetCard.mp hA).2
      have hBS := (mem_powersetCard.mp hB).1
      have hBc := (mem_powersetCard.mp hB).2
      have hdisj : Disjoint A B := disjoint_compl_right.mono hAS hBS
      have ht_mem := mem_Icc.mp ht
      have hcard : #(A ∪ B) = d + 1 := by
        rw [card_union_of_disjoint hdisj, hAc, hBc]; omega
      exact ⟨subsetMonomial_isMultilinear _, hcard ▸ subsetMonomial_isHomogeneous _⟩
    refine ⟨⟨P, hP_mem⟩, Subtype.ext ?_⟩
    have hS_card : #S.1 = d := S.2
    have hSc_card : #S.1ᶜ = n - d := by rw [card_compl, Fintype.card_fin, hS_card]
    have hE_lap : ∀ t ∈ Icc 1 (d + 1),
        laplacian (E (d + 1 - t) t) =
          (if t = d + 1 then 0 else ((d + 1 - t : ℕ) : ℝ) • E (d - t) t) +
          (t : ℝ) • E (d + 1 - t) (t - 1) := by
      intro t ht
      have ht_mem := mem_Icc.mp ht
      have h1 : 0 < (#S.1).choose (d + 1 - t) := Nat.choose_pos (by omega)
      have h2 : 0 < (#S.1ᶜ).choose t := Nat.choose_pos (by omega)
      have hsmul : ∀ (c : ℝ) (Q : MvPolynomial (Fin n) ℝ),
          laplacian (c • Q) = c • laplacian Q := (laplacianLM n).map_smul
      dsimp only [E]
      rw [hsmul, laplacian_sum_powerset, smul_add]
      congr 1
      · by_cases htd : t = d + 1
        · subst htd; simp
        · have hsub : d + 1 - t ≠ 0 := by omega
          simp only [htd, hsub, ↓reduceIte, smul_smul]
          congr 1
          · have hch : (d + 1 - t) * ((#S.1).choose (d + 1 - t)) =
                (#S.1 - (d - t)) * ((#S.1).choose (d - t)) := by
              have hk : d + 1 - t = (d - t) + 1 := by omega
              rw [hk]
              have hcs := Nat.choose_succ_right_eq (#S.1) (d - t)
              linarith
            have hpos1 : ((#S.1).choose (d + 1 - t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
            have hpos2 : ((#S.1).choose (d - t) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hpos3 : ((#S.1ᶜ).choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
            have hsub_eq : d + 1 - t - 1 = d - t := by omega
            rw [hsub_eq]
            push_cast
            field_simp
            exact_mod_cast (by rw [mul_comm ((#S.1).choose (d + 1 - t))]; exact hch.symm)
          · rw [show d + 1 - t - 1 = d - t by omega]
      · have ht0 : t ≠ 0 := by omega
        simp only [ht0, ↓reduceIte, smul_smul]
        congr 1
        have hch : t * ((#S.1ᶜ).choose t) = (#S.1ᶜ - (t - 1)) * ((#S.1ᶜ).choose (t - 1)) := by
          obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
          have hcs := Nat.choose_succ_right_eq (#S.1ᶜ) t'
          rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          linarith
        have hpos1 : ((#S.1).choose (d + 1 - t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
        have hpos2 : ((#S.1ᶜ).choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
        have hpos3 : ((#S.1ᶜ).choose (t - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        push_cast
        field_simp
        exact_mod_cast (by rw [mul_comm ((#S.1ᶜ).choose t)]; exact hch.symm)
    have hE_base : E d 0 = (subsetMonomial S.1 : MvPolynomial (Fin n) ℝ) := by
      simp only [E, hS_card, Nat.choose_self, Nat.choose_zero_right, mul_one, Nat.cast_one,
        inv_one, one_smul]
      have hp1 : S.1.powersetCard d = {S.1} := by
        ext A; simp only [mem_powersetCard, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ eq_of_subset_of_card_le h1 (by omega),
          fun h1 ↦ by subst h1; exact ⟨Subset.rfl, hS_card⟩⟩
      have hp2 : S.1ᶜ.powersetCard 0 = {∅} := by simp
      simp [hp1, hp2]
    dsimp [laplacianStepLM, multilinearBasis]
    have hsmul_p : laplacian P = ((d + 1 : ℝ)⁻¹) • ∑ t ∈ Icc 1 (d + 1),
        ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ)) • laplacian (E (d + 1 - t) t) := by
      have hsmul : ∀ (c : ℝ) (Q : MvPolynomial (Fin n) ℝ),
          laplacian (c • Q) = c • laplacian Q := (laplacianLM n).map_smul
      dsimp only [P]
      rw [hsmul, laplacian_sum]
      congr 1
      refine sum_congr rfl fun t _ ↦ hsmul _ _
    rw [hsmul_p]
    let F : ℕ → MvPolynomial (Fin n) ℝ := fun t ↦
      ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ) * (t : ℝ)) • E (d + 1 - t) (t - 1)
    have hF_step : ∀ t ∈ Icc 1 d,
        ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ) * ((d + 1 - t : ℕ) : ℝ)) • E (d - t) t =
          - F (t + 1) := by
      intro t ht
      have ht_mem := mem_Icc.mp ht
      have hch : (d + 1 - t) * (d + 1).choose t = (t + 1) * (d + 1).choose (t + 1) := by
        have hcs := Nat.choose_succ_right_eq (d + 1) t
        linarith
      have hch_r : ((d + 1).choose t : ℝ) * ((d + 1 - t : ℕ) : ℝ) =
          ((d + 1).choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : (d + 1).choose t * (d + 1 - t) =
          (d + 1).choose (t + 1) * (t + 1))
      rw [Nat.cast_sub (by omega)] at hch_r
      push_cast at hch_r
      simp only [F, Nat.add_sub_cancel, ← neg_smul]
      have hsub : d + 1 - (t + 1) = d - t := by omega
      rw [hsub]
      congr 1
      rw [pow_succ (-1 : ℝ) (t + 1), Nat.cast_sub (by omega)]
      push_cast
      linear_combination -((-1 : ℝ) ^ t * hch_r)
    have hsum_lap : (∑ t ∈ Icc 1 (d + 1),
        ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ)) • laplacian (E (d + 1 - t) t)) =
        F 1 := by
      have h1 : (∑ t ∈ Icc 1 (d + 1),
          ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ)) • laplacian (E (d + 1 - t) t)) =
          (∑ t ∈ Icc 1 (d + 1), F t) -
          (∑ t ∈ Icc 1 (d + 1), if t = d + 1 then (0 : MvPolynomial (Fin n) ℝ) else F (t + 1)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun t ht ↦ ?_
        rw [hE_lap t ht, smul_add]
        split_ifs with htd
        · simp [F, smul_smul, mul_assoc]
        · have ht_mem := mem_Icc.mp ht
          have htIcc : t ∈ Icc 1 d := mem_Icc.mpr ⟨ht_mem.1, by omega⟩
          have hstep := hF_step t htIcc
          have hA : ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ)) •
              ((d + 1 - t : ℕ) : ℝ) • E (d - t) t = - F (t + 1) := by
            simpa [smul_smul, mul_assoc] using hstep
          have hB : ((-1 : ℝ) ^ (t + 1) * ((d + 1).choose t : ℝ)) •
              (t : ℝ) • E (d + 1 - t) (t - 1) = F t := by
            simp [F, smul_smul]
          rw [hA, hB]
          abel
      rw [h1]
      have h2 : (∑ t ∈ Icc 1 (d + 1),
          if t = d + 1 then (0 : MvPolynomial (Fin n) ℝ) else F (t + 1)) =
          ∑ t ∈ Icc 1 d, F (t + 1) := by
        rw [← Finset.sum_erase_add (Icc 1 (d + 1)) _ (right_mem_Icc.mpr (by omega : 1 ≤ d + 1))]
        simp only [↓reduceIte, add_zero]
        have her : (Icc 1 (d + 1)).erase (d + 1) = Icc 1 d := by
          ext t; simp only [mem_erase, mem_Icc]; omega
        rw [her]
        refine sum_congr rfl fun t ht ↦ ?_
        have hlt := (mem_Icc.mp ht).2
        simp [show t ≠ d + 1 by omega]
      rw [h2]
      have h3 : (∑ t ∈ Icc 1 (d + 1), F t) = F 1 + ∑ t ∈ Icc 1 d, F (t + 1) := by
        rw [← Finset.add_sum_erase (Icc 1 (d + 1)) F (left_mem_Icc.mpr (by omega : 1 ≤ d + 1))]
        congr 1
        have her : (Icc 1 (d + 1)).erase 1 = Icc 2 (d + 1) := by
          ext t; simp only [mem_erase, mem_Icc]; omega
        rw [her]
        refine sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
        · intro t ht; simp only [mem_Icc] at ht ⊢; omega
        · intro t₁ ht₁ t₂ ht₂ h; simp only [mem_Icc] at ht₁ ht₂; omega
        · intro t ht; refine ⟨t + 1, by simp only [mem_Icc] at ht ⊢; omega, by omega⟩
        · intro t ht; simp only [mem_Icc] at ht; congr 1; omega
      rw [h3, add_sub_cancel_right]
    rw [hsum_lap]
    have hF1 : F 1 = ((d + 1 : ℝ)) • E d 0 := by
      simp [F]
    rw [hF1, hE_base, smul_smul]
    have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hd1, one_smul, Module.Basis.mk_apply]
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨P, rfl⟩ := ih1
    obtain ⟨Q, rfl⟩ := ih2
    exact ⟨P + Q, map_add _ _ _⟩
  | smul c _ _ ih =>
    obtain ⟨P, rfl⟩ := ih
    exact ⟨c • P, map_smul _ _ _⟩

theorem ker_laplacianStepLM (n d : ℕ) :
    LinearMap.ker (laplacianStepLM n d) =
      (harmonicHomogeneousSubspace n (d + 1)).comap
        (multilinearHomogeneousSubspace n (d + 1)).subtype := by
  ext ⟨P, hP⟩
  simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.mem_comap, Submodule.coe_subtype,
    mem_harmonicHomogeneousSubspace, isHarmonic_def, laplacianStepLM]
  exact ⟨fun h ↦ ⟨⟨hP.1, h⟩, hP.2⟩, fun h ↦ h.1.2⟩

/-- **Lemma 2.1 (part 2).** For `2 * d ≤ n`,
`dim Ĥ_{n,d} = C(n, d) - C(n, d - 1)` (with `C(n, -1) = 0`). -/
theorem finrank_harmonicHomogeneousSubspace (h : 2 * d ≤ n) :
    (Module.finrank ℝ (harmonicHomogeneousSubspace n d) : ℤ) =
      n.choose d - if d = 0 then 0 else n.choose (d - 1) := by
  rcases d with _ | e
  · simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one]
    have htop : harmonicHomogeneousSubspace n 0 = multilinearHomogeneousSubspace n 0 := by
      apply le_antisymm
      · intro P hP; exact ⟨((isHarmonic_def P).mp hP.1).1, hP.2⟩
      · intro P hP
        refine ⟨(isHarmonic_def P).mpr ⟨hP.1, ?_⟩, hP.2⟩
        rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.2.totalDegree_le)]
        exact laplacian_C _
    rw [htop, finrank_multilinearHomogeneousSubspace, Nat.choose_zero_right, Nat.cast_one]
    simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have : FiniteDimensional ℝ (multilinearHomogeneousSubspace n (e + 1)) :=
      (multilinearBasis n (e + 1)).finiteDimensional_of_finite
    have : FiniteDimensional ℝ (multilinearHomogeneousSubspace n e) :=
      (multilinearBasis n e).finiteDimensional_of_finite
    have hrk := LinearMap.finrank_range_add_finrank_ker (laplacianStepLM n e)
    have hsurj : LinearMap.range (laplacianStepLM n e) = ⊤ :=
      LinearMap.range_eq_top.mpr (laplacianStepLM_surjective h)
    rw [hsurj, finrank_top, finrank_multilinearHomogeneousSubspace,
      finrank_multilinearHomogeneousSubspace] at hrk
    have hker_eq : Module.finrank ℝ (LinearMap.ker (laplacianStepLM n e)) =
        Module.finrank ℝ (harmonicHomogeneousSubspace n (e + 1)) := by
      rw [ker_laplacianStepLM]
      have hle : harmonicHomogeneousSubspace n (e + 1) ≤ multilinearHomogeneousSubspace n (e + 1) :=
        fun P hP ↦ ⟨((isHarmonic_def P).mp hP.1).1, hP.2⟩
      let e' : (harmonicHomogeneousSubspace n (e + 1)).comap
          (multilinearHomogeneousSubspace n (e + 1)).subtype ≃ₗ[ℝ]
          harmonicHomogeneousSubspace n (e + 1) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e'.finrank_eq
    omega

private theorem totalDegree_sum_le' {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sup_insert]
    exact (totalDegree_add _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

private theorem homogeneousComponent_self {P : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hP : P.IsHomogeneous k) : homogeneousComponent k P = P := by
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    have hwt := hP (Ne.symm hne)
    rw [Finsupp.weight_apply] at hwt
    exact h (by simpa [Finsupp.degree_apply, Finsupp.sum] using hwt)

private theorem homogeneousComponent_other {P : MvPolynomial (Fin n) ℝ} {j k : ℕ}
    (hP : P.IsHomogeneous j) (hjk : j ≠ k) : homogeneousComponent k P = 0 := by
  ext s
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · by_contra hne
    have hwt := hP hne
    rw [Finsupp.weight_apply] at hwt
    have hdeg : Finsupp.degree s = j := by simpa [Finsupp.degree_apply, Finsupp.sum] using hwt
    exact hjk (hdeg.symm.trans h)
  · rfl

/-- **Lemma 2.1 (part 2, `H_{n,d}`).** For `2 * d ≤ n`, `dim H_{n,d} = C(n, d)`. -/
theorem finrank_harmonicDegLeSubspace (h : 2 * d ≤ n) :
    Module.finrank ℝ (harmonicDegLeSubspace n d) = n.choose d := by
  let e : harmonicDegLeSubspace n d ≃ₗ[ℝ]
      ∀ k : Fin (d + 1), harmonicHomogeneousSubspace n k :=
    { toFun := fun P k ↦ ⟨homogeneousComponent k.1 P.1,
        homogeneousComponent_isHarmonic P.2.1 k.1, homogeneousComponent_isHomogeneous k.1 P.1⟩
      invFun := fun f ↦ ⟨∑ k : Fin (d + 1), (f k).1,
        mem_harmonicSubspace.mp (Submodule.sum_mem (harmonicSubspace n)
          fun k _ ↦ mem_harmonicSubspace.mpr (f k).2.1),
        (totalDegree_sum_le' univ (fun k ↦ (f k).1)).trans (Finset.sup_le fun k _ ↦
          ((f k).2.2.totalDegree_le).trans (Nat.lt_succ_iff.mp k.2))⟩
      left_inv := fun P ↦ by
        ext1
        dsimp
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ homogeneousComponent k P.1) (d + 1)]
        trans ∑ k ∈ range (P.1.totalDegree + 1), homogeneousComponent k P.1
        · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ P.2.2)) ?_).symm
          intro k _ hk
          rw [Finset.mem_range, not_lt] at hk
          ext s
          rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
          split_ifs with hdeg
          · by_contra hne
            have hle : s.degree ≤ P.1.totalDegree := by
              rw [totalDegree]
              exact Finset.le_sup (mem_support_iff.mpr hne)
            omega
          · rfl
        · exact MvPolynomial.sum_homogeneousComponent P.1
      right_inv := fun f ↦ by
        funext k
        apply Subtype.ext
        dsimp
        rw [map_sum, Finset.sum_eq_single k]
        · exact homogeneousComponent_self (f k).2.2
        · intro j _ hjk
          exact homogeneousComponent_other (f j).2.2 (fun h ↦ hjk (Fin.ext h))
        · intro hk; exact absurd (mem_univ k) hk
      map_add' := fun _ _ ↦ by funext k; apply Subtype.ext; simp [map_add]
      map_smul' := fun _ _ ↦ by funext k; apply Subtype.ext; simp [map_smul] }
  have : ∀ k : Fin (d + 1), FiniteDimensional ℝ (harmonicHomogeneousSubspace n k) := fun k ↦ by
    have hle : harmonicHomogeneousSubspace n k ≤ multilinearHomogeneousSubspace n k :=
      fun P hP ↦ ⟨((isHarmonic_def P).mp hP.1).1, hP.2⟩
    have : FiniteDimensional ℝ (multilinearHomogeneousSubspace n k) :=
      (multilinearBasis n k).finiteDimensional_of_finite
    exact Submodule.finiteDimensional_of_le hle
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hsum : (∑ k : Fin (d + 1), (Module.finrank ℝ (harmonicHomogeneousSubspace n k) : ℤ)) =
      n.choose d := by
    have h1 : ∀ k : Fin (d + 1),
        (Module.finrank ℝ (harmonicHomogeneousSubspace n k) : ℤ) =
          n.choose k - if (k : ℕ) = 0 then 0 else n.choose (k - 1) :=
      fun k ↦ finrank_harmonicHomogeneousSubspace (by omega)
    simp_rw [h1]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ((n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ))) (d + 1)]
    clear e this h1
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ, ih (by omega)]
      simp
  exact_mod_cast hsum

/-! ### Lemma 2.3 (linear independence & basis) and `chiB` basis of `Ĥ_{n,d}` -/

instance (n d : ℕ) (B : Fin d → Fin n) : Decidable (IsTopSet B) :=
  decidable_of_iff _ isTopSet_iff.symm

theorem chiAB_expansion {R : Type*} [CommRing R] (A B : Fin d → Fin n) :
    (chiAB A B : MvPolynomial (Fin n) R) =
      ∑ S : Finset (Fin d), (-1 : R) ^ (d - #S) •
        monomial (∑ i : Fin d, Finsupp.single (if i ∈ S then A i else B i) 1) (1 : R) := by
  rw [chiAB_def]
  have hsub : ∀ i : Fin d, (X (A i) - X (B i) : MvPolynomial (Fin n) R) =
      X (A i) + (-X (B i)) := fun i ↦ sub_eq_add_neg _ _
  simp_rw [hsub, prod_add]
  refine sum_congr rfl fun S _ ↦ ?_
  have hsc : univ \ S = Sᶜ := by ext; simp
  rw [hsc]
  have hprod : (∏ i ∈ Sᶜ, (-X (B i) : MvPolynomial (Fin n) R)) =
      (-1 : R) ^ (#Sᶜ) • ∏ i ∈ Sᶜ, (X (B i) : MvPolynomial (Fin n) R) := by
    simp [prod_neg, smul_eq_C_mul, map_pow]
  rw [hprod, mul_smul_comm, card_compl, Fintype.card_fin]
  congr 1
  have hprod2 : (∏ i ∈ S, (X (A i) : MvPolynomial (Fin n) R)) *
      (∏ i ∈ Sᶜ, (X (B i) : MvPolynomial (Fin n) R)) =
      ∏ i : Fin d, (X (if i ∈ S then A i else B i) : MvPolynomial (Fin n) R) := by
    rw [← prod_filter_mul_prod_filter_not (univ : Finset (Fin d)) (fun i ↦ i ∈ S)]
    congr 1
    · rw [filter_mem_eq_inter, univ_inter]
      exact prod_congr rfl fun i hi ↦ by simp [hi]
    · have : ({i : Fin d | i ∉ S} : Finset (Fin d)) = Sᶜ := by ext; simp
      rw [this]
      exact prod_congr rfl fun i hi ↦ by simp [mem_compl.mp hi]
  rw [hprod2]
  clear hprod hprod2 hsub
  have hmon : ∀ (f : Fin d → Fin n) (s : Finset (Fin d)),
      (∏ i ∈ s, (X (f i) : MvPolynomial (Fin n) R)) =
        monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
    intro f s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, ih, sum_insert ha, X, monomial_mul_monomial, one_mul]
  exact hmon _ univ

theorem finsupp_eq_subsetFinsupp_imp {f : Fin d → Fin n} {B : Fin d → Fin n}
    (hB : StrictMono B)
    (heq : (∑ i : Fin d, Finsupp.single (f i) 1) = subsetFinsupp (univ.image B)) :
    Function.Injective f ∧ univ.image f = univ.image B := by
  have hcount : ∀ x : Fin n, #{i : Fin d | f i = x} = if x ∈ univ.image B then 1 else 0 := by
    intro x
    have hx := DFunLike.congr_fun heq x
    rw [subsetFinsupp_apply] at hx
    have hsum_eval : ∀ s : Finset (Fin d),
        (∑ i ∈ s, Finsupp.single (f i) 1) x = #{i ∈ s | f i = x} := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply, filter_insert]
        split_ifs <;> simp [ha, add_comm]
    rw [hsum_eval univ] at hx
    exact hx
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 := hcount (f i)
    have him : f i ∈ univ.image B := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at h1
      have hpos : 0 < #{k : Fin d | f k = f i} := card_pos.mpr ⟨i, by simp⟩
      omega
    simp only [him, ↓reduceIte] at h1
    have hi_mem : i ∈ ({k : Fin d | f k = f i} : Finset (Fin d)) := by simp
    have hj_mem : j ∈ ({k : Fin d | f k = f i} : Finset (Fin d)) := by simp [hij]
    exact card_le_one.mp h1.le i hi_mem j hj_mem
  have himg : univ.image f = univ.image B := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      by_contra hnot
      have h1 := hcount (f i)
      simp only [hnot, ↓reduceIte] at h1
      have hpos : 0 < #{k : Fin d | f k = f i} := card_pos.mpr ⟨i, by simp⟩
      omega
    · rw [card_image_of_injective _ hinj, card_image_of_injective _ hB.injective]
  exact ⟨hinj, himg⟩

theorem chiAB_coeff_subsetFinsupp_self {A B : Fin d → Fin n}
    (hB : StrictMono B) (hAB : SeqDisjoint A B) :
    (chiAB A B : MvPolynomial (Fin n) ℝ).coeff (subsetFinsupp (univ.image B)) = (-1) ^ d := by
  rw [chiAB_expansion, coeff_sum]
  rw [Finset.sum_eq_single (∅ : Finset (Fin d))]
  · simp only [card_empty, tsub_zero, notMem_empty, ↓reduceIte, coeff_smul, smul_eq_mul,
      coeff_monomial]
    have heq : (∑ i : Fin d, Finsupp.single (B i) 1) = subsetFinsupp (univ.image B) := by
      rw [subsetFinsupp]
      exact (sum_image (f := fun x ↦ Finsupp.single x 1)
        (fun a _ b _ h ↦ hB.injective h)).symm
    simp [heq]
  · intro S _ hSne
    simp only [coeff_smul, smul_eq_mul, coeff_monomial]
    split_ifs with heq
    · obtain ⟨_, himg⟩ := finsupp_eq_subsetFinsupp_imp hB heq
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hSne
      have hmem : A i ∈ univ.image (fun j ↦ if j ∈ S then A j else B j) :=
        mem_image.mpr ⟨i, mem_univ i, by simp [hi]⟩
      rw [himg] at hmem
      obtain ⟨j, -, hj⟩ := mem_image.mp hmem
      exact absurd hj.symm ((seqDisjoint_iff.mp hAB) i j)
    · simp
  · intro h; exact absurd (mem_univ _) h

theorem strictMono_eq_of_image_eq {B B' : Fin d → Fin n}
    (hB : StrictMono B) (hB' : StrictMono B') (himg : univ.image B = univ.image B') :
    B = B' := by
  have hcard : #(univ.image B) = d := by
    rw [card_image_of_injective _ hB.injective, card_univ, Fintype.card_fin]
  have e1 := orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem _ (mem_univ i)) hB
  have e2 := orderEmbOfFin_unique hcard (f := B')
    (fun i ↦ himg ▸ mem_image_of_mem _ (mem_univ i)) hB'
  exact e1.trans e2.symm

theorem chiAB_coeff_subsetFinsupp_ne_zero {A B B' : Fin d → Fin n}
    (hB : StrictMono B) (hB' : StrictMono B') (hlt : SeqLT A B')
    (hne : (chiAB A B' : MvPolynomial (Fin n) ℝ).coeff (subsetFinsupp (univ.image B)) ≠ 0) :
    ∑ i : Fin d, (B i : ℕ) ≤ ∑ i : Fin d, (B' i : ℕ) ∧
      (∑ i : Fin d, (B i : ℕ) = ∑ i : Fin d, (B' i : ℕ) → B = B') := by
  rw [chiAB_expansion, coeff_sum] at hne
  obtain ⟨S, -, hS⟩ := exists_ne_zero_of_sum_ne_zero hne
  simp only [coeff_smul, smul_eq_mul, coeff_monomial] at hS
  by_cases heq : (∑ i : Fin d, Finsupp.single (if i ∈ S then A i else B' i) 1) =
      subsetFinsupp (univ.image B)
  swap
  · simp [heq] at hS
  simp only [heq, ↓reduceIte] at hS
  obtain ⟨hinj, himg⟩ := finsupp_eq_subsetFinsupp_imp hB heq
  let f : Fin d → Fin n := fun i ↦ if i ∈ S then A i else B' i
  have hsum_eq : (∑ i : Fin d, (B i : ℕ)) = ∑ i : Fin d, (f i : ℕ) := by
    calc ∑ i : Fin d, (B i : ℕ)
        = ∑ x ∈ univ.image B, (x : ℕ) :=
          (sum_image (f := fun x : Fin n ↦ (x : ℕ)) (fun a _ b _ h ↦ hB.injective h)).symm
      _ = ∑ x ∈ univ.image f, (x : ℕ) := by rw [himg]
      _ = ∑ i : Fin d, (f i : ℕ) :=
          sum_image (f := fun x : Fin n ↦ (x : ℕ)) (fun a _ b _ h ↦ hinj h)
  have hle : ∀ i : Fin d, (f i : ℕ) ≤ (B' i : ℕ) := fun i ↦ by
    dsimp [f]
    split_ifs
    · exact ((seqLT_iff.mp hlt) i).le
    · exact le_rfl
  refine ⟨hsum_eq ▸ sum_le_sum fun i _ ↦ hle i, fun hsum_eq' ↦ ?_⟩
  have hfB' : ∀ i : Fin d, (f i : ℕ) = (B' i : ℕ) := fun i ↦ by
    by_contra hne_i
    have hlt_i : (f i : ℕ) < (B' i : ℕ) := lt_of_le_of_ne (hle i) hne_i
    have hlt_sum := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, mem_univ i, hlt_i⟩
    omega
  have hS_empty : S = ∅ := by
    by_contra hSne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hSne
    have := hfB' i
    simp only [f, hi, ↓reduceIte] at this
    have := (seqLT_iff.mp hlt) i
    omega
  subst hS_empty
  have himg' : univ.image B = univ.image B' := by
    rw [← himg]
    ext x; simp
  exact strictMono_eq_of_image_eq hB hB' himg'

theorem linearIndependent_echelon (F : {B : Fin d → Fin n // IsTopSet B} → MvPolynomial (Fin n) ℝ)
    (hdiag : ∀ B : {B : Fin d → Fin n // IsTopSet B},
      (F B).coeff (subsetFinsupp (univ.image B.1)) ≠ 0)
    (hupper : ∀ B B' : {B : Fin d → Fin n // IsTopSet B},
      (F B').coeff (subsetFinsupp (univ.image B.1)) ≠ 0 →
        ∑ i : Fin d, (B.1 i : ℕ) ≤ ∑ i : Fin d, (B'.1 i : ℕ) ∧
          (∑ i : Fin d, (B.1 i : ℕ) = ∑ i : Fin d, (B'.1 i : ℕ) → B = B')) :
    LinearIndependent ℝ F := by
  rw [linearIndependent_iff']
  intro s c hc B₀ hB₀
  by_contra hc0
  let t := s.filter fun B ↦ c B ≠ 0
  have ht_ne : t.Nonempty := ⟨B₀, mem_filter.mpr ⟨hB₀, hc0⟩⟩
  obtain ⟨Bmax, hBmax, hmax⟩ := Finset.exists_max_image t
    (fun B ↦ ∑ i : Fin d, (B.1 i : ℕ)) ht_ne
  have hcoeff := congrArg (fun P : MvPolynomial (Fin n) ℝ ↦
    P.coeff (subsetFinsupp (univ.image Bmax.1))) hc
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
  have hsum : (∑ B ∈ s, (c B • F B).coeff (subsetFinsupp (univ.image Bmax.1))) =
      c Bmax * (F Bmax).coeff (subsetFinsupp (univ.image Bmax.1)) := by
    rw [Finset.sum_eq_single Bmax]
    · simp [smul_eq_mul]
    · intro B hBs hBne
      rw [coeff_smul, smul_eq_mul]
      by_cases hcB : c B = 0
      · simp [hcB]
      · have hBt : B ∈ t := mem_filter.mpr ⟨hBs, hcB⟩
        have hle1 := hmax B hBt
        by_contra hmul
        have hnz := (mul_ne_zero_iff.mp hmul).2
        obtain ⟨hle2, heq⟩ := hupper Bmax B hnz
        exact hBne (heq (le_antisymm hle2 hle1)).symm
    · intro hnot; exact absurd (mem_filter.mp hBmax).1 hnot
  rw [hsum] at hcoeff
  rcases mul_eq_zero.mp hcoeff with h1 | h2
  · exact (mem_filter.mp hBmax).2 h1
  · exact hdiag Bmax h2

/-- **Lemma 2.3 (linear independence).** For any choice `φ(B) < B`, `{χ_{φ(B),B} : B ∈ B_{n,d}}`
is linearly independent in `MvPolynomial (Fin n) ℝ`. -/
theorem linearIndependent_chiAB_topSets
    (φ : {B : Fin d → Fin n // IsTopSet B} → Fin d → Fin n)
    (hφ : ∀ B, φ B ∈ lowerSeqs B.1) :
    LinearIndependent ℝ fun B : {B : Fin d → Fin n // IsTopSet B} ↦
      (chiAB (φ B) B.1 : MvPolynomial (Fin n) ℝ) := by
  refine linearIndependent_echelon _ (fun B ↦ ?_) (fun B B' hne ↦ ?_)
  · obtain ⟨-, hAB, -⟩ := mem_lowerSeqs.mp (hφ B)
    rw [chiAB_coeff_subsetFinsupp_self (isTopSet_def.mp B.2).1 hAB]
    exact pow_ne_zero d (by norm_num)
  · obtain ⟨-, -, hlt⟩ := mem_lowerSeqs.mp (hφ B')
    obtain ⟨hle, heq⟩ := chiAB_coeff_subsetFinsupp_ne_zero
      (isTopSet_def.mp B.2).1 (isTopSet_def.mp B'.2).1 hlt hne
    exact ⟨hle, fun hsum ↦ Subtype.ext (heq hsum)⟩

/-- **Lemma 2.3 (basis).** For `2 * d ≤ n` and any choice `φ(B) < B`,
`{χ_{φ(B),B} : B ∈ B_{n,d}}` is a basis of `Ĥ_{n,d}`. -/
noncomputable def basisFranklGraham (h : 2 * d ≤ n)
    (φ : {B : Fin d → Fin n // IsTopSet B} → Fin d → Fin n)
    (hφ : ∀ B, φ B ∈ lowerSeqs B.1) :
    Module.Basis {B : Fin d → Fin n // IsTopSet B} ℝ (harmonicHomogeneousSubspace n d) := by
  have : Nonempty {B : Fin d → Fin n // IsTopSet B} := ⟨⟨stdTop h, isTopSet_stdTop h⟩⟩
  let v : {B : Fin d → Fin n // IsTopSet B} → harmonicHomogeneousSubspace n d := fun B ↦
    ⟨chiAB (φ B) B.1, by
      obtain ⟨hAi, hAB, -⟩ := mem_lowerSeqs.mp (hφ B)
      exact isHarmonic_chiAB hAi (isTopSet_def.mp B.2).1.injective hAB⟩
  have hv_indep : LinearIndependent ℝ v :=
    (linearIndependent_chiAB_topSets φ hφ).of_comp (harmonicHomogeneousSubspace n d).subtype
  have hcard : Fintype.card {B : Fin d → Fin n // IsTopSet B} =
      Module.finrank ℝ (harmonicHomogeneousSubspace n d) := by
    have h1 : (Nat.card {B : Fin d → Fin n // IsTopSet B} : ℤ) =
        Module.finrank ℝ (harmonicHomogeneousSubspace n d) := by
      rw [card_topSets h, finrank_harmonicHomogeneousSubspace h]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast h1
  exact basisOfLinearIndependentOfCardEqFinrank hv_indep hcard

/-- Linear independence of Young's basis elements `{χ_B : B ∈ B_{n,d}}`. -/
theorem linearIndependent_chiB_topSets :
    LinearIndependent ℝ fun B : {B : Fin d → Fin n // IsTopSet B} ↦
      (chiB B.1 : MvPolynomial (Fin n) ℝ) := by
  refine linearIndependent_echelon _ (fun B ↦ ?_) (fun B B' hne ↦ ?_)
  · rw [chiB_def, coeff_sum]
    have hterm : ∀ A ∈ lowerSeqs B.1,
        (chiAB A B.1 : MvPolynomial (Fin n) ℝ).coeff (subsetFinsupp (univ.image B.1)) =
          (-1) ^ d := fun A hA ↦
      chiAB_coeff_subsetFinsupp_self (isTopSet_def.mp B.2).1 (mem_lowerSeqs.mp hA).2.1
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    obtain ⟨-, A, hAi, hAB, hlt⟩ := isTopSet_def.mp B.2
    have hne_empty : (lowerSeqs B.1).Nonempty := ⟨A, mem_lowerSeqs.mpr ⟨hAi, hAB, hlt⟩⟩
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hne_empty).ne')
      (pow_ne_zero d (by norm_num))
  · rw [chiB_def, coeff_sum] at hne
    obtain ⟨A, hA, hAne⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hle, heq⟩ := chiAB_coeff_subsetFinsupp_ne_zero
      (isTopSet_def.mp B.2).1 (isTopSet_def.mp B'.2).1 (mem_lowerSeqs.mp hA).2.2 hAne
    exact ⟨hle, fun hsum ↦ Subtype.ext (heq hsum)⟩

/-- Young's basis `{χ_B : B ∈ B_{n,d}}` is a basis of `Ĥ_{n,d}` for `2 * d ≤ n`. -/
noncomputable def basisChiB (h : 2 * d ≤ n) :
    Module.Basis {B : Fin d → Fin n // IsTopSet B} ℝ (harmonicHomogeneousSubspace n d) := by
  have : Nonempty {B : Fin d → Fin n // IsTopSet B} := ⟨⟨stdTop h, isTopSet_stdTop h⟩⟩
  let v : {B : Fin d → Fin n // IsTopSet B} → harmonicHomogeneousSubspace n d := fun B ↦
    ⟨chiB B.1, isHarmonic_chiB B.2⟩
  have hv_indep : LinearIndependent ℝ v :=
    linearIndependent_chiB_topSets.of_comp (harmonicHomogeneousSubspace n d).subtype
  have hcard : Fintype.card {B : Fin d → Fin n // IsTopSet B} =
      Module.finrank ℝ (harmonicHomogeneousSubspace n d) := by
    have h1 : (Nat.card {B : Fin d → Fin n // IsTopSet B} : ℤ) =
        Module.finrank ℝ (harmonicHomogeneousSubspace n d) := by
      rw [card_topSets h, finrank_harmonicHomogeneousSubspace h]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast h1
  exact basisOfLinearIndependentOfCardEqFinrank hv_indep hcard

@[simp]
theorem basisChiB_apply (h : 2 * d ≤ n) (B : {B : Fin d → Fin n // IsTopSet B}) :
    ((basisChiB h B : harmonicHomogeneousSubspace n d) : MvPolynomial (Fin n) ℝ) = chiB B.1 := by
  simp [basisChiB]

/-- `{χ_B : B ∈ B_{n,d}}` spans `Ĥ_{n,d}` for `2 * d ≤ n`. -/
theorem span_chiB_topSets (h : 2 * d ≤ n) :
    Submodule.span ℝ (Set.range fun B : {B : Fin d → Fin n // IsTopSet B} ↦
      (chiB B.1 : MvPolynomial (Fin n) ℝ)) = harmonicHomogeneousSubspace n d := by
  have hsp := (basisChiB h).span_eq
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    exact isHarmonic_chiB B.2
  · intro P hP
    have hmem : (⟨P, hP⟩ : harmonicHomogeneousSubspace n d) ∈
        Submodule.span ℝ (Set.range (basisChiB h)) := by
      rw [hsp]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have hc' := congrArg Subtype.val hc
    simpa [basisChiB] using hc'

end Papers.arxiv_1406_0142

