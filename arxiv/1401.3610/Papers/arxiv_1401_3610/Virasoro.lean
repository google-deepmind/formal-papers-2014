module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, "Hom Gel'fand-Dorfman
   bialgebras and Hom-Lie conformal algebras", arXiv:1401.3610 (v1),
   https://arxiv.org/abs/1401.3610, DOI: https://doi.org/10.1063/1.4870870. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1401_3610.FreeConformal

/-!
# Virasoro-Like Hom-Lie Conformal Algebras

Formalizes the characterization of Virasoro-like Hom-Lie conformal algebras (Example 4.13) from
Section 4 of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and Hom-Lie conformal algebras*
(`arXiv:1401.3610v1`).

## Main declarations

- `Papers.«arxiv-1401.3610».virasoroGen`,
  `Papers.«arxiv-1401.3610».virasoroGenBracket`,
  `Papers.«arxiv-1401.3610».virasoroAlpha`,
  `Papers.«arxiv-1401.3610».virasoroHomLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».virasoroAlpha_natDegree_eq_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 4, Ex. 4.13 (`\label{exm2}`, `\label{3+}`): `virasoroGen`, `virasoroGenBracket`,
  `virasoroAlpha`, `virasoroHomLieConformalAlgebra`, `virasoroAlpha_natDegree_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset

/-! ### Example 4.13: Virasoro-Like Hom-Lie Conformal Algebra -/

section VirasoroExample

variable {R : Type*} [CommRing R]

/-- Generator `L = ∂^0 ⊗ 1` of the rank-1 free `R[∂]`-module `Vir = FreeDiffModule R R`. -/
noncomputable def virasoroGen : FreeDiffModule R R :=
  Finsupp.single 0 1

/-- Generator `λ`-bracket `[L_λ L] = (∂ + 2λ) L` of the Virasoro conformal algebra. -/
noncomputable def virasoroGenBracket :
    R →ₗ[R] R →ₗ[R] (ℕ →₀ FreeDiffModule R R) :=
  LinearMap.mk₂ R
    (fun r s ↦
      (r * s) • ((Finsupp.single 0 (Finsupp.single 1 (1 : R)) +
        Finsupp.single 1 ((2 : R) • Finsupp.single 0 (1 : R))) : ℕ →₀ FreeDiffModule R R))
    (fun r₁ r₂ s ↦ by rw [add_mul, add_smul])
    (fun c r s ↦ by rw [smul_eq_mul, mul_assoc, smul_smul])
    (fun r s₁ s₂ ↦ by rw [mul_add, add_smul])
    (fun c r s ↦ by rw [smul_eq_mul, mul_left_comm, smul_smul])

@[simp]
theorem virasoroGenBracket_apply (r s : R) :
    virasoroGenBracket r s =
      (r * s) • ((Finsupp.single 0 (Finsupp.single 1 (1 : R)) +
        Finsupp.single 1 ((2 : R) • Finsupp.single 0 (1 : R))) : ℕ →₀ FreeDiffModule R R) :=
  rfl

/-- Endomorphism `α_f(g(∂) L) = (g * f)(∂) L` sending `L ↦ f(∂) L` on `FreeDiffModule R R`. -/
noncomputable def virasoroAlpha (f : Polynomial R) :
    FreeDiffModule R R →ₗ[R] FreeDiffModule R R :=
  Finsupp.lsum R fun k ↦
    LinearMap.toSpanSingleton R (FreeDiffModule R R)
      (f.sum fun j c ↦ Finsupp.single (k + j) c)

@[simp]
theorem virasoroAlpha_single (f : Polynomial R) (k : ℕ) (r : R) :
    virasoroAlpha f (Finsupp.single k r) = r • (f.sum fun j c ↦ Finsupp.single (k + j) c) := by
  simp [virasoroAlpha]

@[simp]
theorem virasoroAlpha_gen (f : Polynomial R) :
    virasoroAlpha f (virasoroGen (R := R)) = f.sum fun j c ↦ Finsupp.single j c := by
  simp [virasoroGen]

theorem virasoroAlpha_comm_partial (f : Polynomial R) :
    (virasoroAlpha f).comp (FreeDiffModule.partialOp (R := R)) =
      (FreeDiffModule.partialOp (R := R)).comp (virasoroAlpha f) := by
  apply Finsupp.lhom_ext'
  intro k
  apply LinearMap.ext
  intro r
  simp [FreeDiffModule.partialOp_def, Polynomial.sum_def, map_sum, Nat.add_right_comm k 1]

private lemma finset_sum_apply_at {α M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (g : ℕ → α →₀ M) (x : α) :
    (∑ r ∈ s, g r) x = ∑ r ∈ s, g r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ _ => simp

private lemma flipBiPoly_single_apply {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ) (p : ℕ →₀ M) (n m : ℕ) :
    flipBiPoly (R := R) (Finsupp.single a p) n m = if a = m then p n else 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp [flipBiPoly_def]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Finsupp.single_add, map_add, Finsupp.add_apply, hp₁, hp₂]
    split_ifs <;> simp
  | single b v =>
    simp only [flipBiPoly_single_single, Finsupp.single_apply]
    by_cases h1 : a = m <;> by_cases h2 : b = n <;> simp [h1, h2]

private lemma substLambdaAddMu_single_zero_apply {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ) (p : ℕ →₀ M) (m : ℕ) :
    substLambdaAddMu (R := R) (Finsupp.single a p) 0 m = if a ≤ m then p (m - a) else 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Finsupp.single_add, map_add, Finsupp.add_apply, hp₁, hp₂]
    split_ifs <;> simp
  | single b v =>
    simp only [substLambdaAddMu_single_single, finset_sum_apply_at, Finsupp.smul_apply,
      apply_ite (fun f : ℕ →₀ M ↦ f m), Finsupp.single_apply, Finsupp.zero_apply]
    by_cases hcond : a ≤ m ∧ b = m - a
    · rcases hcond with ⟨ham, rfl⟩
      simp only [ham, ↓reduceIte]
      rw [Finset.sum_eq_single (m - a)]
      · simp [Nat.add_sub_of_le ham]
      · intro r _ hr
        have hne : a + r ≠ m := by omega
        split_ifs <;> simp_all
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hlhs : (∑ r ∈ Finset.range (b + 1),
          (Nat.choose b r : R) •
            (if b - r = 0 then if a + r = m then v else 0 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrb : r ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases h1 : b - r = 0
        · have h2 : a + r ≠ m := by omega
          simp [h1, h2]
        · simp [h1]
      rw [hlhs]
      split_ifs with ham hb
      · exact absurd ⟨ham, hb⟩ hcond
      · rfl
      · rfl

private lemma substLambdaAddMu_single_one_apply {M : Type*} [AddCommGroup M] [Module R M]
    (a : ℕ) (p : ℕ →₀ M) (m : ℕ) :
    substLambdaAddMu (R := R) (Finsupp.single a p) 1 m =
      if a ≤ m then (Nat.choose (m + 1 - a) 1 : R) • p (m + 1 - a) else 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Finsupp.single_add, map_add, Finsupp.add_apply, hp₁, hp₂]
    split_ifs <;> simp [smul_add]
  | single b v =>
    simp only [substLambdaAddMu_single_single, finset_sum_apply_at, Finsupp.smul_apply,
      apply_ite (fun f : ℕ →₀ M ↦ f m), Finsupp.single_apply, Finsupp.zero_apply]
    by_cases hcond : a ≤ m ∧ b = m + 1 - a
    · rcases hcond with ⟨ham, rfl⟩
      have h1 : a ≤ m := ham
      simp only [h1, ↓reduceIte]
      rw [Finset.sum_eq_single (m - a)]
      · have hsub1 : m + 1 - a - (m - a) = 1 := by omega
        have hsub2 : a + (m - a) = m := by omega
        have hsym : Nat.choose (m + 1 - a) (m - a) = Nat.choose (m + 1 - a) 1 := by
          rw [← Nat.choose_symm (by omega : m - a ≤ m + 1 - a), hsub1]
        simp [hsub1, hsub2, hsym]
      · intro r _ hr
        have hne : a + r ≠ m := by omega
        split_ifs <;> simp_all
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hlhs : (∑ r ∈ Finset.range (b + 1),
          (Nat.choose b r : R) •
            (if b - r = 1 then if a + r = m then v else 0 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrb : r ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases h1 : b - r = 1
        · have h2 : a + r ≠ m := by omega
          simp [h1, h2]
        · simp [h1]
      rw [hlhs]
      split_ifs with ham hb
      · exact absurd ⟨ham, hb⟩ hcond
      · simp
      · simp

/-- **Example 4.13 (`\label{exm2}`, forward direction)**: For any scalar `b : R`, `Vir = R[∂] L`
with `[L_λ L] = (∂ + 2λ) L` and `α(L) = b L` forms a Virasoro-like Hom-Lie conformal algebra. -/
noncomputable def virasoroHomLieConformalAlgebra (b : R) :
    HomLieConformalAlgebra R (FreeDiffModule R R) :=
  FreeDiffModule.homLieConformalAlgebraOfGenerators
    virasoroGenBracket
    (b • LinearMap.id)
    (fun r s ↦ by
      simp only [virasoroGenBracket_apply, map_add,
        negLambdaSubPartial_single, pow_zero, pow_one, one_apply_eq_self,
        neg_smul, one_smul, lambdaAddPartial_apply, mulLambda_single,
        mapCoeff_single, FreeDiffModule.partialOp_single, Finsupp.smul_single,
        smul_add]
      rw [mul_comm s r]
      ext j i
      simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs <;>
        simp only [Finsupp.single_apply, Finsupp.zero_apply] <;>
        (try split_ifs) <;>
        ring)
    (fun r s t ↦ by
      simp only [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def,
        virasoroGenBracket_apply, FreeDiffModule.extendAlpha_single, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, map_add, map_neg, mapCoeff_single,
        FreeDiffModule.extendBracket_single_single, pow_zero, pow_one, one_apply_eq_self,
        one_smul, neg_smul, lambdaAddPartial_apply, mulLambda_single,
        FreeDiffModule.partialOp_single, LinearMap.flip_apply,
        Finsupp.single_add, Finsupp.single_neg,
        substLambdaAddMu_single_single, flipBiPoly_single_single,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
        add_zero, zero_add, Finsupp.smul_single, smul_add]
      ext j i v
      simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, Finsupp.single_apply]
      split_ifs <;>
        simp only [Finsupp.single_apply, Finsupp.zero_apply] <;>
        (try split_ifs) <;>
        (try simp only [Finsupp.single_apply, Finsupp.zero_apply]) <;>
        (try split_ifs) <;>
        ring)

private lemma virasoro_gen_bracket_eq :
    FreeDiffModule.extendBracket (R := R) virasoroGenBracket
        (virasoroGen (R := R)) (virasoroGen (R := R)) =
      Finsupp.single 0 (Finsupp.single 1 (1 : R)) +
        Finsupp.single 1 ((2 : R) • Finsupp.single 0 (1 : R)) := by
  rw [virasoroGen, FreeDiffModule.extendBracket_zero_zero, virasoroGenBracket_apply, mul_one,
    one_smul]

private lemma virasoro_left_single_gen (k : ℕ) (c : R) :
    FreeDiffModule.extendBracket (R := R) virasoroGenBracket
        (Finsupp.single k c) (virasoroGen (R := R)) =
      ((-1 : R) ^ k) • (Finsupp.single k (Finsupp.single 1 c) +
        Finsupp.single (k + 1) (Finsupp.single 0 ((2 : R) * c))) := by
  rw [virasoroGen, FreeDiffModule.extendBracket_single_single, virasoroGenBracket_apply]
  simp [pow_zero, one_apply_eq_self, mulLambda_pow_single, zero_add, Finsupp.smul_single,
    mul_comm c 2, Nat.add_comm 1 k]

private lemma virasoro_right_single_gen (k : ℕ) (c : R) :
    FreeDiffModule.extendBracket (R := R) virasoroGenBracket
        (virasoroGen (R := R)) (Finsupp.single k c) =
      ((lambdaAddPartial (FreeDiffModule.partialOp (R := R))) ^ k)
        (Finsupp.single 0 (Finsupp.single 1 c) +
          Finsupp.single 1 (Finsupp.single 0 ((2 : R) * c))) := by
  rw [virasoroGen, FreeDiffModule.extendBracket_single_single, virasoroGenBracket_apply]
  simp [pow_zero, one_apply_eq_self, Finsupp.smul_single, mul_comm c 2]

private lemma lambdaAddPartial_virasoro_pow_apply (k m : ℕ) (c : R) :
    ((((lambdaAddPartial (FreeDiffModule.partialOp (R := R))) ^ k)
      (Finsupp.single 0 (Finsupp.single 1 c) +
        Finsupp.single 1 (Finsupp.single 0 ((2 : R) * c)))) m) 1 =
    if m = k then ((2 * k + 1 : ℕ) : R) * c else 0 := by
  have hcomm : Commute (mulLambda (R := R) (M := FreeDiffModule R R))
      (mapCoeff (FreeDiffModule.partialOp (R := R))) :=
    mulLambda_comm_mapCoeff (FreeDiffModule.partialOp (R := R))
  have hbin : ((lambdaAddPartial (FreeDiffModule.partialOp (R := R))) ^ k)
      (Finsupp.single 0 (Finsupp.single 1 c) +
        Finsupp.single 1 (Finsupp.single 0 ((2 : R) * c))) =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : R) •
          (Finsupp.single r (Finsupp.single (1 + (k - r)) c) +
            Finsupp.single (r + 1) (Finsupp.single (k - r) ((2 : R) * c))) := by
    rw [lambdaAddPartial_def, hcomm.add_pow, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_one (Nat.choose k r : Module.End R (ℕ →₀ FreeDiffModule R R)), ← nsmul_eq_mul,
      mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, map_nsmul,
      ← Nat.cast_smul_eq_nsmul R, mul_apply_eq_comp, map_add, mapCoeff_pow_single,
      mapCoeff_pow_single, map_add, mulLambda_pow_single, mulLambda_pow_single, zero_add,
      FreeDiffModule.partialOp_def, mulLambda_pow_single, mulLambda_pow_single, zero_add,
      Nat.add_comm 1 (k - r), Nat.add_comm 1 r]
  rw [hbin, finset_sum_apply_at, finset_sum_apply_at]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte]
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hz : ∑ r ∈ Finset.range m,
          (((Nat.choose (m + 1) r : R) •
            (Finsupp.single r (Finsupp.single (1 + (m + 1 - r)) c) +
              Finsupp.single (r + 1) (Finsupp.single (m + 1 - r) ((2 : R) * c)))) (m + 1)) 1 =
          0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrm : r < m := Finset.mem_range.mp hr
        simp [show r ≠ m + 1 by omega, show r ≠ m by omega]
      have hchoose : (Nat.choose (m + 1) m : R) = ((m + 1 : ℕ) : R) := by
        rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
      rw [hz, zero_add]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Finsupp.single_apply, Finsupp.zero_apply, smul_eq_mul, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_self, Nat.add_zero, ↓reduceIte, show m + 2 ≠ m + 1 by omega,
        show m ≠ m + 1 by omega, show m + 1 - m = 1 by omega, hchoose]
      push_cast
      ring
  · simp only [hmk, ↓reduceIte, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : r ≠ m ∨ (1 : ℕ) ≠ 1 + (k - r) := by omega
    have h2 : r + 1 ≠ m ∨ (1 : ℕ) ≠ k - r := by omega
    rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> split_ifs <;> simp_all

/-- **Example 4.13 (`\label{exm2}`, `\label{3+}`, converse)**: Over a characteristic-zero integral
domain `R`, if `(Vir, [·_λ·], α_f)` with `α_f(L) = f(∂) L` satisfies the Hom-Lie conformal algebra
axioms, then `f` has degree `0` (i.e., `f(∂) = b` is constant). -/
theorem virasoroAlpha_natDegree_eq_zero [IsDomain R] [CharZero R] (f : Polynomial R)
    (hjac : homJacobiTerm1 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
          (virasoroAlpha f) virasoroGen virasoroGen virasoroGen =
        homJacobiTerm2 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
            (virasoroAlpha f) virasoroGen virasoroGen virasoroGen +
          homJacobiTerm3 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
            (virasoroAlpha f) virasoroGen virasoroGen virasoroGen) :
    f.natDegree = 0 := by
  by_contra hdeg
  have hpos : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hf0; simp [hf0] at hdeg)
  let d := f.natDegree
  by_cases hd1 : d = 1
  · have hcoeff := congrArg (fun Q : ℕ →₀ (ℕ →₀ FreeDiffModule R R) ↦ (Q 0 2) 1) hjac
    have hterm1 : (homJacobiTerm1 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
        (virasoroAlpha f) virasoroGen virasoroGen virasoroGen 0 2) 1 = -(3 : R) * f.coeff 1 := by
      rw [homJacobiTerm1_def, virasoro_gen_bracket_eq, Finsupp.smul_single, map_add,
        mapCoeff_single, mapCoeff_single]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, one_ne_zero, ↓reduceIte,
        smul_eq_mul, add_zero]
      rw [virasoroAlpha_gen, Polynomial.sum_def, map_sum, LinearMap.sum_apply,
        finset_sum_apply_at, finset_sum_apply_at]
      rw [Finset.sum_eq_single 1]
      · rw [← FreeDiffModule.partialOp_single 0 1, FreeDiffModule.extendBracket_partial_right,
          ← virasoroGen, virasoro_left_single_gen]
        simp [lambdaAddPartial_apply, mulLambda_single, mapCoeff_single,
          FreeDiffModule.partialOp_single]
        ring
      · intro k hk hk1
        have hkle : k ≤ 1 := by rw [← hd1]; exact Polynomial.le_natDegree_of_mem_supp k hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [← FreeDiffModule.partialOp_single 0 1, FreeDiffModule.extendBracket_partial_right,
          ← virasoroGen, virasoro_left_single_gen]
        simp [lambdaAddPartial_apply, mulLambda_single, mapCoeff_single,
          FreeDiffModule.partialOp_single]
      · intro h1_not
        have : f.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1_not
        simp [this]
    have hterm3 : (homJacobiTerm3 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
        (virasoroAlpha f) virasoroGen virasoroGen virasoroGen 0 2) 1 = 0 := by
      rw [homJacobiTerm3_def, virasoro_gen_bracket_eq, Finsupp.smul_single, map_add,
        mapCoeff_single, mapCoeff_single, map_add, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_add, Pi.add_apply, flipBiPoly_single_apply, flipBiPoly_single_apply]
      simp
    have hterm2 : (homJacobiTerm2 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
        (virasoroAlpha f) virasoroGen virasoroGen virasoroGen 0 2) 1 = (3 : R) * f.coeff 1 := by
      rw [homJacobiTerm2_def, virasoro_gen_bracket_eq, Finsupp.smul_single, map_add,
        mapCoeff_single, mapCoeff_single, LinearMap.flip_apply, LinearMap.flip_apply, map_add,
        Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
        substLambdaAddMu_single_zero_apply, substLambdaAddMu_single_zero_apply]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show (1 : ℕ) ≤ 2 by omega,
        show (2 : ℕ) - 1 = 1 by omega]
      rw [virasoroAlpha_gen, Polynomial.sum_def, map_sum, map_sum,
        Finsupp.coe_add, Pi.add_apply,
        finset_sum_apply_at, finset_sum_apply_at, finset_sum_apply_at, finset_sum_apply_at]
      have ha : ∑ k ∈ f.support,
          (((FreeDiffModule.extendBracket (R := R) virasoroGenBracket) (Finsupp.single 1 1)
            (Finsupp.single k (f.coeff k))) 2) 1 = -(3 : R) * f.coeff 1 := by
        rw [Finset.sum_eq_single 1]
        · rw [← FreeDiffModule.partialOp_single 0 1, FreeDiffModule.extendBracket_partial_left,
            ← virasoroGen, virasoro_right_single_gen]
          simp only [Finsupp.coe_neg, Pi.neg_apply, mulLambda_apply_succ,
            lambdaAddPartial_virasoro_pow_apply, ↓reduceIte]
          push_cast
          ring
        · intro k hk hk1
          have hkle : k ≤ 1 := by rw [← hd1]; exact Polynomial.le_natDegree_of_mem_supp k hk
          rw [← FreeDiffModule.partialOp_single 0 1, FreeDiffModule.extendBracket_partial_left,
            ← virasoroGen, virasoro_right_single_gen]
          simp only [Finsupp.coe_neg, Pi.neg_apply, mulLambda_apply_succ,
            lambdaAddPartial_virasoro_pow_apply, show (1 : ℕ) ≠ k by omega, ↓reduceIte, neg_zero]
        · intro h1_not
          have : f.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1_not
          simp [this]
      have hb : ∑ k ∈ f.support,
          (((FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
            (Finsupp.single 0 ((2 : R) • 1)) (Finsupp.single k (f.coeff k))) 1) 1 =
          (6 : R) * f.coeff 1 := by
        rw [Finset.sum_eq_single 1]
        · have hsmul : Finsupp.single 0 ((2 : R) • (1 : R)) = (2 : R) • virasoroGen := by
            simp [virasoroGen, Finsupp.smul_single]
          rw [hsmul, map_smul, LinearMap.smul_apply, virasoro_right_single_gen]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            lambdaAddPartial_virasoro_pow_apply, ↓reduceIte]
          push_cast
          ring
        · intro k hk hk1
          have hkle : k ≤ 1 := by rw [← hd1]; exact Polynomial.le_natDegree_of_mem_supp k hk
          have hk0 : k = 0 := by omega
          subst hk0
          have hsmul : Finsupp.single 0 ((2 : R) • (1 : R)) = (2 : R) • virasoroGen := by
            simp [virasoroGen, Finsupp.smul_single]
          rw [hsmul, map_smul, LinearMap.smul_apply, virasoro_right_single_gen]
          simp
        · intro h1_not
          have : f.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1_not
          simp [this]
      rw [ha, hb]
      ring
    simp only [Finsupp.add_apply] at hcoeff
    rw [hterm1, hterm2, hterm3, add_zero] at hcoeff
    have h6 : (6 : R) * f.coeff 1 = 0 := by
      calc
        (6 : R) * f.coeff 1 = (3 : R) * f.coeff 1 - -(3 : R) * f.coeff 1 := by ring
        _ = 0 := by rw [hcoeff, sub_self]
    have h6ne : (6 : R) ≠ 0 := by norm_num
    have hc1 : f.coeff 1 = 0 := (mul_eq_zero.mp h6).resolve_left h6ne
    have hlc1 : f.coeff d = 0 := hd1 ▸ hc1
    exact hlc hlc1
  · have hd2 : 2 ≤ d := by omega
    have hcoeff := congrArg (fun Q : ℕ →₀ (ℕ →₀ FreeDiffModule R R) ↦ (Q 1 d) 1) hjac
    have hterm1 : (homJacobiTerm1 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
        (virasoroAlpha f) virasoroGen virasoroGen virasoroGen 1 d) 1 =
        (2 : R) * ((-1 : R) ^ d) * f.coeff d := by
      rw [homJacobiTerm1_def, virasoro_gen_bracket_eq, Finsupp.smul_single, map_add,
        mapCoeff_single, mapCoeff_single]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
        (one_ne_zero (α := ℕ)).symm, ↓reduceIte, smul_eq_mul, zero_add]
      rw [virasoroAlpha_gen, Polynomial.sum_def, map_sum, LinearMap.sum_apply,
        finset_sum_apply_at, finset_sum_apply_at]
      rw [Finset.sum_eq_single d]
      · have hsmul : Finsupp.single 0 ((2 : R) * 1) = (2 : R) • virasoroGen := by
          simp [virasoroGen, Finsupp.smul_single]
        rw [hsmul, map_smul, virasoro_left_single_gen]
        simp
        ring
      · intro k _ hkd
        have hsmul : Finsupp.single 0 ((2 : R) * 1) = (2 : R) • virasoroGen := by
          simp [virasoroGen, Finsupp.smul_single]
        rw [hsmul, map_smul, virasoro_left_single_gen]
        simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs <;> simp_all
      · intro hd_not
        have : f.coeff d = 0 := Finsupp.notMem_support_iff.mp hd_not
        simp [this]
    have hterm3 : (homJacobiTerm3 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
        (virasoroAlpha f) virasoroGen virasoroGen virasoroGen 1 d) 1 = 0 := by
      rw [homJacobiTerm3_def, virasoro_gen_bracket_eq, Finsupp.smul_single, map_add,
        mapCoeff_single, mapCoeff_single, map_add, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_add, Pi.add_apply, flipBiPoly_single_apply, flipBiPoly_single_apply]
      simp [show (0 : ℕ) ≠ d by omega, show (1 : ℕ) ≠ d by omega]
    have hterm2 : (homJacobiTerm2 (FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
        (virasoroAlpha f) virasoroGen virasoroGen virasoroGen 1 d) 1 =
        (((d - 1) * (2 * d + 1) : ℕ) : R) * f.coeff d := by
      rw [homJacobiTerm2_def, virasoro_gen_bracket_eq, Finsupp.smul_single, map_add,
        mapCoeff_single, mapCoeff_single, LinearMap.flip_apply, LinearMap.flip_apply, map_add,
        Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
        substLambdaAddMu_single_one_apply, substLambdaAddMu_single_one_apply]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show (1 : ℕ) ≤ d by omega,
        Nat.choose_one_right, smul_eq_mul]
      rw [virasoroAlpha_gen, Polynomial.sum_def, map_sum, map_sum,
        Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        finset_sum_apply_at, finset_sum_apply_at, finset_sum_apply_at, finset_sum_apply_at]
      simp only [smul_eq_mul]
      have ha : ∑ k ∈ f.support,
          (((FreeDiffModule.extendBracket (R := R) virasoroGenBracket) (Finsupp.single 1 1)
            (Finsupp.single k (f.coeff k))) (d + 1)) 1 =
          -(((2 * d + 1 : ℕ) : R) * f.coeff d) := by
        rw [Finset.sum_eq_single d]
        · rw [← FreeDiffModule.partialOp_single 0 1, FreeDiffModule.extendBracket_partial_left,
            ← virasoroGen, virasoro_right_single_gen]
          simp only [Finsupp.coe_neg, Pi.neg_apply, mulLambda_apply_succ,
            lambdaAddPartial_virasoro_pow_apply, ↓reduceIte]
        · intro k hk hkd
          have hkle : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
          rw [← FreeDiffModule.partialOp_single 0 1, FreeDiffModule.extendBracket_partial_left,
            ← virasoroGen, virasoro_right_single_gen]
          simp only [Finsupp.coe_neg, Pi.neg_apply, mulLambda_apply_succ,
            lambdaAddPartial_virasoro_pow_apply, Ne.symm hkd, ↓reduceIte, neg_zero]
        · intro hd_not
          have : f.coeff d = 0 := Finsupp.notMem_support_iff.mp hd_not
          simp [this]
      have hb : ∑ k ∈ f.support,
          (((FreeDiffModule.extendBracket (R := R) virasoroGenBracket)
            (Finsupp.single 0 ((2 : R) * 1)) (Finsupp.single k (f.coeff k))) d) 1 =
          (2 : R) * ((2 * d + 1 : ℕ) : R) * f.coeff d := by
        rw [Finset.sum_eq_single d]
        · have hsmul : Finsupp.single 0 ((2 : R) * (1 : R)) = (2 : R) • virasoroGen := by
            simp [virasoroGen, Finsupp.smul_single]
          rw [hsmul, map_smul, LinearMap.smul_apply, virasoro_right_single_gen]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            lambdaAddPartial_virasoro_pow_apply, ↓reduceIte]
          ring
        · intro k hk hkd
          have hkle : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
          have hsmul : Finsupp.single 0 ((2 : R) * (1 : R)) = (2 : R) • virasoroGen := by
            simp [virasoroGen, Finsupp.smul_single]
          rw [hsmul, map_smul, LinearMap.smul_apply, virasoro_right_single_gen]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            lambdaAddPartial_virasoro_pow_apply, Ne.symm hkd, ↓reduceIte, mul_zero]
        · intro hd_not
          have : f.coeff d = 0 := Finsupp.notMem_support_iff.mp hd_not
          simp [this]
      rw [Nat.add_sub_cancel, ha, hb]
      have hd_sub : ((d - 1 : ℕ) : R) = (d : R) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      push_cast
      rw [hd_sub]
      ring
    simp only [Finsupp.add_apply] at hcoeff
    rw [hterm1, hterm2, hterm3, add_zero] at hcoeff
    have hdiff : ((2 : R) * ((-1 : R) ^ d) -
        (((d - 1) * (2 * d + 1) : ℕ) : R)) * f.coeff d = 0 := by
      calc
        ((2 : R) * ((-1 : R) ^ d) -
            (((d - 1) * (2 * d + 1) : ℕ) : R)) * f.coeff d =
          (2 : R) * ((-1 : R) ^ d) * f.coeff d -
            (((d - 1) * (2 * d + 1) : ℕ) : R) * f.coeff d := by ring
        _ = 0 := by rw [hcoeff, sub_self]
    have hfactor : (2 : R) * ((-1 : R) ^ d) -
        (((d - 1) * (2 * d + 1) : ℕ) : R) ≠ 0 := by
      have hd_sub : ((d - 1 : ℕ) : R) = (d : R) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm1 : 1 ≤ m := by omega
        have hpow1 : ((-1 : R) ^ (m + m)) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        push_cast
        rw [hd_sub, hm, hpow1]
        intro h0
        have hcast : ((2 : ℤ) * 1 -
            (((m + m : ℤ) - 1) * (2 * (m + m) + 1))) = 0 := by
          exact_mod_cast h0
        nlinarith
      · have hpow1 : ((-1 : R) ^ (2 * m + 1)) = -1 := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        push_cast
        rw [hd_sub, hm, hpow1]
        intro h0
        have hcast : ((2 : ℤ) * (-1) -
            (((2 * m + 1 : ℤ) - 1) * (2 * (2 * m + 1) + 1))) = 0 := by
          exact_mod_cast h0
        nlinarith
    exact hlc ((mul_eq_zero.mp hdiff).resolve_left hfactor)

end VirasoroExample

end Papers.arxiv_1401_3610
