module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v1, https://arxiv.org/abs/1407.3343v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Tactic

/-!
# The $q$-Boson Ore Algebra and Words over $\{U, V\}$

This module formalizes the $q$-boson commutation relation $U V - q V U = h V^s$
($s \in \mathbb{N}$), its universal Ore extension algebra $R[V][U; \sigma_q, \delta_{s,h,q}]$,
normal-form linear independence, and words over $\{U, V\}$ from Sections 2 and 3 of
Corcino, Celeste, and Gonzales (`arXiv:1407.3343v1`).

## Main declarations

- `Papers.arxiv_1407_3343.IsQBosonPair`, `Papers.arxiv_1407_3343.U_mul_V_pow`:
  the $q$-boson relation $U V = q V U + h V^s$ and the power commutation formula
  $U V^r = q^r V^r U + h [r]_q V^{r + s - 1}$.
- `Papers.arxiv_1407_3343.qDeriv`, `Papers.arxiv_1407_3343.qBosonTwist`,
  `Papers.arxiv_1407_3343.qBosonDeriv`, `Papers.arxiv_1407_3343.QBosonAlgebra`,
  `Papers.arxiv_1407_3343.qBosonU`, `Papers.arxiv_1407_3343.qBosonV`,
  `Papers.arxiv_1407_3343.isQBosonPair_qBosonAlgebra`, `Papers.arxiv_1407_3343.qBosonLift`,
  `Papers.arxiv_1407_3343.normalForm_eq_zero_iff`: universal $q$-boson Ore extension
  $R[V][U; \sigma_q, \delta_{s,h,q}]$, universal lifting property, and normal-form linear
  independence.
- `Papers.arxiv_1407_3343.WordStep`, `Papers.arxiv_1407_3343.WordStep.eval`,
  `Papers.arxiv_1407_3343.wordH`, `Papers.arxiv_1407_3343.wordVU`: words over $\{U, V\}$,
  block words $H_{\mathbf{r}, \mathbf{s}}$, and alternating words $(V U)^n$.

## Source correspondence

- `main.tex`:
  - Section 2 (lines 76--79): $q$-boson relation $U V - q V U = h V^s$ and normal-form basis.
  - Section 3 (lines 275--292): words $H_{\mathbf{r}, \mathbf{s}}$ over $\{U, V\}$.
-/

@[expose] public section

namespace Papers.arxiv_1407_3343

open scoped Polynomial

section QBosonOreAlgebra

/-- A pair `(U, V)` in an `R`-algebra `A` satisfies the $q$-boson commutation relation with
parameter `s : ℕ` and scalars `h, q : R` when `U * V = q • (V * U) + h • V ^ s`. -/
def IsQBosonPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (s : ℕ) (h q : R) (U V : A) : Prop :=
  U * V = q • (V * U) + h • V ^ s

/-- Characterization of `IsQBosonPair` by its defining commutation identity. -/
@[simp, grind =]
lemma isQBosonPair_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (s : ℕ) (h q : R) (U V : A) :
    IsQBosonPair s h q U V ↔ U * V = q • (V * U) + h • V ^ s := Iff.rfl

/-- Commuting `U` past `V ^ r` under `U * V = q • (V * U) + h • V ^ s`:
`U * V ^ r = q ^ r • (V ^ r * U) + (h * [r]_q) • V ^ (r + s - 1)`.
When `r = 0`, `[0]_q = 0`, so the second term vanishes even when `s = 0`. -/
theorem U_mul_V_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) (r : ℕ) :
    U * V ^ r = q ^ r • (V ^ r * U) + (h * QAnalogue.qInt q r) • V ^ (r + s - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simpa [IsQBosonPair] using hUV
    | succ m =>
      have hexp1 : m + 1 + s - 1 + 1 = m + 1 + 1 + s - 1 := by omega
      have hexp2 : m + 1 + s = m + 1 + 1 + s - 1 := by omega
      calc U * V ^ (m + 2)
          = (U * V ^ (m + 1)) * V := by rw [pow_succ, mul_assoc]
        _ = (q ^ (m + 1) • (V ^ (m + 1) * U) +
              (h * QAnalogue.qInt q (m + 1)) • V ^ (m + 1 + s - 1)) * V := by rw [ih]
        _ = q ^ (m + 1) • (V ^ (m + 1) * (U * V)) +
              (h * QAnalogue.qInt q (m + 1)) • V ^ (m + 1 + 1 + s - 1) := by
            rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, ← pow_succ, hexp1]
        _ = q ^ (m + 1) • (V ^ (m + 1) * (q • (V * U) + h • V ^ s)) +
              (h * QAnalogue.qInt q (m + 1)) • V ^ (m + 1 + 1 + s - 1) := by rw [hUV]
        _ = q ^ (m + 2) • (V ^ (m + 2) * U) + ((h * q ^ (m + 1)) • V ^ (m + 1 + 1 + s - 1) +
              (h * QAnalogue.qInt q (m + 1)) • V ^ (m + 1 + 1 + s - 1)) := by
            rw [mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul,
              ← mul_assoc, ← pow_succ, ← pow_succ, ← pow_add, hexp2, mul_comm (q ^ (m + 1)) h,
              add_assoc]
        _ = q ^ (m + 2) • (V ^ (m + 2) * U) +
              (h * QAnalogue.qInt q (m + 2)) • V ^ (m + 1 + 1 + s - 1) := by
            rw [← add_smul, ← mul_add, add_comm (q ^ (m + 1)), ← QAnalogue.qInt_succ]

/-- The denominator-free Jackson $q$-derivative on `R[X]`, sending `X ^ n ↦ [n]_q X ^ (n - 1)`. -/
noncomputable def qDeriv {R : Type*} [CommRing R] (q : R) : R[X] →ₗ[R] R[X] where
  toFun f := f.sum fun n a ↦ Polynomial.monomial (n - 1) (a * QAnalogue.qInt q n)
  map_add' f g := by
    rw [Polynomial.sum_add_index] <;> simp only [zero_mul, map_zero, add_mul, map_add, forall_const]
  map_smul' r f := by
    dsimp; rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · intro n; simp

/-- Explicit `Polynomial.sum` unfolding of `qDeriv`. -/
lemma qDeriv_def {R : Type*} [CommRing R] (q : R) (f : R[X]) :
    qDeriv q f = f.sum fun n a ↦ Polynomial.monomial (n - 1) (a * QAnalogue.qInt q n) := rfl

/-- Action of `qDeriv` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma qDeriv_monomial {R : Type*} [CommRing R] (q : R) (n : ℕ) (a : R) :
    qDeriv q (Polynomial.monomial n a) = Polynomial.monomial (n - 1) (a * QAnalogue.qInt q n) :=
  by rw [qDeriv_def, Polynomial.sum_monomial_index]; simp

/-- Constant polynomials have zero Jackson $q$-derivative. -/
@[simp, grind =]
lemma qDeriv_C {R : Type*} [CommRing R] (q a : R) : qDeriv q (Polynomial.C a) = 0 :=
  by rw [← Polynomial.monomial_zero_left, qDeriv_monomial, QAnalogue.qInt_zero, mul_zero, map_zero]

/-- The Jackson $q$-derivative of `1` vanishes. -/
@[simp, grind =] lemma qDeriv_one {R : Type*} [CommRing R] (q : R) : qDeriv q 1 = 0 :=
  by simpa using qDeriv_C q (1 : R)

/-- The Jackson $q$-derivative of `Polynomial.X` is `1`. -/
@[simp, grind =] lemma qDeriv_X {R : Type*} [CommRing R] (q : R) : qDeriv q Polynomial.X = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, qDeriv_monomial, QAnalogue.qInt_one_right, mul_one,
    tsub_self, Polynomial.monomial_zero_left, map_one]

/-- Action of `qDeriv` on powers `Polynomial.X ^ n`. -/
@[simp, grind =] lemma qDeriv_X_pow {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qDeriv q (Polynomial.X ^ n) = QAnalogue.qInt q n • Polynomial.X ^ (n - 1) := by
  rw [Polynomial.X_pow_eq_monomial, qDeriv_monomial, one_mul,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]

/-- The $q$-scaling algebra endomorphism `σ_q : R[X] →ₐ[R] R[X]` sending `X ↦ q • X`. -/
noncomputable def qBosonTwist (R : Type*) [CommRing R] (q : R) : R[X] →ₐ[R] R[X] :=
  Polynomial.aeval (q • Polynomial.X)

/-- Explicit unfolding of `qBosonTwist`. -/
lemma qBosonTwist_def (R : Type*) [CommRing R] (q : R) (f : R[X]) :
    qBosonTwist R q f = Polynomial.aeval (q • Polynomial.X) f := rfl

/-- Action of `qBosonTwist` on `Polynomial.X`. -/
@[simp, grind =] lemma qBosonTwist_X (R : Type*) [CommRing R] (q : R) :
    qBosonTwist R q Polynomial.X = q • Polynomial.X := by simp [qBosonTwist_def]

/-- Action of `qBosonTwist` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma qBosonTwist_monomial (R : Type*) [CommRing R] (q : R) (n : ℕ) (a : R) :
    qBosonTwist R q (Polynomial.monomial n a) = Polynomial.monomial n (a * q ^ n) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, qBosonTwist_X,
    Polynomial.smul_eq_C_mul, mul_pow, ← Polynomial.C_pow, qBosonTwist_def,
    Polynomial.aeval_C, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma nat_add_sub_one_left {m n : ℕ} (hm : m ≠ 0) : m + n - 1 = (m - 1) + n := by omega

private lemma nat_add_sub_one_right {m n : ℕ} (hn : n ≠ 0) : m + n - 1 = m + (n - 1) := by omega

/-- Twisted $q$-Leibniz rule for `qDeriv`:
`qDeriv q (f * g) = qBosonTwist R q f * qDeriv q g + qDeriv q f * g`. -/
theorem qDeriv_mul {R : Type*} [CommRing R] (q : R) (f g : R[X]) :
    qDeriv q (f * g) = qBosonTwist R q f * qDeriv q g + qDeriv q f * g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, map_add, ih₁, ih₂]; ring
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ jh₁ jh₂ => rw [mul_add, map_add, map_add, jh₁, jh₂]; ring
    | monomial n b =>
      rw [Polynomial.monomial_mul_monomial, qDeriv_monomial, qBosonTwist_monomial, qDeriv_monomial,
        qDeriv_monomial, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
      by_cases hm : m = 0
      · by_cases hn : n = 0
        · simp [hm, hn]
        · subst hm; simp [mul_assoc]
      · by_cases hn : n = 0
        · subst hn; simp [mul_right_comm]
        · rw [nat_add_sub_one_left hm, ← nat_add_sub_one_left hm, nat_add_sub_one_right hn,
            ← nat_add_sub_one_right hn, ← map_add (Polynomial.monomial (m + n - 1)),
            QAnalogue.qInt_add q m n]; congr 1; ring

/-- The skew derivation `δ_{s,h,q}(f) = h • (X ^ s * qDeriv q f)` on `R[X]` with respect to
`qBosonTwist R q`. -/
noncomputable def qBosonDeriv (R : Type*) [CommRing R] (s : ℕ) (h q : R) :
    TauCeti.SigmaDerivation (qBosonTwist R q) where
  toLinearMap :=
    { toFun := fun f ↦ h • (Polynomial.X ^ s * qDeriv q f)
      map_add' := fun f g ↦ by rw [map_add, mul_add, smul_add]
      map_smul' := fun r f ↦ by
        simp only [LinearMap.map_smul, mul_smul_comm, smul_comm h r, RingHom.id_apply] }
  leibniz' f g := by
    dsimp; rw [qDeriv_mul, mul_add, smul_add]; congr 1
    · rw [mul_smul_comm, mul_left_comm (qBosonTwist R q f)]
    · rw [← mul_assoc, smul_mul_assoc]
  map_one' := by simp

/-- Explicit unfolding of `qBosonDeriv`. -/
lemma qBosonDeriv_def (R : Type*) [CommRing R] (s : ℕ) (h q : R) (f : R[X]) :
    qBosonDeriv R s h q f = h • (Polynomial.X ^ s * qDeriv q f) := rfl

/-- Evaluation of `qBosonDeriv` on `Polynomial.X`. -/
@[simp, grind =] lemma qBosonDeriv_X (R : Type*) [CommRing R] (s : ℕ) (h q : R) :
    qBosonDeriv R s h q Polynomial.X = h • Polynomial.X ^ s :=
  by rw [qBosonDeriv_def, qDeriv_X, mul_one]

/-- The universal $q$-boson algebra over `R`, realized as the Ore extension
`R[V][U; σ_q, δ_{s,h,q}]`. -/
abbrev QBosonAlgebra (R : Type*) [CommRing R] (s : ℕ) (h q : R) : Type _ :=
  TauCeti.OreExtension (qBosonTwist R q) (qBosonDeriv R s h q)

/-- The canonical generator `U` of `QBosonAlgebra R s h q`. -/
noncomputable def qBosonU (R : Type*) [CommRing R] (s : ℕ) (h q : R) :
    QBosonAlgebra R s h q := TauCeti.OreExtension.X

/-- The canonical generator `V` of `QBosonAlgebra R s h q`. -/
noncomputable def qBosonV (R : Type*) [CommRing R] (s : ℕ) (h q : R) :
    QBosonAlgebra R s h q := TauCeti.OreExtension.C Polynomial.X

private lemma ore_C_pow {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : TauCeti.SigmaDerivation σ} (a : R) (n : ℕ) :
    TauCeti.OreExtension.C (σ := σ) (δ := δ) (a ^ n) =
      TauCeti.OreExtension.C (σ := σ) (δ := δ) a ^ n := by
  induction n <;> simp [pow_succ, TauCeti.OreExtension.C_mul, *]

/-- The generators `(qBosonU R s h q, qBosonV R s h q)` satisfy the $q$-boson commutation
relation `U * V = q • (V * U) + h • V ^ s`. -/
theorem isQBosonPair_qBosonAlgebra (R : Type*) [CommRing R] (s : ℕ) (h q : R) :
    IsQBosonPair s h q (qBosonU R s h q) (qBosonV R s h q) := by
  rw [isQBosonPair_iff, qBosonU, qBosonV, TauCeti.OreExtension.X_mul_C,
    qBosonTwist_X, qBosonDeriv_X, map_smul, map_smul, smul_mul_assoc, ore_C_pow]

/-- Universal `R`-algebra homomorphism out of `QBosonAlgebra R s h q` into any `R`-algebra `A`
equipped with a $q$-boson pair `(U, V)`. -/
noncomputable def qBosonLift {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) :
    QBosonAlgebra R s h q →ₐ[R] A :=
  TauCeti.OreExtension.liftAlgHom (Polynomial.aeval V) U (by
    intro p; induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, mul_add, add_mul, ih₁, ih₂]; abel
    | monomial n a =>
      rw [qBosonTwist_monomial, qBosonDeriv_def, qDeriv_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_smul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Algebra.smul_def, mul_smul_comm, U_mul_V_pow hUV n, smul_add, smul_smul]; congr 1
      · rw [Algebra.smul_def (a * q ^ n), map_mul, map_pow, ← Algebra.smul_def a,
          smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc]
      · cases n with
        | zero => simp
        | succ m =>
          have hexp : s + (m + 1 - 1) = m + 1 + s - 1 := by omega
          simp only [Algebra.smul_def, ← map_mul]
          rw [Algebra.commutes (a * QAnalogue.qInt q (m + 1)), ← mul_assoc (V ^ s),
            ← pow_add, hexp, ← Algebra.commutes (a * QAnalogue.qInt q (m + 1)), ← mul_assoc,
            ← mul_assoc, ← map_mul]
          congr 2; ring)

/-- Image of `qBosonU` under `qBosonLift`. -/
@[simp, grind =] lemma qBosonLift_U {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) :
    qBosonLift hUV (qBosonU R s h q) = U :=
  TauCeti.OreExtension.liftAlgHom_X (S := A) (Polynomial.aeval V) U _

/-- Image of `qBosonV` under `qBosonLift`. -/
@[simp, grind =] lemma qBosonLift_V {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) :
    qBosonLift hUV (qBosonV R s h q) = V := by
  rw [qBosonLift, qBosonV, TauCeti.OreExtension.liftAlgHom_C, Polynomial.aeval_X]

private lemma qBosonV_pow_mul_qBosonU_pow (R : Type*) [CommRing R] (s : ℕ) (h q : R) (m k : ℕ) :
    qBosonV R s h q ^ m * qBosonU R s h q ^ k =
      TauCeti.OreExtension.monomial (σ := qBosonTwist R q) (δ := qBosonDeriv R s h q)
        k (Polynomial.X ^ m) := by
  rw [qBosonV, qBosonU, ← ore_C_pow, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]

private lemma finsupp_sum_apply {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → α →₀ M) (a : α) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- Linear independence of normal-ordered monomials `V ^ (f k) * U ^ k` in
`QBosonAlgebra R s h q`. -/
theorem normalForm_eq_zero_iff {R : Type*} [CommRing R] {s : ℕ} {h q : R}
    {N : ℕ} {c : ℕ → R} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (N + 1),
      c k • (qBosonV R s h q ^ f k * qBosonU R s h q ^ k) = 0) ↔ ∀ k ≤ N, c k = 0 := by
  constructor
  · intro hsum k hk
    have hcoeff := congrArg (fun p : QBosonAlgebra R s h q ↦
      (TauCeti.OreExtension.leftCoeffLinearEquiv (R := R[X]) p) k) hsum
    simp only [map_sum, map_zero, TauCeti.OreExtension.leftCoeffLinearEquiv_apply,
      qBosonV_pow_mul_qBosonU_pow, TauCeti.OreExtension.toFinsupp_smul,
      TauCeti.OreExtension.toFinsupp_monomial, Finsupp.zero_apply] at hcoeff
    rw [finsupp_sum_apply] at hcoeff
    simp only [Finsupp.smul_single, Finsupp.single_apply] at hcoeff
    rw [Finset.sum_eq_single k (fun x _ hxk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hxk)
      (fun hk' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk')] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have hpc := congrArg (fun p : R[X] ↦ p.coeff (f k)) hcoeff
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ↓reduceIte, mul_one, Polynomial.coeff_zero] at hpc
    exact hpc
  · intro hc
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_smul]

end QBosonOreAlgebra

section WordsOverUV

/-- Elementary step in a word over `{U, V}`. -/
inductive WordStep : Type
  | U : WordStep
  | V : WordStep
  deriving DecidableEq, Repr

/-- Evaluate a word over `{U, V}` in a ring `A` by multiplying `U` and `V` from left to right. -/
def WordStep.eval {A : Type*} [Ring A] (U V : A) : List WordStep → A
  | [] => 1
  | .U :: w => U * WordStep.eval U V w
  | .V :: w => V * WordStep.eval U V w

/-- Evaluation of the empty word is `1`. -/
@[simp, grind =] lemma WordStep.eval_nil {A : Type*} [Ring A] (U V : A) :
    WordStep.eval U V [] = 1 := rfl

/-- Evaluation of `.U :: w` is `U * WordStep.eval U V w`. -/
@[simp, grind =] lemma WordStep.eval_cons_U {A : Type*} [Ring A] (U V : A) (w : List WordStep) :
    WordStep.eval U V (.U :: w) = U * WordStep.eval U V w := rfl

/-- Evaluation of `.V :: w` is `V * WordStep.eval U V w`. -/
@[simp, grind =] lemma WordStep.eval_cons_V {A : Type*} [Ring A] (U V : A) (w : List WordStep) :
    WordStep.eval U V (.V :: w) = V * WordStep.eval U V w := rfl

/-- Word evaluation is multiplicative under list concatenation. -/
@[simp, grind =]
theorem WordStep.eval_append {A : Type*} [Ring A] (U V : A) (w₁ w₂ : List WordStep) :
    WordStep.eval U V (w₁ ++ w₂) = WordStep.eval U V w₁ * WordStep.eval U V w₂ := by
  induction w₁ with
  | nil => simp
  | cons x _ ih => cases x <;> simp [ih, mul_assoc]

/-- Evaluation of `List.replicate n .U` is `U ^ n`. -/
@[simp, grind =] theorem WordStep.eval_replicate_U {A : Type*} [Ring A] (U V : A) (n : ℕ) :
    WordStep.eval U V (List.replicate n .U) = U ^ n := by
  induction n <;> simp [List.replicate_succ, *, pow_succ']

/-- Evaluation of `List.replicate n .V` is `V ^ n`. -/
@[simp, grind =] theorem WordStep.eval_replicate_V {A : Type*} [Ring A] (U V : A) (n : ℕ) :
    WordStep.eval U V (List.replicate n .V) = V ^ n := by
  induction n <;> simp [List.replicate_succ, *, pow_succ']

/-- The block word `H_{r, s} = V^{r_{n-1}} U^{s_{n-1}} ... V^{r_0} U^{s_0}`. -/
def wordH (r s : ℕ → ℕ) : ℕ → List WordStep
  | 0 => []
  | n + 1 => List.replicate (r n) .V ++ List.replicate (s n) .U ++ wordH r s n

/-- Base case `wordH r s 0 = []`. -/
@[simp, grind =] lemma wordH_zero (r s : ℕ → ℕ) : wordH r s 0 = [] := rfl

/-- Inductive step `wordH r s (n + 1) = V^{r n} U^{s n} ++ wordH r s n`. -/
@[simp, grind =] lemma wordH_succ (r s : ℕ → ℕ) (n : ℕ) :
    wordH r s (n + 1) = List.replicate (r n) .V ++ List.replicate (s n) .U ++ wordH r s n := rfl

/-- Total number of `U` steps in `wordH r s n`. -/
@[simp, grind =] lemma wordH_count_U (r s : ℕ → ℕ) (n : ℕ) :
    (wordH r s n).count .U = ∑ i ∈ Finset.range n, s i := by
  induction n <;>
    simp [wordH_succ, List.count_append, List.count_replicate, *, Finset.sum_range_succ, add_comm]

/-- Total number of `V` steps in `wordH r s n`. -/
@[simp, grind =] lemma wordH_count_V (r s : ℕ → ℕ) (n : ℕ) :
    (wordH r s n).count .V = ∑ i ∈ Finset.range n, r i := by
  induction n <;>
    simp [wordH_succ, List.count_append, List.count_replicate, *, Finset.sum_range_succ, add_comm]

/-- Alternating word `(V U)^n`. -/
def wordVU : ℕ → List WordStep
  | 0 => []
  | n + 1 => [.V, .U] ++ wordVU n

/-- Base case `wordVU 0 = []`. -/
@[simp, grind =] lemma wordVU_zero : wordVU 0 = [] := rfl

/-- Inductive step `wordVU (n + 1) = [.V, .U] ++ wordVU n`. -/
@[simp, grind =] lemma wordVU_succ (n : ℕ) : wordVU (n + 1) = [.V, .U] ++ wordVU n := rfl

/-- Evaluation of `wordVU n` is `(V * U) ^ n`. -/
@[simp, grind =] lemma WordStep.eval_wordVU {A : Type*} [Ring A] (U V : A) (n : ℕ) :
    WordStep.eval U V (wordVU n) = (V * U) ^ n := by
  induction n <;> simp [wordVU_zero, wordVU_succ, *, pow_succ', mul_assoc]

/-- Number of `V` steps in `wordVU n` is `n`. -/
@[simp, grind =] lemma wordVU_count_V (n : ℕ) : (wordVU n).count .V = n := by
  induction n <;> simp [wordVU_zero, wordVU_succ, *]

/-- Number of `U` steps in `wordVU n` is `n`. -/
@[simp, grind =] lemma wordVU_count_U (n : ℕ) : (wordVU n).count .U = n := by
  induction n <;> simp [wordVU_zero, wordVU_succ, *]

end WordsOverUV

end Papers.arxiv_1407_3343

end
