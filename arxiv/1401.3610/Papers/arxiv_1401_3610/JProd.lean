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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_1401_3610.Conformal
import Mathlib.Tactic.FieldSimp

/-!
# Equivalent Definition of Hom-Lie Conformal Algebras via `j`-Products

Formalizes Definition 4.14 and Remark 4.15 of Lamei Yuan, *Hom Gel'fand-Dorfman bialgebras and
Hom-Lie conformal algebras* (`arXiv:1401.3610v1`), establishing the equivalence between the
`λ`-bracket formulation `HomLieConformalAlgebra` (Definition 4.1) and the `j`-product formulation
`HomLieConformalJProd` (Definition 4.14) via `[a_λ b] = ∑_{j ≥ 0} (λ^j / j!) (a_{(j)} b)`, as well
as the right derivation rule `a_{(n)} ∂b = ∂(a_{(n)} b) + n a_{(n - 1)} b` (Remark 4.15).

## Main declarations

- `Papers.«arxiv-1401.3610».HomLieConformalJProd`,
  `Papers.«arxiv-1401.3610».HomLieConformalJProd.jProd_partial_right`,
  `Papers.«arxiv-1401.3610».HomLieConformalJProd.toHomLieConformalAlgebra`,
  `Papers.«arxiv-1401.3610».HomLieConformalAlgebra.toHomLieConformalJProd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 4, Def. 4.14 (`\label{jHL1}`, `\label{jHL2}`, `\label{jjHL3}`):
  `HomLieConformalJProd`, `HomLieConformalJProd.toHomLieConformalAlgebra`,
  `HomLieConformalAlgebra.toHomLieConformalJProd`.
- Sec. 4, Rem. 4.15: `HomLieConformalJProd.jProd_partial_right`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset

/-! ### 1. `j`-Product Formulation of Hom-Lie Conformal Algebras (Definition 4.14) -/

/-- **Definition 4.14** (`\label{jHL1}`, `\label{jHL2}`, `\label{jjHL3}`): A Hom-Lie conformal
algebra in terms of infinitely many `R`-bilinear `j`-products `(a, b) ↦ a_{(j)} b` (`j ∈ ℕ`). -/
structure HomLieConformalJProd (R M : Type*) [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] where
  /-- Translation operator `∂ : M →ₗ[R] M`. -/
  partialOp : M →ₗ[R] M
  /-- Twisting endomorphism `α : M →ₗ[R] M`. -/
  α : M →ₗ[R] M
  /-- Family of `R`-bilinear `j`-products `a_{(j)} b` for `j ∈ ℕ`. -/
  jProd : ℕ → M →ₗ[R] M →ₗ[R] M
  /-- `α ∘ ∂ = ∂ ∘ α`. -/
  alpha_comm_partial : α.comp partialOp = partialOp.comp α
  /-- Truncation: `a_{(n)} b = 0` for `n` sufficiently large. -/
  finite_support : ∀ a b : M, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → jProd n a b = 0
  /-- Left sesquilinearity (`\label{jHL1}`): `(∂a)_{(n)} b = -n a_{(n - 1)} b`. -/
  partial_jProd : ∀ (n : ℕ) (a b : M),
    jProd n (partialOp a) b = -(n : R) • jProd (n - 1) a b
  /-- Conformal skew-symmetry (`\label{jHL2}`):
  `a_{(n)} b = -∑_{i ≥ 0} (-1)^{n + i} (1 / i!) ∂^i (b_{(n + i)} a)`. -/
  skew_jProd : ∀ (n : ℕ) (a b : M), ∃ N : ℕ,
    (∀ i : ℕ, N ≤ i → jProd (n + i) b a = 0) ∧
    jProd n a b =
      -∑ i ∈ Finset.range N,
        (((-1 : R) ^ (n + i)) * algebraMap ℚ R (Nat.factorial i : ℚ)⁻¹) •
          ((partialOp ^ i) (jProd (n + i) b a))
  /-- Conformal Hom-Jacobi identity (`\label{jjHL3}`):
  `α(a)_{(m)} (b_{(n)} c) = α(b)_{(n)} (a_{(m)} c) +
  ∑_{i = 0}^m C(m, i) (a_{(i)} b)_{(m + n - i)} α(c)`. -/
  hom_jacobi_jProd : ∀ (m n : ℕ) (a b c : M),
    jProd m (α a) (jProd n b c) =
      jProd n (α b) (jProd m a c) +
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : R) • jProd (m + n - i) (jProd i a b) (α c)

namespace HomLieConformalJProd

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

private lemma finsupp_finset_sum_apply {α M' : Type*} [AddCommMonoid M'] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ M') (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi _ => simp [Finset.sum_cons]

private lemma end_mul_natCast_apply {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    (f : Module.End R' M') (c : ℕ) (x : M') :
    (f * (c : Module.End R' M')) x = (c : R') • f x := by
  change f (c • x) = (c : R') • f x
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

/-- Helper expressing the `j`-product sum `∑_{j < N} (1 / j!) a_{(j)} b λ^j` in `ℕ →₀ M`. -/
noncomputable def truncLambdaSum (J : HomLieConformalJProd R M) (N : ℕ) (a b : M) : ℕ →₀ M :=
  ∑ j ∈ Finset.range N,
    Finsupp.single j (algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • J.jProd j a b)

theorem truncLambdaSum_eq_of_le (J : HomLieConformalJProd R M) (a b : M) {N₁ N₂ : ℕ}
    (h1 : ∀ n : ℕ, N₁ ≤ n → J.jProd n a b = 0) (hle : N₁ ≤ N₂) :
    J.truncLambdaSum N₁ a b = J.truncLambdaSum N₂ a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : J.truncLambdaSum (N₁ + (k + 1)) a b =
        J.truncLambdaSum (N₁ + k) a b +
          Finsupp.single (N₁ + k)
            (algebraMap ℚ R (Nat.factorial (N₁ + k) : ℚ)⁻¹ • J.jProd (N₁ + k) a b) := by
      simp only [truncLambdaSum, ← Nat.add_assoc, Finset.sum_range_succ]
    have h0 : J.jProd (N₁ + k) a b = 0 := h1 (N₁ + k) (Nat.le_add_right N₁ k)
    rw [ih (Nat.le_add_right N₁ k), hstep, h0, smul_zero, Finsupp.single_zero, add_zero]

theorem truncLambdaSum_eq_of_bound (J : HomLieConformalJProd R M) (a b : M) {N₁ N₂ : ℕ}
    (h1 : ∀ n : ℕ, N₁ ≤ n → J.jProd n a b = 0)
    (h2 : ∀ n : ℕ, N₂ ≤ n → J.jProd n a b = 0) :
    J.truncLambdaSum N₁ a b = J.truncLambdaSum N₂ a b := by
  rcases le_total N₁ N₂ with hle | hle
  · exact J.truncLambdaSum_eq_of_le a b h1 hle
  · exact (J.truncLambdaSum_eq_of_le a b h2 hle).symm

/-- The `λ`-bracket `[a_λ b] = ∑_{j ≥ 0} (λ^j / j!) (a_{(j)} b)` associated to a
`HomLieConformalJProd`. -/
noncomputable def toBracket (J : HomLieConformalJProd R M) : M →ₗ[R] M →ₗ[R] (ℕ →₀ M) :=
  LinearMap.mk₂ R
    (fun a b ↦ J.truncLambdaSum (Classical.choose (J.finite_support a b)) a b)
    (fun a₁ a₂ b ↦ by
      let N₁ := Classical.choose (J.finite_support a₁ b)
      let N₂ := Classical.choose (J.finite_support a₂ b)
      let N₁₂ := Classical.choose (J.finite_support (a₁ + a₂) b)
      let N := max (max N₁ N₂) N₁₂
      have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
      have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      have hN₁₂ : N₁₂ ≤ N := le_max_right _ _
      rw [J.truncLambdaSum_eq_of_le (a₁ + a₂) b
            (Classical.choose_spec (J.finite_support (a₁ + a₂) b)) hN₁₂,
          J.truncLambdaSum_eq_of_le a₁ b
            (Classical.choose_spec (J.finite_support a₁ b)) hN₁,
          J.truncLambdaSum_eq_of_le a₂ b
            (Classical.choose_spec (J.finite_support a₂ b)) hN₂]
      simp only [truncLambdaSum, map_add, LinearMap.add_apply, smul_add, Finsupp.single_add,
        Finset.sum_add_distrib])
    (fun r a b ↦ by
      let N₁ := Classical.choose (J.finite_support a b)
      let N₂ := Classical.choose (J.finite_support (r • a) b)
      rw [J.truncLambdaSum_eq_of_le (r • a) b
            (Classical.choose_spec (J.finite_support (r • a) b)) (le_max_right _ _),
          J.truncLambdaSum_eq_of_le a b
            (Classical.choose_spec (J.finite_support a b)) (le_max_left _ _)]
      · simp only [truncLambdaSum, map_smul, LinearMap.smul_apply, Finset.smul_sum,
          Finsupp.smul_single]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_comm r])
    (fun a b₁ b₂ ↦ by
      let N₁ := Classical.choose (J.finite_support a b₁)
      let N₂ := Classical.choose (J.finite_support a b₂)
      let N₁₂ := Classical.choose (J.finite_support a (b₁ + b₂))
      let N := max (max N₁ N₂) N₁₂
      have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
      have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      have hN₁₂ : N₁₂ ≤ N := le_max_right _ _
      rw [J.truncLambdaSum_eq_of_le a (b₁ + b₂)
            (Classical.choose_spec (J.finite_support a (b₁ + b₂))) hN₁₂,
          J.truncLambdaSum_eq_of_le a b₁
            (Classical.choose_spec (J.finite_support a b₁)) hN₁,
          J.truncLambdaSum_eq_of_le a b₂
            (Classical.choose_spec (J.finite_support a b₂)) hN₂]
      simp only [truncLambdaSum, map_add, smul_add, Finsupp.single_add, Finset.sum_add_distrib])
    (fun r a b ↦ by
      let N₁ := Classical.choose (J.finite_support a b)
      let N₂ := Classical.choose (J.finite_support a (r • b))
      rw [J.truncLambdaSum_eq_of_le a (r • b)
            (Classical.choose_spec (J.finite_support a (r • b))) (le_max_right _ _),
          J.truncLambdaSum_eq_of_le a b
            (Classical.choose_spec (J.finite_support a b)) (le_max_left _ _)]
      · simp only [truncLambdaSum, map_smul, Finset.smul_sum, Finsupp.smul_single]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_comm r])

theorem toBracket_eq_truncLambdaSum (J : HomLieConformalJProd R M) (a b : M) {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → J.jProd n a b = 0) :
    J.toBracket a b = J.truncLambdaSum N a b :=
  J.truncLambdaSum_eq_of_bound a b (Classical.choose_spec (J.finite_support a b)) hN

theorem toBracket_apply (J : HomLieConformalJProd R M) (a b : M) (j : ℕ) :
    J.toBracket a b j = algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • J.jProd j a b := by
  obtain ⟨N₀, hN₀⟩ := J.finite_support a b
  let N := max N₀ (j + 1)
  have hN : ∀ n : ℕ, N ≤ n → J.jProd n a b = 0 := fun n hn ↦
    hN₀ n (le_trans (le_max_left _ _) hn)
  rw [J.toBracket_eq_truncLambdaSum a b hN, truncLambdaSum, finsupp_finset_sum_apply]
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j)
    (le_max_right _ _))
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hnot
    exact absurd hjN hnot

omit [Algebra ℚ R] in
private lemma substLambdaAddMu_apply_eval (p : ℕ →₀ (ℕ →₀ M)) (n m : ℕ) :
    substLambdaAddMu (R := R) p n m =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose (m + n - i) n : R) • p i (m + n - i) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Finsupp.add_apply, hp₁, hp₂, smul_add, Finset.sum_add_distrib]
  | single a₀ q =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [Finsupp.single_add, map_add, Finsupp.add_apply, hq₁, hq₂, smul_add,
        Finset.sum_add_distrib]
    | single b₀ v =>
      simp only [substLambdaAddMu_single_single, finsupp_finset_sum_apply, Finsupp.smul_apply]
      have hrhs : ∑ i ∈ Finset.range (m + 1),
          (Nat.choose (m + n - i) n : R) •
            ((Finsupp.single a₀ (Finsupp.single b₀ v) i) (m + n - i)) =
          if a₀ ≤ m ∧ b₀ = m + n - a₀ then (Nat.choose (m + n - a₀) n : R) • v else 0 := by
        by_cases ha : a₀ ≤ m
        · rw [Finset.sum_eq_single a₀]
          · simp only [Finsupp.single_eq_same, Finsupp.single_apply, ha, true_and]
            by_cases hb : b₀ = m + n - a₀ <;> simp [hb]
          · intro i _ hia
            simp [Ne.symm hia]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) hnot
        · have hcond : ¬(a₀ ≤ m ∧ b₀ = m + n - a₀) := fun h ↦ ha h.1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : a₀ ≠ i := fun h ↦ ha (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          simp [hne]
      have hlhs : ∑ r ∈ Finset.range (b₀ + 1),
          (Nat.choose b₀ r : R) •
            ((Finsupp.single (b₀ - r) (Finsupp.single (a₀ + r) v)) n) m =
          if a₀ ≤ m ∧ b₀ = m + n - a₀ then (Nat.choose (m + n - a₀) n : R) • v else 0 := by
        by_cases hcond : a₀ ≤ m ∧ b₀ = m + n - a₀
        · rcases hcond with ⟨ha, hb⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hb⟩ h), Finset.sum_eq_single (m - a₀)]
          · have h1' : b₀ - (m - a₀) = n := by omega
            have h2' : a₀ + (m - a₀) = m := by omega
            have hch : b₀.choose (m - a₀) = (m + n - a₀).choose n := by
              rw [hb, ← Nat.choose_symm (by omega : m - a₀ ≤ m + n - a₀)]
              congr 1; omega
            simp [h1', h2', hch]
          · intro r _ hr
            have hne : a₀ + r ≠ m := by omega
            by_cases hsub : b₀ - r = n <;> simp [hsub, hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_le : r ≤ b₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          by_cases hsub : b₀ - r = n
          · have hne : a₀ + r ≠ m := by omega
            simp [hsub, hne]
          · simp [hsub]
      rw [hlhs, hrhs]

variable [Module ℚ M] [IsScalarTower ℚ R M]

/-- **Definition 4.14 (`⇒`)**: Every `HomLieConformalJProd` defines a `HomLieConformalAlgebra` via
`[a_λ b] = ∑_{j ≥ 0} (λ^j / j!) (a_{(j)} b)`. -/
noncomputable def toHomLieConformalAlgebra (J : HomLieConformalJProd R M) :
    HomLieConformalAlgebra R M where
  partialOp := J.partialOp
  α := J.α
  bracket := J.toBracket
  alpha_comm_partial := J.alpha_comm_partial
  partial_bracket a b := by
    ext n
    rw [toBracket_apply, J.partial_jProd]
    cases n with
    | zero =>
      simp [mulLambda_apply_zero]
    | succ n =>
      rw [Finsupp.neg_apply, mulLambda_apply_succ, toBracket_apply]
      have hfac : ((Nat.factorial (n + 1) : ℚ)⁻¹) * ((n + 1 : ℕ) : ℚ) =
          (Nat.factorial n : ℚ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
      calc
        algebraMap ℚ R (Nat.factorial (n + 1) : ℚ)⁻¹ •
            (-((n + 1 : ℕ) : R) • J.jProd (n + 1 - 1) a b) =
          -(algebraMap ℚ R ((Nat.factorial (n + 1) : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ)) •
            J.jProd n a b) := by
          rw [Nat.add_sub_cancel, neg_smul, smul_neg, smul_smul, map_mul, map_natCast]
        _ = -(algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • J.jProd n a b) := by
          rw [hfac]
  skew a b := by
    ext n
    rw [toBracket_apply, Finsupp.neg_apply]
    obtain ⟨N₀, hN₀, hskew⟩ := J.skew_jProd n a b
    obtain ⟨N₁, hN₁⟩ := J.finite_support b a
    let N := max N₀ (N₁ - n)
    have hN : ∀ i : ℕ, N ≤ i → J.jProd (n + i) b a = 0 := fun i hi ↦
      hN₀ i (le_trans (le_max_left _ _) hi)
    have hNba : ∀ k : ℕ, n + N ≤ k → J.jProd k b a = 0 := by
      intro k hk
      have hk' : n + (k - n) = k := Nat.add_sub_of_le (le_trans (Nat.le_add_right n N) hk)
      rw [← hk']
      exact hN (k - n) (by omega)
    rw [J.toBracket_eq_truncLambdaSum b a hNba, truncLambdaSum, map_sum, finsupp_finset_sum_apply]
    -- Compute `negLambdaSubPartial ∂ (single k (c • b_{(k)} a)) n`
    have hterm : ∀ k ∈ Finset.range (n + N),
        negLambdaSubPartial J.partialOp
          (Finsupp.single k (algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ • J.jProd k b a)) n =
        if hk : n ≤ k then
          (((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ *
            algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) • ((J.partialOp ^ (k - n)) (J.jProd k b a))
        else 0 := by
      intro k _
      rw [negLambdaSubPartial_single, Finsupp.smul_apply, lambdaAddPartial_def]
      -- `(mulLambda + mapCoeff ∂)^k (single 0 m) n = C(k, n) • (∂^(k - n) m)` if `n ≤ k` else `0`
      have hbin : ∀ (d : ℕ) (m : M),
          (((mulLambda (R := R) + mapCoeff J.partialOp : Module.End R (ℕ →₀ M)) ^ d)
            (Finsupp.single 0 m)) n =
          if hd : n ≤ d then (Nat.choose d n : R) • ((J.partialOp ^ (d - n)) m) else 0 := by
        intro d m
        have hcomm : Commute (mulLambda (R := R) : Module.End R (ℕ →₀ M))
            (mapCoeff J.partialOp) :=
          mulLambda_comm_mapCoeff J.partialOp
        rw [hcomm.add_pow, LinearMap.sum_apply, finsupp_finset_sum_apply]
        by_cases hd : n ≤ d
        · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hd h), Finset.sum_eq_single n]
          · rw [end_mul_natCast_apply, Finsupp.smul_apply, mul_apply_eq_comp,
              mapCoeff_pow_single, mulLambda_pow_single, Nat.zero_add, Finsupp.single_eq_same]
          · intro r hr hrn
            rw [end_mul_natCast_apply, Finsupp.smul_apply, mul_apply_eq_comp,
              mapCoeff_pow_single, mulLambda_pow_single, Nat.zero_add,
              Finsupp.single_eq_of_ne (Ne.symm hrn), smul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
        · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hrn : r ≠ n := fun h ↦ hd (h ▸ hrd)
          rw [end_mul_natCast_apply, Finsupp.smul_apply, mul_apply_eq_comp,
            mapCoeff_pow_single, mulLambda_pow_single, Nat.zero_add,
            Finsupp.single_eq_of_ne (Ne.symm hrn), smul_zero]
      rw [hbin]
      split_ifs with hk
      · have hchoose : (Nat.choose k n : ℚ) * (Nat.factorial k : ℚ)⁻¹ =
            (Nat.factorial (k - n) : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹ := by
          have h1 : (Nat.choose k n : ℚ) * (Nat.factorial n : ℚ) * (Nat.factorial (k - n) : ℚ) =
              (Nat.factorial k : ℚ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
          have hfn : (Nat.factorial n : ℚ) ≠ 0 := by positivity
          have hfkn : (Nat.factorial (k - n) : ℚ) ≠ 0 := by positivity
          have hfk : (Nat.factorial k : ℚ) ≠ 0 := by positivity
          calc
            (Nat.choose k n : ℚ) * (Nat.factorial k : ℚ)⁻¹ =
              ((Nat.choose k n : ℚ) * (Nat.factorial n : ℚ) * (Nat.factorial (k - n) : ℚ)) *
                ((Nat.factorial k : ℚ)⁻¹ * (Nat.factorial (k - n) : ℚ)⁻¹ *
                  (Nat.factorial n : ℚ)⁻¹) := by field_simp
            _ = (Nat.factorial k : ℚ) * ((Nat.factorial k : ℚ)⁻¹ *
                  (Nat.factorial (k - n) : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹) := by rw [h1]
            _ = (Nat.factorial (k - n) : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹ := by field_simp
        have hcast_ch : (Nat.choose k n : R) = algebraMap ℚ R (Nat.choose k n : ℚ) := by simp
        rw [map_smul, smul_smul, smul_smul, mul_assoc ((-1 : R) ^ k), hcast_ch, ← map_mul,
          hchoose, map_mul, ← mul_assoc]
      · simp
    rw [Finset.sum_congr rfl hterm]
    -- Reindex `k ∈ [n, n + N)` to `i = k - n ∈ [0, N)`
    have hsplit : Finset.range (n + N) = Finset.range n ∪ Finset.Ico n (n + N) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n N)]
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt_of_ge (Finset.mem_Ico.mp hx2).1 (Finset.mem_range.mp hx1))]
    have hlow : ∑ k ∈ Finset.range n,
        (if hk : n ≤ k then
          (((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ *
            algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) • ((J.partialOp ^ (k - n)) (J.jProd k b a))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hk))]
    rw [hlow, zero_add]
    have hbij : ∑ k ∈ Finset.Ico n (n + N),
        (if hk : n ≤ k then
          (((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ *
            algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) • ((J.partialOp ^ (k - n)) (J.jProd k b a))
        else 0) =
      ∑ i ∈ Finset.range N,
        (((-1 : R) ^ (n + i)) * algebraMap ℚ R (Nat.factorial i : ℚ)⁻¹ *
          algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹) • ((J.partialOp ^ i) (J.jProd (n + i) b a)) := by
      refine Finset.sum_nbij' (fun k ↦ k - n) (fun i ↦ n + i) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_right n i, by omega⟩
      · intro k hk
        exact Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1
      · intro i _
        exact Nat.add_sub_cancel_left n i
      · intro k hk
        have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
        rw [dite_eq_left_iff.mpr (fun h ↦ absurd hnk h), Nat.add_sub_of_le hnk]
    rw [hbij]
    -- Compare with `hskew` by extending `N₀` to `N`
    have hskewN : J.jProd n a b =
        -∑ i ∈ Finset.range N,
          (((-1 : R) ^ (n + i)) * algebraMap ℚ R (Nat.factorial i : ℚ)⁻¹) •
            ((J.partialOp ^ i) (J.jProd (n + i) b a)) := by
      rw [hskew]
      congr 1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left N₀ (N₁ - n))
      dsimp only [N]
      rw [hd]
      clear hd
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [← Nat.add_assoc, Finset.sum_range_succ, ihd, hN₀ (N₀ + d) (Nat.le_add_right N₀ d),
          map_zero, smul_zero, add_zero]
    rw [hskewN, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    ring_nf
  hom_jacobi a b c := by
    ext n m
    -- Extract `(μ^n, λ^m)` coefficient of `homJacobiTerm1/2/3`
    have h1 : homJacobiTerm1 J.toBracket J.α a b c n m =
        algebraMap ℚ R ((Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹) •
          J.jProd m (J.α a) (J.jProd n b c) := by
      simp only [homJacobiTerm1_def, mapCoeff_apply, toBracket_apply, Finsupp.smul_apply,
        map_smul, smul_smul, map_mul, mul_comm]
    have h3 : homJacobiTerm3 J.toBracket J.α a b c n m =
        algebraMap ℚ R ((Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹) •
          J.jProd n (J.α b) (J.jProd m a c) := by
      -- `flipBiPoly p n m = p m n`
      have hflip : ∀ p : ℕ →₀ (ℕ →₀ M), flipBiPoly (R := R) p n m = p m n := by
        intro p
        induction p using Finsupp.induction_linear with
        | zero => simp [flipBiPoly_def]
        | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
        | single i q =>
          induction q using Finsupp.induction_linear with
          | zero => simp [flipBiPoly_def]
          | add q₁ q₂ hq₁ hq₂ => simp [Finsupp.single_add, hq₁, hq₂]
          | single j v =>
            simp only [flipBiPoly_single_single, Finsupp.single_apply]
            by_cases h1' : j = n <;> by_cases h2' : i = m <;> simp [h1', h2']
      rw [homJacobiTerm3_def, hflip]
      simp only [mapCoeff_apply, toBracket_apply, Finsupp.smul_apply, map_smul, smul_smul,
        map_mul, mul_comm]
    have h2 : homJacobiTerm2 J.toBracket J.α a b c n m =
        algebraMap ℚ R ((Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹) •
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : R) • J.jProd (m + n - i) (J.jProd i a b) (J.α c) := by
      rw [homJacobiTerm2_def, substLambdaAddMu_apply_eval, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [mapCoeff_apply, LinearMap.flip_apply, toBracket_apply, Finsupp.smul_apply,
        map_smul, smul_smul]
      have hcoeff : (Nat.choose (m + n - i) n : ℚ) *
          ((Nat.factorial i : ℚ)⁻¹ * (Nat.factorial (m + n - i) : ℚ)⁻¹) =
          ((Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹) * (Nat.choose m i : ℚ) := by
        have h1' : (Nat.choose (m + n - i) n : ℚ) * (Nat.factorial n : ℚ) *
            (Nat.factorial (m - i) : ℚ) = (Nat.factorial (m + n - i) : ℚ) := by
          have hsub : m + n - i - n = m - i := by omega
          rw [← hsub]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m + n - i)
        have h2' : (Nat.choose m i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (m - i) : ℚ) =
            (Nat.factorial m : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
        have hfn : (Nat.factorial n : ℚ) ≠ 0 := by positivity
        have hfi : (Nat.factorial i : ℚ) ≠ 0 := by positivity
        have hfm : (Nat.factorial m : ℚ) ≠ 0 := by positivity
        have hfmi : (Nat.factorial (m - i) : ℚ) ≠ 0 := by positivity
        have hfmni : (Nat.factorial (m + n - i) : ℚ) ≠ 0 := by positivity
        calc
          (Nat.choose (m + n - i) n : ℚ) *
              ((Nat.factorial i : ℚ)⁻¹ * (Nat.factorial (m + n - i) : ℚ)⁻¹) =
            ((Nat.choose (m + n - i) n : ℚ) * (Nat.factorial n : ℚ) *
              (Nat.factorial (m - i) : ℚ)) *
              ((Nat.factorial n : ℚ)⁻¹ * (Nat.factorial (m - i) : ℚ)⁻¹ *
                (Nat.factorial (m + n - i) : ℚ)⁻¹ * (Nat.factorial i : ℚ)⁻¹) := by field_simp
          _ = (Nat.factorial (m + n - i) : ℚ) *
              ((Nat.factorial n : ℚ)⁻¹ * (Nat.factorial (m - i) : ℚ)⁻¹ *
                (Nat.factorial (m + n - i) : ℚ)⁻¹ * (Nat.factorial i : ℚ)⁻¹) := by rw [h1']
          _ = ((Nat.choose m i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (m - i) : ℚ)) *
              ((Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹ *
                (Nat.factorial (m - i) : ℚ)⁻¹ * (Nat.factorial i : ℚ)⁻¹) := by
              rw [h2']; field_simp
          _ = ((Nat.factorial m : ℚ)⁻¹ * (Nat.factorial n : ℚ)⁻¹) * (Nat.choose m i : ℚ) := by
              field_simp
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, hcoeff, map_mul, map_natCast]
    rw [Finsupp.add_apply, Finsupp.add_apply, h1, h2, h3, ← smul_add, J.hom_jacobi_jProd,
      add_comm]

omit [Module ℚ M] [IsScalarTower ℚ R M] in
@[simp]
theorem toHomLieConformalAlgebra_partialOp (J : HomLieConformalJProd R M) :
    J.toHomLieConformalAlgebra.partialOp = J.partialOp := rfl

omit [Module ℚ M] [IsScalarTower ℚ R M] in
@[simp]
theorem toHomLieConformalAlgebra_bracket (J : HomLieConformalJProd R M) :
    J.toHomLieConformalAlgebra.bracket = J.toBracket := rfl

omit [Module ℚ M] [IsScalarTower ℚ R M] in
/-- **Remark 4.15**: Right conformal sesquilinearity in terms of `j`-products:
`a_{(n)} ∂b = ∂(a_{(n)} b) + n a_{(n - 1)} b`, showing that `∂` acts as a derivation on every
`j`-product. -/
theorem jProd_partial_right (J : HomLieConformalJProd R M) (n : ℕ) (a b : M) :
    J.jProd n a (J.partialOp b) =
      J.partialOp (J.jProd n a b) + (n : R) • J.jProd (n - 1) a b := by
  have h := congr_arg (fun p : ℕ →₀ M ↦ (Nat.factorial n : R) • p n)
    (J.toHomLieConformalAlgebra.bracket_partial_right a b)
  simp only [toHomLieConformalAlgebra_bracket, toHomLieConformalAlgebra_partialOp] at h
  simp only [lambdaAddPartial_apply, Finsupp.add_apply, mapCoeff_apply, toBracket_apply] at h
  have hcancel : ∀ x : M, (Nat.factorial n : R) •
      (algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ • x) = x := by
    intro x
    rw [smul_smul]
    have h1 : (Nat.factorial n : R) * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ = 1 := by
      have hq : (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)⁻¹ = 1 := by
        have hpos : (Nat.factorial n : ℚ) ≠ 0 := by positivity
        exact mul_inv_cancel₀ hpos
      have hcast : (Nat.factorial n : R) = algebraMap ℚ R (Nat.factorial n : ℚ) := by
        simp
      rw [hcast, ← map_mul, hq, map_one]
    rw [h1, one_smul]
  rw [hcancel, smul_add, map_smul, hcancel] at h
  rw [h, add_comm]
  congr 1
  cases n with
  | zero =>
    simp [mulLambda_apply_zero]
  | succ n =>
    rw [mulLambda_apply_succ, toBracket_apply, Nat.add_sub_cancel, smul_smul]
    have h1 : (Nat.factorial (n + 1) : R) * algebraMap ℚ R (Nat.factorial n : ℚ)⁻¹ =
        ((n + 1 : ℕ) : R) := by
      have hq : (Nat.factorial (n + 1) : ℚ) * (Nat.factorial n : ℚ)⁻¹ = ((n + 1 : ℕ) : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hpos : (Nat.factorial n : ℚ) ≠ 0 := by positivity
        field_simp
      have hcast : (Nat.factorial (n + 1) : R) = algebraMap ℚ R (Nat.factorial (n + 1) : ℚ) := by
        simp
      rw [hcast, ← map_mul, hq]
      simp
    rw [h1]

end HomLieConformalJProd

/-! ### 2. From `HomLieConformalAlgebra` to `HomLieConformalJProd` (Definition 4.14 `⇐`) -/

namespace HomLieConformalAlgebra

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  [Module ℚ M] [IsScalarTower ℚ R M]

omit [Algebra ℚ R] [Module ℚ M] [IsScalarTower ℚ R M] in
/-- Underlying `R`-bilinear `j`-product map `a ⊗ b ↦ j! • [a_λ b]_j` induced by a
`HomLieConformalAlgebra`. -/
noncomputable def bracketToJProd (L : HomLieConformalAlgebra R M) (j : ℕ) :
    M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun a b ↦ (Nat.factorial j : R) • L.bracket a b j)
    (fun a₁ a₂ b ↦ by simp [smul_add])
    (fun r a b ↦ by
      simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_apply]
      exact smul_comm (Nat.factorial j : R) r _)
    (fun a b₁ b₂ ↦ by simp [smul_add])
    (fun r a b ↦ by
      simp only [map_smul, Finsupp.smul_apply]
      exact smul_comm (Nat.factorial j : R) r _)

omit [Algebra ℚ R] [Module ℚ M] [IsScalarTower ℚ R M] in
@[simp]
theorem bracketToJProd_apply (L : HomLieConformalAlgebra R M) (j : ℕ) (a b : M) :
    bracketToJProd L j a b = (Nat.factorial j : R) • L.bracket a b j :=
  rfl

/-- **Definition 4.14 (`⇐`)**: Every `HomLieConformalAlgebra` defines a `HomLieConformalJProd` via
`a_{(j)} b = j! • [a_λ b]_j`. -/
noncomputable def toHomLieConformalJProd (L : HomLieConformalAlgebra R M) :
    HomLieConformalJProd R M where
  partialOp := L.partialOp
  α := L.α
  jProd := bracketToJProd L
  alpha_comm_partial := L.alpha_comm_partial
  finite_support a b := by
    refine ⟨(L.bracket a b).support.sup id + 1, fun n hn ↦ ?_⟩
    have hnot : n ∉ (L.bracket a b).support := by
      intro hmem
      have hle : n ≤ (L.bracket a b).support.sup id := Finset.le_sup (f := id) hmem
      omega
    rw [bracketToJProd_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
  partial_jProd n a b := by
    simp only [bracketToJProd_apply]
    rw [L.partial_bracket a b, Finsupp.neg_apply]
    cases n with
    | zero =>
      simp [mulLambda_apply_zero]
    | succ n =>
      rw [mulLambda_apply_succ, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, smul_neg,
        neg_smul, mul_smul]
  skew_jProd n a b := by
    simp only [bracketToJProd_apply]
    let N := (L.bracket b a).support.sup id + 1 - n
    refine ⟨N, fun i hi ↦ ?_, ?_⟩
    · have hnot : n + i ∉ (L.bracket b a).support := by
        intro hmem
        have hle : n + i ≤ (L.bracket b a).support.sup id := Finset.le_sup (f := id) hmem
        change n + i ≤ (L.bracket b a).support.sup id at hle
        omega
      rw [Finsupp.notMem_support_iff.mp hnot, smul_zero]
    · rw [L.skew a b, Finsupp.neg_apply]
      have hsupp : (L.bracket b a).support ⊆ Finset.range (n + N) := by
        intro k hk
        have hle : k ≤ (L.bracket b a).support.sup id := Finset.le_sup (f := id) hk
        change k ≤ (L.bracket b a).support.sup id at hle
        exact Finset.mem_range.mpr (by omega)
      rw [negLambdaSubPartial_def, Finsupp.lsum_apply,
        Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
        HomLieConformalJProd.finsupp_finset_sum_apply]
      have hterm : ∀ k ∈ Finset.range (n + N),
          ((((-1 : R) ^ k) • (((lambdaAddPartial L.partialOp) ^ k) ∘ₗ Finsupp.lsingle 0))
            (L.bracket b a k)) n =
          if hk : n ≤ k then
            (((-1 : R) ^ k) * (Nat.choose k n : R)) •
              ((L.partialOp ^ (k - n)) (L.bracket b a k))
          else 0 := by
        intro k _
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, lsingle_apply, Finsupp.smul_apply]
        have hcomm : Commute (mulLambda (R := R) : Module.End R (ℕ →₀ M))
            (mapCoeff L.partialOp) :=
          mulLambda_comm_mapCoeff L.partialOp
        rw [lambdaAddPartial_def, hcomm.add_pow, LinearMap.sum_apply,
          HomLieConformalJProd.finsupp_finset_sum_apply]
        by_cases hk : n ≤ k
        · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single n]
          · rw [HomLieConformalJProd.end_mul_natCast_apply, Finsupp.smul_apply, mul_apply_eq_comp,
              mapCoeff_pow_single, mulLambda_pow_single, Nat.zero_add, Finsupp.single_eq_same,
              smul_smul]
          · intro r _ hrn
            rw [HomLieConformalJProd.end_mul_natCast_apply, Finsupp.smul_apply, mul_apply_eq_comp,
              mapCoeff_pow_single, mulLambda_pow_single, Nat.zero_add,
              Finsupp.single_eq_of_ne (Ne.symm hrn), smul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
          rw [Finset.sum_eq_zero]
          · exact smul_zero _
          · intro r hr
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hrn : r ≠ n := fun h ↦ hk (h ▸ hrk)
            rw [HomLieConformalJProd.end_mul_natCast_apply, Finsupp.smul_apply, mul_apply_eq_comp,
              mapCoeff_pow_single, mulLambda_pow_single, Nat.zero_add,
              Finsupp.single_eq_of_ne (Ne.symm hrn), smul_zero]
      rw [Finset.sum_congr rfl hterm, smul_neg, Finset.smul_sum]
      congr 1
      have hsplit : Finset.range (n + N) = Finset.range n ∪ Finset.Ico n (n + N) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le n) (Nat.le_add_right n N)]
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        not_lt_of_ge (Finset.mem_Ico.mp hx2).1 (Finset.mem_range.mp hx1))]
      have hlow : ∑ k ∈ Finset.range n,
          (Nat.factorial n : R) •
            (if hk : n ≤ k then
              (((-1 : R) ^ k) * (Nat.choose k n : R)) •
                ((L.partialOp ^ (k - n)) (L.bracket b a k))
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hk)),
          smul_zero]
      rw [hlow, zero_add]
      refine Finset.sum_nbij' (fun k ↦ k - n) (fun i ↦ n + i) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_right n i, by omega⟩
      · intro k hk
        exact Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1
      · intro i _
        exact Nat.add_sub_cancel_left n i
      · intro k hk
        have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
        rw [dite_eq_left_iff.mpr (fun h ↦ absurd hnk h), Nat.add_sub_of_le hnk, map_smul,
          smul_smul, smul_smul]
        congr 1
        have hfac_nat : Nat.factorial n * Nat.choose k n * Nat.factorial (k - n) =
            Nat.factorial k := by
          rw [Nat.mul_comm (Nat.factorial n) (Nat.choose k n)]
          exact Nat.choose_mul_factorial_mul_factorial hnk
        have hfac : (Nat.factorial n : R) * (Nat.choose k n : R) =
            algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ * (Nat.factorial k : R) := by
          have hq : (Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) =
              (Nat.factorial (k - n) : ℚ)⁻¹ * (Nat.factorial k : ℚ) := by
            have hq_nat : (Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) *
                (Nat.factorial (k - n) : ℚ) = (Nat.factorial k : ℚ) := by
              exact_mod_cast hfac_nat
            have hpos : (Nat.factorial (k - n) : ℚ) ≠ 0 := by positivity
            calc
              (Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) =
                ((Nat.factorial n : ℚ) * (Nat.choose k n : ℚ) * (Nat.factorial (k - n) : ℚ)) *
                  (Nat.factorial (k - n) : ℚ)⁻¹ := by field_simp
              _ = (Nat.factorial (k - n) : ℚ)⁻¹ * (Nat.factorial k : ℚ) := by
                  rw [hq_nat]; ring
          have hcast : (Nat.factorial n : R) * (Nat.choose k n : R) =
              algebraMap ℚ R ((Nat.factorial n : ℚ) * (Nat.choose k n : ℚ)) := by
            simp
          rw [hcast, hq, map_mul]
          simp
        calc
          (Nat.factorial n : R) * (((-1 : R) ^ k) * (Nat.choose k n : R)) =
            ((-1 : R) ^ k) * ((Nat.factorial n : R) * (Nat.choose k n : R)) := by ring
          _ = ((-1 : R) ^ k) * (algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ *
                (Nat.factorial k : R)) := by rw [hfac]
          _ = ((-1 : R) ^ k) * algebraMap ℚ R (Nat.factorial (k - n) : ℚ)⁻¹ *
                (Nat.factorial k : R) := by ring
  hom_jacobi_jProd m n a b c := by
    simp only [bracketToJProd_apply]
    have h := congr_arg (fun p : ℕ →₀ (ℕ →₀ M) ↦
      ((Nat.factorial m * Nat.factorial n : ℕ) : R) • p n m) (L.hom_jacobi a b c)
    dsimp only [Finsupp.add_apply] at h
    have hflip : ∀ p : ℕ →₀ (ℕ →₀ M), flipBiPoly (R := R) p n m = p m n := by
      intro p
      induction p using Finsupp.induction_linear with
      | zero => simp [flipBiPoly_def]
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | single i q =>
        induction q using Finsupp.induction_linear with
        | zero => simp [flipBiPoly_def]
        | add q₁ q₂ hq₁ hq₂ => simp [Finsupp.single_add, hq₁, hq₂]
        | single j v =>
          simp only [flipBiPoly_single_single, Finsupp.single_apply]
          by_cases h1' : j = n <;> by_cases h2' : i = m <;> simp [h1', h2']
    rw [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, hflip,
      HomLieConformalJProd.substLambdaAddMu_apply_eval, mapCoeff_apply, mapCoeff_apply,
      smul_add, Finset.smul_sum] at h
    have h1_lhs : ((Nat.factorial m * Nat.factorial n : ℕ) : R) •
        (L.bracket (L.α a) (L.bracket b c n) m) =
        (Nat.factorial m : R) •
          (L.bracket (L.α a) ((Nat.factorial n : R) • L.bracket b c n) m) := by
      rw [Nat.cast_mul, mul_smul]
      congr 1
      rw [map_smul, Finsupp.smul_apply]
    have h3_rhs : ((Nat.factorial m * Nat.factorial n : ℕ) : R) •
        (L.bracket (L.α b) (L.bracket a c m) n) =
        (Nat.factorial n : R) •
          (L.bracket (L.α b) ((Nat.factorial m : R) • L.bracket a c m) n) := by
      rw [Nat.cast_mul, mul_comm (Nat.factorial m : R), mul_smul]
      congr 1
      rw [map_smul, Finsupp.smul_apply]
    rw [h1_lhs, h3_rhs] at h
    rw [h, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [mapCoeff_apply, LinearMap.flip_apply, LinearMap.smul_apply, Finsupp.smul_apply,
      smul_smul, map_smul]
    congr 1
    have hnat : Nat.factorial m * Nat.factorial n * Nat.choose (m + n - i) n =
        Nat.choose m i * (Nat.factorial (m + n - i) * Nat.factorial i) := by
      have h1' : Nat.choose (m + n - i) n * Nat.factorial n * Nat.factorial (m - i) =
          Nat.factorial (m + n - i) := by
        have hsub : m + n - i - n = m - i := by omega
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m + n - i)
      have h2' : Nat.choose m i * Nat.factorial i * Nat.factorial (m - i) = Nat.factorial m :=
        Nat.choose_mul_factorial_mul_factorial him
      have hfmi : Nat.factorial (m - i) ≠ 0 := Nat.factorial_ne_zero _
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfmi)
      calc
        Nat.factorial m * Nat.factorial n * Nat.choose (m + n - i) n * Nat.factorial (m - i) =
          Nat.factorial m * (Nat.choose (m + n - i) n * Nat.factorial n *
            Nat.factorial (m - i)) := by ring
        _ = Nat.factorial m * Nat.factorial (m + n - i) := by rw [h1']
        _ = (Nat.choose m i * Nat.factorial i * Nat.factorial (m - i)) *
              Nat.factorial (m + n - i) := by rw [h2']
        _ = Nat.choose m i * (Nat.factorial (m + n - i) * Nat.factorial i) *
              Nat.factorial (m - i) := by ring
    simpa only [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → R) hnat

end HomLieConformalAlgebra

end Papers.arxiv_1401_3610
