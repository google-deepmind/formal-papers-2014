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

public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
public import Papers.arxiv_1406_0142.NonVacuity
public import Papers.arxiv_1406_0142.Orthogonal
public import Papers.arxiv_1406_0142.TopSets
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norms of Young's Basis, Moments, and Averaging (Theorem 3.2, Lemmas 3.3–3.4)

This file proves:
- **Theorem 3.2** (`thm:norms`): for any top set `B : Fin d → Fin n` and any exchangeable
  expectation `E`, `E (chiB B ^ 2) = cB B * E (chiB (stdTop h) ^ 2)`, along with the explicit
  formula under `sliceExpectation n k`.
- **Lemma 3.3** (`lem:moments`): formulas for the Young–Fourier coefficients, mean, variance,
  and `L^2` norm of any `P ∈ harmonicSubspace n`.
- **Lemma 3.4** (`lem:averaging`): averaging a harmonic multilinear polynomial over permutations
  of the first `m` coordinates kills all terms `chiB B` whose top set `B` meets `{0, ..., m - 1}`.
-/

namespace Papers.arxiv_1406_0142

open MvPolynomial Finset

section PrivateBernoulli

/-- The `p`-biased product measure `μ_p` on `{0, 1}^n`: coordinates are i.i.d. `Bernoulli(p)`. -/
public noncomputable def bernoulliExpectation (n : ℕ) (p : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  ∑ S : Finset (Fin n),
    (p ^ #S * (1 - p) ^ (n - #S)) • (aeval fun i ↦ if i ∈ S then (1 : ℝ) else 0).toLinearMap

private theorem bernoulliExpectation_apply (n : ℕ) (p : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    bernoulliExpectation n p P =
      ∑ S : Finset (Fin n),
        p ^ #S * (1 - p) ^ (n - #S) * aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) P := by
  simp [bernoulliExpectation, LinearMap.sum_apply, smul_eq_mul]

/-- The centered `p`-biased product measure `ν_p` on `{-p, 1 - p}^n`. -/
private noncomputable def centeredBernoulliExpectation (n : ℕ) (p : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  ∑ S : Finset (Fin n),
    (p ^ #S * (1 - p) ^ (n - #S)) •
      (aeval fun i ↦ if i ∈ S then (1 - p : ℝ) else -p).toLinearMap

private theorem centeredBernoulliExpectation_apply (n : ℕ) (p : ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    centeredBernoulliExpectation n p P =
      ∑ S : Finset (Fin n),
        p ^ #S * (1 - p) ^ (n - #S) *
          aeval (fun i ↦ if i ∈ S then (1 - p : ℝ) else -p) P := by
  simp [centeredBernoulliExpectation, LinearMap.sum_apply, smul_eq_mul]

private theorem bernoulliExpectation_prod_bool (n : ℕ) (p : ℝ) (f : Fin n → ℝ → ℝ) :
    ∑ S : Finset (Fin n), p ^ #S * (1 - p) ^ (n - #S) *
        ∏ i : Fin n, (if i ∈ S then f i 1 else f i 0) =
      ∏ i : Fin n, (p * f i 1 + (1 - p) * f i 0) := by
  have h1 : ∀ S : Finset (Fin n),
      p ^ #S * (1 - p) ^ (n - #S) * ∏ i : Fin n, (if i ∈ S then f i 1 else f i 0) =
        ∏ i : Fin n, (if i ∈ S then p * f i 1 else (1 - p) * f i 0) := by
    intro S
    have hc : #Sᶜ = n - #S := by rw [Finset.card_compl, Fintype.card_fin]
    calc p ^ #S * (1 - p) ^ (n - #S) * ∏ i : Fin n, (if i ∈ S then f i 1 else f i 0)
        = (∏ _i ∈ S, p) * (∏ _i ∈ Sᶜ, (1 - p)) *
            ((∏ i ∈ S, f i 1) * (∏ i ∈ Sᶜ, f i 0)) := by
          rw [Finset.prod_const, Finset.prod_const, hc]
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S)]
          congr 1
          · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
            simp only [(by simpa using hi : i ∈ S), ↓reduceIte]
          · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
            simp only [(by simpa using hi : i ∉ S), ↓reduceIte]
      _ = (∏ i ∈ S, p * f i 1) * (∏ i ∈ Sᶜ, (1 - p) * f i 0) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      _ = ∏ i : Fin n, (if i ∈ S then p * f i 1 else (1 - p) * f i 0) := by
          rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S)]
          congr 1
          · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
            simp only [(by simpa using hi : i ∈ S), ↓reduceIte]
          · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
            simp only [(by simpa using hi : i ∉ S), ↓reduceIte]
  simp_rw [h1]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S)]
  congr 1
  · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
    simp only [(by simpa using hi : i ∈ S), ↓reduceIte]
  · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
    simp only [(by simpa using hi : i ∉ S), ↓reduceIte]

public theorem bernoulliExpectation_monomial (n : ℕ) (p : ℝ) (m : Fin n →₀ ℕ) :
    bernoulliExpectation n p (monomial m 1) = p ^ #m.support := by
  rw [bernoulliExpectation_apply]
  have hae : ∀ S : Finset (Fin n),
      aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) (monomial m (1 : ℝ)) =
        ∏ i : Fin n, (if i ∈ S then (1 : ℝ) else (0 : ℝ) ^ m i) := by
    intro S
    rw [aeval_monomial, map_one, one_mul,
      Finsupp.prod_of_support_subset m (subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [one_pow]
  have hprod : ∏ i : Fin n, (p * 1 + (1 - p) * (0 : ℝ) ^ m i) =
      ∏ i ∈ m.support, p := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ m.support)]
    have h1 : ∏ i ∈ univ.filter (· ∈ m.support), (p * 1 + (1 - p) * (0 : ℝ) ^ m i) =
        ∏ _i ∈ m.support, p := by
      refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
      have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      simp [zero_pow hne]
    have h2 : ∏ i ∈ univ.filter (· ∉ m.support), (p * 1 + (1 - p) * (0 : ℝ) ^ m i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have heq : m i = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_filter.mp hi).2
      simp [heq]
    rw [h1, h2, mul_one]
  calc ∑ S : Finset (Fin n), p ^ #S * (1 - p) ^ (n - #S) *
        aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) (monomial m (1 : ℝ))
      = ∑ S : Finset (Fin n), p ^ #S * (1 - p) ^ (n - #S) *
          ∏ i : Fin n, (if i ∈ S then (1 : ℝ) else (0 : ℝ) ^ m i) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [hae S]
    _ = p ^ #m.support := by
      have hpb :=
        bernoulliExpectation_prod_bool n p (fun i x ↦ if x = 1 then 1 else (0 : ℝ) ^ m i)
      simp only [zero_ne_one, ↓reduceIte, mul_one] at hpb
      simp only [mul_one] at hprod
      rw [hpb, hprod, Finset.prod_const]

private theorem centeredBernoulliExpectation_monomial (n : ℕ) (p : ℝ) (m : Fin n →₀ ℕ) :
    centeredBernoulliExpectation n p (monomial m 1) =
      ∏ i : Fin n, (p * (1 - p) ^ m i + (1 - p) * (-p) ^ m i) := by
  rw [centeredBernoulliExpectation_apply]
  have hae : ∀ S : Finset (Fin n),
      aeval (fun i ↦ if i ∈ S then (1 - p : ℝ) else -p) (monomial m (1 : ℝ)) =
        ∏ i : Fin n, (if i ∈ S then (1 - p : ℝ) ^ m i else (-p) ^ m i) := by
    intro S
    rw [aeval_monomial, map_one, one_mul,
      Finsupp.prod_of_support_subset m (subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  calc ∑ S : Finset (Fin n), p ^ #S * (1 - p) ^ (n - #S) *
        aeval (fun i ↦ if i ∈ S then (1 - p : ℝ) else -p) (monomial m (1 : ℝ))
      = ∑ S : Finset (Fin n), p ^ #S * (1 - p) ^ (n - #S) *
          ∏ i : Fin n, (if i ∈ S then (1 - p : ℝ) ^ m i else (-p) ^ m i) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [hae S]
    _ = ∏ i : Fin n, (p * (1 - p) ^ m i + (1 - p) * (-p) ^ m i) := by
      simpa using
        bernoulliExpectation_prod_bool n p (fun i x ↦ if x = 1 then (1 - p) ^ m i else (-p) ^ m i)

private theorem centeredBernoulliExpectation_monomial_le_two {n : ℕ} (p : ℝ)
    {m : Fin n →₀ ℕ} (hm : ∀ i, m i ≤ 2) :
    centeredBernoulliExpectation n p (monomial m 1) =
      if ∀ i, m i = 0 ∨ m i = 2 then (p * (1 - p)) ^ #{i : Fin n | m i = 2} else 0 := by
  rw [centeredBernoulliExpectation_monomial]
  by_cases hall : ∀ i, m i = 0 ∨ m i = 2
  · have hite : (if ∀ i, m i = 0 ∨ m i = 2 then (p * (1 - p)) ^ #{i : Fin n | m i = 2} else 0) =
        (p * (1 - p)) ^ #{i : Fin n | m i = 2} :=
      ite_eq_left_iff.mpr fun h ↦ absurd hall h
    rw [hite]
    have hprod : ∏ i : Fin n, (p * (1 - p) ^ m i + (1 - p) * (-p) ^ m i) =
        ∏ _i ∈ univ.filter (fun i ↦ m i = 2), (p * (1 - p)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i ↦ m i = 2)]
      have h1 : ∏ i ∈ univ.filter (fun i ↦ m i = 2),
            (p * (1 - p) ^ m i + (1 - p) * (-p) ^ m i) =
          ∏ _i ∈ univ.filter (fun i ↦ m i = 2), (p * (1 - p)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
        ring
      have h2 : ∏ i ∈ univ.filter (fun i ↦ ¬m i = 2),
            (p * (1 - p) ^ m i + (1 - p) * (-p) ^ m i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : m i ≠ 2 := (Finset.mem_filter.mp hi).2
        have h0 : m i = 0 := (hall i).resolve_right hne
        rw [h0]
        ring
      rw [h1, h2, mul_one]
    rw [hprod, Finset.prod_const]
  · have hite : (if ∀ i, m i = 0 ∨ m i = 2 then (p * (1 - p)) ^ #{i : Fin n | m i = 2} else 0) =
        0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hall
    rw [hite]
    push Not at hall
    obtain ⟨i₀, hne0, hne2⟩ := hall
    have h1 : m i₀ = 1 := by have := hm i₀; omega
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [h1]
    ring

private theorem centeredBernoulliExpectation_eq_bernoulliExpectation_of_rename_shift
    {n : ℕ} (p : ℝ) (P : MvPolynomial (Fin n) ℝ)
    (hshift : aeval (fun i ↦ X i - C p) P = P) :
    centeredBernoulliExpectation n p P = bernoulliExpectation n p P := by
  rw [centeredBernoulliExpectation_apply, bernoulliExpectation_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  conv_rhs => rw [← hshift]
  have halg :
      (aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0)).comp (aeval (fun i ↦ X i - C p)) =
        aeval (fun i ↦ aeval (fun j ↦ if j ∈ S then (1 : ℝ) else 0) (X i - C p)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  rw [← AlgHom.comp_apply, halg]
  congr 1
  ext i
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs <;> ring

private theorem shift_invariant_chiAB {n d : ℕ} (p : ℝ) (A B : Fin d → Fin n) :
    aeval (fun i ↦ X i - C p) (chiAB A B : MvPolynomial (Fin n) ℝ) = chiAB A B := by
  rw [chiAB_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, aeval_X]
  ring

private theorem shift_invariant_chiB_sq {n d : ℕ} (p : ℝ) (B : Fin d → Fin n) :
    aeval (fun i ↦ X i - C p) ((chiB B : MvPolynomial (Fin n) ℝ) ^ 2) =
      (chiB B : MvPolynomial (Fin n) ℝ) ^ 2 := by
  rw [map_pow, chiB_def, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun A _ ↦ shift_invariant_chiAB p A B

private theorem centeredBernoulliExpectation_X_mul_of_notMem_vars {n : ℕ} (p : ℝ)
    (v : Fin n) (Q : MvPolynomial (Fin n) ℝ) (hv : v ∉ Q.vars) :
    centeredBernoulliExpectation n p (X v * Q) = 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hv_m : m v = 0 := by
    by_contra hne
    rw [vars_def] at hv
    exact hv (Multiset.mem_toFinset.mpr
      (mem_degrees.mpr ⟨m, mem_support_iff.mp hm, Finsupp.mem_support_iff.mpr hne⟩))
  have hX : X v * monomial m (Q.coeff m) =
      Q.coeff m • monomial (Finsupp.single v 1 + m) (1 : ℝ) := by
    rw [X, monomial_mul_monomial, one_mul, smul_monomial, smul_eq_mul, mul_one]
  rw [hX, map_smul, centeredBernoulliExpectation_monomial]
  have hv1 : ((Finsupp.single v 1 + m) : Fin n →₀ ℕ) v = 1 := by simp [hv_m]
  have hzero : ∏ i : Fin n, (p * (1 - p) ^ (((Finsupp.single v 1 + m) : Fin n →₀ ℕ) i) +
      (1 - p) * (-p) ^ (((Finsupp.single v 1 + m) : Fin n →₀ ℕ) i)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [hv1]
    ring
  rw [hzero, smul_zero]

private theorem centeredBernoulliExpectation_chiAB_prod {n d : ℕ} (p : ℝ)
    {A₁ A₂ B : Fin d → Fin n}
    (hB : StrictMono B) (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂)
    (hdisj₁ : SeqDisjoint A₁ B) (hdisj₂ : SeqDisjoint A₂ B) :
    centeredBernoulliExpectation n p ((chiAB A₁ B : MvPolynomial (Fin n) ℝ) * chiAB A₂ B) =
      (p * (1 - p)) ^ d *
        (#(univ.filter fun S : Finset (Fin d) ↦ S.image A₁ = S.image A₂) : ℝ) := by
  let f : Fin d → MvPolynomial (Fin n) ℝ := fun i ↦ X (A₁ i) * X (A₂ i) + X (B i) ^ 2
  let g : Fin d → MvPolynomial (Fin n) ℝ := fun i ↦ -X (B i) * (X (A₁ i) + X (A₂ i))
  have hprod_eq : (chiAB A₁ B : MvPolynomial (Fin n) ℝ) * chiAB A₂ B =
      ∏ i : Fin d, (f i + g i) := by
    rw [chiAB_def, chiAB_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [f, g]
    ring
  rw [hprod_eq, Finset.prod_add, map_sum]
  have hf_vars : ∀ i, (f i).vars ⊆ {A₁ i, A₂ i, B i} := by
    intro i
    dsimp only [f]
    refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (Finset.union_subset (by simp [vars_X]) (by simp [vars_X]))
    · exact (vars_pow _ _).trans (by simp [vars_X])
  have hvars_neg : ∀ P : MvPolynomial (Fin n) ℝ, (-P).vars ⊆ P.vars := fun P ↦ by
    rw [← neg_one_mul]
    refine (vars_mul _ _).trans (Finset.union_subset ?_ Subset.rfl)
    rw [← C_1, ← map_neg, vars_C]
    exact Finset.empty_subset _
  have hg_vars : ∀ i, (g i).vars ⊆ {A₁ i, A₂ i, B i} := by
    intro i
    dsimp only [g]
    rw [neg_mul]
    refine (hvars_neg _).trans ((vars_mul _ _).trans (Finset.union_subset (by simp [vars_X]) ?_))
    exact (vars_add_subset _ _).trans (Finset.union_subset (by simp [vars_X]) (by simp [vars_X]))
  have hnot_vars_fg : ∀ i₀ i, i ≠ i₀ → B i₀ ∉ (f i).vars ∧ B i₀ ∉ (g i).vars := by
    intro i₀ i hne
    have h1 : B i₀ ≠ A₁ i := fun h ↦ seqDisjoint_iff.mp hdisj₁ i i₀ h.symm
    have h2 : B i₀ ≠ A₂ i := fun h ↦ seqDisjoint_iff.mp hdisj₂ i i₀ h.symm
    have h3 : B i₀ ≠ B i := fun h ↦ hne (hB.injective h.symm)
    exact ⟨fun h ↦ by have := hf_vars i h; simp [h1, h2, h3] at this,
      fun h ↦ by have := hg_vars i h; simp [h1, h2, h3] at this⟩
  have hvanish : ∀ T ∈ (univ : Finset (Fin d)).powerset, T ≠ univ →
      centeredBernoulliExpectation n p
        ((∏ i ∈ T, f i) * (∏ i ∈ univ \ T, g i)) = 0 := by
    intro T _ hT
    have hne : (univ \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun h ↦ hT (Finset.eq_univ_iff_forall.mpr fun i ↦ h (Finset.mem_univ i))
    obtain ⟨i₀, hi₀⟩ := hne
    have hprod_g : ∏ i ∈ univ \ T, g i = g i₀ * ∏ i ∈ (univ \ T).erase i₀, g i :=
      (Finset.mul_prod_erase _ g hi₀).symm
    let Q := -(X (A₁ i₀) + X (A₂ i₀)) *
      ((∏ i ∈ T, f i) * ∏ i ∈ (univ \ T).erase i₀, g i)
    have hfactor : (∏ i ∈ T, f i) * (∏ i ∈ univ \ T, g i) = X (B i₀) * Q := by
      rw [hprod_g]
      dsimp only [g, Q]
      ring
    rw [hfactor]
    apply centeredBernoulliExpectation_X_mul_of_notMem_vars
    intro hmem
    rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h1 | h2
    · rcases Finset.mem_union.mp (vars_add_subset _ _ (hvars_neg _ h1)) with ha1 | ha2
      · simp [vars_X] at ha1; exact seqDisjoint_iff.mp hdisj₁ i₀ i₀ ha1.symm
      · simp [vars_X] at ha2; exact seqDisjoint_iff.mp hdisj₂ i₀ i₀ ha2.symm
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hf | hg
      · obtain ⟨i, hiT, hi_vars⟩ := Finset.mem_biUnion.mp (vars_prod (s := T) (f := f) hf)
        have hne_i : i ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp hi₀).2 (h ▸ hiT)
        exact (hnot_vars_fg i₀ i hne_i).1 hi_vars
      · obtain ⟨i, hiT, hi_vars⟩ := Finset.mem_biUnion.mp (vars_prod (f := g) hg)
        have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hiT).1
        exact (hnot_vars_fg i₀ i hne_i).2 hi_vars
  rw [Finset.sum_eq_single univ (fun T hT hne ↦ hvanish T hT hne) (by simp)]
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]
  rw [show (∏ i : Fin d, f i) = ∏ i ∈ (univ : Finset (Fin d)),
      (X (A₁ i) * X (A₂ i) + X (B i) ^ 2) from rfl]
  rw [Finset.prod_add, map_sum]
  have hterm : ∀ S : Finset (Fin d),
      centeredBernoulliExpectation n p
        ((∏ i ∈ S, (X (A₁ i) * X (A₂ i) : MvPolynomial (Fin n) ℝ)) *
          (∏ i ∈ univ \ S, (X (B i) ^ 2 : MvPolynomial (Fin n) ℝ))) =
        if S.image A₁ = S.image A₂ then (p * (1 - p)) ^ d else 0 := by
    intro S
    let m : Fin n →₀ ℕ :=
      (∑ i ∈ S, (Finsupp.single (A₁ i) 1 + Finsupp.single (A₂ i) 1)) +
        ∑ i ∈ univ \ S, Finsupp.single (B i) 2
    have hmon : (∏ i ∈ S, (X (A₁ i) * X (A₂ i) : MvPolynomial (Fin n) ℝ)) *
          (∏ i ∈ univ \ S, (X (B i) ^ 2 : MvPolynomial (Fin n) ℝ)) =
        monomial m 1 := by
      have hX_mon : ∀ (x : Fin n),
      (X x : MvPolynomial (Fin n) ℝ) = monomial (Finsupp.single x 1) 1 := fun _ ↦ rfl
      have h1 : ∀ T : Finset (Fin d),
          ∏ i ∈ T, (X (A₁ i) * X (A₂ i) : MvPolynomial (Fin n) ℝ) =
            monomial (∑ i ∈ T, (Finsupp.single (A₁ i) 1 + Finsupp.single (A₂ i) 1)) 1 := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert i T hi ih =>
          rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, hX_mon, hX_mon,
            monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
            add_comm (Finsupp.single (A₁ i) 1 + _)]
      have h2 : ∀ T : Finset (Fin d),
          ∏ i ∈ T, (X (B i) ^ 2 : MvPolynomial (Fin n) ℝ) =
            monomial (∑ i ∈ T, Finsupp.single (B i) 2) 1 := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert i T hi ih =>
          rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, pow_two, hX_mon,
            monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
            ← Finsupp.single_add, add_comm (Finsupp.single (B i) 2)]
      exact (congrArg₂ (· * ·) (h1 S) (h2 (univ \ S))).trans
        (by rw [monomial_mul_monomial, one_mul])
    rw [hmon]
    have hm_eval : ∀ v : Fin n, m v =
        (if v ∈ S.image A₁ then 1 else 0) + (if v ∈ S.image A₂ then 1 else 0) +
          (if v ∈ (univ \ S).image B then 2 else 0) := by
      have hsum_single : ∀ (T : Finset (Fin d)) (g : Fin d → Fin n) (c : ℕ) (v : Fin n),
          Function.Injective g →
          (∑ i ∈ T, Finsupp.single (g i) c) v = if v ∈ T.image g then c else 0 := by
        intro T g c v hg
        induction T using Finset.induction with
        | empty => simp
        | @insert i T hi ih =>
          rw [Finset.sum_insert hi, Finsupp.coe_add, Pi.add_apply, ih, Finset.image_insert,
            Finsupp.single_apply]
          by_cases hvi : g i = v
          · have hnot : v ∉ T.image g := fun h ↦ by
              obtain ⟨j, hjT, hjv⟩ := Finset.mem_image.mp h
              exact hi (hg (hvi.trans hjv.symm) ▸ hjT)
            simp [hvi, hnot]
          · have hne : v ≠ g i := Ne.symm hvi
            simp [hvi, hne]
      intro v
      dsimp only [m]
      rw [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.coe_add, Pi.add_apply]
      rw [hsum_single S A₁ 1 v hA₁, hsum_single S A₂ 1 v hA₂,
        hsum_single (univ \ S) B 2 v hB.injective]
    have hm_le2 : ∀ v, m v ≤ 2 := by
      intro v
      rw [hm_eval v]
      by_cases hBmem : v ∈ (univ \ S).image B
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hBmem
        have h1 : B i ∉ S.image A₁ := fun h ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact seqDisjoint_iff.mp hdisj₁ j i hj
        have h2 : B i ∉ S.image A₂ := fun h ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact seqDisjoint_iff.mp hdisj₂ j i hj
        simp [hBmem, h1, h2]
      · simp [hBmem]; split_ifs <;> omega
    have hiff : (∀ v, m v = 0 ∨ m v = 2) ↔ S.image A₁ = S.image A₂ := by
      constructor
      · intro hall
        ext v
        have hv := hall v
        rw [hm_eval v] at hv
        by_cases hBmem : v ∈ (univ \ S).image B
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hBmem
          have h1 : B i ∉ S.image A₁ := fun h ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact seqDisjoint_iff.mp hdisj₁ j i hj
          have h2 : B i ∉ S.image A₂ := fun h ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact seqDisjoint_iff.mp hdisj₂ j i hj
          simp [h1, h2]
        · simp only [hBmem, ↓reduceIte, add_zero] at hv
          by_cases h1 : v ∈ S.image A₁ <;> by_cases h2 : v ∈ S.image A₂ <;>
            simp [h1, h2] at hv ⊢
      · intro heq v
        rw [hm_eval v, heq]
        by_cases hBmem : v ∈ (univ \ S).image B
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hBmem
          have h2 : B i ∉ S.image A₂ := fun h ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact seqDisjoint_iff.mp hdisj₂ j i hj
          simp [hBmem, h2]
        · simp only [hBmem, ↓reduceIte, add_zero]
          by_cases h2 : v ∈ S.image A₂
          · simp only [eq_true h2, ↓reduceIte]; decide
          · simp only [eq_false h2, ↓reduceIte]; decide
    simp only [centeredBernoulliExpectation_monomial_le_two p hm_le2, hiff]
    by_cases heq : S.image A₁ = S.image A₂
    · simp only [heq, ↓reduceIte]
      congr 1
      have hcard : #{v : Fin n | m v = 2} = #S + #(univ \ S) := by
        have hset : univ.filter (fun v ↦ m v = 2) = S.image A₁ ∪ (univ \ S).image B := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          rw [hm_eval v, heq]
          by_cases hBmem : v ∈ (univ \ S).image B
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hBmem
            have h2 : B i ∉ S.image A₂ := fun h ↦ by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact seqDisjoint_iff.mp hdisj₂ j i hj
            simp [hBmem, h2]
          · simp [hBmem]; split_ifs <;> simp_all
        rw [hset, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ hA₁,
            Finset.card_image_of_injective _ hB.injective]
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
          exact seqDisjoint_iff.mp hdisj₁ i j hj.symm
      have hle : #S ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
      rw [hcard, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin]
      omega
    · simp only [heq, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.powerset_univ, mul_comm]

private noncomputable def walkList {d n : ℕ} (A₁ A₂ : Fin d → Fin n) :
    ℕ → Fin d → List (Fin d)
  | 0, j => [j]
  | k + 1, j =>
    if h : A₁ j ∈ univ.image A₂ then
      j :: walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp h))
    else [j]

private theorem walkList_nonempty {d n : ℕ} (A₁ A₂ : Fin d → Fin n) (k : ℕ) (j : Fin d) :
    walkList A₁ A₂ k j ≠ [] := by
  cases k with
  | zero => simp [walkList]
  | succ k =>
    dsimp [walkList]
    split_ifs <;> simp

private theorem walkList_head {d n : ℕ} (A₁ A₂ : Fin d → Fin n) (k : ℕ) (j : Fin d) :
    (walkList A₁ A₂ k j)[0]'(List.length_pos_of_ne_nil (walkList_nonempty A₁ A₂ k j)) = j := by
  cases k with
  | zero => simp [walkList]
  | succ k =>
    dsimp [walkList]
    split_ifs <;> simp

private theorem walkList_step {d n : ℕ} (A₁ A₂ : Fin d → Fin n) (k : ℕ) (j : Fin d)
    (r : ℕ) (hr : r + 1 < (walkList A₁ A₂ k j).length) :
    A₁ ((walkList A₁ A₂ k j)[r]'(by omega)) = A₂ ((walkList A₁ A₂ k j)[r + 1]'hr) := by
  induction k generalizing j r with
  | zero => simp [walkList] at hr
  | succ k ih =>
    by_cases hmem : A₁ j ∈ univ.image A₂
    · have hwalk : walkList A₁ A₂ (k + 1) j =
          j :: walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem)) := by
        simp [walkList, hmem]
      rcases r with _ | r
      · simp_rw [hwalk]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, walkList_head]
        exact (Classical.choose_spec (Finset.mem_image.mp hmem)).2.symm
      · have hr' :
            r + 1 < (walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem))).length := by
          simp only [hwalk, List.length_cons] at hr; omega
        have hih := ih (Classical.choose (Finset.mem_image.mp hmem)) r hr'
        simp_rw [hwalk]
        simpa only [List.getElem_cons_succ] using hih
    · have hwalk : walkList A₁ A₂ (k + 1) j = [j] := by simp [walkList, hmem]
      simp [hwalk] at hr

private theorem walkList_last_none {d n : ℕ} (A₁ A₂ : Fin d → Fin n) (k : ℕ) (j : Fin d)
    (hlen : (walkList A₁ A₂ k j).length ≤ k) :
    A₁ ((walkList A₁ A₂ k j)[(walkList A₁ A₂ k j).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (walkList_nonempty A₁ A₂ k j)) Nat.one_pos)) ∉
      univ.image A₂ := by
  induction k generalizing j with
  | zero =>
    have hpos := List.length_pos_of_ne_nil (walkList_nonempty A₁ A₂ 0 j)
    omega
  | succ k ih =>
    by_cases hmem : A₁ j ∈ univ.image A₂
    · have hwalk : walkList A₁ A₂ (k + 1) j =
          j :: walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem)) := by
        simp [walkList, hmem]
      have hlen' : (walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem))).length ≤ k := by
        simp only [hwalk, List.length_cons] at hlen; omega
      have hih := ih (Classical.choose (Finset.mem_image.mp hmem)) hlen'
      have hpos := List.length_pos_of_ne_nil
        (walkList_nonempty A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem)))
      simp_rw [hwalk]
      have hidx : (j :: walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem))).length - 1 =
          (walkList A₁ A₂ k (Classical.choose (Finset.mem_image.mp hmem))).length - 1 + 1 := by
        simp only [List.length_cons]; omega
      simp_rw [hidx, List.getElem_cons_succ]
      exact hih
    · have hwalk : walkList A₁ A₂ (k + 1) j = [j] := by simp [walkList, hmem]
      simp_rw [hwalk]
      simpa using hmem

private theorem walkList_nodup {d n : ℕ} {A₁ A₂ : Fin d → Fin n}
    (hA₁ : Function.Injective A₁)
    (k : ℕ) (j : Fin d) (hj : A₂ j ∉ univ.image A₁) :
    (walkList A₁ A₂ k j).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro r s hrs hs hget
  have hr : r < (walkList A₁ A₂ k j).length := by omega
  rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hs, Option.some.injEq] at hget
  have hstrong : ∀ t : ℕ, ∀ (r' s' : ℕ) (hr' : r' < (walkList A₁ A₂ k j).length)
      (hs' : s' < (walkList A₁ A₂ k j).length), r' < s' → r' = t →
      (walkList A₁ A₂ k j)[r']'hr' = (walkList A₁ A₂ k j)[s']'hs' → False := by
    intro t
    induction t with
    | zero =>
      intro r' s' hr' hs' hlt hr0 heq
      subst hr0
      have h0 := walkList_head A₁ A₂ k j
      have hstep := walkList_step A₁ A₂ k j (s' - 1) (by omega)
      have hs_eq : s' - 1 + 1 = s' := by omega
      simp_rw [hs_eq] at hstep
      rw [← heq, h0] at hstep
      exact hj (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hstep⟩)
    | succ t ih =>
      intro r' s' hr' hs' hlt hrt heq
      have hstep1 := walkList_step A₁ A₂ k j (r' - 1) (by omega)
      have hstep2 := walkList_step A₁ A₂ k j (s' - 1) (by omega)
      have hr_eq : r' - 1 + 1 = r' := by omega
      have hs_eq : s' - 1 + 1 = s' := by omega
      simp_rw [hr_eq] at hstep1
      simp_rw [hs_eq] at hstep2
      have heq' : (walkList A₁ A₂ k j)[r' - 1]'(by omega) =
          (walkList A₁ A₂ k j)[s' - 1]'(by omega) := by
        apply hA₁
        rw [hstep1, hstep2]
        exact congrArg A₂ heq
      exact ih (r' - 1) (s' - 1) (by omega) (by omega) (by omega) (by omega) heq'
  exact hstrong r r s hr hs hrs rfl hget

private theorem card_eq_insert_image_of_notMem {d n : ℕ} {A₁ A₂ : Fin d → Fin n}
    (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂)
    {x₁ : Fin n} (hx₁_in : x₁ ∈ univ.image A₂) (hx₁_out : x₁ ∉ univ.image A₁)
    (S_avail : Finset (Fin n)) (hS_avail : ∀ y, y ∈ univ.image A₁ \ univ.image A₂ → y ∈ S_avail)
    (hx₂_out : ∀ x₂ ∈ S_avail, x₂ ∉ univ.image A₂) :
    ∑ x₂ ∈ S_avail,
      #(univ.filter fun S' : Finset (Fin d) ↦ insert x₁ (S'.image A₁) = insert x₂ (S'.image A₂)) =
      #(univ.filter fun S' : Finset (Fin d) ↦ S'.image A₁ = S'.image A₂) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hx₁_in
  let L := walkList A₁ A₂ d j₀
  have hL_ne : L ≠ [] := walkList_nonempty A₁ A₂ d j₀
  have hL_nd : L.Nodup := walkList_nodup hA₁ d j₀ (hj₀ ▸ hx₁_out)
  have hL_len : L.length ≤ d := by
    have hle : L.toFinset.card ≤ (univ : Finset (Fin d)).card := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hL_nd, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hL_last := walkList_last_none A₁ A₂ d j₀ hL_len
  let j_end := L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos)
  let y_end := A₁ j_end
  have hy_out : y_end ∉ univ.image A₂ := hL_last
  have hy_in : y_end ∈ S_avail :=
    hS_avail y_end (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hy_out⟩)
  have hL_sub : ∀ {x₂ : Fin n} {S' : Finset (Fin d)}, x₂ ∉ univ.image A₂ →
      insert x₁ (S'.image A₁) = insert x₂ (S'.image A₂) →
      ∀ r : ℕ, (hr : r < L.length) → L[r]'hr ∈ S' := by
    intro x₂ S' hx₂ heq r
    induction r with
    | zero =>
      intro hr
      have h0 := walkList_head A₁ A₂ d j₀
      change L[0]'hr = j₀ at h0
      rw [h0]
      have hx₁_mem : x₁ ∈ insert x₂ (S'.image A₂) := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hx₁_mem with rfl | hx₁_s
      · exact absurd hx₁_in hx₂
      · obtain ⟨j, hjS, hj⟩ := Finset.mem_image.mp hx₁_s
        rwa [hA₂ (hj.trans hj₀.symm)] at hjS
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep := walkList_step A₁ A₂ d j₀ r hr
      change A₁ (L[r]'(by omega)) = A₂ (L[r + 1]'hr) at hstep
      have ha_mem : A₁ (L[r]'(by omega)) ∈ insert x₂ (S'.image A₂) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hprev)
      rcases Finset.mem_insert.mp ha_mem with hax | has
      · exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hstep.symm.trans hax⟩) hx₂
      · obtain ⟨j, hjS, hj⟩ := Finset.mem_image.mp has
        rwa [hA₂ (hj.trans hstep)] at hjS
  have hL_image : insert x₁ (L.toFinset.image A₁) = insert y_end (L.toFinset.image A₂) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro (rfl | ⟨j, ⟨r, hr, rfl⟩, rfl⟩)
      · exact Or.inr ⟨j₀, ⟨0, List.length_pos_of_ne_nil hL_ne, walkList_head A₁ A₂ d j₀⟩, hj₀⟩
      · by_cases hlast : r = L.length - 1
        · subst hlast; exact Or.inl rfl
        · have hr1 : r + 1 < (walkList A₁ A₂ d j₀).length := by
            change r + 1 < L.length; omega
          have hstep := walkList_step A₁ A₂ d j₀ r hr1
          exact Or.inr ⟨L[r + 1]'(by omega), ⟨r + 1, by omega, rfl⟩, hstep.symm⟩
    · rintro (rfl | ⟨j, ⟨r, hr, rfl⟩, rfl⟩)
      · exact Or.inr ⟨j_end, ⟨L.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos, rfl⟩, rfl⟩
      · rcases r with _ | r
        · have h0 := walkList_head A₁ A₂ d j₀
          change L[0]'hr = j₀ at h0
          rw [h0, hj₀]; exact Or.inl rfl
        · have hstep := walkList_step A₁ A₂ d j₀ r hr
          exact Or.inr ⟨L[r]'(by omega), ⟨r, by omega, rfl⟩, hstep⟩
  have hsum_single : ∑ x₂ ∈ S_avail,
      #(univ.filter fun S' : Finset (Fin d) ↦ insert x₁ (S'.image A₁) = insert x₂ (S'.image A₂)) =
      #(univ.filter fun S' : Finset (Fin d) ↦
        insert x₁ (S'.image A₁) = insert y_end (S'.image A₂)) := by
    refine Finset.sum_eq_single y_end (fun x₂ hx₂ hne ↦ ?_) (fun h ↦ absurd hy_in h)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S' _ heq
    have hj_end := hL_sub (hx₂_out x₂ hx₂) heq (L.length - 1)
      (Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos)
    have hy_mem : y_end ∈ insert x₂ (S'.image A₂) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj_end)
    rcases Finset.mem_insert.mp hy_mem with h | h
    · exact hne h.symm
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact hy_out (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
  rw [hsum_single]
  symm
  refine Finset.card_bij (fun S' _ ↦ S' ∪ L.toFinset) ?_ ?_ ?_
  · intro S' hS'
    have heqS := (Finset.mem_filter.mp hS').2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.image_union, Finset.image_union, ← Finset.union_insert, ← Finset.union_insert,
      hL_image, heqS]
  · intro S₁ hS₁ S₂ hS₂ heqU
    have hdisj : ∀ S' : Finset (Fin d), S'.image A₁ = S'.image A₂ → Disjoint S' L.toFinset := by
      intro S' heqS
      rw [Finset.disjoint_left]
      intro j hjS hjL
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hjL)
      have hback : ∀ t : ℕ, t < L.length → L[L.length - 1 - t]'(by omega) ∉ S' := by
        intro t
        induction t with
        | zero =>
          intro _ hj_mem
          have hmem : y_end ∈ S'.image A₂ := heqS ▸ Finset.mem_image_of_mem _ hj_mem
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
          exact hy_out (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj'⟩)
        | succ t ih =>
          intro ht hj_mem
          have hnot := ih (by omega)
          have hlt_step : L.length - 1 - (t + 1) + 1 < (walkList A₁ A₂ d j₀).length := by
            change L.length - 1 - (t + 1) + 1 < L.length; omega
          have hstep := walkList_step A₁ A₂ d j₀ (L.length - 1 - (t + 1)) hlt_step
          change A₁ (L[L.length - 1 - (t + 1)]'(by omega)) =
            A₂ (L[L.length - 1 - (t + 1) + 1]'(by omega)) at hstep
          have hidx : L.length - 1 - (t + 1) + 1 = L.length - 1 - t := by omega
          simp_rw [hidx] at hstep
          have hmem : A₁ (L[L.length - 1 - (t + 1)]'(by omega)) ∈ S'.image A₂ :=
            heqS ▸ Finset.mem_image_of_mem _ hj_mem
          obtain ⟨j', hj'S, hj'⟩ := Finset.mem_image.mp hmem
          rw [hA₂ (hj'.trans hstep)] at hj'S
          exact hnot hj'S
      have hle_t : L.length - 1 - (L.length - 1 - r) = r := by omega
      exact hback (L.length - 1 - r) (by omega) (by convert hjS)
    have hd1 := Finset.disjoint_left.mp (hdisj S₁ (Finset.mem_filter.mp hS₁).2)
    have hd2 := Finset.disjoint_left.mp (hdisj S₂ (Finset.mem_filter.mp hS₂).2)
    ext j
    by_cases hjL : j ∈ L.toFinset
    · constructor
      · intro h; exact absurd h (fun h1 ↦ hd1 h1 hjL)
      · intro h; exact absurd h (fun h2 ↦ hd2 h2 hjL)
    · have hmem := Finset.ext_iff.mp heqU j
      simp only [Finset.mem_union, hjL, or_false] at hmem
      exact hmem
  · intro T' hT'
    have heqT := (Finset.mem_filter.mp hT').2
    have hsub : L.toFinset ⊆ T' := by
      intro j hjL
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hjL)
      exact hL_sub hy_out heqT r hr
    refine ⟨T' \ L.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.sdiff_union_of_subset hsub⟩
    ext z
    have hL_not_sub : ∀ f : Fin d → Fin n, Function.Injective f →
        (T' \ L.toFinset).image f = T'.image f \ L.toFinset.image f := by
      intro f hf
      ext w
      simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨j, ⟨hjT, hjL⟩, rfl⟩
        exact ⟨⟨j, hjT, rfl⟩, fun ⟨j', hjL', hj'⟩ ↦ hjL (hf hj' ▸ hjL')⟩
      · rintro ⟨⟨j, hjT, rfl⟩, hjL⟩
        exact ⟨j, ⟨hjT, fun hjL' ↦ hjL ⟨j, hjL', rfl⟩⟩, rfl⟩
    rw [hL_not_sub A₁ hA₁, hL_not_sub A₂ hA₂]
    simp only [Finset.mem_sdiff]
    have hzT := Finset.ext_iff.mp heqT z
    have hzL := Finset.ext_iff.mp hL_image z
    simp only [Finset.mem_insert] at hzT hzL
    have hx₁_L : x₁ ∈ L.toFinset.image A₂ :=
      Finset.mem_image.mpr ⟨j₀, List.mem_toFinset.mpr
        (List.mem_iff_getElem.mpr ⟨0, List.length_pos_of_ne_nil hL_ne, walkList_head A₁ A₂ d j₀⟩),
        hj₀⟩
    have hy_L : y_end ∈ L.toFinset.image A₁ :=
      Finset.mem_image.mpr ⟨j_end, List.mem_toFinset.mpr
        (List.mem_iff_getElem.mpr ⟨L.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos, rfl⟩),
        rfl⟩
    constructor
    · rintro ⟨hz1, hzL1⟩
      have hne_x1 : z ≠ x₁ := by
        rintro rfl
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz1
        exact hx₁_out (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      have hz2 : z = y_end ∨ z ∈ T'.image A₂ := hzT.mp (Or.inr hz1)
      rcases hz2 with rfl | hz2
      · exact absurd hy_L hzL1
      · refine ⟨hz2, fun hzL2 ↦ ?_⟩
        rcases hzL.mpr (Or.inr hzL2) with hzx | hzL1'
        · exact hne_x1 hzx
        · exact hzL1 hzL1'
    · rintro ⟨hz2, hzL2⟩
      have hne_y : z ≠ y_end := by
        rintro rfl
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz2
        exact hy_out (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      have hz1 : z = x₁ ∨ z ∈ T'.image A₁ := hzT.mpr (Or.inr hz2)
      rcases hz1 with rfl | hz1
      · exact absurd hx₁_L hzL2
      · refine ⟨hz1, fun hzL1 ↦ ?_⟩
        rcases hzL.mp (Or.inr hzL1) with hzy | hzL2'
        · exact hne_y hzy
        · exact hzL2 hzL2'

public theorem isExchangeable_bernoulliExpectation (n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsExchangeable (bernoulliExpectation n p) where
  map_one := by
    rw [bernoulliExpectation_apply]
    simp_rw [map_one, mul_one]
    have h := bernoulliExpectation_prod_bool n p (fun _ _ ↦ 1)
    simp only [Finset.prod_const_one, mul_one, ite_self] at h
    have hsum1 : ∏ _i : Fin n, (p + (1 - p)) = 1 := by simp
    rw [hsum1] at h
    exact h
  map_rename σ P := by
    rw [bernoulliExpectation_apply, bernoulliExpectation_apply]
    refine Finset.sum_bij (fun S _ ↦ S.image σ.symm) (fun _ _ ↦ Finset.mem_univ _)
      (fun S₁ _ S₂ _ h ↦ by
        ext i
        have := Finset.ext_iff.mp h (σ.symm i)
        simpa [Finset.mem_image] using this)
      (fun T _ ↦ ⟨T.image σ, Finset.mem_univ _, by ext i; simp [Finset.mem_image]⟩)
      (fun S _ ↦ ?_)
    rw [Finset.card_image_of_injective _ σ.symm.injective, aeval_rename]
    congr 1
    refine congrArg (fun f ↦ aeval f P) (funext fun i ↦ ?_)
    simp [Finset.mem_image, Equiv.symm_apply_eq]
  sq_nonneg P := by
    rw [bernoulliExpectation_apply]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    rw [map_pow]
    refine mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))
      (sq_nonneg _)

private theorem sum_card_image_eq_cB {d n : ℕ} {B : Fin d → Fin n} (hB : IsTopSet B) :
    (∑ A₁ ∈ lowerSeqs B, ∑ A₂ ∈ lowerSeqs B,
      #(univ.filter fun S : Finset (Fin d) ↦ S.image A₁ = S.image A₂) : ℝ) =
      (2 : ℝ) ^ d * (cB B : ℝ) := by
  induction d with
  | zero =>
    have hls : lowerSeqs B = {Fin.elim0} := by
      ext A
      simp only [mem_lowerSeqs, Finset.mem_singleton, funext_iff, Fin.forall_fin_zero, iff_true]
      exact ⟨fun i _ _ ↦ Fin.elim0 i, seqDisjoint_iff.mpr fun i _ ↦ Fin.elim0 i,
        seqLT_iff.mpr fun i ↦ Fin.elim0 i⟩
    have hB0 : B = stdTop (Nat.zero_le n) := funext fun j ↦ j.elim0
    rw [hls, hB0, cB_stdTop (Nat.zero_le n)]
    simp only [Finset.sum_singleton, pow_zero, Rat.cast_one, mul_one]
    have hcard0 : (#(univ.filter fun _ : Finset (Fin 0) ↦ True) : ℝ) = 1 := by norm_num
    exact hcard0
  | succ d ih =>
    let B' : Fin d → Fin n := fun i ↦ B i.castSucc
    have hB' : IsTopSet B' := isTopSet_iff.mpr
      ⟨fun i j hij ↦ (isTopSet_def.mp hB).1 (Fin.castSucc_lt_castSucc_iff.mpr hij),
       fun i ↦ hB.two_mul_add_one_le i.castSucc⟩
    let S_avail (A' : Fin d → Fin n) : Finset (Fin n) :=
      univ.filter fun x ↦ x < B (Fin.last d) ∧ x ∉ univ.image B ∧ x ∉ univ.image A'
    have hS_avail_card : ∀ A' ∈ lowerSeqs B',
        #(S_avail A') = (B (Fin.last d) : ℕ) - 2 * d := by
      intro A' hA'
      obtain ⟨hA'inj, hA'disj, hA'lt⟩ := mem_lowerSeqs.mp hA'
      let ltSet : Finset (Fin n) := univ.filter fun x ↦ x < B (Fin.last d)
      let badSet : Finset (Fin n) := univ.image B' ∪ univ.image A'
      have hsub : badSet ⊆ ltSet := by
        intro x hx
        simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hx with hxB | hxA
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
          exact (isTopSet_def.mp hB).1 (Fin.castSucc_lt_last i)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
          exact (seqLT_iff.mp hA'lt i).trans ((isTopSet_def.mp hB).1 (Fin.castSucc_lt_last i))
      have hdisj_bad : Disjoint (univ.image B') (univ.image A') := by
        rw [Finset.disjoint_left]
        intro x hxB hxA
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxA
        exact seqDisjoint_iff.mp hA'disj j i hj
      have hbad_card : #badSet = 2 * d := by
        rw [Finset.card_union_of_disjoint hdisj_bad,
          Finset.card_image_of_injective _ (isTopSet_def.mp hB').1.injective,
          Finset.card_image_of_injective _ hA'inj,
          Finset.card_univ, Fintype.card_fin]
        omega
      have hlt_card : #ltSet = (B (Fin.last d) : ℕ) := by
        rw [← Finset.card_range (B (Fin.last d) : ℕ)]
        refine Finset.card_bij (fun x _ ↦ (x : ℕ)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_range]
          exact Fin.lt_def.mp (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, hm.trans (B (Fin.last d)).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hm⟩, rfl⟩
      have hS_eq : S_avail A' = ltSet \ badSet := by
        ext x
        simp only [S_avail, ltSet, badSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_image, not_or]
        constructor
        · rintro ⟨hlt, hnotB, hnotA⟩
          exact ⟨hlt, ⟨fun ⟨i, hi⟩ ↦ hnotB ⟨i.castSucc, hi⟩, hnotA⟩⟩
        · rintro ⟨hlt, ⟨hnotB', hnotA⟩⟩
          refine ⟨hlt, ?_, hnotA⟩
          rintro ⟨i, rfl⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact hnotB' ⟨j, rfl⟩
          · exact lt_irrefl _ hlt
      rw [hS_eq, Finset.card_sdiff_of_subset hsub, hlt_card, hbad_card]
    have hsplit : ∀ (f : (Fin (d + 1) → Fin n) → ℝ),
        ∑ A ∈ lowerSeqs B, f A =
          ∑ A' ∈ lowerSeqs B', ∑ x ∈ S_avail A', f (Fin.snoc A' x) := by
      intro f
      have hsig : ∑ A' ∈ lowerSeqs B', ∑ x ∈ S_avail A', f (Fin.snoc A' x) =
          ∑ p ∈ (lowerSeqs B').sigma S_avail, f (Fin.snoc p.1 p.2) :=
        (Finset.sum_sigma (lowerSeqs B') S_avail (fun p ↦ f (Fin.snoc p.1 p.2))).symm
      rw [hsig]
      refine Finset.sum_bij'
        (fun A _ ↦ ⟨fun i ↦ A i.castSucc, A (Fin.last d)⟩)
        (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAinj, hAdisj, hAlt⟩ := mem_lowerSeqs.mp hA
        rw [Finset.mem_sigma, mem_lowerSeqs]
        dsimp only [S_avail]
        rw [Finset.mem_filter]
        refine ⟨⟨fun i j hij ↦ Fin.castSucc_injective d (hAinj hij),
          seqDisjoint_iff.mpr fun i j ↦ seqDisjoint_iff.mp hAdisj i.castSucc j.castSucc,
          seqLT_iff.mpr fun i ↦ seqLT_iff.mp hAlt i.castSucc⟩,
          Finset.mem_univ _, seqLT_iff.mp hAlt (Fin.last d), ?_, ?_⟩
        · intro hBmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hBmem
          exact seqDisjoint_iff.mp hAdisj (Fin.last d) i hi.symm
        · intro hAmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hAmem
          exact Fin.castSucc_ne_last i (hAinj hi)
      · intro ⟨A', x⟩ hp
        rw [Finset.mem_sigma, mem_lowerSeqs] at hp
        dsimp only [S_avail] at hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨⟨hA'inj, hA'disj, hA'lt⟩, _, hlt, hnotB, hnotA'⟩
        rw [mem_lowerSeqs]
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij' ↦ ?_) j
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij'
            exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j')) (hij' ▸ hnotA')
          · refine Fin.lastCases (fun hij' ↦ ?_) (fun j' hij' ↦ ?_) j
            · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij'
              exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i')) (hij' ▸ hnotA')
            · simp only [Fin.snoc_castSucc] at hij'
              exact congrArg Fin.castSucc (hA'inj hij')
        · rw [seqDisjoint_iff]
          intro i j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp only [Fin.snoc_last]
            intro heq
            exact hnotB (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
          · simp only [Fin.snoc_castSucc]
            refine Fin.lastCases ?_ (fun j' ↦ seqDisjoint_iff.mp hA'disj i' j') j
            intro heq
            have h1 := seqLT_iff.mp hA'lt i'
            have h2 := (isTopSet_def.mp hB).1 (Fin.castSucc_lt_last i')
            rw [heq] at h1
            exact absurd (h1.trans h2) (lt_irrefl _)
        · rw [seqLT_iff]
          intro i
          refine Fin.lastCases (by simpa using hlt)
            (fun i' ↦ by simpa using seqLT_iff.mp hA'lt i') i
      · intro A _; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      · intro ⟨A', x⟩ _; ext i
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      · intro A _; congr 1; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    have hcard_split : ∀ (A₁' A₂' : Fin d → Fin n) (x₁ x₂ : Fin n),
        x₁ ∉ univ.image A₁' → x₂ ∉ univ.image A₂' →
        (#(univ.filter fun S : Finset (Fin (d + 1)) ↦
            S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) : ℝ) =
          (#(univ.filter fun S' : Finset (Fin d) ↦ S'.image A₁' = S'.image A₂') : ℝ) +
          (#(univ.filter fun S' : Finset (Fin d) ↦
            insert x₁ (S'.image A₁') = insert x₂ (S'.image A₂')) : ℝ) := by
      intro A₁' A₂' x₁ x₂ hx₁ hx₂
      let P1 := univ.filter fun S : Finset (Fin (d + 1)) ↦
        Fin.last d ∉ S ∧ S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)
      let P2 := univ.filter fun S : Finset (Fin (d + 1)) ↦
        Fin.last d ∈ S ∧ S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)
      have hU : (univ.filter fun S : Finset (Fin (d + 1)) ↦
          S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) = P1 ∪ P2 := by
        ext S
        simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      rw [hU, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      congr 1
      · congr 1
        refine Finset.card_bij (fun S _ ↦ Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S)
          ?_ ?_ ?_
        · intro S hS
          obtain ⟨_, hnot, heq⟩ := Finset.mem_filter.mp hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have himg : ∀ (A' : Fin d → Fin n) (x : Fin n),
              S.image (Fin.snoc A' x) =
                (Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S).image A' := by
            intro A' x
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hjS, rfl⟩
              revert hjS
              refine Fin.lastCases (fun h ↦ absurd h hnot) (fun i hi ↦ ⟨i, hi, ?_⟩) j
              simp [Fin.snoc_castSucc]
            · rintro ⟨i, hiS, rfl⟩
              exact ⟨i.castSucc, hiS, by simp [Fin.snoc_castSucc]⟩
          rw [himg A₁' x₁, himg A₂' x₂] at heq
          exact heq
        · intro S₁ hS₁ S₂ hS₂ h
          have hn1 := (Finset.mem_filter.mp hS₁).2.1
          have hn2 := (Finset.mem_filter.mp hS₂).2.1
          ext j
          refine Fin.lastCases (by simp [hn1, hn2]) (fun i ↦ ?_) j
          have := Finset.ext_iff.mp h i
          simpa using this
        · intro S' hS'
          let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
          refine ⟨S'.map emb, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [Finset.mem_map]
              rintro ⟨i, _, hi⟩
              exact Fin.castSucc_ne_last i hi
            · have himg : ∀ (A' : Fin d → Fin n) (x : Fin n),
                  (S'.map emb).image (Fin.snoc A' x) = S'.image A' := by
                intro A' x; ext y
                simp only [Finset.mem_image, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by simp⟩
                · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, Fin.snoc_castSucc _ _ _⟩
              rw [himg, himg]
              exact (Finset.mem_filter.mp hS').2
          · ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_map, emb,
              Function.Embedding.coeFn_mk, true_and]
            exact ⟨fun ⟨j, hj, h⟩ ↦ Fin.castSucc_injective d h ▸ hj, fun h ↦ ⟨i, h, rfl⟩⟩
      · congr 1
        refine Finset.card_bij (fun S _ ↦ Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S)
          ?_ ?_ ?_
        · intro S hS
          obtain ⟨_, hmem, heq⟩ := Finset.mem_filter.mp hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have himg : ∀ (A' : Fin d → Fin n) (x : Fin n),
              S.image (Fin.snoc A' x) =
                insert x ((Finset.univ.filter fun i : Fin d ↦ i.castSucc ∈ S).image A') := by
            intro A' x
            ext y
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨j, hjS, rfl⟩
              revert hjS
              refine Fin.lastCases (fun _ ↦ Or.inl (by simp))
                (fun i hi ↦ Or.inr ⟨i, hi, ?_⟩) j
              simp [Fin.snoc_castSucc]
            · rintro (rfl | ⟨i, hiS, rfl⟩)
              · exact ⟨Fin.last d, hmem, by simp⟩
              · exact ⟨i.castSucc, hiS, by simp [Fin.snoc_castSucc]⟩
          rw [himg A₁' x₁, himg A₂' x₂] at heq
          exact heq
        · intro S₁ hS₁ S₂ hS₂ h
          have hm1 := (Finset.mem_filter.mp hS₁).2.1
          have hm2 := (Finset.mem_filter.mp hS₂).2.1
          ext j
          refine Fin.lastCases (by simp [hm1, hm2]) (fun i ↦ ?_) j
          have := Finset.ext_iff.mp h i
          simpa using this
        · intro S' hS'
          let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
          refine ⟨insert (Fin.last d) (S'.map emb), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
            have himg : ∀ (A' : Fin d → Fin n) (x : Fin n),
                (insert (Fin.last d) (S'.map emb)).image (Fin.snoc A' x) =
                  insert x (S'.image A') := by
              intro A' x; ext y
              simp only [Finset.image_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_map,
                emb, Function.Embedding.coeFn_mk, Fin.snoc_last]
              constructor
              · rintro (rfl | ⟨j, ⟨i, hi, rfl⟩, rfl⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨i, hi, by simp⟩
              · rintro (rfl | ⟨i, hi, rfl⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨i.castSucc, ⟨i, hi, rfl⟩, Fin.snoc_castSucc _ _ _⟩
            rw [himg, himg]
            exact (Finset.mem_filter.mp hS').2
          · ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_map, emb, Function.Embedding.coeFn_mk, true_and]
            constructor
            · rintro (h | ⟨j, hj, hij⟩)
              · exact absurd h (Fin.castSucc_ne_last i)
              · exact Fin.castSucc_injective d hij ▸ hj
            · intro hi; exact Or.inr ⟨i, hi, rfl⟩
    have hinner : ∀ A₁' ∈ lowerSeqs B', ∀ A₂' ∈ lowerSeqs B',
        (∑ x₁ ∈ S_avail A₁', ∑ x₂ ∈ S_avail A₂',
          (#(univ.filter fun S : Finset (Fin (d + 1)) ↦
            S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) : ℝ)) =
        (((B (Fin.last d) : ℕ) - 2 * d : ℝ) * (((B (Fin.last d) : ℕ) - 2 * d : ℝ) + 1)) *
          (#(univ.filter fun S' : Finset (Fin d) ↦ S'.image A₁' = S'.image A₂') : ℝ) := by
      intro A₁' hA₁' A₂' hA₂'
      obtain ⟨hA₁'inj, hA₁'disj, hA₁'lt⟩ := mem_lowerSeqs.mp hA₁'
      obtain ⟨hA₂'inj, hA₂'disj, hA₂'lt⟩ := mem_lowerSeqs.mp hA₂'
      let N : ℝ := #(univ.filter fun S' : Finset (Fin d) ↦ S'.image A₁' = S'.image A₂')
      have hterm : ∀ x₁ ∈ S_avail A₁', ∀ x₂ ∈ S_avail A₂',
          (#(univ.filter fun S : Finset (Fin (d + 1)) ↦
            S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) : ℝ) =
            N + (#(univ.filter fun S' : Finset (Fin d) ↦
              insert x₁ (S'.image A₁') = insert x₂ (S'.image A₂')) : ℝ) := by
        intro x₁ hx₁ x₂ hx₂
        exact hcard_split A₁' A₂' x₁ x₂ (Finset.mem_filter.mp hx₁).2.2.2
          (Finset.mem_filter.mp hx₂).2.2.2
      have hsum2 : ∀ x₁ ∈ S_avail A₁',
          (∑ x₂ ∈ S_avail A₂', (#(univ.filter fun S' : Finset (Fin d) ↦
            insert x₁ (S'.image A₁') = insert x₂ (S'.image A₂')) : ℝ)) = N := by
        intro x₁ hx₁
        have hx₁_filt := (Finset.mem_filter.mp hx₁).2
        by_cases hx₁_in : x₁ ∈ univ.image A₂'
        · have hnat := card_eq_insert_image_of_notMem hA₁'inj hA₂'inj hx₁_in hx₁_filt.2.2
            (S_avail A₂')
            (fun y hy ↦ by
              obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy1
              dsimp only [S_avail]
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _,
                (seqLT_iff.mp hA₁'lt i).trans ((isTopSet_def.mp hB).1 (Fin.castSucc_lt_last i)),
                ?_, hy2⟩
              intro hBmem
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hBmem
              revert hj
              refine Fin.lastCases (fun h ↦ ?_)
                (fun j' hj' ↦ seqDisjoint_iff.mp hA₁'disj i j' hj'.symm) j
              have hlt := seqLT_iff.mp hA₁'lt i
              rw [← h] at hlt
              exact absurd (hlt.trans ((isTopSet_def.mp hB).1 (Fin.castSucc_lt_last i)))
                (lt_irrefl _))
            (fun x₂ hx₂ ↦ (Finset.mem_filter.mp hx₂).2.2.2)
          dsimp only [N]
          exact_mod_cast hnat
        · have hx₁_S2 : x₁ ∈ S_avail A₂' := by
            dsimp only [S_avail]
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hx₁_filt.1, hx₁_filt.2.1, hx₁_in⟩
          rw [← Finset.add_sum_erase _ _ hx₁_S2]
          have hself : (#(univ.filter fun S' : Finset (Fin d) ↦
              insert x₁ (S'.image A₁') = insert x₁ (S'.image A₂')) : ℝ) = N := by
            dsimp only [N]
            congr 1
            congr 1
            ext S'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; ext y
              by_cases hy : y = x₁
              · subst hy; constructor <;> intro hyS
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
                  exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hx₁_filt.2.2
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
                  exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hx₁_in
              · have := Finset.ext_iff.mp h y
                simpa [Finset.mem_insert, hy] using this
            · intro h; rw [h]
          have hzero : ∑ x₂ ∈ (S_avail A₂').erase x₁, (#(univ.filter fun S' : Finset (Fin d) ↦
              insert x₁ (S'.image A₁') = insert x₂ (S'.image A₂')) : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun x₂ hx₂ ↦ ?_
            have hne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂).1
            have hfilt : (univ.filter fun S' : Finset (Fin d) ↦
                insert x₁ (S'.image A₁') = insert x₂ (S'.image A₂')) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro S' _ heq
              have hmem : x₁ ∈ insert x₂ (S'.image A₂') := heq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hmem with rfl | hmem
              · exact hne rfl
              · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
                exact hx₁_in (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
            simp [hfilt]
          rw [hself, hzero, add_zero]
      calc (∑ x₁ ∈ S_avail A₁', ∑ x₂ ∈ S_avail A₂',
            (#(univ.filter fun S : Finset (Fin (d + 1)) ↦
              S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) : ℝ))
          = ∑ x₁ ∈ S_avail A₁', ∑ x₂ ∈ S_avail A₂',
              (N + (#(univ.filter fun S' : Finset (Fin d) ↦
                insert x₁ (S'.image A₁') = insert x₂ (S'.image A₂')) : ℝ)) := by
            refine Finset.sum_congr rfl fun x₁ hx₁ ↦ Finset.sum_congr rfl fun x₂ hx₂ ↦
              hterm x₁ hx₁ x₂ hx₂
        _ = ∑ x₁ ∈ S_avail A₁', ((#(S_avail A₂') : ℝ) * N + N) := by
            refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsum2 x₁ hx₁]
        _ = (#(S_avail A₁') : ℝ) * ((#(S_avail A₂') : ℝ) * N + N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((B (Fin.last d) : ℕ) - 2 * d : ℝ) *
              (((B (Fin.last d) : ℕ) - 2 * d : ℝ) + 1)) * N := by
            rw [hS_avail_card A₁' hA₁', hS_avail_card A₂' hA₂']
            have hle : 2 * d ≤ (B (Fin.last d) : ℕ) := by
              have := hB.two_mul_add_one_le (Fin.last d); simp at this; omega
            rw [Nat.cast_sub hle]; push_cast; ring
    rw [hsplit]
    simp_rw [hsplit]
    calc ∑ A₁' ∈ lowerSeqs B', ∑ x₁ ∈ S_avail A₁', ∑ A₂' ∈ lowerSeqs B', ∑ x₂ ∈ S_avail A₂',
            (#(univ.filter fun S : Finset (Fin (d + 1)) ↦
              S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) : ℝ)
        = ∑ A₁' ∈ lowerSeqs B', ∑ A₂' ∈ lowerSeqs B', ∑ x₁ ∈ S_avail A₁', ∑ x₂ ∈ S_avail A₂',
            (#(univ.filter fun S : Finset (Fin (d + 1)) ↦
              S.image (Fin.snoc A₁' x₁) = S.image (Fin.snoc A₂' x₂)) : ℝ) := by
          refine Finset.sum_congr rfl fun A₁' _ ↦ Finset.sum_comm
      _ = ∑ A₁' ∈ lowerSeqs B', ∑ A₂' ∈ lowerSeqs B',
            ((((B (Fin.last d) : ℕ) - 2 * d : ℝ) *
              (((B (Fin.last d) : ℕ) - 2 * d : ℝ) + 1)) *
              (#(univ.filter fun S' : Finset (Fin d) ↦ S'.image A₁' = S'.image A₂') : ℝ)) := by
          refine Finset.sum_congr rfl fun A₁' hA₁' ↦ Finset.sum_congr rfl fun A₂' hA₂' ↦
            hinner A₁' hA₁' A₂' hA₂'
      _ = (((B (Fin.last d) : ℕ) - 2 * d : ℝ) *
            (((B (Fin.last d) : ℕ) - 2 * d : ℝ) + 1)) *
            (∑ A₁' ∈ lowerSeqs B', ∑ A₂' ∈ lowerSeqs B',
              (#(univ.filter fun S' : Finset (Fin d) ↦ S'.image A₁' = S'.image A₂') : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ = (((B (Fin.last d) : ℕ) - 2 * d : ℝ) *
            (((B (Fin.last d) : ℕ) - 2 * d : ℝ) + 1)) * ((2 : ℝ) ^ d * (cB B' : ℝ)) := by
          rw [ih hB']
      _ = (2 : ℝ) ^ (d + 1) * (cB B : ℝ) := by
          rw [cB_eq_prod_choose hB, cB_eq_prod_choose hB', Fin.prod_univ_castSucc]
          push_cast
          have hle : 2 * d ≤ (B (Fin.last d) : ℕ) := by
            have := hB.two_mul_add_one_le (Fin.last d); simp at this; omega
          have hle1 : 2 * d ≤ (B (Fin.last d) : ℕ) + 1 := by omega
          have hc : (((B (Fin.last d) : ℕ) + 1 - 2 * d).choose 2 : ℝ) =
              (((B (Fin.last d) : ℕ) : ℝ) + 1 - 2 * d) *
                (((B (Fin.last d) : ℕ) : ℝ) - 2 * d) / 2 := by
            have hdvd : 2 ∣ ((B (Fin.last d) : ℕ) + 1 - 2 * d) *
                (((B (Fin.last d) : ℕ) + 1 - 2 * d) - 1) :=
              (Nat.even_mul_pred_self _).two_dvd
            have hmul : 2 * ((B (Fin.last d) : ℕ) + 1 - 2 * d).choose 2 =
                ((B (Fin.last d) : ℕ) + 1 - 2 * d) * (((B (Fin.last d) : ℕ) + 1 - 2 * d) - 1) := by
              rw [Nat.choose_two_right, Nat.mul_div_cancel' hdvd]
            have hmulR : (2 : ℝ) * (((B (Fin.last d) : ℕ) + 1 - 2 * d).choose 2 : ℝ) =
                (((B (Fin.last d) : ℕ) : ℝ) + 1 - 2 * d) *
                  (((B (Fin.last d) : ℕ) : ℝ) - 2 * d) := by
              have hcast : (2 : ℝ) * (((B (Fin.last d) : ℕ) + 1 - 2 * d).choose 2 : ℝ) =
                  (((B (Fin.last d) : ℕ) + 1 - 2 * d : ℕ) : ℝ) *
                    ((((B (Fin.last d) : ℕ) + 1 - 2 * d) - 1 : ℕ) : ℝ) := by
                exact_mod_cast hmul
              rw [hcast, show ((B (Fin.last d) : ℕ) + 1 - 2 * d) - 1 =
                  (B (Fin.last d) : ℕ) - 2 * d by omega, Nat.cast_sub hle1, Nat.cast_sub hle]
              push_cast; ring
            linarith
          simp only [B', Fin.val_castSucc] at hc ⊢
          rw [hc]
          ring

public theorem bernoulliExpectation_chiB_sq {d n : ℕ} {B : Fin d → Fin n} (hB : IsTopSet B)
    (p : ℝ) :
    bernoulliExpectation n p ((chiB B) ^ 2) = (2 * p * (1 - p)) ^ d * (cB B : ℝ) := by
  rw [sq, chiB_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  have hterm : ∀ A₁ ∈ lowerSeqs B, ∀ A₂ ∈ lowerSeqs B,
      bernoulliExpectation n p (chiAB A₁ B * chiAB A₂ B) =
        (#(univ.filter fun S : Finset (Fin d) ↦ S.image A₁ = S.image A₂) : ℝ) *
          (p * (1 - p)) ^ d := by
    intro A₁ hA₁ A₂ hA₂
    obtain ⟨hA₁inj, hA₁disj, _⟩ := mem_lowerSeqs.mp hA₁
    obtain ⟨hA₂inj, hA₂disj, _⟩ := mem_lowerSeqs.mp hA₂
    rw [← centeredBernoulliExpectation_eq_bernoulliExpectation_of_rename_shift]
    · rw [mul_comm _ ((p * (1 - p)) ^ d)]
      exact centeredBernoulliExpectation_chiAB_prod p (isTopSet_def.mp hB).1
        hA₁inj hA₂inj hA₁disj hA₂disj
    · rw [map_mul, shift_invariant_chiAB p A₁ B, shift_invariant_chiAB p A₂ B]
  calc ∑ A₁ ∈ lowerSeqs B, ∑ A₂ ∈ lowerSeqs B,
        bernoulliExpectation n p (chiAB A₁ B * chiAB A₂ B)
      = ∑ A₁ ∈ lowerSeqs B, ∑ A₂ ∈ lowerSeqs B,
          (#(univ.filter fun S : Finset (Fin d) ↦ S.image A₁ = S.image A₂) : ℝ) *
            (p * (1 - p)) ^ d := by
        refine Finset.sum_congr rfl fun A₁ hA₁ ↦
          Finset.sum_congr rfl fun A₂ hA₂ ↦ hterm A₁ hA₁ A₂ hA₂
    _ = (∑ A₁ ∈ lowerSeqs B, ∑ A₂ ∈ lowerSeqs B,
          (#(univ.filter fun S : Finset (Fin d) ↦ S.image A₁ = S.image A₂) : ℝ)) *
          (p * (1 - p)) ^ d := by
        simp_rw [← Finset.sum_mul]
    _ = ((2 : ℝ) ^ d * (cB B : ℝ)) * (p * (1 - p)) ^ d := by
        rw [sum_card_image_eq_cB hB]
    _ = (2 * p * (1 - p)) ^ d * (cB B : ℝ) := by
        rw [mul_right_comm ((2 : ℝ) ^ d), ← mul_pow]
        ring_nf

end PrivateBernoulli

end Papers.arxiv_1406_0142
