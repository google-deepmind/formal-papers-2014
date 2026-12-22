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
public import Papers.arxiv_1406_0142.NormsBernoulli
public import Papers.arxiv_1406_0142.Orthogonal
public import Papers.arxiv_1406_0142.TopSets
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norms of Young's Basis, Moments, and Averaging (Theorem 3.2, Lemmas 3.3–3.4)

This file proves:
- **Theorem 3.2** (`thm:norms`): for any top set `B : Fin d → Fin n` and any exchangeable
  expectation `E`, `E (chiB B ^ 2) = cB B * E (chiB (stdTop h) ^ 2)`, along with the explicit
  formula under `sliceExpectation n k`.
- **Definition 3.1** (`def:expansion`) & **Lemma 3.3** (`lem:moments`): Young–Fourier expansion
  `f = ∑ hat f B • chiB B`, coefficient formula, expectation, variance, and `L^2` norm.
- **Lemma 3.4** (`lem:averaging`): averaging a harmonic multilinear polynomial over permutations
  of the first `m` coordinates kills all terms `chiB B` whose top set `B` meets `{0, ..., m - 1}`.
-/

namespace Papers.arxiv_1406_0142

open MvPolynomial Finset
open scoped Nat

section PrivateHelpers

private noncomputable def stdMonomial (n d k : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∏ i : Fin (d - k),
    if h : (i : ℕ) < n then (X ⟨i, h⟩ : MvPolynomial (Fin n) ℝ) ^ 2 else 1) *
  (∏ j : Fin (2 * k),
    if h : d - k + j < n then (X ⟨d - k + j, h⟩ : MvPolynomial (Fin n) ℝ) else 1)

private theorem sum_finsupp_single {n : ℕ} (s : Finset (Fin n)) (c : ℕ) (v : Fin n) :
    (∑ x ∈ s, Finsupp.single x c) v = if v ∈ s then c else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hv : v = a
    · subst hv; simp [ha]
    · simp [hv, Ne.symm hv]

private theorem prod_monomial_single {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n) (c : ℕ) :
    ∏ x ∈ s, ((X (f x) : MvPolynomial (Fin n) ℝ) ^ c) =
      monomial (∑ x ∈ s, Finsupp.single (f x) c) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hx : (X (f a) : MvPolynomial (Fin n) ℝ) ^ c = monomial (Finsupp.single (f a) c) 1 := by
      rw [monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul]
    rw [hx, monomial_mul_monomial, mul_one]

private theorem bernoulliExpectation_stdMonomial {n d k : ℕ} (hk : k ≤ d) (hd : 2 * d ≤ n)
    (p : ℝ) :
    bernoulliExpectation n p (stdMonomial n d k) = p ^ (d + k) := by
  let S2 : Finset (Fin n) := Finset.univ.image fun i : Fin (d - k) ↦ ⟨i.1, by omega⟩
  let S1 : Finset (Fin n) := Finset.univ.image fun j : Fin (2 * k) ↦ ⟨d - k + j.1, by omega⟩
  have hS2 : S2.card = d - k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; simp only [Fin.ext_iff] at hab; exact Fin.ext hab
  have hS1 : S1.card = 2 * k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)
  have hdisj : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
    obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hv1
    simp only [Fin.ext_iff] at hj_eq
    omega
  let m : Fin n →₀ ℕ := Finsupp.onFinset (S2 ∪ S1)
    (fun v ↦ if v ∈ S2 then 2 else if v ∈ S1 then 1 else 0)
    (fun v hv ↦ by
      by_cases h2 : v ∈ S2
      · simp [Finset.mem_union, h2]
      · by_cases h1 : v ∈ S1
        · simp [Finset.mem_union, h1]
        · simp [h2, h1] at hv)
  have hstd_eq : stdMonomial n d k = monomial m 1 := by
    have h1 : (∏ i : Fin (d - k),
        if h : (i : ℕ) < n then (X ⟨i, h⟩ : MvPolynomial (Fin n) ℝ) ^ 2 else 1) =
        ∏ v ∈ S2, (X v : MvPolynomial (Fin n) ℝ) ^ 2 := by
      symm
      rw [Finset.prod_image
        (fun a _ b _ hab ↦ Fin.ext (by simp only [Fin.ext_iff] at hab; exact hab))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [show (i : ℕ) < n by omega]
    have h2 : (∏ j : Fin (2 * k),
        if h : d - k + j < n then (X ⟨d - k + j, h⟩ : MvPolynomial (Fin n) ℝ) else 1) =
        ∏ v ∈ S1, (X v : MvPolynomial (Fin n) ℝ) := by
      symm
      rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.ext (by simp only [Fin.ext_iff] at hab; omega))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [show d - k + (j : ℕ) < n by omega]
    rw [stdMonomial, h1, h2]
    have hpow2 : ∏ v ∈ S2, (X v : MvPolynomial (Fin n) ℝ) ^ 2 =
        monomial (∑ v ∈ S2, Finsupp.single v 2) 1 := prod_monomial_single S2 (fun v ↦ v) 2
    have hpow1 : ∏ v ∈ S1, (X v : MvPolynomial (Fin n) ℝ) =
        monomial (∑ v ∈ S1, Finsupp.single v 1) 1 := by
      simpa using prod_monomial_single S1 (fun v ↦ v) 1
    rw [hpow2, hpow1, monomial_mul_monomial, mul_one]
    refine congr_arg (fun e ↦ monomial e 1) ?_
    ext v
    rw [Finsupp.add_apply, sum_finsupp_single, sum_finsupp_single]
    dsimp only [m]
    rw [Finsupp.onFinset_apply]
    by_cases hv2 : v ∈ S2 <;> by_cases hv1 : v ∈ S1
    · exact absurd hv1 (Finset.disjoint_left.mp hdisj hv2)
    · simp [hv2, hv1]
    · simp [hv2, hv1]
    · simp [hv2, hv1]
  rw [hstd_eq, bernoulliExpectation_monomial]
  have hm_supp : m.support = S2 ∪ S1 := by
    ext v
    simp only [Finsupp.mem_support_iff, m, Finsupp.onFinset_apply, Finset.mem_union]
    by_cases hv2 : v ∈ S2 <;> by_cases hv1 : v ∈ S1 <;> simp [hv2, hv1]
  rw [hm_supp, Finset.card_union_of_disjoint hdisj, hS2, hS1]
  congr 1
  omega

private theorem mem_support_chiAB_sq {d n : ℕ} {A₁ A₂ B : Fin d → Fin n}
    (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂)
    (hdisj₁ : SeqDisjoint A₁ B) (hdisj₂ : SeqDisjoint A₂ B) (hB : IsTopSet B)
    {m : Fin n →₀ ℕ} (hm : m ∈ ((chiAB A₁ B : MvPolynomial (Fin n) ℝ) * chiAB A₂ B).support) :
    (∀ i : Fin n, m i ≤ 2) ∧ m.sum (fun _ e ↦ e) = 2 * d := by
  rw [chiAB_def, chiAB_def, Finset.prod_sub, Finset.prod_sub] at hm
  simp only [Finset.sum_mul, Finset.mul_sum] at hm
  have hm' := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hm'
  obtain ⟨T₂, _, hm'⟩ := hm'
  have hm'' := MvPolynomial.support_sum hm'
  rw [Finset.mem_biUnion] at hm''
  obtain ⟨T₁, _, hm''⟩ := hm''
  have hterm :
      ((((-1 : MvPolynomial (Fin n) ℝ) ^ #T₁ * ∏ i ∈ univ \ T₁, X (A₁ i)) * ∏ i ∈ T₁, X (B i)) *
       (((-1 : MvPolynomial (Fin n) ℝ) ^ #T₂ * ∏ i ∈ univ \ T₂, X (A₂ i)) * ∏ i ∈ T₂, X (B i))) =
      monomial (∑ x ∈ univ \ T₁, Finsupp.single (A₁ x) 1 + ∑ x ∈ T₁, Finsupp.single (B x) 1 +
        (∑ x ∈ univ \ T₂, Finsupp.single (A₂ x) 1 + ∑ x ∈ T₂, Finsupp.single (B x) 1))
        ((-1 : ℝ) ^ (#T₁ + #T₂)) := by
    have hprod_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Fin n),
        (∏ x ∈ s, (X (f x) : MvPolynomial (Fin n) ℝ)) =
          monomial (∑ x ∈ s, Finsupp.single (f x) 1) 1 := by
      intro s f
      simpa using prod_monomial_single s f 1
    rw [hprod_sum, hprod_sum, hprod_sum, hprod_sum]
    have hneg1 : (-1 : MvPolynomial (Fin n) ℝ) ^ #T₁ = C ((-1 : ℝ) ^ #T₁) := by simp
    have hneg2 : (-1 : MvPolynomial (Fin n) ℝ) ^ #T₂ = C ((-1 : ℝ) ^ #T₂) := by simp
    rw [hneg1, hneg2]
    simp only [C_mul', monomial_mul_monomial, mul_one, ← pow_add, smul_monomial, smul_eq_mul]
  rw [hterm, MvPolynomial.support_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (pow_ne_zero _ (by norm_num))),
    Finset.mem_singleton] at hm''
  subst hm''
  have heval : ∀ (s : Finset (Fin d)) (f : Fin d → Fin n), Function.Injective f → ∀ v,
      (∑ x ∈ s, Finsupp.single (f x) 1) v = if v ∈ s.image f then 1 else 0 := by
    intro s f hf v
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih, Finset.image_insert]
      by_cases hva : v = f a
      · subst hva
        have hnot : f a ∉ s.image f := fun h ↦ by
          obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp h
          exact ha (hf hy'.symm ▸ hy)
        simp [hnot]
      · simp [Finset.mem_insert, hva, eq_comm]
  have hm_eval : ∀ v, ((∑ x ∈ univ \ T₁, Finsupp.single (A₁ x) 1 +
      ∑ x ∈ T₁, Finsupp.single (B x) 1 +
      (∑ x ∈ univ \ T₂, Finsupp.single (A₂ x) 1 + ∑ x ∈ T₂, Finsupp.single (B x) 1)) :
        Fin n →₀ ℕ) v =
      ((if v ∈ (univ \ T₁).image A₁ then 1 else 0) + (if v ∈ T₁.image B then 1 else 0)) +
      ((if v ∈ (univ \ T₂).image A₂ then 1 else 0) + (if v ∈ T₂.image B then 1 else 0)) := by
    intro v
    simp only [Finsupp.add_apply, heval (univ \ T₁) A₁ hA₁ v,
      heval T₁ B (isTopSet_def.mp hB).1.injective v,
      heval (univ \ T₂) A₂ hA₂ v, heval T₂ B (isTopSet_def.mp hB).1.injective v]
  constructor
  · intro v
    rw [hm_eval v]
    have hle1 : (if v ∈ (univ \ T₁).image A₁ then 1 else 0) +
        (if v ∈ T₁.image B then 1 else 0) ≤ 1 := by
      split_ifs with h1 h2
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        exact absurd hy.symm (seqDisjoint_iff.mp hdisj₁ x y)
      · omega
      · omega
      · omega
    have hle2 : (if v ∈ (univ \ T₂).image A₂ then 1 else 0) +
        (if v ∈ T₂.image B then 1 else 0) ≤ 1 := by
      split_ifs with h1 h2
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        exact absurd hy.symm (seqDisjoint_iff.mp hdisj₂ x y)
      · omega
      · omega
      · omega
    omega
  · have hsum_single : ∀ (s : Finset (Fin d)) (f : Fin d → Fin n),
        (∑ x ∈ s, Finsupp.single (f x) 1).sum (fun _ e ↦ e) = s.card := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]
        omega
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      hsum_single, hsum_single, hsum_single, hsum_single]
    have h1 := Finset.card_sdiff_add_card_inter (univ : Finset (Fin d)) T₁
    have h2 := Finset.card_sdiff_add_card_inter (univ : Finset (Fin d)) T₂
    rw [Finset.univ_inter] at h1 h2
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega

private theorem mem_support_chiB_sq {d n : ℕ} {B : Fin d → Fin n} (hB : IsTopSet B)
    {m : Fin n →₀ ℕ} (hm : m ∈ ((chiB B : MvPolynomial (Fin n) ℝ) ^ 2).support) :
    (∀ i : Fin n, m i ≤ 2) ∧ m.sum (fun _ e ↦ e) = 2 * d := by
  rw [sq, chiB_def, Finset.sum_mul] at hm
  simp_rw [Finset.mul_sum] at hm
  have hm1 := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hm1
  obtain ⟨A₁, hA₁, hm1⟩ := hm1
  have hm2 := MvPolynomial.support_sum hm1
  rw [Finset.mem_biUnion] at hm2
  obtain ⟨A₂, hA₂, hm2⟩ := hm2
  exact mem_support_chiAB_sq (mem_lowerSeqs.mp hA₁).1 (mem_lowerSeqs.mp hA₂).1
    (mem_lowerSeqs.mp hA₁).2.1 (mem_lowerSeqs.mp hA₂).2.1 hB hm2

private theorem exchangeable_monomial_eq_stdMonomial {n d : ℕ} (hd : 2 * d ≤ n)
    {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    {m : Fin n →₀ ℕ} (hm2 : ∀ i : Fin n, m i ≤ 2) (hmsum : m.sum (fun _ e ↦ e) = 2 * d) :
    d - #{i : Fin n | m i = 2} ≤ d ∧
      E (monomial m 1) = E (stdMonomial n d (d - #{i : Fin n | m i = 2})) := by
  let S2 : Finset (Fin n) := univ.filter fun i ↦ m i = 2
  let S1 : Finset (Fin n) := univ.filter fun i ↦ m i = 1
  have hdisjS : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]
    intro i h2 h1
    simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h1
    omega
  have hsum_eq : 2 * #S2 + #S1 = 2 * d := by
    rw [← hmsum, Finsupp.sum]
    have hsub : m.support ⊆ S2 ∪ S1 := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi
      have := hm2 i
      simp only [S2, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [Finset.sum_subset hsub (fun i _ hi ↦ by
      simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hi; exact hi)]
    rw [Finset.sum_union hdisjS]
    have h2 : ∑ i ∈ S2, m i = 2 * #S2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]
      simp only [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have h1 : ∑ i ∈ S1, m i = #S1 := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]; rfl
    rw [h2, h1]
  have hS2_le : #S2 ≤ d := by omega
  let k := d - #S2
  have hk_le : k ≤ d := Nat.sub_le d #S2
  have hS2_card : #S2 = d - k := by omega
  have hS1_card : #S1 = 2 * k := by omega
  let T2 : Finset (Fin n) := Finset.univ.image fun i : Fin (d - k) ↦ ⟨i.1, by omega⟩
  let T1 : Finset (Fin n) := Finset.univ.image fun j : Fin (2 * k) ↦ ⟨d - k + j.1, by omega⟩
  have hT2 : T2.card = d - k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; simp only [Fin.ext_iff] at hab; exact Fin.ext hab
  have hT1 : T1.card = 2 * k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega)
  have hdisjT : Disjoint T2 T1 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
    obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hv1
    simp only [Fin.ext_iff] at hj_eq
    omega
  have e2 : S2 ≃ T2 := Fintype.equivOfCardEq (by simp [hS2_card, hT2])
  have e1 : S1 ≃ T1 := Fintype.equivOfCardEq (by simp [hS1_card, hT1])
  have ec : (↥(univ \ (S2 ∪ S1))) ≃ (↥(univ \ (T2 ∪ T1))) := by
    refine Fintype.equivOfCardEq ?_
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hdisjS, Finset.card_union_of_disjoint hdisjT,
      hS2_card, hS1_card, hT2, hT1]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦
        if h2 : i ∈ S2 then (e2 ⟨i, h2⟩).1
        else if h1 : i ∈ S1 then (e1 ⟨i, h1⟩).1
        else (ec ⟨i, by simp [Finset.mem_sdiff, h2, h1]⟩).1
      invFun := fun j ↦
        if h2 : j ∈ T2 then (e2.symm ⟨j, h2⟩).1
        else if h1 : j ∈ T1 then (e1.symm ⟨j, h1⟩).1
        else (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).1
      left_inv := fun i ↦ by
        by_cases h2 : i ∈ S2
        · have ht : (e2 ⟨i, h2⟩).1 ∈ T2 := (e2 ⟨i, h2⟩).2
          simp [h2, ht]
        · by_cases h1 : i ∈ S1
          · have ht1 : (e1 ⟨i, h1⟩).1 ∈ T1 := (e1 ⟨i, h1⟩).2
            have ht2 : (e1 ⟨i, h1⟩).1 ∉ T2 := Finset.disjoint_right.mp hdisjT ht1
            simp [h2, h1, ht1, ht2]
          · have hc := (ec ⟨i, by simp [Finset.mem_sdiff, h2, h1]⟩).2
            simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hc
            simp [h2, h1, hc.2.1, hc.2.2]
      right_inv := fun j ↦ by
        by_cases h2 : j ∈ T2
        · have hs : (e2.symm ⟨j, h2⟩).1 ∈ S2 := (e2.symm ⟨j, h2⟩).2
          simp [h2, hs]
        · by_cases h1 : j ∈ T1
          · have hs1 : (e1.symm ⟨j, h1⟩).1 ∈ S1 := (e1.symm ⟨j, h1⟩).2
            have hs2 : (e1.symm ⟨j, h1⟩).1 ∉ S2 := Finset.disjoint_right.mp hdisjS hs1
            simp [h2, h1, hs1, hs2]
          · have hc := (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).2
            simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hc
            simp [h2, h1, hc.2.1, hc.2.2] }
  refine ⟨hk_le, ?_⟩
  have hstd_eq : stdMonomial n d k = rename σ (monomial m 1) := by
    rw [rename_monomial]
    have hm_dom : m.mapDomain σ = Finsupp.onFinset (T2 ∪ T1)
        (fun v ↦ if v ∈ T2 then 2 else if v ∈ T1 then 1 else 0)
        (fun v hv ↦ by
          by_cases h2 : v ∈ T2 <;> by_cases h1 : v ∈ T1 <;> simp_all) := by
      ext j
      rw [Finsupp.mapDomain_equiv_apply]
      simp only [Finsupp.onFinset_apply]
      by_cases h2 : j ∈ T2
      · have hs : (e2.symm ⟨j, h2⟩).1 ∈ S2 := (e2.symm ⟨j, h2⟩).2
        have hinv : σ.symm j = (e2.symm ⟨j, h2⟩).1 := by simp [σ, h2]
        simp only [h2, ↓reduceIte, hinv]
        exact (Finset.mem_filter.mp hs).2
      · by_cases h1 : j ∈ T1
        · have hs : (e1.symm ⟨j, h1⟩).1 ∈ S1 := (e1.symm ⟨j, h1⟩).2
          have hinv : σ.symm j = (e1.symm ⟨j, h1⟩).1 := by simp [σ, h2, h1]
          simp only [h2, h1, ↓reduceIte]
          rw [hinv]
          exact (Finset.mem_filter.mp hs).2
        · have hc := (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).2
          have hnot := (Finset.mem_sdiff.mp hc).2
          have hinv : (Equiv.symm σ) j = (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).1 := by
            simp [σ, h2, h1]
          have hm_le := hm2 (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).1
          have hc1 : (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).1 ∉ S2 :=
            fun h ↦ hnot (Finset.mem_union_left _ h)
          have hc2 : (ec.symm ⟨j, by simp [Finset.mem_sdiff, h2, h1]⟩).1 ∉ S1 :=
            fun h ↦ hnot (Finset.mem_union_right _ h)
          simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
          have hm0 : m ((Equiv.symm σ) j) = 0 := by simp only [hinv]; omega
          simp [h2, h1, hm0]
    rw [hm_dom]
    have h1 : (∏ i : Fin (d - k),
        if h : (i : ℕ) < n then (X ⟨i, h⟩ : MvPolynomial (Fin n) ℝ) ^ 2 else 1) =
        ∏ v ∈ T2, (X v : MvPolynomial (Fin n) ℝ) ^ 2 := by
      symm
      rw [Finset.prod_image
        (fun a _ b _ hab ↦ Fin.ext (by simp only [Fin.ext_iff] at hab; exact hab))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [show (i : ℕ) < n by omega]
    have h2 : (∏ j : Fin (2 * k),
        if h : d - k + j < n then (X ⟨d - k + j, h⟩ : MvPolynomial (Fin n) ℝ) else 1) =
        ∏ v ∈ T1, (X v : MvPolynomial (Fin n) ℝ) := by
      symm
      rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.ext (by simp only [Fin.ext_iff] at hab; omega))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [show d - k + (j : ℕ) < n by omega]
    rw [stdMonomial, h1, h2]
    have hpow2 : ∏ v ∈ T2, (X v : MvPolynomial (Fin n) ℝ) ^ 2 =
        monomial (∑ v ∈ T2, Finsupp.single v 2) 1 := prod_monomial_single T2 (fun v ↦ v) 2
    have hpow1 : ∏ v ∈ T1, (X v : MvPolynomial (Fin n) ℝ) =
        monomial (∑ v ∈ T1, Finsupp.single v 1) 1 := by
      simpa using prod_monomial_single T1 (fun v ↦ v) 1
    rw [hpow2, hpow1, monomial_mul_monomial, mul_one]
    refine congr_arg (fun e ↦ monomial e 1) ?_
    ext v
    rw [Finsupp.add_apply, sum_finsupp_single, sum_finsupp_single, Finsupp.onFinset_apply]
    by_cases hv2 : v ∈ T2 <;> by_cases hv1 : v ∈ T1
    · exact absurd hv1 (Finset.disjoint_left.mp hdisjT hv2)
    · simp [hv2, hv1]
    · simp [hv2, hv1]
    · simp [hv2, hv1]
  rw [hstd_eq, hE.map_rename σ]

private theorem pderiv_homogeneousComponent' {n : ℕ} (i : Fin n) (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) :
    pderiv i (homogeneousComponent d f) =
      if d = 0 then 0 else homogeneousComponent (d - 1) (pderiv i f) := by
  rcases d with _ | d
  · simp only [↓reduceIte]
    rw [homogeneousComponent_zero]
    simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ext m
    rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
    have hsum : (m + Finsupp.single i 1).degree = m.degree + 1 := by
      change (m + Finsupp.single i 1).sum (fun _ ↦ id) = m.sum (fun _ ↦ id) + 1
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rfl
    rw [hsum]
    split_ifs with h1 h2 h2 <;> simp_all

end PrivateHelpers

public section

theorem homogeneousComponent_mem_harmonicHomogeneousSubspace {n : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) (d : ℕ) :
    homogeneousComponent d f ∈ harmonicHomogeneousSubspace n d := by
  rw [mem_harmonicHomogeneousSubspace]
  have hf' := mem_harmonicSubspace.mp hf
  refine ⟨(isHarmonic_def _).mpr ⟨(isMultilinear_def _).mpr ?_, ?_⟩,
    homogeneousComponent_isHomogeneous d f⟩
  · intro i
    rw [degreeOf_le_iff]
    intro m hm
    have hm' : m ∈ f.support := by
      by_contra h
      rw [mem_support_iff, coeff_homogeneousComponent] at hm
      apply hm
      split_ifs
      · exact notMem_support_iff.mp h
      · rfl
    exact degreeOf_le_iff.mp ((isMultilinear_def f).mp ((isHarmonic_def f).mp hf').1 i) m hm'
  · rw [laplacian_def]
    simp_rw [pderiv_homogeneousComponent']
    rcases d with _ | d
    · simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← map_sum]
      rw [← laplacian_def, ((isHarmonic_def f).mp hf').2, map_zero]

/-- **Theorem 3.2** (`thm:norms`). For any top set `B : Fin d → Fin n` (`2 * d ≤ n`) and any
exchangeable expectation `E`, the squared norm of `chiB B` is
`E (chiB B ^ 2) = cB B * E (chiB (stdTop h) ^ 2)`. -/
theorem IsExchangeable.chiB_sq_norm {d n : ℕ} {B : Fin d → Fin n} (hB : IsTopSet B)
    (h : 2 * d ≤ n) {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E) :
    E ((chiB B) ^ 2) = (cB B : ℝ) * E ((chiB (stdTop h)) ^ 2) := by
  have hform : ∀ {B₀ : Fin d → Fin n} (hB₀ : IsTopSet B₀),
      E ((chiB B₀) ^ 2) = (cB B₀ : ℝ) * (2 : ℝ) ^ d *
        ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) *
          E (stdMonomial n d k) := by
    intro B₀ hB₀
    let f : MvPolynomial (Fin n) ℝ := (chiB B₀) ^ 2
    let idx (m : Fin n →₀ ℕ) : ℕ := d - #{i : Fin n | m i = 2}
    let γ (k : ℕ) : ℝ := ∑ m ∈ f.support with idx m = k, f.coeff m
    have hE_eq : ∀ {E' : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE' : IsExchangeable E'),
        E' f = ∑ k ∈ Finset.range (d + 1), γ k * E' (stdMonomial n d k) := by
      intro E' hE'
      have hdecomp : f = ∑ m ∈ f.support, f.coeff m • monomial m 1 := by
        conv_lhs => rw [f.as_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_monomial, smul_eq_mul, mul_one]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul]
      have hterm : ∀ m ∈ f.support,
          f.coeff m * E' (monomial m 1) =
            f.coeff m * E' (stdMonomial n d (idx m)) := by
        intro m hm
        have hm2 := (mem_support_chiB_sq hB₀ hm).1
        have hmsum := (mem_support_chiB_sq hB₀ hm).2
        rw [(exchangeable_monomial_eq_stdMonomial h hE' hm2 hmsum).2]
      rw [Finset.sum_congr rfl hterm]
      have hidx_mem : ∀ m ∈ f.support, idx m ∈ Finset.range (d + 1) := by
        intro m _
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.sub_le d _)
      rw [← Finset.sum_fiberwise_of_maps_to hidx_mem]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcongr : ∑ m ∈ f.support with idx m = k, f.coeff m * E' (stdMonomial n d (idx m)) =
          ∑ m ∈ f.support with idx m = k, f.coeff m * E' (stdMonomial n d k) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [(Finset.mem_filter.mp hm).2]
      rw [hcongr, ← Finset.sum_mul]
    have hpoly_eval : ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ∑ k ∈ Finset.range (d + 1), γ k * p ^ (d + k) =
          (cB B₀ : ℝ) * (2 : ℝ) ^ d * (p ^ d * (1 - p) ^ d) := by
      intro p hp
      have hp1 := hE_eq (isExchangeable_bernoulliExpectation n hp.1 hp.2)
      have hp2 : bernoulliExpectation n p f = (2 * p * (1 - p)) ^ d * (cB B₀ : ℝ) :=
        bernoulliExpectation_chiB_sq hB₀ p
      have hstd : ∀ k ∈ Finset.range (d + 1),
          bernoulliExpectation n p (stdMonomial n d k) = p ^ (d + k) := fun k hk ↦
        bernoulliExpectation_stdMonomial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) h p
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hstd k hk]] at hp1
      rw [← hp1, hp2]
      have hfactor : 2 * p * (1 - p) = p * (1 - p) * 2 := by ring
      rw [hfactor, mul_pow, mul_pow]
      ring
    let P₁ : Polynomial ℝ :=
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (γ k) * Polynomial.X ^ (d + k)
    let P₂ : Polynomial ℝ :=
      Polynomial.C ((cB B₀ : ℝ) * (2 : ℝ) ^ d) * (Polynomial.X ^ d * (1 - Polynomial.X) ^ d)
    have hP_eq : P₁ = P₂ := by
      refine Polynomial.eq_of_infinite_eval_eq P₁ P₂
        ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono fun p hp ↦ ?_)
      simp only [Set.mem_ofPred_eq, P₁, P₂]
      rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one]
      exact hpoly_eval p hp
    have hγ : ∀ k ∈ Finset.range (d + 1),
        γ k = (cB B₀ : ℝ) * (2 : ℝ) ^ d * ((-1 : ℝ) ^ k * (d.choose k : ℝ)) := by
      intro k hk
      have h1 : P₁.coeff (d + k) = γ k := by
        dsimp only [P₁]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
        · intro j _ hj; simp only [show d + k ≠ d + j by omega, ↓reduceIte, mul_zero]
        · intro hk'; exact absurd hk hk'
      have h2 : P₂.coeff (d + k) =
          (cB B₀ : ℝ) * (2 : ℝ) ^ d * ((-1 : ℝ) ^ k * (d.choose k : ℝ)) := by
        rw [show P₂ = Polynomial.C ((cB B₀ : ℝ) * (2 : ℝ) ^ d) *
          (Polynomial.X ^ d * (1 - Polynomial.X) ^ d) from rfl]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        have hbinom : (1 - Polynomial.X : Polynomial ℝ) ^ d =
            ∑ j ∈ Finset.range (d + 1), Polynomial.C ((-1 : ℝ) ^ j * (d.choose j : ℝ)) *
              Polynomial.X ^ j := by
          rw [sub_eq_add_neg, add_comm 1 (-Polynomial.X), add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow,
            ← map_natCast (Polynomial.C : ℝ →+* Polynomial ℝ)]
          simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C.map_one]
          ring
        rw [hbinom, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hk'; exact absurd hk hk'
      rw [← h1, hP_eq, h2]
    rw [hE_eq hE]
    calc ∑ k ∈ Finset.range (d + 1), γ k * E (stdMonomial n d k)
        = ∑ k ∈ Finset.range (d + 1),
            ((cB B₀ : ℝ) * (2 : ℝ) ^ d * ((-1 : ℝ) ^ k * (d.choose k : ℝ))) *
              E (stdMonomial n d k) := by
          refine Finset.sum_congr rfl fun k hk ↦ by rw [hγ k hk]
      _ = (cB B₀ : ℝ) * (2 : ℝ) ^ d *
            ∑ k ∈ Finset.range (d + 1),
              (-1 : ℝ) ^ k * (d.choose k : ℝ) * E (stdMonomial n d k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hform hB, hform (isTopSet_stdTop h), cB_stdTop h]
  simp only [Rat.cast_one, one_mul, mul_assoc]

/-- Explicit squared norm of `chiB (stdTop h)` on the `(n, k)` slice:
`sliceExpectation n k ((chiB (stdTop h)) ^ 2)` equals
`2^d * (k.descFactorial d * (n - k).descFactorial d) / n.descFactorial (2 * d)`. -/
theorem sliceExpectation_stdTop_sq {n k d : ℕ} (hk : d ≤ k) (h : 2 * k ≤ n) :
    sliceExpectation n k ((chiB (stdTop (show 2 * d ≤ n by omega))) ^ 2) =
      (2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ) := by
  have hd : 2 * d ≤ n := by omega
  have hchi : (chiB (stdTop hd) : MvPolynomial (Fin n) ℝ) =
      ∏ i : Fin d, (X (⟨2 * i, by omega⟩ : Fin n) - X (⟨2 * i + 1, by omega⟩ : Fin n)) :=
    chiB_stdTop hd
  rw [hchi, sliceExpectation_apply]
  have heval_prod : ∀ S ∈ slice n k,
      aeval (fun i ↦ if i ∈ S then (1 : ℝ) else (0 : ℝ))
        ((∏ i : Fin d, (X (⟨2 * i, by omega⟩ : Fin n) -
          X (⟨2 * i + 1, by omega⟩ : Fin n)) : MvPolynomial (Fin n) ℝ) ^ 2) =
        if ∀ i : Fin d, ((⟨2 * i, by omega⟩ : Fin n) ∈ S) ≠ ((⟨2 * i + 1, by omega⟩ : Fin n) ∈ S)
          then (1 : ℝ) else 0 := by
    intro S _
    rw [map_pow, map_prod]
    simp only [map_sub, aeval_X]
    have hterm : (∏ i : Fin d, ((if (⟨2 * i, by omega⟩ : Fin n) ∈ S then (1 : ℝ) else 0) -
          (if (⟨2 * i + 1, by omega⟩ : Fin n) ∈ S then 1 else 0))) ^ 2 =
        ∏ i : Fin d,
          if (⟨2 * i, by omega⟩ ∈ S) ≠ (⟨2 * i + 1, by omega⟩ ∈ S) then (1 : ℝ) else 0 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h1 : (⟨2 * i, by omega⟩ : Fin n) ∈ S <;>
        by_cases h2 : (⟨2 * i + 1, by omega⟩ : Fin n) ∈ S <;> simp [h1, h2]
    rw [hterm]
    by_cases hall : ∀ i : Fin d,
        ((⟨2 * i, by omega⟩ : Fin n) ∈ S) ≠ ((⟨2 * i + 1, by omega⟩ : Fin n) ∈ S)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      exact Finset.prod_eq_one fun i _ ↦ by simp [hall i]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [Finset.sum_congr rfl heval_prod]
  simp only [Finset.sum_boole]
  let P_a (a : Fin d → Bool) : Finset (Finset (Fin n)) :=
    (slice n k).filter fun S ↦ ∀ i : Fin d,
      ((⟨2 * i, by omega⟩ : Fin n) ∈ S ↔ a i = true) ∧
      ((⟨2 * i + 1, by omega⟩ : Fin n) ∈ S ↔ a i = false)
  have hfilt_eq : ((slice n k).filter fun S ↦
      ∀ i : Fin d, (⟨2 * i, by omega⟩ ∈ S) ≠ (⟨2 * i + 1, by omega⟩ ∈ S)) =
      Finset.univ.biUnion P_a := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, P_a]
    constructor
    · rintro ⟨hS, hall⟩
      refine ⟨fun i ↦ decide ((⟨2 * i, by omega⟩ : Fin n) ∈ S), hS, fun i ↦ ?_⟩
      have hi := hall i
      by_cases h1 : (⟨2 * i, by omega⟩ : Fin n) ∈ S <;>
        by_cases h2 : (⟨2 * i + 1, by omega⟩ : Fin n) ∈ S <;> simp_all
    · rintro ⟨a, hS, ha⟩
      refine ⟨hS, fun i ↦ ?_⟩
      obtain ⟨h1, h2⟩ := ha i
      cases ha_i : a i <;> simp_all
  have hdisj_Pa : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Bool)) P_a := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S ha hb
    apply hab
    ext i
    have ha1 := ((Finset.mem_filter.mp ha).2 i).1
    have hb1 := ((Finset.mem_filter.mp hb).2 i).1
    cases ha_i : a i <;> cases hb_i : b i <;> simp_all
  have hcard_Pa : ∀ a : Fin d → Bool, #(P_a a) = (n - 2 * d).choose (k - d) := by
    intro a
    let U_in : Finset (Fin n) :=
      Finset.univ.image fun i : Fin d ↦
        if a i then ⟨2 * i, by omega⟩ else ⟨2 * i + 1, by omega⟩
    let U_out : Finset (Fin n) :=
      Finset.univ.image fun i : Fin d ↦
        if a i then ⟨2 * i + 1, by omega⟩ else ⟨2 * i, by omega⟩
    let U_all : Finset (Fin n) := U_in ∪ U_out
    have hU_in_inj : Function.Injective (fun i : Fin d ↦
        if a i then (⟨2 * i, by omega⟩ : Fin n) else ⟨2 * i + 1, by omega⟩) := by
      intro i j hij
      cases hi : a i <;> cases hj : a j <;>
        simp only [hi, hj, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff] at hij <;> ext <;> omega
    have hU_out_inj : Function.Injective (fun i : Fin d ↦
        if a i then (⟨2 * i + 1, by omega⟩ : Fin n) else ⟨2 * i, by omega⟩) := by
      intro i j hij
      cases hi : a i <;> cases hj : a j <;>
        simp only [hi, hj, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff] at hij <;> ext <;> omega
    have hU_disj : Disjoint U_in U_out := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
      cases hi : a i <;> cases hj' : a j <;>
        simp only [hi, hj', ↓reduceIte, Bool.false_eq_true, Fin.ext_iff] at hj
      · omega
      · have hij : i = j := by ext; omega
        subst hij; simp_all
      · have hij : i = j := by ext; omega
        subst hij; simp_all
      · omega
    have hU_in_card : #U_in = d := by
      rw [Finset.card_image_of_injective _ hU_in_inj, Finset.card_univ, Fintype.card_fin]
    have hU_out_card : #U_out = d := by
      rw [Finset.card_image_of_injective _ hU_out_inj, Finset.card_univ, Fintype.card_fin]
    have hU_all_card : #U_all = 2 * d := by
      rw [Finset.card_union_of_disjoint hU_disj, hU_in_card, hU_out_card]; omega
    let R : Finset (Fin n) := Finset.univ \ U_all
    have hR_card : #R = n - 2 * d := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hU_all_card]
    rw [← hR_card, ← Finset.card_powersetCard (k - d) R]
    refine Finset.card_bij (fun S _ ↦ S \ U_in) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_powersetCard]
      have hSub_in : U_in ⊆ S := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have ha_i := (hS.2 i)
        cases h_ai : a i
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha_i.2.mpr h_ai
        · simp only [↓reduceIte]; exact ha_i.1.mpr h_ai
      have hDisj_out : Disjoint S U_out := by
        rw [Finset.disjoint_left]
        intro x hxS hxO
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxO
        have ha_i := (hS.2 i)
        cases h_ai : a i
        · simp only [h_ai, Bool.false_eq_true, ↓reduceIte] at hxS
          exact absurd (ha_i.1.mp hxS) (by simp [h_ai])
        · simp only [h_ai, ↓reduceIte] at hxS
          exact absurd (ha_i.2.mp hxS) (by simp [h_ai])
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        dsimp only [R]; rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hxU
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · exact hx.2 hx1
        · exact Finset.disjoint_left.mp hDisj_out hx.1 hx2
      · rw [Finset.card_sdiff_of_subset hSub_in, mem_slice.mp hS.1, hU_in_card]
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 : U_in ⊆ S₁ := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have ha_i := ((Finset.mem_filter.mp hS₁).2 i)
        cases h_ai : a i
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha_i.2.mpr h_ai
        · simp only [↓reduceIte]; exact ha_i.1.mpr h_ai
      have h2 : U_in ⊆ S₂ := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have ha_i := ((Finset.mem_filter.mp hS₂).2 i)
        cases h_ai : a i
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha_i.2.mpr h_ai
        · simp only [↓reduceIte]; exact ha_i.1.mpr h_ai
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨T ∪ U_in, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hdisj_TU : Disjoint T U_in := by
          rw [Finset.disjoint_left]
          intro x hxT hxU
          have hxR := hT.1 hxT
          dsimp only [R] at hxR; rw [Finset.mem_sdiff] at hxR
          exact hxR.2 (Finset.mem_union_left _ hxU)
        refine ⟨mem_slice.mpr ?_, fun i ↦ ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj_TU, hT.2, hU_in_card]; omega
        · have hdisj_TO : Disjoint T U_out := by
            rw [Finset.disjoint_left]
            intro x hxT hxO
            have hxR := hT.1 hxT
            dsimp only [R] at hxR; rw [Finset.mem_sdiff] at hxR
            exact hxR.2 (Finset.mem_union_right _ hxO)
          constructor
          · constructor
            · intro hx
              rcases Finset.mem_union.mp hx with hxT | hxU
              · by_contra hna
                have h_ai : a i = false := Bool.eq_false_iff.mpr hna
                have hmem : (⟨2 * i, by omega⟩ : Fin n) ∈ U_out :=
                  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h_ai]⟩
                exact Finset.disjoint_left.mp hdisj_TO hxT hmem
              · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxU
                cases h_aj : a j <;>
                  simp only [h_aj, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff] at hj
                · omega
                · have hij : j = i := by ext; omega
                  subst hij; exact h_aj
            · intro h_ai
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h_ai]⟩)
          · constructor
            · intro hx
              rcases Finset.mem_union.mp hx with hxT | hxU
              · by_contra hna
                have h_ai : a i = true := Bool.eq_true_of_not_eq_false hna
                have hmem : (⟨2 * i + 1, by omega⟩ : Fin n) ∈ U_out :=
                  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h_ai]⟩
                exact Finset.disjoint_left.mp hdisj_TO hxT hmem
              · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxU
                cases h_aj : a j <;>
                  simp only [h_aj, ↓reduceIte, Bool.false_eq_true, Fin.ext_iff] at hj
                · have hij : j = i := by ext; omega
                  subst hij; exact h_aj
                · omega
            · intro h_ai
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [h_ai]⟩)
      · exact Finset.union_sdiff_cancel_right (by
          rw [Finset.disjoint_left]; intro x hxT hxU
          have hxR := hT.1 hxT; dsimp only [R] at hxR; rw [Finset.mem_sdiff] at hxR
          exact hxR.2 (Finset.mem_union_left _ hxU))
  rw [hfilt_eq, Finset.card_biUnion hdisj_Pa]
  simp_rw [hcard_Pa, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul]
  have hchoose_eq : ((n - 2 * d).choose (k - d) : ℝ) / (n.choose k : ℝ) =
      ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ) := by
    have h1 : (n - 2 * d).choose (k - d) * Nat.factorial (k - d) *
        Nat.factorial ((n - 2 * d) - (k - d)) = Nat.factorial (n - 2 * d) :=
      Nat.choose_mul_factorial_mul_factorial (show k - d ≤ n - 2 * d by omega)
    have h2 : n.choose k * Nat.factorial k * Nat.factorial (n - k) = Nat.factorial n :=
      Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    have h3 : (n - 2 * d) - (k - d) = (n - k) - d := by omega
    rw [h3] at h1
    have hkd : k.descFactorial d * Nat.factorial (k - d) = Nat.factorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (d !),
        Nat.choose_mul_factorial_mul_factorial hk]
    have hnkd : (n - k).descFactorial d * Nat.factorial ((n - k) - d) = Nat.factorial (n - k) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (d !),
        Nat.choose_mul_factorial_mul_factorial (show d ≤ n - k by omega)]
    have hnd : n.descFactorial (2 * d) * Nat.factorial (n - 2 * d) = Nat.factorial n := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm ((2 * d)!),
        Nat.choose_mul_factorial_mul_factorial hd]
    have hne2 : (n.descFactorial (2 * d) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hd).ne'
    have hne3 : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show k ≤ n by omega)).ne'
    have hcast1 : ((n - 2 * d).choose (k - d) : ℝ) * (Nat.factorial (k - d) : ℝ) *
        (Nat.factorial ((n - k) - d) : ℝ) = (Nat.factorial (n - 2 * d) : ℝ) := by exact_mod_cast h1
    have hcast2 : (n.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast h2
    have hcast_kd : (k.descFactorial d : ℝ) * (Nat.factorial (k - d) : ℝ) =
        (Nat.factorial k : ℝ) := by
      exact_mod_cast hkd
    have hcast_nkd : ((n - k).descFactorial d : ℝ) * (Nat.factorial ((n - k) - d) : ℝ) =
        (Nat.factorial (n - k) : ℝ) := by
      exact_mod_cast hnkd
    have hcast_nd : (n.descFactorial (2 * d) : ℝ) * (Nat.factorial (n - 2 * d) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast hnd
    have hfac1 : (Nat.factorial (n - k - d) : ℝ) ≠ 0 := by positivity
    have hfac2 : (Nat.factorial (k - d) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hne3 hne2]
    have hprod_ne : (Nat.factorial (n - k - d) : ℝ) * (Nat.factorial (k - d) : ℝ) ≠ 0 :=
      mul_ne_zero hfac1 hfac2
    apply mul_right_cancel₀ hprod_ne
    calc
      ((n - 2 * d).choose (k - d) : ℝ) * (n.descFactorial (2 * d) : ℝ) *
          ((Nat.factorial (n - k - d) : ℝ) * (Nat.factorial (k - d) : ℝ))
        = (((n - 2 * d).choose (k - d) : ℝ) * (Nat.factorial (k - d) : ℝ) *
            (Nat.factorial ((n - k) - d) : ℝ)) * (n.descFactorial (2 * d) : ℝ) := by ring
      _ = (n.descFactorial (2 * d) : ℝ) * (Nat.factorial (n - 2 * d) : ℝ) := by
            rw [hcast1]; ring
      _ = (n.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) := by
            rw [hcast_nd, ← hcast2]
      _ = (k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ) * (n.choose k : ℝ) *
          ((Nat.factorial (n - k - d) : ℝ) * (Nat.factorial (k - d) : ℝ)) := by
            rw [← hcast_kd, ← hcast_nkd]; ring
  push_cast
  rw [inv_mul_eq_div, mul_div_assoc, hchoose_eq, ← mul_div_assoc]

/-- Explicit squared norm of `chiB B` on the `(n, k)` slice (Theorem 3.2 + Theorem 3.5). -/
theorem sliceExpectation_chiB_sq_norm {n k d : ℕ} {B : Fin d → Fin n} (hB : IsTopSet B)
    (hk : d ≤ k) (h : 2 * k ≤ n) :
    sliceExpectation n k ((chiB B) ^ 2) =
      (cB B : ℝ) * (2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ) := by
  have hd : 2 * d ≤ n := by omega
  rw [(isExchangeable_sliceExpectation (show k ≤ n by omega)).chiB_sq_norm hB hd,
    sliceExpectation_stdTop_sq hk h]
  ring

/-! ### Definition 3.1 & Lemma 3.3: Young–Fourier Expansion and Moments -/

/-- **Definition 3.1** (`def:expansion`). For `f : MvPolynomial (Fin n) ℝ` and a top set
`B : {B : Fin d → Fin n // IsTopSet B}`, `youngFourierCoeff f B` is the coefficient of `chiB B.1`
in the Young–Fourier expansion of `f` (zero if `f ∉ harmonicSubspace n` or `2 * d > n`). -/
@[expose]
noncomputable def youngFourierCoeff {n d : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (B : {B : Fin d → Fin n // IsTopSet B}) : ℝ := by
  classical
  exact if hf : f ∈ harmonicSubspace n then
    if hd : 2 * d ≤ n then
      (basisChiB hd).repr ⟨homogeneousComponent d f,
        homogeneousComponent_mem_harmonicHomogeneousSubspace hf d⟩ B
    else 0
  else 0

/-- **Definition 3.1** (`def:expansion`). Every `f ∈ harmonicSubspace n` has the unique
Young–Fourier expansion `f = ∑ d ≤ n / 2, ∑ B, youngFourierCoeff f B • chiB B.1`. -/
theorem youngFourier_expansion {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) :
    f = ∑ d ∈ Finset.range (n / 2 + 1),
      ∑ B : {B : Fin d → Fin n // IsTopSet B}, youngFourierCoeff f B • chiB B.1 := by
  have hzero : ∀ d, n / 2 + 1 ≤ d → homogeneousComponent d f = 0 := by
    intro d hd
    by_contra hne
    have hle := IsHarmonic.two_mul_le_of_isHomogeneous
      (homogeneousComponent_mem_harmonicHomogeneousSubspace hf d) hne
    omega
  have hcomp : f = ∑ d ∈ Finset.range (n / 2 + 1), homogeneousComponent d f := by
    let M := max (f.totalDegree + 1) (n / 2 + 1)
    have h1 : f = ∑ d ∈ Finset.range M, homogeneousComponent d f := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun d _ hd_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hd_not
      exact homogeneousComponent_eq_zero _ _ hd_not
    have h2 : ∑ d ∈ Finset.range M, homogeneousComponent d f =
        ∑ d ∈ Finset.range (n / 2 + 1), homogeneousComponent d f := by
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hd_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hd_not
      exact hzero d hd_not
    exact h1.trans h2
  conv_lhs => rw [hcomp]
  refine Finset.sum_congr rfl fun d hd_mem ↦ ?_
  have hd : 2 * d ≤ n := by rw [Finset.mem_range] at hd_mem; omega
  have hsum := ((basisChiB hd).sum_repr
    ⟨homogeneousComponent d f, homogeneousComponent_mem_harmonicHomogeneousSubspace hf d⟩).symm
  have hval := congrArg Subtype.val hsum
  simp only [Submodule.coe_sum, SetLike.val_smul, basisChiB_apply] at hval
  exact hval.trans (Finset.sum_congr rfl fun B _ ↦ by simp [youngFourierCoeff, hf, hd])

/-- **Lemma 3.3** (`lem:moments`, inner product). For `f ∈ harmonicSubspace n`,
`B : {B : Fin d → Fin n // IsTopSet B}` (`2 * d ≤ n`), and any exchangeable `E`,
`E (f * chiB B.1) = youngFourierCoeff f B * E (chiB B.1 ^ 2)`. -/
theorem IsExchangeable.mul_chiB_eq {n d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) (B : {B : Fin d → Fin n // IsTopSet B}) (hd : 2 * d ≤ n)
    {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E) :
    E (f * chiB B.1) = youngFourierCoeff f B * E ((chiB B.1) ^ 2) := by
  conv_lhs => rw [youngFourier_expansion hf]
  rw [Finset.sum_mul, map_sum]
  have hd_mem : d ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single B]
    · simp [sq]
    · intro B' _ hne
      simp only [smul_mul_assoc, map_smul, smul_eq_mul]
      rw [hE.chiB_orthogonal B'.2 B.2 (fun h ↦ hne (Subtype.ext h)), mul_zero]
    · intro hB_not; exact absurd (Finset.mem_univ B) hB_not
  · intro d' _ hd'
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hE.chiB_orthogonal_of_ne_deg B'.2 B.2 hd', mul_zero]
  · intro hd_not; exact absurd hd_mem hd_not

/-- **Lemma 3.3** (`lem:moments`, coefficient formula). When `E (chiB B.1 ^ 2) ≠ 0`,
`youngFourierCoeff f B = E (f * chiB B.1) / E (chiB B.1 ^ 2)`. -/
theorem IsExchangeable.youngFourierCoeff_eq {n d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) (B : {B : Fin d → Fin n // IsTopSet B}) (hd : 2 * d ≤ n)
    {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (hnonzero : E ((chiB B.1) ^ 2) ≠ 0) :
    youngFourierCoeff f B = E (f * chiB B.1) / E ((chiB B.1) ^ 2) := by
  rw [hE.mul_chiB_eq hf B hd, mul_div_cancel_right₀ _ hnonzero]

/-- **Lemma 3.3** (`lem:moments`, expectation). For `f ∈ harmonicSubspace n` and any
exchangeable expectation `E`, `E f = youngFourierCoeff f ∅`. -/
theorem IsExchangeable.expectation_eq_youngFourierCoeff_empty {n : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n)
    {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E) :
    E f = youngFourierCoeff f ⟨stdTop (show 2 * 0 ≤ n by omega),
      isTopSet_stdTop (show 2 * 0 ≤ n by omega)⟩ := by
  let B0 : {B : Fin 0 → Fin n // IsTopSet B} :=
    ⟨stdTop (show 2 * 0 ≤ n by omega), isTopSet_stdTop (show 2 * 0 ≤ n by omega)⟩
  have hchi0 : (chiB B0.1 : MvPolynomial (Fin n) ℝ) = 1 := by
    rw [chiB_def]
    have hls : lowerSeqs B0.1 = {Fin.elim0} := by
      ext A
      simp only [mem_lowerSeqs, Finset.mem_singleton, funext_iff, Fin.forall_fin_zero, iff_true]
      exact ⟨fun i _ _ ↦ Fin.elim0 i, seqDisjoint_iff.mpr fun i _ ↦ Fin.elim0 i,
        seqLT_iff.mpr fun i ↦ Fin.elim0 i⟩
    rw [hls, Finset.sum_singleton, chiAB_def]
    exact Finset.prod_empty
  have hmul := hE.mul_chiB_eq hf B0 (Nat.zero_le n)
  rw [hchi0, mul_one, one_pow, hE.map_one, mul_one] at hmul
  exact hmul

/-- **Lemma 3.3** (`lem:moments`, L2 norm). For `f ∈ harmonicSubspace n` and any exchangeable `E`,
`E (f ^ 2)` equals `∑ d, (∑ B, (youngFourierCoeff f B)^2 * cB B.1) * E (chiB (stdTop _) ^ 2)`. -/
theorem IsExchangeable.norm_sq_eq_sum_youngFourierCoeff {n : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n)
    {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E) :
    E (f ^ 2) = ∑ d : Fin (n / 2 + 1),
      (∑ B : {B : Fin d.1 → Fin n // IsTopSet B}, (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ)) *
        E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
  have hexp := youngFourier_expansion hf
  rw [sq]
  conv_lhs => arg 2; rhs; rw [hexp]
  rw [Finset.mul_sum, map_sum, ← Fin.sum_univ_eq_sum_range (fun d ↦
    E (f * ∑ B : {B : Fin d → Fin n // IsTopSet B}, youngFourierCoeff f B • chiB B.1))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, hE.mul_chiB_eq hf B (by omega),
    hE.chiB_sq_norm B.2 (by omega)]
  ring

/-- **Lemma 3.3** (`lem:moments`, variance). For `f ∈ harmonicSubspace n` and any exchangeable
expectation `E`, `E ((f - C (E f)) ^ 2)` equals the sum over `1 ≤ d ≤ n / 2`. -/
theorem IsExchangeable.variance_eq_sum_youngFourierCoeff {n : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n)
    {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E) :
    E ((f - C (E f)) ^ 2) = ∑ d : Fin (n / 2 + 1), if d.1 = 0 then 0 else
      (∑ B : {B : Fin d.1 → Fin n // IsTopSet B}, (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ)) *
        E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
  have hsq : (f - C (E f)) ^ 2 =
      f ^ 2 - (2 * E f) • f + (E f) ^ 2 • (1 : MvPolynomial (Fin n) ℝ) := by
    simp only [Algebra.smul_def, algebraMap_eq, map_mul, map_pow, map_ofNat]
    ring
  rw [hsq, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hE.map_one, mul_one]
  have hvar : E (f ^ 2) - 2 * E f * E f + (E f) ^ 2 = E (f ^ 2) - (E f) ^ 2 := by ring
  rw [hvar, hE.norm_sq_eq_sum_youngFourierCoeff hf]
  let d0 : Fin (n / 2 + 1) := ⟨0, Nat.zero_lt_succ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0)]
  have h0_term : (∑ B : {B : Fin d0.1 → Fin n // IsTopSet B},
      (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ)) *
      E ((chiB (stdTop (show 2 * d0.1 ≤ n by omega))) ^ 2) = (E f) ^ 2 := by
    have hd0 : d0.1 = 0 := rfl
    let B0 : {B : Fin 0 → Fin n // IsTopSet B} :=
      ⟨stdTop (show 2 * 0 ≤ n by omega), isTopSet_stdTop (show 2 * 0 ≤ n by omega)⟩
    have huniq : (Finset.univ : Finset {B : Fin 0 → Fin n // IsTopSet B}) = {B0} := by
      ext B
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact i.elim0
    have hchi0 : (chiB (stdTop (show 2 * 0 ≤ n by omega)) : MvPolynomial (Fin n) ℝ) = 1 := by
      rw [chiB_def]
      have hls : lowerSeqs (stdTop (show 2 * 0 ≤ n by omega)) = {Fin.elim0} := by
        ext A
        simp only [mem_lowerSeqs, Finset.mem_singleton, funext_iff, Fin.forall_fin_zero, iff_true]
        exact ⟨fun i _ _ ↦ Fin.elim0 i, seqDisjoint_iff.mpr fun i _ ↦ Fin.elim0 i,
          seqLT_iff.mpr fun i ↦ Fin.elim0 i⟩
      rw [hls, Finset.sum_singleton, chiAB_def]
      exact Finset.prod_empty
    have hcB0 : cB B0.1 = 1 := cB_stdTop (Nat.zero_le n)
    simp only [hd0] at *
    rw [huniq, Finset.sum_singleton, hcB0, Rat.cast_one, mul_one, hchi0, one_pow,
      hE.map_one, mul_one]
    rw [hE.expectation_eq_youngFourierCoeff_empty hf]
  rw [h0_term, add_sub_cancel_left]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0)]
  simp only [d0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hne : d.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hd).1 (Fin.ext h)
  simp [hne]

/-! ### Lemma 3.4: Averaging Over Permutations of the First `m` Coordinates -/

/-- Embed a permutation of `Fin m` into `Equiv.Perm (Fin n)` (fixing coordinates `≥ m`). -/
@[expose]
def permRestrict {n : ℕ} (m : ℕ) (hm : m ≤ n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun i := if h : (i : ℕ) < m then ⟨(π ⟨i, h⟩ : ℕ), by omega⟩ else i
  invFun i := if h : (i : ℕ) < m then ⟨(π.symm ⟨i, h⟩ : ℕ), by omega⟩ else i
  left_inv i := by
    by_cases h : (i : ℕ) < m
    · simp [h, (π ⟨i, h⟩).isLt]
    · simp [h]
  right_inv i := by
    by_cases h : (i : ℕ) < m
    · simp [h, (π.symm ⟨i, h⟩).isLt]
    · simp [h]

private theorem permRestrict_apply {n m : ℕ} (hm : m ≤ n) (π : Equiv.Perm (Fin m)) (i : Fin n) :
    permRestrict m hm π i = if h : (i : ℕ) < m then ⟨(π ⟨i, h⟩ : ℕ), by omega⟩ else i := rfl

private theorem permRestrict_symm_apply {n m : ℕ} (hm : m ≤ n) (π : Equiv.Perm (Fin m))
    (i : Fin n) :
    (permRestrict m hm π).symm i =
      if h : (i : ℕ) < m then ⟨(π.symm ⟨i, h⟩ : ℕ), by omega⟩ else i := rfl

/-- Averaging `f` over all permutations of the first `m` coordinates. -/
@[expose]
noncomputable def avgOverFirst {n : ℕ} (m : ℕ) (hm : m ≤ n) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (1 / (m.factorial : ℝ)) • ∑ π : Equiv.Perm (Fin m), rename (permRestrict m hm π) f

private theorem avgOverFirst_chiB_of_disjoint {n d m : ℕ} (hm : m ≤ n)
    {B : Fin d → Fin n} (hdisj : ∀ i : Fin d, m ≤ (B i : ℕ)) :
    avgOverFirst m hm (chiB B) = chiB B := by
  have hfix : ∀ (π : Equiv.Perm (Fin m)),
      rename (permRestrict m hm π) (chiB B : MvPolynomial (Fin n) ℝ) = chiB B := by
    intro π
    rw [chiB_def, map_sum (rename (permRestrict m hm π) :
      MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ)]
    refine Finset.sum_bij (fun A _ ↦ fun i ↦ permRestrict m hm π (A i)) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAinj, hAdisj, hAlt⟩ := mem_lowerSeqs.mp hA
      rw [mem_lowerSeqs]
      refine ⟨(permRestrict m hm π).injective.comp hAinj, ?_, ?_⟩
      · rw [seqDisjoint_iff]
        intro i j hij
        have hBj : permRestrict m hm π (B j) = B j := by
          simp [permRestrict, not_lt.mpr (hdisj j)]
        rw [← hBj] at hij
        exact seqDisjoint_iff.mp hAdisj i j ((permRestrict m hm π).injective hij)
      · rw [seqLT_iff]
        intro i
        have hlt := seqLT_iff.mp hAlt i
        rw [permRestrict_apply]
        split_ifs with hi
        · exact Fin.lt_def.mpr ((π ⟨(A i : ℕ), hi⟩).isLt.trans_le (hdisj i))
        · exact hlt
    · intro A₁ _ A₂ _ h
      funext i
      exact (permRestrict m hm π).injective (congrFun h i)
    · intro A' hA'
      obtain ⟨hA'inj, hA'disj, hA'lt⟩ := mem_lowerSeqs.mp hA'
      refine ⟨fun i ↦ (permRestrict m hm π).symm (A' i), mem_lowerSeqs.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact (permRestrict m hm π).symm.injective.comp hA'inj
      · rw [seqDisjoint_iff]
        intro i j hij
        have hBj : (permRestrict m hm π).symm (B j) = B j := by
          simp [permRestrict_symm_apply, not_lt.mpr (hdisj j)]
        rw [← hBj] at hij
        exact seqDisjoint_iff.mp hA'disj i j ((permRestrict m hm π).symm.injective hij)
      · rw [seqLT_iff]
        intro i
        have hlt := seqLT_iff.mp hA'lt i
        rw [permRestrict_symm_apply]
        split_ifs with hi
        · exact Fin.lt_def.mpr ((π.symm ⟨(A' i : ℕ), hi⟩).isLt.trans_le (hdisj i))
        · exact hlt
      · funext i; exact (permRestrict m hm π).apply_symm_apply (A' i)
    · intro A _
      rw [chiAB_def, chiAB_def, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hBi : permRestrict m hm π (B i) = B i := by
        simp only [permRestrict_apply, not_lt.mpr (hdisj i), ↓reduceDIte]
      rw [map_sub, rename_X, rename_X, hBi]
  rw [avgOverFirst]
  simp only [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m ! : ℝ) ≠ 0), one_smul]

private theorem avgOverFirst_chiB_of_mem {n d m : ℕ} (hm : m ≤ n)
    {B : Fin d → Fin n} (hB : IsTopSet B) (hmem : ∃ j : Fin d, (B j : ℕ) < m) :
    avgOverFirst m hm (chiB B) = 0 := by
  obtain ⟨j, hj⟩ := hmem
  let S_a : Finset (Fin n) :=
    Finset.univ.filter fun a : Fin n ↦ a < B j ∧ a ∉ Finset.univ.image B
  have hdecomp : (chiB B : MvPolynomial (Fin n) ℝ) =
      ∑ a ∈ S_a, ∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ) := by
    rw [chiB_def]
    refine (Finset.sum_fiberwise_of_maps_to (fun A hA ↦ ?_)
      (fun A ↦ (chiAB A B : MvPolynomial (Fin n) ℝ))).symm
    obtain ⟨_, hAdisj, hAlt⟩ := mem_lowerSeqs.mp hA
    dsimp only [S_a]; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, seqLT_iff.mp hAlt j, fun h ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact seqDisjoint_iff.mp hAdisj j k hk.symm⟩
  rw [avgOverFirst, hdecomp, Finset.sum_congr rfl fun π _ ↦ map_sum _ _ _]
  rw [Finset.sum_comm]
  have hzero : ∀ a ∈ S_a,
      ∑ π : Equiv.Perm (Fin m), rename (permRestrict m hm π)
        (∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ)) = 0 := by
    intro a ha
    have ha_lt : (a : ℕ) < m := (Fin.lt_def.mp (Finset.mem_filter.mp ha).2.1).trans hj
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨a, ha_lt⟩ ⟨B j, hj⟩
    have hneg : rename (permRestrict m hm σ)
        (∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ)) =
        -(∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      obtain ⟨hAinj, hAdisj, _⟩ := mem_lowerSeqs.mp (Finset.mem_filter.mp hA).1
      have hAj : A j = a := (Finset.mem_filter.mp hA).2
      have hperm_a : permRestrict m hm σ a = B j := by
        ext; simp [permRestrict, ha_lt, σ, Equiv.swap_apply_left]
      have hperm_Bj : permRestrict m hm σ (B j) = a := by
        ext; simp [permRestrict, hj, σ, Equiv.swap_apply_right]
      have hfix_ne : ∀ i : Fin d, i ≠ j →
          permRestrict m hm σ (A i) = A i ∧ permRestrict m hm σ (B i) = B i := by
        intro i hi
        have hAi_ne_a : A i ≠ a := fun h ↦ hi (hAinj (h.trans hAj.symm))
        have hAi_ne_B : A i ≠ B j := seqDisjoint_iff.mp hAdisj i j
        have hBi_ne_a : B i ≠ a := fun h ↦ (Finset.mem_filter.mp ha).2.2
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
        have hBi_ne_B : B i ≠ B j := fun h ↦ hi ((isTopSet_def.mp hB).1.injective h)
        constructor
        · by_cases hlt : (A i : ℕ) < m
          · ext
            simp only [permRestrict_apply, hlt, ↓reduceDIte, σ]
            have hne1 : (⟨(A i : ℕ), hlt⟩ : Fin m) ≠ ⟨a, ha_lt⟩ := by
              intro h; exact hAi_ne_a (Fin.ext (by simpa [Fin.ext_iff] using h))
            have hne2 : (⟨(A i : ℕ), hlt⟩ : Fin m) ≠ ⟨B j, hj⟩ := by
              intro h; exact hAi_ne_B (Fin.ext (by simpa [Fin.ext_iff] using h))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · simp [permRestrict_apply, hlt]
        · by_cases hlt : (B i : ℕ) < m
          · ext
            simp only [permRestrict_apply, hlt, ↓reduceDIte, σ]
            have hne1 : (⟨(B i : ℕ), hlt⟩ : Fin m) ≠ ⟨a, ha_lt⟩ := by
              intro h; exact hBi_ne_a (Fin.ext (by simpa [Fin.ext_iff] using h))
            have hne2 : (⟨(B i : ℕ), hlt⟩ : Fin m) ≠ ⟨B j, hj⟩ := by
              intro h; exact hBi_ne_B (Fin.ext (by simpa [Fin.ext_iff] using h))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · simp [permRestrict_apply, hlt]
      rw [chiAB_def, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hterm_j : rename (permRestrict m hm σ) (X (A j) - X (B j) : MvPolynomial (Fin n) ℝ) =
          -(X (A j) - X (B j)) := by
        simp [hAj, hperm_a, hperm_Bj]
      have hrest : ∏ i ∈ Finset.univ.erase j,
            rename (permRestrict m hm σ) (X (A i) - X (B i) : MvPolynomial (Fin n) ℝ) =
          ∏ i ∈ Finset.univ.erase j, (X (A i) - X (B i)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨h1, h2⟩ := hfix_ne i (Finset.mem_erase.mp hi).1
        simp [h1, h2]
      rw [hterm_j, hrest]
      ring
    have hinv : ∑ π : Equiv.Perm (Fin m), rename (permRestrict m hm π)
          (∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ)) =
        -(∑ π : Equiv.Perm (Fin m), rename (permRestrict m hm π)
          (∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ))) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hcomp : permRestrict m hm (π * σ) = permRestrict m hm π * permRestrict m hm σ := by
        ext i
        by_cases hi : (i : ℕ) < m
        · simp [permRestrict_apply, hi, (σ ⟨i, hi⟩).isLt]
        · simp [permRestrict_apply, hi]
      change rename (permRestrict m hm (π * σ)) _ = _
      rw [hcomp]
      change rename (⇑(permRestrict m hm π) ∘ ⇑(permRestrict m hm σ)) _ = _
      rw [← rename_rename, hneg, map_neg]
    have h2 : (2 : ℝ) • ∑ π : Equiv.Perm (Fin m), rename (permRestrict m hm π)
          (∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ)) = 0 := by
      rw [two_smul]
      conv_rhs => rw [← add_neg_cancel (∑ π : Equiv.Perm (Fin m), rename (permRestrict m hm π)
        (∑ A ∈ lowerSeqs B with A j = a, (chiAB A B : MvPolynomial (Fin n) ℝ)))]
      congr 1
    exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, smul_zero]

/-- **Lemma 3.4** (`lem:averaging`). For `f ∈ harmonicSubspace n` and `m ≤ n`, averaging `f`
over all permutations of the first `m` coordinates retains precisely the terms `chiB B` whose
top set `B` is disjoint from `{0, ..., m - 1}`. -/
theorem avgOverFirst_harmonic {n m : ℕ} (hm : m ≤ n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) :
    avgOverFirst m hm f = ∑ d ∈ Finset.range (n / 2 + 1),
      ∑ B : {B : Fin d → Fin n // IsTopSet B},
        if (∀ i : Fin d, m ≤ (B.1 i : ℕ)) then youngFourierCoeff f B • chiB B.1 else 0 := by
  have hadd : ∀ p q, avgOverFirst m hm (p + q) = avgOverFirst m hm p + avgOverFirst m hm q := by
    intro p q; simp [avgOverFirst, map_add, Finset.sum_add_distrib, smul_add]
  have hsmul : ∀ (c : ℝ) p, avgOverFirst m hm (c • p) = c • avgOverFirst m hm p := by
    intro c p
    simp [avgOverFirst, map_smul, ← Finset.smul_sum, smul_comm c]
  have hsum_nat : ∀ (s : Finset ℕ) (g : ℕ → MvPolynomial (Fin n) ℝ),
      avgOverFirst m hm (∑ i ∈ s, g i) = ∑ i ∈ s, avgOverFirst m hm (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [avgOverFirst]
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, Finset.sum_insert ha, ih]
  have hsum_B : ∀ (d : ℕ) (s : Finset {B : Fin d → Fin n // IsTopSet B})
      (g : {B : Fin d → Fin n // IsTopSet B} → MvPolynomial (Fin n) ℝ),
      avgOverFirst m hm (∑ i ∈ s, g i) = ∑ i ∈ s, avgOverFirst m hm (g i) := by
    intro d s g
    induction s using Finset.induction_on with
    | empty => simp [avgOverFirst]
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, Finset.sum_insert ha, ih]
  conv_lhs => rw [youngFourier_expansion hf]
  rw [hsum_nat]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hsum_B]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [hsmul]
  by_cases hdisj : ∀ i : Fin d, m ≤ (B.1 i : ℕ)
  · simp only [hdisj, implies_true, ↓reduceIte, avgOverFirst_chiB_of_disjoint hm hdisj]
  · simp only [hdisj, ↓reduceIte]
    push Not at hdisj
    rw [avgOverFirst_chiB_of_mem hm B.2 hdisj, smul_zero]

theorem avgOverFirst_mem_harmonicSubspace {n m : ℕ} (hm : m ≤ n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) :
    avgOverFirst m hm f ∈ harmonicSubspace n := by
  rw [avgOverFirst_harmonic hm hf]
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.sum_mem _ fun B _ ↦ ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ?_
    exact mem_harmonicSubspace.mpr (isHarmonic_chiB B.2).1
  · exact Submodule.zero_mem _

theorem avgOverFirst_rename_swap {n m : ℕ} (hm : m ≤ n) (f : MvPolynomial (Fin n) ℝ)
    {i j : Fin n} (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    rename (Equiv.swap i j) (avgOverFirst m hm f) = avgOverFirst m hm f := by
  rw [avgOverFirst, map_smul, map_sum]
  congr 1
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
  have hcomp : ∀ π : Equiv.Perm (Fin m),
      (Equiv.swap i j : Fin n → Fin n) ∘ ⇑(permRestrict m hm π) =
        ⇑(permRestrict m hm (σ * π)) := by
    intro π
    ext x
    by_cases hx : (x : ℕ) < m
    · have hπx : ((π ⟨x, hx⟩ : Fin m) : ℕ) < m := (π ⟨x, hx⟩).isLt
      simp only [Function.comp_apply, permRestrict_apply, hx, ↓reduceDIte, Equiv.Perm.mul_apply]
      by_cases h1 : (π ⟨x, hx⟩ : Fin m) = ⟨i, hi⟩
      · have hpi : (⟨(π ⟨x, hx⟩ : ℕ), hπx.trans_le hm⟩ : Fin n) = i :=
          Fin.ext (by simpa [Fin.ext_iff] using h1)
        simp [σ, h1]
      · by_cases h2 : (π ⟨x, hx⟩ : Fin m) = ⟨j, hj⟩
        · have hpj : (⟨(π ⟨x, hx⟩ : ℕ), hπx.trans_le hm⟩ : Fin n) = j :=
            Fin.ext (by simpa [Fin.ext_iff] using h2)
          simp [σ, h2]
        · have hne1 : (⟨(π ⟨x, hx⟩ : ℕ), hπx.trans_le hm⟩ : Fin n) ≠ i := by
            intro h; exact h1 (Fin.ext (by simpa [Fin.ext_iff] using h))
          have hne2 : (⟨(π ⟨x, hx⟩ : ℕ), hπx.trans_le hm⟩ : Fin n) ≠ j := by
            intro h; exact h2 (Fin.ext (by simpa [Fin.ext_iff] using h))
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simp only [Function.comp_apply, permRestrict_apply, hx, ↓reduceDIte]
      have hne1 : x ≠ i := fun h ↦ hx (h ▸ hi)
      have hne2 : x ≠ j := fun h ↦ hx (h ▸ hj)
      exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne1 hne2)
  conv_lhs =>
    arg 2; ext π
    rw [rename_rename, hcomp π]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ rename (permRestrict m hm π) f)

end

end Papers.arxiv_1406_0142
