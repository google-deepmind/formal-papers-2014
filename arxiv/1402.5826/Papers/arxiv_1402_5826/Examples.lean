module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.StanleyDepthInvariance

import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases

/-!
# Concrete Canonical Form Computations, Non-Commutativity, and Variable-by-Variable Trace

Concrete canonical-form evaluations, strict factor inclusions, Stanley depth invariance instances,
non-commutativity of `canonicalFormFactor` with quotients of individual canonical forms, and a
step-by-step variable-by-variable trace over `ℚ`.

## Main declarations

- `Papers.arxiv_1402_5826.exampleCanonicalIdeal1`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_exampleCanonicalIdeal1`,
  `Papers.arxiv_1402_5826.stanleyDepth_exampleCanonicalIdeal1`: two-variable canonical form.
- `Papers.arxiv_1402_5826.exampleFactorI`, `Papers.arxiv_1402_5826.exampleFactorJ`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_exampleFactor`,
  `Papers.arxiv_1402_5826.stanleyDepth_exampleFactor`: three-variable factor canonical form.
- `Papers.arxiv_1402_5826.noncommExampleI`, `Papers.arxiv_1402_5826.noncommExampleJ`,
  `Papers.arxiv_1402_5826.not_canonicalFormIdeal_noncommExampleJ_le_I`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_noncommExample`: failure of naive factor quotient.
- `Papers.arxiv_1402_5826.timingExampleIdeal`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_timingExampleIdeal`: high-degree ideal reduction.
- `Papers.arxiv_1402_5826.appendixIdeal0`, `Papers.arxiv_1402_5826.appendixIdeal1`,
  `Papers.arxiv_1402_5826.appendixIdeal2`, `Papers.arxiv_1402_5826.appendixIdeal3`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_appendixIdeal0`: sequential variable trace.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`):
- Example 1 (lines 198–207): `Papers.arxiv_1402_5826.exampleCanonicalIdeal1`,
  `Papers.arxiv_1402_5826.exampleFactorI`, `Papers.arxiv_1402_5826.exampleFactorJ`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_exampleFactor`.
- Example 2 (lines 211–217): `Papers.arxiv_1402_5826.noncommExampleI`,
  `Papers.arxiv_1402_5826.noncommExampleJ`,
  `Papers.arxiv_1402_5826.not_canonicalFormIdeal_noncommExampleJ_le_I`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_noncommExample`.
- Example 3 (lines 298–323): `Papers.arxiv_1402_5826.timingExampleIdeal`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_timingExampleIdeal`.
- Example 4 (Appendix, lines 332–356): `Papers.arxiv_1402_5826.appendixIdeal0`,
  `Papers.arxiv_1402_5826.appendixIdeal3`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_appendixIdeal0`.
-/

public section

namespace Papers.arxiv_1402_5826

open MvPolynomial

/-! ### Private exponent, antichain, and rank-compression helpers -/

private noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
private noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] private lemma exp2_zero (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]
@[simp] private lemma exp2_one (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]
@[simp] private lemma exp3_zero (a b c : ℕ) : exp3 a b c 0 = a := by simp [exp3]
@[simp] private lemma exp3_one (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]
@[simp] private lemma exp3_two (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]

@[simp] private lemma exp2_le_iff (a b a' b' : ℕ) :
    exp2 a b ≤ exp2 a' b' ↔ a ≤ a' ∧ b ≤ b' := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun h i ↦ ?_⟩
  fin_cases i <;> simp [h.1, h.2]

@[simp] private lemma exp3_le_iff (a b c a' b' c' : ℕ) :
    exp3 a b c ≤ exp3 a' b' c' ↔ a ≤ a' ∧ b ≤ b' ∧ c ≤ c' := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩, fun h i ↦ ?_⟩
  fin_cases i <;> simp [h.1, h.2.1, h.2.2]

private lemma monomial_exp2 (a b : ℕ) :
    MvPolynomial.monomial (exp2 a b) (1 : ℚ) = (X 0 : MvPolynomial (Fin 2) ℚ) ^ a * X 1 ^ b := by
  rw [exp2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma monomial_exp3 (a b c : ℕ) :
    MvPolynomial.monomial (exp3 a b c) (1 : ℚ) =
      (X 0 : MvPolynomial (Fin 3) ℚ) ^ a * X 1 ^ b * X 2 ^ c := by
  rw [exp3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private noncomputable abbrev spanGen {σ : Type*} (B : Finset (σ →₀ ℕ)) :
    Ideal (MvPolynomial σ ℚ) :=
  Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : ℚ)) '' (B : Set (σ →₀ ℕ)))

private lemma isAntichain_pair {P : Type*} [Preorder P] [DecidableEq P] {a b : P}
    (h : ¬ a ≤ b ∧ ¬ b ≤ a) : IsAntichain (· ≤ ·) (({a, b} : Finset P) : Set P) := by
  rintro x hx y hy hne hle
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

private lemma isAntichain_triple {P : Type*} [Preorder P] [DecidableEq P] {a b c : P}
    (h : ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) :
    IsAntichain (· ≤ ·) (({a, b, c} : Finset P) : Set P) := by
  rintro x hx y hy hne hle
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

private lemma monomial_one_mem_span_iff {σ : Type*} (S : Set (σ →₀ ℕ)) (γ : σ →₀ ℕ) :
    MvPolynomial.monomial γ (1 : ℚ) ∈
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : ℚ)) '' S) ↔ ∃ α ∈ S, α ≤ γ := by
  rw [MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]; simp

private lemma spanGen_le_of_forall {σ : Type*} {B C : Finset (σ →₀ ℕ)}
    {I J : Ideal (MvPolynomial σ ℚ)} (hJ : J = spanGen B) (hI : I = spanGen C)
    (h : ∀ β ∈ B, ∃ α ∈ C, α ≤ β) : J ≤ I := by
  rw [hJ, hI, spanGen, spanGen, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨α, hα, hle⟩ := h β hβ; exact (monomial_one_mem_span_iff _ _).mpr ⟨α, hα, hle⟩

private lemma not_le_spanGen_of_forall {σ : Type*} {I J : Ideal (MvPolynomial σ ℚ)}
    (B : Finset (σ →₀ ℕ)) (γ : σ →₀ ℕ) (hγI : MvPolynomial.monomial γ (1 : ℚ) ∈ I)
    (hJ : J = spanGen B) (hnot : ∀ β ∈ B, ¬ β ≤ γ) : ¬ I ≤ J := fun hle ↦ by
  have hmem := hle hγI
  rw [hJ, spanGen, monomial_one_mem_span_iff] at hmem
  obtain ⟨β, hβ, hβle⟩ := hmem; exact hnot β hβ hβle

private lemma nontrivial_monomialFactor_of_lt {K σ : Type*} [CommRing K]
    {I J : Ideal (MvPolynomial σ K)} (h : J < I) : Nontrivial (MonomialFactor K σ I J) := by
  obtain ⟨p, hpI, hpJ⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt h)
  refine nontrivial_of_ne (Submodule.Quotient.mk ⟨p, hpI⟩) 0 fun h0 ↦ ?_
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0; exact hpJ h0

private def HasEnteringListAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) (l : List ℕ) : Prop :=
  List.Pairwise (· < ·) l ∧ (∀ t ∈ l, 1 ≤ t) ∧ ∀ r, r ∈ enteringExponentFinsetAt x B ↔ r ∈ l

private lemma entering_pair {σ : Type*} [DecidableEq σ] (x : σ) {α₁ α₂ : σ →₀ ℕ} (l : List ℕ)
    (hl : List.Pairwise (· < ·) l) (hpos : ∀ t ∈ l, 1 ≤ t)
    (h : ∀ r, (1 ≤ r ∧ (α₁ x = r ∨ α₂ x = r)) ↔ r ∈ l) : HasEnteringListAt x {α₁, α₂} l :=
  ⟨hl, hpos, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]; exact h r⟩

private lemma entering_triple {σ : Type*} [DecidableEq σ] (x : σ) {α₁ α₂ α₃ : σ →₀ ℕ}
    (l : List ℕ) (hl : List.Pairwise (· < ·) l) (hpos : ∀ t ∈ l, 1 ≤ t)
    (h : ∀ r, (1 ≤ r ∧ (α₁ x = r ∨ α₂ x = r ∨ α₃ x = r)) ↔ r ∈ l) :
    HasEnteringListAt x {α₁, α₂, α₃} l :=
  ⟨hl, hpos, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]; exact h r⟩

private def rankInList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, r => if r = 0 then 0 else if r = x then 1 else rankInList xs r + 1

private lemma exists_getElem_rankInList {l : List ℕ} (hl : List.Pairwise (· < ·) l)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ∈ l) :
    ∃ (i : ℕ) (hi : i < l.length), l[i] = r ∧ rankInList l r = i + 1 := by
  induction l with
  | nil => cases hr
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact ⟨0, by simp, rfl, by simp [rankInList, Nat.ne_of_gt hr1]⟩
    · have hxr : r ≠ x := ne_of_gt (hl.1 r hmem)
      obtain ⟨j, hj, hget, hrank⟩ := ih hl.2 hmem
      exact ⟨j + 1, Nat.succ_lt_succ hj, hget, by simp [rankInList, Nat.ne_of_gt hr1, hxr, hrank]⟩

private lemma compressCoord_eq_succ_of_mem_list {S : Finset ℕ} (l : List ℕ)
    (hl : List.Pairwise (· < ·) l) (hpos : ∀ t ∈ l, 1 ≤ t)
    (hS : ∀ t, t ∈ S ↔ t ∈ l) (i : ℕ) (hi : i < l.length) : compressCoord S l[i] = i + 1 := by
  rw [compressCoord_of_pos S (hpos l[i] (List.getElem_mem hi))]
  have hfilt : S.filter (fun t ↦ 1 ≤ t ∧ t ≤ l[i]) = (l.take (i + 1)).toFinset := by
    ext t; simp only [Finset.mem_filter, List.mem_toFinset, hS]
    have hmono := List.pairwise_iff_getElem.mp hl
    refine ⟨fun ⟨htl, _, htle⟩ ↦ ?_, fun htake ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htl
      have : j < i + 1 := by
        by_contra hnot; exact absurd (hmono i j hi hj (by omega)) (by omega)
      exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp htake
      have hjl : j < l.length := by omega
      refine ⟨List.getElem_mem hjl, hpos l[j] (List.getElem_mem hjl), ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : j < i + 1)) with rfl | hlt
      · exact le_rfl
      · exact (hmono j i hjl hi hlt).le
  rw [hfilt, List.toFinset_card_of_nodup ((hl.imp ne_of_lt).sublist (List.take_sublist _ _)),
    List.length_take, Nat.min_eq_left (by omega)]

private lemma compressCoord_eq_rankInList {σ : Type*} {x : σ} {B : Finset (σ →₀ ℕ)} {l : List ℕ}
    (hL : HasEnteringListAt x B l) {α : σ →₀ ℕ} (hα : α ∈ B) :
    compressCoord (enteringExponentFinsetAt x B) (α x) = rankInList l (α x) := by
  by_cases h0 : α x = 0
  · cases l <;> simp [h0, rankInList]
  · have hr1 : 1 ≤ α x := Nat.one_le_iff_ne_zero.mpr h0
    have hmem : α x ∈ l :=
      (hL.2.2 (α x)).mp ((mem_enteringExponentFinsetAt x B (α x)).mpr ⟨hr1, α, hα, rfl⟩)
    obtain ⟨i, hi, hget, hrank⟩ := exists_getElem_rankInList hL.1 hr1 hmem
    rw [hrank, ← hget]; exact compressCoord_eq_succ_of_mem_list l hL.1 hL.2.1 hL.2.2 i hi

private lemma compressExponent_exp2_eq {B : Finset (Fin 2 →₀ ℕ)} {l₀ l₁ : List ℕ}
    (h0 : HasEnteringListAt 0 B l₀) (h1 : HasEnteringListAt 1 B l₁)
    (a b : ℕ) (hα : exp2 a b ∈ B) :
    compressExponent B (exp2 a b) = exp2 (rankInList l₀ a) (rankInList l₁ b) := by
  ext i; fin_cases i
  · simpa [compressExponent_apply] using compressCoord_eq_rankInList h0 hα
  · simpa [compressExponent_apply] using compressCoord_eq_rankInList h1 hα

private lemma compressExponent_exp3_eq {B : Finset (Fin 3 →₀ ℕ)} {l₀ l₁ l₂ : List ℕ}
    (h0 : HasEnteringListAt 0 B l₀) (h1 : HasEnteringListAt 1 B l₁)
    (h2 : HasEnteringListAt 2 B l₂) (a b c : ℕ) (hα : exp3 a b c ∈ B) :
    compressExponent B (exp3 a b c) =
      exp3 (rankInList l₀ a) (rankInList l₁ b) (rankInList l₂ c) := by
  ext i; fin_cases i
  · simpa [compressExponent_apply] using compressCoord_eq_rankInList h0 hα
  · simpa [compressExponent_apply] using compressCoord_eq_rankInList h1 hα
  · simpa [compressExponent_apply] using compressCoord_eq_rankInList h2 hα

private lemma exists_canonicalFormFactor_union {σ : Type*} [Finite σ] {BI BJ : Finset (σ →₀ ℕ)}
    {I J : Ideal (MvPolynomial σ ℚ)} (hI : I = spanGen BI) (hJ : J = spanGen BJ)
    (haI : IsAntichain (· ≤ ·) (BI : Set (σ →₀ ℕ)))
    (haJ : IsAntichain (· ≤ ·) (BJ : Set (σ →₀ ℕ))) :
    ∃ B : Finset (σ →₀ ℕ), (∀ α, α ∈ B ↔ α ∈ BI ∨ α ∈ BJ) ∧
      canonicalFormFactor ℚ I J =
        (Ideal.span ((fun α ↦ MvPolynomial.monomial (compressExponent B α) (1 : ℚ)) ''
            (BI : Set (σ →₀ ℕ))),
          Ideal.span ((fun α ↦ MvPolynomial.monomial (compressExponent B α) (1 : ℚ)) ''
            (BJ : Set (σ →₀ ℕ)))) := by
  classical
  refine ⟨BI ∪ BJ, fun _ ↦ Finset.mem_union, ?_⟩
  rw [hI, hJ]; exact canonicalFormFactor_span_antichain haI haJ

private lemma compressExponentAt_exp3_eq {x : Fin 3} {B : Finset (Fin 3 →₀ ℕ)} {l : List ℕ}
    (hx : HasEnteringListAt x B l) (a b c : ℕ) (hα : exp3 a b c ∈ B) :
    compressExponentAt x B (exp3 a b c) =
      exp3 (if x = 0 then rankInList l a else a)
        (if x = 1 then rankInList l b else b)
        (if x = 2 then rankInList l c else c) := by
  ext i; fin_cases x <;> fin_cases i <;>
    first | (simp; done) | simpa using compressCoord_eq_rankInList hx hα

private lemma canonicalFormIdealAt_of_entering3 (x : Fin 3) {l : List ℕ}
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℕ} {I J : Ideal (MvPolynomial (Fin 3) ℚ)}
    (hI : I = spanGen {exp3 a₁ b₁ c₁, exp3 a₂ b₂ c₂, exp3 a₃ b₃ c₃})
    (ha : IsAntichain (· ≤ ·)
      (({exp3 a₁ b₁ c₁, exp3 a₂ b₂ c₂, exp3 a₃ b₃ c₃} : Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ)))
    (hx : HasEnteringListAt x {exp3 a₁ b₁ c₁, exp3 a₂ b₂ c₂, exp3 a₃ b₃ c₃} l)
    (hJ : Ideal.span
      {MvPolynomial.monomial (exp3 (if x = 0 then rankInList l a₁ else a₁)
          (if x = 1 then rankInList l b₁ else b₁) (if x = 2 then rankInList l c₁ else c₁)) (1 : ℚ),
        MvPolynomial.monomial (exp3 (if x = 0 then rankInList l a₂ else a₂)
          (if x = 1 then rankInList l b₂ else b₂) (if x = 2 then rankInList l c₂ else c₂)) (1 : ℚ),
        MvPolynomial.monomial (exp3 (if x = 0 then rankInList l a₃ else a₃)
          (if x = 1 then rankInList l b₃ else b₃) (if x = 2 then rankInList l c₃ else c₃)) (1 : ℚ)}
      = J) : canonicalFormIdealAt ℚ x I = J := by
  rw [hI, canonicalFormIdealAt_span_antichain x ha]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rwa [compressExponentAt_exp3_eq hx a₁ b₁ c₁ (by simp),
    compressExponentAt_exp3_eq hx a₂ b₂ c₂ (by simp),
    compressExponentAt_exp3_eq hx a₃ b₃ c₃ (by simp)]

private lemma hasIdealTypeAt_of_entering {σ : Type*} {x : σ} {l : List ℕ}
    {B : Finset (σ →₀ ℕ)} (hanti : IsAntichain (· ≤ ·) (B : Set (σ →₀ ℕ)))
    {I : Ideal (MvPolynomial σ ℚ)} (hI : I = spanGen B) (hL : HasEnteringListAt x B l) :
    HasIdealTypeAt x l I := by
  have hmon : MvPolynomial.IsMonomialIdeal I :=
    hI ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hmin : (B : Set (σ →₀ ℕ)) = MvPolynomial.minimalMonomialExponents I :=
    hmon.eq_minimalMonomialExponents_iff.mpr ⟨hanti, hI⟩
  refine ⟨hL.1, hL.2.1, fun r hr ↦ ?_⟩
  rw [← hL.2.2 r, mem_enteringExponentFinsetAt, ← hmin]; simp [hr, entersInMonomial_iff]

/-! ### 1. Two-variable ideal canonical form -/

/-- Two-variable monomial ideal `(X 0 ^ 4, X 0 ^ 3 * X 1 ^ 7)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def exampleCanonicalIdeal1 : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 4, X 0 ^ 3 * X 1 ^ 7}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.exampleCanonicalIdeal1`. -/
lemma exampleCanonicalIdeal1_def :
    exampleCanonicalIdeal1 = Ideal.span {X 0 ^ 4, X 0 ^ 3 * X 1 ^ 7} := by rfl

private lemma exampleCanonicalIdeal1_eq : exampleCanonicalIdeal1 = spanGen {exp2 4 0, exp2 3 7} :=
  by simp [exampleCanonicalIdeal1_def, spanGen, monomial_exp2]

/-- `exampleCanonicalIdeal1` is a monomial ideal in `MvPolynomial (Fin 2) ℚ`. -/
theorem isMonomialIdeal_exampleCanonicalIdeal1 :
    MvPolynomial.IsMonomialIdeal exampleCanonicalIdeal1 :=
  exampleCanonicalIdeal1_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- The canonical form of `exampleCanonicalIdeal1` is `(X 0 ^ 2, X 0 * X 1)`. -/
theorem canonicalFormIdeal_exampleCanonicalIdeal1 :
    canonicalFormIdeal ℚ exampleCanonicalIdeal1 = Ideal.span {X 0 ^ 2, X 0 * X 1} := by
  have h0 : HasEnteringListAt 0 {exp2 4 0, exp2 3 7} [3, 4] :=
    entering_pair 0 [3, 4] (by simp) (by simp) (by simp; omega)
  have h1 : HasEnteringListAt 1 {exp2 4 0, exp2 3 7} [7] :=
    entering_pair 1 [7] (by simp) (by simp) (by simp; omega)
  rw [exampleCanonicalIdeal1_eq, canonicalFormIdeal_span_antichain (isAntichain_pair (by simp))]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [compressExponent_exp2_eq h0 h1 4 0 (by simp), compressExponent_exp2_eq h0 h1 3 7 (by simp),
    monomial_exp2, monomial_exp2]; simp [rankInList]

/-- `canonicalFormIdeal ℚ exampleCanonicalIdeal1` satisfies `IsCanonicalFormIdeal`. -/
theorem isCanonicalFormIdeal_canonicalFormIdeal_exampleCanonicalIdeal1 :
    IsCanonicalFormIdeal (canonicalFormIdeal ℚ exampleCanonicalIdeal1) :=
  isCanonicalFormIdeal_canonicalFormIdeal exampleCanonicalIdeal1

/-- `exampleCanonicalIdeal1` and `(X 0 ^ 2, X 0 * X 1)` have equal Stanley depth. -/
theorem stanleyDepth_exampleCanonicalIdeal1 :
    stanleyDepth (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece ℚ (Fin 2))
      (exampleCanonicalIdeal1 : Submodule (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) =
      stanleyDepth (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece ℚ (Fin 2))
        ((Ideal.span {X 0 ^ 2, X 0 * X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) :
          Submodule (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) := by
  rw [stanleyDepth_canonicalFormIdeal isMonomialIdeal_exampleCanonicalIdeal1,
    canonicalFormIdeal_exampleCanonicalIdeal1]

/-! ### 2. Three-variable monomial factor canonical form -/

/-- Numerator ideal `(X 0 ^ 10 * X 1 ^ 5, X 0 ^ 4 * X 1 * X 2 ^ 7, X 1 ^ 3 * X 2 ^ 7)`. -/
noncomputable def exampleFactorI : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 10 * X 1 ^ 5, X 0 ^ 4 * X 1 * X 2 ^ 7, X 1 ^ 3 * X 2 ^ 7}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.exampleFactorI`. -/
lemma exampleFactorI_def : exampleFactorI =
    Ideal.span {X 0 ^ 10 * X 1 ^ 5, X 0 ^ 4 * X 1 * X 2 ^ 7, X 1 ^ 3 * X 2 ^ 7} := by rfl

/-- Denominator ideal
`(X 0 ^ 10 * X 1 ^ 20 * X 2 ^ 2, X 0 ^ 3 * X 1 ^ 4 * X 2 ^ 13, X 0 ^ 9 * X 1 ^ 2 * X 2 ^ 7)`. -/
noncomputable def exampleFactorJ : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 10 * X 1 ^ 20 * X 2 ^ 2, X 0 ^ 3 * X 1 ^ 4 * X 2 ^ 13,
    X 0 ^ 9 * X 1 ^ 2 * X 2 ^ 7}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.exampleFactorJ`. -/
lemma exampleFactorJ_def : exampleFactorJ =
    Ideal.span {X 0 ^ 10 * X 1 ^ 20 * X 2 ^ 2, X 0 ^ 3 * X 1 ^ 4 * X 2 ^ 13,
      X 0 ^ 9 * X 1 ^ 2 * X 2 ^ 7} := by rfl

/-- Compressed numerator ideal `(X 0 ^ 4 * X 1 ^ 5, X 0 ^ 2 * X 1 * X 2 ^ 2, X 1 ^ 3 * X 2 ^ 2)`. -/
noncomputable def exampleFactorCanonI : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 4 * X 1 ^ 5, X 0 ^ 2 * X 1 * X 2 ^ 2, X 1 ^ 3 * X 2 ^ 2}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.exampleFactorCanonI`. -/
lemma exampleFactorCanonI_def : exampleFactorCanonI =
    Ideal.span {X 0 ^ 4 * X 1 ^ 5, X 0 ^ 2 * X 1 * X 2 ^ 2, X 1 ^ 3 * X 2 ^ 2} := by rfl

/-- Compressed denominator ideal
`(X 0 ^ 4 * X 1 ^ 6 * X 2, X 0 * X 1 ^ 4 * X 2 ^ 3, X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2)`. -/
noncomputable def exampleFactorCanonJ : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 4 * X 1 ^ 6 * X 2, X 0 * X 1 ^ 4 * X 2 ^ 3, X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.exampleFactorCanonJ`. -/
lemma exampleFactorCanonJ_def : exampleFactorCanonJ =
    Ideal.span {X 0 ^ 4 * X 1 ^ 6 * X 2, X 0 * X 1 ^ 4 * X 2 ^ 3,
      X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 2} := by rfl

private lemma exampleFactorI_eq :
    exampleFactorI = spanGen {exp3 10 5 0, exp3 4 1 7, exp3 0 3 7} := by
  simp [exampleFactorI_def, spanGen, monomial_exp3]
private lemma exampleFactorJ_eq :
    exampleFactorJ = spanGen {exp3 10 20 2, exp3 3 4 13, exp3 9 2 7} := by
  simp [exampleFactorJ_def, spanGen, monomial_exp3]

/-- `exampleFactorI` is a monomial ideal in `MvPolynomial (Fin 3) ℚ`. -/
theorem isMonomialIdeal_exampleFactorI : MvPolynomial.IsMonomialIdeal exampleFactorI :=
  exampleFactorI_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- `exampleFactorJ` is a monomial ideal in `MvPolynomial (Fin 3) ℚ`. -/
theorem isMonomialIdeal_exampleFactorJ : MvPolynomial.IsMonomialIdeal exampleFactorJ :=
  exampleFactorJ_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Strict inclusion `exampleFactorJ < exampleFactorI` in `MvPolynomial (Fin 3) ℚ`. -/
theorem exampleFactorJ_lt_exampleFactorI : exampleFactorJ < exampleFactorI := by
  refine lt_of_le_not_ge (spanGen_le_of_forall exampleFactorJ_eq exampleFactorI_eq ?_)
    (not_le_spanGen_of_forall _ (exp3 10 5 0)
      (by rw [exampleFactorI_eq]; exact Ideal.subset_span ⟨_, by simp, rfl⟩)
      exampleFactorJ_eq (by simp))
  rintro β hβ; simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
  rcases hβ with rfl | rfl | rfl
  · exact ⟨exp3 10 5 0, by simp, by simp⟩
  · exact ⟨exp3 0 3 7, by simp, by simp⟩
  · exact ⟨exp3 4 1 7, by simp, by simp⟩

/-- The factor module `MonomialFactor ℚ (Fin 3) exampleFactorI exampleFactorJ` is nontrivial. -/
theorem nontrivial_monomialFactor_exampleFactor :
    Nontrivial (MonomialFactor ℚ (Fin 3) exampleFactorI exampleFactorJ) :=
  nontrivial_monomialFactor_of_lt exampleFactorJ_lt_exampleFactorI

/-- The canonical form of `(exampleFactorI, exampleFactorJ)` is
`(exampleFactorCanonI, exampleFactorCanonJ)`. -/
theorem canonicalFormFactor_exampleFactor :
    canonicalFormFactor ℚ exampleFactorI exampleFactorJ =
      (exampleFactorCanonI, exampleFactorCanonJ) := by
  obtain ⟨B, hB, hcf⟩ := exists_canonicalFormFactor_union exampleFactorI_eq exampleFactorJ_eq
    (isAntichain_triple (by simp)) (isAntichain_triple (by simp))
  have h0 : HasEnteringListAt 0 B [3, 4, 9, 10] := ⟨by simp, by simp, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, hB, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, exists_eq_or_imp, exists_eq_left, exp3_zero, List.mem_cons, List.not_mem_nil,
      or_false]; omega⟩
  have h1 : HasEnteringListAt 1 B [1, 2, 3, 4, 5, 20] := ⟨by simp, by simp, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, hB, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, exists_eq_or_imp, exists_eq_left, exp3_one, List.mem_cons, List.not_mem_nil,
      or_false]; omega⟩
  have h2 : HasEnteringListAt 2 B [2, 7, 13] := ⟨by simp, by simp, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, hB, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, exists_eq_or_imp, exists_eq_left, exp3_two, List.mem_cons, List.not_mem_nil,
      or_false]; omega⟩
  rw [hcf, Prod.mk.injEq]; constructor
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [compressExponent_exp3_eq h0 h1 h2 10 5 0 ((hB _).mpr (Or.inl (by simp))),
      compressExponent_exp3_eq h0 h1 h2 4 1 7 ((hB _).mpr (Or.inl (by simp))),
      compressExponent_exp3_eq h0 h1 h2 0 3 7 ((hB _).mpr (Or.inl (by simp))),
      monomial_exp3, monomial_exp3, monomial_exp3, exampleFactorCanonI_def]; simp [rankInList]
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [compressExponent_exp3_eq h0 h1 h2 10 20 2 ((hB _).mpr (Or.inr (by simp))),
      compressExponent_exp3_eq h0 h1 h2 3 4 13 ((hB _).mpr (Or.inr (by simp))),
      compressExponent_exp3_eq h0 h1 h2 9 2 7 ((hB _).mpr (Or.inr (by simp))),
      monomial_exp3, monomial_exp3, monomial_exp3, exampleFactorCanonJ_def]; simp [rankInList]

/-- `(exampleFactorCanonI, exampleFactorCanonJ)` satisfies `IsCanonicalFormFactor`. -/
theorem isCanonicalFormFactor_exampleFactorCanon :
    IsCanonicalFormFactor exampleFactorCanonI exampleFactorCanonJ := by
  have h := isCanonicalFormFactor_canonicalFormFactor (K := ℚ) exampleFactorI exampleFactorJ
  rwa [canonicalFormFactor_exampleFactor] at h

/-- Strict inclusion `exampleFactorCanonJ < exampleFactorCanonI` for the compressed ideals. -/
theorem exampleFactorCanonJ_lt_exampleFactorCanonI :
    exampleFactorCanonJ < exampleFactorCanonI := by
  have hle : exampleFactorCanonJ ≤ exampleFactorCanonI := by
    have h := canonicalFormFactor_snd_le_fst (K := ℚ) isMonomialIdeal_exampleFactorI
      isMonomialIdeal_exampleFactorJ exampleFactorJ_lt_exampleFactorI.le
    rwa [canonicalFormFactor_exampleFactor] at h
  exact lt_of_le_not_ge hle (not_le_spanGen_of_forall {exp3 4 6 1, exp3 1 4 3, exp3 3 2 2}
    (exp3 4 5 0) (by
      rw [monomial_exp3, exampleFactorCanonI_def]
      simpa using Ideal.subset_span (Set.mem_insert (X (0 : Fin 3) ^ 4 * X 1 ^ 5) _))
    (by simp [exampleFactorCanonJ_def, spanGen, monomial_exp3]) (by simp))

/-- `(exampleFactorI, exampleFactorJ)` and `(exampleFactorCanonI, exampleFactorCanonJ)` have equal
Stanley depth. -/
theorem stanleyDepth_exampleFactor :
    stanleyDepth (monomialFactorPiece ℚ exampleFactorI exampleFactorJ) =
      stanleyDepth (monomialFactorPiece ℚ exampleFactorCanonI exampleFactorCanonJ) := by
  have h := stanleyDepth_monomialFactor_canonicalFormFactor (K := ℚ)
    isMonomialIdeal_exampleFactorI isMonomialIdeal_exampleFactorJ
  rwa [canonicalFormFactor_exampleFactor] at h

/-! ### 3. Non-commutativity of factor canonical form with quotient of canonical forms -/

/-- Monomial ideal `(X 0 ^ 4, X 1 ^ 10, X 0 ^ 2 * X 1 ^ 7)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def noncommExampleI : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 4, X 1 ^ 10, X 0 ^ 2 * X 1 ^ 7}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.noncommExampleI`. -/
lemma noncommExampleI_def :
    noncommExampleI = Ideal.span {X 0 ^ 4, X 1 ^ 10, X 0 ^ 2 * X 1 ^ 7} := by rfl

/-- Monomial ideal `(X 0 ^ 20, X 1 ^ 30)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def noncommExampleJ : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 20, X 1 ^ 30}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.noncommExampleJ`. -/
lemma noncommExampleJ_def : noncommExampleJ = Ideal.span {X 0 ^ 20, X 1 ^ 30} := by rfl

private lemma noncommExampleI_eq : noncommExampleI = spanGen {exp2 4 0, exp2 0 10, exp2 2 7} := by
  simp [noncommExampleI_def, spanGen, monomial_exp2]
private lemma noncommExampleJ_eq : noncommExampleJ = spanGen {exp2 20 0, exp2 0 30} := by
  simp [noncommExampleJ_def, spanGen, monomial_exp2]

/-- `noncommExampleI` is a monomial ideal in `MvPolynomial (Fin 2) ℚ`. -/
theorem isMonomialIdeal_noncommExampleI : MvPolynomial.IsMonomialIdeal noncommExampleI :=
  noncommExampleI_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
/-- `noncommExampleJ` is a monomial ideal in `MvPolynomial (Fin 2) ℚ`. -/
theorem isMonomialIdeal_noncommExampleJ : MvPolynomial.IsMonomialIdeal noncommExampleJ :=
  noncommExampleJ_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Strict inclusion `noncommExampleJ < noncommExampleI` in `MvPolynomial (Fin 2) ℚ`. -/
theorem noncommExampleJ_lt_noncommExampleI : noncommExampleJ < noncommExampleI := by
  refine lt_of_le_not_ge (spanGen_le_of_forall noncommExampleJ_eq noncommExampleI_eq ?_)
    (not_le_spanGen_of_forall _ (exp2 4 0)
      (by rw [noncommExampleI_eq]; exact Ideal.subset_span ⟨_, by simp, rfl⟩)
      noncommExampleJ_eq (by simp))
  rintro β hβ; simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
  rcases hβ with rfl | rfl
  · exact ⟨exp2 4 0, by simp, by simp⟩
  · exact ⟨exp2 0 10, by simp, by simp⟩

/-- The individual canonical form of `noncommExampleI` is `(X 0 ^ 2, X 1 ^ 2, X 0 * X 1)`. -/
theorem canonicalFormIdeal_noncommExampleI :
    canonicalFormIdeal ℚ noncommExampleI = Ideal.span {X 0 ^ 2, X 1 ^ 2, X 0 * X 1} := by
  have h0 : HasEnteringListAt 0 {exp2 4 0, exp2 0 10, exp2 2 7} [2, 4] :=
    entering_triple 0 [2, 4] (by simp) (by simp) (by simp; omega)
  have h1 : HasEnteringListAt 1 {exp2 4 0, exp2 0 10, exp2 2 7} [7, 10] :=
    entering_triple 1 [7, 10] (by simp) (by simp) (by simp; omega)
  rw [noncommExampleI_eq, canonicalFormIdeal_span_antichain (isAntichain_triple (by simp))]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [compressExponent_exp2_eq h0 h1 4 0 (by simp), compressExponent_exp2_eq h0 h1 0 10 (by simp),
    compressExponent_exp2_eq h0 h1 2 7 (by simp), monomial_exp2, monomial_exp2, monomial_exp2]
  simp [rankInList]

/-- The individual canonical form of `noncommExampleJ` is `(X 0, X 1)`. -/
theorem canonicalFormIdeal_noncommExampleJ :
    canonicalFormIdeal ℚ noncommExampleJ = Ideal.span {X 0, X 1} := by
  have h0 : HasEnteringListAt 0 {exp2 20 0, exp2 0 30} [20] :=
    entering_pair 0 [20] (by simp) (by simp) (by simp; omega)
  have h1 : HasEnteringListAt 1 {exp2 20 0, exp2 0 30} [30] :=
    entering_pair 1 [30] (by simp) (by simp) (by simp; omega)
  rw [noncommExampleJ_eq, canonicalFormIdeal_span_antichain (isAntichain_pair (by simp))]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [compressExponent_exp2_eq h0 h1 20 0 (by simp), compressExponent_exp2_eq h0 h1 0 30 (by simp),
    monomial_exp2, monomial_exp2]; simp [rankInList]

/-- `canonicalFormIdeal ℚ noncommExampleJ` is not contained in
`canonicalFormIdeal ℚ noncommExampleI`. -/
theorem not_canonicalFormIdeal_noncommExampleJ_le_I :
    ¬ (canonicalFormIdeal ℚ noncommExampleJ ≤ canonicalFormIdeal ℚ noncommExampleI) := by
  rw [canonicalFormIdeal_noncommExampleJ, canonicalFormIdeal_noncommExampleI]
  exact not_le_spanGen_of_forall {exp2 2 0, exp2 0 2, exp2 1 1} (exp2 1 0)
    (by rw [monomial_exp2]; simpa using Ideal.subset_span (Set.mem_insert (X (0 : Fin 2)) _))
    (by simp [spanGen, monomial_exp2]) (by simp)

/-- The joint canonical form of `(noncommExampleI, noncommExampleJ)` is
`((X 0 ^ 2, X 1 ^ 2, X 0 * X 1), (X 0 ^ 3, X 1 ^ 3))`. -/
theorem canonicalFormFactor_noncommExample :
    canonicalFormFactor ℚ noncommExampleI noncommExampleJ =
      (Ideal.span {X 0 ^ 2, X 1 ^ 2, X 0 * X 1}, Ideal.span {X 0 ^ 3, X 1 ^ 3}) := by
  obtain ⟨B, hB, hcf⟩ := exists_canonicalFormFactor_union noncommExampleI_eq noncommExampleJ_eq
    (isAntichain_triple (by simp)) (isAntichain_pair (by simp))
  have h0 : HasEnteringListAt 0 B [2, 4, 20] := ⟨by simp, by simp, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, hB, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, exists_eq_or_imp, exists_eq_left, exp2_zero, List.mem_cons, List.not_mem_nil,
      or_false]; omega⟩
  have h1 : HasEnteringListAt 1 B [7, 10, 30] := ⟨by simp, by simp, fun r ↦ by
    simp only [mem_enteringExponentFinsetAt, hB, Finset.mem_insert, Finset.mem_singleton,
      or_assoc, exists_eq_or_imp, exists_eq_left, exp2_one, List.mem_cons, List.not_mem_nil,
      or_false]; omega⟩
  rw [hcf, Prod.mk.injEq]; constructor
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [compressExponent_exp2_eq h0 h1 4 0 ((hB _).mpr (Or.inl (by simp))),
      compressExponent_exp2_eq h0 h1 0 10 ((hB _).mpr (Or.inl (by simp))),
      compressExponent_exp2_eq h0 h1 2 7 ((hB _).mpr (Or.inl (by simp))),
      monomial_exp2, monomial_exp2, monomial_exp2]; simp [rankInList]
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [compressExponent_exp2_eq h0 h1 20 0 ((hB _).mpr (Or.inr (by simp))),
      compressExponent_exp2_eq h0 h1 0 30 ((hB _).mpr (Or.inr (by simp))),
      monomial_exp2, monomial_exp2]; simp [rankInList]

/-! ### 4. High-degree three-variable benchmark ideal -/

/-- Three-variable monomial ideal
`(X 0 ^ 100 * X 1 * X 2, X 0 ^ 50 * X 1 * X 2 ^ 50, X 0 ^ 50 * X 1 ^ 50 * X 2)`. -/
noncomputable def timingExampleIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 100 * X 1 * X 2, X 0 ^ 50 * X 1 * X 2 ^ 50, X 0 ^ 50 * X 1 ^ 50 * X 2}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.timingExampleIdeal`. -/
lemma timingExampleIdeal_def : timingExampleIdeal =
    Ideal.span {X 0 ^ 100 * X 1 * X 2, X 0 ^ 50 * X 1 * X 2 ^ 50,
      X 0 ^ 50 * X 1 ^ 50 * X 2} := by rfl

private lemma timingExampleIdeal_eq :
    timingExampleIdeal = spanGen {exp3 100 1 1, exp3 50 1 50, exp3 50 50 1} := by
  simp [timingExampleIdeal_def, spanGen, monomial_exp3]

/-- `timingExampleIdeal` is a monomial ideal in `MvPolynomial (Fin 3) ℚ`. -/
theorem isMonomialIdeal_timingExampleIdeal : MvPolynomial.IsMonomialIdeal timingExampleIdeal :=
  timingExampleIdeal_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- The canonical form of `timingExampleIdeal` is
`(X 0 ^ 2 * X 1 * X 2, X 0 * X 1 * X 2 ^ 2, X 0 * X 1 ^ 2 * X 2)`. -/
theorem canonicalFormIdeal_timingExampleIdeal :
    canonicalFormIdeal ℚ timingExampleIdeal =
      Ideal.span {X 0 ^ 2 * X 1 * X 2, X 0 * X 1 * X 2 ^ 2, X 0 * X 1 ^ 2 * X 2} := by
  let B : Finset (Fin 3 →₀ ℕ) := {exp3 100 1 1, exp3 50 1 50, exp3 50 50 1}
  have h0 : HasEnteringListAt 0 B [50, 100] :=
    entering_triple 0 [50, 100] (by simp) (by simp) (by simp; omega)
  have h1 : HasEnteringListAt 1 B [1, 50] :=
    entering_triple 1 [1, 50] (by simp) (by simp) (by simp; omega)
  have h2 : HasEnteringListAt 2 B [1, 50] :=
    entering_triple 2 [1, 50] (by simp) (by simp) (by simp; omega)
  rw [timingExampleIdeal_eq, canonicalFormIdeal_span_antichain (isAntichain_triple (by simp))]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [compressExponent_exp3_eq h0 h1 h2 100 1 1 (by dsimp [B]; simp),
    compressExponent_exp3_eq h0 h1 h2 50 1 50 (by dsimp [B]; simp),
    compressExponent_exp3_eq h0 h1 h2 50 50 1 (by dsimp [B]; simp),
    monomial_exp3, monomial_exp3, monomial_exp3]; simp [rankInList]

/-! ### 5. Variable-by-variable trace of canonical form reduction -/

/-- Initial three-variable monomial ideal `(X 0 ^ 13, X 0 ^ 4 * X 1 ^ 7, X 1 ^ 7 * X 2 ^ 10)`. -/
noncomputable def appendixIdeal0 : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 13, X 0 ^ 4 * X 1 ^ 7, X 1 ^ 7 * X 2 ^ 10}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.appendixIdeal0`. -/
lemma appendixIdeal0_def :
    appendixIdeal0 = Ideal.span {X 0 ^ 13, X 0 ^ 4 * X 1 ^ 7, X 1 ^ 7 * X 2 ^ 10} := by rfl

/-- First intermediate ideal `(X 0 ^ 2, X 0 * X 1 ^ 7, X 1 ^ 7 * X 2 ^ 10)`. -/
noncomputable def appendixIdeal1 : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1 ^ 7, X 1 ^ 7 * X 2 ^ 10}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.appendixIdeal1`. -/
lemma appendixIdeal1_def :
    appendixIdeal1 = Ideal.span {X 0 ^ 2, X 0 * X 1 ^ 7, X 1 ^ 7 * X 2 ^ 10} := by rfl

/-- Second intermediate ideal `(X 0 ^ 2, X 0 * X 1, X 1 * X 2 ^ 10)`. -/
noncomputable def appendixIdeal2 : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 * X 2 ^ 10}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.appendixIdeal2`. -/
lemma appendixIdeal2_def :
    appendixIdeal2 = Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 * X 2 ^ 10} := by rfl

/-- Final canonical-form ideal `(X 0 ^ 2, X 0 * X 1, X 1 * X 2)`. -/
noncomputable def appendixIdeal3 : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 * X 2}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.appendixIdeal3`. -/
lemma appendixIdeal3_def : appendixIdeal3 = Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 * X 2} := by rfl

private lemma appendixIdeal0_eq :
    appendixIdeal0 = spanGen {exp3 13 0 0, exp3 4 7 0, exp3 0 7 10} := by
  simp [appendixIdeal0_def, spanGen, monomial_exp3]
private lemma appendixIdeal1_eq :
    appendixIdeal1 = spanGen {exp3 2 0 0, exp3 1 7 0, exp3 0 7 10} := by
  simp [appendixIdeal1_def, spanGen, monomial_exp3]
private lemma appendixIdeal2_eq :
    appendixIdeal2 = spanGen {exp3 2 0 0, exp3 1 1 0, exp3 0 1 10} := by
  simp [appendixIdeal2_def, spanGen, monomial_exp3]

/-- `appendixIdeal0` has ideal type `[4, 13]` with respect to variable `0`. -/
theorem hasIdealTypeAt_zero_appendixIdeal0 : HasIdealTypeAt (0 : Fin 3) [4, 13] appendixIdeal0 :=
  hasIdealTypeAt_of_entering (isAntichain_triple (by simp)) appendixIdeal0_eq
    (entering_triple 0 [4, 13] (by simp) (by simp) (by simp; omega))

/-- Compressing `appendixIdeal0` at variable `0` yields `appendixIdeal1`. -/
theorem canonicalFormIdealAt_zero_appendixIdeal0 :
    canonicalFormIdealAt ℚ (0 : Fin 3) appendixIdeal0 = appendixIdeal1 :=
  canonicalFormIdealAt_of_entering3 0 appendixIdeal0_eq (isAntichain_triple (by simp))
    (entering_triple 0 [4, 13] (by simp) (by simp) (by simp; omega))
    (by simp [monomial_exp3, appendixIdeal1_def, rankInList])

/-- `appendixIdeal1` is in canonical form with respect to variable `0`. -/
theorem isCanonicalFormIdealAt_zero_appendixIdeal1 :
    IsCanonicalFormIdealAt (0 : Fin 3) appendixIdeal1 :=
  canonicalFormIdealAt_zero_appendixIdeal0 ▸
    isCanonicalFormIdealAt_canonicalFormIdealAt (0 : Fin 3) appendixIdeal0

/-- `appendixIdeal1` has ideal type `[7]` with respect to variable `1`. -/
theorem hasIdealTypeAt_one_appendixIdeal1 : HasIdealTypeAt (1 : Fin 3) [7] appendixIdeal1 :=
  hasIdealTypeAt_of_entering (isAntichain_triple (by simp)) appendixIdeal1_eq
    (entering_triple 1 [7] (by simp) (by simp) (by simp; omega))

/-- Compressing `appendixIdeal1` at variable `1` yields `appendixIdeal2`. -/
theorem canonicalFormIdealAt_one_appendixIdeal1 :
    canonicalFormIdealAt ℚ (1 : Fin 3) appendixIdeal1 = appendixIdeal2 :=
  canonicalFormIdealAt_of_entering3 1 appendixIdeal1_eq (isAntichain_triple (by simp))
    (entering_triple 1 [7] (by simp) (by simp) (by simp; omega))
    (by simp [monomial_exp3, appendixIdeal2_def, rankInList])

/-- `appendixIdeal2` is simultaneously in canonical form with respect to variables `0` and `1`. -/
theorem isCanonicalFormIdealAt_zero_one_appendixIdeal2 :
    IsCanonicalFormIdealAt (0 : Fin 3) appendixIdeal2 ∧
      IsCanonicalFormIdealAt (1 : Fin 3) appendixIdeal2 := by
  refine ⟨⟨2, ?_⟩, canonicalFormIdealAt_one_appendixIdeal1 ▸
    isCanonicalFormIdealAt_canonicalFormIdealAt (1 : Fin 3) appendixIdeal1⟩
  have hIco : List.Ico 1 (2 + 1) = [1, 2] := by decide
  rw [hIco]
  exact hasIdealTypeAt_of_entering (isAntichain_triple (by simp)) appendixIdeal2_eq
    (entering_triple 0 [1, 2] (by simp) (by simp) (by simp; omega))

/-- `appendixIdeal2` has ideal type `[10]` with respect to variable `2`. -/
theorem hasIdealTypeAt_two_appendixIdeal2 : HasIdealTypeAt (2 : Fin 3) [10] appendixIdeal2 :=
  hasIdealTypeAt_of_entering (isAntichain_triple (by simp)) appendixIdeal2_eq
    (entering_triple 2 [10] (by simp) (by simp) (by simp; omega))

/-- Compressing `appendixIdeal2` at variable `2` yields `appendixIdeal3`. -/
theorem canonicalFormIdealAt_two_appendixIdeal2 :
    canonicalFormIdealAt ℚ (2 : Fin 3) appendixIdeal2 = appendixIdeal3 :=
  canonicalFormIdealAt_of_entering3 2 appendixIdeal2_eq (isAntichain_triple (by simp))
    (entering_triple 2 [10] (by simp) (by simp) (by simp; omega))
    (by simp [monomial_exp3, appendixIdeal3_def, rankInList])

/-- The global canonical form of `appendixIdeal0` is `appendixIdeal3`. -/
theorem canonicalFormIdeal_appendixIdeal0 : canonicalFormIdeal ℚ appendixIdeal0 = appendixIdeal3 :=
  by rw [canonicalFormIdeal_eq_foldl
      (appendixIdeal0_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _)
      [(0 : Fin 3), 1, 2] (by decide) (fun x ↦ by fin_cases x <;> simp)]
     simp only [List.foldl_cons, List.foldl_nil, canonicalFormIdealAt_zero_appendixIdeal0,
       canonicalFormIdealAt_one_appendixIdeal1, canonicalFormIdealAt_two_appendixIdeal2]

/-- `appendixIdeal3` is in canonical form with respect to all variables. -/
theorem isCanonicalFormIdeal_appendixIdeal3 : IsCanonicalFormIdeal appendixIdeal3 :=
  canonicalFormIdeal_appendixIdeal0 ▸ isCanonicalFormIdeal_canonicalFormIdeal appendixIdeal0

end Papers.arxiv_1402_5826
