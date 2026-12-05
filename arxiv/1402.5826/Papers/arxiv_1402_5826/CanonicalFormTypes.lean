module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.Data.List.Intervals

import Mathlib.Algebra.MvPolynomial.Division

/-!
# Canonical Form of Monomial Ideals and Factors: Types and Rank Compression

Exponent entry (`EntersInMonomial`), ideal and factor types (`HasIdealTypeAt`, `HasFactorTypeAt`,
`idealTypeList`, `factorTypeList`), canonical form predicates (`IsCanonicalFormIdealAt`,
`IsCanonicalFormIdeal`, `IsCanonicalFormFactorAt`, `IsCanonicalFormFactor`), and coordinate rank
compression (`compressCoord`, `compressExponentAt`, `compressExponent`) with order-embedding and
antichain properties.

## Main declarations

- `Papers.arxiv_1402_5826.EntersInMonomial`,
  `Papers.arxiv_1402_5826.entersInMonomial_iff_dvd_monomial`,
  `Papers.arxiv_1402_5826.HasIdealTypeAt`, `Papers.arxiv_1402_5826.IsCanonicalFormIdealAt`,
  `Papers.arxiv_1402_5826.IsCanonicalFormIdeal`, `Papers.arxiv_1402_5826.HasFactorTypeAt`,
  `Papers.arxiv_1402_5826.IsCanonicalFormFactorAt`,
  `Papers.arxiv_1402_5826.IsCanonicalFormFactor`,
  `Papers.arxiv_1402_5826.idealTypeList`, `Papers.arxiv_1402_5826.factorTypeList`: type lists
  and canonical-form predicates.
- `Papers.arxiv_1402_5826.compressCoord`, `Papers.arxiv_1402_5826.compressExponentAt`,
  `Papers.arxiv_1402_5826.compressExponent`, `Papers.arxiv_1402_5826.compressCoord_le_iff`,
  `Papers.arxiv_1402_5826.compressExponentAt_le_iff`,
  `Papers.arxiv_1402_5826.compressExponent_le_iff`,
  `Papers.arxiv_1402_5826.isAntichain_image_compressExponentAt`,
  `Papers.arxiv_1402_5826.isAntichain_image_compressExponent`: rank compression and
  order-embedding lemmas.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`):

- Definition 1 (lines 166–178): `Papers.arxiv_1402_5826.EntersInMonomial`,
  `Papers.arxiv_1402_5826.entersInMonomial_iff_dvd_monomial`,
  `Papers.arxiv_1402_5826.HasIdealTypeAt`, `Papers.arxiv_1402_5826.IsCanonicalFormIdealAt`,
  `Papers.arxiv_1402_5826.IsCanonicalFormIdeal`.
- Definition 2 (lines 184–190): `Papers.arxiv_1402_5826.HasFactorTypeAt`,
  `Papers.arxiv_1402_5826.IsCanonicalFormFactorAt`,
  `Papers.arxiv_1402_5826.IsCanonicalFormFactor`.
-/

@[expose] public section

namespace Papers.arxiv_1402_5826

open MvPolynomial

/-! ### 1. Exponent entry and ideal/factor types -/

section TypeDefinitions

/-- Exponent entry predicate: variable `x` enters with exact exponent `r` in monomial exponent
`α`, meaning `α x = r`. -/
def EntersInMonomial {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) : Prop :=
  α x = r

/-- Definitional unfolding of `Papers.arxiv_1402_5826.EntersInMonomial`. -/
lemma entersInMonomial_def {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    EntersInMonomial x r α = (α x = r) := rfl

@[simp, grind =]
lemma entersInMonomial_iff {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    EntersInMonomial x r α ↔ α x = r := Iff.rfl

/-- Divisibility characterization of `EntersInMonomial`: over a nontrivial commutative semiring,
`α x = r` holds iff `X x ^ r ∣ monomial α 1` and `¬ X x ^ (r + 1) ∣ monomial α 1`. -/
theorem entersInMonomial_iff_dvd_monomial (K : Type*) {σ : Type*} [CommSemiring K] [Nontrivial K]
    (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    EntersInMonomial x r α ↔
      (MvPolynomial.X x : MvPolynomial σ K) ^ r ∣ MvPolynomial.monomial α (1 : K) ∧
        ¬ (MvPolynomial.X x : MvPolynomial σ K) ^ (r + 1) ∣ MvPolynomial.monomial α (1 : K) := by
  rw [entersInMonomial_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_one_dvd_monomial_one, MvPolynomial.monomial_one_dvd_monomial_one,
    Finsupp.single_le_iff, Finsupp.single_le_iff]
  omega

/-- Ideal `I` has type `k` with respect to variable `x` if `k` is strictly increasing, consists of
positive integers `≥ 1`, and contains exactly the positive powers of `x` entering in
`MvPolynomial.minimalMonomialExponents I`. -/
def HasIdealTypeAt {K σ : Type*} [CommSemiring K] (x : σ) (k : List ℕ)
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  List.Pairwise (· < ·) k ∧ (∀ r ∈ k, 1 ≤ r) ∧
    ∀ r : ℕ, 1 ≤ r → (r ∈ k ↔ ∃ α ∈ MvPolynomial.minimalMonomialExponents I, EntersInMonomial x r α)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.HasIdealTypeAt`. -/
lemma hasIdealTypeAt_def {K σ : Type*} [CommSemiring K] (x : σ) (k : List ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    HasIdealTypeAt x k I =
      (List.Pairwise (· < ·) k ∧ (∀ r ∈ k, 1 ≤ r) ∧
        ∀ r : ℕ, 1 ≤ r →
          (r ∈ k ↔ ∃ α ∈ MvPolynomial.minimalMonomialExponents I, EntersInMonomial x r α)) := rfl

@[simp]
lemma hasIdealTypeAt_iff {K σ : Type*} [CommSemiring K] (x : σ) (k : List ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    HasIdealTypeAt x k I ↔
      List.Pairwise (· < ·) k ∧ (∀ r ∈ k, 1 ≤ r) ∧
        ∀ r : ℕ, 1 ≤ r →
          (r ∈ k ↔ ∃ α ∈ MvPolynomial.minimalMonomialExponents I, EntersInMonomial x r α) := Iff.rfl

/-- Ideal `I` is in canonical form with respect to `x` if it has type `List.Ico 1 (s + 1)` at `x`
for some `s : ℕ`. -/
def IsCanonicalFormIdealAt {K σ : Type*} [CommSemiring K] (x : σ)
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ s : ℕ, HasIdealTypeAt x (List.Ico 1 (s + 1)) I

/-- Definitional unfolding of `Papers.arxiv_1402_5826.IsCanonicalFormIdealAt`. -/
lemma isCanonicalFormIdealAt_def {K σ : Type*} [CommSemiring K] (x : σ)
    (I : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormIdealAt x I = ∃ s : ℕ, HasIdealTypeAt x (List.Ico 1 (s + 1)) I := rfl

/-- Ideal `I` is in canonical form if it is in canonical form with respect to every variable `x`. -/
def IsCanonicalFormIdeal {K σ : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ x : σ, IsCanonicalFormIdealAt x I

/-- Definitional unfolding of `Papers.arxiv_1402_5826.IsCanonicalFormIdeal`. -/
lemma isCanonicalFormIdeal_def {K σ : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormIdeal I = ∀ x : σ, IsCanonicalFormIdealAt x I := rfl

/-- Factor `(I, J)` has type `k` with respect to `x` if `k` is strictly increasing, consists of
positive integers `≥ 1`, and contains exactly the positive powers of `x` entering in
`MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J`. -/
def HasFactorTypeAt {K σ : Type*} [CommSemiring K] (x : σ) (k : List ℕ)
    (I J : Ideal (MvPolynomial σ K)) : Prop :=
  List.Pairwise (· < ·) k ∧ (∀ r ∈ k, 1 ≤ r) ∧
    ∀ r : ℕ, 1 ≤ r →
      (r ∈ k ↔
        ∃ α ∈ MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J,
          EntersInMonomial x r α)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.HasFactorTypeAt`. -/
lemma hasFactorTypeAt_def {K σ : Type*} [CommSemiring K] (x : σ) (k : List ℕ)
    (I J : Ideal (MvPolynomial σ K)) :
    HasFactorTypeAt x k I J =
      (List.Pairwise (· < ·) k ∧ (∀ r ∈ k, 1 ≤ r) ∧
        ∀ r : ℕ, 1 ≤ r →
          (r ∈ k ↔
            ∃ α ∈ MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J,
              EntersInMonomial x r α)) := rfl

@[simp]
lemma hasFactorTypeAt_iff {K σ : Type*} [CommSemiring K] (x : σ) (k : List ℕ)
    (I J : Ideal (MvPolynomial σ K)) :
    HasFactorTypeAt x k I J ↔
      List.Pairwise (· < ·) k ∧ (∀ r ∈ k, 1 ≤ r) ∧
        ∀ r : ℕ, 1 ≤ r →
          (r ∈ k ↔
            ∃ α ∈ MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J,
              EntersInMonomial x r α) := Iff.rfl

/-- Factor `(I, J)` is in canonical form with respect to `x` if it has type `List.Ico 1 (s + 1)`
at `x` for some `s : ℕ`. -/
def IsCanonicalFormFactorAt {K σ : Type*} [CommSemiring K] (x : σ)
    (I J : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ s : ℕ, HasFactorTypeAt x (List.Ico 1 (s + 1)) I J

/-- Definitional unfolding of `Papers.arxiv_1402_5826.IsCanonicalFormFactorAt`. -/
lemma isCanonicalFormFactorAt_def {K σ : Type*} [CommSemiring K] (x : σ)
    (I J : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormFactorAt x I J = ∃ s : ℕ, HasFactorTypeAt x (List.Ico 1 (s + 1)) I J := rfl

/-- Factor `(I, J)` is in canonical form if it is in canonical form with respect to every
variable `x`. -/
def IsCanonicalFormFactor {K σ : Type*} [CommSemiring K]
    (I J : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ x : σ, IsCanonicalFormFactorAt x I J

/-- Definitional unfolding of `Papers.arxiv_1402_5826.IsCanonicalFormFactor`. -/
lemma isCanonicalFormFactor_def {K σ : Type*} [CommSemiring K]
    (I J : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormFactor I J = ∀ x : σ, IsCanonicalFormFactorAt x I J := rfl

/-- Positive exponents of variable `x` occurring in a finite set of exponent vectors `B`. -/
def enteringExponentFinsetAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) : Finset ℕ :=
  (B.image (fun α ↦ α x)).filter (1 ≤ ·)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.enteringExponentFinsetAt`. -/
lemma enteringExponentFinsetAt_def {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) :
    enteringExponentFinsetAt x B = (B.image (fun α ↦ α x)).filter (1 ≤ ·) := rfl

@[simp, grind =]
lemma mem_enteringExponentFinsetAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) (r : ℕ) :
    r ∈ enteringExponentFinsetAt x B ↔ 1 ≤ r ∧ ∃ α ∈ B, α x = r := by
  simp [enteringExponentFinsetAt_def, and_comm]

/-- Sorted list of positive exponents of variable `x` occurring in `B`. -/
def enteringExponentListAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) : List ℕ :=
  (enteringExponentFinsetAt x B).sort (· ≤ ·)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.enteringExponentListAt`. -/
lemma enteringExponentListAt_def {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) :
    enteringExponentListAt x B = (enteringExponentFinsetAt x B).sort (· ≤ ·) := rfl

@[simp, grind =]
lemma mem_enteringExponentListAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) (r : ℕ) :
    r ∈ enteringExponentListAt x B ↔ 1 ≤ r ∧ ∃ α ∈ B, α x = r := by
  rw [enteringExponentListAt_def, Finset.mem_sort, mem_enteringExponentFinsetAt]

lemma pairwise_lt_enteringExponentListAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) :
    List.Pairwise (· < ·) (enteringExponentListAt x B) :=
  (Finset.sortedLT_sort (enteringExponentFinsetAt x B)).pairwise

/-- Canonical type list of a monomial ideal `I` at variable `x` when `[Finite σ]`. -/
noncomputable def idealTypeList {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I : Ideal (MvPolynomial σ K)) : List ℕ :=
  enteringExponentListAt x (MvPolynomial.minimalMonomialFinset I)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.idealTypeList`. -/
lemma idealTypeList_def {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I : Ideal (MvPolynomial σ K)) :
    idealTypeList x I = enteringExponentListAt x (MvPolynomial.minimalMonomialFinset I) := rfl

/-- Canonical type list of a factor `(I, J)` at variable `x` when `[Finite σ]`. -/
noncomputable def factorTypeList {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I J : Ideal (MvPolynomial σ K)) : List ℕ := by
  classical
  exact enteringExponentListAt x
    (MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.factorTypeList`. -/
lemma factorTypeList_def {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    factorTypeList x I J = by
      classical
      exact enteringExponentListAt x
        (MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J) := rfl

/-- `idealTypeList x I` satisfies `HasIdealTypeAt x (idealTypeList x I) I`. -/
theorem hasIdealTypeAt_idealTypeList {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I : Ideal (MvPolynomial σ K)) :
    HasIdealTypeAt x (idealTypeList x I) I := by
  refine ⟨pairwise_lt_enteringExponentListAt x _, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact ((mem_enteringExponentListAt x _ r).mp hr).1
  · simp [idealTypeList_def, mem_enteringExponentListAt, hr]

/-- Uniqueness of the ideal type list: `HasIdealTypeAt x k I ↔ k = idealTypeList x I`. -/
theorem hasIdealTypeAt_iff_eq_idealTypeList {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (k : List ℕ) (I : Ideal (MvPolynomial σ K)) :
    HasIdealTypeAt x k I ↔ k = idealTypeList x I := by
  refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hasIdealTypeAt_idealTypeList x I⟩
  have htyp := hasIdealTypeAt_idealTypeList x I
  refine hk.1.eq_of_mem_iff htyp.1 fun r ↦ ?_
  by_cases hr : 1 ≤ r
  · exact (hk.2.2 r hr).trans (htyp.2.2 r hr).symm
  · constructor <;> intro hmem
    · exact absurd (hk.2.1 r hmem) hr
    · exact absurd (htyp.2.1 r hmem) hr

/-- `factorTypeList x I J` satisfies `HasFactorTypeAt x (factorTypeList x I J) I J`. -/
theorem hasFactorTypeAt_factorTypeList {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    HasFactorTypeAt x (factorTypeList x I J) I J := by
  classical
  refine ⟨?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [factorTypeList_def]; exact pairwise_lt_enteringExponentListAt x _
  · rw [factorTypeList_def, mem_enteringExponentListAt] at hr; exact hr.1
  · rw [factorTypeList_def, mem_enteringExponentListAt]
    simp [hr]

/-- Uniqueness of the factor type list: `HasFactorTypeAt x k I J ↔ k = factorTypeList x I J`. -/
theorem hasFactorTypeAt_iff_eq_factorTypeList {K σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (k : List ℕ) (I J : Ideal (MvPolynomial σ K)) :
    HasFactorTypeAt x k I J ↔ k = factorTypeList x I J := by
  refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hasFactorTypeAt_factorTypeList x I J⟩
  have htyp := hasFactorTypeAt_factorTypeList x I J
  refine hk.1.eq_of_mem_iff htyp.1 fun r ↦ ?_
  by_cases hr : 1 ≤ r
  · exact (hk.2.2 r hr).trans (htyp.2.2 r hr).symm
  · constructor <;> intro hmem
    · exact absurd (hk.2.1 r hmem) hr
    · exact absurd (htyp.2.1 r hmem) hr

end TypeDefinitions

/-! ### 2. Coordinate rank compression -/

section RankCompression

/-- Coordinate rank compression on `S : Finset ℕ`: maps `0` to `0` and positive `r` to the number
of positive elements of `S` not exceeding `r`. -/
def compressCoord (S : Finset ℕ) (r : ℕ) : ℕ :=
  if r = 0 then 0 else (S.filter (fun t ↦ 1 ≤ t ∧ t ≤ r)).card

/-- Definitional unfolding of `Papers.arxiv_1402_5826.compressCoord`. -/
lemma compressCoord_def (S : Finset ℕ) (r : ℕ) :
    compressCoord S r = if r = 0 then 0 else (S.filter (fun t ↦ 1 ≤ t ∧ t ≤ r)).card := rfl

@[simp, grind =]
lemma compressCoord_zero (S : Finset ℕ) : compressCoord S 0 = 0 := by
  simp [compressCoord_def]

lemma compressCoord_of_pos (S : Finset ℕ) {r : ℕ} (hr : 1 ≤ r) :
    compressCoord S r = (S.filter (fun t ↦ 1 ≤ t ∧ t ≤ r)).card := by
  simp [compressCoord_def, Nat.ne_of_gt hr]

lemma compressCoord_mono (S : Finset ℕ) : Monotone (compressCoord S) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    rw [compressCoord_of_pos S (Nat.one_le_iff_ne_zero.mpr ha),
      compressCoord_of_pos S (Nat.one_le_iff_ne_zero.mpr hb)]
    refine Finset.card_le_card fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1, ht.2.2.trans hab⟩

lemma compressCoord_lt_of_lt {S : Finset ℕ} {a b : ℕ}
    (hb : b ∈ insert 0 S) (hab : a < b) :
    compressCoord S a < compressCoord S b := by
  have hb_pos : 1 ≤ b := by omega
  have hbS : b ∈ S := by
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · omega
    · exact hbS
  rw [compressCoord_of_pos S hb_pos]
  by_cases ha : a = 0
  · subst ha
    rw [compressCoord_zero]
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbS, hb_pos, le_rfl⟩⟩
  · rw [compressCoord_of_pos S (Nat.one_le_iff_ne_zero.mpr ha)]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2.trans hab.le⟩
    · have hb_filt : b ∈ S.filter (fun t ↦ 1 ≤ t ∧ t ≤ b) :=
        Finset.mem_filter.mpr ⟨hbS, hb_pos, le_rfl⟩
      rw [← heq, Finset.mem_filter] at hb_filt
      exact absurd hab (not_lt_of_ge hb_filt.2.2)

/-- `compressCoord S` is an order embedding on `insert 0 S`: for `a ∈ insert 0 S` and any `b`,
`compressCoord S a ≤ compressCoord S b ↔ a ≤ b`. -/
theorem compressCoord_le_iff {S : Finset ℕ} {a b : ℕ} (ha : a ∈ insert 0 S) :
    compressCoord S a ≤ compressCoord S b ↔ a ≤ b := by
  refine ⟨fun hle ↦ ?_, fun h ↦ compressCoord_mono S h⟩
  by_contra hnot
  have hlt : b < a := Nat.lt_of_not_ge hnot
  exact absurd hle (not_le_of_gt (compressCoord_lt_of_lt ha hlt))

/-- `compressCoord S` is injective on `insert 0 S`. -/
theorem compressCoord_injOn (S : Finset ℕ) :
    Set.InjOn (compressCoord S) (insert 0 S : Finset ℕ) :=
  fun _ ha _ hb heq ↦
    le_antisymm ((compressCoord_le_iff ha).mp heq.le)
      ((compressCoord_le_iff hb).mp heq.ge)

lemma compressCoord_pos_of_mem {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) (h1 : 1 ≤ r) :
    1 ≤ compressCoord S r := by
  rw [compressCoord_of_pos S h1]
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, h1, le_rfl⟩⟩

lemma compressCoord_le_card_filter {S : Finset ℕ} {r : ℕ} :
    compressCoord S r ≤ (S.filter (1 ≤ ·)).card := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [compressCoord_of_pos S (Nat.one_le_iff_ne_zero.mpr hr)]
    refine Finset.card_le_card fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1⟩

/-- The image of `S.filter (1 ≤ ·)` under `compressCoord S` is
`Finset.Icc 1 (S.filter (1 ≤ ·)).card`. -/
theorem image_compressCoord_filter_one_le (S : Finset ℕ) :
    (S.filter (1 ≤ ·)).image (compressCoord S) =
      Finset.Icc 1 (S.filter (1 ≤ ·)).card := by
  let S₁ : Finset ℕ := S.filter (1 ≤ ·)
  have hsub : S₁.image (compressCoord S) ⊆ Finset.Icc 1 S₁.card := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have hr1 : 1 ≤ r := (Finset.mem_filter.mp hr).2
    have hrS : r ∈ S := (Finset.mem_filter.mp hr).1
    exact Finset.mem_Icc.mpr ⟨compressCoord_pos_of_mem hrS hr1, compressCoord_le_card_filter⟩
  have hinj : Set.InjOn (compressCoord S) (S₁ : Set ℕ) :=
    (compressCoord_injOn S).mono fun _ hx ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]

lemma compressCoord_eq_self_of_Icc {S : Finset ℕ} {s : ℕ}
    (hS : S.filter (1 ≤ ·) = Finset.Icc 1 s) {r : ℕ} (hr : r ∈ insert 0 S) :
    compressCoord S r = r := by
  rcases Finset.mem_insert.mp hr with rfl | hrS
  · simp
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hrIcc : r ∈ Finset.Icc 1 s := by
        rw [← hS]; exact Finset.mem_filter.mpr ⟨hrS, hr1⟩
      have hrs : r ≤ s := (Finset.mem_Icc.mp hrIcc).2
      have hfilt : S.filter (fun t ↦ 1 ≤ t ∧ t ≤ r) = Finset.Icc 1 r := by
        ext t
        have ht_mem : t ∈ S.filter (1 ≤ ·) ↔ t ∈ Finset.Icc 1 s := by rw [hS]
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht_mem ⊢
        constructor
        · rintro ⟨_, ht1, htr⟩; exact ⟨ht1, htr⟩
        · rintro ⟨ht1, htr⟩; exact ⟨(ht_mem.mpr ⟨ht1, htr.trans hrs⟩).1, ht1, htr⟩
      rw [compressCoord_of_pos S hr1, hfilt, Nat.card_Icc, Nat.add_sub_cancel]

/-- Coordinatewise rank-compressed exponent vector at variable `x` with respect to `B`. -/
noncomputable def compressExponentAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ))
    (α : σ →₀ ℕ) : σ →₀ ℕ :=
  α.update x (compressCoord (enteringExponentFinsetAt x B) (α x))

/-- Definitional unfolding of `Papers.arxiv_1402_5826.compressExponentAt`. -/
lemma compressExponentAt_def {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ) :
    compressExponentAt x B α =
      α.update x (compressCoord (enteringExponentFinsetAt x B) (α x)) := rfl

@[simp, grind =]
lemma compressExponentAt_apply_same {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ) :
    compressExponentAt x B α x = compressCoord (enteringExponentFinsetAt x B) (α x) := by
  classical
  rw [compressExponentAt_def, Finsupp.update_apply, ite_eq_left rfl]

@[simp, grind =]
lemma compressExponentAt_apply_ne {σ : Type*} {x y : σ} (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ)
    (hyx : y ≠ x) :
    compressExponentAt x B α y = α y := by
  classical
  rw [compressExponentAt_def, Finsupp.update_apply, ite_eq_right hyx]

lemma mem_insert_zero_entering {σ : Type*} {B : Finset (σ →₀ ℕ)} (x : σ) {α : σ →₀ ℕ}
    (hα : α ∈ B) :
    α x ∈ insert 0 (enteringExponentFinsetAt x B) := by
  by_cases h0 : α x = 0
  · rw [h0]; exact Finset.mem_insert_self 0 _
  · exact Finset.mem_insert_of_mem ((mem_enteringExponentFinsetAt x B _).mpr
      ⟨Nat.one_le_iff_ne_zero.mpr h0, α, hα, rfl⟩)

lemma compressExponentAt_le_iff {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ))
    {α β : σ →₀ ℕ} (hα : α ∈ B) :
    compressExponentAt x B α ≤ compressExponentAt x B β ↔ α ≤ β := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      simp only [compressExponentAt_apply_same] at hx
      exact (compressCoord_le_iff (mem_insert_zero_entering y hα)).mp hx
    · have hy := h y
      rwa [compressExponentAt_apply_ne B α hyx, compressExponentAt_apply_ne B β hyx] at hy
  · by_cases hyx : y = x
    · subst hyx
      simp only [compressExponentAt_apply_same]
      exact compressCoord_mono _ (h y)
    · rw [compressExponentAt_apply_ne B α hyx, compressExponentAt_apply_ne B β hyx]
      exact h y

lemma compressExponentAt_injOn {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ)) :
    Set.InjOn (compressExponentAt x B) (B : Set (σ →₀ ℕ)) :=
  fun _ hα _ hβ heq ↦
    le_antisymm ((compressExponentAt_le_iff x B hα).mp heq.le)
      ((compressExponentAt_le_iff x B hβ).mp heq.ge)

lemma isAntichain_image_compressExponentAt {σ : Type*} (x : σ) (B : Finset (σ →₀ ℕ))
    (hB : IsAntichain (· ≤ ·) (B : Set (σ →₀ ℕ))) :
    IsAntichain (· ≤ ·) ((compressExponentAt x B) '' (B : Set (σ →₀ ℕ))) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
  have hαβ : α ≤ β := (compressExponentAt_le_iff x B hα).mp hle
  have hne' : α ≠ β := fun h ↦ hne (congrArg (compressExponentAt x B) h)
  exact hB hα hβ hne' hαβ

/-- Globally rank-compressed exponent vector with respect to `B : Finset (σ →₀ ℕ)`. -/
noncomputable def compressExponent {σ : Type*} (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.onFinset α.support
    (fun x ↦ compressCoord (enteringExponentFinsetAt x B) (α x))
    (fun x hx ↦ by
      by_contra hnot
      rw [Finsupp.notMem_support_iff.mp hnot, compressCoord_zero] at hx
      exact hx rfl)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.compressExponent`. -/
lemma compressExponent_def {σ : Type*} (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ) :
    compressExponent B α =
      Finsupp.onFinset α.support
        (fun x ↦ compressCoord (enteringExponentFinsetAt x B) (α x))
        (fun x hx ↦ by
          by_contra hnot
          rw [Finsupp.notMem_support_iff.mp hnot, compressCoord_zero] at hx
          exact hx rfl) := rfl

@[simp, grind =]
lemma compressExponent_apply {σ : Type*} (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ) (x : σ) :
    compressExponent B α x = compressCoord (enteringExponentFinsetAt x B) (α x) := rfl

lemma compressExponent_le_iff {σ : Type*} (B : Finset (σ →₀ ℕ))
    {α β : σ →₀ ℕ} (hα : α ∈ B) :
    compressExponent B α ≤ compressExponent B β ↔ α ≤ β := by
  refine ⟨fun h x ↦ (compressCoord_le_iff (mem_insert_zero_entering x hα)).mp (h x),
    fun h x ↦ compressCoord_mono _ (h x)⟩

lemma compressExponent_injOn {σ : Type*} (B : Finset (σ →₀ ℕ)) :
    Set.InjOn (compressExponent B) (B : Set (σ →₀ ℕ)) :=
  fun _ hα _ hβ heq ↦
    le_antisymm ((compressExponent_le_iff B hα).mp heq.le)
      ((compressExponent_le_iff B hβ).mp heq.ge)

lemma isAntichain_image_compressExponent {σ : Type*} (B : Finset (σ →₀ ℕ))
    (hB : IsAntichain (· ≤ ·) (B : Set (σ →₀ ℕ))) :
    IsAntichain (· ≤ ·) ((compressExponent B) '' (B : Set (σ →₀ ℕ))) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
  have hαβ : α ≤ β := (compressExponent_le_iff B hα).mp hle
  have hne' : α ≠ β := fun h ↦ hne (congrArg (compressExponent B) h)
  exact hB hα hβ hne' hαβ

end RankCompression

end Papers.arxiv_1402_5826
