module

public import Papers.arxiv_1410_6416.Preliminaries

/-!
# Alternating Even Radix-Product Sums and Fej\'er Lower Bounds (`arXiv:1410.6416v1`)

This module formalizes the alternating even radix-product sums $q_A = \sum_{j=0}^A M_{2j}$,
their base-$m$ length, digit, and upper-truncation identities, and the sharp pointwise lower bound
$q_{A-1} |K_{q_{A-1}}(x)| \ge M_{2k} M_{2s} / 4$ on even off-zero blocks $I_{2A}^{2k, 2s}$ for
all $0 \le k < s < A$ in George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*,
`arXiv:1410.6416v1`, *Turk. J. Math.* **37** (2013), 308--318.

## Main declarations

* `Papers.«arxiv-1410.6416».altEvenSum`: alternating even radix-product sums
  $q_A = \sum_{j=0}^A M_{2j}$, with unfolding, positivity, growth, length ($|q_A| = 2A$),
  digit, and upper-truncation APIs (`Papers.«arxiv-1410.6416».three_mul_sum_even_radix_lt`,
  `Papers.«arxiv-1410.6416».altEvenSum_lt_radix_succ`,
  `Papers.«arxiv-1410.6416».length_altEvenSum`,
  `Papers.«arxiv-1410.6416».digit_altEvenSum`,
  `Papers.«arxiv-1410.6416».upperTrunc_altEvenSum`).
* `Papers.«arxiv-1410.6416».lemma_2`, `Papers.«arxiv-1410.6416».lemma_2_of_add_two`,
  `Papers.«arxiv-1410.6416».nonempty_offZeroBlock`,
  `Papers.«arxiv-1410.6416».nonempty_offZeroBlock_even`,
  `Papers.«arxiv-1410.6416».lemma_2_counterexample_self`: sharp lower bound
  $q_{A-1} |K_{q_{A-1}}(x)| \ge M_{2k} M_{2s} / 4$ on $I_{2A}^{2k, 2s}$ for all $0 \le k < s < A$
  (covering both $s = k + 1$ and $k + 2 \le s < A$), non-vacuity of $I_N^{k, l}$ and
  $I_{2A}^{2k, 2s}$, and the Walsh--Paley counterexample at $k = s = 0$.

## Source correspondence

* George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
  *Turk. J. Math.* **37** (2013), 308--318:
  * Section 4, definition of $q_A$: `Papers.«arxiv-1410.6416».altEvenSum`.
  * Section 4, Lemma 2 (Blahota--G\'at--Goginava; Goginava): `Papers.«arxiv-1410.6416».lemma_2`,
    `Papers.«arxiv-1410.6416».lemma_2_of_add_two`,
    `Papers.«arxiv-1410.6416».nonempty_offZeroBlock_even`,
    `Papers.«arxiv-1410.6416».lemma_2_counterexample_self`.

## Formalization Notes

* **Lemma 2 index range**: the opening sentence writes $k \le s < A$, whereas the explicit index
  range immediately below specifies $k = 0, \dots, A - 3$ and $s = k + 2, \dots, A - 1$ (and
  the proof of Theorem 2 also applies Lemma 2 at $l = s + 1$). At $k = s = 0$, the bound
  fails on the Walsh--Paley group at $A = 3$, $x = e_0 + e_1$
  (`Papers.«arxiv-1410.6416».lemma_2_counterexample_self`), whereas it holds sharply for all
  $0 \le k < s < A$ (`Papers.«arxiv-1410.6416».lemma_2`).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_1410_6416

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos hm k).ne'⟩

private lemma rademacher_eq_one_iff {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ)
    (x : Vilenkin.Group m) : rademacher m k x = 1 ↔ x k = 0 := by
  have : NeZero (m k) := hm_neZero hm k
  rw [rademacher_eq_stdAddChar]
  exact ⟨fun h ↦ ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm),
    fun h ↦ by rw [h, AddChar.map_zero_eq_one]⟩

/-! ### 1. Alternating Even Radix-Product Sums -/

/-- The alternating even radix-product sum `q_A = ∑ j ∈ Finset.range (A + 1), M_{2j}`. -/
def altEvenSum (m : ℕ → ℕ) (A : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (A + 1), radix m (2 * j)

/-- Unfolding lemma for `altEvenSum`. -/
theorem altEvenSum_def (m : ℕ → ℕ) (A : ℕ) :
    altEvenSum m A = ∑ j ∈ Finset.range (A + 1), radix m (2 * j) := rfl

/-- Base case `altEvenSum m 0 = 1`. -/
@[simp, grind =]
theorem altEvenSum_zero (m : ℕ → ℕ) : altEvenSum m 0 = 1 := by
  simp [altEvenSum_def]

/-- Step recurrence `q_{A+1} = q_A + M_{2(A+1)}`. -/
theorem altEvenSum_succ (m : ℕ → ℕ) (A : ℕ) :
    altEvenSum m (A + 1) = altEvenSum m A + radix m (2 * (A + 1)) := by
  rw [altEvenSum_def, altEvenSum_def, Finset.sum_range_succ]

/-- Positivity of `altEvenSum m A` for every `m` and `A`. -/
theorem altEvenSum_pos (m : ℕ → ℕ) (A : ℕ) : 0 < altEvenSum m A := by
  have h0 : radix m (2 * 0) ≤ altEvenSum m A := by
    rw [altEvenSum_def]
    exact Finset.single_le_sum (f := fun j ↦ radix m (2 * j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos A))
  rw [mul_zero, radix_zero] at h0
  exact h0

/-- Lower bound `M_{2A} ≤ q_A`. -/
theorem radix_le_altEvenSum (m : ℕ → ℕ) (A : ℕ) : radix m (2 * A) ≤ altEvenSum m A := by
  rw [altEvenSum_def, Finset.sum_range_succ]
  exact Nat.le_add_left _ _

private lemma two_pow_mul_radix_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (a k : ℕ) :
    2 ^ k * radix m a ≤ radix m (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, radix_succ]
    exact Nat.mul_le_mul (hm _) ih

/-- Geometric growth bound `3 * ∑ j ∈ Finset.range k, M_{2j} < M_{2k}` when `∀ j, 2 ≤ m j`. -/
theorem three_mul_sum_even_radix_lt {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (k : ℕ) :
    3 * ∑ j ∈ Finset.range k, radix m (2 * j) < radix m (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h4 : 4 * radix m (2 * k) ≤ radix m (2 * (k + 1)) := by
      simpa [Nat.mul_add] using two_pow_mul_radix_le hm (2 * k) 2
    omega

/-- Strict upper bound `q_A < M_{2A + 1}` when `∀ j, 2 ≤ m j`. -/
theorem altEvenSum_lt_radix_succ {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (A : ℕ) :
    altEvenSum m A < radix m (2 * A + 1) := by
  rw [altEvenSum_def, Finset.sum_range_succ, radix_succ]
  have h3 := three_mul_sum_even_radix_lt hm A
  have h2 : 2 * radix m (2 * A) ≤ m (2 * A) * radix m (2 * A) :=
    Nat.mul_le_mul_right _ (hm (2 * A))
  omega

/-- Exact Vilenkin length `|q_A| = 2 * A` when `∀ j, 2 ≤ m j`. -/
theorem length_altEvenSum {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (A : ℕ) :
    length m (altEvenSum m A) = 2 * A := by
  apply le_antisymm
    (length_le_of_lt_radix hm (altEvenSum_lt_radix_succ hm A))
  by_contra hlt; push Not at hlt
  have h1 := lt_radix_succ_length hm (altEvenSum m A)
  have h2 : radix m (length m (altEvenSum m A) + 1) ≤ radix m (2 * A) :=
    radix_le_radix (hm_pos hm) (Nat.succ_le_of_lt hlt)
  have h3 := radix_le_altEvenSum m A
  omega

/-- Base-`m` digits of `q_A`: `1` at even indices `t ≤ 2 * A` and `0` elsewhere. -/
theorem digit_altEvenSum {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (A t : ℕ) :
    digit m (altEvenSum m A) t = if t % 2 = 0 ∧ t ≤ 2 * A then 1 else 0 := by
  induction A generalizing t with
  | zero =>
    rw [altEvenSum_zero]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [digit_def, Nat.mod_eq_of_lt (hm 0)]
    · have h1lt : 1 < radix m t :=
        (Nat.one_lt_pow ht.ne' (by decide)).trans_le (two_pow_le_radix hm t)
      rw [digit_eq_zero_of_lt h1lt]
      simp [ht.ne']
  | succ A ih =>
    have hlt : altEvenSum m A < radix m (2 * (A + 1)) :=
      (altEvenSum_lt_radix_succ hm A).trans (radix_strictMono hm (by omega))
    have h1lt : 1 < m (2 * (A + 1)) := lt_of_lt_of_le (by omega) (hm _)
    rw [altEvenSum_succ, ← one_mul (radix m (2 * (A + 1))),
      digit_add_mul_radix (hm_pos hm) hlt h1lt t]
    rcases lt_trichotomy t (2 * (A + 1)) with hlt_t | rfl | hgt_t
    · simp only [hlt_t, ↓reduceIte, ih t]
      by_cases he : t % 2 = 0
      · simp [he, show t ≤ 2 * A ↔ t ≤ 2 * (A + 1) by omega]
      · simp [he]
    · simp [Nat.mul_mod_right]
    · simp only [not_lt_of_gt hgt_t, ↓reduceIte, hgt_t.ne']
      simp [show ¬ (t % 2 = 0 ∧ t ≤ 2 * (A + 1)) by omega]

private lemma sum_Ico_even_filter_eq (m : ℕ → ℕ) (j A : ℕ) :
    (∑ t ∈ Finset.Ico (2 * j + 1) (2 * A + 1),
        if t % 2 = 0 then radix m t else 0) =
      ∑ i ∈ Finset.Ico (j + 1) (A + 1), radix m (2 * i) := by
  induction A with
  | zero => simp
  | succ A ih =>
    by_cases hjA : A < j
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega),
        Finset.sum_empty, Finset.sum_empty]
    · push Not at hjA
      rw [← Finset.sum_Ico_consecutive _ (by omega : 2 * j + 1 ≤ 2 * A + 1) (by omega), ih,
        show A + 1 + 1 = (A + 1).succ by rfl,
        Finset.sum_Ico_succ_top (by omega : j + 1 ≤ A + 1)]
      congr 1
      rw [show 2 * (A + 1) + 1 = (2 * A + 1 + 1).succ by omega,
        Finset.sum_Ico_succ_top (by omega : 2 * A + 1 ≤ 2 * A + 1 + 1),
        Finset.sum_Ico_succ_top (by omega : 2 * A + 1 ≤ 2 * A + 1)]
      have hodd : (2 * A + 1) % 2 ≠ 0 := by omega
      have heven : 2 * (A + 1) % 2 = 0 := by omega
      rw [show 2 * A + 1 + 1 = 2 * (A + 1) by omega]
      simp only [Finset.Ico_self, Finset.sum_empty, hodd, heven, ↓reduceIte, zero_add, add_zero]

/-- Upper radix truncations of `q_A` at `2 * j + 1` and `2 * j + 2`:
`q_A^{(2j+1)} = q_A^{(2j+2)} = ∑ i ∈ Finset.Ico (j + 1) (A + 1), M_{2i}`. -/
theorem upperTrunc_altEvenSum {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (A j : ℕ) :
    upperTrunc m (altEvenSum m A) (2 * j + 1) =
        ∑ i ∈ Finset.Ico (j + 1) (A + 1), radix m (2 * i) ∧
      upperTrunc m (altEvenSum m A) (2 * j + 2) =
        ∑ i ∈ Finset.Ico (j + 1) (A + 1), radix m (2 * i) := by
  have h1 : upperTrunc m (altEvenSum m A) (2 * j + 1) =
      ∑ i ∈ Finset.Ico (j + 1) (A + 1), radix m (2 * i) := by
    rw [upperTrunc_def, length_altEvenSum hm A]
    refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (sum_Ico_even_filter_eq m j A)
    have ht_le : t ≤ 2 * A := Nat.le_of_lt_succ (Finset.mem_Ico.mp ht).2
    rw [digit_altEvenSum hm A t]
    split_ifs <;> simp_all
  have hdig : digit m (altEvenSum m A) (2 * j + 1) = 0 := by
    rw [digit_altEvenSum hm A]
    split_ifs with h
    · exact absurd h.1 (by omega)
    · rfl
  have h2 := upperTrunc_eq_add_mul hm (altEvenSum m A) (2 * j + 1)
  rw [hdig, zero_mul, add_zero] at h2
  exact ⟨h1, h2.symm.trans h1⟩

/-! ### 2. Lower Bound on Even Off-Zero Blocks -/

private lemma dirichletKernel_mul_radix_eq_zero_of_notMem {m : ℕ → ℕ}
    (hm : ∀ j, 2 ≤ m j) {B : ℕ} (q : ℕ) {x : Vilenkin.Group m}
    (hx : x ∉ zeroCylinder m B) :
    dirichletKernel m (q * radix m B) x = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, dirichletKernel_mul_radix_add hm B q le_rfl x, ih,
      dirichletKernel_radix_of_notMem hm hx, mul_zero, add_zero]

private lemma sum_Ico_even_radix_dvd {m : ℕ → ℕ} (a b c : ℕ) (hca : c ≤ 2 * a) :
    radix m c ∣ ∑ i ∈ Finset.Ico a b, radix m (2 * i) :=
  Finset.dvd_sum fun _ hi ↦ radix_dvd_of_le m (hca.trans (by
    have := (Finset.mem_Ico.mp hi).1; omega))

private lemma sum_Ico_even_three_mul_lt {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (a b : ℕ) :
    3 * ∑ i ∈ Finset.Ico a b, radix m (2 * i) < radix m (2 * b) := by
  have hsub : Finset.Ico a b ⊆ Finset.range b := fun _ hi ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun i ↦ radix m (2 * i))
  have h3 := three_mul_sum_even_radix_lt hm b
  omega

private lemma norm_dirichletKernel_upperTrunc_altEvenSum_le {m : ℕ → ℕ}
    (hm : ∀ j, 2 ≤ m j) {A k j : ℕ} (hjk : j < k) (hkA : k ≤ A)
    {x : Vilenkin.Group m} (hxk : x (2 * k) ≠ 0) :
    ‖dirichletKernel m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x‖ ≤
      (4 / 3 : ℝ) * (radix m (2 * k) : ℝ) := by
  set u := ∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)
  rcases eq_or_lt_of_le hkA with rfl | hkA_lt
  · have hu_lt : u < radix m (2 * k) := by
      have := sum_Ico_even_three_mul_lt hm (j + 1) k; omega
    have huR : (u : ℝ) ≤ (radix m (2 * k) : ℝ) := Nat.cast_le.mpr hu_lt.le
    exact (norm_dirichletKernel_le_nat m u x).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) (radix m (2 * k))])
  · set uk := ∑ i ∈ Finset.Ico (k + 1) A, radix m (2 * i)
    set r := ∑ i ∈ Finset.Ico (j + 1) k, radix m (2 * i)
    have hu_eq : u = uk + (radix m (2 * k) + r) := by
      dsimp [u, uk, r]
      rw [← Finset.sum_Ico_consecutive _ (by omega : j + 1 ≤ k) hkA,
        Finset.sum_eq_sum_Ico_succ_bot hkA_lt]
      ring
    have hr3 := sum_Ico_even_three_mul_lt hm (j + 1) k
    have hr_lt : r < radix m (2 * k) := by dsimp [r]; omega
    have hsum_lt : radix m (2 * k) + r ≤ radix m (2 * k + 1) := by
      rw [radix_succ]
      have h2 := Nat.mul_le_mul_right (radix m (2 * k)) (hm (2 * k))
      omega
    obtain ⟨q, hq⟩ := sum_Ico_even_radix_dvd (m := m) (k + 1) A (2 * k + 1) (by omega)
    have hq' : uk = q * radix m (2 * k + 1) := hq.trans (mul_comm _ _)
    have hxnot : x ∉ zeroCylinder m (2 * k + 1) := fun hxmem ↦
      hxk (mem_zeroCylinder_iff.1 hxmem (2 * k) (Nat.lt_succ_self _))
    rw [hu_eq, hq', dirichletKernel_mul_radix_add hm (2 * k + 1) q hsum_lt x,
      dirichletKernel_mul_radix_eq_zero_of_notMem hm q hxnot, zero_add, norm_mul,
      norm_vilenkinFun, one_mul,
      show radix m (2 * k) + r = 1 * radix m (2 * k) + r by rw [one_mul],
      dirichletKernel_mul_radix_add hm (2 * k) 1 hr_lt.le x, one_mul]
    have htri := norm_add_le (dirichletKernel m (radix m (2 * k)) x)
      (vilenkinFun m (radix m (2 * k)) x * dirichletKernel m r x)
    rw [norm_mul, norm_vilenkinFun, one_mul] at htri
    have hD1 := norm_dirichletKernel_le_nat m (radix m (2 * k)) x
    have hD2 := norm_dirichletKernel_le_nat m r x
    have hrR : (3 : ℝ) * (r : ℝ) ≤ (radix m (2 * k) : ℝ) := by exact_mod_cast hr3.le
    linarith

private lemma lemma_2_dirichlet_norm_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k : ℕ}
    (hkA : k ≤ A) {x : Vilenkin.Group m} (hxk : x (2 * k) ≠ 0) :
    ‖∑ j ∈ Finset.range A, (radix m (2 * j) : ℂ) *
        dirichletKernel m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x‖ ≤
      (4 / 9 : ℝ) * (radix m (2 * k) : ℝ) ^ 2 := by
  let dirTerm : ℕ → ℂ := fun j ↦ (radix m (2 * j) : ℂ) *
    dirichletKernel m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x
  have hzero : ∀ j ∈ Finset.Ico k A, dirTerm j = 0 := fun j hj ↦ by
    have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
    obtain ⟨q, hq⟩ := sum_Ico_even_radix_dvd (m := m) (j + 1) A (2 * k + 1) (by omega)
    have hxnot : x ∉ zeroCylinder m (2 * k + 1) := fun hmem ↦
      hxk (mem_zeroCylinder_iff.1 hmem (2 * k) (Nat.lt_succ_self _))
    dsimp [dirTerm]
    rw [hq.trans (mul_comm _ _), dirichletKernel_mul_radix_eq_zero_of_notMem hm q hxnot, mul_zero]
  change ‖∑ j ∈ Finset.range A, dirTerm j‖ ≤ _
  rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive dirTerm (Nat.zero_le k) hkA,
    Finset.sum_eq_zero hzero, add_zero, Nat.Ico_zero_eq_range]
  calc ‖∑ j ∈ Finset.range k, dirTerm j‖
      ≤ ∑ j ∈ Finset.range k, ‖dirTerm j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k, (radix m (2 * j) : ℝ) *
          ((4 / 3 : ℝ) * (radix m (2 * k) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        dsimp [dirTerm]
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_dirichletKernel_upperTrunc_altEvenSum_le hm
          (Finset.mem_range.mp hj) hkA hxk) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range k, (radix m (2 * j) : ℝ)) *
          ((4 / 3 : ℝ) * (radix m (2 * k) : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((radix m (2 * k) : ℝ) / 3) * ((4 / 3 : ℝ) * (radix m (2 * k) : ℝ)) := by
        have h3R : (3 : ℝ) * ∑ j ∈ Finset.range k, (radix m (2 * j) : ℝ) ≤
            (radix m (2 * k) : ℝ) := by
          exact_mod_cast (three_mul_sum_even_radix_lt hm k).le
        gcongr; linarith
    _ = (4 / 9 : ℝ) * (radix m (2 * k) : ℝ) ^ 2 := by ring

private lemma fifteen_mul_sum_range_sq_even_radix_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    (k : ℕ) :
    15 * ∑ j ∈ Finset.range (k + 1), radix m (2 * j) ^ 2 ≤ 16 * radix m (2 * k) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h4 : 4 * radix m (2 * k) ≤ radix m (2 * (k + 1)) := by
      simpa [Nat.mul_add] using two_pow_mul_radix_le hm (2 * k) 2
    nlinarith

private lemma vilenkinFun_sum_Ico_even_eq_one {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    (x : Vilenkin.Group m) (a b : ℕ) (hx : ∀ i, a ≤ i → i < b → x (2 * i) = 0) :
    vilenkinFun m (∑ i ∈ Finset.Ico a b, radix m (2 * i)) x = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : b < a
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, vilenkinFun_zero]
    · push Not at hab
      rw [Finset.sum_Ico_succ_top hab]
      have hlt : ∑ i ∈ Finset.Ico a b, radix m (2 * i) < radix m (2 * b) := by
        have := sum_Ico_even_three_mul_lt hm a b; omega
      have h1lt : 1 < m (2 * b) := lt_of_lt_of_le (by omega) (hm _)
      rw [show radix m (2 * b) = 1 * radix m (2 * b) by rw [one_mul],
        vilenkinFun_add_mul_radix hm hlt h1lt x, pow_one,
        (rademacher_eq_one_iff hm (2 * b) x).mpr (hx b hab (Nat.lt_succ_self b)),
        ih (fun i hai hib ↦ hx i hai (Nat.lt_succ_of_lt hib)), one_mul]

private lemma vilenkinFun_upperTrunc_altEvenSum {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {A k j s : ℕ} (hkj : k < j) (hjs : j < s) (hsA : s < A) {x : Vilenkin.Group m}
    (hx : x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s)) :
    vilenkinFun m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x =
      vilenkinFun m (∑ i ∈ Finset.Ico (s + 1) A, radix m (2 * i)) x * rademacher m (2 * s) x := by
  rw [mem_offZeroBlock_iff] at hx
  set us := ∑ i ∈ Finset.Ico (s + 1) A, radix m (2 * i)
  set b := ∑ i ∈ Finset.Ico (j + 1) s, radix m (2 * i)
  have hu_eq : ∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i) = us + (radix m (2 * s) + b) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : j + 1 ≤ s) hsA.le,
      Finset.sum_eq_sum_Ico_succ_bot hsA]
    dsimp [us, b]; ring
  have hb_lt : b < radix m (2 * s) := by
    have := sum_Ico_even_three_mul_lt hm (j + 1) s; dsimp [b]; omega
  have hsum_lt : radix m (2 * s) + b < radix m (2 * s + 1) := by
    rw [radix_succ]
    have h2 := Nat.mul_le_mul_right (radix m (2 * s)) (hm (2 * s)); omega
  obtain ⟨q, hq⟩ := sum_Ico_even_radix_dvd (m := m) (s + 1) A (2 * s + 1) (by omega)
  have hq' : us = q * radix m (2 * s + 1) := hq.trans (mul_comm _ _)
  have hb_one : vilenkinFun m b x = 1 :=
    vilenkinFun_sum_Ico_even_eq_one hm x (j + 1) s fun i hi1 hi2 ↦
      hx.2.2.1 (2 * i) (by omega) (by omega)
  rw [hu_eq, hq', vilenkinFun_mul_radix_add hm hsum_lt x, ← hq',
    show radix m (2 * s) + b = 1 * radix m (2 * s) + b by rw [one_mul],
    vilenkinFun_mul_radix_add hm hb_lt x, one_mul, vilenkinFun_radix hm, hb_one, mul_one]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (B : ℕ) :
    ∑ t ∈ Finset.range (2 * B), f t = ∑ j ∈ Finset.range B, (f (2 * j) + f (2 * j + 1)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc]

private lemma block_sum_altEvenSum {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {A : ℕ} (hA : 2 ≤ A) (x : Vilenkin.Group m) :
    (altEvenSum m (A - 1) : ℂ) * fejerMeanKernel m (altEvenSum m (A - 1)) x =
      ∑ j ∈ Finset.range A,
        ((radix m (2 * j) : ℂ) *
            dirichletKernel m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x +
          vilenkinFun m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x *
            (radix m (2 * j) : ℂ) * fejerMeanKernel m (radix m (2 * j)) x) := by
  set n := altEvenSum m (A - 1)
  have hlen : length m n + 1 = 2 * A - 1 := by
    rw [length_altEvenSum hm]; omega
  rw [mul_fejerMeanKernel_eq_block_sum hm n x, hlen]
  let f : ℕ → ℂ := fun t ↦ ∑ u ∈ Finset.range (digit m n t),
    ((radix m t : ℂ) * dirichletKernel m (upperTrunc m n (t + 1) + u * radix m t) x +
      vilenkinFun m (upperTrunc m n (t + 1) + u * radix m t) x *
        (radix m t : ℂ) * fejerMeanKernel m (radix m t) x)
  have hlast : f (2 * A - 1) = 0 := by
    have hdig : digit m n (2 * A - 1) = 0 := by
      rw [digit_altEvenSum hm]; split_ifs with h
      · omega
      · rfl
    dsimp [f]; rw [hdig, Finset.sum_range_zero]
  change ∑ t ∈ Finset.range (2 * A - 1), f t = _
  rw [show ∑ t ∈ Finset.range (2 * A - 1), f t = ∑ t ∈ Finset.range (2 * A), f t by
    conv_rhs => rw [show 2 * A = (2 * A - 1) + 1 by omega, Finset.sum_range_succ, hlast, add_zero],
    sum_range_two_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjA : j < A := Finset.mem_range.mp hj
  have hdig_even : digit m n (2 * j) = 1 := by
    rw [digit_altEvenSum hm]; split_ifs with h
    · rfl
    · omega
  have hdig_odd : digit m n (2 * j + 1) = 0 := by
    rw [digit_altEvenSum hm]; split_ifs with h
    · omega
    · rfl
  have htrunc := (upperTrunc_altEvenSum hm (A - 1) j).1
  rw [show A - 1 + 1 = A by omega] at htrunc
  dsimp [f]
  rw [hdig_even, hdig_odd, Finset.sum_range_one, Finset.sum_range_zero, add_zero, zero_mul,
    add_zero, htrunc]

private lemma lemma_2_fejer_mid_norm_ge {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hks : k < s) (hsA : s < A) {x : Vilenkin.Group m}
    (hx : x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s)) :
    (if s = k + 1 then (1 / 2 : ℝ) else (1 / 3 : ℝ)) *
        ((radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ)) ≤
      ‖∑ j ∈ Finset.Ico (k + 1) (s + 1),
        vilenkinFun m (∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)) x *
          (radix m (2 * j) : ℂ) * fejerMeanKernel m (radix m (2 * j)) x‖ := by
  have hx_mem := mem_offZeroBlock_iff.mp hx
  set u := fun j ↦ ∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)
  let fejTerm : ℕ → ℂ := fun j ↦ vilenkinFun m (u j) x * (radix m (2 * j) : ℂ) *
    fejerMeanKernel m (radix m (2 * j)) x
  have hK_mid : ∀ j ∈ Finset.Ico (k + 1) (s + 1),
      fejerMeanKernel m (radix m (2 * j)) x =
        (radix m (2 * k) : ℂ) / (1 - rademacher m (2 * k) x) := by
    intro j hj
    obtain ⟨hkj, hjs⟩ := Finset.mem_Ico.mp hj
    have hsub : x - (x (2 * k)).val • basisElem m (2 * k) ∈ zeroCylinder m (2 * j) := by
      have : NeZero (m (2 * k)) := hm_neZero hm (2 * k)
      rw [mem_zeroCylinder_iff]
      intro t ht
      rcases lt_trichotomy t (2 * k) with htk | rfl | hkt
      · rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m htk.ne, smul_zero,
          sub_zero, hx_mem.1 t htk]
      · rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_self, nsmul_eq_mul, mul_one,
          ZMod.natCast_zmod_val, sub_self]
      · rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m hkt.ne', smul_zero,
          sub_zero, hx_mem.2.2.1 t hkt (by omega)]
    exact lemma_3_of_mem_sub hm (by omega : 2 * k < 2 * j) hx_mem.1 hx_mem.2.1 hsub
  have hmid_eq : ∑ j ∈ Finset.Ico (k + 1) (s + 1), fejTerm j =
      vilenkinFun m (u s) x *
        ((radix m (2 * k) : ℂ) / (1 - rademacher m (2 * k) x)) *
        ((radix m (2 * s) : ℂ) +
          rademacher m (2 * s) x * ∑ j ∈ Finset.Ico (k + 1) s, (radix m (2 * j) : ℂ)) := by
    rw [Finset.sum_Ico_succ_top (by omega : k + 1 ≤ s)]
    have hpref : ∑ j ∈ Finset.Ico (k + 1) s, fejTerm j =
        ∑ j ∈ Finset.Ico (k + 1) s, vilenkinFun m (u s) x *
            ((radix m (2 * k) : ℂ) / (1 - rademacher m (2 * k) x)) *
            (rademacher m (2 * s) x * (radix m (2 * j) : ℂ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hkj, hjs⟩ := Finset.mem_Ico.mp hj
      dsimp [fejTerm]
      rw [vilenkinFun_upperTrunc_altEvenSum hm (by omega) hjs hsA hx,
        hK_mid j (Finset.mem_Ico.mpr ⟨hkj, by omega⟩)]
      ring
    rw [hpref, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [fejTerm]
    rw [hK_mid s (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self s⟩)]
    ring
  have hden_pos : 0 < ‖1 - rademacher m (2 * k) x‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (Ne.symm (mt (rademacher_eq_one_iff hm (2 * k) x).mp hx_mem.2.1)))
  have hinv_ge : (radix m (2 * k) : ℝ) / 2 ≤
      ‖(radix m (2 * k) : ℂ) / (1 - rademacher m (2 * k) x)‖ := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
      (norm_one_sub_rademacher_le_two m (2 * k) x)
  change _ ≤ ‖∑ j ∈ Finset.Ico (k + 1) (s + 1), fejTerm j‖
  rw [hmid_eq, norm_mul, norm_mul, norm_vilenkinFun, one_mul]
  by_cases hs1 : s = k + 1
  · simp only [hs1, ↓reduceIte, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero,
      Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right hinv_ge (Nat.cast_nonneg _)).trans_eq' (by ring)
  · have h3R : (3 : ℝ) * ∑ j ∈ Finset.Ico (k + 1) s, (radix m (2 * j) : ℝ) ≤
        (radix m (2 * s) : ℝ) := by
      exact_mod_cast (sum_Ico_even_three_mul_lt hm (k + 1) s).le
    let w : ℂ := rademacher m (2 * s) x *
      ∑ j ∈ Finset.Ico (k + 1) s, (radix m (2 * j) : ℂ)
    have htri := norm_add_le ((radix m (2 * s) : ℂ) + w) (-w)
    rw [add_neg_cancel_right, norm_neg, Complex.norm_natCast] at htri
    have hw_norm : ‖w‖ = ∑ j ∈ Finset.Ico (k + 1) s, (radix m (2 * j) : ℝ) := by
      dsimp [w]
      rw [norm_mul, norm_rademacher, one_mul, ← Nat.cast_sum, Complex.norm_natCast, Nat.cast_sum]
    have hmain_lb : (2 / 3 : ℝ) * (radix m (2 * s) : ℝ) ≤ ‖(radix m (2 * s) : ℂ) + w‖ := by
      rw [hw_norm] at htri; linarith
    simp only [hs1, ↓reduceIte]
    exact (mul_le_mul hinv_ge hmain_lb (by positivity) (by positivity)).trans_eq' (by ring)

private lemma lemma_2_aux {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hA2 : 2 ≤ A) (hkA : k ≤ A) (hks : k < s) (hsA : s < A) {x : Vilenkin.Group m}
    (hx : x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s)) :
    (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 4 ≤
      (altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖ := by
  have hx_mem := mem_offZeroBlock_iff.mp hx
  let u : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.Ico (j + 1) A, radix m (2 * i)
  let dirTerm : ℕ → ℂ := fun j ↦ (radix m (2 * j) : ℂ) * dirichletKernel m (u j) x
  let fejTerm : ℕ → ℂ := fun j ↦ vilenkinFun m (u j) x *
    (radix m (2 * j) : ℂ) * fejerMeanKernel m (radix m (2 * j)) x
  let Mterm := ∑ j ∈ Finset.Ico (k + 1) (s + 1), fejTerm j
  let Eterm := (∑ j ∈ Finset.range A, dirTerm j) +
    ((∑ j ∈ Finset.range (k + 1), fejTerm j) + ∑ j ∈ Finset.Ico (s + 1) A, fejTerm j)
  have hblock : (altEvenSum m (A - 1) : ℂ) * fejerMeanKernel m (altEvenSum m (A - 1)) x =
      Mterm + Eterm := by
    rw [block_sum_altEvenSum hm hA2 x, Finset.sum_add_distrib]
    have hsplit : ∑ j ∈ Finset.range A, fejTerm j =
        (∑ j ∈ Finset.range (k + 1), fejTerm j) + Mterm +
          ∑ j ∈ Finset.Ico (s + 1) A, fejTerm j := by
      dsimp [Mterm]
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive fejTerm (Nat.zero_le (s + 1)) (by omega : s + 1 ≤ A),
        ← Finset.sum_Ico_consecutive fejTerm (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ s + 1),
        Nat.Ico_zero_eq_range]
    dsimp [Eterm]; rw [hsplit]; ring
  have hdir_norm := lemma_2_dirichlet_norm_le hm hkA hx_mem.2.1
  have hfej_high : ∑ j ∈ Finset.Ico (s + 1) A, fejTerm j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      dsimp [fejTerm]
      rw [fejerMeanKernel_radix_eq_zero_of_mem_offZeroBlock hm
        (by omega : 2 * k < 2 * s) (by omega : 2 * s < 2 * A)
        (by have := (Finset.mem_Ico.mp hj).1; omega) hx, mul_zero]
  have hfej_low : ‖∑ j ∈ Finset.range (k + 1), fejTerm j‖ ≤
      (8 / 15 : ℝ) * (radix m (2 * k) : ℝ) ^ 2 := by
    have h15 : (15 : ℝ) * ∑ j ∈ Finset.range (k + 1), (radix m (2 * j) : ℝ) ^ 2 ≤
        16 * (radix m (2 * k) : ℝ) ^ 2 := by
      exact_mod_cast fifteen_mul_sum_range_sq_even_radix_le hm k
    calc ‖∑ j ∈ Finset.range (k + 1), fejTerm j‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖fejTerm j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), (radix m (2 * j) : ℝ) * ((radix m (2 * j) : ℝ) / 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          dsimp [fejTerm]; rw [norm_mul, norm_mul, norm_vilenkinFun, one_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_fejerMeanKernel_radix_le_half_of_mem hm
            (zeroCylinder_anti (by omega) hx_mem.1)) (Nat.cast_nonneg _)
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), (radix m (2 * j) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (8 / 15 : ℝ) * (radix m (2 * k) : ℝ) ^ 2 := by linarith
  have herr_norm : ‖Eterm‖ ≤ (44 / 45 : ℝ) * (radix m (2 * k) : ℝ) ^ 2 := by
    dsimp [Eterm]; rw [hfej_high, add_zero]
    exact (norm_add_le _ _).trans (by linarith [hdir_norm, hfej_low])
  have hrev : ‖Mterm‖ - ‖Eterm‖ ≤
      (altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖ := by
    rw [show (altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖ =
        ‖(altEvenSum m (A - 1) : ℂ) * fejerMeanKernel m (altEvenSum m (A - 1)) x‖ by
      rw [norm_mul, Complex.norm_natCast], hblock]
    have htri := norm_add_le (Mterm + Eterm) (-Eterm)
    rw [add_neg_cancel_right, norm_neg] at htri; linarith
  have hmid_norm := lemma_2_fejer_mid_norm_ge hm hks hsA hx
  have hM_nn : (0 : ℝ) ≤ (radix m (2 * k) : ℝ) := Nat.cast_nonneg _
  by_cases hs1 : s = k + 1
  · have h4R : 4 * (radix m (2 * k) : ℝ) ≤ (radix m (2 * s) : ℝ) := by
      exact_mod_cast (by simpa [hs1, Nat.mul_add] using two_pow_mul_radix_le hm (2 * k) 2 :
        4 * radix m (2 * k) ≤ radix m (2 * s))
    have hsq : (radix m (2 * k) : ℝ) ^ 2 ≤
        (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 4 := by nlinarith
    have hmid' : (1 / 2 : ℝ) * ((radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ)) ≤ ‖Mterm‖ := by
      simpa only [Mterm, hs1, ↓reduceIte] using hmid_norm
    nlinarith
  · have hpow : 16 ≤ 2 ^ (2 * (s - k)) :=
      (by decide : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hle := two_pow_mul_radix_le hm (2 * k) (2 * (s - k))
    rw [show 2 * k + 2 * (s - k) = 2 * s by omega] at hle
    have h16R : 16 * (radix m (2 * k) : ℝ) ≤ (radix m (2 * s) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right _ hpow).trans hle
    have hsq : (radix m (2 * k) : ℝ) ^ 2 ≤
        (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 16 := by nlinarith
    simp only [hs1, ↓reduceIte] at hmid_norm; nlinarith

/-- Sharp lower bound on `q_{A-1} * ‖K_{q_{A-1}}(x)‖` for `0 ≤ k < s < A` and
`x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s)`:
`(M_{2k} : ℝ) * (M_{2s} : ℝ) / 4 ≤ (q_{A-1} : ℝ) * ‖K_{q_{A-1}}(x)‖`. -/
theorem lemma_2 {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hks : k < s) (hsA : s < A) {x : Vilenkin.Group m}
    (hx : x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s)) :
    (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 4 ≤
      (altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖ :=
  lemma_2_aux hm (by omega) (by omega) hks hsA hx

/-- Lower bound on `q_{A-1} * ‖K_{q_{A-1}}(x)‖` specialized to `2 < A`, `k ≤ A - 3`, and
`k + 2 ≤ s < A`. -/
theorem lemma_2_of_add_two {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hA : 2 < A) (hk : k ≤ A - 3) (hks : k + 2 ≤ s) (hsA : s < A) {x : Vilenkin.Group m}
    (hx : x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s)) :
    (radix m (2 * k) : ℝ) * (radix m (2 * s) : ℝ) / 4 ≤
      (altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖ :=
  lemma_2_aux hm hA.le (lt_of_le_of_lt hk (Nat.sub_lt (lt_trans (by decide) hA) (by decide))).le
    (by omega) hsA hx

/-- Non-vacuity witness for `offZeroBlock m N k l` (`k < l ≤ N`):
`e_k + e_l` when `l < N`, and `e_k` when `l = N`. -/
theorem nonempty_offZeroBlock {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k l : ℕ}
    (hkl : k < l) (hlN : l ≤ N) :
    ∃ x : Vilenkin.Group m, x ∈ offZeroBlock m N k l := by
  have h1ne : ∀ t, (1 : ZMod (m t)) ≠ 0 := fun t h0 ↦ by
    have : NeZero (m t) := hm_neZero hm t
    have hv := congrArg ZMod.val h0
    rw [show (1 : ZMod (m t)) = ((1 : ℕ) : ZMod (m t)) from Nat.cast_one.symm,
      ZMod.val_natCast_of_lt (hm t), ZMod.val_zero] at hv
    omega
  rcases eq_or_lt_of_le hlN with rfl | hlt
  · refine ⟨basisElem m k, ?_⟩
    rw [mem_offZeroBlock_iff]
    refine ⟨fun j hj ↦ basisElem_apply_of_ne m hj.ne, ?_,
      fun j hkj _ ↦ basisElem_apply_of_ne m hkj.ne', fun hlt ↦ absurd hlt (lt_irrefl l)⟩
    rw [basisElem_apply_self]; exact h1ne k
  · refine ⟨basisElem m k + basisElem m l, ?_⟩
    rw [mem_offZeroBlock_iff]
    refine ⟨fun j hj ↦ ?_, ?_, fun j hkj hjl ↦ ?_, fun _ ↦ ?_⟩
    · rw [Pi.add_apply, basisElem_apply_of_ne m hj.ne,
        basisElem_apply_of_ne m (hj.trans hkl).ne, add_zero]
    · rw [Pi.add_apply, basisElem_apply_self, basisElem_apply_of_ne m hkl.ne, add_zero]
      exact h1ne k
    · rw [Pi.add_apply, basisElem_apply_of_ne m hkj.ne', basisElem_apply_of_ne m hjl.ne, add_zero]
    · rw [Pi.add_apply, basisElem_apply_of_ne m hkl.ne', basisElem_apply_self, zero_add]
      exact h1ne l

/-- Non-vacuity witness for even off-zero blocks `offZeroBlock m (2 * A) (2 * k) (2 * s)`
whenever `k < s < A`. -/
theorem nonempty_offZeroBlock_even {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {A k s : ℕ}
    (hks : k < s) (hsA : s < A) :
    ∃ x : Vilenkin.Group m, x ∈ offZeroBlock m (2 * A) (2 * k) (2 * s) :=
  nonempty_offZeroBlock hm (by omega) (by omega)

/-- Sharpness counterexample on the Walsh--Paley group `m ≡ 2` at `A = 3` and `k = s = 0`:
for `x = e_0 + e_1`, `q_2 * ‖K_{q_2}(x)‖ = 0 < 1 / 4 = M_0 * M_0 / 4`, showing that `k < s`
cannot be relaxed to `k ≤ s`. -/
theorem lemma_2_counterexample_self :
    (∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k) ∧ IsBounded (fun _ : ℕ ↦ 2) ∧
      let m : ℕ → ℕ := fun _ ↦ 2
      let x : Vilenkin.Group m := basisElem m 0 + basisElem m 1
      x ∈ offZeroBlock m (2 * 3) 0 1 ∧
        x ∈ offZeroBlock m (2 * 3) (2 * 0) (2 * 0) ∧
        (altEvenSum m (3 - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (3 - 1)) x‖ = 0 ∧
        (altEvenSum m (3 - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (3 - 1)) x‖ <
          (radix m (2 * 0) : ℝ) * (radix m (2 * 0) : ℝ) / 4 := by
  let m : ℕ → ℕ := fun _ ↦ 2
  have hm : ∀ k, 2 ≤ m k := fun _ ↦ le_rfl
  let x : Vilenkin.Group m := basisElem m 0 + basisElem m 1
  have hx0_ne : x 0 ≠ 0 := by
    simp [x, basisElem_apply_of_ne m (by decide : (0 : ℕ) ≠ 1)]
  have hx1_ne : x 1 ≠ 0 := by
    simp [x, basisElem_apply_of_ne m (by decide : (1 : ℕ) ≠ 0)]
  have hx01 : x ∈ offZeroBlock m (2 * 3) 0 1 :=
    ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hx0_ne, fun _ _ _ ↦ by omega, fun _ ↦ hx1_ne⟩
  have hx00 : x ∈ offZeroBlock m (2 * 3) (2 * 0) (2 * 0) :=
    ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hx0_ne, fun _ _ _ ↦ by omega, fun _ ↦ hx0_ne⟩
  have hzero : (altEvenSum m (3 - 1) : ℂ) * fejerMeanKernel m (altEvenSum m (3 - 1)) x = 0 := by
    rw [show 3 - 1 = 2 by decide, block_sum_altEvenSum hm (by decide : 2 ≤ 3) x]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hxnot : x ∉ zeroCylinder m 1 := fun hmem ↦
      hx0_ne (mem_zeroCylinder_iff.1 hmem 0 Nat.zero_lt_one)
    obtain ⟨q, hq⟩ := sum_Ico_even_radix_dvd (m := m) (j + 1) 3 1 (by omega)
    have hD0 : dirichletKernel m (∑ i ∈ Finset.Ico (j + 1) 3, radix m (2 * i)) x = 0 := by
      rw [hq.trans (mul_comm _ _)]
      exact dirichletKernel_mul_radix_eq_zero_of_notMem hm q hxnot
    have hK0 : fejerMeanKernel m (radix m (2 * j)) x = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · exact fejerMeanKernel_radix_eq_zero_of_mem_offZeroBlock hm
          (by decide : 0 < 1) (by decide : 1 < 2 * 3) (by omega : 1 < 2 * j) hx01
    rw [hD0, hK0, mul_zero, mul_zero, add_zero]
  have hnorm0 : (altEvenSum m (3 - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (3 - 1)) x‖ = 0 := by
    rw [show (altEvenSum m (3 - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (3 - 1)) x‖ =
        ‖(altEvenSum m (3 - 1) : ℂ) * fejerMeanKernel m (altEvenSum m (3 - 1)) x‖ by
      rw [norm_mul, Complex.norm_natCast], hzero, norm_zero]
  refine ⟨hm, isBounded_const_two, hx01, hx00, hnorm0, ?_⟩
  rw [hnorm0]; norm_num

end Papers.arxiv_1410_6416
