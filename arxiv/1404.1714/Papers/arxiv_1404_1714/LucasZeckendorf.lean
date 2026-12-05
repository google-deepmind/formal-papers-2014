module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Paul Fisher, Bettina Wilkens,
   Mokhwetha Mabula, Vivian Mukungunugwa, "Characteristics of Jaco Graphs, $J_\infty(a), a \in
   \Bbb N$", arXiv:1404.1714 (v1), https://arxiv.org/abs/1404.1714v1. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_1714.InfiniteGraph
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finsupp.Basic

/-!
# Binet Formula, Generalized Zeckendorf Representation, and Theorem 1.5

Formalizes Section 1 (`main.tex:88-127`, `arXiv:1404.1714v1`): Binet formula (`binetRootR`,
`binetRootS`, `genLucas_binet`), monotonicity (`genLucas_pos`, `genLucas_lt_succ`, `genLucas_mono`,
`genLucas_strictMono_from_two`), generalized Zeckendorf representation (`IsGenZeckendorf`,
`genZeckendorfSum`, `shiftCoeff`, `existsUnique_genZeckendorf`, `genZeckendorfCoeff`,
`genZeckendorfCoeff_one_eq`), shift correction `τ` (`tauShiftOfCoeff`, `tauShift`), and
Theorem 1.5 (`jacoSeq_eq_genZeckendorf_shift`, `jacoSeq_eq_sum_add_tauShift`).

## Implementation notes
* `main.tex:98` writes `0 ≤ α_i ≤ a (i > 2)`, leaving `α_2` unbounded (failing uniqueness at
  `a = 1, n = 2`: `2 * U_2 = 1 * U_3`); repaired here to `2 ≤ i`.
* `main.tex:117` starts the `U_{2j}` expansion at `i = 2` instead of `i = 1`.
* See `Papers/arxiv_1404_1714/README.md` (`## Formalization Notes`) for full context.
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

/-! ### Binet Formula and Monotonicity of `genLucas` -/

/-- Larger characteristic root `r = a / 2 + √(a ^ 2 / 4 + 1)` of `U_n(a, -1)`. -/
noncomputable def binetRootR (a : ℕ+) : ℝ := (a : ℝ) / 2 + √((a : ℝ) ^ 2 / 4 + 1)
/-- Definitional unfolding of `binetRootR`. -/
lemma binetRootR_def (a : ℕ+) : binetRootR a = (a : ℝ) / 2 + √((a : ℝ) ^ 2 / 4 + 1) := by rfl
/-- Smaller characteristic root `s = a / 2 - √(a ^ 2 / 4 + 1)` of `U_n(a, -1)`. -/
noncomputable def binetRootS (a : ℕ+) : ℝ := (a : ℝ) / 2 - √((a : ℝ) ^ 2 / 4 + 1)
/-- Definitional unfolding of `binetRootS`. -/
lemma binetRootS_def (a : ℕ+) : binetRootS a = (a : ℝ) / 2 - √((a : ℝ) ^ 2 / 4 + 1) := by rfl
/-- Sum of the characteristic roots: `r + s = a`. -/
@[simp] theorem binetRootR_add_binetRootS (a : ℕ+) : binetRootR a + binetRootS a = (a : ℝ) := by
  rw [binetRootR_def, binetRootS_def]; ring
/-- Product of the characteristic roots: `r * s = -1`. -/
@[simp] theorem binetRootR_mul_binetRootS (a : ℕ+) : binetRootR a * binetRootS a = -1 := by
  rw [binetRootR_def, binetRootS_def]
  have hsq : √((a : ℝ) ^ 2 / 4 + 1) ^ 2 = (a : ℝ) ^ 2 / 4 + 1 := Real.sq_sqrt (by positivity)
  nlinarith
/-- Difference of the characteristic roots is strictly positive: `0 < r - s`. -/
theorem binetRootR_sub_binetRootS_pos (a : ℕ+) : 0 < binetRootR a - binetRootS a := by
  rw [binetRootR_def, binetRootS_def]; ring_nf; positivity
private lemma lucasU_intCast_real (a : ℕ+) (n : ℕ) :
    ((LinearRecurrence.lucasU (a : ℤ) (-1) n : ℤ) : ℝ) =
      LinearRecurrence.lucasU (a : ℝ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_add_two]; push_cast; rw [ih0, ih1]

/-- **Binet formula** (`main.tex:92`): `(U_n(a, -1) : ℝ) = (r ^ n - s ^ n) / (r - s)`. -/
theorem genLucas_binet (a : ℕ+) (n : ℕ) :
    (genLucas a n : ℝ) = (binetRootR a ^ n - binetRootS a ^ n) / (binetRootR a - binetRootS a) := by
  rw [show (genLucas a n : ℝ) = ((genLucas a n : ℤ) : ℝ) by norm_cast, genLucas_intCast,
    lucasU_intCast_real]
  have hbin := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (binetRootR a) (binetRootS a) n
  rw [binetRootR_add_binetRootS, binetRootR_mul_binetRootS] at hbin
  exact (eq_div_iff (binetRootR_sub_binetRootS_pos a).ne').mpr (by rw [mul_comm, hbin])

/-- Value `U_2(a, -1) = a`. -/
theorem genLucas_two (a : ℕ+) : genLucas a 2 = (a : ℕ) := by simp
/-- For `n ≥ 1`, `U_n(a, -1) > 0`. -/
theorem genLucas_pos (a : ℕ+) {n : ℕ} (hn : 1 ≤ n) : 0 < genLucas a n := by
  induction n using Nat.twoStepInduction with
  | zero => omega | one => simp
  | more k _ ih1 => rw [genLucas_add_two]; have := ih1 (by omega); have := a.pos; nlinarith
/-- For `n ≥ 2`, `U_n(a, -1) < U_{n + 1}(a, -1)`. -/
theorem genLucas_lt_succ (a : ℕ+) {n : ℕ} (hn : 2 ≤ n) : genLucas a n < genLucas a (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs => rw [show k + 2 + 1 = (k + 1) + 2 from rfl, genLucas_add_two,
    show k + 1 + 1 = k + 2 from rfl]
  have := genLucas_pos a (show 1 ≤ k + 1 by omega); have := a.pos; nlinarith
/-- `genLucas a` is monotone nondecreasing on `ℕ`. -/
theorem genLucas_mono (a : ℕ+) : Monotone (genLucas a) :=
  monotone_nat_of_le_succ fun n ↦ match n with
    | 0 => by simp | 1 => by simpa using Nat.succ_le_of_lt a.pos
    | k + 2 => (genLucas_lt_succ a (by omega)).le
/-- `genLucas a` is strictly increasing on `{n : ℕ | 2 ≤ n}`. -/
theorem genLucas_strictMono_from_two (a : ℕ+) : StrictMonoOn (genLucas a) (Set.Ici 2) := by
  intro m hm n _ hmn; induction hmn with
  | refl => exact genLucas_lt_succ a hm
  | step hle ih =>
    have h2 := le_trans hm (Nat.le_of_succ_le hle); exact (ih h2).trans (genLucas_lt_succ a h2)
private lemma le_genLucas_add_two (a : ℕ+) (n : ℕ) : n ≤ genLucas a (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [genLucas_add_two, genLucas_two, genLucas_one]; have := a.pos; nlinarith
  | more k _ ih1 =>
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, genLucas_add_two]
    have := genLucas_pos a (show 1 ≤ k + 2 by omega); have := a.pos; nlinarith
private lemma genLucas_one_eq_fib (n : ℕ) : genLucas 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more k ih0 ih1 => rw [genLucas_add_two, Nat.fib_add_two, ih0, ih1]; simp [add_comm]

/-! ### Generalized Zeckendorf Representation (Lemma 1.4 Repaired) -/

/-- Valid generalized Zeckendorf coefficient sequence of order `a : ℕ+` (`main.tex:98`, with
`2 ≤ i` repairing `i > 2`). -/
def IsGenZeckendorf (a : ℕ+) (α : ℕ →₀ ℕ) : Prop :=
  α 0 = 0 ∧ α 1 < (a : ℕ) ∧ (∀ i, 2 ≤ i → α i ≤ (a : ℕ)) ∧
    (∀ i, 2 ≤ i → α i = (a : ℕ) → α (i - 1) = 0)
/-- Definitional unfolding of `IsGenZeckendorf`. -/
lemma isGenZeckendorf_def (a : ℕ+) (α : ℕ →₀ ℕ) :
    IsGenZeckendorf a α ↔ α 0 = 0 ∧ α 1 < (a : ℕ) ∧ (∀ i, 2 ≤ i → α i ≤ (a : ℕ)) ∧
      (∀ i, 2 ≤ i → α i = (a : ℕ) → α (i - 1) = 0) := by rfl
/-- The zero sequence is a valid generalized Zeckendorf representation. -/
@[simp] theorem isGenZeckendorf_zero (a : ℕ+) : IsGenZeckendorf a 0 :=
  ⟨rfl, a.pos, fun _ _ ↦ Nat.zero_le _, fun _ _ h ↦ absurd h.symm a.ne_zero⟩

/-- A singleton at index `1` with coefficient `n < a` satisfies `IsGenZeckendorf`. -/
theorem isGenZeckendorf_single_one {a : ℕ+} {n : ℕ} (hn : n < (a : ℕ)) :
    IsGenZeckendorf a (Finsupp.single 1 n) := by
  refine ⟨by simp, by simpa, fun i hi ↦ by simp [Finsupp.single_eq_of_ne' (by omega : (1 : ℕ) ≠ i)],
    fun i hi heq ↦ ?_⟩
  rw [Finsupp.single_eq_of_ne' (by omega : (1 : ℕ) ≠ i)] at heq; exact absurd heq.symm a.ne_zero

/-- Erasing any entry preserves `IsGenZeckendorf`. -/
theorem isGenZeckendorf_erase {a : ℕ+} {α : ℕ →₀ ℕ} (hα : IsGenZeckendorf a α) (k : ℕ) :
    IsGenZeckendorf a (α.erase k) := by
  rcases (isGenZeckendorf_def a α).mp hα with ⟨h0, h1, hle, hpred⟩
  refine (isGenZeckendorf_def a _).mpr ⟨by by_cases hk : 0 = k <;> simp [hk, Finsupp.erase_ne, h0],
    by by_cases hk : 1 = k <;> [simp [hk, a.pos]; simp [Finsupp.erase_ne hk, h1]],
    fun i hi ↦ by by_cases hk : i = k <;> simp [hk, Finsupp.erase_ne, hle i hi],
    fun i hi heq ↦ ?_⟩
  by_cases hk : i = k
  · subst hk; simp only [Finsupp.erase_same] at heq; exact absurd heq.symm a.ne_zero
  · rw [Finsupp.erase_ne hk] at heq; have h0' := hpred i hi heq
    by_cases hk' : i - 1 = k <;> simp [hk', Finsupp.erase_ne, h0']

/-- Generalized Zeckendorf sum `∑ i, α i * U_i(a, -1)`. -/
def genZeckendorfSum (a : ℕ+) (α : ℕ →₀ ℕ) : ℕ := α.sum fun i c ↦ c * genLucas a i
/-- Definitional unfolding of `genZeckendorfSum`. -/
lemma genZeckendorfSum_def (a : ℕ+) (α : ℕ →₀ ℕ) :
    genZeckendorfSum a α = α.sum fun i c ↦ c * genLucas a i := by rfl
/-- The generalized Zeckendorf sum of `0` is `0`. -/
@[simp] theorem genZeckendorfSum_zero (a : ℕ+) : genZeckendorfSum a 0 = 0 := by
  simp [genZeckendorfSum_def]
/-- The generalized Zeckendorf sum of `Finsupp.single i c` is `c * U_i(a, -1)`. -/
@[simp] theorem genZeckendorfSum_single (a : ℕ+) (i c : ℕ) :
    genZeckendorfSum a (Finsupp.single i c) = c * genLucas a i := by simp [genZeckendorfSum_def]
/-- `genZeckendorfSum a` is additive. -/
@[simp] theorem genZeckendorfSum_add (a : ℕ+) (α β : ℕ →₀ ℕ) :
    genZeckendorfSum a (α + β) = genZeckendorfSum a α + genZeckendorfSum a β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
private lemma genZeckendorfSum_erase (a : ℕ+) (α : ℕ →₀ ℕ) (k : ℕ) :
    α k * genLucas a k + genZeckendorfSum a (α.erase k) = genZeckendorfSum a α :=
  Finsupp.add_sum_erase' α k (fun i c ↦ c * genLucas a i) fun _ ↦ zero_mul _
private lemma le_genZeckendorfSum (a : ℕ+) {α : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ α.support) :
    α i * genLucas a i ≤ genZeckendorfSum a α :=
  single_le_sum (f := fun x ↦ α x * genLucas a x) (fun _ _ ↦ Nat.zero_le _) hi

/-- For `α` with `α 0 = 0`, `genZeckendorfSum a α = 0` iff `α = 0`. -/
theorem genZeckendorfSum_eq_zero_iff {a : ℕ+} {α : ℕ →₀ ℕ} (h0 : α 0 = 0) :
    genZeckendorfSum a α = 0 ↔ α = 0 := by
  refine ⟨fun hsum ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i; rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h0
  · rw [genZeckendorfSum_def, Finsupp.sum, sum_eq_zero_iff] at hsum
    by_cases hisupp : i ∈ α.support
    · exact (mul_eq_zero.mp (hsum i hisupp)).resolve_right (genLucas_pos a hi).ne'
    · exact Finsupp.notMem_support_iff.mp hisupp

/-- Left-shift of a coefficient sequence, sending `0 ↦ 0` and `j + 1 ↦ α (j + 2)`. -/
noncomputable def shiftCoeff (α : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (α.support.image (· - 1)) (fun j ↦ if j = 0 then 0 else α (j + 1)) fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at hj
    · simp only [hj0, ↓reduceIte] at hj
      exact mem_image.mpr ⟨j + 1, Finsupp.mem_support_iff.mpr hj, by omega⟩
/-- Pointwise evaluation of `shiftCoeff α`. -/
@[simp] theorem shiftCoeff_apply (α : ℕ →₀ ℕ) (j : ℕ) :
    shiftCoeff α j = if j = 0 then 0 else α (j + 1) := by rfl
/-- Shifting the zero sequence yields `0`. -/
@[simp] theorem shiftCoeff_zero_coeff : shiftCoeff (0 : ℕ →₀ ℕ) = 0 := by ext j; simp
/-- `shiftCoeff` is additive. -/
@[simp] theorem shiftCoeff_add (α β : ℕ →₀ ℕ) :
    shiftCoeff (α + β) = shiftCoeff α + shiftCoeff β := by ext j; by_cases hj : j = 0 <;> simp [hj]
private lemma shiftCoeff_single (i c : ℕ) :
    shiftCoeff (Finsupp.single i c) = if 2 ≤ i then Finsupp.single (i - 1) c else 0 := by
  ext j; rcases Nat.eq_zero_or_pos j with rfl | hj
  · split_ifs with hi <;> [simp [show i - 1 ≠ 0 by omega]; simp]
  · simp only [shiftCoeff_apply, hj.ne', ↓reduceIte]; split_ifs with hi
    · simp only [Finsupp.single_apply]; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · simp [show i ≠ j + 1 by omega]

/-- Shifting preserves `IsGenZeckendorf` whenever `α 2 < a`. -/
theorem isGenZeckendorf_shiftCoeff {a : ℕ+} {α : ℕ →₀ ℕ}
    (hα : IsGenZeckendorf a α) (h2 : α 2 < (a : ℕ)) : IsGenZeckendorf a (shiftCoeff α) := by
  rcases (isGenZeckendorf_def a α).mp hα with ⟨_, _, hle, hpred⟩
  refine (isGenZeckendorf_def a _).mpr ⟨by simp, by simpa using h2,
    fun i hi ↦ by simp [show i ≠ 0 by omega, hle (i + 1) (by omega)], fun i hi heq ↦ ?_⟩
  simp only [shiftCoeff_apply, show i ≠ 0 by omega, ↓reduceIte, show i - 1 ≠ 0 by omega] at heq ⊢
  rw [show i - 1 + 1 = i by omega]; exact hpred (i + 1) (by omega) heq

/-- Shifting `α` down by `1` in `genZeckendorfSum` computes `∑ i, α i * U_{i - 1}(a, -1)`. -/
theorem genZeckendorfSum_shift (a : ℕ+) (α : ℕ →₀ ℕ) :
    genZeckendorfSum a (shiftCoeff α) = α.sum fun i c ↦ c * genLucas a (i - 1) := by
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i c β _ _ ih =>
    rw [shiftCoeff_add, genZeckendorfSum_add, ih,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
      Finsupp.sum_single_index (by simp), shiftCoeff_single]
    rcases i with _ | _ | k <;> simp
private lemma genZeckendorfSum_eq_mul_shift_add (a : ℕ+) (α : ℕ →₀ ℕ) :
    genZeckendorfSum a α = (a : ℕ) * genZeckendorfSum a (shiftCoeff α) +
      genZeckendorfSum a (shiftCoeff (shiftCoeff α)) + α 1 := by
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i c β _ _ ih =>
    simp only [genZeckendorfSum_add, shiftCoeff_add, Finsupp.add_apply, ih, genZeckendorfSum_single]
    rcases i with _ | _ | k
    · simp [shiftCoeff_single]
    · simp [shiftCoeff_single]; ring
    · have h1 : (Finsupp.single (k + 1 + 1) c) 1 = 0 := Finsupp.single_eq_of_ne (by omega)
      rw [h1, shiftCoeff_single]; simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
        show k + 1 + 1 - 1 = k + 1 by omega, shiftCoeff_single, genZeckendorfSum_single]
      rcases k with _ | m <;> simp [genLucas_add_two] <;> ring
private lemma genZeckendorfSum_shift_pos_and_lt {a : ℕ+} {α : ℕ →₀ ℕ} {n : ℕ}
    (hα : IsGenZeckendorf a α) (hsum : genZeckendorfSum a α = n) (hn : 1 ≤ n)
    (h1 : α 1 = 0) (h2 : (a : ℕ) = 1 → α 2 = 0) :
    1 ≤ genZeckendorfSum a (shiftCoeff α) ∧ genZeckendorfSum a (shiftCoeff α) < n := by
  have hne : α ≠ 0 := fun h ↦ by rw [h, genZeckendorfSum_zero] at hsum; omega
  refine ⟨?_, ?_⟩
  · by_contra hk0; have hk_eq : genZeckendorfSum a (shiftCoeff α) = 0 := by omega
    have hsh0 := (genZeckendorfSum_eq_zero_iff (by simp)).mp hk_eq
    have heq := genZeckendorfSum_eq_mul_shift_add a α
    rw [hsum, hk_eq, hsh0, shiftCoeff_zero_coeff, genZeckendorfSum_zero, h1] at heq; omega
  · rw [← hsum, genZeckendorfSum_shift, genZeckendorfSum_def]
    have hlt : ∀ i ∈ α.support, genLucas a (i - 1) < genLucas a i := fun i hi ↦ by
      have hine := Finsupp.mem_support_iff.mp hi; have h0 := ((isGenZeckendorf_def a α).mp hα).1
      have hi2 : 2 ≤ i := by rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h <;> omega
      rcases eq_or_lt_of_le hi2 with rfl | _
      · rcases eq_or_lt_of_le (show 1 ≤ (a : ℕ) from a.pos) with ha1 | ha2
        exacts [absurd (h2 ha1.symm) hine, by simpa using ha2]
      · simpa [show i - 1 + 1 = i by omega] using genLucas_lt_succ a (show 2 ≤ i - 1 by omega)
    have hs := Finsupp.support_nonempty_iff.mpr hne
    exact sum_lt_sum (fun i hi ↦ Nat.mul_le_mul_left _ (hlt i hi).le)
      ⟨hs.choose, hs.choose_spec, Nat.mul_lt_mul_of_pos_left (hlt _ hs.choose_spec)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs.choose_spec))⟩

/-- Upper bound for generalized Zeckendorf sums supported below `m ≥ 1`:
`(∑ i, α i * U_i(a, -1)) < U_m(a, -1)`. -/
theorem genZeckendorfSum_lt_of_support_lt {a : ℕ+} {α : ℕ →₀ ℕ} {m : ℕ}
    (hm : 1 ≤ m) (hα : IsGenZeckendorf a α) (hsupp : ∀ i ∈ α.support, i < m) :
    genZeckendorfSum a α < genLucas a m := by
  induction m using Nat.strong_induction_on generalizing α with
  | ind m ih =>
    rcases (isGenZeckendorf_def a α).mp hα with ⟨h0, h1, hle, hpred⟩
    rcases lt_trichotomy m 2 with hm1 | rfl | hm3
    · have hα0 : α = 0 := by
        ext i; by_contra hne; have := hsupp i (Finsupp.mem_support_iff.mpr hne)
        exact hne (by rw [show i = 0 by omega]; exact h0)
      subst hα0; simpa using genLucas_pos a hm
    · rw [genZeckendorfSum_def, Finsupp.sum_of_support_subset α (s := range 2)
        (fun i hi ↦ mem_range.mpr (hsupp i hi)) _ (fun _ _ ↦ by simp)]
      simpa [sum_range_succ, h0] using h1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m from hm3)
      have hα' := isGenZeckendorf_erase hα (k + 2)
      have hsupp' : ∀ i ∈ (α.erase (k + 2)).support, i < k + 2 := fun i hi ↦ by
        rw [Finsupp.support_erase, mem_erase] at hi; have := hsupp i hi.2; omega
      have hk2_lt := ih (k + 2) (by omega) (by omega) hα' hsupp'
      have hsum_split := genZeckendorfSum_erase a α (k + 2); have hrec := genLucas_add_two a (k + 1)
      rcases lt_or_eq_of_le (hle (k + 2) (by omega)) with hlt | heq
      · have := genLucas_pos a (show 1 ≤ k + 1 by omega); nlinarith
      · have hk1_zero := hpred (k + 2) (by omega) heq
        have hk1_lt := ih (k + 1) (by omega) (by omega) hα' fun i hi ↦ by
          have hi2 := hsupp' i hi; by_contra hge
          rw [show i = k + 1 by omega, Finsupp.mem_support_iff, Finsupp.erase_ne (by omega)] at hi
          exact hi hk1_zero
        rw [← hsum_split, heq, hrec]; simp only [show k + 1 + 1 = k + 2 by omega]; omega
private lemma genZeckendorf_unique_aux (a : ℕ+) :
    ∀ m : ℕ, ∀ α β : ℕ →₀ ℕ, IsGenZeckendorf a α → IsGenZeckendorf a β →
      (∀ i ∈ α.support, i < m) → (∀ i ∈ β.support, i < m) →
      genZeckendorfSum a α = genZeckendorfSum a β → α = β := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α β hα hβ hsuppα hsuppβ hsum
    rcases le_or_gt m 1 with hm1 | hm2
    · ext i; rcases Nat.eq_zero_or_pos i with rfl | _
      · rw [((isGenZeckendorf_def a α).mp hα).1, ((isGenZeckendorf_def a β).mp hβ).1]
      · simp [Finsupp.notMem_support_iff.mp fun h ↦ absurd (hsuppα i h) (by omega),
          Finsupp.notMem_support_iff.mp fun h ↦ absurd (hsuppβ i h) (by omega)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
      have hsub : ∀ {γ : ℕ →₀ ℕ}, (∀ i ∈ γ.support, i < k + 2) →
          ∀ i ∈ (γ.erase (k + 1)).support, i < k + 1 := fun h i hi ↦ by
        rw [Finsupp.support_erase, mem_erase] at hi
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (h i hi.2)) hi.1
      have hsplit : ∀ {γ δ : ℕ →₀ ℕ}, IsGenZeckendorf a γ → (∀ i ∈ γ.support, i < k + 2) →
          genZeckendorfSum a γ = genZeckendorfSum a δ → ¬ γ (k + 1) < δ (k + 1) :=
        fun {γ δ} hγ hsg heq hlt ↦ by
          have := genZeckendorfSum_erase a γ (k + 1); have := genZeckendorfSum_erase a δ (k + 1)
          have := genZeckendorfSum_lt_of_support_lt (by omega)
            (isGenZeckendorf_erase hγ _) (hsub hsg)
          have := Nat.mul_le_mul_right (genLucas a (k + 1)) hlt; nlinarith
      have hk_eq : α (k + 1) = β (k + 1) := le_antisymm
        (not_lt.mp fun hlt ↦ hsplit hβ hsuppβ hsum.symm hlt)
        (not_lt.mp fun hlt ↦ hsplit hα hsuppα hsum hlt)
      have hsumα := genZeckendorfSum_erase a α (k + 1)
      have hsumβ := genZeckendorfSum_erase a β (k + 1)
      have herase := ih (k + 1) (by omega) (α.erase (k + 1)) (β.erase (k + 1))
        (isGenZeckendorf_erase hα _) (isGenZeckendorf_erase hβ _) (hsub hsuppα) (hsub hsuppβ)
        (by rw [hk_eq] at hsumα; omega)
      ext i; rcases eq_or_ne i (k + 1) with rfl | hik
      exacts [hk_eq, by simpa [Finsupp.erase_ne hik] using DFunLike.congr_fun herase i]
private lemma exists_genZeckendorf (a : ℕ+) (n : ℕ) :
    ∃ α : ℕ →₀ ℕ, IsGenZeckendorf a α ∧ genZeckendorfSum a α = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | _
    · exact ⟨0, isGenZeckendorf_zero a, genZeckendorfSum_zero a⟩
    · rcases lt_or_ge n (a : ℕ) with hna | han
      · exact ⟨Finsupp.single 1 n, isGenZeckendorf_single_one hna, by simp⟩
      · let S := (range (n + 3)).filter fun i ↦ 2 ≤ i ∧ genLucas a i ≤ n
        have h2mem : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl, by simpa⟩
        set i := S.max' ⟨2, h2mem⟩
        obtain ⟨hi_ge, hi_le_n⟩ : 2 ≤ i ∧ genLucas a i ≤ n :=
          (mem_filter.mp (max'_mem S ⟨2, h2mem⟩)).2
        have hn_lt_succ : n < genLucas a (i + 1) := by
          by_contra hle
          have h1 : n + 1 ≤ genLucas a (n + 1 + 2) := le_genLucas_add_two a (n + 1)
          have h2 : i + 1 < n + 3 := by
            by_contra hge; have := genLucas_mono a (show n + 1 + 2 ≤ i + 1 by omega); omega
          have hle' : i + 1 ≤ i := le_max' S (i + 1)
            (mem_filter.mpr ⟨mem_range.mpr h2, by omega, by omega⟩)
          dsimp only [i] at hle'; omega
        have hUi_pos := genLucas_pos a (show 1 ≤ i by omega)
        set q := n / genLucas a i; set r := n % genLucas a i
        have hdiv : q * genLucas a i + r = n := by
          simpa [q, r, mul_comm] using Nat.div_add_mod n (genLucas a i)
        have hUi1 : genLucas a (i + 1) = (a : ℕ) * genLucas a i + genLucas a (i - 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi_ge
          rw [hk, show k + 2 + 1 = k + 1 + 2 from rfl, genLucas_add_two]; simp
        have hq_le : q ≤ (a : ℕ) := by
          have := genLucas_mono a (show i - 1 ≤ i by omega); by_contra hgt
          have := Nat.mul_le_mul_right (genLucas a i) (show (a : ℕ) + 1 ≤ q by omega); nlinarith
        obtain ⟨β, hβ, hsumβ⟩ := ih r ((Nat.mod_lt n hUi_pos).trans_le hi_le_n)
        rcases (isGenZeckendorf_def a β).mp hβ with ⟨hβ0, hβ1, hβle, hβpred⟩
        have hβ_lt : ∀ j ∈ β.support, j < i := fun j hj ↦ by
          have hj0 : 1 ≤ j := Nat.pos_of_ne_zero fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hβ0)
          have := le_genZeckendorfSum a hj; have := Nat.le_mul_of_pos_left (genLucas a j)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
          have := lt_of_le_of_lt (by omega : genLucas a j ≤ r) (Nat.mod_lt n hUi_pos)
          by_contra hge; have := genLucas_mono a (not_lt.mp hge); omega
        have hβi : β i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ absurd (hβ_lt i h) (lt_irrefl i)
        have hβ_pred : q = (a : ℕ) → β (i - 1) = 0 := fun hqa ↦ by
          have hr_lt : r < genLucas a (i - 1) := by rw [hqa] at hdiv; omega
          by_contra hne; have := le_genZeckendorfSum a (Finsupp.mem_support_iff.mpr hne)
          have := Nat.le_mul_of_pos_left (genLucas a (i - 1)) (Nat.pos_of_ne_zero hne); omega
        refine ⟨β + Finsupp.single i q, (isGenZeckendorf_def a _).mpr ⟨by simp [hβ0,
          show i ≠ 0 by omega], by simp [Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ i), hβ1],
          fun j hj ↦ ?_, fun j hj heq ↦ ?_⟩,
          by rw [genZeckendorfSum_add, genZeckendorfSum_single, hsumβ, add_comm, hdiv]⟩
        · by_cases hji : j = i
          · subst hji; simpa [hβi] using hq_le
          · simp [Finsupp.single_eq_of_ne hji, hβle j hj]
        · by_cases hji : j = i
          · subst hji; rw [Finsupp.add_apply, hβi, zero_add, Finsupp.single_eq_same] at heq
            simp [Finsupp.single_eq_of_ne (by omega : i - 1 ≠ i), hβ_pred heq]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero] at heq
            by_cases hj1i : j - 1 = i
            · have := hβ_lt j (Finsupp.mem_support_iff.mpr (by rw [heq]; exact a.ne_zero)); omega
            · simp [Finsupp.single_eq_of_ne hj1i, hβpred j hj heq]

/-- **Generalized Zeckendorf's Theorem** (Lemma 1.4 repaired, `main.tex:95-102`): every
natural number `n` has a unique generalized Zeckendorf representation of order `a : ℕ+`. -/
theorem existsUnique_genZeckendorf (a : ℕ+) (n : ℕ) :
    ∃! α : ℕ →₀ ℕ, IsGenZeckendorf a α ∧ genZeckendorfSum a α = n := by
  obtain ⟨α, hα, hsumα⟩ := exists_genZeckendorf a n
  refine ⟨α, ⟨hα, hsumα⟩, fun β ⟨hβ, hsumβ⟩ ↦ ?_⟩
  set M := max (α.support.sup id) (β.support.sup id)
  exact genZeckendorf_unique_aux a (M + 1) β α hβ hα
    (fun i hi ↦ Nat.lt_succ_of_le ((le_sup (f := id) hi).trans (le_max_right _ _)))
    (fun i hi ↦ Nat.lt_succ_of_le ((le_sup (f := id) hi).trans (le_max_left _ _)))
    (hsumβ.trans hsumα.symm)

/-- Canonical generalized Zeckendorf coefficient sequence of `n` in base `U(a, -1)`. -/
noncomputable def genZeckendorfCoeff (a : ℕ+) (n : ℕ) : ℕ →₀ ℕ :=
  Classical.choose (existsUnique_genZeckendorf a n).exists
/-- Definitional unfolding of `genZeckendorfCoeff`. -/
lemma genZeckendorfCoeff_def (a : ℕ+) (n : ℕ) :
    genZeckendorfCoeff a n = Classical.choose (existsUnique_genZeckendorf a n).exists := by rfl
/-- `genZeckendorfCoeff a n` satisfies `IsGenZeckendorf a`. -/
theorem isGenZeckendorf_coeff (a : ℕ+) (n : ℕ) : IsGenZeckendorf a (genZeckendorfCoeff a n) :=
  (Classical.choose_spec (existsUnique_genZeckendorf a n).exists).1
/-- `genZeckendorfCoeff a n` sums to `n`. -/
@[simp] theorem genZeckendorfSum_coeff (a : ℕ+) (n : ℕ) :
    genZeckendorfSum a (genZeckendorfCoeff a n) = n :=
  (Classical.choose_spec (existsUnique_genZeckendorf a n).exists).2
/-- Uniqueness characterization: any valid representation `α` recovers `genZeckendorfCoeff`. -/
theorem genZeckendorfCoeff_eq_of_isGenZeckendorf {a : ℕ+} {α : ℕ →₀ ℕ}
    (hα : IsGenZeckendorf a α) : genZeckendorfCoeff a (genZeckendorfSum a α) = α :=
  (existsUnique_genZeckendorf a (genZeckendorfSum a α)).unique
    ⟨isGenZeckendorf_coeff a _, genZeckendorfSum_coeff a _⟩ ⟨hα, rfl⟩
/-- `genZeckendorfCoeff a 0 = 0`. -/
@[simp] theorem genZeckendorfCoeff_zero (a : ℕ+) : genZeckendorfCoeff a 0 = 0 := by
  simpa using genZeckendorfCoeff_eq_of_isGenZeckendorf (isGenZeckendorf_zero a)
private lemma not_mem_pred_of_pairwise {l : List ℕ} (hl : l.Pairwise fun a b ↦ b + 2 ≤ a)
    {i : ℕ} (hi : i ∈ l) (hp : i - 1 ∈ l) (hi2 : 2 ≤ i) : False := by
  induction hl with
  | nil => cases hi
  | @cons _ _ ha _ ih =>
    rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hp with h | hp'
    · omega
    · have := ha _ hp'; omega
    · have := ha _ hi'; omega
    · exact ih hi' hp'

/-- Specialization at `a = 1`: `genZeckendorfCoeff 1 n` is the indicator of `n.zeckendorf`. -/
theorem genZeckendorfCoeff_one_eq (n : ℕ) :
    genZeckendorfCoeff 1 n = ∑ i ∈ n.zeckendorf.toFinset, Finsupp.single i 1 := by
  let β : ℕ →₀ ℕ := ∑ i ∈ n.zeckendorf.toFinset, Finsupp.single i 1
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  have hβ_apply : ∀ i : ℕ, β i = if i ∈ n.zeckendorf then 1 else 0 := fun i ↦ by
    simp [β, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h01 : (0 : ℕ) ∉ n.zeckendorf ∧ (1 : ℕ) ∉ n.zeckendorf :=
    ⟨fun h ↦ by have := hrep.two_le_of_mem h; omega, fun h ↦ by have := hrep.two_le_of_mem h; omega⟩
  have hβ : IsGenZeckendorf 1 β := by
    refine (isGenZeckendorf_def 1 β).mpr
      ⟨by simp [hβ_apply, h01.1], by simp [hβ_apply, h01.2], fun i _ ↦ ?_, fun i hi heq ↦ ?_⟩
    · rw [hβ_apply]; split_ifs <;> decide
    · rw [hβ_apply] at heq ⊢; split_ifs at heq with hi_mem
      · simp [show i - 1 ∉ n.zeckendorf from fun hp ↦
          not_mem_pred_of_pairwise hrep.pairwise_add_two_le hi_mem hp hi]
      · simp at heq
  have hsum_single : ∀ s : Finset ℕ,
      genZeckendorfSum 1 (∑ i ∈ s, Finsupp.single i 1) = ∑ i ∈ s, Nat.fib i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp | insert x s hx ih => simp [sum_insert hx, ih, genLucas_one_eq_fib]
  have hsum : genZeckendorfSum 1 β = n := by
    dsimp [β]; rw [hsum_single, List.sum_toFinset _ hrep.nodup]; exact Nat.sum_zeckendorf_fib n
  simpa [hsum] using genZeckendorfCoeff_eq_of_isGenZeckendorf hβ
/-- Pointwise form of `genZeckendorfCoeff_one_eq`. -/
theorem genZeckendorfCoeff_one_apply (n i : ℕ) :
    genZeckendorfCoeff 1 n i = if i ∈ n.zeckendorf then 1 else 0 := by
  rw [genZeckendorfCoeff_one_eq, Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]

/-! ### Shift Correction `τ(n)` and Theorem 1.5 -/
private def tauMaxOnesSet (α : ℕ →₀ ℕ) : Finset ℕ :=
  (Icc 1 (α.support.sup id + 1)).filter fun r ↦ α r ≠ 1
private lemma tauMaxOnesSet_mem (α : ℕ →₀ ℕ) : α.support.sup id + 1 ∈ tauMaxOnesSet α := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
  rw [Finsupp.notMem_support_iff.mp fun h ↦ Nat.not_succ_le_self _ (le_sup (f := id) h)]; decide
private def tauMaxOnesIndex (α : ℕ →₀ ℕ) : ℕ :=
  (tauMaxOnesSet α).min' ⟨α.support.sup id + 1, tauMaxOnesSet_mem α⟩ - 1
private lemma tauMaxOnesIndex_spec {α : ℕ →₀ ℕ} (h1 : α 1 = 1) :
    1 ≤ tauMaxOnesIndex α ∧ (∀ r ∈ Icc 1 (tauMaxOnesIndex α), α r = 1) ∧
      α (tauMaxOnesIndex α + 1) ≠ 1 := by
  set j := (tauMaxOnesSet α).min' ⟨α.support.sup id + 1, tauMaxOnesSet_mem α⟩
  have hj_mem := min'_mem (tauMaxOnesSet α) ⟨α.support.sup id + 1, tauMaxOnesSet_mem α⟩
  obtain ⟨hj_ge1, hj_leB⟩ := mem_Icc.mp (mem_filter.mp hj_mem).1
  have hj_ne1 : α j ≠ 1 := (mem_filter.mp hj_mem).2
  have hj_ge2 : 2 ≤ j := by by_contra hj1; rw [show j = 1 by omega] at hj_ne1; exact hj_ne1 h1
  dsimp only [tauMaxOnesIndex]
  refine ⟨by omega, fun r hr ↦ ?_, by rwa [show j - 1 + 1 = j by omega]⟩
  rw [mem_Icc] at hr; by_contra hrne
  have : j ≤ r := min'_le (tauMaxOnesSet α) r (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.1, by omega⟩, hrne⟩)
  omega
private lemma tauMaxOnesIndex_eq {α : ℕ →₀ ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hrun : ∀ r ∈ Icc 1 i, α r = 1) (hnext : α (i + 1) ≠ 1) : tauMaxOnesIndex α = i := by
  obtain ⟨_, hrun', hnext'⟩ := tauMaxOnesIndex_spec (hrun 1 (mem_Icc.mpr ⟨le_rfl, hi⟩))
  refine le_antisymm (not_lt.mp fun hgt ↦ hnext (hrun' (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)))
    (not_lt.mp fun hlt ↦ hnext' (hrun _ (mem_Icc.mpr ⟨by omega, by omega⟩)))

/-- Shift correction `τ(α)` (`main.tex:104-108`): `0` if `α 1 = 0`, `1` if `1 < α 1`, `i % 2`
if `α` starts with `i ≥ 1` consecutive `1`s then `0`, and `(i + 1) % 2` if followed by `> 1`. -/
def tauShiftOfCoeff (α : ℕ →₀ ℕ) : ℕ :=
  if α 1 = 0 then 0 else if 1 < α 1 then 1
  else if α (tauMaxOnesIndex α + 1) = 0 then tauMaxOnesIndex α % 2
  else (tauMaxOnesIndex α + 1) % 2
/-- `tauShiftOfCoeff α ≤ 1` for all `α`. -/
theorem tauShiftOfCoeff_le_one (α : ℕ →₀ ℕ) : tauShiftOfCoeff α ≤ 1 := by
  rw [tauShiftOfCoeff]; split_ifs <;> omega
/-- Case 1 (`main.tex:104`): if `α 1 = 0`, then `τ(α) = 0`. -/
@[simp] theorem tauShiftOfCoeff_eq_of_zero {α : ℕ →₀ ℕ} (h1 : α 1 = 0) :
    tauShiftOfCoeff α = 0 := by simp [tauShiftOfCoeff, h1]
/-- Case 2 (`main.tex:105`): if `1 < α 1`, then `τ(α) = 1`. -/
@[simp] theorem tauShiftOfCoeff_eq_of_one_lt {α : ℕ →₀ ℕ} (h1 : 1 < α 1) :
    tauShiftOfCoeff α = 1 := by rw [tauShiftOfCoeff]; split_ifs <;> first | rfl | omega
/-- Case 3 (`main.tex:106`): if `1 = α 1 = ... = α i` (`1 ≤ i`) and `α (i + 1) = 0`, then
`τ(α) = i % 2`. -/
theorem tauShiftOfCoeff_eq_of_run_zero {α : ℕ →₀ ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hrun : ∀ r ∈ Icc 1 i, α r = 1) (hnext : α (i + 1) = 0) :
    tauShiftOfCoeff α = i % 2 := by
  have h1 := hrun 1 (mem_Icc.mpr ⟨le_rfl, hi⟩)
  rw [tauShiftOfCoeff, tauMaxOnesIndex_eq hi hrun (by omega)]; split_ifs <;> first | rfl | omega
/-- Case 4 (`main.tex:107`): if `1 = α 1 = ... = α i < α (i + 1)` (`1 ≤ i`), then
`τ(α) = (i + 1) % 2`. -/
theorem tauShiftOfCoeff_eq_of_run_one_lt {α : ℕ →₀ ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hrun : ∀ r ∈ Icc 1 i, α r = 1) (hnext : 1 < α (i + 1)) :
    tauShiftOfCoeff α = (i + 1) % 2 := by
  have h1 := hrun 1 (mem_Icc.mpr ⟨le_rfl, hi⟩)
  rw [tauShiftOfCoeff, tauMaxOnesIndex_eq hi hrun (by omega)]; split_ifs <;> first | rfl | omega
private lemma int_one_add_neg_one_pow_div_two (k : ℕ) :
    ((1 + (-1 : ℤ) ^ k) / 2 : ℤ) = (((k + 1) % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (-1 : ℤ) ^ (m + m) = 1 by rw [← two_mul, pow_mul]; norm_num]
    simp [show (m + m + 1) % 2 = 1 by omega]
  · rw [show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
    simp [show (2 * m + 1 + 1) % 2 = 0 by omega]
/-- Equivalence with `(1 + (-1) ^ (i + 1)) / 2` in Case 3 (`main.tex:106`). -/
theorem tauShiftOfCoeff_int_eq_of_run_zero {α : ℕ →₀ ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hrun : ∀ r ∈ Icc 1 i, α r = 1) (hnext : α (i + 1) = 0) :
    ((1 + (-1 : ℤ) ^ (i + 1)) / 2 : ℤ) = tauShiftOfCoeff α := by
  rw [tauShiftOfCoeff_eq_of_run_zero hi hrun hnext, int_one_add_neg_one_pow_div_two]; congr 1; omega
/-- Equivalence with `(1 + (-1) ^ i) / 2` in Case 4 (`main.tex:107`). -/
theorem tauShiftOfCoeff_int_eq_of_run_one_lt {α : ℕ →₀ ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hrun : ∀ r ∈ Icc 1 i, α r = 1) (hnext : 1 < α (i + 1)) :
    ((1 + (-1 : ℤ) ^ i) / 2 : ℤ) = tauShiftOfCoeff α := by
  rw [tauShiftOfCoeff_eq_of_run_one_lt hi hrun hnext, int_one_add_neg_one_pow_div_two]

/-- Shift relation for `τ` (`main.tex:123-126`): whenever `α 1 = 1`,
`τ(α) + τ(shiftCoeff α) = 1` (covering `α 2 = 0`, `α 2 = 1`, and `1 < α 2`). -/
theorem tauShiftOfCoeff_add_shift {α : ℕ →₀ ℕ} (h1 : α 1 = 1) :
    tauShiftOfCoeff α + tauShiftOfCoeff (shiftCoeff α) = 1 := by
  obtain ⟨hi, hrun, hnext⟩ := tauMaxOnesIndex_spec h1; set i := tauMaxOnesIndex α
  rcases eq_or_lt_of_le hi with hi1 | _
  · rw [← hi1] at hrun hnext
    have hnext' : α 2 ≠ 1 := by simpa [show 1 + 1 = 2 by omega] using hnext
    rcases (by omega : α 2 = 0 ∨ 1 < α 2) with h2 | h2
    · rw [tauShiftOfCoeff_eq_of_run_zero le_rfl hrun h2, tauShiftOfCoeff_eq_of_zero (by simp [h2])]
    · rw [tauShiftOfCoeff_eq_of_run_one_lt le_rfl hrun h2,
        tauShiftOfCoeff_eq_of_one_lt (by simp [h2])]
  · have hrun' : ∀ r ∈ Icc 1 (i - 1), shiftCoeff α r = 1 := fun r hr ↦ by
      rw [mem_Icc] at hr
      simp [show r ≠ 0 by omega, hrun (r + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)]
    have hnext_eq : shiftCoeff α ((i - 1) + 1) = α (i + 1) := by
      simp [show i - 1 + 1 + 1 = i + 1 by omega]
    rcases (by omega : α (i + 1) = 0 ∨ 1 < α (i + 1)) with h | h
    · rw [tauShiftOfCoeff_eq_of_run_zero hi hrun h,
        tauShiftOfCoeff_eq_of_run_zero (by omega) hrun' (hnext_eq.trans h)]; omega
    · rw [tauShiftOfCoeff_eq_of_run_one_lt hi hrun h,
        tauShiftOfCoeff_eq_of_run_one_lt (by omega) hrun' (hnext_eq.symm ▸ h)]; omega

/-- The shift correction `τ(n) : ℕ` (`main.tex:103-108`) of `n` in base `U(a, -1)`. -/
noncomputable def tauShift (a : ℕ+) (n : ℕ) : ℕ := tauShiftOfCoeff (genZeckendorfCoeff a n)
/-- Definitional unfolding of `tauShift`. -/
lemma tauShift_def (a : ℕ+) (n : ℕ) :
    tauShift a n = tauShiftOfCoeff (genZeckendorfCoeff a n) := by rfl
/-- `tauShift a n ≤ 1` for all `a, n`. -/
theorem tauShift_le_one (a : ℕ+) (n : ℕ) : tauShift a n ≤ 1 := tauShiftOfCoeff_le_one _
/-- For `a = 1`, `τ(n) = 0` for all `n`. -/
@[simp] theorem tauShift_eq_zero_of_one (n : ℕ) : tauShift 1 n = 0 := by
  have h1 : (genZeckendorfCoeff 1 n) 1 < ((1 : ℕ+) : ℕ) :=
    ((isGenZeckendorf_def 1 _).mp (isGenZeckendorf_coeff 1 n)).2.1
  simp only [PNat.one_coe] at h1; exact tauShiftOfCoeff_eq_of_zero (by omega)
private lemma tauShift_lt (a : ℕ+) (n : ℕ) : tauShift a n < (a : ℕ) := by
  rcases eq_or_lt_of_le (show 1 ≤ (a : ℕ) from a.pos) with ha1 | ha2
  exacts [by have ha : a = 1 := Subtype.ext ha1.symm; subst ha; simp,
    lt_of_le_of_lt (tauShift_le_one a n) ha2]
private lemma jacoSeq_le_add_one (a : ℕ+) {n : ℕ} (hn1 : 1 ≤ n) (hna : n ≤ (a : ℕ) + 1) :
    jacoSeq a n = 1 := by
  rcases eq_or_lt_of_le hn1 with rfl | _
  · simp
  · have h := jacoSeq_mul_add_jacoSeq_sub a 1 (show (a : ℕ) + 1 - n < (a : ℕ) by omega)
    simp only [PNat.one_coe, mul_one, jacoSeq_one] at h
    rwa [show (a : ℕ) + 1 - ((a : ℕ) + 1 - n) = n by omega] at h
private lemma jacoSeq_eq_of_add_eq (a : ℕ+) {n m : ℕ} (hm : 1 ≤ m) (hn2 : 2 ≤ n)
    (heq : (a : ℕ) * m + jacoSeq a m = n - 1) : jacoSeq a n = m + 1 := by
  have h1 : jacoSeq a (n - 1) = m := by
    simpa [heq] using jacoSeq_mul_add_jacoSeq_sub a ⟨m, hm⟩ (b := 0) a.pos
  have hstep := jacoSeq_succ_eq_or_add_one a (n - 1)
  rw [Nat.sub_add_cancel (by omega), h1] at hstep
  have := (mul_add_jacoSeq_strictMono a).lt_iff_lt.mp
    (lt_of_lt_of_le (show (a : ℕ) * m + jacoSeq a m < n by omega) (le_mul_jacoSeq_add hn2)); omega
private lemma jacoSeq_base_le_a (a : ℕ+) {n : ℕ} (hn1 : 1 ≤ n) (hna : n ≤ (a : ℕ)) :
    jacoSeq a n = genZeckendorfSum a (shiftCoeff (genZeckendorfCoeff a n)) + tauShift a n := by
  have hj1 := jacoSeq_le_add_one a hn1 (by omega)
  rcases lt_or_eq_of_le hna with hlt | rfl
  · have hc : genZeckendorfCoeff a n = Finsupp.single 1 n := by
      simpa using genZeckendorfCoeff_eq_of_isGenZeckendorf (isGenZeckendorf_single_one hlt)
    have hsh : shiftCoeff (genZeckendorfCoeff a n) = 0 := by
      ext i; rcases eq_or_ne i 0 with rfl | hi0 <;> [simp; simp [hc, hi0]]
    rcases (by omega : n = 1 ∨ 1 < n) with rfl | hngt
    · simp [hj1, hsh, show tauShift a 1 = 1 from tauShiftOfCoeff_eq_of_run_zero le_rfl
        (fun r hr ↦ by rw [mem_Icc] at hr; simp [hc, show r = 1 by omega]) (by simp [hc])]
    · simp [hj1, hsh, show tauShift a n = 1 from tauShiftOfCoeff_eq_of_one_lt (by simp [hc, hngt])]
  · have hc : genZeckendorfCoeff a (a : ℕ) = Finsupp.single 2 1 := by
      have h2 : IsGenZeckendorf a (Finsupp.single 2 1) := by
        refine (isGenZeckendorf_def a _).mpr
          ⟨by simp, by simp [a.pos], fun i _ ↦ ?_, fun i _ heq ↦ ?_⟩
        · by_cases hi2 : i = 2 <;> simp [hi2, show 1 ≤ (a : ℕ) from a.pos]
        · by_cases hi2 : i = 2
          · simp [hi2]
          · simp [Finsupp.single_eq_of_ne' (Ne.symm hi2)] at heq; exact absurd heq.symm a.ne_zero
      simpa using genZeckendorfCoeff_eq_of_isGenZeckendorf h2
    rw [hj1, genZeckendorfSum_shift, hc, Finsupp.sum_single_index (by simp),
      show tauShift a (a : ℕ) = 0 from tauShiftOfCoeff_eq_of_zero (by simp [hc])]; simp
private lemma sum_range_even_block (a : ℕ+) {α : ℕ →₀ ℕ} (j : ℕ) (h0 : α 0 = 0)
    (heven : ∀ t ∈ Icc 1 j, α (2 * t) = (a : ℕ) ∧ α (2 * t - 1) = 0) :
    (∑ i ∈ range (2 * j + 1), α i * genLucas a i = genLucas a (2 * j + 1) - 1) ∧
      (∑ i ∈ range (2 * j + 1), α i * genLucas a (i - 1) = genLucas a (2 * j)) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have hj := ih fun t ht ↦ heven t (mem_Icc.mpr
      ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans (Nat.le_succ j)⟩)
    obtain ⟨hev, hodd⟩ : α (2 * j + 2) = (a : ℕ) ∧ α (2 * j + 1) = 0 :=
      heven (j + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 from rfl,
      sum_range_succ, hj.1, hj.2, hodd, hev, zero_mul, add_zero]
    have hpos := genLucas_pos a (show 1 ≤ 2 * j + 1 by omega); refine ⟨?_, ?_⟩
    · nth_rw 2 [genLucas_add_two]; rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]; omega
    · rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 from rfl,
        genLucas_add_two]; ring
private lemma sum_cut_coeff (α γ : ℕ →₀ ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hγ : ∀ i, γ i = if i ≤ 2 * j then 0 else if i = 2 * j + 1 then α (2 * j + 1) + 1 else α i) :
    (γ.sum fun i c ↦ c * f i) + (∑ i ∈ range (2 * j + 1), α i * f i) =
      (α.sum fun i c ↦ c * f i) + f (2 * j + 1) := by
  set M := max (α.support.sup id) (γ.support.sup id) + 1
  have hsub : ∀ δ : ℕ →₀ ℕ, δ.support.sup id ≤ M →
      (δ.sum fun i c ↦ c * f i) = ∑ i ∈ range ((2 * j + 1) + (M + 1)), δ i * f i :=
    fun δ hδ ↦ Finsupp.sum_of_support_subset δ (fun i hi ↦ mem_range.mpr
      (lt_of_le_of_lt ((le_sup (f := id) hi).trans hδ) (by omega))) _ (fun _ _ ↦ by simp)
  rw [hsub γ (le_trans (le_max_right _ _) (Nat.le_succ _)),
    hsub α (le_trans (le_max_left _ _) (Nat.le_succ _)),
    sum_range_add _ (2 * j + 1) (M + 1), sum_range_add _ (2 * j + 1) (M + 1),
    sum_eq_zero fun i hi ↦ by rw [mem_range] at hi; simp [hγ i, show i ≤ 2 * j by omega],
    zero_add, sum_range_succ' _ M, sum_range_succ' _ M]
  have hmid : ∑ i ∈ range M, γ (2 * j + 1 + (i + 1)) * f (2 * j + 1 + (i + 1)) =
      ∑ i ∈ range M, α (2 * j + 1 + (i + 1)) * f (2 * j + 1 + (i + 1)) :=
    sum_congr rfl fun i _ ↦ by simp [hγ, show ¬ 2 * j + 1 + (i + 1) ≤ 2 * j by omega]
  rw [hmid]; simp only [add_zero, hγ, show ¬ 2 * j + 1 ≤ 2 * j by omega, ↓reduceIte]; ring

/-- **Theorem 1.5** (`main.tex:111-113`): for `a : ℕ+` and `n ≥ 1`,
`c_{a, n} = ∑ i, α_i * U_{i - 1}(a, -1) + τ(n)` where `α = genZeckendorfCoeff a n`. -/
theorem jacoSeq_eq_genZeckendorf_shift (a : ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    jacoSeq a n =
      ((genZeckendorfCoeff a n).sum fun i c ↦ c * genLucas a (i - 1)) + tauShift a n := by
  rw [← genZeckendorfSum_shift]; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n (a : ℕ) with hna | han
    · exact jacoSeq_base_le_a a hn hna
    · set α := genZeckendorfCoeff a n
      have hα := isGenZeckendorf_coeff a n; have hsumα := genZeckendorfSum_coeff a n
      rcases (isGenZeckendorf_def a α).mp hα with ⟨hα0, _, hαle, hαpred⟩
      have hn_eq := genZeckendorfSum_eq_mul_shift_add a α; rw [hsumα] at hn_eq
      rcases eq_or_lt_of_le (Nat.zero_le (α 1)) with hα1_zero | hα1_pos
      · have hα1 : α 1 = 0 := hα1_zero.symm
        rcases lt_or_eq_of_le (hαle 2 le_rfl) with hα2_lt | hα2_eq
        · set k := genZeckendorfSum a (shiftCoeff α)
          have h2 : (a : ℕ) = 1 → (genZeckendorfCoeff a n) 2 = 0 := fun ha1 ↦ by
            have := hα2_lt; dsimp only [α] at this; omega
          obtain ⟨hk_pos, hk_lt⟩ := genZeckendorfSum_shift_pos_and_lt hα hsumα (by omega) hα1 h2
          have hsh : genZeckendorfCoeff a k = shiftCoeff α :=
            genZeckendorfCoeff_eq_of_isGenZeckendorf (isGenZeckendorf_shiftCoeff hα hα2_lt)
          have ihk := ih k hk_lt hk_pos; rw [hsh] at ihk
          change n = (a : ℕ) * k + genZeckendorfSum a (shiftCoeff (shiftCoeff α)) + α 1 at hn_eq
          rw [hα1, add_zero] at hn_eq
          have hsub : (a : ℕ) * k + jacoSeq a k - tauShift a k = n := by
            have := one_le_jacoSeq hk_pos (a := a); have := tauShift_le_one a k; omega
          have hL13 := jacoSeq_mul_add_jacoSeq_sub a ⟨k, hk_pos⟩ (tauShift_lt a k)
          dsimp only [PNat.mk_coe] at hL13; rw [hsub] at hL13
          rw [show tauShift a n = 0 from tauShiftOfCoeff_eq_of_zero hα1, add_zero, hL13]
        · rcases eq_or_lt_of_le (show 1 ≤ (a : ℕ) from a.pos) with ha1 | ha2
          · have ha : a = 1 := Subtype.ext ha1.symm; subst ha
            set β := α.erase 2; have hβ : IsGenZeckendorf 1 β := isGenZeckendorf_erase hα 2
            have hsumβ : genZeckendorfSum 1 β = n - 1 := by
              have hsp : α 2 * genLucas 1 2 + genZeckendorfSum 1 β = genZeckendorfSum 1 α :=
                genZeckendorfSum_erase 1 α 2
              rw [hα2_eq, genLucas_two, PNat.one_coe, one_mul, hsumα] at hsp; omega
            have hβ1 : β 1 = 0 := by simp [β, hα1]
            have hβ_eq := genZeckendorfSum_eq_mul_shift_add 1 β
            set k := genZeckendorfSum 1 (shiftCoeff β)
            obtain ⟨hk_pos, hk_lt⟩ :=
              genZeckendorfSum_shift_pos_and_lt hβ hsumβ (by omega) hβ1 (fun _ ↦ by simp [β])
            have hsh : genZeckendorfCoeff 1 k = shiftCoeff β :=
              genZeckendorfCoeff_eq_of_isGenZeckendorf (isGenZeckendorf_shiftCoeff hβ (by simp [β]))
            have ihk := ih k (by omega) hk_pos; rw [hsh, tauShift_eq_zero_of_one, add_zero] at ihk
            rw [hsumβ, hβ1, add_zero, ← ihk] at hβ_eq
            have hsp : α 2 * genLucas 1 1 + genZeckendorfSum 1 (shiftCoeff β) =
                genZeckendorfSum 1 (shiftCoeff α) := by
              rw [genZeckendorfSum_shift, genZeckendorfSum_shift]
              simpa using
                Finsupp.add_sum_erase' α 2 (fun i c ↦ c * genLucas 1 (i - 1)) fun _ ↦ zero_mul _
            rw [hα2_eq] at hsp; simp at hsp
            rw [jacoSeq_eq_of_add_eq 1 hk_pos (by omega : 2 ≤ n) hβ_eq.symm,
              tauShift_eq_zero_of_one, add_zero]; omega
          · set B := α.support.sup id + 1; let T := (Icc 1 B).filter fun t ↦ α (2 * t) ≠ (a : ℕ)
            have hBmem : B ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, by
              rw [Finsupp.notMem_support_iff.mp fun h ↦ by
                have := le_sup (f := id) h; dsimp at this; omega]; exact a.ne_zero.symm⟩
            set t₀ := T.min' ⟨B, hBmem⟩; have ht₀_mem := min'_mem T ⟨B, hBmem⟩
            obtain ⟨ht₀_ge1, ht₀_leB⟩ := mem_Icc.mp (mem_filter.mp ht₀_mem).1
            have ht₀_ne : α (2 * t₀) ≠ (a : ℕ) := (mem_filter.mp ht₀_mem).2
            have ht₀_ge2 : 2 ≤ t₀ := by
              by_contra ht1; rw [show t₀ = 1 by omega, mul_one] at ht₀_ne; exact ht₀_ne hα2_eq
            set j := t₀ - 1
            have hrun2 : ∀ t ∈ Icc 1 j, α (2 * t) = (a : ℕ) ∧ α (2 * t - 1) = 0 := fun t ht ↦ by
              rw [mem_Icc] at ht; have hev : α (2 * t) = (a : ℕ) := by
                by_contra hne
                have := min'_le T t (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.1, by omega⟩, hne⟩); omega
              exact ⟨hev, hαpred (2 * t) (by omega) hev⟩
            have hnext_odd : α (2 * j + 1) < (a : ℕ) := by
              have := hαle (2 * j + 1) (by omega); by_contra hge
              have h0 := hαpred (2 * j + 1) (by omega) (by omega)
              have := (hrun2 j (mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
              rw [show 2 * j + 1 - 1 = 2 * j by omega] at h0; omega
            let γ := Finsupp.single (2 * j + 1) (α (2 * j + 1) + 1) + α.filter fun i ↦ 2 * j + 2 ≤ i
            have hγ_apply : ∀ i : ℕ, γ i = if i ≤ 2 * j then 0
                else if i = 2 * j + 1 then α (2 * j + 1) + 1 else α i := fun i ↦ by
              simp only [γ, Finsupp.add_apply, Finsupp.single_apply, Finsupp.filter_apply]
              split_ifs <;> first | rfl | omega
            have hγ : IsGenZeckendorf a γ := by
              refine (isGenZeckendorf_def a γ).mpr ⟨by simp [hγ_apply],
                by simp [hγ_apply, show 1 ≤ 2 * j by omega, a.pos],
                fun i hi ↦ ?_, fun i hi heq ↦ ?_⟩
              · rw [hγ_apply]; split_ifs <;> [exact Nat.zero_le _; omega; exact hαle i hi]
              · rw [hγ_apply] at heq ⊢; split_ifs at heq with _ h2
                · exact absurd heq.symm a.ne_zero
                · rw [h2]; simp
                · rcases eq_or_lt_of_le (show 2 * j + 2 ≤ i by omega) with h_eq | _
                  · rw [← h_eq, show 2 * j + 2 = 2 * t₀ by omega] at heq; exact absurd heq ht₀_ne
                  · simp only [show ¬ i - 1 ≤ 2 * j by omega, show i - 1 ≠ 2 * j + 1 by omega,
                      ↓reduceIte]; exact hαpred i hi heq
            have hblk := sum_range_even_block a j hα0 hrun2
            have hcut1 := sum_cut_coeff α γ j (genLucas a) hγ_apply
            have hcut2 := sum_cut_coeff α γ j (fun i ↦ genLucas a (i - 1)) hγ_apply
            rw [← genZeckendorfSum_def, ← genZeckendorfSum_def, hsumα, hblk.1] at hcut1
            rw [← genZeckendorfSum_shift, ← genZeckendorfSum_shift, hblk.2,
              show 2 * j + 1 - 1 = 2 * j by omega] at hcut2
            have hpos_odd := genLucas_pos a (show 1 ≤ 2 * j + 1 by omega)
            set k := genZeckendorfSum a (shiftCoeff α)
            obtain ⟨hk_pos, hk_lt⟩ :=
              genZeckendorfSum_shift_pos_and_lt hα hsumα hn hα1 (fun h ↦ by omega)
            have hsh : genZeckendorfCoeff a k = shiftCoeff γ := by
              have hγ2 : γ 2 < (a : ℕ) := by simp [hγ_apply, show 2 ≤ 2 * j by omega, a.pos]
              simpa [show genZeckendorfSum a (shiftCoeff γ) = k by omega] using
                genZeckendorfCoeff_eq_of_isGenZeckendorf (isGenZeckendorf_shiftCoeff hγ hγ2)
            have ihk := ih k hk_lt hk_pos
            rw [tauShift_def, hsh, tauShiftOfCoeff_eq_of_zero
              (by simp [hγ_apply, show 2 ≤ 2 * j by omega]), add_zero] at ihk
            have hγ_eq := genZeckendorfSum_eq_mul_shift_add a γ
            rw [show genZeckendorfSum a γ = n + 1 by omega,
              show γ 1 = 0 by simp [hγ_apply, show 1 ≤ 2 * j by omega], add_zero,
              show genZeckendorfSum a (shiftCoeff γ) = k by omega, ← ihk] at hγ_eq
            have hL13 := jacoSeq_mul_add_jacoSeq_sub a ⟨k, hk_pos⟩ ha2
            dsimp only [PNat.mk_coe] at hL13
            rw [show (a : ℕ) * k + jacoSeq a k - 1 = n by omega] at hL13
            rw [hL13, show tauShift a n = 0 from tauShiftOfCoeff_eq_of_zero hα1, add_zero]
      · have hα2_lt : α 2 < (a : ℕ) := by
          have := hαle 2 le_rfl; by_contra hge
          exact absurd (hαpred 2 le_rfl (by omega)) hα1_pos.ne'
        have ha2 : 2 ≤ (a : ℕ) := by omega
        set m := genZeckendorfSum a (shiftCoeff α)
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
          have hsh0 := (genZeckendorfSum_eq_zero_iff (by simp)).mp hm0
          rw [hm0, hsh0, shiftCoeff_zero_coeff, genZeckendorfSum_zero] at hn_eq; omega
        have hm_lt : m < n := by nlinarith
        have hsh : genZeckendorfCoeff a m = shiftCoeff α :=
          genZeckendorfCoeff_eq_of_isGenZeckendorf (isGenZeckendorf_shiftCoeff hα hα2_lt)
        have ihm := ih m hm_lt hm_pos; rw [hsh] at ihm
        have ham_eq : (a : ℕ) * m + jacoSeq a m = n - α 1 + tauShift a m := by omega
        rcases (by omega : 1 < α 1 ∨ α 1 = 1) with hα1_gt | hα1_eq
        · have hle_mul : n ≤ (a : ℕ) * (m + 1) + jacoSeq a (m + 1) := by
            have := jacoSeq_mono a (Nat.le_succ m); have := tauShift_le_one a m; nlinarith
          have hj_le := jacoSeq_le_of_le_mul_add (by omega : 2 ≤ n) (by nlinarith) hle_mul
          have hj_gt : m < jacoSeq a n := by
            have := tauShift_le_one a m; exact (mul_add_jacoSeq_strictMono a).lt_iff_lt.mp
              (lt_of_lt_of_le (by omega) (le_mul_jacoSeq_add (by omega : 2 ≤ n)))
          rw [show jacoSeq a n = m + 1 by omega, tauShift_def, tauShiftOfCoeff_eq_of_one_lt hα1_gt]
        · have hsum_tau : tauShift a n + tauShift a m = 1 := by
            rw [tauShift_def, tauShift_def, hsh]; exact tauShiftOfCoeff_add_shift hα1_eq
          have htau_le := tauShift_le_one a m
          rcases (by omega : tauShift a m = 0 ∨ tauShift a m = 1) with htm0 | htm1
          · rw [jacoSeq_eq_of_add_eq a hm_pos (by omega) (by omega), show tauShift a n = 1 by omega]
          · have ham' : (a : ℕ) * m + jacoSeq a m = n := by omega
            have hL13 := jacoSeq_mul_add_jacoSeq_sub a ⟨m, hm_pos⟩ (b := 0) a.pos
            simp only [PNat.mk_coe, Nat.sub_zero, ham'] at hL13
            rw [hL13, show tauShift a n = 0 by omega, add_zero]

/-- Quantified form of Theorem 1.5 (`main.tex:111-113`) for any valid generalized Zeckendorf
representation `α` of `n ≥ 1`. -/
theorem jacoSeq_eq_sum_add_tauShift {a : ℕ+} {n : ℕ} (hn : 1 ≤ n)
    {α : ℕ →₀ ℕ} (hα : IsGenZeckendorf a α) (hsum : genZeckendorfSum a α = n) :
    jacoSeq a n = (α.sum fun i c ↦ c * genLucas a (i - 1)) + tauShiftOfCoeff α := by
  have hcoeff : genZeckendorfCoeff a n = α := by
    simpa [hsum] using genZeckendorfCoeff_eq_of_isGenZeckendorf hα
  have h := jacoSeq_eq_genZeckendorf_shift a hn; rwa [tauShift_def, hcoeff] at h

end Papers.arxiv_1404_1714
