module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, Jonathan I. Hall, Hung-ping
   Tsao, "Combinatorial Interpretation of General Eulerian Numbers", arXiv:1406.7317 (v1),
   https://arxiv.org/abs/1406.7317v1, DOI: https://doi.org/10.1155/2014/870596. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Derangements.MajorIndex

import PaperLib.Combinatorics.Derangements.DerangementPolynomial
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for General Eulerian Numbers

This module formalizes the foundational permutation statistics, traditional Eulerian number
identities, $q$-Eulerian coefficients, and general Eulerian numbers over arithmetic progressions
from Section 1 and the opening of Section 2 of *Combinatorial Interpretation of General Eulerian
Numbers* (`arXiv:1406.7317v1`).

All declarations reuse the canonical symmetric-group carriers `Equiv.Perm (Fin n)`,
`Equiv.Perm.weakExcedanceCount`, `Equiv.Perm.ascentCount`, `Equiv.Perm.majorIndex`, and
`Nat.eulerianNumber`.

## Main declarations

* `isAscentAt_and_isWeakExcedanceAt_iff`: characterization of ascents and weak excedances in
  `Equiv.Perm (Fin n)` (Definition 1.1).
* `weakExcFinset`: the finset $W_{n,k}$ of permutations of `Fin n` with `k` weak excedances, with
  recurrence `card_weakExcFinset_rec` and alternating sum formula `cast_card_weakExcFinset_eq_sum`.
* `qEulerianCoeff`: the joint major-index and ascent-count coefficient $a(n, k, i)$.
* `qEulerian`: Carlitz's $q$-Eulerian polynomial $A_{n,k}(q)$ over any commutative semiring `R`,
  with shifted expansion `qEulerian_eq_sum_qEulerianCoeff`, specialization `qEulerian_one`, and
  literal upper-bound counterexample `qEulerian_literal_counterexample`.
* `generalEulerian`: the general Eulerian number $A_{n,k}(a, d)$ over any commutative ring `R`.
* `eulerianCoeff`: the integer coefficient $c_{n,k}(j)$ in the expansion
  `generalEulerian_eq_sum_eulerianCoeff` of $A_{n,k}(a, d)$ in powers of $d - a$ and $a$.
* `posOfMax`: the $1$-indexed position $Q_n(\pi)$ of the maximum element in $\pi$.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Definition 1.1 (`main.tex:45-47`): `isAscentAt_and_isWeakExcedanceAt_iff`,
    `Equiv.Perm.IsAscentAt`, `Equiv.Perm.IsWeakExcedanceAt`.
  - Eq. (1) and Eq. (2) (`main.tex:50-61`): `card_weakExcFinset_one`, `card_weakExcFinset_of_gt`,
    `card_weakExcFinset_rec`, `cast_card_weakExcFinset_eq_sum`.
  - Definition 1.2 (`main.tex:62-70`): `Equiv.Perm.majorIndex`, `qEulerianCoeff`.
  - Eq. (3) (`main.tex:72-76`): `qEulerian`, `qEulerian_one`, `qEulerian_eq_sum_qEulerianCoeff`,
    `qEulerian_literal_counterexample`.
  - Eq. (5) (`main.tex:84-90`): `generalEulerian`.
  - Definition 2.1 (`main.tex:98-100`): `weakExcFinset`, `posOfMax`.
  - Eq. (6) and Eq. (7) (`main.tex:131-164`): `eulerianCoeff`,
    `generalEulerian_eq_sum_eulerianCoeff`.

## Formalization notes

- Eq. (3) (`main.tex:72-76`) prints an unbound symbol `m` in the prefactor exponent, omits the
  $\frac{k(k-1)}{2}$ shift in $a(n, n-k, \cdot)$, and gives the upper summation limit as
  $k(n - k - 1)$ instead of $(k - 1)(n - k)$; see `qEulerian_literal_counterexample` and
  `qEulerian_eq_sum_qEulerianCoeff`.
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv.Perm

/-! ### Weak excedance sets and traditional Eulerian numbers -/

/-- Definition 1.1 (`main.tex:45-47`): characterization of ascents (`Equiv.Perm.IsAscentAt`,
$p_i < p_{i+1}$) and weak excedances (`Equiv.Perm.IsWeakExcedanceAt`, $p_i \ge i$) for
permutations $\pi \in \Omega_n$ (`Equiv.Perm (Fin n)`). -/
theorem isAscentAt_and_isWeakExcedanceAt_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π.IsAscentAt i ↔ ∃ h : i.val + 1 < n, π i < π ⟨i.val + 1, h⟩) ∧
      (π.IsWeakExcedanceAt i ↔ i ≤ π i) :=
  ⟨Equiv.Perm.isAscentAt_iff π i, Equiv.Perm.isWeakExcedanceAt_iff π i⟩

/-- Definition 2.1 (`main.tex:98-100`): the finset $W_{n,k}$ of permutations in `Equiv.Perm (Fin n)`
with exactly `k` weak excedances. -/
@[expose] def weakExcFinset (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.weakExcedanceCount = k

/-- Definitional expansion of `weakExcFinset`. -/
theorem weakExcFinset_def (n k : ℕ) :
    weakExcFinset n k =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.weakExcedanceCount = k := rfl

/-- Auxiliary lemma for Definition 2.1 (`weakExcFinset`, `main.tex:98-100`): membership in
`weakExcFinset n k` holds iff `π.weakExcedanceCount = k`. -/
@[simp, grind =]
theorem mem_weakExcFinset_iff {n k : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ weakExcFinset n k ↔ π.weakExcedanceCount = k := by
  simp [weakExcFinset_def]

/-- Auxiliary bound for Definition 2.1 (`weakExcFinset`, `main.tex:98-100`): every permutation on
`Fin n` with `1 ≤ n` has at least `1` and at most `n` weak excedances. -/
theorem one_le_weakExcedanceCount_and_le {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    1 ≤ π.weakExcedanceCount ∧ π.weakExcedanceCount ≤ n := by
  have hsum := excedanceCount_add_fixedPointCount_add_deficiencyCount π
  have hw := weakExcedanceCount_eq_excedanceCount_add_fixedPointCount π
  have hinv := excedanceCount_inv π
  have hle := excedanceCount_le_pred π⁻¹
  omega

/-- Auxiliary lemma for Definition 2.1 (`weakExcFinset`, `main.tex:98-100`): for `1 ≤ n`, no
permutation has `0` weak excedances, so `(weakExcFinset n 0).card = 0`. -/
@[simp, grind =]
theorem card_weakExcFinset_zero_right {n : ℕ} (hn : 1 ≤ n) : (weakExcFinset n 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  have hpos := (one_le_weakExcedanceCount_and_le hn π).1
  rw [mem_weakExcFinset_iff] at hπ
  omega

/-- For `1 ≤ n` and `n < k`, `(weakExcFinset n k).card = 0`. -/
theorem card_weakExcFinset_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    (weakExcFinset n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  have hle := (one_le_weakExcedanceCount_and_le hn π).2
  rw [mem_weakExcFinset_iff] at hπ
  omega

/-- For `1 ≤ n` and `1 ≤ k`, `|W_{n,k}| = Nat.eulerianNumber n (k - 1)`. -/
theorem card_weakExcFinset_eq_eulerianNumber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (weakExcFinset n k).card = n.eulerianNumber (k - 1) := by
  by_cases hkn : k ≤ n
  · have hbij : (weakExcFinset n k).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ τ.excedanceCount = n - k).card := by
      refine Finset.card_bij (fun π _ ↦ π⁻¹) ?_ ?_ ?_
      · intro π hπ
        rw [mem_weakExcFinset_iff] at hπ
        have hsum := excedanceCount_add_fixedPointCount_add_deficiencyCount π
        have hw := weakExcedanceCount_eq_excedanceCount_add_fixedPointCount π
        have hinv := excedanceCount_inv π
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro π₁ _ π₂ _ h
        exact inv_injective h
      · intro τ hτ
        refine ⟨τ⁻¹, ?_, inv_inv τ⟩
        rw [mem_weakExcFinset_iff]
        have hsum := excedanceCount_add_fixedPointCount_add_deficiencyCount τ⁻¹
        have hw := weakExcedanceCount_eq_excedanceCount_add_fixedPointCount τ⁻¹
        have hinv := excedanceCount_inv τ⁻¹
        rw [inv_inv] at hinv
        have hτe : τ.excedanceCount = n - k := (Finset.mem_filter.mp hτ).2
        omega
    rw [hbij, card_filter_excedanceCount_eq_eulerianNumber]
    have hsub := Nat.eulerianNumber_sub hn (by omega : k - 1 < n)
    have heq : n - 1 - (k - 1) = n - k := by omega
    rw [heq] at hsub
    exact hsub
  · have hgt : n < k := by omega
    rw [card_weakExcFinset_of_gt hn hgt, Nat.eulerianNumber_eq_zero_of_le hn (by omega)]

/-- Base evaluation `|W_{n,1}| = 1` for `1 ≤ n`. -/
@[simp, grind =]
theorem card_weakExcFinset_one {n : ℕ} (hn : 1 ≤ n) : (weakExcFinset n 1).card = 1 := by
  rw [card_weakExcFinset_eq_eulerianNumber hn le_rfl, Nat.sub_self, Nat.eulerianNumber_zero_right]

/-- Eq. (1) (`main.tex:50-52`): two-term recurrence for the traditional Eulerian numbers `|W_{n,k}|`
when `1 ≤ n` and `1 ≤ k ≤ n`. -/
theorem card_weakExcFinset_rec {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (weakExcFinset n k).card =
      k * (weakExcFinset (n - 1) k).card + (n + 1 - k) * (weakExcFinset (n - 1) (k - 1)).card := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · obtain rfl : k = 1 := by omega
    decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    change (weakExcFinset (m + 1) k).card =
      k * (weakExcFinset m k).card + (m + 1 + 1 - k) * (weakExcFinset m (k - 1)).card
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · rw [card_weakExcFinset_one (by omega : 1 ≤ m + 1), card_weakExcFinset_one hm,
        show (1 - 1 : ℕ) = 0 from rfl, card_weakExcFinset_zero_right hm]
      ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [card_weakExcFinset_eq_eulerianNumber (by omega : 1 ≤ m + 1) (by omega),
        card_weakExcFinset_eq_eulerianNumber hm (by omega),
        card_weakExcFinset_eq_eulerianNumber hm (by omega)]
      have hj0 : j + 2 - 1 - 1 = j := by omega
      have hj1 : j + 2 - 1 = j + 1 := by omega
      rw [hj0, hj1, Nat.eulerianNumber_succ_succ m j]
      have hj2 : m + 1 + 1 - (j + 2) = m - j := by omega
      rw [hj2]

/-- Eq. (2) (`main.tex:55-61`): alternating binomial sum formula for the traditional Eulerian
numbers `|W_{n,k}|` over any commutative ring `R`, for `1 ≤ n` and `1 ≤ k`. -/
theorem cast_card_weakExcFinset_eq_sum {R : Type*} [CommRing R] {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((weakExcFinset n k).card : R) =
      ∑ i ∈ Finset.range k, (-1 : R) ^ i * ((k - i : ℕ) : R) ^ n * ((n + 1).choose i : R) := by
  rw [card_weakExcFinset_eq_eulerianNumber hn hk, Nat.cast_eulerianNumber_eq_sum hn (k - 1)]
  have hksub : k - 1 + 1 = k := by omega
  rw [hksub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### q-Eulerian coefficients -/

/-- Definition 1.2 (`main.tex:62-70`): the joint counting function $a(n, k, i)$ giving the number
of permutations in `Equiv.Perm (Fin n)` with major index `i` and `k` ascents. -/
@[expose] def qEulerianCoeff (n k i : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.majorIndex = i ∧ π.ascentCount = k).card

/-- Definitional expansion of `qEulerianCoeff`. -/
theorem qEulerianCoeff_def (n k i : ℕ) :
    qEulerianCoeff n k i =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        π.majorIndex = i ∧ π.ascentCount = k).card := rfl

/-- Summing `qEulerianCoeff n k i` over all possible major index values `0 ≤ i ≤ n.choose 2`
recovers the Eulerian number `n.eulerianNumber (n - 1 - k)` when `1 ≤ n` and `k < n`. -/
theorem sum_qEulerianCoeff_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ∑ i ∈ Finset.range (n.choose 2 + 1), qEulerianCoeff n k i = n.eulerianNumber (n - 1 - k) := by
  have hpart :
      ∑ i ∈ Finset.range (n.choose 2 + 1), qEulerianCoeff n k i =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.ascentCount = k).card := by
    simp only [qEulerianCoeff_def, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases ha : π.ascentCount = k
    · have hle : π.majorIndex ∈ Finset.range (n.choose 2 + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le π.majorIndex_le_choose_two)
      simp [ha, hle]
    · simp [ha]
  rw [hpart]
  have heq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.ascentCount = k) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount = n - 1 - k := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := π.descentCount_add_ascentCount
    omega
  rw [heq, card_filter_descentCount_eq_eulerianNumber]

/-- Eq. (3) (`main.tex:72-76`): Carlitz's $q$-Eulerian polynomial
$A_{n,k}(q) = \sum_{\mathrm{asc}(\pi) = n - k} q^{\mathrm{maj}(\pi)}$ over any commutative
semiring `R`. -/
@[expose] def qEulerian {R : Type*} [CommSemiring R] (n k : ℕ) (q : R) : R :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.ascentCount = n - k),
    q ^ π.majorIndex

/-- Definitional expansion of `qEulerian`. -/
theorem qEulerian_def {R : Type*} [CommSemiring R] (n k : ℕ) (q : R) :
    qEulerian n k q =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.ascentCount = n - k),
        q ^ π.majorIndex := rfl

/-- Specializing `q = 1` in `qEulerian n k q` yields `|W_{n,k}|` for `1 ≤ n` and `1 ≤ k ≤ n`. -/
theorem qEulerian_one {R : Type*} [CommSemiring R] {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    qEulerian n k (1 : R) = ((weakExcFinset n k).card : R) := by
  rw [qEulerian_def]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have heq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.ascentCount = n - k) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount = k - 1 := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := π.descentCount_add_ascentCount
    omega
  rw [heq, card_filter_descentCount_eq_eulerianNumber, card_weakExcFinset_eq_eulerianNumber hn hk1]

private theorem card_mul_succ_div_two_le_sum (T : Finset ℕ) (hT : ∀ x ∈ T, 1 ≤ x) :
    T.card * (T.card + 1) / 2 ≤ ∑ x ∈ T, x := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hm1 : 1 ≤ m := hT m (Finset.mem_insert_self m s)
    have hs1 : ∀ x ∈ s, 1 ≤ x := fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)
    have hsub : s ⊆ Finset.Ico 1 m := fun x hx ↦ Finset.mem_Ico.mpr ⟨hs1 x hx, hmax x hx⟩
    have hcard_le : s.card ≤ m - 1 := by simpa using Finset.card_le_card hsub
    have hm_not : m ∉ s := fun hm ↦ lt_irrefl m (hmax m hm)
    have hdiv : (s.card + 1) * (s.card + 1 + 1) / 2 =
        s.card * (s.card + 1) / 2 + (s.card + 1) := by
      have hmul : (s.card + 1) * (s.card + 1 + 1) =
          s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [Finset.card_insert_of_notMem hm_not, Finset.sum_insert hm_not, hdiv]
    have ihs := ih hs1
    omega

/-- Sharp lower bound on `π.majorIndex` for a permutation `π : Equiv.Perm (Fin n)` with `r`
ascents. -/
theorem le_majorIndex_of_ascentCount {n r : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : π.ascentCount = r) :
    (n - 1 - r + 1) * (n - 1 - r) / 2 ≤ π.majorIndex := by
  let T : Finset ℕ := π.descentSet.image fun i : Fin n ↦ (i : ℕ) + 1
  have hinj : Function.Injective (fun i : Fin n ↦ (i : ℕ) + 1) := by
    intro i j hij
    dsimp only at hij
    exact Fin.ext (by omega)
  have hcard : T.card = n - 1 - r := by
    rw [Finset.card_image_of_injective _ hinj, ← π.descentCount_def]
    have hsum := π.descentCount_add_ascentCount
    omega
  have hsum_eq : ∑ x ∈ T, x = π.majorIndex := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij), ← π.majorIndex_def]
  have hpos : ∀ x ∈ T, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    omega
  have hle := card_mul_succ_div_two_le_sum T hpos
  rw [hcard, hsum_eq] at hle
  rwa [Nat.mul_comm] at hle

/-- Sharp upper bound on `π.majorIndex` for a permutation `π : Equiv.Perm (Fin n)` with `r`
ascents when `r < n`. -/
theorem majorIndex_le_of_ascentCount {n r : ℕ} (hr : r < n) {π : Equiv.Perm (Fin n)}
    (hπ : π.ascentCount = r) :
    π.majorIndex ≤ (n - 1 - r + 1) * (n - 1 - r) / 2 + r * (n - 1 - r) := by
  let τ : Equiv.Perm (Fin n) := Fin.revPerm * π * Fin.revPerm
  have hτ_asc : τ.ascentCount = r := by rw [ascentCount_revPerm_mul_revPerm, hπ]
  have hτ_low := le_majorIndex_of_ascentCount hτ_asc
  have hconj : τ.majorIndex + π.majorIndex = n * π.descentCount :=
    majorIndex_revPerm_conj_add π
  have hdesc : π.descentCount = n - 1 - r := by
    have hsum := π.descentCount_add_ascentCount
    omega
  rw [hdesc] at hconj
  set d := n - 1 - r
  have hdvd : 2 ∣ (d + 1) * d := by
    rw [Nat.mul_comm]
    exact (Nat.even_mul_succ_self d).two_dvd
  have htwo : 2 * ((d + 1) * d / 2) = (d + 1) * d := Nat.mul_div_cancel' hdvd
  have hnd : n * d = 2 * ((d + 1) * d / 2) + r * d := by
    rw [htwo]
    have hnr : d + 1 = n - r := by omega
    rw [hnr, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  omega

/-- Repaired Eq. (3) (`main.tex:72-76`): expansion of Carlitz's $q$-Eulerian polynomial
`qEulerian n k q` in terms of the shifted $q$-Eulerian coefficients
`qEulerianCoeff n (n - k) (i + k * (k - 1) / 2)` for `1 ≤ k ≤ n`. -/
theorem qEulerian_eq_sum_qEulerianCoeff {R : Type*} [CommSemiring R] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (q : R) :
    qEulerian n k q =
      q ^ (k * (k - 1) / 2) *
        ∑ i ∈ Finset.range ((k - 1) * (n - k) + 1),
          (qEulerianCoeff n (n - k) (i + k * (k - 1) / 2) : R) * q ^ i := by
  set m₀ := k * (k - 1) / 2
  set M := (k - 1) * (n - k)
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (M + 1),
      q ^ m₀ * ((qEulerianCoeff n (n - k) (i + m₀) : R) * q ^ i) =
        ∑ π : Equiv.Perm (Fin n),
          if π.majorIndex = i + m₀ ∧ π.ascentCount = n - k then q ^ (i + m₀) else 0 := by
    intro i _
    rw [qEulerianCoeff_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    split_ifs with h
    · rw [one_mul, ← pow_add, add_comm]
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, qEulerian_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π.ascentCount = n - k
  · have hlow := le_majorIndex_of_ascentCount hπ
    have hupp := majorIndex_le_of_ascentCount (by omega : n - k < n) hπ
    have hm₀_eq : (n - 1 - (n - k) + 1) * (n - 1 - (n - k)) / 2 = m₀ := by
      have hsub : n - 1 - (n - k) = k - 1 := by omega
      have hadd : k - 1 + 1 = k := by omega
      rw [hsub, hadd]
    have hM_eq : (n - k) * (n - 1 - (n - k)) = M := by
      have hsub : n - 1 - (n - k) = k - 1 := by omega
      rw [hsub, Nat.mul_comm]
    rw [hm₀_eq] at hlow hupp
    rw [hM_eq] at hupp
    have hmem : π.majorIndex - m₀ ∈ Finset.range (M + 1) :=
      Finset.mem_range.mpr (by omega)
    have hite : ∀ i : ℕ,
        (if π.majorIndex = i + m₀ ∧ π.ascentCount = n - k then q ^ (i + m₀) else 0) =
          if i = π.majorIndex - m₀ then q ^ π.majorIndex else 0 := by
      intro i
      by_cases hi : i = π.majorIndex - m₀
      · have hieq : i + m₀ = π.majorIndex := by omega
        subst hi
        simp [hπ, hieq]
      · have hne : ¬ (π.majorIndex = i + m₀ ∧ π.ascentCount = n - k) := by omega
        simp [hi, hne]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' (Finset.range (M + 1)) (π.majorIndex - m₀) (fun _ ↦ q ^ π.majorIndex)]
    simp [hπ, hmem]
  · simp [hπ]

/-- Counterexample on `Fin 3` (`n = 3, k = 2`) showing that the literal upper summation limit
`k * (n - k - 1)` in Eq. (3) (`main.tex:74`) drops `a(3, 1, 1) = 2` and `a(3, 1, 2) = 2` and
therefore fails to sum to `|W_{3,2}| = 4 = qEulerian 3 2 1`. -/
theorem qEulerian_literal_counterexample :
    (∑ i ∈ Finset.range (2 * (3 - 2 - 1) + 1), qEulerianCoeff 3 (3 - 2) i) ≠
      (weakExcFinset 3 2).card ∧
      qEulerian (R := ℤ) 3 2 1 = ((weakExcFinset 3 2).card : ℤ) := by
  decide

/-! ### General Eulerian numbers and expansion coefficients -/

/-- Eq. (4)–(5) (`main.tex:79-90`): the general Eulerian number $A_{n,k}(a, d)$ associated with the
arithmetic progression $\{a, a + d, a + 2d, \dots\}$ over any commutative ring `R`. -/
@[expose] def generalEulerian {R : Type*} [CommRing R] (n k : ℕ) (a d : R) : R :=
  ∑ i ∈ Finset.range (k + 1),
    (-1 : R) ^ i * (((k + 1 - i : ℕ) : R) * d - a) ^ n * ((n + 1).choose i : R)

/-- Definitional expansion of `generalEulerian`. -/
theorem generalEulerian_def {R : Type*} [CommRing R] (n k : ℕ) (a d : R) :
    generalEulerian n k a d =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ i * (((k + 1 - i : ℕ) : R) * d - a) ^ n * ((n + 1).choose i : R) := rfl

/-- Specializing `(a, d) = (0, 1)` in `generalEulerian n k a d` yields `|W_{n, k+1}|` for
`1 ≤ n`. -/
@[simp, grind =]
theorem generalEulerian_zero_one {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    generalEulerian n k (0 : R) 1 = ((weakExcFinset n (k + 1)).card : R) := by
  rw [generalEulerian_def, cast_card_weakExcFinset_eq_sum hn (Nat.succ_pos k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Eq. (7) (`main.tex:158-164`): the expansion coefficient $c_{n,k}(j)$ appearing in the
decomposition of $A_{n,k}(a, d)$ in powers of $d - a$ and $a$. -/
@[expose] def eulerianCoeff (n k j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
      ((n + 1).choose i : ℤ)

/-- Definitional expansion of `eulerianCoeff`. -/
theorem eulerianCoeff_def (n k j : ℕ) :
    eulerianCoeff n k j =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * ((k + 1 - i : ℕ) : ℤ) ^ (n - j) * ((k - i : ℕ) : ℤ) ^ j *
          ((n + 1).choose i : ℤ) := rfl

/-- Eq. (6) (`main.tex:131-156`): expansion of the general Eulerian number $A_{n,k}(a, d)$ as a
homogeneous degree-`n` polynomial in `d - a` and `a` with coefficients
`eulerianCoeff n k j * n.choose j`. -/
theorem generalEulerian_eq_sum_eulerianCoeff {R : Type*} [CommRing R] (n k : ℕ) (a d : R) :
    generalEulerian n k a d =
      ∑ j ∈ Finset.range (n + 1),
        (eulerianCoeff n k j : R) * (n.choose j : R) * (d - a) ^ (n - j) * a ^ j := by
  rw [generalEulerian_def]
  have hsplit : ∀ i ∈ Finset.range (k + 1),
      (-1 : R) ^ i * (((k + 1 - i : ℕ) : R) * d - a) ^ n * ((n + 1).choose i : R) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : R) ^ i * ((k + 1 - i : ℕ) : R) ^ (n - j) * ((k - i : ℕ) : R) ^ j *
            ((n + 1).choose i : R) * (n.choose j : R) * (d - a) ^ (n - j) * a ^ j := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hid : ((k + 1 - i : ℕ) : R) * d - a =
        ((k - i : ℕ) : R) * a + ((k + 1 - i : ℕ) : R) * (d - a) := by
      have hsucc : k + 1 - i = (k - i) + 1 := by omega
      rw [hsucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hid, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eulerianCoeff_def]
  push_cast
  simp only [Finset.sum_mul]

/-- Boundary evaluation `c_{n,k}(0) = |W_{n, k+1}|` for `1 ≤ n`. -/
@[simp, grind =]
theorem eulerianCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    eulerianCoeff n k 0 = ((weakExcFinset n (k + 1)).card : ℤ) := by
  rw [eulerianCoeff_def, cast_card_weakExcFinset_eq_sum hn (Nat.succ_pos k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Boundary evaluation `c_{n,k}(n) = |W_{n, k}|` for `1 ≤ n`. -/
@[simp, grind =]
theorem eulerianCoeff_self {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    eulerianCoeff n k n = ((weakExcFinset n k).card : ℤ) := by
  rw [eulerianCoeff_def]
  rcases k with _ | k'
  · have hpow : (0 : ℤ) ^ n = 0 := zero_pow (by omega)
    simp [card_weakExcFinset_zero_right hn, hpow]
  · rw [cast_card_weakExcFinset_eq_sum hn (Nat.succ_pos k'), Finset.sum_range_succ]
    have hlast : (-1 : ℤ) ^ (k' + 1) * ((k' + 1 + 1 - (k' + 1) : ℕ) : ℤ) ^ (n - n) *
        ((k' + 1 - (k' + 1) : ℕ) : ℤ) ^ n * ((n + 1).choose (k' + 1) : ℤ) = 0 := by
      have hpow : (0 : ℤ) ^ n = 0 := zero_pow (by omega)
      simp [hpow]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp

/-! ### Position of the maximum element -/

/-- Definition 2.1 (`main.tex:98-100`): the $1$-indexed position $Q_n(\pi)$ of the maximum
element `n` in the one-line notation of `π : Equiv.Perm (Fin n)` (returning `0` when `n = 0`). -/
@[expose] def posOfMax {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  if h : 0 < n then (π⁻¹ ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).val + 1 else 0

/-- Definitional expansion of `posOfMax`. -/
theorem posOfMax_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    posOfMax π = if h : 0 < n then (π⁻¹ ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).val + 1 else 0 :=
  rfl

/-- On `Fin (n + 1)`, `posOfMax π = (π⁻¹ (Fin.last n)).val + 1`. -/
@[simp, grind =]
theorem posOfMax_succ {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    posOfMax π = (π⁻¹ (Fin.last n)).val + 1 := by
  rw [posOfMax_def]
  split_ifs with h
  · rfl
  · omega

/-- For `1 ≤ n`, `1 ≤ posOfMax π`. -/
theorem one_le_posOfMax {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : 1 ≤ posOfMax π := by
  rw [posOfMax_def]
  split_ifs with h
  · omega
  · omega

/-- For `1 ≤ n`, `posOfMax π ≤ n`. -/
theorem posOfMax_le {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : posOfMax π ≤ n := by
  rw [posOfMax_def]
  split_ifs with h
  · have hlt := (π⁻¹ ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).isLt
    omega
  · omega

/-- For `1 ≤ n` and `i : Fin n`, `posOfMax π = i.val + 1` iff `π i = ⟨n - 1, _⟩`. -/
theorem posOfMax_eq_iff {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    posOfMax π = i.val + 1 ↔ π i = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  rw [posOfMax_def]
  split_ifs with h
  · rw [Nat.add_right_cancel_iff, Fin.val_inj]
    exact (Equiv.symm_apply_eq π).trans eq_comm
  · omega

/-- For `1 ≤ n`, `posOfMax π = n` iff `π` fixes the maximum element `⟨n - 1, _⟩`. -/
theorem posOfMax_eq_n_iff {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    posOfMax π = n ↔ π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ =
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have heq := posOfMax_eq_iff hn π ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  simpa [Nat.sub_add_cancel hn] using heq

/-! ### Non-vacuity witnesses -/

/-- Concrete evaluation of `weakExcFinset`, `qEulerianCoeff`, and `eulerianCoeff` on `Fin 3`. -/
theorem basic_witness_fin3 :
    (weakExcFinset 3 2).card = 4 ∧ qEulerianCoeff 3 1 1 = 2 ∧ eulerianCoeff 3 1 1 = 4 := by
  decide

end Papers.arxiv_1406_7317
