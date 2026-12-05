module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Maolegi, Bassam Arkok, "An
   Improved Apriori Algorithm for Association Rules", arXiv:1403.3948,
   https://arxiv.org/abs/1403.3948. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_3948.Apriori

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scan-Complexity Reduction, Monotonicity in `k` and `min_sup`, and Candidate Explosion

This module formalizes the analytical claims of Sections 5, 6.3, 6.4, and 7 of Mohammed
Al-Maolegi and Bassam Arkok, *An Improved Apriori Algorithm for Association Rules*
(`arXiv:1403.3948`), working under standard Lean axioms.

## Main definitions

- `TransactionDB.candidateScanSavings` and `TransactionDB.levelScanSavings`: Absolute
  transaction-scan savings achieved by Improved Apriori per candidate and per level.
- `TransactionDB.levelAvgScans` and `TransactionDB.levelReductionRate`: Average scans per
  candidate and relative scan-reduction rate `1 - imprScans / origScans`.

## Main results

- `TransactionDB.candidateScanSavings_mono`: Per-candidate scan savings are monotonically
  non-decreasing along itemset chains `c₁ ⊆ c₂`.
- `TransactionDB.mul_sum_candidateMinSupport_powersetCard_succ_le`,
  `TransactionDB.levelAvgScans_powersetCard_succ_le`, and
  `TransactionDB.levelReductionRate_powersetCard_le_succ`: Double-counting proof that over
  `C_k = powersetCard k S`, average scans per candidate decrease and relative scan reduction
  increases monotonically with itemset size `k` (Sections 6.3 and 7).
- `sum_min_powersetCard_eq_orderStatistic`: Exact binomial order-statistic identity
  `∑_{c ∈ powersetCard k (Fin n)} min_{i ∈ c} w(i) = ∑_{j < n} C(n - 1 - j, k - 1) · w(j)` for
  monotone weights `w`.
- `TransactionDB.levelReductionRate_frequentItems_anti_minSup`,
  `TransactionDB.levelReductionRate_le_one_sub_minSup_div`,
  `TransactionDB.originalAprioriM_time_anti_minSup`,
  `TransactionDB.improvedAprioriM_time_anti_minSup`, and
  `TransactionDB.aprioriM_savings_anti_minSup`: Raising `min_sup` reduces total scans, total
  absolute scan savings, and the relative scan-reduction rate on `powersetCard k (L₁(min_sup))`
  (Sections 6.4 and 7).
- `card_two_itemset_candidates_ten_thousand` and
  `TransactionDB.card_frequentItemsets_ge_two_pow_sub_one`: Combinatorial candidate-explosion
  bounds discussed in Section 5 (`C(10⁴, 2) = 49,995,000 > 10⁷` and `2^n - 1` nonempty subsets
  of a frequent `n`-itemset, in particular `2^100 - 1` for `n = 100`).
-/

public section

namespace Papers.arxiv_1403_3948

open Cslib.Algorithms.Lean

universe u v

section ScanComplexity

variable {Tid : Type u} {Item : Type v} [DecidableEq Item]

/-- Elementary distributivity of `ℕ` multiplication over `Finset.sum`. -/
private theorem nat_mul_sum {α : Type*} (s : Finset α) (a : ℕ) (f : α → ℕ) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Nat.mul_add, ih]

/-! ### Per-candidate and level-wise scan savings and reduction rates -/

/-- Absolute number of transaction scans saved by Improved Apriori on candidate `c`. -/
public def TransactionDB.candidateScanSavings (db : TransactionDB Tid Item)
    (c : Finset Item) : ℕ :=
  db.tids.card - db.candidateMinSupport c

/-- Expression for `TransactionDB.candidateScanSavings`. -/
public theorem TransactionDB.candidateScanSavings_eq (db : TransactionDB Tid Item)
    (c : Finset Item) :
    db.candidateScanSavings c = db.tids.card - db.candidateMinSupport c := by
  rfl

/-- Per-candidate scan savings are monotonically non-decreasing along any itemset chain
`c₁ ⊆ c₂` (Sections 6.3 and 7 of `arXiv:1403.3948`). -/
@[gcongr]
public theorem TransactionDB.candidateScanSavings_mono {db : TransactionDB Tid Item}
    {c₁ c₂ : Finset Item} (hsub : c₁ ⊆ c₂) :
    db.candidateScanSavings c₁ ≤ db.candidateScanSavings c₂ :=
  Nat.sub_le_sub_left (db.candidateMinSupport_anti hsub) db.tids.card

/-- Absolute number of transaction scans saved by Improved Apriori over a candidate set `C`. -/
public def TransactionDB.levelScanSavings (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) : ℕ :=
  C.card * db.tids.card - ∑ c ∈ C, db.candidateMinSupport c

/-- `levelScanSavings` equals the difference between Original and Improved level scan times. -/
public theorem TransactionDB.levelScanSavings_eq_time_sub (db : TransactionDB Tid Item)
    (minSup : ℕ) (C : Finset (Finset Item)) :
    db.levelScanSavings C =
      (db.originalLevelM minSup C).time - (db.improvedLevelM minSup C).time := by
  rw [db.originalLevelM_time, db.improvedLevelM_time]
  rfl

/-- `levelScanSavings C` equals the sum of per-candidate savings over `c ∈ C`. -/
public theorem TransactionDB.levelScanSavings_eq_sum (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) :
    db.levelScanSavings C = ∑ c ∈ C, db.candidateScanSavings c := by
  have hadd : (∑ c ∈ C, db.candidateScanSavings c) + ∑ c ∈ C, db.candidateMinSupport c =
      C.card * db.tids.card := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ c ∈ C, (db.candidateScanSavings c + db.candidateMinSupport c)
          = ∑ _ ∈ C, db.tids.card := by
            refine Finset.sum_congr rfl (fun c _ ↦ ?_)
            rw [db.candidateScanSavings_eq]
            exact Nat.sub_add_cancel (db.candidateMinSupport_le_card_tids c)
      _ = C.card * db.tids.card := Finset.sum_const_nat (fun _ _ ↦ rfl)
  change C.card * db.tids.card - ∑ c ∈ C, db.candidateMinSupport c = _
  omega

/-- Enlarging the candidate set never decreases absolute level scan savings. -/
@[gcongr]
public theorem TransactionDB.levelScanSavings_mono_candidates {db : TransactionDB Tid Item}
    {C₁ C₂ : Finset (Finset Item)} (hC : C₁ ⊆ C₂) :
    db.levelScanSavings C₁ ≤ db.levelScanSavings C₂ := by
  rw [db.levelScanSavings_eq_sum, db.levelScanSavings_eq_sum]
  exact Finset.sum_le_sum_of_subset hC

/-- Average number of transactions scanned per candidate by Improved Apriori on `C`. -/
public def TransactionDB.levelAvgScans (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) : ℚ :=
  ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) / (C.card : ℚ)

/-- Formula for `TransactionDB.levelAvgScans`. -/
public theorem TransactionDB.levelAvgScans_eq (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) :
    db.levelAvgScans C = ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) / (C.card : ℚ) := by
  rfl

/-- Relative transaction-scan reduction rate `1 - imprScans / origScans` on candidate set `C`
(corresponding to the time-reducing rate of Sections 6.3–6.4 and 7). -/
public def TransactionDB.levelReductionRate (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) : ℚ :=
  1 - ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) / ((C.card * db.tids.card : ℕ) : ℚ)

/-- Formula for `TransactionDB.levelReductionRate`. -/
public theorem TransactionDB.levelReductionRate_eq (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) :
    db.levelReductionRate C =
      1 - ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) /
        ((C.card * db.tids.card : ℕ) : ℚ) := by
  rfl

/-- `levelReductionRate` expressed in terms of `levelAvgScans` and `|T|`. -/
public theorem TransactionDB.levelReductionRate_eq_sub_avgScans_div
    (db : TransactionDB Tid Item) (C : Finset (Finset Item)) :
    db.levelReductionRate C = 1 - db.levelAvgScans C / (db.tids.card : ℚ) := by
  rw [db.levelReductionRate_eq, db.levelAvgScans_eq, Nat.cast_mul, div_div]

/-- `levelReductionRate` equals `levelScanSavings / origScans` when `C` and `db.tids` are
nonempty. -/
public theorem TransactionDB.levelReductionRate_eq_savings_div {db : TransactionDB Tid Item}
    {C : Finset (Finset Item)} (hC : C.Nonempty) (hT : db.tids.Nonempty) :
    db.levelReductionRate C =
      (db.levelScanSavings C : ℚ) / ((C.card * db.tids.card : ℕ) : ℚ) := by
  rw [db.levelReductionRate_eq]
  have hle : ∑ c ∈ C, db.candidateMinSupport c ≤ C.card * db.tids.card := by
    rw [← Finset.sum_const_nat (s := C) (f := fun _ ↦ db.tids.card) (fun _ _ ↦ rfl)]
    exact Finset.sum_le_sum (fun c _ ↦ db.candidateMinSupport_le_card_tids c)
  have hpos : (0 : ℚ) < ((C.card * db.tids.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hC.card_pos hT.card_pos
  have hne : ((C.card * db.tids.card : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos
  have hsub : (db.levelScanSavings C : ℚ) =
      ((C.card * db.tids.card : ℕ) : ℚ) - ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) := by
    change ((C.card * db.tids.card - ∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) = _
    rw [Nat.cast_sub hle]
  rw [hsub, sub_div, div_self hne]

/-- Relative scan reduction rate is always in `[0, 1]`. -/
public theorem TransactionDB.levelReductionRate_nonneg (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) :
    0 ≤ db.levelReductionRate C := by
  rw [db.levelReductionRate_eq]
  by_cases h0 : C.card * db.tids.card = 0
  · rw [h0, Nat.cast_zero, div_zero, sub_zero]
    norm_num
  · have hpos : (0 : ℚ) < ((C.card * db.tids.card : ℕ) : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) ≤
        ((C.card * db.tids.card : ℕ) : ℚ) := by
      exact_mod_cast (by
        rw [← Finset.sum_const_nat (s := C) (f := fun _ ↦ db.tids.card) (fun _ _ ↦ rfl)]
        exact Finset.sum_le_sum (fun c _ ↦ db.candidateMinSupport_le_card_tids c))
    have hdiv : ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) /
        ((C.card * db.tids.card : ℕ) : ℚ) ≤ 1 := (div_le_one hpos).mpr hle
    linarith

/-- Relative scan reduction rate is at most `1`. -/
public theorem TransactionDB.levelReductionRate_le_one (db : TransactionDB Tid Item)
    (C : Finset (Finset Item)) :
    db.levelReductionRate C ≤ 1 := by
  rw [db.levelReductionRate_eq]
  have hnn : (0 : ℚ) ≤ ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) /
      ((C.card * db.tids.card : ℕ) : ℚ) := by
    positivity
  linarith

/-! ### Monotonicity in itemset size `k` (Sections 6.3 and 7) -/

/-- **Double-Counting Inequality in `k`**: for any finite item set `S` and any `k : ℕ`,
`(k + 1) * ∑_{c' ∈ powersetCard (k + 1) S} candidateMinSupport c' ≤
  (|S| - k) * ∑_{c ∈ powersetCard k S} candidateMinSupport c`. -/
public theorem TransactionDB.mul_sum_candidateMinSupport_powersetCard_succ_le
    (db : TransactionDB Tid Item) (S : Finset Item) (k : ℕ) :
    (k + 1) * ∑ c' ∈ S.powersetCard (k + 1), db.candidateMinSupport c' ≤
      (S.card - k) * ∑ c ∈ S.powersetCard k, db.candidateMinSupport c := by
  -- Step 1: Rewrite `(k + 1) * ∑_{c'} f(c')` as `∑_{c'} ∑_{x ∈ c'} f(c')`.
  have hL : (k + 1) * ∑ c' ∈ S.powersetCard (k + 1), db.candidateMinSupport c' =
      ∑ c' ∈ S.powersetCard (k + 1), ∑ _ ∈ c', db.candidateMinSupport c' := by
    rw [nat_mul_sum]
    refine Finset.sum_congr rfl (fun c' hc' ↦ ?_)
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), (Finset.mem_powersetCard.mp hc').2]
  -- Step 2: Bound each `f(c') ≤ f(c'.erase x)` by anti-monotonicity.
  have hstep :
      ∑ c' ∈ S.powersetCard (k + 1), ∑ _ ∈ c', db.candidateMinSupport c' ≤
        ∑ c' ∈ S.powersetCard (k + 1), ∑ x ∈ c', db.candidateMinSupport (c'.erase x) := by
    refine Finset.sum_le_sum (fun c' _ ↦ Finset.sum_le_sum (fun x _ ↦ ?_))
    exact db.candidateMinSupport_anti (Finset.erase_subset x c')
  -- Step 3: Biject `⟨c', x⟩` (`c' ∈ powersetCard (k+1) S, x ∈ c'`) with
  -- `⟨c, x⟩` (`c ∈ powersetCard k S, x ∈ S \ c`) via `c = c'.erase x`, `c' = insert x c`.
  have hbij :
      (∑ c' ∈ S.powersetCard (k + 1), ∑ x ∈ c', db.candidateMinSupport (c'.erase x)) =
        ∑ c ∈ S.powersetCard k, ∑ _ ∈ S \ c, db.candidateMinSupport c := by
    rw [Finset.sum_sigma' (S.powersetCard (k + 1)) (fun c' ↦ c')
        (fun c' x ↦ db.candidateMinSupport (c'.erase x)),
      Finset.sum_sigma' (S.powersetCard k) (fun c ↦ S \ c)
        (fun c _ ↦ db.candidateMinSupport c)]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma] at hp ⊢
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp.1
      refine ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hsub, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hp.2, hcard]
        omega
      · exact Finset.mem_sdiff.mpr ⟨hsub hp.2, Finset.notMem_erase p.2 p.1⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [Finset.mem_sigma] at hp₁ hp₂
      have hx : p₁.2 = p₂.2 := congrArg Sigma.snd hEq
      have herase : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst hEq
      have hc : p₁.1 = p₂.1 := by
        rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, herase, hx]
      cases p₁
      cases p₂
      simp only at hc hx
      subst hc
      subst hx
      rfl
    · intro q hq
      rw [Finset.mem_sigma] at hq
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq.1
      obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hq.2
      refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hxS hsub, ?_⟩,
          Finset.mem_insert_self q.2 q.1⟩
        rw [Finset.card_insert_of_notMem hxn, hcard]
      · simp only [Finset.erase_insert hxn]
    · intro _ _
      rfl
  -- Step 4: Evaluate `∑_{x ∈ S \ c} f(c) = (|S| - k) * f(c)`.
  have hR : (∑ c ∈ S.powersetCard k, ∑ _ ∈ S \ c, db.candidateMinSupport c) =
      (S.card - k) * ∑ c ∈ S.powersetCard k, db.candidateMinSupport c := by
    rw [nat_mul_sum]
    refine Finset.sum_congr rfl (fun c hc ↦ ?_)
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hc
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_sdiff_of_subset hsub, hcard]
  linarith

/-- **Average Per-Candidate Scan Monotonicity in `k`** (Sections 6.3 and 7 of `arXiv:1403.3948`):
for `k + 1 ≤ |S|`, the average number of transactions scanned per candidate over
`C_k = powersetCard k S` is monotonically non-increasing in `k`. -/
public theorem TransactionDB.levelAvgScans_powersetCard_succ_le (db : TransactionDB Tid Item)
    {S : Finset Item} {k : ℕ} (hk : k + 1 ≤ S.card) :
    db.levelAvgScans (S.powersetCard (k + 1)) ≤ db.levelAvgScans (S.powersetCard k) := by
  rw [db.levelAvgScans_eq, db.levelAvgScans_eq, Finset.card_powersetCard, Finset.card_powersetCard]
  have hpos1 : 0 < S.card.choose (k + 1) := Nat.choose_pos hk
  have hpos0 : 0 < S.card.choose k := Nat.choose_pos (by omega)
  have hpos1Q : (0 : ℚ) < (S.card.choose (k + 1) : ℚ) := by exact_mod_cast hpos1
  have hpos0Q : (0 : ℚ) < (S.card.choose k : ℚ) := by exact_mod_cast hpos0
  rw [div_le_div_iff₀ hpos1Q hpos0Q]
  have hid : S.card.choose (k + 1) * (k + 1) = S.card.choose k * (S.card - k) := by
    have h := Nat.choose_succ_right_eq S.card k
    linarith
  have hdc := db.mul_sum_candidateMinSupport_powersetCard_succ_le S k
  have hmul :
      (k + 1) * ((∑ c' ∈ S.powersetCard (k + 1), db.candidateMinSupport c') * S.card.choose k) ≤
        (k + 1) * ((∑ c ∈ S.powersetCard k, db.candidateMinSupport c) * S.card.choose (k + 1)) := by
    calc
      (k + 1) * ((∑ c' ∈ S.powersetCard (k + 1), db.candidateMinSupport c') * S.card.choose k)
          = ((k + 1) * ∑ c' ∈ S.powersetCard (k + 1), db.candidateMinSupport c') *
              S.card.choose k := by ac_rfl
      _ ≤ ((S.card - k) * ∑ c ∈ S.powersetCard k, db.candidateMinSupport c) *
            S.card.choose k := Nat.mul_le_mul_right _ hdc
      _ = (∑ c ∈ S.powersetCard k, db.candidateMinSupport c) *
            (S.card.choose k * (S.card - k)) := by ac_rfl
      _ = (∑ c ∈ S.powersetCard k, db.candidateMinSupport c) *
            (S.card.choose (k + 1) * (k + 1)) := by rw [← hid]
      _ = (k + 1) * ((∑ c ∈ S.powersetCard k, db.candidateMinSupport c) *
            S.card.choose (k + 1)) := by ac_rfl
  have hnat :
      (∑ c' ∈ S.powersetCard (k + 1), db.candidateMinSupport c') * S.card.choose k ≤
        (∑ c ∈ S.powersetCard k, db.candidateMinSupport c) * S.card.choose (k + 1) :=
    Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  exact_mod_cast hnat

/-- **Relative Scan-Reduction Rate Monotonicity in `k`** (Sections 6.3 and 7 of
`arXiv:1403.3948`): for `k + 1 ≤ |S|`, the relative scan-reduction rate on
`C_k = powersetCard k S` increases monotonically with `k`. -/
public theorem TransactionDB.levelReductionRate_powersetCard_le_succ
    (db : TransactionDB Tid Item) {S : Finset Item} {k : ℕ} (hk : k + 1 ≤ S.card) :
    db.levelReductionRate (S.powersetCard k) ≤
      db.levelReductionRate (S.powersetCard (k + 1)) := by
  rw [db.levelReductionRate_eq_sub_avgScans_div, db.levelReductionRate_eq_sub_avgScans_div]
  have havg := db.levelAvgScans_powersetCard_succ_le hk
  have hdiv : db.levelAvgScans (S.powersetCard (k + 1)) / (db.tids.card : ℚ) ≤
      db.levelAvgScans (S.powersetCard k) / (db.tids.card : ℚ) :=
    div_le_div_of_nonneg_right havg (Nat.cast_nonneg _)
  linarith

/-- General multi-step monotonicity of `levelReductionRate` in `k` for `k₁ ≤ k₂ ≤ |S|`. -/
public theorem TransactionDB.levelReductionRate_powersetCard_mono
    (db : TransactionDB Tid Item) {S : Finset Item} {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (h2S : k₂ ≤ S.card) :
    db.levelReductionRate (S.powersetCard k₁) ≤ db.levelReductionRate (S.powersetCard k₂) := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (ih (by omega)).trans (db.levelReductionRate_powersetCard_le_succ h2S)

/-! ### Exact order-statistic binomial formula -/

/-- Exact binomial order-statistic formula for summing the minimum of a monotone weight function
`w : Fin n → ℕ` over all `k`-subsets of `Fin n` (`k ≥ 1`):
`∑_{c ∈ powersetCard k univ} min_{i ∈ c} w(i) = ∑_{j : Fin n} C(n - 1 - j, k - 1) * w(j)`.
In particular, sorting `L₁` by single-item support computes the exact level-`k` Improved Apriori
scan count on `powersetCard k L₁` in closed form. -/
public theorem sum_min_powersetCard_eq_orderStatistic {n k : ℕ} (hk : 1 ≤ k)
    {w : Fin n → ℕ} (hw : Monotone w) :
    (∑ c ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if hc : c.Nonempty then c.inf' hc w else 0) =
      ∑ j : Fin n, (n - 1 - j.1).choose (k - 1) * w j := by
  have hne : ∀ c ∈ (Finset.univ : Finset (Fin n)).powersetCard k, c.Nonempty := by
    intro c hc
    have hcard := (Finset.mem_powersetCard.mp hc).2
    exact Finset.card_pos.mp (by omega)
  by_cases hn : n = 0
  · subst hn
    have hEmpty : (Finset.univ : Finset (Fin 0)).powersetCard k = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp only [Finset.univ_eq_empty, Finset.card_empty]
      omega
    rw [hEmpty]
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let minIdx : Finset (Fin n) → Fin n := fun c ↦
    if hc : c.Nonempty then c.min' hc else ⟨0, hnpos⟩
  have hdecomp := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powersetCard k)
    (t := (Finset.univ : Finset (Fin n)))
    (g := minIdx)
    (f := fun c ↦ if hc : c.Nonempty then c.inf' hc w else 0)
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hdecomp]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  have hconst :
      (∑ c ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun c ↦ minIdx c = j),
          if hc : c.Nonempty then c.inf' hc w else 0) =
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun c ↦ minIdx c = j)).card *
          w j := by
    refine Finset.sum_const_nat (fun c hc ↦ ?_)
    rw [Finset.mem_filter] at hc
    have hcne : c.Nonempty := hne c hc.1
    have hmin : c.min' hcne = j := by
      simpa [minIdx, hcne] using hc.2
    simp only [hcne, ↓reduceDIte]
    apply le_antisymm
    · rw [← hmin]
      exact Finset.inf'_le w (Finset.min'_mem c hcne)
    · rw [Finset.le_inf'_iff]
      intro i hi
      rw [← hmin]
      exact hw (Finset.min'_le c i hi)
  rw [hconst]
  congr 1
  -- Biject `{c ∈ powersetCard k univ | min' c = j}` with `powersetCard (k - 1) {i | j < i}`.
  let above : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ j < i)
  have hcardAbove : above.card = n - 1 - j.1 := by
    have hbij : above.card = (Finset.Ioo j.1 n).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_Ioo.mpr ⟨hi.2, i.2⟩
      · intro a _ b _ hEq
        exact Fin.ext hEq
      · intro m hm
        rw [Finset.mem_Ioo] at hm
        refine ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  have hcardFib :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun c ↦ minIdx c = j)).card =
        (above.powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun c _ ↦ c.erase j) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      have hcne : c.Nonempty := hne c hc.1
      have hmin : c.min' hcne = j := by simpa [minIdx, hcne] using hc.2
      have hjc : j ∈ c := hmin ▸ Finset.min'_mem c hcne
      have hcard := (Finset.mem_powersetCard.mp hc.1).2
      refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩
      · obtain ⟨hij, hic⟩ := Finset.mem_erase.mp hi
        have hle : j ≤ i := hmin ▸ Finset.min'_le c i hic
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle (Ne.symm hij)⟩
      · rw [Finset.card_erase_of_mem hjc, hcard]
    · intro c₁ hc₁ c₂ hc₂ hEq
      rw [Finset.mem_filter] at hc₁ hc₂
      have hc₁ne : c₁.Nonempty := hne c₁ hc₁.1
      have hc₂ne : c₂.Nonempty := hne c₂ hc₂.1
      have hj₁ : j ∈ c₁ := (by simpa [minIdx, hc₁ne] using hc₁.2 : c₁.min' hc₁ne = j) ▸
        Finset.min'_mem c₁ hc₁ne
      have hj₂ : j ∈ c₂ := (by simpa [minIdx, hc₂ne] using hc₂.2 : c₂.min' hc₂ne = j) ▸
        Finset.min'_mem c₂ hc₂ne
      rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, hEq]
    · intro d hd
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hd
      have hjn : j ∉ d := by
        intro hjd
        have hlt := (Finset.mem_filter.mp (hsub hjd)).2
        exact lt_irrefl j hlt
      refine ⟨insert j d, ?_, Finset.erase_insert hjn⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hjn, hcard]
        omega
      · have hne' : (insert j d).Nonempty := Finset.insert_nonempty j d
        change (if hc : (insert j d).Nonempty then (insert j d).min' hc else _) = j
        simp only [hne', ↓reduceDIte]
        apply le_antisymm
        · exact Finset.min'_le _ j (Finset.mem_insert_self j d)
        · rw [Finset.le_min'_iff]
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hid
          · exact le_rfl
          · exact le_of_lt (Finset.mem_filter.mp (hsub hid)).2
  rw [hcardFib, Finset.card_powersetCard, hcardAbove]

/-! ### Monotonicity in minimum support `min_sup` (Sections 6.4 and 7) -/

/-- Upper bound on relative scan reduction in terms of `min_sup`: when every item of every
candidate in nonempty `C` is frequent at threshold `θ`, `levelReductionRate C ≤ 1 - θ / |T|`. -/
public theorem TransactionDB.levelReductionRate_le_one_sub_minSup_div
    {db : TransactionDB Tid Item} {θ : ℕ} {C : Finset (Finset Item)} (hC : C.Nonempty)
    (hfreq : ∀ c ∈ C, c.Nonempty ∧ ∀ i ∈ c, θ ≤ db.itemSupport i) :
    db.levelReductionRate C ≤ 1 - (θ : ℚ) / (db.tids.card : ℚ) := by
  rw [db.levelReductionRate_eq_sub_avgScans_div]
  have havg : (θ : ℚ) ≤ db.levelAvgScans C := by
    rw [db.levelAvgScans_eq]
    have hpos : (0 : ℚ) < (C.card : ℚ) := by exact_mod_cast hC.card_pos
    rw [le_div_iff₀ hpos]
    have hsum : C.card * θ ≤ ∑ c ∈ C, db.candidateMinSupport c := by
      rw [← Finset.sum_const_nat (s := C) (f := fun _ ↦ θ) (fun _ _ ↦ rfl)]
      refine Finset.sum_le_sum (fun c hc ↦ ?_)
      obtain ⟨hne, hitems⟩ := hfreq c hc
      rw [db.candidateMinSupport_of_nonempty hne, TransactionDB.le_minSupportCount_iff]
      exact hitems
    have hsumQ : (C.card : ℚ) * (θ : ℚ) ≤ ((∑ c ∈ C, db.candidateMinSupport c : ℕ) : ℚ) := by
      exact_mod_cast hsum
    linarith
  have hdiv : (θ : ℚ) / (db.tids.card : ℚ) ≤ db.levelAvgScans C / (db.tids.card : ℚ) :=
    div_le_div_of_nonneg_right havg (Nat.cast_nonneg _)
  linarith

/-- One-step insertion lemma: adding a lower-support item `x ∉ B` (`σ({x}) ≤ σ({y})` for all
`y ∈ B`) never increases the average `candidateMinSupport` over `k`-subsets (`1 ≤ k ≤ |B|`). -/
private theorem sum_candidateMinSupport_powersetCard_insert_mul_le
    (db : TransactionDB Tid Item) {B : Finset Item} {x : Item} (hx : x ∉ B)
    {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B.card)
    (hle : ∀ y ∈ B, db.itemSupport x ≤ db.itemSupport y) :
    B.card.choose k * ∑ c ∈ (insert x B).powersetCard k, db.candidateMinSupport c ≤
      (B.card + 1).choose k * ∑ c ∈ B.powersetCard k, db.candidateMinSupport c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hsplit : (insert x B).powersetCard (m + 1) =
      B.powersetCard (m + 1) ∪ (B.powersetCard m).image (insert x) :=
    Finset.powersetCard_succ_insert hx m
  have hdisj : Disjoint (B.powersetCard (m + 1)) ((B.powersetCard m).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc₂
    exact hx ((Finset.mem_powersetCard.mp hc₁).1 (Finset.mem_insert_self x d))
  have hinj : Set.InjOn (insert x) (B.powersetCard m : Set (Finset Item)) := by
    intro d₁ hd₁ d₂ hd₂ hEq
    have hx₁ : x ∉ d₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hd₁).1 h)
    have hx₂ : x ∉ d₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hd₂).1 h)
    have her := congrArg (fun s ↦ s.erase x) hEq
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using her
  have hsum_img :
      ∑ c ∈ (B.powersetCard m).image (insert x), db.candidateMinSupport c =
        B.card.choose m * db.itemSupport x := by
    rw [Finset.sum_image hinj]
    have hconst :
        ∑ d ∈ B.powersetCard m, db.candidateMinSupport (insert x d) =
          (B.powersetCard m).card * db.itemSupport x := by
      refine Finset.sum_const_nat (fun d hd ↦ ?_)
      have hdsub := (Finset.mem_powersetCard.mp hd).1
      rw [db.candidateMinSupport_of_nonempty (Finset.insert_nonempty x d)]
      apply le_antisymm
      · exact db.minSupportCount_le_itemSupport _ (Finset.mem_insert_self x d)
      · rw [TransactionDB.le_minSupportCount_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyd
        · exact le_rfl
        · exact hle y (hdsub hyd)
    rw [hconst, Finset.card_powersetCard]
  have hsum_ins :
      ∑ c ∈ (insert x B).powersetCard (m + 1), db.candidateMinSupport c =
        (∑ c ∈ B.powersetCard (m + 1), db.candidateMinSupport c) +
          B.card.choose m * db.itemSupport x := by
    rw [hsplit, Finset.sum_union hdisj, hsum_img]
  have hlower :
      B.card.choose (m + 1) * db.itemSupport x ≤
        ∑ c ∈ B.powersetCard (m + 1), db.candidateMinSupport c := by
    rw [← Finset.card_powersetCard,
      ← Finset.sum_const_nat (s := B.powersetCard (m + 1)) (f := fun _ ↦ db.itemSupport x)
        (fun _ _ ↦ rfl)]
    refine Finset.sum_le_sum (fun c hc ↦ ?_)
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hc
    have hne : c.Nonempty := Finset.card_pos.mp (by omega)
    rw [db.candidateMinSupport_of_nonempty hne, TransactionDB.le_minSupportCount_iff]
    exact fun y hy ↦ hle y (hsub hy)
  rw [hsum_ins, Nat.choose_succ_succ']
  have hcross :
      B.card.choose m * (B.card.choose (m + 1) * db.itemSupport x) ≤
        B.card.choose m * ∑ c ∈ B.powersetCard (m + 1), db.candidateMinSupport c :=
    Nat.mul_le_mul_left _ hlower
  nlinarith

/-- Adding any finite set `D` of lower-support items disjoint from `B` never increases the
average `candidateMinSupport` over `k`-subsets (`1 ≤ k ≤ |B|`). -/
private theorem levelAvgScans_powersetCard_le_of_lower_sdiff
    (db : TransactionDB Tid Item) {B A : Finset Item} (hBA : B ⊆ A)
    {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B.card)
    (hdrop : ∀ x ∈ A \ B, ∀ y ∈ B, db.itemSupport x ≤ db.itemSupport y) :
    db.levelAvgScans (A.powersetCard k) ≤ db.levelAvgScans (B.powersetCard k) := by
  suffices h : ∀ (n : ℕ) (D B : Finset Item), D.card = n → Disjoint D B → k ≤ B.card →
      (∀ x ∈ D, ∀ y ∈ B, db.itemSupport x ≤ db.itemSupport y) →
      db.levelAvgScans ((D ∪ B).powersetCard k) ≤ db.levelAvgScans (B.powersetCard k) by
    have hdisj : Disjoint (A \ B) B := Finset.sdiff_disjoint
    have hunion : (A \ B) ∪ B = A := Finset.sdiff_union_of_subset hBA
    simpa [hunion] using h (A \ B).card (A \ B) B rfl hdisj hkB hdrop
  intro n
  induction n with
  | zero =>
    intro D B hcard _ _ _
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    rw [hD, Finset.empty_union]
  | succ n ih =>
    intro D B hcard hdisj hkB' hdrop'
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxD, hxmax⟩ := Finset.exists_max_image D db.itemSupport hDne
    have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxD
    have hstep : db.levelAvgScans ((insert x B).powersetCard k) ≤
        db.levelAvgScans (B.powersetCard k) := by
      rw [db.levelAvgScans_eq, db.levelAvgScans_eq, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_insert_of_notMem hxB]
      have hpos1 : (0 : ℚ) < ((B.card + 1).choose k : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hpos0 : (0 : ℚ) < (B.card.choose k : ℚ) := by
        exact_mod_cast Nat.choose_pos hkB'
      rw [div_le_div_iff₀ hpos1 hpos0]
      have hnat := sum_candidateMinSupport_powersetCard_insert_mul_le db hxB hk1 hkB'
        (fun y hy ↦ hdrop' x hxD y hy)
      have hnat' :
          (∑ c ∈ (insert x B).powersetCard k, db.candidateMinSupport c) * B.card.choose k ≤
            (∑ c ∈ B.powersetCard k, db.candidateMinSupport c) * (B.card + 1).choose k := by
        linarith
      exact_mod_cast hnat'
    have hD'card : (D.erase x).card = n := by
      rw [Finset.card_erase_of_mem hxD, hcard]
      omega
    have hD'disj : Disjoint (D.erase x) (insert x B) := by
      rw [Finset.disjoint_left]
      intro z hz
      obtain ⟨hzx, hzD⟩ := Finset.mem_erase.mp hz
      rw [Finset.mem_insert]
      rintro (rfl | hzB)
      · exact hzx rfl
      · exact Finset.disjoint_left.mp hdisj hzD hzB
    have hD'drop : ∀ z ∈ D.erase x, ∀ y ∈ insert x B, db.itemSupport z ≤ db.itemSupport y := by
      intro z hz y hy
      have hzD := (Finset.mem_erase.mp hz).2
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact hxmax z hzD
      · exact hdrop' z hzD y hyB
    have hrec := ih (D.erase x) (insert x B) hD'card hD'disj
      (by rw [Finset.card_insert_of_notMem hxB]; omega) hD'drop
    have hunion : (D.erase x) ∪ (insert x B) = D ∪ B := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hzx : z = x
      · subst hzx
        simp [hxD]
      · simp [hzx]
    rw [hunion] at hrec
    exact hrec.trans hstep

/-- **Average Per-Candidate Scan Monotonicity in `min_sup`** (Sections 6.4 and 7 of
`arXiv:1403.3948`): raising `min_sup` from `θ₁` to `θ₂` increases (or keeps equal) the average
per-candidate scan count over `powersetCard k (L₁(θ))`. -/
public theorem TransactionDB.levelAvgScans_frequentItems_mono_minSup
    (db : TransactionDB Tid Item) {θ₁ θ₂ k : ℕ} (hθ : θ₁ ≤ θ₂) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (db.frequentItems θ₂).card) :
    db.levelAvgScans ((db.frequentItems θ₁).powersetCard k) ≤
      db.levelAvgScans ((db.frequentItems θ₂).powersetCard k) := by
  refine levelAvgScans_powersetCard_le_of_lower_sdiff db (db.frequentItems_anti_minSup hθ)
    hk1 hk2 ?_
  intro x hx y hy
  rw [Finset.mem_sdiff, TransactionDB.mem_frequentItems, TransactionDB.mem_frequentItems] at hx
  rw [TransactionDB.mem_frequentItems] at hy
  have hxlt : db.itemSupport x < θ₂ := by
    by_contra hge
    exact hx.2 ⟨hx.1.1, by omega⟩
  omega

/-- **Relative Scan-Reduction Rate Monotonicity in `min_sup`** (Sections 6.4 and 7 of
`arXiv:1403.3948`): raising `min_sup` from `θ₁` to `θ₂` decreases (or keeps equal) the relative
scan-reduction rate on `C_k(θ) = powersetCard k (L₁(θ))`. -/
public theorem TransactionDB.levelReductionRate_frequentItems_anti_minSup
    (db : TransactionDB Tid Item) {θ₁ θ₂ k : ℕ} (hθ : θ₁ ≤ θ₂) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (db.frequentItems θ₂).card) :
    db.levelReductionRate ((db.frequentItems θ₂).powersetCard k) ≤
      db.levelReductionRate ((db.frequentItems θ₁).powersetCard k) := by
  rw [db.levelReductionRate_eq_sub_avgScans_div, db.levelReductionRate_eq_sub_avgScans_div]
  have havg := db.levelAvgScans_frequentItems_mono_minSup hθ hk1 hk2
  have hdiv :
      db.levelAvgScans ((db.frequentItems θ₁).powersetCard k) / (db.tids.card : ℚ) ≤
        db.levelAvgScans ((db.frequentItems θ₂).powersetCard k) / (db.tids.card : ℚ) :=
    div_le_div_of_nonneg_right havg (Nat.cast_nonneg _)
  linarith

/-- Loop-level anti-monotonicity in `min_sup`: when `θ₁ ≤ θ₂`, Original time, Improved time,
and total absolute scan savings `origTime - imprTime` are all monotonically non-increasing in
`min_sup` for any monotone sound-and-complete candidate generator. -/
private theorem aprioriLoopM_times_and_savings_anti_minSup
    (db : TransactionDB Tid Item) {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂)
    (cg₁ cg₂ : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (hsound₁ : ∀ j ≥ 2, cg₁ j (db.frequentKItemsets θ₁ (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp₁ : ∀ j ≥ 2, db.frequentKItemsets θ₁ j ⊆ cg₁ j (db.frequentKItemsets θ₁ (j - 1)))
    (hsound₂ : ∀ j ≥ 2, cg₂ j (db.frequentKItemsets θ₂ (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp₂ : ∀ j ≥ 2, db.frequentKItemsets θ₂ j ⊆ cg₂ j (db.frequentKItemsets θ₂ (j - 1)))
    (hsub : ∀ j ≥ 2, cg₂ j (db.frequentKItemsets θ₂ (j - 1)) ⊆
      cg₁ j (db.frequentKItemsets θ₁ (j - 1))) :
    ∀ (fuel k : ℕ), 2 ≤ k →
      (db.originalAprioriLoopM θ₂ cg₂ k fuel (db.frequentKItemsets θ₂ (k - 1))).time ≤
          (db.originalAprioriLoopM θ₁ cg₁ k fuel (db.frequentKItemsets θ₁ (k - 1))).time ∧
        (db.improvedAprioriLoopM θ₂ cg₂ k fuel (db.frequentKItemsets θ₂ (k - 1))).time ≤
          (db.improvedAprioriLoopM θ₁ cg₁ k fuel (db.frequentKItemsets θ₁ (k - 1))).time ∧
        (db.originalAprioriLoopM θ₂ cg₂ k fuel (db.frequentKItemsets θ₂ (k - 1))).time -
            (db.improvedAprioriLoopM θ₂ cg₂ k fuel (db.frequentKItemsets θ₂ (k - 1))).time ≤
          (db.originalAprioriLoopM θ₁ cg₁ k fuel (db.frequentKItemsets θ₁ (k - 1))).time -
            (db.improvedAprioriLoopM θ₁ cg₁ k fuel (db.frequentKItemsets θ₁ (k - 1))).time
  | 0, _, _ => by
    simp [db.originalAprioriLoopM_zero_time, db.improvedAprioriLoopM_zero_time]
  | fuel + 1, k, hk => by
    by_cases hE₂ : db.frequentKItemsets θ₂ (k - 1) = ∅
    · rw [hE₂, db.originalAprioriLoopM_empty_time, db.improvedAprioriLoopM_empty_time]
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · have hE₁ : db.frequentKItemsets θ₁ (k - 1) ≠ ∅ := by
        intro h1
        apply hE₂
        exact Finset.subset_empty.mp (h1 ▸ db.frequentKItemsets_anti_minSup hθ)
      rw [db.originalAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hE₂,
        db.originalAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hE₁,
        db.improvedAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hE₂,
        db.improvedAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hE₁,
        db.improvedLevelM_ret_eq_originalLevelM_ret,
        db.improvedLevelM_ret_eq_originalLevelM_ret]
      have hL₁ : (db.originalLevelM θ₁ (cg₁ k (db.frequentKItemsets θ₁ (k - 1)))).ret =
          db.frequentKItemsets θ₁ k := by
        rw [db.originalLevelM_ret]
        ext c
        rw [Finset.mem_filter, TransactionDB.mem_frequentKItemsets]
        exact ⟨fun ⟨h1, h2⟩ ↦
            let h := Finset.mem_powersetCard.mp (hsound₁ k hk h1)
            ⟨h.1, h.2, h2⟩,
          fun ⟨h1, h2, h3⟩ ↦
            ⟨hcomp₁ k hk (TransactionDB.mem_frequentKItemsets.mpr ⟨h1, h2, h3⟩), h3⟩⟩
      have hL₂ : (db.originalLevelM θ₂ (cg₂ k (db.frequentKItemsets θ₂ (k - 1)))).ret =
          db.frequentKItemsets θ₂ k := by
        rw [db.originalLevelM_ret]
        ext c
        rw [Finset.mem_filter, TransactionDB.mem_frequentKItemsets]
        exact ⟨fun ⟨h1, h2⟩ ↦
            let h := Finset.mem_powersetCard.mp (hsound₂ k hk h1)
            ⟨h.1, h.2, h2⟩,
          fun ⟨h1, h2, h3⟩ ↦
            ⟨hcomp₂ k hk (TransactionDB.mem_frequentKItemsets.mpr ⟨h1, h2, h3⟩), h3⟩⟩
      rw [hL₁, hL₂]
      have hnext := aprioriLoopM_times_and_savings_anti_minSup db hθ cg₁ cg₂
        hsound₁ hcomp₁ hsound₂ hcomp₂ hsub fuel (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hnext
      have hsubk := hsub k hk
      have horig := db.originalLevelM_time_mono_candidates (minSup := θ₁) hsubk
      rw [db.originalLevelM_time, db.originalLevelM_time] at horig
      have horig' : (db.originalLevelM θ₂ (cg₂ k (db.frequentKItemsets θ₂ (k - 1)))).time ≤
          (db.originalLevelM θ₁ (cg₁ k (db.frequentKItemsets θ₁ (k - 1)))).time := by
        rw [db.originalLevelM_time, db.originalLevelM_time]
        exact horig
      have himpr' : (db.improvedLevelM θ₂ (cg₂ k (db.frequentKItemsets θ₂ (k - 1)))).time ≤
          (db.improvedLevelM θ₁ (cg₁ k (db.frequentKItemsets θ₁ (k - 1)))).time := by
        rw [db.improvedLevelM_time, db.improvedLevelM_time]
        exact Finset.sum_le_sum_of_subset hsubk
      have hsav' :
          (db.originalLevelM θ₂ (cg₂ k (db.frequentKItemsets θ₂ (k - 1)))).time -
              (db.improvedLevelM θ₂ (cg₂ k (db.frequentKItemsets θ₂ (k - 1)))).time ≤
            (db.originalLevelM θ₁ (cg₁ k (db.frequentKItemsets θ₁ (k - 1)))).time -
              (db.improvedLevelM θ₁ (cg₁ k (db.frequentKItemsets θ₁ (k - 1)))).time := by
        rw [← db.levelScanSavings_eq_time_sub, ← db.levelScanSavings_eq_time_sub]
        exact db.levelScanSavings_mono_candidates hsubk
      have hle_lvl1 := db.improvedLevelM_time_le_originalLevelM_time θ₁
        (cg₁ k (db.frequentKItemsets θ₁ (k - 1)))
      have hle_lvl2 := db.improvedLevelM_time_le_originalLevelM_time θ₂
        (cg₂ k (db.frequentKItemsets θ₂ (k - 1)))
      have hle_rec1 := db.improvedAprioriLoopM_time_le_original θ₁ cg₁ (k + 1) fuel
        (db.frequentKItemsets θ₁ k)
      have hle_rec2 := db.improvedAprioriLoopM_time_le_original θ₂ cg₂ (k + 1) fuel
        (db.frequentKItemsets θ₂ k)
      refine ⟨add_le_add horig' hnext.1, add_le_add himpr' hnext.2.1, ?_⟩
      omega

/-- Joint anti-monotonicity bundle for pruned Apriori loop times and savings in `min_sup`. -/
private theorem prunedAprioriLoopM_anti_minSup (db : TransactionDB Tid Item)
    {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    (db.originalAprioriLoopM θ₂ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₂ 1)).time ≤
      (db.originalAprioriLoopM θ₁ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₁ 1)).time ∧
    (db.improvedAprioriLoopM θ₂ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₂ 1)).time ≤
      (db.improvedAprioriLoopM θ₁ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₁ 1)).time ∧
    (db.originalAprioriLoopM θ₂ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₂ 1)).time -
      (db.improvedAprioriLoopM θ₂ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₂ 1)).time ≤
    (db.originalAprioriLoopM θ₁ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₁ 1)).time -
      (db.improvedAprioriLoopM θ₁ (fun k prevL ↦ aprioriCandidates prevL k) 2 db.items.card
        (db.frequentKItemsets θ₁ 1)).time :=
  aprioriLoopM_times_and_savings_anti_minSup db hθ
    (fun k prevL ↦ aprioriCandidates prevL k)
    (fun k prevL ↦ aprioriCandidates prevL k)
    (fun j _ ↦ (db.aprioriCandidates_subset_powersetCard_frequentItems θ₁ j).trans
      (Finset.powersetCard_mono (db.frequentItems_subset_items θ₁)))
    (fun _ hj ↦ db.frequentKItemsets_subset_aprioriCandidates θ₁ hj)
    (fun j _ ↦ (db.aprioriCandidates_subset_powersetCard_frequentItems θ₂ j).trans
      (Finset.powersetCard_mono (db.frequentItems_subset_items θ₂)))
    (fun _ hj ↦ db.frequentKItemsets_subset_aprioriCandidates θ₂ hj)
    (fun _ _ ↦ aprioriCandidates_mono (db.frequentKItemsets_anti_minSup hθ))
    db.items.card 2 (le_refl 2)

/-- Raising `min_sup` never increases Original Apriori's total transaction-scan count. -/
public theorem TransactionDB.originalAprioriM_time_anti_minSup (db : TransactionDB Tid Item)
    {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    (db.originalAprioriM θ₂).time ≤ (db.originalAprioriM θ₁).time := by
  rw [db.originalAprioriM_time_eq, db.originalAprioriM_time_eq]
  exact Nat.add_le_add_left (prunedAprioriLoopM_anti_minSup db hθ).1 _

/-- Raising `min_sup` never increases Improved Apriori's total transaction-scan count. -/
public theorem TransactionDB.improvedAprioriM_time_anti_minSup (db : TransactionDB Tid Item)
    {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    (db.improvedAprioriM θ₂).time ≤ (db.improvedAprioriM θ₁).time := by
  rw [db.improvedAprioriM_time_eq, db.improvedAprioriM_time_eq]
  exact Nat.add_le_add_left (prunedAprioriLoopM_anti_minSup db hθ).2.1 _

/-- **Total Absolute Scan-Gap Monotonicity in `min_sup`** (Sections 6.4 and 7 of
`arXiv:1403.3948`): raising `min_sup` from `θ₁` to `θ₂` decreases (or keeps equal) the total
absolute transaction-scan gap between Original and Improved Apriori. -/
public theorem TransactionDB.aprioriM_savings_anti_minSup (db : TransactionDB Tid Item)
    {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    (db.originalAprioriM θ₂).time - (db.improvedAprioriM θ₂).time ≤
      (db.originalAprioriM θ₁).time - (db.improvedAprioriM θ₁).time := by
  rw [db.originalAprioriM_time_eq, db.improvedAprioriM_time_eq,
    db.originalAprioriM_time_eq, db.improvedAprioriM_time_eq]
  have h1 := (prunedAprioriLoopM_anti_minSup db hθ).2.2
  omega

/-- Same total absolute scan-gap anti-monotonicity in `min_sup` for the Section 6.3 unpruned
variant. -/
public theorem TransactionDB.unprunedAprioriM_savings_anti_minSup (db : TransactionDB Tid Item)
    {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    (db.originalUnprunedAprioriM θ₂).time - (db.improvedUnprunedAprioriM θ₂).time ≤
      (db.originalUnprunedAprioriM θ₁).time - (db.improvedUnprunedAprioriM θ₁).time := by
  rw [db.originalUnprunedAprioriM_time_eq, db.improvedUnprunedAprioriM_time_eq,
    db.originalUnprunedAprioriM_time_eq, db.improvedUnprunedAprioriM_time_eq]
  have h := aprioriLoopM_times_and_savings_anti_minSup db hθ
    (fun k _ ↦ unprunedCandidates (db.frequentItems θ₁) k)
    (fun k _ ↦ unprunedCandidates (db.frequentItems θ₂) k)
    (fun j _ ↦ by
      rw [unprunedCandidates_eq]
      exact Finset.powersetCard_mono (db.frequentItems_subset_items θ₁))
    (fun j _ ↦ db.frequentKItemsets_subset_unprunedCandidates θ₁ j)
    (fun j _ ↦ by
      rw [unprunedCandidates_eq]
      exact Finset.powersetCard_mono (db.frequentItems_subset_items θ₂))
    (fun j _ ↦ db.frequentKItemsets_subset_unprunedCandidates θ₂ j)
    (fun j _ ↦ by
      rw [unprunedCandidates_eq, unprunedCandidates_eq]
      exact Finset.powersetCard_mono (db.frequentItems_anti_minSup hθ))
    db.items.card 2 (le_refl 2)
  have h1 := h.2.2
  simp only [Nat.reduceSub] at h1
  omega

/-! ### Combinatorial candidate-explosion bounds (Section 5) -/

/-- Exact verification of Section 5 of `arXiv:1403.3948`: `10⁴` frequent 1-itemsets generate
`C(10⁴, 2) = 49,995,000 > 10⁷` candidate 2-itemsets. -/
public theorem card_two_itemset_candidates_ten_thousand :
    (10 ^ 4).choose 2 = 49995000 ∧ 10 ^ 7 < (10 ^ 4).choose 2 := by
  have h : (10 ^ 4).choose 2 = 49995000 := by
    rw [Nat.choose_two_right]
    norm_num
  exact ⟨h, by omega⟩

/-- Exact cardinality of `aprioriCandidates L₁ 2` for `L₁ = (db.frequentItems minSup).image`:
every pair of distinct frequent items forms a candidate 2-itemset, so `|C₂| = C(|L₁|, 2)`. -/
public theorem TransactionDB.card_aprioriCandidates_two (db : TransactionDB Tid Item)
    (minSup : ℕ) :
    (aprioriCandidates (db.frequentKItemsets minSup 1) 2).card =
      (db.frequentItems minSup).card.choose 2 := by
  have hEq : aprioriCandidates (db.frequentKItemsets minSup 1) 2 =
      (db.frequentItems minSup).powersetCard 2 := by
    apply Finset.Subset.antisymm
    · exact db.aprioriCandidates_subset_powersetCard_frequentItems minSup 2
    · intro c hc
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hc
      rw [mem_aprioriCandidates]
      refine ⟨?_, hcard, ?_⟩
      · intro x hx
        refine Finset.mem_biUnion.mpr ⟨{x}, ?_, Finset.mem_singleton_self x⟩
        rw [db.frequentKItemsets_one_eq_image_frequentItems]
        exact Finset.mem_image_of_mem singleton (hsub hx)
      · intro s hs
        obtain ⟨hssub, hscard⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hscard
        rw [db.frequentKItemsets_one_eq_image_frequentItems]
        exact Finset.mem_image_of_mem singleton (hsub (hssub (Finset.mem_singleton_self x)))
  rw [hEq, Finset.card_powersetCard]

/-- **Exponential Pattern Blowup** (Section 5 of `arXiv:1403.3948`): if `db` contains a frequent
itemset `S`, then all `2 ^ |S| - 1` nonempty subsets of `S` are frequent and must be discovered
by any complete frequent-itemset mining algorithm. -/
public theorem TransactionDB.card_frequentItemsets_ge_two_pow_sub_one
    {db : TransactionDB Tid Item} {minSup : ℕ} {S : Finset Item}
    (hS : db.IsFrequent minSup S) :
    2 ^ S.card - 1 ≤ (db.frequentItemsets minSup).card := by
  have hsub : S.powerset.filter Finset.Nonempty ⊆ db.frequentItemsets minSup := by
    intro X hX
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    have hXf := TransactionDB.isFrequent_iff.mp (db.isFrequent_of_subset hS hX.1)
    exact TransactionDB.mem_frequentItemsets.mpr ⟨hXf.1, hX.2, hXf.2⟩
  have hfilt : S.powerset.filter Finset.Nonempty = S.powerset.erase ∅ := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_comm]
  have hcard : (S.powerset.filter Finset.Nonempty).card = 2 ^ S.card - 1 := by
    rw [hfilt, Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]
  exact hcard ▸ Finset.card_le_card hsub

/-- Section 5 benchmark specialization (`n = 100`): a frequent 100-itemset forces at least
`2 ^ 100 - 1` nonempty frequent itemsets. -/
public theorem TransactionDB.card_frequentItemsets_ge_of_card_hundred
    {db : TransactionDB Tid Item} {minSup : ℕ} {S : Finset Item}
    (hS : db.IsFrequent minSup S) (hcard : S.card = 100) :
    2 ^ 100 - 1 ≤ (db.frequentItemsets minSup).card := by
  simpa [hcard] using db.card_frequentItemsets_ge_two_pow_sub_one hS

end ScanComplexity

end Papers.arxiv_1403_3948
