module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kartzow, "The field of the Reals
   and the Random Graph are not Finite-Word Ordinal-Automatic", arXiv:1410.5197,
   https://arxiv.org/abs/1410.5197. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_5197.GrowthRateAux

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Principal

/-!
# High-Order Prefix Arithmetic and Case-1 Gap Reduction for Growth Rates

Provides the high-order prefix decomposition `hiPrefix`, `badSet` (the finite set of support
positions outside `U`), the two `U`-preservation lemmas (`mem_ordNbhdSet_of_coeff_decrease` and
`shift_mem_ordNbhdSet_of_ge_betaTrunc`), and Case 1 (`step_case1_large_coeff_gap`) of
Proposition `prop:RelativeGrowthsOrdinalAutomatic` (`main.tex:762-792`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w

public section

/-! ### Support Positions Outside `U` -/

/-- The finite set `supp(v) \ U` of support positions of `v` lying outside `U`. -/
noncomputable def badSet {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) (U : Set Ordinal.{u}) : Finset Ordinal.{u} := by
  classical
  exact v.supp.filter (· ∉ U)

theorem mem_badSet_iff {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {v : FinOrdinalWord α Γ} {U : Set Ordinal.{u}} {ξ : Ordinal.{u}} :
    ξ ∈ badSet v U ↔ ξ ∈ v.supp ∧ ξ ∉ U := by
  classical
  simp [badSet]

/-! ### High-Order Prefix Helpers -/

/-- The high-order part `β_{\sim K} + ∑_{j = n+1}^K ω^j · b_j` of an ordinal `β`. -/
noncomputable def hiPrefix (β : Ordinal.{u}) (K n : ℕ) : Ordinal.{u} :=
  ordTrunc β K + ordPoly (fun j => if n < j then ordCoeff β j else 0) K

theorem ordPoly_split_at (c : ℕ → ℕ) {K n : ℕ} (hnK : n ≤ K) :
    ordPoly.{u} c K =
      ordPoly.{u} (fun j => if n < j then c j else 0) K + ordPoly.{u} c n := by
  induction K with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnK
    subst hn0
    simp [ordPoly_zero]
  | succ K ih =>
    rcases eq_or_lt_of_le hnK with rfl | hlt
    · have hzero : ordPoly.{u} (fun j => if K + 1 < j then c j else 0) (K + 1) = 0 := by
        have : ordPoly.{u} (fun j => if K + 1 < j then c j else 0) (K + 1) =
            ordPoly.{u} (fun _ => 0) (K + 1) := by
          rw [ordPoly_eq_iff]; intro j hj; simp [Nat.not_lt.mpr hj]
        rw [this]
        clear this
        generalize K + 1 = m
        induction m with
        | zero => simp [ordPoly_zero]
        | succ m ih' => simp [ordPoly_succ, ih']
      rw [hzero, zero_add]
    · have hnK' : n ≤ K := Nat.lt_succ_iff.mp hlt
      rw [ordPoly_succ c K, ordPoly_succ _ K]
      simp only [hlt, ↓reduceIte]
      rw [add_assoc, ← ih hnK']

theorem ordPoly_hi_dvd (c : ℕ → ℕ) (K n : ℕ) :
    Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) ∣
      ordPoly.{u} (fun j => if n < j then c j else 0) K := by
  induction K with
  | zero =>
    simp only [ordPoly_zero, Nat.not_lt_zero, ↓reduceIte, Nat.cast_zero]
    exact dvd_zero _
  | succ K ih =>
    rw [ordPoly_succ]
    by_cases h : n < K + 1
    · simp only [h, ↓reduceIte]
      have hdvd1 : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) ∣
          Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
        Ordinal.opow_dvd_opow Ordinal.omega0 (by exact_mod_cast h)
      obtain ⟨q₁, hq₁⟩ := hdvd1
      obtain ⟨q₂, hq₂⟩ := ih
      refine ⟨q₁ * (c (K + 1) : Ordinal.{u}) + q₂, ?_⟩
      rw [mul_add, ← mul_assoc, ← hq₁, ← hq₂]
    · simp only [h, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
      exact ih

theorem hiPrefix_add_tail (β : Ordinal.{u}) {K n : ℕ} (hnK : n ≤ K) :
    hiPrefix β K n + ordPoly (ordCoeff β) n = β := by
  unfold hiPrefix
  rw [add_assoc, ← ordPoly_split_at (ordCoeff β) hnK, ordTrunc_add_ordPoly]

theorem hiPrefix_add_omegaPow_succ_eq (β : Ordinal.{u}) (K n a : ℕ) :
    (hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (a : Ordinal.{u})) +
      Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) =
      hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
  rw [add_assoc]
  congr 1
  have hlt : Ordinal.omega0 ^ (n : Ordinal.{u}) * (a : Ordinal.{u}) <
      Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 a)
      (Ordinal.opow_pos _ Ordinal.omega0_pos)
  exact (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp
    (Ordinal.isPrincipal_add_omega0_opow _)) _ hlt

theorem ordPoly_eq_hi_add_term (c : ℕ → ℕ) (n : ℕ) :
    ordPoly.{u} c n =
      Ordinal.omega0 ^ (n : Ordinal.{u}) * (c n : Ordinal.{u}) +
        (if 0 < n then ordPoly.{u} c (n - 1) else 0) := by
  cases n with
  | zero => simp [ordPoly_zero]
  | succ n => simp [ordPoly_succ]

theorem ordPoly_tail_lt (c : ℕ → ℕ) (n : ℕ) :
    (if 0 < n then ordPoly.{u} c (n - 1) else 0) <
      Ordinal.omega0 ^ (n : Ordinal.{u}) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    exact ordPoly_lt c n

theorem ordTrunc_and_hi_coeffs_of_mem_Ico {β ζ : Ordinal.{u}} {K n : ℕ} (hnK : n ≤ K)
    (h1 : hiPrefix β K n ≤ ζ)
    (h2 : ζ < hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) :
    ordTrunc ζ K = ordTrunc β K ∧
    ∀ j, n < j → j ≤ K → ordCoeff ζ j = ordCoeff β j := by
  set r := ζ - hiPrefix β K n
  have hζeq : hiPrefix β K n + r = ζ := Ordinal.add_sub_cancel_of_le h1
  have hr_lt : r < Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) :=
    lt_of_add_lt_add_left (by rw [hζeq]; exact h2)
  have hr_lt_K : r < Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
    hr_lt.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos
      (by exact_mod_cast Nat.succ_le_succ hnK))
  have hhi_lt_K : ordPoly.{u} (fun j => if n < j then ordCoeff β j else 0) K + r <
      Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
    Ordinal.isPrincipal_add_omega0_opow _ (ordPoly_lt _ K) hr_lt_K
  obtain ⟨q, hq⟩ := ordTrunc_dvd β K
  have hζ_decomp : ζ =
      Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) * q +
        (ordPoly.{u} (fun j => if n < j then ordCoeff β j else 0) K + r) := by
    rw [← add_assoc, ← hq]; exact hζeq.symm
  have htr : ordTrunc ζ K = ordTrunc β K := by
    rw [hζ_decomp, ordTrunc_add_lt hhi_lt_K, ← hq]
  refine ⟨htr, fun j hnj hjK => ?_⟩
  have hpoly_r : r = ordPoly.{u} (ordCoeff r) n := by
    have htr_r : ordTrunc r n = 0 := by
      have h0 : r = Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * 0 + r := by simp
      conv_lhs => rw [h0]
      rw [ordTrunc_add_lt hr_lt, mul_zero]
    have h := ordTrunc_add_ordPoly r n
    rw [htr_r, zero_add] at h
    exact h.symm
  let c' : ℕ → ℕ := fun i => if n < i then ordCoeff β i else ordCoeff r i
  have hpoly_eq : ordPoly.{u} (fun i => if n < i then ordCoeff β i else 0) K + r =
      ordPoly.{u} c' K := by
    rw [ordPoly_split_at c' hnK, hpoly_r]
    congr 1
    · rw [ordPoly_eq_iff]; intro i _; by_cases hi : n < i <;> simp [c', hi]
    · rw [ordPoly_eq_iff]; intro i hi; simp [c', Nat.not_lt.mpr hi]
  rw [hpoly_eq] at hζ_decomp
  rw [hζ_decomp, ordCoeff_of_decomp hjK]
  simp [c', hnj]

theorem ordCoeff_ge_of_hiPrefix_add_le {β ζ : Ordinal.{u}} {K n a : ℕ} (hnK : n ≤ K)
    (h1 : hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (a : Ordinal.{u}) ≤ ζ)
    (h2 : ζ < hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) :
    a ≤ ordCoeff ζ n := by
  obtain ⟨htr, hhi⟩ := ordTrunc_and_hi_coeffs_of_mem_Ico hnK ((ord_le_add_right _ _).trans h1) h2
  have hhi_eq : hiPrefix ζ K n = hiPrefix β K n := by
    unfold hiPrefix
    rw [htr]
    congr 1
    rw [ordPoly_eq_iff]
    intro j hj
    by_cases hnj : n < j
    · simp [hnj, hhi j hnj hj]
    · simp [hnj]
  by_contra hlt
  have hlt' : ordCoeff ζ n < a := not_le.mp hlt
  have hsucc : ordCoeff ζ n + 1 ≤ a := Nat.succ_le_of_lt hlt'
  have hζ_lt : ζ < hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (a : Ordinal.{u}) := by
    rw [← hiPrefix_add_tail ζ hnK, hhi_eq, ordPoly_eq_hi_add_term (ordCoeff ζ) n, ← add_assoc]
    calc hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (ordCoeff ζ n : Ordinal.{u}) +
            (if 0 < n then ordPoly (ordCoeff ζ) (n - 1) else 0)
        < hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (ordCoeff ζ n : Ordinal.{u}) +
            Ordinal.omega0 ^ (n : Ordinal.{u}) :=
          add_lt_add_right (ordPoly_tail_lt (ordCoeff ζ) n) _
      _ = hiPrefix β K n +
            Ordinal.omega0 ^ (n : Ordinal.{u}) * ((ordCoeff ζ n + 1 : ℕ) : Ordinal.{u}) := by
          rw [add_assoc, Nat.cast_add, Nat.cast_one, mul_add_one]
      _ ≤ hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (a : Ordinal.{u}) :=
          add_le_add_right (mul_le_mul_right (by exact_mod_cast hsucc) _) _
  exact not_lt_of_ge h1 hζ_lt

theorem hiPrefix_add_le_of_ordCoeff_ge {β ζ : Ordinal.{u}} {K n a : ℕ} (hnK : n ≤ K)
    (htr : ordTrunc ζ K = ordTrunc β K)
    (hhi : ∀ j, n < j → j ≤ K → ordCoeff ζ j = ordCoeff β j)
    (ha : a ≤ ordCoeff ζ n) :
    hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) * (a : Ordinal.{u}) ≤ ζ := by
  have hhi_eq : hiPrefix ζ K n = hiPrefix β K n := by
    unfold hiPrefix
    rw [htr]
    congr 1
    rw [ordPoly_eq_iff]
    intro j hj
    by_cases hnj : n < j
    · simp [hnj, hhi j hnj hj]
    · simp [hnj]
  rw [← hiPrefix_add_tail ζ hnK, hhi_eq, ordPoly_eq_hi_add_term (ordCoeff ζ) n, ← add_assoc]
  exact (add_le_add_right (mul_le_mul_right (by exact_mod_cast ha) _) _).trans
    (ord_le_add_right _ _)

theorem lt_hiPrefix_add_omegaPow_succ {β ζ : Ordinal.{u}} {K n : ℕ} (hnK : n ≤ K)
    (htr : ordTrunc ζ K = ordTrunc β K)
    (hhi : ∀ j, n < j → j ≤ K → ordCoeff ζ j = ordCoeff β j) :
    ζ < hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
  have hhi_eq : hiPrefix ζ K n = hiPrefix β K n := by
    unfold hiPrefix
    rw [htr]
    congr 1
    rw [ordPoly_eq_iff]
    intro j hj
    by_cases hnj : n < j
    · simp [hnj, hhi j hnj hj]
    · simp [hnj]
  rw [← hiPrefix_add_tail ζ hnK, hhi_eq]
  exact add_lt_add_right (ordPoly_lt _ n) _

/-! ### `U`-Preservation Lemmas -/

/-- `U`-preservation under a strict decrease of the `ω^n`-coefficient inside an `X`-empty gap
`[ε₁, ε₂)`. -/
theorem mem_ordNbhdSet_of_coeff_decrease {X : Set Ordinal.{u}} {α β ζ ζ' : Ordinal.{u}}
    {K n : ℕ} (hnK : n ≤ K)
    (hX_empty : ∀ η ∈ X ∪ {α},
      ¬ (hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) *
            ((ordCoeff β n + 1 - K : ℕ) : Ordinal.{u}) ≤ η ∧
        η < hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})))
    (hζU : ζ ∈ ordNbhdSet K X α)
    (hζ'_lt : ζ' < α)
    (hζ_tr : ordTrunc ζ K = ordTrunc β K)
    (hζ_hi : ∀ j, n < j → j ≤ K → ordCoeff ζ j = ordCoeff β j)
    (hζ'_tr : ordTrunc ζ' K = ordTrunc β K)
    (hζ'_hi : ∀ j, n < j → j ≤ K → ordCoeff ζ' j = ordCoeff β j)
    (hζ'_n_ge : ordCoeff β n + 1 - K ≤ ordCoeff ζ' n)
    (hζ'_n_lt : ordCoeff ζ' n < ordCoeff ζ n)
    (hζ'_lo : ∀ i < n, ordCoeff ζ' i = ordCoeff ζ i) :
    ζ' ∈ ordNbhdSet K X α := by
  classical
  obtain ⟨⟨η, hη, hζη⟩, _⟩ := mem_ordNbhdSet_iff.mp hζU
  refine mem_ordNbhdSet_iff.mpr ⟨⟨η, hη, ?_⟩, hζ'_lt⟩
  rw [mem_ordNbhd_iff]
  have hcoeff_le : ∀ j ≤ K, ordCoeff ζ' j ≤ ordCoeff ζ j := by
    intro j hj
    rcases lt_trichotomy j n with hlt | rfl | hgt
    · rw [hζ'_lo j hlt]
    · exact hζ'_n_lt.le
    · rw [hζ'_hi j hgt hj, hζ_hi j hgt hj]
  have hη_not_in_gap : ∀ (_ : η ≠ 0),
      ¬ (ordTrunc η K = ordTrunc β K ∧
        (∀ j, n < j → j ≤ K → ordCoeff η j = ordCoeff β j) ∧
        ordCoeff β n + 1 - K ≤ ordCoeff η n) := by
    rintro hηne0 ⟨htr, hhi, hge⟩
    have hηXα : η ∈ X ∪ {α} := by
      rcases hη with h1 | (h2 | h3)
      · exact Or.inl h1
      · exact absurd h2 hηne0
      · exact Or.inr h3
    exact hX_empty η hηXα
      ⟨hiPrefix_add_le_of_ordCoeff_ge hnK htr hhi hge,
        lt_hiPrefix_add_omegaPow_succ hnK htr hhi⟩
  by_cases hη0 : η = 0
  · subst hη0
    rcases mem_ordNbhd_iff.mp hζη with hζ0 | ⟨htr, k, hkK, _, hgt, hlek, hltle⟩ |
        ⟨c, hc1, hcK, htr, hall⟩
    · have h0 : ordCoeff ζ n = 0 := by rw [hζ0, ordCoeff_zero]
      omega
    · have htr' : ordTrunc ζ' K = ordTrunc 0 K := hζ'_tr.trans (hζ_tr.symm.trans htr)
      have hall_le : ∀ j ≤ K, ordCoeff ζ' j ≤ K := by
        intro j hj
        rcases lt_trichotomy j k with hjk | rfl | hkj
        · exact (hcoeff_le j hj).trans (hltle j hjk)
        · exact (hcoeff_le j hj).trans (by simpa [ordCoeff_zero] using hlek)
        · exact (hcoeff_le j hj).trans (by rw [hgt j hkj hj, ordCoeff_zero]; exact Nat.zero_le _)
      by_cases hζ'0 : ζ' = 0
      · exact Or.inl hζ'0
      · right; left
        have hex : ∃ j ∈ Finset.range (K + 1), ordCoeff ζ' j ≠ ordCoeff 0 j := by
          by_contra hall
          push Not at hall
          apply hζ'0
          rw [← ordTrunc_add_ordPoly ζ' K, htr', ordTrunc_zero, zero_add]
          have h0 : ordPoly.{u} (ordCoeff ζ') K = 0 := by
            have heq :
                ordPoly.{u} (ordCoeff ζ') K = ordPoly.{u} (ordCoeff (0 : Ordinal.{u})) K := by
              rw [ordPoly_eq_iff]; intro i hi
              exact hall i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
            have hpoly0 : ordPoly.{u} (ordCoeff (0 : Ordinal.{u})) K = 0 := by
              have h := ordTrunc_add_ordPoly (0 : Ordinal.{u}) K
              rwa [ordTrunc_zero, zero_add] at h
            exact heq.trans hpoly0
          exact h0
        let S := (Finset.range (K + 1)).filter (fun j => ordCoeff ζ' j ≠ ordCoeff 0 j)
        have hSne : S.Nonempty := by
          obtain ⟨j, hj1, hj2⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
        let k' := S.max' hSne
        have hk'mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have hk'K : k' ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'mem.1)
        refine ⟨htr', k', hk'K, hk'mem.2, fun j hjk' hjK => ?_, ?_, fun i hi => ?_⟩
        · by_contra hne'
          have hjmem : j ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjK), hne'⟩
          exact not_lt_of_ge (Finset.le_max' S j hjmem) hjk'
        · rw [ordCoeff_zero, zero_add]; exact hall_le k' hk'K
        · exact hall_le i (hi.le.trans hk'K)
    · right; right
      exact ⟨c, hc1, hcK, hζ'_tr.trans (hζ_tr.symm.trans htr),
        fun i hi => (hcoeff_le i hi).trans (hall i hi)⟩
  · rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, k, hkK, hne, hgt, hlek, hltle⟩ |
        ⟨c, hc1, hcK, htr, hall⟩
    · exact absurd ⟨hζ_tr, hζ_hi, hζ'_n_ge.trans hζ'_n_lt.le⟩ (hη_not_in_gap hη0)
    · have htr' : ordTrunc ζ' K = ordTrunc η K := hζ'_tr.trans (hζ_tr.symm.trans htr)
      rcases lt_trichotomy k n with hkn | rfl | hnk
      · exact absurd ⟨(hζ_tr.symm.trans htr).symm,
          fun j hnj hjK => (hgt j (hkn.trans hnj) hjK).symm.trans (hζ_hi j hnj hjK),
          by rw [← hgt n hkn hnK]; exact hζ'_n_ge.trans hζ'_n_lt.le⟩ (hη_not_in_gap hη0)
      · by_cases heq_n : ordCoeff ζ' k = ordCoeff η k
        · exact absurd ⟨(hζ_tr.symm.trans htr).symm,
            fun j hnj hjK => (hgt j hnj hjK).symm.trans (hζ_hi j hnj hjK),
            heq_n ▸ hζ'_n_ge⟩ (hη_not_in_gap hη0)
        · right; left
          refine ⟨htr', k, hkK, heq_n, fun j hnj hjK => ?_, ?_, fun i hi => ?_⟩
          · rw [hζ'_hi j hnj hjK, ← hζ_hi j hnj hjK, hgt j hnj hjK]
          · exact hζ'_n_lt.le.trans hlek
          · rw [hζ'_lo i hi]; exact hltle i hi
      · right; left
        refine ⟨htr', k, hkK, ?_, fun j hjk hjK => ?_, ?_, fun i hi => ?_⟩
        · rw [hζ'_hi k hnk hkK, ← hζ_hi k hnk hkK]; exact hne
        · rw [hζ'_hi j (hnk.trans hjk) hjK, ← hζ_hi j (hnk.trans hjk) hjK, hgt j hjk hjK]
        · rw [hζ'_hi k hnk hkK, ← hζ_hi k hnk hkK]; exact hlek
        · exact (hcoeff_le i (hi.le.trans hkK)).trans (hltle i hi)
    · right; right
      exact ⟨c, hc1, hcK, hζ'_tr.trans (hζ_tr.symm.trans htr),
        fun i hi => (hcoeff_le i hi).trans (hall i hi)⟩

/-- Shared `U`-preservation lemma for positions `ζ ∈ [β_{\sim K}, δ_{\sim K}) ∩ U` shifted to
`t + (ζ - β_{\sim K})` in both the countable and uncountable cofinality branches. -/
theorem shift_mem_ordNbhdSet_of_ge_betaTrunc {X : Set Ordinal.{u}}
    {α β γ δ t ζ : Ordinal.{u}} {K : ℕ}
    (hγ_le_t : ordTrunc γ K ≤ t)
    (ht_lt : t < ordTrunc β K)
    (hβ_ne : ∀ η ∈ X ∪ {0, α}, ∀ c ≤ K,
      ordTrunc β K ≠ ordTrunc η K + Ordinal.omega.{u} 1 * c)
    (hX_gap : ∀ η ∈ X, η < γ ∨ δ ≤ η)
    (hζU : ζ ∈ ordNbhdSet K X α)
    (hζ1 : ordTrunc β K ≤ ζ)
    (hζ2 : ζ < ordTrunc δ K)
    (hδα : δ ≤ α) :
    t + (ζ - ordTrunc β K) ∈ ordNbhdSet K X α := by
  obtain ⟨⟨η, hη, hζη⟩, hζα⟩ := mem_ordNbhdSet_iff.mp hζU
  have hζtr_ge : ordTrunc β K ≤ ordTrunc ζ K := by
    rw [← ordTrunc_ordTrunc β K]; exact ordTrunc_mono hζ1 K
  have hζtr_lt : ordTrunc ζ K < ordTrunc δ K := (ordTrunc_le ζ K).trans_lt hζ2
  have hη_tr_le : ordTrunc η K ≤ ordTrunc γ K := by
    rcases hη with hηX | (hη0 | hηα)
    · rcases hX_gap η hηX with hlt | hge
      · exact ordTrunc_mono hlt.le K
      · exfalso
        have hηtr_ge : ordTrunc δ K ≤ ordTrunc η K := ordTrunc_mono hge K
        have hζ_lt_η : ordTrunc ζ K < ordTrunc η K := hζtr_lt.trans_le hηtr_ge
        rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, _⟩ | ⟨c, _, _, htr, _⟩
        · exact lt_irrefl _ hζ_lt_η
        · exact hζ_lt_η.ne htr
        · exact not_lt_of_ge (htr ▸ ord_le_add_right _ _) hζ_lt_η
    · rw [hη0, ordTrunc_zero]; exact zero_le
    · exfalso
      rw [Set.mem_singleton_iff] at hηα
      have hαtr_ge : ordTrunc δ K ≤ ordTrunc η K := hηα ▸ ordTrunc_mono hδα K
      have hζ_lt_η : ordTrunc ζ K < ordTrunc η K := hζtr_lt.trans_le hαtr_ge
      rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, _⟩ | ⟨c, _, _, htr, _⟩
      · exact lt_irrefl _ hζ_lt_η
      · exact hζ_lt_η.ne htr
      · exact not_lt_of_ge (htr ▸ ord_le_add_right _ _) hζ_lt_η
  have hηtr_lt_β : ordTrunc η K < ordTrunc β K := (hη_tr_le.trans hγ_le_t).trans_lt ht_lt
  have hclause3 : ∃ c : ℕ, 1 ≤ c ∧ c ≤ K ∧
      ordTrunc ζ K = ordTrunc η K + Ordinal.omega.{u} 1 * c ∧
      ∀ i ≤ K, ordCoeff ζ i ≤ K := by
    rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, _⟩ | h3
    · exact absurd (hηtr_lt_β.trans_le hζtr_ge) (lt_irrefl _)
    · exact absurd (htr ▸ hζtr_ge) (not_le.mpr hηtr_lt_β)
    · exact h3
  obtain ⟨c, hc1, hcK, hζtr_eq, hζcoeff⟩ := hclause3
  have hβtr_lt_ζtr : ordTrunc β K < ordTrunc ζ K :=
    lt_of_le_of_ne hζtr_ge fun heq => hβ_ne η hη c hcK (heq.trans hζtr_eq)
  have hβ_lt_eta_c : ordTrunc β K < ordTrunc η K + Ordinal.omega.{u} 1 * c :=
    hζtr_eq ▸ hβtr_lt_ζtr
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hc1)
  obtain ⟨c_β, ρ_β, hc_β_le, hρ_β_lt, hβ_decomp⟩ :=
    exists_omega1_decomp hηtr_lt_β.le hβ_lt_eta_c
  have ht_ge_η : ordTrunc η K ≤ t := hη_tr_le.trans hγ_le_t
  obtain ⟨c_t, ρ_t, hc_t_le, hρ_t_lt, ht_decomp⟩ :=
    exists_omega1_decomp ht_ge_η (ht_lt.trans hβ_lt_eta_c)
  have hct_le_cβ : c_t ≤ c_β := by
    by_contra hgt
    have h1 : c_β + 1 ≤ c_t := Nat.succ_le_of_lt (not_le.mp hgt)
    have hle : ordTrunc β K < t := by
      rw [hβ_decomp, ht_decomp]
      calc ordTrunc η K + Ordinal.omega.{u} 1 * (c_β : Ordinal.{u}) + ρ_β
          < ordTrunc η K + Ordinal.omega.{u} 1 * (c_β : Ordinal.{u}) + Ordinal.omega.{u} 1 :=
            add_lt_add_right hρ_β_lt _
        _ = ordTrunc η K + Ordinal.omega.{u} 1 * ((c_β + 1 : ℕ) : Ordinal.{u}) := by
            rw [add_assoc, Nat.cast_add, Nat.cast_one, mul_add_one]
        _ ≤ ordTrunc η K + Ordinal.omega.{u} 1 * (c_t : Ordinal.{u}) :=
            add_le_add_right (mul_le_mul_right (by exact_mod_cast h1) _) _
        _ ≤ ordTrunc η K + Ordinal.omega.{u} 1 * (c_t : Ordinal.{u}) + ρ_t :=
            ord_le_add_right _ _
    exact not_lt_of_ge ht_lt.le hle
  set d := c' + 1 - c_β
  have hd1 : 1 ≤ d := by omega
  have hsub_tr : ordTrunc ζ K - ordTrunc β K = Ordinal.omega.{u} 1 * d := by
    apply add_left_cancel (a := ordTrunc β K)
    rw [Ordinal.add_sub_cancel_of_le hβtr_lt_ζtr.le, hβ_decomp, hζtr_eq,
      add_assoc (ordTrunc η K + _), omega1_add_eq_of_lt hρ_β_lt hd1, add_assoc, ← mul_add]
    congr 2
    have hnat : c_β + d = c' + 1 := by omega
    rw [← Nat.cast_add, hnat]
  have hsub_ζ : ζ - ordTrunc β K = Ordinal.omega.{u} 1 * d + ordPoly (ordCoeff ζ) K := by
    apply add_left_cancel (a := ordTrunc β K)
    rw [Ordinal.add_sub_cancel_of_le hζ1, ← add_assoc, ← hsub_tr,
      Ordinal.add_sub_cancel_of_le hβtr_lt_ζtr.le, ordTrunc_add_ordPoly]
  set c'' := c_t + d
  have hc''_ge : 1 ≤ c'' := by omega
  have hc''_le : c'' ≤ K := by omega
  have hnew_eq : t + (ζ - ordTrunc β K) =
      (ordTrunc η K + Ordinal.omega.{u} 1 * c'') + ordPoly (ordCoeff ζ) K := by
    rw [hsub_ζ, ← add_assoc, ht_decomp, add_assoc (ordTrunc η K + _),
      omega1_add_eq_of_lt hρ_t_lt hd1, add_assoc (ordTrunc η K), ← mul_add, ← Nat.cast_add]
  have hnew_lt_α : t + (ζ - ordTrunc β K) < α := by
    have hle : t + (ζ - ordTrunc β K) ≤ ordTrunc β K + (ζ - ordTrunc β K) :=
      add_le_add_left ht_lt.le _
    rw [Ordinal.add_sub_cancel_of_le hζ1] at hle
    exact hle.trans_lt hζα
  obtain ⟨q₁, hq₁⟩ := ordTrunc_dvd η K
  obtain ⟨q₂, hq₂⟩ := omegaPow_dvd_omega1.{u} (K + 1)
  have hbase_eq : ordTrunc η K + Ordinal.omega.{u} 1 * (c'' : Ordinal.{u}) =
      Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) * (q₁ + q₂ * (c'' : Ordinal.{u})) := by
    rw [mul_add, ← hq₁, ← mul_assoc, ← hq₂]
  have hnew_tr : ordTrunc (t + (ζ - ordTrunc β K)) K =
      ordTrunc η K + Ordinal.omega.{u} 1 * (c'' : Ordinal.{u}) := by
    rw [hnew_eq, hbase_eq, ordTrunc_add_lt (ordPoly_lt _ K)]
  have hnew_coeff : ∀ i ≤ K, ordCoeff (t + (ζ - ordTrunc β K)) i = ordCoeff ζ i := fun i hi => by
    rw [hnew_eq, hbase_eq, ordCoeff_of_decomp hi]
  refine mem_ordNbhdSet_iff.mpr ⟨⟨η, hη, ?_⟩, hnew_lt_α⟩
  rw [mem_ordNbhd_iff]
  refine Or.inr (Or.inr ⟨c'', hc''_ge, hc''_le, hnew_tr, fun i hi => ?_⟩)
  rw [hnew_coeff i hi]
  exact hζcoeff i hi

/-! ### Case 1 Reduction (`main.tex:762-792`) -/

/-- Case 1 of Proposition `prop:RelativeGrowthsOrdinalAutomatic`: when `β = min(badSet v U)` has a
large coefficient `ordCoeff β n ≥ K - 1` with `[ε₁, ε₂)` disjoint from `supp(E) ∪ {α}`, gap pumping
produces `w ~_E^Φ v` strictly lowering `(badSet · U).card` or its minimum element. -/
theorem step_case1_large_coeff_gap {α : Ordinal.{u}} {Q : Type w} {Γ : Type v} {ι : Type*}
    [Fintype Q] [Fintype ι] [Inhabited Γ]
    (Φ : AutomatonRelFamily Q Γ ι) (E : Finset (FinOrdinalWord α Γ))
    (v : FinOrdinalWord α Γ)
    (hbad : (badSet v (ordNbhdSet (growthK Q ι) (wordSetSupp E : Set Ordinal.{u}) α)).Nonempty)
    {n : ℕ} (hnK : n ≤ growthK Q ι)
    (hbn : growthK Q ι - 1 ≤ ordCoeff
      ((badSet v (ordNbhdSet (growthK Q ι) (wordSetSupp E : Set Ordinal.{u}) α)).min' hbad) n)
    (hgap_empty : ∀ η ∈ (wordSetSupp E : Set Ordinal.{u}) ∪ {α},
      let K := growthK Q ι
      let β := (badSet v (ordNbhdSet K (wordSetSupp E : Set Ordinal.{u}) α)).min' hbad
      ¬ (hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) *
            ((ordCoeff β n + 1 - K : ℕ) : Ordinal.{u}) ≤ η ∧
        η < hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}))) :
    let K := growthK Q ι
    let U := ordNbhdSet K (wordSetSupp E : Set Ordinal.{u}) α
    ∃ w : FinOrdinalWord α Γ,
      Indistinguishable (Φ.toRelSpecs α) (E : Set _) v w ∧
      ((badSet w U).card < (badSet v U).card ∨
        ((badSet w U).card = (badSet v U).card ∧
          ∃ h : (badSet w U).Nonempty, (badSet w U).min' h < (badSet v U).min' hbad)) := by
  classical
  set K := growthK Q ι
  set U := ordNbhdSet K (wordSetSupp E : Set Ordinal.{u}) α
  set badV := badSet v U
  set β := badV.min' hbad
  have hβ_mem : β ∈ badV := Finset.min'_mem badV hbad
  have hβ_supp : β ∈ v.supp := (mem_badSet_iff.mp hβ_mem).1
  have hβ_lt_α : β < α := v.lt_of_mem_supp hβ_supp
  have hβ_min : ∀ ξ ∈ v.supp, ξ < β → ξ ∈ U := by
    intro ξ hξ hlt
    by_contra hnotU
    exact not_lt_of_ge (Finset.min'_le badV ξ (mem_badSet_iff.mpr ⟨hξ, hnotU⟩)) hlt
  have hK1 : 1 ≤ K := (two_le_growthK Q ι).trans' (by omega)
  set ε₁ := hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) *
    ((ordCoeff β n + 1 - K : ℕ) : Ordinal.{u})
  set ε₂ := hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})
  have hε₂_eq : ε₁ + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) = ε₂ :=
    hiPrefix_add_omegaPow_succ_eq β K n (ordCoeff β n + 1 - K)
  have hε₁_le_β : ε₁ ≤ β :=
    hiPrefix_add_le_of_ordCoeff_ge hnK rfl (fun _ _ _ => rfl) (by omega)
  have hβ_lt_ε₂ : β < ε₂ := lt_hiPrefix_add_omegaPow_succ hnK rfl (fun _ _ _ => rfl)
  have hε₂_le_α : ε₂ ≤ α := by
    by_contra hlt
    exact hgap_empty α (Or.inr rfl) ⟨hε₁_le_β.trans hβ_lt_α.le, not_le.mp hlt⟩
  have hE_empty : ∀ e ∈ (E : Set (FinOrdinalWord α Γ)), ∀ ξ ∈ e.supp,
      ¬ (ε₁ ≤ ξ ∧ ξ < ε₁ + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) := by
    intro e he ξ hξ
    rw [hε₂_eq]
    exact hgap_empty ξ (Or.inl (mem_wordSetSupp_iff.mpr ⟨e, he, hξ⟩))
  obtain ⟨n₁, n₂, w, hn12, hn2K, hind, hw_left, hw_right⟩ :=
    pumping_in_empty_supp_gap Φ (E : Set _) v n (hε₂_eq.symm ▸ hε₂_le_α) hE_empty
  set ωn := Ordinal.omega0 ^ (n : Ordinal.{u})
  set ωn1 := Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})
  set a₁ := ε₁ + ωn * (n₁ : Ordinal.{u})
  set a₂ := ε₁ + ωn * (n₂ : Ordinal.{u})
  have ha₂_le_β : a₂ ≤ β := by
    have ha2_eq : a₂ =
        hiPrefix β K n + ωn * ((ordCoeff β n + 1 - K + n₂ : ℕ) : Ordinal.{u}) := by
      dsimp only [a₂, ε₁]; rw [add_assoc, ← mul_add, ← Nat.cast_add]
    rw [ha2_eq]
    exact hiPrefix_add_le_of_ordCoeff_ge hnK rfl (fun _ _ _ => rfl) (by omega)
  have ha₁_lt_a₂ : a₁ < a₂ :=
    add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast hn12)
      (Ordinal.opow_pos _ Ordinal.omega0_pos)) ε₁
  have ha₂_lt_ε₂ : a₂ < ε₂ := by
    rw [← hε₂_eq]
    refine add_lt_add_right ?_ ε₁
    dsimp only [ωn, ωn1]
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 n₂)
      (Ordinal.opow_pos _ Ordinal.omega0_pos)
  have hε₁_le_a₂ : ε₁ ≤ a₂ := ord_le_add_right _ _
  have hadd_absorb : ∀ k : ℕ, ωn * (k : Ordinal.{u}) + ωn1 = ωn1 := fun k =>
    (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp
      (Ordinal.isPrincipal_add_omega0_opow _)) _ (by
        dsimp only [ωn, ωn1]
        rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
        exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 k)
          (Ordinal.opow_pos _ Ordinal.omega0_pos))
  let ψ : Ordinal.{u} → Ordinal.{u} := fun ζ => if a₂ ≤ ζ then a₁ + (ζ - a₂) else ζ
  have hψ_ge_ε₂ : ∀ ζ, ε₂ ≤ ζ → ψ ζ = ζ := by
    intro ζ hζ
    have hge2 : a₂ ≤ ζ := ha₂_lt_ε₂.le.trans hζ
    simp only [ψ, hge2, ↓reduceIte]
    set σ := ζ - ε₂
    have hζeq : ε₂ + σ = ζ := Ordinal.add_sub_cancel_of_le hζ
    have hsub : ζ - a₂ = ωn1 + σ := by
      apply add_left_cancel (a := a₂)
      calc a₂ + (ζ - a₂) = ζ := Ordinal.add_sub_cancel_of_le hge2
        _ = ε₂ + σ := hζeq.symm
        _ = (ε₁ + ωn1) + σ := by rw [hε₂_eq]
        _ = (ε₁ + (ωn * (n₂ : Ordinal.{u}) + ωn1)) + σ := by rw [hadd_absorb n₂]
        _ = a₂ + (ωn1 + σ) := by dsimp only [a₂]; simp only [add_assoc]
    calc a₁ + (ζ - a₂) = ε₁ + (ωn * (n₁ : Ordinal.{u}) + ωn1) + σ := by
          rw [hsub]; dsimp only [a₁]; simp only [add_assoc]
      _ = ε₂ + σ := by rw [hadd_absorb n₁, hε₂_eq]
      _ = ζ := hζeq
  have hψ_mid_props : ∀ ζ, a₂ ≤ ζ → ζ < ε₂ →
      ordTrunc (ψ ζ) K = ordTrunc β K ∧
      (∀ j, n < j → j ≤ K → ordCoeff (ψ ζ) j = ordCoeff β j) ∧
      ordCoeff β n + 1 - K ≤ ordCoeff (ψ ζ) n ∧
      ordCoeff (ψ ζ) n < ordCoeff ζ n ∧
      (∀ i < n, ordCoeff (ψ ζ) i = ordCoeff ζ i) ∧
      ψ ζ < ζ := by
    intro ζ hζ1 hζ2
    simp only [ψ, hζ1, ↓reduceIte]
    obtain ⟨htr_ζ, hhi_ζ⟩ :=
      ordTrunc_and_hi_coeffs_of_mem_Ico hnK
        ((ord_le_add_right _ _).trans (hε₁_le_a₂.trans hζ1)) hζ2
    have hcn_ge : ordCoeff β n + 1 - K + n₂ ≤ ordCoeff ζ n := by
      have ha2_eq : a₂ =
          hiPrefix β K n + ωn * ((ordCoeff β n + 1 - K + n₂ : ℕ) : Ordinal.{u}) := by
        dsimp only [a₂, ε₁]; rw [add_assoc, ← mul_add, ← Nat.cast_add]
      exact ordCoeff_ge_of_hiPrefix_add_le hnK (ha2_eq ▸ hζ1) hζ2
    have hhi_eq : hiPrefix ζ K n = hiPrefix β K n := by
      unfold hiPrefix; rw [htr_ζ]; congr 1; rw [ordPoly_eq_iff]
      intro j hj
      by_cases hnj : n < j
      · simp [hnj, hhi_ζ j hnj hj]
      · simp [hnj]
    set tail := if 0 < n then ordPoly.{u} (ordCoeff ζ) (n - 1) else 0
    have hζ_eq : ζ = hiPrefix β K n + ωn * (ordCoeff ζ n : Ordinal.{u}) + tail := by
      conv_lhs => rw [← hiPrefix_add_tail ζ hnK]
      rw [hhi_eq, ordPoly_eq_hi_add_term (ordCoeff ζ) n, ← add_assoc]
    set diff := ordCoeff ζ n - (ordCoeff β n + 1 - K + n₂)
    have hsub_ζ : ζ - a₂ = ωn * (diff : Ordinal.{u}) + tail := by
      apply add_left_cancel (a := a₂)
      have hnat : ordCoeff β n + 1 - K + n₂ + diff = ordCoeff ζ n := by omega
      calc a₂ + (ζ - a₂) = ζ := Ordinal.add_sub_cancel_of_le hζ1
        _ = hiPrefix β K n + ωn * (ordCoeff ζ n : Ordinal.{u}) + tail := hζ_eq
        _ = hiPrefix β K n + ωn * (((ordCoeff β n + 1 - K + n₂) + diff : ℕ) : Ordinal.{u}) +
              tail := by rw [hnat]
        _ = a₂ + (ωn * (diff : Ordinal.{u}) + tail) := by
            dsimp only [a₂, ε₁, ωn]
            simp only [Nat.cast_add, mul_add, add_assoc]
    set cnew := ordCoeff β n + 1 - K + n₁ + diff
    have hcnew_lt : cnew < ordCoeff ζ n := by omega
    have hnew_eq : a₁ + (ζ - a₂) = hiPrefix β K n + ωn * (cnew : Ordinal.{u}) + tail := by
      rw [hsub_ζ]
      dsimp only [a₁, ε₁, ωn, cnew]
      simp only [Nat.cast_add, mul_add, add_assoc]
    let c_arr : ℕ → ℕ := fun i =>
      if n < i then ordCoeff β i else if i = n then cnew else ordCoeff ζ i
    have hnew_poly : a₁ + (ζ - a₂) = ordTrunc β K + ordPoly c_arr K := by
      rw [hnew_eq]; unfold hiPrefix; rw [add_assoc, add_assoc]
      congr 1; rw [ordPoly_split_at c_arr hnK]
      congr 1
      · rw [ordPoly_eq_iff]; intro i _; by_cases hi : n < i <;> simp [c_arr, hi]
      · rw [ordPoly_eq_hi_add_term c_arr n]
        have hc_n : c_arr n = cnew := by simp [c_arr]
        rw [hc_n]; congr 1
        cases n with
        | zero => simp [tail]
        | succ m =>
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, tail]
          rw [ordPoly_eq_iff]; intro i hi
          have hlt1 : ¬ m + 1 < i := by omega
          have hne1 : i ≠ m + 1 := by omega
          simp [c_arr, hlt1, hne1]
    obtain ⟨q, hq⟩ := ordTrunc_dvd β K
    have htr_new : ordTrunc (a₁ + (ζ - a₂)) K = ordTrunc β K := by
      rw [hnew_poly, hq, ordTrunc_add_lt (ordPoly_lt _ K)]
    have hcoeff_new : ∀ i ≤ K, ordCoeff (a₁ + (ζ - a₂)) i = c_arr i := fun i hi => by
      rw [hnew_poly, hq, ordCoeff_of_decomp hi]
    have hlt_orig : a₁ + (ζ - a₂) < ζ := by
      rw [hnew_eq, hζ_eq]
      have htail_lt : tail < ωn := ordPoly_tail_lt (ordCoeff ζ) n
      calc hiPrefix β K n + ωn * (cnew : Ordinal.{u}) + tail
          < hiPrefix β K n + ωn * (cnew : Ordinal.{u}) + ωn := add_lt_add_right htail_lt _
        _ = hiPrefix β K n + ωn * ((cnew + 1 : ℕ) : Ordinal.{u}) := by
            rw [add_assoc]; congr 1
            conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add_one]
        _ ≤ hiPrefix β K n + ωn * (ordCoeff ζ n : Ordinal.{u}) :=
            add_le_add_right (mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt hcnew_lt) _) _
        _ ≤ hiPrefix β K n + ωn * (ordCoeff ζ n : Ordinal.{u}) + tail := ord_le_add_right _ _
    refine ⟨htr_new, fun j hnj hjK => by rw [hcoeff_new j hjK]; simp [c_arr, hnj],
      by rw [hcoeff_new n hnK]; simp [c_arr, cnew]; omega,
      by rw [hcoeff_new n hnK]; simpa [c_arr] using hcnew_lt,
      fun i hi => by
        rw [hcoeff_new i (hi.le.trans hnK)]
        have h1 : ¬ n < i := by omega
        have h2 : i ≠ n := by omega
        simp [c_arr, h1, h2],
      hlt_orig⟩
  have hbadW_sub : ∀ ξ ∈ badSet w U, ∃ ζ ∈ badV, ψ ζ = ξ := by
    intro ξ hξ
    have hξw : ξ ∈ w.supp := (mem_badSet_iff.mp hξ).1
    have hξnotU : ξ ∉ U := (mem_badSet_iff.mp hξ).2
    have hξα : ξ < α := w.lt_of_mem_supp hξw
    by_cases hlt1 : ξ < a₁
    · exfalso
      have hξv : ξ ∈ v.supp := by
        rw [FinOrdinalWord.mem_supp_iff] at hξw ⊢
        refine ⟨hξα, ?_⟩
        rw [← hw_left ξ hlt1]
        exact hξw.2
      exact hξnotU (hβ_min ξ hξv (hlt1.trans (ha₁_lt_a₂.trans_le ha₂_le_β)))
    · have hge1 : a₁ ≤ ξ := not_lt.mp hlt1
      set τ := ξ - a₁
      have hξeq : a₁ + τ = ξ := Ordinal.add_sub_cancel_of_le hge1
      have hlen_eq' : a₁ + (α - a₂) = α := by
        set σ := α - ε₂
        have hα_s : ε₂ + σ = α := Ordinal.add_sub_cancel_of_le hε₂_le_α
        have hsub2 : α - a₂ = ωn1 + σ := by
          apply add_left_cancel (a := a₂)
          calc a₂ + (α - a₂) = α := Ordinal.add_sub_cancel_of_le (ha₂_lt_ε₂.le.trans hε₂_le_α)
            _ = ε₂ + σ := hα_s.symm
            _ = (ε₁ + ωn1) + σ := by rw [hε₂_eq]
            _ = (ε₁ + (ωn * (n₂ : Ordinal.{u}) + ωn1)) + σ := by rw [hadd_absorb n₂]
            _ = a₂ + (ωn1 + σ) := by dsimp only [a₂]; simp only [add_assoc]
        calc a₁ + (α - a₂) = ε₁ + (ωn * (n₁ : Ordinal.{u}) + ωn1) + σ := by
              rw [hsub2]; dsimp only [a₁]; simp only [add_assoc]
          _ = ε₂ + σ := by rw [hadd_absorb n₁, hε₂_eq]
          _ = α := hα_s
      have hτ_lt : τ < α - a₂ := lt_of_add_lt_add_left (by rw [hξeq, hlen_eq']; exact hξα)
      have hζα : a₂ + τ < α := by
        have := add_lt_add_right hτ_lt a₂
        rwa [Ordinal.add_sub_cancel_of_le (ha₂_lt_ε₂.le.trans hε₂_le_α)] at this
      obtain ⟨hlt_w, hval_w⟩ := hw_right τ hζα
      have hζv : a₂ + τ ∈ v.supp := by
        rw [FinOrdinalWord.mem_supp_iff]
        refine ⟨hζα, ?_⟩
        rw [← hval_w]
        have heqw : w.toFun ⟨a₁ + τ, mem_Iio.mpr hlt_w⟩ = w.toFun ⟨ξ, mem_Iio.mpr hξα⟩ := by
          congr 1; ext; exact hξeq
        rw [heqw]
        exact (w.mem_supp_iff.mp hξw).2
      have hψ_ζ : ψ (a₂ + τ) = ξ := by
        simp only [ψ, ord_le_add_right a₂ τ, ↓reduceIte, Ordinal.add_sub_cancel, hξeq]
      refine ⟨a₂ + τ, mem_badSet_iff.mpr ⟨hζv, fun hζU => hξnotU ?_⟩, hψ_ζ⟩
      by_cases hζ_lt_ε₂ : a₂ + τ < ε₂
      · obtain ⟨htr', hhi', hge', hlt', hlo', _⟩ :=
          hψ_mid_props (a₂ + τ) (ord_le_add_right _ _) hζ_lt_ε₂
        obtain ⟨htr_ζ, hhi_ζ⟩ := ordTrunc_and_hi_coeffs_of_mem_Ico hnK
          ((ord_le_add_right _ _).trans (hε₁_le_a₂.trans (ord_le_add_right _ _))) hζ_lt_ε₂
        rw [← hψ_ζ]
        exact mem_ordNbhdSet_of_coeff_decrease hnK hgap_empty hζU
          (hψ_ζ.symm ▸ hξα) htr_ζ hhi_ζ htr' hhi' hge' hlt' hlo'
      · have hge_ε₂ : ε₂ ≤ a₂ + τ := not_lt.mp hζ_lt_ε₂
        rw [← hψ_ζ, hψ_ge_ε₂ (a₂ + τ) hge_ε₂]
        exact hζU
  have hcard_le : (badSet w U).card ≤ badV.card := by
    have hsub : badSet w U ⊆ badV.image ψ := fun ξ hξ => by
      obtain ⟨ζ, hζ, rfl⟩ := hbadW_sub ξ hξ
      exact Finset.mem_image_of_mem ψ hζ
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨_, _, _, _, _, hψβ_lt⟩ := hψ_mid_props β ha₂_le_β hβ_lt_ε₂
  have hψβ_supp : ψ β ∈ w.supp := by
    simp only [ψ, ha₂_le_β, ↓reduceIte]
    have hβeq : a₂ + (β - a₂) = β := Ordinal.add_sub_cancel_of_le ha₂_le_β
    obtain ⟨hlt_w, hval_w⟩ := hw_right (β - a₂) (hβeq.symm ▸ hβ_lt_α)
    rw [FinOrdinalWord.mem_supp_iff]
    refine ⟨hlt_w, ?_⟩
    rw [hval_w]
    have heqv : v.toFun ⟨a₂ + (β - a₂), mem_Iio.mpr (hβeq.symm ▸ hβ_lt_α)⟩ =
        v.toFun ⟨β, mem_Iio.mpr hβ_lt_α⟩ := by congr 1; ext; exact hβeq
    rw [heqv]
    exact (v.mem_supp_iff.mp hβ_supp).2
  refine ⟨w, hind, ?_⟩
  rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
  · by_cases hψβ_U : ψ β ∈ U
    · left
      have hsub : badSet w U ⊆ (badV.erase β).image ψ := by
        intro ξ hξ
        obtain ⟨ζ, hζ, rfl⟩ := hbadW_sub ξ hξ
        have hζne : ζ ≠ β := fun h => (mem_badSet_iff.mp hξ).2 (h ▸ hψβ_U)
        exact Finset.mem_image_of_mem ψ (Finset.mem_erase.mpr ⟨hζne, hζ⟩)
      calc (badSet w U).card
          ≤ ((badV.erase β).image ψ).card := Finset.card_le_card hsub
        _ ≤ (badV.erase β).card := Finset.card_image_le
        _ < badV.card := Finset.card_erase_lt_of_mem hβ_mem
    · right
      have hmem_badW : ψ β ∈ badSet w U := mem_badSet_iff.mpr ⟨hψβ_supp, hψβ_U⟩
      exact ⟨hcard_eq, ⟨ψ β, hmem_badW⟩, (Finset.min'_le _ _ hmem_badW).trans_lt hψβ_lt⟩
  · exact Or.inl hcard_lt

end

end Papers.arxiv_1410_5197
