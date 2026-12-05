module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Joffaniel M. Gonzales, Roberto B.
   Corcino, Richell O. Celeste, "Rook theoretic proofs of some identities related to Spivey's
   Bell number formula", arXiv:1410.0742, https://arxiv.org/abs/1410.0742. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_0742.LemmaAlpha
import Mathlib.Tactic.Ring

/-!
# Type II Generalized Stirling Numbers, Recurrences, and Convolution Identities

Formalizes the recurrences for the two-parameter generalized Stirling numbers $S^{c,d}_{s,q}[n,k]$
and $S'^{c,d}_{s,q}[n,k]$, the identification of $S'^{\beta-\alpha,\rho}_{1-\beta,q}[n,k]$ and
$S'^{\alpha-\beta,-\rho}_{1-\alpha,q}[n,k]$ with the Remmel-Wachs Type II $(1,q)$-Stirling
numbers $S^{1,1,q}_{n,k}$ and $S^{2,1,q}_{n,k}$, the board-splitting identities, both Type II
Spivey-type convolution theorems, and the generalized Bell polynomial identity and its $q = 1$
Hsu-Shiue specialization.

## Main declarations

- `genStirlingCD_succ_zero`, `genStirlingCD_one_one`, `genStirlingCD_rec`: boundary values and
  recurrence for $S^{c,d}_{s,q}[n,k]$ ($n \ge 2$, $k \ge 1$).
- `genStirlingCDPrime_zero_zero`, `genStirlingCDPrime_zero_succ`,
  `genStirlingCDPrime_succ_zero`, `genStirlingCDPrime_succ_succ`,
  `genStirlingCDPrime_eq_rwStirling1`, `genStirlingCDPrime_eq_rwStirling2`: full recurrence for
  $S'^{c,d}_{s,q}[n,k]$ and identification with `rwStirling1` and `rwStirling2`.
- `rookWeightSum_jCD_split_typeII`, `rookWeightSum_jCDPrime_split`: right/left column-splitting
  expansions for `jCD` (under `1 ≤ m ∨ d = 0`) and `jCDPrime`.
- `genStirlingCD_add_oh`, `genStirlingCDPrime_add_oh`, `rwStirling1_add_oh`: first Type II
  convolution identities (Theorem 10, `main.tex:366, 370`).
- `rwBellPoly_add`, `rwBellPoly_add_one`: generalized Bell polynomial convolution (Corollary 11,
  Eq. (13), `main.tex:389`) and its $q = 1$ Hsu-Shiue specialization (`main.tex:393`).
- `genStirlingCD_add_ne`, `genStirlingCDPrime_add_ne`, `rwStirling1_add_ne`: second Type II
  convolution identities (Theorem 12, Eq. (14), `main.tex:397, 401`).

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 4 (Proposition 9, Theorem 10, Corollary 11 / Eq. (13),
  Theorem 12 / Eq. (14), `L352-405`), under standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Private column-sum and board-boundary helpers -/

private theorem rookWeightSum_zero_zero (B : WeightedBoard 0) (R : RookRule B.height) (s q : ℝ) :
    rookWeightSum B R s q 0 = 1 := by
  rw [rookWeightSum_def]
  have hcard : placementsOfCard B.height 0 = {⟨fun j ↦ Fin.elim0 j⟩} := by
    ext ϕ
    simp only [mem_placementsOfCard, Finset.mem_singleton]
    exact ⟨fun _ ↦ RookPlacement.ext (funext fun j ↦ Fin.elim0 j),
      fun h ↦ h ▸ by simp [RookPlacement.rookCount_def]⟩
  rw [hcard, Finset.sum_singleton, placementWeight_def, Fin.prod_univ_zero]

private theorem rookWeightSum_gt_width_eq_zero {n : ℕ} (B : WeightedBoard n)
    (R : RookRule B.height) (s q : ℝ) {m : ℕ} (hm : n < m) : rookWeightSum B R s q m = 0 := by
  rw [rookWeightSum_def]
  suffices h : placementsOfCard B.height m = ∅ by rw [h, Finset.sum_empty]
  ext ϕ
  simp only [mem_placementsOfCard, Finset.notMem_empty, iff_false]
  have hle : ϕ.rookCount ≤ n := by
    rw [RookPlacement.rookCount_def]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  omega

private theorem sum_fin_ite_last {h m : ℕ} (hh : h = m + 1) (f : Fin h → ℝ) (a c : ℝ)
    (hf : ∀ r : Fin h, f r = if r.1 = m then a else c) :
    (∑ r : Fin h, f r) = a + c * (m : ℝ) := by
  rw [Fintype.sum_equiv (finCongr hh) f (fun r : Fin (m + 1) ↦ if r.1 = m then a else c)
      (fun r ↦ by rw [hf, finCongr_apply, Fin.val_cast]), Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
  have hcast : ∀ r : Fin m, (if (r : ℕ) = m then a else c) = c :=
    fun r ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.is_lt r).ne
  simp [hcast, mul_comm, add_comm]

private theorem sum_jCD_col {n : ℕ} (c d : ℝ) {j : Fin n} (hj : 0 < (jCD n c d).height j) :
    (∑ r : Fin ((jCD n c d).height j), (jCD n c d).defaultPW j r) = d + c * (j.1 : ℝ) := by
  have hjpos : 0 < j.1 := by simpa [jCD_height] using hj
  have hh : (jCD n c d).height j = (j.1 - 1) + 1 := by simp [jCD_height]; omega
  rw [sum_fin_ite_last hh _ (c + d) c fun r ↦ by
    rw [jCD_defaultPW]; exact if_congr (by omega) rfl rfl]
  rw [Nat.cast_sub hjpos]
  push_cast
  ring

private theorem sum_jCDPrime_col {n : ℕ} (c d : ℝ) (j : Fin n) :
    (∑ r : Fin ((jCDPrime n c d).height j), (jCDPrime n c d).defaultPW j r) =
      d + c * (j.1 : ℝ) := by
  rw [sum_fin_ite_last (jCDPrime_height n c d j) _ d c fun _ ↦ jCDPrime_defaultPW _ _ _ _ _]

private theorem sum_jGeneralPrimeBoard_col {n : ℕ} (α c : ℝ) (j : Fin n) :
    (∑ r : Fin ((jGeneralPrimeBoard n α c).height j),
      (jGeneralPrimeBoard n α c).defaultPW j r) = α + c * (j.1 : ℝ) := by
  rw [sum_fin_ite_last (jGeneralPrimeBoard_height n α c j) _ α c
    fun _ ↦ jGeneralPrimeBoard_defaultPW _ _ _ _ _]

private theorem rookWeightSum_jCD_init (n : ℕ) (c d s : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ)
    (R : RookRule (jCD (n + 1) c d).init.height) :
    rookWeightSum (jCD (n + 1) c d).init R s q m =
      rookWeightSum (jCD n c d) (defaultRule (jBoard_height_mono n)) s q m :=
  rookWeightSum_eq_of_colSum _ _ R _ s hq m fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

private theorem rookWeightSum_jCDPrime_init (n : ℕ) (c d s : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ) :
    rookWeightSum (jCDPrime (n + 1) c d).init (defaultRule (jCDPrime_height_mono n)) s q m =
      rookWeightSum (jCDPrime n c d) (defaultRule (jCDPrime_height_mono n)) s q m :=
  rookWeightSum_eq_of_colSum _ _ _ _ s hq m fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

/-! ### Recurrence and boundary values for `genStirlingCD` -/

/-- Boundary vanishing $S^{c,d}_{s,q}[n+1, 0] = 0$. -/
theorem genStirlingCD_succ_zero (c d s q : ℝ) (n : ℕ) : genStirlingCD c d s q (n + 1) 0 = 0 := by
  rw [genStirlingCD_of_le c d s q (Nat.zero_le _), Nat.sub_zero, rookWeightSum_def]
  suffices h : placementsOfCard (jCD (n + 1) c d).height (n + 1) = ∅ by
    rw [h, Finset.sum_empty]
  ext ϕ
  simp only [mem_placementsOfCard, Finset.notMem_empty, iff_false]
  have hnone : ϕ.pos 0 = none := by
    cases h : ϕ.pos 0 with
    | none => rfl
    | some r => exact absurd r.2 (by simp [jCD_height])
  have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ (ϕ.pos j).isSome) ⊆
      Finset.univ.erase 0 :=
    fun j hj ↦ Finset.mem_erase.mpr
      ⟨by rintro rfl; have h0 := (Finset.mem_filter.mp hj).2; simp [hnone] at h0,
       Finset.mem_univ j⟩
  have hle : ϕ.rookCount ≤ n := by
    rw [RookPlacement.rookCount_def]
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  omega

/-- Diagonal base value $S^{c,d}_{s,q}[1, 1] = 1$. -/
theorem genStirlingCD_one_one (c d s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirlingCD c d s q 1 1 = 1 := by
  rw [genStirlingCD_of_le c d s q le_rfl, Nat.sub_self,
    rookWeightSum_succ_zero_eq (jCD 1 c d) _ (defaultRule (jBoard_height_mono 0)) s hq,
    rookWeightSum_jCD_init 0 c d s hq 0, rookWeightSum_zero_zero (jCD 0 c d) _ s q]
  simp [jCD_height]

/-- Recurrence for $S^{c,d}_{s,q}[n, k]$ valid for $2 \le n$ and $1 \le k$. -/
theorem genStirlingCD_rec (c d s : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ} (hn : 2 ≤ n)
    (hk : 1 ≤ k) :
    genStirlingCD c d s q n k =
      q ^ (c * ((n : ℝ) - 1) + d + ((n : ℝ) - (k : ℝ)) * (s - 1)) *
        genStirlingCD c d s q (n - 1) (k - 1) +
      Real.qBracket q (c * ((n : ℝ) - 1) + d + ((n : ℝ) - (k : ℝ) - 1) * (s - 1)) *
        genStirlingCD c d s q (n - 1) k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hn1 : n' + 2 - 1 = n' + 1 := rfl
  simp only [Nat.add_sub_cancel, hn1]
  by_cases hkn : k' + 1 ≤ n' + 2
  · have hkn' : k' ≤ n' + 1 := Nat.succ_le_succ_iff.mp hkn
    rw [genStirlingCD_of_le c d s q hkn, Nat.succ_sub_succ]
    have hh : (jCD (n' + 2) c d).height (Fin.last (n' + 1)) ≠ 0 := by simp [jCD_height]
    have hpos : 0 < (jCD (n' + 2) c d).height (Fin.last (n' + 1)) := Nat.pos_of_ne_zero hh
    have hsum : (∑ r : Fin ((jCD (n' + 2) c d).height (Fin.last (n' + 1))),
        (jCD (n' + 2) c d).defaultPW (Fin.last (n' + 1)) r) =
        c * ((n' + 1 : ℕ) : ℝ) + d := by
      rw [sum_jCD_col c d hpos, Fin.val_last]
      ring
    rcases eq_or_lt_of_le hkn' with hkeq | hlt
    · rw [hkeq, Nat.sub_self, rookWeightSum_succ_zero_eq (jCD (n' + 2) c d) _
          (defaultRule (jBoard_height_mono (n' + 1))) s hq,
        rookWeightSum_jCD_init (n' + 1) c d s hq 0,
        genStirlingCD_of_lt c d s q (by omega : n' + 1 < n' + 1 + 1), mul_zero, add_zero,
        genStirlingCD_of_le c d s q (le_refl (n' + 1)), Nat.sub_self,
        ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), hsum]
      have hexp :
          c * ((n' + 1 : ℕ) : ℝ) + d =
            c * (((n' + 2 : ℕ) : ℝ) - 1) + d +
              (((n' + 2 : ℕ) : ℝ) - ((n' + 1 + 1 : ℕ) : ℝ)) * (s - 1) := by
        push_cast
        ring
      rw [hexp]
    · have hsub : n' + 1 - k' = (n' - k') + 1 := by omega
      have hk1 : k' + 1 ≤ n' + 1 := hlt
      rw [hsub, rookWeightSum_succ_succ_eq (jCD (n' + 2) c d) _
          (defaultRule (jBoard_height_mono (n' + 1))) s hq (n' - k'),
        rookWeightSum_jCD_init (n' + 1) c d s hq _,
        rookWeightSum_jCD_init (n' + 1) c d s hq _, ← hsub,
        show n' - k' = (n' + 1) - (k' + 1) by omega,
        genStirlingCD_of_le c d s q hkn', genStirlingCD_of_le c d s q hk1,
        ite_eq_right_iff.mpr (fun h ↦ (hh h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), hsum, hsub]
      have hexp1 :
          c * ((n' + 1 : ℕ) : ℝ) + d + (s - 1) * ((n' - k' + 1 : ℕ) : ℝ) =
            c * (((n' + 2 : ℕ) : ℝ) - 1) + d +
              (((n' + 2 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ)) * (s - 1) := by
        rw [← hsub, Nat.cast_sub hkn']
        push_cast
        ring
      have hexp2 :
          c * ((n' + 1 : ℕ) : ℝ) + d + (s - 1) * ((n' + 1 - (k' + 1) : ℕ) : ℝ) =
            c * (((n' + 2 : ℕ) : ℝ) - 1) + d +
              (((n' + 2 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ) - 1) * (s - 1) := by
        rw [Nat.cast_sub hk1]
        push_cast
        ring
      rw [hexp1, hexp2]
  · have hlt : n' + 2 < k' + 1 := Nat.lt_of_not_ge hkn
    rw [genStirlingCD_of_lt c d s q hlt, genStirlingCD_of_lt c d s q (by omega : n' + 1 < k'),
      genStirlingCD_of_lt c d s q (by omega : n' + 1 < k' + 1), mul_zero, mul_zero, add_zero]

/-! ### Full recurrence for `genStirlingCDPrime` and `rwStirling1` / `rwStirling2` -/

/-- Base value $S'^{c,d}_{s,q}[0, 0] = 1$. -/
theorem genStirlingCDPrime_zero_zero (c d s q : ℝ) : genStirlingCDPrime c d s q 0 0 = 1 := by
  rw [genStirlingCDPrime_of_le c d s q le_rfl, Nat.sub_self]
  exact rookWeightSum_zero_zero (jCDPrime 0 c d) _ s q

/-- Boundary vanishing $S'^{c,d}_{s,q}[0, k+1] = 0$. -/
theorem genStirlingCDPrime_zero_succ (c d s q : ℝ) (k : ℕ) :
    genStirlingCDPrime c d s q 0 (k + 1) = 0 :=
  genStirlingCDPrime_of_lt c d s q (Nat.zero_lt_succ k)

/-- Zero-column recurrence for $S'^{c,d}_{s,q}[n+1, 0]$. -/
theorem genStirlingCDPrime_succ_zero (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    genStirlingCDPrime c d s q (n + 1) 0 =
      Real.qBracket q (c * (n : ℝ) + d + (s - 1) * (n : ℝ)) * genStirlingCDPrime c d s q n 0 := by
  have hh : (jCDPrime (n + 1) c d).height (Fin.last n) ≠ 0 := by simp [jCDPrime_height]
  have hsum : (∑ r : Fin ((jCDPrime (n + 1) c d).height (Fin.last n)),
      (jCDPrime (n + 1) c d).defaultPW (Fin.last n) r) = c * (n : ℝ) + d := by
    rw [sum_jCDPrime_col c d (Fin.last n), Fin.val_last]
    ring
  rw [genStirlingCDPrime_of_le c d s q (Nat.zero_le _), Nat.sub_zero,
    rookWeightSum_succ_succ_eq (jCDPrime (n + 1) c d) _
      (defaultRule (jCDPrime_height_mono n)) s hq n,
    rookWeightSum_jCDPrime_init n c d s hq (n + 1),
    rookWeightSum_jCDPrime_init n c d s hq n,
    rookWeightSum_gt_width_eq_zero (jCDPrime n c d) _ s q (Nat.lt_succ_self n),
    mul_zero, zero_add, ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), hsum,
    genStirlingCDPrime_of_le c d s q (Nat.zero_le n), Nat.sub_zero]

/-- Triangular recurrence for $S'^{c,d}_{s,q}[n+1, k+1]$. -/
theorem genStirlingCDPrime_succ_succ (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirlingCDPrime c d s q (n + 1) (k + 1) =
      q ^ (c * (n : ℝ) + d + (s - 1) * ((n : ℝ) - (k : ℝ))) *
        genStirlingCDPrime c d s q n k +
      Real.qBracket q (c * (n : ℝ) + d + (s - 1) * ((n : ℝ) - ((k : ℝ) + 1))) *
        genStirlingCDPrime c d s q n (k + 1) := by
  by_cases hkn : k ≤ n
  · rw [genStirlingCDPrime_of_le c d s q (Nat.succ_le_succ hkn), Nat.succ_sub_succ]
    have hh : (jCDPrime (n + 1) c d).height (Fin.last n) ≠ 0 := by simp [jCDPrime_height]
    have hsum : (∑ r : Fin ((jCDPrime (n + 1) c d).height (Fin.last n)),
        (jCDPrime (n + 1) c d).defaultPW (Fin.last n) r) = c * (n : ℝ) + d := by
      rw [sum_jCDPrime_col c d (Fin.last n), Fin.val_last]
      ring
    rcases eq_or_lt_of_le hkn with hkeq | hlt
    · rw [hkeq, Nat.sub_self, rookWeightSum_succ_zero_eq (jCDPrime (n + 1) c d) _
          (defaultRule (jCDPrime_height_mono n)) s hq,
        rookWeightSum_jCDPrime_init n c d s hq 0,
        genStirlingCDPrime_of_lt c d s q (Nat.lt_succ_self n), mul_zero, add_zero,
        genStirlingCDPrime_of_le c d s q le_rfl, Nat.sub_self,
        ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), hsum, sub_self, mul_zero, add_zero]
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, rookWeightSum_succ_succ_eq (jCDPrime (n + 1) c d) _
          (defaultRule (jCDPrime_height_mono n)) s hq (n - (k + 1)),
        rookWeightSum_jCDPrime_init n c d s hq _,
        rookWeightSum_jCDPrime_init n c d s hq _, ← hsub,
        genStirlingCDPrime_of_le c d s q hkn, genStirlingCDPrime_of_le c d s q hlt,
        ite_eq_right_iff.mpr (fun h ↦ (hh h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), hsum, hsub]
      rw [show ((n - (k + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) by
            rw [← hsub, Nat.cast_sub hkn],
          show ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) by
            rw [Nat.cast_sub hlt]; push_cast; ring]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [genStirlingCDPrime_of_lt c d s q (Nat.succ_lt_succ hlt),
      genStirlingCDPrime_of_lt c d s q hlt,
      genStirlingCDPrime_of_lt c d s q (Nat.lt_succ_of_lt hlt), mul_zero, mul_zero, add_zero]

/-- Identification $S'^{\beta-\alpha,\rho}_{1-\beta,q}[n, k] = S^{1,1,q}_{n,k}(\alpha,\beta,\rho)$.
-/
theorem genStirlingCDPrime_eq_rwStirling1 (α β ρ : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirlingCDPrime (β - α) ρ (1 - β) q n k = rwStirling1 α β ρ q n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rw [genStirlingCDPrime_zero_zero, rwStirling1_zero_zero]
      | succ k' => rw [genStirlingCDPrime_zero_succ, rwStirling1_zero_succ]
  | succ n ih =>
      cases k with
      | zero =>
          rw [genStirlingCDPrime_succ_zero (β - α) ρ (1 - β) hq n, rwStirling1_succ_zero, ih 0]
          congr 2
          ring
      | succ k' =>
          rw [genStirlingCDPrime_succ_succ (β - α) ρ (1 - β) hq n k', rwStirling1_succ_succ,
            ih k', ih (k' + 1)]
          congr 1
          · congr 1; congr 1; ring
          · congr 1; congr 1; ring

/-- Identification $S'^{\alpha-\beta,-\rho}_{1-\alpha,q}[n, k] =
S^{2,1,q}_{n,k}(\alpha,\beta,\rho)$. -/
theorem genStirlingCDPrime_eq_rwStirling2 (α β ρ : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirlingCDPrime (α - β) (-ρ) (1 - α) q n k = rwStirling2 α β ρ q n k := by
  rw [rwStirling2_def, genStirlingCDPrime_eq_rwStirling1 β α (-ρ) hq n k]

/-! ### Board-splitting helpers for `jCD` and `jCDPrime` -/

private def splitRight {m n : ℕ} (S : Finset (Fin (m + n))) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ Fin.castAdd n i ∈ S

private def splitLeft {m n : ℕ} (S : Finset (Fin (m + n))) : Finset (Fin n) :=
  Finset.univ.filter fun l ↦ Fin.natAdd m l ∈ S

private def joinSet {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n)) :
    Finset (Fin (m + n)) :=
  A.map (Fin.castAddEmb n) ∪ T.map (Fin.natAddEmb m)

private theorem joinSet_disjoint {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n)) :
    Disjoint (A.map (Fin.castAddEmb n)) (T.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxT
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxA
  obtain ⟨l, _, h⟩ := Finset.mem_map.mp hxT
  have hv := congrArg Fin.val h
  simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.castAddEmb_apply, Fin.val_castAdd] at hv
  omega

private theorem card_joinSet {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n)) :
    #(joinSet A T) = #A + #T := by
  rw [joinSet, Finset.card_union_of_disjoint (joinSet_disjoint A T), Finset.card_map,
    Finset.card_map]

private theorem mem_joinSet_castAdd {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n))
    (i : Fin m) : Fin.castAdd n i ∈ joinSet A T ↔ i ∈ A := by
  simp only [joinSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨l, _, h⟩)
    · exact Fin.castAdd_inj.mp h ▸ hi'
    · have hv := congrArg Fin.val h; simp at hv; omega
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

private theorem mem_joinSet_natAdd {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n))
    (l : Fin n) : Fin.natAdd m l ∈ joinSet A T ↔ l ∈ T := by
  simp only [joinSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨i, _, h⟩ | ⟨l', hl', h⟩)
    · have hv := congrArg Fin.val h; simp at hv; omega
    · have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      exact (Fin.ext (by omega) : l' = l) ▸ hl'
  · intro hl
    exact Or.inr ⟨l, hl, rfl⟩

private theorem splitRight_joinSet {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n)) :
    splitRight (joinSet A T) = A := by
  ext i
  simp [splitRight, mem_joinSet_castAdd]

private theorem splitLeft_joinSet {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n)) :
    splitLeft (joinSet A T) = T := by
  ext l
  simp [splitLeft, mem_joinSet_natAdd]

private theorem joinSet_split {m n : ℕ} (S : Finset (Fin (m + n))) :
    joinSet (splitRight S) (splitLeft S) = S := by
  ext x
  by_cases hx : x.1 < m
  · let i : Fin m := ⟨x.1, hx⟩
    have hix : Fin.castAdd n i = x := Fin.ext rfl
    rw [← hix, mem_joinSet_castAdd, splitRight, Finset.mem_filter]
    simp [hix]
  · let l : Fin n := ⟨x.1 - m, by omega⟩
    have hlx : Fin.natAdd m l = x := Fin.ext (by simp [l]; omega)
    rw [← hlx, mem_joinSet_natAdd, splitLeft, Finset.mem_filter]
    simp [hlx]

private theorem card_split_eq {m n : ℕ} (S : Finset (Fin (m + n))) :
    #S = #(splitRight S) + #(splitLeft S) := by
  conv_lhs => rw [← joinSet_split S, card_joinSet]

private theorem filter_joinSet_castAdd {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n))
    (i : Fin m) :
    (joinSet A T).filter (· < Fin.castAdd n i) = (A.filter (· < i)).map (Fin.castAddEmb n) := by
  ext x
  simp only [Finset.mem_filter, joinSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro ⟨⟨i', hi', rfl⟩ | ⟨l, _, rfl⟩, hlt⟩
    · exact ⟨i', ⟨hi', hlt⟩, rfl⟩
    · have hv : (Fin.natAdd m l).1 < (Fin.castAdd n i).1 := hlt
      simp at hv
      omega
  · rintro ⟨i', ⟨hi', hlt⟩, rfl⟩
    exact ⟨Or.inl ⟨i', hi', rfl⟩, hlt⟩

private theorem filter_joinSet_natAdd {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n))
    (l : Fin n) :
    (joinSet A T).filter (· < Fin.natAdd m l) =
      A.map (Fin.castAddEmb n) ∪ (T.filter (· < l)).map (Fin.natAddEmb m) := by
  ext x
  simp only [Finset.mem_filter, joinSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩ | ⟨l', hl', rfl⟩, hlt⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · have hv : (Fin.natAdd m l').1 < (Fin.natAdd m l).1 := hlt
      simp only [Fin.val_natAdd] at hv
      exact Or.inr ⟨l', ⟨hl', Fin.lt_def.mpr (by omega)⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨l', ⟨hl', hlt⟩, rfl⟩)
    · refine ⟨Or.inl ⟨i, hi, rfl⟩, ?_⟩
      change (Fin.castAdd n i).1 < (Fin.natAdd m l).1
      simp
      omega
    · refine ⟨Or.inr ⟨l', hl', rfl⟩, ?_⟩
      change (Fin.natAdd m l').1 < (Fin.natAdd m l).1
      simp only [Fin.val_natAdd]
      exact Nat.add_lt_add_left hlt m

private theorem card_filter_joinSet_natAdd {m n : ℕ} (A : Finset (Fin m)) (T : Finset (Fin n))
    (l : Fin n) :
    #((joinSet A T).filter (· < Fin.natAdd m l)) = #A + #(T.filter (· < l)) := by
  rw [filter_joinSet_natAdd, Finset.card_union_of_disjoint (joinSet_disjoint A _),
    Finset.card_map, Finset.card_map]

private theorem rookWeightSum_split_add {m n : ℕ} (B : WeightedBoard (m + n))
    (R : RookRule B.height) (B_R : WeightedBoard m) (R_R : RookRule B_R.height)
    (B_L : ℕ → WeightedBoard n) (R_L : ∀ a, RookRule (B_L a).height)
    (s : ℝ) {q : ℝ} (hq : 0 < q) (t : ℕ)
    (hR : ∀ i : Fin m, (B.height (Fin.castAdd n i) = 0 ↔ B_R.height i = 0) ∧
      (0 < B.height (Fin.castAdd n i) →
        (∑ r : Fin (B.height (Fin.castAdd n i)), B.defaultPW (Fin.castAdd n i) r) =
          ∑ r : Fin (B_R.height i), B_R.defaultPW i r))
    (hL : ∀ a ≤ m, ∀ l : Fin n, 0 < B.height (Fin.natAdd m l) ∧ 0 < (B_L a).height l ∧
      (∑ r : Fin (B.height (Fin.natAdd m l)), B.defaultPW (Fin.natAdd m l) r) +
        (s - 1) * (a : ℝ) =
        ∑ r : Fin ((B_L a).height l), (B_L a).defaultPW l r) :
    rookWeightSum B R s q t =
      ∑ a ∈ Finset.range (m + 1),
        if a ≤ t ∧ t - a ≤ n then
          rookWeightSum B_R R_R s q a * rookWeightSum (B_L a) (R_L a) s q (t - a)
        else 0 := by
  rw [rookWeightSum_eq_sum_powersetCard B R s hq t,
    ← Finset.sum_fiberwise_of_maps_to (g := fun S ↦ #(splitRight S)) (t := Finset.range (m + 1))
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ (splitRight S)).trans_eq (Fintype.card_fin m))))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  by_cases hat : a ≤ t ∧ t - a ≤ n
  · rw [ite_eq_left hat, rookWeightSum_eq_sum_powersetCard B_R R_R s hq a,
      rookWeightSum_eq_sum_powersetCard (B_L a) (R_L a) s hq (t - a), Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_bij (fun S _ ↦ (splitRight S, splitLeft S)) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      have hcard := card_split_eq S
      rw [hS.1, hS.2] at hcard
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hS.2, by omega⟩
    · intro S₁ _ S₂ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← joinSet_split S₁, ← joinSet_split S₂, h1, h2]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
      refine ⟨joinSet p.1 p.2, ?_,
        Prod.ext (splitRight_joinSet p.1 p.2) (splitLeft_joinSet p.1 p.2)⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [card_joinSet, splitRight_joinSet, hp.1, hp.2]
      exact ⟨by omega, rfl⟩
    · intro S hS
      have haS : #(splitRight S) = a := (Finset.mem_filter.mp hS).2
      conv_lhs => rw [← joinSet_split S, Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmem := mem_joinSet_castAdd (splitRight S) (splitLeft S) i
        have hflt := filter_joinSet_castAdd (splitRight S) (splitLeft S) i
        by_cases hz : B.height (Fin.castAdd n i) = 0
        · have hz' : B_R.height i = 0 := (hR i).1.mp hz
          simp [colSetWeight_def, hz, hz', hmem]
        · have hz' : B_R.height i ≠ 0 := fun h ↦ hz ((hR i).1.mpr h)
          have hsum := (hR i).2 (Nat.pos_of_ne_zero hz)
          simp [colSetWeight_def, colTotalSum_def, hz, hz', hmem, hflt, hsum]
      · refine Finset.prod_congr rfl fun l _ ↦ ?_
        obtain ⟨hpB, hpL, hsumL⟩ := hL a ham l
        have hneB : B.height (Fin.natAdd m l) ≠ 0 := Nat.ne_of_gt hpB
        have hneL : (B_L a).height l ≠ 0 := Nat.ne_of_gt hpL
        have hmem := mem_joinSet_natAdd (splitRight S) (splitLeft S) l
        have hcard := card_filter_joinSet_natAdd (splitRight S) (splitLeft S) l
        rw [haS] at hcard
        have htot : colTotalSum B s (joinSet (splitRight S) (splitLeft S)) (Fin.natAdd m l) =
            colTotalSum (B_L a) s (splitLeft S) l := by
          simp only [colTotalSum_def, hcard]
          push_cast
          rw [← hsumL]
          ring
        simp [colSetWeight_def, hneB, hneL, hmem, htot]
  · rw [ite_eq_right hat]
    suffices hempty : ((Finset.univ : Finset (Fin (m + n))).powersetCard t).filter
        (fun S ↦ #(splitRight S) = a) = ∅ by
      rw [hempty, Finset.sum_empty]
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨htS, haS⟩
    have hcard := card_split_eq S
    have hle : #(splitLeft S) ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    omega

/-- Right/left board-splitting expansion for `genStirlingCD c d s q (n + m) k` under
`1 ≤ m ∨ d = 0`. -/
theorem rookWeightSum_jCD_split_typeII (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ)
    (hm : 1 ≤ m ∨ d = 0) :
    genStirlingCD c d s q (n + m) k =
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ k ∧ k - j ≤ n then
          genStirlingCD c d s q m j *
            rookWeightSum
              (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
              (defaultRule (jGeneralPrimeBoard_height_mono n _ c)) s q (n - (k - j))
        else 0 := by
  by_cases hknm : k ≤ n + m
  · have hsplit := rookWeightSum_split_add (jCD (m + n) c d)
      (defaultRule (jBoard_height_mono (m + n))) (jCD m c d) (defaultRule (jBoard_height_mono m))
      (fun a ↦ jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c)
      (fun a ↦ defaultRule (jGeneralPrimeBoard_height_mono n _ c)) s hq (m + n - k)
      (fun i ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)
    rcases hm with hm1 | rfl
    · have hL : ∀ a ≤ m, ∀ l : Fin n,
          0 < (jCD (m + n) c d).height (Fin.natAdd m l) ∧
          0 < (jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).height l ∧
          (∑ r : Fin ((jCD (m + n) c d).height (Fin.natAdd m l)),
            (jCD (m + n) c d).defaultPW (Fin.natAdd m l) r) + (s - 1) * (a : ℝ) =
            ∑ r : Fin ((jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).height l),
              (jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).defaultPW l r := by
        intro a _ l
        have hp : 0 < (jCD (m + n) c d).height (Fin.natAdd m l) := by
          simp only [jCD_height, Fin.val_natAdd]; omega
        refine ⟨hp, by simp [jGeneralPrimeBoard_height], ?_⟩
        rw [sum_jCD_col c d hp, sum_jGeneralPrimeBoard_col, Fin.val_natAdd]
        push_cast
        ring
      rw [Nat.add_comm n m, genStirlingCD_of_le c d s q (by omega), hsplit hL,
        ← Finset.sum_range_reflect _ (m + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - 1 - j = m - j by omega]
      by_cases hjkn : j ≤ k ∧ k - j ≤ n
      · have cond : m - j ≤ m + n - k ∧ (m + n - k) - (m - j) ≤ n := by omega
        rw [ite_eq_left cond, ite_eq_left hjkn, genStirlingCD_of_le c d s q hjm,
          show (m + n - k) - (m - j) = n - (k - j) by omega, Nat.cast_sub hjm]
      · have cond : ¬ (m - j ≤ m + n - k ∧ (m + n - k) - (m - j) ≤ n) := by omega
        rw [ite_eq_right cond, ite_eq_right hjkn]
    · by_cases hm0 : m = 0
      · subst hm0
        have hcond : 0 ≤ k ∧ k - 0 ≤ n := ⟨Nat.zero_le k, by simpa using hknm⟩
        have heq_board :
            rookWeightSum (jCDPrime n c 0) (defaultRule (jCDPrime_height_mono n)) s q (n - k) =
              rookWeightSum
                (jGeneralPrimeBoard n (0 + (0 : ℕ) * c + ((0 : ℕ) - (0 : ℕ)) * (s - 1)) c)
                (defaultRule (jGeneralPrimeBoard_height_mono n _ c)) s q (n - k) := by
          refine rookWeightSum_eq_of_colSum _ _ _ _ s hq (n - k) fun j ↦ ?_
          refine ⟨by simp [jCDPrime_height, jGeneralPrimeBoard_height], fun _ ↦ ?_⟩
          rw [sum_jCDPrime_col, sum_jGeneralPrimeBoard_col]
          simp
        rw [Nat.add_zero, genStirlingCD_zero_eq_genStirlingCDPrime_zero c s hq n k,
          Finset.sum_range_one, ite_eq_left hcond, genStirlingCD_zero_zero,
          one_mul, Nat.sub_zero, genStirlingCDPrime_of_le c 0 s q (by simpa using hknm),
          heq_board]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hL : ∀ a ≤ m, ∀ l : Fin n,
            0 < (jCD (m + n) c 0).height (Fin.natAdd m l) ∧
            0 < (jGeneralPrimeBoard n (0 + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).height l ∧
            (∑ r : Fin ((jCD (m + n) c 0).height (Fin.natAdd m l)),
              (jCD (m + n) c 0).defaultPW (Fin.natAdd m l) r) + (s - 1) * (a : ℝ) =
              ∑ r : Fin ((jGeneralPrimeBoard n
                  (0 + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).height l),
                (jGeneralPrimeBoard n (0 + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).defaultPW l r := by
          intro a _ l
          have hp : 0 < (jCD (m + n) c 0).height (Fin.natAdd m l) := by
            simp only [jCD_height, Fin.val_natAdd]; omega
          refine ⟨hp, by simp [jGeneralPrimeBoard_height], ?_⟩
          rw [sum_jCD_col c 0 hp, sum_jGeneralPrimeBoard_col, Fin.val_natAdd]
          push_cast
          ring
        rw [Nat.add_comm n m, genStirlingCD_of_le c 0 s q (by omega), hsplit hL,
          ← Finset.sum_range_reflect _ (m + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 1 - 1 - j = m - j by omega]
        by_cases hjkn : j ≤ k ∧ k - j ≤ n
        · have cond : m - j ≤ m + n - k ∧ (m + n - k) - (m - j) ≤ n := by omega
          rw [ite_eq_left cond, ite_eq_left hjkn, genStirlingCD_of_le c 0 s q hjm,
            show (m + n - k) - (m - j) = n - (k - j) by omega, Nat.cast_sub hjm]
        · have cond : ¬ (m - j ≤ m + n - k ∧ (m + n - k) - (m - j) ≤ n) := by omega
          rw [ite_eq_right cond, ite_eq_right hjkn]
  · have hlt : n + m < k := Nat.lt_of_not_ge hknm
    rw [genStirlingCD_of_lt c d s q hlt]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ite_eq_right (by omega : ¬ (j ≤ k ∧ k - j ≤ n))]

/-- Unconditional right/left board-splitting expansion for `genStirlingCDPrime c d s q (n + m) k`.
-/
theorem rookWeightSum_jCDPrime_split (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    genStirlingCDPrime c d s q (n + m) k =
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ k ∧ k - j ≤ n then
          genStirlingCDPrime c d s q m j *
            rookWeightSum
              (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
              (defaultRule (jGeneralPrimeBoard_height_mono n _ c)) s q (n - (k - j))
        else 0 := by
  by_cases hknm : k ≤ n + m
  · have hsplit := rookWeightSum_split_add (jCDPrime (m + n) c d)
      (defaultRule (jCDPrime_height_mono (m + n)))
      (jCDPrime m c d) (defaultRule (jCDPrime_height_mono m))
      (fun a ↦ jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c)
      (fun a ↦ defaultRule (jGeneralPrimeBoard_height_mono n _ c)) s hq (m + n - k)
      (fun i ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)
    have hL : ∀ a ≤ m, ∀ l : Fin n,
        0 < (jCDPrime (m + n) c d).height (Fin.natAdd m l) ∧
        0 < (jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).height l ∧
        (∑ r : Fin ((jCDPrime (m + n) c d).height (Fin.natAdd m l)),
          (jCDPrime (m + n) c d).defaultPW (Fin.natAdd m l) r) + (s - 1) * (a : ℝ) =
          ∑ r : Fin ((jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).height l),
            (jGeneralPrimeBoard n (d + (m : ℝ) * c + (a : ℝ) * (s - 1)) c).defaultPW l r := by
      intro a _ l
      refine ⟨by simp [jCDPrime_height], by simp [jGeneralPrimeBoard_height], ?_⟩
      rw [sum_jCDPrime_col c d (Fin.natAdd m l), sum_jGeneralPrimeBoard_col, Fin.val_natAdd]
      push_cast
      ring
    rw [Nat.add_comm n m, genStirlingCDPrime_of_le c d s q (by omega), hsplit hL,
      ← Finset.sum_range_reflect _ (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega]
    by_cases hjkn : j ≤ k ∧ k - j ≤ n
    · have cond : m - j ≤ m + n - k ∧ (m + n - k) - (m - j) ≤ n := by omega
      rw [ite_eq_left cond, ite_eq_left hjkn, genStirlingCDPrime_of_le c d s q hjm,
        show (m + n - k) - (m - j) = n - (k - j) by omega, Nat.cast_sub hjm]
    · have cond : ¬ (m - j ≤ m + n - k ∧ (m + n - k) - (m - j) ≤ n) := by omega
      rw [ite_eq_right cond, ite_eq_right hjkn]
  · have hlt : n + m < k := Nat.lt_of_not_ge hknm
    rw [genStirlingCDPrime_of_lt c d s q hlt]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ite_eq_right (by omega : ¬ (j ≤ k ∧ k - j ≤ n))]

/-! ### First Type II convolution identities (Theorem 10, `main.tex:363-383`) -/

/-- First convolution identity for $S^{c,d}_{s,q}[n+m, k]$ (`1 ≤ m ∨ d = 0`). -/
theorem genStirlingCD_add_oh (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ)
    (hm : 1 ≤ m ∨ d = 0) :
    genStirlingCD c d s q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirlingCD c d s q m j *
            q ^ ((r : ℝ) * (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))) *
            QAnalogue.qBinom (q ^ (c + s - 1)) n r * genStirlingCD c 0 s q r (k - j) *
            ∏ i ∈ Finset.range (n - r),
              Real.qBracket q (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) +
                (c + s - 1) * (i : ℝ))
        else 0 := by
  rw [rookWeightSum_jCD_split_typeII c d s hq n m k hm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · by_cases hkj : k - j ≤ n
    · rw [ite_eq_left ⟨hjk, hkj⟩,
        lemmaAlpha_general_oh n (k - j) hkj (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))
          c _ s hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left hjk, mul_comm (r : ℝ) _]
      ring
    · have hgt : n < k - j := Nat.lt_of_not_ge hkj
      rw [ite_eq_right (by tauto)]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ite_eq_left hjk, genStirlingCD_of_lt c 0 s q
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hgt)]
      ring
  · rw [ite_eq_right (by tauto)]
    symm
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right hjk

/-- Unconditional first convolution identity for $S'^{c,d}_{s,q}[n+m, k]$. -/
theorem genStirlingCDPrime_add_oh (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    genStirlingCDPrime c d s q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirlingCDPrime c d s q m j *
            q ^ ((r : ℝ) * (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))) *
            QAnalogue.qBinom (q ^ (c + s - 1)) n r * genStirlingCDPrime c 0 s q r (k - j) *
            ∏ i ∈ Finset.range (n - r),
              Real.qBracket q (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) +
                (c + s - 1) * (i : ℝ))
        else 0 := by
  rw [rookWeightSum_jCDPrime_split c d s hq n m k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · by_cases hkj : k - j ≤ n
    · rw [ite_eq_left ⟨hjk, hkj⟩,
        lemmaAlpha_general_oh n (k - j) hkj (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))
          c _ s hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left hjk, genStirlingCD_zero_eq_genStirlingCDPrime_zero c s hq r (k - j),
        mul_comm (r : ℝ) _]
      ring
    · have hgt : n < k - j := Nat.lt_of_not_ge hkj
      rw [ite_eq_right (by tauto)]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ite_eq_left hjk, genStirlingCDPrime_of_lt c 0 s q
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hgt)]
      ring
  · rw [ite_eq_right (by tauto)]
    symm
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right hjk

/-- First Type II convolution identity for $S^{1,1,q}_{n+m, k}(\alpha, \beta, \rho)$. -/
theorem rwStirling1_add_oh (α β ρ : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    rwStirling1 α β ρ q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          rwStirling1 α β ρ q m j * q ^ ((r : ℝ) * (β * (j : ℝ) - α * (m : ℝ) + ρ)) *
            QAnalogue.qBinom (q ^ (-α)) n r * rwStirling1 α β 0 q r (k - j) *
            ∏ i ∈ Finset.range (n - r),
              Real.qBracket q (β * (j : ℝ) + ρ - α * ((m : ℝ) + (i : ℝ)))
        else 0 := by
  have h := genStirlingCDPrime_add_oh (β - α) ρ (1 - β) hq n m k
  simp only [genStirlingCDPrime_eq_rwStirling1 α β ρ hq,
    genStirlingCDPrime_eq_rwStirling1 α β 0 hq] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjk
  · have hexp1 : ρ + (m : ℝ) * (β - α) + ((m : ℝ) - (j : ℝ)) * (1 - β - 1) =
        β * (j : ℝ) - α * (m : ℝ) + ρ := by ring
    have hexp2 : β - α + (1 - β) - 1 = -α := by ring
    have hprod : (∏ i ∈ Finset.range (n - r), Real.qBracket q (ρ + (m : ℝ) * (β - α) +
        ((m : ℝ) - (j : ℝ)) * (1 - β - 1) + (β - α + (1 - β) - 1) * (i : ℝ))) =
        ∏ i ∈ Finset.range (n - r),
          Real.qBracket q (β * (j : ℝ) + ρ - α * ((m : ℝ) + (i : ℝ))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    rw [hprod, hexp1, hexp2]
  · rfl

/-! ### Generalized Bell polynomial convolution identity and classical specialization -/

/-- Spivey-type convolution identity for the Remmel-Wachs $(1,q)$-Bell polynomial
$B^{1,1,q}_{n+m; x}(\alpha, \beta, \rho)$. -/
theorem rwBellPoly_add (α β ρ : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) (x : ℝ) :
    rwBellPoly α β ρ q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        rwStirling1 α β ρ q m j * q ^ ((r : ℝ) * (β * (j : ℝ) - α * (m : ℝ) + ρ)) *
          QAnalogue.qBinom (q ^ (-α)) n r * rwBellPoly α β 0 q r x * x ^ j *
          ∏ i ∈ Finset.range (n - r),
            Real.qBracket q (β * (j : ℝ) + ρ - α * ((m : ℝ) + (i : ℝ))) := by
  rw [rwBellPoly_def]
  simp_rw [rwStirling1_add_oh α β ρ hq n m, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let c₁ : ℝ := rwStirling1 α β ρ q m j * q ^ ((r : ℝ) * (β * (j : ℝ) - α * (m : ℝ) + ρ)) *
    QAnalogue.qBinom (q ^ (-α)) n r
  let c₂ : ℝ := ∏ i ∈ Finset.range (n - r),
    Real.qBracket q (β * (j : ℝ) + ρ - α * ((m : ℝ) + (i : ℝ)))
  have hsumk : (∑ k ∈ Finset.range (n + m + 1),
      (if j ≤ k then c₁ * rwStirling1 α β 0 q r (k - j) * c₂ else 0) * x ^ k) =
      c₁ * (∑ t ∈ Finset.range (r + 1), rwStirling1 α β 0 q r t * x ^ t) * x ^ j * c₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + m + 1))
      (fun k ↦ j ≤ k ∧ k - j ≤ r)]
    have hrest : (∑ k ∈ (Finset.range (n + m + 1)).filter (fun k ↦ ¬ (j ≤ k ∧ k - j ≤ r)),
        (if j ≤ k then c₁ * rwStirling1 α β 0 q r (k - j) * c₂ else 0) * x ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnot := (Finset.mem_filter.mp hk).2
      by_cases hjk : j ≤ k
      · have hlt : r < k - j := by omega
        rw [ite_eq_left hjk, rwStirling1_of_lt α β 0 q hlt]
        ring
      · rw [ite_eq_right hjk, zero_mul]
    rw [hrest, add_zero, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun t _ ↦ j + t) ?_ ?_ ?_ ?_
    · intro t ht
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · intro t₁ _ t₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      rw [ite_eq_left (Nat.le_add_right j t), Nat.add_sub_cancel_left, pow_add]
      ring
  simpa [c₁, c₂, rwBellPoly_def] using hsumk

/-- Classical $q = 1$ specialization of `rwBellPoly_add` in terms of `hsuShiueS1`. -/
theorem rwBellPoly_add_one (α β ρ : ℝ) (n m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + m + 1), hsuShiueS1 α β ρ (n + m) k * x ^ k) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        hsuShiueS1 α β ρ m j * (Nat.choose n r : ℝ) *
          (∑ k ∈ Finset.range (r + 1), hsuShiueS1 α β 0 r k * x ^ k) * x ^ j *
          ∏ i ∈ Finset.range (n - r), (β * (j : ℝ) + ρ - α * ((m : ℝ) + (i : ℝ))) := by
  have h := rwBellPoly_add α β ρ zero_lt_one n m x
  simpa [rwBellPoly_def, rwStirling1_one_eq_hsuShiueS1, Real.one_rpow,
    QAnalogue.qBinom_one_left, Real.qBracket_one_left] using h

/-! ### Second Type II convolution identities (Theorem 12, `main.tex:395-405`) -/

/-- Second convolution identity for $S^{c,d}_{s,q}[n+m, k]$ (`1 ≤ m ∨ d = 0`). -/
theorem genStirlingCD_add_ne (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ)
    (hm : 1 ≤ m ∨ d = 0) :
    genStirlingCD c d s q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirlingCD c d s q m j *
            q ^ ((d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirlingCD c 0 s q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) +
                (i : ℝ) * (s - 1))
        else 0 := by
  rw [rookWeightSum_jCD_split_typeII c d s hq n m k hm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · by_cases hkj : k - j ≤ n
    · rw [ite_eq_left ⟨hjk, hkj⟩,
        lemmaAlpha_general_oh1 n (k - j) hkj (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))
          c _ s hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left hjk, Nat.cast_sub hjk]
      ring
    · have hgt : n < k - j := Nat.lt_of_not_ge hkj
      rw [ite_eq_right (by tauto)]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ite_eq_left hjk, QAnalogue.qBinom_eq_zero_of_lt _
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hgt)]
      ring
  · rw [ite_eq_right (by tauto)]
    symm
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right hjk

/-- Unconditional second convolution identity for $S'^{c,d}_{s,q}[n+m, k]$. -/
theorem genStirlingCDPrime_add_ne (c d s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    genStirlingCDPrime c d s q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirlingCDPrime c d s q m j *
            q ^ ((d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirlingCDPrime c 0 s q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) +
                (i : ℝ) * (s - 1))
        else 0 := by
  rw [rookWeightSum_jCDPrime_split c d s hq n m k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · by_cases hkj : k - j ≤ n
    · rw [ite_eq_left ⟨hjk, hkj⟩,
        lemmaAlpha_general_oh1 n (k - j) hkj (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))
          c _ s hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_left hjk, Nat.cast_sub hjk,
        genStirlingCD_zero_eq_genStirlingCDPrime_zero c s hq n r]
      ring
    · have hgt : n < k - j := Nat.lt_of_not_ge hkj
      rw [ite_eq_right (by tauto)]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ite_eq_left hjk, QAnalogue.qBinom_eq_zero_of_lt _
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hgt)]
      ring
  · rw [ite_eq_right (by tauto)]
    symm
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right hjk

/-- Second Type II convolution identity for $S^{1,1,q}_{n+m, k}(\alpha, \beta, \rho)$. -/
theorem rwStirling1_add_ne (α β ρ : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    rwStirling1 α β ρ q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          rwStirling1 α β ρ q m j *
            q ^ ((ρ - α * (m : ℝ) + β * (j : ℝ)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (-β)) r (k - j) * rwStirling1 α β 0 q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q (ρ - α * (m : ℝ) + β * ((j : ℝ) - (i : ℝ)))
        else 0 := by
  have h := genStirlingCDPrime_add_ne (β - α) ρ (1 - β) hq n m k
  simp only [genStirlingCDPrime_eq_rwStirling1 α β ρ hq,
    genStirlingCDPrime_eq_rwStirling1 α β 0 hq] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjk
  · have hexp1 : ρ + (m : ℝ) * (β - α) + ((m : ℝ) - (j : ℝ)) * (1 - β - 1) =
        ρ - α * (m : ℝ) + β * (j : ℝ) := by ring
    have hexp2 : (1 - β - 1 : ℝ) = -β := by ring
    have hprod : (∏ i ∈ Finset.range (r - (k - j)), Real.qBracket q (ρ + (m : ℝ) * (β - α) +
        ((m : ℝ) - (j : ℝ)) * (1 - β - 1) + (i : ℝ) * (1 - β - 1))) =
        ∏ i ∈ Finset.range (r - (k - j)),
          Real.qBracket q (ρ - α * (m : ℝ) + β * ((j : ℝ) - (i : ℝ))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    rw [hprod, hexp1, hexp2]
  · rfl

end

end Papers.arxiv_1410_0742
