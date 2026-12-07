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

public import Papers.arxiv_1410_0742.RookModel
public import PaperLib.Combinatorics.Enumerative.QStirling
public import PaperLib.Combinatorics.Enumerative.QStirlingFirst
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring

/-!
# Goldman-Haglund Equivalence, Jump Boards, Recurrence, and Specializations

Establishes the equivalence between the default rook model and the modified Goldman-Haglund
cell-weight model (Remark 2), identifies $m$-jump board rook weight sums with $S^{m,0}_{s,q}[n,k]$
(Remark 6), proves the recurrence and initial conditions (Proposition 1) for $S_{s,q}[n,k]$, and
derives its specializations to $q$-Stirling, classical Stirling, Bell, factorial, and $q$-factorial
numbers.

## Main declarations

- `rooksRightSameRow`, `ghCellWeight`, `placementWeight_defaultRule_eq_gh`
- `jJumpBoard`, `jJumpBoard_colSum_eq_jCD`, `rookWeightSum_jJumpBoard_eq_genStirlingCD`
- `genStirling_zero_zero`, `genStirling_succ_zero`, `genStirling_zero_succ`,
  `genStirling_zero_right`, `genStirling_zero_left`, `genStirling_succ_succ`, `genStirling_rec`
- `genStirling_zero_eq_qStirlingSecond`, `genStirling_one_eq_qUnsignedStirlingFirst`,
  `genStirling_zero_one`, `genStirling_one_one`, `genBell_zero_one`, `genBell_one_one`,
  `genBell_one_eq_qFactorial`

## Source correspondence

- `arXiv:1410.0742v4`, `main.tex` Section 2 (Proposition 1, Remark 2, `L147-174`) and Section 4
  (Remark 6, `L349-350`), under standard Lean axioms.

## Formalization notes

- Remark 6 (`main.tex:349-350`) refers to $J^{c,d}_{n-1}$ (`n - 1` columns) with $c = m, d = 0$
  and writes that $Jb_{n,m}$ and $J^{m,0}_{n-1}$ have "identical column pre-weights". The matching
  board has `n` columns (`jCD n m 0`), and for $m \neq 1, n \ge 2$ only the column pre-weight sums
  agree (`jJumpBoard_colSum_eq_jCD`). See `erratum_jJumpBoard_literal_349` (`Errata.lean`).
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Goldman-Haglund equivalence and $m$-jump boards -/

/-- Number of rooks in placement `ϕ` strictly to the right of column `j` and in row `r`. -/
def rooksRightSameRow {n : ℕ} {h : Fin n → ℕ} (ϕ : RookPlacement h)
    (j : Fin n) (r : Fin (h j)) : ℕ :=
  #{j₁ : Fin n | j₁ < j ∧ ∃ r₁ : Fin (h j₁), ϕ.pos j₁ = some r₁ ∧ r₁.1 = r.1}

/-- Unfolding identity for `rooksRightSameRow`. -/
theorem rooksRightSameRow_def {n : ℕ} {h : Fin n → ℕ} (ϕ : RookPlacement h)
    (j : Fin n) (r : Fin (h j)) :
    rooksRightSameRow ϕ j r =
      #{j₁ : Fin n | j₁ < j ∧ ∃ r₁ : Fin (h j₁), ϕ.pos j₁ = some r₁ ∧ r₁.1 = r.1} := by
  rw [rooksRightSameRow]

/-- Cell weight in the modified Goldman-Haglund rook model. -/
noncomputable def ghCellWeight {n : ℕ} {h : Fin n → ℕ} (s q : ℝ) (ϕ : RookPlacement h)
    (j : Fin n) (r : Fin (h j)) : ℝ :=
  let v : ℝ := (rooksRightSameRow ϕ j r : ℝ)
  if ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧ r < r₀ then 1
  else if ϕ.pos j = some r then Real.qBracket q ((s - 1) * v + 1)
  else q ^ ((s - 1) * v + 1)

/-- Unfolding identity for `ghCellWeight`. -/
theorem ghCellWeight_def {n : ℕ} {h : Fin n → ℕ} (s q : ℝ) (ϕ : RookPlacement h)
    (j : Fin n) (r : Fin (h j)) :
    ghCellWeight s q ϕ j r =
      let v : ℝ := (rooksRightSameRow ϕ j r : ℝ)
      if ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧ r < r₀ then 1
      else if ϕ.pos j = some r then Real.qBracket q ((s - 1) * v + 1)
      else q ^ ((s - 1) * v + 1) := by
  rw [ghCellWeight]

/-- Equivalence with the modified Goldman-Haglund model: on any monotone board whose cells
have default pre-weight `1`, `placementWeight` under `defaultRule` equals the product of
`ghCellWeight` over all cells (`main.tex:161-174`). -/
theorem placementWeight_defaultRule_eq_gh {n : ℕ} (B : WeightedBoard n)
    (hh : Monotone B.height) (h1 : ∀ j r, B.defaultPW j r = 1)
    (s q : ℝ) (ϕ : RookPlacement B.height) :
    placementWeight B (defaultRule hh) s q ϕ =
      ∏ j : Fin n, ∏ r : Fin (B.height j), ghCellWeight s q ϕ j r := by
  rw [placementWeight_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [colWeight_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [ghCellWeight_def]
  by_cases hlt_rook : ∃ r₀ : Fin (B.height j), ϕ.pos j = some r₀ ∧ r < r₀
  · obtain ⟨r₀, hr₀, hlt⟩ := hlt_rook
    rw [cellWeight_of_lt_rook B (defaultRule hh) s q hr₀ hlt,
      ite_eq_left_iff.mpr (fun h ↦ (h ⟨r₀, hr₀, hlt⟩).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt_rook h).elim)]
    have hfilter :
        (Finset.univ.filter fun j₁ : Fin n ↦
          ∃ (hlt : j₁ < j) (r₁ : Fin (B.height j₁)),
            ϕ.pos j₁ = some r₁ ∧
            (defaultRule hh).target ϕ j₁ j hlt r₁ (Nat.zero_lt_of_lt r.2) = r) =
        (Finset.univ.filter fun j₁ : Fin n ↦
          j₁ < j ∧ ∃ r₁ : Fin (B.height j₁), ϕ.pos j₁ = some r₁ ∧ r₁.1 = r.1) := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff]
      exact ⟨fun ⟨hlt, r₁, hsome, hval⟩ ↦ ⟨hlt, r₁, hsome, hval⟩,
        fun ⟨hlt, r₁, hsome, hval⟩ ↦ ⟨hlt, r₁, hsome, hval⟩⟩
    have heff :
        effectivePreweight B (defaultRule hh) s ϕ j r =
          (s - 1) * (rooksRightSameRow ϕ j r : ℝ) + 1 := by
      rw [effectivePreweight_of_not_lt_rook B (defaultRule hh) s hlt_rook, h1 j r, hfilter,
        ← rooksRightSameRow_def, add_comm]
    rw [cellWeight_def, heff]

/-- The $m$-jump board $Jb_{n,m}$ with column heights $0, m, 2m, \dots, (n-1)m$ and default
pre-weights `1`. -/
@[expose] noncomputable def jJumpBoard (n m : ℕ) : WeightedBoard n where
  height j := m * j.1
  defaultPW _ _ := 1

/-- Column height of `jJumpBoard n m` at column `j`. -/
@[simp]
theorem jJumpBoard_height (n m : ℕ) (j : Fin n) : (jJumpBoard n m).height j = m * j.1 := rfl

/-- Default pre-weight of `jJumpBoard n m`. -/
@[simp]
theorem jJumpBoard_defaultPW (n m : ℕ) (j : Fin n) (r : Fin ((jJumpBoard n m).height j)) :
    (jJumpBoard n m).defaultPW j r = 1 := rfl

/-- Monotonicity of column heights for `jJumpBoard n m`. -/
theorem jJumpBoard_height_mono (n m : ℕ) : Monotone (jJumpBoard n m).height :=
  fun _ _ h ↦ Nat.mul_le_mul_left m h

/-- Matching column default pre-weight sums between $Jb_{n,m}$ and $J^{m,0}_n$ (`main.tex:349`,
with width `n - 1` repaired to `n`). -/
theorem jJumpBoard_colSum_eq_jCD (n m : ℕ) (j : Fin n) :
    (∑ r : Fin ((jJumpBoard n m).height j), (jJumpBoard n m).defaultPW j r) =
      ∑ r : Fin ((jCD n (m : ℝ) 0).height j), (jCD n (m : ℝ) 0).defaultPW j r := by
  simp_rw [jJumpBoard_defaultPW, jCD_defaultPW, add_zero, ite_self]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_fin, Finset.card_fin,
    jJumpBoard_height, jCD_height]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The $(n - k)$-rook weight sum on the $m$-jump board $Jb_{n,m}$ equals the two-parameter
generalized Stirling number $S^{m,0}_{s,q}[n,k]$ for $k \le n$ (`main.tex:349-350`, repaired from
$J^{m,0}_{n-1}$ to $J^{m,0}_n$). -/
theorem rookWeightSum_jJumpBoard_eq_genStirlingCD (n m k : ℕ) (hkn : k ≤ n)
    (R : RookRule (jJumpBoard n m).height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jJumpBoard n m) R s q (n - k) = genStirlingCD (m : ℝ) 0 s q n k := by
  rw [genStirlingCD_of_le (m : ℝ) 0 s q hkn]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero]
    rw [rookWeightSum_eq_sum_powersetCard (jJumpBoard n 0) R s hq (n - k),
      rookWeightSum_eq_sum_powersetCard (jCD n 0 0) _ s hq (n - k)]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 = 0
      · simp [colSetWeight_def, jJumpBoard_height, jCD_height, hj]
      · simp_rw [colSetWeight_def, colTotalSum_def, jCD_defaultPW]
        simp [jJumpBoard_height, jCD_height, hj]
    · have hpos : 0 < n - k := Nat.sub_pos_of_lt hlt
      have h1 :
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
            ∏ j : Fin n, colSetWeight (jJumpBoard n 0) s q S j) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hcard : #S = n - k := (Finset.mem_powersetCard.mp hS).2
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hcard.symm ▸ hpos)
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [colSetWeight_def, jJumpBoard_height, hj₀]
      have h2 :
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
            ∏ j : Fin n, colSetWeight (jCD n 0 0) s q S j) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hcard : #S = n - k := (Finset.mem_powersetCard.mp hS).2
        have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hpos)
        let j₀ : Fin n := S.min' hne
        have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
        have hfilt : S.filter (· < j₀) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro hx
          exact S.min'_le x hx
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        by_cases hjz : (jCD n 0 0).height j₀ = 0
        · simp only [colSetWeight_def, hjz, hj₀, ↓reduceIte]
        · have hsum0 : colTotalSum (jCD n 0 0) s S j₀ = 0 := by
            simp_rw [colTotalSum_def, jCD_defaultPW]
            simp [hfilt]
          simp only [colSetWeight_def, hjz, hj₀, hsum0, ↓reduceIte, Real.qBracket_zero]
      rw [h1, h2]
  · refine rookWeightSum_eq_of_colSum (jJumpBoard n m) (jCD n (m : ℝ) 0) R
        (defaultRule (jBoard_height_mono n)) s hq (n - k) fun j ↦ ?_
    exact ⟨by rw [jJumpBoard_height, jCD_height, Nat.mul_eq_zero, or_iff_right hm],
      fun _ ↦ jJumpBoard_colSum_eq_jCD n m j⟩

/-! ### Recurrence and specializations of $S_{s,q}[n,k]$ -/

/-- Initial condition $S_{s,q}[0,0] = 1$. -/
theorem genStirling_zero_zero (s q : ℝ) : genStirling s q 0 0 = 1 := by
  rw [genStirling_of_le s q (le_refl 0), Nat.sub_self, rookWeightSum_def]
  let ϕ₀ : RookPlacement (jBoard 0).height := ⟨fun j ↦ Fin.elim0 j⟩
  have hcard : placementsOfCard (jBoard 0).height 0 = {ϕ₀} := by
    ext ϕ
    simp only [mem_placementsOfCard, Finset.mem_singleton]
    constructor
    · intro _
      rw [RookPlacement.ext_iff]
      funext j
      exact Fin.elim0 j
    · rintro rfl
      simp [RookPlacement.rookCount_def]
  rw [hcard, Finset.sum_singleton, placementWeight_def, Fin.prod_univ_zero]

/-- Initial condition $S_{s,q}[n+1,0] = 0$. -/
theorem genStirling_succ_zero (s q : ℝ) (n : ℕ) : genStirling s q (n + 1) 0 = 0 := by
  rw [genStirling_of_le s q (Nat.zero_le _), Nat.sub_zero, rookWeightSum_def]
  have hempty : placementsOfCard (jBoard (n + 1)).height (n + 1) = ∅ := by
    ext ϕ
    simp only [mem_placementsOfCard, Finset.notMem_empty, iff_false]
    have hnone : ϕ.pos 0 = none := by
      cases h : ϕ.pos 0 with
      | none => rfl
      | some r => exact absurd r.2 (by simp [jBoard_height])
    have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ (ϕ.pos j).isSome) ⊆
        Finset.univ.erase 0 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
      rintro rfl
      simp [hnone] at hj
    have hle : ϕ.rookCount ≤ #(Finset.univ.erase (0 : Fin (n + 1))) := by
      rw [RookPlacement.rookCount_def]
      exact Finset.card_le_card hsub
    have hcard_erase : #(Finset.univ.erase (0 : Fin (n + 1))) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    omega
  rw [hempty, Finset.sum_empty]

/-- Initial condition $S_{s,q}[0,k+1] = 0$. -/
theorem genStirling_zero_succ (s q : ℝ) (k : ℕ) : genStirling s q 0 (k + 1) = 0 :=
  genStirling_of_lt s q (Nat.zero_lt_succ k)

/-- Initial condition $S_{s,q}[n,0] = \delta_{0,n}$ (`main.tex:151`). -/
theorem genStirling_zero_right (s q : ℝ) (n : ℕ) :
    genStirling s q n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [genStirling_zero_zero]
  | succ n => simp [genStirling_succ_zero]

/-- Initial condition $S_{s,q}[0,n] = \delta_{0,n}$ (`main.tex:151`). -/
theorem genStirling_zero_left (s q : ℝ) (n : ℕ) :
    genStirling s q 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [genStirling_zero_zero]
  | succ n => simp

private theorem rookWeightSum_jBoard_init (n : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ) :
    rookWeightSum (jBoard (n + 1)).init (defaultRule (jBoard_height_mono n)) s q m =
      rookWeightSum (jBoard n) (defaultRule (jBoard_height_mono n)) s q m :=
  rookWeightSum_eq_of_colSum _ _ _ _ s hq m fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

/-- Recurrence for $S_{s,q}[n+1,k+1]$. -/
theorem genStirling_succ_succ (s : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirling s q (n + 1) (k + 1) =
      q ^ (s * (n : ℝ) - (s - 1) * (k : ℝ)) * genStirling s q n k +
        Real.qBracket q (s * (n : ℝ) - (s - 1) * ((k : ℝ) + 1)) * genStirling s q n (k + 1) := by
  by_cases hkn : k ≤ n
  · rw [genStirling_of_le s q (Nat.succ_le_succ hkn), Nat.succ_sub_succ]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [Nat.sub_self,
        rookWeightSum_succ_zero_eq (jBoard (k + 1)) _ (defaultRule (jBoard_height_mono k)) s hq,
        rookWeightSum_jBoard_init k s hq 0,
        genStirling_of_lt s q (Nat.lt_succ_self k), mul_zero, add_zero,
        genStirling_of_le s q (le_refl k), Nat.sub_self]
      congr 1
      by_cases hk0 : k = 0
      · subst hk0
        simp [jBoard_height]
      · have hexp : s * (k : ℝ) - (s - 1) * (k : ℝ) = (k : ℝ) := by ring
        simp_rw [jBoard_defaultPW]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp only [jBoard_height, Fin.val_last, hk0, ↓reduceIte, hexp]
    · have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hn0 : n ≠ 0 := by omega
      have hht : (jBoard (n + 1)).height (Fin.last n) = n := by simp [jBoard_height]
      rw [hnk,
        rookWeightSum_succ_succ_eq (jBoard (n + 1)) _ (defaultRule (jBoard_height_mono n)) s hq
          (n - (k + 1)),
        rookWeightSum_jBoard_init n s hq _, rookWeightSum_jBoard_init n s hq _, ← hnk,
        genStirling_of_le s q hkn, genStirling_of_le s q hlt]
      have hdef_sum :
          (∑ r : Fin ((jBoard (n + 1)).height (Fin.last n)),
            (jBoard (n + 1)).defaultPW (Fin.last n) r) = (n : ℝ) := by
        simp_rw [jBoard_defaultPW]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          hht]
      have hcast1 :
          (n : ℝ) + (s - 1) * ((n - k : ℕ) : ℝ) = s * (n : ℝ) - (s - 1) * (k : ℝ) := by
        rw [Nat.cast_sub hkn]
        ring
      have hcast2 :
          (n : ℝ) + (s - 1) * ((n - (k + 1) : ℕ) : ℝ) =
            s * (n : ℝ) - (s - 1) * ((k : ℝ) + 1) := by
        rw [Nat.cast_sub hlt]
        push_cast
        ring
      rw [hdef_sum, hht, ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), hcast1, hcast2, Nat.succ_eq_add_one]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [genStirling_of_lt s q (Nat.succ_lt_succ hlt), genStirling_of_lt s q hlt,
      genStirling_of_lt s q (Nat.lt_succ_of_lt hlt)]
    simp

/-- Recurrence for $S_{s,q}[n,k]$ for $1 \le n$ and $1 \le k$
(Proposition 1, `main.tex:147-156`). -/
theorem genStirling_rec (s : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    genStirling s q n k =
      q ^ (s * ((n : ℝ) - 1) - (s - 1) * ((k : ℝ) - 1)) * genStirling s q (n - 1) (k - 1) +
        Real.qBracket q (s * ((n : ℝ) - 1) - (s - 1) * (k : ℝ)) * genStirling s q (n - 1) k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := genStirling_succ_succ s hq n' k'
  push_cast at h ⊢
  simpa [add_sub_cancel_right] using h

/-- Specialization $S_{0,q}[n,k] = S_q(n,k)$ to the $q$-Stirling numbers of the second kind. -/
theorem genStirling_zero_eq_qStirlingSecond {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirling 0 q n k = QAnalogue.qStirlingSecond q n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rw [genStirling_zero_zero, QAnalogue.qStirlingSecond_zero_zero]
      | succ k' => rw [genStirling_zero_succ, QAnalogue.qStirlingSecond_zero_succ]
  | succ n ih =>
      cases k with
      | zero => rw [genStirling_succ_zero, QAnalogue.qStirlingSecond_succ_zero]
      | succ k' =>
          rw [genStirling_succ_succ 0 hq n k', QAnalogue.qStirlingSecond_succ_succ, ih k',
            ih (k' + 1)]
          have hexp1 : 0 * (n : ℝ) - (0 - 1) * (k' : ℝ) = (k' : ℝ) := by ring
          have hexp2 : 0 * (n : ℝ) - (0 - 1) * ((k' : ℝ) + 1) = ((k' + 1 : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hexp1, hexp2, Real.rpow_natCast, real_qBracket_natCast hq]

/-- Specialization $S_{1,q}[n,k] = c_q(n,k)$ to the unsigned $q$-Stirling numbers of the first
kind. -/
theorem genStirling_one_eq_qUnsignedStirlingFirst {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirling 1 q n k = PaperLib.QAnalogue.qUnsignedStirlingFirst q n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rw [genStirling_zero_zero, PaperLib.QAnalogue.qUnsignedStirlingFirst_zero_zero]
      | succ k' => rw [genStirling_zero_succ, PaperLib.QAnalogue.qUnsignedStirlingFirst_def]
  | succ n ih =>
      cases k with
      | zero => rw [genStirling_succ_zero, PaperLib.QAnalogue.qUnsignedStirlingFirst_def]
      | succ k' =>
          rw [genStirling_succ_succ 1 hq n k', PaperLib.QAnalogue.qUnsignedStirlingFirst_def, ih k',
            ih (k' + 1)]
          have hexp1 : 1 * (n : ℝ) - (1 - 1) * (k' : ℝ) = (n : ℝ) := by ring
          have hexp2 : 1 * (n : ℝ) - (1 - 1) * ((k' : ℝ) + 1) = (n : ℝ) := by ring
          rw [hexp1, hexp2, Real.rpow_natCast, real_qBracket_natCast hq, add_comm]

/-- Specialization $S_{0,1}[n,k] = S(n,k)$ to the classical Stirling numbers of the second
kind (`main.tex:158`). -/
theorem genStirling_zero_one (n k : ℕ) :
    genStirling 0 1 n k = (Nat.stirlingSecond n k : ℝ) := by
  rw [genStirling_zero_eq_qStirlingSecond zero_lt_one, QAnalogue.qStirlingSecond_one_left]

/-- Specialization $S_{1,1}[n,k] = c(n,k)$ to the unsigned Stirling numbers of the first
kind (`main.tex:158`). -/
theorem genStirling_one_one (n k : ℕ) :
    genStirling 1 1 n k = (Nat.stirlingFirst n k : ℝ) := by
  rw [genStirling_one_eq_qUnsignedStirlingFirst zero_lt_one]
  by_cases hkn : k ≤ n
  · rw [PaperLib.QAnalogue.qUnsignedStirlingFirst_one_left_eq_signed,
      Nat.signedStirlingFirst_def]
    push_cast
    have hpow : (-1 : ℝ) ^ (n + k) * (-1 : ℝ) ^ (n - k) = 1 := by
      rw [← pow_add, show n + k + (n - k) = 2 * n by omega, pow_mul]
      norm_num
    rw [← mul_assoc, hpow, one_mul]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [PaperLib.QAnalogue.qUnsignedStirlingFirst_of_lt _ hlt,
      Nat.stirlingFirst_eq_zero_of_lt hlt]
    simp

/-- Specialization $B_{0,1}[n] = B(n)$ to the classical Bell numbers. -/
theorem genBell_zero_one (n : ℕ) : genBell 0 1 n = (Nat.bell n : ℝ) := by
  rw [genBell_def, Nat.bell_eq_sum_stirlingSecond]
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ genStirling_zero_one n k

/-- Specialization $B_{1,1}[n] = n!$ to factorials. -/
theorem genBell_one_one (n : ℕ) : genBell 1 1 n = (n.factorial : ℝ) := by
  rw [genBell_def, ← Nat.sum_stirlingFirst]
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ genStirling_one_one n k

/-- Specialization $B_{1,q}[n] = [n]_q!$ to the $q$-factorials (Section 5 Remark,
`main.tex:407`). -/
theorem genBell_one_eq_qFactorial {q : ℝ} (hq : 0 < q) (n : ℕ) :
    genBell 1 q n = QAnalogue.qFactorial q n := by
  rw [genBell_def, ← PaperLib.QAnalogue.sum_qUnsignedStirlingFirst q n]
  exact Finset.sum_congr rfl fun k _ ↦ genStirling_one_eq_qUnsignedStirlingFirst hq n k

end

end Papers.arxiv_1410_0742
