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

public import Papers.arxiv_1410_0742.StirlingSpecialization
public import Papers.arxiv_1410_0742.HsuShiue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Discrepancy Counterexamples and Joint Non-Vacuity Witness

Provides explicit standard-Lean-axioms counterexamples for all nine source discrepancy groups in
`arXiv:1410.0742v4` (`main.tex`), together with a joint intended-domain non-vacuity witness.

## Main declarations

- `jCDLiteral`: literal transcription of the board $J^{c,d}_n$ from `main.tex:344`.
- `rwPQStirling1Literal`, `rwPQStirling2Literal`: literal Remmel-Wachs $(p,q)$ recurrences with
  $S_{n+1,0} = 0$ from `main.tex:337-338, 340`.
- `erratum_lemma1_jBoard_false`: counterexample to Lemma 3 (`main.tex:196`) on $J_1$.
- `erratum_mezo_choose_m_j_ne`: counterexample to Remark 4, Eq. (12) (`main.tex:291`) at
  $(n,m)=(1,2)$.
- `erratum_multiGroup_separator_missing_shift`: counterexample to Proposition 8, Part 2
  (`main.tex:316`) at $j = 3$.
- `erratum_jCDLiteral_one_zero_ne_jBoard`: counterexample showing `jCDLiteral 2 1 0 ≠ jBoard 2`
  and disagreeing rook weight sum (`main.tex:344`).
- `erratum_genStirlingCD_rec_n_one`: counterexample to Proposition 9 (`main.tex:354`) at
  $n = 1, k = 1$.
- `erratum_t1_m_zero`, `erratum_typeII_ne_m_zero`: counterexamples to Theorem 10 (`main.tex:366`)
  and Theorem 12 (`main.tex:397`) at $m = 0$.
- `erratum_hsuShiue_swap_333`, `erratum_rwPQStirling_zero_zero_340`,
  `erratum_rwStirling1_k_zero_340`, `erratum_rwPQStirling_duality_340`,
  `erratum_genStirlingCD_rwStirling1_358`, `erratum_t1_rw_370`, `erratum_mezz_rw_389`,
  `erratum_typeII_ne_401`: counterexamples to the Hsu-Shiue and Remmel-Wachs statements in
  Section 4 (`main.tex:333, 337-340`), Proposition 9 (`main.tex:358`), Theorem 10 (`main.tex:370`),
  Corollary 11 / Eq. (13) (`main.tex:389`), and Theorem 12 / Eq. (14) (`main.tex:401`).
- `erratum_jJumpBoard_literal_349`: counterexample to Remark 6 (`main.tex:349-350`) on $m$-jump
  boards.
- `erratum_remark407_false`: refutation of the Section 5 remark (`main.tex:407`) rejecting
  $[n]_q! = \sum_{k=0}^n S_{1,q}[n,k]$.
- `intended_domain_nonvacuous`: concrete joint witness on the intended parameter domain.

## Source correspondence

- `arXiv:1410.0742v4`, `main.tex:196, 291, 316, 333, 337-340, 344, 349-350, 354, 358, 366, 370,
  389, 397, 401, 407`, under standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Private evaluation helpers -/

private lemma qBracket_two (t : ℝ) : Real.qBracket (2 : ℝ) t = (2 : ℝ) ^ t - 1 := by
  rw [real_qBracket_ne_one (by norm_num)]
  norm_num

private lemma qBracket_two_nat (n : ℕ) : Real.qBracket (2 : ℝ) (n : ℝ) = (2 : ℝ) ^ n - 1 := by
  rw [qBracket_two, Real.rpow_natCast]

private lemma rookWeightSum_fin0_zero {B : WeightedBoard 0} {R : RookRule B.height}
    (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum B R s q 0 = 1 := by
  rw [rookWeightSum_eq_sum_powersetCard B R s hq 0]
  simp

private lemma rookWeightSum_fin0_succ {B : WeightedBoard 0} {R : RookRule B.height}
    (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    rookWeightSum B R s q (k + 1) = 0 := by
  rw [rookWeightSum_eq_sum_powersetCard B R s hq (k + 1)]
  have hempty : (Finset.univ : Finset (Fin 0)).powersetCard (k + 1) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp
  rw [hempty, Finset.sum_empty]

private lemma genStirlingCD_zero_zero (c d s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirlingCD c d s q 0 0 = 1 := by
  rw [genStirlingCD_of_le c d s q le_rfl, Nat.sub_self]
  exact rookWeightSum_fin0_zero s hq

private lemma genStirlingCD_one_zero (c d s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirlingCD c d s q 1 0 = 0 := by
  rw [genStirlingCD_of_le c d s q (Nat.zero_le 1), Nat.sub_zero,
    rookWeightSum_succ_succ_eq (jCD 1 c d) _ (defaultRule (jBoard_height_mono 0)) s hq 0]
  simp only [jCD_height, Fin.val_last, ↓reduceIte, one_mul, zero_mul, add_zero]
  exact rookWeightSum_fin0_succ s hq 0

private lemma genStirlingCD_one_one (c d s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirlingCD c d s q 1 1 = 1 := by
  rw [genStirlingCD_of_le c d s q le_rfl, Nat.sub_self,
    rookWeightSum_succ_zero_eq (jCD 1 c d) _ (defaultRule (jBoard_height_mono 0)) s hq]
  simp only [jCD_height, Fin.val_last, ↓reduceIte, one_mul]
  exact rookWeightSum_fin0_zero s hq

private lemma rookWeightSum_jCD_init_eq (n : ℕ) (c d s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    rookWeightSum (jCD (n + 1) c d).init (defaultRule (jBoard_height_mono n)) s q k =
      rookWeightSum (jCD n c d) (defaultRule (jBoard_height_mono n)) s q k :=
  rookWeightSum_eq_of_colSum _ _ _ _ s hq k fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

private lemma sum_jCD_two_last_defaultPW (c d : ℝ) :
    (∑ r : Fin ((jCD 2 c d).height (Fin.last 1)), (jCD 2 c d).defaultPW (Fin.last 1) r) =
      c + d := by
  have hht : (jCD 2 c d).height (Fin.last 1) = 1 := by simp
  rw [Fintype.sum_equiv (finCongr hht) _
      (fun r : Fin 1 ↦ (jCD 2 c d).defaultPW (Fin.last 1) ((finCongr hht).symm r))
      (fun x ↦ congrArg _ ((finCongr hht).symm_apply_apply x).symm),
    Fin.sum_univ_one, jCD_defaultPW]
  simp

private lemma genStirlingCD_two_two (c d s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirlingCD c d s q 2 2 = q ^ (c + d) := by
  rw [genStirlingCD_of_le c d s q le_rfl, Nat.sub_self,
    rookWeightSum_succ_zero_eq (jCD 2 c d) _ (defaultRule (jBoard_height_mono 1)) s hq,
    rookWeightSum_jCD_init_eq 1 c d s hq 0, sum_jCD_two_last_defaultPW]
  have h11 : rookWeightSum (jCD 1 c d) (defaultRule (jBoard_height_mono 1)) s q 0 = 1 := by
    simpa [genStirlingCD_of_le c d s q le_rfl] using genStirlingCD_one_one c d s hq
  simp [h11]

private lemma genStirlingCD_two_one (c d s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirlingCD c d s q 2 1 = Real.qBracket q (c + d) := by
  rw [genStirlingCD_of_le c d s q (by omega),
    show 2 - 1 = 0 + 1 from rfl,
    rookWeightSum_succ_succ_eq (jCD 2 c d) _ (defaultRule (jBoard_height_mono 1)) s hq 0,
    rookWeightSum_jCD_init_eq 1 c d s hq 1, rookWeightSum_jCD_init_eq 1 c d s hq 0,
    sum_jCD_two_last_defaultPW]
  have h10 : rookWeightSum (jCD 1 c d) (defaultRule (jBoard_height_mono 1)) s q 1 = 0 := by
    simpa [genStirlingCD_of_le c d s q (Nat.zero_le 1)] using genStirlingCD_one_zero c d s hq
  have h11 : rookWeightSum (jCD 1 c d) (defaultRule (jBoard_height_mono 1)) s q 0 = 1 := by
    simpa [genStirlingCD_of_le c d s q le_rfl] using genStirlingCD_one_one c d s hq
  simp [h10, h11]

/-! ### Note 1: Lemma 3 (`main.tex:196`) -/

/-- Counterexample to Lemma 3 (`main.tex:196`) on $J_1$: column `0` has height `0`, so
neither case of the lemma's partition holds for the empty rook placement. -/
theorem erratum_lemma1_jBoard_false :
    ¬ ∀ (n : ℕ) (ϕ : RookPlacement (jBoard n).height), ∃ C : Finset (Fin n),
      (∀ j ∈ C, ∃ r₀ : Fin ((jBoard n).height j),
        ϕ.pos j = some r₀ ∧ (jBoard n).height j - (1 + #{j' ∈ C | j' < j}) ≤ r₀.1) ∧
      (∀ j ∉ C, 1 + #{j' ∈ C | j' < j} ≤
        #{r : Fin ((jBoard n).height j) |
          ¬ ∃ r₀ : Fin ((jBoard n).height j), ϕ.pos j = some r₀ ∧ r ≤ r₀}) := by
  intro h
  let ϕ : RookPlacement (jBoard 1).height := ⟨fun _ ↦ none⟩
  obtain ⟨C, hC1, hC2⟩ := h 1 ϕ
  by_cases h0 : (0 : Fin 1) ∈ C
  · obtain ⟨r₀, _, _⟩ := hC1 0 h0
    have hlt : r₀.1 < 0 := by simpa [jBoard_height] using r₀.2
    exact Nat.not_lt_zero _ hlt
  · have hle := hC2 0 h0
    have h00 : (jBoard 1).height 0 = 0 := rfl
    have hsub := Finset.card_le_univ
      (Finset.univ.filter fun r : Fin ((jBoard 1).height 0) ↦
        ¬ ∃ r₀ : Fin ((jBoard 1).height 0), ϕ.pos 0 = some r₀ ∧ r ≤ r₀)
    rw [Fintype.card_fin] at hsub
    omega

/-! ### Note 2: Remark 4, Eq. (12) (`main.tex:291`) -/

/-- Counterexample to the literal Mező dual formula (Remark 4, Eq. (12), `main.tex:291`) at
`(n, m) = (1, 2)`: writing $\binom{m}{j}$ instead of $\binom{n}{r}$ evaluates to `6 ≠ 9`. -/
theorem erratum_mezo_choose_m_j_ne :
    let n : ℕ := 1
    let m : ℕ := 2
    ((n + m).factorial : ℝ) ≠
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (Nat.stirlingFirst m j : ℝ) * (m.ascFactorial (n - r) : ℝ) *
          (Nat.choose m j : ℝ) * (r.factorial : ℝ) := by
  dsimp only
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hs0 : Nat.stirlingFirst 2 0 = 0 := rfl
  have hs1 : Nat.stirlingFirst 2 1 = 1 := rfl
  have hs2 : Nat.stirlingFirst 2 2 = 1 := rfl
  have ha0 : Nat.ascFactorial 2 (1 - 0) = 2 := by
    simp [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  have ha1 : Nat.ascFactorial 2 (1 - 1) = 1 := by
    simp [Nat.ascFactorial_zero]
  rw [hs0, hs1, hs2, ha0, ha1]
  norm_num [Nat.factorial, Nat.choose]

/-! ### Note 3: Proposition 8, Part 2 (`main.tex:316`) -/

/-- Counterexample to Proposition 8, Part 2 (`main.tex:316`) at `j = 3`, `n = 0`,
`m = k = ![0, 0, 0]`, `s = 0`, `q = 2`, where omitting the separator-column height shift yields
`2 ≠ 1`. -/
theorem erratum_multiGroup_separator_missing_shift :
    let j : ℕ := 3
    let n : ℕ := 0
    let m : Fin j → ℕ := ![0, 0, 0]
    let k : Fin j → ℕ := ![0, 0, 0]
    let s : ℝ := 0
    let q : ℝ := 2
    genStirling s q (n + j - 1) ((∑ i : Fin j, m i) + j - 1) ≠
      (∏ i : Fin j, q ^ (∑ t ∈ Finset.univ.filter (· < i),
          ((k t : ℝ) + ((k t : ℝ) - (m t : ℝ)) * (s - 1)))) *
        ∏ i : Fin j,
          rookWeightSum
            (jPrimeBoard (k i)
              (∑ t ∈ Finset.univ.filter (· < i),
                ((k t : ℝ) + 1 + ((k t : ℝ) - (m t : ℝ)) * (s - 1))))
            (ruleR (jPrimeBoard_ruleR_valid (k i) _)) s q (k i - m i) := by
  dsimp only
  have hlhs : genStirling 0 (2 : ℝ) (0 + 3 - 1)
      ((∑ i : Fin 3, (![0, 0, 0] : Fin 3 → ℕ) i) + 3 - 1) = 2 := by
    have hsum : (∑ i : Fin 3, (![0, 0, 0] : Fin 3 → ℕ) i) = 0 := by
      simp [Fin.sum_univ_three]
    rw [hsum, show 0 + 3 - 1 = 2 from rfl,
      genStirling_zero_eq_qStirlingSecond (by norm_num), QAnalogue.qStirlingSecond_self]
    norm_num
  have hp1 :
      (∏ i : Fin 3, (2 : ℝ) ^ (∑ t ∈ Finset.univ.filter (· < i),
        (( (![0, 0, 0] : Fin 3 → ℕ) t : ℝ) +
          (( (![0, 0, 0] : Fin 3 → ℕ) t : ℝ) - ((![0, 0, 0] : Fin 3 → ℕ) t : ℝ)) *
            ((0 : ℝ) - 1)))) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hzero : (∑ t ∈ Finset.univ.filter (· < i),
        (( (![0, 0, 0] : Fin 3 → ℕ) t : ℝ) +
          (( (![0, 0, 0] : Fin 3 → ℕ) t : ℝ) - ((![0, 0, 0] : Fin 3 → ℕ) t : ℝ)) *
            ((0 : ℝ) - 1))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      fin_cases t <;> norm_num
    rw [hzero, Real.rpow_zero]
  have hp2 :
      (∏ i : Fin 3,
        rookWeightSum
          (jPrimeBoard ((![0, 0, 0] : Fin 3 → ℕ) i)
            (∑ t ∈ Finset.univ.filter (· < i),
              (( (![0, 0, 0] : Fin 3 → ℕ) t : ℝ) + 1 +
                (( (![0, 0, 0] : Fin 3 → ℕ) t : ℝ) - ((![0, 0, 0] : Fin 3 → ℕ) t : ℝ)) *
                  ((0 : ℝ) - 1))))
          (ruleR (jPrimeBoard_ruleR_valid ((![0, 0, 0] : Fin 3 → ℕ) i) _))
          (0 : ℝ) (2 : ℝ) ((![0, 0, 0] : Fin 3 → ℕ) i - (![0, 0, 0] : Fin 3 → ℕ) i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    fin_cases i <;>
      exact rookWeightSum_fin0_zero (0 : ℝ) (by norm_num : (0 : ℝ) < 2)
  rw [hlhs, hp1, hp2]
  norm_num

/-! ### Note 4: Section 4 (`main.tex:344`, literal `J^{c,d}_n`) -/

/-- Literal transcription of the board $J^{c,d}_n$ (`main.tex:344`): column heights
`0, 1, ..., n - 1`, bottom cell pre-weight `d`, and non-bottom cell pre-weight `c + d`. -/
@[expose] noncomputable def jCDLiteral (n : ℕ) (c d : ℝ) : WeightedBoard n where
  height j := j.1
  defaultPW j r := if r.1 + 1 = j.1 then d else c + d

/-- Column height of `jCDLiteral n c d` at column `j`. -/
@[simp]
theorem jCDLiteral_height (n : ℕ) (c d : ℝ) (j : Fin n) :
    (jCDLiteral n c d).height j = j.1 := rfl

/-- Default pre-weight of `jCDLiteral n c d` at column `j` and row `r`. -/
@[simp]
theorem jCDLiteral_defaultPW (n : ℕ) (c d : ℝ) (j : Fin n)
    (r : Fin ((jCDLiteral n c d).height j)) :
    (jCDLiteral n c d).defaultPW j r = if r.1 + 1 = j.1 then d else c + d := rfl

/-- Counterexample showing the literal `J^{c,d}_n` specification (`main.tex:344`) disagrees with
$J_n$ at `(n, c, d) = (2, 1, 0)` both as boards (`0 ≠ 1` in cell `(1, 0)`) and in rook weight
sums (`0 ≠ 1`). -/
theorem erratum_jCDLiteral_one_zero_ne_jBoard :
    jCDLiteral 2 1 0 ≠ jBoard 2 ∧
      rookWeightSum (jCDLiteral 2 1 0) (defaultRule (jBoard_height_mono 2)) 0 2 1 ≠
        genStirling 0 2 2 1 := by
  constructor
  · intro heq
    have hsum :=
      congrArg (fun B : WeightedBoard 2 ↦ ∑ r : Fin (B.height 1), B.defaultPW 1 r) heq
    have hht1 : (jCDLiteral 2 1 0).height 1 = 1 := rfl
    have hht2 : (jBoard 2).height 1 = 1 := by simp
    have hl :
        (∑ r : Fin ((jCDLiteral 2 1 0).height 1), (jCDLiteral 2 1 0).defaultPW 1 r) = 0 := by
      rw [Fintype.sum_equiv (finCongr hht1) _
          (fun r : Fin 1 ↦ (jCDLiteral 2 1 0).defaultPW 1 ((finCongr hht1).symm r))
          (fun x ↦ congrArg _ ((finCongr hht1).symm_apply_apply x).symm),
        Fin.sum_univ_one, jCDLiteral_defaultPW]
      simp
    have hr : (∑ r : Fin ((jBoard 2).height 1), (jBoard 2).defaultPW 1 r) = 1 := by
      rw [Fintype.sum_equiv (finCongr hht2) _
          (fun r : Fin 1 ↦ (jBoard 2).defaultPW 1 ((finCongr hht2).symm r))
          (fun x ↦ congrArg _ ((finCongr hht2).symm_apply_apply x).symm),
        Fin.sum_univ_one, jBoard_defaultPW]
    rw [hl, hr] at hsum
    norm_num at hsum
  · have hlhs :
        rookWeightSum (jCDLiteral 2 1 0) (defaultRule (jBoard_height_mono 2)) 0 2 1 = 0 := by
      have h10 :
          rookWeightSum (jCDLiteral 2 1 0).init (defaultRule (jBoard_height_mono 1))
            (0 : ℝ) (2 : ℝ) 1 = 0 := by
        rw [rookWeightSum_eq_sum_powersetCard _ _ (0 : ℝ) (by norm_num : (0 : ℝ) < 2) 1]
        have hsing :
            ((Finset.univ : Finset (Fin 1)).powersetCard 1) = {Finset.univ} := by
          ext S
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hS
            exact Finset.eq_univ_of_card S (by simpa using hS)
          · rintro rfl
            simp
        rw [hsing, Finset.sum_singleton, Fin.prod_univ_one]
        simp [colSetWeight_def]
      have h00 :
          rookWeightSum (jCDLiteral 2 1 0).init (defaultRule (jBoard_height_mono 1))
            (0 : ℝ) (2 : ℝ) 0 = 1 := by
        rw [rookWeightSum_eq_sum_powersetCard _ _ (0 : ℝ) (by norm_num : (0 : ℝ) < 2) 0]
        simp [colSetWeight_def]
      have hht : (jCDLiteral 2 1 0).height (Fin.last 1) = 1 := rfl
      have hsum :
          (∑ r : Fin ((jCDLiteral 2 1 0).height (Fin.last 1)),
            (jCDLiteral 2 1 0).defaultPW (Fin.last 1) r) = 0 := by
        rw [Fintype.sum_equiv (finCongr hht) _
            (fun r : Fin 1 ↦
              (jCDLiteral 2 1 0).defaultPW (Fin.last 1) ((finCongr hht).symm r))
            (fun x ↦ congrArg _ ((finCongr hht).symm_apply_apply x).symm),
          Fin.sum_univ_one, jCDLiteral_defaultPW]
        simp
      have hrec := rookWeightSum_succ_succ_eq (jCDLiteral 2 1 0)
        (defaultRule (jBoard_height_mono 2)) (defaultRule (jBoard_height_mono 1))
        (0 : ℝ) (by norm_num : (0 : ℝ) < 2) 0
      rw [hrec, hsum, h10, h00]
      simp
    have hrhs : genStirling 0 (2 : ℝ) 2 1 = 1 := by
      rw [genStirling_zero_eq_qStirlingSecond (by norm_num),
        QAnalogue.qStirlingSecond_one_right _ (by omega)]
    rw [hlhs, hrhs]
    norm_num

/-! ### Note 5: Proposition 9 (`main.tex:354`, `S^{c,d}_{s,q}` recurrence at `n = 1, k = 1`) -/

/-- Counterexample to Proposition 9 (`main.tex:354`) at `n = 1, k = 1`,
`c = 1, d = 1, s = 0, q = 2`, where `1 ≠ 2`. -/
theorem erratum_genStirlingCD_rec_n_one :
    let c : ℝ := 1
    let d : ℝ := 1
    let s : ℝ := 0
    let q : ℝ := 2
    let n : ℕ := 1
    let k : ℕ := 1
    genStirlingCD c d s q n k ≠
      q ^ (c * ((n : ℝ) - 1) + d + ((n : ℝ) - (k : ℝ)) * (s - 1)) *
          genStirlingCD c d s q (n - 1) (k - 1) +
        Real.qBracket q (c * ((n : ℝ) - 1) + d + ((n : ℝ) - (k : ℝ) - 1) * (s - 1)) *
          genStirlingCD c d s q (n - 1) k := by
  dsimp only
  rw [genStirlingCD_one_one _ _ _ (by norm_num : (0 : ℝ) < 2),
    show (1 : ℕ) - 1 = 0 from rfl,
    genStirlingCD_zero_zero _ _ _ (by norm_num : (0 : ℝ) < 2),
    genStirlingCD_of_lt _ _ _ _ (by omega : 0 < 1)]
  norm_num

/-! ### Note 6: Theorem 10 (`main.tex:366`) and Theorem 12 (`main.tex:397`) at `m = 0` -/

/-- Counterexample to Theorem 10 (`main.tex:366`) at `m = 0`,
`n = 2, k = 2, c = 1, d = 1, s = 0, q = 2`, giving `4 ≠ 8`. -/
theorem erratum_t1_m_zero :
    let n : ℕ := 2
    let m : ℕ := 0
    let k : ℕ := 2
    let c : ℝ := 1
    let d : ℝ := 1
    let s : ℝ := 0
    let q : ℝ := 2
    genStirlingCD c d s q (n + m) k ≠
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirlingCD c d s q m j *
            q ^ ((r : ℝ) * (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1))) *
            QAnalogue.qBinom (q ^ (c + s - 1)) n r *
            genStirlingCD c 0 s q r (k - j) *
            ∏ i ∈ Finset.range (n - r),
              Real.qBracket q
                (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) + (c + s - 1) * (i : ℝ))
        else 0 := by
  dsimp only
  simp only [Nat.add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h00 : genStirlingCD 1 1 0 (2 : ℝ) 0 0 = 1 :=
    genStirlingCD_zero_zero _ _ _ (by norm_num)
  have h22 : genStirlingCD 1 1 0 (2 : ℝ) 2 2 = 4 := by
    rw [genStirlingCD_two_two _ _ _ (by norm_num)]
    norm_num
  have hz22 : genStirlingCD 1 0 0 (2 : ℝ) 2 2 = 2 := by
    rw [genStirlingCD_two_two _ _ _ (by norm_num)]
    norm_num
  rw [h22, h00, hz22,
    genStirlingCD_of_lt 1 0 0 (2 : ℝ) (by omega : 0 < 2),
    genStirlingCD_of_lt 1 0 0 (2 : ℝ) (by omega : 1 < 2)]
  norm_num

/-- Counterexample to Theorem 12 (`main.tex:397`) at `m = 0`,
`n = 2, k = 2, c = 1, d = 1, s = 0, q = 2`, giving `4 ≠ 8`. -/
theorem erratum_typeII_ne_m_zero :
    let n : ℕ := 2
    let m : ℕ := 0
    let k : ℕ := 2
    let c : ℝ := 1
    let d : ℝ := 1
    let s : ℝ := 0
    let q : ℝ := 2
    genStirlingCD c d s q (n + m) k ≠
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirlingCD c d s q m j *
            q ^ ((d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) *
            genStirlingCD c 0 s q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q
                (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) + (i : ℝ) * (s - 1))
        else 0 := by
  dsimp only
  simp only [Nat.add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h00 : genStirlingCD 1 1 0 (2 : ℝ) 0 0 = 1 :=
    genStirlingCD_zero_zero _ _ _ (by norm_num)
  have h22 : genStirlingCD 1 1 0 (2 : ℝ) 2 2 = 4 := by
    rw [genStirlingCD_two_two _ _ _ (by norm_num)]
    norm_num
  have hz22 : genStirlingCD 1 0 0 (2 : ℝ) 2 2 = 2 := by
    rw [genStirlingCD_two_two _ _ _ (by norm_num)]
    norm_num
  rw [h22, h00, hz22,
    QAnalogue.qBinom_eq_zero_of_lt _ (by omega : 0 < 2),
    QAnalogue.qBinom_eq_zero_of_lt _ (by omega : 1 < 2),
    QAnalogue.qBinom_self]
  norm_num

/-! ### Note 7: Section 4, Proposition 9, Theorem 10, Corollary 11, and Theorem 12 -/

/-- Counterexample showing `main.tex:333` swaps the `(0, 1, 0)` specializations of `hsuShiueS1`
and `hsuShiueS2`: `hsuShiueS1 0 1 0 2 1 = 1 ≠ -1` and `hsuShiueS2 0 1 0 2 1 = -1 ≠ 1`. -/
theorem erratum_hsuShiue_swap_333 :
    hsuShiueS1 0 1 0 2 1 ≠ (Nat.signedStirlingFirst 2 1 : ℝ) ∧
      hsuShiueS2 0 1 0 2 1 ≠ (Nat.stirlingSecond 2 1 : ℝ) := by
  rw [hsuShiueS1_zero_one_zero, hsuShiueS2_zero_one_zero]
  have hs2 : Nat.stirlingSecond 2 1 = 1 := rfl
  have hsf : Nat.signedStirlingFirst 2 1 = -1 := by
    rw [Nat.signedStirlingFirst_def]
    have hc : Nat.stirlingFirst 2 1 = 1 := rfl
    rw [hc]
    norm_num
  rw [hs2, hsf]
  norm_num

/-- Refutation of the literal boundary claim (`main.tex:340`) that simultaneously asserts
$S_{0,0} = 1$ and $S_{n,k} = 0$ whenever $k = 0$ or $n < k$. -/
theorem erratum_rwPQStirling_zero_zero_340 :
    ¬ ∃ f : ℕ → ℕ → ℝ, f 0 0 = 1 ∧ ∀ n k : ℕ, k = 0 ∨ n < k → f n k = 0 := by
  rintro ⟨f, h00, hzero⟩
  have h0 : f 0 0 = 0 := hzero 0 0 (Or.inl rfl)
  rw [h00] at h0
  exact one_ne_zero h0

/-- Counterexample to the claim $S^{1,p,q}_{n,0}(\alpha,\beta,\rho) = 0$ (`main.tex:340`):
at `(α, β, ρ, q, n, k) = (1, 1, 1, 2, 1, 0)` we get `1 ≠ 0`. -/
theorem erratum_rwStirling1_k_zero_340 :
    rwStirling1 1 1 1 2 1 0 ≠ 0 := by
  rw [rwStirling1_succ_zero, rwStirling1_zero_zero]
  norm_num

/-- Literal $(p,q)$ Remmel-Wachs Type I sequence (`main.tex:337, 340`) setting $S_{n+1,0} = 0$
with an explicit exponent parameter `t`. -/
noncomputable def rwPQStirling1Literal (α β ρ p q t : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwPQStirling1Literal α β ρ p q t n k +
        p ^ (t - (k + 1 : ℝ) * β) * pqBracket p q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
          rwPQStirling1Literal α β ρ p q t n (k + 1)

/-- Pattern-matching characterization of `rwPQStirling1Literal`. -/
theorem rwPQStirling1Literal_def (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling1Literal α β ρ p q t n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwPQStirling1Literal α β ρ p q t n k +
            p ^ (t - (k + 1 : ℝ) * β) * pqBracket p q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
              rwPQStirling1Literal α β ρ p q t n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value of `rwPQStirling1Literal` at `(0, 0)`. -/
@[simp]
theorem rwPQStirling1Literal_zero_zero (α β ρ p q t : ℝ) :
    rwPQStirling1Literal α β ρ p q t 0 0 = 1 := by
  rw [rwPQStirling1Literal_def]

/-- Boundary vanishing of `rwPQStirling1Literal` at `(0, k + 1)`. -/
@[simp]
theorem rwPQStirling1Literal_zero_succ (α β ρ p q t : ℝ) (k : ℕ) :
    rwPQStirling1Literal α β ρ p q t 0 (k + 1) = 0 := by
  rw [rwPQStirling1Literal_def]

/-- Literal boundary vanishing of `rwPQStirling1Literal` at `(n + 1, 0)`. -/
@[simp]
theorem rwPQStirling1Literal_succ_zero (α β ρ p q t : ℝ) (n : ℕ) :
    rwPQStirling1Literal α β ρ p q t (n + 1) 0 = 0 := by
  rw [rwPQStirling1Literal_def]

/-- Triangular recurrence for `rwPQStirling1Literal`. -/
@[simp]
theorem rwPQStirling1Literal_succ_succ (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling1Literal α β ρ p q t (n + 1) (k + 1) =
      q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwPQStirling1Literal α β ρ p q t n k +
        p ^ (t - (k + 1 : ℝ) * β) * pqBracket p q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
          rwPQStirling1Literal α β ρ p q t n (k + 1) := by
  rw [rwPQStirling1Literal_def]

/-- Literal $(p,q)$ Remmel-Wachs Type II sequence (`main.tex:338, 340`) setting $S_{n+1,0} = 0$
with an explicit exponent parameter `t`. -/
noncomputable def rwPQStirling2Literal (α β ρ p q t : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      q ^ (-ρ + (k : ℝ) * α - (n : ℝ) * β) * rwPQStirling2Literal α β ρ p q t n k +
        p ^ (t + ρ - (k + 1 : ℝ) * α) *
          pqBracket p q ((k + 1 : ℝ) * α - ρ - (n : ℝ) * β) *
          rwPQStirling2Literal α β ρ p q t n (k + 1)

/-- Pattern-matching characterization of `rwPQStirling2Literal`. -/
theorem rwPQStirling2Literal_def (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling2Literal α β ρ p q t n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          q ^ (-ρ + (k : ℝ) * α - (n : ℝ) * β) * rwPQStirling2Literal α β ρ p q t n k +
            p ^ (t + ρ - (k + 1 : ℝ) * α) *
              pqBracket p q ((k + 1 : ℝ) * α - ρ - (n : ℝ) * β) *
              rwPQStirling2Literal α β ρ p q t n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value of `rwPQStirling2Literal` at `(0, 0)`. -/
@[simp]
theorem rwPQStirling2Literal_zero_zero (α β ρ p q t : ℝ) :
    rwPQStirling2Literal α β ρ p q t 0 0 = 1 := by
  rw [rwPQStirling2Literal_def]

/-- Boundary vanishing of `rwPQStirling2Literal` at `(0, k + 1)`. -/
@[simp]
theorem rwPQStirling2Literal_zero_succ (α β ρ p q t : ℝ) (k : ℕ) :
    rwPQStirling2Literal α β ρ p q t 0 (k + 1) = 0 := by
  rw [rwPQStirling2Literal_def]

/-- Literal boundary vanishing of `rwPQStirling2Literal` at `(n + 1, 0)`. -/
@[simp]
theorem rwPQStirling2Literal_succ_zero (α β ρ p q t : ℝ) (n : ℕ) :
    rwPQStirling2Literal α β ρ p q t (n + 1) 0 = 0 := by
  rw [rwPQStirling2Literal_def]

/-- Triangular recurrence for `rwPQStirling2Literal`. -/
@[simp]
theorem rwPQStirling2Literal_succ_succ (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling2Literal α β ρ p q t (n + 1) (k + 1) =
      q ^ (-ρ + (k : ℝ) * α - (n : ℝ) * β) * rwPQStirling2Literal α β ρ p q t n k +
        p ^ (t + ρ - (k + 1 : ℝ) * α) *
          pqBracket p q ((k + 1 : ℝ) * α - ρ - (n : ℝ) * β) *
          rwPQStirling2Literal α β ρ p q t n (k + 1) := by
  rw [rwPQStirling2Literal_def]

/-- Counterexample to the general $(p,q)$ duality claim $S^{1,p,q}_{n,k}(\alpha,\beta,\rho) =
S^{2,p,q}_{n,k}(\beta,\alpha,-\rho)$ (`main.tex:340`) when $p \neq 1$ and $\rho \neq 0$:
at `(α, β, ρ, p, q, t, n, k) = (0, 1, 2, 3, 2, 0, 2, 1)`, `136/3 ≠ 136/27` for `rwPQStirling1`/`2`
and `76/3 ≠ 76/27` for `rwPQStirling1Literal`/`2Literal`. -/
theorem erratum_rwPQStirling_duality_340 :
    rwPQStirling1 0 1 2 3 2 0 2 1 ≠ rwPQStirling2 1 0 (-2) 3 2 0 2 1 ∧
      rwPQStirling1Literal 0 1 2 3 2 0 2 1 ≠ rwPQStirling2Literal 1 0 (-2) 3 2 0 2 1 := by
  have hpq2 : pqBracket (3 : ℝ) 2 2 = 5 := by
    rw [pqBracket_ne (by norm_num : (3 : ℝ) ≠ 2),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpq3 : pqBracket (3 : ℝ) 2 3 = 19 := by
    rw [pqBracket_ne (by norm_num : (3 : ℝ) ≠ 2),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hm1 : (3 : ℝ) ^ (-1 : ℝ) = 3⁻¹ := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hm2 : (3 : ℝ) ^ (-2 : ℝ) = 9⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hm3 : (3 : ℝ) ^ (-3 : ℝ) = 27⁻¹ := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hp2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have ha10 : rwPQStirling1 0 1 2 3 2 0 1 0 = 5 := by
    rw [rwPQStirling1_succ_zero, rwPQStirling1_zero_zero]
    simp [hpq2]
  have ha11 : rwPQStirling1 0 1 2 3 2 0 1 1 = 4 := by
    rw [rwPQStirling1_succ_succ, rwPQStirling1_zero_zero, rwPQStirling1_zero_succ]
    simp [hp2]
  have ha21 : rwPQStirling1 0 1 2 3 2 0 2 1 = 136 / 3 := by
    rw [rwPQStirling1_succ_succ, ha10, ha11]
    simp only [Nat.cast_zero, Nat.cast_one]
    have h1 : (0 : ℝ) * 1 - (1 : ℝ) * 0 + 2 = 2 := by norm_num
    have h2 : (0 : ℝ) - ((0 : ℝ) + 1) * 1 = -1 := by norm_num
    have h3 : ((0 : ℝ) + 1) * 1 - (1 : ℝ) * 0 + 2 = 3 := by norm_num
    rw [h1, h2, h3, hp2, hm1, hpq3]
    norm_num
  have hb10 : rwPQStirling2 1 0 (-2) 3 2 0 1 0 = 5 / 9 := by
    rw [rwPQStirling2_succ_zero, rwPQStirling2_zero_zero]
    have h1 : (0 : ℝ) + (-2) = -2 := by norm_num
    have h2 : -(-2 : ℝ) - ((0 : ℕ) : ℝ) * 0 = 2 := by norm_num
    rw [h1, h2, hm2, hpq2]
    norm_num
  have hb11 : rwPQStirling2 1 0 (-2) 3 2 0 1 1 = 4 := by
    rw [rwPQStirling2_succ_succ, rwPQStirling2_zero_zero, rwPQStirling2_zero_succ]
    simp [hp2]
  have hb21 : rwPQStirling2 1 0 (-2) 3 2 0 2 1 = 136 / 27 := by
    rw [rwPQStirling2_succ_succ, hb10, hb11]
    simp only [Nat.cast_zero, Nat.cast_one]
    have h1 : -(-2 : ℝ) + (0 : ℝ) * 1 - (1 : ℝ) * 0 = 2 := by norm_num
    have h2 : (0 : ℝ) + (-2) - ((0 : ℝ) + 1) * 1 = -3 := by norm_num
    have h3 : ((0 : ℝ) + 1) * 1 - (-2 : ℝ) - (1 : ℝ) * 0 = 3 := by norm_num
    rw [h1, h2, h3, hp2, hm3, hpq3]
    norm_num
  have hc11 : rwPQStirling1Literal 0 1 2 3 2 0 1 1 = 4 := by
    rw [rwPQStirling1Literal_succ_succ, rwPQStirling1Literal_zero_zero,
      rwPQStirling1Literal_zero_succ]
    simp [hp2]
  have hc21 : rwPQStirling1Literal 0 1 2 3 2 0 2 1 = 76 / 3 := by
    rw [rwPQStirling1Literal_succ_succ, rwPQStirling1Literal_succ_zero, hc11]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add]
    have h1 : (0 : ℝ) - 1 * 1 = -1 := by norm_num
    have h2 : (1 : ℝ) * 1 - 0 + 2 = 3 := by norm_num
    rw [h1, h2, hm1, hpq3]
    norm_num
  have hd11 : rwPQStirling2Literal 1 0 (-2) 3 2 0 1 1 = 4 := by
    rw [rwPQStirling2Literal_succ_succ, rwPQStirling2Literal_zero_zero,
      rwPQStirling2Literal_zero_succ]
    simp [hp2]
  have hd21 : rwPQStirling2Literal 1 0 (-2) 3 2 0 2 1 = 76 / 27 := by
    rw [rwPQStirling2Literal_succ_succ, rwPQStirling2Literal_succ_zero, hd11]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add]
    have h1 : (-2 : ℝ) - 1 * 1 = -3 := by norm_num
    have h2 : (1 : ℝ) * 1 - (-2) - 0 = 3 := by norm_num
    rw [h1, h2, hm3, hpq3]
    norm_num
  exact ⟨by rw [ha21, hb21]; norm_num, by rw [hc21, hd21]; norm_num⟩

/-- Counterexample to Proposition 9 (`main.tex:358`),
$S^{\beta-\alpha, -\rho}_{-\beta+1, q}[n, k] = S^{1,1,q}_{n,k}(\alpha,\beta,\rho)$, at
`(α, β, ρ, q, n, k) = (0, 1, 1, 2, 1, 0)`: `0 ≠ 1`. -/
theorem erratum_genStirlingCD_rwStirling1_358 :
    genStirlingCD (1 - 0) (-1) (1 - 1) 2 1 0 ≠ rwStirling1 0 1 1 2 1 0 := by
  rw [show (1 : ℝ) - 0 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
    genStirlingCD_one_zero _ _ _ (by norm_num : (0 : ℝ) < 2),
    rwStirling1_succ_zero, rwStirling1_zero_zero]
  norm_num

/-- Counterexample to Theorem 10 (`main.tex:370`, with `n` on the LHS and `-ρ` on the RHS) at
`(n, m, k, α, β, ρ, q) = (1, 1, 2, 0, 1, 1, 2)`, giving `0 ≠ 2`. -/
theorem erratum_t1_rw_370 :
    let n : ℕ := 1
    let m : ℕ := 1
    let k : ℕ := 2
    let α : ℝ := 0
    let β : ℝ := 1
    let ρ : ℝ := 1
    let q : ℝ := 2
    rwStirling1 α β ρ q n k ≠
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          rwStirling1 α β ρ q m j *
            q ^ ((r : ℝ) * (β * (j : ℝ) - α * (m : ℝ) - ρ)) *
            QAnalogue.qBinom (q ^ (-α)) n r *
            rwStirling1 α β 0 q r (k - j) *
            ∏ i ∈ Finset.range (n - r),
              Real.qBracket q (β * (j : ℝ) - ρ - α * ((m : ℝ) + (i : ℝ)))
        else 0 := by
  dsimp only
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [rwStirling1_of_lt _ _ _ _ (by omega : 1 < 2),
    rwStirling1_of_lt _ _ _ _ (by omega : 0 < 2),
    rwStirling1_of_lt _ _ _ _ (by omega : 0 < 1),
    rwStirling1_of_lt _ _ _ _ (by omega : 1 < 2),
    rwStirling1_succ_succ, rwStirling1_zero_zero, rwStirling1_zero_succ,
    rwStirling1_succ_succ, rwStirling1_zero_zero, rwStirling1_zero_succ]
  norm_num

/-- Counterexample to Corollary 11, Eq. (13) (`main.tex:389`, omitting `x^j` and using `-ρ`) at
`(n, m, x, α, β, ρ, q) = (0, 1, 2, 0, 1, 1, 2)`, giving `5 ≠ 3`. -/
theorem erratum_mezz_rw_389 :
    let n : ℕ := 0
    let m : ℕ := 1
    let x : ℝ := 2
    let α : ℝ := 0
    let β : ℝ := 1
    let ρ : ℝ := 1
    let q : ℝ := 2
    rwBellPoly α β ρ q (n + m) x ≠
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        rwStirling1 α β ρ q m j *
          q ^ ((r : ℝ) * (β * (j : ℝ) - α * (m : ℝ) - ρ)) *
          QAnalogue.qBinom (q ^ (-α)) n r *
          rwBellPoly α β 0 q r x *
          ∏ i ∈ Finset.range (n - r),
            Real.qBracket q (β * (j : ℝ) - ρ - α * ((m : ℝ) + (i : ℝ))) := by
  dsimp only
  simp only [rwBellPoly_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, rwStirling1_succ_zero, rwStirling1_succ_succ,
    rwStirling1_zero_zero, rwStirling1_zero_succ]
  norm_num

/-- Counterexample to Theorem 12, Eq. (14) (`main.tex:401`, with flipped signs in the exponent
and bracket) at `(n, m, k, α, β, ρ, q) = (1, 1, 1, 0, 1, 1, 2)`, giving `8 ≠ 1/2`. -/
theorem erratum_typeII_ne_401 :
    let n : ℕ := 1
    let m : ℕ := 1
    let k : ℕ := 1
    let α : ℝ := 0
    let β : ℝ := 1
    let ρ : ℝ := 1
    let q : ℝ := 2
    rwStirling1 α β ρ q (n + m) k ≠
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          rwStirling1 α β ρ q m j *
            q ^ ((ρ + α * (m : ℝ) - β * (j : ℝ)) * ((j : ℝ) - (k : ℝ))) *
            QAnalogue.qBinom (q ^ (-β)) r (k - j) *
            rwStirling1 α β 0 q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q (ρ + α * (m : ℝ) - β * ((j : ℝ) + (i : ℝ)))
        else 0 := by
  dsimp only
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hqb2 : Real.qBracket (2 : ℝ) 2 = 3 := by
    rw [qBracket_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h21 : rwStirling1 0 1 1 (2 : ℝ) 2 1 = 8 := by
    rw [rwStirling1_succ_succ, rwStirling1_succ_zero, rwStirling1_succ_succ,
      rwStirling1_zero_zero, rwStirling1_zero_succ]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, zero_add, Real.qBracket_one,
      mul_one, Real.rpow_one, add_zero]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hqb2]
    norm_num
  have h10 : rwStirling1 0 1 1 (2 : ℝ) 1 0 = 1 := by simp
  have h11 : rwStirling1 0 1 1 (2 : ℝ) 1 1 = 2 := by simp
  have h010 : rwStirling1 0 1 0 (2 : ℝ) 1 0 = 0 := by simp
  have h011 : rwStirling1 0 1 0 (2 : ℝ) 1 1 = 1 := by simp
  rw [h21, h10, h11, h010, h011]
  simp only [Nat.reduceSub, Nat.reduceLeDiff, ite_true, Nat.cast_zero, Nat.cast_one,
    mul_zero, sub_zero, mul_one, sub_self, Real.rpow_zero, Finset.range_zero,
    Finset.prod_empty, Finset.range_one, Finset.prod_singleton, add_zero,
    QAnalogue.qBinom_self, QAnalogue.qBinom_zero_right]
  have hp : (2 : ℝ) ^ ((1 : ℝ) * (0 - 1)) = 2⁻¹ := by
    rw [show (1 : ℝ) * (0 - 1) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hp]
  norm_num

/-! ### Note 8: Remark 6 (`main.tex:349-350`, $m$-jump boards $Jb_{n,m}$ vs. $J^{c,d}_{n-1}$) -/

/-- Counterexample to Remark 6 (`main.tex:349-350`) stating that $Jb_{n,m}$
is a special case of $J^{c,d}_{n-1}$ (`c = m, d = 0`) with identical column pre-weights:
at `n = 2, m = 2` the column-1 heights differ (`2 ≠ 1`), `Jb_{2,2}` has 1-rook weight sum `3`
whereas $J^{2,0}_1$ has `0` and $S^{2,0}_{0,2}[1,1] = 1$; and at `n = 2, m = 1` (`k = 2`),
$Jb_{2,1}$ has 0-rook weight sum `2` whereas $S^{1,0}_{0,2}[1,2] = 0$ and $J^{1,0}_1$ has `1`. -/
theorem erratum_jJumpBoard_literal_349 :
    (jJumpBoard 2 2).height 1 ≠ (jCD 2 2 0).height 1 ∧
      rookWeightSum (jJumpBoard 2 2) (defaultRule (jJumpBoard_height_mono 2 2)) 0 2 (2 - 1) ≠
        rookWeightSum (jCD (2 - 1) 2 0) (defaultRule (jBoard_height_mono (2 - 1))) 0 2
          (2 - 1) ∧
      rookWeightSum (jJumpBoard 2 2) (defaultRule (jJumpBoard_height_mono 2 2)) 0 2 (2 - 1) ≠
        genStirlingCD 2 0 0 2 (2 - 1) 1 ∧
      rookWeightSum (jJumpBoard 2 1) (defaultRule (jJumpBoard_height_mono 2 1)) 0 2 (2 - 2) ≠
        genStirlingCD 1 0 0 2 (2 - 1) 2 ∧
      rookWeightSum (jJumpBoard 2 1) (defaultRule (jJumpBoard_height_mono 2 1)) 0 2 (2 - 2) ≠
        rookWeightSum (jCD (2 - 1) 1 0) (defaultRule (jBoard_height_mono (2 - 1))) 0 2 0 := by
  have hht : (jJumpBoard 2 2).height 1 ≠ (jCD 2 2 0).height 1 := by simp
  have hjb22 :
      rookWeightSum (jJumpBoard 2 2) (defaultRule (jJumpBoard_height_mono 2 2)) 0 2 (2 - 1) =
        3 := by
    rw [rookWeightSum_jJumpBoard_eq_genStirlingCD 2 2 1 (by omega) _ 0 (by norm_num),
      genStirlingCD_two_one _ _ _ (by norm_num), qBracket_two,
      show ((2 : ℕ) : ℝ) + 0 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hjcd10 :
      rookWeightSum (jCD (2 - 1) 2 0) (defaultRule (jBoard_height_mono (2 - 1))) 0 2 (2 - 1) =
        0 := by
    simpa [genStirlingCD_of_le (2 : ℝ) 0 0 2 (Nat.zero_le 1)] using
      genStirlingCD_one_zero (2 : ℝ) 0 0 (by norm_num : (0 : ℝ) < 2)
  have hcd11 : genStirlingCD 2 0 0 (2 : ℝ) (2 - 1) 1 = 1 :=
    genStirlingCD_one_one 2 0 0 (by norm_num : (0 : ℝ) < 2)
  have hjb21 :
      rookWeightSum (jJumpBoard 2 1) (defaultRule (jJumpBoard_height_mono 2 1)) 0 2 (2 - 2) =
        2 := by
    rw [rookWeightSum_jJumpBoard_eq_genStirlingCD 2 1 2 (by omega) _ 0 (by norm_num),
      genStirlingCD_two_two _ _ _ (by norm_num),
      show ((1 : ℕ) : ℝ) + 0 = 1 by norm_num, Real.rpow_one]
  have hcd12 : genStirlingCD 1 0 0 (2 : ℝ) (2 - 1) 2 = 0 :=
    genStirlingCD_of_lt 1 0 0 (2 : ℝ) (by omega : 1 < 2)
  have hjcd11 :
      rookWeightSum (jCD (2 - 1) 1 0) (defaultRule (jBoard_height_mono (2 - 1))) 0 2 0 = 1 := by
    simpa [genStirlingCD_of_le (1 : ℝ) 0 0 2 le_rfl] using
      genStirlingCD_one_one (1 : ℝ) 0 0 (by norm_num : (0 : ℝ) < 2)
  exact ⟨hht, by rw [hjb22, hjcd10]; norm_num, by rw [hjb22, hcd11]; norm_num,
    by rw [hjb21, hcd12]; norm_num, by rw [hjb21, hjcd11]; norm_num⟩

/-! ### Note 9: Section 5 Remark (`main.tex:407`, rejecting `[n]_q! = ∑ k, S_{1,q}[n,k]`) -/

/-- Refutation of the Section 5 remark (`main.tex:407`) claiming $[n]_q! \neq \sum_k S_{1,q}[n,k]$:
by `genBell_one_eq_qFactorial`, the identity holds for all $q > 0$ and $n \in \mathbb{N}$,
evaluating to $21 = 21$ at $q = 2, n = 3$. -/
theorem erratum_remark407_false :
    (¬ ∀ (q : ℝ), 0 < q →
      ¬ ∀ n : ℕ, QAnalogue.qFactorial q n = ∑ k ∈ Finset.range (n + 1), genStirling 1 q n k) ∧
      QAnalogue.qFactorial (2 : ℝ) 3 = ∑ k ∈ Finset.range 4, genStirling 1 2 3 k ∧
      QAnalogue.qFactorial (2 : ℝ) 3 = 21 := by
  have hall : ∀ (q : ℝ), 0 < q →
      ∀ n : ℕ, QAnalogue.qFactorial q n = ∑ k ∈ Finset.range (n + 1), genStirling 1 q n k := by
    intro q hq n
    rw [← genBell_def, genBell_one_eq_qFactorial hq n]
  have h23 : QAnalogue.qFactorial (2 : ℝ) 3 = 21 := by
    simp [QAnalogue.qFactorial_succ, QAnalogue.qInt_succ]
    norm_num
  exact ⟨fun h ↦ h 2 (by norm_num) (hall 2 (by norm_num)), hall 2 (by norm_num) 3, h23⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness at `q = 2`, `s = 3`, `α = 2`, `β = 5`, `ρ = 7`,
`c = 3`, `d = 4`, `n = 2`, `m = 2`, `k = 1`, verifying non-degeneracy of the parameter domain
and concrete non-zero evaluations. -/
theorem intended_domain_nonvacuous :
    let q : ℝ := 2
    let s : ℝ := 3
    let α : ℝ := 2
    let β : ℝ := 5
    let ρ : ℝ := 7
    let c : ℝ := 3
    let d : ℝ := 4
    let n : ℕ := 2
    let m : ℕ := 2
    let k : ℕ := 1
    0 < q ∧ q ≠ 1 ∧ k ≤ n ∧ 1 ≤ m ∧ 2 ≤ n ∧ 1 ≤ k ∧
      (∀ j : Fin n, j.1 + 1 ≤ (jPrimeBoard n α).height j) ∧
      Real.qBracket q s = 7 ∧ Real.qBracket q s ≠ 0 ∧
      genStirling s q n k = 1 ∧ genStirling s q n k ≠ 0 ∧
      genStirlingCD c d s q n k = 127 ∧ genStirlingCD c d s q n k ≠ 0 ∧
      rwStirling1 α β ρ q n k = 135008 ∧ rwStirling1 α β ρ q n k ≠ 0 := by
  dsimp only
  have hqb : Real.qBracket (2 : ℝ) 3 = 7 := by
    rw [qBracket_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hgs : genStirling 3 (2 : ℝ) 2 1 = 1 := by
    rw [genStirling_succ_succ 3 (by norm_num : (0 : ℝ) < 2) 1 0, genStirling_succ_zero,
      genStirling_succ_succ 3 (by norm_num : (0 : ℝ) < 2) 0 0, genStirling_zero_zero,
      genStirling_zero_succ]
    norm_num
  have hcd : genStirlingCD 3 4 3 (2 : ℝ) 2 1 = 127 := by
    rw [genStirlingCD_two_one 3 4 3 (by norm_num : (0 : ℝ) < 2), qBracket_two,
      show (3 : ℝ) + 4 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hrw : rwStirling1 2 5 7 (2 : ℝ) 2 1 = 135008 := by
    rw [rwStirling1_succ_succ, rwStirling1_succ_zero, rwStirling1_succ_succ,
      rwStirling1_zero_zero, rwStirling1_zero_succ]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, sub_zero, mul_zero, zero_add, mul_one,
      qBracket_two]
    rw [show (0 : ℝ) - 1 * 2 + 7 = ((5 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) * 5 - 1 * 2 + 7 = ((10 : ℕ) : ℝ) by norm_num,
      show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  refine ⟨by norm_num, by norm_num, by omega, by omega, by omega, by omega,
    jPrimeBoard_ruleR_valid 2 2, hqb, ?_, hgs, ?_, hcd, ?_, hrw, ?_⟩
  · rw [hqb]; norm_num
  · rw [hgs]; norm_num
  · rw [hcd]; norm_num
  · rw [hrw]; norm_num

end

end Papers.arxiv_1410_0742
