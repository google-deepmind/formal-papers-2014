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

public import Papers.arxiv_1410_0742.Defs
import Mathlib.Tactic.Ring

/-!
# Rook Model Subset-Sum Expansion and Rule/Column-Sum Invariance

Core structural results for the modified Goldman-Haglund rook model on Ferrers boards:
subset-sum expansion for arbitrary causal rules, rule invariance, and column-sum invariance
(Proposition 2), together with prefix-board step recurrences.

## Main declarations

- `colTotalSum`, `colSetWeight`, `rookWeightSum_eq_sum_powersetCard`: subset-sum expansion for
  `k`-rook placement weight sums on arbitrary boards and causal rules.
- `rookWeightSum_rule_eq`, `rookWeightSum_eq_of_colSum`, `rookWeightSum_board_eq_of_colSum`:
  invariance under changing the rule or preserving non-empty column pre-weight sums
  (Proposition 2).
- `WeightedBoard.init`, `rookWeightSum_succ_zero_eq`, `rookWeightSum_succ_succ_eq`: prefix-board
  recurrence for `rookWeightSum`.

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 2 (Proposition 2, `L180-183`), under standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Subset-sum expansion and rule / column-sum invariance -/

/-- Total post-placement column pre-weight sum at column `j` when rooks occupy the column
subset `S`. -/
noncomputable def colTotalSum {n : ℕ} (B : WeightedBoard n) (s : ℝ) (S : Finset (Fin n))
    (j : Fin n) : ℝ :=
  (∑ r : Fin (B.height j), B.defaultPW j r) + (s - 1) * (#(S.filter (· < j)) : ℝ)

theorem colTotalSum_def {n : ℕ} (B : WeightedBoard n) (s : ℝ) (S : Finset (Fin n))
    (j : Fin n) :
    colTotalSum B s S j =
      (∑ r : Fin (B.height j), B.defaultPW j r) + (s - 1) * (#(S.filter (· < j)) : ℝ) := by
  rw [colTotalSum]

/-- Column weight factor contributed by column `j` for rook-column subset `S`. -/
noncomputable def colSetWeight {n : ℕ} (B : WeightedBoard n) (s q : ℝ) (S : Finset (Fin n))
    (j : Fin n) : ℝ :=
  if B.height j = 0 then (if j ∈ S then 0 else 1)
  else if j ∈ S then Real.qBracket q (colTotalSum B s S j)
  else q ^ (colTotalSum B s S j)

theorem colSetWeight_def {n : ℕ} (B : WeightedBoard n) (s q : ℝ) (S : Finset (Fin n))
    (j : Fin n) :
    colSetWeight B s q S j =
      if B.height j = 0 then (if j ∈ S then 0 else 1)
      else if j ∈ S then Real.qBracket q (colTotalSum B s S j)
      else q ^ (colTotalSum B s S j) := by
  rw [colSetWeight]

private theorem prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 0 < q)
    (f : ι → ℝ) :
    ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Real.rpow_add hq]

/-- Prefix board obtained by removing the leftmost column `Fin.last n`. -/
abbrev WeightedBoard.init {n : ℕ} (B : WeightedBoard (n + 1)) : WeightedBoard n where
  height j := B.height j.castSucc
  defaultPW j r := B.defaultPW j.castSucc r

/-- Column height of `B.init`. -/
@[simp]
theorem WeightedBoard.init_height {n : ℕ} (B : WeightedBoard (n + 1)) (j : Fin n) :
    B.init.height j = B.height j.castSucc := rfl

/-- Default pre-weight of `B.init`. -/
@[simp]
theorem WeightedBoard.init_defaultPW {n : ℕ} (B : WeightedBoard (n + 1)) (j : Fin n)
    (r : Fin (B.init.height j)) :
    B.init.defaultPW j r = B.defaultPW j.castSucc r := rfl

private abbrev initBoard {n : ℕ} (B : WeightedBoard (n + 1)) : WeightedBoard n :=
  B.init

private def initPlacement {n : ℕ} {h : Fin (n + 1) → ℕ} (ϕ : RookPlacement h) :
    RookPlacement (fun j : Fin n ↦ h j.castSucc) where
  pos j := ϕ.pos j.castSucc

private def snocPlacement {n : ℕ} {h : Fin (n + 1) → ℕ}
    (ψ : RookPlacement (fun j : Fin n ↦ h j.castSucc))
    (o : Option (Fin (h (Fin.last n)))) : RookPlacement h where
  pos := Fin.lastCases o ψ.pos

private theorem snocPlacement_initPlacement {n : ℕ} {h : Fin (n + 1) → ℕ}
    (ϕ : RookPlacement h) :
    snocPlacement (initPlacement ϕ) (ϕ.pos (Fin.last n)) = ϕ := by
  rw [RookPlacement.ext_iff]
  funext j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [snocPlacement]
  · simp [snocPlacement, initPlacement]

private theorem initPlacement_snocPlacement {n : ℕ} {h : Fin (n + 1) → ℕ}
    (ψ : RookPlacement (fun j : Fin n ↦ h j.castSucc))
    (o : Option (Fin (h (Fin.last n)))) :
    initPlacement (snocPlacement ψ o) = ψ := by
  rw [RookPlacement.ext_iff]
  funext j
  simp [initPlacement, snocPlacement]

private theorem rookCount_snocPlacement {n : ℕ} {h : Fin (n + 1) → ℕ}
    (ψ : RookPlacement (fun j : Fin n ↦ h j.castSucc))
    (o : Option (Fin (h (Fin.last n)))) :
    (snocPlacement ψ o).rookCount = ψ.rookCount + if o.isSome then 1 else 0 := by
  simp only [RookPlacement.rookCount_def, Finset.card_filter, Fin.sum_univ_castSucc,
    snocPlacement, Fin.lastCases_castSucc, Fin.lastCases_last]

private def initRule {n : ℕ} {h : Fin (n + 1) → ℕ} (R : RookRule h) :
    RookRule (fun j : Fin n ↦ h j.castSucc) where
  target ψ j₁ j₂ hlt r₁ hpos :=
    R.target (snocPlacement ψ none) j₁.castSucc j₂.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hlt) r₁ hpos
  target_indep_left ψ₁ ψ₂ j₁ j₂ hlt r₁ hpos hEq := by
    apply R.target_indep_left
    intro j hj
    rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt_last
    · exact absurd hj (not_le_of_gt (Fin.castSucc_lt_last j₁))
    · let j' : Fin n := ⟨j.1, hlt_last⟩
      change (snocPlacement ψ₁ none).pos j'.castSucc = (snocPlacement ψ₂ none).pos j'.castSucc
      simp [snocPlacement, hEq j' (Fin.castSucc_le_castSucc_iff.mp hj)]

private theorem target_snocPlacement_castSucc {n : ℕ} {h : Fin (n + 1) → ℕ} (R : RookRule h)
    (ψ : RookPlacement (fun j : Fin n ↦ h j.castSucc))
    (o : Option (Fin (h (Fin.last n)))) {j₁ j₂ : Fin n} (hlt : j₁ < j₂)
    (r₁ : Fin (h j₁.castSucc)) (hpos : 0 < h j₂.castSucc) :
    R.target (snocPlacement ψ o) j₁.castSucc j₂.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr hlt) r₁ hpos =
      (initRule R).target ψ j₁ j₂ hlt r₁ hpos := by
  apply R.target_indep_left
  intro j hj
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt_last
  · exact absurd hj (not_le_of_gt (Fin.castSucc_lt_last j₁))
  · let j' : Fin n := ⟨j.1, hlt_last⟩
    change (snocPlacement ψ o).pos j'.castSucc = (snocPlacement ψ none).pos j'.castSucc
    simp [snocPlacement]

private theorem target_snocPlacement_last {n : ℕ} {h : Fin (n + 1) → ℕ} (R : RookRule h)
    (ψ : RookPlacement (fun j : Fin n ↦ h j.castSucc))
    (o : Option (Fin (h (Fin.last n)))) (j₁ : Fin n)
    (r₁ : Fin (h j₁.castSucc)) (hpos : 0 < h (Fin.last n)) :
    R.target (snocPlacement ψ o) j₁.castSucc (Fin.last n)
        (Fin.castSucc_lt_last j₁) r₁ hpos =
      R.target (snocPlacement ψ none) j₁.castSucc (Fin.last n)
        (Fin.castSucc_lt_last j₁) r₁ hpos := by
  apply R.target_indep_left
  intro j hj
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt_last
  · exact absurd hj (not_le_of_gt (Fin.castSucc_lt_last j₁))
  · let j' : Fin n := ⟨j.1, hlt_last⟩
    change (snocPlacement ψ o).pos j'.castSucc = (snocPlacement ψ none).pos j'.castSucc
    simp [snocPlacement]

private theorem colWeight_snocPlacement_castSucc {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s q : ℝ)
    (ψ : RookPlacement (initBoard B).height)
    (o : Option (Fin (B.height (Fin.last n)))) (j : Fin n) :
    colWeight B R s q (snocPlacement ψ o) j.castSucc =
      colWeight (initBoard B) (initRule R) s q ψ j := by
  rw [colWeight_def, colWeight_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hpos_eq : (snocPlacement ψ o).pos j.castSucc = ψ.pos j := by
    simp [snocPlacement]
  have hfilter :
      (Finset.univ.filter fun j₁ : Fin (n + 1) ↦
        ∃ (hlt : j₁ < j.castSucc) (r₁ : Fin (B.height j₁)),
          (snocPlacement ψ o).pos j₁ = some r₁ ∧
          R.target (snocPlacement ψ o) j₁ j.castSucc hlt r₁ (Nat.zero_lt_of_lt r.2) = r) =
      (Finset.univ.filter fun j₁ : Fin n ↦
        ∃ (hlt : j₁ < j) (r₁ : Fin ((initBoard B).height j₁)),
          ψ.pos j₁ = some r₁ ∧
          (initRule R).target ψ j₁ j hlt r₁ (Nat.zero_lt_of_lt r.2) = r).map
        Fin.castSuccEmb := by
    ext j₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    rcases eq_or_lt_of_le (Fin.le_last j₁) with rfl | hlt_last
    · simp [not_lt_of_ge (Fin.le_last _)]
    · let j₁' : Fin n := ⟨j₁.1, hlt_last⟩
      have hj₁ : j₁'.castSucc = j₁ := rfl
      constructor
      · rintro ⟨hlt, r₁, hsome, htar⟩
        have hlt' : j₁' < j := Fin.castSucc_lt_castSucc_iff.mp hlt
        have hsome' : (snocPlacement ψ o).pos j₁'.castSucc = some r₁ := hsome
        refine ⟨j₁', ⟨hlt', r₁, ?_, ?_⟩, hj₁⟩
        · simpa [snocPlacement] using hsome'
        · rw [← target_snocPlacement_castSucc R ψ o hlt' r₁ (Nat.zero_lt_of_lt r.2)]
          exact (htar : R.target (snocPlacement ψ o) j₁'.castSucc j.castSucc
            (Fin.castSucc_lt_castSucc_iff.mpr hlt') r₁ (Nat.zero_lt_of_lt r.2) = r)
      · rintro ⟨a, ⟨hlt, r₁, hsome, htar⟩, rfl⟩
        refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, r₁, ?_, ?_⟩
        · simpa [snocPlacement] using hsome
        · rwa [target_snocPlacement_castSucc R ψ o hlt r₁ (Nat.zero_lt_of_lt r.2)]
  have heff :
      effectivePreweight B R s (snocPlacement ψ o) j.castSucc r =
        effectivePreweight (initBoard B) (initRule R) s ψ j r := by
    simp only [effectivePreweight_def, hpos_eq, hfilter, Finset.card_map]
  simp only [cellWeight_def, hpos_eq, heff]

private theorem placementWeight_snocPlacement {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s q : ℝ)
    (ψ : RookPlacement (initBoard B).height)
    (o : Option (Fin (B.height (Fin.last n)))) :
    placementWeight B R s q (snocPlacement ψ o) =
      placementWeight (initBoard B) (initRule R) s q ψ *
        colWeight B R s q (snocPlacement ψ o) (Fin.last n) := by
  rw [placementWeight_def, Fin.prod_univ_castSucc, placementWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ colWeight_snocPlacement_castSucc B R s q ψ o j

private noncomputable def lastPreweight {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) (ψ : RookPlacement (initBoard B).height)
    (r : Fin (B.height (Fin.last n))) : ℝ :=
  B.defaultPW (Fin.last n) r + (s - 1) *
    (#(Finset.univ.filter fun j₁ : Fin n ↦
      ∃ (r₁ : Fin ((initBoard B).height j₁)), ψ.pos j₁ = some r₁ ∧
        R.target (snocPlacement ψ none) j₁.castSucc (Fin.last n)
          (Fin.castSucc_lt_last j₁) r₁ (Nat.zero_lt_of_lt r.2) = r) : ℝ)

private theorem sum_lastPreweight {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) (ψ : RookPlacement (initBoard B).height)
    (hpos : 0 < B.height (Fin.last n)) :
    (∑ r : Fin (B.height (Fin.last n)), lastPreweight B R s ψ r) =
      (∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
        (s - 1) * (ψ.rookCount : ℝ) := by
  simp only [lastPreweight, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm, RookPlacement.rookCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  cases hψ : ψ.pos j₁ with
  | none =>
      simp
  | some r₁ =>
      simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, exists_eq_left']
      have heq :
          (∑ r : Fin (B.height (Fin.last n)),
            if R.target (snocPlacement ψ none) j₁.castSucc (Fin.last n)
                (Fin.castSucc_lt_last j₁) r₁ (Nat.zero_lt_of_lt r.2) = r then (1 : ℝ) else 0) =
            ∑ r : Fin (B.height (Fin.last n)),
              if R.target (snocPlacement ψ none) j₁.castSucc (Fin.last n)
                  (Fin.castSucc_lt_last j₁) r₁ hpos = r then (1 : ℝ) else 0 := by
        rfl
      rw [heq]
      simp

private theorem effectivePreweight_snocPlacement_last {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) (ψ : RookPlacement (initBoard B).height)
    (o : Option (Fin (B.height (Fin.last n)))) (r : Fin (B.height (Fin.last n)))
    (hno : ¬ ∃ r₀ : Fin (B.height (Fin.last n)), o = some r₀ ∧ r < r₀) :
    effectivePreweight B R s (snocPlacement ψ o) (Fin.last n) r =
      lastPreweight B R s ψ r := by
  have hno' : ¬ ∃ r₀ : Fin (B.height (Fin.last n)),
      (snocPlacement ψ o).pos (Fin.last n) = some r₀ ∧ r < r₀ := by
    simpa [snocPlacement] using hno
  rw [effectivePreweight_of_not_lt_rook B R s hno']
  have hfilter :
      (Finset.univ.filter fun j₁ : Fin (n + 1) ↦
        ∃ (hlt : j₁ < Fin.last n) (r₁ : Fin (B.height j₁)),
          (snocPlacement ψ o).pos j₁ = some r₁ ∧
          R.target (snocPlacement ψ o) j₁ (Fin.last n) hlt r₁ (Nat.zero_lt_of_lt r.2) = r) =
      (Finset.univ.filter fun j₁ : Fin n ↦
        ∃ (r₁ : Fin ((initBoard B).height j₁)), ψ.pos j₁ = some r₁ ∧
          R.target (snocPlacement ψ none) j₁.castSucc (Fin.last n)
            (Fin.castSucc_lt_last j₁) r₁ (Nat.zero_lt_of_lt r.2) = r).map
        Fin.castSuccEmb := by
    ext j₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    rcases eq_or_lt_of_le (Fin.le_last j₁) with rfl | hlt_last
    · simp
    · let j₁' : Fin n := ⟨j₁.1, hlt_last⟩
      have hj₁ : j₁'.castSucc = j₁ := rfl
      constructor
      · rintro ⟨hlt, r₁, hsome, htar⟩
        have hsome' : (snocPlacement ψ o).pos j₁'.castSucc = some r₁ := hsome
        refine ⟨j₁', ⟨r₁, ?_, ?_⟩, hj₁⟩
        · simpa [snocPlacement] using hsome'
        · rw [← target_snocPlacement_last R ψ o j₁' r₁ (Nat.zero_lt_of_lt r.2)]
          exact (htar : R.target (snocPlacement ψ o) j₁'.castSucc (Fin.last n)
            (Fin.castSucc_lt_last j₁') r₁ (Nat.zero_lt_of_lt r.2) = r)
      · rintro ⟨a, ⟨r₁, hsome, htar⟩, rfl⟩
        refine ⟨Fin.castSucc_lt_last a, r₁, ?_, ?_⟩
        · simpa [snocPlacement] using hsome
        · rwa [target_snocPlacement_last R ψ o a r₁ (Nat.zero_lt_of_lt r.2)]
  rw [hfilter, Finset.card_map, lastPreweight]

private theorem colWeight_snocPlacement_last_none {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) {q : ℝ} (hq : 0 < q)
    (ψ : RookPlacement (initBoard B).height) :
    colWeight B R s q (snocPlacement ψ none) (Fin.last n) =
      if B.height (Fin.last n) = 0 then 1
      else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
        (s - 1) * (ψ.rookCount : ℝ)) := by
  by_cases hz : B.height (Fin.last n) = 0
  · simp [colWeight_of_height_zero B R s q _ hz, hz]
  · have hpos : 0 < B.height (Fin.last n) := Nat.pos_of_ne_zero hz
    rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), colWeight_def]
    have hcell : ∀ r : Fin (B.height (Fin.last n)),
        cellWeight B R s q (snocPlacement ψ none) (Fin.last n) r =
          q ^ lastPreweight B R s ψ r := by
      intro r
      have hne : (snocPlacement ψ none).pos (Fin.last n) ≠ some r := by
        simp [snocPlacement]
      have hno : ¬ ∃ r₀ : Fin (B.height (Fin.last n)), none = some r₀ ∧ r < r₀ := by
        rintro ⟨_, h, _⟩; cases h
      rw [cellWeight_of_pos_ne B R s q hne,
        effectivePreweight_snocPlacement_last B R s ψ none r hno]
    rw [Finset.prod_congr rfl (fun r _ ↦ hcell r), prod_rpow_eq_rpow_sum _ hq,
      sum_lastPreweight B R s ψ hpos]

private theorem colWeight_snocPlacement_last_some {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s q : ℝ) (ψ : RookPlacement (initBoard B).height)
    (r₀ : Fin (B.height (Fin.last n))) :
    colWeight B R s q (snocPlacement ψ (some r₀)) (Fin.last n) =
      (∏ r ∈ Finset.univ.filter (r₀ < ·), q ^ lastPreweight B R s ψ r) *
        Real.qBracket q (lastPreweight B R s ψ r₀) := by
  rw [colWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hp0 : (snocPlacement ψ (some r₀)).pos (Fin.last n) = some r₀ := by
    simp [snocPlacement]
  have hno0 : ¬ ∃ r₁ : Fin (B.height (Fin.last n)), some r₀ = some r₁ ∧ r₀ < r₁ := by
    rintro ⟨r₁, heq, hlt⟩
    cases heq
    exact absurd hlt (lt_irrefl _)
  have hcenter :
      cellWeight B R s q (snocPlacement ψ (some r₀)) (Fin.last n) r₀ =
        Real.qBracket q (lastPreweight B R s ψ r₀) := by
    rw [cellWeight_of_pos_eq B R s q hp0,
      effectivePreweight_snocPlacement_last B R s ψ (some r₀) r₀ hno0]
  have herase :
      (Finset.univ.erase r₀ : Finset (Fin (B.height (Fin.last n)))) =
        Finset.univ.filter (r₀ < ·) ∪ Finset.univ.filter (· < r₀) := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (r₀ < ·) : Finset (Fin (B.height (Fin.last n))))
      (Finset.univ.filter (· < r₀)) :=
    Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ lt_asymm h1 h2
  have hgt :
      (∏ r ∈ Finset.univ.filter (r₀ < ·),
        cellWeight B R s q (snocPlacement ψ (some r₀)) (Fin.last n) r) =
      ∏ r ∈ Finset.univ.filter (r₀ < ·), q ^ lastPreweight B R s ψ r := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hlt : r₀ < r := (Finset.mem_filter.mp hr).2
    have hne : (snocPlacement ψ (some r₀)).pos (Fin.last n) ≠ some r := by
      simp [snocPlacement, hlt.ne]
    have hno : ¬ ∃ r₁ : Fin (B.height (Fin.last n)), some r₀ = some r₁ ∧ r < r₁ := by
      rintro ⟨r₁, heq, hlt'⟩
      cases heq
      exact lt_asymm hlt hlt'
    rw [cellWeight_of_pos_ne B R s q hne,
      effectivePreweight_snocPlacement_last B R s ψ (some r₀) r hno]
  have hlt_prod :
      (∏ r ∈ Finset.univ.filter (· < r₀),
        cellWeight B R s q (snocPlacement ψ (some r₀)) (Fin.last n) r) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    exact cellWeight_of_lt_rook B R s q hp0 (Finset.mem_filter.mp hr).2
  rw [hcenter, herase, Finset.prod_union hdisj, hgt, hlt_prod, mul_one, mul_comm]

private theorem sum_colWeight_snocPlacement_last_some {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) {q : ℝ} (hq : 0 < q)
    (ψ : RookPlacement (initBoard B).height) (hpos : 0 < B.height (Fin.last n)) :
    (∑ r₀ : Fin (B.height (Fin.last n)),
      colWeight B R s q (snocPlacement ψ (some r₀)) (Fin.last n)) =
      Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
        (s - 1) * (ψ.rookCount : ℝ)) := by
  simp_rw [colWeight_snocPlacement_last_some]
  rw [sum_col_rook_weight hq _ (lastPreweight B R s ψ), sum_lastPreweight B R s ψ hpos]

private theorem rookWeightSum_succ_zero {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum B R s q 0 =
      (if B.height (Fin.last n) = 0 then 1
        else q ^ (∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r)) *
      rookWeightSum (initBoard B) (initRule R) s q 0 := by
  rw [rookWeightSum_def, rookWeightSum_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun ψ _ ↦ snocPlacement ψ none) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [mem_placementsOfCard] at hψ ⊢
    simp [rookCount_snocPlacement, hψ]
  · intro ψ₁ _ ψ₂ _ h
    have := congrArg initPlacement h
    simpa [initPlacement_snocPlacement] using this
  · intro ϕ hϕ
    simp only [mem_placementsOfCard] at hϕ
    have hnone : ϕ.pos (Fin.last n) = none := by
      have hcnt := congrArg id hϕ
      rw [← snocPlacement_initPlacement ϕ, rookCount_snocPlacement] at hcnt
      by_contra hne
      have hsome : (ϕ.pos (Fin.last n)).isSome := Option.isSome_iff_ne_none.mpr hne
      simp [hsome] at hcnt
    refine ⟨initPlacement ϕ, ?_, ?_⟩
    · simp only [mem_placementsOfCard]
      have hcnt := congrArg id hϕ
      rw [← snocPlacement_initPlacement ϕ, rookCount_snocPlacement, hnone] at hcnt
      simpa using hcnt
    · conv_rhs => rw [← snocPlacement_initPlacement ϕ, hnone]
  · intro ψ hψ
    simp only [mem_placementsOfCard] at hψ
    rw [placementWeight_snocPlacement, colWeight_snocPlacement_last_none B R s hq ψ, hψ]
    simp [mul_comm]

private theorem rookWeightSum_succ_succ {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    rookWeightSum B R s q (k + 1) =
      (if B.height (Fin.last n) = 0 then 1
        else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
          (s - 1) * ((k + 1 : ℕ) : ℝ))) *
        rookWeightSum (initBoard B) (initRule R) s q (k + 1) +
      (if B.height (Fin.last n) = 0 then 0
        else Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
          (s - 1) * (k : ℝ))) *
        rookWeightSum (initBoard B) (initRule R) s q k := by
  rw [rookWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not (placementsOfCard B.height (k + 1))
      (fun ϕ ↦ ϕ.pos (Fin.last n) = none)]
  have hpart1 :
      (∑ ϕ ∈ (placementsOfCard B.height (k + 1)).filter (fun ϕ ↦ ϕ.pos (Fin.last n) = none),
        placementWeight B R s q ϕ) =
        (if B.height (Fin.last n) = 0 then 1
          else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
            (s - 1) * ((k + 1 : ℕ) : ℝ))) *
        rookWeightSum (initBoard B) (initRule R) s q (k + 1) := by
    rw [rookWeightSum_def, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun ψ _ ↦ snocPlacement ψ none) ?_ ?_ ?_ ?_
    · intro ψ hψ
      simp only [Finset.mem_filter, mem_placementsOfCard] at hψ ⊢
      exact ⟨by simp [rookCount_snocPlacement, hψ], by simp [snocPlacement]⟩
    · intro ψ₁ _ ψ₂ _ h
      have := congrArg initPlacement h
      simpa [initPlacement_snocPlacement] using this
    · intro ϕ hϕ
      simp only [Finset.mem_filter, mem_placementsOfCard] at hϕ
      refine ⟨initPlacement ϕ, ?_, ?_⟩
      · simp only [mem_placementsOfCard]
        have hcnt := congrArg id hϕ.1
        rw [← snocPlacement_initPlacement ϕ, rookCount_snocPlacement, hϕ.2] at hcnt
        simpa using hcnt
      · conv_rhs => rw [← snocPlacement_initPlacement ϕ, hϕ.2]
    · intro ψ hψ
      simp only [mem_placementsOfCard] at hψ
      rw [placementWeight_snocPlacement, colWeight_snocPlacement_last_none B R s hq ψ, hψ]
      ring
  have hpart2 :
      (∑ ϕ ∈ (placementsOfCard B.height (k + 1)).filter (fun ϕ ↦ ¬ ϕ.pos (Fin.last n) = none),
        placementWeight B R s q ϕ) =
        (if B.height (Fin.last n) = 0 then 0
          else Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
            (s - 1) * (k : ℝ))) *
        rookWeightSum (initBoard B) (initRule R) s q k := by
    by_cases hz : B.height (Fin.last n) = 0
    · have hempty :
          (placementsOfCard B.height (k + 1)).filter
            (fun ϕ ↦ ¬ ϕ.pos (Fin.last n) = none) = ∅ := by
        ext ϕ
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        intro _
        cases h : ϕ.pos (Fin.last n) with
        | none => rfl
        | some r => exact absurd (Nat.lt_of_lt_of_eq r.2 hz) (Nat.not_lt_zero _)
      simp [hempty, hz]
    · have hpos : 0 < B.height (Fin.last n) := Nat.pos_of_ne_zero hz
      rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), rookWeightSum_def, Finset.mul_sum]
      calc
        (∑ ϕ ∈ (placementsOfCard B.height (k + 1)).filter (fun ϕ ↦ ¬ ϕ.pos (Fin.last n) = none),
          placementWeight B R s q ϕ)
            = ∑ p ∈ (placementsOfCard (initBoard B).height k) ×ˢ
                (Finset.univ : Finset (Fin (B.height (Fin.last n)))),
                placementWeight B R s q (snocPlacement p.1 (some p.2)) := by
              symm
              refine Finset.sum_bij (fun p _ ↦ snocPlacement p.1 (some p.2)) ?_ ?_ ?_ ?_
              · intro p hp
                simp only [Finset.mem_product, mem_placementsOfCard, Finset.mem_univ, and_true,
                  Finset.mem_filter] at hp ⊢
                exact ⟨by simp [rookCount_snocPlacement, hp], by simp [snocPlacement]⟩
              · intro p₁ _ p₂ _ h
                have h1 : p₁.1 = p₂.1 := by
                  simpa [initPlacement_snocPlacement] using congrArg initPlacement h
                have h2 : p₁.2 = p₂.2 := by
                  have := congrArg (fun ϕ ↦ ϕ.pos (Fin.last n)) h
                  simpa [snocPlacement] using this
                exact Prod.ext h1 h2
              · intro ϕ hϕ
                simp only [Finset.mem_filter, mem_placementsOfCard] at hϕ
                obtain ⟨r₀, hr₀⟩ := Option.ne_none_iff_exists'.mp hϕ.2
                refine ⟨(initPlacement ϕ, r₀), ?_, ?_⟩
                · simp only [Finset.mem_product, mem_placementsOfCard, Finset.mem_univ, and_true]
                  have hcnt := congrArg id hϕ.1
                  rw [← snocPlacement_initPlacement ϕ, rookCount_snocPlacement, hr₀] at hcnt
                  simpa using Nat.succ.inj hcnt
                · conv_rhs => rw [← snocPlacement_initPlacement ϕ, hr₀]
              · intro _ _; rfl
        _ = ∑ ψ ∈ placementsOfCard (initBoard B).height k,
              ∑ r₀ : Fin (B.height (Fin.last n)),
                placementWeight (initBoard B) (initRule R) s q ψ *
                  colWeight B R s q (snocPlacement ψ (some r₀)) (Fin.last n) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_
            exact placementWeight_snocPlacement B R s q ψ (some r₀)
        _ = ∑ ψ ∈ placementsOfCard (initBoard B).height k,
              Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
                (s - 1) * (k : ℝ)) *
                placementWeight (initBoard B) (initRule R) s q ψ := by
            refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
            simp only [mem_placementsOfCard] at hψ
            rw [← Finset.mul_sum, sum_colWeight_snocPlacement_last_some B R s hq ψ hpos, hψ,
              mul_comm]
  rw [hpart1, hpart2]

private theorem colSetWeight_castSucc_of_map {n : ℕ} (B : WeightedBoard (n + 1)) (s q : ℝ)
    (S' : Finset (Fin n)) (j : Fin n) :
    colSetWeight B s q (S'.map Fin.castSuccEmb) j.castSucc =
      colSetWeight (initBoard B) s q S' j := by
  have hmem : j.castSucc ∈ S'.map Fin.castSuccEmb ↔ j ∈ S' := by simp
  have hfilter :
      (S'.map Fin.castSuccEmb).filter (· < j.castSucc) =
        (S'.filter (· < j)).map Fin.castSuccEmb := by
    ext x
    rcases eq_or_lt_of_le (Fin.le_last x) with rfl | hlt_last
    · simp [not_lt_of_ge (Fin.le_last _)]
    · let x' : Fin n := ⟨x.1, hlt_last⟩
      change x'.castSucc ∈ _ ↔ x'.castSucc ∈ _
      simp [Fin.castSucc_lt_castSucc_iff]
  simp only [colSetWeight_def, colTotalSum_def, initBoard, hmem, hfilter, Finset.card_map]

private theorem colSetWeight_castSucc_of_insert {n : ℕ} (B : WeightedBoard (n + 1)) (s q : ℝ)
    (S' : Finset (Fin n)) (j : Fin n) :
    colSetWeight B s q (insert (Fin.last n) (S'.map Fin.castSuccEmb)) j.castSucc =
      colSetWeight (initBoard B) s q S' j := by
  have hmem : j.castSucc ∈ insert (Fin.last n) (S'.map Fin.castSuccEmb) ↔ j ∈ S' := by
    simp [Fin.castSucc_ne_last]
  have hfilter :
      (insert (Fin.last n) (S'.map Fin.castSuccEmb)).filter (· < j.castSucc) =
        (S'.filter (· < j)).map Fin.castSuccEmb := by
    ext x
    rcases eq_or_lt_of_le (Fin.le_last x) with rfl | hlt_last
    · simp [not_lt_of_ge (Fin.le_last _)]
    · let x' : Fin n := ⟨x.1, hlt_last⟩
      change x'.castSucc ∈ _ ↔ x'.castSucc ∈ _
      simp [Fin.castSucc_ne_last, Fin.castSucc_lt_castSucc_iff]
  simp only [colSetWeight_def, colTotalSum_def, initBoard, hmem, hfilter, Finset.card_map]

private theorem sum_powersetCard_colSetWeight_zero {n : ℕ} (B : WeightedBoard (n + 1))
    (s q : ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 0,
      ∏ j : Fin (n + 1), colSetWeight B s q S j) =
      (if B.height (Fin.last n) = 0 then 1
        else q ^ (∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r)) *
      ∑ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard 0,
        ∏ j : Fin n, colSetWeight (initBoard B) s q S' j := by
  rw [Finset.powersetCard_zero, Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.sum_singleton, Fin.prod_univ_castSucc]
  have hprod :
      (∏ j : Fin n, colSetWeight B s q ∅ j.castSucc) =
        ∏ j : Fin n, colSetWeight (initBoard B) s q ∅ j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simpa using colSetWeight_castSucc_of_map B s q ∅ j
  have hlast :
      colSetWeight B s q ∅ (Fin.last n) =
        if B.height (Fin.last n) = 0 then 1
        else q ^ (∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) := by
    simp [colSetWeight_def, colTotalSum_def]
  rw [hprod, hlast, mul_comm]

private theorem sum_powersetCard_colSetWeight_succ {n : ℕ} (B : WeightedBoard (n + 1))
    (s q : ℝ) (m : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (m + 1),
      ∏ j : Fin (n + 1), colSetWeight B s q S j) =
      (if B.height (Fin.last n) = 0 then 1
        else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
          (s - 1) * ((m + 1 : ℕ) : ℝ))) *
        (∑ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1),
          ∏ j : Fin n, colSetWeight (initBoard B) s q S' j) +
      (if B.height (Fin.last n) = 0 then 0
        else Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
          (s - 1) * (m : ℝ))) *
        (∑ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∏ j : Fin n, colSetWeight (initBoard B) s q S' j) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (n + 1))).powersetCard (m + 1)) (fun S ↦ Fin.last n ∉ S)]
  have hpart1 :
      (∑ S ∈ ((Finset.univ : Finset (Fin (n + 1))).powersetCard (m + 1)).filter
          (fun S ↦ Fin.last n ∉ S),
        ∏ j : Fin (n + 1), colSetWeight B s q S j) =
        (if B.height (Fin.last n) = 0 then 1
          else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
            (s - 1) * ((m + 1 : ℕ) : ℝ))) *
        ∑ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1),
          ∏ j : Fin n, colSetWeight (initBoard B) s q S' j := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun S' _ ↦ S'.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_map, Finset.mem_map, Fin.castSuccEmb_apply] at hS' ⊢
      refine ⟨hS', ?_⟩
      rintro ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    · intro S₁ _ S₂ _ h
      ext j
      have := Finset.ext_iff.mp h j.castSucc
      simpa using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ S
      have hmap : S'.map Fin.castSuccEmb = S := by
        ext x
        rcases eq_or_lt_of_le (Fin.le_last x) with rfl | hlt_last
        · simp [hS.2]
        · let j : Fin n := ⟨x.1, hlt_last⟩
          change j.castSucc ∈ S'.map Fin.castSuccEmb ↔ j.castSucc ∈ S
          simp [S']
      refine ⟨S', ?_, hmap⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [← Finset.card_map (f := Fin.castSuccEmb) (s := S'), hmap, hS.1]
    · intro S' hS'
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS'
      rw [Fin.prod_univ_castSucc]
      have hprod :
          (∏ j : Fin n, colSetWeight B s q (S'.map Fin.castSuccEmb) j.castSucc) =
            ∏ j : Fin n, colSetWeight (initBoard B) s q S' j :=
        Finset.prod_congr rfl fun j _ ↦ colSetWeight_castSucc_of_map B s q S' j
      have hfilter :
          (S'.map Fin.castSuccEmb).filter (· < Fin.last n) = S'.map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, and_iff_left_iff_imp]
        rintro ⟨j, _, rfl⟩
        exact Fin.castSucc_lt_last j
      have hmem : Fin.last n ∉ S'.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hlast :
          colSetWeight B s q (S'.map Fin.castSuccEmb) (Fin.last n) =
            if B.height (Fin.last n) = 0 then 1
            else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
              (s - 1) * ((m + 1 : ℕ) : ℝ)) := by
        simp [colSetWeight_def, colTotalSum_def, hmem, hfilter, hS']
      rw [hprod, hlast, mul_comm]
  have hpart2 :
      (∑ S ∈ ((Finset.univ : Finset (Fin (n + 1))).powersetCard (m + 1)).filter
          (fun S ↦ ¬ Fin.last n ∉ S),
        ∏ j : Fin (n + 1), colSetWeight B s q S j) =
        (if B.height (Fin.last n) = 0 then 0
          else Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
            (s - 1) * (m : ℝ))) *
        ∑ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∏ j : Fin n, colSetWeight (initBoard B) s q S' j := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun S' _ ↦ insert (Fin.last n) (S'.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        not_not, Finset.mem_insert, true_or, and_true] at hS' ⊢
      have hnot : Fin.last n ∉ S'.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hS']
    · intro S₁ _ S₂ _ h
      ext j
      have := Finset.ext_iff.mp h j.castSucc
      simpa [Fin.castSucc_ne_last] using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        not_not] at hS
      let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ S
      have hmap : insert (Fin.last n) (S'.map Fin.castSuccEmb) = S := by
        ext x
        rcases eq_or_lt_of_le (Fin.le_last x) with rfl | hlt_last
        · simp [hS.2]
        · let j : Fin n := ⟨x.1, hlt_last⟩
          change j.castSucc ∈ insert (Fin.last n) (S'.map Fin.castSuccEmb) ↔ j.castSucc ∈ S
          simp [S', Fin.castSucc_ne_last]
      refine ⟨S', ?_, hmap⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hnot : Fin.last n ∉ S'.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hcard := hS.1
      rw [← hmap, Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
      exact Nat.succ.inj hcard
    · intro S' hS'
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS'
      rw [Fin.prod_univ_castSucc]
      have hprod :
          (∏ j : Fin n,
            colSetWeight B s q (insert (Fin.last n) (S'.map Fin.castSuccEmb)) j.castSucc) =
            ∏ j : Fin n, colSetWeight (initBoard B) s q S' j :=
        Finset.prod_congr rfl fun j _ ↦ colSetWeight_castSucc_of_insert B s q S' j
      have hfilter :
          (insert (Fin.last n) (S'.map Fin.castSuccEmb)).filter (· < Fin.last n) =
            S'.map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨rfl | ⟨j, hj, rfl⟩, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Or.inr ⟨j, hj, rfl⟩, Fin.castSucc_lt_last j⟩
      have hmem : Fin.last n ∈ insert (Fin.last n) (S'.map Fin.castSuccEmb) := by simp
      have hlast :
          colSetWeight B s q (insert (Fin.last n) (S'.map Fin.castSuccEmb)) (Fin.last n) =
            if B.height (Fin.last n) = 0 then 0
            else Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
              (s - 1) * (m : ℝ)) := by
        simp [colSetWeight_def, colTotalSum_def, hmem, hfilter, hS']
      rw [hprod, hlast, mul_comm]
  rw [hpart1, hpart2]

/-- Master subset-sum formula for `rookWeightSum`: the total weight of `k`-rook placements on
any board `B` under any causal rule `R` depends only on the column pre-weight sums. -/
theorem rookWeightSum_eq_sum_powersetCard {n : ℕ} (B : WeightedBoard n)
    (R : RookRule B.height) (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    rookWeightSum B R s q k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j : Fin n, colSetWeight B s q S j := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero =>
          let ϕ₀ : RookPlacement B.height := ⟨fun j ↦ Fin.elim0 j⟩
          have hcard : placementsOfCard B.height 0 = {ϕ₀} := by
            ext ϕ
            simp only [mem_placementsOfCard, Finset.mem_singleton]
            constructor
            · intro _
              rw [RookPlacement.ext_iff]
              funext j
              exact Fin.elim0 j
            · rintro rfl
              simp [RookPlacement.rookCount_def]
          rw [rookWeightSum_def, hcard, Finset.sum_singleton, placementWeight_def,
            Fin.prod_univ_zero, Finset.powersetCard_zero, Finset.sum_singleton, Fin.prod_univ_zero]
      | succ k' =>
          have hempty : placementsOfCard B.height (k' + 1) = ∅ := by
            ext ϕ
            simp only [mem_placementsOfCard, Finset.notMem_empty, iff_false]
            have h0 : ϕ.rookCount = 0 := by simp [RookPlacement.rookCount_def]
            omega
          rw [rookWeightSum_def, hempty, Finset.sum_empty]
          have hpempty :
              (Finset.univ : Finset (Fin 0)).powersetCard (k' + 1) = ∅ := by
            rw [Finset.powersetCard_eq_empty]
            simp
          rw [hpempty, Finset.sum_empty]
  | succ n ih =>
      cases k with
      | zero =>
          rw [rookWeightSum_succ_zero B R s hq, ih (initBoard B) (initRule R) 0,
            sum_powersetCard_colSetWeight_zero]
      | succ k' =>
          rw [rookWeightSum_succ_succ B R s hq k', ih (initBoard B) (initRule R) (k' + 1),
            ih (initBoard B) (initRule R) k', sum_powersetCard_colSetWeight_succ]

/-- Total weight of `k`-rook placements on board `B` is independent of the rule `R`. -/
theorem rookWeightSum_rule_eq {n : ℕ} (B : WeightedBoard n)
    (R₁ R₂ : RookRule B.height) (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    rookWeightSum B R₁ s q k = rookWeightSum B R₂ s q k := by
  rw [rookWeightSum_eq_sum_powersetCard B R₁ s hq k,
    rookWeightSum_eq_sum_powersetCard B R₂ s hq k]

/-- Two boards of equal width with identical empty-column positions and equal column default
pre-weight sums have equal `k`-rook placement weight sums under any causal rules. -/
theorem rookWeightSum_eq_of_colSum {n : ℕ} (B₁ B₂ : WeightedBoard n)
    (R₁ : RookRule B₁.height) (R₂ : RookRule B₂.height) (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ)
    (hcol : ∀ j : Fin n, (B₁.height j = 0 ↔ B₂.height j = 0) ∧
      (0 < B₁.height j → (∑ r : Fin (B₁.height j), B₁.defaultPW j r) =
        ∑ r : Fin (B₂.height j), B₂.defaultPW j r)) :
    rookWeightSum B₁ R₁ s q k = rookWeightSum B₂ R₂ s q k := by
  rw [rookWeightSum_eq_sum_powersetCard B₁ R₁ s hq k,
    rookWeightSum_eq_sum_powersetCard B₂ R₂ s hq k]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hz₁ : B₁.height j = 0
  · have hz₂ : B₂.height j = 0 := (hcol j).1.mp hz₁
    simp [colSetWeight_def, hz₁, hz₂]
  · have hz₂ : B₂.height j ≠ 0 := fun h ↦ hz₁ ((hcol j).1.mpr h)
    have hsum : (∑ r : Fin (B₁.height j), B₁.defaultPW j r) =
        ∑ r : Fin (B₂.height j), B₂.defaultPW j r :=
      (hcol j).2 (Nat.pos_of_ne_zero hz₁)
    simp [colSetWeight_def, colTotalSum_def, hz₁, hz₂, hsum]

private theorem sum_powersetCard_colSetWeight_nonempty {n : ℕ} (B : WeightedBoard n)
    (s q : ℝ) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∏ j : Fin n, colSetWeight B s q S j) =
      ∑ S ∈ (Finset.univ : Finset {j : Fin n // 0 < B.height j}).powersetCard k,
        ∏ j : {j : Fin n // 0 < B.height j},
          if j ∈ S then
            Real.qBracket q ((∑ r : Fin (B.height j.1), B.defaultPW j.1 r) +
              (s - 1) * (#(S.filter (· < j)) : ℝ))
          else
            q ^ ((∑ r : Fin (B.height j.1), B.defaultPW j.1 r) +
              (s - 1) * (#(S.filter (· < j)) : ℝ)) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S ↦ ∀ j ∈ S, 0 < B.height j)]
  have hzero :
      (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun S ↦ ¬ ∀ j ∈ S, 0 < B.height j),
        ∏ j : Fin n, colSetWeight B s q S j) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    simp only [Finset.mem_filter, not_forall, not_lt, Nat.le_zero] at hS
    obtain ⟨j₀, hj₀, h0⟩ := hS.2
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [colSetWeight_def, h0, hj₀]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij
      (fun S' _ ↦ S'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro S' hS'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.card_map, Finset.mem_map, Function.Embedding.coeFn_mk] at hS' ⊢
    refine ⟨hS', ?_⟩
    rintro j ⟨j', _, rfl⟩
    exact j'.2
  · intro S₁ _ S₂ _ h
    ext j
    have := Finset.ext_iff.mp h j.1
    simpa using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    let S' : Finset {j : Fin n // 0 < B.height j} := Finset.univ.filter fun j ↦ j.1 ∈ S
    have hmap : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext j
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
        Finset.mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right, S']
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨hS.2 j hj, hj⟩⟩
    refine ⟨S', ?_, hmap⟩
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := S'), hmap, hS.1]
  · intro S' _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ 0 < B.height j)]
    have hrest :
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ 0 < B.height j),
          colSetWeight B s q (S'.map ⟨Subtype.val, Subtype.val_injective⟩) j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
      have hnot : j ∉ S'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        rintro ⟨j', _, rfl⟩
        exact absurd j'.2 (by omega)
      simp [colSetWeight_def, hj, hnot]
    rw [hrest, mul_one]
    symm
    refine Finset.prod_bij
        (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin n // 0 < B.height j}))
        ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact congrArg Subtype.val h
    · intro j _
      exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro j hj
      have hpos : 0 < B.height j := (Finset.mem_filter.mp hj).2
      have hne0 : B.height j ≠ 0 := Nat.ne_of_gt hpos
      let j' : {j : Fin n // 0 < B.height j} := ⟨j, hpos⟩
      have hmem : j ∈ S'.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ j' ∈ S' := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
          exists_and_right, exists_eq_right, j']
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hpos, h⟩⟩
      have hfilter :
          (S'.map ⟨Subtype.val, Subtype.val_injective⟩).filter (· < j) =
            (S'.filter (· < j')).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨a, ha, hax⟩, hlt⟩ ↦ ⟨a, ⟨ha, by rw [← hax] at hlt; exact hlt⟩, hax⟩,
          fun ⟨a, ⟨ha, hlt⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, by rw [← hax]; exact hlt⟩⟩
      simp only [colSetWeight_def, colTotalSum_def, hne0, hmem, hfilter, Finset.card_map, j']
      simp

/-- Stripping empty columns preserves `rookWeightSum`: any two boards admitting an
order-preserving bijection between their non-empty columns with matching column default
pre-weight sums have equal `k`-rook placement weight sums under any causal rules
(Proposition 2, `main.tex:180-183`). -/
theorem rookWeightSum_board_eq_of_colSum {n₁ n₂ : ℕ} (B₁ : WeightedBoard n₁)
    (B₂ : WeightedBoard n₂) (R₁ : RookRule B₁.height) (R₂ : RookRule B₂.height)
    (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ)
    (e : {j : Fin n₁ // 0 < B₁.height j} ≃o {j : Fin n₂ // 0 < B₂.height j})
    (hsum : ∀ j : {j : Fin n₁ // 0 < B₁.height j},
      (∑ r : Fin (B₁.height j.1), B₁.defaultPW j.1 r) =
        ∑ r : Fin (B₂.height (e j).1), B₂.defaultPW (e j).1 r) :
    rookWeightSum B₁ R₁ s q k = rookWeightSum B₂ R₂ s q k := by
  rw [rookWeightSum_eq_sum_powersetCard B₁ R₁ s hq k,
    rookWeightSum_eq_sum_powersetCard B₂ R₂ s hq k,
    sum_powersetCard_colSetWeight_nonempty, sum_powersetCard_colSetWeight_nonempty]
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simpa using hS
  · intro S₁ _ S₂ _ h
    ext j
    simpa using Finset.ext_iff.mp h (e j)
  · intro S' hS'
    refine ⟨S'.map e.symm.toEquiv.toEmbedding, by simpa using hS', by ext x; simp⟩
  · intro S _
    refine Fintype.prod_equiv e.toEquiv _ _ fun j ↦ ?_
    have he : e.toEquiv j = e j := rfl
    have hmem : e j ∈ S.map e.toEquiv.toEmbedding ↔ j ∈ S := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ e.toEquiv.injective (hax.trans he.symm) ▸ ha,
        fun hj ↦ ⟨j, hj, he⟩⟩
    have hfilter :
        (S.map e.toEquiv.toEmbedding).filter (· < e j) =
          (S.filter (· < j)).map e.toEquiv.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨⟨a, ha, hax⟩, hlt⟩ ↦
          ⟨a, ⟨ha, by rw [← hax] at hlt; exact e.lt_iff_lt.mp hlt⟩, hax⟩,
        fun ⟨a, ⟨ha, hlt⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, by rw [← hax]; exact e.lt_iff_lt.mpr hlt⟩⟩
    rw [he]
    simp only [hmem, hfilter, Finset.card_map, hsum j]

/-- Prefix-board recurrence for `0`-rook weight sums on any board and causal rules. -/
theorem rookWeightSum_succ_zero_eq {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (R' : RookRule B.init.height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum B R s q 0 =
      (if B.height (Fin.last n) = 0 then 1
        else q ^ (∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r)) *
      rookWeightSum B.init R' s q 0 := by
  rw [rookWeightSum_succ_zero B R s hq, rookWeightSum_rule_eq B.init (initRule R) R' s hq 0]

/-- Prefix-board recurrence for `(k + 1)`-rook weight sums on any board and causal rules. -/
theorem rookWeightSum_succ_succ_eq {n : ℕ} (B : WeightedBoard (n + 1))
    (R : RookRule B.height) (R' : RookRule B.init.height) (s : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    rookWeightSum B R s q (k + 1) =
      (if B.height (Fin.last n) = 0 then 1
        else q ^ ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
          (s - 1) * ((k + 1 : ℕ) : ℝ))) *
        rookWeightSum B.init R' s q (k + 1) +
      (if B.height (Fin.last n) = 0 then 0
        else Real.qBracket q ((∑ r : Fin (B.height (Fin.last n)), B.defaultPW (Fin.last n) r) +
          (s - 1) * (k : ℝ))) *
        rookWeightSum B.init R' s q k := by
  rw [rookWeightSum_succ_succ B R s hq k,
    rookWeightSum_rule_eq B.init (initRule R) R' s hq (k + 1),
    rookWeightSum_rule_eq B.init (initRule R) R' s hq k]

end

end Papers.arxiv_1410_0742
