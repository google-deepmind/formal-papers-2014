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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rook Model Definitions for Generalized Stirling and Bell Numbers

Core definitions and foundational APIs for the modified Goldman-Haglund rook model on Ferrers
boards (`arXiv:1410.0742v1`, Section 2 and Section 4).

## Main declarations

- `real_qBracket_ne_one`, `real_qBracket_natCast`: bridges for `Real.qBracket` (imported from
  `PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi`).
- `BoardStep`, `boardHeightsOfWord`, `boardHeightsOfWord_mono`: horizontal/vertical step words
  and the monotone column lengths (indexed right-to-left) of the Ferrers board they outline.
- `WeightedBoard`, `RookPlacement`, `RookRule`: finite top-justified weighted boards, column-wise
  rook placements, and causal right-to-left pre-weight increment rules (`defaultRule`, `ruleR`).
- `effectivePreweight`, `cellWeight`, `placementWeight`, `rookWeightSum`: post-placement cell
  pre-weights, cell weights, placement weights, and rook-placement sums.
- `jBoard`, `jPrimeBoard`, `jGeneralPrimeBoard`, `jCD`: standard staircase and parameter-weighted
  boards $J_n$, $J'_{n,\alpha}$, and $J^{c,d}_n$.
- `genStirling`, `genBellPoly`, `genBell`, `genStirlingCD`: generalized Stirling numbers
  $S_{s,q}[n,k]$, generalized Bell polynomials $B_{s,q}[n;x]$ and numbers $B_{s,q}[n]$, and
  two-parameter generalized Stirling numbers $S^{c,d}_{s,q}[n,k]$.
- `sum_col_rook_weight`: column rook-placement weight sum `[c]_q` (Remark 1).

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 2 (L128-183, Remark 1), Figures 1-3 (L464-525), and
  Section 4 definition of `J^{c,d}_n` (L344).

## Formalization notes

- In `main.tex:344`, $J^{c,d}_n$ is literally described with bottom cell pre-weight $d$ and
  non-bottom pre-weight $c+d$; per Remark 5 (`main.tex:346`, $J^{1,0}_n = J_n$) and the proof of
  Theorem 10 (`main.tex:375-381`), the intended weights are $c+d$ on the bottom cell and $c$ on
  non-bottom cells (`jCD`).
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-- Unit step of a lattice word outlining a Ferrers board: horizontal `U` or vertical `V`. -/
inductive BoardStep where
  | U : BoardStep
  | V : BoardStep
  deriving DecidableEq, Repr

/-- Weighted board with `n` columns indexed right-to-left (`0` = rightmost), heights `height`,
and default cell pre-weights `defaultPW` indexed top-to-bottom (`0` = top row). -/
@[ext] structure WeightedBoard (n : ℕ) where
  /-- Column lengths indexed right-to-left (`0` is rightmost). -/
  height : Fin n → ℕ
  /-- Default cell pre-weights indexed top-to-bottom (`0` is top row). -/
  defaultPW : (j : Fin n) → Fin (height j) → ℝ

/-- Rook placement on columns of heights `h`: at most one rook in each column. -/
@[ext] structure RookPlacement {n : ℕ} (h : Fin n → ℕ) where
  /-- Row of the rook placed in column `j`, or `none` if empty. -/
  pos : (j : Fin n) → Option (Fin (h j))

/-- Causal right-to-left pre-weight increment rule for `s - 1` additions. -/
structure RookRule {n : ℕ} (h : Fin n → ℕ) where
  /-- Target row in column `j₂` incremented by a rook at `(j₁, r₁)` for `j₁ < j₂`. -/
  target : RookPlacement h → (j₁ j₂ : Fin n) → j₁ < j₂ →
    Fin (h j₁) → 0 < h j₂ → Fin (h j₂)
  target_indep_left : ∀ ϕ₁ ϕ₂ j₁ j₂ hlt r₁ hpos,
    (∀ j ≤ j₁, ϕ₁.pos j = ϕ₂.pos j) →
    target ϕ₁ j₁ j₂ hlt r₁ hpos = target ϕ₂ j₁ j₂ hlt r₁ hpos

/-! ### Real `q`-bracket bridges -/

/-- Off-$q = 1$ formula $[t]_q = (q^t - 1) / (q - 1)$ for `Real.qBracket`. -/
theorem real_qBracket_ne_one {q : ℝ} (hq : q ≠ 1) (t : ℝ) :
    Real.qBracket q t = (q ^ t - 1) / (q - 1) := by
  rw [Real.qBracket_def, ite_eq_right hq]
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  field_simp
  ring

/-- Integer-power specialization $[n]_q = \mathrm{qInt}_q(n)$ for $n \in \mathbb{N}$ and
$q > 0$. -/
theorem real_qBracket_natCast {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Real.qBracket q (n : ℝ) = QAnalogue.qInt q n := by
  simpa using (Real.qBracket_intCast hq n).trans (_root_.qBracket_natCast q n)

/-! ### Board words and column heights -/

private def heightsFromRev : List BoardStep → ℕ → List ℕ
  | [], _ => []
  | BoardStep.V :: rest, v => heightsFromRev rest (v + 1)
  | BoardStep.U :: rest, v => v :: heightsFromRev rest v

/-- Column heights (right-to-left) of the Ferrers board outlined by a `BoardStep` word. -/
def boardHeightsOfWord (w : List BoardStep) : List ℕ :=
  heightsFromRev w.reverse 0

private theorem heightsFromRev_mono (w : List BoardStep) (v : ℕ) :
    (∀ x ∈ heightsFromRev w v, v ≤ x) ∧
    ∀ i j (hi : i < (heightsFromRev w v).length)
      (hj : j < (heightsFromRev w v).length), i ≤ j →
      (heightsFromRev w v)[i] ≤ (heightsFromRev w v)[j] := by
  induction w generalizing v with
  | nil => simp [heightsFromRev]
  | cons step rest ih =>
      cases step with
      | V =>
          obtain ⟨hge, hmono⟩ := ih (v + 1)
          refine ⟨fun x hx ↦ Nat.le_of_succ_le (hge x hx), ?_⟩
          intro i j hi hj hij
          exact hmono i j hi hj hij
      | U =>
          obtain ⟨hge, hmono⟩ := ih v
          refine ⟨fun x hx ↦ ?_, fun i j hi hj hij ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_rfl
            · exact hge x hx'
          · cases i with
            | zero =>
                cases j with
                | zero => exact le_rfl
                | succ j' =>
                    simp only [heightsFromRev, List.getElem_cons_zero, List.getElem_cons_succ]
                    exact hge _ (List.getElem_mem _)
            | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                    simp only [heightsFromRev, List.getElem_cons_succ]
                    exact hmono i' j' (by simpa [heightsFromRev] using hi)
                      (by simpa [heightsFromRev] using hj) (Nat.succ_le_succ_iff.mp hij)

theorem boardHeightsOfWord_mono (w : List BoardStep) {i j : ℕ}
    (hi : i < (boardHeightsOfWord w).length) (hj : j < (boardHeightsOfWord w).length)
    (hij : i ≤ j) :
    (boardHeightsOfWord w)[i] ≤ (boardHeightsOfWord w)[j] :=
  (heightsFromRev_mono w.reverse 0).2 i j hi hj hij

private theorem heightsFromRev_vu_repeat (n v : ℕ) :
    heightsFromRev ((List.replicate n [BoardStep.U, BoardStep.V]).flatten) v =
      (List.range n).map (· + v) := by
  induction n generalizing v with
  | zero => simp [heightsFromRev]
  | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        heightsFromRev, List.range_succ_eq_map, List.map_cons, Nat.zero_add, List.map_map]
      congr 1
      rw [ih (v + 1)]
      refine List.map_congr_left fun x _ ↦ ?_
      simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 v]

private theorem reverse_vu_repeat (n : ℕ) :
    ((List.replicate n [BoardStep.V, BoardStep.U]).flatten).reverse =
      (List.replicate n [BoardStep.U, BoardStep.V]).flatten := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
        List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rfl

theorem boardHeightsOfWord_uvuuuvvu :
    boardHeightsOfWord
      [BoardStep.U, BoardStep.V, BoardStep.U, BoardStep.U,
       BoardStep.U, BoardStep.V, BoardStep.V, BoardStep.U] = [0, 2, 2, 2, 3] := by
  simp [boardHeightsOfWord, heightsFromRev]

theorem boardHeightsOfWord_jn (n : ℕ) :
    boardHeightsOfWord ((List.replicate n [BoardStep.V, BoardStep.U]).flatten) =
      List.range n := by
  simp only [boardHeightsOfWord, reverse_vu_repeat, heightsFromRev_vu_repeat, Nat.add_zero,
    List.map_id']

theorem boardHeightsOfWord_jPrime (n : ℕ) :
    boardHeightsOfWord ((List.replicate n [BoardStep.V, BoardStep.U]).flatten ++ [BoardStep.V]) =
      (List.range n).map (· + 1) := by
  simp only [boardHeightsOfWord, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, reverse_vu_repeat, heightsFromRev,
    heightsFromRev_vu_repeat]

/-! ### `RookPlacement` Fintype and cardinality API -/

/-- Equivalence between `RookPlacement h` and dependent functions
`(j : Fin n) → Option (Fin (h j))`. -/
def rookPlacementEquivPi {n : ℕ} (h : Fin n → ℕ) :
    RookPlacement h ≃ ((j : Fin n) → Option (Fin (h j))) where
  toFun ϕ := ϕ.pos
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rookPlacementEquivPi_apply {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h) :
    rookPlacementEquivPi h ϕ = ϕ.pos := by
  rw [rookPlacementEquivPi]; rfl

@[simp]
theorem rookPlacementEquivPi_symm_apply {n : ℕ} (h : Fin n → ℕ)
    (f : (j : Fin n) → Option (Fin (h j))) :
    ((rookPlacementEquivPi h).symm f).pos = f := by
  rw [rookPlacementEquivPi]; rfl

instance instDecidableEqRookPlacement {n : ℕ} (h : Fin n → ℕ) :
    DecidableEq (RookPlacement h) :=
  Equiv.decidableEq (rookPlacementEquivPi h)

instance instFintypeRookPlacement {n : ℕ} (h : Fin n → ℕ) :
    Fintype (RookPlacement h) :=
  Fintype.ofEquiv ((j : Fin n) → Option (Fin (h j))) (rookPlacementEquivPi h).symm

/-- Number of rooks in a placement `ϕ`. -/
def RookPlacement.rookCount {n : ℕ} {h : Fin n → ℕ} (ϕ : RookPlacement h) : ℕ :=
  #{j : Fin n | (ϕ.pos j).isSome}

theorem RookPlacement.rookCount_def {n : ℕ} {h : Fin n → ℕ} (ϕ : RookPlacement h) :
    ϕ.rookCount = #{j : Fin n | (ϕ.pos j).isSome} := by
  rw [RookPlacement.rookCount]

/-- Finite set $C_k(h)$ of placements of `k` rooks on column heights `h`. -/
def placementsOfCard {n : ℕ} (h : Fin n → ℕ) (k : ℕ) : Finset (RookPlacement h) :=
  Finset.univ.filter fun ϕ ↦ ϕ.rookCount = k

@[simp]
theorem mem_placementsOfCard {n : ℕ} {h : Fin n → ℕ} {k : ℕ} {ϕ : RookPlacement h} :
    ϕ ∈ placementsOfCard h k ↔ ϕ.rookCount = k := by
  simp [placementsOfCard]

/-- Number of rooks in `ϕ` strictly to the right of column `j` (indices `< j`). -/
def RookPlacement.rooksBefore {n : ℕ} {h : Fin n → ℕ} (ϕ : RookPlacement h) (j : Fin n) : ℕ :=
  #{j' : Fin n | j' < j ∧ (ϕ.pos j').isSome}

theorem RookPlacement.rooksBefore_def {n : ℕ} {h : Fin n → ℕ} (ϕ : RookPlacement h)
    (j : Fin n) :
    ϕ.rooksBefore j = #{j' : Fin n | j' < j ∧ (ϕ.pos j').isSome} := by
  rw [RookPlacement.rooksBefore]

/-! ### Rules, pre-weights, and placement weights -/

/-- Default rook rule on a monotone board: a rook at `(j₁, r₁)` adds `s - 1` to `(j₂, r₁)`. -/
def defaultRule {n : ℕ} {h : Fin n → ℕ} (hh : Monotone h) : RookRule h where
  target _ _ _ hlt r₁ _ := ⟨r₁.1, lt_of_lt_of_le r₁.2 (hh hlt.le)⟩
  target_indep_left _ _ _ _ _ _ _ _ := rfl

@[simp]
theorem defaultRule_target {n : ℕ} {h : Fin n → ℕ} (hh : Monotone h)
    (ϕ : RookPlacement h) {j₁ j₂ : Fin n} (hlt : j₁ < j₂) (r₁ : Fin (h j₁)) (hpos : 0 < h j₂) :
    ((defaultRule hh).target ϕ j₁ j₂ hlt r₁ hpos : Fin (h j₂)).1 = r₁.1 := by
  rw [defaultRule]

/-- Rule $\mathcal{R}$ (`main.tex:176`) on boards satisfying `∀ j, j.1 + 1 ≤ h j`: the $i$-th rook
from the right (1-indexed, so `1 + ϕ.rooksBefore j₁`) adds `s - 1` to the $i$-th cell above the
bottom cell in every column to its left. -/
def ruleR {n : ℕ} {h : Fin n → ℕ} (hh : ∀ j : Fin n, j.1 + 1 ≤ h j) : RookRule h where
  target ϕ j₁ j₂ hlt _ _ :=
    ⟨h j₂ - 1 - (1 + ϕ.rooksBefore j₁), by
      have h1 : j₁.1 < j₂.1 := hlt
      have h2 := hh j₂
      omega⟩
  target_indep_left ϕ₁ ϕ₂ j₁ j₂ _ _ _ hEq := by
    have hr : ϕ₁.rooksBefore j₁ = ϕ₂.rooksBefore j₁ := by
      simp only [RookPlacement.rooksBefore_def]
      congr 1
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hj', hsome⟩ <;> refine ⟨hj', ?_⟩
      · rwa [← hEq j' hj'.le]
      · rwa [hEq j' hj'.le]
    simp only [hr]

@[simp]
theorem ruleR_target {n : ℕ} {h : Fin n → ℕ} (hh : ∀ j : Fin n, j.1 + 1 ≤ h j)
    (ϕ : RookPlacement h) {j₁ j₂ : Fin n} (hlt : j₁ < j₂) (r₁ : Fin (h j₁)) (hpos : 0 < h j₂) :
    ((ruleR hh).target ϕ j₁ j₂ hlt r₁ hpos : Fin (h j₂)).1 =
      h j₂ - 1 - (1 + ϕ.rooksBefore j₁) := by
  rw [ruleR]

/-- Pre-weight of cell `(j, r)` after applying rule `R` and rook cancellation under `ϕ`. -/
noncomputable def effectivePreweight {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) (r : Fin (B.height j)) : ℝ :=
  if ∃ r_rook : Fin (B.height j), ϕ.pos j = some r_rook ∧ r < r_rook then 0
  else B.defaultPW j r + (s - 1) *
    (#(Finset.univ.filter fun j₁ : Fin n ↦
      ∃ (hlt : j₁ < j) (r₁ : Fin (B.height j₁)),
        ϕ.pos j₁ = some r₁ ∧
        R.target ϕ j₁ j hlt r₁ (Nat.zero_lt_of_lt r.2) = r) : ℝ)

theorem effectivePreweight_def {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) (r : Fin (B.height j)) :
    effectivePreweight B R s ϕ j r =
      if ∃ r_rook : Fin (B.height j), ϕ.pos j = some r_rook ∧ r < r_rook then 0
      else B.defaultPW j r + (s - 1) *
        (#(Finset.univ.filter fun j₁ : Fin n ↦
          ∃ (hlt : j₁ < j) (r₁ : Fin (B.height j₁)),
            ϕ.pos j₁ = some r₁ ∧
            R.target ϕ j₁ j hlt r₁ (Nat.zero_lt_of_lt r.2) = r) : ℝ) := by
  rw [effectivePreweight]

/-- Weight of a single cell `(j, r)` under rook placement `ϕ`. -/
noncomputable def cellWeight {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) (r : Fin (B.height j)) : ℝ :=
  let t := effectivePreweight B R s ϕ j r
  if ϕ.pos j = some r then Real.qBracket q t else q ^ t

theorem cellWeight_def {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) (r : Fin (B.height j)) :
    cellWeight B R s q ϕ j r =
      if ϕ.pos j = some r then Real.qBracket q (effectivePreweight B R s ϕ j r)
      else q ^ (effectivePreweight B R s ϕ j r) := by
  rw [cellWeight]

/-- Weight of column `j` under rook placement `ϕ`, the product of its cell weights. -/
noncomputable def colWeight {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) : ℝ :=
  ∏ r : Fin (B.height j), cellWeight B R s q ϕ j r

theorem colWeight_def {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) :
    colWeight B R s q ϕ j = ∏ r : Fin (B.height j), cellWeight B R s q ϕ j r := by
  rw [colWeight]

/-- Weight $\mathrm{wt}(\phi)$ of a rook placement $\phi$, the product of all cell weights. -/
noncomputable def placementWeight {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) : ℝ :=
  ∏ j : Fin n, colWeight B R s q ϕ j

theorem placementWeight_def {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) :
    placementWeight B R s q ϕ = ∏ j : Fin n, colWeight B R s q ϕ j := by
  rw [placementWeight]

/-- Sum of weights of all `k`-rook placements on board `B` under rule `R`. -/
noncomputable def rookWeightSum {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (k : ℕ) : ℝ :=
  ∑ ϕ ∈ placementsOfCard B.height k, placementWeight B R s q ϕ

theorem rookWeightSum_def {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (k : ℕ) :
    rookWeightSum B R s q k = ∑ ϕ ∈ placementsOfCard B.height k, placementWeight B R s q ϕ := by
  rw [rookWeightSum]

/-! ### Remark 1: column rook-placement weight sum -/

/-- Total weight of placing one rook in a column with cell pre-weights `c : Fin m → ℝ` equals
the $q$-bracket of the column pre-weight sum (`main.tex:144`). -/
theorem sum_col_rook_weight {q : ℝ} (hq : 0 < q) :
    ∀ (m : ℕ) (c : Fin m → ℝ),
      (∑ r : Fin m, (∏ i ∈ Finset.univ.filter (r < ·), q ^ c i) * Real.qBracket q (c r)) =
        Real.qBracket q (∑ r : Fin m, c r) := by
  intro m
  induction m with
  | zero =>
      intro c
      simp
  | succ m ih =>
      intro c
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlast :
          (∏ i ∈ Finset.univ.filter (Fin.last m < ·), q ^ c i) = 1 := by
        have hempty : (Finset.univ.filter (Fin.last m < ·) : Finset (Fin (m + 1))) = ∅ := by
          ext i
          simp [not_lt_of_ge (Fin.le_last i)]
        simp [hempty]
      rw [hlast, one_mul]
      have hcast : ∀ r : Fin m,
          (∏ i ∈ Finset.univ.filter (r.castSucc < ·), q ^ c i) =
            q ^ c (Fin.last m) *
              ∏ i ∈ Finset.univ.filter (r < ·), q ^ c i.castSucc := by
        intro r
        have hpart :
            (Finset.univ.filter (r.castSucc < ·) : Finset (Fin (m + 1))) =
              insert (Fin.last m) ((Finset.univ.filter (r < ·)).map Fin.castSuccEmb) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Fin.castSucc_lt_last]
          · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
        rw [hpart, Finset.prod_insert]
        · rw [Finset.prod_map]
          rfl
        · simp [Fin.castSucc_ne_last]
      have hsum :
          (∑ x : Fin m,
            (∏ i ∈ Finset.univ.filter (x.castSucc < ·), q ^ c i) *
              Real.qBracket q (c x.castSucc)) =
            q ^ c (Fin.last m) * Real.qBracket q (∑ x : Fin m, c x.castSucc) := by
        trans q ^ c (Fin.last m) *
            ∑ x : Fin m, (∏ i ∈ Finset.univ.filter (x < ·), q ^ c i.castSucc) *
              Real.qBracket q (c x.castSucc)
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hcast x, mul_assoc]
        · rw [ih (fun i ↦ c i.castSucc)]
      rw [hsum, add_comm (∑ x : Fin m, c x.castSucc), Real.qBracket_add hq, add_comm]

/-! ### Standard boards and generalized Stirling/Bell numbers -/

/-- The staircase board $J_n$ outlined by $(VU)^n$, with column heights `0, 1, ..., n - 1` and
default pre-weights `1`. -/
@[expose] noncomputable def jBoard (n : ℕ) : WeightedBoard n where
  height j := j.1
  defaultPW _ _ := 1

@[simp]
theorem jBoard_height (n : ℕ) (j : Fin n) : (jBoard n).height j = j.1 := rfl

@[simp]
theorem jBoard_defaultPW (n : ℕ) (j : Fin n) (r : Fin ((jBoard n).height j)) :
    (jBoard n).defaultPW j r = 1 := rfl

theorem jBoard_height_mono (n : ℕ) : Monotone (jBoard n).height :=
  fun _ _ h ↦ h

/-- The board $J'_{n,\alpha}$ (`main.tex:178`) outlined by $(VU)^n V$, with column heights
`1, 2, ..., n`, bottom cell pre-weight $\alpha$, and non-bottom cell pre-weight `1`. -/
@[expose] noncomputable def jPrimeBoard (n : ℕ) (α : ℝ) : WeightedBoard n where
  height j := j.1 + 1
  defaultPW j r := if r.1 = j.1 then α else 1

@[simp]
theorem jPrimeBoard_height (n : ℕ) (α : ℝ) (j : Fin n) :
    (jPrimeBoard n α).height j = j.1 + 1 := rfl

@[simp]
theorem jPrimeBoard_defaultPW (n : ℕ) (α : ℝ) (j : Fin n)
    (r : Fin ((jPrimeBoard n α).height j)) :
    (jPrimeBoard n α).defaultPW j r = if r.1 = j.1 then α else 1 := rfl

/-- Generalized $(VU)^n V$ board with bottom cell pre-weight $\alpha$ and non-bottom cell
pre-weight $c$ (`main.tex:375-381`), reducing to `jPrimeBoard n α` when $c = 1$. -/
@[expose] noncomputable def jGeneralPrimeBoard (n : ℕ) (α c : ℝ) : WeightedBoard n where
  height j := j.1 + 1
  defaultPW j r := if r.1 = j.1 then α else c

@[simp]
theorem jGeneralPrimeBoard_height (n : ℕ) (α c : ℝ) (j : Fin n) :
    (jGeneralPrimeBoard n α c).height j = j.1 + 1 := rfl

@[simp]
theorem jGeneralPrimeBoard_defaultPW (n : ℕ) (α c : ℝ) (j : Fin n)
    (r : Fin ((jGeneralPrimeBoard n α c).height j)) :
    (jGeneralPrimeBoard n α c).defaultPW j r = if r.1 = j.1 then α else c := rfl

theorem jGeneralPrimeBoard_one_eq (n : ℕ) (α : ℝ) :
    jGeneralPrimeBoard n α 1 = jPrimeBoard n α := rfl

/-- Two-parameter staircase board $J^{c,d}_n$ (`main.tex:344, 346, 375`): column heights
`0, 1, ..., n - 1`, bottom cell pre-weight $c + d$, and non-bottom cell pre-weight $c$. -/
@[expose] noncomputable def jCD (n : ℕ) (c d : ℝ) : WeightedBoard n where
  height j := j.1
  defaultPW j r := if r.1 + 1 = j.1 then c + d else c

@[simp]
theorem jCD_height (n : ℕ) (c d : ℝ) (j : Fin n) : (jCD n c d).height j = j.1 := rfl

@[simp]
theorem jCD_defaultPW (n : ℕ) (c d : ℝ) (j : Fin n) (r : Fin ((jCD n c d).height j)) :
    (jCD n c d).defaultPW j r = if r.1 + 1 = j.1 then c + d else c := rfl

theorem jCD_one_zero_eq (n : ℕ) : jCD n 1 0 = jBoard n := by
  dsimp only [jCD, jBoard]
  congr 1
  funext j r
  simp

/-- Generalized Stirling number $S_{s,q}[n,k]$, the sum of weights of $(n-k)$-rook placements on
$J_n$ when $k \le n$, and $0$ otherwise (`main.tex:139-142`). -/
noncomputable def genStirling (s q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then rookWeightSum (jBoard n) (defaultRule (jBoard_height_mono n)) s q (n - k)
  else 0

theorem genStirling_def (s q : ℝ) (n k : ℕ) :
    genStirling s q n k =
      if k ≤ n then rookWeightSum (jBoard n) (defaultRule (jBoard_height_mono n)) s q (n - k)
      else 0 := by
  rw [genStirling]

theorem genStirling_of_le (s q : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    genStirling s q n k =
      rookWeightSum (jBoard n) (defaultRule (jBoard_height_mono n)) s q (n - k) := by
  simp [genStirling, hkn]

@[simp]
theorem genStirling_of_lt (s q : ℝ) {n k : ℕ} (hnk : n < k) :
    genStirling s q n k = 0 := by
  have h : ¬ k ≤ n := not_le.mpr hnk
  simp [genStirling, h]

/-- Generalized Bell polynomial $B_{s,q}[n;x] = \sum_{k=0}^n S_{s,q}[n,k] x^k$
(`main.tex:186`). -/
noncomputable def genBellPoly (s q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), genStirling s q n k * x ^ k

theorem genBellPoly_def (s q : ℝ) (n : ℕ) (x : ℝ) :
    genBellPoly s q n x = ∑ k ∈ Finset.range (n + 1), genStirling s q n k * x ^ k := by
  rw [genBellPoly]

/-- Generalized Bell number $B_{s,q}[n] = B_{s,q}[n;1]$ (`main.tex:186`). -/
noncomputable def genBell (s q : ℝ) (n : ℕ) : ℝ :=
  genBellPoly s q n 1

theorem genBell_def (s q : ℝ) (n : ℕ) :
    genBell s q n = ∑ k ∈ Finset.range (n + 1), genStirling s q n k := by
  simp [genBell, genBellPoly]

/-- Two-parameter generalized Stirling number $S^{c,d}_{s,q}[n,k]$ (`main.tex:344`). -/
noncomputable def genStirlingCD (c d s q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then rookWeightSum (jCD n c d) (defaultRule (jBoard_height_mono n)) s q (n - k)
  else 0

theorem genStirlingCD_def (c d s q : ℝ) (n k : ℕ) :
    genStirlingCD c d s q n k =
      if k ≤ n then rookWeightSum (jCD n c d) (defaultRule (jBoard_height_mono n)) s q (n - k)
      else 0 := by
  rw [genStirlingCD]

theorem genStirlingCD_of_le (c d s q : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    genStirlingCD c d s q n k =
      rookWeightSum (jCD n c d) (defaultRule (jBoard_height_mono n)) s q (n - k) := by
  simp [genStirlingCD, hkn]

@[simp]
theorem genStirlingCD_of_lt (c d s q : ℝ) {n k : ℕ} (hnk : n < k) :
    genStirlingCD c d s q n k = 0 := by
  have h : ¬ k ≤ n := not_le.mpr hnk
  simp [genStirlingCD, h]

/-! ### `effectivePreweight`, `cellWeight`, and `colWeight` API -/

theorem effectivePreweight_of_lt_rook {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s : ℝ) {ϕ : RookPlacement B.height} {j : Fin n} {r r₀ : Fin (B.height j)}
    (hpos : ϕ.pos j = some r₀) (hlt : r < r₀) :
    effectivePreweight B R s ϕ j r = 0 := by
  rw [effectivePreweight_def]
  exact ite_eq_left_iff.mpr (fun h ↦ (h ⟨r₀, hpos, hlt⟩).elim)

theorem effectivePreweight_of_not_lt_rook {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s : ℝ) {ϕ : RookPlacement B.height} {j : Fin n} {r : Fin (B.height j)}
    (hno : ¬ ∃ r₀ : Fin (B.height j), ϕ.pos j = some r₀ ∧ r < r₀) :
    effectivePreweight B R s ϕ j r =
      B.defaultPW j r + (s - 1) *
        (#(Finset.univ.filter fun j₁ : Fin n ↦
          ∃ (hlt : j₁ < j) (r₁ : Fin (B.height j₁)),
            ϕ.pos j₁ = some r₁ ∧
            R.target ϕ j₁ j hlt r₁ (Nat.zero_lt_of_lt r.2) = r) : ℝ) := by
  rw [effectivePreweight_def]
  exact ite_eq_right_iff.mpr (fun h ↦ (hno h).elim)

@[simp]
theorem cellWeight_of_lt_rook {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) {ϕ : RookPlacement B.height} {j : Fin n} {r r₀ : Fin (B.height j)}
    (hpos : ϕ.pos j = some r₀) (hlt : r < r₀) :
    cellWeight B R s q ϕ j r = 1 := by
  have hne : ϕ.pos j ≠ some r := by
    rw [hpos]
    intro heq
    exact hlt.ne (Option.some.inj heq).symm
  rw [cellWeight_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
    effectivePreweight_of_lt_rook B R s hpos hlt, Real.rpow_zero]

@[simp]
theorem cellWeight_of_pos_eq {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) {ϕ : RookPlacement B.height} {j : Fin n} {r : Fin (B.height j)}
    (hpos : ϕ.pos j = some r) :
    cellWeight B R s q ϕ j r = Real.qBracket q (effectivePreweight B R s ϕ j r) := by
  rw [cellWeight_def, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]

theorem cellWeight_of_pos_ne {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) {ϕ : RookPlacement B.height} {j : Fin n} {r : Fin (B.height j)}
    (hpos : ϕ.pos j ≠ some r) :
    cellWeight B R s q ϕ j r = q ^ effectivePreweight B R s ϕ j r := by
  rw [cellWeight_def, ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim)]

theorem colWeight_of_height_zero {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) {j : Fin n} (hh : B.height j = 0) :
    colWeight B R s q ϕ j = 1 := by
  rw [colWeight_def]
  exact Finset.prod_eq_one fun r _ ↦ absurd (Nat.lt_of_lt_of_eq r.isLt hh) (Nat.not_lt_zero _)

private theorem colWeight_congr_height {n : ℕ} (B : WeightedBoard n) (R : RookRule B.height)
    (s q : ℝ) (ϕ : RookPlacement B.height) (j : Fin n) {m : ℕ} (hm : B.height j = m) :
    colWeight B R s q ϕ j = ∏ r : Fin m, cellWeight B R s q ϕ j (r.cast hm.symm) := by
  rw [colWeight_def]
  exact Fintype.prod_equiv (finCongr hm) _ _ fun r ↦ by simp

theorem defaultRule_target_eq_iff {n : ℕ} {h : Fin n → ℕ} (hh : Monotone h)
    (ϕ : RookPlacement h) {j₁ j₂ : Fin n} (hlt : j₁ < j₂) (r₁ : Fin (h j₁)) (hpos : 0 < h j₂)
    (r : Fin (h j₂)) :
    (defaultRule hh).target ϕ j₁ j₂ hlt r₁ hpos = r ↔ r₁.1 = r.1 := by
  rw [Fin.ext_iff, defaultRule_target]

theorem ruleR_target_eq_iff {n : ℕ} {h : Fin n → ℕ} (hh : ∀ j : Fin n, j.1 + 1 ≤ h j)
    (ϕ : RookPlacement h) {j₁ j₂ : Fin n} (hlt : j₁ < j₂) (r₁ : Fin (h j₁)) (hpos : 0 < h j₂)
    (r : Fin (h j₂)) :
    (ruleR hh).target ϕ j₁ j₂ hlt r₁ hpos = r ↔ h j₂ - 1 - (1 + ϕ.rooksBefore j₁) = r.1 := by
  rw [Fin.ext_iff, ruleR_target]

/-! ### Figure verification checks -/

/-- Column height bound showing `ruleR` is valid on `jPrimeBoard n α`. -/
theorem jPrimeBoard_ruleR_valid (n : ℕ) (α : ℝ) (j : Fin n) :
    j.1 + 1 ≤ (jPrimeBoard n α).height j := le_rfl

/-- Concrete weight check for Figure 3 (`main.tex:137, 505-525`): a specific 3-rook
placement on $J_5$ has weight $q^{2s+2} [s]_q$. -/
theorem fig_rookplc_weight {s q : ℝ} (hq : 0 < q) :
    let ϕ : RookPlacement (jBoard 5).height :=
      ⟨fun j ↦
        if h1 : j.1 = 1 then some ⟨0, by rw [jBoard_height, h1]; omega⟩
        else if h2 : j.1 = 2 then some ⟨0, by rw [jBoard_height, h2]; omega⟩
        else if h4 : j.1 = 4 then some ⟨3, by rw [jBoard_height, h4]; omega⟩
        else none⟩
    ϕ.rookCount = 3 ∧
      placementWeight (jBoard 5) (defaultRule (jBoard_height_mono 5)) s q ϕ =
        q ^ (2 * s + 2) * Real.qBracket q s := by
  intro ϕ
  have hcnt : ϕ.rookCount = 3 := by
    rw [RookPlacement.rookCount_def]
    have hset : (Finset.univ.filter fun j : Fin 5 ↦ (ϕ.pos j).isSome) = {1, 2, 4} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp [ϕ]
    rw [hset]
    decide
  refine ⟨hcnt, ?_⟩
  rw [placementWeight_def, Fin.prod_univ_five]
  have hh1 : (jBoard 5).height 1 = 1 := rfl
  have hh2 : (jBoard 5).height 2 = 2 := rfl
  have hh3 : (jBoard 5).height 3 = 3 := rfl
  have hh4 : (jBoard 5).height 4 = 4 := rfl
  have hϕ0 : ϕ.pos 0 = none := by simp [ϕ]
  have hϕ1 : ϕ.pos 1 = some ⟨0, by rw [hh1]; omega⟩ := by simp [ϕ]
  have hϕ2 : ϕ.pos 2 = some ⟨0, by rw [hh2]; omega⟩ := by simp [ϕ]
  have hϕ3 : ϕ.pos 3 = none := by simp [ϕ]
  have hϕ4 : ϕ.pos 4 = some ⟨3, by rw [hh4]; omega⟩ := by simp [ϕ]
  have hc0 : colWeight (jBoard 5) (defaultRule (jBoard_height_mono 5)) s q ϕ 0 = 1 :=
    colWeight_of_height_zero _ _ _ _ _ rfl
  have hc1 : colWeight (jBoard 5) (defaultRule (jBoard_height_mono 5)) s q ϕ 1 = 1 := by
    rw [colWeight_congr_height _ _ _ _ _ 1 hh1, Fin.prod_univ_one]
    have hp : ϕ.pos 1 = some ((0 : Fin 1).cast hh1.symm) := hϕ1
    have hno : ¬ ∃ r₀ : Fin ((jBoard 5).height 1),
        ϕ.pos 1 = some r₀ ∧ (0 : Fin 1).cast hh1.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp] at hr₀; cases hr₀; exact absurd hlt (lt_irrefl _)
    have hf : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 1) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 1 hlt r₁
            (Nat.zero_lt_of_lt ((0 : Fin 1).cast hh1.symm).2)) =
            (0 : Fin 1).cast hh1.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    rw [cellWeight_of_pos_eq _ _ _ _ hp, effectivePreweight_of_not_lt_rook _ _ _ hno, hf,
      jBoard_defaultPW]
    simp
  have hc2 :
      colWeight (jBoard 5) (defaultRule (jBoard_height_mono 5)) s q ϕ 2 =
        Real.qBracket q s * q := by
    rw [colWeight_congr_height _ _ _ _ _ 2 hh2, Fin.prod_univ_two]
    have hp0 : ϕ.pos 2 = some ((0 : Fin 2).cast hh2.symm) := hϕ2
    have hp1 : ϕ.pos 2 ≠ some ((1 : Fin 2).cast hh2.symm) := by
      rw [hp0]; intro h; have h1 := congrArg Fin.val (Option.some.inj h); simp at h1
    have hno0 : ¬ ∃ r₀ : Fin ((jBoard 5).height 2),
        ϕ.pos 2 = some r₀ ∧ (0 : Fin 2).cast hh2.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp0] at hr₀; cases hr₀; exact absurd hlt (lt_irrefl _)
    have hno1 : ¬ ∃ r₀ : Fin ((jBoard 5).height 2),
        ϕ.pos 2 = some r₀ ∧ (1 : Fin 2).cast hh2.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp0] at hr₀; cases hr₀
      exact absurd hlt (Fin.not_lt.mpr (by simp))
    have hf0 : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 2) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 2 hlt r₁
            (Nat.zero_lt_of_lt ((0 : Fin 2).cast hh2.symm).2)) =
            (0 : Fin 2).cast hh2.symm) = {1} := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.mem_singleton]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    have hf1 : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 2) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 2 hlt r₁
            (Nat.zero_lt_of_lt ((1 : Fin 2).cast hh2.symm).2)) =
            (1 : Fin 2).cast hh2.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    rw [cellWeight_of_pos_eq _ _ _ _ hp0, cellWeight_of_pos_ne _ _ _ _ hp1,
      effectivePreweight_of_not_lt_rook _ _ _ hno0,
      effectivePreweight_of_not_lt_rook _ _ _ hno1, hf0, hf1,
      jBoard_defaultPW, jBoard_defaultPW]
    simp
  have hc3 :
      colWeight (jBoard 5) (defaultRule (jBoard_height_mono 5)) s q ϕ 3 = q ^ (2 * s + 1) := by
    rw [colWeight_congr_height _ _ _ _ _ 3 hh3, Fin.prod_univ_three]
    have hnone : ∀ r : Fin ((jBoard 5).height 3), ϕ.pos 3 ≠ some r := by
      intro r h; rw [hϕ3] at h; cases h
    have hno : ∀ r : Fin ((jBoard 5).height 3),
        ¬ ∃ r₀ : Fin ((jBoard 5).height 3), ϕ.pos 3 = some r₀ ∧ r < r₀ :=
      fun _ ⟨r₀, h, _⟩ ↦ hnone r₀ h
    have hf0 : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 3) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 3 hlt r₁
            (Nat.zero_lt_of_lt ((0 : Fin 3).cast hh3.symm).2)) =
            (0 : Fin 3).cast hh3.symm) = {1, 2} := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    have hf1 : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 3) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 3 hlt r₁
            (Nat.zero_lt_of_lt ((1 : Fin 3).cast hh3.symm).2)) =
            (1 : Fin 3).cast hh3.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    have hf2 : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 3) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 3 hlt r₁
            (Nat.zero_lt_of_lt ((2 : Fin 3).cast hh3.symm).2)) =
            (2 : Fin 3).cast hh3.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    rw [cellWeight_of_pos_ne _ _ _ _ (hnone _), cellWeight_of_pos_ne _ _ _ _ (hnone _),
      cellWeight_of_pos_ne _ _ _ _ (hnone _),
      effectivePreweight_of_not_lt_rook _ _ _ (hno _),
      effectivePreweight_of_not_lt_rook _ _ _ (hno _),
      effectivePreweight_of_not_lt_rook _ _ _ (hno _), hf0, hf1, hf2]
    have hcard : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
    simp only [hcard, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, jBoard_defaultPW,
      Nat.cast_ofNat]
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    ring_nf
  have hc4 : colWeight (jBoard 5) (defaultRule (jBoard_height_mono 5)) s q ϕ 4 = 1 := by
    rw [colWeight_congr_height _ _ _ _ _ 4 hh4, Fin.prod_univ_four]
    have hp3 : ϕ.pos 4 = some ((3 : Fin 4).cast hh4.symm) := hϕ4
    have hno3 : ¬ ∃ r₀ : Fin ((jBoard 5).height 4),
        ϕ.pos 4 = some r₀ ∧ (3 : Fin 4).cast hh4.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp3] at hr₀; cases hr₀; exact absurd hlt (lt_irrefl _)
    have hf3 : (Finset.univ.filter fun j₁ : Fin 5 ↦
        ∃ (hlt : j₁ < 4) (r₁ : Fin ((jBoard 5).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((defaultRule (jBoard_height_mono 5)).target ϕ j₁ 4 hlt r₁
            (Nat.zero_lt_of_lt ((3 : Fin 4).cast hh4.symm).2)) =
            (3 : Fin 4).cast hh4.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defaultRule_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hϕ4]
    rw [cellWeight_of_lt_rook _ _ _ _ hp3 (by simp),
      cellWeight_of_lt_rook _ _ _ _ hp3 (by simp),
      cellWeight_of_lt_rook _ _ _ _ hp3 (by simp),
      cellWeight_of_pos_eq _ _ _ _ hp3,
      effectivePreweight_of_not_lt_rook _ _ _ hno3, hf3, jBoard_defaultPW]
    simp
  rw [hc0, hc1, hc2, hc3, hc4]
  have hpow : q * q ^ (2 * s + 1) = q ^ (2 * s + 2) := by
    calc q * q ^ (2 * s + 1)
        = q ^ (1 : ℝ) * q ^ (2 * s + 1) := by rw [Real.rpow_one]
      _ = q ^ (1 + (2 * s + 1)) := (Real.rpow_add hq _ _).symm
      _ = q ^ (2 * s + 2) := by ring_nf
  calc 1 * 1 * (Real.qBracket q s * q) * q ^ (2 * s + 1) * 1
      = (q * q ^ (2 * s + 1)) * Real.qBracket q s := by ring
    _ = q ^ (2 * s + 2) * Real.qBracket q s := by rw [hpow]

/-- Concrete weight check for Figure 2 (`main.tex:178, 482-502`): a specific 3-rook
placement on $J'_{4,\alpha}$ under rule $\mathcal{R}$ has weight
$q^{2s+2\alpha} [\alpha]_q^2 [s]_q$. -/
theorem fig_rookplc2_weight {α s q : ℝ} (hq : 0 < q) :
    let ϕ : RookPlacement (jPrimeBoard 4 α).height :=
      ⟨fun j ↦
        if h0 : j.1 = 0 then some ⟨0, by rw [jPrimeBoard_height, h0]; omega⟩
        else if h1 : j.1 = 1 then some ⟨0, by rw [jPrimeBoard_height, h1]; omega⟩
        else if h3 : j.1 = 3 then some ⟨3, by rw [jPrimeBoard_height, h3]; omega⟩
        else none⟩
    ϕ.rookCount = 3 ∧
      placementWeight (jPrimeBoard 4 α) (ruleR (jPrimeBoard_ruleR_valid 4 α)) s q ϕ =
        q ^ (2 * s + 2 * α) * Real.qBracket q α ^ 2 * Real.qBracket q s := by
  intro ϕ
  have hcnt : ϕ.rookCount = 3 := by
    rw [RookPlacement.rookCount_def]
    have hset : (Finset.univ.filter fun j : Fin 4 ↦ (ϕ.pos j).isSome) = {0, 1, 3} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp [ϕ]
    rw [hset]
    decide
  refine ⟨hcnt, ?_⟩
  have hrb0 : ϕ.rooksBefore 0 = 0 := by
    rw [RookPlacement.rooksBefore_def]
    have hset : (Finset.univ.filter fun j' : Fin 4 ↦ j' < 0 ∧ (ϕ.pos j').isSome) = ∅ := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases j' <;> simp [ϕ]
    rw [hset, Finset.card_empty]
  have hrb1 : ϕ.rooksBefore 1 = 1 := by
    rw [RookPlacement.rooksBefore_def]
    have hset : (Finset.univ.filter fun j' : Fin 4 ↦ j' < 1 ∧ (ϕ.pos j').isSome) = {0} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j' <;> simp [ϕ]
    rw [hset, Finset.card_singleton]
  have hh0 : (jPrimeBoard 4 α).height 0 = 1 := rfl
  have hh1 : (jPrimeBoard 4 α).height 1 = 2 := rfl
  have hh2 : (jPrimeBoard 4 α).height 2 = 3 := rfl
  have hh3 : (jPrimeBoard 4 α).height 3 = 4 := rfl
  have hϕ0 : ϕ.pos 0 = some ⟨0, by rw [hh0]; omega⟩ := by simp [ϕ]
  have hϕ1 : ϕ.pos 1 = some ⟨0, by rw [hh1]; omega⟩ := by simp [ϕ]
  have hϕ2 : ϕ.pos 2 = none := by simp [ϕ]
  have hϕ3 : ϕ.pos 3 = some ⟨3, by rw [hh3]; omega⟩ := by simp [ϕ]
  rw [placementWeight_def, Fin.prod_univ_four]
  have hc0 :
      colWeight (jPrimeBoard 4 α) (ruleR (jPrimeBoard_ruleR_valid 4 α)) s q ϕ 0 =
        Real.qBracket q α := by
    rw [colWeight_congr_height _ _ _ _ _ 0 hh0, Fin.prod_univ_one]
    have hp : ϕ.pos 0 = some ((0 : Fin 1).cast hh0.symm) := hϕ0
    have hno : ¬ ∃ r₀ : Fin ((jPrimeBoard 4 α).height 0),
        ϕ.pos 0 = some r₀ ∧ (0 : Fin 1).cast hh0.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp] at hr₀; cases hr₀; exact absurd hlt (lt_irrefl _)
    have hf : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 0) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 0 hlt r₁
            (Nat.zero_lt_of_lt ((0 : Fin 1).cast hh0.symm).2)) =
            (0 : Fin 1).cast hh0.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3]
    rw [cellWeight_of_pos_eq _ _ _ _ hp, effectivePreweight_of_not_lt_rook _ _ _ hno, hf,
      jPrimeBoard_defaultPW]
    simp
  have hc1 :
      colWeight (jPrimeBoard 4 α) (ruleR (jPrimeBoard_ruleR_valid 4 α)) s q ϕ 1 =
        Real.qBracket q s * q ^ α := by
    rw [colWeight_congr_height _ _ _ _ _ 1 hh1, Fin.prod_univ_two]
    have hp0 : ϕ.pos 1 = some ((0 : Fin 2).cast hh1.symm) := hϕ1
    have hp1 : ϕ.pos 1 ≠ some ((1 : Fin 2).cast hh1.symm) := by
      rw [hp0]; intro h; have h1 := congrArg Fin.val (Option.some.inj h); simp at h1
    have hno0 : ¬ ∃ r₀ : Fin ((jPrimeBoard 4 α).height 1),
        ϕ.pos 1 = some r₀ ∧ (0 : Fin 2).cast hh1.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp0] at hr₀; cases hr₀; exact absurd hlt (lt_irrefl _)
    have hno1 : ¬ ∃ r₀ : Fin ((jPrimeBoard 4 α).height 1),
        ϕ.pos 1 = some r₀ ∧ (1 : Fin 2).cast hh1.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp0] at hr₀; cases hr₀
      exact absurd hlt (Fin.not_lt.mpr (by simp))
    have hf0 : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 1) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 1 hlt r₁
            (Nat.zero_lt_of_lt ((0 : Fin 2).cast hh1.symm).2)) =
            (0 : Fin 2).cast hh1.symm) = {0} := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.mem_singleton]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hrb0]
    have hf1 : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 1) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 1 hlt r₁
            (Nat.zero_lt_of_lt ((1 : Fin 2).cast hh1.symm).2)) =
            (1 : Fin 2).cast hh1.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hrb0]
    rw [cellWeight_of_pos_eq _ _ _ _ hp0, cellWeight_of_pos_ne _ _ _ _ hp1,
      effectivePreweight_of_not_lt_rook _ _ _ hno0,
      effectivePreweight_of_not_lt_rook _ _ _ hno1, hf0, hf1,
      jPrimeBoard_defaultPW, jPrimeBoard_defaultPW]
    simp
  have hc2 :
      colWeight (jPrimeBoard 4 α) (ruleR (jPrimeBoard_ruleR_valid 4 α)) s q ϕ 2 =
        q ^ (2 * s + α) := by
    rw [colWeight_congr_height _ _ _ _ _ 2 hh2, Fin.prod_univ_three]
    have hnone : ∀ r : Fin ((jPrimeBoard 4 α).height 2), ϕ.pos 2 ≠ some r := by
      intro r h; rw [hϕ2] at h; cases h
    have hno : ∀ r : Fin ((jPrimeBoard 4 α).height 2),
        ¬ ∃ r₀ : Fin ((jPrimeBoard 4 α).height 2), ϕ.pos 2 = some r₀ ∧ r < r₀ :=
      fun _ ⟨r₀, h, _⟩ ↦ hnone r₀ h
    have hf0 : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 2) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 2 hlt r₁
            (Nat.zero_lt_of_lt ((0 : Fin 3).cast hh2.symm).2)) =
            (0 : Fin 3).cast hh2.symm) = {1} := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.mem_singleton]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hrb0, hrb1]
    have hf1 : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 2) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 2 hlt r₁
            (Nat.zero_lt_of_lt ((1 : Fin 3).cast hh2.symm).2)) =
            (1 : Fin 3).cast hh2.symm) = {0} := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.mem_singleton]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hrb0, hrb1]
    have hf2 : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 2) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 2 hlt r₁
            (Nat.zero_lt_of_lt ((2 : Fin 3).cast hh2.symm).2)) =
            (2 : Fin 3).cast hh2.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hrb0, hrb1]
    rw [cellWeight_of_pos_ne _ _ _ _ (hnone _), cellWeight_of_pos_ne _ _ _ _ (hnone _),
      cellWeight_of_pos_ne _ _ _ _ (hnone _),
      effectivePreweight_of_not_lt_rook _ _ _ (hno _),
      effectivePreweight_of_not_lt_rook _ _ _ (hno _),
      effectivePreweight_of_not_lt_rook _ _ _ (hno _), hf0, hf1, hf2]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, add_zero, jPrimeBoard_defaultPW, Fin.val_cast, Fin.val_zero, Fin.val_one,
      Fin.val_two, OfNat.zero_ne_ofNat, ↓reduceIte, OfNat.one_ne_ofNat]
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    ring_nf
  have hc3 :
      colWeight (jPrimeBoard 4 α) (ruleR (jPrimeBoard_ruleR_valid 4 α)) s q ϕ 3 =
        Real.qBracket q α := by
    rw [colWeight_congr_height _ _ _ _ _ 3 hh3, Fin.prod_univ_four]
    have hp3 : ϕ.pos 3 = some ((3 : Fin 4).cast hh3.symm) := hϕ3
    have hno3 : ¬ ∃ r₀ : Fin ((jPrimeBoard 4 α).height 3),
        ϕ.pos 3 = some r₀ ∧ (3 : Fin 4).cast hh3.symm < r₀ := by
      rintro ⟨r₀, hr₀, hlt⟩; rw [hp3] at hr₀; cases hr₀; exact absurd hlt (lt_irrefl _)
    have hf3 : (Finset.univ.filter fun j₁ : Fin 4 ↦
        ∃ (hlt : j₁ < 3) (r₁ : Fin ((jPrimeBoard 4 α).height j₁)), ϕ.pos j₁ = some r₁ ∧
          ((ruleR (jPrimeBoard_ruleR_valid 4 α)).target ϕ j₁ 3 hlt r₁
            (Nat.zero_lt_of_lt ((3 : Fin 4).cast hh3.symm).2)) =
            (3 : Fin 4).cast hh3.symm) = ∅ := by
      ext j₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ruleR_target_eq_iff,
        Finset.notMem_empty, iff_false]
      fin_cases j₁ <;> simp [hϕ0, hϕ1, hϕ2, hϕ3, hrb0, hrb1]
    rw [cellWeight_of_lt_rook _ _ _ _ hp3 (by simp),
      cellWeight_of_lt_rook _ _ _ _ hp3 (by simp),
      cellWeight_of_lt_rook _ _ _ _ hp3 (by simp),
      cellWeight_of_pos_eq _ _ _ _ hp3,
      effectivePreweight_of_not_lt_rook _ _ _ hno3, hf3, jPrimeBoard_defaultPW]
    simp
  rw [hc0, hc1, hc2, hc3]
  have hpow : q ^ α * q ^ (2 * s + α) = q ^ (2 * s + 2 * α) := by
    rw [← Real.rpow_add hq]
    ring_nf
  calc Real.qBracket q α * (Real.qBracket q s * q ^ α) * q ^ (2 * s + α) * Real.qBracket q α
      = (q ^ α * q ^ (2 * s + α)) * Real.qBracket q α ^ 2 * Real.qBracket q s := by ring
    _ = q ^ (2 * s + 2 * α) * Real.qBracket q α ^ 2 * Real.qBracket q s := by rw [hpow]

end

end Papers.arxiv_1410_0742
