module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v7, https://arxiv.org/abs/1407.3343v7. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.RookBoard
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Real-Parameter $q$-Analogues, Pre-Weight Rook Model, and Modified Rule

This module formalizes the real-parameter extension of the generalized $q$-Stirling numbers and
rook models from Section 5 of Corcino, Celeste, and Gonzales (`arXiv:1407.3343v7`).

## Main declarations

- `Papers.arxiv_1407_3343.qIntReal`: the real-parameter $q$-analogue $[x]_q$ for
  $x, q \in \mathbb{R}$.
- `Papers.arxiv_1407_3343.ColPlacement`, `Papers.arxiv_1407_3343.preWeightCellWith`,
  `Papers.arxiv_1407_3343.preWeightColWith`, `Papers.arxiv_1407_3343.preWeightTotalWith`,
  `Papers.arxiv_1407_3343.realRookNumberWith`, `Papers.arxiv_1407_3343.realRookNumber`:
  the pre-weight rook model $C^*_k(B; s)$ and real-parameter rook numbers $R_{s,h,q}[B, k]$.
- `Papers.arxiv_1407_3343.realRookNumber_natCast_eq_rookNumber`: agreement between the
  pre-weight model and the row-creation rook model when $s \in \mathbb{N}$ (including $s = 0$).
- `Papers.arxiv_1407_3343.realGenQStirlingSecond`,
  `Papers.arxiv_1407_3343.realGenQStirlingSecond_succ_succ`: real-parameter generalized
  $q$-Stirling numbers and the recurrence Eq. (1).
- `Papers.arxiv_1407_3343.colsRooksRight`, `Papers.arxiv_1407_3343.modPreWeightCellWith`,
  `Papers.arxiv_1407_3343.modRealRookNumberWith`, `Papers.arxiv_1407_3343.modRealRookNumber`,
  `Papers.arxiv_1407_3343.realRookNumber_staircase_eq_mod`,
  `Papers.arxiv_1407_3343.realRookNumberWith_shifted_eq_mod`: the modified pre-weight rule
  $C^\#_k(J_n; s)$, fixed-column-set invariance, and Eq. (39) on $J_n$ and $J'_{n,\alpha}$.

## Source correspondence

- `main.tex`:
  - Section 2 (lines 74, 81--83): real-parameter $q$-analogue $[x]_q$ and recurrence Eq. (1).
  - Section 5 (lines 537--566): pre-weight rule $C^*_k(B; s)$, agreement with $C_k(B; s)$ for
    $s \in \mathbb{N}$, modified pre-weight rule $C^\#_k(J_n; s)$, identity Eq. (39),
    and shifted-bottom extension $J'_{n,\alpha}$.
-/

public section

namespace Papers.arxiv_1407_3343

section RealQAnalogue

/-- The real-parameter $q$-analogue $[x]_q$, defined as `x` when `q = 1` and `(q ^ x - 1) / (q - 1)`
otherwise. -/
noncomputable def qIntReal (q x : ℝ) : ℝ :=
  if q = 1 then x else (q ^ x - 1) / (q - 1)
/-- Explicit unfolding of `qIntReal`. -/
lemma qIntReal_def (q x : ℝ) :
    qIntReal q x = if q = 1 then x else (q ^ x - 1) / (q - 1) := by rfl
/-- Base case `[0]_q = 0` for any `q : ℝ`. -/
@[simp, grind =] lemma qIntReal_zero (q : ℝ) : qIntReal q 0 = 0 := by
  rw [qIntReal_def]; split_ifs <;> simp
/-- Specialization `[x]_1 = x` at `q = 1`. -/
@[simp, grind =] lemma qIntReal_one_left (x : ℝ) : qIntReal 1 x = x := by
  rw [qIntReal_def]; simp
/-- Evaluation `[1]_q = 1` for `q : ℝ`. -/
@[simp, grind =] lemma qIntReal_one_right (q : ℝ) : qIntReal q 1 = 1 := by
  rw [qIntReal_def]; split_ifs with hq1
  · rfl
  · rw [Real.rpow_one, div_self (sub_ne_zero.mpr hq1)]
/-- Agreement of `qIntReal q (n : ℝ)` with `QAnalogue.qInt q n`. -/
@[simp, grind =] lemma qIntReal_natCast (q : ℝ) (n : ℕ) :
    qIntReal q (n : ℝ) = QAnalogue.qInt q n := by
  rw [qIntReal_def]; split_ifs with hq1
  · subst hq1; simp
  · have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    rw [Real.rpow_natCast, div_eq_iff hne, QAnalogue.qInt_mul_sub_one]
/-- Agreement of `qIntReal q (m : ℝ)` with `QAnalogue.signedQInt` when `0 < q`. -/
lemma qIntReal_zpow {q : ℝ} (hq : 0 < q) (m : ℤ) :
    qIntReal q (m : ℝ) = QAnalogue.signedQInt (Units.mk0 q hq.ne') m := by
  rw [qIntReal_def]; split_ifs with hq1
  · have hu : Units.mk0 q hq.ne' = 1 := Units.ext hq1
    rw [hu, QAnalogue.signedQInt_one_left]
  · have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    rw [Real.rpow_intCast, div_eq_iff hne]
    simpa [Units.val_mk0] using (QAnalogue.signedQInt_mul_sub_one (Units.mk0 q hq.ne') m).symm
/-- Addition identity `[x + y]_q = [x]_q + q ^ x * [y]_q` when `0 < q`. -/
lemma qIntReal_add {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    qIntReal q (x + y) = qIntReal q x + q ^ x * qIntReal q y := by
  rw [qIntReal_def, qIntReal_def, qIntReal_def]
  split_ifs with hq1
  · subst hq1; simp
  · rw [Real.rpow_add hq x y]; ring
/-- Step identity `[x + 1]_q = 1 + q * [x]_q` when `0 < q`. -/
lemma qIntReal_succ {q : ℝ} (hq : 0 < q) (x : ℝ) :
    qIntReal q (x + 1) = 1 + q * qIntReal q x := by
  rw [add_comm, qIntReal_add hq 1 x, qIntReal_one_right q, Real.rpow_one]

end RealQAnalogue

section PreWeightRookModel

/-- A column-level rook placement on a Ferrers board `B`, recording at most one row index in each
column. -/
abbrev ColPlacement (B : FerrersBoard) : Type :=
  ∀ c : Fin B.numCols, Option (Fin (B.colHeight c))
/-- Total number of rooks in a column placement `rc`. -/
def ColPlacement.numRooks {B : FerrersBoard} (rc : ColPlacement B) : ℕ :=
  (Finset.univ.filter fun c : Fin B.numCols ↦ (rc c).isSome).card
/-- Explicit unfolding of `ColPlacement.numRooks`. -/
lemma ColPlacement.numRooks_def {B : FerrersBoard} (rc : ColPlacement B) :
    rc.numRooks = (Finset.univ.filter fun c : Fin B.numCols ↦ (rc c).isSome).card := by rfl
/-- Every column placement has at most as many rooks as `B` has positive-height columns. -/
lemma ColPlacement.numRooks_le_posCols {B : FerrersBoard} (rc : ColPlacement B) :
    rc.numRooks ≤ (Finset.univ.filter fun c : Fin B.numCols ↦ 0 < B.colHeight c).card := by
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact (Option.isSome_iff_exists.mp hc).choose.pos
/-- Every column placement on `B` has at most `B.numCols` rooks. -/
lemma ColPlacement.numRooks_le_numCols {B : FerrersBoard} (rc : ColPlacement B) :
    rc.numRooks ≤ B.numCols :=
  (Finset.card_le_univ _).trans_eq (Finset.card_fin B.numCols)
/-- Pre-weight of cell `(c, r)` in `rc` with bottom-row default pre-weight `α` and parameter
`s : ℝ`: `(if r = 0 then α else 1) + rooksRight rc c r * (s - 1)`. -/
def preWeightCellWith (α s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) : ℝ :=
  (if r = 0 then α else 1) + (rooksRight rc c r : ℝ) * (s - 1)
/-- Explicit unfolding of `preWeightCellWith`. -/
lemma preWeightCellWith_def (α s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) :
    preWeightCellWith α s rc c r =
      (if r = 0 then α else 1) + (rooksRight rc c r : ℝ) * (s - 1) := by rfl
/-- Pre-weight of a bottom cell `(c, 0)`. -/
@[simp, grind =] lemma preWeightCellWith_zero (α s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) :
    preWeightCellWith α s rc c 0 = α + (rooksRight rc c 0 : ℝ) * (s - 1) := by
  simp [preWeightCellWith_def]
/-- Pre-weight of a non-bottom cell `(c, r + 1)`. -/
@[simp, grind =] lemma preWeightCellWith_succ (α s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) :
    preWeightCellWith α s rc c (r + 1) = 1 + (rooksRight rc c (r + 1) : ℝ) * (s - 1) := by
  simp [preWeightCellWith_def]
/-- Pre-weight of cell `(c, r)` under the standard default pre-weight `1`. -/
def preWeightCell (s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) : ℝ :=
  preWeightCellWith 1 s rc c r
/-- Explicit unfolding of `preWeightCell`. -/
lemma preWeightCell_def (s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) :
    preWeightCell s rc c r = 1 + (rooksRight rc c r : ℝ) * (s - 1) := by
  change preWeightCellWith 1 s rc c r = _
  rw [preWeightCellWith_def]; split_ifs <;> rfl
/-- Specialization `preWeightCellWith 1 s = preWeightCell s`. -/
@[simp, grind =] lemma preWeightCellWith_one (s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) :
    preWeightCellWith 1 s rc c r = preWeightCell s rc c r := by rfl
/-- Weight of column `c` under the pre-weight rule with bottom-cell default `α`. -/
noncomputable def preWeightColWith (α s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) : ℝ :=
  match rc c with
  | none => ∏ r : Fin (B.colHeight c), q ^ preWeightCellWith α s rc c r.val
  | some r₀ =>
    h * qIntReal q (preWeightCellWith α s rc c r₀.val) *
      ∏ r : Fin (B.colHeight c),
        if r < r₀ then q ^ preWeightCellWith α s rc c r.val else 1
/-- Explicit unfolding of `preWeightColWith`. -/
lemma preWeightColWith_def (α s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) :
    preWeightColWith α s h q rc c =
      match rc c with
      | none => ∏ r : Fin (B.colHeight c), q ^ preWeightCellWith α s rc c r.val
      | some r₀ =>
        h * qIntReal q (preWeightCellWith α s rc c r₀.val) *
          ∏ r : Fin (B.colHeight c),
            if r < r₀ then q ^ preWeightCellWith α s rc c r.val else 1 := by rfl
/-- Column weight under `preWeightColWith` when column `c` is empty. -/
lemma preWeightColWith_none (α s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) {c : Fin B.numCols} (hrc : rc c = none) :
    preWeightColWith α s h q rc c =
      ∏ r : Fin (B.colHeight c), q ^ preWeightCellWith α s rc c r.val := by
  rw [preWeightColWith_def, hrc]
/-- Column weight under `preWeightColWith` when column `c` has a rook in row `r₀`. -/
lemma preWeightColWith_some (α s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) {c : Fin B.numCols} {r₀ : Fin (B.colHeight c)}
    (hrc : rc c = some r₀) :
    preWeightColWith α s h q rc c =
      h * qIntReal q (preWeightCellWith α s rc c r₀.val) *
        ∏ r : Fin (B.colHeight c),
          if r < r₀ then q ^ preWeightCellWith α s rc c r.val else 1 := by
  rw [preWeightColWith_def, hrc]
/-- Total weight of `rc` under the pre-weight rule with bottom-cell default `α`. -/
noncomputable def preWeightTotalWith (α s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) : ℝ :=
  ∏ c : Fin B.numCols, preWeightColWith α s h q rc c
/-- Explicit unfolding of `preWeightTotalWith`. -/
lemma preWeightTotalWith_def (α s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B) :
    preWeightTotalWith α s h q rc = ∏ c : Fin B.numCols, preWeightColWith α s h q rc c := by rfl
/-- Real-parameter rook number on `B` with bottom-cell default pre-weight `α`. -/
noncomputable def realRookNumberWith (α : ℝ) (B : FerrersBoard) (s h q : ℝ) (k : ℕ) : ℝ :=
  ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rc.numRooks = k),
    preWeightTotalWith α s h q rc
/-- Explicit unfolding of `realRookNumberWith`. -/
lemma realRookNumberWith_def (α : ℝ) (B : FerrersBoard) (s h q : ℝ) (k : ℕ) :
    realRookNumberWith α B s h q k =
      ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rc.numRooks = k),
        preWeightTotalWith α s h q rc := by rfl
/-- Column weight under the standard pre-weight rule (`α = 1`). -/
noncomputable def preWeightCol (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) : ℝ :=
  preWeightColWith 1 s h q rc c
/-- Explicit unfolding of `preWeightCol`. -/
lemma preWeightCol_def (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) :
    preWeightCol s h q rc c = preWeightColWith 1 s h q rc c := by rfl
/-- Specialization `preWeightColWith 1 = preWeightCol`. -/
@[simp, grind =] lemma preWeightColWith_one (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) :
    preWeightColWith 1 s h q rc c = preWeightCol s h q rc c := by rfl
/-- Total weight of `rc` under the standard pre-weight rule (`α = 1`). -/
noncomputable def preWeightTotal (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B) : ℝ :=
  preWeightTotalWith 1 s h q rc
/-- Explicit unfolding of `preWeightTotal`. -/
lemma preWeightTotal_def (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B) :
    preWeightTotal s h q rc = preWeightTotalWith 1 s h q rc := by rfl
/-- Specialization `preWeightTotalWith 1 = preWeightTotal`. -/
@[simp, grind =] lemma preWeightTotalWith_one (s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) :
    preWeightTotalWith 1 s h q rc = preWeightTotal s h q rc := by rfl
/-- Real-parameter rook number `R_{s,h,q}[B, k]` under the pre-weight rule (`α = 1`). -/
noncomputable def realRookNumber (B : FerrersBoard) (s h q : ℝ) (k : ℕ) : ℝ :=
  realRookNumberWith 1 B s h q k
/-- Explicit unfolding of `realRookNumber`. -/
lemma realRookNumber_def (B : FerrersBoard) (s h q : ℝ) (k : ℕ) :
    realRookNumber B s h q k = realRookNumberWith 1 B s h q k := by rfl
/-- Specialization `realRookNumberWith 1 = realRookNumber`. -/
@[simp, grind =] lemma realRookNumberWith_one (B : FerrersBoard) (s h q : ℝ) (k : ℕ) :
    realRookNumberWith 1 B s h q k = realRookNumber B s h q k := by rfl
/-- When `k > B.numCols`, `realRookNumberWith α B s h q k = 0`. -/
theorem realRookNumberWith_eq_zero_of_numCols_lt (α : ℝ) (B : FerrersBoard) (s h q : ℝ)
    {k : ℕ} (hk : B.numCols < k) : realRookNumberWith α B s h q k = 0 := by
  rw [realRookNumberWith_def, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro rc _ hnum; have hle := rc.numRooks_le_numCols; omega
/-- When `k > B.numCols`, `realRookNumber B s h q k = 0`. -/
theorem realRookNumber_eq_zero_of_numCols_lt (B : FerrersBoard) (s h q : ℝ)
    {k : ℕ} (hk : B.numCols < k) : realRookNumber B s h q k = 0 :=
  realRookNumberWith_eq_zero_of_numCols_lt 1 B s h q hk
/-- If `k` exceeds the number of positive-height columns of `B`, then
`realRookNumberWith α B s h q k = 0`. -/
theorem realRookNumberWith_eq_zero_of_posRows_lt (α : ℝ) (B : FerrersBoard) (s h q : ℝ)
    (k : ℕ) (hk : (Finset.univ.filter fun c : Fin B.numCols ↦ 0 < B.colHeight c).card < k) :
    realRookNumberWith α B s h q k = 0 := by
  rw [realRookNumberWith_def, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro rc _ hnum; have hle := rc.numRooks_le_posCols; omega
/-- If `k` exceeds the number of positive-height columns of `B`, then
`realRookNumber B s h q k = 0`. -/
theorem realRookNumber_eq_zero_of_posRows_lt (B : FerrersBoard) (s h q : ℝ) (k : ℕ)
    (hk : (Finset.univ.filter fun c : Fin B.numCols ↦ 0 < B.colHeight c).card < k) :
    realRookNumber B s h q k = 0 :=
  realRookNumberWith_eq_zero_of_posRows_lt 1 B s h q k hk

end PreWeightRookModel

section ConsRecurrences

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 0 < q)
    (f : ι → ℝ) : (∏ i ∈ s, q ^ f i) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hq]
private lemma sum_qIntReal_mul_prod_lt {q : ℝ} (hq : 0 < q) (H : ℕ) (p : Fin H → ℝ) :
    (∑ r₀ : Fin H, qIntReal q (p r₀) * ∏ r : Fin H, if r < r₀ then q ^ (p r) else 1) =
      qIntReal q (∑ r : Fin H, p r) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (∏ r : Fin (H + 1), if r < (0 : Fin (H + 1)) then q ^ p r else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.not_lt_zero r)
    have hsucc : ∀ r₀' : Fin H,
        (∏ r : Fin (H + 1), if r < r₀'.succ then q ^ p r else 1) =
          q ^ p 0 * ∏ r' : Fin H, if r' < r₀' then q ^ p r'.succ else 1 := fun r₀' ↦ by
      rw [Fin.prod_univ_succ, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.succ_pos r₀') h]
      congr 1; exact Finset.prod_congr rfl fun r' _ ↦ by simp [Fin.succ_lt_succ_iff]
    simp_rw [h0, mul_one, hsucc]
    have hfac : (∑ r₀' : Fin H, qIntReal q (p r₀'.succ) *
        (q ^ p 0 * ∏ r' : Fin H, if r' < r₀' then q ^ p r'.succ else 1)) =
        q ^ p 0 * ∑ r₀' : Fin H, qIntReal q (p r₀'.succ) *
          ∏ r' : Fin H, if r' < r₀' then q ^ p r'.succ else 1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, ih (fun r' ↦ p r'.succ), ← qIntReal_add hq (p 0), ← Fin.sum_univ_succ]
private lemma prod_fin_congr_real {m n : ℕ} (h : m = n) (f : Fin m → ℝ) (g : Fin n → ℝ)
    (hfg : ∀ i : Fin m, f i = g (i.cast h)) : (∏ i : Fin m, f i) = ∏ j : Fin n, g j := by
  subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i
private def consColEquiv (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) :
    ColPlacement (FerrersBoard.cons H B' hH) ≃ Option (Fin H) × ColPlacement B' where
  toFun rc := (rc ⟨0, Nat.succ_pos B'.numCols⟩, fun c ↦ rc c.succ)
  invFun p :=
    Fin.cases (motive := fun c ↦ Option (Fin ((FerrersBoard.cons H B' hH).colHeight c))) p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := rfl
private lemma consColEquiv_symm_zero (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ColPlacement B') :
    (consColEquiv H B' hH).symm (o, rc') ⟨0, Nat.succ_pos B'.numCols⟩ = o := rfl
private lemma consColEquiv_symm_succ (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ColPlacement B') (c : Fin B'.numCols) :
    (consColEquiv H B' hH).symm (o, rc') c.succ = rc' c := rfl
private lemma rooksRight_cons_col_succ {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (rc : ColPlacement (FerrersBoard.cons H B' hH)) (c : Fin B'.numCols) (r : ℕ) :
    rooksRight rc c.succ r = rooksRight (fun c' : Fin B'.numCols ↦ rc c'.succ) c r := by
  change (Finset.univ.filter fun c' : Fin (B'.numCols + 1) ↦
      c.succ < c' ∧ (rc c').map Fin.val = some r).card =
    (Finset.univ.filter fun c' : Fin B'.numCols ↦
      c < c' ∧ (rc c'.succ).map Fin.val = some r).card
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.succ_lt_succ_iff, Fin.not_lt_zero, false_and, ↓reduceIte, zero_add]
private lemma rooksRight_cons_col_zero {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (rc : ColPlacement (FerrersBoard.cons H B' hH)) (r : ℕ) :
    rooksRight rc ⟨0, Nat.succ_pos B'.numCols⟩ r =
      rooksInRow (fun c' : Fin B'.numCols ↦ rc c'.succ) r := by
  change (Finset.univ.filter fun c' : Fin (B'.numCols + 1) ↦
      (0 : Fin (B'.numCols + 1)) < c' ∧ (rc c').map Fin.val = some r).card =
    (Finset.univ.filter fun c' : Fin B'.numCols ↦
      (rc c'.succ).map Fin.val = some r).card
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, true_and, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
private lemma sum_rooksInRow_colPlacement {B' : FerrersBoard} {H : ℕ}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (rc' : ColPlacement B') :
    ∑ r : Fin H, rooksInRow rc' r.val = rc'.numRooks := by
  rw [ColPlacement.numRooks_def, Finset.card_filter]
  simp only [rooksInRow_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  cases hrc : rc' c with
  | none => simp
  | some r₀ =>
    have hr₀ : r₀.val < H := lt_of_lt_of_le r₀.isLt (hH c)
    simp only [Option.map_some, Option.some.injEq, Option.isSome_some, ↓reduceIte]
    have hif : ∀ x : Fin H, (if r₀.val = x.val then 1 else 0) =
        if x = ⟨r₀.val, hr₀⟩ then 1 else 0 := fun x ↦ by simp [Fin.ext_iff, eq_comm]
    simp [hif]
private lemma sum_fin_congr_nat {m n : ℕ} (h : m = n) (f : Fin m → ℕ) (g : Fin n → ℕ)
    (hfg : ∀ i : Fin m, f i = g (i.cast h)) : (∑ i : Fin m, f i) = ∑ j : Fin n, g j := by
  subst h; exact Finset.sum_congr rfl fun i _ ↦ hfg i
private lemma consColEquiv_symm_numRooks (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ColPlacement B') :
    ((consColEquiv H B' hH).symm (o, rc')).numRooks =
      (if o.isSome then 1 else 0) + rc'.numRooks := by
  set rc := (consColEquiv H B' hH).symm (o, rc')
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [ColPlacement.numRooks_def, ColPlacement.numRooks_def, Finset.card_filter, Finset.card_filter,
    ← sum_fin_congr_nat hnum.symm (fun c : Fin (B'.numCols + 1) ↦
      if (rc (c.cast hnum.symm)).isSome then 1 else 0) _ (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  have h0 : rc ((0 : Fin (B'.numCols + 1)).cast hnum.symm) = o := rfl
  have hs : ∀ c' : Fin B'.numCols, rc (c'.succ.cast hnum.symm) = rc' c' :=
    consColEquiv_symm_succ H B' hH o rc'
  simp only [h0, hs]; rfl
private lemma consColEquiv_symm_preWeightCol_succ (α s h q : ℝ) (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (o : Option (Fin H))
    (rc' : ColPlacement B') (c : Fin B'.numCols) :
    preWeightColWith α s h q ((consColEquiv H B' hH).symm (o, rc')) c.succ =
      preWeightColWith α s h q rc' c := by
  set rc := (consColEquiv H B' hH).symm (o, rc')
  have hrc : ∀ c', rc c'.succ = rc' c' := consColEquiv_symm_succ H B' hH o rc'
  have hrr : ∀ r, rooksRight rc c.succ r = rooksRight rc' c r := fun r ↦ by
    rw [rooksRight_cons_col_succ hH rc c r, funext hrc]
  have hcell : ∀ r, preWeightCellWith α s rc c.succ r = preWeightCellWith α s rc' c r := by
    intro r; dsimp only [preWeightCellWith]; rw [hrr]
  cases hc' : rc' c with
  | none =>
    rw [preWeightColWith_none α s h q rc ((hrc c).trans hc'),
      preWeightColWith_none α s h q rc' hc']
    exact prod_fin_congr_real (FerrersBoard.cons_colHeight_succ H B' hH c) _ _
      fun r ↦ by simp only [Fin.val_cast, hcell]
  | some r₀ =>
    rw [preWeightColWith_some α s h q rc ((hrc c).trans hc'),
      preWeightColWith_some α s h q rc' hc']
    simp only [hcell]
    congr 1
private lemma sum_base_plus_rooksInRow (α s : ℝ) {H : ℕ} (hHpos : 0 < H)
    {B' : FerrersBoard} (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (rc' : ColPlacement B') :
    (∑ r : Fin H, ((if r.val = 0 then α else 1) + (rooksInRow rc' r.val : ℝ) * (s - 1))) =
      (H : ℝ) + α - 1 + (rc'.numRooks : ℝ) * (s - 1) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_rr : (∑ r : Fin H, (rooksInRow rc' r.val : ℝ)) = rc'.numRooks := by
    norm_cast; exact sum_rooksInRow_colPlacement hH rc'
  obtain ⟨H₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hHpos.ne'
  have hbase : (∑ r : Fin (H₀ + 1), if r.val = 0 then α else (1 : ℝ)) =
      ((H₀ + 1 : ℕ) : ℝ) + α - 1 := by
    rw [Fin.sum_univ_succ]; simp; ring
  rw [hbase, hsum_rr]
private lemma sum_preWeightCellWith_cons_zero (α s : ℝ) {H : ℕ} (hHpos : 0 < H)
    {B' : FerrersBoard} (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ColPlacement B') :
    (∑ r : Fin H, preWeightCellWith α s ((consColEquiv H B' hH).symm (o, rc'))
        ⟨0, Nat.succ_pos B'.numCols⟩ r.val) =
      (H : ℝ) + α - 1 + (rc'.numRooks : ℝ) * (s - 1) := by
  set rc := (consColEquiv H B' hH).symm (o, rc')
  have hrc' : (fun c' : Fin B'.numCols ↦ rc c'.succ) = rc' :=
    funext (consColEquiv_symm_succ H B' hH o rc')
  have hrr : ∀ r : ℕ, rooksRight rc ⟨0, Nat.succ_pos B'.numCols⟩ r = rooksInRow rc' r := fun r ↦ by
    rw [rooksRight_cons_col_zero hH rc r, hrc']
  simp_rw [preWeightCellWith_def, hrr]
  exact sum_base_plus_rooksInRow α s hHpos hH rc'
private lemma consColEquiv_symm_preWeightTotal_none (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (rc' : ColPlacement B') :
    preWeightTotalWith α s h q ((consColEquiv H B' hH).symm (none, rc')) =
      q ^ ((H : ℝ) + α - 1 + (rc'.numRooks : ℝ) * (s - 1)) *
        preWeightTotalWith α s h q rc' := by
  set rc := (consColEquiv H B' hH).symm (none, rc')
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [preWeightTotalWith_def, preWeightTotalWith_def, ← prod_fin_congr_real hnum.symm
    (fun c : Fin (B'.numCols + 1) ↦ preWeightColWith α s h q rc (c.cast hnum.symm)) _
    (fun _ ↦ rfl), Fin.prod_univ_succ]
  have hprod : (∏ c : Fin B'.numCols, preWeightColWith α s h q rc (c.succ.cast hnum.symm)) =
      ∏ c : Fin B'.numCols, preWeightColWith α s h q rc' c :=
    Finset.prod_congr rfl fun c _ ↦ consColEquiv_symm_preWeightCol_succ α s h q H B' hH none rc' c
  have hcol0 : preWeightColWith α s h q rc ((0 : Fin (B'.numCols + 1)).cast hnum.symm) =
      q ^ ((H : ℝ) + α - 1 + (rc'.numRooks : ℝ) * (s - 1)) := by
    change preWeightColWith α s h q rc ⟨0, Nat.succ_pos B'.numCols⟩ = _
    rw [preWeightColWith_none α s h q rc (consColEquiv_symm_zero H B' hH none rc')]
    change (∏ r : Fin H, q ^ preWeightCellWith α s rc ⟨0, Nat.succ_pos B'.numCols⟩ r.val) = _
    rw [prod_rpow_eq_rpow_sum Finset.univ hq, sum_preWeightCellWith_cons_zero α s hHpos hH none rc']
  rw [hprod, hcol0]
private lemma sum_consColEquiv_symm_preWeightTotal_some (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (rc' : ColPlacement B') :
    (∑ r₀ : Fin H, preWeightTotalWith α s h q ((consColEquiv H B' hH).symm (some r₀, rc'))) =
      h * qIntReal q ((H : ℝ) + α - 1 + (rc'.numRooks : ℝ) * (s - 1)) *
        preWeightTotalWith α s h q rc' := by
  have hnum := FerrersBoard.cons_numCols H B' hH
  have hterm : ∀ r₀ : Fin H,
      preWeightTotalWith α s h q ((consColEquiv H B' hH).symm (some r₀, rc')) =
        (h * qIntReal q (preWeightCellWith α s ((consColEquiv H B' hH).symm (some r₀, rc'))
          ⟨0, Nat.succ_pos B'.numCols⟩ r₀.val) *
          ∏ r : Fin H, if r < r₀ then
            q ^ preWeightCellWith α s ((consColEquiv H B' hH).symm (some r₀, rc'))
              ⟨0, Nat.succ_pos B'.numCols⟩ r.val
          else 1) * preWeightTotalWith α s h q rc' := by
    intro r₀
    set rc := (consColEquiv H B' hH).symm (some r₀, rc')
    rw [preWeightTotalWith_def, preWeightTotalWith_def, ← prod_fin_congr_real hnum.symm
      (fun c : Fin (B'.numCols + 1) ↦ preWeightColWith α s h q rc (c.cast hnum.symm)) _
      (fun _ ↦ rfl), Fin.prod_univ_succ]
    congr 1
    exact Finset.prod_congr rfl fun c _ ↦
      consColEquiv_symm_preWeightCol_succ α s h q H B' hH (some r₀) rc' c
  have hp_indep : ∀ r₀ : Fin H, ∀ r : ℕ,
      preWeightCellWith α s ((consColEquiv H B' hH).symm (some r₀, rc'))
        ⟨0, Nat.succ_pos B'.numCols⟩ r =
      (if r = 0 then α else 1) + (rooksInRow rc' r : ℝ) * (s - 1) := by
    intro r₀ r
    have hrc' : (fun c' : Fin B'.numCols ↦
        ((consColEquiv H B' hH).symm (some r₀, rc')) c'.succ) = rc' :=
      funext (consColEquiv_symm_succ H B' hH (some r₀) rc')
    rw [preWeightCellWith_def, rooksRight_cons_col_zero hH, hrc']
  simp_rw [hterm, hp_indep, ← Finset.sum_mul, mul_assoc h, ← Finset.mul_sum]
  rw [sum_qIntReal_mul_prod_lt hq H
    (fun r : Fin H ↦ (if r.val = 0 then α else 1) + (rooksInRow rc' r.val : ℝ) * (s - 1)),
    sum_base_plus_rooksInRow α s hHpos hH rc', mul_assoc]
private lemma realRookNumberWith_cons_aux (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (k : ℕ) :
    realRookNumberWith α (FerrersBoard.cons H B' hH) s h q k =
      q ^ ((H : ℝ) + α - 1 + (k : ℝ) * (s - 1)) * realRookNumberWith α B' s h q k +
        ∑ rc' : ColPlacement B',
          if rc'.numRooks + 1 = k then
            h * qIntReal q ((H : ℝ) + α - 1 + (rc'.numRooks : ℝ) * (s - 1)) *
              preWeightTotalWith α s h q rc'
          else 0 := by
  rw [realRookNumberWith_def, Finset.sum_filter,
    Fintype.sum_equiv (consColEquiv H B' hH) _
      (fun x ↦ if ((consColEquiv H B' hH).symm x).numRooks = k then
        preWeightTotalWith α s h q ((consColEquiv H B' hH).symm x) else 0)
      (fun _ ↦ by rw [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_option, consColEquiv_symm_numRooks]
  simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, zero_add,
    add_comm 1]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [realRookNumberWith_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rc' _ ↦ ?_
    split_ifs with hnum
    · rw [consColEquiv_symm_preWeightTotal_none α s h hq hHpos B' hH rc', hnum]
    · rw [mul_zero]
  · refine Finset.sum_congr rfl fun rc' _ ↦ ?_
    split_ifs with hnum
    · exact sum_consColEquiv_symm_preWeightTotal_some α s h hq hHpos B' hH rc'
    · simp
/-- `cons` recurrence for `realRookNumberWith` at `k = 0` when `0 < H` and `0 < q`. -/
theorem realRookNumberWith_cons_zero (α : ℝ) {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s h : ℝ) {q : ℝ} (hq : 0 < q) :
    realRookNumberWith α (FerrersBoard.cons H B' hH) s h q 0 =
      q ^ ((H : ℝ) + α - 1) * realRookNumberWith α B' s h q 0 := by
  rw [realRookNumberWith_cons_aux α s h hq hHpos B' hH 0]; simp
/-- `cons` recurrence for `realRookNumberWith` at `k + 1` when `0 < H` and `0 < q`. -/
theorem realRookNumberWith_cons_succ (α : ℝ) {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumberWith α (FerrersBoard.cons H B' hH) s h q (k + 1) =
      q ^ ((H : ℝ) + α - 1 + ((k + 1 : ℕ) : ℝ) * (s - 1)) *
          realRookNumberWith α B' s h q (k + 1) +
        h * qIntReal q ((H : ℝ) + α - 1 + (k : ℝ) * (s - 1)) *
          realRookNumberWith α B' s h q k := by
  rw [realRookNumberWith_cons_aux α s h hq hHpos B' hH (k + 1)]
  congr 1
  rw [realRookNumberWith_def, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rc' _ ↦ ?_
  simp only [Nat.add_right_cancel_iff]
  split_ifs with hnum
  · rw [hnum]
  · simp
private lemma realRookNumberWith_cons_height_zero (α : ℝ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ 0) (s h q : ℝ) (k : ℕ) :
    realRookNumberWith α (FerrersBoard.cons 0 B' hH) s h q k =
      realRookNumberWith α B' s h q k := by
  rw [realRookNumberWith_def, realRookNumberWith_def, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_equiv (consColEquiv 0 B' hH) _
      (fun x ↦ if ((consColEquiv 0 B' hH).symm x).numRooks = k then
        preWeightTotalWith α s h q ((consColEquiv 0 B' hH).symm x) else 0)
      (fun _ ↦ by rw [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type_right]
  simp only [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    consColEquiv_symm_numRooks, Option.isSome_none, Bool.false_eq_true, reduceIte, zero_add]
  refine Finset.sum_congr rfl fun rc' _ ↦ ?_
  split_ifs with hnum
  · set rc := (consColEquiv 0 B' hH).symm (none, rc')
    have hnum_eq := FerrersBoard.cons_numCols 0 B' hH
    rw [preWeightTotalWith_def, preWeightTotalWith_def, ← prod_fin_congr_real hnum_eq.symm
      (fun c : Fin (B'.numCols + 1) ↦ preWeightColWith α s h q rc (c.cast hnum_eq.symm)) _
      (fun _ ↦ rfl), Fin.prod_univ_succ]
    have hcol0 :
        preWeightColWith α s h q rc ((0 : Fin (B'.numCols + 1)).cast hnum_eq.symm) = 1 := by
      change preWeightColWith α s h q rc ⟨0, Nat.succ_pos B'.numCols⟩ = 1
      rw [preWeightColWith_none α s h q rc (consColEquiv_symm_zero 0 B' hH none rc')]
      exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 r
    have hprod : (∏ c : Fin B'.numCols, preWeightColWith α s h q rc (c.succ.cast hnum_eq.symm)) =
        ∏ c : Fin B'.numCols, preWeightColWith α s h q rc' c :=
      Finset.prod_congr rfl fun c _ ↦ consColEquiv_symm_preWeightCol_succ α s h q 0 B' hH none rc' c
    rw [hcol0, one_mul, hprod]
  · rfl
/-- `cons` recurrence for `realRookNumber` at `k = 0` when `0 < q`. -/
theorem realRookNumber_cons_zero (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s h : ℝ) {q : ℝ} (hq : 0 < q) :
    realRookNumber (FerrersBoard.cons H B' hH) s h q 0 =
      q ^ (H : ℝ) * realRookNumber B' s h q 0 := by
  cases H with
  | zero =>
    rw [realRookNumber_def, realRookNumberWith_cons_height_zero, Nat.cast_zero, Real.rpow_zero,
      one_mul, realRookNumber_def]
  | succ H₀ =>
    rw [realRookNumber_def, realRookNumberWith_cons_zero 1 (Nat.succ_pos H₀) B' hH s h hq,
      add_sub_cancel_right, realRookNumber_def]
/-- `cons` recurrence for `realRookNumber` at `k + 1` when `0 < q`. -/
theorem realRookNumber_cons_succ (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumber (FerrersBoard.cons H B' hH) s h q (k + 1) =
      q ^ ((H : ℝ) + ((k + 1 : ℕ) : ℝ) * (s - 1)) * realRookNumber B' s h q (k + 1) +
        h * qIntReal q ((H : ℝ) + (k : ℝ) * (s - 1)) * realRookNumber B' s h q k := by
  cases H with
  | zero =>
    have hpos : (Finset.univ.filter fun c : Fin B'.numCols ↦ 0 < B'.colHeight c).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ by
        have := hH c; omega)
    have h0 : realRookNumber B' s h q (k + 1) = 0 :=
      realRookNumber_eq_zero_of_posRows_lt B' s h q (k + 1) (by omega)
    rw [realRookNumber_def, realRookNumberWith_cons_height_zero, ← realRookNumber_def, h0,
      mul_zero, zero_add]
    cases k with
    | zero => simp
    | succ k' =>
      have h0' : realRookNumber B' s h q (k' + 1) = 0 :=
        realRookNumber_eq_zero_of_posRows_lt B' s h q (k' + 1) (by omega)
      rw [h0', mul_zero]
  | succ H₀ =>
    rw [realRookNumber_def, realRookNumberWith_cons_succ 1 (Nat.succ_pos H₀) B' hH s h hq k,
      add_sub_cancel_right, realRookNumber_def, realRookNumber_def]
end ConsRecurrences
section RealGenQStirlingSecond
/-- Real-parameter generalized $q$-Stirling number of the second kind `S_{s,h,q}[n, k]` defined
via the pre-weight rook model on `J_n = boardOfWord (wordVU n)`. -/
noncomputable def realGenQStirlingSecond (s h q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then realRookNumber (boardOfWord (wordVU n)) s h q (n - k) else 0
/-- Explicit unfolding of `realGenQStirlingSecond`. -/
lemma realGenQStirlingSecond_def (s h q : ℝ) (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      if k ≤ n then realRookNumber (boardOfWord (wordVU n)) s h q (n - k) else 0 := by rfl
/-- Vanishing `S_{s,h,q}[n, k] = 0` when `n < k`. -/
@[simp, grind =] lemma realGenQStirlingSecond_of_lt (s h q : ℝ) {n k : ℕ} (hk : n < k) :
    realGenQStirlingSecond s h q n k = 0 := by
  rw [realGenQStirlingSecond_def, ite_eq_right_iff.mpr fun hle ↦ absurd hk (Nat.not_lt_of_ge hle)]
private lemma realRookNumber_nil_zero (s h q : ℝ) :
    realRookNumber (boardOfWord []) s h q 0 = 1 := by
  let u : Unique (ColPlacement (boardOfWord [])) :=
    { default := fun c ↦ Fin.elim0 c
      uniq := fun rc ↦ funext fun c ↦ Fin.elim0 c }
  rw [realRookNumber_def, realRookNumberWith_def, Finset.filter_true_of_mem (fun _ _ ↦ by
    simp [ColPlacement.numRooks_def, boardOfWord_numCols]),
    Fintype.sum_eq_single u.default fun rc hne ↦ absurd (u.uniq rc) hne]
  simp [preWeightTotalWith_def, boardOfWord_numCols]
/-- Origin evaluation `S_{s,h,q}[0, 0] = 1`. -/
@[simp, grind =] lemma realGenQStirlingSecond_zero_zero (s h q : ℝ) :
    realGenQStirlingSecond s h q 0 0 = 1 := by
  rw [realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    Nat.sub_zero, wordVU_zero, realRookNumber_nil_zero]
/-- Top-row vanishing `S_{s,h,q}[0, k + 1] = 0`. -/
lemma realGenQStirlingSecond_zero_succ (s h q : ℝ) (k : ℕ) :
    realGenQStirlingSecond s h q 0 (k + 1) = 0 :=
  realGenQStirlingSecond_of_lt s h q (Nat.succ_pos k)
/-- Left-column vanishing `S_{s,h,q}[n + 1, 0] = 0`. -/
@[simp, grind =] lemma realGenQStirlingSecond_succ_zero (s h q : ℝ) (n : ℕ) :
    realGenQStirlingSecond s h q (n + 1) 0 = 0 := by
  rw [realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le _) h,
    Nat.sub_zero, boardOfWord_VU_pow]
  refine realRookNumber_eq_zero_of_posRows_lt (staircaseBoard (n + 1)) s h q (n + 1) ?_
  have hcard : (Finset.univ.filter fun c : Fin (staircaseBoard (n + 1)).numCols ↦
      0 < (staircaseBoard (n + 1)).colHeight c).card < n + 1 := by
    refine lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩) ?_
    · have hmem := (Finset.mem_filter.mp (hsub (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩))).2
      change 0 < (n + 1) - 1 - n at hmem
      omega
    · rw [Finset.card_univ, Fintype.card_fin]; rfl
  exact hcard
/-- Triangular recurrence for the real-parameter generalized $q$-Stirling numbers when `0 < q`. -/
theorem realGenQStirlingSecond_succ_succ (s h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingSecond s h q (n + 1) (k + 1) =
      q ^ ((s * n : ℝ) - (s - 1) * k) * realGenQStirlingSecond s h q n k +
        h * qIntReal q ((s * n : ℝ) - (s - 1) * (k + 1)) *
          realGenQStirlingSecond s h q n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [realGenQStirlingSecond_of_lt s h q (Nat.succ_lt_succ hlt),
      realGenQStirlingSecond_of_lt s h q hlt,
      realGenQStirlingSecond_of_lt s h q (Nat.lt_succ_of_lt hlt), mul_zero, mul_zero, add_zero]
  · rw [realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self,
      realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self,
      realGenQStirlingSecond_of_lt s h q (Nat.lt_succ_self n), mul_zero, add_zero]
    have hword : wordVU (n + 1) = .V :: .U :: wordVU n := rfl
    rw [hword, boardOfWord_V_cons, boardOfWord_U_cons,
      realRookNumber_cons_zero _ _ (boardOfWord_colHeight_le (wordVU n)) s h hq, wordVU_count_V]
    congr 2; ring
  · have hkn : k ≤ n := le_of_lt hgt
    have hk1n : k + 1 ≤ n := Nat.succ_le_of_lt hgt
    have hword : wordVU (n + 1) = .V :: .U :: wordVU n := rfl
    rw [realGenQStirlingSecond_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_succ hkn) h, Nat.succ_sub_succ,
      realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun h ↦ absurd hkn h,
      realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun h ↦ absurd hk1n h,
      hword, boardOfWord_V_cons, boardOfWord_U_cons]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, realRookNumber_cons_succ _ _ (boardOfWord_colHeight_le (wordVU n)) s h hq,
      wordVU_count_V, ← hsub]
    have hcast1 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    have hcast2 : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := by
      rw [Nat.cast_sub hk1n]; push_cast; ring
    rw [hcast1, hcast2]
    congr 1
    · congr 2; ring
    · congr 3; ring
end RealGenQStirlingSecond
section AgreementWithRowCreation
private lemma rookNumber_nil_zero_real (s : ℕ) (h q : ℝ) :
    rookNumber (boardOfWord []) s h q 0 = 1 := by
  have hev := word_eval_eq_sum_rookNumber (isQBosonPair_qBosonAlgebra ℝ s h q) []
  simp only [WordStep.eval_nil, List.count_nil, Nat.zero_add, Finset.range_one,
    Finset.sum_singleton, zero_mul, Nat.sub_self, pow_zero, mul_one] at hev
  have hnf : (∑ k ∈ Finset.range (0 + 1),
      (fun _ ↦ rookNumber (boardOfWord []) s h q 0 - 1) k •
        (qBosonV ℝ s h q ^ (0 : ℕ) * qBosonU ℝ s h q ^ k)) = 0 := by
    rw [Finset.sum_range_one, pow_zero, pow_zero, one_mul, sub_smul, one_smul, ← hev, sub_self]
  have hz := (normalForm_eq_zero_iff (R := ℝ) (s := s) (h := h) (q := q)
    (N := 0) (f := fun _ ↦ 0)).mp hnf 0 le_rfl
  exact sub_eq_zero.mp hz
private lemma ferrersBoard_eq_cons {B : FerrersBoard} {n : ℕ} (hn : B.numCols = n + 1) :
    ∃ (H : ℕ) (B' : FerrersBoard) (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H),
      B = FerrersBoard.cons H B' hH := by
  let h0 : 0 < B.numCols := by omega
  let H := B.colHeight ⟨0, h0⟩
  let B' : FerrersBoard :=
    { numCols := n
      colHeight := fun c ↦ B.colHeight ⟨c.val + 1, by omega⟩
      colHeight_anti := fun a b hab ↦
        B.colHeight_anti (Fin.mk_le_mk.mpr (Nat.add_le_add_right hab 1)) }
  have hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H := fun c ↦
    B.colHeight_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine ⟨H, B', hH, FerrersBoard.ext_of_eq (by simp [hn, B']) fun c ↦ ?_⟩
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (n + 1), c = c₀.cast hn.symm := ⟨c.cast hn, by ext; rfl⟩
  induction c₀ using Fin.cases with
  | zero => rfl
  | succ c' => rfl
/-- Agreement between the pre-weight rook number and the row-creation rook number for all
Ferrers boards `B` and all `s : ℕ` (including `s = 0`) when `0 < q`. -/
theorem realRookNumber_natCast_eq_rookNumber (B : FerrersBoard) (s : ℕ) (h q : ℝ)
    (hq : 0 < q) (k : ℕ) :
    realRookNumber B (s : ℝ) h q k = rookNumber B s h q k := by
  suffices key : ∀ n : ℕ, ∀ B : FerrersBoard, B.numCols = n → ∀ k : ℕ,
      realRookNumber B (s : ℝ) h q k = rookNumber B s h q k from
    key B.numCols B rfl k
  intro n
  induction n with
  | zero =>
    intro B hB k
    obtain rfl : B = boardOfWord [] :=
      FerrersBoard.ext_of_eq (by rw [hB, boardOfWord_numCols]; rfl) fun c ↦
        Fin.elim0 (c.cast hB)
    cases k with
    | zero => rw [realRookNumber_nil_zero, rookNumber_nil_zero_real]
    | succ k' =>
      rw [realRookNumber_eq_zero_of_numCols_lt _ _ _ _ (by rw [boardOfWord_numCols]; simp),
        rookNumber_eq_zero_of_numCols_lt _ _ _ _ (by rw [boardOfWord_numCols]; simp)]
  | succ n ih =>
    intro B hB k
    obtain ⟨H, B', hH, rfl⟩ := ferrersBoard_eq_cons hB
    have hB' : B'.numCols = n := by
      have := FerrersBoard.cons_numCols H B' hH
      omega
    cases k with
    | zero =>
      rw [realRookNumber_cons_zero H B' hH (s : ℝ) h hq,
        rookNumber_cons_zero H B' hH s h q, ih B' hB' 0, Real.rpow_natCast]
    | succ k' =>
      rw [realRookNumber_cons_succ H B' hH (s : ℝ) h hq k',
        rookNumber_cons_succ H B' hH s h q k', ih B' hB' (k' + 1), ih B' hB' k']
      cases s with
      | zero =>
        rw [Nat.cast_zero]
        congr 1
        · rcases le_or_gt (k' + 1) H with hle | hlt
          · have hexp : ((H : ℝ) + ((k' + 1 : ℕ) : ℝ) * ((0 : ℝ) - 1)) =
                ((H + (k' + 1) * 0 - (k' + 1) : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : k' + 1 ≤ H + (k' + 1) * 0)]; push_cast; ring
            rw [hexp, Real.rpow_natCast]
          · rw [rookNumber_zero_eq_zero_of_lt hH h q hlt, mul_zero, mul_zero]
        · rcases le_or_gt k' H with hle | hlt
          · have hexp : ((H : ℝ) + (k' : ℝ) * ((0 : ℝ) - 1)) =
                ((H + k' * 0 - k' : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : k' ≤ H + k' * 0)]; push_cast; ring
            rw [hexp, qIntReal_natCast]
          · rw [rookNumber_zero_eq_zero_of_lt hH h q hlt, mul_zero, mul_zero]
      | succ s' =>
        have hle1 : k' + 1 ≤ H + (k' + 1) * (s' + 1) :=
          Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s')) (Nat.le_add_left _ _)
        have hle2 : k' ≤ H + k' * (s' + 1) :=
          Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s')) (Nat.le_add_left _ _)
        have hexp1 : ((H : ℝ) + ((k' + 1 : ℕ) : ℝ) * (((s' + 1 : ℕ) : ℝ) - 1)) =
            ((H + (k' + 1) * (s' + 1) - (k' + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle1]; push_cast; ring
        have hexp2 : ((H : ℝ) + (k' : ℝ) * (((s' + 1 : ℕ) : ℝ) - 1)) =
            ((H + k' * (s' + 1) - k' : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle2]; push_cast; ring
        rw [hexp1, Real.rpow_natCast, hexp2, qIntReal_natCast]

end AgreementWithRowCreation

section ModifiedPreWeightRule

/-- Number of columns strictly to the right of column `c` that contain a rook in `rc`. -/
def colsRooksRight {B : FerrersBoard} (rc : ColPlacement B) (c : Fin B.numCols) : ℕ :=
  (Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (rc c').isSome).card
/-- Explicit unfolding of `colsRooksRight`. -/
lemma colsRooksRight_def {B : FerrersBoard} (rc : ColPlacement B) (c : Fin B.numCols) :
    colsRooksRight rc c =
      (Finset.univ.filter fun c' : Fin B.numCols ↦ c < c' ∧ (rc c').isSome).card := by rfl
/-- Modified pre-weight of cell `(c, r)` in `rc` with bottom-cell default `α` and parameter
`s : ℝ`: `α` when `r = 0`, `s` when `1 ≤ r ≤ colsRooksRight rc c`, and `1` otherwise. -/
def modPreWeightCellWith (α s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) : ℝ :=
  if r = 0 then α else if r ≤ colsRooksRight rc c then s else 1
/-- Explicit unfolding of `modPreWeightCellWith`. -/
lemma modPreWeightCellWith_def (α s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) :
    modPreWeightCellWith α s rc c r =
      if r = 0 then α else if r ≤ colsRooksRight rc c then s else 1 := by rfl
/-- Modified pre-weight of a bottom cell `(c, 0)`. -/
@[simp, grind =] lemma modPreWeightCellWith_zero (α s : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) (c : Fin B.numCols) :
    modPreWeightCellWith α s rc c 0 = α := by
  simp [modPreWeightCellWith_def]
/-- Modified pre-weight of a non-bottom cell `(c, r + 1)`. -/
@[simp, grind =] lemma modPreWeightCellWith_succ (α s : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) (c : Fin B.numCols) (r : ℕ) :
    modPreWeightCellWith α s rc c (r + 1) =
      if r + 1 ≤ colsRooksRight rc c then s else 1 := by
  simp [modPreWeightCellWith_def]
/-- Modified pre-weight of cell `(c, r)` under the standard default pre-weight `1`. -/
def modPreWeightCell (s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) : ℝ :=
  modPreWeightCellWith 1 s rc c r
/-- Explicit unfolding of `modPreWeightCell`. -/
lemma modPreWeightCell_def (s : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) (r : ℕ) :
    modPreWeightCell s rc c r = if r = 0 then 1 else if r ≤ colsRooksRight rc c then s else 1 := by
  rfl
/-- Specialization `modPreWeightCellWith 1 s = modPreWeightCell s`. -/
@[simp, grind =] lemma modPreWeightCellWith_one (s : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) (c : Fin B.numCols) (r : ℕ) :
    modPreWeightCellWith 1 s rc c r = modPreWeightCell s rc c r := by rfl
/-- Weight of column `c` under the modified pre-weight rule with bottom-cell default `α`. -/
noncomputable def modPreWeightColWith (α s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) : ℝ :=
  match rc c with
  | none => ∏ r : Fin (B.colHeight c), q ^ modPreWeightCellWith α s rc c r.val
  | some r₀ =>
    h * qIntReal q (modPreWeightCellWith α s rc c r₀.val) *
      ∏ r : Fin (B.colHeight c),
        if r < r₀ then q ^ modPreWeightCellWith α s rc c r.val else 1
/-- Explicit unfolding of `modPreWeightColWith`. -/
lemma modPreWeightColWith_def (α s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) :
    modPreWeightColWith α s h q rc c =
      match rc c with
      | none => ∏ r : Fin (B.colHeight c), q ^ modPreWeightCellWith α s rc c r.val
      | some r₀ =>
        h * qIntReal q (modPreWeightCellWith α s rc c r₀.val) *
          ∏ r : Fin (B.colHeight c),
            if r < r₀ then q ^ modPreWeightCellWith α s rc c r.val else 1 := by rfl
/-- Column weight under `modPreWeightColWith` when column `c` is empty. -/
lemma modPreWeightColWith_none (α s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) {c : Fin B.numCols} (hrc : rc c = none) :
    modPreWeightColWith α s h q rc c =
      ∏ r : Fin (B.colHeight c), q ^ modPreWeightCellWith α s rc c r.val := by
  rw [modPreWeightColWith_def, hrc]
/-- Column weight under `modPreWeightColWith` when column `c` has a rook in row `r₀`. -/
lemma modPreWeightColWith_some (α s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) {c : Fin B.numCols} {r₀ : Fin (B.colHeight c)}
    (hrc : rc c = some r₀) :
    modPreWeightColWith α s h q rc c =
      h * qIntReal q (modPreWeightCellWith α s rc c r₀.val) *
        ∏ r : Fin (B.colHeight c),
          if r < r₀ then q ^ modPreWeightCellWith α s rc c r.val else 1 := by
  rw [modPreWeightColWith_def, hrc]
/-- Total weight of `rc` under the modified pre-weight rule with bottom-cell default `α`. -/
noncomputable def modPreWeightTotalWith (α s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) : ℝ :=
  ∏ c : Fin B.numCols, modPreWeightColWith α s h q rc c
/-- Explicit unfolding of `modPreWeightTotalWith`. -/
lemma modPreWeightTotalWith_def (α s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B) :
    modPreWeightTotalWith α s h q rc =
      ∏ c : Fin B.numCols, modPreWeightColWith α s h q rc c := by rfl
/-- Real-parameter rook number on `B` under the modified pre-weight rule with bottom-cell
default `α`. -/
noncomputable def modRealRookNumberWith (α : ℝ) (B : FerrersBoard) (s h q : ℝ) (k : ℕ) : ℝ :=
  ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rc.numRooks = k),
    modPreWeightTotalWith α s h q rc
/-- Explicit unfolding of `modRealRookNumberWith`. -/
lemma modRealRookNumberWith_def (α : ℝ) (B : FerrersBoard) (s h q : ℝ) (k : ℕ) :
    modRealRookNumberWith α B s h q k =
      ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rc.numRooks = k),
        modPreWeightTotalWith α s h q rc := by rfl
/-- Column weight under the standard modified pre-weight rule (`α = 1`). -/
noncomputable def modPreWeightCol (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) : ℝ :=
  modPreWeightColWith 1 s h q rc c
/-- Explicit unfolding of `modPreWeightCol`. -/
lemma modPreWeightCol_def (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B)
    (c : Fin B.numCols) :
    modPreWeightCol s h q rc c = modPreWeightColWith 1 s h q rc c := by rfl
/-- Specialization `modPreWeightColWith 1 = modPreWeightCol`. -/
@[simp, grind =] lemma modPreWeightColWith_one (s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) (c : Fin B.numCols) :
    modPreWeightColWith 1 s h q rc c = modPreWeightCol s h q rc c := by rfl
/-- Total weight of `rc` under the standard modified pre-weight rule (`α = 1`). -/
noncomputable def modPreWeightTotal (s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) : ℝ :=
  modPreWeightTotalWith 1 s h q rc
/-- Explicit unfolding of `modPreWeightTotal`. -/
lemma modPreWeightTotal_def (s h q : ℝ) {B : FerrersBoard} (rc : ColPlacement B) :
    modPreWeightTotal s h q rc = modPreWeightTotalWith 1 s h q rc := by rfl
/-- Specialization `modPreWeightTotalWith 1 = modPreWeightTotal`. -/
@[simp, grind =] lemma modPreWeightTotalWith_one (s h q : ℝ) {B : FerrersBoard}
    (rc : ColPlacement B) :
    modPreWeightTotalWith 1 s h q rc = modPreWeightTotal s h q rc := by rfl
/-- Real-parameter rook number under the modified pre-weight rule (`α = 1`). -/
noncomputable def modRealRookNumber (B : FerrersBoard) (s h q : ℝ) (k : ℕ) : ℝ :=
  modRealRookNumberWith 1 B s h q k
/-- Explicit unfolding of `modRealRookNumber`. -/
lemma modRealRookNumber_def (B : FerrersBoard) (s h q : ℝ) (k : ℕ) :
    modRealRookNumber B s h q k = modRealRookNumberWith 1 B s h q k := by rfl
/-- Specialization `modRealRookNumberWith 1 = modRealRookNumber`. -/
@[simp, grind =] lemma modRealRookNumberWith_one (B : FerrersBoard) (s h q : ℝ) (k : ℕ) :
    modRealRookNumberWith 1 B s h q k = modRealRookNumber B s h q k := by rfl
/-- The set of columns occupied by a rook in `rc`. -/
def rookColSet {B : FerrersBoard} (rc : ColPlacement B) : Finset (Fin B.numCols) :=
  Finset.univ.filter fun c : Fin B.numCols ↦ (rc c).isSome
/-- Explicit unfolding of `rookColSet`. -/
lemma rookColSet_def {B : FerrersBoard} (rc : ColPlacement B) :
    rookColSet rc = Finset.univ.filter fun c : Fin B.numCols ↦ (rc c).isSome := by rfl
/-- Cardinality of `rookColSet rc` equals `rc.numRooks`. -/
@[simp, grind =] lemma card_rookColSet {B : FerrersBoard} (rc : ColPlacement B) :
    (rookColSet rc).card = rc.numRooks := by rfl
/-- Number of elements of `S` strictly to the right of column `c`. -/
def colsRightIn {n : ℕ} (S : Finset (Fin n)) (c : Fin n) : ℕ :=
  (S.filter fun c' : Fin n ↦ c < c').card
/-- Explicit unfolding of `colsRightIn`. -/
lemma colsRightIn_def {n : ℕ} (S : Finset (Fin n)) (c : Fin n) :
    colsRightIn S c = (S.filter fun c' : Fin n ↦ c < c').card := by rfl

/-- Capacity condition ensuring the modified pre-weight rule distributes all `colsRightIn S c`
increments of `s - 1` strictly above the bottom cell within column `c` whenever every column in
`S` has positive height. -/
def modColCapacityOK (B : FerrersBoard) (S : Finset (Fin B.numCols)) : Prop :=
  (∀ c ∈ S, 0 < B.colHeight c) →
    ∀ c : Fin B.numCols,
      colsRightIn S c < B.colHeight c ∨ (B.colHeight c = 0 ∧ colsRightIn S c = 0)

private lemma sum_modPreWeightCellWith_of_lt (α s : ℝ) {H t : ℕ} (ht : t < H) :
    (∑ r : Fin H, (if r.val = 0 then α else if r.val ≤ t then s else 1)) =
      (H : ℝ) + α - 1 + (t : ℝ) * (s - 1) := by
  obtain ⟨H₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt ht).ne'
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.succ_le_iff]
  have hterm : ∀ r' : Fin H₀,
      (if (r'.val : ℕ) < t then s else (1 : ℝ)) = 1 + (if r'.val < t then s - 1 else 0) := by
    intro r'; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun r' : Fin H₀ ↦ r'.val < t).card = (Finset.range t).card :=
    Finset.card_bij (fun r' _ ↦ r'.val)
      (fun r' hr' ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr').2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hcard, Finset.card_range]; push_cast; ring
private lemma modColEquiv_symm_col_succ (α s h q : ℝ) (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (o : Option (Fin H))
    (rc' : ColPlacement B') (c : Fin B'.numCols) :
    modPreWeightColWith α s h q ((consColEquiv H B' hH).symm (o, rc')) c.succ =
      modPreWeightColWith α s h q rc' c := by
  set rc := (consColEquiv H B' hH).symm (o, rc')
  have hrc : ∀ c', rc c'.succ = rc' c' := consColEquiv_symm_succ H B' hH o rc'
  have hcrr : colsRooksRight rc c.succ = colsRooksRight rc' c := by
    dsimp only [colsRooksRight]; rw [Finset.card_filter, Finset.card_filter]
    change (∑ c' : Fin (B'.numCols + 1), if c.succ < c' ∧ (rc c').isSome then 1 else 0) = _
    rw [Fin.sum_univ_succ]; simp [Fin.succ_lt_succ_iff, hrc]
  have hcell : ∀ r, modPreWeightCellWith α s rc c.succ r = modPreWeightCellWith α s rc' c r := by
    intro r; dsimp only [modPreWeightCellWith]; rw [hcrr]
  cases hc' : rc' c with
  | none =>
    rw [modPreWeightColWith_none α s h q rc ((hrc c).trans hc'),
      modPreWeightColWith_none α s h q rc' hc']
    exact prod_fin_congr_real (FerrersBoard.cons_colHeight_succ H B' hH c) _ _
      fun r ↦ by simp only [Fin.val_cast, hcell]
  | some r₀ =>
    rw [modPreWeightColWith_some α s h q rc ((hrc c).trans hc'),
      modPreWeightColWith_some α s h q rc' hc']
    simp only [hcell]; congr 1
private noncomputable def colSetWeight (α s h q : ℝ) (B : FerrersBoard)
    (S : Finset (Fin B.numCols)) : ℝ :=
  if ∀ c ∈ S, 0 < B.colHeight c then
    ∏ c : Fin B.numCols,
      let P : ℝ := (if B.colHeight c = 0 then 0 else (B.colHeight c : ℝ) + α - 1) +
        (colsRightIn S c : ℝ) * (s - 1)
      if c ∈ S then h * qIntReal q P else q ^ P
  else 0
private lemma colSetWeight_empty_of_zero (α s h q : ℝ) (B : FerrersBoard)
    (hzero : ∀ c : Fin B.numCols, B.colHeight c = 0) :
    colSetWeight α s h q B ∅ = 1 := by
  dsimp only [colSetWeight]
  rw [ite_eq_left_iff.mpr (by simp)]
  exact Finset.prod_eq_one fun c _ ↦ by
    simp only [hzero c, ↓reduceIte, Finset.notMem_empty, colsRightIn_def, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, Real.rpow_zero]
private abbrev colZero (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) : Fin (FerrersBoard.cons H B' hH).numCols :=
  ⟨0, by rw [FerrersBoard.cons_numCols]; exact Nat.succ_pos _⟩
private noncomputable def tailColSet {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) : Finset (Fin B'.numCols) :=
  S.preimage (fun c : Fin B'.numCols ↦ c.succ.cast (FerrersBoard.cons_numCols H B' hH).symm)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
private lemma mem_tailColSet {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) (c : Fin B'.numCols) :
    c ∈ tailColSet hH S ↔ c.succ.cast (FerrersBoard.cons_numCols H B' hH).symm ∈ S := by
  exact Finset.mem_preimage
private lemma cons_rookColSet_iff {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ColPlacement B')
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) :
    rookColSet ((consColEquiv H B' hH).symm (o, rc')) = S ↔
      (o.isSome ↔ colZero H B' hH ∈ S) ∧ rookColSet rc' = tailColSet hH S := by
  set rc := (consColEquiv H B' hH).symm (o, rc')
  have hnum := FerrersBoard.cons_numCols H B' hH
  have hzero : rc (colZero H B' hH) = o := consColEquiv_symm_zero H B' hH o rc'
  have hsucc : ∀ c : Fin B'.numCols, rc (c.succ.cast hnum.symm) = rc' c :=
    consColEquiv_symm_succ H B' hH o rc'
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [rookColSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hzero]; rfl
    · ext c
      rw [mem_tailColSet, rookColSet_def, Finset.mem_filter, rookColSet_def, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hsucc]; rfl
  · rintro ⟨h0, htail⟩
    ext c
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (B'.numCols + 1), c = c₀.cast hnum.symm :=
      ⟨c.cast hnum, by ext; rfl⟩
    induction c₀ using Fin.cases with
    | zero =>
      have hz : (0 : Fin (B'.numCols + 1)).cast hnum.symm = colZero H B' hH := rfl
      rw [hz, rookColSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hzero]
      exact h0
    | succ c' =>
      rw [rookColSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hsucc]
      have hm := (Finset.ext_iff.mp htail c').trans (mem_tailColSet hH S c')
      simp only [rookColSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
private lemma colsRooksRight_cons_zero {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (o : Option (Fin H)) (rc' : ColPlacement B') :
    colsRooksRight ((consColEquiv H B' hH).symm (o, rc')) (colZero H B' hH) = rc'.numRooks := by
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [colsRooksRight_def, ColPlacement.numRooks_def]; symm
  refine Finset.card_bij (fun (c' : Fin B'.numCols) _ ↦ c'.succ.cast hnum.symm)
    (fun c' hc' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos c'.val, by
      have hs : c'.succ.cast hnum.symm = c'.succ := rfl
      rw [hs, consColEquiv_symm_succ]; exact (Finset.mem_filter.mp hc').2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun c hc ↦ ?_)
  obtain ⟨hpos, hsome⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (B'.numCols + 1), c = c₀.cast hnum.symm :=
    ⟨c.cast hnum, by ext; rfl⟩
  induction c₀ using Fin.cases with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ c' =>
    have hs : c'.succ.cast hnum.symm = c'.succ := rfl
    rw [hs, consColEquiv_symm_succ] at hsome
    exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩, rfl⟩
private lemma colsRightIn_cons_zero {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) :
    colsRightIn S (colZero H B' hH) = (tailColSet hH S).card := by
  have hnum := FerrersBoard.cons_numCols H B' hH
  rw [colsRightIn_def]; symm
  refine Finset.card_bij (fun (c' : Fin B'.numCols) _ ↦ c'.succ.cast hnum.symm)
    (fun c' hc' ↦ Finset.mem_filter.mpr ⟨(mem_tailColSet hH S c').mp hc', Nat.succ_pos c'.val⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun c hc ↦ ?_)
  obtain ⟨hcS, hpos⟩ := Finset.mem_filter.mp hc
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (B'.numCols + 1), c = c₀.cast hnum.symm :=
    ⟨c.cast hnum, by ext; rfl⟩
  induction c₀ using Fin.cases with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ c' => exact ⟨c', (mem_tailColSet hH S c').mpr hcS, rfl⟩
private lemma colsRightIn_cons_succ {H : ℕ} {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) (c : Fin B'.numCols) :
    colsRightIn S c.succ = colsRightIn (tailColSet hH S) c := by
  have hnum := FerrersBoard.cons_numCols H B' hH
  change (S.filter fun c' ↦ c.succ < c').card = ((tailColSet hH S).filter fun c' ↦ c < c').card
  symm
  refine Finset.card_bij (fun (c' : Fin B'.numCols) _ ↦ c'.succ.cast hnum.symm)
    (fun c' hc' ↦ Finset.mem_filter.mpr ⟨(mem_tailColSet hH S c').mp (Finset.mem_filter.mp hc').1,
      Nat.succ_lt_succ (Finset.mem_filter.mp hc').2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun c₁ hc₁ ↦ ?_)
  obtain ⟨hcS, hlt⟩ := Finset.mem_filter.mp hc₁
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (B'.numCols + 1), c₁ = c₀.cast hnum.symm :=
    ⟨c₁.cast hnum, by ext; rfl⟩
  induction c₀ using Fin.cases with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ c' =>
    exact ⟨c', Finset.mem_filter.mpr ⟨(mem_tailColSet hH S c').mpr hcS, Nat.lt_of_succ_lt_succ hlt⟩,
      rfl⟩
private lemma pos_colHeight_cons_iff {H : ℕ} (hHpos : 0 < H) {B' : FerrersBoard}
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) :
    (∀ c ∈ S, 0 < (FerrersBoard.cons H B' hH).colHeight c) ↔
      (∀ c' ∈ tailColSet hH S, 0 < B'.colHeight c') := by
  constructor
  · intro hall c' hc'
    have hm := hall _ ((mem_tailColSet hH S c').mp hc')
    have hs : c'.succ.cast (FerrersBoard.cons_numCols H B' hH).symm = c'.succ := rfl
    rw [hs, FerrersBoard.cons_colHeight_succ] at hm; exact hm
  · intro hall c hc
    have hnum := FerrersBoard.cons_numCols H B' hH
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (B'.numCols + 1), c = c₀.cast hnum.symm :=
      ⟨c.cast hnum, by ext; rfl⟩
    induction c₀ using Fin.cases with
    | zero => exact hHpos
    | succ c' =>
      have hs : c'.succ.cast hnum.symm = c'.succ := rfl
      rw [hs]; exact hall c' ((mem_tailColSet hH S c').mpr hc)
private lemma colSetWeight_cons (α s h q : ℝ) {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)) :
    colSetWeight α s h q (FerrersBoard.cons H B' hH) S =
      (let P0 : ℝ := (H : ℝ) + α - 1 + (colsRightIn S (colZero H B' hH) : ℝ) * (s - 1)
       if colZero H B' hH ∈ S then h * qIntReal q P0 else q ^ P0) *
      colSetWeight α s h q B' (tailColSet hH S) := by
  have hiff := pos_colHeight_cons_iff hHpos hH S
  dsimp only [colSetWeight]
  by_cases h1 : ∀ c ∈ S, 0 < (FerrersBoard.cons H B' hH).colHeight c
  · have h2 := hiff.mp h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    have hnum := FerrersBoard.cons_numCols H B' hH
    rw [← prod_fin_congr_real hnum.symm (fun c : Fin (B'.numCols + 1) ↦
      let P : ℝ := (if (FerrersBoard.cons H B' hH).colHeight (c.cast hnum.symm) = 0 then 0
        else ((FerrersBoard.cons H B' hH).colHeight (c.cast hnum.symm) : ℝ) + α - 1) +
        (colsRightIn S (c.cast hnum.symm) : ℝ) * (s - 1)
      if c.cast hnum.symm ∈ S then h * qIntReal q P else q ^ P) _ (fun _ ↦ rfl),
      Fin.prod_univ_succ]
    congr 1
    · have hz : (0 : Fin (B'.numCols + 1)).cast hnum.symm = colZero H B' hH := rfl
      have hht0 : (FerrersBoard.cons H B' hH).colHeight (colZero H B' hH) = H := rfl
      rw [hz, hht0]; simp only [hHpos.ne', ↓reduceIte]
    · refine Finset.prod_congr rfl fun c' _ ↦ ?_
      simp_rw [mem_tailColSet]
      have hs : c'.succ.cast hnum.symm = c'.succ := rfl
      simp only [hs, FerrersBoard.cons_colHeight_succ, colsRightIn_cons_succ]
  · have h2 : ¬ ∀ c' ∈ tailColSet hH S, 0 < B'.colHeight c' := fun h ↦ h1 (hiff.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      mul_zero]
private lemma sum_prod_filter_rookColSet_eq (α s h q : ℝ)
    (w : ∀ {B : FerrersBoard}, ColPlacement B → Fin B.numCols → ℝ)
    (P : ∀ B : FerrersBoard, Finset (Fin B.numCols) → Prop)
    (hP_cons : ∀ {H : ℕ} {B' : FerrersBoard} (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
      (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)),
      P (FerrersBoard.cons H B' hH) S → P B' (tailColSet hH S))
    (hw_succ : ∀ (H : ℕ) (B' : FerrersBoard) (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
      (o : Option (Fin H)) (rc' : ColPlacement B') (c : Fin B'.numCols),
      w ((consColEquiv H B' hH).symm (o, rc')) c.succ = w rc' c)
    (hw_zero : ∀ (B' : FerrersBoard) (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ 0)
      (rc' : ColPlacement B'),
      w ((consColEquiv 0 B' hH).symm (none, rc')) (colZero 0 B' hH) = 1)
    (hw_none : ∀ {H : ℕ}, 0 < H → ∀ (B' : FerrersBoard)
      (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
      (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)),
      P (FerrersBoard.cons H B' hH) S →
      ∀ rc' : ColPlacement B', rookColSet rc' = tailColSet hH S →
        w ((consColEquiv H B' hH).symm (none, rc')) (colZero H B' hH) =
          q ^ ((H : ℝ) + α - 1 + (colsRightIn S (colZero H B' hH) : ℝ) * (s - 1)))
    (hw_some : ∀ {H : ℕ}, 0 < H → ∀ (B' : FerrersBoard)
      (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
      (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols)),
      P (FerrersBoard.cons H B' hH) S →
      ∀ rc' : ColPlacement B', rookColSet rc' = tailColSet hH S →
        (∑ r₀ : Fin H, w ((consColEquiv H B' hH).symm (some r₀, rc')) (colZero H B' hH)) =
          h * qIntReal q ((H : ℝ) + α - 1 + (colsRightIn S (colZero H B' hH) : ℝ) * (s - 1)))
    (B : FerrersBoard) (S : Finset (Fin B.numCols)) (hPS : P B S) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rookColSet rc = S),
      ∏ c : Fin B.numCols, w rc c) = colSetWeight α s h q B S := by
  classical
  suffices key : ∀ n : ℕ, ∀ B : FerrersBoard, B.numCols = n →
      ∀ S : Finset (Fin B.numCols), P B S →
        (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rookColSet rc = S),
          ∏ c : Fin B.numCols, w rc c) = colSetWeight α s h q B S from
    key B.numCols B rfl S hPS
  intro n
  induction n with
  | zero =>
    intro B hB S _
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun c _ ↦ Fin.elim0 (c.cast hB)
    subst hS
    let u : Unique (ColPlacement B) :=
      { default := fun c ↦ Fin.elim0 (c.cast hB)
        uniq := fun rc ↦ funext fun c ↦ Fin.elim0 (c.cast hB) }
    have hempty : (Finset.univ : Finset (Fin B.numCols)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun c ↦ Fin.elim0 (c.cast hB)⟩
    rw [Finset.filter_true_of_mem (fun rc _ ↦ Finset.eq_empty_of_forall_notMem fun c _ ↦
      Fin.elim0 (c.cast hB)), Fintype.sum_eq_single u.default fun rc hne ↦ absurd (u.uniq rc) hne]
    simp [colSetWeight, hempty]
  | succ n ih =>
    intro B hB S hPS
    obtain ⟨H, B', hH, rfl⟩ := ferrersBoard_eq_cons hB
    have hB' : B'.numCols = n := by have := FerrersBoard.cons_numCols H B' hH; omega
    have hPS' : P B' (tailColSet hH S) := hP_cons hH S hPS
    cases H with
    | zero =>
      have hpos : ∀ c : Fin (FerrersBoard.cons 0 B' hH).numCols,
          (FerrersBoard.cons 0 B' hH).colHeight c = 0 := by
        intro c
        have hnum := FerrersBoard.cons_numCols 0 B' hH
        obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (B'.numCols + 1), c = c₀.cast hnum.symm :=
          ⟨c.cast hnum, by ext; rfl⟩
        induction c₀ using Fin.cases with
        | zero => rfl
        | succ c' => exact Nat.eq_zero_of_le_zero (hH c')
      by_cases hSne : S = ∅
      · subst hSne
        rw [Finset.sum_filter, Fintype.sum_equiv (consColEquiv 0 B' hH) _
          (fun x ↦ if rookColSet ((consColEquiv 0 B' hH).symm x) = ∅ then
            ∏ c : Fin (FerrersBoard.cons 0 B' hH).numCols,
              w ((consColEquiv 0 B' hH).symm x) c else 0)
          (fun _ ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
        simp only [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          cons_rookColSet_iff, Option.isSome_none, Finset.notMem_empty, Bool.false_eq_true,
          true_and]
        have hempty' :
            tailColSet hH (∅ : Finset (Fin (FerrersBoard.cons 0 B' hH).numCols)) = ∅ :=
          Finset.preimage_empty
        have hPS0 : P B' ∅ := hempty' ▸ hPS'
        have hcs : colSetWeight α s h q B' ∅ = 1 :=
          colSetWeight_empty_of_zero α s h q B' fun c ↦ Nat.eq_zero_of_le_zero (hH c)
        have hcs0 : colSetWeight α s h q (FerrersBoard.cons 0 B' hH) ∅ = 1 :=
          colSetWeight_empty_of_zero α s h q (FerrersBoard.cons 0 B' hH) hpos
        have hnum := FerrersBoard.cons_numCols 0 B' hH
        have hprod0 : ∀ a : ColPlacement B',
            (∏ c : Fin (FerrersBoard.cons 0 B' hH).numCols,
              w ((consColEquiv 0 B' hH).symm (none, a)) c) = ∏ c : Fin B'.numCols, w a c := by
          intro a
          rw [← prod_fin_congr_real hnum.symm
            (fun c : Fin (B'.numCols + 1) ↦
              w ((consColEquiv 0 B' hH).symm (none, a)) (c.cast hnum.symm)) _
            (fun _ ↦ rfl), Fin.prod_univ_succ]
          have hz : (0 : Fin (B'.numCols + 1)).cast hnum.symm = colZero 0 B' hH := rfl
          rw [hz, hw_zero B' hH a, one_mul]
          exact Finset.prod_congr rfl fun c _ ↦ hw_succ 0 B' hH none a c
        simp_rw [hempty', hprod0]
        rw [hcs0, ← hcs, ← Finset.sum_filter]
        exact ih B' hB' ∅ hPS0
      · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        have hfalse : ¬ (∀ c ∈ S, 0 < (FerrersBoard.cons 0 B' hH).colHeight c) := by
          intro hall; have := hall c₀ hc₀; rw [hpos c₀] at this; omega
        rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty, colSetWeight,
          ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
        intro rc _ hrc; subst hrc
        exact absurd ((Finset.mem_filter.mp hc₀).2) (by
          have hht := hpos c₀
          cases hrc0 : rc c₀ with
          | none => simp
          | some r => exact Fin.elim0 (Fin.cast hht r))
    | succ H₀ =>
      have hHpos : 0 < H₀ + 1 := Nat.succ_pos H₀
      have hnum := FerrersBoard.cons_numCols (H₀ + 1) B' hH
      have hsplit : ∀ (o : Option (Fin (H₀ + 1))) (rc' : ColPlacement B'),
          (∏ c : Fin (FerrersBoard.cons (H₀ + 1) B' hH).numCols,
            w ((consColEquiv (H₀ + 1) B' hH).symm (o, rc')) c) =
          w ((consColEquiv (H₀ + 1) B' hH).symm (o, rc')) (colZero (H₀ + 1) B' hH) *
            ∏ c : Fin B'.numCols, w rc' c := by
        intro o rc'
        rw [← prod_fin_congr_real hnum.symm
          (fun c : Fin (B'.numCols + 1) ↦
            w ((consColEquiv (H₀ + 1) B' hH).symm (o, rc')) (c.cast hnum.symm)) _
          (fun _ ↦ rfl), Fin.prod_univ_succ]
        congr 1
        exact Finset.prod_congr rfl fun c _ ↦ hw_succ (H₀ + 1) B' hH o rc' c
      rw [Finset.sum_filter, Fintype.sum_equiv (consColEquiv (H₀ + 1) B' hH) _
        (fun x ↦ if rookColSet ((consColEquiv (H₀ + 1) B' hH).symm x) = S then
          ∏ c : Fin (FerrersBoard.cons (H₀ + 1) B' hH).numCols,
            w ((consColEquiv (H₀ + 1) B' hH).symm x) c else 0)
        (fun _ ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
      simp_rw [Fintype.sum_option, cons_rookColSet_iff]
      rw [colSetWeight_cons α s h q hHpos B' hH S, ← ih B' hB' (tailColSet hH S) hPS',
        Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun rc' _ ↦ ?_
      by_cases h0 : colZero (H₀ + 1) B' hH ∈ S
      · by_cases htail : rookColSet rc' = tailColSet hH S
        · simp only [Option.isSome_none, Option.isSome_some, h0, htail, Bool.false_eq_true,
            iff_true, false_and, ↓reduceIte, zero_add, true_and]
          simp_rw [hsplit (some _) rc', ← Finset.sum_mul,
            hw_some hHpos B' hH S hPS rc' htail]
        · simp [htail]
      · by_cases htail : rookColSet rc' = tailColSet hH S
        · simp only [Option.isSome_none, Option.isSome_some, h0, htail, Bool.false_eq_true,
            iff_false, not_true_eq_false, false_and, ↓reduceIte,
            Finset.sum_const_zero, add_zero, true_and]
          rw [hsplit none rc', hw_none hHpos B' hH S hPS rc' htail]
        · simp [htail]
private lemma sum_preWeightTotalWith_filter_rookColSet_eq (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    (B : FerrersBoard) (S : Finset (Fin B.numCols)) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rookColSet rc = S),
      preWeightTotalWith α s h q rc) = colSetWeight α s h q B S := by
  simp_rw [preWeightTotalWith_def]
  refine sum_prod_filter_rookColSet_eq α s h q (fun rc c ↦ preWeightColWith α s h q rc c)
    (fun _ _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun H B' hH o rc' c ↦ consColEquiv_symm_preWeightCol_succ α s h q H B' hH o rc' c)
    (fun B' hH rc' ↦ by
      rw [preWeightColWith_none α s h q _ (consColEquiv_symm_zero 0 B' hH none rc')]
      exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 r)
    (fun {H} hHpos B' hH S _ rc' htail ↦ ?_)
    (fun {H} hHpos B' hH S _ rc' htail ↦ ?_) B S trivial
  · rw [preWeightColWith_none α s h q _ (consColEquiv_symm_zero H B' hH none rc')]
    change (∏ r : Fin H, q ^ preWeightCellWith α s
      ((consColEquiv H B' hH).symm (none, rc')) (colZero H B' hH) r.val) = _
    rw [prod_rpow_eq_rpow_sum Finset.univ hq, sum_preWeightCellWith_cons_zero α s hHpos hH none rc',
      colsRightIn_cons_zero hH S, ← htail, card_rookColSet]
  · simp_rw [preWeightColWith_some α s h q _ (consColEquiv_symm_zero H B' hH (some _) rc')]
    have hp_indep : ∀ r₀ : Fin H, ∀ r : ℕ,
        preWeightCellWith α s ((consColEquiv H B' hH).symm (some r₀, rc'))
          (colZero H B' hH) r =
        (if r = 0 then α else 1) + (rooksInRow rc' r : ℝ) * (s - 1) := by
      intro r₀ r
      have hrc' : (fun c' : Fin B'.numCols ↦
          ((consColEquiv H B' hH).symm (some r₀, rc')) c'.succ) = rc' :=
        funext (consColEquiv_symm_succ H B' hH (some r₀) rc')
      rw [preWeightCellWith_def, rooksRight_cons_col_zero hH, hrc']
    change (∑ r₀ : Fin H, h * qIntReal q (preWeightCellWith α s
      ((consColEquiv H B' hH).symm (some r₀, rc')) (colZero H B' hH) r₀.val) *
      ∏ r : Fin H, if r < r₀ then q ^ preWeightCellWith α s
        ((consColEquiv H B' hH).symm (some r₀, rc')) (colZero H B' hH) r.val
      else 1) = _
    simp_rw [hp_indep, mul_assoc h, ← Finset.mul_sum]
    rw [sum_qIntReal_mul_prod_lt hq H
      (fun r : Fin H ↦ (if r.val = 0 then α else 1) + (rooksInRow rc' r.val : ℝ) * (s - 1)),
      sum_base_plus_rooksInRow α s hHpos hH rc', colsRightIn_cons_zero hH S, ← htail,
      card_rookColSet]
private lemma sum_modCol0_of_cap (α s : ℝ) {H : ℕ} (hHpos : 0 < H) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H)
    (S : Finset (Fin (FerrersBoard.cons H B' hH).numCols))
    (hposS : ∀ c ∈ S, 0 < (FerrersBoard.cons H B' hH).colHeight c)
    (hcap : modColCapacityOK (FerrersBoard.cons H B' hH) S)
    (o : Option (Fin H)) (rc' : ColPlacement B')
    (htail : rookColSet rc' = tailColSet hH S) :
    (∑ r : Fin H, modPreWeightCellWith α s ((consColEquiv H B' hH).symm (o, rc'))
      (colZero H B' hH) r.val) =
      (H : ℝ) + α - 1 + (colsRightIn S (colZero H B' hH) : ℝ) * (s - 1) := by
  have hcrr : colsRooksRight ((consColEquiv H B' hH).symm (o, rc')) (colZero H B' hH) =
      colsRightIn S (colZero H B' hH) := by
    rw [colsRooksRight_cons_zero, ← card_rookColSet, htail, colsRightIn_cons_zero]
  simp_rw [modPreWeightCellWith_def, hcrr]
  have hcap0 := hcap hposS (colZero H B' hH)
  have hht0 : (FerrersBoard.cons H B' hH).colHeight (colZero H B' hH) = H := rfl
  rw [hht0] at hcap0
  rcases hcap0 with hlt | ⟨h0eq, _⟩
  · exact sum_modPreWeightCellWith_of_lt α s hlt
  · omega
private lemma sum_modPreWeightTotalWith_filter_rookColSet_eq (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    (B : FerrersBoard) (S : Finset (Fin B.numCols)) (hcap : modColCapacityOK B S) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rookColSet rc = S),
      modPreWeightTotalWith α s h q rc) = colSetWeight α s h q B S := by
  by_cases hposS : ∀ c ∈ S, 0 < B.colHeight c
  · simp_rw [modPreWeightTotalWith_def]
    refine sum_prod_filter_rookColSet_eq α s h q (fun rc c ↦ modPreWeightColWith α s h q rc c)
      (fun B S ↦ (∀ c ∈ S, 0 < B.colHeight c) ∧ modColCapacityOK B S)
      (fun {H} {B'} hH S ⟨hposS, hcap⟩ ↦ ?_)
      (fun H B' hH o rc' c ↦ modColEquiv_symm_col_succ α s h q H B' hH o rc' c)
      (fun B' hH rc' ↦ by
        rw [modPreWeightColWith_none α s h q _ (consColEquiv_symm_zero 0 B' hH none rc')]
        exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 r)
      (fun {H} hHpos B' hH S ⟨hposS, hcap⟩ rc' htail ↦ ?_)
      (fun {H} hHpos B' hH S ⟨hposS, hcap⟩ rc' htail ↦ ?_) B S ⟨hposS, hcap⟩
    · have hposS' : ∀ c' ∈ tailColSet hH S, 0 < B'.colHeight c' := by
        intro c' hc'
        have hm := hposS _ ((mem_tailColSet hH S c').mp hc')
        have hs : c'.succ.cast (FerrersBoard.cons_numCols H B' hH).symm = c'.succ := rfl
        rw [hs, FerrersBoard.cons_colHeight_succ] at hm; exact hm
      refine ⟨hposS', fun _ c' ↦ ?_⟩
      have hc := hcap hposS c'.succ
      rwa [FerrersBoard.cons_colHeight_succ, colsRightIn_cons_succ] at hc
    · rw [modPreWeightColWith_none α s h q _ (consColEquiv_symm_zero H B' hH none rc')]
      change (∏ r : Fin H, q ^ modPreWeightCellWith α s
        ((consColEquiv H B' hH).symm (none, rc')) (colZero H B' hH) r.val) = _
      rw [prod_rpow_eq_rpow_sum Finset.univ hq,
        sum_modCol0_of_cap α s hHpos B' hH S hposS hcap none rc' htail]
    · simp_rw [modPreWeightColWith_some α s h q _ (consColEquiv_symm_zero H B' hH (some _) rc')]
      have hp_indep : ∀ r₀ : Fin H, ∀ r : ℕ,
          modPreWeightCellWith α s ((consColEquiv H B' hH).symm (some r₀, rc'))
            (colZero H B' hH) r =
          modPreWeightCellWith α s ((consColEquiv H B' hH).symm (none, rc'))
            (colZero H B' hH) r := by
        intro r₀ r; dsimp only [modPreWeightCellWith]
        rw [colsRooksRight_cons_zero, colsRooksRight_cons_zero]
      change (∑ r₀ : Fin H, h * qIntReal q (modPreWeightCellWith α s
        ((consColEquiv H B' hH).symm (some r₀, rc')) (colZero H B' hH) r₀.val) *
        ∏ r : Fin H, if r < r₀ then q ^ modPreWeightCellWith α s
          ((consColEquiv H B' hH).symm (some r₀, rc')) (colZero H B' hH) r.val
        else 1) = _
      simp_rw [hp_indep, mul_assoc h, ← Finset.mul_sum]
      rw [sum_qIntReal_mul_prod_lt hq H (fun r : Fin H ↦
        modPreWeightCellWith α s ((consColEquiv H B' hH).symm (none, rc'))
          (colZero H B' hH) r.val),
        sum_modCol0_of_cap α s hHpos B' hH S hposS hcap none rc' htail]
  · rw [colSetWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hposS, Finset.filter_eq_empty_iff.mpr,
      Finset.sum_empty]
    intro rc _ hrc; subst hrc
    refine hposS fun c hc ↦ ?_
    have hsome : (rc c).isSome := (Finset.mem_filter.mp hc).2
    cases hrc0 : rc c with
    | none => simp [hrc0] at hsome
    | some r => exact Fin.pos r

/-- Fixed-column-set weight invariance: for any board `B` and rook-column set `S` satisfying
`modColCapacityOK B S`, the sum of weights over placements occupying `S` is identical under the
pre-weight rule and the modified pre-weight rule when `0 < q`. -/
theorem sum_preWeightTotalWith_filter_rookColSet_eq_mod (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    (B : FerrersBoard) (S : Finset (Fin B.numCols)) (hcap : modColCapacityOK B S) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rookColSet rc = S),
      preWeightTotalWith α s h q rc) =
      ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦ rookColSet rc = S),
        modPreWeightTotalWith α s h q rc :=
  (sum_preWeightTotalWith_filter_rookColSet_eq α s h hq B S).trans
    (sum_modPreWeightTotalWith_filter_rookColSet_eq α s h hq B S hcap).symm
/-- Equality `realRookNumberWith = modRealRookNumberWith` whenever `modColCapacityOK B S` holds
for all `k`-element column subsets `S`. -/
theorem realRookNumberWith_eq_mod_of_forall_modColCapacityOK (α : ℝ) (B : FerrersBoard)
    (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ)
    (hcap : ∀ S : Finset (Fin B.numCols), S.card = k → modColCapacityOK B S) :
    realRookNumberWith α B s h q k = modRealRookNumberWith α B s h q k := by
  let P_k := Finset.univ.filter fun rc : ColPlacement B ↦ rc.numRooks = k
  let Q_k := Finset.univ.filter fun S : Finset (Fin B.numCols) ↦ S.card = k
  have hmaps : ∀ rc ∈ P_k, rookColSet rc ∈ Q_k := fun rc hrc ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrc).2⟩
  rw [realRookNumberWith_def, modRealRookNumberWith_def,
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun rc ↦ preWeightTotalWith α s h q rc),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun rc ↦ modPreWeightTotalWith α s h q rc)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hfilt : (P_k.filter fun rc ↦ rookColSet rc = S) =
      Finset.univ.filter fun rc : ColPlacement B ↦ rookColSet rc = S := by
    ext rc; simp only [P_k, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact (Finset.mem_filter.mp hS).2
  rw [hfilt]
  exact sum_preWeightTotalWith_filter_rookColSet_eq_mod α s h hq B S
    (hcap S (Finset.mem_filter.mp hS).2)
private lemma colsRightIn_le_sub (n : ℕ) (S : Finset (Fin n)) (c : Fin n) :
    colsRightIn S c ≤ n - 1 - c.val := by
  rw [colsRightIn_def, ← Finset.card_range (n - 1 - c.val)]
  refine Finset.card_le_card_of_injOn (fun c' : Fin n ↦ c'.val - (c.val + 1))
    (fun c' hc' ↦ Finset.mem_range.mpr (by
      dsimp only; have hlt : c.val < c'.val := (Finset.mem_filter.mp hc').2
      have hb := c'.isLt; omega))
    (fun c₁ hc₁ c₂ hc₂ h ↦ Fin.ext (by
      dsimp only at h
      have h1 : c.val < c₁.val := (Finset.mem_filter.mp hc₁).2
      have h2 : c.val < c₂.val := (Finset.mem_filter.mp hc₂).2
      omega))
/-- Every column subset `S` of `staircaseBoard n` satisfies `modColCapacityOK`. -/
theorem staircaseBoard_modColCapacityOK (n : ℕ) (S : Finset (Fin n)) :
    modColCapacityOK (staircaseBoard n) S := by
  intro hposS c
  let c₀ : Fin n := c
  have hht : (staircaseBoard n).colHeight c₀ = n - 1 - c₀.val := rfl
  rcases Nat.eq_zero_or_pos (n - 1 - c₀.val) with hz | hpos
  · right; have hle := colsRightIn_le_sub n S c₀; rw [hz] at hle
    exact ⟨by rw [hht, hz], Nat.eq_zero_of_le_zero hle⟩
  · left; rw [hht]
    change (S.filter fun c' : Fin n ↦ c₀ < c').card < n - 1 - c₀.val
    refine lt_of_le_of_lt (b := (Finset.range (n - 2 - c₀.val)).card) ?_
      (by rw [Finset.card_range]; omega)
    exact Finset.card_le_card_of_injOn (fun c' : Fin n ↦ c'.val - (c₀.val + 1))
      (fun c' hc' ↦ Finset.mem_range.mpr (by
        dsimp only; obtain ⟨hcS, hlt⟩ := Finset.mem_filter.mp hc'
        have hpos' : 0 < n - 1 - c'.val := hposS c' hcS
        have hlt' : c₀.val < c'.val := hlt
        omega))
      (fun c₁ hc₁ c₂ hc₂ h ↦ Fin.ext (by
        dsimp only at h
        have h1 : c₀.val < c₁.val := (Finset.mem_filter.mp hc₁).2
        have h2 : c₀.val < c₂.val := (Finset.mem_filter.mp hc₂).2
        omega))
/-- Every column subset `S` of `shiftedStaircaseBoard n 1` satisfies `modColCapacityOK`. -/
theorem shiftedStaircaseBoard_one_modColCapacityOK (n : ℕ) (S : Finset (Fin n)) :
    modColCapacityOK (shiftedStaircaseBoard n 1) S := by
  intro _ c; left
  have hle := colsRightIn_le_sub n S c
  have hht : (shiftedStaircaseBoard n 1).colHeight c = n - 1 - c.val + 1 := rfl
  rw [hht]; change colsRightIn S c < n - 1 - c.val + 1; omega
/-- Weight invariance on the staircase board `J_n`: the pre-weight rook number and modified
pre-weight rook number coincide when `0 < q`. -/
theorem realRookNumber_staircase_eq_mod (n : ℕ) (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumber (staircaseBoard n) s h q k = modRealRookNumber (staircaseBoard n) s h q k := by
  rw [realRookNumber_def, modRealRookNumber_def]
  exact realRookNumberWith_eq_mod_of_forall_modColCapacityOK 1 (staircaseBoard n) s h hq k
    fun S _ ↦ staircaseBoard_modColCapacityOK n S
/-- Shifted-bottom weight invariance on `J'_{n, α} = shiftedStaircaseBoard n 1` with
bottom-cell default pre-weight `α : ℝ` when `0 < q`. -/
theorem realRookNumberWith_shifted_eq_mod (α : ℝ) (n : ℕ) (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumberWith α (shiftedStaircaseBoard n 1) s h q k =
      modRealRookNumberWith α (shiftedStaircaseBoard n 1) s h q k :=
  realRookNumberWith_eq_mod_of_forall_modColCapacityOK α (shiftedStaircaseBoard n 1) s h hq k
    fun S _ ↦ shiftedStaircaseBoard_one_modColCapacityOK n S
end ModifiedPreWeightRule
end Papers.arxiv_1407_3343
end
