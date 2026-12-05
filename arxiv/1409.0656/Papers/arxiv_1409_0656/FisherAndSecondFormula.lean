module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Vivian Mukungunugwa,
   "A note on the number of edges of the Jaco Graph, $J_n(1), n \in \mathbb{N}$",
   arXiv:1409.0656 (v1), https://arxiv.org/abs/1409.0656. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.Intervals
public import Papers.arxiv_1409_0656.BettinaTheory

/-!
# Adapted Fisher Algorithm, Edge-Count Table, and the Second Formula

This module formalizes Subsection 2.1 ("The adapted Fisher Algorithm") and the "Second formula"
(together with Example 1) for the number of edges $\varepsilon(J_n(1))$ of the finite order-1 Jaco
graph $J_n(1)$.

## Main declarations (in `namespace Papers.arxiv_1409_0656`)

- `adaptedFisherRow`, `adaptedFisherRow_def`, `adaptedFisherRow_zero`,
  `adaptedFisherRow_one`, `adaptedFisherRow_two`, `adaptedFisherRow_three`,
  `adaptedFisherRow_of_four_le`: executable dynamic-programming recurrence computing the
  5-tuple $(i, d^-(v_i), d^+(v_i), \Delta(J_i(1)), \varepsilon(J_i(1)))$ from the initial rows
  $i = 1, 2, 3$.
- `adaptedFisherRow_eq`: soundness of the adapted Fisher algorithm for all $i \in
  \mathbb{N}^+$, identifying `adaptedFisherRow i` with the genuine graph invariants of
  `infiniteJacoGraph` and `jacoGraph i`.
- `maxDegree_jacoGraph_fib`, `jacoGraph_table_rows_one_to_thirtyFive`: exact
  Fibonacci-row identity $\Delta(J_{f_k}(1)) = f_{k - 1}$ for $k \ge 3$ and verification of all
  $35$ rows ($1 \le i \le 35$) of the paper's invariant table directly on `jacoGraph i`.
- `sum_jacoInfOutDegree_le_triangular`, `arcCount_jacoGraph_add_sum_outDegree`,
  `arcCount_jacoGraph_eq_triangular_sub_sum_outDegree`,
  `intCast_arcCount_jacoGraph_eq_sub_sum_outDegree`,
  `ratCast_arcCount_jacoGraph_eq_sub_sum_outDegree`: the repaired second formula expressing
  $\varepsilon(J_n(1)) = \frac{1}{2}n(n + 1) - \sum_{i=1}^n d^+(v_i)$ over $\mathbb{N}$,
  $\mathbb{Z}$, and $\mathbb{Q}$.
- `sum_jacoInfOutDegree_eq_one_add_sum_tail`, `sum_tail_jacoInfOutDegree_le`,
  `arcCount_jacoGraph_eq_triangular_sub_one_sub_sum_tail`,
  `ratCast_arcCount_jacoGraph_eq_sub_one_sub_sum_tail`: the $n \ge 2$ form isolating
  $d^+(v_1) = 1$, giving $\varepsilon(J_n(1)) = \frac{1}{2}n(n + 1) - 1 - \sum_{i=2}^n d^+(v_i)$.
- `intCast_arcCount_jacoGraph_ne_choose_two_sub_sum_outDegree`,
  `ratCast_arcCount_jacoGraph_ne_half_mul_sub_one_sub_sum_tail`,
  `ratCast_arcCount_jacoGraph_ne_choose_two_sub_one_sub_sum_tail`,
  `intCast_arcCount_jacoGraph_fifteen_ne_choose_two_sub_sum_outDegree`,
  `ratCast_arcCount_jacoGraph_fifteen_ne_half_mul_sub_one_sub_sum_tail`,
  `ratCast_arcCount_jacoGraph_fifteen_ne_choose_two_sub_one_sub_sum_tail`: disproofs over
  $\mathbb{Z}$ and $\mathbb{Q}$ of the printed $n(n - 1)$ expressions on `jacoGraph n`.
- `sum_tail_jacoInfOutDegree_fifteen`, `sum_tail_jacoInfOutDegree_fifteen_eq_fib`,
  `arcCount_jacoGraph_fifteen`: verification of Example 1 ($n = 15$,
  $\sum_{i=2}^{15} d^+(v_i) = f_1 + 5f_3 + 5f_5 + 3f_7 = 75$, and $\varepsilon(J_{15}(1)) = 44$).

## Source correspondence

- `main.tex` (`arXiv:1409.0656v1`):
  - Subsection 2.1, Steps 0–6 (`main.tex` lines 57–67): adapted Fisher algorithm and soundness
    (`adaptedFisherRow`, `adaptedFisherRow_def`,
    `adaptedFisherRow_of_four_le`, `adaptedFisherRow_eq`).
  - Subsection 2.1, Table (`main.tex` lines 68–142): Fibonacci rows $f_2, \dots, f_9$ and rows
    $1 \le i \le 35$ (`maxDegree_jacoGraph_fib`,
    `jacoGraph_table_rows_one_to_thirtyFive`).
  - Section 2, Second formula (`main.tex` line 143): outdegree-sum formulas for
    $\varepsilon(J_n(1))$ and disproofs of the printed $n(n - 1)$ expressions
    (`sum_jacoInfOutDegree_le_triangular`,
    `arcCount_jacoGraph_add_sum_outDegree`,
    `arcCount_jacoGraph_eq_triangular_sub_sum_outDegree`,
    `intCast_arcCount_jacoGraph_eq_sub_sum_outDegree`,
    `ratCast_arcCount_jacoGraph_eq_sub_sum_outDegree`,
    `sum_tail_jacoInfOutDegree_le`,
    `arcCount_jacoGraph_eq_triangular_sub_one_sub_sum_tail`,
    `ratCast_arcCount_jacoGraph_eq_sub_one_sub_sum_tail`,
    `intCast_arcCount_jacoGraph_ne_choose_two_sub_sum_outDegree`,
    `ratCast_arcCount_jacoGraph_ne_half_mul_sub_one_sub_sum_tail`,
    `ratCast_arcCount_jacoGraph_ne_choose_two_sub_one_sub_sum_tail`).
  - Section 2, Example 1 (`main.tex` lines 145–148): evaluation of $\sum_{i=2}^{15} d^+(v_i)$ and
    $\varepsilon(J_{15}(1))$ (`sum_tail_jacoInfOutDegree_fifteen`,
    `sum_tail_jacoInfOutDegree_fifteen_eq_fib`, `arcCount_jacoGraph_fifteen`).

## Formalization notes

- In Subsection 2.1 ("The adapted Fisher Algorithm", `main.tex` lines 60–66), Steps 1–4 assign
  $ent_{1i}$, $ent_{2i} = ent_{1(i-1)} - ent_{4(i-1)}$, $ent_{3i}$, and $ent_{5i}$ while omitting
  the update step for $ent_{4i} = \Delta(J_i(1))$ used in Step 2 and tabulated in column 4.
  `adaptedFisherRow` restores the original Fisher update rule from [3]
  (`maxDegree_jacoGraph_succ`).
- In Section 2 ("Second formula", `main.tex` line 143), substituting $d^-(v_i) = i - d^+(v_i)$ into
  $\varepsilon(J_n(1)) = \sum_{i=1}^n d^-(v_i)$ is printed with $\frac{1}{2}n(n - 1)$ in place of
  $\sum_{i=1}^n i = \frac{1}{2}n(n + 1)$, yielding the displayed expressions
  $\frac{1}{2}n(n - 1) - \sum_{i=1}^n d^+(v_i)$ and
  $(\frac{1}{2}(n(n - 1) - 1) - \sum_{i=2}^n d^+(v_i)$, whereas Example 1 (`main.tex` line 145)
  uses the intended $\frac{1}{2} \cdot 15 \cdot (15 + 1) - 1 = 119$. Both the intended
  $\frac{1}{2}n(n + 1)$ formulas and the exact disproofs of the printed $n(n - 1)$ expressions over
  $\mathbb{Z}$ and $\mathbb{Q}$ are formalized below.
-/

public section

namespace Papers.arxiv_1409_0656

open Digraph Finset

/-! ### Executable adapted Fisher algorithm and soundness -/

/-- Executable dynamic-programming row `(ent₁, ent₂, ent₃, ent₄, ent₅)` of the adapted Fisher
algorithm at index `i`, computing `(i, d⁻(vᵢ), d⁺(vᵢ), Δ(Jᵢ(1)), ε(Jᵢ(1)))` for `1 ≤ i` from the
base rows `1, 2, 3` (with sentinel `(0, 0, 0, 0, 0)` at `0`). -/
@[expose] def adaptedFisherRow (i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (@Nat.rec (fun _ ↦ List (ℕ × ℕ × ℕ × ℕ × ℕ)) [(0, 0, 0, 0, 0)]
    (fun k hist ↦
      match k, hist with
      | 0, _ => (1, 0, 1, 0, 0) :: hist
      | 1, _ => (2, 1, 1, 1, 1) :: hist
      | 2, _ => (3, 1, 2, 2, 2) :: hist
      | n + 3, prev :: _ =>
        let ent₁ := n + 4
        let ent₂ := (n + 3) - prev.2.2.2.1
        let ent₃ := ent₁ - ent₂
        let refRow := (hist[(n + 3) - (prev.2.2.2.1 + 1)]?).getD (0, 0, 0, 0, 0)
        let ent₄ := if ent₂ = refRow.2.2.1 then prev.2.2.2.1 + 1 else prev.2.2.2.1
        let ent₅ := prev.2.2.2.2 + ent₂
        (ent₁, ent₂, ent₃, ent₄, ent₅) :: hist
      | _ + 3, [] => [])
    i).headD (0, 0, 0, 0, 0)

/-- Base sentinel value of `adaptedFisherRow` at `0`. -/
@[simp, grind =] theorem adaptedFisherRow_zero : adaptedFisherRow 0 = (0, 0, 0, 0, 0) := rfl

/-- Base row `1` of the adapted Fisher algorithm: `(1, 0, 1, 0, 0)`. -/
@[simp, grind =] theorem adaptedFisherRow_one : adaptedFisherRow 1 = (1, 0, 1, 0, 0) := rfl

/-- Base row `2` of the adapted Fisher algorithm: `(2, 1, 1, 1, 1)`. -/
@[simp, grind =] theorem adaptedFisherRow_two : adaptedFisherRow 2 = (2, 1, 1, 1, 1) := rfl

/-- Base row `3` of the adapted Fisher algorithm: `(3, 1, 2, 2, 2)`. -/
@[simp, grind =] theorem adaptedFisherRow_three : adaptedFisherRow 3 = (3, 1, 2, 2, 2) := rfl

private def adaptedFisherStep (k : ℕ) (hist : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match k, hist with
  | 0, _ => (1, 0, 1, 0, 0) :: hist
  | 1, _ => (2, 1, 1, 1, 1) :: hist
  | 2, _ => (3, 1, 2, 2, 2) :: hist
  | n + 3, prev :: _ =>
    let ent₁ := n + 4
    let ent₂ := (n + 3) - prev.2.2.2.1
    let ent₃ := ent₁ - ent₂
    let refRow := (hist[(n + 3) - (prev.2.2.2.1 + 1)]?).getD (0, 0, 0, 0, 0)
    let ent₄ := if ent₂ = refRow.2.2.1 then prev.2.2.2.1 + 1 else prev.2.2.2.1
    let ent₅ := prev.2.2.2.2 + ent₂
    (ent₁, ent₂, ent₃, ent₄, ent₅) :: hist
  | _ + 3, [] => []

private def adaptedFisherHist (i : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  @Nat.rec (fun _ ↦ List (ℕ × ℕ × ℕ × ℕ × ℕ)) [(0, 0, 0, 0, 0)] adaptedFisherStep i

private lemma adaptedFisherRow_eq_headD (i : ℕ) :
    adaptedFisherRow i = (adaptedFisherHist i).headD (0, 0, 0, 0, 0) := rfl

private lemma adaptedFisherHist_succ (k : ℕ) :
    adaptedFisherHist (k + 1) = adaptedFisherRow (k + 1) :: adaptedFisherHist k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => rfl
      | succ n =>
        rw [adaptedFisherRow_eq_headD]
        change adaptedFisherStep (n + 3) (adaptedFisherHist (n + 3)) =
          (adaptedFisherStep (n + 3) (adaptedFisherHist (n + 3))).headD (0, 0, 0, 0, 0) ::
            adaptedFisherHist (n + 3)
        rcases h : adaptedFisherHist (n + 3) with _ | ⟨prev, rest⟩
        · rw [ih] at h
          cases h
        · rfl

private lemma getElem?_adaptedFisherHist {i j : ℕ} (hj : j ≤ i) :
    (adaptedFisherHist i)[i - j]? = some (adaptedFisherRow j) := by
  induction i with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rfl
  | succ k ih =>
    rw [adaptedFisherHist_succ k]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simp
    · have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact ih (Nat.le_of_lt_succ hlt)

private lemma adaptedFisherRow_ent4_lt {i : ℕ} (hi : 1 ≤ i) :
    (adaptedFisherRow i).2.2.2.1 < i := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have ihk : (adaptedFisherRow (n + 3)).2.2.2.1 < n + 3 := ih (by omega)
      have hcons : adaptedFisherHist (n + 3) =
          adaptedFisherRow (n + 3) :: adaptedFisherHist (n + 2) :=
        adaptedFisherHist_succ (n + 2)
      change ((adaptedFisherStep (n + 3) (adaptedFisherHist (n + 3))).headD
        (0, 0, 0, 0, 0)).2.2.2.1 < n + 4
      rw [hcons]
      dsimp only [adaptedFisherStep, List.headD_cons]
      split_ifs <;> omega

/-- Explicit recursive characterization of `adaptedFisherRow`. -/
theorem adaptedFisherRow_def (i : ℕ) :
    adaptedFisherRow i =
      match i with
      | 0 => (0, 0, 0, 0, 0)
      | 1 => (1, 0, 1, 0, 0)
      | 2 => (2, 1, 1, 1, 1)
      | 3 => (3, 1, 2, 2, 2)
      | n + 4 =>
        let prev := adaptedFisherRow (n + 3)
        let ent₁ := n + 4
        let ent₂ := (n + 3) - prev.2.2.2.1
        let ent₃ := ent₁ - ent₂
        let ent₄ :=
          if ent₂ = (adaptedFisherRow (prev.2.2.2.1 + 1)).2.2.1 then prev.2.2.2.1 + 1
          else prev.2.2.2.1
        let ent₅ := prev.2.2.2.2 + ent₂
        (ent₁, ent₂, ent₃, ent₄, ent₅) := by
  rcases i with _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · have hlt : (adaptedFisherRow (n + 3)).2.2.2.1 < n + 3 :=
      adaptedFisherRow_ent4_lt (by omega)
    have hget :
        (adaptedFisherHist (n + 3))[(n + 3) - ((adaptedFisherRow (n + 3)).2.2.2.1 + 1)]? =
          some (adaptedFisherRow ((adaptedFisherRow (n + 3)).2.2.2.1 + 1)) :=
      getElem?_adaptedFisherHist (by omega)
    have hcons : adaptedFisherHist (n + 3) =
        adaptedFisherRow (n + 3) :: adaptedFisherHist (n + 2) :=
      adaptedFisherHist_succ (n + 2)
    change (adaptedFisherStep (n + 3) (adaptedFisherHist (n + 3))).headD (0, 0, 0, 0, 0) = _
    rw [hcons]
    dsimp only [adaptedFisherStep, List.headD_cons]
    rw [← hcons, hget, Option.getD_some]

/-- Guarded step recurrence for `adaptedFisherRow i` at every index `4 ≤ i`. -/
theorem adaptedFisherRow_of_four_le {i : ℕ} (hi : 4 ≤ i) :
    adaptedFisherRow i =
      let prev := adaptedFisherRow (i - 1)
      let ent₁ := i
      let ent₂ := (i - 1) - prev.2.2.2.1
      let ent₃ := ent₁ - ent₂
      let ent₄ :=
        if ent₂ = (adaptedFisherRow (prev.2.2.2.1 + 1)).2.2.1 then prev.2.2.2.1 + 1
        else prev.2.2.2.1
      let ent₅ := prev.2.2.2.2 + ent₂
      (ent₁, ent₂, ent₃, ent₄, ent₅) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [adaptedFisherRow_def]
  rfl

private lemma maxDegree_jacoGraph_one :
    (jacoGraph 1).toSimpleGraphInclusive.maxDegree = 0 := by
  rw [maxDegree_jacoGraph, show (1 : ℕ) + 1 = Nat.fib 3 from rfl,
    fibPredShift_fib (by decide)]
  rfl

/-- **Soundness of the adapted Fisher algorithm**: for every positive integer `i : ℕ+`,
`adaptedFisherRow i` computes the exact 5-tuple
`((i : ℕ), jacoInfInDegree i, jacoInfOutDegree i, maxDegree (jacoGraph i), arcCount (jacoGraph i))`.
-/
theorem adaptedFisherRow_eq (i : ℕ+) :
    adaptedFisherRow i =
      ((i : ℕ), jacoInfInDegree i, jacoInfOutDegree i,
        (jacoGraph i).toSimpleGraphInclusive.maxDegree, (jacoGraph i).arcCount) := by
  induction hm : (i : ℕ) using Nat.strongRecOn generalizing i with
  | ind m ih =>
    subst hm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.pos) with hm1 | hm2
    · obtain rfl : i = 1 := PNat.eq hm1.symm
      change adaptedFisherRow 1 =
        (1, jacoInfInDegree 1, jacoInfOutDegree 1,
          (jacoGraph 1).toSimpleGraphInclusive.maxDegree, (jacoGraph 1).arcCount)
      rw [adaptedFisherRow_one, jacoInfInDegree_one, jacoInfOutDegree_one,
        maxDegree_jacoGraph_one, arcCount_jacoGraph_one]
    · obtain ⟨k, hi_eq⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hk_pos : 1 ≤ k := by omega
      let u : ℕ+ := ⟨k, hk_pos⟩
      have ih_u : adaptedFisherRow k =
          (k, jacoInfInDegree u, jacoInfOutDegree u,
            (jacoGraph k).toSimpleGraphInclusive.maxDegree, (jacoGraph k).arcCount) :=
        ih k (by omega) u rfl
      have hdeg_lt : (jacoGraph k).toSimpleGraphInclusive.maxDegree < k :=
        maxDegree_jacoGraph_lt hk_pos
      let w : ℕ+ := ⟨(jacoGraph k).toSimpleGraphInclusive.maxDegree + 1, Nat.succ_pos _⟩
      have ih_w : adaptedFisherRow ((jacoGraph k).toSimpleGraphInclusive.maxDegree + 1) =
          ((w : ℕ), jacoInfInDegree w, jacoInfOutDegree w,
            (jacoGraph w).toSimpleGraphInclusive.maxDegree, (jacoGraph w).arcCount) :=
        ih ((jacoGraph k).toSimpleGraphInclusive.maxDegree + 1) (by omega) w rfl
      have hi_pnat : i = ⟨k + 1, Nat.succ_pos k⟩ := PNat.eq hi_eq
      have hin : jacoInfInDegree i = k - (jacoGraph k).toSimpleGraphInclusive.maxDegree := by
        rw [jacoInfInDegree_eq_pred_sub_maxDegree, hi_eq, Nat.add_sub_cancel]
      have hout : jacoInfOutDegree i = (k + 1) - jacoInfInDegree i := by
        rw [jacoInfOutDegree_eq_sub, hi_eq]
      have hmax : (jacoGraph (k + 1)).toSimpleGraphInclusive.maxDegree =
          if jacoInfInDegree i = jacoInfOutDegree w
          then (jacoGraph k).toSimpleGraphInclusive.maxDegree + 1
          else (jacoGraph k).toSimpleGraphInclusive.maxDegree := by
        rw [maxDegree_jacoGraph_succ k, ← hi_pnat]
      have harc : (jacoGraph (k + 1)).arcCount =
          (jacoGraph k).arcCount + jacoInfInDegree i := by
        rw [arcCount_jacoGraph_succ k, ← hi_pnat]
      rcases lt_or_ge (i : ℕ) 4 with hlt4 | hge4
      · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
        · have hu1 : u = 1 := rfl
          rw [hu1, adaptedFisherRow_one] at ih_u
          have hd1 : (jacoGraph 1).toSimpleGraphInclusive.maxDegree = 0 :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ih_u).2).2).2).1.symm
          have ha1 : (jacoGraph 1).arcCount = 0 :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ih_u).2).2).2).2.symm
          have hw1 : w = 1 := PNat.eq (by dsimp only [w]; rw [hd1]; rfl)
          have hout_w : jacoInfOutDegree w = 1 := by rw [hw1, jacoInfOutDegree_one]
          rw [hi_eq, adaptedFisherRow_two, hout, hmax, harc, hin, hd1, ha1, hout_w]
          decide
        · have hin2 : jacoInfInDegree u = 1 := by
            rw [jacoInfInDegree_eq_pred_sub_maxDegree u]
            change 2 - 1 - (jacoGraph 1).toSimpleGraphInclusive.maxDegree = 1
            rw [maxDegree_jacoGraph_one]
          have hout2 : jacoInfOutDegree u = 1 := by
            rw [jacoInfOutDegree_eq_sub u]
            change 2 - jacoInfInDegree u = 1
            rw [hin2]
          rw [adaptedFisherRow_two] at ih_u
          have hd2 : (jacoGraph 2).toSimpleGraphInclusive.maxDegree = 1 :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ih_u).2).2).2).1.symm
          have ha2 : (jacoGraph 2).arcCount = 1 :=
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ih_u).2).2).2).2.symm
          have hw2 : w = u := PNat.eq (by dsimp only [w, u]; rw [hd2])
          have hout_w : jacoInfOutDegree w = 1 := by rw [hw2, hout2]
          rw [hi_eq, adaptedFisherRow_three, hout, hmax, harc, hin, hd2, ha2, hout_w]
          decide
      · rw [adaptedFisherRow_of_four_le hge4]
        dsimp only
        rw [show (i : ℕ) - 1 = k by omega, ih_u]
        dsimp only
        rw [ih_w]
        dsimp only
        rw [hi_eq, ← hin, ← hout, ← hmax, ← harc]

/-! ### Fibonacci-row identity and 35-row table verification -/

/-- For every Fibonacci index `k ≥ 3`, the maximum undirected degree of `jacoGraph (Nat.fib k)`
equals the preceding Fibonacci number `Nat.fib (k - 1)`. -/
theorem maxDegree_jacoGraph_fib {k : ℕ} (hk : 3 ≤ k) :
    (jacoGraph (Nat.fib k)).toSimpleGraphInclusive.maxDegree = Nat.fib (k - 1) := by
  have hnot2 : 2 ∉ (Nat.fib k).zeckendorf := by
    rw [Nat.zeckendorf_fib (by omega)]
    simp only [List.mem_singleton]
    omega
  rw [maxDegree_jacoGraph, fibPredShift_add_one]
  simp only [hnot2, ↓reduceIte]
  rw [fibPredShift_fib (by omega), Nat.add_sub_cancel]

/-- Verification of all `35` rows (`1 ≤ i ≤ 35`) of the invariant table
`(i, d⁻(vᵢ), d⁺(vᵢ), Δ(Jᵢ(1)), ε(Jᵢ(1)))` directly on `infiniteJacoGraph` and `jacoGraph i`. -/
theorem jacoGraph_table_rows_one_to_thirtyFive :
    ((List.Ico 1 36).attach.map fun ⟨i, hi⟩ ↦
      let v : ℕ+ := ⟨i, (List.Ico.mem.mp hi).1⟩
      (i, jacoInfInDegree v, jacoInfOutDegree v,
        (jacoGraph i).toSimpleGraphInclusive.maxDegree, (jacoGraph i).arcCount)) =
      [(1, 0, 1, 0, 0), (2, 1, 1, 1, 1), (3, 1, 2, 2, 2), (4, 1, 3, 2, 3),
       (5, 2, 3, 3, 5), (6, 2, 4, 3, 7), (7, 3, 4, 4, 10), (8, 3, 5, 5, 13),
       (9, 3, 6, 5, 16), (10, 4, 6, 6, 20), (11, 4, 7, 7, 24), (12, 4, 8, 7, 28),
       (13, 5, 8, 8, 33), (14, 5, 9, 8, 38), (15, 6, 9, 9, 44), (16, 6, 10, 10, 50),
       (17, 6, 11, 10, 56), (18, 7, 11, 11, 63), (19, 7, 12, 11, 70), (20, 8, 12, 12, 78),
       (21, 8, 13, 13, 86), (22, 8, 14, 13, 94), (23, 9, 14, 14, 103), (24, 9, 15, 15, 112),
       (25, 9, 16, 15, 121), (26, 10, 16, 16, 131), (27, 10, 17, 16, 141),
       (28, 11, 17, 17, 152), (29, 11, 18, 18, 163), (30, 11, 19, 18, 174),
       (31, 12, 19, 19, 186), (32, 12, 20, 20, 198), (33, 12, 21, 20, 210),
       (34, 13, 21, 21, 223), (35, 13, 22, 21, 236)] := by
  have hfun :
      (fun x : {i // i ∈ List.Ico 1 36} ↦
        let v : ℕ+ := ⟨x.1, (List.Ico.mem.mp x.2).1⟩
        (x.1, jacoInfInDegree v, jacoInfOutDegree v,
          (jacoGraph x.1).toSimpleGraphInclusive.maxDegree, (jacoGraph x.1).arcCount)) =
        fun x ↦ adaptedFisherRow x.1 :=
    funext fun ⟨i, hi⟩ ↦ (adaptedFisherRow_eq ⟨i, (List.Ico.mem.mp hi).1⟩).symm
  have hmap :
      ((List.Ico 1 36).attach.map fun ⟨i, hi⟩ ↦
        let v : ℕ+ := ⟨i, (List.Ico.mem.mp hi).1⟩
        (i, jacoInfInDegree v, jacoInfOutDegree v,
          (jacoGraph i).toSimpleGraphInclusive.maxDegree, (jacoGraph i).arcCount)) =
        (List.Ico 1 36).map adaptedFisherRow := by
    change (List.Ico 1 36).attach.map (fun x ↦
      let v : ℕ+ := ⟨x.1, (List.Ico.mem.mp x.2).1⟩
      (x.1, jacoInfInDegree v, jacoInfOutDegree v,
        (jacoGraph x.1).toSimpleGraphInclusive.maxDegree, (jacoGraph x.1).arcCount)) = _
    rw [hfun]
    simp
  rw [hmap]
  rfl

/-! ### Repaired second formula for $\varepsilon(J_n(1))$ -/

private lemma two_mul_sum_coe_jacoVertex (n : ℕ) :
    2 * ∑ x : Fin n, (jacoVertex x : ℕ) = n * (n + 1) := by
  simp only [coe_jacoVertex]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) n]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_coe_jacoVertex_eq_triangular (n : ℕ) :
    ∑ x : Fin n, (jacoVertex x : ℕ) = n * (n + 1) / 2 := by
  have h := two_mul_sum_coe_jacoVertex n
  omega

/-- Adding the sum of infinite-graph outdegrees over the first `n` vertices to the arc count of
`jacoGraph n` yields the triangular number `n * (n + 1) / 2`. -/
theorem arcCount_jacoGraph_add_sum_outDegree (n : ℕ) :
    (jacoGraph n).arcCount + ∑ x : Fin n, jacoInfOutDegree (jacoVertex x) =
      n * (n + 1) / 2 := by
  rw [arcCount_jacoGraph_eq_sum_inDegree, ← Finset.sum_add_distrib]
  simp_rw [jacoInfInDegree_add_jacoInfOutDegree]
  exact sum_coe_jacoVertex_eq_triangular n

/-- The sum of `jacoInfOutDegree` over the first `n` vertices never exceeds `n * (n + 1) / 2`. -/
theorem sum_jacoInfOutDegree_le_triangular (n : ℕ) :
    ∑ x : Fin n, jacoInfOutDegree (jacoVertex x) ≤ n * (n + 1) / 2 := by
  have h := arcCount_jacoGraph_add_sum_outDegree n
  omega

/-- Repaired second formula over `ℕ`: the arc count of `jacoGraph n` equals `n * (n + 1) / 2`
minus the sum of `jacoInfOutDegree` over the first `n` vertices. -/
theorem arcCount_jacoGraph_eq_triangular_sub_sum_outDegree (n : ℕ) :
    (jacoGraph n).arcCount =
      n * (n + 1) / 2 - ∑ x : Fin n, jacoInfOutDegree (jacoVertex x) := by
  have h := arcCount_jacoGraph_add_sum_outDegree n
  omega

/-- Repaired second formula over `ℤ`: `((jacoGraph n).arcCount : ℤ)` equals
`(n : ℤ) * ((n : ℤ) + 1) / 2 - ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℤ)`. -/
theorem intCast_arcCount_jacoGraph_eq_sub_sum_outDegree (n : ℕ) :
    ((jacoGraph n).arcCount : ℤ) =
      (n : ℤ) * ((n : ℤ) + 1) / 2 - ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℤ) := by
  have hsum : ((jacoGraph n).arcCount : ℤ) +
      ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℤ) =
        ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast arcCount_jacoGraph_add_sum_outDegree n
  have htwo : (n : ℤ) * ((n : ℤ) + 1) = 2 * ((∑ x : Fin n, (jacoVertex x : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast (two_mul_sum_coe_jacoVertex n).symm
  have htri : ((n * (n + 1) / 2 : ℕ) : ℤ) = ((∑ x : Fin n, (jacoVertex x : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast (sum_coe_jacoVertex_eq_triangular n).symm
  omega

/-- Repaired second formula over `ℚ`: `((jacoGraph n).arcCount : ℚ)` equals
`(1 / 2 : ℚ) * (n : ℚ) * ((n : ℚ) + 1) - ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℚ)`. -/
theorem ratCast_arcCount_jacoGraph_eq_sub_sum_outDegree (n : ℕ) :
    ((jacoGraph n).arcCount : ℚ) =
      (1 / 2 : ℚ) * (n : ℚ) * ((n : ℚ) + 1) -
        ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℚ) := by
  have htwo_nat :
      2 * ((jacoGraph n).arcCount + ∑ x : Fin n, jacoInfOutDegree (jacoVertex x)) =
        n * (n + 1) := by
    have h1 := arcCount_jacoGraph_add_sum_outDegree n
    have h2 := two_mul_sum_coe_jacoVertex n
    have h3 := sum_coe_jacoVertex_eq_triangular n
    omega
  have htwo_rat :
      (2 : ℚ) * (((jacoGraph n).arcCount : ℚ) +
        ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℚ)) =
          (n : ℚ) * ((n : ℚ) + 1) := by
    exact_mod_cast htwo_nat
  linarith

/-! ### Repaired second formula isolating $d^+(v_1) = 1$ for $n \ge 2$ -/

/-- For `1 ≤ n`, splitting off the initial vertex `v₁` (`d⁺(v₁) = 1`) decomposes the outdegree sum
over `Fin n` into `1` plus the sum over `{x : Fin n | 1 ≤ x.val}`. -/
theorem sum_jacoInfOutDegree_eq_one_add_sum_tail {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin n, jacoInfOutDegree (jacoVertex x) =
      1 + ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
        jacoInfOutDegree (jacoVertex x) := by
  let x₀ : Fin n := ⟨0, hn⟩
  have hfilter :
      (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val) = Finset.univ.erase x₀ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hx hxeq ↦ by rw [hxeq] at hx; exact Nat.not_succ_le_zero 0 hx,
      fun hne ↦ Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)⟩
  have hx₀ : jacoVertex x₀ = 1 := PNat.eq rfl
  rw [hfilter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), hx₀,
    jacoInfOutDegree_one]

/-- For `2 ≤ n`, the tail sum of `jacoInfOutDegree` over `{v₂, ..., vₙ}` is at most
`n * (n + 1) / 2 - 1`. -/
theorem sum_tail_jacoInfOutDegree_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
      jacoInfOutDegree (jacoVertex x) ≤ n * (n + 1) / 2 - 1 := by
  have hle := sum_jacoInfOutDegree_le_triangular n
  have hsplit := sum_jacoInfOutDegree_eq_one_add_sum_tail (Nat.one_le_of_lt hn)
  omega

/-- Repaired second formula over `ℕ` for `2 ≤ n` after isolating `d⁺(v₁) = 1`:
`(jacoGraph n).arcCount = (n * (n + 1) / 2 - 1) - ∑_{i=2}^n d⁺(vᵢ)`. -/
theorem arcCount_jacoGraph_eq_triangular_sub_one_sub_sum_tail {n : ℕ} (hn : 2 ≤ n) :
    (jacoGraph n).arcCount =
      (n * (n + 1) / 2 - 1) -
        ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
          jacoInfOutDegree (jacoVertex x) := by
  have hadd := arcCount_jacoGraph_add_sum_outDegree n
  have hsplit := sum_jacoInfOutDegree_eq_one_add_sum_tail (Nat.one_le_of_lt hn)
  omega

/-- Repaired second formula over `ℚ` for `2 ≤ n` after isolating `d⁺(v₁) = 1`:
`((jacoGraph n).arcCount : ℚ) = (1 / 2) * n * (n + 1) - 1 - ∑_{i=2}^n d⁺(vᵢ)`. -/
theorem ratCast_arcCount_jacoGraph_eq_sub_one_sub_sum_tail {n : ℕ} (hn : 2 ≤ n) :
    ((jacoGraph n).arcCount : ℚ) =
      (1 / 2 : ℚ) * (n : ℚ) * ((n : ℚ) + 1) - 1 -
        ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
          (jacoInfOutDegree (jacoVertex x) : ℚ) := by
  have hrat := ratCast_arcCount_jacoGraph_eq_sub_sum_outDegree n
  have hsplit :
      (∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℚ)) =
        1 + ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
          (jacoInfOutDegree (jacoVertex x) : ℚ) := by
    exact_mod_cast sum_jacoInfOutDegree_eq_one_add_sum_tail (Nat.one_le_of_lt hn)
  linarith

/-! ### Disproofs of the printed $n(n - 1)$ expressions -/

/-- For every `1 ≤ n`, replacing `n * (n + 1) / 2` by `n * (n - 1) / 2` in the outdegree-sum
formula over `ℤ` undercounts `(jacoGraph n).arcCount` by `n`, so equality never holds. -/
theorem intCast_arcCount_jacoGraph_ne_choose_two_sub_sum_outDegree {n : ℕ} (hn : 1 ≤ n) :
    ((jacoGraph n).arcCount : ℤ) ≠
      (n : ℤ) * ((n : ℤ) - 1) / 2 - ∑ x : Fin n, (jacoInfOutDegree (jacoVertex x) : ℤ) := by
  rw [intCast_arcCount_jacoGraph_eq_sub_sum_outDegree]
  have hshift : (n : ℤ) * ((n : ℤ) + 1) / 2 = (n : ℤ) * ((n : ℤ) - 1) / 2 + (n : ℤ) := by
    rw [show (n : ℤ) * ((n : ℤ) + 1) = (n : ℤ) * ((n : ℤ) - 1) + (n : ℤ) * 2 by ring]
    exact Int.add_mul_ediv_right _ _ (by decide)
  omega

/-- For every `2 ≤ n`, the expression `(1 / 2) * (n * (n - 1) - 1) - ∑_{i=2}^n d⁺(vᵢ)` over `ℚ`
differs from `((jacoGraph n).arcCount : ℚ)` by `n - 1 / 2 > 0`, so equality never holds. -/
theorem ratCast_arcCount_jacoGraph_ne_half_mul_sub_one_sub_sum_tail {n : ℕ} (hn : 2 ≤ n) :
    ((jacoGraph n).arcCount : ℚ) ≠
      (1 / 2 : ℚ) * ((n : ℚ) * ((n : ℚ) - 1) - 1) -
        ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
          (jacoInfOutDegree (jacoVertex x) : ℚ) := by
  rw [ratCast_arcCount_jacoGraph_eq_sub_one_sub_sum_tail hn]
  have hn_rat : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  intro heq
  linarith

/-- For every `2 ≤ n`, the expression `(1 / 2) * n * (n - 1) - 1 - ∑_{i=2}^n d⁺(vᵢ)` over `ℚ`
undercounts `((jacoGraph n).arcCount : ℚ)` by `n`, so equality never holds. -/
theorem ratCast_arcCount_jacoGraph_ne_choose_two_sub_one_sub_sum_tail {n : ℕ} (hn : 2 ≤ n) :
    ((jacoGraph n).arcCount : ℚ) ≠
      (1 / 2 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) - 1 -
        ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ 1 ≤ x.val),
          (jacoInfOutDegree (jacoVertex x) : ℚ) := by
  rw [ratCast_arcCount_jacoGraph_eq_sub_one_sub_sum_tail hn]
  have hn_rat : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  intro heq
  linarith

/-- Concrete specialization at `n = 15` showing that `(15 * (15 - 1)) / 2 - ∑_{i=1}^{15} d⁺(vᵢ)`
does not equal `((jacoGraph 15).arcCount : ℤ)`. -/
theorem intCast_arcCount_jacoGraph_fifteen_ne_choose_two_sub_sum_outDegree :
    ((jacoGraph 15).arcCount : ℤ) ≠
      (15 : ℤ) * ((15 : ℤ) - 1) / 2 - ∑ x : Fin 15, (jacoInfOutDegree (jacoVertex x) : ℤ) :=
  intCast_arcCount_jacoGraph_ne_choose_two_sub_sum_outDegree (by decide)

/-- Concrete specialization at `n = 15` showing that
`(1 / 2) * (15 * (15 - 1) - 1) - ∑_{i=2}^{15} d⁺(vᵢ)` does not equal
`((jacoGraph 15).arcCount : ℚ)`. -/
theorem ratCast_arcCount_jacoGraph_fifteen_ne_half_mul_sub_one_sub_sum_tail :
    ((jacoGraph 15).arcCount : ℚ) ≠
      (1 / 2 : ℚ) * ((15 : ℚ) * ((15 : ℚ) - 1) - 1) -
        ∑ x ∈ (Finset.univ : Finset (Fin 15)).filter (fun x ↦ 1 ≤ x.val),
          (jacoInfOutDegree (jacoVertex x) : ℚ) :=
  ratCast_arcCount_jacoGraph_ne_half_mul_sub_one_sub_sum_tail (by decide)

/-- Concrete specialization at `n = 15` showing that
`(1 / 2) * 15 * (15 - 1) - 1 - ∑_{i=2}^{15} d⁺(vᵢ)` does not equal
`((jacoGraph 15).arcCount : ℚ)`. -/
theorem ratCast_arcCount_jacoGraph_fifteen_ne_choose_two_sub_one_sub_sum_tail :
    ((jacoGraph 15).arcCount : ℚ) ≠
      (1 / 2 : ℚ) * (15 : ℚ) * ((15 : ℚ) - 1) - 1 -
        ∑ x ∈ (Finset.univ : Finset (Fin 15)).filter (fun x ↦ 1 ≤ x.val),
          (jacoInfOutDegree (jacoVertex x) : ℚ) :=
  ratCast_arcCount_jacoGraph_ne_choose_two_sub_one_sub_sum_tail (by decide)

/-! ### Evaluation of $J_{15}(1)$ -/

/-- The finite Jaco graph `jacoGraph 15` has `44` directed arcs. -/
theorem arcCount_jacoGraph_fifteen : (jacoGraph 15).arcCount = 44 :=
  (congrArg (fun r ↦ r.2.2.2.2) (adaptedFisherRow_eq 15)).symm

/-- For `n = 15`, the sum of `jacoInfOutDegree` over `{v₂, ..., v₁₅}` equals `75`. -/
theorem sum_tail_jacoInfOutDegree_fifteen :
    ∑ x ∈ (Finset.univ : Finset (Fin 15)).filter (fun x ↦ 1 ≤ x.val),
      jacoInfOutDegree (jacoVertex x) = 75 := by
  have hadd := arcCount_jacoGraph_add_sum_outDegree 15
  have hsplit := sum_jacoInfOutDegree_eq_one_add_sum_tail (by decide : 1 ≤ 15)
  rw [arcCount_jacoGraph_fifteen, hsplit] at hadd
  omega

/-- Fibonacci decomposition of the tail outdegree sum for `n = 15`:
`∑_{i=2}^{15} d⁺(vᵢ) = fib 1 + 5 * fib 3 + 5 * fib 5 + 3 * fib 7`. -/
theorem sum_tail_jacoInfOutDegree_fifteen_eq_fib :
    ∑ x ∈ (Finset.univ : Finset (Fin 15)).filter (fun x ↦ 1 ≤ x.val),
      jacoInfOutDegree (jacoVertex x) =
        Nat.fib 1 + 5 * Nat.fib 3 + 5 * Nat.fib 5 + 3 * Nat.fib 7 := by
  rw [sum_tail_jacoInfOutDegree_fifteen]
  decide

end Papers.arxiv_1409_0656
