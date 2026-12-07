module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, "A Study on
   Sprout Graphs", arXiv:1403.8109v1, https://arxiv.org/abs/1403.8109. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_8109.StarsAndEdgeJoint
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sprout Weights of Wheel Graphs

This module formalizes Section 5.1 (sprouting of wheel graphs `W_{n+1} = C_n + K_1`, modeled
via `SimpleGraph.wheelGraph n`) from Johan Kok and Naduvath Sudev, *A Study on Sprout Graphs*
(`arXiv:1403.8109v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `Papers.arxiv_1403_8109`:
- `maturityWeight_wheelGraph_eq_add`: splits the maturity weight of `SimpleGraph.wheelGraph n`
  into the rim cycle and spoke star.
- `minMaturityWeight_wheelGraph_eq_add`, `minMaturityWeight_wheelGraph`: exact minimum maturity
  weight `2 * n + (n + 1) ^ 2 / 4` (equivalently `min(C_n) + min(K_{1,n}) + 2`) for `3 ≤ n`.
- `maxMaturityWeight_wheelGraph_eq_add`, `maxMaturityWeight_wheelGraph`: exact maximum maturity
  weight `n ^ 2 / 2 + n * (n + 1) / 2` (equivalently `max(C_n) + max(K_{1,n})`) for `3 ≤ n`.

## Source correspondence

`main.tex` (Section 5.1, lines 575–591):
- Proposition 5.1 (`minMaturityWeight_wheelGraph_eq_add`, `maxMaturityWeight_wheelGraph_eq_add`).

## Formalization Notes

None in Section 5.1 (note that the results hold for all `3 ≤ n`, generalizing `4 ≤ n`).
-/

public section

open Finset Function

namespace Papers.arxiv_1403_8109

section WheelGraphs

private lemma even_mul_succ (k : ℕ) : k * (k + 1) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]

private lemma cycleGraph_sum_degree {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ∑ v ∈ S, (SimpleGraph.cycleGraph n).degree v = 2 * S.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp [SimpleGraph.cycleGraph_degree_three_le, Nat.mul_comm]

private lemma two_le_cutEdgeCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) {A B : Finset (Fin n)}
    (hAB : SimpleGraph.IsBipartition A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    2 ≤ (SimpleGraph.cycleGraph n).cutEdgeCount A B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos := one_le_cutEdgeCount_of_connected SimpleGraph.connected_cycleGraph_add_one hAB hA hB
  have hsum := sum_degree_eq_cut_add_two_mul_induce (SimpleGraph.cycleGraph (m + 1)) hAB
  rw [cycleGraph_sum_degree hn] at hsum; omega

private lemma cutEdgeCount_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) {A B : Finset (Fin n)}
    (hAB : SimpleGraph.IsBipartition A B) :
    (SimpleGraph.cycleGraph n).cutEdgeCount A B ≤ 2 * min A.card B.card := by
  have hL : (SimpleGraph.cycleGraph n).cutEdgeCount A B ≤ 2 * A.card := by
    rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left, ← cycleGraph_sum_degree hn A]
    exact Finset.sum_le_sum fun v _ ↦ by
      rw [← hAB.degreeIn_add_degreeIn v]; exact Nat.le_add_left _ _
  have hR : (SimpleGraph.cycleGraph n).cutEdgeCount A B ≤ 2 * B.card := by
    rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_right, ← cycleGraph_sum_degree hn B]
    exact Finset.sum_le_sum fun v _ ↦ by
      rw [← hAB.degreeIn_add_degreeIn v]; exact Nat.le_add_right _ _
  omega

private lemma sum_two_min_cuts (n : ℕ) :
    ∑ r ∈ Finset.Ico 1 n, 2 * min r (n - r) = n ^ 2 / 2 := by
  have h : ∀ m : ℕ, 2 * ∑ r ∈ Finset.range (m + 1), 2 * min r (m - r) + m % 2 = m ^ 2 := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp; omega
    · have ih_m := ih m (by omega)
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_self, Nat.sub_zero,
        Nat.zero_min, Nat.min_zero, mul_zero]; simp only [add_zero]
      rw [Finset.sum_congr rfl fun x hx ↦ show 2 * min (x + 1) (m + 2 - (x + 1)) =
            2 * min x (m - x) + 2 from by rw [Finset.mem_range] at hx; omega,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        show (m + 2) % 2 = m % 2 by omega]; nlinarith
  have hm := h n
  have hico : ∑ r ∈ Finset.Ico 1 n, 2 * min r (n - r) =
      ∑ r ∈ Finset.range (n + 1), 2 * min r (n - r) := by
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]; simp
  rw [hico]
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · rw [hn0] at hm; omega
  · rw [hn1] at hm
    have : n ^ 2 % 2 = 1 := by rw [show n = 2 * (n / 2) + 1 by omega]; ring_nf; omega
    omega

/-- Maturity weight of `SimpleGraph.wheelGraph n` splits additively into the rim cycle
`SimpleGraph.cycleGraph n` and the spoke star `SimpleGraph.starGraph (none : Option (Fin n))`. -/
theorem maturityWeight_wheelGraph_eq_add (n : ℕ) (f : IndexPattern (Option (Fin n))) :
    maturityWeight (SimpleGraph.wheelGraph n) f =
      maturityWeight (SimpleGraph.cycleGraph n)
          ((⟨some, Option.some_injective _⟩ : Fin n ↪ Option (Fin n)).trans f) +
        maturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) f := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset,
    maturityWeight_eq_sum_edgeFinset]
  let ER : Finset (Sym2 (Option (Fin n))) := (SimpleGraph.cycleGraph n).edgeFinset.map
    ⟨Sym2.map some, Sym2.map.injective (Option.some_injective _)⟩
  let ES := (SimpleGraph.starGraph (none : Option (Fin n))).edgeFinset
  have hunion : (SimpleGraph.wheelGraph n).edgeFinset = ER ∪ ES := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, Sym2.exists, ER, ES]
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · simp [SimpleGraph.wheelGraph_adj_none_some, SimpleGraph.starGraph_adj]
    · simp [SimpleGraph.wheelGraph_adj_some_none, SimpleGraph.starGraph_adj]
    · simp only [SimpleGraph.wheelGraph_adj_some_some, SimpleGraph.starGraph_adj, ne_eq,
        reduceCtorEq, or_false]
      refine ⟨fun h ↦ Or.inl ⟨i, j, h, rfl⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, _, hab, heq⟩ | ⟨_, h⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [obtain ⟨rfl, rfl⟩ := And.intro (Option.some.inj h1) (Option.some.inj h2);
           obtain ⟨rfl, rfl⟩ := And.intro (Option.some.inj h1) (Option.some.inj h2)] <;>
          first | exact hab | exact hab.symm
      · cases h
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      simp only [Finset.mem_map, Sym2.exists, ER, ES, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at h1 h2
      rcases h1 with ⟨_, _, _, rfl⟩; simp [SimpleGraph.starGraph_adj] at h2), Finset.sum_map]
  congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
    induction e using Sym2.ind with | _ _ _ => simp [edgeWeight_mk, arcWeight_def]

private lemma cutEdgeCount_wheelGraph_eq_add (n : ℕ) (A B : Finset (Option (Fin n))) :
    (SimpleGraph.wheelGraph n).cutEdgeCount A B =
      (SimpleGraph.cycleGraph n).cutEdgeCount
          (A.preimage some (Option.some_injective _).injOn)
          (B.preimage some (Option.some_injective _).injOn) +
        (SimpleGraph.starGraph (none : Option (Fin n))).cutEdgeCount A B := by
  rw [SimpleGraph.cutEdgeCount_def, SimpleGraph.cutEdgeCount_def, SimpleGraph.cutEdgeCount_def]
  let fP : (Fin n × Fin n) ↪ (Option (Fin n) × Option (Fin n)) :=
    ⟨Prod.map some some, (Option.some_injective _).prodMap (Option.some_injective _)⟩
  let IR := ((SimpleGraph.cycleGraph n).interedges
    (A.preimage some (Option.some_injective _).injOn)
    (B.preimage some (Option.some_injective _).injOn)).map fP
  let IS := (SimpleGraph.starGraph (none : Option (Fin n))).interedges A B
  have hunion : (SimpleGraph.wheelGraph n).interedges A B = IR ∪ IS := by
    ext ⟨x, y⟩; simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union, Finset.mem_map,
      Prod.exists, Finset.mem_preimage, fP, IR, IS, Function.Embedding.coeFn_mk, Prod.map_apply,
      Prod.mk.injEq]
    rcases x with _ | i <;> rcases y with _ | j <;>
      simp [SimpleGraph.wheelGraph_adj_none_some, SimpleGraph.wheelGraph_adj_some_none,
        SimpleGraph.wheelGraph_adj_some_some, SimpleGraph.starGraph_adj]
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ by
      simp only [Finset.mem_map, Prod.exists, SimpleGraph.mem_interedges_iff, fP, IR, IS,
        Function.Embedding.coeFn_mk, Prod.map_apply] at h1 h2
      rcases h1 with ⟨_, _, _, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [SimpleGraph.starGraph_adj] at h2), Finset.card_map]

private lemma wheelGraph_cut_sum_eq {n : ℕ}
    (f : Option (Fin n) ≃ Fin (Fintype.card (Option (Fin n)))) :
    maturityWeight (SimpleGraph.wheelGraph n) (toIndexPattern f) =
      (∑ m : Fin n, (SimpleGraph.cycleGraph n).cutEdgeCount
        (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
        (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ))) +
        maturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) (toIndexPattern f) := by
  classical
  rw [maturityWeight_eq_sum_cutEdgeCount, maturityWeight_eq_sum_cutEdgeCount]
  have hterm : ∀ m : Fin (Fintype.card (Option (Fin n)) - 1),
      (SimpleGraph.wheelGraph n).cutEdgeCount (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ m.val)
        (Finset.univ.filter fun v ↦ m.val < (f v : ℕ)) =
        (SimpleGraph.cycleGraph n).cutEdgeCount
          (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
          (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ)) +
        (SimpleGraph.starGraph (none : Option (Fin n))).cutEdgeCount
          (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ m.val)
          (Finset.univ.filter fun v ↦ m.val < (f v : ℕ)) := fun m ↦ by
    rw [cutEdgeCount_wheelGraph_eq_add]; congr 2 <;> ext i <;> simp
  rw [Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_add_distrib]; congr 1
  exact Finset.sum_bij (fun m _ ↦ ⟨m.val, by have := m.isLt; simp at this; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun m _ ↦ ⟨⟨m.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma wheel_cut_cards {n : ℕ}
    (f : Option (Fin n) ≃ Fin (Fintype.card (Option (Fin n)))) (m : Fin n) :
    let L := Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val
    let R := Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ)
    SimpleGraph.IsBipartition L R ∧
      L.card = (if m.val < (f none : ℕ) then m.val + 1 else m.val) ∧
      R.card = (if m.val < (f none : ℕ) then n - (m.val + 1) else n - m.val) := by
  intro L R
  have hbip : SimpleGraph.IsBipartition L R := ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
    by ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
       exact iff_true_intro (le_or_gt _ _)⟩
  have htot := card_filter_le_eq f (k := m.val)
    (by simp only [Fintype.card_option, Fintype.card_fin]; exact Nat.lt_succ_of_lt m.isLt)
  let L0 := Finset.univ.filter fun v : Option (Fin n) ↦ (f v : ℕ) ≤ m.val
  have hc : L.card = (L0.erase none).card := by
    rw [← Finset.card_map ⟨some, Option.some_injective _⟩]; congr 1; ext x; cases x <;> simp [L, L0]
  have hL : L.card = if m.val < (f none : ℕ) then m.val + 1 else m.val := by
    by_cases hmk : m.val < (f none : ℕ)
    · rw [Finset.erase_eq_of_notMem (by
        simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and]; omega), htot] at hc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmk h]; exact hc
    · rw [Finset.card_erase_of_mem (by
        simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and]; omega), htot] at hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk]; exact hc
  have hs := hbip.card_add_card; simp only [Fintype.card_fin] at hs
  refine ⟨hbip, hL, ?_⟩; rw [hL] at hs; split_ifs at hs ⊢ <;> omega

private noncomputable def wheelMinEquiv (n : ℕ) :
    Option (Fin n) ≃ Fin (Fintype.card (Option (Fin n))) :=
  let g : Option (Fin n) → Fin (n + 1)
    | none => ⟨n / 2, by omega⟩
    | some i => ⟨if i.val < n / 2 then i.val else i.val + 1, by split_ifs <;> omega⟩
  (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x y h ↦ by
    have hv := congrArg Fin.val h
    rcases x with _ | i <;> rcases y with _ | j <;> dsimp [g] at hv <;>
      first | rfl | (split_ifs at hv <;> omega) |
        exact congrArg some (Fin.ext (by split_ifs at hv <;> omega)), by simp⟩)).trans
    (finCongr (by simp))

private lemma wheelMinEquiv_cycle_weight {n : ℕ} (hn : 3 ≤ n) :
    maturityWeight (SimpleGraph.cycleGraph n)
      ((⟨some, Option.some_injective _⟩ : Fin n ↪ Option (Fin n)).trans
        (toIndexPattern (wheelMinEquiv n))) = 2 * n := by
  classical
  have : NeZero n := ⟨by omega⟩
  let g := (⟨some, Option.some_injective _⟩ : Fin n ↪ Option (Fin n)).trans
    (toIndexPattern (wheelMinEquiv n))
  have hg : ∀ i : Fin n, g i = if i.val < n / 2 then i.val + 1 else i.val + 2 := fun i ↦ by
    change (wheelMinEquiv n (some i) : ℕ) + 1 = _; dsimp [wheelMinEquiv]; split_ifs <;> omega
  have hsum_edge : ∑ e ∈ (SimpleGraph.cycleGraph n).edgeFinset, edgeWeight g e =
      ∑ i : Fin n, edgeWeight g s(i, i + 1) := (Finset.sum_bij (fun i _ ↦ s(i, i + 1))
    (fun i _ ↦ (SimpleGraph.cycleGraph n).mem_edgeFinset.mpr (SimpleGraph.cycleGraph_adj'.mpr
      (.inr (by dsimp; rw [add_sub_cancel_left]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]))))
    (fun i _ j _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hv := congrArg Fin.val (show j + (1 + 1) - j = j - j by rw [← add_assoc, ← h1, h2])
        rw [add_sub_cancel_left, sub_self] at hv
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)] at hv)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rcases SimpleGraph.cycleGraph_adj'.mp ((SimpleGraph.cycleGraph n).mem_edgeFinset.mp he) with
        h | h
      · have huv : u - v = 1 := Fin.ext (by
          simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]; exact h)
        exact ⟨v, Finset.mem_univ _, by rw [eq_add_of_sub_eq huv, add_comm, Sym2.eq_swap]⟩
      · have hvu : v - u = 1 := Fin.ext (by
          simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]; exact h)
        exact ⟨u, Finset.mem_univ _, by rw [eq_add_of_sub_eq hvu, add_comm]⟩) (fun _ _ ↦ rfl)).symm
  let mkF : ℕ → Fin n := fun i ↦ ⟨i % n, Nat.mod_lt i (by omega)⟩
  have hrange : ∑ i : Fin n, edgeWeight g s(i, i + 1) =
      (∑ i ∈ Finset.range (n - 1), edgeWeight g s(mkF i, mkF i + 1)) +
        edgeWeight g s(mkF (n - 1), mkF (n - 1) + 1) := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [show mkF i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]).trans
      (Fin.sum_univ_eq_sum_range (fun i ↦ edgeWeight g s(mkF i, mkF i + 1)) n)
  rw [maturityWeight_eq_sum_edgeFinset, hsum_edge, hrange,
    Finset.sum_congr rfl fun i hi ↦ show edgeWeight g s(mkF i, mkF i + 1) =
        1 + if i + 1 = n / 2 then 1 else 0 from by
      rw [Finset.mem_range] at hi; simp only [edgeWeight_mk, arcWeight_def, hg, mkF,
        Nat.mod_eq_of_lt (by omega : i < n), show ((⟨i, by omega⟩ : Fin n) + 1).val = i + 1 from
          by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : i + 1 < n)]]; split_ifs <;> omega,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.sum_eq_single (n / 2 - 1)
      (fun i _ hi ↦ by simp only [ite_eq_right_iff]; intro h; exact absurd (by omega) hi)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  have hlast : edgeWeight g s(mkF (n - 1), mkF (n - 1) + 1) = n := by
    have : mkF (n - 1) + 1 = ⟨0, by omega⟩ := Fin.ext (by
      simp [mkF, Fin.val_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel (by omega : 1 ≤ n)])
    rw [this]; simp only [edgeWeight_mk, arcWeight_def, hg, mkF,
      Nat.mod_eq_of_lt (by omega : n - 1 < n)]; split_ifs <;> omega
  simp only [show n / 2 - 1 + 1 = n / 2 by omega, ↓reduceIte, hlast]; omega

/-- Minimum maturity weight of the wheel graph `W_{n+1}` (`SimpleGraph.wheelGraph n`) for
`3 ≤ n`: `minMaturityWeight (cycleGraph n) + minMaturityWeight (starGraph none) + 2`. -/
theorem minMaturityWeight_wheelGraph_eq_add {n : ℕ} (hn : 3 ≤ n) :
    minMaturityWeight (SimpleGraph.wheelGraph n) =
      minMaturityWeight (SimpleGraph.cycleGraph n) +
        minMaturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) + 2 := by
  apply le_antisymm
  · refine (minMaturityWeight_le _ (wheelMinEquiv n)).trans_eq ?_
    have hstar : maturityWeight (SimpleGraph.starGraph (none : Option (Fin n)))
        (toIndexPattern (wheelMinEquiv n)) =
        minMaturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) := by
      have hval : (wheelMinEquiv n none : ℕ) + 1 = n / 2 + 1 := rfl
      have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
      rcases Nat.even_or_odd n with hev | hodd
      · rw [eq_minMaturityWeight_starGraph_iff_even (none : Option (Fin n))
          (by simpa [hcard] using hev)]
        simp [hcard, hval]; omega
      · rw [eq_minMaturityWeight_starGraph_iff_odd (none : Option (Fin n))
          (by simpa [hcard] using hodd)]
        simp [hcard, hval]; omega
    rw [maturityWeight_wheelGraph_eq_add, wheelMinEquiv_cycle_weight hn, hstar,
      minMaturityWeight_cycleGraph hn]; omega
  · rw [le_minMaturityWeight_iff]; intro f
    rw [wheelGraph_cut_sum_eq f, minMaturityWeight_cycleGraph hn, minMaturityWeight_starGraph_none]
    have hk : (f none : ℕ) ≤ n := by
      have := (f none).isLt; simp only [Fintype.card_option, Fintype.card_fin] at this; omega
    by_cases hk0 : (f none : ℕ) = 0 ∨ (f none : ℕ) = n
    · have hstar_ge : (n + 1) ^ 2 / 4 + 2 ≤
          maturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) (toIndexPattern f) := by
        have hmw := maturityWeight_starGraph (none : Option (Fin n)) f
        rw [show Fintype.card (Option (Fin n)) - 1 = n by simp] at hmw
        have : 2 * (n * (n + 1) / 2) = n * (n + 1) := by have := even_mul_succ n; omega
        have : 4 * ((n + 1) ^ 2 / 4) ≤ (n + 1) ^ 2 := Nat.mul_div_le _ 4
        have : 4 * ((n + 1) ^ 2 / 4 + 2) ≤ 4 * (n * (n + 1) / 2) := by nlinarith
        rcases hk0 with h0 | hn0 <;> [rw [h0] at hmw; rw [hn0] at hmw] <;>
          simp only [Nat.sub_zero, Nat.sub_self, zero_mul, Nat.zero_div, zero_add,
            add_zero] at hmw <;> omega
      let bad : Fin n := if (f none : ℕ) = 0 then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩
      have hsum_er : 2 * (n - 1) = ∑ _m ∈ Finset.univ.erase bad, 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
          smul_eq_mul, Nat.mul_comm]
      have hterm_le : ∑ _m ∈ Finset.univ.erase bad, 2 ≤
          ∑ m ∈ Finset.univ.erase bad, (SimpleGraph.cycleGraph n).cutEdgeCount
            (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
            (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1
        obtain ⟨hbip, hL, hR⟩ := wheel_cut_cards f m; have hmlt := m.isLt
        refine two_le_cutEdgeCount_cycleGraph hn hbip (Finset.card_pos.mp ?_)
          (Finset.card_pos.mp ?_)
        · rcases hk0 with h0 | hn0
          · have : m.val ≠ 0 := by simpa [bad, h0] using hne
            rw [hL, h0]; split_ifs <;> omega
          · have : m.val ≠ n - 1 := by simpa [bad, show (f none : ℕ) ≠ 0 by omega] using hne
            rw [hL, hn0]; split_ifs; omega
        · rcases hk0 with h0 | hn0
          · have : m.val ≠ 0 := by simpa [bad, h0] using hne
            rw [hR, h0]; split_ifs <;> omega
          · have : m.val ≠ n - 1 := by simpa [bad, show (f none : ℕ) ≠ 0 by omega] using hne
            rw [hR, hn0]; split_ifs; omega
      have hcyc_ge : 2 * (n - 1) ≤ ∑ m : Fin n, (SimpleGraph.cycleGraph n).cutEdgeCount
          (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
          (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ)) :=
        hsum_er ▸ hterm_le.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      omega
    · have hstar_ge : (n + 1) ^ 2 / 4 ≤
          maturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) (toIndexPattern f) := by
        simpa [minMaturityWeight_starGraph_none] using
          minMaturityWeight_le (SimpleGraph.starGraph (none : Option (Fin n))) f
      have hcyc_ge : 2 * n ≤ ∑ m : Fin n, (SimpleGraph.cycleGraph n).cutEdgeCount
          (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
          (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ)) :=
        (by simp [Nat.mul_comm] : 2 * n = ∑ _m : Fin n, 2) ▸ Finset.sum_le_sum fun m _ ↦ by
          obtain ⟨hbip, hL, hR⟩ := wheel_cut_cards f m
          exact two_le_cutEdgeCount_cycleGraph hn hbip
            (Finset.card_pos.mp (by rw [hL]; split_ifs <;> omega))
            (Finset.card_pos.mp (by rw [hR]; split_ifs <;> omega))
      omega

/-- Closed form for `minMaturityWeight (SimpleGraph.wheelGraph n)` when `3 ≤ n`:
`2 * n + (n + 1) ^ 2 / 4`. -/
theorem minMaturityWeight_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    minMaturityWeight (SimpleGraph.wheelGraph n) = 2 * n + (n + 1) ^ 2 / 4 := by
  rw [minMaturityWeight_wheelGraph_eq_add hn, minMaturityWeight_cycleGraph hn,
    minMaturityWeight_starGraph_none]; omega

/-- Maximum maturity weight of the wheel graph `W_{n+1}` (`SimpleGraph.wheelGraph n`) for
`3 ≤ n`: `maxMaturityWeight (cycleGraph n) + maxMaturityWeight (starGraph none)`. -/
theorem maxMaturityWeight_wheelGraph_eq_add {n : ℕ} (hn : 3 ≤ n) :
    maxMaturityWeight (SimpleGraph.wheelGraph n) =
      maxMaturityWeight (SimpleGraph.cycleGraph n) +
        maxMaturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) := by
  apply le_antisymm
  · rw [maxMaturityWeight_le_iff]; intro f
    rw [wheelGraph_cut_sum_eq f, (maxMaturityWeight_cycleGraph hn).1,
      maxMaturityWeight_starGraph_none]
    set k := (f none : ℕ)
    have hk : k ≤ n := by
      have := (f none).isLt; simp only [Fintype.card_option, Fintype.card_fin] at this; omega
    have hshift : ∀ q ≤ n, ∑ r ∈ Finset.range n, 2 * min (if r < q then r + 1 else r)
        (if r < q then n - (r + 1) else n - r) =
        (∑ r ∈ Finset.Ico 1 n, 2 * min r (n - r)) + 2 * min q (n - q) := by
      intro q; induction q with
      | zero => intro _; simp [← Nat.Ico_zero_eq_range,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
      | succ q ih =>
        intro hqn; have := ih (by omega); have hqm : q ∈ Finset.range n := Finset.mem_range.mpr hqn
        have heq : ∑ r ∈ (Finset.range n).erase q, 2 * min (if r < q + 1 then r + 1 else r)
            (if r < q + 1 then n - (r + 1) else n - r) =
            ∑ r ∈ (Finset.range n).erase q, 2 * min (if r < q then r + 1 else r)
              (if r < q then n - (r + 1) else n - r) := Finset.sum_congr rfl fun r hr ↦ by
          have := (Finset.mem_erase.mp hr).1
          by_cases hrq : r < q <;> simp [hrq, show r < q + 1 ↔ r < q by omega]
        have h1 := Finset.sum_erase_add (Finset.range n) (fun r ↦ 2 * min (if r < q + 1 then r + 1
          else r) (if r < q + 1 then n - (r + 1) else n - r)) hqm
        have h2 := Finset.sum_erase_add (Finset.range n) (fun r ↦ 2 * min (if r < q then r + 1
          else r) (if r < q then n - (r + 1) else n - r)) hqm
        simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl] at h1 h2; omega
    have hcyc_le : ∑ m : Fin n, (SimpleGraph.cycleGraph n).cutEdgeCount
          (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
          (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ)) ≤
        n ^ 2 / 2 + 2 * min k (n - k) := by
      calc ∑ m : Fin n, (SimpleGraph.cycleGraph n).cutEdgeCount
              (Finset.univ.filter fun i : Fin n ↦ (f (some i) : ℕ) ≤ m.val)
              (Finset.univ.filter fun i : Fin n ↦ m.val < (f (some i) : ℕ))
          ≤ ∑ m : Fin n, 2 * min (if m.val < k then m.val + 1 else m.val)
              (if m.val < k then n - (m.val + 1) else n - m.val) :=
            Finset.sum_le_sum fun m _ ↦ by
              obtain ⟨hbip, hL, hR⟩ := wheel_cut_cards f m
              exact (cutEdgeCount_cycleGraph_le hn hbip).trans_eq (by rw [hL, hR])
        _ = ∑ m ∈ Finset.range n, 2 * min (if m < k then m + 1 else m)
              (if m < k then n - (m + 1) else n - m) :=
            Fin.sum_univ_eq_sum_range (fun m ↦ 2 * min (if m < k then m + 1 else m)
              (if m < k then n - (m + 1) else n - m)) n
        _ = n ^ 2 / 2 + 2 * min k (n - k) := by rw [hshift k hk, sum_two_min_cuts n]
    have hstar_eq : maturityWeight (SimpleGraph.starGraph (none : Option (Fin n)))
        (toIndexPattern f) + k * (n - k) = n * (n + 1) / 2 := by
      have hmw := maturityWeight_starGraph (none : Option (Fin n)) f
      rw [show Fintype.card (Option (Fin n)) - 1 = n by simp] at hmw
      have := even_mul_succ k; have := even_mul_succ (n - k); have := even_mul_succ n
      have : k * (k + 1) + (n - k) * (n - k + 1) + 2 * (k * (n - k)) = n * (n + 1) := by
        zify [hk]; ring
      change maturityWeight (SimpleGraph.starGraph (none : Option (Fin n))) (toIndexPattern f) =
        k * (k + 1) / 2 + (n - k) * (n - k + 1) / 2 at hmw; omega
    have hgap : 2 * min k (n - k) ≤ k * (n - k) := by
      rcases lt_trichotomy k 2 with hk2 | hk2 | hk2
      · rcases Nat.eq_zero_or_pos k with hk0 | _ <;>
          [simp [hk0]; (rw [show k = 1 by omega]; have := min_le_right 1 (n - 1); omega)]
      · rw [hk2]; have := min_le_right 2 (n - 2); omega
      · have := min_le_right k (n - k); have : 2 * (n - k) ≤ k * (n - k) := by nlinarith
        omega
    omega
  · let e := pathCycleMaxPerm n
    let gFun : Option (Fin n) → Fin (n + 1)
      | none => 0
      | some i => ⟨(e i).val + 1, by have := (e i).isLt; omega⟩
    let f : Option (Fin n) ≃ Fin (Fintype.card (Option (Fin n))) :=
      (Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨fun x y h ↦ by
        cases x <;> cases y <;> simp only [gFun, Fin.ext_iff, Fin.val_zero] at h <;>
          first | rfl | omega | exact congrArg some (e.injective (Fin.ext (by omega))),
        by simp⟩)).trans (finCongr (by simp))
    refine le_trans (le_of_eq ?_) (le_maxMaturityWeight (SimpleGraph.wheelGraph n) f)
    rw [maturityWeight_wheelGraph_eq_add, (maxMaturityWeight_cycleGraph hn).1,
      maxMaturityWeight_starGraph_none,
      show (⟨some, Option.some_injective _⟩ : Fin n ↪ Option (Fin n)).trans (toIndexPattern f) =
        shiftIndexPattern (toIndexPattern (e.trans (finCongr (Fintype.card_fin n).symm))) 1 from
        by ext i; simp [f, gFun, toIndexPattern_apply],
      maturityWeight_shiftIndexPattern, maturityWeight_cycleGraph_pathCycleMaxPerm hn,
      maturityWeight_starGraph, show (f none : ℕ) = 0 by simp [f, gFun],
      show Fintype.card (Option (Fin n)) - 1 = n by simp]; simp

/-- Closed form for `maxMaturityWeight (SimpleGraph.wheelGraph n)` when `3 ≤ n`:
`n ^ 2 / 2 + n * (n + 1) / 2`. -/
theorem maxMaturityWeight_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    maxMaturityWeight (SimpleGraph.wheelGraph n) = n ^ 2 / 2 + n * (n + 1) / 2 := by
  rw [maxMaturityWeight_wheelGraph_eq_add hn, (maxMaturityWeight_cycleGraph hn).1,
    maxMaturityWeight_starGraph_none]

end WheelGraphs

end Papers.arxiv_1403_8109
