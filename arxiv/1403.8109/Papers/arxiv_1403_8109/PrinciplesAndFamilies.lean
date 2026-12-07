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

public import Papers.arxiv_1403_8109.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Data.Fin.Basic

/-!
# Arc-Weight Principles and Complete, Path, and Cycle Sprout Families

This module formalizes Section 3, Sections 4.1–4.3, and the disproof of Open Problem 6.1 from
Johan Kok and Naduvath Sudev, *A Study on Sprout Graphs* (`arXiv:1403.8109v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complement duality and unit-time characterization** (Section 3): complement maturity-weight
   additivity (`maturityWeight_add_compl_eq_top`), extremal min/max duality
   (`maturityWeight_compl_eq_min_iff_eq_max`, `maturityWeight_compl_eq_max_iff_eq_min`,
   `compl_min_max_maturityWeight`), unit-time characterization
   (`maturityWeight_eq_min_of_sproutTimeLine_eq_zero_one`), the connected path characterization
   (`minMaturityWeight_eq_card_edgeFinset_iff_nonempty_iso_pathGraph`), and the disproof of
   Open Problem 6.1 (`exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight`,
   `not_patternConjecture`).
2. **Complete graphs `K_n`** (Section 4.1): repaired maturity-weight formula
   (`maturityWeight_completeGraph_toIndexPattern`, `maturityWeight_top_eq_choose`), unique adult
   and initiator vertices (`existsUnique_adult_initiator_completeGraph`), and the complete-graph
   upper bound (`maxMaturityWeight_le_completeGraph`).
3. **Paths `P_n`** (Section 4.2): minimum and repaired maximum maturity weights
   (`minMaturityWeight_pathGraph`, `maxMaturityWeight_pathGraph`) achieved by the spiral
   permutation `pathCycleMaxPerm`, strict separation for `n ≥ 3` (`pathGraph_min_lt_max`), and
   Zan'e's theorem (`minMaturityWeight_eq_sInf_iff_nonempty_iso_pathGraph`).
4. **Cycles `C_n`** (Section 4.3): minimum and repaired maximum maturity weights
   (`minMaturityWeight_cycleGraph`, `maxMaturityWeight_cycleGraph`), strict separation for
   `n ≥ 4` (`cycleGraph_min_lt_max`), and equal-timeline counterexample
   (`exists_same_sproutTimeLine_ne_maturityWeight`).

## Main declarations

In `Papers.arxiv_1403_8109`: `maturityWeight_add_compl_eq_top`,
`maturityWeight_compl_eq_min_iff_eq_max`, `maturityWeight_compl_eq_max_iff_eq_min`,
`compl_min_max_maturityWeight`, `maturityWeight_eq_min_of_sproutTimeLine_eq_zero_one`,
`minMaturityWeight_eq_card_edgeFinset_iff_nonempty_iso_pathGraph`,
`exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight`,
`not_patternConjecture`, `exists_same_sproutTimeLine_ne_maturityWeight`,
`maturityWeight_completeGraph_toIndexPattern`, `maturityWeight_top_eq_choose`,
`minMaturityWeight_completeGraph`, `maxMaturityWeight_completeGraph`,
`existsUnique_adult_initiator_completeGraph`, `maxMaturityWeight_le_completeGraph`,
`pathGraph_card_edgeFinset`, `minMaturityWeight_pathGraph`, `pathCycleMaxPerm`,
`maxMaturityWeight_pathGraph`, `pathGraph_min_lt_max`,
`minMaturityWeight_eq_sInf_iff_nonempty_iso_pathGraph`, `cycleGraph_card_edgeFinset`,
`minMaturityWeight_cycleGraph`, `maxMaturityWeight_cycleGraph`, `cycleGraph_min_lt_max`.

## Source correspondence

`main.tex`:
- Section 3 (lines 238–254): complement duality (`compl_min_max_maturityWeight`), `\label{Lem-3.2}`
  (`maturityWeight_eq_min_of_sproutTimeLine_eq_zero_one`), and connected path remark
  (`minMaturityWeight_eq_card_edgeFinset_iff_nonempty_iso_pathGraph`).
- Section 6 (line 616): Open Problem 6.1 disproof
  (`exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight`).
- Section 4.1 (lines 263–282): repaired `\label{Prop-3.1}`
  (`maturityWeight_completeGraph_toIndexPattern`), `\label{Cor-4.2a}`
  (`existsUnique_adult_initiator_completeGraph`), and complete-graph bound
  (`maxMaturityWeight_le_completeGraph`).
- Section 4.2 (lines 286–318): `\label{Prop-3.4}` repaired (`minMaturityWeight_pathGraph`,
  `maxMaturityWeight_pathGraph`), separation (`pathGraph_min_lt_max`), and `\label{Thm-3.6}`
  (`minMaturityWeight_eq_sInf_iff_nonempty_iso_pathGraph`).
- Section 4.3 (lines 323–343): `\label{Prop-4.7}` repaired (`minMaturityWeight_cycleGraph`,
  `maxMaturityWeight_cycleGraph`), separation (`cycleGraph_min_lt_max`), and equal-timeline
  counterexample (`exists_same_sproutTimeLine_ne_maturityWeight`).

## Formalization Notes

- Repaired `\label{Prop-3.1}` (`main.tex` line 264): the middle expression
  `∑ j, ∑ i, (n - i)` evaluates to `5` on `K_3`, whereas the third expression
  `∑ j, ∑ i, i = (n + 1).choose 3` equals the actual maturity weight `4`.
- Repaired `\label{Prop-3.4}`(ii) (`main.tex` line 287): the paper's formula
  `∑ i=0^{⌈n/2⌉ - 2} (2n - 3 - 4i)` evaluates to `0` on `P_2` and `5` on `P_4`, missing the
  actual maxima `1` and `7`; the exact maximum for `n ≥ 2` is `n ^ 2 / 2 - 1`.
- Repaired `\label{Prop-4.7}`(ii) (`main.tex` line 324): inherits the path-maximum discrepancy
  (`6` vs `8` on `C_4`); the exact maximum for `n ≥ 3` is `n ^ 2 / 2`.
- Disproved Problem 6.1 (`main.tex` line 616): on `P_6`, distinct patterns give `{0, 1, 2} ⊂
  {0, 1, 2, 3}` with maturity weights `9 > 7`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_1403_8109

section Helpers

private lemma card_filter_le_of_equiv {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) (k : Fin (Fintype.card V - 1)) :
    (Finset.univ.filter fun v : V ↦ (f v : ℕ) ≤ k.val).card = k.val + 1 := by
  have hbij : (Finset.univ.filter fun v : V ↦ (f v : ℕ) ≤ k.val).card =
      (Finset.Icc 0 k.val).card := by
    refine Finset.card_bij (fun v _ ↦ (f v : ℕ)) ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_filter] at hv; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hv.2⟩
    · intro u _ v _ huv; exact f.injective (Fin.ext huv)
    · intro m hm; rw [Finset.mem_Icc] at hm
      have hm_lt : m < Fintype.card V := by have := k.isLt; omega
      refine ⟨f.symm ⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
        simp [hm.2]
  rw [hbij, Nat.card_Icc]; omega

private lemma card_filter_lt_of_equiv {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) (k : Fin (Fintype.card V - 1)) :
    (Finset.univ.filter fun v : V ↦ k.val < (f v : ℕ)).card = Fintype.card V - (k.val + 1) := by
  classical
  have htot := (isBipartition_cut_filter f k.val).card_add_card
  rw [card_filter_le_of_equiv f k] at htot; omega

private lemma cutEdgeCount_le_mul_card_of_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    (X Y : Finset V) :
    G.cutEdgeCount X Y ≤ d * X.card ∧ G.cutEdgeCount X Y ≤ d * Y.card := by
  have hside : ∀ A B : Finset V, G.cutEdgeCount A B ≤ d * A.card := fun A B ↦ by
    rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left]
    calc ∑ v ∈ A, G.degreeIn B v
        ≤ ∑ v ∈ A, G.degree v := Finset.sum_le_sum fun v _ ↦ by
          rw [← G.degreeIn_univ v]; exact G.degreeIn_mono_set (Finset.subset_univ B) v
      _ ≤ ∑ _ ∈ A, d := Finset.sum_le_sum fun v _ ↦ hd v
      _ = d * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hside X Y, (G.cutEdgeCount_comm X Y).symm ▸ hside Y X⟩

private lemma degree_eq_two_of_cutEdgeCount_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v, G.degree v ≤ 2)
    {X Y : Finset V} (heq : G.cutEdgeCount X Y = 2 * X.card) {v : V} (hv : v ∈ X) :
    G.degree v = 2 := by
  rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left] at heq
  have hsum : ∑ u ∈ X, G.degreeIn Y u = ∑ _ ∈ X, 2 := by
    rw [heq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ u ∈ X, G.degreeIn Y u ≤ 2 := fun u _ ↦
    (G.degreeIn_univ u ▸ G.degreeIn_mono_set (Finset.subset_univ Y) u).trans (hd u)
  have hdegIn : G.degreeIn Y v = 2 := (Finset.sum_eq_sum_iff_of_le hle).mp hsum v hv
  have h1 : G.degreeIn Y v ≤ G.degree v :=
    G.degreeIn_univ v ▸ G.degreeIn_mono_set (Finset.subset_univ Y) v
  have h2 := hd v; omega

end Helpers

/-! ### 1. Complement Duality, Unit-Time Characterization, and Pattern Disproof -/

section ComplementAndPrinciples

/-- Complement additivity: the maturity weights of `G` and `Gᶜ` under any index pattern `f` sum
to the maturity weight of the complete graph `⊤` under `f`. -/
theorem maturityWeight_add_compl_eq_top {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) :
    maturityWeight G f + maturityWeight Gᶜ f = maturityWeight (⊤ : SimpleGraph V) f := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset,
    maturityWeight_eq_sum_edgeFinset]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]; intro e heG heGc
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at heG heGc
    exact (SimpleGraph.compl_adj G u v).mp heGc |>.2 heG
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.compl_adj, SimpleGraph.top_adj]
    by_cases huv : G.Adj u v
    · exact ⟨fun _ ↦ huv.ne, fun _ ↦ Or.inl huv⟩
    · exact ⟨fun h ↦ h.elim (absurd · huv) And.left, fun hne ↦ Or.inr ⟨hne, huv⟩⟩
  rw [← Finset.sum_union hdisj, hunion]

/-- Any two standard index patterns assign the same maturity weight to the complete graph `⊤`. -/
theorem maturityWeight_top_eq_of_equiv {V : Type*} [Fintype V]
    (f₁ f₂ : V ≃ Fin (Fintype.card V)) :
    maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f₁) =
      maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f₂) := by
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := f₁.trans f₂.symm
      map_rel_iff' := by intro u v; simp [SimpleGraph.top_adj] }
  have hcomp : φ.toEquiv.toEmbedding.trans (toIndexPattern f₂) = toIndexPattern f₁ := by
    ext v; simp [φ, toIndexPattern_apply]
  rw [← hcomp]; exact maturityWeight_comp_iso φ (toIndexPattern f₂)

/-- A standard index pattern achieves the maximum maturity weight of `Gᶜ` if and only if it
achieves the minimum maturity weight of `G`. -/
theorem maturityWeight_compl_eq_max_iff_eq_min {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight Gᶜ (toIndexPattern f) = maxMaturityWeight Gᶜ ↔
      maturityWeight G (toIndexPattern f) = minMaturityWeight G := by
  have hsum : ∀ g : V ≃ Fin (Fintype.card V),
      maturityWeight G (toIndexPattern g) + maturityWeight Gᶜ (toIndexPattern g) =
        maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f) := fun g ↦ by
    rw [maturityWeight_add_compl_eq_top, maturityWeight_top_eq_of_equiv g f]
  constructor
  · intro hf
    refine le_antisymm ?_ (minMaturityWeight_le G f)
    rw [le_minMaturityWeight_iff]; intro g
    have hle : maturityWeight Gᶜ (toIndexPattern g) ≤ maturityWeight Gᶜ (toIndexPattern f) :=
      hf ▸ le_maxMaturityWeight Gᶜ g
    have hgf := hsum g; have hff := hsum f; omega
  · intro hf
    refine le_antisymm (le_maxMaturityWeight Gᶜ f) ?_
    rw [maxMaturityWeight_le_iff]; intro g
    have hle : maturityWeight G (toIndexPattern f) ≤ maturityWeight G (toIndexPattern g) :=
      hf ▸ minMaturityWeight_le G g
    have hgf := hsum g; have hff := hsum f; omega

/-- A standard index pattern achieves the minimum maturity weight of `Gᶜ` if and only if it
achieves the maximum maturity weight of `G`. -/
theorem maturityWeight_compl_eq_min_iff_eq_max {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight Gᶜ (toIndexPattern f) = minMaturityWeight Gᶜ ↔
      maturityWeight G (toIndexPattern f) = maxMaturityWeight G := by
  simpa [compl_compl] using (maturityWeight_compl_eq_max_iff_eq_min Gᶜ f).symm

/-- Complement duality for extremal index patterns: a pattern minimizing the maturity weight of
`G` maximizes that of `Gᶜ`, and a pattern maximizing that of `G` minimizes that of `Gᶜ`. -/
theorem compl_min_max_maturityWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    {f₁ f₂ : V ≃ Fin (Fintype.card V)}
    (hf₁ : maturityWeight G (toIndexPattern f₁) = minMaturityWeight G)
    (hf₂ : maturityWeight G (toIndexPattern f₂) = maxMaturityWeight G) :
    maturityWeight Gᶜ (toIndexPattern f₁) = maxMaturityWeight Gᶜ ∧
      maturityWeight Gᶜ (toIndexPattern f₂) = minMaturityWeight Gᶜ :=
  ⟨(maturityWeight_compl_eq_max_iff_eq_min G f₁).mpr hf₁,
    (maturityWeight_compl_eq_min_iff_eq_max G f₂).mpr hf₂⟩

/-- `minMaturityWeight G + maxMaturityWeight Gᶜ` equals the constant maturity weight of `⊤`. -/
theorem minMaturityWeight_add_maxMaturityWeight_compl_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    minMaturityWeight G + maxMaturityWeight Gᶜ =
      maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f) := by
  obtain ⟨g, hg⟩ := exists_eq_minMaturityWeight G
  have hgc := (maturityWeight_compl_eq_max_iff_eq_min G g).mpr hg
  rw [← hg, ← hgc, maturityWeight_add_compl_eq_top, maturityWeight_top_eq_of_equiv g f]

/-- `maxMaturityWeight G + minMaturityWeight Gᶜ` equals the constant maturity weight of `⊤`. -/
theorem maxMaturityWeight_add_minMaturityWeight_compl_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V ≃ Fin (Fintype.card V)) :
    maxMaturityWeight G + minMaturityWeight Gᶜ =
      maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f) := by
  obtain ⟨g, hg⟩ := exists_eq_maxMaturityWeight G
  have hgc := (maturityWeight_compl_eq_min_iff_eq_max G g).mpr hg
  rw [← hg, ← hgc, maturityWeight_add_compl_eq_top, maturityWeight_top_eq_of_equiv g f]

/-- The sprout timeline equals `{0, 1}` if and only if the maximum maturation time is `1`. -/
theorem sproutTimeLine_eq_zero_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : IndexPattern V) :
    sproutTimeLine G f = {0, 1} ↔ sproutMaxTime G f = 1 := by
  have hrange : ({0, 1} : Finset ℕ) = Finset.range 2 := by decide
  rw [sproutTimeLine_def, hrange]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hc := congrArg Finset.card h
  simp only [Finset.card_range] at hc; omega

/-- Whenever `sproutMaxTime G f ≤ 1`, every edge of `G` has weight `1` and the maturity weight
equals `#G.edgeFinset`. -/
theorem maturityWeight_eq_card_edgeFinset_of_sproutMaxTime_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : IndexPattern V} (hf : sproutMaxTime G f ≤ 1) :
    maturityWeight G f = G.edgeFinset.card := by
  rw [maturityWeight_eq_sum_edgeFinset, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have huv := G.mem_edgeFinset.mp he
  have hlo : 1 ≤ arcWeight f u v := arcWeight_pos_of_ne f huv.ne
  have hhi : arcWeight f u v ≤ 1 := (arcWeight_le_sproutMaxTime huv).trans hf
  rw [edgeWeight_mk]; omega

/-- If a standard index pattern has timeline `{0, 1}`, then it attains the minimum maturity weight
and `minMaturityWeight G = #G.edgeFinset`. -/
theorem maturityWeight_eq_min_of_sproutTimeLine_eq_zero_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : V ≃ Fin (Fintype.card V)}
    (hf : sproutTimeLine G (toIndexPattern f) = {0, 1}) :
    maturityWeight G (toIndexPattern f) = minMaturityWeight G ∧
      minMaturityWeight G = G.edgeFinset.card := by
  have hmax : sproutMaxTime G (toIndexPattern f) = 1 :=
    (sproutTimeLine_eq_zero_one_iff G (toIndexPattern f)).mp hf
  have hmw := maturityWeight_eq_card_edgeFinset_of_sproutMaxTime_le_one G hmax.le
  have h1 := edgeFinset_card_le_minMaturityWeight G
  have h2 := minMaturityWeight_le G f
  omega

private lemma eq_pathGraph_of_preconnected_of_le {n : ℕ} {H : SimpleGraph (Fin n)}
    (hconn : H.Preconnected) (hle : H ≤ SimpleGraph.pathGraph n) :
    H = SimpleGraph.pathGraph n := by
  refine le_antisymm hle fun i j hij ↦ ?_
  rw [SimpleGraph.pathGraph_adj] at hij
  wlog h : i.val + 1 = j.val generalizing i j
  · rcases hij with hij | hij
    · exact absurd hij h
    · exact (this j i (Or.inl hij) hij).symm
  obtain ⟨w⟩ := hconn i j
  let S : Set (Fin n) := {x : Fin n | x.val ≤ i.val}
  have hiS : i ∈ S := by change i.val ≤ i.val; exact le_rfl
  have hjS : j ∉ S := by change ¬ j.val ≤ i.val; omega
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart S hiS hjS
  have hadj : (SimpleGraph.pathGraph n).Adj d.fst d.snd := hle d.adj
  rw [SimpleGraph.pathGraph_adj] at hadj
  have h1 : d.fst.val ≤ i.val := hd1
  have h2 : ¬ d.snd.val ≤ i.val := hd2
  have hfst : d.fst = i := Fin.ext (by omega)
  have hsnd : d.snd = j := Fin.ext (by omega)
  exact hfst ▸ hsnd ▸ d.adj

/-- A finite connected simple graph has minimum maturity weight equal to its edge count if and
only if it is isomorphic to the path graph on the same number of vertices. -/
theorem minMaturityWeight_eq_card_edgeFinset_iff_nonempty_iso_pathGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    minMaturityWeight G = G.edgeFinset.card ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  constructor
  · intro hmin
    obtain ⟨f, hf⟩ := exists_eq_minMaturityWeight G
    have hmw : maturityWeight G (toIndexPattern f) = G.edgeFinset.card := hf.trans hmin
    rw [maturityWeight_eq_sum_edgeFinset, Finset.card_eq_sum_ones] at hmw
    have hall : ∀ e ∈ G.edgeFinset, edgeWeight (toIndexPattern f) e = 1 := by
      have hle : ∀ e ∈ G.edgeFinset, 1 ≤ edgeWeight (toIndexPattern f) e := fun e he ↦
        edgeWeight_pos_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he))
      intro e he
      exact ((Finset.sum_eq_sum_iff_of_le (fun x hx ↦ hle x hx)).mp hmw.symm e he).symm
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap f.symm
    let φ0 : G ≃g H := { toEquiv := f, map_rel_iff' := fun {_ _} ↦ by simp [H] }
    have hle : H ≤ SimpleGraph.pathGraph (Fintype.card V) := by
      intro i j hij
      have hadj : G.Adj (f.symm i) (f.symm j) := hij
      have hw := hall s(f.symm i, f.symm j) (G.mem_edgeFinset.mpr hadj)
      rw [edgeWeight_mk, arcWeight_def, toIndexPattern_apply, toIndexPattern_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hw
      rw [SimpleGraph.pathGraph_adj]
      rcases Int.natAbs_eq (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) with h1 | h1 <;> omega
    have hHeq : H = SimpleGraph.pathGraph (Fintype.card V) :=
      eq_pathGraph_of_preconnected_of_le (φ0.connected_iff.mp hG).preconnected hle
    exact ⟨φ0.trans (hHeq ▸ SimpleGraph.Iso.refl)⟩
  · rintro ⟨φ⟩
    let n := Fintype.card V
    let f0 : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
    have hmax : sproutMaxTime (SimpleGraph.pathGraph n) (toIndexPattern f0) ≤ 1 := by
      rw [sproutMaxTime_le_iff]; intro u v huv
      rw [SimpleGraph.pathGraph_adj] at huv
      rw [arcWeight_def, toIndexPattern_apply, toIndexPattern_apply]
      have hfu : (f0 u : ℕ) = u.val := rfl
      have hfv : (f0 v : ℕ) = v.val := rfl
      rw [hfu, hfv]; rcases huv with h | h <;> omega
    have hmw : maturityWeight (SimpleGraph.pathGraph n) (toIndexPattern f0) =
        (SimpleGraph.pathGraph n).edgeFinset.card :=
      maturityWeight_eq_card_edgeFinset_of_sproutMaxTime_le_one (SimpleGraph.pathGraph n) hmax
    have hp_min : minMaturityWeight (SimpleGraph.pathGraph n) =
        (SimpleGraph.pathGraph n).edgeFinset.card :=
      le_antisymm (hmw ▸ minMaturityWeight_le (SimpleGraph.pathGraph n) f0)
        (edgeFinset_card_le_minMaturityWeight (SimpleGraph.pathGraph n))
    rw [Iso.minMaturityWeight_eq φ, SimpleGraph.Iso.card_edgeFinset_eq φ]
    exact hp_min

/-- Connectedness is necessary in the path characterization: a `2 K_2` matching on `Fin 4`
attains minimum maturity weight equal to its edge count `2`, yet is not isomorphic to `P_4`. -/
theorem exists_disconnected_minMaturityWeight_eq_edgeFinset_not_iso_pathGraph :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)
    minMaturityWeight G = G.edgeFinset.card ∧
      IsEmpty (G ≃g SimpleGraph.pathGraph (Fintype.card (Fin 4))) := by
  intro G
  let f : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := finCongr (Fintype.card_fin 4).symm
  have hmax : sproutMaxTime G (toIndexPattern f) ≤ 1 := by
    rw [sproutMaxTime_le_iff]; intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [G, arcWeight_def, f]
  have hmw : maturityWeight G (toIndexPattern f) = G.edgeFinset.card :=
    maturityWeight_eq_card_edgeFinset_of_sproutMaxTime_le_one G hmax
  have hmin : minMaturityWeight G = G.edgeFinset.card :=
    le_antisymm (hmw ▸ minMaturityWeight_le G f) (edgeFinset_card_le_minMaturityWeight G)
  refine ⟨hmin, ⟨fun φ ↦ ?_⟩⟩
  have hcard := SimpleGraph.Iso.card_edgeFinset_eq φ
  have hGcard : G.edgeFinset.card = 2 := by decide
  have hPcard : (SimpleGraph.pathGraph (Fintype.card (Fin 4))).edgeFinset.card = 3 := by decide
  omega

/-- Counterexample on `P_6` disproving the pattern conjecture: distinct index patterns give
`{0, 1, 2} ⊂ {0, 1, 2, 3}` while reversing the strict inequality of maturity weights (`9 > 7`). -/
theorem exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight :
    ∃ f₁ f₂ : Fin 6 ≃ Fin (Fintype.card (Fin 6)),
      f₁ ≠ f₂ ∧
      sproutTimeLine (SimpleGraph.pathGraph 6) (toIndexPattern f₁) ⊂
        sproutTimeLine (SimpleGraph.pathGraph 6) (toIndexPattern f₂) ∧
      maturityWeight (SimpleGraph.pathGraph 6) (toIndexPattern f₂) <
        maturityWeight (SimpleGraph.pathGraph 6) (toIndexPattern f₁) := by
  let g₁ : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 2, 4, 5, 3, 1], invFun := ![0, 5, 1, 4, 2, 3],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let g₂ : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 1, 2, 5, 4, 3], invFun := ![0, 1, 2, 5, 4, 3],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let f₁ : Fin 6 ≃ Fin (Fintype.card (Fin 6)) := g₁.trans (finCongr (Fintype.card_fin 6).symm)
  let f₂ : Fin 6 ≃ Fin (Fintype.card (Fin 6)) := g₂.trans (finCongr (Fintype.card_fin 6).symm)
  have hne : f₁ ≠ f₂ := by
    intro h
    have hval := congrArg Fin.val (DFunLike.congr_fun h 1)
    simp only [f₁, f₂, g₁, g₂, Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval
    contradiction
  have hmax₁ : sproutMaxTime (SimpleGraph.pathGraph 6) (toIndexPattern f₁) = 2 :=
    le_antisymm (sproutMaxTime_le_iff.mpr fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj, arcWeight_def, f₁, g₁])
      ((by simp [arcWeight_def, f₁, g₁] : 2 ≤ arcWeight (toIndexPattern f₁) 0 1).trans
        (arcWeight_le_sproutMaxTime (by decide : (SimpleGraph.pathGraph 6).Adj 0 1)))
  have hmax₂ : sproutMaxTime (SimpleGraph.pathGraph 6) (toIndexPattern f₂) = 3 :=
    le_antisymm (sproutMaxTime_le_iff.mpr fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj, arcWeight_def, f₂, g₂])
      ((by simp [arcWeight_def, f₂, g₂] : 3 ≤ arcWeight (toIndexPattern f₂) 2 3).trans
        (arcWeight_le_sproutMaxTime (by decide : (SimpleGraph.pathGraph 6).Adj 2 3)))
  have htl₁ : sproutTimeLine (SimpleGraph.pathGraph 6) (toIndexPattern f₁) = {0, 1, 2} := by
    rw [sproutTimeLine_def, hmax₁]; decide
  have htl₂ : sproutTimeLine (SimpleGraph.pathGraph 6) (toIndexPattern f₂) = {0, 1, 2, 3} := by
    rw [sproutTimeLine_def, hmax₂]; decide
  have hsub : sproutTimeLine (SimpleGraph.pathGraph 6) (toIndexPattern f₁) ⊂
      sproutTimeLine (SimpleGraph.pathGraph 6) (toIndexPattern f₂) := by rw [htl₁, htl₂]; decide
  have hmw₁ : maturityWeight (SimpleGraph.pathGraph 6) (toIndexPattern f₁) = 9 := by
    rw [maturityWeight_eq_sum_cutEdgeCount]; decide
  have hmw₂ : maturityWeight (SimpleGraph.pathGraph 6) (toIndexPattern f₂) = 7 := by
    rw [maturityWeight_eq_sum_cutEdgeCount]; decide
  exact ⟨f₁, f₂, hne, hsub, by omega⟩

/-- Refutation of the general pattern conjecture in any universe `u`. -/
theorem not_patternConjecture.{u} :
    ¬ (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (f₁ f₂ : V ≃ Fin (Fintype.card V)),
      f₁ ≠ f₂ →
      sproutTimeLine G (toIndexPattern f₁) ⊂ sproutTimeLine G (toIndexPattern f₂) →
      maturityWeight G (toIndexPattern f₁) < maturityWeight G (toIndexPattern f₂)) := by
  intro h
  obtain ⟨f₁, f₂, hne, hsub, _⟩ :=
    exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight
  let G : SimpleGraph (ULift.{u} (Fin 6)) := (SimpleGraph.pathGraph 6).comap ULift.down
  let φ : G ≃g SimpleGraph.pathGraph 6 :=
    { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let c : Fin (Fintype.card (Fin 6)) ≃ Fin (Fintype.card (ULift.{u} (Fin 6))) :=
    finCongr (by simp)
  let mk (f : Fin 6 ≃ Fin (Fintype.card (Fin 6))) :
      ULift.{u} (Fin 6) ≃ Fin (Fintype.card (ULift.{u} (Fin 6))) :=
    ((Equiv.ulift : ULift.{u} (Fin 6) ≃ Fin 6).trans f).trans c
  have hto (f) : toIndexPattern (mk f) = φ.toEquiv.toEmbedding.trans (toIndexPattern f) := by
    ext v; simp [mk, φ, c, toIndexPattern_apply]
  have hgne : mk f₁ ≠ mk f₂ := fun heq ↦ hne <| Equiv.ext fun x ↦ by
    simpa [mk] using congrArg (fun e : _ ↦ c.symm (e (ULift.up x))) heq
  have hbad := h G (mk f₁) (mk f₂) hgne
    (by rwa [hto f₁, hto f₂, sproutTimeLine_comp_iso, sproutTimeLine_comp_iso])
  rw [hto f₁, hto f₂, maturityWeight_comp_iso, maturityWeight_comp_iso] at hbad; omega

/-- Equal sprout timelines do not imply equal maturity weights (`P_4` counterexample:
`{0, 1, 2, 3}` occurs with both maturity weights `6` and `7`). -/
theorem exists_same_sproutTimeLine_ne_maturityWeight :
    ∃ f₁ f₂ : Fin 4 ≃ Fin (Fintype.card (Fin 4)),
      f₁ ≠ f₂ ∧
      sproutTimeLine (SimpleGraph.pathGraph 4) (toIndexPattern f₁) =
        sproutTimeLine (SimpleGraph.pathGraph 4) (toIndexPattern f₂) ∧
      maturityWeight (SimpleGraph.pathGraph 4) (toIndexPattern f₁) ≠
        maturityWeight (SimpleGraph.pathGraph 4) (toIndexPattern f₂) := by
  let g₁ : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 3, 1, 2], invFun := ![0, 2, 3, 1],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let g₂ : Fin 4 ≃ Fin 4 :=
    { toFun := ![1, 3, 0, 2], invFun := ![2, 0, 3, 1],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let f₁ : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := g₁.trans (finCongr (Fintype.card_fin 4).symm)
  let f₂ : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := g₂.trans (finCongr (Fintype.card_fin 4).symm)
  have hne : f₁ ≠ f₂ := fun h ↦ by
    have hval := congrArg Fin.val (DFunLike.congr_fun h 0)
    simp only [f₁, f₂, g₁, g₂, Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval
    contradiction
  have hmax₁ : sproutMaxTime (SimpleGraph.pathGraph 4) (toIndexPattern f₁) = 3 :=
    le_antisymm (sproutMaxTime_le_iff.mpr fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj, arcWeight_def, f₁, g₁])
      ((by simp [arcWeight_def, f₁, g₁] : 3 ≤ arcWeight (toIndexPattern f₁) 0 1).trans
        (arcWeight_le_sproutMaxTime (by decide : (SimpleGraph.pathGraph 4).Adj 0 1)))
  have hmax₂ : sproutMaxTime (SimpleGraph.pathGraph 4) (toIndexPattern f₂) = 3 :=
    le_antisymm (sproutMaxTime_le_iff.mpr fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj, arcWeight_def, f₂, g₂])
      ((by simp [arcWeight_def, f₂, g₂] : 3 ≤ arcWeight (toIndexPattern f₂) 1 2).trans
        (arcWeight_le_sproutMaxTime (by decide : (SimpleGraph.pathGraph 4).Adj 1 2)))
  have htl : sproutTimeLine (SimpleGraph.pathGraph 4) (toIndexPattern f₁) =
      sproutTimeLine (SimpleGraph.pathGraph 4) (toIndexPattern f₂) := by
    rw [sproutTimeLine_def, sproutTimeLine_def, hmax₁, hmax₂]
  have hmw₁ : maturityWeight (SimpleGraph.pathGraph 4) (toIndexPattern f₁) = 6 := by
    rw [maturityWeight_eq_sum_cutEdgeCount]; decide
  have hmw₂ : maturityWeight (SimpleGraph.pathGraph 4) (toIndexPattern f₂) = 7 := by
    rw [maturityWeight_eq_sum_cutEdgeCount]; decide
  exact ⟨f₁, f₂, hne, htl, by omega⟩

end ComplementAndPrinciples

/-! ### 2. Complete Graphs `K_n` -/

section CompleteGraphs

private lemma sum_range_succ_eq_choose (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (k + 1)) = (m + 2).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right]; ring

private lemma sum_cut_completeGraph_eq_choose (n : ℕ) :
    (∑ k : Fin (n - 1), (k.val + 1) * (n - (k.val + 1))) = (n + 1).choose 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k + 1) * (n - (k + 1))) (n - 1)]
  induction n with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      rw [show m + 1 - 1 = m from rfl] at ih
      rw [show m + 1 + 1 - 1 = m + 1 from rfl, Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range m, (k + 1) * (m + 2 - (k + 1)) =
          (∑ k ∈ Finset.range m, (k + 1) * (m + 1 - (k + 1))) +
            ∑ k ∈ Finset.range m, (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [show m + 2 - (k + 1) = (m + 1 - (k + 1)) + 1 from by omega, Nat.mul_add, Nat.mul_one]
      have hlast : (m + 1) * (m + 2 - (m + 1)) = m + 1 := by
        rw [show m + 2 - (m + 1) = 1 from by omega, Nat.mul_one]
      rw [show m + 1 + 1 = m + 2 from rfl, hsplit, hlast, ih, add_assoc,
        ← Finset.sum_range_succ (fun k ↦ k + 1) m, sum_range_succ_eq_choose m,
        Nat.choose_succ_succ (m + 2) 2]
      ring

private lemma sum_Ico_sum_Icc_eq_choose (n : ℕ) :
    (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc 1 (n - j), i) = (n + 1).choose 3 := by
  induction n with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2)]
      have hfirst : (∑ i ∈ Finset.Icc 1 (m + 2 - 1), i) = (m + 2).choose 2 := by
        have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨k, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
        rw [show m + 2 - 1 = m + 1 from rfl, hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        exact sum_range_succ_eq_choose m
      have hrest : (∑ j ∈ Finset.Ico 2 (m + 2), ∑ i ∈ Finset.Icc 1 (m + 2 - j), i) =
          ∑ j ∈ Finset.Ico 1 (m + 1), ∑ i ∈ Finset.Icc 1 (m + 1 - j), i :=
        Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
          (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
          (fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 2; omega)
      rw [hfirst, hrest, ih, Nat.choose_succ_succ (m + 2) 2]

private lemma maturityWeight_top_eq_sum_cut {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f) =
      ∑ k : Fin (Fintype.card V - 1), (k.val + 1) * (Fintype.card V - (k.val + 1)) := by
  classical
  rw [maturityWeight_eq_sum_cutEdgeCount]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let L := Finset.univ.filter fun v : V ↦ (f v : ℕ) ≤ k.val
  let R := Finset.univ.filter fun v : V ↦ k.val < (f v : ℕ)
  have hbip : SimpleGraph.IsBipartition L R := isBipartition_cut_filter f k.val
  have hdeg : ∀ v ∈ L, (⊤ : SimpleGraph V).degreeIn R v = R.card := fun v hv ↦ by
    rw [SimpleGraph.degreeIn_def]; congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinsetIn, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro hw hvw; subst hvw; exact Finset.disjoint_left.mp hbip.1 hv hw
  rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_congr rfl hdeg,
    Finset.sum_const, smul_eq_mul, card_filter_le_of_equiv f k, card_filter_lt_of_equiv f k]

/-- For every finite vertex type `V` and every standard index pattern `f`, the maturity weight of
the complete graph `⊤` on `V` equals `(Fintype.card V + 1).choose 3`. -/
theorem maturityWeight_top_eq_choose {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) :
    maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f) = (Fintype.card V + 1).choose 3 := by
  rw [maturityWeight_top_eq_sum_cut f, sum_cut_completeGraph_eq_choose]

/-- For all `n : ℕ` and every standard index pattern `f` on `Fin n`, the maturity weight of the
complete graph `⊤` equals both `∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc 1 (n - j), i` and
`(n + 1).choose 3`. -/
theorem maturityWeight_completeGraph_toIndexPattern (n : ℕ)
    (f : Fin n ≃ Fin (Fintype.card (Fin n))) :
    maturityWeight (⊤ : SimpleGraph (Fin n)) (toIndexPattern f) =
        (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc 1 (n - j), i) ∧
      maturityWeight (⊤ : SimpleGraph (Fin n)) (toIndexPattern f) = (n + 1).choose 3 := by
  have h := maturityWeight_top_eq_choose f
  rw [Fintype.card_fin] at h
  exact ⟨h.trans (sum_Ico_sum_Icc_eq_choose n).symm, h⟩

/-- The minimum maturity weight of `⊤ : SimpleGraph V` is `(Fintype.card V + 1).choose 3`. -/
theorem minMaturityWeight_top {V : Type*} [Fintype V] :
    minMaturityWeight (⊤ : SimpleGraph V) = (Fintype.card V + 1).choose 3 := by
  obtain ⟨f, hf⟩ := exists_eq_minMaturityWeight (⊤ : SimpleGraph V)
  exact hf.symm.trans (maturityWeight_top_eq_choose f)

/-- The maximum maturity weight of `⊤ : SimpleGraph V` is `(Fintype.card V + 1).choose 3`. -/
theorem maxMaturityWeight_top {V : Type*} [Fintype V] :
    maxMaturityWeight (⊤ : SimpleGraph V) = (Fintype.card V + 1).choose 3 := by
  obtain ⟨f, hf⟩ := exists_eq_maxMaturityWeight (⊤ : SimpleGraph V)
  exact hf.symm.trans (maturityWeight_top_eq_choose f)

/-- The minimum maturity weight of `⊤ : SimpleGraph (Fin n)` is `(n + 1).choose 3`. -/
theorem minMaturityWeight_completeGraph (n : ℕ) :
    minMaturityWeight (⊤ : SimpleGraph (Fin n)) = (n + 1).choose 3 := by
  rw [minMaturityWeight_top, Fintype.card_fin]

/-- The maximum maturity weight of `⊤ : SimpleGraph (Fin n)` is `(n + 1).choose 3`. -/
theorem maxMaturityWeight_completeGraph (n : ℕ) :
    maxMaturityWeight (⊤ : SimpleGraph (Fin n)) = (n + 1).choose 3 := by
  rw [maxMaturityWeight_top, Fintype.card_fin]

/-- Complement duality identity:
`minMaturityWeight G + maxMaturityWeight Gᶜ = (|V| + 1).choose 3`. -/
theorem minMaturityWeight_add_maxMaturityWeight_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    minMaturityWeight G + maxMaturityWeight Gᶜ = (Fintype.card V + 1).choose 3 := by
  let f := Fintype.equivFin V
  rw [minMaturityWeight_add_maxMaturityWeight_compl_eq G f, maturityWeight_top_eq_choose f]

/-- Complement duality identity:
`maxMaturityWeight G + minMaturityWeight Gᶜ = (|V| + 1).choose 3`. -/
theorem maxMaturityWeight_add_minMaturityWeight_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    maxMaturityWeight G + minMaturityWeight Gᶜ = (Fintype.card V + 1).choose 3 := by
  let f := Fintype.equivFin V
  rw [maxMaturityWeight_add_minMaturityWeight_compl_eq G f, maturityWeight_top_eq_choose f]

/-- In a nonempty complete sprout graph, a vertex is an adult vertex if and only if it receives the
maximum label. -/
theorem isAdultVertex_completeGraph_iff {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (f : V ≃ Fin (Fintype.card V)) (w : V) :
    IsAdultVertex (sproutDigraph (⊤ : SimpleGraph V) (toIndexPattern f)) w ↔
      w = f.symm ⟨Fintype.card V - 1, by omega⟩ := by
  refine ⟨fun hw ↦ ?_, fun heq ↦ heq ▸ isAdultVertex_toIndexPattern_last hn ⊤ f⟩
  by_contra hne
  let a := f.symm ⟨Fintype.card V - 1, by omega⟩
  have hlt : toIndexPattern f w < toIndexPattern f a := by
    have hval : (f w : ℕ) ≠ Fintype.card V - 1 := fun hval ↦
      hne (f.injective (by simp only [Equiv.apply_symm_apply]; exact Fin.ext hval))
    have hbound := (f w).isLt
    simp only [a, toIndexPattern_apply, Equiv.apply_symm_apply]; omega
  exact (isAdultVertex_iff_isSink.mp hw) a ⟨hne, hlt⟩

/-- In a nonempty complete sprout graph, a vertex is an initiator vertex if and only if it receives
the minimum label. -/
theorem isInitiatorVertex_completeGraph_iff {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (f : V ≃ Fin (Fintype.card V)) (w : V) :
    IsInitiatorVertex (sproutDigraph (⊤ : SimpleGraph V) (toIndexPattern f)) w ↔
      w = f.symm ⟨0, by omega⟩ := by
  refine ⟨fun hw ↦ ?_, fun heq ↦ heq ▸ isInitiatorVertex_toIndexPattern_zero hn ⊤ f⟩
  by_contra hne
  let b := f.symm ⟨0, by omega⟩
  have hlt : toIndexPattern f b < toIndexPattern f w := by
    have hval : (f w : ℕ) ≠ 0 := fun hval ↦
      hne (f.injective (by simp only [Equiv.apply_symm_apply]; exact Fin.ext hval))
    simp only [b, toIndexPattern_apply, Equiv.apply_symm_apply]; omega
  exact (isInitiatorVertex_iff_isSource.mp hw) b ⟨Ne.symm hne, hlt⟩

/-- On `2 ≤ n` vertices, every complete sprout graph has a unique adult vertex (the vertex with
label `n`) and a unique initiator vertex (the vertex with label `1`), and they are distinct. -/
theorem existsUnique_adult_initiator_completeGraph {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n ≃ Fin (Fintype.card (Fin n))) :
    let a0 : Fin n := f.symm ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    let b0 : Fin n := f.symm ⟨0, by rw [Fintype.card_fin]; omega⟩
    (∃! a : Fin n, IsAdultVertex (sproutDigraph (⊤ : SimpleGraph (Fin n)) (toIndexPattern f)) a) ∧
      (∃! b : Fin n,
        IsInitiatorVertex (sproutDigraph (⊤ : SimpleGraph (Fin n)) (toIndexPattern f)) b) ∧
      IsAdultVertex (sproutDigraph (⊤ : SimpleGraph (Fin n)) (toIndexPattern f)) a0 ∧
      IsInitiatorVertex (sproutDigraph (⊤ : SimpleGraph (Fin n)) (toIndexPattern f)) b0 ∧
      a0 ≠ b0 := by
  intro a0 b0
  have hn' : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have ha : IsAdultVertex (sproutDigraph (⊤ : SimpleGraph (Fin n)) (toIndexPattern f)) a0 :=
    (isAdultVertex_completeGraph_iff hn' f a0).mpr (by simp [a0])
  have hb : IsInitiatorVertex (sproutDigraph (⊤ : SimpleGraph (Fin n)) (toIndexPattern f)) b0 :=
    (isInitiatorVertex_completeGraph_iff hn' f b0).mpr (by simp [b0])
  refine ⟨⟨a0, ha, fun w hw ↦ ?_⟩, ⟨b0, hb, fun w hw ↦ ?_⟩, ha, hb, ?_⟩
  · dsimp only at hw; rw [isAdultVertex_completeGraph_iff hn' f w] at hw; simpa [a0] using hw
  · dsimp only at hw; rw [isInitiatorVertex_completeGraph_iff hn' f w] at hw; simpa [b0] using hw
  · intro heq; have hval := congrArg Fin.val (f.symm.injective heq); simp only at hval; omega

/-- Every simple graph `G` on `V` has maximum maturity weight at most the constant maturity weight
of the complete graph `⊤` on `V`. -/
theorem maxMaturityWeight_le_completeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxMaturityWeight G ≤ minMaturityWeight (⊤ : SimpleGraph V) ∧
      minMaturityWeight (⊤ : SimpleGraph V) = maxMaturityWeight (⊤ : SimpleGraph V) :=
  have heq : minMaturityWeight (⊤ : SimpleGraph V) = maxMaturityWeight (⊤ : SimpleGraph V) :=
    minMaturityWeight_top.trans maxMaturityWeight_top.symm
  ⟨(maxMaturityWeight_mono (le_top : G ≤ ⊤)).trans_eq heq.symm, heq⟩

end CompleteGraphs

/-! ### 3. Path Graphs `P_n` -/

section PathGraphs

private lemma pathGraph_sum_eq_range {n : ℕ} (g : Sym2 (Fin n) → ℕ) :
    ∑ e ∈ (SimpleGraph.pathGraph n).edgeFinset, g e =
      ∑ k : Fin (n - 1), g s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩) := by
  symm
  refine Finset.sum_bij
    (fun k _ ↦ s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  · intro k₁ _ k₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
    · have ha := congrArg (Fin.val : Fin n → ℕ) h1
      have hb := congrArg (Fin.val : Fin n → ℕ) h2
      dsimp only at ha hb; omega
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    rcases he with huv | huv
    · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _,
        Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext huv⟩)⟩
    · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _,
        Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext huv⟩)⟩

/-- The path graph on `n` vertices has `n - 1` edges. -/
theorem pathGraph_card_edgeFinset (n : ℕ) :
    (SimpleGraph.pathGraph n).edgeFinset.card = n - 1 := by
  rw [Finset.card_eq_sum_ones, pathGraph_sum_eq_range]; simp

/-- The minimum maturity weight of `SimpleGraph.pathGraph n` is `n - 1`. -/
theorem minMaturityWeight_pathGraph (n : ℕ) :
    minMaturityWeight (SimpleGraph.pathGraph n) = n - 1 := by
  let f0 : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hmax : sproutMaxTime (SimpleGraph.pathGraph n) (toIndexPattern f0) ≤ 1 := by
    rw [sproutMaxTime_le_iff]; intro u v huv
    rw [SimpleGraph.pathGraph_adj] at huv
    rw [arcWeight_def, toIndexPattern_apply, toIndexPattern_apply]
    have hfu : (f0 u : ℕ) = u.val := rfl
    have hfv : (f0 v : ℕ) = v.val := rfl
    rw [hfu, hfv]; rcases huv with h | h <;> omega
  have hmw : maturityWeight (SimpleGraph.pathGraph n) (toIndexPattern f0) = n - 1 := by
    rw [maturityWeight_eq_card_edgeFinset_of_sproutMaxTime_le_one (SimpleGraph.pathGraph n) hmax,
      pathGraph_card_edgeFinset]
  have hlo := edgeFinset_card_le_minMaturityWeight (SimpleGraph.pathGraph n)
  rw [pathGraph_card_edgeFinset] at hlo
  exact le_antisymm (hmw ▸ minMaturityWeight_le (SimpleGraph.pathGraph n) f0) hlo

private lemma pathGraph_degree_le_two (n : ℕ) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ := Finset.univ.filter fun w : Fin n ↦ w.val = v.val + 1
  let S₂ := Finset.univ.filter fun w : Fin n ↦ v.val = w.val + 1
  have hsub : (SimpleGraph.pathGraph n).neighborFinset v ⊆ S₁ ∪ S₂ := by
    intro w hw; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    rw [Finset.mem_union]
    rcases hw with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
  have h1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    rw [Finset.mem_filter] at ha hb; exact Fin.ext (by omega)
  have h2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    rw [Finset.mem_filter] at ha hb; exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans (by omega))

private lemma pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

private lemma pathGraph_degree_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ =
      {⟨n - 2, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

private lemma sum_min_two_mul_cut_range : ∀ n : ℕ,
    (∑ k ∈ Finset.range (n - 1), min (2 * (k + 1)) (2 * (n - (k + 1)))) = n ^ 2 / 2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | m + 3 => by
    have ih := sum_min_two_mul_cut_range (m + 1)
    have hsub1 : m + 3 - 1 = m + 2 := rfl
    have hsub0 : m + 1 - 1 = m := rfl
    rw [hsub0] at ih
    have hm1 : (∑ k ∈ Finset.range (m + 2), min (2 * (k + 1)) (2 * (m + 3 - (k + 1)))) =
        min 2 (2 * (m + 2)) +
          ∑ k ∈ Finset.range (m + 1), min (2 * (k + 2)) (2 * (m + 2 - (k + 1))) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.mul_one, add_comm (min 2 (2 * (m + 2)))]
      congr 2; ext k; congr 2; omega
    have hlast : (∑ k ∈ Finset.range (m + 1), min (2 * (k + 2)) (2 * (m + 2 - (k + 1)))) =
        (∑ k ∈ Finset.range m, min (2 * (k + 2)) (2 * (m + 2 - (k + 1)))) +
          min (2 * (m + 2)) 2 := by
      rw [Finset.sum_range_succ]; congr 2; omega
    have hmid : ∑ k ∈ Finset.range m, min (2 * (k + 2)) (2 * (m + 2 - (k + 1))) =
        ∑ k ∈ Finset.range m, (2 + min (2 * (k + 1)) (2 * (m + 1 - (k + 1)))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have h1 : 2 * (k + 2) = 2 + 2 * (k + 1) := by ring
      have h2 : 2 * (m + 2 - (k + 1)) = 2 + 2 * (m + 1 - (k + 1)) := by omega
      rw [h1, h2, Nat.add_min_add_left]
    have hsq : (m + 3) ^ 2 / 2 = (m + 1) ^ 2 / 2 + (2 * m + 4) := by
      have : (m + 3) ^ 2 = (m + 1) ^ 2 + 2 * (2 * m + 4) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by omega)]
    rw [hsub1, hm1, hlast, hmid, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_two]
    rw [show min 2 (2 * (m + 2)) = 2 from min_eq_left (by omega),
      show min (2 * (m + 2)) 2 = 2 from min_eq_right (by omega), ih, hsq]
    omega

private lemma sum_min_two_mul_cut_card_fin (n : ℕ) :
    (∑ k : Fin (Fintype.card (Fin n) - 1),
      min (2 * (k.val + 1)) (2 * (Fintype.card (Fin n) - (k.val + 1)))) = n ^ 2 / 2 := by
  have hcn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have heq : (∑ k : Fin (Fintype.card (Fin n) - 1),
      min (2 * (k.val + 1)) (2 * (Fintype.card (Fin n) - (k.val + 1)))) =
      ∑ k : Fin (n - 1), min (2 * (k.val + 1)) (2 * (n - (k.val + 1))) :=
    Fintype.sum_equiv (finCongr (congrArg (· - 1) hcn)) _ _ fun k ↦ by
      simp only [finCongr_apply, Fin.val_cast, hcn]
  rw [heq, Fin.sum_univ_eq_sum_range (fun k ↦ min (2 * (k + 1)) (2 * (n - (k + 1)))) (n - 1)]
  exact sum_min_two_mul_cut_range n

private lemma maxMaturityWeight_pathGraph_le {n : ℕ} (hn : 2 ≤ n) :
    maxMaturityWeight (SimpleGraph.pathGraph n) ≤ n ^ 2 / 2 - 1 := by
  rw [maxMaturityWeight_le_iff]; intro f
  rw [maturityWeight_eq_sum_cutEdgeCount]
  have hcn : Fintype.card (Fin n) = n := Fintype.card_fin n
  let L : Fin (Fintype.card (Fin n) - 1) → Finset (Fin n) :=
    fun k ↦ Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val
  let R : Fin (Fintype.card (Fin n) - 1) → Finset (Fin n) :=
    fun k ↦ Finset.univ.filter fun v ↦ k.val < (f v : ℕ)
  let c : Fin (Fintype.card (Fin n) - 1) → ℕ :=
    fun k ↦ (SimpleGraph.pathGraph n).cutEdgeCount (L k) (R k)
  let b : Fin (Fintype.card (Fin n) - 1) → ℕ :=
    fun k ↦ min (2 * (k.val + 1)) (2 * (Fintype.card (Fin n) - (k.val + 1)))
  have hc_le : ∀ k, c k ≤ b k := fun k ↦ by
    have h := cutEdgeCount_le_mul_card_of_degree_le (SimpleGraph.pathGraph n)
      (pathGraph_degree_le_two n) (L k) (R k)
    rw [card_filter_le_of_equiv f k, card_filter_lt_of_equiv f k] at h
    exact le_min h.1 h.2
  have hsum_b : ∑ k, b k = n ^ 2 / 2 := sum_min_two_mul_cut_card_fin n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    let k0 : Fin (Fintype.card (Fin (2 * m)) - 1) := ⟨m - 1, by omega⟩
    have hk0_edge : c k0 ≤ 2 * m - 1 := by
      have hle := (SimpleGraph.pathGraph (2 * m)).cutEdgeCount_le_card_edgeFinset
        (isBipartition_cut_filter f k0.val).1
      rwa [pathGraph_card_edgeFinset] at hle
    have hk0_b : b k0 = 2 * m := by simp [b, k0, hcn]; omega
    have hsplit_c := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k0)
    have hsplit_b := Finset.add_sum_erase Finset.univ b (Finset.mem_univ k0)
    have hrest : ∑ k ∈ Finset.univ.erase k0, c k ≤ ∑ k ∈ Finset.univ.erase k0, b k :=
      Finset.sum_le_sum fun k _ ↦ hc_le k
    change ∑ k, c k ≤ (2 * m) ^ 2 / 2 - 1
    omega
  · have hm : 1 ≤ m := by omega
    let k1 : Fin (Fintype.card (Fin (2 * m + 1)) - 1) := ⟨m - 1, by omega⟩
    let k2 : Fin (Fintype.card (Fin (2 * m + 1)) - 1) := ⟨m, by omega⟩
    have hk12 : k1 ≠ k2 := fun h ↦ by
      have := congrArg Fin.val h; simp [k1, k2] at this; omega
    have hb1 : b k1 = 2 * m := by simp [b, k1, hcn]; omega
    have hb2 : b k2 = 2 * m := by simp [b, k2, hcn]; omega
    have hc1 : c k1 ≤ 2 * m := hb1 ▸ hc_le k1
    have hc2 : c k2 ≤ 2 * m := hb2 ▸ hc_le k2
    have hlt_sum : c k1 + c k2 ≤ 4 * m - 1 := by
      by_contra hnot
      have heq1 : (SimpleGraph.pathGraph (2 * m + 1)).cutEdgeCount (L k1) (R k1) =
          2 * (L k1).card := by
        rw [card_filter_le_of_equiv f k1]; simp only [k1]; change c k1 = 2 * (m - 1 + 1); omega
      have heq2 : (SimpleGraph.pathGraph (2 * m + 1)).cutEdgeCount (R k2) (L k2) =
          2 * (R k2).card := by
        rw [SimpleGraph.cutEdgeCount_comm, card_filter_lt_of_equiv f k2]
        simp only [k2]; change c k2 = 2 * (Fintype.card (Fin (2 * m + 1)) - (m + 1))
        rw [hcn]; omega
      have hdegL : ∀ v ∈ L k1, (SimpleGraph.pathGraph (2 * m + 1)).degree v = 2 := fun v hv ↦
        degree_eq_two_of_cutEdgeCount_eq (SimpleGraph.pathGraph (2 * m + 1))
          (pathGraph_degree_le_two (2 * m + 1)) heq1 hv
      have hdegR : ∀ v ∈ R k2, (SimpleGraph.pathGraph (2 * m + 1)).degree v = 2 := fun v hv ↦
        degree_eq_two_of_cutEdgeCount_eq (SimpleGraph.pathGraph (2 * m + 1))
          (pathGraph_degree_le_two (2 * m + 1)) heq2 hv
      have h0_deg := pathGraph_degree_zero (by omega : 2 ≤ 2 * m + 1)
      have hlast_deg := pathGraph_degree_last (by omega : 2 ≤ 2 * m + 1)
      have hmid : ∀ x : Fin (2 * m + 1),
          (SimpleGraph.pathGraph (2 * m + 1)).degree x = 1 → (f x : ℕ) = m := fun x hx ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hxL : x ∈ L k1 := by simp [L, k1]; omega
          have := hdegL x hxL; omega
        · have hxR : x ∈ R k2 := by simp [R, k2]; omega
          have := hdegR x hxR; omega
      have hinj : (⟨0, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
        f.injective (Fin.ext ((hmid _ h0_deg).trans (hmid _ hlast_deg).symm))
      have hval := congrArg Fin.val hinj; simp at hval; omega
    have hsplit1_c := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k1)
    have hsplit2_c := Finset.add_sum_erase (Finset.univ.erase k1) c
      (Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k2⟩)
    have hsplit1_b := Finset.add_sum_erase Finset.univ b (Finset.mem_univ k1)
    have hsplit2_b := Finset.add_sum_erase (Finset.univ.erase k1) b
      (Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k2⟩)
    have hrest : ∑ k ∈ (Finset.univ.erase k1).erase k2, c k ≤
        ∑ k ∈ (Finset.univ.erase k1).erase k2, b k := Finset.sum_le_sum fun k _ ↦ hc_le k
    change ∑ k, c k ≤ (2 * m + 1) ^ 2 / 2 - 1
    omega

/-- The spiral permutation on `Fin n` simultaneously achieving the maximum maturity weights of
both the path graph `P_n` and the cycle graph `C_n`. -/
noncomputable def pathCycleMaxPerm (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective
    (fun i : Fin n ↦
      have hi := i.isLt
      if hn : n % 2 = 0 then
        if hi0 : i.val = 0 then ⟨n / 2 - 1, by omega⟩
        else if hi1 : i.val % 2 = 1 then ⟨n - 1 - i.val / 2, by omega⟩
        else ⟨i.val / 2 - 1, by omega⟩
      else
        if hi0 : i.val = 0 then ⟨n / 2, by omega⟩
        else if hi1 : i.val % 2 = 1 then ⟨i.val / 2, by omega⟩
        else ⟨n - i.val / 2, by omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j hij; apply Fin.ext
      have hi := i.isLt; have hj := j.isLt
      have hv := congrArg Fin.val hij
      dsimp only at hv
      by_cases hn : n % 2 = 0
      · simp only [hn, ↓reduceDIte] at hv
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
          by_cases hi1 : i.val % 2 = 1 <;> by_cases hj1 : j.val % 2 = 1 <;>
          simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hv <;> omega
      · simp only [hn, ↓reduceDIte] at hv
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
          by_cases hi1 : i.val % 2 = 1 <;> by_cases hj1 : j.val % 2 = 1 <;>
          simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hv <;> omega, rfl⟩)

@[simp] theorem pathCycleMaxPerm_apply (n : ℕ) (i : Fin n) :
    pathCycleMaxPerm n i =
      have hi := i.isLt
      if hn : n % 2 = 0 then
        if hi0 : i.val = 0 then ⟨n / 2 - 1, by omega⟩
        else if hi1 : i.val % 2 = 1 then ⟨n - 1 - i.val / 2, by omega⟩
        else ⟨i.val / 2 - 1, by omega⟩
      else
        if hi0 : i.val = 0 then ⟨n / 2, by omega⟩
        else if hi1 : i.val % 2 = 1 then ⟨i.val / 2, by omega⟩
        else ⟨n - i.val / 2, by omega⟩ := rfl

private lemma sum_fin_two_mul (r : ℕ) (g : Fin (2 * r) → ℕ) :
    (∑ j : Fin (2 * r), g j) =
      ∑ j : Fin r, (g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 1 + 1 := by ring
    let g' : Fin (2 * r + 1 + 1) → ℕ := fun i ↦ g (Fin.cast h2.symm i)
    have hcast : ∑ j : Fin (2 * (r + 1)), g j = ∑ j : Fin (2 * r + 1 + 1), g' j :=
      Fintype.sum_equiv (finCongr h2) _ _ fun _ ↦ rfl
    rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ih (fun j ↦ g' j.castSucc.castSucc), Fin.sum_univ_castSucc, add_assoc]
    congr 1

private lemma sum_fin_four_sub (r c : ℕ) :
    (∑ j : Fin r, (4 * r + c - 4 * j.val)) = 2 * r ^ 2 + (c + 2) * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    have hstep : (∑ j : Fin r, (4 * (r + 1) + c - 4 * j.succ.val)) =
        ∑ j : Fin r, (4 * r + c - 4 * j.val) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_succ]; omega
    rw [hstep, ih]; simp only [Fin.val_zero, mul_zero, tsub_zero]; ring

private lemma arcWeight_pathCycleMaxPerm_eval {n : ℕ} (u v : Fin n) :
    arcWeight (toIndexPattern ((pathCycleMaxPerm n).trans
      (finCongr (Fintype.card_fin n).symm))) u v =
      Int.natAbs (((pathCycleMaxPerm n u : Fin n) : ℤ) -
        ((pathCycleMaxPerm n v : Fin n) : ℤ)) := by
  rw [arcWeight_def, toIndexPattern_apply, toIndexPattern_apply]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]; congr 1; omega

/-- `pathCycleMaxPerm n` achieves maturity weight `n ^ 2 / 2 - 1` on `SimpleGraph.pathGraph n`
for every `2 ≤ n`. -/
theorem maturityWeight_pathGraph_pathCycleMaxPerm {n : ℕ} (hn : 2 ≤ n) :
    maturityWeight (SimpleGraph.pathGraph n)
      (toIndexPattern ((pathCycleMaxPerm n).trans (finCongr (Fintype.card_fin n).symm))) =
      n ^ 2 / 2 - 1 := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, pathGraph_sum_eq_range]
  simp only [edgeWeight_mk, arcWeight_pathCycleMaxPerm_eval]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hlen : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    let g : Fin (2 * (m - 1) + 1) → ℕ := fun k ↦
      Int.natAbs (((pathCycleMaxPerm (2 * m) ⟨k.val, by omega⟩ : Fin (2 * m)) : ℤ) -
        ((pathCycleMaxPerm (2 * m) ⟨k.val + 1, by omega⟩ : Fin (2 * m)) : ℤ))
    have hrew : (∑ k : Fin (2 * m - 1),
        Int.natAbs (((pathCycleMaxPerm (2 * m) ⟨k.val, by omega⟩ : Fin (2 * m)) : ℤ) -
          ((pathCycleMaxPerm (2 * m) ⟨k.val + 1, by omega⟩ : Fin (2 * m)) : ℤ))) =
        ∑ k : Fin (2 * (m - 1) + 1), g k := Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    have hg0 : g 0 = m := by
      dsimp [g]; simp only [Nat.mul_mod_right, ↓reduceDIte]; omega
    rw [hrew, Fin.sum_univ_succ, hg0, sum_fin_two_mul]
    have hpair : ∑ j : Fin (m - 1),
        (g (⟨2 * j.val, by omega⟩ : Fin (2 * (m - 1))).succ +
          g (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (m - 1))).succ) =
        ∑ j : Fin (m - 1), (4 * (m - 1) + 1 - 4 * j.val) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      dsimp [g]; simp only [Nat.mul_mod_right, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
    rw [hpair, sum_fin_four_sub (m - 1) 1]
    have hsq : (2 * m) ^ 2 / 2 = 2 * m ^ 2 := by
      rw [show (2 * m) ^ 2 = 2 * (2 * m ^ 2) from by ring, Nat.mul_div_right _ (by omega)]
    have hlin : 2 * m ^ 2 = m + (2 * (m - 1) ^ 2 + 3 * (m - 1)) + 1 := by
      rcases m with _ | m <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]
    omega
  · have hm : 1 ≤ m := by omega
    have hlen : 2 * m + 1 - 1 = (2 * (m - 1) + 1) + 1 := by omega
    let g : Fin ((2 * (m - 1) + 1) + 1) → ℕ := fun k ↦
      Int.natAbs (((pathCycleMaxPerm (2 * m + 1) ⟨k.val, by omega⟩ : Fin (2 * m + 1)) : ℤ) -
        ((pathCycleMaxPerm (2 * m + 1) ⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)) : ℤ))
    have hrew : (∑ k : Fin (2 * m + 1 - 1),
        Int.natAbs (((pathCycleMaxPerm (2 * m + 1) ⟨k.val, by omega⟩ : Fin (2 * m + 1)) : ℤ) -
          ((pathCycleMaxPerm (2 * m + 1) ⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)) : ℤ))) =
        ∑ k : Fin ((2 * (m - 1) + 1) + 1), g k :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    have hg0 : g 0 = m := by
      dsimp [g]; have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceDIte, Fin.val_zero]; omega
    have hglast : g (Fin.last (2 * (m - 1) + 1)) = 2 := by
      dsimp [g]; have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
    rw [hrew, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    change (g (0 : Fin (2 * (m - 1) + 1)).castSucc +
        ∑ x : Fin (2 * (m - 1)), g x.succ.castSucc) +
      g (Fin.last (2 * (m - 1) + 1)) = _
    rw [show (0 : Fin (2 * (m - 1) + 1)).castSucc = 0 from rfl, hg0, hglast, sum_fin_two_mul]
    have hpair : ∑ j : Fin (m - 1),
        (g (⟨2 * j.val, by omega⟩ : Fin (2 * (m - 1))).succ.castSucc +
          g (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (m - 1))).succ.castSucc) =
        ∑ j : Fin (m - 1), (4 * (m - 1) + 3 - 4 * j.val) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt; have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      dsimp [g]; simp only [hodd, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
    rw [hpair, sum_fin_four_sub (m - 1) 3]
    have hsq : (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
      rw [show (2 * m + 1) ^ 2 = 1 + 2 * (2 * m ^ 2 + 2 * m) from by ring,
        Nat.add_mul_div_left _ _ (by omega)]
      norm_num
    have hlin : 2 * m ^ 2 + 2 * m = m + (2 * (m - 1) ^ 2 + 5 * (m - 1) + 2) + 1 := by
      rcases m with _ | m <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]
    omega

/-- The maximum maturity weight of `SimpleGraph.pathGraph n` for `2 ≤ n` is `n ^ 2 / 2 - 1`. -/
theorem maxMaturityWeight_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    maxMaturityWeight (SimpleGraph.pathGraph n) = n ^ 2 / 2 - 1 := by
  refine le_antisymm (maxMaturityWeight_pathGraph_le hn) ?_
  rw [← maturityWeight_pathGraph_pathCycleMaxPerm hn]
  exact le_maxMaturityWeight (SimpleGraph.pathGraph n) _

/-- For `P_2`, minimum and maximum maturity weights coincide (`1`); for `3 ≤ n`, the minimum
maturity weight of `P_n` is strictly less than its maximum maturity weight. -/
theorem pathGraph_min_lt_max :
    minMaturityWeight (SimpleGraph.pathGraph 2) = maxMaturityWeight (SimpleGraph.pathGraph 2) ∧
      ∀ n : ℕ, 3 ≤ n →
        minMaturityWeight (SimpleGraph.pathGraph n) < maxMaturityWeight (SimpleGraph.pathGraph n) :=
  ⟨by rw [minMaturityWeight_pathGraph, maxMaturityWeight_pathGraph (by omega)]; decide,
    fun n hn ↦ by
      rw [minMaturityWeight_pathGraph, maxMaturityWeight_pathGraph (by omega)]
      rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
      have hdiv : k + 4 ≤ (k + 3) ^ 2 / 2 :=
        Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith)
      omega⟩

private def pathGraphIsoOfEq {a b : ℕ} (h : a = b) :
    SimpleGraph.pathGraph a ≃g SimpleGraph.pathGraph b :=
  h ▸ SimpleGraph.Iso.refl

/-- Zan'e's Theorem: among finite connected simple graphs with `q` edges, a graph `H` achieves the
global minimum of `minMaturityWeight` if and only if `H` is isomorphic to `P_{q + 1}`. -/
theorem minMaturityWeight_eq_sInf_iff_nonempty_iso_pathGraph {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.Connected) {q : ℕ}
    (hq : H.edgeFinset.card = q) :
    minMaturityWeight H =
        sInf {w : ℕ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
          G.Connected ∧ G.edgeSet.ncard = q ∧ minMaturityWeight G = w} ↔
      Nonempty (H ≃g SimpleGraph.pathGraph (q + 1)) := by
  let S : Set ℕ := {w : ℕ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    G.Connected ∧ G.edgeSet.ncard = q ∧ minMaturityWeight G = w}
  have hp_mem : q ∈ S := by
    refine ⟨q + 1, SimpleGraph.pathGraph (q + 1), SimpleGraph.connected_pathGraph_add_one q, ?_,
      by rw [minMaturityWeight_pathGraph]; omega⟩
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, pathGraph_card_edgeFinset]; omega
  have hsInf_eq : sInf S = q := by
    refine le_antisymm (Nat.sInf_le hp_mem) (le_csInf ⟨q, hp_mem⟩ ?_)
    rintro w ⟨m, G, _, hGcard, rfl⟩
    classical
    have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [← hGcard, hnc]; exact edgeFinset_card_le_minMaturityWeight G
  rw [hsInf_eq]
  conv_lhs => rw [← hq]
  rw [minMaturityWeight_eq_card_edgeFinset_iff_nonempty_iso_pathGraph H hH]
  constructor
  · rintro ⟨φ⟩
    have hcard : Fintype.card V = q + 1 := by
      have hc := SimpleGraph.Iso.card_edgeFinset_eq φ
      rw [hq, pathGraph_card_edgeFinset] at hc
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hH.nonempty
      omega
    exact ⟨φ.trans (pathGraphIsoOfEq hcard)⟩
  · rintro ⟨φ⟩
    have hcard : Fintype.card V = q + 1 := by
      have := Fintype.card_congr φ.toEquiv; rwa [Fintype.card_fin] at this
    exact ⟨φ.trans (pathGraphIsoOfEq hcard.symm)⟩

end PathGraphs

/-! ### 4. Cycle Graphs `C_n` -/

section CycleGraphs

private lemma cycleGraph_sum_eq_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (g : Sym2 (Fin n) → ℕ) :
    ∑ e ∈ (SimpleGraph.cycleGraph n).edgeFinset, g e =
      ∑ i : Fin n, g s(i, i + 1) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ s(i, i + 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact TauCeti.cycleGraph_adj_add_one hn i
  · intro i _ j _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso; exact TauCeti.add_one_add_one_ne_self hn j (by rw [← h1, h2])
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he with h | h
    · exact ⟨u, Finset.mem_univ _, by rw [h]⟩
    · exact ⟨v, Finset.mem_univ _, by rw [h, Sym2.eq_swap]⟩

/-- For `3 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` has `n` edges. -/
theorem cycleGraph_card_edgeFinset {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeFinset.card = n := by
  have : NeZero n := ⟨by omega⟩
  rw [Finset.card_eq_sum_ones, cycleGraph_sum_eq_fin hn]; simp

private lemma two_le_cutEdgeCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) {X Y : Finset (Fin n)}
    (hbip : SimpleGraph.IsBipartition X Y) (hX : X.Nonempty) (hY : Y.Nonempty) :
    2 ≤ (SimpleGraph.cycleGraph n).cutEdgeCount X Y := by
  have : NeZero n := ⟨by omega⟩
  have hcross : ∀ A B : Finset (Fin n), SimpleGraph.IsBipartition A B → A.Nonempty → B.Nonempty →
      ∃ a : Fin n, a ∈ A ∧ a + 1 ∈ B := fun A B hAB ⟨a0, ha0⟩ ⟨b0, hb0⟩ ↦ by
    by_contra hno; push Not at hno
    have hstep : ∀ k : ℕ, a0 + ⟨k % n, Nat.mod_lt k (by omega)⟩ ∈ A := fun k ↦ by
      induction k with
      | zero => simpa using ha0
      | succ k ih =>
        have heq : a0 + ⟨(k + 1) % n, Nat.mod_lt (k + 1) (by omega)⟩ =
            (a0 + ⟨k % n, Nat.mod_lt k (by omega)⟩) + 1 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ n)]
          exact calc (a0.val + (k + 1) % n) % n
              = (a0.val + (k + 1)) % n := Nat.add_mod_mod _ _ _
            _ = (a0.val + k + 1) % n := by rw [add_assoc]
            _ = ((a0.val + k) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
            _ = ((a0.val + k % n) % n + 1) % n := by rw [Nat.add_mod_mod]
        rw [heq]
        rcases hAB.mem_or_mem ((a0 + ⟨k % n, Nat.mod_lt k (by omega)⟩) + 1) with hk | hk
        · exact hk
        · exact absurd hk (hno _ ih)
    have hbA : b0 ∈ A := by
      have hmod : (b0 - a0).val % n = (b0 - a0).val := Nat.mod_eq_of_lt (b0 - a0).isLt
      have heq : a0 + ⟨(b0 - a0).val % n, Nat.mod_lt _ (by omega)⟩ = b0 := by
        have hfin : (⟨(b0 - a0).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b0 - a0 :=
          Fin.ext hmod
        rw [hfin, add_sub_cancel]
      exact heq ▸ hstep (b0 - a0).val
    exact Finset.disjoint_left.mp hAB.1 hbA hb0
  obtain ⟨a, haX, haY⟩ := hcross X Y hbip hX hY
  obtain ⟨b, hbY, hbX⟩ := hcross Y X hbip.symm hY hX
  have hadj1 : (a, a + 1) ∈ (SimpleGraph.cycleGraph n).interedges X Y :=
    (SimpleGraph.mem_interedges_iff ..).mpr ⟨haX, haY, TauCeti.cycleGraph_adj_add_one hn a⟩
  have hadj2 : (b + 1, b) ∈ (SimpleGraph.cycleGraph n).interedges X Y :=
    (SimpleGraph.mem_interedges_iff ..).mpr ⟨hbX, hbY, (TauCeti.cycleGraph_adj_add_one hn b).symm⟩
  have hne : (a, a + 1) ≠ (b + 1, b) := fun heq ↦ by
    have h1 : a = b + 1 := congrArg Prod.fst heq
    have h2 : a + 1 = b := congrArg Prod.snd heq
    exact TauCeti.add_one_add_one_ne_self hn b (by rw [← h1, h2])
  rw [SimpleGraph.cutEdgeCount_def]
  have hsub : {(a, a + 1), (b + 1, b)} ⊆ (SimpleGraph.cycleGraph n).interedges X Y := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hadj1
    · rw [Finset.mem_singleton.mp hp']; exact hadj2
  exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub

private def cyclePosFun (n : ℕ) (l : Fin n) : Fin n :=
  have hl := l.isLt
  if hl0 : l.val = 0 then ⟨0, l.pos⟩
  else if hl1 : l.val % 2 = 1 then ⟨(l.val + 1) / 2, by omega⟩
  else ⟨n - l.val / 2, by omega⟩

private lemma cyclePosFun_injective (n : ℕ) : Injective (cyclePosFun n) := by
  intro l₁ l₂ h; apply Fin.ext
  have h1 := l₁.isLt; have h2 := l₂.isLt
  have hv := congrArg Fin.val h; simp only [cyclePosFun] at hv
  by_cases h10 : l₁.val = 0 <;> by_cases h20 : l₂.val = 0 <;>
    by_cases h11 : l₁.val % 2 = 1 <;> by_cases h21 : l₂.val % 2 = 1 <;>
    simp only [h10, h20, h11, h21, ↓reduceDIte] at hv <;> omega

private noncomputable def cycleMinLabelToPos (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (cyclePosFun n)
    ((Fintype.bijective_iff_injective_and_card (cyclePosFun n)).mpr
      ⟨cyclePosFun_injective n, rfl⟩)

private lemma cycleMinLabelToPos_symm_weight_le_two {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj u v) :
    edgeWeight (toIndexPattern ((cycleMinLabelToPos n).symm.trans
      (finCongr (Fintype.card_fin n).symm))) s(u, v) ≤ 2 := by
  have : NeZero n := ⟨by omega⟩
  let g := (cycleMinLabelToPos n).symm
  let l₁ := g u; let l₂ := g v
  have hl₁ : cyclePosFun n l₁ = u := (cycleMinLabelToPos n).apply_symm_apply u
  have hl₂ : cyclePosFun n l₂ = v := (cycleMinLabelToPos n).apply_symm_apply v
  have hweight : edgeWeight (toIndexPattern (g.trans (finCongr (Fintype.card_fin n).symm)))
      s(u, v) = Int.natAbs ((l₁.val : ℤ) - (l₂.val : ℤ)) := by
    rw [edgeWeight_mk, arcWeight_def, toIndexPattern_apply, toIndexPattern_apply]
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]; congr 1; omega
  rw [hweight]
  have hstep : ∀ a b : Fin n, cyclePosFun n b = cyclePosFun n a + 1 →
      Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ 2 := fun a b hab ↦ by
    have ha := a.isLt; have hb := b.isLt
    have hval := congrArg Fin.val hab
    rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ n)] at hval
    have hmod : ((cyclePosFun n a).val + 1) % n =
        if (cyclePosFun n a).val + 1 = n then 0 else (cyclePosFun n a).val + 1 := by
      split_ifs with heq
      · simp [heq]
      · exact Nat.mod_eq_of_lt (by have := (cyclePosFun n a).isLt; omega)
    rw [hmod] at hval; simp only [cyclePosFun] at hval
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
      by_cases ha1 : a.val % 2 = 1 <;> by_cases hb1 : b.val % 2 = 1 <;>
      simp only [ha0, hb0, ha1, hb1, ↓reduceDIte] at hval <;>
      split_ifs at hval <;> omega
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hl₁ ▸ hl₂ ▸ hadj) with h | h
  · exact hstep l₁ l₂ h
  · rw [← Int.natAbs_neg, neg_sub]; exact hstep l₂ l₁ h

/-- For `3 ≤ n`, the minimum maturity weight of `SimpleGraph.cycleGraph n` is `2 * (n - 1)`. -/
theorem minMaturityWeight_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    minMaturityWeight (SimpleGraph.cycleGraph n) = 2 * (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hlo : 2 * (n - 1) ≤ minMaturityWeight (SimpleGraph.cycleGraph n) := by
    rw [le_minMaturityWeight_iff]; intro f; classical
    rw [maturityWeight_eq_sum_cutEdgeCount]
    have hcn : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hcut : ∀ k : Fin (Fintype.card (Fin n) - 1),
        2 ≤ (SimpleGraph.cycleGraph n).cutEdgeCount
          (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) := fun k ↦ by
      have hX : (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val).Nonempty :=
        ⟨f.symm ⟨0, by omega⟩, by simp⟩
      have hY : (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)).Nonempty :=
        ⟨f.symm ⟨n - 1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          have := k.isLt; omega⟩
      exact two_le_cutEdgeCount_cycleGraph hn (isBipartition_cut_filter f k.val) hX hY
    calc 2 * (n - 1) = ∑ _ : Fin (Fintype.card (Fin n) - 1), 2 := by
          simp [hcn, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hcut k
  refine le_antisymm ?_ hlo
  let f : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (cycleMinLabelToPos n).symm.trans (finCongr (Fintype.card_fin n).symm)
  refine (minMaturityWeight_le (SimpleGraph.cycleGraph n) f).trans ?_
  rw [maturityWeight_eq_sum_edgeFinset]
  let e1 : Sym2 (Fin n) := s(cyclePosFun n ⟨0, by omega⟩, cyclePosFun n ⟨1, by omega⟩)
  let e2 : Sym2 (Fin n) :=
    s(cyclePosFun n ⟨n - 2, by omega⟩, cyclePosFun n ⟨n - 1, by omega⟩)
  have he1_mem : e1 ∈ (SimpleGraph.cycleGraph n).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    have hp0 : cyclePosFun n ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [cyclePosFun]
    have hp1 : cyclePosFun n ⟨1, by omega⟩ = ⟨1, by omega⟩ := by simp [cyclePosFun]
    have h1 : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ + 1 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ n)]
      exact (Nat.mod_eq_of_lt (by omega)).symm)
    rw [hp0, hp1, h1]; exact TauCeti.cycleGraph_adj_add_one hn ⟨0, by omega⟩
  have he2_mem : e2 ∈ (SimpleGraph.cycleGraph n).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    have hadj : cyclePosFun n ⟨n - 2, by omega⟩ + 1 = cyclePosFun n ⟨n - 1, by omega⟩ ∨
        cyclePosFun n ⟨n - 1, by omega⟩ + 1 = cyclePosFun n ⟨n - 2, by omega⟩ := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hp1 : cyclePosFun (2 * m) ⟨2 * m - 2, by omega⟩ = ⟨m + 1, by omega⟩ := by
          apply Fin.ext
          simp only [cyclePosFun, show (2 * m - 2) ≠ 0 from by omega,
            show (2 * m - 2) % 2 ≠ 1 from by omega, ↓reduceDIte]
          omega
        have hp2 : cyclePosFun (2 * m) ⟨2 * m - 1, by omega⟩ = ⟨m, by omega⟩ := by
          apply Fin.ext
          simp only [cyclePosFun, show (2 * m - 1) ≠ 0 from by omega,
            show (2 * m - 1) % 2 = 1 from by omega, ↓reduceDIte]
          omega
        rw [hp1, hp2]; right; apply Fin.ext
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ 2 * m)]
        exact Nat.mod_eq_of_lt (by change m + 1 < 2 * m; omega)
      · have hp1 : cyclePosFun (2 * m + 1) ⟨2 * m + 1 - 2, by omega⟩ = ⟨m, by omega⟩ := by
          apply Fin.ext
          simp only [cyclePosFun, show (2 * m + 1 - 2) ≠ 0 from by omega,
            show (2 * m + 1 - 2) % 2 = 1 from by omega, ↓reduceDIte]
          omega
        have hp2 : cyclePosFun (2 * m + 1) ⟨2 * m + 1 - 1, by omega⟩ = ⟨m + 1, by omega⟩ := by
          apply Fin.ext
          simp only [cyclePosFun, show (2 * m + 1 - 1) ≠ 0 from by omega,
            show (2 * m + 1 - 1) % 2 ≠ 1 from by omega, ↓reduceDIte]
          omega
        rw [hp1, hp2]; left; apply Fin.ext
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ 2 * m + 1)]
        exact Nat.mod_eq_of_lt (by change m + 1 < 2 * m + 1; omega)
    rcases hadj with h | h
    · rw [← h]; exact TauCeti.cycleGraph_adj_add_one hn _
    · rw [← h]; exact (TauCeti.cycleGraph_adj_add_one hn _).symm
  have he12_ne : e1 ≠ e2 := by
    intro heq
    have hsym := congrArg (Sym2.map (cycleMinLabelToPos n).symm) heq
    change s((cycleMinLabelToPos n).symm ((cycleMinLabelToPos n) ⟨0, by omega⟩),
      (cycleMinLabelToPos n).symm ((cycleMinLabelToPos n) ⟨1, by omega⟩)) =
      s((cycleMinLabelToPos n).symm ((cycleMinLabelToPos n) ⟨n - 2, by omega⟩),
        (cycleMinLabelToPos n).symm ((cycleMinLabelToPos n) ⟨n - 1, by omega⟩)) at hsym
    simp only [Equiv.symm_apply_apply] at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨_, hb⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val hb; simp at this; omega
    · have := congrArg Fin.val ha; simp at this; omega
  have hw_eval : ∀ a b : Fin n, edgeWeight (toIndexPattern f)
      s(cyclePosFun n a, cyclePosFun n b) = Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := fun a b ↦ by
    have h1 : (cycleMinLabelToPos n).symm (cyclePosFun n a) = a :=
      (cycleMinLabelToPos n).symm_apply_apply a
    have h2 : (cycleMinLabelToPos n).symm (cyclePosFun n b) = b :=
      (cycleMinLabelToPos n).symm_apply_apply b
    rw [edgeWeight_mk, arcWeight_def, toIndexPattern_apply, toIndexPattern_apply]
    simp only [f, Equiv.trans_apply, h1, h2, finCongr_apply, Fin.val_cast]; congr 1; omega
  have hw1 : edgeWeight (toIndexPattern f) e1 = 1 := by simp [e1, hw_eval]
  have hw2 : edgeWeight (toIndexPattern f) e2 = 1 := by simp [e2, hw_eval]; omega
  have hsplit1 := Finset.add_sum_erase (SimpleGraph.cycleGraph n).edgeFinset
    (edgeWeight (toIndexPattern f)) he1_mem
  have hsplit2 := Finset.add_sum_erase ((SimpleGraph.cycleGraph n).edgeFinset.erase e1)
    (edgeWeight (toIndexPattern f)) (Finset.mem_erase.mpr ⟨he12_ne.symm, he2_mem⟩)
  have hcard_rest : (((SimpleGraph.cycleGraph n).edgeFinset.erase e1).erase e2).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12_ne.symm, he2_mem⟩),
      Finset.card_erase_of_mem he1_mem, cycleGraph_card_edgeFinset hn]; omega
  have hrest_le : ∑ e ∈ ((SimpleGraph.cycleGraph n).edgeFinset.erase e1).erase e2,
      edgeWeight (toIndexPattern f) e ≤ 2 * (n - 2) := by
    calc ∑ e ∈ ((SimpleGraph.cycleGraph n).edgeFinset.erase e1).erase e2,
          edgeWeight (toIndexPattern f) e
        ≤ ∑ _ ∈ ((SimpleGraph.cycleGraph n).edgeFinset.erase e1).erase e2, 2 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
          induction e using Sym2.ind with | _ u v =>
          exact cycleMinLabelToPos_symm_weight_le_two hn
            ((SimpleGraph.mem_edgeFinset.mp hmem) : (SimpleGraph.cycleGraph n).Adj u v)
      _ = 2 * (n - 2) := by rw [Finset.sum_const, smul_eq_mul, hcard_rest, mul_comm]
  omega

/-- `pathCycleMaxPerm n` achieves maturity weight `n ^ 2 / 2` on `SimpleGraph.cycleGraph n`
for every `3 ≤ n`. -/
theorem maturityWeight_cycleGraph_pathCycleMaxPerm {n : ℕ} (hn : 3 ≤ n) :
    maturityWeight (SimpleGraph.cycleGraph n)
      (toIndexPattern ((pathCycleMaxPerm n).trans (finCongr (Fintype.card_fin n).symm))) =
      n ^ 2 / 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let f : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (pathCycleMaxPerm n).trans (finCongr (Fintype.card_fin n).symm)
  let e0 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  have he0_not : e0 ∉ (SimpleGraph.pathGraph n).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
    simp only [not_or]; omega
  have hunion : (SimpleGraph.cycleGraph n).edgeFinset =
      insert e0 (SimpleGraph.pathGraph n).edgeFinset := by
    have hstep : ∀ x y : Fin n, y = x + 1 →
        s(x, y) ∈ insert e0 (SimpleGraph.pathGraph n).edgeFinset := fun x y h ↦ by
      rw [Finset.mem_insert, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.pathGraph_adj]
      have hv := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ n)] at hv
      by_cases hx : x.val = n - 1
      · left
        rw [hx, show n - 1 + 1 = n from by omega, Nat.mod_self] at hv
        rw [show x = ⟨n - 1, by omega⟩ from Fin.ext hx,
          show y = ⟨0, by omega⟩ from Fin.ext hv, Sym2.eq_swap]
      · right; left; rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hv.symm
    ext e; induction e using Sym2.ind with | _ u v =>
    constructor
    · intro huv
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at huv
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
      · exact hstep u v h
      · rw [Sym2.eq_swap]; exact hstep v u h
    · intro he
      rw [Finset.mem_insert, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rcases he with heq | huv
      · have h1 : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := Fin.ext (by
          rw [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ n)]
          simp [show n - 1 + 1 = n from by omega])
        exact (SimpleGraph.adj_congr_of_sym2 (SimpleGraph.cycleGraph n) heq).mpr
          (h1 ▸ (TauCeti.cycleGraph_adj_add_one hn ⟨n - 1, by omega⟩).symm)
      · exact SimpleGraph.pathGraph_le_cycleGraph huv
  have hw0 : edgeWeight (toIndexPattern f) e0 = 1 := by
    rw [edgeWeight_mk, arcWeight_pathCycleMaxPerm_eval]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hdiv1 : 2 * m / 2 = m := by omega
      have hdiv2 : (2 * m - 1) / 2 = m - 1 := by omega
      simp only [pathCycleMaxPerm_apply, Nat.mul_mod_right, ↓reduceDIte]
      split_ifs <;> dsimp only <;> rw [hdiv1] <;> (try rw [hdiv2]) <;> omega
    · have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 - 1) / 2 = m := by omega
      simp only [pathCycleMaxPerm_apply, hodd, ↓reduceDIte]
      split_ifs <;> dsimp only <;> rw [hdiv1] <;> (try rw [hdiv2]) <;> omega
  rw [maturityWeight_eq_sum_edgeFinset, hunion, Finset.sum_insert he0_not, hw0,
    ← maturityWeight_eq_sum_edgeFinset, maturityWeight_pathGraph_pathCycleMaxPerm (by omega)]
  have hpos : 1 ≤ n ^ 2 / 2 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith)
  omega

/-- For `3 ≤ n`, the maximum maturity weight of `SimpleGraph.cycleGraph n` is `n ^ 2 / 2`,
exceeding the path maximum by `1`. -/
theorem maxMaturityWeight_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    maxMaturityWeight (SimpleGraph.cycleGraph n) = n ^ 2 / 2 ∧
      maxMaturityWeight (SimpleGraph.cycleGraph n) =
        maxMaturityWeight (SimpleGraph.pathGraph n) + 1 := by
  have hup : maxMaturityWeight (SimpleGraph.cycleGraph n) ≤ n ^ 2 / 2 := by
    rw [maxMaturityWeight_le_iff]; intro f; classical
    rw [maturityWeight_eq_sum_cutEdgeCount]
    have hdeg : ∀ v : Fin n, (SimpleGraph.cycleGraph n).degree v ≤ 2 := fun v ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [SimpleGraph.cycleGraph_degree_three_le]
    have hcut : ∀ k : Fin (Fintype.card (Fin n) - 1),
        (SimpleGraph.cycleGraph n).cutEdgeCount
          (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
          (Finset.univ.filter fun v ↦ k.val < (f v : ℕ)) ≤
          min (2 * (k.val + 1)) (2 * (Fintype.card (Fin n) - (k.val + 1))) := fun k ↦ by
      have h := cutEdgeCount_le_mul_card_of_degree_le (SimpleGraph.cycleGraph n) hdeg
        (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k.val)
        (Finset.univ.filter fun v ↦ k.val < (f v : ℕ))
      rw [card_filter_le_of_equiv f k, card_filter_lt_of_equiv f k] at h
      exact le_min h.1 h.2
    exact (Finset.sum_le_sum fun k _ ↦ hcut k).trans_eq (sum_min_two_mul_cut_card_fin n)
  have hlo : n ^ 2 / 2 ≤ maxMaturityWeight (SimpleGraph.cycleGraph n) := by
    rw [← maturityWeight_cycleGraph_pathCycleMaxPerm hn]
    exact le_maxMaturityWeight (SimpleGraph.cycleGraph n) _
  have hmax : maxMaturityWeight (SimpleGraph.cycleGraph n) = n ^ 2 / 2 := le_antisymm hup hlo
  have hpath := maxMaturityWeight_pathGraph (by omega : 2 ≤ n)
  have hpos : 1 ≤ n ^ 2 / 2 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by nlinarith)
  exact ⟨hmax, by rw [hmax, hpath]; omega⟩

/-- Every standard index pattern on `C_3` produces maturity weight `4`. -/
theorem maturityWeight_cycleGraph_three (f : Fin 3 ≃ Fin (Fintype.card (Fin 3))) :
    maturityWeight (SimpleGraph.cycleGraph 3) (toIndexPattern f) = 4 := by
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact (maturityWeight_completeGraph_toIndexPattern 3 f).2

/-- For `C_3`, minimum and maximum maturity weights coincide (`4`); for `4 ≤ n`, the minimum
maturity weight of `C_n` is strictly less than its maximum maturity weight. -/
theorem cycleGraph_min_lt_max :
    (minMaturityWeight (SimpleGraph.cycleGraph 3) = maxMaturityWeight (SimpleGraph.cycleGraph 3) ∧
      minMaturityWeight (SimpleGraph.cycleGraph 3) = 4) ∧
      ∀ n : ℕ, 4 ≤ n →
        minMaturityWeight (SimpleGraph.cycleGraph n) <
          maxMaturityWeight (SimpleGraph.cycleGraph n) := by
  refine ⟨⟨?_, by rw [minMaturityWeight_cycleGraph (by omega)]⟩, fun n hn ↦ ?_⟩
  · rw [minMaturityWeight_cycleGraph (by omega), (maxMaturityWeight_cycleGraph (by omega)).1]
    decide
  · rw [minMaturityWeight_cycleGraph (by omega), (maxMaturityWeight_cycleGraph (by omega)).1]
    rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
    have hsq : 4 * (k + 3) + 1 < (k + 4) ^ 2 := by nlinarith
    omega

end CycleGraphs

end Papers.arxiv_1403_8109
