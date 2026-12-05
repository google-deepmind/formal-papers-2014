module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxue Zhu, Lihua You, and Jieshan Yang,
   "The Minimal Total Irregularity of Graphs", arXiv:1404.0931v1 (2014-04-03),
   https://arxiv.org/abs/1404.0931. Original paper copyright (c) 2014 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Multiset.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree Sequences, Irregularity, Total Irregularity, and Excess Classification

Foundational definitions and degree-sequence identities for the Lean 4 formalization of
Yingxue Zhu, Lihua You, and Jieshan Yang, *The Minimal Total Irregularity of Graphs*
(`main.tex`, `arXiv:1404.0931v1`, dated 2014-04-03), covering
the core definitions and basic properties in Section 1 (Introduction), Lemma 4 (`\label{lem4}`),
and the branch-excess classification used across Sections 3--5.

## Main declarations

* `Papers.«arxiv-1404.0931».degreeSeq`: non-increasingly sorted vertex degree sequence of a
  finite simple graph.
* `Papers.«arxiv-1404.0931».edgeImbalance`,
  `Papers.«arxiv-1404.0931».irregularity`: edge imbalance $|d_G(u) - d_G(v)|$ and Albertson's
  irregularity $\mathrm{irr}(G) = \sum_{uv \in E} |d_G(u) - d_G(v)|$.
* `Papers.«arxiv-1404.0931».totalIrregularity`,
  `Papers.«arxiv-1404.0931».listTotalIrregularity`: Abdo--Dimitrov total irregularity
  $\mathrm{irr}_t(G) = \frac{1}{2} \sum_{u, v \in V} |d_G(u) - d_G(v)|$ and its degree-sequence
  counterpart.
* `Papers.«arxiv-1404.0931».totalIrregularity_eq_of_degreeSeq_eq`,
  `Papers.«arxiv-1404.0931».exists_degreeSeq_eq_and_irregularity_ne`: invariance of
  $\mathrm{irr}_t$ under equal degree sequences and concrete 7-vertex witness that $\mathrm{irr}$
  is not determined by the degree sequence.
* `Papers.«arxiv-1404.0931».totalIrregularity_eq_zero_iff`,
  `Papers.«arxiv-1404.0931».irregularity_eq_zero_iff_of_connected`,
  `Papers.«arxiv-1404.0931».irregularity_le_totalIrregularity`: vanishing characterizations
  and the bound $\mathrm{irr}(G) \le \mathrm{irr}_t(G)$.
* `Papers.«arxiv-1404.0931».sum_degree_eq_two_mul_card_edgeFinset`: handshaking identity
  (`Lemma 4`, `\label{lem4}`).
* `Papers.«arxiv-1404.0931».pendantCount`, `Papers.«arxiv-1404.0931».branchCount`,
  `Papers.«arxiv-1404.0931».sum_ncard_neighborSet_add_pendantCount`,
  `Papers.«arxiv-1404.0931».listTotalIrregularity_append_replicate`,
  `Papers.«arxiv-1404.0931».degreeSeq_of_excess_eq_zero`,
  `Papers.«arxiv-1404.0931».degreeSeq_of_excess_eq_one`,
  `Papers.«arxiv-1404.0931».degreeSeq_of_excess_eq_two`,
  `Papers.«arxiv-1404.0931».degreeSeq_of_excess_eq_three`: branch-excess and degree-sequence
  evaluation infrastructure for Sections 3--5.

## Source correspondence

* Section 1, lines 110--113: `degreeSeq`, `degreeSeq_eq_iff`, `Iso.degreeSeq_eq`.
* Section 1, eq. (1) (line 118): `edgeImbalance`, `irregularity`.
* Section 1, eq. (2) (line 125): `totalIrregularity`, `cast_totalIrregularity_real`.
* Section 1, lines 127--130: `totalIrregularity_eq_of_degreeSeq_eq`,
  `exists_degreeSeq_eq_and_irregularity_ne`, `totalIrregularity_eq_zero_iff`,
  `irregularity_eq_zero_iff_of_connected`, `irregularity_le_totalIrregularity`.
* Section 3, Lemma 4 (`\label{lem4}`, lines 267--269): `sum_degree_eq_two_mul_card_edgeFinset`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Non-Increasing Degree Sequences -/

section DegreeSeq

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The non-increasingly sorted vertex degree sequence $(d_G(v_1), \dots, d_G(v_n))$ with
$d_G(v_1) \ge \dots \ge d_G(v_n)$ of a finite simple graph `G`. -/
noncomputable def degreeSeq (G : SimpleGraph V) : List ℕ :=
  ((Finset.univ.val.map fun v : V ↦ (G.neighborSet v).ncard).sort (· ≤ ·)).reverse

theorem degreeSeq_def (G : SimpleGraph V) :
    degreeSeq G =
      ((Finset.univ.val.map fun v : V ↦ (G.neighborSet v).ncard).sort (· ≤ ·)).reverse :=
  rfl

/-- Under `[DecidableRel G.Adj]`, `degreeSeq G` sorts `G.degree` in non-increasing order. -/
theorem degreeSeq_eq_sort_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeSeq G = ((Finset.univ.val.map fun v : V ↦ G.degree v).sort (· ≤ ·)).reverse := by
  simp only [degreeSeq, G.ncard_neighborSet]

@[simp]
theorem length_degreeSeq (G : SimpleGraph V) : (degreeSeq G).length = Fintype.card V := by
  rw [degreeSeq, List.length_reverse, Multiset.length_sort, Multiset.card_map,
    Finset.card_val, Finset.card_univ]

/-- The degree sequence `degreeSeq G` is sorted in non-increasing order `(· ≥ ·)`. -/
theorem pairwise_degreeSeq (G : SimpleGraph V) : (degreeSeq G).Pairwise (· ≥ ·) := by
  rw [degreeSeq, List.pairwise_reverse]
  exact Multiset.pairwise_sort _ (· ≤ ·)

/-- Viewing `degreeSeq G` as a multiset recovers the multiset of vertex degrees of `G`. -/
theorem coe_degreeSeq (G : SimpleGraph V) :
    (degreeSeq G : Multiset ℕ) = Finset.univ.val.map fun v : V ↦ (G.neighborSet v).ncard := by
  rw [degreeSeq, Multiset.coe_reverse, Multiset.sort_eq]

/-- Viewing `degreeSeq G` as a multiset under `[DecidableRel G.Adj]` recovers the multiset of
`G.degree` values. -/
theorem coe_degreeSeq_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G : Multiset ℕ) = Finset.univ.val.map fun v : V ↦ G.degree v := by
  simp only [coe_degreeSeq, G.ncard_neighborSet]

/-- Canonical characterization of `degreeSeq G = l`: `l` is non-increasingly sorted and has the
same multiset of entries as the vertex degrees of `G`. -/
theorem degreeSeq_eq_iff (G : SimpleGraph V) (l : List ℕ) :
    degreeSeq G = l ↔
      l.Pairwise (· ≥ ·) ∧
        (l : Multiset ℕ) = Finset.univ.val.map fun v : V ↦ (G.neighborSet v).ncard := by
  refine ⟨fun h ↦ h ▸ ⟨pairwise_degreeSeq G, coe_degreeSeq G⟩, fun ⟨hpw, hm⟩ ↦ ?_⟩
  have hperm : (degreeSeq G).Perm l := by rw [← Multiset.coe_eq_coe, coe_degreeSeq, hm]
  exact hperm.eq_of_pairwise' (pairwise_degreeSeq G) hpw

/-- Graph isomorphisms preserve `degreeSeq`. -/
theorem Iso.degreeSeq_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    degreeSeq G = degreeSeq H := by
  classical
  rw [degreeSeq_eq_iff]
  refine ⟨pairwise_degreeSeq H, ?_⟩
  rw [coe_degreeSeq_degree H]
  simp only [G.ncard_neighborSet]
  have hval : (Finset.univ : Finset W).val = (Finset.univ : Finset V).val.map e.toEquiv :=
    (congrArg Finset.val (Finset.univ_map_equiv_to_embedding e.toEquiv).symm).trans
      (Finset.map_val _ _)
  rw [hval, Multiset.map_map]
  congr 1
  ext v
  exact e.degree_eq v

/-- The sum of `degreeSeq G` equals the sum of vertex degrees of `G`. -/
theorem sum_degreeSeq (G : SimpleGraph V) :
    (degreeSeq G).sum = ∑ v : V, (G.neighborSet v).ncard := by
  rw [← Multiset.sum_coe, coe_degreeSeq]
  rfl

end DegreeSeq

/-! ### 2. Imbalance, Albertson Irregularity, and Total Irregularity -/

section Irregularity

/-- The imbalance $|d_G(u) - d_G(v)|$ on an unordered pair `e : Sym2 V`. -/
noncomputable def edgeImbalance {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦
    Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)),
    fun u v ↦ by dsimp; rw [← Int.natAbs_neg]; congr 1; ring⟩ e

theorem edgeImbalance_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    edgeImbalance G e =
      Sym2.lift ⟨fun u v ↦
        Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)),
        fun u v ↦ by dsimp; rw [← Int.natAbs_neg]; congr 1; ring⟩ e :=
  rfl

@[simp, grind =]
theorem edgeImbalance_mk {V : Type*} (G : SimpleGraph V) (u v : V) :
    edgeImbalance G s(u, v) =
      Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) :=
  rfl

/-- Diagonal imbalance `edgeImbalance G s(u, u)` vanishes. -/
theorem edgeImbalance_diag {V : Type*} (G : SimpleGraph V) (u : V) :
    edgeImbalance G s(u, u) = 0 := by
  simp

/-- Under `[DecidableRel G.Adj]`, `edgeImbalance G s(u, v)` equals `|G.degree u - G.degree v|`. -/
theorem edgeImbalance_mk_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    edgeImbalance G s(u, v) = Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) := by
  simp [G.ncard_neighborSet]

/-- Albertson's irregularity $\mathrm{irr}(G) = \sum_{uv \in E(G)} |d_G(u) - d_G(v)|$. -/
noncomputable def irregularity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ e : Sym2 V, G.edgeSet.indicator (edgeImbalance G) e

theorem irregularity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    irregularity G = ∑ e : Sym2 V, G.edgeSet.indicator (edgeImbalance G) e :=
  rfl

/-- Under `[DecidableRel G.Adj]`, `irregularity G` sums `edgeImbalance G` over `G.edgeFinset`. -/
theorem irregularity_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    irregularity G = ∑ e ∈ G.edgeFinset, edgeImbalance G e := by
  classical
  rw [irregularity_def, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Sym2 V))
    (fun e ↦ e ∈ G.edgeFinset)]
  have h1 : ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ e ∈ G.edgeFinset),
      G.edgeSet.indicator (edgeImbalance G) e = ∑ e ∈ G.edgeFinset, edgeImbalance G e := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun e he ↦ Set.indicator_of_mem (mem_edgeFinset.mp he) _
  have h2 : ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ e ∉ G.edgeFinset),
      G.edgeSet.indicator (edgeImbalance G) e = 0 :=
    Finset.sum_eq_zero fun e he ↦
      Set.indicator_of_notMem (mt mem_edgeFinset.mpr (Finset.mem_filter.mp he).2) _
  rw [h1, h2, add_zero]

/-- Abdo--Dimitrov total irregularity
$\mathrm{irr}_t(G) = \frac{1}{2} \sum_{u, v \in V} |d_G(u) - d_G(v)|$. -/
noncomputable def totalIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (∑ u : V, ∑ v : V,
    Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ))) / 2

theorem totalIrregularity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalIrregularity G =
      (∑ u : V, ∑ v : V,
        Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ))) / 2 :=
  rfl

/-- Total irregularity of a list of natural numbers
$\frac{1}{2} \sum_{a \in l} \sum_{b \in l} |a - b|$. -/
def listTotalIrregularity (l : List ℕ) : ℕ :=
  (l.map fun a : ℕ ↦ (l.map fun b : ℕ ↦ Int.natAbs ((a : ℤ) - (b : ℤ))).sum).sum / 2

theorem listTotalIrregularity_def (l : List ℕ) :
    listTotalIrregularity l =
      (l.map fun a : ℕ ↦ (l.map fun b : ℕ ↦ Int.natAbs ((a : ℤ) - (b : ℤ))).sum).sum / 2 :=
  rfl

/-- The double sum $\sum_{u, v \in V} |d_G(u) - d_G(v)|$ equals twice the sum of `edgeImbalance G`
over all unordered pairs `Sym2 V`. -/
theorem sum_natAbs_degree_sub_eq_two_mul_sum_sym2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ u : V, ∑ v : V,
      Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ))) =
      2 * ∑ e : Sym2 V, edgeImbalance G e := by
  classical
  let pairToSym2 : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hdiag : ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter Sym2.IsDiag, edgeImbalance G e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter] at he
      obtain rfl : u = v := Sym2.mk_isDiag_iff.mp he.2
      simp
  have hsplit : ∑ e : Sym2 V, edgeImbalance G e =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬e.IsDiag), edgeImbalance G e := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Sym2 V)) Sym2.IsDiag,
      hdiag, zero_add]
  rw [hsplit, Finset.mul_sum]
  have hoff : (∑ u : V, ∑ v : V,
      Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ))) =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, edgeImbalance G (pairToSym2 p) := by
    rw [← Finset.sum_product']
    have hprod : (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) =
        (Finset.univ : Finset V).offDiag ∪
          ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
            (fun p ↦ p.1 = p.2) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union,
        Finset.mem_offDiag, Finset.mem_filter, true_and, true_iff]
      exact ne_or_eq u v
    rw [hprod, Finset.sum_union]
    · have hz : ∑ p ∈ ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
          (fun p ↦ p.1 = p.2),
          Int.natAbs (((G.neighborSet p.1).ncard : ℤ) - ((G.neighborSet p.2).ncard : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ ?_
        rw [Finset.mem_filter] at hp
        rw [hp.2, sub_self, Int.natAbs_zero]
      rw [hz, add_zero]
      rfl
    · refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ ?_
      rw [Finset.mem_offDiag] at h1
      rw [Finset.mem_filter] at h2
      exact h1.2.2 h2.2
  rw [hoff]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V).offDiag)
    (t := (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬e.IsDiag))
    (g := pairToSym2)
    (f := fun p ↦ edgeImbalance G (pairToSym2 p))
    (fun ⟨u, v⟩ hp ↦ by
      rw [Finset.mem_offDiag] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun hd ↦ hp.2.2 (Sym2.mk_isDiag_iff.mp hd)⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [Finset.mem_filter] at he
    have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mp he.2
    have hfeq : (Finset.univ : Finset V).offDiag.filter (fun p ↦ pairToSym2 p = s(u, v)) =
        {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [pairToSym2, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
        fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hfeq, Finset.sum_pair (fun h ↦ huv (Prod.mk.inj h).1)]
    dsimp [pairToSym2]
    omega

/-- Twice `totalIrregularity G` equals the full ordered-pair sum without truncation. -/
theorem two_mul_totalIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * totalIrregularity G =
      ∑ u : V, ∑ v : V,
        Int.natAbs (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) := by
  rw [totalIrregularity_def, sum_natAbs_degree_sub_eq_two_mul_sum_sym2,
    Nat.mul_div_cancel_left _ (by omega)]

/-- Under `[DecidableRel G.Adj]`, `2 * totalIrregularity G` is the ordered-pair sum of
`|G.degree u - G.degree v|`. -/
theorem two_mul_totalIrregularity_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * totalIrregularity G =
      ∑ u : V, ∑ v : V, Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) := by
  simp only [two_mul_totalIrregularity, G.ncard_neighborSet]

/-- Sum-over-`Sym2 V` characterization of `totalIrregularity G`. -/
theorem totalIrregularity_eq_sum_sym2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalIrregularity G = ∑ e : Sym2 V, edgeImbalance G e := by
  have h1 := two_mul_totalIrregularity G
  rw [sum_natAbs_degree_sub_eq_two_mul_sum_sym2] at h1
  omega

/-- Real-valued cast formula for total irregularity:
`totalIrregularity G = (1 / 2) * ∑ u, ∑ v, |d_G(u) - d_G(v)|`. -/
theorem cast_totalIrregularity_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (totalIrregularity G : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)| := by
  have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_totalIrregularity_degree G)
  push_cast at h2
  have habs : ∀ u v : V,
      ((Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) : ℕ) : ℝ) =
        |(G.degree u : ℝ) - (G.degree v : ℝ)| := fun u v ↦ by
    set z : ℤ := (G.degree u : ℤ) - (G.degree v : ℤ)
    have hzR : (z : ℝ) = (G.degree u : ℝ) - (G.degree v : ℝ) := by push_cast [z]; rfl
    rw [← hzR]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg (by exact_mod_cast hz)]
      simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hz)
    · rw [abs_of_nonpos (by exact_mod_cast hz)]
      simpa using congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos hz)
  simp only [habs] at h2
  linarith

/-- Total irregularity dominates Albertson irregularity: $\mathrm{irr}(G) \le \mathrm{irr}_t(G)$. -/
theorem irregularity_le_totalIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    irregularity G ≤ totalIrregularity G := by
  classical
  rw [irregularity_eq_sum_edgeFinset, totalIrregularity_eq_sum_sym2]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Graph isomorphisms preserve Albertson irregularity. -/
theorem Iso.irregularity_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    irregularity G = irregularity H := by
  classical
  rw [irregularity_eq_sum_edgeFinset, irregularity_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun x _ ↦ Sym2.map e x)
    (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ Sym2.map.injective e.injective h)
    (fun y hy ↦ ?_)
    (fun x _ ↦ ?_)
  · induction x using Sym2.ind with
    | _ u v => rw [mem_edgeFinset] at hx ⊢; exact e.map_adj_iff.mpr hx
  · induction y using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at hy
      exact ⟨s(e.symm u, e.symm v), mem_edgeFinset.mpr (e.symm.map_adj_iff.mpr hy), by simp⟩
  · induction x using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, edgeImbalance_mk_degree, edgeImbalance_mk, H.ncard_neighborSet,
        H.ncard_neighborSet, e.degree_eq, e.degree_eq]

/-- Graph isomorphisms preserve total irregularity. -/
theorem Iso.totalIrregularity_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    totalIrregularity G = totalIrregularity H := by
  classical
  have hG := two_mul_totalIrregularity_degree G
  have hH := two_mul_totalIrregularity_degree H
  have heq : (∑ u : V, ∑ v : V, Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ))) =
      ∑ u : W, ∑ v : W, Int.natAbs ((H.degree u : ℤ) - (H.degree v : ℤ)) :=
    Fintype.sum_equiv e.toEquiv _ _ fun u ↦
      Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq]
  omega

/-- `totalIrregularity G` equals `listTotalIrregularity (degreeSeq G)`. -/
theorem totalIrregularity_eq_listTotalIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalIrregularity G = listTotalIrregularity (degreeSeq G) := by
  have hm := coe_degreeSeq G
  have h1 : ∀ l : List ℕ,
      (l.map fun a : ℕ ↦ (l.map fun b : ℕ ↦ Int.natAbs ((a : ℤ) - (b : ℤ))).sum).sum =
        ((l : Multiset ℕ).map fun a : ℕ ↦
          ((l : Multiset ℕ).map fun b : ℕ ↦ Int.natAbs ((a : ℤ) - (b : ℤ))).sum).sum :=
    fun _ ↦ rfl
  rw [totalIrregularity_def, listTotalIrregularity_def, h1, hm]
  congr 1
  simp only [Multiset.map_map, Function.comp_def, Finset.sum]

/-- Graphs with identical degree sequences have identical total irregularity. -/
theorem totalIrregularity_eq_of_degreeSeq_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : degreeSeq G = degreeSeq H) :
    totalIrregularity G = totalIrregularity H := by
  rw [totalIrregularity_eq_listTotalIrregularity, totalIrregularity_eq_listTotalIrregularity, h]

/-- Concrete 7-vertex witness that Albertson's irregularity `irregularity` is *not* determined by
the degree sequence: two trees on `Fin 7` share degree sequence `[3, 3, 2, 1, 1, 1, 1]`, yet have
Albertson irregularities `10` and `8`. -/
theorem exists_degreeSeq_eq_and_irregularity_ne :
    ∃ (G H : SimpleGraph (Fin 7)),
      degreeSeq G = degreeSeq H ∧ irregularity G ≠ irregularity H := by
  let G : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ (j = 5 ∨ j = 6))
  let H : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 2 ∨ j = 5)) ∨ (i = 2 ∧ j = 6)
  let dG : Fin 7 → ℕ := fun v ↦ [3, 2, 3, 1, 1, 1, 1].getD v.1 0
  let dH : Fin 7 → ℕ := fun v ↦ [3, 3, 2, 1, 1, 1, 1].getD v.1 0
  have hdegG : ∀ v : Fin 7, G.degree v = dG v := by decide
  have hdegH : ∀ v : Fin 7, H.degree v = dH v := by decide
  refine ⟨G, H, ?_, ?_⟩
  · have hGseq : degreeSeq G = [3, 3, 2, 1, 1, 1, 1] := by
      rw [degreeSeq_eq_iff]
      refine ⟨by decide, ?_⟩
      simp only [G.ncard_neighborSet, hdegG]
      decide
    have hHseq : degreeSeq H = [3, 3, 2, 1, 1, 1, 1] := by
      rw [degreeSeq_eq_iff]
      refine ⟨by decide, ?_⟩
      simp only [H.ncard_neighborSet, hdegH]
      decide
    rw [hGseq, hHseq]
  · rw [irregularity_eq_sum_edgeFinset, irregularity_eq_sum_edgeFinset]
    have hGe : ∀ e : Sym2 (Fin 7), edgeImbalance G e =
        Sym2.lift ⟨fun u v ↦ Int.natAbs ((dG u : ℤ) - (dG v : ℤ)),
          fun u v ↦ by dsimp; rw [← Int.natAbs_neg]; congr 1; ring⟩ e := fun e ↦ by
      induction e using Sym2.ind with
      | _ u v => rw [edgeImbalance_mk_degree, hdegG, hdegG]; rfl
    have hHe : ∀ e : Sym2 (Fin 7), edgeImbalance H e =
        Sym2.lift ⟨fun u v ↦ Int.natAbs ((dH u : ℤ) - (dH v : ℤ)),
          fun u v ↦ by dsimp; rw [← Int.natAbs_neg]; congr 1; ring⟩ e := fun e ↦ by
      induction e using Sym2.ind with
      | _ u v => rw [edgeImbalance_mk_degree, hdegH, hdegH]; rfl
    simp only [hGe, hHe]
    decide

/-- Total irregularity of a nonempty finite graph vanishes if and only if `G` is regular. -/
theorem totalIrregularity_eq_zero_iff {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    totalIrregularity G = 0 ↔ ∃ k : ℕ, G.IsRegularOfDegree k := by
  have h2 := two_mul_totalIrregularity_degree G
  constructor
  · intro h0
    rw [h0, mul_zero, eq_comm, Finset.sum_eq_zero_iff] at h2
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    have hv := h2 v (Finset.mem_univ v)
    rw [Finset.sum_eq_zero_iff] at hv
    have hvv₀ := hv v₀ (Finset.mem_univ v₀)
    omega
  · rintro ⟨k, hk⟩
    have hsum : (∑ u : V, ∑ v : V, Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hk u, hk v, sub_self, Int.natAbs_zero]
    omega

/-- On a connected finite graph, Albertson's irregularity vanishes if and only if `G` is regular. -/
theorem irregularity_eq_zero_iff_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) :
    irregularity G = 0 ↔ ∃ k : ℕ, G.IsRegularOfDegree k := by
  rw [irregularity_eq_sum_edgeFinset, Finset.sum_eq_zero_iff]
  have : Nonempty V := hConn.nonempty
  constructor
  · intro h0
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    obtain ⟨p⟩ := hConn v v₀
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have he := h0 s(a, b) (mem_edgeFinset.mpr hab)
      rw [edgeImbalance_mk_degree] at he
      have hab_eq : G.degree a = G.degree b := by omega
      exact hab_eq.trans ih
  · rintro ⟨k, hk⟩ e _
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeImbalance_mk_degree, hk u, hk v, sub_self, Int.natAbs_zero]

end Irregularity

/-! ### 3. Handshaking Lemma and Branch-Excess Infrastructure -/

section ExcessAndLists

/-- Handshaking identity: for any finite simple graph `G` with `m = #G.edgeFinset` edges,
$\sum_{v \in V} d_G(v) = 2m$. -/
theorem sum_degree_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- Number of pendent vertices $|\{w \in V \mid d_G(w) = 1\}|$ of a simple graph `G`. -/
noncomputable def pendantCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {w : V | (G.neighborSet w).ncard = 1}.ncard

theorem pendantCount_def {V : Type*} (G : SimpleGraph V) :
    pendantCount G = {w : V | (G.neighborSet w).ncard = 1}.ncard :=
  rfl

/-- Under `[DecidableRel G.Adj]`, `pendantCount G` is the cardinality of vertices of degree `1`. -/
theorem pendantCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pendantCount G = (Finset.univ.filter fun w : V ↦ G.degree w = 1).card := by
  classical
  rw [pendantCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [G.ncard_neighborSet]

/-- Number of branch vertices $|\{w \in V \mid d_G(w) \ge 3\}|$ of a simple graph `G`. -/
noncomputable def branchCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {w : V | 3 ≤ (G.neighborSet w).ncard}.ncard

theorem branchCount_def {V : Type*} (G : SimpleGraph V) :
    branchCount G = {w : V | 3 ≤ (G.neighborSet w).ncard}.ncard :=
  rfl

/-- Under `[DecidableRel G.Adj]`, `branchCount G` is the cardinality of vertices of degree `≥ 3`. -/
theorem branchCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    branchCount G = (Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w).card := by
  classical
  rw [branchCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [G.ncard_neighborSet]

/-- Every vertex in a connected graph on at least `2` vertices has degree at least `1`. -/
theorem one_le_ncard_neighborSet_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ (G.neighborSet v).ncard := by
  classical
  rw [G.ncard_neighborSet]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hConn v w
  have hp : ¬p.Nil := Walk.not_nil_of_ne hvw.symm
  exact Finset.card_pos.mpr ⟨p.snd, (mem_neighborFinset G v p.snd).mpr (p.adj_snd hp)⟩

/-- Fundamental branch-excess identity: on any finite simple graph `G` in which every vertex has
degree at least `1`,
$\sum_{v \in V} d_G(v) + h = 2 |V| + \sum_{d_G(v) \ge 3} (d_G(v) - 2)$. -/
theorem sum_ncard_neighborSet_add_pendantCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard) :
    (∑ v : V, (G.neighborSet v).ncard) + pendantCount G =
      2 * Fintype.card V +
        ∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0 := by
  classical
  have hp : pendantCount G = ∑ v : V, if (G.neighborSet v).ncard = 1 then 1 else 0 := by
    rw [pendantCount_eq_card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.ncard_neighborSet]
  rw [hp, ← Finset.sum_add_distrib]
  have h2 : 2 * Fintype.card V = ∑ _ : V, 2 := by simp [mul_comm]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv := hpos v
  split_ifs <;> omega

private lemma list_sum_map_add {α : Type*} (l : List α) (g₁ g₂ : α → ℕ) :
    (l.map fun x ↦ g₁ x + g₂ x).sum = (l.map g₁).sum + (l.map g₂).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- General formula for `listTotalIrregularity (heads ++ List.replicate k 2 ++ List.replicate h 1)`
when every element of `heads` is at least `2`:
$\mathrm{irr}_t = \mathrm{irr}_t(\mathrm{heads}) + k \sum_{a \in \mathrm{heads}} (a - 2)
  + h \sum_{a \in \mathrm{heads}} (a - 1) + k h$. -/
theorem listTotalIrregularity_append_replicate (heads : List ℕ) (k h : ℕ)
    (hge : ∀ a ∈ heads, 2 ≤ a) :
    listTotalIrregularity (heads ++ List.replicate k 2 ++ List.replicate h 1) =
      listTotalIrregularity heads +
        k * (heads.map fun a ↦ a - 2).sum +
        h * (heads.map fun a ↦ a - 1).sum +
        k * h := by
  let f : ℕ → ℕ → ℕ := fun x b ↦ Int.natAbs ((x : ℤ) - (b : ℤ))
  have hinner : ∀ x : ℕ,
      ((heads ++ List.replicate k 2 ++ List.replicate h 1).map (f x)).sum =
        (heads.map (f x)).sum + k * f x 2 + h * f x 1 := fun x ↦ by
    simp [add_assoc]
  have houter :
      ((heads ++ List.replicate k 2 ++ List.replicate h 1).map fun a : ℕ ↦
        ((heads ++ List.replicate k 2 ++ List.replicate h 1).map (f a)).sum).sum =
      (heads.map fun a : ℕ ↦ (heads.map (f a)).sum).sum +
        2 * (k * (heads.map fun a ↦ a - 2).sum +
          h * (heads.map fun a ↦ a - 1).sum + k * h) := by
    have hmapL :
        (heads ++ List.replicate k 2 ++ List.replicate h 1).map (fun a : ℕ ↦
          ((heads ++ List.replicate k 2 ++ List.replicate h 1).map (f a)).sum) =
        (heads ++ List.replicate k 2 ++ List.replicate h 1).map (fun a : ℕ ↦
          (heads.map (f a)).sum + k * f a 2 + h * f a 1) :=
      List.map_congr_left fun a _ ↦ hinner a
    rw [hmapL]
    simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    have h2 : (heads.map (f 2)).sum = (heads.map fun a ↦ a - 2).sum := by
      congr 1; refine List.map_congr_left fun a ha ↦ ?_; have := hge a ha; dsimp [f]; omega
    have h1 : (heads.map (f 1)).sum = (heads.map fun a ↦ a - 1).sum := by
      congr 1; refine List.map_congr_left fun a ha ↦ ?_; have := hge a ha; dsimp [f]; omega
    have hsum_heads :
        (heads.map fun a : ℕ ↦ (heads.map (f a)).sum + k * f a 2 + h * f a 1).sum =
        (heads.map fun a : ℕ ↦ (heads.map (f a)).sum).sum +
          k * (heads.map fun a ↦ a - 2).sum + h * (heads.map fun a ↦ a - 1).sum := by
      have hs1 := list_sum_map_add heads (fun a ↦ (heads.map (f a)).sum + k * f a 2)
        (fun a ↦ h * f a 1)
      have hs2 := list_sum_map_add heads (fun a ↦ (heads.map (f a)).sum) (fun a ↦ k * f a 2)
      have hm2 : (heads.map fun a : ℕ ↦ k * f a 2) =
          heads.map (fun a : ℕ ↦ k * (a - 2)) :=
        List.map_congr_left fun a ha ↦ by have := hge a ha; dsimp [f]; congr 1; omega
      have hm1 : (heads.map fun a : ℕ ↦ h * f a 1) =
          heads.map (fun a : ℕ ↦ h * (a - 1)) :=
        List.map_congr_left fun a ha ↦ by have := hge a ha; dsimp [f]; congr 1; omega
      have hmul : ∀ (c : ℕ) (g : ℕ → ℕ) (xs : List ℕ),
          (xs.map fun a ↦ c * g a).sum = c * (xs.map g).sum := fun c g xs ↦ by
        induction xs with
        | nil => simp
        | cons x tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hs1, hs2, hm2, hm1, hmul, hmul]
    have hf22 : f 2 2 = 0 := rfl
    have hf21 : f 2 1 = 1 := rfl
    have hf12 : f 1 2 = 1 := rfl
    have hf11 : f 1 1 = 0 := rfl
    rw [hsum_heads, h2, h1, hf22, hf21, hf12, hf11]
    ring
  have heven : Even (heads.map fun a : ℕ ↦ (heads.map (f a)).sum).sum := by
    clear houter hinner hge
    induction heads with
    | nil => exact ⟨0, rfl⟩
    | cons x xs ih =>
      obtain ⟨m, hm⟩ := ih
      have hself : f x x = 0 := by simp [f]
      simp only [List.map_cons, List.sum_cons, hself, zero_add]
      rw [list_sum_map_add xs (fun a ↦ f a x) (fun a ↦ (xs.map (f a)).sum)]
      have hsym : (xs.map fun a : ℕ ↦ f a x) = xs.map (f x) :=
        List.map_congr_left fun a _ ↦ by dsimp [f]; omega
      rw [hsym, hm]
      exact ⟨(xs.map (f x)).sum + m, by ring⟩
  obtain ⟨m, hm⟩ := heven
  rw [listTotalIrregularity_def, listTotalIrregularity_def]
  change ((heads ++ List.replicate k 2 ++ List.replicate h 1).map fun a : ℕ ↦
      ((heads ++ List.replicate k 2 ++ List.replicate h 1).map (f a)).sum).sum / 2 =
    (heads.map fun a : ℕ ↦ (heads.map (f a)).sum).sum / 2 +
      k * (heads.map fun a ↦ a - 2).sum + h * (heads.map fun a ↦ a - 1).sum + k * h
  rw [houter, hm]
  omega

/-- Sortedness criterion for `heads ++ List.replicate k 2 ++ List.replicate h 1`. -/
theorem pairwise_ge_append_replicate (heads : List ℕ) (k h : ℕ)
    (hpw : heads.Pairwise (· ≥ ·)) (hge : ∀ a ∈ heads, 2 ≤ a) :
    (heads ++ List.replicate k 2 ++ List.replicate h 1).Pairwise (· ≥ ·) := by
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hpw, ?_, fun a ha b hb ↦ ?_⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl 2)),
      List.pairwise_replicate.mpr (Or.inr (le_refl 1)), fun a ha b hb ↦ ?_⟩
    rw [List.mem_replicate.mp ha |>.2, List.mem_replicate.mp hb |>.2]; omega
  · have ha2 : 2 ≤ a := hge a ha
    rcases List.mem_append.mp hb with hb | hb
    · rw [List.mem_replicate.mp hb |>.2]; exact ha2
    · rw [List.mem_replicate.mp hb |>.2]; omega

private lemma finset_val_union_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) : (A ∪ B).val = A.val + B.val := by
  ext x
  rw [Multiset.count_add, Multiset.count_eq_of_nodup (A ∪ B).nodup,
    Multiset.count_eq_of_nodup A.nodup, Multiset.count_eq_of_nodup B.nodup]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · exact absurd hxB (Finset.disjoint_left.mp h hxA)
  · simp [hxA, hxB]
  · simp [hxA, hxB]
  · simp [hxA, hxB]

private lemma multiset_map_const {α : Type*} (m : Multiset α) (c : ℕ) :
    m.map (fun _ ↦ c) = Multiset.replicate m.card c :=
  Multiset.induction_on m rfl fun _ _ ih ↦ by simp [ih]

/-- Helper building `degreeSeq G = heads ++ List.replicate k 2 ++ List.replicate h 1` directly from
the multiset of high-degree (`≥ 3`) vertices and the count of degree-`1` vertices when all vertices
have degree `≥ 1`. -/
theorem degreeSeq_eq_append_replicate_of_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (heads : List ℕ) (h : ℕ)
    (hpos : ∀ v : V, 1 ≤ G.degree v)
    (hpw : heads.Pairwise (· ≥ ·))
    (hge3 : ∀ a ∈ heads, 3 ≤ a)
    (hhigh : (heads : Multiset ℕ) =
      (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).val.map fun v ↦ G.degree v)
    (hpend : (Finset.univ.filter fun v : V ↦ G.degree v = 1).card = h) :
    degreeSeq G =
      heads ++ List.replicate (Fintype.card V - heads.length - h) 2 ++ List.replicate h 1 := by
  classical
  rw [degreeSeq_eq_iff]
  refine ⟨pairwise_ge_append_replicate heads _ h hpw (fun a ha ↦ by have := hge3 a ha; omega), ?_⟩
  simp only [G.ncard_neighborSet]
  set S3 := Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v
  set S2 := Finset.univ.filter fun v : V ↦ G.degree v = 2
  set S1 := Finset.univ.filter fun v : V ↦ G.degree v = 1
  have hpart12 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun v hv3 hv2 ↦ by
    have := (Finset.mem_filter.mp hv3).2; have := (Finset.mem_filter.mp hv2).2; omega
  have hpart13 : Disjoint (S3 ∪ S2) S1 := Finset.disjoint_left.mpr fun v hv hv1 ↦ by
    have := (Finset.mem_filter.mp hv1).2
    rcases Finset.mem_union.mp hv with hv3 | hv2
    · have := (Finset.mem_filter.mp hv3).2; omega
    · have := (Finset.mem_filter.mp hv2).2; omega
  have huniv : S3 ∪ S2 ∪ S1 = Finset.univ := by
    ext v
    simp only [S3, S2, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hpos v; omega
  have hcard : S3.card + S2.card + S1.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hpart12, ← Finset.card_union_of_disjoint hpart13,
      huniv, Finset.card_univ]
  have hlen : heads.length = S3.card := by
    have hc := congrArg Multiset.card hhigh
    rw [Multiset.coe_card, Multiset.card_map, ← Finset.card_def] at hc
    exact hc
  have hS2 : S2.card = Fintype.card V - heads.length - h := by omega
  have hval : (Finset.univ : Finset V).val = S3.val + S2.val + S1.val := by
    rw [← huniv, finset_val_union_of_disjoint hpart13, finset_val_union_of_disjoint hpart12]
  rw [hval, Multiset.map_add, Multiset.map_add, ← hhigh]
  have hmap2 : S2.val.map (fun v ↦ G.degree v) = Multiset.replicate S2.card 2 := by
    rw [Multiset.map_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, multiset_map_const,
      Finset.card_def]
  have hmap1 : S1.val.map (fun v ↦ G.degree v) = Multiset.replicate S1.card 1 := by
    rw [Multiset.map_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, multiset_map_const,
      Finset.card_def]
  rw [hmap2, hmap1, hS2, hpend, ← Multiset.coe_replicate, ← Multiset.coe_replicate,
    ← Multiset.coe_add, ← Multiset.coe_add]

end ExcessAndLists

/-! ### 4. Classification of Small Branch Excess $E \in \{0, 1, 2, 3\}$ -/

section SmallExcess

private lemma finset_excess_eq_zero {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ x ∈ s, 3 ≤ f x) (hsum : ∑ x ∈ s, (f x - 2) = 0) : s = ∅ := by
  rw [Finset.sum_eq_zero_iff] at hsum
  ext x; simp only [Finset.notMem_empty, iff_false]
  intro hx; have := hf x hx; have := hsum x hx; omega

private lemma finset_excess_eq_one {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ x ∈ s, 3 ≤ f x) (hsum : ∑ x ∈ s, (f x - 2) = 1) :
    ∃ a, s = {a} ∧ f a = 3 := by
  classical
  have hne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; omega
  obtain ⟨a, ha⟩ := hne
  have her : ∑ x ∈ s.erase a, (f x - 2) + (f a - 2) = 1 := by
    rw [Finset.sum_erase_add _ _ ha, hsum]
  have ha3 := hf a ha
  have hfa : f a = 3 := by omega
  rw [hfa] at her
  have her0 : ∑ x ∈ s.erase a, (f x - 2) = 0 := by omega
  have he : s.erase a = ∅ := finset_excess_eq_zero
    (fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)) her0
  refine ⟨a, ?_, hfa⟩
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · simp only [Finset.mem_singleton, hxa, iff_false]; intro hxs
    have : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hxs⟩
    rw [he] at this; exact Finset.notMem_empty x this

private lemma finset_excess_eq_two {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    (hf : ∀ x ∈ s, 3 ≤ f x) (hsum : ∑ x ∈ s, (f x - 2) = 2) :
    (∃ a, s = {a} ∧ f a = 4) ∨ (∃ a b, a ≠ b ∧ s = {a, b} ∧ f a = 3 ∧ f b = 3) := by
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    omega
  obtain ⟨a, ha⟩ := hne
  have her : ∑ x ∈ s.erase a, (f x - 2) + (f a - 2) = 2 := by
    rw [Finset.sum_erase_add _ _ ha, hsum]
  have ha3 := hf a ha
  rcases (by omega : f a = 4 ∨ f a = 3) with hfa4 | hfa3
  · left
    rw [hfa4] at her
    have her0 : ∑ x ∈ s.erase a, (f x - 2) = 0 := by omega
    have he : s.erase a = ∅ := finset_excess_eq_zero
      (fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)) her0
    refine ⟨a, ?_, hfa4⟩
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp only [Finset.mem_singleton, hxa, iff_false]
      intro hxs
      have : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hxs⟩
      rw [he] at this
      exact Finset.notMem_empty x this
  · right
    rw [hfa3] at her
    have her1 : ∑ x ∈ s.erase a, (f x - 2) = 1 := by omega
    obtain ⟨b, hb_eq, hfb⟩ := finset_excess_eq_one
      (fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)) her1
    have hba : b ≠ a := (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
    refine ⟨a, b, hba.symm, ?_, hfa3, hfb⟩
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · have : x ∈ s ↔ x ∈ s.erase a := ⟨fun h ↦ Finset.mem_erase.mpr ⟨hxa, h⟩,
        Finset.mem_of_mem_erase⟩
      rw [this, hb_eq]
      simp [hxa]

private lemma finset_excess_eq_three {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    (hf : ∀ x ∈ s, 3 ≤ f x) (hsum : ∑ x ∈ s, (f x - 2) = 3) :
    (∃ a, s = {a} ∧ f a = 5) ∨
      (∃ a b, a ≠ b ∧ s = {a, b} ∧ f a = 4 ∧ f b = 3) ∨
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} ∧ f a = 3 ∧ f b = 3 ∧ f c = 3) := by
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    omega
  obtain ⟨a, ha⟩ := hne
  have her : ∑ x ∈ s.erase a, (f x - 2) + (f a - 2) = 3 := by
    rw [Finset.sum_erase_add _ _ ha, hsum]
  have ha3 := hf a ha
  rcases (by omega : f a = 5 ∨ f a = 4 ∨ f a = 3) with hfa5 | hfa4 | hfa3
  · left
    rw [hfa5] at her
    have her0 : ∑ x ∈ s.erase a, (f x - 2) = 0 := by omega
    have he : s.erase a = ∅ := finset_excess_eq_zero
      (fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)) her0
    refine ⟨a, ?_, hfa5⟩
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp only [Finset.mem_singleton, hxa, iff_false]
      intro hxs
      have : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hxs⟩
      rw [he] at this
      exact Finset.notMem_empty x this
  · right; left
    rw [hfa4] at her
    have her1 : ∑ x ∈ s.erase a, (f x - 2) = 1 := by omega
    obtain ⟨b, hb_eq, hfb⟩ := finset_excess_eq_one
      (fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)) her1
    have hba : b ≠ a := (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
    refine ⟨a, b, hba.symm, ?_, hfa4, hfb⟩
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · have : x ∈ s ↔ x ∈ s.erase a := ⟨fun h ↦ Finset.mem_erase.mpr ⟨hxa, h⟩,
        Finset.mem_of_mem_erase⟩
      rw [this, hb_eq]
      simp [hxa]
  · rw [hfa3] at her
    have her2 : ∑ x ∈ s.erase a, (f x - 2) = 2 := by omega
    obtain ⟨b, hb_eq, hfb⟩ | ⟨b, c, hbc, hbc_eq, hfb, hfc⟩ := finset_excess_eq_two
      (fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)) her2
    · right; left
      have hba : b ≠ a := (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
      refine ⟨b, a, hba, ?_, hfb, hfa3⟩
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · have : x ∈ s ↔ x ∈ s.erase a := ⟨fun h ↦ Finset.mem_erase.mpr ⟨hxa, h⟩,
          Finset.mem_of_mem_erase⟩
        rw [this, hb_eq]
        simp [hxa, or_comm]
    · right; right
      have hba : b ≠ a := (Finset.mem_erase.mp (hbc_eq ▸ Finset.mem_insert_self b _)).1
      have hca : c ≠ a := (Finset.mem_erase.mp
        (hbc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).1
      refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_, hfa3, hfb, hfc⟩
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · have : x ∈ s ↔ x ∈ s.erase a := ⟨fun h ↦ Finset.mem_erase.mpr ⟨hxa, h⟩,
          Finset.mem_of_mem_erase⟩
        rw [this, hbc_eq]
        simp [hxa]

/-- Classification of `degreeSeq G` when branch excess equals `0`. -/
theorem degreeSeq_of_excess_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard)
    (hex : (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 0) :
    degreeSeq G =
      List.replicate (Fintype.card V - pendantCount G) 2 ++ List.replicate (pendantCount G) 1 := by
  classical
  simp only [G.ncard_neighborSet] at hpos hex
  rw [← Finset.sum_filter] at hex
  have hemp := finset_excess_eq_zero (fun v hv ↦ (Finset.mem_filter.mp hv).2) hex
  simpa using degreeSeq_eq_append_replicate_of_filter G [] (pendantCount G) hpos
    List.Pairwise.nil (fun _ h ↦ False.elim (List.not_mem_nil h))
    (by simp [hemp]) (pendantCount_eq_card_filter G).symm

/-- Classification of `degreeSeq G` when branch excess equals `1`. -/
theorem degreeSeq_of_excess_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard)
    (hex : (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 1) :
    degreeSeq G =
      3 :: List.replicate (Fintype.card V - 1 - pendantCount G) 2 ++
        List.replicate (pendantCount G) 1 := by
  classical
  simp only [G.ncard_neighborSet] at hpos hex
  rw [← Finset.sum_filter] at hex
  obtain ⟨a, ha_eq, hfa⟩ := finset_excess_eq_one (fun v hv ↦ (Finset.mem_filter.mp hv).2) hex
  simpa using degreeSeq_eq_append_replicate_of_filter G [3] (pendantCount G) hpos
    (by simp) (by simp) (by simp [ha_eq, hfa]) (pendantCount_eq_card_filter G).symm

/-- Classification of `degreeSeq G` when branch excess equals `2`: either `[4, 2, ..., 2, 1, ...]`
or `[3, 3, 2, ..., 2, 1, ...]`. -/
theorem degreeSeq_of_excess_eq_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard)
    (hex : (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 2) :
    degreeSeq G =
        4 :: List.replicate (Fintype.card V - 1 - pendantCount G) 2 ++
          List.replicate (pendantCount G) 1 ∨
      degreeSeq G =
        3 :: 3 :: List.replicate (Fintype.card V - 2 - pendantCount G) 2 ++
          List.replicate (pendantCount G) 1 := by
  classical
  simp only [G.ncard_neighborSet] at hpos hex
  rw [← Finset.sum_filter] at hex
  rcases finset_excess_eq_two (fun v hv ↦ (Finset.mem_filter.mp hv).2) hex with
    ⟨a, ha_eq, hfa⟩ | ⟨a, b, hab, hab_eq, hfa, hfb⟩
  · left
    simpa using degreeSeq_eq_append_replicate_of_filter G [4] (pendantCount G) hpos
      (by simp) (by simp) (by simp [ha_eq, hfa]) (pendantCount_eq_card_filter G).symm
  · right
    have hm : ([3, 3] : Multiset ℕ) =
        (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).val.map fun v ↦ G.degree v := by
      rw [hab_eq, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hab),
        Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, hfa, hfb]
      rfl
    simpa using degreeSeq_eq_append_replicate_of_filter G [3, 3] (pendantCount G) hpos
      (by simp) (by simp) hm (pendantCount_eq_card_filter G).symm

/-- Classification of `degreeSeq G` when branch excess equals `3`: `[5, 2, ...]`, `[4, 3, 2, ...]`,
or `[3, 3, 3, 2, ...]`. -/
theorem degreeSeq_of_excess_eq_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard)
    (hex : (∑ v : V, if 3 ≤ (G.neighborSet v).ncard then (G.neighborSet v).ncard - 2 else 0) = 3) :
    degreeSeq G =
        5 :: List.replicate (Fintype.card V - 1 - pendantCount G) 2 ++
          List.replicate (pendantCount G) 1 ∨
      degreeSeq G =
        4 :: 3 :: List.replicate (Fintype.card V - 2 - pendantCount G) 2 ++
          List.replicate (pendantCount G) 1 ∨
      degreeSeq G =
        3 :: 3 :: 3 :: List.replicate (Fintype.card V - 3 - pendantCount G) 2 ++
          List.replicate (pendantCount G) 1 := by
  classical
  simp only [G.ncard_neighborSet] at hpos hex
  rw [← Finset.sum_filter] at hex
  rcases finset_excess_eq_three (fun v hv ↦ (Finset.mem_filter.mp hv).2) hex with
    ⟨a, ha_eq, hfa⟩ | ⟨a, b, hab, hab_eq, hfa, hfb⟩ |
      ⟨a, b, c, hab, hac, hbc, habc_eq, hfa, hfb, hfc⟩
  · left
    simpa using degreeSeq_eq_append_replicate_of_filter G [5] (pendantCount G) hpos
      (by simp) (by simp) (by simp [ha_eq, hfa]) (pendantCount_eq_card_filter G).symm
  · right; left
    have hm : ([4, 3] : Multiset ℕ) =
        (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).val.map fun v ↦ G.degree v := by
      rw [hab_eq, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hab),
        Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, hfa, hfb]
      rfl
    simpa using degreeSeq_eq_append_replicate_of_filter G [4, 3] (pendantCount G) hpos
      (by simp) (by simp) hm (pendantCount_eq_card_filter G).symm
  · right; right
    have hanot : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    have hbnot : b ∉ ({c} : Finset V) := by simp [hbc]
    have hm : ([3, 3, 3] : Multiset ℕ) =
        (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).val.map fun v ↦ G.degree v := by
      rw [habc_eq, Finset.insert_val_of_notMem hanot, Finset.insert_val_of_notMem hbnot,
        Finset.singleton_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
        hfa, hfb, hfc]
      rfl
    simpa using degreeSeq_eq_append_replicate_of_filter G [3, 3, 3] (pendantCount G) hpos
      (by simp) (by simp) hm (pendantCount_eq_card_filter G).symm

end SmallExcess

end Papers.arxiv_1404_0931
