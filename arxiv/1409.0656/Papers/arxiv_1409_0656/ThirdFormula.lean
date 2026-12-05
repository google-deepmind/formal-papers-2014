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

public import Papers.arxiv_1409_0656.BettinaTheory

/-!
# Third Formula for the Number of Edges of Finite Order-1 Jaco Graphs

This module formalizes the third edge-count formula for finite order-1 Jaco graphs $J_n(1)$ from
Section 2 of Kok and Mukungunugwa (`arXiv:1409.0656v1`). Whenever $n$ admits the representation
$n = m + d^+(v_m)$ (where necessarily $m = d^+(v_n)$ is the maximum degree $\Delta(J_n(1))$),
reconstructing $J_n(1)$ from $J_m(1)$, the bridging arcs out of $\{v_{m - j_{\max}}, \dots, v_m\}$,
and the Hope graph $\mathbb{H}_n(1)$ yields the closed degree-sum formula for $\varepsilon(J_n(1))$.
When $n - 1$ does not admit such a representation, $n$ always does with $d^+(v_n) = d^+(v_{n - 1})$
and $\varepsilon(J_{n - 1}(1)) = \varepsilon(J_n(1)) - d^+(v_{d^+(v_{n - 1})})$, giving complete
coverage for every $n \in \mathbb{N}^+$.

## Main declarations (in `namespace Papers.arxiv_1409_0656`)

- `jacoBridgeMaxOffset`, `jacoBridgeMaxOffset_def`,
  `jacoBridgeMaxOffset_lt`, `add_one_le_jacoInfOutDegree_sub_jacoBridgeMaxOffset`,
  `isGreatest_jacoBridgeMaxOffset`, `le_jacoBridgeMaxOffset_iff`,
  `jacoBridgeMaxOffset_eq_sub_fibPredShift`: the greatest offset $j_{\max} < m$ satisfying
  $d^+(v_{m - j_{\max}}) - j_{\max} \ge 1$, its contiguous-prefix equivalence, and its closed
  Zeckendorf identity $j_{\max} = m - \mathrm{fibPredShift}(m + 1)$.
- `jacoBridgeArcSum`, `jacoBridgeArcSum_def`,
  `jacoBridgeArcSum_eq_sum_Iic_fibPredShift`,
  `add_one_le_jacoInfOutDegree_of_le_jacoBridgeMaxOffset`: the guarded bridging-arc sum
  $\sum_{i=0}^{j_{\max}} (d^+(v_{m - i}) - i)$ with strictly positive summands.
- `add_jacoInfOutDegree_injective`, `eq_jacoInfOutDegree_of_eq_add`,
  `maxDegree_jacoGraph_of_eq_add`, `ncard_jacoHopeVertices_of_eq_add`,
  `degree_jacoGraph_of_eq_add_of_le`,
  `sub_coe_jacoVertex_le_jacoBridgeMaxOffset_of_adj`,
  `ncard_crossingArcs_jacoGraph_eq_jacoBridgeArcSum`,
  `arcCount_jacoGraph_eq_add_bridge_add_hope`: uniqueness of $m$, Jaconian maximum-degree
  identification $\Delta(J_n(1)) = m$, Hope-graph order $\nu(\mathbb{H}_n(1)) = d^+(v_m)$, crossing
  arc enumeration, and the three-step reconstruction identity
  $\varepsilon(J_n(1)) = \varepsilon(J_m(1)) + \mathrm{jacoBridgeArcSum}(m) +
  \varepsilon(\mathbb{H}_n(1))$.
- `two_mul_arcCount_jacoGraph_of_eq_add`, `two_dvd_thirdFormulaSum_of_eq_add`,
  `arcCount_jacoGraph_of_eq_add`, `ratCast_arcCount_jacoGraph_of_eq_add`,
  `two_dvd_thirdFormulaSum`, `arcCount_jacoGraph_of_eq_outDegree_add`,
  `ratCast_arcCount_jacoGraph_of_eq_outDegree_add`: the handshaking identity and exact
  $\mathbb{N}$ and $\mathbb{Q}$ formulations of the third formula.
- `jacoInfOutDegree_thirtyOne`, `jacoInfOutDegree_nineteen`,
  `thirtyOne_eq_outDegree_add`, `jacoBridgeMaxOffset_nineteen`,
  `jacoBridgeArcSum_nineteen`, `arcCount_jacoGraph_thirtyOne`: concrete witness
  evaluating $\varepsilon(J_{31}(1)) = 186$.
- `exists_eq_add_jacoInfOutDegree_iff`,
  `eq_outDegree_add_iff_two_notMem_zeckendorf`,
  `not_forall_exists_eq_add_jacoInfOutDegree`,
  `outDegree_and_arcCount_pred_of_ne_outDegree_add`,
  `outDegree_and_arcCount_pred_of_forall_ne_add`, `thirdFormula_dichotomy`:
  non-surjectivity of $m \mapsto m + d^+(v_m)$, predecessor fallback when $n - 1$ is not of the
  form $m + d^+(v_m)$, concrete witness $\varepsilon(J_{17}(1)) = 63 - 7 = 56$
  (`seventeen_ne_outDegree_add`, `eighteen_eq_outDegree_add`,
  `arcCount_jacoGraph_eighteen`, `arcCount_jacoGraph_seventeen`), and complete
  dichotomy across all $n \in \mathbb{N}^+$.

## Source correspondence

- `main.tex` (`arXiv:1409.0656v1`):
  - Section 2.1, Third formula headline (`main.tex` line 149): `thirdFormula_dichotomy`.
  - Proposition 2.2 and proof (`main.tex` lines 150–161): `jacoBridgeMaxOffset`,
    `jacoBridgeMaxOffset_def`, `jacoBridgeMaxOffset_lt`,
    `add_one_le_jacoInfOutDegree_sub_jacoBridgeMaxOffset`,
    `isGreatest_jacoBridgeMaxOffset`, `le_jacoBridgeMaxOffset_iff`,
    `jacoBridgeMaxOffset_eq_sub_fibPredShift`, `jacoBridgeArcSum`,
    `jacoBridgeArcSum_def`, `jacoBridgeArcSum_eq_sum_Iic_fibPredShift`,
    `add_one_le_jacoInfOutDegree_of_le_jacoBridgeMaxOffset`,
    `eq_jacoInfOutDegree_of_eq_add`, `maxDegree_jacoGraph_of_eq_add`,
    `ncard_jacoHopeVertices_of_eq_add`, `degree_jacoGraph_of_eq_add_of_le`,
    `sub_coe_jacoVertex_le_jacoBridgeMaxOffset_of_adj`,
    `ncard_crossingArcs_jacoGraph_eq_jacoBridgeArcSum`,
    `arcCount_jacoGraph_eq_add_bridge_add_hope`,
    `two_mul_arcCount_jacoGraph_of_eq_add`, `two_dvd_thirdFormulaSum_of_eq_add`,
    `arcCount_jacoGraph_of_eq_add`, `ratCast_arcCount_jacoGraph_of_eq_add`,
    `two_dvd_thirdFormulaSum`, `arcCount_jacoGraph_of_eq_outDegree_add`,
    `ratCast_arcCount_jacoGraph_of_eq_outDegree_add`.
  - Example 2 (`main.tex` lines 162–163): `jacoInfOutDegree_thirtyOne`,
    `jacoInfOutDegree_nineteen`, `thirtyOne_eq_outDegree_add`,
    `jacoBridgeMaxOffset_nineteen`, `jacoBridgeArcSum_nineteen`,
    `arcCount_jacoGraph_thirtyOne`.
  - Non-surjectivity remark (`main.tex` line 164): `add_jacoInfOutDegree_injective`,
    `exists_eq_add_jacoInfOutDegree_iff`,
    `eq_outDegree_add_iff_two_notMem_zeckendorf`,
    `not_forall_exists_eq_add_jacoInfOutDegree`.
  - Proposition 2.3 (`main.tex` lines 165–170):
    `outDegree_and_arcCount_pred_of_ne_outDegree_add`,
    `outDegree_and_arcCount_pred_of_forall_ne_add`.
  - Example 3 (`main.tex` line 171): `jacoInfOutDegree_seventeen`,
    `jacoInfOutDegree_eleven`, `jacoInfOutDegree_eighteen`,
    `seventeen_ne_outDegree_add`, `eighteen_eq_outDegree_add`,
    `arcCount_jacoGraph_eighteen`, `arcCount_jacoGraph_seventeen`.
-/

public section

namespace Papers.arxiv_1409_0656

open Digraph Finset Function

/-! ### Bridging-arc maximum offset $j_{\max}$ and guarded bridging-arc sum -/

/-- For a positive vertex index `m : ℕ+`, the greatest offset `j < (m : ℕ)` such that vertex
`m - j` of `infiniteJacoGraph` satisfies `j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, _⟩`, i.e., sends
at least one directed arc past `m`. -/
@[expose] noncomputable def jacoBridgeMaxOffset (m : ℕ+) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun j ↦ ∃ hj : j < (m : ℕ), j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, Nat.sub_pos_of_lt hj⟩)
    ((m : ℕ) - 1)

/-- Definitional characterization of `jacoBridgeMaxOffset` via `Nat.findGreatest`. -/
lemma jacoBridgeMaxOffset_def (m : ℕ+)
    [DecidablePred fun j ↦
      ∃ hj : j < (m : ℕ), j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, Nat.sub_pos_of_lt hj⟩] :
    jacoBridgeMaxOffset m =
      Nat.findGreatest
        (fun j ↦ ∃ hj : j < (m : ℕ),
          j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, Nat.sub_pos_of_lt hj⟩)
        ((m : ℕ) - 1) := by
  unfold jacoBridgeMaxOffset
  congr

/-- The bridging-arc maximum offset `jacoBridgeMaxOffset m` is strictly less than `(m : ℕ)`. -/
theorem jacoBridgeMaxOffset_lt (m : ℕ+) : jacoBridgeMaxOffset m < (m : ℕ) := by
  classical
  rw [jacoBridgeMaxOffset_def]
  exact lt_of_le_of_lt (Nat.findGreatest_le ((m : ℕ) - 1)) (Nat.sub_lt m.pos Nat.one_pos)

/-- At offset `j = jacoBridgeMaxOffset m`, the vertex `m - jacoBridgeMaxOffset m` satisfies
`jacoBridgeMaxOffset m + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - jacoBridgeMaxOffset m, _⟩`. -/
theorem add_one_le_jacoInfOutDegree_sub_jacoBridgeMaxOffset (m : ℕ+) :
    jacoBridgeMaxOffset m + 1 ≤
      jacoInfOutDegree
        ⟨(m : ℕ) - jacoBridgeMaxOffset m, Nat.sub_pos_of_lt (jacoBridgeMaxOffset_lt m)⟩ := by
  classical
  have hzero :
      ∃ hj : 0 < (m : ℕ), 0 + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - 0, Nat.sub_pos_of_lt hj⟩ := by
    refine ⟨m.pos, ?_⟩
    have hm : (⟨(m : ℕ) - 0, Nat.sub_pos_of_lt m.pos⟩ : ℕ+) = m := PNat.eq (Nat.sub_zero _)
    rw [hm]
    exact jacoInfOutDegree_pos m
  have hspec :=
    Nat.findGreatest_spec
      (P := fun j ↦
        ∃ hj : j < (m : ℕ), j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, Nat.sub_pos_of_lt hj⟩)
      (Nat.zero_le ((m : ℕ) - 1)) hzero
  rw [← jacoBridgeMaxOffset_def] at hspec
  rcases hspec with ⟨_, hle⟩
  exact hle

/-- `jacoBridgeMaxOffset m` is the greatest natural number `j` satisfying `j < (m : ℕ)` and
`j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, _⟩`. -/
theorem isGreatest_jacoBridgeMaxOffset (m : ℕ+) :
    IsGreatest
      {j : ℕ | ∃ hj : j < (m : ℕ), j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, Nat.sub_pos_of_lt hj⟩}
      (jacoBridgeMaxOffset m) := by
  classical
  refine ⟨⟨jacoBridgeMaxOffset_lt m, add_one_le_jacoInfOutDegree_sub_jacoBridgeMaxOffset m⟩, ?_⟩
  intro j hj
  rcases hj with ⟨hjlt, hjle⟩
  rw [jacoBridgeMaxOffset_def]
  exact Nat.le_findGreatest (Nat.le_sub_one_of_lt hjlt) ⟨hjlt, hjle⟩

private lemma bridgeCond_iff_le_sub_fibPredShift {m : ℕ+} {i : ℕ} :
    (∃ hi : i < (m : ℕ), i + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩) ↔
      i ≤ (m : ℕ) - fibPredShift ((m : ℕ) + 1) := by
  have hm_pos : 0 < (m : ℕ) := m.pos
  have hpred_pos : 0 < fibPredShift ((m : ℕ) + 1) :=
    fibPredShift_pos (Nat.succ_pos (m : ℕ))
  have hpred_le : fibPredShift ((m : ℕ) + 1) ≤ (m : ℕ) := by
    have hlt : fibPredShift ((m : ℕ) + 1) < (m : ℕ) + 1 :=
      fibPredShift_lt_self (by omega)
    omega
  constructor
  · rintro ⟨hi, hle⟩
    have hsucc : (m : ℕ) + 1 ≤ Nat.fibSuccShift ((m : ℕ) - i) := by
      have h := add_jacoInfOutDegree_eq_fibSuccShift ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩
      change ((m : ℕ) - i) + jacoInfOutDegree ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩ =
        Nat.fibSuccShift ((m : ℕ) - i) at h
      omega
    have hpred : fibPredShift ((m : ℕ) + 1) ≤ (m : ℕ) - i :=
      fibPredShift_le_iff_le_fibSuccShift.mpr hsucc
    omega
  · intro hi_le
    have hi : i < (m : ℕ) := by omega
    refine ⟨hi, ?_⟩
    have hpred : fibPredShift ((m : ℕ) + 1) ≤ (m : ℕ) - i := by omega
    have hsucc :
        (m : ℕ) + 1 ≤
          ((m : ℕ) - i) + jacoInfOutDegree ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩ := by
      have h := fibPredShift_le_iff_le_fibSuccShift.mp hpred
      have hadd := add_jacoInfOutDegree_eq_fibSuccShift ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩
      change ((m : ℕ) - i) + jacoInfOutDegree ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩ =
        Nat.fibSuccShift ((m : ℕ) - i) at hadd
      omega
    omega

/-- Closed Zeckendorf formula for `jacoBridgeMaxOffset m`:
`jacoBridgeMaxOffset m = (m : ℕ) - fibPredShift ((m : ℕ) + 1)`. -/
theorem jacoBridgeMaxOffset_eq_sub_fibPredShift (m : ℕ+) :
    jacoBridgeMaxOffset m = (m : ℕ) - fibPredShift ((m : ℕ) + 1) := by
  have hmax :
      IsGreatest
        {j : ℕ | ∃ hj : j < (m : ℕ), j + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - j, Nat.sub_pos_of_lt hj⟩}
        ((m : ℕ) - fibPredShift ((m : ℕ) + 1)) := by
    refine ⟨bridgeCond_iff_le_sub_fibPredShift.mpr le_rfl, fun j hj ↦ ?_⟩
    exact bridgeCond_iff_le_sub_fibPredShift.mp hj
  exact (isGreatest_jacoBridgeMaxOffset m).unique hmax

/-- Contiguous-prefix characterization of `jacoBridgeMaxOffset`: an offset `i : ℕ` satisfies
`i ≤ jacoBridgeMaxOffset m` if and only if `i < (m : ℕ)` and
`i + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - i, _⟩`. -/
theorem le_jacoBridgeMaxOffset_iff {m : ℕ+} {i : ℕ} :
    i ≤ jacoBridgeMaxOffset m ↔
      ∃ hi : i < (m : ℕ), i + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi⟩ := by
  rw [jacoBridgeMaxOffset_eq_sub_fibPredShift, bridgeCond_iff_le_sub_fibPredShift]

/-- Every offset `i ≤ jacoBridgeMaxOffset m` satisfies
`i + 1 ≤ jacoInfOutDegree ⟨(m : ℕ) - i, _⟩`, ensuring that no summand in `jacoBridgeArcSum m`
undergoes `ℕ` subtraction truncation. -/
theorem add_one_le_jacoInfOutDegree_of_le_jacoBridgeMaxOffset {m : ℕ+} {i : ℕ}
    (hi : i ≤ jacoBridgeMaxOffset m) :
    i + 1 ≤
      jacoInfOutDegree
        ⟨(m : ℕ) - i, Nat.sub_pos_of_lt (lt_of_le_of_lt hi (jacoBridgeMaxOffset_lt m))⟩ := by
  rcases le_jacoBridgeMaxOffset_iff.mp hi with ⟨_, hle⟩
  exact hle

/-- The total number of directed bridging arcs leaving `{v_1, ..., v_m}` toward vertices strictly
above `m` in `infiniteJacoGraph`, given by summing `jacoInfOutDegree ⟨(m : ℕ) - i, _⟩ - i` over
`0 ≤ i ≤ jacoBridgeMaxOffset m`. -/
@[expose] noncomputable def jacoBridgeArcSum (m : ℕ+) : ℕ :=
  ∑ i ∈ (Finset.Iic (jacoBridgeMaxOffset m)).attach,
    (jacoInfOutDegree
      ⟨(m : ℕ) - i.1,
        Nat.sub_pos_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp i.2) (jacoBridgeMaxOffset_lt m))⟩ -
      i.1)

/-- Definitional unfolding of `jacoBridgeArcSum`. -/
lemma jacoBridgeArcSum_def (m : ℕ+) :
    jacoBridgeArcSum m =
      ∑ i ∈ (Finset.Iic (jacoBridgeMaxOffset m)).attach,
        (jacoInfOutDegree
          ⟨(m : ℕ) - i.1,
            Nat.sub_pos_of_lt
              (lt_of_le_of_lt (Finset.mem_Iic.mp i.2) (jacoBridgeMaxOffset_lt m))⟩ -
          i.1) := rfl

/-- Expression of `jacoBridgeArcSum m` as a sum over `Finset.Iic (jacoBridgeMaxOffset m)` via
`fibPredShift`. -/
theorem jacoBridgeArcSum_eq_sum_Iic_fibPredShift (m : ℕ+) :
    jacoBridgeArcSum m =
      ∑ i ∈ Finset.Iic (jacoBridgeMaxOffset m), (fibPredShift ((m : ℕ) - i) - i) := by
  rw [jacoBridgeArcSum_def,
    ← Finset.sum_attach (Finset.Iic (jacoBridgeMaxOffset m))
      (fun i ↦ fibPredShift ((m : ℕ) - i) - i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (· - i.1)
    (jacoInfOutDegree_eq_fibPredShift
      ⟨(m : ℕ) - i.1,
        Nat.sub_pos_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp i.2) (jacoBridgeMaxOffset_lt m))⟩)

/-! ### Jaconian vertex, three-step edge reconstruction, and degree-sum third formula -/

/-- The map `m ↦ (m : ℕ) + jacoInfOutDegree m` on `ℕ+` is injective. -/
theorem add_jacoInfOutDegree_injective :
    Injective fun m : ℕ+ ↦ (m : ℕ) + jacoInfOutDegree m := by
  intro m₁ m₂ h
  dsimp only at h
  rw [add_jacoInfOutDegree_eq_fibSuccShift, add_jacoInfOutDegree_eq_fibSuccShift] at h
  exact PNat.eq (Nat.fibSuccShift_injective h)

/-- Whenever `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, the vertex `m` equals
`jacoInfOutDegreePNat n`. -/
theorem eq_jacoInfOutDegree_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    m = jacoInfOutDegreePNat n := by
  apply PNat.eq
  rw [coe_jacoInfOutDegreePNat, jacoInfOutDegree_eq_fibPredShift, hnm,
    add_jacoInfOutDegree_eq_fibSuccShift, fibPredShift_fibSuccShift]

/-- Whenever `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, the maximum undirected degree of
`jacoGraph n` equals `(m : ℕ)`. -/
theorem maxDegree_jacoGraph_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    (jacoGraph n).toSimpleGraphInclusive.maxDegree = (m : ℕ) := by
  have hn_succ : (n : ℕ) = Nat.fibSuccShift m := by
    rw [hnm, add_jacoInfOutDegree_eq_fibSuccShift]
  have hnot2 : 2 ∉ (n : ℕ).zeckendorf :=
    Nat.mem_range_fibSuccShift_iff.mp ⟨m, hn_succ.symm⟩
  rw [maxDegree_jacoGraph, fibPredShift_add_one]
  split_ifs
  rw [hn_succ, fibPredShift_fibSuccShift, Nat.add_sub_cancel]

/-- Whenever `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, the Hope graph vertex set
`jacoHopeVertices n` has cardinality `jacoInfOutDegree m`. -/
theorem ncard_jacoHopeVertices_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    (jacoHopeVertices n).ncard = jacoInfOutDegree m := by
  rw [ncard_jacoHopeVertices, maxDegree_jacoGraph_of_eq_add hnm, hnm, Nat.add_sub_cancel_left]

/-- Whenever `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, every vertex `x : Fin n` with
`(jacoVertex x : ℕ) ≤ (m : ℕ)` achieves its full undirected degree `(jacoVertex x : ℕ)` in
`jacoGraph n`. -/
theorem degree_jacoGraph_of_eq_add_of_le {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) {x : Fin n}
    (hx : (jacoVertex x : ℕ) ≤ (m : ℕ)) :
    (jacoGraph n).toSimpleGraphInclusive.degree x = (jacoVertex x : ℕ) := by
  refine degree_jacoGraph_of_fibSuccShift_le ?_
  calc
    Nat.fibSuccShift (jacoVertex x) ≤ Nat.fibSuccShift m := Nat.fibSuccShift_le_iff.mpr hx
    _ = (m : ℕ) + jacoInfOutDegree m := (add_jacoInfOutDegree_eq_fibSuccShift m).symm
    _ = (n : ℕ) := hnm.symm

/-- Every crossing arc `(x, y)` of `jacoGraph n` with `(jacoVertex x : ℕ) ≤ (m : ℕ)` and
`(m : ℕ) < (jacoVertex y : ℕ)` originates at an offset
`(m : ℕ) - (jacoVertex x : ℕ) ≤ jacoBridgeMaxOffset m`. -/
theorem sub_coe_jacoVertex_le_jacoBridgeMaxOffset_of_adj {n m : ℕ+} {x y : Fin n}
    (hadj : (jacoGraph n).Adj x y) (hx : (jacoVertex x : ℕ) ≤ (m : ℕ))
    (hy : (m : ℕ) < (jacoVertex y : ℕ)) :
    (m : ℕ) - (jacoVertex x : ℕ) ≤ jacoBridgeMaxOffset m := by
  rw [jacoGraph_adj, infiniteJacoGraph_adj_iff_fibSuccShift,
    ← add_jacoInfOutDegree_eq_fibSuccShift] at hadj
  have hx_pos : 0 < (jacoVertex x : ℕ) := (jacoVertex x).pos
  have hi_lt : (m : ℕ) - (jacoVertex x : ℕ) < (m : ℕ) := Nat.sub_lt m.pos hx_pos
  rw [le_jacoBridgeMaxOffset_iff]
  refine ⟨hi_lt, ?_⟩
  have hsub : (⟨(m : ℕ) - ((m : ℕ) - (jacoVertex x : ℕ)), Nat.sub_pos_of_lt hi_lt⟩ : ℕ+) =
      jacoVertex x := PNat.eq (Nat.sub_sub_self hx)
  rw [hsub]
  have hle : (jacoVertex y : ℕ) ≤ (jacoVertex x : ℕ) + jacoInfOutDegree (jacoVertex x) := hadj.2
  omega

private lemma sum_outDegree_diff_eq_jacoBridgeArcSum (m : ℕ+) :
    ∑ x : Fin m, (jacoInfOutDegree (jacoVertex x) - (jacoGraph m).outDegree x) =
      jacoBridgeArcSum m := by
  have hterm (x : Fin m) :
      jacoInfOutDegree (jacoVertex x) - (jacoGraph m).outDegree x =
        if (m : ℕ) - (x.val + 1) ≤ jacoBridgeMaxOffset m
        then fibPredShift (x.val + 1) - ((m : ℕ) - (x.val + 1))
        else 0 := by
    set i := (m : ℕ) - (x.val + 1)
    have hx_le : x.val + 1 ≤ (m : ℕ) := Nat.succ_le_of_lt x.isLt
    have hi_lt : i < (m : ℕ) := by omega
    have hu_eq : (⟨(m : ℕ) - i, Nat.sub_pos_of_lt hi_lt⟩ : ℕ+) = jacoVertex x :=
      PNat.eq (Nat.sub_sub_self hx_le)
    rw [outDegree_jacoGraph, jacoInfOutDegree_eq_fibPredShift, coe_jacoVertex]
    split_ifs with hi_le
    · have hout_ge : i + 1 ≤ fibPredShift (x.val + 1) := by
        have h := add_one_le_jacoInfOutDegree_of_le_jacoBridgeMaxOffset hi_le
        rwa [hu_eq, jacoInfOutDegree_eq_fibPredShift, coe_jacoVertex] at h
      have hmin : min (m : ℕ) ((x.val + 1) + fibPredShift (x.val + 1)) = (m : ℕ) :=
        min_eq_left (by omega)
      rw [hmin]
    · have hout_le : fibPredShift (x.val + 1) ≤ i := by
        by_contra hgt
        refine hi_le (le_jacoBridgeMaxOffset_iff.mpr ⟨hi_lt, ?_⟩)
        rw [hu_eq, jacoInfOutDegree_eq_fibPredShift, coe_jacoVertex]
        omega
      have hmin :
          min (m : ℕ) ((x.val + 1) + fibPredShift (x.val + 1)) =
            (x.val + 1) + fibPredShift (x.val + 1) :=
        min_eq_right (by omega)
      rw [hmin]
      omega
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_filter,
    jacoBridgeArcSum_eq_sum_Iic_fibPredShift]
  have hoff_lt : jacoBridgeMaxOffset m < (m : ℕ) := jacoBridgeMaxOffset_lt m
  refine (Finset.sum_bij
    (fun i hi ↦ (⟨(m : ℕ) - 1 - i, by
      have hi_le : i ≤ jacoBridgeMaxOffset m := Finset.mem_Iic.mp hi
      omega⟩ : Fin m))
    (fun i hi ↦ by
      have hi_le : i ≤ jacoBridgeMaxOffset m := Finset.mem_Iic.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have h1 : i₁ ≤ jacoBridgeMaxOffset m := Finset.mem_Iic.mp hi₁
      have h2 : i₂ ≤ jacoBridgeMaxOffset m := Finset.mem_Iic.mp hi₂
      omega)
    (fun x hx ↦ by
      have hx_filt : (m : ℕ) - (x.val + 1) ≤ jacoBridgeMaxOffset m :=
        (Finset.mem_filter.mp hx).2
      have hx_lt : x.val < (m : ℕ) := x.isLt
      refine ⟨(m : ℕ) - (x.val + 1), Finset.mem_Iic.mpr hx_filt, Fin.ext ?_⟩
      dsimp only
      omega)
    (fun i hi ↦ by
      have hi_le : i ≤ jacoBridgeMaxOffset m := Finset.mem_Iic.mp hi
      dsimp only
      have h1 : (m : ℕ) - 1 - i + 1 = (m : ℕ) - i := by omega
      have h2 : (m : ℕ) - ((m : ℕ) - i) = i := by omega
      rw [h1, h2])).symm

private lemma sum_jacoInfOutDegree_fin_eq (m : ℕ+) :
    ∑ x : Fin m, jacoInfOutDegree (jacoVertex x) =
      (jacoGraph m).arcCount + jacoBridgeArcSum m := by
  have hsplit (x : Fin m) :
      jacoInfOutDegree (jacoVertex x) =
        (jacoGraph m).outDegree x +
          (jacoInfOutDegree (jacoVertex x) - (jacoGraph m).outDegree x) :=
    (Nat.add_sub_of_le (outDegree_jacoGraph_le x)).symm
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib, sum_outDegree_eq_arcCount,
    sum_outDegree_diff_eq_jacoBridgeArcSum]

/-- **Three-step edge reconstruction**: whenever `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, the arc
count of `jacoGraph n` decomposes as `(jacoGraph m).arcCount` plus `jacoBridgeArcSum m` plus
`(jacoHopeGraph n).arcCount`. -/
theorem arcCount_jacoGraph_eq_add_bridge_add_hope {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    (jacoGraph n).arcCount =
      (jacoGraph m).arcCount + jacoBridgeArcSum m + (jacoHopeGraph n).arcCount := by
  have hmn : (m : ℕ) ≤ (n : ℕ) := by omega
  have hmax : (jacoGraph n).toSimpleGraphInclusive.maxDegree = (m : ℕ) :=
    maxDegree_jacoGraph_of_eq_add hnm
  rw [← sum_outDegree_eq_arcCount (jacoGraph n),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.val < (m : ℕ))]
  have hlow :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < (m : ℕ)), (jacoGraph n).outDegree x =
        (jacoGraph m).arcCount + jacoBridgeArcSum m := by
    rw [← sum_jacoInfOutDegree_fin_eq m]
    refine (Finset.sum_bij (fun (x : Fin m) _ ↦ Fin.castLE hmn x)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)
      (fun y hy ↦ ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ ?_)).symm
    have hx_le : (jacoVertex (Fin.castLE hmn x) : ℕ) ≤ (m : ℕ) := Nat.succ_le_of_lt x.isLt
    have hsucc_le : Nat.fibSuccShift (jacoVertex (Fin.castLE hmn x)) ≤ (n : ℕ) := by
      calc
        Nat.fibSuccShift (jacoVertex (Fin.castLE hmn x)) ≤ Nat.fibSuccShift m :=
          Nat.fibSuccShift_le_iff.mpr hx_le
        _ = (m : ℕ) + jacoInfOutDegree m := (add_jacoInfOutDegree_eq_fibSuccShift m).symm
        _ = (n : ℕ) := hnm.symm
    rw [outDegree_jacoGraph_eq_min_sub, min_eq_right hsucc_le,
      ← add_jacoInfOutDegree_eq_fibSuccShift, Nat.add_sub_cancel_left]
    rfl
  have hhigh :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.val < (m : ℕ)), (jacoGraph n).outDegree x =
        (jacoHopeGraph n).arcCount := by
    rw [← sum_outDegree_eq_arcCount (jacoHopeGraph n)]
    refine (Finset.sum_bij (fun (u : jacoHopeVertices n) _ ↦ u.1)
      (fun u _ ↦ by
        have hu := mem_jacoHopeVertices_iff.mp u.2
        rw [hmax, coe_jacoVertex] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        have hx_ge : ¬ x.val < (m : ℕ) := (Finset.mem_filter.mp hx).2
        have hx_hope : x ∈ jacoHopeVertices n := by
          rw [mem_jacoHopeVertices_iff, hmax, coe_jacoVertex]
          omega
        exact ⟨⟨x, hx_hope⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ ?_)).symm
    rw [outDegree_def, outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    simp only [Set.mem_image, mem_outNeighborSet_iff, jacoHopeGraph_def, induce_adj]
    constructor
    · rintro ⟨w, huw, rfl⟩
      exact huw
    · intro huy
      have hlt : jacoVertex u.1 < jacoVertex y := infiniteJacoGraph_lt_of_adj huy
      have hu_gt := mem_jacoHopeVertices_iff.mp u.2
      rw [hmax] at hu_gt
      have hy_hope : y ∈ jacoHopeVertices n := by
        rw [mem_jacoHopeVertices_iff, hmax]
        exact lt_trans hu_gt hlt
      exact ⟨⟨y, hy_hope⟩, huy, rfl⟩
  rw [hlow, hhigh, add_assoc]

/-- Whenever `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, the number of crossing arcs `(x, y)` of
`jacoGraph n` with `(jacoVertex x : ℕ) ≤ (m : ℕ) < (jacoVertex y : ℕ)` equals
`jacoBridgeArcSum m`. -/
theorem ncard_crossingArcs_jacoGraph_eq_jacoBridgeArcSum {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    {p : Fin n × Fin n |
        (jacoGraph n).Adj p.1 p.2 ∧
          (jacoVertex p.1 : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (jacoVertex p.2 : ℕ)}.ncard =
      jacoBridgeArcSum m := by
  have hmn : (m : ℕ) ≤ (n : ℕ) := by omega
  have hmax : (jacoGraph n).toSimpleGraphInclusive.maxDegree = (m : ℕ) :=
    maxDegree_jacoGraph_of_eq_add hnm
  set S₁ : Set (Fin n × Fin n) := {p | (jacoGraph n).Adj p.1 p.2 ∧ (jacoVertex p.2 : ℕ) ≤ (m : ℕ)}
  set S₂ : Set (Fin n × Fin n) :=
    {p | (jacoGraph n).Adj p.1 p.2 ∧
      (jacoVertex p.1 : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (jacoVertex p.2 : ℕ)}
  set S₃ : Set (Fin n × Fin n) := {p | (jacoGraph n).Adj p.1 p.2 ∧ (m : ℕ) < (jacoVertex p.1 : ℕ)}
  have hpart : (jacoGraph n).arcSet = (S₁ ∪ S₂) ∪ S₃ := by
    ext p; dsimp only [S₁, S₂, S₃]; simp only [mem_arcSet_iff, Set.mem_union]
    change (jacoGraph n).Adj p.1 p.2 ↔
      (((jacoGraph n).Adj p.1 p.2 ∧ (jacoVertex p.2 : ℕ) ≤ (m : ℕ)) ∨
          (jacoGraph n).Adj p.1 p.2 ∧
            (jacoVertex p.1 : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (jacoVertex p.2 : ℕ)) ∨
        (jacoGraph n).Adj p.1 p.2 ∧ (m : ℕ) < (jacoVertex p.1 : ℕ)
    refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
    · have hlt : (jacoVertex p.1 : ℕ) < (jacoVertex p.2 : ℕ) := infiniteJacoGraph_lt_of_adj hp
      rcases le_or_gt (jacoVertex p.2 : ℕ) (m : ℕ) with h2 | h2
      · exact .inl (.inl ⟨hp, h2⟩)
      · rcases le_or_gt (jacoVertex p.1 : ℕ) (m : ℕ) with h1 | h1
        · exact .inl (.inr ⟨hp, h1, h2⟩)
        · exact .inr ⟨hp, h1⟩
    · rcases h with ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2.2
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    refine Set.disjoint_left.mpr fun p h12 ⟨_, hgt⟩ ↦ ?_
    rcases h12 with ⟨hp, hle⟩ | ⟨_, hle, _⟩
    · exact not_lt_of_ge hle (lt_trans hgt (infiniteJacoGraph_lt_of_adj hp))
    · exact not_lt_of_ge hle hgt
  have hS₁ : S₁.ncard = (jacoGraph m).arcCount := by
    let f : Fin m × Fin m → Fin n × Fin n := Prod.map (Fin.castLE hmn) (Fin.castLE hmn)
    have hf_inj : Injective f := (Fin.castLE_injective hmn).prodMap (Fin.castLE_injective hmn)
    have hf_img : f '' (jacoGraph m).arcSet = S₁ := by
      ext p; dsimp only [S₁, f, Prod.map]; simp only [Set.mem_image, mem_arcSet_iff]
      change (∃ a : Fin m × Fin m, (jacoGraph m).Adj a.1 a.2 ∧
          (Fin.castLE hmn a.1, Fin.castLE hmn a.2) = p) ↔
        (jacoGraph n).Adj p.1 p.2 ∧ (jacoVertex p.2 : ℕ) ≤ (m : ℕ)
      refine ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ h ▸ ⟨hab, Nat.succ_le_of_lt b.isLt⟩, fun ⟨hp, hp2⟩ ↦ ?_⟩
      have hlt : p.1.val < p.2.val := jacoVertex_lt_iff.mp (infiniteJacoGraph_lt_of_adj hp)
      have hp2_lt : p.2.val < (m : ℕ) := by rw [coe_jacoVertex] at hp2; omega
      exact ⟨(⟨p.1.val, lt_trans hlt hp2_lt⟩, ⟨p.2.val, hp2_lt⟩), hp, Prod.ext rfl rfl⟩
    rw [arcCount_def, ← Set.ncard_image_of_injective _ hf_inj, hf_img]
  have hS₃ : S₃.ncard = (jacoHopeGraph n).arcCount := by
    let g : jacoHopeVertices n × jacoHopeVertices n → Fin n × Fin n :=
      Prod.map Subtype.val Subtype.val
    have hg_inj : Injective g := Subtype.val_injective.prodMap Subtype.val_injective
    have hg_img : g '' (jacoHopeGraph n).arcSet = S₃ := by
      ext p
      dsimp only [S₃, g, Prod.map]
      simp only [Set.mem_image, mem_arcSet_iff, jacoHopeGraph_def, induce_adj]
      change (∃ a : jacoHopeVertices n × jacoHopeVertices n,
          (jacoGraph n).Adj a.1.1 a.2.1 ∧ (a.1.1, a.2.1) = p) ↔
        (jacoGraph n).Adj p.1 p.2 ∧ (m : ℕ) < (jacoVertex p.1 : ℕ)
      constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩
        have hu := mem_jacoHopeVertices_iff.mp u.2
        rw [hmax] at hu
        exact ⟨huv, hu⟩
      · rintro ⟨hp, hp1⟩
        have hlt : (jacoVertex p.1 : ℕ) < (jacoVertex p.2 : ℕ) := infiniteJacoGraph_lt_of_adj hp
        have hu : p.1 ∈ jacoHopeVertices n := by rwa [mem_jacoHopeVertices_iff, hmax]
        have hv : p.2 ∈ jacoHopeVertices n := by
          rw [mem_jacoHopeVertices_iff, hmax]
          exact lt_trans hp1 hlt
        exact ⟨(⟨p.1, hu⟩, ⟨p.2, hv⟩), hp, Prod.ext rfl rfl⟩
    rw [arcCount_def, ← Set.ncard_image_of_injective _ hg_inj, hg_img]
  have htot : (jacoGraph n).arcCount = S₁.ncard + S₂.ncard + S₃.ncard := by
    rw [arcCount_def, hpart,
      Set.ncard_union_eq hdisj123 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _)]
  have hrec := arcCount_jacoGraph_eq_add_bridge_add_hope hnm
  omega

/-- **Undirected handshaking form of the third formula**: whenever
`(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, twice `(jacoGraph n).arcCount` equals
`(∑ i ∈ Finset.Icc 1 (m : ℕ), i) + jacoBridgeArcSum m +
jacoInfOutDegree m * (jacoInfOutDegree m - 1)`. -/
theorem two_mul_arcCount_jacoGraph_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    2 * (jacoGraph n).arcCount =
      (∑ i ∈ Finset.Icc 1 (m : ℕ), i) + jacoBridgeArcSum m +
        jacoInfOutDegree m * (jacoInfOutDegree m - 1) := by
  have hsum_m :
      2 * (jacoGraph m).arcCount + jacoBridgeArcSum m = ∑ i ∈ Finset.Icc 1 (m : ℕ), i := by
    have hin : ∑ x : Fin m, jacoInfInDegree (jacoVertex x) = (jacoGraph m).arcCount :=
      (arcCount_jacoGraph_eq_sum_inDegree m).symm
    have hout := sum_jacoInfOutDegree_fin_eq m
    have hadd :
        ∑ x : Fin m, (jacoVertex x : ℕ) = 2 * (jacoGraph m).arcCount + jacoBridgeArcSum m := by
      calc
        ∑ x : Fin m, (jacoVertex x : ℕ)
            = ∑ x : Fin m, (jacoInfInDegree (jacoVertex x) + jacoInfOutDegree (jacoVertex x)) :=
          Finset.sum_congr rfl fun x _ ↦ (jacoInfInDegree_add_jacoInfOutDegree _).symm
        _ = (∑ x : Fin m, jacoInfInDegree (jacoVertex x)) +
              ∑ x : Fin m, jacoInfOutDegree (jacoVertex x) := Finset.sum_add_distrib
        _ = 2 * (jacoGraph m).arcCount + jacoBridgeArcSum m := by
          rw [hin, hout]
          omega
    rw [← hadd]
    refine Finset.sum_bij (fun (x : Fin m) _ ↦ (jacoVertex x : ℕ))
      (fun x _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (jacoVertex x).pos,
        Nat.succ_le_of_lt x.isLt⟩)
      (fun _ _ _ _ h ↦ jacoVertex_injective m (PNat.eq h))
      (fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hi1⟩)
      (fun _ _ ↦ rfl)
  have hhope : 2 * (jacoHopeGraph n).arcCount = jacoInfOutDegree m * (jacoInfOutDegree m - 1) := by
    rw [arcCount_jacoHopeGraph, ncard_jacoHopeVertices_of_eq_add hnm]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (jacoInfOutDegree m))
  rw [arcCount_jacoGraph_eq_add_bridge_add_hope hnm]
  omega

/-- Evenness (divisibility by `2`) of the third-formula degree sum for any `(n m : ℕ+)` satisfying
`(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`. -/
theorem two_dvd_thirdFormulaSum_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    2 ∣ ((∑ i ∈ Finset.Icc 1 (m : ℕ), i) + jacoBridgeArcSum m +
      jacoInfOutDegree m * (jacoInfOutDegree m - 1)) :=
  ⟨(jacoGraph n).arcCount, (two_mul_arcCount_jacoGraph_of_eq_add hnm).symm⟩

/-- **Third formula (`m`-parameterized `ℕ` form)**: whenever
`(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`, the arc count of `jacoGraph n` is half of
`(∑ i ∈ Finset.Icc 1 (m : ℕ), i) + jacoBridgeArcSum m +
jacoInfOutDegree m * (jacoInfOutDegree m - 1)`. -/
theorem arcCount_jacoGraph_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    (jacoGraph n).arcCount =
      ((∑ i ∈ Finset.Icc 1 (m : ℕ), i) + jacoBridgeArcSum m +
        jacoInfOutDegree m * (jacoInfOutDegree m - 1)) / 2 := by
  rw [← two_mul_arcCount_jacoGraph_of_eq_add hnm]
  omega

/-- **Third formula (`m`-parameterized `ℚ` form)**: rational-cast version of
`arcCount_jacoGraph_of_eq_add` matching the $\frac{1}{2}(\cdots)$ normalization. -/
theorem ratCast_arcCount_jacoGraph_of_eq_add {n m : ℕ+}
    (hnm : (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) :
    ((jacoGraph n).arcCount : ℚ) =
      (1 / 2 : ℚ) *
        ((∑ i ∈ Finset.Icc 1 (m : ℕ), (i : ℚ)) + (jacoBridgeArcSum m : ℚ) +
          (jacoInfOutDegree m : ℚ) * ((jacoInfOutDegree m : ℚ) - 1)) := by
  have h2 := congrArg (Nat.cast (R := ℚ)) (two_mul_arcCount_jacoGraph_of_eq_add hnm)
  have hpos : 1 ≤ jacoInfOutDegree m := jacoInfOutDegree_pos m
  push_cast [Nat.cast_sub hpos] at h2
  calc
    ((jacoGraph n).arcCount : ℚ) = (1 / 2 : ℚ) * (2 * ((jacoGraph n).arcCount : ℚ)) := by ring
    _ = (1 / 2 : ℚ) *
          ((∑ i ∈ Finset.Icc 1 (m : ℕ), (i : ℚ)) + (jacoBridgeArcSum m : ℚ) +
            (jacoInfOutDegree m : ℚ) * ((jacoInfOutDegree m : ℚ) - 1)) := by rw [h2]

/-- Divisibility by `2` of the third-formula degree sum when
`(n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)`. -/
theorem two_dvd_thirdFormulaSum {n : ℕ+}
    (hn : (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)) :
    2 ∣ ((∑ i ∈ Finset.Icc 1 (jacoInfOutDegree n), i) +
      jacoBridgeArcSum (jacoInfOutDegreePNat n) +
      jacoInfOutDegree (jacoInfOutDegreePNat n) *
        (jacoInfOutDegree (jacoInfOutDegreePNat n) - 1)) :=
  two_dvd_thirdFormulaSum_of_eq_add (m := jacoInfOutDegreePNat n) hn

/-- **Third formula (`ℕ` form)**: if
`(n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)`, then
`(jacoGraph n).arcCount` equals half of the sum of `∑ i ∈ Finset.Icc 1 (jacoInfOutDegree n), i`,
`jacoBridgeArcSum (jacoInfOutDegreePNat n)`, and
`jacoInfOutDegree (jacoInfOutDegreePNat n) * (jacoInfOutDegree (jacoInfOutDegreePNat n) - 1)`. -/
theorem arcCount_jacoGraph_of_eq_outDegree_add {n : ℕ+}
    (hn : (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)) :
    (jacoGraph n).arcCount =
      ((∑ i ∈ Finset.Icc 1 (jacoInfOutDegree n), i) +
        jacoBridgeArcSum (jacoInfOutDegreePNat n) +
        jacoInfOutDegree (jacoInfOutDegreePNat n) *
          (jacoInfOutDegree (jacoInfOutDegreePNat n) - 1)) / 2 :=
  arcCount_jacoGraph_of_eq_add (m := jacoInfOutDegreePNat n) hn

/-- **Third formula (`ℚ` form)**: rational-cast version of
`arcCount_jacoGraph_of_eq_outDegree_add`. -/
theorem ratCast_arcCount_jacoGraph_of_eq_outDegree_add {n : ℕ+}
    (hn : (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)) :
    ((jacoGraph n).arcCount : ℚ) =
      (1 / 2 : ℚ) *
        ((∑ i ∈ Finset.Icc 1 (jacoInfOutDegree n), (i : ℚ)) +
          (jacoBridgeArcSum (jacoInfOutDegreePNat n) : ℚ) +
          (jacoInfOutDegree (jacoInfOutDegreePNat n) : ℚ) *
            ((jacoInfOutDegree (jacoInfOutDegreePNat n) : ℚ) - 1)) :=
  ratCast_arcCount_jacoGraph_of_eq_add (m := jacoInfOutDegreePNat n) hn

/-! ### Concrete evaluation at $n = 31$ -/

private lemma isZeckendorfRep_of_pairwise {l : List ℕ}
    (hp : l.Pairwise fun a b ↦ b + 2 ≤ a) (h2 : ∀ j ∈ l, 2 ≤ j) :
    l.IsZeckendorfRep := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.pairwise_cons.mp hp with ⟨hrel, hpt⟩
    rw [List.isZeckendorfRep_cons_iff]
    refine ⟨h2 a List.mem_cons_self, ?_, ih hpt fun j hj ↦ h2 j (List.mem_cons_of_mem a hj)⟩
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.head?_cons, Option.mem_some_iff, forall_eq']
      exact hrel b List.mem_cons_self

private lemma fibPredShift_eq_of_isZeckendorfRep {n k : ℕ} {l : List ℕ}
    (hl : (l.Pairwise fun a b ↦ b + 2 ≤ a) ∧ ∀ j ∈ l, 2 ≤ j)
    (hsum : (l.map Nat.fib).sum = n)
    (hpred : (l.map fun j ↦ Nat.fib (j - 1)).sum = k) :
    fibPredShift n = k := by
  rw [fibPredShift_def, ← hsum,
    Nat.zeckendorf_sum_fib (isZeckendorfRep_of_pairwise hl.1 hl.2), hpred]

/-- Vertex `31` of `infiniteJacoGraph` has outdegree `19`. -/
theorem jacoInfOutDegree_thirtyOne : jacoInfOutDegree 31 = 19 := by
  rw [jacoInfOutDegree_eq_fibPredShift]
  exact fibPredShift_eq_of_isZeckendorfRep (l := [8, 6, 3]) (by decide) (by decide) (by decide)

/-- Vertex `19` of `infiniteJacoGraph` has outdegree `12`. -/
theorem jacoInfOutDegree_nineteen : jacoInfOutDegree 19 = 12 := by
  rw [jacoInfOutDegree_eq_fibPredShift]
  exact fibPredShift_eq_of_isZeckendorfRep (l := [7, 5, 2]) (by decide) (by decide) (by decide)

/-- `31` satisfies the third-formula decomposition `31 = d^+(v_{31}) + d^+(v_{19}) = 19 + 12`. -/
theorem thirtyOne_eq_outDegree_add :
    (31 : ℕ) = jacoInfOutDegree 31 + jacoInfOutDegree (jacoInfOutDegreePNat 31) := by
  have hp : jacoInfOutDegreePNat 31 = 19 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 31).trans jacoInfOutDegree_thirtyOne)
  rw [hp, jacoInfOutDegree_thirtyOne, jacoInfOutDegree_nineteen]

/-- For `m = 19`, the greatest bridging-arc offset is `jacoBridgeMaxOffset 19 = 7`. -/
theorem jacoBridgeMaxOffset_nineteen : jacoBridgeMaxOffset 19 = 7 := by
  rw [jacoBridgeMaxOffset_eq_sub_fibPredShift]
  have h20 : fibPredShift 20 = 12 :=
    fibPredShift_eq_of_isZeckendorfRep (l := [7, 5, 3]) (by decide) (by decide) (by decide)
  change 19 - fibPredShift 20 = 7
  rw [h20]

/-- For `m = 19`, the bridging-arc sum over offsets `0 ≤ i ≤ 7` evaluates to `50`. -/
theorem jacoBridgeArcSum_nineteen : jacoBridgeArcSum 19 = 50 := by
  rw [jacoBridgeArcSum_eq_sum_Iic_fibPredShift, jacoBridgeMaxOffset_nineteen]
  change ∑ i ∈ Finset.Iic 7, (fibPredShift (19 - i) - i) = 50
  have h19 := fibPredShift_eq_of_isZeckendorfRep (n := 19) (k := 12) (l := [7, 5, 2])
    (by decide) (by decide) (by decide)
  have h18 := fibPredShift_eq_of_isZeckendorfRep (n := 18) (k := 11) (l := [7, 5])
    (by decide) (by decide) (by decide)
  have h17 := fibPredShift_eq_of_isZeckendorfRep (n := 17) (k := 11) (l := [7, 4, 2])
    (by decide) (by decide) (by decide)
  have h16 := fibPredShift_eq_of_isZeckendorfRep (n := 16) (k := 10) (l := [7, 4])
    (by decide) (by decide) (by decide)
  have h15 := fibPredShift_eq_of_isZeckendorfRep (n := 15) (k := 9) (l := [7, 3])
    (by decide) (by decide) (by decide)
  have h14 := fibPredShift_eq_of_isZeckendorfRep (n := 14) (k := 9) (l := [7, 2])
    (by decide) (by decide) (by decide)
  have h13 := fibPredShift_eq_of_isZeckendorfRep (n := 13) (k := 8) (l := [7])
    (by decide) (by decide) (by decide)
  have h12 := fibPredShift_eq_of_isZeckendorfRep (n := 12) (k := 8) (l := [6, 4, 2])
    (by decide) (by decide) (by decide)
  rw [show (Finset.Iic 7 : Finset ℕ) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]
  simp [h19, h18, h17, h16, h15, h14, h13, h12]

/-- The finite Jaco digraph `jacoGraph 31` has `186` directed arcs (`(190 + 50 + 132) / 2 = 186`).
-/
theorem arcCount_jacoGraph_thirtyOne : (jacoGraph 31).arcCount = 186 := by
  have hp : jacoInfOutDegreePNat 31 = 19 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 31).trans jacoInfOutDegree_thirtyOne)
  have h31 := arcCount_jacoGraph_of_eq_outDegree_add (n := 31) thirtyOne_eq_outDegree_add
  change (jacoGraph 31).arcCount = _ at h31
  rw [h31, hp, jacoInfOutDegree_thirtyOne, jacoBridgeArcSum_nineteen, jacoInfOutDegree_nineteen]
  decide

/-! ### Non-surjectivity, predecessor fallback, $n = 17, 18$ witness, and complete dichotomy -/

/-- A positive integer `n : ℕ+` admits a representation `(n : ℕ) = (m : ℕ) + jacoInfOutDegree m`
for some `m : ℕ+` if and only if
`(n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)`. -/
theorem exists_eq_add_jacoInfOutDegree_iff (n : ℕ+) :
    (∃ m : ℕ+, (n : ℕ) = (m : ℕ) + jacoInfOutDegree m) ↔
      (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n) := by
  refine ⟨?_, fun hn ↦ ⟨jacoInfOutDegreePNat n, hn⟩⟩
  rintro ⟨m, hnm⟩
  obtain rfl := eq_jacoInfOutDegree_of_eq_add hnm
  exact hnm

/-- A positive integer `n : ℕ+` satisfies
`(n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)` if and only if `2` does
not appear in `(n : ℕ).zeckendorf`. -/
theorem eq_outDegree_add_iff_two_notMem_zeckendorf (n : ℕ+) :
    (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n) ↔
      2 ∉ (n : ℕ).zeckendorf := by
  rw [← coe_jacoInfOutDegreePNat n, add_jacoInfOutDegree_eq_fibSuccShift,
    coe_jacoInfOutDegreePNat, jacoInfOutDegree_eq_fibPredShift, eq_comm,
    fibSuccShift_fibPredShift_eq_self_iff]

/-- Not every positive integer `n : ℕ+` can be written as `(m : ℕ) + jacoInfOutDegree m`. -/
theorem not_forall_exists_eq_add_jacoInfOutDegree :
    ¬ ∀ n : ℕ+, ∃ m : ℕ+, (n : ℕ) = (m : ℕ) + jacoInfOutDegree m := by
  intro hall
  have h1 := (exists_eq_add_jacoInfOutDegree_iff 1).mp (hall 1)
  have hp1 : jacoInfOutDegreePNat 1 = 1 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 1).trans jacoInfOutDegree_one)
  rw [hp1, jacoInfOutDegree_one] at h1
  exact absurd h1 (by decide)

/-- **Predecessor fallback for the third formula**: for every `2 ≤ n`, if `n - 1` does not equal
`jacoInfOutDegree (n - 1) + jacoInfOutDegree (jacoInfOutDegreePNat (n - 1))`, then:
1. `jacoInfOutDegree n = jacoInfOutDegree (n - 1)`;
2. `n = jacoInfOutDegree (n - 1) + jacoInfOutDegree (jacoInfOutDegreePNat (n - 1))`;
3. `n = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)`;
4. `jacoInfOutDegree (jacoInfOutDegreePNat (n - 1)) ≤ (jacoGraph n).arcCount`; and
5. `(jacoGraph (n - 1)).arcCount = (jacoGraph n).arcCount -
   jacoInfOutDegree (jacoInfOutDegreePNat (n - 1))`. -/
theorem outDegree_and_arcCount_pred_of_ne_outDegree_add {n : ℕ} (hn : 2 ≤ n)
    (hnot :
      n - 1 ≠
        jacoInfOutDegree ⟨n - 1, Nat.sub_pos_of_lt hn⟩ +
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩)) :
    jacoInfOutDegree ⟨n, Nat.zero_lt_of_lt hn⟩ =
        jacoInfOutDegree ⟨n - 1, Nat.sub_pos_of_lt hn⟩ ∧
      n =
        jacoInfOutDegree ⟨n - 1, Nat.sub_pos_of_lt hn⟩ +
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩) ∧
      n =
        jacoInfOutDegree ⟨n, Nat.zero_lt_of_lt hn⟩ +
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n, Nat.zero_lt_of_lt hn⟩) ∧
      jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩) ≤
        (jacoGraph n).arcCount ∧
      (jacoGraph (n - 1)).arcCount =
        (jacoGraph n).arcCount -
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩) := by
  set vPrev : ℕ+ := ⟨n - 1, Nat.sub_pos_of_lt hn⟩
  set vCurr : ℕ+ := ⟨n, Nat.zero_lt_of_lt hn⟩
  have hsum_prev :
      jacoInfOutDegree vPrev + jacoInfOutDegree (jacoInfOutDegreePNat vPrev) =
        Nat.fibSuccShift (fibPredShift (n - 1)) := by
    rw [← coe_jacoInfOutDegreePNat vPrev, add_jacoInfOutDegree_eq_fibSuccShift,
      coe_jacoInfOutDegreePNat, jacoInfOutDegree_eq_fibPredShift]
    rfl
  have hne : Nat.fibSuccShift (fibPredShift (n - 1)) ≠ n - 1 := hsum_prev ▸ hnot.symm
  have hout_eq : jacoInfOutDegree vCurr = jacoInfOutDegree vPrev := by
    rw [jacoInfOutDegree_eq_fibPredShift, jacoInfOutDegree_eq_fibPredShift]
    change fibPredShift n = fibPredShift (n - 1)
    rw [show n = (n - 1) + 1 by omega]
    exact fibPredShift_add_one_eq_of_ne hne
  have hpnat_eq : jacoInfOutDegreePNat vCurr = jacoInfOutDegreePNat vPrev := PNat.eq hout_eq
  have hn_eq_prev :
      n = jacoInfOutDegree vPrev + jacoInfOutDegree (jacoInfOutDegreePNat vPrev) := by
    have h1 := fibSuccShift_fibPredShift_eq_add_one_of_ne hne
    omega
  have hn_eq_curr :
      n = jacoInfOutDegree vCurr + jacoInfOutDegree (jacoInfOutDegreePNat vCurr) := by
    rwa [hout_eq, hpnat_eq]
  have hin_curr : jacoInfInDegree vCurr = jacoInfOutDegree (jacoInfOutDegreePNat vPrev) := by
    have hdeg := jacoInfInDegree_add_jacoInfOutDegree vCurr
    change jacoInfInDegree vCurr + jacoInfOutDegree vCurr = n at hdeg
    omega
  have hstep :
      (jacoGraph n).arcCount =
        (jacoGraph (n - 1)).arcCount + jacoInfOutDegree (jacoInfOutDegreePNat vPrev) := by
    rw [arcCount_jacoGraph_sub_one_add (by omega : 1 ≤ n), ← hin_curr]
  exact ⟨hout_eq, hn_eq_prev, hn_eq_curr, by omega, by omega⟩

/-- Universally quantified variant of `outDegree_and_arcCount_pred_of_ne_outDegree_add` under the
hypothesis `∀ m : ℕ+, n - 1 ≠ (m : ℕ) + jacoInfOutDegree m`. -/
theorem outDegree_and_arcCount_pred_of_forall_ne_add {n : ℕ} (hn : 2 ≤ n)
    (hnot : ∀ m : ℕ+, n - 1 ≠ (m : ℕ) + jacoInfOutDegree m) :
    jacoInfOutDegree ⟨n, Nat.zero_lt_of_lt hn⟩ =
        jacoInfOutDegree ⟨n - 1, Nat.sub_pos_of_lt hn⟩ ∧
      n =
        jacoInfOutDegree ⟨n - 1, Nat.sub_pos_of_lt hn⟩ +
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩) ∧
      n =
        jacoInfOutDegree ⟨n, Nat.zero_lt_of_lt hn⟩ +
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n, Nat.zero_lt_of_lt hn⟩) ∧
      jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩) ≤
        (jacoGraph n).arcCount ∧
      (jacoGraph (n - 1)).arcCount =
        (jacoGraph n).arcCount -
          jacoInfOutDegree (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩) :=
  outDegree_and_arcCount_pred_of_ne_outDegree_add hn
    (hnot (jacoInfOutDegreePNat ⟨n - 1, Nat.sub_pos_of_lt hn⟩))

/-- Vertex `17` of `infiniteJacoGraph` has outdegree `11`. -/
theorem jacoInfOutDegree_seventeen : jacoInfOutDegree 17 = 11 := by
  rw [jacoInfOutDegree_eq_fibPredShift]
  exact fibPredShift_eq_of_isZeckendorfRep (l := [7, 4, 2]) (by decide) (by decide) (by decide)

/-- Vertex `11` of `infiniteJacoGraph` has outdegree `7`. -/
theorem jacoInfOutDegree_eleven : jacoInfOutDegree 11 = 7 := by
  rw [jacoInfOutDegree_eq_fibPredShift]
  exact fibPredShift_eq_of_isZeckendorfRep (l := [6, 4]) (by decide) (by decide) (by decide)

/-- Vertex `18` of `infiniteJacoGraph` has outdegree `11`. -/
theorem jacoInfOutDegree_eighteen : jacoInfOutDegree 18 = 11 := by
  rw [jacoInfOutDegree_eq_fibPredShift]
  exact fibPredShift_eq_of_isZeckendorfRep (l := [7, 5]) (by decide) (by decide) (by decide)

/-- `17` does not admit a representation `m + d^+(v_m)`, because
`d^+(v_{17}) + d^+(v_{11}) = 18 ≠ 17`. -/
theorem seventeen_ne_outDegree_add :
    (17 : ℕ) ≠ jacoInfOutDegree 17 + jacoInfOutDegree (jacoInfOutDegreePNat 17) := by
  have hp : jacoInfOutDegreePNat 17 = 11 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 17).trans jacoInfOutDegree_seventeen)
  rw [hp, jacoInfOutDegree_seventeen, jacoInfOutDegree_eleven]
  decide

/-- `18` admits the representation `18 = d^+(v_{18}) + d^+(v_{11}) = 11 + 7`. -/
theorem eighteen_eq_outDegree_add :
    (18 : ℕ) = jacoInfOutDegree 18 + jacoInfOutDegree (jacoInfOutDegreePNat 18) := by
  have hp : jacoInfOutDegreePNat 18 = 11 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 18).trans jacoInfOutDegree_eighteen)
  rw [hp, jacoInfOutDegree_eighteen, jacoInfOutDegree_eleven]

/-- The finite Jaco digraph `jacoGraph 18` has `63` directed arcs. -/
theorem arcCount_jacoGraph_eighteen : (jacoGraph 18).arcCount = 63 := by
  have hp : jacoInfOutDegreePNat 18 = 11 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 18).trans jacoInfOutDegree_eighteen)
  have hmax11 : jacoBridgeMaxOffset 11 = 3 := by
    rw [jacoBridgeMaxOffset_eq_sub_fibPredShift]
    have h12 := fibPredShift_eq_of_isZeckendorfRep (n := 12) (k := 8) (l := [6, 4, 2])
      (by decide) (by decide) (by decide)
    change 11 - fibPredShift 12 = 3
    rw [h12]
  have hbridge11 : jacoBridgeArcSum 11 = 18 := by
    rw [jacoBridgeArcSum_eq_sum_Iic_fibPredShift, hmax11]
    change ∑ i ∈ Finset.Iic 3, (fibPredShift (11 - i) - i) = 18
    have h11 : fibPredShift 11 = 7 :=
      fibPredShift_eq_of_isZeckendorfRep (l := [6, 4]) (by decide) (by decide) (by decide)
    have h10 := fibPredShift_eq_of_isZeckendorfRep (n := 10) (k := 6) (l := [6, 3])
      (by decide) (by decide) (by decide)
    have h9 := fibPredShift_eq_of_isZeckendorfRep (n := 9) (k := 6) (l := [6, 2])
      (by decide) (by decide) (by decide)
    have h8 := fibPredShift_eq_of_isZeckendorfRep (n := 8) (k := 5) (l := [6])
      (by decide) (by decide) (by decide)
    rw [show (Finset.Iic 3 : Finset ℕ) = {0, 1, 2, 3} by decide]
    simp [h11, h10, h9, h8]
  have h18 := arcCount_jacoGraph_of_eq_outDegree_add (n := 18) eighteen_eq_outDegree_add
  change (jacoGraph 18).arcCount = _ at h18
  rw [h18, hp, jacoInfOutDegree_eighteen, hbridge11, jacoInfOutDegree_eleven]
  decide

/-- The finite Jaco digraph `jacoGraph 17` has `56` directed arcs (`63 - 7 = 56`). -/
theorem arcCount_jacoGraph_seventeen : (jacoGraph 17).arcCount = 56 := by
  have hpred := (outDegree_and_arcCount_pred_of_ne_outDegree_add (n := 18) (by decide)
    seventeen_ne_outDegree_add).2.2.2.2
  have hp : jacoInfOutDegreePNat 17 = 11 :=
    PNat.eq ((coe_jacoInfOutDegreePNat 17).trans jacoInfOutDegree_seventeen)
  change (jacoGraph 17).arcCount =
    (jacoGraph 18).arcCount - jacoInfOutDegree (jacoInfOutDegreePNat 17) at hpred
  rw [hpred, arcCount_jacoGraph_eighteen, hp, jacoInfOutDegree_eleven]

/-- **Complete third-formula coverage dichotomy**: for every positive integer `n : ℕ+`, either `n`
satisfies `(n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)` directly, or
`(n : ℕ) + 1` satisfies that decomposition and `(jacoGraph n).arcCount` equals
`(jacoGraph ((n : ℕ) + 1)).arcCount - jacoInfOutDegree (jacoInfOutDegreePNat n)`. -/
theorem thirdFormula_dichotomy (n : ℕ+) :
    (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n) ∨
      ((n : ℕ) + 1 =
          jacoInfOutDegree ⟨(n : ℕ) + 1, Nat.succ_pos _⟩ +
            jacoInfOutDegree (jacoInfOutDegreePNat ⟨(n : ℕ) + 1, Nat.succ_pos _⟩) ∧
        jacoInfOutDegree (jacoInfOutDegreePNat n) ≤ (jacoGraph ((n : ℕ) + 1)).arcCount ∧
        (jacoGraph n).arcCount =
          (jacoGraph ((n : ℕ) + 1)).arcCount - jacoInfOutDegree (jacoInfOutDegreePNat n)) := by
  by_cases hn : (n : ℕ) = jacoInfOutDegree n + jacoInfOutDegree (jacoInfOutDegreePNat n)
  · exact .inl hn
  · right
    have hn2 : 2 ≤ (n : ℕ) + 1 := Nat.succ_le_succ n.pos
    have hprev_eq : (⟨((n : ℕ) + 1) - 1, Nat.sub_pos_of_lt hn2⟩ : ℕ+) = n :=
      PNat.eq (Nat.add_sub_cancel _ _)
    have hnot :
        ((n : ℕ) + 1) - 1 ≠
          jacoInfOutDegree ⟨((n : ℕ) + 1) - 1, Nat.sub_pos_of_lt hn2⟩ +
            jacoInfOutDegree
              (jacoInfOutDegreePNat ⟨((n : ℕ) + 1) - 1, Nat.sub_pos_of_lt hn2⟩) := by
      rw [hprev_eq, Nat.add_sub_cancel]
      exact hn
    obtain ⟨_, _, hsucc_eq, hle, harc⟩ := outDegree_and_arcCount_pred_of_ne_outDegree_add hn2 hnot
    rw [hprev_eq] at hle harc
    rw [Nat.add_sub_cancel] at harc
    exact ⟨hsucc_eq, hle, harc⟩

end Papers.arxiv_1409_0656
