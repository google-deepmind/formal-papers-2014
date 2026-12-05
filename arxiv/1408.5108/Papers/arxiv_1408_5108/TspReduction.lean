module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Houston, "Tackling the Minimal
   Superpermutation Problem", arXiv:1408.5108, https://arxiv.org/abs/1408.5108v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.TravelingSalesman
public import Papers.arxiv_1408_5108.Overlap

import Papers.arxiv_1408_5108.RecursiveLift

/-!
# Asymmetric and Symmetric TSP Reductions for Minimal Superpermutations

Traveling Salesman Problem reductions for minimal superpermutations from Robin Houston, *Tackling
the Minimal Superpermutation Problem* (`arXiv:1408.5108v1`, `866.tex`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Least-shift edge weights** (`leastShiftAux`, `wordEdgeWeight`, `permEdgeWeight`): least
   `0 ≤ k ≤ n` whose `(n - k)`-suffix of `s` equals the `(n - k)`-prefix of `t`, proved equal to
   `n - maxOverlap` on `(⊤ : Digraph (Equiv.Perm (Fin n)))` (`n !` vertices).
2. **Hamiltonian path and superpermutation correspondence** (`superpermOfTour`, `tourOfSuperperm`):
   exact length `n + w`, overlap-tightness of minimal superpermutations, and path/superpermutation
   optimality equivalence.
3. **$S_n$ relabelling and vertex-anchored ATSP circuits** (`atspWeight`, `pathOfAtspCycle`):
   left-multiplication invariance and equivalence between ATSP circuits, identity-anchored
   Hamiltonian paths, and minimal superpermutations.
4. **Jonker–Volgenant symmetric TSP reduction** (`stspWeight`, `stspPenaltyM`, `stspPenaltyK`,
   `canonicalStspWeight`): reduction to undirected Hamiltonian cycles on
   `Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)` (`2 * n !` vertices), with `Fin 2` non-vacuity.

## Main declarations

- `leastShiftAux`, `wordEdgeWeight`, `wordEdgeWeight_spec`, `wordEdgeWeight_eq_sub_maxOverlap`,
  `permEdgeWeight`, `permEdgeWeight_eq_sub_maxOverlap`
- `superpermOfTour`, `tourOfSuperperm`, `isSuperpermutation_superpermOfTour`,
  `isDirectedPath_tourOfSuperperm`, `isOverlapTight_of_min_superpermutation`,
  `exists_superpermutation_length_le_iff_directedPath`,
  `min_hamiltonianPath_iff_min_superpermutation`, `min_superpermutation_iff_min_hamiltonianPath`
- `permEdgeWeight_mul_left`, `atspWeight`, `pathOfAtspCycle`,
  `exists_atspCycle_weight_eq_iff_directedPath_one`, `min_atspCycle_iff_min_directedPath_one`,
  `min_atspCycle_iff_min_superpermutation`, `min_atspCycle_loopless_iff_min_superpermutation`
- `card_stspVertices`, `stspWeight`, `stspPenaltyM`, `stspPenaltyK`, `canonicalStspWeight`,
  `stsp_exists_walk_weight_eq_iff`, `stsp_min_to_atsp_and_superpermutation`,
  `stsp_jvCycle_isMin_of_atsp_isMin`, `canonicalStsp_min_to_atsp_and_superpermutation`,
  `canonicalStsp_jvCycle_isMin_of_atsp_isMin`, `canonicalStsp_fin2_nonvacuity`

## Source correspondence

- `866.tex` Section 2 (`section:tsp`), L44–47: `card_perm_fin`, `leastShiftAux`, `wordEdgeWeight`,
  `wordEdgeWeight_spec`, `wordEdgeWeight_eq_sub_maxOverlap`, `permEdgeWeight`, `superpermOfTour`,
  `tourOfSuperperm`, `isSuperpermutation_superpermOfTour`, `isDirectedPath_tourOfSuperperm`,
  `min_hamiltonianPath_iff_min_superpermutation`, `min_superpermutation_iff_min_hamiltonianPath`.
- `866.tex` Section 2 (`section:tsp`), L48: `ofFn_one_perm`, `permEdgeWeight_mul_left`,
  `atspWeight`, `pathOfAtspCycle`, `exists_atspCycle_weight_eq_iff_directedPath_one`,
  `min_atspCycle_iff_min_directedPath_one`, `min_atspCycle_iff_min_superpermutation`.
- `866.tex` Section 2 (`section:tsp`), L52: `card_stspVertices`, `stspWeight`, `stspPenaltyM`,
  `stspPenaltyK`, `canonicalStspWeight`, `stsp_exists_walk_weight_eq_iff`,
  `stsp_min_to_atsp_and_superpermutation`, `stsp_jvCycle_isMin_of_atsp_isMin`,
  `canonicalStsp_min_to_atsp_and_superpermutation`, `canonicalStsp_jvCycle_isMin_of_atsp_isMin`.
-/

public section

namespace Papers.arxiv_1408_5108

open scoped List Nat

/-! ### 1. Least-Shift Edge Weights on Words and Permutations -/

/-- The permutation group `Equiv.Perm (Fin n)` has cardinality `n !`. -/
theorem card_perm_fin (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n ! := by
  simp [Fintype.card_perm]

/-- Upward scan from `k` to `n` returning the least `j` (`k ≤ j ≤ n`) whose `(n - j)`-suffix of `s`
equals the `(n - j)`-prefix of `t`. -/
def leastShiftAux {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) (k : ℕ) : ℕ :=
  if k < n then
    if s.drop (s.length - (n - k)) = t.take (n - k) then k else leastShiftAux n s t (k + 1)
  else n
termination_by n - k

/-- Unfolding equation for `leastShiftAux`. -/
theorem leastShiftAux_def {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) (k : ℕ) :
    leastShiftAux n s t k = if k < n then
      if s.drop (s.length - (n - k)) = t.take (n - k) then k else leastShiftAux n s t (k + 1)
    else n := by
  rw [leastShiftAux]

/-- Directed edge weight from word `s` to word `t` for parameter `n`, defined as the least
`0 ≤ k ≤ n` such that the `(n - k)`-suffix of `s` equals the `(n - k)`-prefix of `t`. -/
def wordEdgeWeight {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) : ℕ :=
  leastShiftAux n s t 0

/-- Unapplied definitional characterization of `wordEdgeWeight`. -/
theorem wordEdgeWeight_def {α : Type*} [DecidableEq α] (n : ℕ) :
    (wordEdgeWeight n : List α → List α → ℕ) = fun s t ↦ leastShiftAux n s t 0 := by rfl

/-- Evaluation of `wordEdgeWeight` via `leastShiftAux`. -/
theorem wordEdgeWeight_apply {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) :
    wordEdgeWeight n s t = leastShiftAux n s t 0 := by rfl

private theorem leastShiftAux_le {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) (k : ℕ) :
    leastShiftAux n s t k ≤ n := by
  induction k using leastShiftAux.induct n s t with
  | case1 k hk heq => rw [leastShiftAux_def]; simp [hk, heq, Nat.le_of_lt hk]
  | case2 k hk hne ih => rw [leastShiftAux_def]; simp [hk, hne, ih]
  | case3 k hk => rw [leastShiftAux_def]; simp [hk]

private theorem drop_sub_leastShiftAux_eq_take {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α)
    (k : ℕ) : s.drop (s.length - (n - leastShiftAux n s t k)) =
      t.take (n - leastShiftAux n s t k) := by
  induction k using leastShiftAux.induct n s t with
  | case1 k hk heq => rw [leastShiftAux_def]; simp [hk, heq]
  | case2 k hk hne ih => rw [leastShiftAux_def]; simp [hk, hne, ih]
  | case3 k hk => rw [leastShiftAux_def]; simp [hk]

private theorem leastShiftAux_le_of_eq {α : Type*} [DecidableEq α] {n j k : ℕ} {s t : List α}
    (hjk : j ≤ k) (hkn : k ≤ n) (h : s.drop (s.length - (n - k)) = t.take (n - k)) :
    leastShiftAux n s t j ≤ k := by
  induction j using leastShiftAux.induct n s t with
  | case1 j hj heq => rw [leastShiftAux_def]; simp [hj, heq, hjk]
  | case2 j hj hne ih =>
    rw [leastShiftAux_def]
    simp [hj, hne, ih (lt_of_le_of_ne hjk fun heq ↦ hne (heq ▸ h))]
  | case3 j hj => obtain rfl : k = n := (by omega); rw [leastShiftAux_def]; simp [hj]

/-- `wordEdgeWeight n s t` is bounded above by `n`. -/
theorem wordEdgeWeight_le {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) :
    wordEdgeWeight n s t ≤ n := leastShiftAux_le n s t 0

/-- The `(n - wordEdgeWeight n s t)`-suffix of `s` equals the `(n - wordEdgeWeight n s t)`-prefix
of `t`. -/
theorem drop_sub_wordEdgeWeight_eq_take {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) :
    s.drop (s.length - (n - wordEdgeWeight n s t)) = t.take (n - wordEdgeWeight n s t) :=
  drop_sub_leastShiftAux_eq_take n s t 0

/-- Any shift `k ≤ n` matching the `(n - k)`-suffix of `s` with the `(n - k)`-prefix of `t` is at
least `wordEdgeWeight n s t`. -/
theorem wordEdgeWeight_le_of_suffix_eq_prefix {α : Type*} [DecidableEq α] {n k : ℕ} {s t : List α}
    (hk : k ≤ n) (h : s.drop (s.length - (n - k)) = t.take (n - k)) :
    wordEdgeWeight n s t ≤ k := leastShiftAux_le_of_eq (Nat.zero_le k) hk h

/-- Bundled least-shift specification of `wordEdgeWeight n s t` among all `0 ≤ k ≤ n`. -/
theorem wordEdgeWeight_spec {α : Type*} [DecidableEq α] (n : ℕ) (s t : List α) :
    wordEdgeWeight n s t ≤ n ∧
      s.drop (s.length - (n - wordEdgeWeight n s t)) = t.take (n - wordEdgeWeight n s t) ∧
      ∀ k ≤ n, s.drop (s.length - (n - k)) = t.take (n - k) → wordEdgeWeight n s t ≤ k :=
  ⟨wordEdgeWeight_le n s t, drop_sub_wordEdgeWeight_eq_take n s t,
    fun _ hk h ↦ wordEdgeWeight_le_of_suffix_eq_prefix hk h⟩

/-- When `s.length = n`, `s.drop (wordEdgeWeight n s t)` equals `t.take (n - wordEdgeWeight n s t)`.
-/
theorem drop_wordEdgeWeight_eq_take {α : Type*} [DecidableEq α] {n : ℕ} {s t : List α}
    (hs : s.length = n) : s.drop (wordEdgeWeight n s t) = t.take (n - wordEdgeWeight n s t) := by
  have h := drop_sub_wordEdgeWeight_eq_take n s t
  rwa [hs, Nat.sub_sub_self (wordEdgeWeight_le n s t)] at h

/-- For two words of length `n`, `wordEdgeWeight n s t` equals `n - maxOverlap s t`. -/
theorem wordEdgeWeight_eq_sub_maxOverlap {α : Type*} [DecidableEq α] {n : ℕ} {s t : List α}
    (hs : s.length = n) (ht : t.length = n) : wordEdgeWeight n s t = n - maxOverlap s t := by
  have hmo_le : maxOverlap s t ≤ n := (maxOverlap_le_left s t).trans_eq hs
  have hwt_le : wordEdgeWeight n s t ≤ n := wordEdgeWeight_le n s t
  have hle1 : wordEdgeWeight n s t ≤ n - maxOverlap s t :=
    wordEdgeWeight_le_of_suffix_eq_prefix (Nat.sub_le n _)
      (by simpa [Nat.sub_sub_self hmo_le] using drop_sub_maxOverlap_eq_take s t)
  have hle2 : n - wordEdgeWeight n s t ≤ maxOverlap s t :=
    le_maxOverlap (by rw [hs, ht, min_self]; omega) (drop_sub_wordEdgeWeight_eq_take n s t)
  omega

/-- Directed edge weight between permutations `σ` and `τ` of `Fin n`, defined as `wordEdgeWeight` on
`List.ofFn σ` and `List.ofFn τ`. -/
def permEdgeWeight (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  wordEdgeWeight n (List.ofFn σ) (List.ofFn τ)

/-- Unapplied definitional characterization of `permEdgeWeight`. -/
theorem permEdgeWeight_def (n : ℕ) :
    permEdgeWeight n = fun σ τ : Equiv.Perm (Fin n) ↦
      wordEdgeWeight n (List.ofFn σ) (List.ofFn τ) := by rfl

/-- Evaluation of `permEdgeWeight n σ τ` in terms of `wordEdgeWeight`. -/
theorem permEdgeWeight_apply (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permEdgeWeight n σ τ = wordEdgeWeight n (List.ofFn σ) (List.ofFn τ) := by rfl

/-- `permEdgeWeight n σ τ` equals `n` minus `maxOverlap (List.ofFn σ) (List.ofFn τ)`. -/
theorem permEdgeWeight_eq_sub_maxOverlap (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permEdgeWeight n σ τ = n - maxOverlap (List.ofFn σ) (List.ofFn τ) :=
  wordEdgeWeight_eq_sub_maxOverlap List.length_ofFn List.length_ofFn

/-- Self-loops under `permEdgeWeight n` have weight `0`. -/
@[simp] theorem permEdgeWeight_self (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permEdgeWeight n σ σ = 0 := by
  rw [permEdgeWeight_apply]
  simpa using wordEdgeWeight_le_of_suffix_eq_prefix (s := List.ofFn σ) (t := List.ofFn σ)
    (Nat.zero_le n) (by simp)

private theorem ofFn_perm_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : List.ofFn σ = List.ofFn τ) : σ = τ :=
  (permEquivPermList n).injective (Subtype.ext (by simpa using h))

/-- Distinct permutations of `Fin n` have strictly positive `permEdgeWeight`. -/
theorem permEdgeWeight_pos_of_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (hne : σ ≠ τ) :
    0 < permEdgeWeight n σ τ := by
  rw [permEdgeWeight_eq_sub_maxOverlap]
  have hlt : maxOverlap (List.ofFn σ) (List.ofFn τ) < n := by
    simpa using maxOverlap_lt_of_ne (by simp) (fun h ↦ hne (ofFn_perm_inj h))
  omega

/-- Every `permEdgeWeight n σ τ` value is at most `n`. -/
theorem permEdgeWeight_le (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : permEdgeWeight n σ τ ≤ n :=
  wordEdgeWeight_le n (List.ofFn σ) (List.ofFn τ)

/-! ### 2. Hamiltonian Path and Superpermutation Correspondence -/

/-- Word obtained from a tour `P` of permutations by collapsing adjacent suffix–prefix overlaps. -/
def superpermOfTour (n : ℕ) (P : List (Equiv.Perm (Fin n))) : List (Fin n) :=
  collapseOverlap (P.map fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ)

/-- Unapplied definitional characterization of `superpermOfTour`. -/
theorem superpermOfTour_def (n : ℕ) :
    superpermOfTour n = fun P : List (Equiv.Perm (Fin n)) ↦
      collapseOverlap (P.map fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ) := by rfl

/-- Evaluation of `superpermOfTour n P` via `collapseOverlap`. -/
@[simp] theorem superpermOfTour_apply (n : ℕ) (P : List (Equiv.Perm (Fin n))) :
    superpermOfTour n P = collapseOverlap (P.map fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ) := by
  rfl

/-- Tour of permutations extracted from `w` in first-occurrence order via `orderedPerms n w`. -/
noncomputable def tourOfSuperperm (n : ℕ) (w : List (Fin n)) : List (Equiv.Perm (Fin n)) :=
  (orderedPerms n w).attach.map fun p ↦
    (permEquivPermList n).symm ⟨p.1, (mem_orderedPerms_iff.mp p.2).1⟩

/-- Definitional characterization of `tourOfSuperperm`. -/
theorem tourOfSuperperm_def (n : ℕ) (w : List (Fin n)) :
    tourOfSuperperm n w = (orderedPerms n w).attach.map fun p ↦
      (permEquivPermList n).symm ⟨p.1, (mem_orderedPerms_iff.mp p.2).1⟩ := by rfl

/-- Mapping `List.ofFn` across `tourOfSuperperm n w` recovers `orderedPerms n w`. -/
theorem map_ofFn_tourOfSuperperm (n : ℕ) (w : List (Fin n)) :
    ((tourOfSuperperm n w).map fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ) = orderedPerms n w := by
  rw [tourOfSuperperm_def, List.map_map]
  have hcomp : ((fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ) ∘
      fun p : { l : List (Fin n) // l ∈ orderedPerms n w } ↦
        (permEquivPermList n).symm ⟨p.1, (mem_orderedPerms_iff.mp p.2).1⟩) = Subtype.val := by
    ext p : 1; simp only [Function.comp_apply, ← permEquivPermList_apply, Equiv.apply_symm_apply]
  rw [hcomp, List.attach_map_subtype_val]

/-- Collapsing `tourOfSuperperm n w` yields `collapseOverlap (orderedPerms n w)`. -/
theorem superpermOfTour_tourOfSuperperm (n : ℕ) (w : List (Fin n)) :
    superpermOfTour n (tourOfSuperperm n w) = collapseOverlap (orderedPerms n w) := by
  rw [superpermOfTour_apply, map_ofFn_tourOfSuperperm]

/-- For any nonempty tour `P`, `(superpermOfTour n P).length` equals `n` plus the directed path
weight of `P` under `permEdgeWeight n`. -/
theorem length_superpermOfTour {n : ℕ} {P : List (Equiv.Perm (Fin n))} (hP : P ≠ []) :
    (superpermOfTour n P).length = n + Optimization.directedPathWeight (permEdgeWeight n) P := by
  induction P with
  | nil => exact absurd rfl hP
  | cons σ rest ih =>
    cases rest with
    | nil => simp [superpermOfTour_apply]
    | cons τ t =>
      have hmo : maxOverlap (List.ofFn σ) (List.ofFn τ) ≤ n :=
        (maxOverlap_le_left (List.ofFn σ) (List.ofFn τ)).trans_eq List.length_ofFn
      rw [superpermOfTour_apply, List.map_cons, List.map_cons,
        length_collapseOverlap_cons_cons (n := n) (List.ofFn σ) (List.ofFn τ)
          (t.map fun ρ : Equiv.Perm (Fin n) ↦ List.ofFn ρ) List.length_ofFn
          (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact List.length_ofFn),
        ← List.map_cons (f := fun ρ : Equiv.Perm (Fin n) ↦ List.ofFn ρ), ← superpermOfTour_apply,
        ih (List.cons_ne_nil τ t), Optimization.directedPathWeight_cons_cons,
        permEdgeWeight_eq_sub_maxOverlap]
      simp only [List.length_ofFn]; omega

/-- Every Hamiltonian path `P` of `(⊤ : Digraph (Equiv.Perm (Fin n)))` yields a superpermutation
`superpermOfTour n P` of exact length `n + directedPathWeight (permEdgeWeight n) P`. -/
theorem isSuperpermutation_superpermOfTour {n : ℕ} {P : List (Equiv.Perm (Fin n))}
    (hP : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P)
    (hlen : P.length = Fintype.card (Equiv.Perm (Fin n))) :
    IsSuperpermutation (superpermOfTour n P) ∧
      (superpermOfTour n P).length = n + Optimization.directedPathWeight (permEdgeWeight n) P := by
  refine ⟨(isSuperpermutation_iff _).mpr fun p hp ↦ ?_, length_superpermOfTour hP.ne_nil⟩
  have huniv : P.toFinset = Finset.univ :=
    Finset.eq_univ_of_card P.toFinset (by rw [List.toFinset_card_of_nodup hP.nodup, hlen])
  let σ : Equiv.Perm (Fin n) := (permEquivPermList n).symm ⟨p, hp⟩
  have hσ : σ ∈ P := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ σ)
  have hofFn : List.ofFn σ = p := by
    rw [← permEquivPermList_apply n σ, (permEquivPermList n).apply_symm_apply]
  rw [superpermOfTour_apply]
  exact hofFn ▸
    mem_infix_collapseOverlap (List.mem_map_of_mem (f := fun ρ : Equiv.Perm (Fin n) ↦ List.ofFn ρ)
      hσ)

private theorem isDirectedPath_top_of_nodup {V : Type*} {P : List V} (hne : P ≠ [])
    (hnd : P.Nodup) : (⊤ : Digraph V).IsDirectedPath P :=
  ⟨hne, hnd, List.isChain_iff_getElem.mpr fun _ _ ↦ Digraph.top_adj _ _⟩

/-- Every superpermutation `w` on `Fin n` induces a Hamiltonian path `tourOfSuperperm n w` in
`(⊤ : Digraph (Equiv.Perm (Fin n)))` satisfying `n + pathWeight ≤ w.length`. -/
theorem isDirectedPath_tourOfSuperperm {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath (tourOfSuperperm n w) ∧
      (tourOfSuperperm n w).length = Fintype.card (Equiv.Perm (Fin n)) ∧
      n + Optimization.directedPathWeight (permEdgeWeight n) (tourOfSuperperm n w) ≤ w.length := by
  have hmap := map_ofFn_tourOfSuperperm n w
  have hne : tourOfSuperperm n w ≠ [] := fun h ↦
    orderedPerms_ne_nil hw (by rw [← hmap, h, List.map_nil])
  have hnd : (tourOfSuperperm n w).Nodup :=
    (hmap ▸ orderedPerms_nodup n w :
      ((tourOfSuperperm n w).map fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ).Nodup).of_map _
  have hlen : (tourOfSuperperm n w).length = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← List.length_map (f := fun σ : Equiv.Perm (Fin n) ↦ List.ofFn σ), hmap,
      length_orderedPerms hw, card_perm_fin]
  refine ⟨isDirectedPath_top_of_nodup hne hnd, hlen, ?_⟩
  rw [← length_superpermOfTour hne, superpermOfTour_tourOfSuperperm]
  exact length_collapseOverlap_orderedPerms_le hw

/-- For an overlap-tight superpermutation `w`, `tourOfSuperperm n w` reconstructs `w` identically
via `superpermOfTour` and achieves exact length `n + pathWeight = w.length`. -/
theorem tourOfSuperperm_of_isOverlapTight {n : ℕ} {w : List (Fin n)} (hw : IsOverlapTight w) :
    superpermOfTour n (tourOfSuperperm n w) = w ∧
      n + Optimization.directedPathWeight (permEdgeWeight n) (tourOfSuperperm n w) = w.length := by
  have hpath := (isDirectedPath_tourOfSuperperm hw.isSuperpermutation).1
  have heq : superpermOfTour n (tourOfSuperperm n w) = w := by
    rw [superpermOfTour_tourOfSuperperm, collapseOverlap_orderedPerms_eq_of_isOverlapTight hw]
  exact ⟨heq, by rw [← length_superpermOfTour hpath.ne_nil, heq]⟩

private theorem isChain_and_pos_of_ordered {n : ℕ} {w : List (Fin n)} (P : List (List (Fin n)))
    (hP : P ≠ []) (hinf : ∀ s ∈ P, s.length = n ∧ s <:+: w)
    (hpw : P.Pairwise (fun a b ↦ firstPos w a < firstPos w b)) :
    (collapseOverlap P).length + firstPos w (P.head hP) ≤ firstPos w (P.getLast hP) + n ∧
      ((collapseOverlap P).length + firstPos w (P.head hP) = firstPos w (P.getLast hP) + n →
        P.IsChain (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b)) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [collapseOverlap_singleton, List.head_cons, List.getLast_singleton,
        (hinf x (by simp)).1]
      exact ⟨by omega, fun _ ↦ List.isChain_singleton x⟩
    | cons y ys =>
      have hx := hinf x (by simp); have hy := hinf y (by simp)
      have ⟨ih_le, ih_ch⟩ := ih (by simp) (fun z hz ↦ hinf z (by simp [hz]))
        (List.pairwise_cons.mp hpw).2
      have hlt := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hsub := firstPos_lt_sub_maxOverlap hx.2 hy.2 hx.1 hy.1 hlt
      have hmo : maxOverlap x y ≤ n := (maxOverlap_le_left x y).trans_eq hx.1
      rw [length_collapseOverlap_cons_cons x y ys hy.1 (fun z hz ↦ (hinf z (by simp [hz])).1)]
      simp only [List.head_cons, List.getLast_cons (by simp : y :: ys ≠ []), hx.1] at ih_le ih_ch ⊢
      exact ⟨by omega, fun heq ↦ List.isChain_cons_cons.mpr ⟨by omega, ih_ch (by omega)⟩⟩

/-- Every minimal-length superpermutation on `Fin n` is overlap-tight. -/
theorem isOverlapTight_of_min_superpermutation {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w)
    (hmin : ∀ w' : List (Fin n), IsSuperpermutation w' → w.length ≤ w'.length) :
    IsOverlapTight w := by
  have ⟨hpath, hlen, _⟩ := isDirectedPath_tourOfSuperperm hw
  have hsup := (isSuperpermutation_superpermOfTour hpath hlen).1
  rw [superpermOfTour_tourOfSuperperm] at hsup
  have hle := hmin _ hsup
  refine (isOverlapTight_iff w).mpr ⟨hw, fun hP ↦ ?_⟩
  have hinf : ∀ s ∈ orderedPerms n w, s.length = n ∧ s <:+: w := fun s hs ↦
    ⟨(mem_orderedPerms_iff.mp hs).1.length_fin, (mem_orderedPerms_iff.mp hs).2⟩
  have ⟨hbnd, hch⟩ := isChain_and_pos_of_ordered (orderedPerms n w) hP hinf
    (orderedPerms_pairwise_firstPos n w)
  have hlast := firstPos_add_length_le (hinf _ (List.getLast_mem hP)).2
  rw [(hinf _ (List.getLast_mem hP)).1] at hlast
  exact ⟨by omega, by omega, hch (by omega)⟩

/-- A superpermutation on `Fin n` of length at most `n + c` exists if and only if a Hamiltonian path
in `(⊤ : Digraph (Equiv.Perm (Fin n)))` of `permEdgeWeight n`-weight at most `c` exists. -/
theorem exists_superpermutation_length_le_iff_directedPath (n c : ℕ) :
    (∃ w : List (Fin n), IsSuperpermutation w ∧ w.length ≤ n + c) ↔
      (∃ P : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P ∧
        P.length = Fintype.card (Equiv.Perm (Fin n)) ∧
        Optimization.directedPathWeight (permEdgeWeight n) P ≤ c) := by
  refine ⟨fun ⟨w, hw, hlen⟩ ↦ ?_, fun ⟨P, hP, hlen, hwt⟩ ↦ ?_⟩
  · obtain ⟨hP, hPlen, hwt⟩ := isDirectedPath_tourOfSuperperm hw
    exact ⟨tourOfSuperperm n w, hP, hPlen, by omega⟩
  · obtain ⟨hw, hwlen⟩ := isSuperpermutation_superpermOfTour hP hlen
    exact ⟨superpermOfTour n P, hw, by omega⟩

/-- A Hamiltonian path `P` in `(⊤ : Digraph (Equiv.Perm (Fin n)))` minimizes `permEdgeWeight n` if
and only if `superpermOfTour n P` has minimal length among all superpermutations on `Fin n`. -/
theorem min_hamiltonianPath_iff_min_superpermutation {n : ℕ} {P : List (Equiv.Perm (Fin n))}
    (hP : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P)
    (hlen : P.length = Fintype.card (Equiv.Perm (Fin n))) :
    (∀ Q : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath Q →
      Q.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedPathWeight (permEdgeWeight n) P ≤
        Optimization.directedPathWeight (permEdgeWeight n) Q) ↔
      ∀ w : List (Fin n), IsSuperpermutation w → (superpermOfTour n P).length ≤ w.length := by
  have ⟨_, hPlen⟩ := isSuperpermutation_superpermOfTour hP hlen
  refine ⟨fun hmin w hw ↦ ?_, fun hmin Q hQ hQlen ↦ ?_⟩
  · obtain ⟨hQ, hQlen, hQwt⟩ := isDirectedPath_tourOfSuperperm hw
    have := hmin (tourOfSuperperm n w) hQ hQlen; omega
  · obtain ⟨hQsup, hQwlen⟩ := isSuperpermutation_superpermOfTour hQ hQlen
    have := hmin (superpermOfTour n Q) hQsup; omega

/-- A superpermutation `w` on `Fin n` has minimal length if and only if `tourOfSuperperm n w`
reconstructs `w`, has weight `w.length - n`, and minimizes `permEdgeWeight n` among Hamiltonian
paths. -/
theorem min_superpermutation_iff_min_hamiltonianPath {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w) :
    (∀ w' : List (Fin n), IsSuperpermutation w' → w.length ≤ w'.length) ↔
      (superpermOfTour n (tourOfSuperperm n w) = w ∧
        Optimization.directedPathWeight (permEdgeWeight n) (tourOfSuperperm n w) = w.length - n ∧
        ∀ Q : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath Q →
          Q.length = Fintype.card (Equiv.Perm (Fin n)) →
          Optimization.directedPathWeight (permEdgeWeight n) (tourOfSuperperm n w) ≤
            Optimization.directedPathWeight (permEdgeWeight n) Q) := by
  obtain ⟨hP, hPlen, _⟩ := isDirectedPath_tourOfSuperperm hw
  refine ⟨fun hmin ↦ ?_, fun ⟨heq, _, hQmin⟩ ↦ ?_⟩
  · obtain ⟨heq, hwt⟩ :=
      tourOfSuperperm_of_isOverlapTight (isOverlapTight_of_min_superpermutation hw hmin)
    exact ⟨heq, by omega,
      (min_hamiltonianPath_iff_min_superpermutation hP hPlen).mpr (by simpa only [heq] using hmin)⟩
  · simpa only [heq] using (min_hamiltonianPath_iff_min_superpermutation hP hPlen).mp hQmin

/-- A minimal-length superpermutation on `Fin n` exists for every `n`. -/
theorem exists_min_superpermutation (n : ℕ) :
    ∃ w : List (Fin n), IsSuperpermutation w ∧
      ∀ w' : List (Fin n), IsSuperpermutation w' → w.length ≤ w'.length := by
  classical
  have hex : ∃ m : ℕ, ∃ w : List (Fin n), IsSuperpermutation w ∧ w.length = m := by
    obtain ⟨w₀, hw₀, hlen₀⟩ := ashlockTillotson_upper_bound n
    exact ⟨ashlockTillotsonBound n, w₀, hw₀, hlen₀⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  exact ⟨w, hw, fun w' hw' ↦ hlen ▸ Nat.find_min' hex ⟨w', hw', rfl⟩⟩

/-! ### 3. $S_n$ Relabelling Invariance and Vertex-Anchored ATSP Circuit Reduction -/

/-- The word representation of `(1 : Equiv.Perm (Fin n))` is `List.finRange n`. -/
theorem ofFn_one_perm (n : ℕ) : List.ofFn (1 : Equiv.Perm (Fin n)) = List.finRange n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private theorem ofFn_mul_perm (n : ℕ) (ρ σ : Equiv.Perm (Fin n)) :
    List.ofFn (ρ * σ) = (List.ofFn σ).map ρ :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Left-multiplication by `ρ : Equiv.Perm (Fin n)` preserves `permEdgeWeight n`. -/
@[simp] theorem permEdgeWeight_mul_left (n : ℕ) (ρ σ τ : Equiv.Perm (Fin n)) :
    permEdgeWeight n (ρ * σ) (ρ * τ) = permEdgeWeight n σ τ := by
  rw [permEdgeWeight_eq_sub_maxOverlap, permEdgeWeight_eq_sub_maxOverlap, ofFn_mul_perm,
    ofFn_mul_perm, maxOverlap_map_injective ρ.injective]

/-- Left-multiplying all vertices of `P` by `ρ` preserves its `permEdgeWeight n` path weight. -/
theorem directedPathWeight_permEdgeWeight_mul_left (n : ℕ) (ρ : Equiv.Perm (Fin n))
    (P : List (Equiv.Perm (Fin n))) :
    Optimization.directedPathWeight (permEdgeWeight n) (P.map (ρ * ·)) =
      Optimization.directedPathWeight (permEdgeWeight n) P := by
  rw [Optimization.directedPathWeight_map]; simp only [permEdgeWeight_mul_left]

/-- Left-multiplying all vertices of `P` by `ρ` relabels `superpermOfTour n P` by `ρ`. -/
theorem superpermOfTour_mul_left (n : ℕ) (ρ : Equiv.Perm (Fin n))
    (P : List (Equiv.Perm (Fin n))) :
    superpermOfTour n (P.map (ρ * ·)) = (superpermOfTour n P).map ρ := by
  rw [superpermOfTour_apply, superpermOfTour_apply, ← collapseOverlap_map_injective ρ.injective,
    List.map_map, List.map_map]
  congr 2; ext σ : 1; exact ofFn_mul_perm n ρ σ

private theorem isDirectedPath_mul_left {n : ℕ} (ρ : Equiv.Perm (Fin n))
    {P : List (Equiv.Perm (Fin n))} (hP : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P) :
    (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath (P.map (ρ * ·)) :=
  isDirectedPath_top_of_nodup (by simpa using hP.ne_nil) (hP.nodup.map (Equiv.mulLeft ρ).injective)

/-- By $S_n$ relabelling invariance, a Hamiltonian path of weight `c` exists if and only if an
identity-anchored Hamiltonian path of weight `c` exists. -/
theorem exists_directedPath_one_weight_eq_iff_directedPath (n c : ℕ) :
    (∃ P : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P ∧
      P.length = Fintype.card (Equiv.Perm (Fin n)) ∧ P.head? = some 1 ∧
      Optimization.directedPathWeight (permEdgeWeight n) P = c) ↔
    (∃ P : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P ∧
      P.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.directedPathWeight (permEdgeWeight n) P = c) := by
  refine ⟨fun ⟨P, hP, hlen, _, hwt⟩ ↦ ⟨P, hP, hlen, hwt⟩, fun ⟨P, hP, hlen, hwt⟩ ↦ ?_⟩
  let ρ := (P.head hP.ne_nil)⁻¹
  refine ⟨P.map (ρ * ·), isDirectedPath_mul_left ρ hP, by simpa using hlen, ?_,
    by rw [directedPathWeight_permEdgeWeight_mul_left, hwt]⟩
  cases P with | nil => exact absurd rfl hP.ne_nil | cons σ _ => simp [ρ]

/-- Optimality among identity-anchored Hamiltonian paths is equivalent to global optimality among
all Hamiltonian paths under `permEdgeWeight n`. -/
theorem min_directedPath_one_iff_min_directedPath {n : ℕ} {P : List (Equiv.Perm (Fin n))} :
    (∀ Q : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath Q →
      Q.length = Fintype.card (Equiv.Perm (Fin n)) → Q.head? = some 1 →
      Optimization.directedPathWeight (permEdgeWeight n) P ≤
        Optimization.directedPathWeight (permEdgeWeight n) Q) ↔
    (∀ Q : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath Q →
      Q.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedPathWeight (permEdgeWeight n) P ≤
        Optimization.directedPathWeight (permEdgeWeight n) Q) := by
  refine ⟨fun hmin Q hQ hQlen ↦ ?_, fun hmin Q hQ hQlen _ ↦ hmin Q hQ hQlen⟩
  let ρ := (Q.head hQ.ne_nil)⁻¹
  have hhead : (Q.map (ρ * ·)).head? = some 1 := by
    cases Q with | nil => exact absurd rfl hQ.ne_nil | cons σ _ => simp [ρ]
  simpa [directedPathWeight_permEdgeWeight_mul_left] using
    hmin (Q.map (ρ * ·)) (isDirectedPath_mul_left ρ hQ) (by simpa using hQlen) hhead

/-- Asymmetric TSP edge weight on `Equiv.Perm (Fin n)` obtained by zeroing incoming edges to the
identity permutation `1`. -/
noncomputable def atspWeight (n : ℕ) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ :=
  Optimization.zeroIncomingWeight (permEdgeWeight n) 1

/-- Definitional characterization of `atspWeight`. -/
theorem atspWeight_def (n : ℕ) :
    atspWeight n = Optimization.zeroIncomingWeight (permEdgeWeight n) 1 := by rfl

/-- Explicit `if`-characterization of `atspWeight n σ τ`. -/
theorem atspWeight_eq_ite (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    atspWeight n σ τ = if τ = 1 then 0 else permEdgeWeight n σ τ := by
  rw [atspWeight_def]; split_ifs with h
  · subst h; exact Optimization.zeroIncomingWeight_apply_eq (permEdgeWeight n) 1 σ
  · exact Optimization.zeroIncomingWeight_apply_ne (permEdgeWeight n) h σ

/-- Incoming edges to `1` have `atspWeight` equal to `0`. -/
@[simp] theorem atspWeight_apply_one (n : ℕ) (σ : Equiv.Perm (Fin n)) : atspWeight n σ 1 = 0 :=
  Optimization.zeroIncomingWeight_apply_eq (permEdgeWeight n) 1 σ

/-- Edges entering `τ ≠ 1` have `atspWeight` equal to `permEdgeWeight n σ τ`. -/
@[simp] theorem atspWeight_apply_ne {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ ≠ 1)
    (σ : Equiv.Perm (Fin n)) : atspWeight n σ τ = permEdgeWeight n σ τ :=
  Optimization.zeroIncomingWeight_apply_ne (permEdgeWeight n) hτ σ

/-- Every `atspWeight n σ τ` entry is at most `n`. -/
theorem atspWeight_le (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : atspWeight n σ τ ≤ n := by
  rw [atspWeight_eq_ite]; split_ifs; exacts [Nat.zero_le n, permEdgeWeight_le n σ τ]

/-- Rotate a directed tour `C` so that the identity permutation `1` becomes its starting vertex. -/
def pathOfAtspCycle (n : ℕ) (C : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  C.rotate (C.idxOf 1)

/-- Unapplied definitional characterization of `pathOfAtspCycle`. -/
theorem pathOfAtspCycle_def (n : ℕ) : pathOfAtspCycle n = fun C ↦ C.rotate (C.idxOf 1) := by rfl

/-- Evaluation of `pathOfAtspCycle n C` as `C.rotate (C.idxOf 1)`. -/
@[simp] theorem pathOfAtspCycle_apply (n : ℕ) (C : List (Equiv.Perm (Fin n))) :
    pathOfAtspCycle n C = C.rotate (C.idxOf 1) := by rfl

/-- Rotating a Hamiltonian circuit `C` via `pathOfAtspCycle` yields an identity-anchored Hamiltonian
path whose `permEdgeWeight n`-weight equals `C`'s `atspWeight n` circuit weight. -/
theorem isDirectedPath_pathOfAtspCycle {n : ℕ} {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n))) :
    (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath (pathOfAtspCycle n C) ∧
      (pathOfAtspCycle n C).length = Fintype.card (Equiv.Perm (Fin n)) ∧
      (pathOfAtspCycle n C).head? = some 1 ∧
      Optimization.directedPathWeight (permEdgeWeight n) (pathOfAtspCycle n C) =
        Optimization.directedCycleWeight (atspWeight n) C := by
  have huniv : C.toFinset = Finset.univ :=
    Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.nodup, hlen])
  have hk : C.idxOf 1 < C.length :=
    List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ 1))
  have hrot := hC.rotate (C.idxOf 1)
  have hhead : (pathOfAtspCycle n C).head? = some 1 := by
    rw [pathOfAtspCycle_apply, List.rotate_eq_drop_append_take hk.le,
      List.head?_append_of_ne_nil _ (by simp [hk]), List.head?_drop,
      List.getElem?_eq_getElem hk, List.getElem_idxOf hk]
  refine ⟨hrot.isDirectedPath, by simpa [pathOfAtspCycle_apply] using hlen, hhead, ?_⟩
  have hnd_rot : (pathOfAtspCycle n C).Nodup := by simpa [pathOfAtspCycle_apply] using hrot.nodup
  rw [atspWeight_def, ← Optimization.directedCycleWeight_zeroIncomingWeight_of_head_eq
      (permEdgeWeight n) hnd_rot hhead, pathOfAtspCycle_apply,
    Optimization.directedCycleWeight_rotate]

/-- Every Hamiltonian circuit `C` under `atspWeight n` yields a superpermutation of exact length
`n + directedCycleWeight (atspWeight n) C`. -/
theorem isSuperpermutation_superpermOfAtspCycle {n : ℕ} {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n))) :
    IsSuperpermutation (superpermOfTour n (pathOfAtspCycle n C)) ∧
      (superpermOfTour n (pathOfAtspCycle n C)).length =
        n + Optimization.directedCycleWeight (atspWeight n) C := by
  obtain ⟨hP, hPlen, _, hwt⟩ := isDirectedPath_pathOfAtspCycle hC hlen
  obtain ⟨hsup, hsuplen⟩ := isSuperpermutation_superpermOfTour hP hPlen
  exact ⟨hsup, hsuplen.trans (congrArg (n + ·) hwt)⟩

/-- Exact correspondence between Hamiltonian circuits of `(⊤ : Digraph (Equiv.Perm (Fin n)))` of
`atspWeight n`-weight `c` and identity-anchored Hamiltonian paths of `permEdgeWeight n`-weight `c`.
-/
theorem exists_atspCycle_weight_eq_iff_directedPath_one (n c : ℕ) :
    (∃ C : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.directedCycleWeight (atspWeight n) C = c) ↔
    (∃ P : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P ∧
      P.length = Fintype.card (Equiv.Perm (Fin n)) ∧ P.head? = some 1 ∧
      Optimization.directedPathWeight (permEdgeWeight n) P = c) := by
  rw [atspWeight_def]
  exact Optimization.exists_directedCycle_weight_eq_iff_directedPath (permEdgeWeight n) 1 c

private theorem two_le_card_perm_fin {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Fintype.card (Equiv.Perm (Fin n)) := by
  rw [card_perm_fin]; exact Nat.factorial_le hn

/-- For `2 ≤ n`, loopless Hamiltonian circuits of `atspWeight n`-weight `c` correspond to
identity-anchored Hamiltonian paths of `permEdgeWeight n`-weight `c`. -/
theorem exists_atspCycle_loopless_weight_eq_iff_directedPath_one {n : ℕ} (hn : 2 ≤ n) (c : ℕ) :
    (∃ C : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.directedCycleWeight (atspWeight n) C = c) ↔
    (∃ P : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P ∧
      P.length = Fintype.card (Equiv.Perm (Fin n)) ∧ P.head? = some 1 ∧
      Optimization.directedPathWeight (permEdgeWeight n) P = c) := by
  rw [← exists_atspCycle_weight_eq_iff_directedPath_one n c]
  have hcard := two_le_card_perm_fin hn
  exact ⟨fun ⟨C, hC, hlen, hwt⟩ ↦ ⟨C, hC.mono (Digraph.loopless_le _), hlen, hwt⟩,
    fun ⟨C, hC, hlen, hwt⟩ ↦
      ⟨C, (Optimization.isDirectedCycle_top_loopless_iff (hlen ▸ hcard)).mpr hC, hlen, hwt⟩⟩

/-- A superpermutation on `Fin n` of length at most `n + c` exists if and only if a Hamiltonian
circuit under `atspWeight n` of weight at most `c` exists. -/
theorem exists_superpermutation_length_le_iff_atspCycle (n c : ℕ) :
    (∃ w : List (Fin n), IsSuperpermutation w ∧ w.length ≤ n + c) ↔
      (∃ C : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C ∧
        C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
        Optimization.directedCycleWeight (atspWeight n) C ≤ c) := by
  rw [exists_superpermutation_length_le_iff_directedPath]
  refine ⟨fun ⟨P, hP, hlen, hwt⟩ ↦ ?_, fun ⟨C, hC, hlen, hwt⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hClen, hCwt⟩ := (exists_atspCycle_weight_eq_iff_directedPath_one n _).mpr
      ((exists_directedPath_one_weight_eq_iff_directedPath n _).mpr ⟨P, hP, hlen, rfl⟩)
    exact ⟨C, hC, hClen, hCwt.le.trans hwt⟩
  · obtain ⟨hP, hPlen, _, hPwt⟩ := isDirectedPath_pathOfAtspCycle hC hlen
    exact ⟨pathOfAtspCycle n C, hP, hPlen, hPwt.le.trans hwt⟩

/-- A Hamiltonian circuit `C` under `atspWeight n` has minimum weight if and only if
`pathOfAtspCycle n C` minimizes `permEdgeWeight n` among identity-anchored Hamiltonian paths. -/
theorem min_atspCycle_iff_min_directedPath_one {n : ℕ} {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n))) :
    (∀ C' : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C' →
      C'.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedCycleWeight (atspWeight n) C ≤
        Optimization.directedCycleWeight (atspWeight n) C') ↔
    (∀ P : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedPath P →
      P.length = Fintype.card (Equiv.Perm (Fin n)) → P.head? = some 1 →
      Optimization.directedPathWeight (permEdgeWeight n) (pathOfAtspCycle n C) ≤
        Optimization.directedPathWeight (permEdgeWeight n) P) := by
  obtain ⟨_, _, _, hwtC⟩ := isDirectedPath_pathOfAtspCycle hC hlen
  refine ⟨fun hmin P hP hPlen hPhead ↦ ?_, fun hmin C' hC' hC'len ↦ ?_⟩
  · obtain ⟨C', hC', hC'len, hC'wt⟩ :=
      (exists_atspCycle_weight_eq_iff_directedPath_one n _).mpr ⟨P, hP, hPlen, hPhead, rfl⟩
    rw [hwtC, ← hC'wt]; exact hmin C' hC' hC'len
  · obtain ⟨hP', hP'len, hP'head, hP'wt⟩ := isDirectedPath_pathOfAtspCycle hC' hC'len
    rw [← hwtC, ← hP'wt]; exact hmin _ hP' hP'len hP'head

/-- A Hamiltonian circuit `C` under `atspWeight n` has minimum weight if and only if
`superpermOfTour n (pathOfAtspCycle n C)` is a minimal-length superpermutation on `Fin n`. -/
theorem min_atspCycle_iff_min_superpermutation {n : ℕ} {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n))) :
    (∀ C' : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C' →
      C'.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedCycleWeight (atspWeight n) C ≤
        Optimization.directedCycleWeight (atspWeight n) C') ↔
    (∀ w : List (Fin n), IsSuperpermutation w →
      (superpermOfTour n (pathOfAtspCycle n C)).length ≤ w.length) := by
  obtain ⟨hP, hPlen, _, _⟩ := isDirectedPath_pathOfAtspCycle hC hlen
  rw [min_atspCycle_iff_min_directedPath_one hC hlen, min_directedPath_one_iff_min_directedPath,
    min_hamiltonianPath_iff_min_superpermutation hP hPlen]

/-- For `2 ≤ n`, a loopless Hamiltonian circuit `C` minimizes `atspWeight n` if and only if
`superpermOfTour n (pathOfAtspCycle n C)` is a minimal-length superpermutation on `Fin n`. -/
theorem min_atspCycle_loopless_iff_min_superpermutation {n : ℕ} (hn : 2 ≤ n)
    {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n))) :
    (∀ C' : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedCycleWeight (atspWeight n) C ≤
        Optimization.directedCycleWeight (atspWeight n) C') ↔
    (∀ w : List (Fin n), IsSuperpermutation w →
      (superpermOfTour n (pathOfAtspCycle n C)).length ≤ w.length) := by
  have hcard := two_le_card_perm_fin hn
  rw [← min_atspCycle_iff_min_superpermutation (hC.mono (Digraph.loopless_le _)) hlen]
  exact ⟨fun hmin C' hC' hlen' ↦
    hmin C' ((Optimization.isDirectedCycle_top_loopless_iff (hlen' ▸ hcard)).mpr hC') hlen',
    fun hmin C' hC' hlen' ↦ hmin C' (hC'.mono (Digraph.loopless_le _)) hlen'⟩

/-- Every minimal-length superpermutation `w` on `Fin n` induces an identity-anchored minimum-weight
Hamiltonian circuit `C` under `atspWeight n` with `w.length = n + directedCycleWeight C`. -/
theorem exists_min_atspCycle_of_min_superpermutation {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w)
    (hmin : ∀ w' : List (Fin n), IsSuperpermutation w' → w.length ≤ w'.length) :
    ∃ C : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧ C.head? = some 1 ∧
      w.length = n + Optimization.directedCycleWeight (atspWeight n) C ∧
      ∀ C' : List (Equiv.Perm (Fin n)), (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C' →
        C'.length = Fintype.card (Equiv.Perm (Fin n)) →
        Optimization.directedCycleWeight (atspWeight n) C ≤
          Optimization.directedCycleWeight (atspWeight n) C' := by
  obtain ⟨hP, hPlen, _⟩ := isDirectedPath_tourOfSuperperm hw
  obtain ⟨heq, _, _⟩ := (min_superpermutation_iff_min_hamiltonianPath hw).mp hmin
  let ρ := ((tourOfSuperperm n w).head hP.ne_nil)⁻¹
  let C := (tourOfSuperperm n w).map (ρ * ·)
  have hCpath := isDirectedPath_mul_left ρ hP
  have hClen : C.length = Fintype.card (Equiv.Perm (Fin n)) := by simpa [C] using hPlen
  have hChead : C.head? = some 1 := by
    cases h : tourOfSuperperm n w with
    | nil => exact absurd h hP.ne_nil
    | cons σ _ => simp [C, ρ, h]
  have hCcyc : (⊤ : Digraph (Equiv.Perm (Fin n))).IsDirectedCycle C :=
    ⟨hCpath.ne_nil, hCpath.nodup, hCpath.isChain, Digraph.top_adj _ _⟩
  have hCwt : Optimization.directedCycleWeight (atspWeight n) C =
      Optimization.directedPathWeight (permEdgeWeight n) (tourOfSuperperm n w) := by
    rw [atspWeight_def, Optimization.directedCycleWeight_zeroIncomingWeight_of_head_eq
      (permEdgeWeight n) hCpath.nodup hChead, directedPathWeight_permEdgeWeight_mul_left]
  have hwlen : w.length = n + Optimization.directedCycleWeight (atspWeight n) C := by
    rw [hCwt, ← length_superpermOfTour hP.ne_nil, heq]
  refine ⟨C, hCcyc, hClen, hChead, hwlen,
    (min_atspCycle_iff_min_superpermutation hCcyc hClen).mpr fun w' hw' ↦ ?_⟩
  rw [(isSuperpermutation_superpermOfAtspCycle hCcyc hClen).2, ← hwlen]; exact hmin w' hw'

/-! ### 4. Jonker–Volgenant Symmetric TSP Reduction on $2(n!)$ Vertices -/

/-- The Jonker–Volgenant vertex type `Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)` has `2 * n !`
vertices. -/
theorem card_stspVertices (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) = 2 * n ! := by
  rw [Fintype.card_sum, card_perm_fin, two_mul]

/-- Every `atspWeight n` entry lies in `[0, n]`. -/
theorem atspWeight_bounds (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    0 ≤ atspWeight n σ τ ∧ atspWeight n σ τ ≤ n := ⟨Nat.zero_le _, atspWeight_le n σ τ⟩

/-- Jonker–Volgenant symmetric TSP weight on `Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)` associated
to `atspWeight n` with penalty parameters `M` and `K`. -/
noncomputable def stspWeight (n M K : ℕ) :
    (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) →
    (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) → ℕ :=
  Optimization.jvWeight (atspWeight n) M K

/-- Definitional characterization of `stspWeight`. -/
theorem stspWeight_def (n M K : ℕ) :
    stspWeight n M K = Optimization.jvWeight (atspWeight n) M K := by rfl

/-- Symmetry of `stspWeight n M K`. -/
theorem stspWeight_symm (n M K : ℕ) (x y : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) :
    stspWeight n M K x y = stspWeight n M K y x :=
  Optimization.jvWeight_symm (atspWeight n) M K x y

/-- Left-to-right cross-edge weight of `stspWeight n M K`. -/
@[simp] theorem stspWeight_inl_inr (n M K : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    stspWeight n M K (.inl σ) (.inr τ) = if σ = τ then 0 else M + atspWeight n τ σ := by
  rw [stspWeight_def, Optimization.jvWeight_inl_inr]; split_ifs <;> rfl

/-- Right-to-left cross-edge weight of `stspWeight n M K`. -/
@[simp] theorem stspWeight_inr_inl (n M K : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    stspWeight n M K (.inr σ) (.inl τ) = if σ = τ then 0 else M + atspWeight n σ τ := by
  rw [stspWeight_def, Optimization.jvWeight_inr_inl]; split_ifs <;> rfl

/-- Left-to-left same-side edge weight of `stspWeight n M K`. -/
@[simp] theorem stspWeight_inl_inl (n M K : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    stspWeight n M K (.inl σ) (.inl τ) = K :=
  Optimization.jvWeight_inl_inl (atspWeight n) M K σ τ

/-- Right-to-right same-side edge weight of `stspWeight n M K`. -/
@[simp] theorem stspWeight_inr_inr (n M K : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    stspWeight n M K (.inr σ) (.inr τ) = K :=
  Optimization.jvWeight_inr_inr (atspWeight n) M K σ τ

private theorem jv_penalties_fin {n M K : ℕ} (hM : n ! * n < M) (hK : n ! * M + n ! * n < 2 * K) :
    Fintype.card (Equiv.Perm (Fin n)) • n < M ∧
      Fintype.card (Equiv.Perm (Fin n)) • M + Fintype.card (Equiv.Perm (Fin n)) • n < 2 • K := by
  simpa [card_perm_fin, smul_eq_mul] using And.intro hM hK

/-- For `2 ≤ n` and valid Jonker–Volgenant penalties `M, K`, an undirected Hamiltonian cycle on
`Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)` of weight `n ! * M + c` (`c ≤ n ! * n`) exists if and
only if a loopless ATSP circuit of `atspWeight n`-weight `c` exists. -/
theorem stsp_exists_walk_weight_eq_iff {n M K : ℕ} (hn : 2 ≤ n) (hM : n ! * n < M)
    (hK : n ! * M + n ! * n < 2 * K) (a : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) {c : ℕ}
    (hc : c ≤ n ! * n) :
    (∃ p : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk a a,
      p.IsHamiltonianCycle ∧ Optimization.simpleWalkWeight (stspWeight n M K) p = n ! * M + c) ↔
    (∃ C : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.directedCycleWeight (atspWeight n) C = c) := by
  obtain ⟨hM', hK'⟩ := jv_penalties_fin hM hK
  have hc' : c ≤ Fintype.card (Equiv.Perm (Fin n)) • n := by simpa [card_perm_fin, smul_eq_mul]
  simpa [stspWeight_def, card_perm_fin, smul_eq_mul] using
    Optimization.jv_exists_walk_weight_eq_iff (two_le_card_perm_fin hn)
      (fun σ τ _ ↦ atspWeight_bounds n σ τ) hM' hK' a hc'

/-- Every minimum-weight undirected Hamiltonian cycle `p` under `stspWeight n M K` (`2 ≤ n`)
extracts a minimum-weight loopless ATSP circuit `C` and a minimal-length superpermutation of length
`n + directedCycleWeight C`. -/
theorem stsp_min_to_atsp_and_superpermutation {n M K : ℕ} (hn : 2 ≤ n) (hM : n ! * n < M)
    (hK : n ! * M + n ! * n < 2 * K) {a : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)}
    {p : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk a a}
    (hp : p.IsHamiltonianCycle)
    (hmin : ∀ q : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk a a,
      q.IsHamiltonianCycle → Optimization.simpleWalkWeight (stspWeight n M K) p ≤
        Optimization.simpleWalkWeight (stspWeight n M K) q) :
    ∃ C : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.simpleWalkWeight (stspWeight n M K) p =
        n ! * M + Optimization.directedCycleWeight (atspWeight n) C ∧
      (∀ C' : List (Equiv.Perm (Fin n)),
        (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C' →
        C'.length = Fintype.card (Equiv.Perm (Fin n)) →
        Optimization.directedCycleWeight (atspWeight n) C ≤
          Optimization.directedCycleWeight (atspWeight n) C') ∧
      IsSuperpermutation (superpermOfTour n (pathOfAtspCycle n C)) ∧
      (superpermOfTour n (pathOfAtspCycle n C)).length =
        n + Optimization.directedCycleWeight (atspWeight n) C ∧
      ∀ w : List (Fin n), IsSuperpermutation w →
        (superpermOfTour n (pathOfAtspCycle n C)).length ≤ w.length := by
  obtain ⟨hM', hK'⟩ := jv_penalties_fin hM hK
  rw [stspWeight_def] at hmin ⊢
  obtain ⟨C, hC, hlen, hwt, hCmin⟩ := Optimization.jv_directedCycle_min_of_hamiltonianCycle_min
    (two_le_card_perm_fin hn) (fun σ τ _ ↦ atspWeight_bounds n σ τ) hM' hK' hp hmin
  obtain ⟨hsup, hsuplen⟩ :=
    isSuperpermutation_superpermOfAtspCycle (hC.mono (Digraph.loopless_le _)) hlen
  exact ⟨C, hC, hlen, by simpa [card_perm_fin, smul_eq_mul] using hwt, hCmin, hsup, hsuplen,
    (min_atspCycle_loopless_iff_min_superpermutation hn hC hlen).mp hCmin⟩

/-- Lifting a minimum-weight loopless ATSP circuit `C` under `atspWeight n` (`2 ≤ n`) via
`Optimization.jvCycle` yields a globally minimum-weight undirected Hamiltonian cycle. -/
theorem stsp_jvCycle_isMin_of_atsp_isMin {n M K : ℕ} (hn : 2 ≤ n) (hM : n ! * n < M)
    (hK : n ! * M + n ! * n < 2 * K) {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n)))
    (hmin : ∀ C' : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedCycleWeight (atspWeight n) C ≤
        Optimization.directedCycleWeight (atspWeight n) C') :
    let hCtop := hC.mono (Digraph.loopless_le _)
    (Optimization.jvCycle hCtop).IsHamiltonianCycle ∧
      Optimization.simpleWalkWeight (stspWeight n M K) (Optimization.jvCycle hCtop) =
        n ! * M + Optimization.directedCycleWeight (atspWeight n) C ∧
      ∀ ⦃b : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)⦄
        (q : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk b b),
        q.IsHamiltonianCycle →
        Optimization.simpleWalkWeight (stspWeight n M K) (Optimization.jvCycle hCtop) ≤
          Optimization.simpleWalkWeight (stspWeight n M K) q := by
  intro hCtop; obtain ⟨hM', hK'⟩ := jv_penalties_fin hM hK
  obtain ⟨hham, hwt, hqmin⟩ := Optimization.jvCycle_isMin_of_directedCycle_isMin
    (two_le_card_perm_fin hn) (fun σ τ _ ↦ atspWeight_bounds n σ τ) hM' hK' hC hlen hmin
  exact ⟨hham, by rw [stspWeight_def, hwt, card_perm_fin, smul_eq_mul],
    fun b q hq ↦ by simpa [stspWeight_def] using hqmin q hq⟩

/-- Every minimal-length superpermutation `w` on `Fin n` (`2 ≤ n`) induces a globally minimum-weight
undirected Hamiltonian cycle of weight `n ! * M + (w.length - n)` anchored at `Sum.inl 1`. -/
theorem stsp_exists_min_hamiltonianCycle_of_min_superpermutation {n M K : ℕ} (hn : 2 ≤ n)
    (hM : n ! * n < M) (hK : n ! * M + n ! * n < 2 * K) {w : List (Fin n)}
    (hw : IsSuperpermutation w)
    (hmin : ∀ w' : List (Fin n), IsSuperpermutation w' → w.length ≤ w'.length) :
    ∃ p : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk (.inl 1) (.inl 1),
      p.IsHamiltonianCycle ∧
      Optimization.simpleWalkWeight (stspWeight n M K) p = n ! * M + (w.length - n) ∧
      ∀ ⦃b : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)⦄
        (q : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk b b),
        q.IsHamiltonianCycle → Optimization.simpleWalkWeight (stspWeight n M K) p ≤
          Optimization.simpleWalkWeight (stspWeight n M K) q := by
  obtain ⟨C, hCtop, hClen, _, hwlen, hCmin⟩ := exists_min_atspCycle_of_min_superpermutation hw hmin
  have hcard := two_le_card_perm_fin hn
  have hCloop := (Optimization.isDirectedCycle_top_loopless_iff (hClen ▸ hcard)).mpr hCtop
  obtain ⟨hham, hwt, hqmin⟩ := stsp_jvCycle_isMin_of_atsp_isMin hn hM hK hCloop hClen
    fun C' hC' hlen' ↦ hCmin C' (hC'.mono (Digraph.loopless_le _)) hlen'
  let p := (Optimization.jvCycle (hCloop.mono (Digraph.loopless_le _))).rotate
    (.inl 1) (hham.mem_support (.inl 1))
  refine ⟨p, hham.rotate _, ?_, fun b q hq ↦ ?_⟩
  · rw [Optimization.simpleWalkWeight_rotate, hwt]; omega
  · rw [Optimization.simpleWalkWeight_rotate]; exact hqmin q hq

/-- Canonical cross-arc Jonker–Volgenant penalty `n ! * n + 1` for alphabet size `n`. -/
def stspPenaltyM (n : ℕ) : ℕ := n ! * n + 1

/-- Unapplied definitional characterization of `stspPenaltyM`. -/
theorem stspPenaltyM_def : stspPenaltyM = fun n ↦ n ! * n + 1 := by rfl

/-- Evaluation of `stspPenaltyM n`. -/
@[simp] theorem stspPenaltyM_apply (n : ℕ) : stspPenaltyM n = n ! * n + 1 := by rfl

/-- Canonical same-side Jonker–Volgenant penalty `n ! * (n ! * n + 1 + n) + 1`. -/
def stspPenaltyK (n : ℕ) : ℕ := n ! * (n ! * n + 1 + n) + 1

/-- Unapplied definitional characterization of `stspPenaltyK`. -/
theorem stspPenaltyK_def : stspPenaltyK = fun n ↦ n ! * (n ! * n + 1 + n) + 1 := by rfl

/-- Evaluation of `stspPenaltyK n`. -/
@[simp] theorem stspPenaltyK_apply (n : ℕ) : stspPenaltyK n = n ! * (n ! * n + 1 + n) + 1 := by rfl

/-- `stspPenaltyM n` and `stspPenaltyK n` satisfy the Jonker–Volgenant penalty inequalities. -/
theorem stspPenalties_valid (n : ℕ) :
    n ! * n < stspPenaltyM n ∧ n ! * stspPenaltyM n + n ! * n < 2 * stspPenaltyK n := by
  simp only [stspPenaltyM_apply, stspPenaltyK_apply]; exact ⟨Nat.lt_succ_self _, by ring_nf; omega⟩

/-- Symmetric TSP weight on `Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)` with canonical penalties
`stspPenaltyM n` and `stspPenaltyK n`. -/
noncomputable def canonicalStspWeight (n : ℕ) :
    (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) →
    (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) → ℕ :=
  stspWeight n (stspPenaltyM n) (stspPenaltyK n)

/-- Definitional characterization of `canonicalStspWeight`. -/
theorem canonicalStspWeight_def (n : ℕ) :
    canonicalStspWeight n = stspWeight n (stspPenaltyM n) (stspPenaltyK n) := by rfl

/-- Exact tour weight correspondence under `canonicalStspWeight n` (`2 ≤ n`). -/
theorem canonicalStsp_exists_walk_weight_eq_iff {n : ℕ} (hn : 2 ≤ n)
    (a : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) {c : ℕ} (hc : c ≤ n ! * n) :
    (∃ p : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk a a,
      p.IsHamiltonianCycle ∧
      Optimization.simpleWalkWeight (canonicalStspWeight n) p = n ! * stspPenaltyM n + c) ↔
    (∃ C : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.directedCycleWeight (atspWeight n) C = c) := by
  rw [canonicalStspWeight_def]
  exact stsp_exists_walk_weight_eq_iff hn (stspPenalties_valid n).1 (stspPenalties_valid n).2 a hc

/-- Optimality extraction from a minimum-weight undirected Hamiltonian cycle under
`canonicalStspWeight n` (`2 ≤ n`) to a minimum-weight ATSP circuit and minimal superpermutation. -/
theorem canonicalStsp_min_to_atsp_and_superpermutation {n : ℕ} (hn : 2 ≤ n)
    {a : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)}
    {p : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk a a}
    (hp : p.IsHamiltonianCycle)
    (hmin : ∀ q : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk a a,
      q.IsHamiltonianCycle → Optimization.simpleWalkWeight (canonicalStspWeight n) p ≤
        Optimization.simpleWalkWeight (canonicalStspWeight n) q) :
    ∃ C : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C ∧
      C.length = Fintype.card (Equiv.Perm (Fin n)) ∧
      Optimization.simpleWalkWeight (canonicalStspWeight n) p =
        n ! * stspPenaltyM n + Optimization.directedCycleWeight (atspWeight n) C ∧
      (∀ C' : List (Equiv.Perm (Fin n)),
        (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C' →
        C'.length = Fintype.card (Equiv.Perm (Fin n)) →
        Optimization.directedCycleWeight (atspWeight n) C ≤
          Optimization.directedCycleWeight (atspWeight n) C') ∧
      IsSuperpermutation (superpermOfTour n (pathOfAtspCycle n C)) ∧
      (superpermOfTour n (pathOfAtspCycle n C)).length =
        n + Optimization.directedCycleWeight (atspWeight n) C ∧
      ∀ w : List (Fin n), IsSuperpermutation w →
        (superpermOfTour n (pathOfAtspCycle n C)).length ≤ w.length := by
  rw [canonicalStspWeight_def] at hmin ⊢
  exact stsp_min_to_atsp_and_superpermutation hn (stspPenalties_valid n).1
    (stspPenalties_valid n).2 hp hmin

/-- Lifting a minimum-weight loopless ATSP circuit `C` (`2 ≤ n`) via `Optimization.jvCycle` yields
a globally minimum-weight undirected Hamiltonian cycle under `canonicalStspWeight n`. -/
theorem canonicalStsp_jvCycle_isMin_of_atsp_isMin {n : ℕ} (hn : 2 ≤ n)
    {C : List (Equiv.Perm (Fin n))}
    (hC : (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Equiv.Perm (Fin n)))
    (hmin : ∀ C' : List (Equiv.Perm (Fin n)),
      (⊤ : Digraph (Equiv.Perm (Fin n))).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card (Equiv.Perm (Fin n)) →
      Optimization.directedCycleWeight (atspWeight n) C ≤
        Optimization.directedCycleWeight (atspWeight n) C') :
    let hCtop := hC.mono (Digraph.loopless_le _)
    (Optimization.jvCycle hCtop).IsHamiltonianCycle ∧
      Optimization.simpleWalkWeight (canonicalStspWeight n) (Optimization.jvCycle hCtop) =
        n ! * stspPenaltyM n + Optimization.directedCycleWeight (atspWeight n) C ∧
      ∀ ⦃b : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)⦄
        (q : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk b b),
        q.IsHamiltonianCycle →
        Optimization.simpleWalkWeight (canonicalStspWeight n) (Optimization.jvCycle hCtop) ≤
          Optimization.simpleWalkWeight (canonicalStspWeight n) q := by
  rw [canonicalStspWeight_def]
  exact stsp_jvCycle_isMin_of_atsp_isMin hn (stspPenalties_valid n).1
    (stspPenalties_valid n).2 hC hlen hmin

/-- Every minimal-length superpermutation `w` on `Fin n` (`2 ≤ n`) lifts to a globally
minimum-weight undirected Hamiltonian cycle under `canonicalStspWeight n`. -/
theorem canonicalStsp_exists_min_hamiltonianCycle_of_min_superpermutation {n : ℕ} (hn : 2 ≤ n)
    {w : List (Fin n)} (hw : IsSuperpermutation w)
    (hmin : ∀ w' : List (Fin n), IsSuperpermutation w' → w.length ≤ w'.length) :
    ∃ p : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk (.inl 1) (.inl 1),
      p.IsHamiltonianCycle ∧
      Optimization.simpleWalkWeight (canonicalStspWeight n) p =
        n ! * stspPenaltyM n + (w.length - n) ∧
      ∀ ⦃b : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)⦄
        (q : (⊤ : SimpleGraph (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))).Walk b b),
        q.IsHamiltonianCycle → Optimization.simpleWalkWeight (canonicalStspWeight n) p ≤
          Optimization.simpleWalkWeight (canonicalStspWeight n) q := by
  rw [canonicalStspWeight_def]
  exact stsp_exists_min_hamiltonianCycle_of_min_superpermutation hn (stspPenalties_valid n).1
    (stspPenalties_valid n).2 hw hmin

private theorem min_length_fin2 {w : List (Fin 2)} (hw : IsSuperpermutation w) : 3 ≤ w.length := by
  have hp₁ : IsPermList ([0, 1] : List (Fin 2)) := by rw [isPermList_iff]; decide
  have hp₂ : IsPermList ([1, 0] : List (Fin 2)) := by rw [isPermList_iff]; decide
  have h1 := hw.infix hp₁; have h2 := hw.infix hp₂
  have hne : firstPos w ([0, 1] : List (Fin 2)) ≠ firstPos w ([1, 0] : List (Fin 2)) :=
    fun heq ↦ by have := firstPos_inj_of_infix h1 h2 rfl heq; simp at this
  have hb1 := firstPos_add_length_le h1; have hb2 := firstPos_add_length_le h2
  simp only [List.length_cons, List.length_nil] at hb1 hb2; omega

/-- Concrete non-vacuity verification on `Fin 2` (`4` symmetric TSP vertices): the minimal
superpermutation length `3` realizes a globally minimum-weight undirected Hamiltonian cycle of
weight `11` under `canonicalStspWeight 2`. -/
theorem canonicalStsp_fin2_nonvacuity :
    Fintype.card (Equiv.Perm (Fin 2) ⊕ Equiv.Perm (Fin 2)) = 4 ∧
      ∃ p : (⊤ : SimpleGraph (Equiv.Perm (Fin 2) ⊕ Equiv.Perm (Fin 2))).Walk (.inl 1) (.inl 1),
        p.IsHamiltonianCycle ∧ Optimization.simpleWalkWeight (canonicalStspWeight 2) p = 11 ∧
        ∀ ⦃b : Equiv.Perm (Fin 2) ⊕ Equiv.Perm (Fin 2)⦄
          (q : (⊤ : SimpleGraph (Equiv.Perm (Fin 2) ⊕ Equiv.Perm (Fin 2))).Walk b b),
          q.IsHamiltonianCycle → 11 ≤ Optimization.simpleWalkWeight (canonicalStspWeight 2) q := by
  have hcard : Fintype.card (Equiv.Perm (Fin 2) ⊕ Equiv.Perm (Fin 2)) = 4 := by
    rw [card_stspVertices]; rfl
  have hw := isSuperpermutation_palindromicSuperperm 2
  have hlen : (palindromicSuperperm 2).length = 3 := by
    rw [length_palindromicSuperperm, ashlockTillotsonBound_two]
  obtain ⟨p, hp, hwt, hpmin⟩ := canonicalStsp_exists_min_hamiltonianCycle_of_min_superpermutation
    (le_refl 2) hw (fun w' hw' ↦ hlen ▸ min_length_fin2 hw')
  have h11 : Optimization.simpleWalkWeight (canonicalStspWeight 2) p = 11 := by
    rw [hwt, hlen, stspPenaltyM_apply]; rfl
  exact ⟨hcard, p, hp, h11, fun b q hq ↦ h11 ▸ hpmin q hq⟩

end Papers.arxiv_1408_5108
