module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1409_6142.CyclicallyOrbital
public import Papers.arxiv_1409_6142.ConcreteAutomata

/-!
# Main Theorems: Orbit-Tree Branches, Infinite-Order Elements, and Burnside Non-Generation

This module completes the formalization of Klimann–Picantin–Savchuk (`arXiv:1409.6142v1`):

1. **Bounded 2-block finiteness**: Using the orbital splicing construction from Proposition 26
   (`Mealy.IsReversible.exists_equiv_isOrbital`), every non-empty word induces the same tree
   automorphism as an orbital word whose connected component has size at most `3^(d + N)` (by
   Proposition 24), so `A.generatedSemigroup` and hence `A.generatedGroup hInv` are finite
   directly by Proposition 2 under standard Lean axioms alone
   (`Mealy.IsReversible.finite_generatedGroup_of_twoBlockSup_eq_coe`).
2. **Corollary 27**: If a connected 3-state invertible-reversible Mealy automaton `A` generates an
   infinite group, then `𝔱(A)` admits a unique `e₂`-liftable branch labeled either `3^ω`
   (`cd(A) = ⊤`) or `3^d 2^ω` (`0 < cd(A) = d < ∞`).
3. **Theorem 29 and Theorem 1**: Every non-empty cyclically orbital word over a connected 3-state
   invertible-reversible Mealy automaton generating an infinite group induces an element of
   infinite order, so no connected 3-state invertible-reversible Mealy automaton can generate an
   infinite Burnside group.
4. **Remark 28 and Figures 1–2**: Classification of disconnected 3-state invertible-reversible
   Mealy automata, concrete verification on `figDiscAutomaton` (Figure 2) and `figConnAutomaton`
   (Figure 1, showing `[0, 1, 2]` (`xyz`) is cyclically orbital of infinite order), and the
   `figConnAutomaton` `[0, 0, 0]` counterexample to the literal length-`cd(A)` wording in
   Definition 19.

## Main declarations

* `Papers.«arxiv-1409.6142».Mealy.IsReversible.finite_generatedGroup_of_twoBlockSup_eq_coe`
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.exists_branch_of_infinite_generatedGroup`
  (Corollary 27)
* `Papers.«arxiv-1409.6142».Mealy.IsReversible` +
  `.not_isOfFinOrder_of_isCyclicallyOrbital_of_twoBlockSup_eq_top`
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.exists_infinite_order_of_infinite_generatedGroup`
  (Theorem 29)
* `Papers.«arxiv-1409.6142».IsBurnsideGroup`,
  `Papers.«arxiv-1409.6142».Mealy.IsReversible` +
  `.connected_threeState_cannot_generate_infinite_burnsideGroup` (Theorem 1)
* `Papers.«arxiv-1409.6142».Mealy.IsReversible.disconnected_threeState_dichotomy`,
  `Papers.«arxiv-1409.6142».remarkDisconnected_figDiscAutomaton` (Remark 28)
* `Papers.«arxiv-1409.6142».figConnAutomaton_satisfies_hypotheses`,
  `Papers.«arxiv-1409.6142».isCyclicallyOrbital_figConn_012`,
  `Papers.«arxiv-1409.6142».not_isOfFinOrder_figConn_012`,
  `Papers.«arxiv-1409.6142».erratum_defOrbital_counterexample_figConn_000`

## Source correspondence

* `arXiv:1409.6142v1`: Theorem 1, Corollary 27, Remark 28, Theorem 29, and concluding remark on
  Figure 1 (`3statenonBurnside.tex:1799`).

## Formalization notes

* `arXiv:1409.6142v1`, Definition 19 (`3statenonBurnside.tex:1515-1516`), writes length `cd(A)`
  instead of `cd(A) + 1`; disproved under all standing assumptions by
  `erratum_defOrbital_counterexample_figConn_000` and sharply repaired in
  `Mealy.IsReversible.isOrbital_iff_forall_factor`.
* All declarations in this module—including bounded 2-block finiteness, Corollary 27, Theorem 29,
  and Theorem 1—are proved solely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), avoiding Zelmanov's Restricted Burnside Theorem via the orbital equivalence
  `Mealy.IsReversible.exists_equiv_isOrbital` together with Proposition 24 and Proposition 2.
-/

public section

namespace Papers.arxiv_1409_6142

/-- A group is a *Burnside group* if it is finitely generated and all its elements have finite
order. -/
def IsBurnsideGroup (G : Type*) [Group G] : Prop :=
  Group.FG G ∧ ∀ g : G, IsOfFinOrder g

/-- Unfolding equation for `IsBurnsideGroup`. -/
theorem isBurnsideGroup_def (G : Type*) [Group G] :
    IsBurnsideGroup G = (Group.FG G ∧ ∀ g : G, IsOfFinOrder g) := by rfl

/-- Characterization of `IsBurnsideGroup`. -/
@[grind =] theorem isBurnsideGroup_iff (G : Type*) [Group G] :
    IsBurnsideGroup G ↔ Group.FG G ∧ ∀ g : G, IsOfFinOrder g := by rfl

namespace Mealy

variable {Q X : Type*}

/-! ### 1. Finiteness Under Bounded 2-Blocks via Orbital Equivalence -/

/-- If `0 < cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = N` for a 3-state
invertible-reversible Mealy automaton `A`, then `A` generates a finite group. -/
theorem IsReversible.finite_generatedGroup_of_twoBlockSup_eq_coe [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3)
    {d N : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d)
    (hRed : A.HasReductionEdge d) (hSup : A.twoBlockSup = (N : ℕ∞)) :
    Finite (A.generatedGroup hInv) := by
  rw [A.finite_generatedGroup_iff_finite_generatedSemigroup hInv]
  let B₀ : ℕ := Nat.card Q ^ (d + N)
  let Idx := Σ (k : Fin (B₀ + 1)), Mealy (Fin k.1) X × Fin k.1
  have _ : Finite Idx := by
    have _ : ∀ k : Fin (B₀ + 1), Finite (Mealy (Fin k.1) X) := fun k ↦
      Finite.of_equiv ((X → Fin k.1 → Fin k.1) × (Fin k.1 → X → X))
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun M ↦ ⟨M.δ, M.ρ⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    infer_instance
  refine (Set.finite_range fun p : Idx ↦
      (p.2.1.prodState p.2.2 : Function.End (List X))).subset fun f hf ↦ ?_
  obtain ⟨w, hw_ne, rfl⟩ := A.mem_generatedSemigroup_iff.mp hf
  obtain ⟨w', _, htree, hsz⟩ :=
    hRev.exists_equiv_isOrbital hInv hCard hd hd_pos hRed hSup hw_ne
  let C := A.wordComponent w'
  have _ : Finite (List.Vector Q w'.length) :=
    Finite.of_equiv _ (Equiv.vectorEquivFin Q w'.length).symm
  have _ : Finite C.supp := Subtype.finite
  let e : C.supp ≃ Fin (Nat.card C.supp) := Finite.equivFinOfCardEq rfl
  let M : Mealy (Fin (Nat.card C.supp)) X :=
    { δ := fun i q ↦ e ⟨(A.pow w'.length).δ i (e.symm q).1,
        (A.pow w'.length).δ_mem_supp_of_mem_supp (e.symm q).2 i⟩
      ρ := fun q ↦ (A.pow w'.length).ρ (e.symm q).1 }
  have hM_prod : ∀ (x : C.supp) (s : List X),
      M.prodState (e x) s = (A.pow w'.length).prodState x.1 s := fun x s ↦ by
    induction s generalizing x with
    | nil => simp
    | cons i s ih =>
      rw [prodState_cons, prodState_cons]
      have hρ : M.ρ (e x) i = (A.pow w'.length).ρ x.1 i :=
        congrArg (fun z : C.supp ↦ (A.pow w'.length).ρ z.1 i) (e.symm_apply_apply x)
      have hδ : M.δ i (e x) = e ⟨(A.pow w'.length).δ i x.1,
          (A.pow w'.length).δ_mem_supp_of_mem_supp x.2 i⟩ :=
        congrArg (fun z : C.supp ↦ e ⟨(A.pow w'.length).δ i z.1,
          (A.pow w'.length).δ_mem_supp_of_mem_supp z.2 i⟩) (e.symm_apply_apply x)
      rw [hρ, hδ, ih]
  let wC : C.supp := ⟨vecOfList w', by
    dsimp only [C]
    rw [A.wordComponent_apply]
    exact (A.pow w'.length).self_mem_supp_componentOf _⟩
  have hcard_le : Nat.card C.supp ≤ B₀ := by
    dsimp only [C, B₀]
    rw [← A.wordComponentSize_apply w']
    exact hsz
  refine ⟨⟨⟨Nat.card C.supp, Nat.lt_succ_of_le hcard_le⟩, (M, e wC)⟩, funext fun s ↦ ?_⟩
  change M.prodState (e wC) s = A.prodWord w s
  rw [hM_prod wC s]
  dsimp only [wC]
  rw [pow_prodState_apply, toList_vecOfList]
  exact congrFun ((A.wordToTreeAut_eq_iff hInv).mp htree) s

/-! ### 2. Corollary 27: Infinite Group Implies `3^ω` or `3^d 2^ω` Branch -/

/-- If a connected 3-state invertible-reversible Mealy automaton `A` generates an infinite group
and has finite connection degree `d`, then `0 < d`, `A.HasReductionEdge d`, and
`A.twoBlockSup = ⊤`. -/
theorem IsReversible.twoBlockSup_eq_top_of_infinite_generatedGroup [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hConn : A.IsConnected)
    (hCard : Nat.card Q = 3) (hInf : Infinite (A.generatedGroup hInv))
    {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) :
    0 < d ∧ A.HasReductionEdge d ∧ A.twoBlockSup = ⊤ := by
  have hconn1 : (A.pow 1).IsConnected := A.isConnected_pow_one_iff.mpr hConn
  have hd_pos : 0 < d := by
    have hle : ((1 : ℕ) : ℕ∞) ≤ A.connectionDegree := by
      simpa using A.le_connectionDegree_iff.mpr hconn1
    rw [hd, Nat.cast_le] at hle
    exact hle
  have hRed : A.HasReductionEdge d := by
    by_contra hNo
    have _ : Finite (A.generatedGroup hInv) :=
      hRev.finite_generatedGroup_of_not_hasReductionEdge hInv hCard hd hNo
    exact not_finite (A.generatedGroup hInv)
  have hSup : A.twoBlockSup = ⊤ := by
    cases h : A.twoBlockSup with
    | top => rfl
    | coe N =>
      have _ : Finite (A.generatedGroup hInv) :=
        hRev.finite_generatedGroup_of_twoBlockSup_eq_coe hInv hCard hd hd_pos hRed h
      exact absurd (not_finite (A.generatedGroup hInv)) (not_false)
  exact ⟨hd_pos, hRed, hSup⟩

/-- Branch dichotomy for an infinite group generated by a connected 3-state invertible-reversible
Mealy automaton `A`: either `A.connectionDegree = ⊤` (with a unique branch labeled `3^ω`) or
`0 < cd(A) = d < ∞` with a reduction edge `e₂` and `𝔱(A)` admits a unique `e₂`-liftable branch
labeled `3^d 2^ω`. -/
theorem IsReversible.exists_branch_of_infinite_generatedGroup [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hConn : A.IsConnected)
    (hCard : Nat.card Q = 3) (hInf : Infinite (A.generatedGroup hInv)) :
    (A.connectionDegree = ⊤ ∧
        ∃! b : A.OrbitInfPath, b.IsBranch ∧ ∀ k : ℕ, b.labels k = 3) ∨
      (∃ (d : ℕ), 0 < d ∧ A.connectionDegree = (d : ℕ∞) ∧
        ∃ hRed : A.HasReductionEdge d,
          ∃! b : A.OrbitInfPath,
            b.IsBranch ∧ A.IsE2LiftableBranch d hRed b ∧
              ∀ k : ℕ, b.labels k = if k < d then 3 else 2) := by
  cases hd : A.connectionDegree with
  | top =>
    refine Or.inl ⟨rfl, ?_⟩
    have _ : Nonempty Q := hConn.nonempty
    let b := A.branchOfStream (fun _ ↦ Classical.arbitrary Q)
    have hb_branch : b.IsBranch := A.isBranch_branchOfStream _
    have hb_lvl : b.level = 0 := (b.isBranch_iff_level_eq_zero).mp hb_branch
    have hb_lab : ∀ k : ℕ, b.labels k = 3 := fun k ↦ by
      have hck : (A.pow (k + 1)).IsConnected := A.connectionDegree_eq_top_iff.mp hd (k + 1)
      rw [OrbitInfPath.labels_apply, A.label_eq_card_of_level_lt hck, hCard]
      rw [b.edges_level k, hb_lvl, zero_add]
      exact Nat.lt_succ_self k
    refine ⟨b, ⟨hb_branch, hb_lab⟩, fun b' ⟨hb'_branch, _⟩ ↦ OrbitInfPath.ext (funext fun k ↦ ?_)⟩
    have hck : (A.pow (k + 1)).IsConnected := A.connectionDegree_eq_top_iff.mp hd (k + 1)
    obtain ⟨_, _, huniq⟩ := A.existsUnique_edge_of_lt_isConnected hck (Nat.lt_succ_self k)
    have h1 : (b'.edges k).level = k := by
      rw [b'.edges_level k, (b'.isBranch_iff_level_eq_zero).mp hb'_branch, zero_add]
    have h2 : (b.edges k).level = k := by
      rw [b.edges_level k, hb_lvl, zero_add]
    exact (huniq _ h1).trans (huniq _ h2).symm
  | coe d =>
    obtain ⟨hd_pos, hRed, hSup⟩ :=
      hRev.twoBlockSup_eq_top_of_infinite_generatedGroup hInv hConn hCard hInf hd
    obtain ⟨b, ⟨hb_branch, hb_lab⟩, hb_uniq⟩ :=
      exists_branch_three_two_omega_of_twoBlockSup_eq_top hCard hRev hd hSup
    have hb_e2 : A.IsE2LiftableBranch d hRed b := by
      rw [A.isE2LiftableBranch_iff]
      refine ⟨hb_branch, fun n hdn ↦ ?_⟩
      have hnlvl : (b.edges n).level = n := by
        rw [b.edges_level n, (b.isBranch_iff_level_eq_zero).mp hb_branch, zero_add]
      have hnlab : (b.edges n).label = 2 := by
        rw [← OrbitInfPath.labels_apply, hb_lab n]
        exact ite_eq_right fun hlt ↦ absurd hlt (by omega)
      rcases hRev.isLiftableTo_reductionEdge_or_minorEdge hCard hd hRed
          (by rw [hnlvl]; exact hdn) with ⟨h2, _⟩ | ⟨h1, _⟩
      · exact h2
      · have hle := hRev.label_le_of_isLiftableTo h1
        rw [A.minorEdge_label hRev hCard hd hRed, hnlab] at hle
        omega
    exact Or.inr ⟨d, hd_pos, rfl, hRed, b, ⟨hb_branch, hb_e2, hb_lab⟩,
      fun b' ⟨hb'b, _, hb'l⟩ ↦ hb_uniq b' ⟨hb'b, hb'l⟩⟩

/-! ### 3. Infinite Order of Cyclically Orbital Words and Theorem 29 -/

/-- Exact connected-component size `3^d * 2^(w.length - d)` of an orbital word `w` of length
`≥ d` when `twoBlockSup = ⊤`. -/
theorem IsReversible.wordComponentSize_of_isOrbital_of_twoBlockSup_eq_top [Finite Q]
    {A : Mealy Q X} (hRev : A.IsReversible) (hCard : Nat.card Q = 3)
    {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = ⊤) {w : List Q} (hw : A.IsOrbital d hRed w) (hlen : d ≤ w.length) :
    A.wordComponentSize w = 3 ^ d * 2 ^ (w.length - d) := by
  rcases eq_or_ne w [] with rfl | hw_ne
  · have hd0 : d = 0 := by simpa using hlen
    subst hd0
    simp
  obtain ⟨b, ⟨hb_branch, hb_lab⟩, _⟩ :=
    exists_branch_three_two_omega_of_twoBlockSup_eq_top hCard hRev hd hSup
  have hb_size : ∀ k : ℕ,
      Nat.card (b.edges k).dst.supp =
        if k < d then 3 ^ (k + 1) else 3 ^ d * 2 ^ (k + 1 - d) := fun k ↦ by
    induction k with
    | zero =>
      have hsrc_eq : (b.edges 0).initVertex = A.orbitRoot :=
        (OrbitInfPath.start_def b).symm.trans (b.isBranch_iff.mp hb_branch)
      have hsrc_card : Nat.card (b.edges 0).src.supp = 1 := by
        have h1 : Nat.card (b.edges 0).initVertex.comp.supp = Nat.card A.orbitRoot.comp.supp :=
          congrArg (fun V : A.OrbitVertex ↦ Nat.card V.comp.supp) hsrc_eq
        rw [OrbitEdge.initVertex_def, A.natCard_orbitRoot_supp] at h1
        exact h1
      rw [hRev.natCard_dst_eq_mul_label, hsrc_card, one_mul, ← OrbitInfPath.labels_apply, hb_lab 0]
      by_cases hd0 : 0 < d
      · simp [hd0]
      · have h0 : d = 0 := by omega
        subst h0; simp
    | succ k ih =>
      have hsrc_eq : (b.edges (k + 1)).initVertex = (b.edges k).termVertex := (b.adj k).symm
      have hsrc_card : Nat.card (b.edges (k + 1)).src.supp = Nat.card (b.edges k).dst.supp := by
        have h1 := congrArg (fun V : A.OrbitVertex ↦ Nat.card V.comp.supp) hsrc_eq
        rw [OrbitEdge.initVertex_def, OrbitEdge.termVertex_def] at h1
        exact h1
      rw [hRev.natCard_dst_eq_mul_label, hsrc_card, ih, ← OrbitInfPath.labels_apply, hb_lab (k + 1)]
      by_cases hk1 : k < d <;> by_cases hk2 : k + 1 < d
      · simp [hk1, hk2, pow_succ]
      · have hkd : d = k + 1 := by omega
        subst hkd; simp
      · omega
      · have hexp : k + 1 + 1 - d = (k + 1 - d) + 1 := by omega
        simp [hk1, hk2, hexp, pow_succ, mul_assoc]
  let p := A.pathOfWord w
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw_ne
  have hp_len : p.edges.length = w.length := A.length_pathOfWord w
  have hp_ne : p.edges ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpe : p.edges[w.length - 1]'(by rw [hp_len]; omega) = b.edges (w.length - 1) :=
    hRev.isE2LiftableFinPath_eq_branch_of_labels hCard hd hRed ((A.isOrbital_iff d hRed w).mp hw)
      hb_branch (fun n hdn ↦ by
        rw [hb_lab n]
        exact ite_eq_right fun hlt ↦ absurd hlt (by omega))
      (by rw [hp_len]; omega)
  have hterm : p.termVertex = (p.edges[w.length - 1]'(by rw [hp_len]; omega)).termVertex := by
    rw [OrbitFinPath.termVertex_def, List.getLast?_eq_some_getLast hp_ne, Option.elim_some,
      List.getLast_eq_getElem hp_ne]
    congr 2; omega
  have hcard_eq : A.wordComponentSize w = Nat.card (b.edges (w.length - 1)).dst.supp := by
    have h1 := congrArg (fun V : A.OrbitVertex ↦ Nat.card V.comp.supp)
      ((A.termVertex_pathOfWord w).symm.trans hterm)
    rw [hpe] at h1
    dsimp only at h1
    rw [OrbitEdge.termVertex_def] at h1
    dsimp only at h1
    rwa [A.wordComponentSize_apply]
  by_cases hlt : w.length - 1 < d
  · rw [hcard_eq, hb_size (w.length - 1), ite_eq_left hlt,
      show w.length - 1 + 1 = d by omega, show w.length - d = 0 by omega, pow_zero, mul_one]
  · rw [hcard_eq, hb_size (w.length - 1), ite_eq_right hlt, Nat.sub_add_cancel hw_pos]

/-- When `cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = ⊤`, every non-empty cyclically
orbital word `u` induces an element `u_*` of infinite order. -/
theorem IsReversible.not_isOfFinOrder_of_isCyclicallyOrbital_of_twoBlockSup_eq_top
    [Finite Q] [Finite X] {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) (hSup : A.twoBlockSup = ⊤)
    {u : List Q} (hu : u ≠ []) (hcyc : A.IsCyclicallyOrbital d hRed u) :
    ¬ IsOfFinOrder (A.wordToTreeAut hInv u) := by
  rw [A.isOfFinOrder_wordToTreeAut_iff_bounded_wordComponentSize hInv hRev u]
  rintro ⟨B, hB⟩
  let n : ℕ := d + B + 1
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  have hlen : d + B + 1 ≤ (wordPow u n).length := by
    rw [length_wordPow]
    exact Nat.le_mul_of_pos_right n hu_pos
  have hsz := hRev.wordComponentSize_of_isOrbital_of_twoBlockSup_eq_top hCard hd hRed hSup
    ((A.isCyclicallyOrbital_iff d hRed u).mp hcyc n) (by omega)
  have hpow1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by omega)
  have hpow2 : B + 1 < 2 ^ ((wordPow u n).length - d) :=
    lt_of_lt_of_le (B + 1).lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hle_B := hB n
  rw [hsz] at hle_B
  have hle_mul : 2 ^ ((wordPow u n).length - d) ≤ 3 ^ d * 2 ^ ((wordPow u n).length - d) :=
    Nat.le_mul_of_pos_left _ hpow1
  omega

/-- When a connected 3-state invertible-reversible Mealy automaton `A` generates an infinite group
and has finite connection degree `d`, every non-empty cyclically orbital word induces an element of
infinite order. -/
theorem IsReversible.not_isOfFinOrder_of_isCyclicallyOrbital_of_infinite_generatedGroup
    [Finite Q] [Finite X] {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible)
    (hConn : A.IsConnected) (hCard : Nat.card Q = 3) (hInf : Infinite (A.generatedGroup hInv))
    {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    {u : List Q} (hu : u ≠ []) (hcyc : A.IsCyclicallyOrbital d hRed u) :
    ¬ IsOfFinOrder (A.wordToTreeAut hInv u) :=
  let ⟨_, _, hSup⟩ := hRev.twoBlockSup_eq_top_of_infinite_generatedGroup hInv hConn hCard hInf hd
  hRev.not_isOfFinOrder_of_isCyclicallyOrbital_of_twoBlockSup_eq_top hInv hCard hd hRed hSup hu hcyc

/-- Any infinite group generated by a connected 3-state invertible-reversible Mealy automaton
admits an element of infinite order. -/
theorem IsReversible.exists_infinite_order_of_infinite_generatedGroup [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hConn : A.IsConnected)
    (hCard : Nat.card Q = 3) (hInf : Infinite (A.generatedGroup hInv)) :
    ∃ g : A.generatedGroup hInv, ¬ IsOfFinOrder g := by
  have hsub : ∀ {w : List Q}, ¬ IsOfFinOrder (A.wordToTreeAut hInv w) →
      ∃ g : A.generatedGroup hInv, ¬ IsOfFinOrder g := fun {w} hw ↦
    ⟨⟨A.wordToTreeAut hInv w, A.wordToTreeAut_mem_generatedGroup hInv w⟩, fun hfin ↦ by
      obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      exact hw (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, congrArg Subtype.val hgk⟩)⟩
  cases hd : A.connectionDegree with
  | top =>
    obtain ⟨q₀⟩ := hConn.nonempty
    exact hsub (hRev.not_isOfFinOrder_of_connectionDegree_eq_top hInv (by omega) hd
      (List.cons_ne_nil q₀ []))
  | coe d =>
    obtain ⟨hd_pos, hRed, hSup⟩ :=
      hRev.twoBlockSup_eq_top_of_infinite_generatedGroup hInv hConn hCard hInf hd
    obtain ⟨c, hc_ne, hc_cyc⟩ := hRev.exists_cyclicallyOrbital hCard hd hd_pos hRed
    exact hsub (hRev.not_isOfFinOrder_of_isCyclicallyOrbital_of_twoBlockSup_eq_top hInv hCard hd
      hRed hSup hc_ne hc_cyc)

/-! ### 4. Theorem 1: Connected 3-State Burnside Non-Generation -/

/-- If every element of the group generated by a connected 3-state invertible-reversible Mealy
automaton `A` has finite order, then `A` generates a finite group. -/
theorem IsReversible.connected_threeState_finite_of_forall_isOfFinOrder
    [Finite Q] [Finite X] {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible)
    (hConn : A.IsConnected) (hCard : Nat.card Q = 3)
    (hTor : ∀ g : A.generatedGroup hInv, IsOfFinOrder g) :
    Finite (A.generatedGroup hInv) := by
  by_contra hnot
  have _ : Infinite (A.generatedGroup hInv) := not_finite_iff_infinite.mp hnot
  obtain ⟨g, hg⟩ := hRev.exists_infinite_order_of_infinite_generatedGroup hInv hConn hCard
    ‹Infinite (A.generatedGroup hInv)›
  exact hg (hTor g)

/-- No connected 3-state invertible-reversible Mealy automaton can generate an infinite Burnside
group. -/
theorem IsReversible.connected_threeState_cannot_generate_infinite_burnsideGroup
    [Finite Q] [Finite X] {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible)
    (hConn : A.IsConnected) (hCard : Nat.card Q = 3) :
    ¬ (Infinite (A.generatedGroup hInv) ∧ IsBurnsideGroup (A.generatedGroup hInv)) := by
  rintro ⟨_, hBurn⟩
  obtain ⟨g, hg⟩ := hRev.exists_infinite_order_of_infinite_generatedGroup hInv hConn hCard
    ‹Infinite (A.generatedGroup hInv)›
  exact hg ((isBurnsideGroup_iff _).mp hBurn |>.2 g)

/-! ### 5. Remark 28: Disconnected 3-State Reversible Automata -/

/-- Component dichotomy for disconnected 3-state invertible-reversible Mealy automata: either `3`
connected components each of cardinality `1` (generating a finite group), or `2` connected
components of cardinalities `1` and `2`. -/
theorem IsReversible.disconnected_threeState_dichotomy [Finite Q] [Finite X] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (hDisc : ¬ A.IsConnected)
    (hCard : Nat.card Q = 3) :
    (Nat.card A.Component = 3 ∧ (∀ C : A.Component, Nat.card C.supp = 1) ∧
        Finite (A.generatedGroup hInv)) ∨
      (Nat.card A.Component = 2 ∧
        ∃ C₁ C₂ : A.Component, C₁ ≠ C₂ ∧ (∀ C : A.Component, C = C₁ ∨ C = C₂) ∧
          Nat.card C₁.supp = 1 ∧ Nat.card C₂.supp = 2) := by
  classical
  have _ : Nonempty Q := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Q)).1
  let _ : Fintype Q := Fintype.ofFinite Q
  have _ : Finite A.Component := Finite.of_surjective A.componentOf fun C ↦
    let ⟨q, hq⟩ := A.component_supp_nonempty C; ⟨q, A.componentOf_eq_of_mem_supp hq⟩
  let _ : Fintype A.Component := Fintype.ofFinite A.Component
  have hcomp_ge : 2 ≤ Nat.card A.Component := by
    by_contra hlt
    have _ : Nonempty A.Component := ⟨A.componentOf (Classical.arbitrary Q)⟩
    have h1 : Nat.card A.Component = 1 := by have := Nat.card_pos (α := A.Component); omega
    have hsub : Subsingleton A.Component := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    exact hDisc ((A.isConnected_iff).mpr
      ⟨fun x y ↦ A.componentOf_eq_iff.mp (@Subsingleton.elim _ hsub _ _)⟩)
  have hcomp_le : Nat.card A.Component ≤ 3 :=
    hCard ▸ Nat.card_le_card_of_surjective A.componentOf fun C ↦
      let ⟨q, hq⟩ := A.component_supp_nonempty C; ⟨q, A.componentOf_eq_of_mem_supp hq⟩
  have hsum : ∑ C : A.Component, Nat.card C.supp = 3 := by
    let e : Q ≃ Σ C : A.Component, C.supp :=
      { toFun := fun q ↦ ⟨A.componentOf q, ⟨q, A.self_mem_supp_componentOf q⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨C, q, hq⟩ ↦ by
          have hC : A.componentOf q = C := A.componentOf_eq_of_mem_supp hq
          subst hC; rfl }
    have _ : ∀ C : A.Component, Fintype C.supp := fun C ↦ Fintype.ofFinite C.supp
    calc
      ∑ C : A.Component, Nat.card C.supp
        = ∑ C : A.Component, Fintype.card C.supp :=
          Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
      _ = Fintype.card (Σ C : A.Component, C.supp) := Fintype.card_sigma.symm
      _ = Nat.card (Σ C : A.Component, C.supp) := Nat.card_eq_fintype_card.symm
      _ = Nat.card Q := (Nat.card_congr e).symm
      _ = 3 := hCard
  rcases (show Nat.card A.Component = 3 ∨ Nat.card A.Component = 2 by omega) with h3 | h2
  · have hsurj : Function.Surjective A.componentOf := fun C ↦
      let ⟨q, hq⟩ := A.component_supp_nonempty C; ⟨q, A.componentOf_eq_of_mem_supp hq⟩
    have hcard_eq : Fintype.card Q = Fintype.card A.Component := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hCard, h3]
    have hinj : Function.Injective A.componentOf :=
      ((Fintype.bijective_iff_surjective_and_card A.componentOf).mpr ⟨hsurj, hcard_eq⟩).1
    have hcard_one : ∀ C : A.Component, Nat.card C.supp = 1 := fun C ↦ by
      obtain ⟨q₀, hq₀⟩ := A.component_supp_nonempty C
      have _ : Unique C.supp := ⟨⟨⟨q₀, hq₀⟩⟩, fun ⟨q, hq⟩ ↦ Subtype.ext (hinj (by
        exact (A.componentOf_eq_of_mem_supp hq).trans
          (A.componentOf_eq_of_mem_supp hq₀).symm))⟩
      exact Nat.card_unique
    have hd0 : A.connectionDegree = (0 : ℕ∞) := A.connectionDegree_eq_zero_iff.mpr hDisc
    have hno : ¬ A.HasReductionEdge 0 := by
      rw [hasReductionEdge_iff]
      rintro ⟨D, hD⟩
      obtain ⟨u, hu⟩ := (A.pow 0).component_supp_nonempty (A.componentParent D)
      have hmul := hRev.natCard_supp_eq_mul_fiber
        (rfl : A.componentParent D = A.componentParent D) hu
      have hsub : Subsingleton {x : Q | vecSnoc u x ∈ D.supp} := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hr : (A.pow 1).underlyingGraph.Reachable (vecSnoc u x) (vecSnoc u y) := by
          rw [← (A.pow 1).componentOf_eq_iff, (A.pow 1).componentOf_eq_of_mem_supp hx,
            (A.pow 1).componentOf_eq_of_mem_supp hy]
        obtain ⟨s, hs⟩ := (hRev.pow_reachable_iff_exists_dual_prodWord 1 _ _).mp hr
        have htr : A.transitionWord x s = y := by
          have hu0 : u.toList = [] := List.length_eq_zero_iff.mp u.toList_length
          rw [toList_vecSnoc, toList_vecSnoc, hu0, List.nil_append, List.nil_append,
            dual_prodWord_singleton, List.singleton_inj] at hs
          exact hs
        have hxy : x = y := hinj (A.componentOf_eq_iff.mpr (htr ▸ A.reachable_transitionWord x s))
        exact Subtype.ext hxy⟩
      have hfib_le : Nat.card {x : Q | vecSnoc u x ∈ D.supp} ≤ 1 := by
        rcases isEmpty_or_nonempty {x : Q | vecSnoc u x ∈ D.supp} with hem | ⟨⟨x₀, hx₀⟩⟩
        · rw [@Nat.card_of_isEmpty _ hem]; decide
        · have _ : Unique {x : Q | vecSnoc u x ∈ D.supp} :=
            ⟨⟨⟨x₀, hx₀⟩⟩, fun y ↦ @Subsingleton.elim _ hsub y ⟨x₀, hx₀⟩⟩
          rw [Nat.card_unique]
      have hle_src : Nat.card D.supp ≤ Nat.card (A.componentParent D).supp := by
        rw [hmul]
        exact Nat.le_trans (Nat.mul_le_mul_left _ hfib_le) (by rw [mul_one])
      have hle1 : (OrbitEdge.mkOfDst A D).label ≤ 1 := by
        rw [OrbitEdge.label_def, OrbitEdge.mkOfDst_def]
        dsimp only
        exact Nat.div_le_of_le_mul (by simpa using hle_src)
      have he2 : (OrbitEdge.mkOfDst A D).label = 2 := hD
      omega
    exact Or.inl ⟨h3, hcard_one,
      hRev.finite_generatedGroup_of_not_hasReductionEdge hInv hCard hd0 hno⟩
  · have hcard2 : (Finset.univ : Finset A.Component).card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h2]
    obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Finset.univ.card)
    have huniv : (Finset.univ : Finset A.Component) = {A₁, A₂} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hA₁, Finset.singleton_subset_iff.mpr hA₂⟩)
        (by rw [Finset.card_pair hne, hcard2])).symm
    have hcov : ∀ C : A.Component, C = A₁ ∨ C = A₂ := fun C ↦ by
      have hm : C ∈ ({A₁, A₂} : Finset A.Component) := huniv ▸ Finset.mem_univ C
      rwa [Finset.mem_insert, Finset.mem_singleton] at hm
    have hsum2 : Nat.card A₁.supp + Nat.card A₂.supp = 3 := by
      rw [← hsum, huniv, Finset.sum_pair hne]
    have hp1 : 1 ≤ Nat.card A₁.supp := by
      obtain ⟨q, hq⟩ := A.component_supp_nonempty A₁
      have _ : Nonempty A₁.supp := ⟨⟨q, hq⟩⟩
      exact Nat.card_pos
    have hp2 : 1 ≤ Nat.card A₂.supp := by
      obtain ⟨q, hq⟩ := A.component_supp_nonempty A₂
      have _ : Nonempty A₂.supp := ⟨⟨q, hq⟩⟩
      exact Nat.card_pos
    rcases (show Nat.card A₁.supp = 1 ∨ Nat.card A₁.supp = 2 by omega) with hc1 | hc2
    · exact Or.inr ⟨h2, A₁, A₂, hne, hcov, hc1, by omega⟩
    · exact Or.inr ⟨h2, A₂, A₁, hne.symm, fun C ↦ (hcov C).symm, by omega, hc2⟩

end Mealy

/-! ### 6. Verification of Remark 28 (`figDiscAutomaton`) and Figure 1 (`figConnAutomaton`) -/

private theorem figDisc_pow_one_card_of_mem_vecOfList (q : Fin 3) :
    Nat.card ((figDiscAutomaton.pow 1).componentOf (Mealy.vecOfList [q])).supp =
      Nat.card (figDiscAutomaton.componentOf q).supp := by
  let e : ((figDiscAutomaton.pow 1).componentOf (Mealy.vecOfList [q])).supp ≃
      (figDiscAutomaton.componentOf q).supp :=
    { toFun := fun v ↦ ⟨Mealy.vecLast v.1, by
        rw [figDiscAutomaton.mem_supp_componentOf_iff,
          isReversible_figDiscAutomaton.reachable_iff_exists_transitionWord]
        obtain ⟨s, hs⟩ := (isReversible_figDiscAutomaton.pow_reachable_iff_exists_dual_prodWord
          1 (Mealy.vecOfList [q]) v.1).mp
          (((figDiscAutomaton.pow 1).mem_supp_componentOf_iff).mp v.2)
        refine ⟨s, ?_⟩
        have hv : v.1.toList = [Mealy.vecLast v.1] := by
          have h := congrArg List.Vector.toList (Mealy.vecSnoc_vecInit_vecLast v.1)
          have h0 : (Mealy.vecInit v.1).toList = [] :=
            List.length_eq_zero_iff.mp (Mealy.vecInit v.1).toList_length
          rw [Mealy.toList_vecSnoc, h0, List.nil_append] at h
          exact h.symm
        rw [Mealy.toList_vecOfList, hv, Mealy.dual_prodWord_singleton, List.singleton_inj] at hs
        exact hs⟩
      invFun := fun y ↦ ⟨Mealy.vecOfList [y.1], by
        rw [(figDiscAutomaton.pow 1).mem_supp_componentOf_iff,
          isReversible_figDiscAutomaton.pow_reachable_iff_exists_dual_prodWord]
        obtain ⟨s, hs⟩ := (isReversible_figDiscAutomaton.reachable_iff_exists_transitionWord
          q y.1).mp (figDiscAutomaton.mem_supp_componentOf_iff.mp y.2)
        refine ⟨s, ?_⟩
        rw [Mealy.toList_vecOfList, Mealy.toList_vecOfList, Mealy.dual_prodWord_singleton, hs]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (List.Vector.eq _ _ <| by
        have h := congrArg List.Vector.toList (Mealy.vecSnoc_vecInit_vecLast v)
        have h0 : (Mealy.vecInit v).toList = [] :=
          List.length_eq_zero_iff.mp (Mealy.vecInit v).toList_length
        rw [Mealy.toList_vecSnoc, h0, List.nil_append] at h
        rw [Mealy.toList_vecOfList, ← h])
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by
        dsimp only
        simp only [Mealy.vecLast_apply, Mealy.toList_vecOfList, List.getLast_singleton]) }
  exact Nat.card_congr e

/-- `figDiscAutomaton` has a reduction edge at level `cd(figDiscAutomaton) = 0`. -/
theorem hasReductionEdge_figDiscAutomaton_zero : figDiscAutomaton.HasReductionEdge 0 := by
  rw [Mealy.hasReductionEdge_iff]
  refine ⟨figDiscAutomaton.wordComponent [1], ?_⟩
  rw [Mealy.OrbitEdge.label_def, Mealy.OrbitEdge.mkOfDst_def]
  dsimp only
  have hsrc :
      Nat.card (figDiscAutomaton.componentParent (figDiscAutomaton.wordComponent [1])).supp =
        1 := by
    rw [figDiscAutomaton.component_eq_splitVertex figDiscAutomaton.isConnected_pow_zero
        (figDiscAutomaton.componentParent (figDiscAutomaton.wordComponent [1])),
      figDiscAutomaton.natCard_supp_splitVertex, pow_zero]
  have hdst : Nat.card (figDiscAutomaton.wordComponent [1]).supp = 2 := by
    rw [Mealy.wordComponent_apply]
    simp only [List.length_singleton]
    rw [figDisc_pow_one_card_of_mem_vecOfList 1]
    exact natCard_figDisc_comp_1
  rw [hsrc, hdst]

/-- The reduction orbit of `figDiscAutomaton` at level `0 + 1` is `wordComponent [1]`. -/
theorem reductionOrbit_figDiscAutomaton_zero :
    figDiscAutomaton.reductionOrbit 0 hasReductionEdge_figDiscAutomaton_zero =
      figDiscAutomaton.wordComponent [1] := by
  let D := figDiscAutomaton.reductionOrbit 0 hasReductionEdge_figDiscAutomaton_zero
  change D = figDiscAutomaton.wordComponent [1]
  obtain ⟨v, hv⟩ := (figDiscAutomaton.pow 1).component_supp_nonempty D
  have hD : D = figDiscAutomaton.wordComponent [Mealy.vecLast v] := by
    rw [← (figDiscAutomaton.pow 1).componentOf_eq_of_mem_supp hv, Mealy.wordComponent_apply]
    simp only [List.length_singleton]
    congr 1; apply List.Vector.eq
    have h := congrArg List.Vector.toList (Mealy.vecSnoc_vecInit_vecLast v)
    have h0 : (Mealy.vecInit v).toList = [] :=
      List.length_eq_zero_iff.mp (Mealy.vecInit v).toList_length
    rw [Mealy.toList_vecSnoc, h0, List.nil_append] at h
    rw [Mealy.toList_vecOfList, ← h]
  have hlab : (Mealy.OrbitEdge.mkOfDst figDiscAutomaton D).label = 2 := by
    rw [← figDiscAutomaton.reductionEdge_eq_mkOfDst 0 hasReductionEdge_figDiscAutomaton_zero]
    exact figDiscAutomaton.reductionEdge_label 0 hasReductionEdge_figDiscAutomaton_zero
  have hsrc : Nat.card (figDiscAutomaton.componentParent D).supp = 1 := by
    rw [figDiscAutomaton.component_eq_splitVertex figDiscAutomaton.isConnected_pow_zero
        (figDiscAutomaton.componentParent D),
      figDiscAutomaton.natCard_supp_splitVertex, pow_zero]
  have hdst : Nat.card D.supp = 2 := by
    rw [Mealy.OrbitEdge.label_def, Mealy.OrbitEdge.mkOfDst_def] at hlab
    dsimp only at hlab; rw [hsrc, Nat.div_one] at hlab; exact hlab
  match hq : Mealy.vecLast v with
  | 0 =>
    rw [hD, hq, Mealy.wordComponent_apply] at hdst
    simp only [List.length_singleton] at hdst
    rw [figDisc_pow_one_card_of_mem_vecOfList 0, natCard_figDisc_comp_0] at hdst
    omega
  | 1 => rw [hD, hq]
  | 2 =>
    rw [hD, hq, Mealy.wordComponent_apply, Mealy.wordComponent_apply]
    simp only [List.length_singleton]
    rw [(figDiscAutomaton.pow 1).componentOf_eq_iff,
      isReversible_figDiscAutomaton.pow_reachable_iff_exists_dual_prodWord]
    refine ⟨[2], ?_⟩
    simp only [Mealy.toList_vecOfList, Mealy.dual_prodWord_singleton, Mealy.transitionWord_cons,
      Mealy.transitionWord_nil, figDiscAutomaton_δ_apply, List.singleton_inj]
    decide

private theorem figDisc_isCyclicallyOrbital_singleton {q : Fin 3} (hq : q = 1 ∨ q = 2) :
    figDiscAutomaton.IsCyclicallyOrbital 0 hasReductionEdge_figDiscAutomaton_zero [q] := by
  refine isReversible_figDiscAutomaton.isCyclicallyOrbital_of_take_append
    hasReductionEdge_figDiscAutomaton_zero (Nat.zero_le _) ?_
  rw [isReversible_figDiscAutomaton.isOrbital_iff_forall_factor]
  intro f hflen hf
  have hfq : f = [q] := by
    obtain ⟨p, s, hps⟩ := hf
    simp only [List.take_zero, List.append_nil] at hps
    have hps_len := congrArg List.length hps
    simp only [List.length_append, List.length_singleton, hflen] at hps_len
    have hp0 : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hs0 : s = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hp0, hs0, List.nil_append, List.append_nil] at hps
    exact hps
  have hvec : (⟨f, hflen⟩ : List.Vector (Fin 3) 1) = Mealy.vecOfList [q] :=
    List.Vector.eq _ _ (by rw [Mealy.toList_vecOfList]; exact hfq)
  rw [hvec, reductionOrbit_figDiscAutomaton_zero, Mealy.wordComponent_apply]
  simp only [List.length_singleton]
  rw [(figDiscAutomaton.pow 1).componentOf_eq_iff,
    isReversible_figDiscAutomaton.pow_reachable_iff_exists_dual_prodWord]
  rcases hq with rfl | rfl
  · exact ⟨[], by simp⟩
  · refine ⟨[2], ?_⟩
    simp only [Mealy.toList_vecOfList, Mealy.dual_prodWord_singleton, Mealy.transitionWord_cons,
      Mealy.transitionWord_nil, figDiscAutomaton_δ_apply, List.singleton_inj]
    decide

/-- State `[1]` (`y`) of `figDiscAutomaton` is cyclically orbital with `d = 0`. -/
theorem isCyclicallyOrbital_figDisc_one :
    figDiscAutomaton.IsCyclicallyOrbital 0 hasReductionEdge_figDiscAutomaton_zero [1] :=
  figDisc_isCyclicallyOrbital_singleton (Or.inl rfl)

/-- State `[2]` (`z`) of `figDiscAutomaton` is cyclically orbital with `d = 0`. -/
theorem isCyclicallyOrbital_figDisc_two :
    figDiscAutomaton.IsCyclicallyOrbital 0 hasReductionEdge_figDiscAutomaton_zero [2] :=
  figDisc_isCyclicallyOrbital_singleton (Or.inr rfl)

private theorem natCard_dst_le_two_of_level_eq_one {e : figDiscAutomaton.OrbitEdge}
    (hl : e.level = 1) : Nat.card e.dst.supp ≤ 2 := by
  rcases e with ⟨_, _, D, _⟩
  dsimp only at hl
  subst hl
  exact figDiscAutomaton_pow_two_component_card_le_two D

/-- `figDiscAutomaton` admits no branch whose labels all differ from `1` (in particular, no
`3^ω` or `3^d 2^ω` branch), showing that connectivity is essential for such branches. -/
theorem not_exists_branch_no_label_one_figDiscAutomaton :
    ¬ ∃ b : figDiscAutomaton.OrbitInfPath, b.IsBranch ∧ ∀ k : ℕ, b.labels k ≠ 1 := by
  rintro ⟨b, hb_branch, hb_ne⟩
  have h0_src : Nat.card (b.edges 0).src.supp = 1 := by
    have h1 := congrArg (fun V : figDiscAutomaton.OrbitVertex ↦ Nat.card V.comp.supp)
      ((b.isBranch_iff).mp hb_branch)
    rw [Mealy.OrbitInfPath.start_def, Mealy.OrbitEdge.initVertex_def,
      figDiscAutomaton.natCard_orbitRoot_supp] at h1
    exact h1
  have h1_lvl : (b.edges 1).level = 1 := by
    rw [b.edges_level 1, (b.isBranch_iff_level_eq_zero).mp hb_branch, zero_add]
  have hdst0_le : Nat.card (b.edges 0).dst.supp ≤ 2 := by
    rw [isReversible_figDiscAutomaton.natCard_dst_eq_mul_label, h0_src, one_mul]
    have h0_cd : figDiscAutomaton.connectionDegree = ((0 : ℕ) : ℕ∞) := by
      simpa using connectionDegree_figDiscAutomaton
    have h := isReversible_figDiscAutomaton.label_lt_card_of_connectionDegree_le h0_cd
      (Nat.zero_le (b.edges 0).level)
    rw [Nat.card_fin] at h
    omega
  have hsrc1_eq : Nat.card (b.edges 1).src.supp = Nat.card (b.edges 0).dst.supp := by
    have h1 := congrArg (fun V : figDiscAutomaton.OrbitVertex ↦ Nat.card V.comp.supp) (b.adj 0).symm
    rw [Mealy.OrbitEdge.initVertex_def, Mealy.OrbitEdge.termVertex_def] at h1
    exact h1
  have hdst1_le : Nat.card (b.edges 1).dst.supp ≤ 2 :=
    natCard_dst_le_two_of_level_eq_one h1_lvl
  have hdst0_ge1 := isReversible_figDiscAutomaton.one_le_label (b.edges 0)
  have hdst0_ne1 : (b.edges 0).label ≠ 1 := by
    rw [← Mealy.OrbitInfPath.labels_apply]; exact hb_ne 0
  have hdst0_eq := isReversible_figDiscAutomaton.natCard_dst_eq_mul_label (b.edges 0)
  rw [h0_src, one_mul] at hdst0_eq
  have hdst0_eq2 : Nat.card (b.edges 0).dst.supp = 2 := by omega
  have hdst1_eq := isReversible_figDiscAutomaton.natCard_dst_eq_mul_label (b.edges 1)
  rw [hsrc1_eq, hdst0_eq2] at hdst1_eq
  have hlab1_ge1 := isReversible_figDiscAutomaton.one_le_label (b.edges 1)
  have hlab1_ne1 : (b.edges 1).label ≠ 1 := by
    rw [← Mealy.OrbitInfPath.labels_apply]; exact hb_ne 1
  omega

/-- Complete witness for the disconnected 3-state benchmark `figDiscAutomaton`: components `{x}`
of size `1` and `{y, z}` of size `2`, `[1]` and `[2]` cyclically orbital of finite order with
`⟨x_*⟩` and `⟨y_*, z_*⟩` finite, yet `⟨x_* y_*, x_* z_*⟩` and `⟨figDiscAutomaton⟩` infinite and
no branch avoiding label `1`. -/
theorem remarkDisconnected_figDiscAutomaton :
    ¬ figDiscAutomaton.IsConnected ∧
      Nat.card figDiscAutomaton.Component = 2 ∧
      Nat.card (figDiscAutomaton.componentOf 0).supp = 1 ∧
      Nat.card (figDiscAutomaton.componentOf 1).supp = 2 ∧
      figDiscAutomaton.HasReductionEdge 0 ∧
      figDiscAutomaton.IsCyclicallyOrbital 0 hasReductionEdge_figDiscAutomaton_zero [1] ∧
      figDiscAutomaton.IsCyclicallyOrbital 0 hasReductionEdge_figDiscAutomaton_zero [2] ∧
      IsOfFinOrder (figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1) ∧
      IsOfFinOrder (figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2) ∧
      Finite (Subgroup.closure
        ({figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0} :
          Set (TreeAut (Fin 3)))) ∧
      Finite (Subgroup.closure
        ({figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1,
          figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2} :
          Set (TreeAut (Fin 3)))) ∧
      Infinite (Subgroup.closure
        ({figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0 *
            figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1,
          figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0 *
            figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2} :
          Set (TreeAut (Fin 3)))) ∧
      Infinite (figDiscAutomaton.generatedGroup isInvertible_figDiscAutomaton) ∧
      ¬ ∃ b : figDiscAutomaton.OrbitInfPath, b.IsBranch ∧ ∀ k : ℕ, b.labels k ≠ 1 := by
  classical
  have hcard2 : Nat.card figDiscAutomaton.Component = 2 := by
    let e : Bool ≃ figDiscAutomaton.Component :=
      { toFun := fun b ↦ cond b (figDiscAutomaton.componentOf 1) (figDiscAutomaton.componentOf 0)
        invFun := fun C ↦ decide (C = figDiscAutomaton.componentOf 1)
        left_inv := fun b ↦ by
          cases b
          · exact decide_eq_false figDisc_comp_0_ne_comp_1
          · exact decide_eq_true rfl
        right_inv := fun C ↦ by
          rcases figDiscAutomaton_components C with rfl | rfl
          · dsimp only; rw [decide_eq_false figDisc_comp_0_ne_comp_1]; rfl
          · dsimp only; rw [decide_eq_true rfl]; rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; rfl
  exact ⟨not_isConnected_figDiscAutomaton, hcard2, natCard_figDisc_comp_0, natCard_figDisc_comp_1,
    hasReductionEdge_figDiscAutomaton_zero, isCyclicallyOrbital_figDisc_one,
    isCyclicallyOrbital_figDisc_two, isOfFinOrder_figDisc_stateToTreeAut 1,
    isOfFinOrder_figDisc_stateToTreeAut 2, finite_figDisc_closure_zero,
    finite_figDisc_closure_one_two, infinite_figDisc_closure_products,
    infinite_generatedGroup_figDiscAutomaton, not_exists_branch_no_label_one_figDiscAutomaton⟩

/-- The connected 3-state automaton `figConnAutomaton` admits a reduction edge at `cd = 2`. -/
theorem hasReductionEdge_figConnAutomaton : figConnAutomaton.HasReductionEdge 2 := by
  rw [Mealy.hasReductionEdge_iff]
  refine ⟨figConnAutomaton.wordComponent [0, 1, 2], ?_⟩
  rw [Mealy.OrbitEdge.label_def, Mealy.OrbitEdge.mkOfDst_def]
  dsimp only
  have hsrc : Nat.card (figConnAutomaton.componentParent
      (figConnAutomaton.wordComponent [0, 1, 2])).supp = 9 := by
    rw [figConnAutomaton.component_eq_splitVertex isConnected_figConnAutomaton_pow_two
        (figConnAutomaton.componentParent (figConnAutomaton.wordComponent [0, 1, 2])),
      figConnAutomaton.natCard_supp_splitVertex, Nat.card_fin]
    decide
  have hdst : Nat.card (figConnAutomaton.wordComponent [0, 1, 2]).supp = 18 := by
    rw [← Mealy.wordComponentSize_apply]; exact natCard_figConn_comp_012
  rw [hsrc, hdst]

/-- The reduction orbit of `figConnAutomaton` at level `3` is `wordComponent [0, 1, 2]`. -/
theorem reductionOrbit_figConnAutomaton :
    figConnAutomaton.reductionOrbit 2 hasReductionEdge_figConnAutomaton =
      figConnAutomaton.wordComponent [0, 1, 2] := by
  let D := figConnAutomaton.reductionOrbit 2 hasReductionEdge_figConnAutomaton
  change D = figConnAutomaton.wordComponent [0, 1, 2]
  have hlab : (Mealy.OrbitEdge.mkOfDst figConnAutomaton D).label = 2 := by
    rw [← figConnAutomaton.reductionEdge_eq_mkOfDst 2 hasReductionEdge_figConnAutomaton]
    exact figConnAutomaton.reductionEdge_label 2 hasReductionEdge_figConnAutomaton
  have hsrc : Nat.card (figConnAutomaton.componentParent D).supp = 9 := by
    rw [figConnAutomaton.component_eq_splitVertex isConnected_figConnAutomaton_pow_two
        (figConnAutomaton.componentParent D),
      figConnAutomaton.natCard_supp_splitVertex, Nat.card_fin]
    decide
  rcases figConnAutomaton_pow_three_components D with h0 | h1
  · have hdst : Nat.card D.supp = 9 := by
      rw [h0, ← Mealy.wordComponentSize_apply]; exact natCard_figConn_comp_000
    rw [Mealy.OrbitEdge.label_def, Mealy.OrbitEdge.mkOfDst_def] at hlab
    dsimp only at hlab
    rw [hsrc, hdst] at hlab
    omega
  · exact h1

/-- In `figConnAutomaton`, the word `[0, 1, 2]` (`xyz`) is cyclically orbital with `d = 2`
(concluding remark of `arXiv:1409.6142v1`). -/
theorem isCyclicallyOrbital_figConn_012 :
    figConnAutomaton.IsCyclicallyOrbital 2 hasReductionEdge_figConnAutomaton [0, 1, 2] := by
  refine isReversible_figConnAutomaton.isCyclicallyOrbital_of_take_append
    hasReductionEdge_figConnAutomaton (by decide) ?_
  rw [isReversible_figConnAutomaton.isOrbital_iff_forall_factor]
  intro f hflen hf
  have htake2 : ([0, 1, 2] : List (Fin 3)) ++ List.take 2 [0, 1, 2] = [0, 1, 2, 0, 1] := rfl
  rw [htake2] at hf
  obtain ⟨p, s, hps⟩ := hf
  have hps_len := congrArg List.length hps
  simp only [List.length_append, List.length_cons, List.length_nil, hflen] at hps_len
  have hf_cases : f = [0, 1, 2] ∨ f = [1, 2, 0] ∨ f = [2, 0, 1] := by
    rcases f with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · simp at hflen
    · simp at hflen
    · simp at hflen
    · rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, p⟩⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hps
        exact Or.inl (by rcases hps with ⟨rfl, rfl, rfl, _⟩; rfl)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hps
        exact Or.inr (Or.inl (by rcases hps with ⟨_, rfl, rfl, rfl, _⟩; rfl))
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hps
        exact Or.inr (Or.inr (by rcases hps with ⟨_, _, rfl, rfl, rfl, _⟩; rfl))
      · simp only [List.length_cons] at hps_len; omega
    · simp at hflen
  rw [reductionOrbit_figConnAutomaton]
  rcases hf_cases with rfl | rfl | rfl
  · rw [Mealy.wordComponent_apply]
    congr 1; exact List.Vector.eq _ _ (Mealy.toList_vecOfList _).symm
  · have hwc : (figConnAutomaton.pow (2 + 1)).componentOf ⟨[1, 2, 0], hflen⟩ =
        figConnAutomaton.wordComponent [1, 2, 0] := by
      rw [Mealy.wordComponent_apply]
      congr 1; exact List.Vector.eq _ _ (Mealy.toList_vecOfList _).symm
    rw [hwc]; exact figConn_wordComponent_cyclic_xyz.1
  · have hwc : (figConnAutomaton.pow (2 + 1)).componentOf ⟨[2, 0, 1], hflen⟩ =
        figConnAutomaton.wordComponent [2, 0, 1] := by
      rw [Mealy.wordComponent_apply]
      congr 1; exact List.Vector.eq _ _ (Mealy.toList_vecOfList _).symm
    rw [hwc]; exact figConn_wordComponent_cyclic_xyz.2

/-- In `figConnAutomaton`, `twoBlockSup = ⊤`. -/
theorem twoBlockSup_figConnAutomaton_eq_top : figConnAutomaton.twoBlockSup = ⊤ :=
  (isReversible_figConnAutomaton.twoBlockSup_eq_top_of_infinite_generatedGroup
    isInvertible_figConnAutomaton isConnected_figConnAutomaton (Nat.card_fin 3)
    infinite_generatedGroup_figConnAutomaton connectionDegree_figConnAutomaton).2.2

/-- Non-vacuity witness: `figConnAutomaton` is connected, 3-state, invertible-reversible, and
generates an infinite group, jointly satisfying the hypotheses of the main results. -/
theorem figConnAutomaton_satisfies_hypotheses :
    figConnAutomaton.IsInvertible ∧
      figConnAutomaton.IsReversible ∧
      figConnAutomaton.IsConnected ∧
      Nat.card (Fin 3) = 3 ∧
      Infinite (figConnAutomaton.generatedGroup isInvertible_figConnAutomaton) :=
  ⟨isInvertible_figConnAutomaton, isReversible_figConnAutomaton, isConnected_figConnAutomaton,
    Nat.card_fin 3, infinite_generatedGroup_figConnAutomaton⟩

/-- Concluding remark of `arXiv:1409.6142v1`: the cyclically orbital word `[0, 1, 2]` (`xyz`) of
`figConnAutomaton` induces an element of infinite order in `⟨figConnAutomaton⟩`. -/
theorem not_isOfFinOrder_figConn_012 :
    ¬ IsOfFinOrder
      (figConnAutomaton.wordToTreeAut isInvertible_figConnAutomaton [0, 1, 2]) :=
  isReversible_figConnAutomaton.not_isOfFinOrder_of_isCyclicallyOrbital_of_infinite_generatedGroup
    isInvertible_figConnAutomaton isConnected_figConnAutomaton (Nat.card_fin 3)
    infinite_generatedGroup_figConnAutomaton connectionDegree_figConnAutomaton
    hasReductionEdge_figConnAutomaton (by decide) isCyclicallyOrbital_figConn_012

/-- Compiling counterexample for Definition 19 (`3statenonBurnside.tex:1515-1516`):
`figConnAutomaton` satisfies all standing assumptions (`0 < cd = 2 < ∞`, connected, 3-state,
invertible-reversible, `HasReductionEdge 2`), and every length-`2` (`cd`) factor of `[0, 0, 0]`
belongs to the unique `cd`-level component `splitVertex` (parent of `𝒪₂`), yet `[0, 0, 0]` is not
orbital. -/
theorem erratum_defOrbital_counterexample_figConn_000 :
    figConnAutomaton.IsInvertible ∧
      figConnAutomaton.IsReversible ∧
      figConnAutomaton.IsConnected ∧
      Nat.card (Fin 3) = 3 ∧
      figConnAutomaton.connectionDegree = (2 : ℕ∞) ∧
      (∀ (f : List (Fin 3)) (hf : f.length = 2), f <:+: ([0, 0, 0] : List (Fin 3)) →
        (figConnAutomaton.pow 2).componentOf ⟨f, hf⟩ =
          figConnAutomaton.splitVertex isConnected_figConnAutomaton_pow_two) ∧
      ¬ figConnAutomaton.IsOrbital 2 hasReductionEdge_figConnAutomaton [0, 0, 0] := by
  refine ⟨isInvertible_figConnAutomaton, isReversible_figConnAutomaton,
    isConnected_figConnAutomaton, Nat.card_fin 3, connectionDegree_figConnAutomaton,
    fun f hf _ ↦ figConnAutomaton.component_eq_splitVertex isConnected_figConnAutomaton_pow_two _,
    fun horb ↦ ?_⟩
  have hmem := (isReversible_figConnAutomaton.isOrbital_iff_forall_factor 2
    hasReductionEdge_figConnAutomaton [0, 0, 0]).mp horb [0, 0, 0] rfl List.infix_rfl
  rw [reductionOrbit_figConnAutomaton] at hmem
  have hwc : (figConnAutomaton.pow (2 + 1)).componentOf ⟨[0, 0, 0], rfl⟩ =
      figConnAutomaton.wordComponent [0, 0, 0] := by
    rw [Mealy.wordComponent_apply]
    congr 1; exact List.Vector.eq _ _ (Mealy.toList_vecOfList _).symm
  rw [hwc] at hmem
  exact figConn_comp_000_ne_comp_012 hmem

end Papers.arxiv_1409_6142

end
