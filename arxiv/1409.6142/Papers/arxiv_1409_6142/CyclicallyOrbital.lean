module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1409_6142.OrbitalWords
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cyclically Orbital Words and Bounded 2-Block Consequences

This module formalizes Section 5.3 of Klimann–Picantin–Savchuk (`arXiv:1409.6142v1`):

1. **Cyclically orbital words (Definition 23)**: definition `Mealy.IsCyclicallyOrbital`, overlap
   characterization, and pigeonhole existence of a non-empty cyclically orbital factor in any
   orbital word of length `d * (1 + Nat.card Q ^ d)`.
2. **Proposition 24**: when `0 < cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = N`, we
   have `1 ≤ N`, every edge at level `≥ d + N` along an `e₂`-liftable path or branch has label
   `1`, and every vertex from level `d + N` downward on an `e₂`-liftable path has `3` outgoing
   edges (each of label `1`).
3. **Proposition 25**: boundedness of 2-blocks yields a uniform finite order bound for all tree
   automorphisms induced by cyclically orbital words.
4. **Proposition 26**: boundedness of 2-blocks implies every non-empty word admits a bounded
   positive power inducing the same automorphism as a non-empty cyclically orbital word
   (implementing maximal orbital streams, Property `(♮)`, and the Figure 4 splicing argument; note
   that in `3statenonBurnside.tex:1753-1754` the final chain `w^(i)...w^(j)` is written with
   exponent `j - i` for `u_1^(i)` and `u_1^(j+1)` matching — here we match `u_1^(i)` and `u_1^(j)`
   and take the `j - i` blocks `w^(i)...w^(j-1)` to get exact exponent `k = j - i` in `[1, #Q^d]`).

## Source correspondence

* `arXiv:1409.6142v1`, Section 5.3 (`3statenonBurnside.tex:1594-1756`): Definition 23,
  Propositions 24, 25, and 26, and Figure 4.

## Formalization notes

None in statements; all proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1409_6142
namespace Mealy

variable {Q X : Type*}

/-! ### 1. Cyclically Orbital Words and Existence of Cyclically Orbital Factors -/

/-- A word `w : List Q` is *cyclically orbital* if every power `wordPow w n` is orbital. -/
def IsCyclicallyOrbital (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (w : List Q) : Prop :=
  ∀ n : ℕ, A.IsOrbital d hRed (wordPow w n)

/-- Unfolding equation for `IsCyclicallyOrbital`. -/
theorem isCyclicallyOrbital_def (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (w : List Q) :
    A.IsCyclicallyOrbital d hRed w = ∀ n : ℕ, A.IsOrbital d hRed (wordPow w n) := by rfl

/-- Characterization of `IsCyclicallyOrbital`. -/
@[grind =] theorem isCyclicallyOrbital_iff (A : Mealy Q X) (d : ℕ) (hRed : A.HasReductionEdge d)
    (w : List Q) :
    A.IsCyclicallyOrbital d hRed w ↔ ∀ n : ℕ, A.IsOrbital d hRed (wordPow w n) := by rfl

/-- If `d ≤ w.length` and `w ++ w.take d` is orbital, then `w` is cyclically orbital. -/
theorem IsReversible.isCyclicallyOrbital_of_take_append {A : Mealy Q X} (hRev : A.IsReversible)
    {d : ℕ} (hRed : A.HasReductionEdge d) {w : List Q} (hwlen : d ≤ w.length)
    (hwr : A.IsOrbital d hRed (w ++ w.take d)) : A.IsCyclicallyOrbital d hRed w := by
  let r₀ := w.take d
  have hr₀_len : r₀.length = d := List.length_take_of_le hwlen
  have hpow : ∀ n : ℕ, A.IsOrbital d hRed (wordPow w n ++ r₀) := by
    intro n; induction n with
    | zero =>
      rw [wordPow_zero, List.nil_append]
      exact A.isOrbital_of_length_le d hRed hr₀_len.le
    | succ n ih =>
      rw [wordPow_succ', List.append_assoc]
      have hdecomp : w ++ r₀ = r₀ ++ (w.drop d ++ r₀) := by
        rw [← List.append_assoc, List.take_append_drop]
      have hmid : A.IsOrbital d hRed (r₀ ++ (w.drop d ++ r₀)) := hdecomp ▸ hwr
      have hcat := hRev.isOrbital_append_of_overlap hRed hr₀_len.ge ih hmid
      have hcat' : A.IsOrbital d hRed (wordPow w n ++ (r₀ ++ (w.drop d ++ r₀))) := by
        simpa [List.append_assoc] using hcat
      rwa [← hdecomp] at hcat'
  intro n
  exact hRev.isOrbital_of_prefix hRed (List.prefix_append (wordPow w n) r₀) (hpow n)

/-- If `r` is a prefix of `w` of length `≥ d` and `w ++ r` is orbital, then `w` is cyclically
orbital. -/
theorem IsReversible.isCyclicallyOrbital_of_prefix_append {A : Mealy Q X} (hRev : A.IsReversible)
    {d : ℕ} (hRed : A.HasReductionEdge d) {w r : List Q} (hr_pfx : r <+: w) (hr_len : d ≤ r.length)
    (hwr : A.IsOrbital d hRed (w ++ r)) : A.IsCyclicallyOrbital d hRed w := by
  have hwlen : d ≤ w.length := hr_len.trans hr_pfx.length_le
  obtain ⟨t, rfl⟩ := hr_pfx
  have htake : (r ++ t).take d = r.take d := List.take_append_of_le_length hr_len
  obtain ⟨s, hs⟩ := List.take_prefix d r
  have hpref : r ++ t ++ (r ++ t).take d <+: (r ++ t) ++ r := by
    rw [List.append_assoc, htake]
    exact ⟨s, by rw [← List.append_assoc, List.append_assoc (r ++ t), hs]⟩
  exact hRev.isCyclicallyOrbital_of_take_append hRed hwlen (hRev.isOrbital_of_prefix hRed hpref hwr)

/-- Any orbital word `w` of length at least `d * (1 + Nat.card Q ^ d)` (with `0 < d`) admits a
non-empty cyclically orbital factor. -/
theorem IsReversible.exists_cyclicallyOrbital_infix [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) {d : ℕ} (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    {w : List Q} (hw : A.IsOrbital d hRed w) (hwlen : d * (1 + Nat.card Q ^ d) ≤ w.length) :
    ∃ c : List Q, c ≠ [] ∧ c <:+: w ∧ A.IsCyclicallyOrbital d hRed c := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let N := Nat.card Q ^ d
  have hN_card : Fintype.card (List.Vector Q d) = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.vectorEquivFin Q d),
      Nat.card_fun, Nat.card_fin]
  have hbound : ∀ i : Fin (N + 1), i.1 * d + d ≤ w.length := fun i ↦ by
    have h1 : i.1 + 1 ≤ N + 1 := i.2
    have h2 : (i.1 + 1) * d ≤ (N + 1) * d := Nat.mul_le_mul_right d h1
    rw [Nat.add_one_mul] at h2
    have h3 : (N + 1) * d = d * (1 + N) := by rw [Nat.mul_comm, Nat.add_comm 1 N]
    have h4 : d * (1 + N) ≤ w.length := hwlen
    omega
  let seg : Fin (N + 1) → List.Vector Q d := fun i ↦
    ⟨(w.drop (i.1 * d)).take d, by rw [List.length_take, List.length_drop]; have := hbound i; omega⟩
  have hlt : Fintype.card (List.Vector Q d) < Fintype.card (Fin (N + 1)) := by
    rw [hN_card, Fintype.card_fin]; exact Nat.lt_succ_self N
  obtain ⟨i, j, hij, hseg⟩ := Fintype.exists_ne_map_eq_of_card_lt seg hlt
  have hsolve : ∀ i j : Fin (N + 1), i.1 < j.1 → seg i = seg j →
      ∃ c : List Q, c ≠ [] ∧ c <:+: w ∧ A.IsCyclicallyOrbital d hRed c := by
    intro i j hij_lt hseg
    let a := i.1 * d
    let b := j.1 * d
    let len := (j.1 - i.1) * d
    have hab_le : a ≤ b := Nat.mul_le_mul_right d hij_lt.le
    have hab : a + len = b := by
      dsimp only [a, b, len]; rw [Nat.sub_mul]; omega
    have hlen_pos : 0 < len := Nat.mul_pos (Nat.sub_pos_of_lt hij_lt) hd_pos
    have hd_le_len : d ≤ len := Nat.le_mul_of_pos_left d (Nat.sub_pos_of_lt hij_lt)
    have hb_d : b + d ≤ w.length := hbound j
    have ha_lend : a + (len + d) ≤ w.length := by omega
    let c := (w.drop a).take len
    let r := (seg i).toList
    have hc_ne : c ≠ [] := by
      rw [← List.length_pos_iff, List.length_take, List.length_drop]; omega
    have hc_inf : c <:+: w := by
      refine ⟨w.take a, w.drop (a + len), ?_⟩
      rw [List.append_assoc, show c ++ w.drop (a + len) = w.drop a from by
        dsimp only [c]; rw [← List.drop_drop]; exact List.take_append_drop len (w.drop a),
        List.take_append_drop]
    have hr_len : r.length = d := (seg i).toList_length
    have hr_pfx : r <+: c := by
      change (w.drop a).take d <+: c
      rw [show (w.drop a).take d = c.take d from by
        dsimp only [c]; rw [List.take_take, Nat.min_eq_left hd_le_len]]
      exact List.take_prefix d c
    have hr_eq_j : r = (w.drop b).take d := congrArg List.Vector.toList hseg
    have hcr_eq : c ++ r = (w.drop a).take (len + d) := by
      rw [List.take_add, List.drop_drop, hab, ← hr_eq_j]
    have hcr_inf : c ++ r <:+: w := by
      rw [hcr_eq]
      refine ⟨w.take a, w.drop (a + (len + d)), ?_⟩
      rw [List.append_assoc, show (w.drop a).take (len + d) ++ w.drop (a + (len + d)) =
        w.drop a from by rw [← List.drop_drop, List.take_append_drop], List.take_append_drop]
    exact ⟨c, hc_ne, hc_inf,
      hRev.isCyclicallyOrbital_of_prefix_append hRed hr_pfx hr_len.ge
        (hRev.isOrbital_of_infix hRed hcr_inf hw)⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact hsolve i j hlt' hseg
  · exact hsolve j i hgt' hseg.symm

/-- Any 3-state reversible automaton with finite connection degree `0 < cd(A) = d` and a
reduction edge `e₂` admits a non-empty cyclically orbital word. -/
theorem IsReversible.exists_cyclicallyOrbital [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d)
    (hRed : A.HasReductionEdge d) :
    ∃ c : List Q, c ≠ [] ∧ A.IsCyclicallyOrbital d hRed c := by
  have hex_len : ∀ m : ℕ, ∃ w : List Q, w.length = m ∧ A.IsOrbital d hRed w := fun m ↦ by
    induction m with
    | zero => exact ⟨[], rfl, A.isOrbital_of_length_le d hRed (Nat.zero_le d)⟩
    | succ m ih =>
      obtain ⟨w, hwlen, hw⟩ := ih
      obtain ⟨x₁, _, _, hx₁, _⟩ := hRev.exists_two_orbital_extensions hCard hd hRed hw
      exact ⟨w ++ [x₁], by simp [hwlen], hx₁⟩
  obtain ⟨w, hwlen, hw⟩ := hex_len (d * (1 + Nat.card Q ^ d))
  obtain ⟨c, hcne, _, hc⟩ := hRev.exists_cyclicallyOrbital_infix hd_pos hRed hw hwlen.ge
  exact ⟨c, hcne, hc⟩

/-! ### 2. Structural Lemmas on `e₂`-Liftable Paths and Proposition 24 -/

private theorem isLiftableTo_reductionEdge_of_label_eq_two [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) {e : A.OrbitEdge} (he : d ≤ e.level) (hlab : e.label = 2) :
    e.IsLiftableTo (A.reductionEdge d hRed) := by
  rcases hRev.isLiftableTo_reductionEdge_or_minorEdge hCard hd hRed he with ⟨h2, _⟩ | ⟨h1, _⟩
  · exact h2
  · have hle := hRev.label_le_of_isLiftableTo h1
    rw [A.minorEdge_label hRev hCard hd hRed, hlab] at hle; omega

private theorem eq_of_isLiftableTo_reductionEdge_of_label_eq_two [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) {f₁ f₂ : A.OrbitEdge} (hinit : f₁.initVertex = f₂.initVertex)
    (hV : d ≤ f₁.initVertex.level) (hf₁ : f₁.IsLiftableTo (A.reductionEdge d hRed))
    (hf₂ : f₂.IsLiftableTo (A.reductionEdge d hRed)) (hl₂ : f₂.label = 2) : f₁ = f₂ := by
  rcases hRev.outgoingFinset_two_extends hCard hd hRed hV with
    ⟨g₂, _, _, _, hg₁_not, _, _, hset⟩ |
    ⟨g₂, g₂', _, _, _, _, _, _, _, hl_g₂, hl_g₂', hl_g₁, hset⟩
  · have hm₁ : f₁ ∈ A.outgoingFinset f₁.initVertex := (A.mem_outgoingFinset _ _).mpr rfl
    have hm₂ : f₂ ∈ A.outgoingFinset f₁.initVertex := (A.mem_outgoingFinset _ _).mpr hinit.symm
    rw [hset] at hm₁ hm₂
    rcases hm₁ with rfl | rfl
    · rcases hm₂ with rfl | rfl; exacts [rfl, absurd hf₂ hg₁_not]
    · exact absurd hf₁ hg₁_not
  · have hm₂ : f₂ ∈ A.outgoingFinset f₁.initVertex := (A.mem_outgoingFinset _ _).mpr hinit.symm
    rw [hset] at hm₂
    rcases hm₂ with rfl | rfl | rfl <;> omega

private theorem isE2LiftableFinPath_eq_prefix_of_labels [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) {p p₀ : A.OrbitFinPath}
    (hp : A.IsE2LiftableFinPath d hRed p) (hp₀_init : p₀.IsInitial)
    (hp₀_hi : ∀ i (hi : i < p₀.edges.length), d ≤ i → p₀.edges[i].label = 2) :
    ∀ i (h₁ : i < p.edges.length) (h₂ : i < p₀.edges.length), p.edges[i] = p₀.edges[i] := by
  obtain ⟨hp_init, hp_e2⟩ := (A.isE2LiftableFinPath_iff d hRed p).mp hp
  have hp_lvl : p.level = 0 := (p.isInitial_iff_level_eq_zero).mp hp_init
  have hp₀_lvl : p₀.level = 0 := (p₀.isInitial_iff_level_eq_zero).mp hp₀_init
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  intro i h₁ h₂
  induction i with
  | zero =>
    by_cases h0 : 0 < d
    · obtain ⟨_, _, huniq⟩ := A.existsUnique_edge_of_lt_isConnected hd_conn h0
      exact (huniq _ (by simpa [hp_lvl] using p.getElem_level 0 h₁)).trans
        (huniq _ (by simpa [hp₀_lvl] using p₀.getElem_level 0 h₂)).symm
    · have hinit : p.edges[0].initVertex = p₀.edges[0].initVertex := by
        rw [List.getElem_zero h₁, List.getElem_zero h₂,
          p.valid_head (List.ne_nil_of_length_pos h₁),
          p₀.valid_head (List.ne_nil_of_length_pos h₂),
          (p.isInitial_iff).mp hp_init, (p₀.isInitial_iff).mp hp₀_init]
      have hV : d ≤ (p.edges[0]).initVertex.level := by omega
      have hl₁ : (p.edges[0]).IsLiftableTo (A.reductionEdge d hRed) := hp_e2 0 h₁ (by omega)
      have hl₂_lab : (p₀.edges[0]).label = 2 := hp₀_hi 0 h₂ (by omega)
      have hl₂ : (p₀.edges[0]).IsLiftableTo (A.reductionEdge d hRed) :=
        isLiftableTo_reductionEdge_of_label_eq_two hRev hCard hd hRed
          (by rw [p₀.getElem_level 0 h₂, hp₀_lvl]; omega) hl₂_lab
      exact eq_of_isLiftableTo_reductionEdge_of_label_eq_two hRev hCard hd hRed hinit hV hl₁ hl₂
        hl₂_lab
  | succ i ih =>
    by_cases hilt : i + 1 < d
    · obtain ⟨_, _, huniq⟩ := A.existsUnique_edge_of_lt_isConnected hd_conn hilt
      exact (huniq _ (by dsimp only; rw [p.getElem_level (i + 1) h₁, hp_lvl, zero_add])).trans
        (huniq _ (by dsimp only; rw [p₀.getElem_level (i + 1) h₂, hp₀_lvl, zero_add])).symm
    · have hci := List.isChain_iff_getElem.mp p.valid_chain i (by omega)
      have hci₀ := List.isChain_iff_getElem.mp p₀.valid_chain i (by omega)
      have hinit : p.edges[i + 1].initVertex = p₀.edges[i + 1].initVertex := by
        rw [← hci, ← hci₀, ih (by omega) (by omega)]
      have hV : d ≤ (p.edges[i + 1]).initVertex.level := by
        rw [OrbitEdge.initVertex_level, p.getElem_level (i + 1) h₁, hp_lvl]; omega
      have hl₁ : (p.edges[i + 1]).IsLiftableTo (A.reductionEdge d hRed) :=
        hp_e2 (i + 1) h₁ (by omega)
      have hl₂_lab : (p₀.edges[i + 1]).label = 2 := hp₀_hi (i + 1) h₂ (by omega)
      have hl₂ : (p₀.edges[i + 1]).IsLiftableTo (A.reductionEdge d hRed) :=
        isLiftableTo_reductionEdge_of_label_eq_two hRev hCard hd hRed
          (by rw [p₀.getElem_level (i + 1) h₂, hp₀_lvl]; omega) hl₂_lab
      exact eq_of_isLiftableTo_reductionEdge_of_label_eq_two hRev hCard hd hRed hinit hV hl₁ hl₂
        hl₂_lab

/-- Any initial `e₂`-liftable finite path coincides with any branch labeled by `2` from level `d`
onward. -/
theorem IsReversible.isE2LiftableFinPath_eq_branch_of_labels [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) {p : A.OrbitFinPath} (hp : A.IsE2LiftableFinPath d hRed p)
    {q : A.OrbitInfPath} (hq : q.IsBranch) (hqlab : ∀ n : ℕ, d ≤ n → q.labels n = 2)
    {i : ℕ} (hi : i < p.edges.length) : p.edges[i] = q.edges i := by
  let q₀ := q.prefixPath p.edges.length
  have hq₀_init : q₀.IsInitial := by
    simpa [q₀, OrbitInfPath.prefixPath_start, OrbitFinPath.isInitial_iff,
      OrbitInfPath.isBranch_iff] using hq
  have hq₀_hi : ∀ j (hj : j < q₀.edges.length), d ≤ j → q₀.edges[j].label = 2 := fun j hj hdj ↦ by
    have hjm : j < p.edges.length := by simpa [q₀] using hj
    have heq : q₀.edges[j] = q.edges j := by simp [q₀, OrbitInfPath.prefixPath_edges]
    rw [heq, ← OrbitInfPath.labels_apply]; exact hqlab j hdj
  have hi₀ : i < q₀.edges.length := by simp [q₀, hi]
  have hres :=
    isE2LiftableFinPath_eq_prefix_of_labels hRev hCard hd hRed hp hq₀_init hq₀_hi i hi hi₀
  simpa [q₀, OrbitInfPath.prefixPath_edges] using hres

private theorem one_le_twoBlockSup_of_hasReductionEdge [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d N : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) : 1 ≤ N := by
  by_contra hN0
  have hN : N = 0 := by omega
  subst hN
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  have hno := (exists_initialPath_three_two_of_twoBlockSup_eq_coe hCard hRev hd hSup).2
  obtain ⟨w, hw⟩ := (A.pow (d + 1)).component_supp_nonempty (A.reductionOrbit d hRed)
  let p := A.pathOfWord w.toList
  have hplen : p.edges.length = d + 1 := by
    change p.length = _; rw [A.length_pathOfWord, w.toList_length]
  have hed : p.edges[d]'(by rw [hplen]; omega) = A.reductionEdge d hRed := by
    dsimp only [p]
    rw [A.getElem_edges_pathOfWord w.toList d (by rw [hplen]; omega), A.reductionEdge_eq_mkOfDst]
    congr 1
    have hvec : (⟨w.toList.take (d + 1), by simp [w.toList_length]⟩ : List.Vector Q (d + 1)) = w :=
      List.Vector.eq _ _ (List.take_of_length_le (by rw [w.toList_length]))
    rw [hvec, (A.pow (d + 1)).componentOf_eq_of_mem_supp hw]
  have hplab : p.labels = List.replicate d 3 ++ List.replicate (0 + 1) 2 := by
    rw [OrbitFinPath.labels_def]
    refine List.ext_getElem (by simp [hplen]) fun i h₁ h₂ ↦ ?_
    rw [List.length_map, hplen] at h₁
    rw [List.getElem_map]
    by_cases hid : i < d
    · rw [List.getElem_append_left (by simp [hid]), List.getElem_replicate,
        A.label_eq_card_of_level_lt hd_conn, hCard]
      rw [p.getElem_level i (by rw [hplen]; exact h₁),
        (p.isInitial_iff_level_eq_zero).mp (A.isInitial_pathOfWord w.toList), zero_add]
      exact hid
    · have hid_eq : i = d := by omega
      simp only [hid_eq] at h₁ ⊢
      rw [List.getElem_append_right (by simp), List.getElem_replicate, hed, A.reductionEdge_label]
  exact hno ⟨p, A.isInitial_pathOfWord w.toList, hplab⟩

private def takeFinPath {A : Mealy Q X} (p : A.OrbitFinPath) (k : ℕ) : A.OrbitFinPath where
  start := p.start
  edges := p.edges.take k
  valid_chain := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [List.length_take] at hi
    simpa using List.isChain_iff_getElem.mp p.valid_chain i (by omega)
  valid_head hne := by
    have hk : 0 < (p.edges.take k).length := List.length_pos_iff.mpr hne
    have hp0 : 0 < p.edges.length := by rw [List.length_take] at hk; omega
    rw [← List.getElem_zero hk, List.getElem_take, List.getElem_zero hp0]
    exact p.valid_head (List.ne_nil_of_length_pos hp0)

private def snocFinPath {A : Mealy Q X} (p : A.OrbitFinPath) (f : A.OrbitEdge)
    (hf : f.initVertex = p.termVertex) : A.OrbitFinPath where
  start := p.start
  edges := p.edges ++ [f]
  valid_chain := p.valid_chain.append (List.isChain_singleton f) fun x hx y hy ↦ by
    rw [Option.mem_def] at hx hy
    rw [OrbitFinPath.termVertex_def, hx] at hf
    cases hy; exact hf.symm
  valid_head _ := by
    rcases eq_or_ne p.edges [] with hp0 | hpne
    · simp only [hp0, List.nil_append, List.head_singleton, hf, OrbitFinPath.termVertex_def,
        List.getLast?_nil, Option.elim_none]
    · rw [List.head_append_of_ne_nil hpne]; exact p.valid_head hpne

private theorem e2Liftable_label_eq_one_ge_add [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d N : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) :
    ∀ p : A.OrbitFinPath, A.IsE2LiftableFinPath d hRed p →
      ∀ m : ℕ, ∀ hm : m < p.edges.length, d + N ≤ m → p.edges[m].label = 1 := by
  have _ : Nonempty Q := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Q)).1
  have hd_conn := (A.connectionDegree_eq_coe_iff.mp hd).1
  obtain ⟨⟨e₀, ⟨he₀_init, he₀_lab⟩, _⟩, hno_succ⟩ :=
    exists_initialPath_three_two_of_twoBlockSup_eq_coe hCard hRev hd hSup
  have he₀_len : e₀.edges.length = d + N := by
    simpa [OrbitFinPath.labels_def] using congrArg List.length he₀_lab
  have he₀_hi : ∀ i (hi : i < e₀.edges.length), d ≤ i → e₀.edges[i].label = 2 := by
    intro i hi hdi
    have h := congrArg (fun l : List ℕ ↦ l[i]?) he₀_lab
    rw [OrbitFinPath.labels_def, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_append_right (by simp; omega)] at h
    simpa [show i - d < N by rw [he₀_len] at hi; omega] using h
  by_contra! hbad
  have hex_k : ∃ k : ℕ, ∃ p : A.OrbitFinPath, A.IsE2LiftableFinPath d hRed p ∧
      ∃ hk : d + N + k < p.edges.length, p.edges[d + N + k].label ≠ 1 := by
    obtain ⟨p, hp, m, hm, hdm, hlab⟩ := hbad
    refine ⟨m - (d + N), p, hp, by omega, ?_⟩
    have hsub : d + N + (m - (d + N)) = m := Nat.add_sub_of_le hdm
    simpa [hsub] using hlab
  classical
  let k₀ := Nat.find hex_k
  obtain ⟨p₀, hp₀, hk₀_lt, hk₀_ne1⟩ := (show ∃ p : A.OrbitFinPath,
      A.IsE2LiftableFinPath d hRed p ∧ ∃ hk : d + N + k₀ < p.edges.length,
        p.edges[d + N + k₀].label ≠ 1 from Nat.find_spec hex_k)
  obtain ⟨hp₀_init, hp₀_e2⟩ := (A.isE2LiftableFinPath_iff d hRed p₀).mp hp₀
  have hp₀_lvl : p₀.level = 0 := (p₀.isInitial_iff_level_eq_zero).mp hp₀_init
  have hk₀_lvl : d ≤ (p₀.edges[d + N + k₀]).level := by
    rw [p₀.getElem_level (d + N + k₀) hk₀_lt, hp₀_lvl]; omega
  have hk₀_lt3 : (p₀.edges[d + N + k₀]).label < 3 := by
    rw [← hCard]; exact hRev.label_lt_card_of_connectionDegree_le hd hk₀_lvl
  have hk₀_ge1 := hRev.one_le_label (p₀.edges[d + N + k₀])
  have hk₀_eq2 : (p₀.edges[d + N + k₀]).label = 2 := by omega
  rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
  · have hdn_lt : d + N < p₀.edges.length := by omega
    have hk₀_eq2' : (p₀.edges[d + N]).label = 2 := by simpa [hk0] using hk₀_eq2
    let p_ext := takeFinPath p₀ (d + N + 1)
    have hp_labels : p_ext.labels = List.replicate d 3 ++ List.replicate (N + 1) 2 := by
      rw [OrbitFinPath.labels_def]
      refine List.ext_getElem (by simp [p_ext, takeFinPath, Nat.add_assoc]; omega) fun i h₁ h₂ ↦ ?_
      rw [List.length_map] at h₁
      have hi : i < d + N + 1 := by simp only [p_ext, takeFinPath, List.length_take] at h₁; omega
      rw [List.getElem_map]
      have hpe : p_ext.edges[i]'h₁ = p₀.edges[i]'(by omega) := List.getElem_take
      rw [hpe]
      by_cases hid : i < d
      · rw [List.getElem_append_left (by simp [hid]), List.getElem_replicate,
          A.label_eq_card_of_level_lt hd_conn, hCard]
        rw [p₀.getElem_level i (by omega), hp₀_lvl]; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        by_cases hidn : i < d + N
        · have heq := isE2LiftableFinPath_eq_prefix_of_labels hRev hCard hd hRed hp₀ he₀_init he₀_hi
            i (by omega) (by rw [he₀_len]; exact hidn)
          rw [heq]; exact he₀_hi i (by rw [he₀_len]; exact hidn) (by omega)
        · have hidn_eq : i = d + N := by omega
          subst hidn_eq; exact hk₀_eq2'
    exact hno_succ ⟨p_ext,
      by simpa [p_ext, takeFinPath, OrbitFinPath.isInitial_iff] using hp₀_init, hp_labels⟩
  · let k' := k₀ - 1
    have h0_lt : 0 < p₀.edges.length := by omega
    let q : A.OrbitFinPath :=
      { start := p₀.edges[0].termVertex, edges := p₀.edges.tail
        valid_chain := List.isChain_iff_getElem.mpr fun i hi ↦ by
          rw [List.length_tail] at hi
          simpa [List.getElem_tail] using List.isChain_iff_getElem.mp p₀.valid_chain (i + 1)
            (by omega)
        valid_head := fun hne ↦ by
          have htpos : 0 < p₀.edges.tail.length := List.length_pos_iff.mpr hne
          rw [← List.getElem_zero htpos, List.getElem_tail]
          exact (List.isChain_iff_getElem.mp p₀.valid_chain 0 (by
            rw [List.length_tail] at htpos; omega)).symm }
    obtain ⟨g, hg_init, hqg⟩ := hRev.exists_initial_finPath_isLiftableTo q
    have hqlen : q.edges.length = p₀.edges.length - 1 := p₀.edges.length_tail
    have hglen : g.edges.length = p₀.edges.length - 1 := hqg.length_eq.symm.trans hqlen
    have hg_e2 : A.IsE2LiftableFinPath d hRed g := by
      rw [A.isE2LiftableFinPath_iff]
      refine ⟨hg_init, fun i hi hdi ↦ ?_⟩
      have hi1 : i + 1 < p₀.edges.length := by omega
      have hqi_lift : (q.edges[i]'(by rw [hqlen]; omega)).IsLiftableTo
          (A.reductionEdge d hRed) := by
        have hqeq : q.edges[i]'(by rw [hqlen]; omega) = p₀.edges[i + 1]'hi1 := by
          simp [q, List.getElem_tail]
        rw [hqeq]; exact hp₀_e2 (i + 1) hi1 (by omega)
      have hqg_i : (q.edges[i]'(by rw [hqlen]; omega)).IsLiftableTo (g.edges[i]'hi) :=
        List.forall₂_iff_get.mp ((OrbitFinPath.isLiftableTo_iff q g).mp hqg) |>.2 i
          (by rw [hqlen]; omega) hi
      have hge_lvl : (A.reductionEdge d hRed).level ≤ (g.edges[i]'hi).level := by
        rw [A.reductionEdge_level, g.getElem_level i hi, (g.isInitial_iff_level_eq_zero).mp hg_init]
        omega
      exact hRev.isLiftableTo_of_isLiftableTo_of_level_le hqg_i hqi_lift hge_lvl
    have hk'_lt : d + N + k' < g.edges.length := by omega
    have hk'_ge2 : 2 ≤ (g.edges[d + N + k']'hk'_lt).label := by
      have hle := hRev.labels_forall₂_le_of_isLiftableTo hqg
      have hiq : d + N + k' < q.edges.length := by omega
      have h2 := hle.get (i := d + N + k') (by simpa [OrbitFinPath.labels_def] using hiq)
        (by simpa [OrbitFinPath.labels_def] using hk'_lt)
      have hqeq : q.edges[d + N + k']'hiq = p₀.edges[d + N + k₀]'hk₀_lt := by
        simp only [q, List.getElem_tail, show d + N + k' + 1 = d + N + k₀ by omega]
      simpa [OrbitFinPath.labels_def, hqeq, hk₀_eq2] using h2
    exact Nat.find_min hex_k (by omega : k' < k₀) ⟨g, hg_e2, hk'_lt, by omega⟩

/-- When `0 < cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = N`, the bound `N` satisfies:
1. `1 ≤ N`;
2. every edge at level `≥ d + N` of an `e₂`-liftable branch has label `1`;
3. every edge at level `≥ d + N` of an `e₂`-liftable finite initial path has label `1`, and every
   vertex at level `≥ d + N` along such a path has `3` outgoing edges (each of label `1`). -/
theorem IsReversible.prop_2_blocks [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (hCard : Nat.card Q = 3) {d N : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d)
    (hRed : A.HasReductionEdge d) (hSup : A.twoBlockSup = (N : ℕ∞)) :
    1 ≤ N ∧
      (∀ b : A.OrbitInfPath, A.IsE2LiftableBranch d hRed b → ∀ m : ℕ, d + N ≤ m →
        b.labels m = 1) ∧
      (∀ p : A.OrbitFinPath, A.IsE2LiftableFinPath d hRed p →
        (∀ m : ℕ, ∀ hm : m < p.edges.length, d + N ≤ m → p.edges[m].label = 1) ∧
        (∀ m : ℕ, ∀ hm : m < p.edges.length, d + N - 1 ≤ m →
          (A.outgoingFinset p.edges[m].termVertex).card = 3 ∧
          ∀ e ∈ A.outgoingFinset p.edges[m].termVertex, e.label = 1)) := by
  classical
  have hN : 1 ≤ N := one_le_twoBlockSup_of_hasReductionEdge hRev hCard hd hRed hSup
  have hfin := e2Liftable_label_eq_one_ge_add hRev hCard hd hd_pos hRed hSup
  refine ⟨hN, fun b hb m hdm ↦ ?_, fun p hp ↦ ⟨hfin p hp, fun m hm hdm ↦ ?_⟩⟩
  · have hpre := hfin (b.prefixPath (m + 1))
      ((A.isE2LiftableBranch_iff_forall_prefixPath d hRed b).mp hb (m + 1)) m
      (by simp [OrbitInfPath.prefixPath_edges]) hdm
    have heq : (b.prefixPath (m + 1)).edges[m]'(by
        rw [OrbitInfPath.prefixPath_edges, List.length_ofFn]; exact Nat.lt_succ_self m) =
        b.edges m := by
      simp only [OrbitInfPath.prefixPath_edges, List.getElem_ofFn]
    rw [OrbitInfPath.labels_apply, ← heq]
    exact hpre
  · obtain ⟨hp_init, hp_e2⟩ := (A.isE2LiftableFinPath_iff d hRed p).mp hp
    have hp_lvl : p.level = 0 := (p.isInitial_iff_level_eq_zero).mp hp_init
    let V := p.edges[m].termVertex
    have hV : d ≤ V.level := by rw [OrbitEdge.termVertex_level, p.getElem_level m hm, hp_lvl]; omega
    have hV_dn : d + N ≤ V.level := by
      rw [OrbitEdge.termVertex_level, p.getElem_level m hm, hp_lvl]; omega
    rcases hRev.outgoingFinset_two_extends hCard hd hRed hV with
      ⟨f₂, _, _, hf₂_lift, _, hf₂_lab, _, hset⟩ |
      ⟨f₂, f₂', f₁, h12, h10, h20, _, _, _, hl2, hl2', hl1, hset⟩
    · have hf₂_init : f₂.initVertex = V :=
        (A.mem_outgoingFinset V f₂).mp ((hset f₂).mpr (Or.inl rfl))
      let p_pre := takeFinPath p (m + 1)
      have hpre_len : p_pre.edges.length = m + 1 := by
        simp [p_pre, takeFinPath, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      have hterm_eq : p_pre.termVertex = V := by
        have hne : p_pre.edges ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [OrbitFinPath.termVertex_def, List.getLast?_eq_some_getLast hne, Option.elim_some,
          List.getLast_eq_getElem hne]
        congr 1
        have hidx_lt : p_pre.edges.length - 1 < p.edges.length := by omega
        have heq : p_pre.edges[p_pre.edges.length - 1] =
            p.edges[p_pre.edges.length - 1]'hidx_lt := by
          simp only [p_pre, takeFinPath]; exact List.getElem_take
        rw [heq]
        congr 1; omega
      let p_sub := snocFinPath p_pre f₂ (hf₂_init.trans hterm_eq.symm)
      have hps_len : p_sub.edges.length = m + 2 := by
        simp [p_sub, snocFinPath, hpre_len]
      have hp_sub_e2 : A.IsE2LiftableFinPath d hRed p_sub := by
        rw [A.isE2LiftableFinPath_iff]
        refine ⟨by simpa [p_sub, snocFinPath, p_pre, takeFinPath, OrbitFinPath.isInitial_iff] using
          hp_init, fun i hi hdi ↦ ?_⟩
        rw [hps_len] at hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
        · have hi_p : i < p.edges.length := by omega
          have heq : p_sub.edges[i] = p.edges[i] := by
            simp only [p_sub, snocFinPath]
            rw [List.getElem_append_left (by omega)]
            simp only [p_pre, takeFinPath]; exact List.getElem_take
          rw [heq]; exact hp_e2 i hi_p hdi
        · have heq : p_sub.edges[m + 1] = f₂ := by
            simp only [p_sub, snocFinPath]
            rw [List.getElem_append_right (by omega)]
            simp [hpre_len]
          rw [heq]; exact hf₂_lift
      have h1 := hfin p_sub hp_sub_e2 (m + 1) (by omega) (by omega)
      have heq : p_sub.edges[m + 1]'(by omega) = f₂ := by
        simp only [p_sub, snocFinPath]
        rw [List.getElem_append_right (by omega)]
        simp [hpre_len]
      rw [heq, hf₂_lab] at h1; omega
    · have hS : A.outgoingFinset V = {f₂, f₂', f₁} := by
        ext e; rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun e he ↦ ?_⟩
      · rw [hS, Finset.card_insert_of_notMem (by simp [h12, h10]), Finset.card_pair h20]
      · rw [hset] at he; rcases he with rfl | rfl | rfl <;> assumption

/-! ### 3. Proposition 25: Uniform Order Bound for Cyclically Orbital Words -/

private def restrictComp {Q X : Type*} (A : Mealy Q X) (C : A.Component) : Mealy C.supp X where
  δ i x := ⟨A.δ i x.1, A.δ_mem_supp_of_mem_supp x.2 i⟩
  ρ x := A.ρ x.1

private theorem restrictComp_prodState {Q X : Type*} (A : Mealy Q X) (C : A.Component)
    (x : C.supp) (s : List X) : (A.restrictComp C).prodState x s = A.prodState x.1 s := by
  induction s generalizing x with
  | nil => simp | cons i s ih => rw [prodState_cons, prodState_cons, ih]; rfl

private def transportComp {Q₁ Q₂ X : Type*} (M : Mealy Q₁ X) (e : Q₁ ≃ Q₂) : Mealy Q₂ X :=
  ⟨fun i q ↦ e (M.δ i (e.symm q)), fun q ↦ M.ρ (e.symm q)⟩

private theorem transportComp_prodState {Q₁ Q₂ X : Type*} (M : Mealy Q₁ X) (e : Q₁ ≃ Q₂)
    (q : Q₁) (s : List X) : (M.transportComp e).prodState (e q) s = M.prodState q s := by
  induction s generalizing q with
  | nil => simp
  | cons i s ih =>
    rw [prodState_cons, prodState_cons]
    have hρ : (M.transportComp e).ρ (e q) i = M.ρ q i :=
      congrArg (M.ρ · i) (e.symm_apply_apply q)
    have hδ : (M.transportComp e).δ i (e q) = e (M.δ i q) :=
      congrArg (fun z ↦ e (M.δ i z)) (e.symm_apply_apply q)
    rw [hρ, hδ, ih]

private theorem IsReversible.wordComponentSize_le_of_isE2Liftable [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d N : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) {w : List Q} (hw : A.IsOrbital d hRed w) :
    A.wordComponentSize w ≤ Nat.card Q ^ (d + N) := by
  have h1 := (hRev.prop_2_blocks hCard hd hd_pos hRed hSup).2.2 (A.pathOfWord w)
    ((A.isOrbital_iff d hRed w).mp hw) |>.1
  let p := A.pathOfWord w
  have hterm : p.termVertex = ⟨w.length, A.wordComponent w⟩ := A.termVertex_pathOfWord w
  have hcard_init : ∀ e : A.OrbitEdge, Nat.card e.initVertex.comp.supp = Nat.card e.src.supp :=
    fun e ↦ by rw [OrbitEdge.initVertex_def]
  have hcard_term : ∀ e : A.OrbitEdge, Nat.card e.termVertex.comp.supp = Nat.card e.dst.supp :=
    fun e ↦ by rw [OrbitEdge.termVertex_def]
  have hstart_le : Nat.card p.start.comp.supp ≤ Nat.card Q ^ 0 := by
    have hs : p.start = A.orbitRoot := (p.isInitial_iff).mp (A.isInitial_pathOfWord w)
    rw [hs, pow_zero]; exact A.natCard_orbitRoot_supp.le
  have hstep : ∀ k (hk : 0 < k) (hk_len : k ≤ p.edges.length),
      Nat.card (p.edges[k - 1]'(by omega)).dst.supp ≤ Nat.card Q ^ min k (d + N) := by
    intro k hk hk_len
    induction k with
    | zero => omega
    | succ k ih =>
      have hsub : p.edges[k + 1 - 1]'(by omega) = p.edges[k]'hk_len := by congr 1
      rw [hsub, hRev.natCard_dst_eq_mul_label, ← hcard_init]
      have hsrc_le : Nat.card (p.edges[k]'hk_len).initVertex.comp.supp ≤
          Nat.card Q ^ min k (d + N) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [List.getElem_zero hk_len, p.valid_head (List.ne_nil_of_length_pos hk_len),
            Nat.zero_min]
          exact hstart_le
        · have hc := List.isChain_iff_getElem.mp p.valid_chain (k - 1) (by omega)
          have hidx : k - 1 + 1 = k := by omega
          simp_rw [hidx] at hc
          rw [← congrArg (fun V : A.OrbitVertex ↦ Nat.card V.comp.supp) hc, hcard_term]
          exact ih hk0 (by omega)
      by_cases hk_dn : k < d + N
      · rw [Nat.min_eq_left hk_dn.le] at hsrc_le
        rw [Nat.min_eq_left hk_dn, pow_succ]
        exact Nat.mul_le_mul hsrc_le (hRev.label_le_card _)
      · have hlab1 : (p.edges[k]'hk_len).label = 1 := h1 k hk_len (by omega)
        rw [Nat.min_eq_right (by omega)] at hsrc_le
        rw [hlab1, mul_one, Nat.min_eq_right (by omega)]
        exact hsrc_le
  have hQ_pos : 0 < Nat.card Q := by omega
  rcases Nat.eq_zero_or_pos p.edges.length with hlen0 | hlen_pos
  · have hw0 : w = [] := by
      have hp_len : p.length = w.length := A.length_pathOfWord w
      exact List.length_eq_zero_iff.mp (by change p.edges.length = _ at hp_len; omega)
    rw [hw0, wordComponentSize_nil]; exact Nat.one_le_pow _ _ hQ_pos
  · have hne : p.edges ≠ [] := List.ne_nil_of_length_pos hlen_pos
    have hterm_edge : p.termVertex = (p.edges[p.edges.length - 1]'(by omega)).termVertex := by
      rw [OrbitFinPath.termVertex_def, List.getLast?_eq_some_getLast hne, Option.elim_some,
        List.getLast_eq_getElem hne]
    have hcard_eq : A.wordComponentSize w =
        Nat.card (p.edges[p.edges.length - 1]'(by omega)).dst.supp := by
      rw [wordComponentSize_apply, ← hcard_term, ← hterm_edge, hterm]
    rw [hcard_eq]
    exact (hstep p.edges.length hlen_pos le_rfl).trans
      (Nat.pow_le_pow_right hQ_pos (Nat.min_le_right _ _))

/-- When `0 < cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = N`, there is a constant
`B > 0` (independent of `u`) such that every cyclically orbital word `u` induces an element
`u_* ∈ ⟨A⟩` of finite order at most `B`. -/
theorem IsReversible.exists_uniform_orderOf_bound_cyclicallyOrbital [Finite Q] [Finite X]
    {A : Mealy Q X} (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3)
    {d N : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) :
    ∃ B : ℕ, 0 < B ∧ ∀ u : List Q, A.IsCyclicallyOrbital d hRed u →
      IsOfFinOrder (A.wordToTreeAut hInv u) ∧ orderOf (A.wordToTreeAut hInv u) ≤ B := by
  classical
  let B₀ := Nat.card Q ^ (d + N)
  have hB₀_pos : 0 < B₀ := pow_pos (by omega : 0 < Nat.card Q) _
  let Idx := Σ k : Fin (B₀ + 1), Mealy (Fin k.1) X × Fin k.1
  have hIdx_fin : Finite Idx := by
    have _ : ∀ k : Fin (B₀ + 1), Finite (Mealy (Fin k.1) X) := fun k ↦
      Finite.of_equiv ((X → Fin k.1 → Fin k.1) × (Fin k.1 → X → X))
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun M ↦ ⟨M.δ, M.ρ⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    infer_instance
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have hIdx_ne : Nonempty Idx :=
    ⟨⟨⟨1, by omega⟩, (⟨fun _ q ↦ q, fun _ i ↦ i⟩, ⟨0, Nat.one_pos⟩)⟩⟩
  let B := Fintype.card Idx
  refine ⟨B, Fintype.card_pos, fun u hu ↦ ?_⟩
  let φ : Fin (B + 1) → Idx := fun n ↦
    let wn := wordPow u n.1
    let C := A.wordComponent wn
    have _ : Finite (List.Vector Q wn.length) :=
      Finite.of_equiv _ (Equiv.vectorEquivFin Q wn.length).symm
    have _ : Finite C.supp := Subtype.finite
    let e : C.supp ≃ Fin (Nat.card C.supp) := Finite.equivFinOfCardEq rfl
    let M := ((A.pow wn.length).restrictComp C).transportComp e
    let wC : C.supp := ⟨vecOfList wn, by
      dsimp only [C]; rw [A.wordComponent_apply]
      exact (A.pow wn.length).self_mem_supp_componentOf _⟩
    have hcard_le : Nat.card C.supp ≤ B₀ := by
      simpa only [C, wordComponentSize_apply] using
        hRev.wordComponentSize_le_of_isE2Liftable hCard hd hd_pos hRed hSup (hu n.1)
    ⟨⟨Nat.card C.supp, Nat.lt_succ_of_le hcard_le⟩, (M, e wC)⟩
  have hφ_prop : ∀ n : Fin (B + 1), (φ n).2.1.prodState (φ n).2.2 =
      A.prodWord (wordPow u n.1) := fun n ↦ funext fun s ↦ by
    dsimp only [φ]
    rw [transportComp_prodState, restrictComp_prodState, pow_prodState_apply, toList_vecOfList]
  have hlt : Fintype.card Idx < Fintype.card (Fin (B + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self B
  obtain ⟨p, q, hpq_ne, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
  wlog hpq : p.1 < q.1 with hsym
  · have hqp : q.1 < p.1 := lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hpq_ne.symm)
    have heq : A.wordToTreeAut hInv (wordPow u q.1) = A.wordToTreeAut hInv (wordPow u p.1) := by
      rw [A.wordToTreeAut_eq_iff hInv, ← hφ_prop q, ← hφ_prop p, hφ]
    have hpq' : A.wordToTreeAut hInv u ^ q.1 = A.wordToTreeAut hInv u ^ p.1 := by
      simpa using heq
    have hpow : A.wordToTreeAut hInv u ^ (p.1 - q.1) = 1 := mul_left_cancel
      (a := A.wordToTreeAut hInv u ^ q.1)
      (by rw [← pow_add, Nat.add_sub_of_le hqp.le, mul_one]; exact hpq'.symm)
    have hfin : IsOfFinOrder (A.wordToTreeAut hInv u) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p.1 - q.1, Nat.sub_pos_of_lt hqp, hpow⟩
    refine ⟨hfin, (orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hqp) hpow).trans ?_⟩
    have hq_lt : p.1 < B + 1 := p.2; omega
  · have heq : A.wordToTreeAut hInv (wordPow u p.1) = A.wordToTreeAut hInv (wordPow u q.1) := by
      rw [A.wordToTreeAut_eq_iff hInv, ← hφ_prop p, ← hφ_prop q, hφ]
    have hpq' : A.wordToTreeAut hInv u ^ p.1 = A.wordToTreeAut hInv u ^ q.1 := by
      simpa using heq
    have hpow : A.wordToTreeAut hInv u ^ (q.1 - p.1) = 1 := mul_left_cancel
      (a := A.wordToTreeAut hInv u ^ p.1)
      (by rw [← pow_add, Nat.add_sub_of_le hpq.le, mul_one]; exact hpq'.symm)
    have hfin : IsOfFinOrder (A.wordToTreeAut hInv u) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨q.1 - p.1, Nat.sub_pos_of_lt hpq, hpow⟩
    refine ⟨hfin, (orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hpq) hpow).trans ?_⟩
    have hq_lt : q.1 < B + 1 := q.2; omega

/-! ### 4. Proposition 26: Bounded Power Equivalent to Cyclically Orbital -/

private theorem list_prefix_append_left {α : Type*} (p : List α) {a b : List α} (h : a <+: b) :
    p ++ a <+: p ++ b := by
  obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [← ht, List.append_assoc]⟩

private theorem exists_maximal_orbital_prefix_nat [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d : ℕ} (hd : A.connectionDegree = (d : ℕ∞))
    (hRed : A.HasReductionEdge d) :
    ∃ v : List Q, d ≤ v.length ∧ A.IsOrbital d hRed v ∧
      ∀ w : List Q, A.IsOrbital d hRed (v ++ w) →
        ∀ f : List Q, f.length = d → f <:+: w → f <:+: v := by
  classical
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (List.Vector Q d) := Fintype.ofEquiv (Fin d → Q) (Equiv.vectorEquivFin Q d).symm
  let _ : DecidableEq (List.Vector Q d) := inferInstance
  let IsOrbStream : (ℕ → Q) → Prop := fun u ↦ ∀ m : ℕ, A.IsOrbital d hRed (streamPrefix u m)
  have take_sp : ∀ (u : ℕ → Q) {m n : ℕ}, m ≤ n →
      (streamPrefix u n).take m = streamPrefix u m := fun u {m n} hmn ↦
    List.ext_getElem (by simp [hmn]) fun k h₁ h₂ ↦ by simp [streamPrefix_def]
  have hex_stream : ∀ w : List Q, A.IsOrbital d hRed w →
      ∃ u : ℕ → Q, IsOrbStream u ∧ streamPrefix u w.length = w := fun w hw ↦ by
    let step : ∀ m : ℕ, {l : List Q // l.length = w.length + m ∧ A.IsOrbital d hRed l} →
        {l : List Q // l.length = w.length + (m + 1) ∧ A.IsOrbital d hRed l} := fun m s ↦
      let hx := hRev.exists_two_orbital_extensions hCard hd hRed s.2.2
      ⟨s.1 ++ [Classical.choose hx], by simp [s.2.1, Nat.add_assoc],
        (Classical.choose_spec (Classical.choose_spec hx)).2.1⟩
    let chain : ∀ m : ℕ, {l : List Q // l.length = w.length + m ∧ A.IsOrbital d hRed l} :=
      Nat.rec ⟨w, rfl, hw⟩ step
    have hchain_mono : ∀ {m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) (hk : k < w.length + m₁),
        (chain m₁).1[k]'(by rw [(chain m₁).2.1]; exact hk) =
          (chain m₂).1[k]'(by rw [(chain m₂).2.1]; omega) := fun {m₁ m₂ k} hm hk ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction t with
      | zero => rfl
      | succ t ih =>
        have hk' : k < (chain (m₁ + t)).1.length := by rw [(chain (m₁ + t)).2.1]; omega
        rw [ih (Nat.le_add_right m₁ t)]
        change _ = (step (m₁ + t) (chain (m₁ + t))).1[k]'(by
          rw [(chain (m₁ + t + 1)).2.1]; omega)
        dsimp only [step]
        exact (List.getElem_append_left hk').symm
    let u : ℕ → Q := fun k ↦
      (chain (k + 1)).1[k]'(by rw [(chain (k + 1)).2.1]; omega)
    have hsp_chain : ∀ m : ℕ, streamPrefix u (w.length + m) = (chain m).1 := fun m ↦
      List.ext_getElem (by simp [(chain m).2.1]) fun k h₁ h₂ ↦ by
        have hget : (streamPrefix u (w.length + m))[k]'h₁ = u k := by
          simp only [streamPrefix_def, List.getElem_ofFn]
        rw [hget]; dsimp only [u]
        have hk : k < w.length + m := by simpa [(chain m).2.1] using h₂
        rcases le_or_gt (k + 1) m with hkm | hmk
        · exact hchain_mono hkm (by omega)
        · exact (hchain_mono hmk.le hk).symm
    refine ⟨u, fun m ↦ ?_, by have := hsp_chain 0; simpa [chain] using this⟩
    rcases le_or_gt m w.length with hmw | hwm
    · have hpre : streamPrefix u m <+: streamPrefix u w.length := by
        rw [← take_sp u hmw]; exact List.take_prefix m _
      rw [← Nat.add_zero w.length, hsp_chain 0] at hpre
      exact hRev.isOrbital_of_prefix hRed hpre hw
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hwm.le
      rw [hsp_chain r]; exact (chain r).2.2
  obtain ⟨u_init, hu_init, _⟩ := hex_stream [] (A.isOrbital_of_length_le d hRed (Nat.zero_le d))
  let streamFacts : (ℕ → Q) → Finset (List.Vector Q d) := fun u ↦
    Finset.univ.filter fun f ↦ ∃ m : ℕ, f.toList <:+: streamPrefix u m
  let S_sizes : Set ℕ := {k : ℕ | ∃ u : ℕ → Q, IsOrbStream u ∧ (streamFacts u).card = k}
  have hS_bdd : BddAbove S_sizes :=
    ⟨Fintype.card (List.Vector Q d), by rintro _ ⟨u, _, rfl⟩; exact Finset.card_le_univ _⟩
  have hS_ne : S_sizes.Nonempty := ⟨(streamFacts u_init).card, u_init, hu_init, rfl⟩
  let maxCard := sSup S_sizes
  have hmax_mem : maxCard ∈ S_sizes := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨u₀, hu₀_orb, hu₀_card⟩ := hmax_mem
  let wit : List.Vector Q d → ℕ := fun f ↦
    if h : ∃ m : ℕ, f.toList <:+: streamPrefix u₀ m then Classical.choose h else 0
  let M := max d ((streamFacts u₀).sup wit)
  let v := streamPrefix u₀ M
  have hv_facts : ∀ f : List.Vector Q d, f ∈ streamFacts u₀ → f.toList <:+: v := fun f hf ↦ by
    have hex : ∃ m : ℕ, f.toList <:+: streamPrefix u₀ m := (Finset.mem_filter.mp hf).2
    have hle : Classical.choose hex ≤ M := by
      have h1 : wit f = Classical.choose hex := by simp [wit, hex]
      exact le_trans (h1 ▸ Finset.le_sup (f := wit) hf) (le_max_right d _)
    have hpre : streamPrefix u₀ (Classical.choose hex) <+: v := by
      dsimp only [v]; rw [← take_sp u₀ hle]; exact List.take_prefix _ _
    exact (Classical.choose_spec hex).trans hpre.isInfix
  refine ⟨v, by simp [v, M], hu₀_orb M, fun w hvw f hflen hfw ↦ ?_⟩
  obtain ⟨u', hu'_orb, hu'_pre⟩ := hex_stream (v ++ w) hvw
  have hsub : streamFacts u₀ ⊆ streamFacts u' := fun g hg ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (v ++ w).length, ?_⟩
    rw [hu'_pre]
    exact (hv_facts g hg).trans (List.prefix_append v w).isInfix
  have hle_card : (streamFacts u').card ≤ (streamFacts u₀).card := by
    rw [hu₀_card]
    exact le_csSup hS_bdd ⟨u', hu'_orb, rfl⟩
  have heq_facts : streamFacts u' = streamFacts u₀ :=
    (Finset.eq_of_subset_of_card_le hsub hle_card).symm
  let vf : List.Vector Q d := ⟨f, hflen⟩
  have hf_mem' : vf ∈ streamFacts u' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ vf, (v ++ w).length, by
      rw [hu'_pre]; exact hfw.trans (List.suffix_append v w).isInfix⟩
  rw [heq_facts] at hf_mem'
  exact hv_facts vf hf_mem'

private theorem orbital_bridge_trivial [Finite Q] [Finite X] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d N : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) {v : List Q} (_hv_len : d ≤ v.length)
    (hv_orb : A.IsOrbital d hRed v)
    (hv_nat : ∀ w : List Q, A.IsOrbital d hRed (v ++ w) →
      ∀ f : List Q, f.length = d → f <:+: w → f <:+: v)
    {p : List Q} (hp_orb : A.IsOrbital d hRed (v ++ p)) (a_next : Q) :
    ∃ u₁ : List Q, d ≤ u₁.length ∧ A.wordToTreeAut hInv u₁ = 1 ∧
      A.IsOrbital d hRed (v ++ p ++ u₁ ++ [a_next]) := by
  obtain ⟨v₀, hv₀_orb⟩ := hRev.exists_orbital_extension_ending_with hInv hCard hd hd_pos hRed
    hv_orb a_next
  have hv₀_pre : A.IsOrbital d hRed (v ++ v₀) :=
    hRev.isOrbital_of_prefix hRed (List.prefix_append (v ++ v₀) [a_next]) hv₀_orb
  obtain ⟨r, hrlen, hpr, hv₀r⟩ :=
    hRev.exists_common_orbital_suffix hCard hd hRed hp_orb hv₀_pre d
  have hr_inf_v : r <:+: v := hv_nat (p ++ r) (by simpa [List.append_assoc] using hpr) r hrlen
    (List.suffix_append p r).isInfix
  obtain ⟨v_r, s_v, hv_decomp⟩ := hr_inf_v
  let u₁' := r ++ s_v ++ v₀
  have hu₁'_len : d ≤ u₁'.length := by simp [u₁', hrlen]
  have hr_pfx_u₁' : r <+: u₁' := by
    dsimp only [u₁']; rw [List.append_assoc]; exact List.prefix_append r (s_v ++ v₀)
  have hu₁'r_orb : A.IsOrbital d hRed (u₁' ++ r) := by
    have heq : v_r ++ (u₁' ++ r) = v ++ v₀ ++ r := by
      simp only [u₁', ← List.append_assoc, hv_decomp]
    exact hRev.isOrbital_of_suffix hRed ⟨v_r, heq⟩ hv₀r
  have hu₁'_cyc : A.IsCyclicallyOrbital d hRed u₁' :=
    hRev.isCyclicallyOrbital_of_prefix_append hRed hr_pfx_u₁' hrlen.ge hu₁'r_orb
  obtain ⟨B, _, hB⟩ :=
    hRev.exists_uniform_orderOf_bound_cyclicallyOrbital hInv hCard hd hd_pos hRed hSup
  obtain ⟨hfin_u₁', _⟩ := hB u₁' hu₁'_cyc
  let q := orderOf (A.wordToTreeAut hInv u₁')
  have hq_pos : 0 < q := hfin_u₁'.orderOf_pos
  have hq_pow : A.wordToTreeAut hInv u₁' ^ q = 1 := pow_orderOf_eq_one _
  let u₁ := wordPow u₁' q
  have hu₁_len : d ≤ u₁.length := by
    rw [length_wordPow]
    exact hu₁'_len.trans (Nat.le_mul_of_pos_left u₁'.length hq_pos)
  have hu₁_one : A.wordToTreeAut hInv u₁ = 1 := by
    rw [wordToTreeAut_wordPow]; exact hq_pow
  have hu₁'_next : A.IsOrbital d hRed (u₁' ++ [a_next]) := by
    have heq : v_r ++ (u₁' ++ [a_next]) = v ++ v₀ ++ [a_next] := by
      simp only [u₁', ← List.append_assoc, hv_decomp]
    exact hRev.isOrbital_of_suffix hRed ⟨v_r, heq⟩ hv₀_orb
  obtain ⟨q', hqq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (Nat.sub_add_cancel hq_pos).symm⟩
  have hu₁_next : A.IsOrbital d hRed (u₁ ++ [a_next]) := by
    have hpre_r : A.IsOrbital d hRed (wordPow u₁' q' ++ r) := by
      rcases eq_or_ne q' 0 with rfl | _
      · simpa using A.isOrbital_of_length_le d hRed hrlen.le
      · have hpfx : wordPow u₁' q' ++ r <+: wordPow u₁' (q' + 1) := by
          rw [wordPow_succ']
          exact list_prefix_append_left (wordPow u₁' q') hr_pfx_u₁'
        exact hRev.isOrbital_of_prefix hRed hpfx (hu₁'_cyc (q' + 1))
    have hsuf_next : A.IsOrbital d hRed (r ++ (s_v ++ v₀ ++ [a_next])) := by
      simpa [u₁', List.append_assoc] using hu₁'_next
    have hsplice := hRev.isOrbital_append_of_overlap hRed hrlen.ge hpre_r hsuf_next
    have heq : wordPow u₁' q' ++ r ++ (s_v ++ v₀ ++ [a_next]) = u₁ ++ [a_next] := by
      rw [show u₁ = wordPow u₁' (q' + 1) from hqq' ▸ rfl, wordPow_succ']
      simp [u₁', List.append_assoc]
    rwa [heq] at hsplice
  have hr_pfx_u₁ : r <+: u₁ := by
    rw [show u₁ = wordPow u₁' (q' + 1) from hqq' ▸ rfl, wordPow_succ]
    exact hr_pfx_u₁'.trans (List.prefix_append u₁' _)
  obtain ⟨u₁_tail, hu₁_tail⟩ := hr_pfx_u₁
  have hu₁_next' : A.IsOrbital d hRed (r ++ (u₁_tail ++ [a_next])) := by
    rwa [← List.append_assoc, hu₁_tail]
  have hfinal := hRev.isOrbital_append_of_overlap hRed hrlen.ge hpr hu₁_next'
  refine ⟨u₁, hu₁_len, hu₁_one, ?_⟩
  rw [List.append_assoc (v ++ p) r, ← List.append_assoc r u₁_tail, hu₁_tail,
    ← List.append_assoc] at hfinal
  exact hfinal

private theorem extend_block [Finite Q] [Finite X] {A : Mealy Q X} (hInv : A.IsInvertible)
    (hRev : A.IsReversible) (hCard : Nat.card Q = 3) {d N : ℕ}
    (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) {v : List Q} (hv_len : d ≤ v.length)
    (hv_orb : A.IsOrbital d hRed v)
    (hv_nat : ∀ w : List Q, A.IsOrbital d hRed (v ++ w) →
      ∀ f : List Q, f.length = d → f <:+: w → f <:+: v)
    (b : List Q) : ∀ (P : List Q) (x next_hd : Q), A.IsOrbital d hRed (v ++ P ++ [x]) →
      ∃ u₁ rest : List Q, d ≤ u₁.length ∧
        A.wordToTreeAut hInv ([x] ++ u₁ ++ rest) = A.wordToTreeAut hInv (x :: b) ∧
        A.IsOrbital d hRed (v ++ P ++ ([x] ++ u₁ ++ rest) ++ [next_hd]) := by
  induction b with
  | nil =>
    intro P x next_hd hP
    obtain ⟨u₁, hu₁_len, hu₁_one, horb⟩ := orbital_bridge_trivial hInv hRev hCard hd hd_pos hRed
      hSup hv_len hv_orb hv_nat (by simpa [List.append_assoc] using hP) next_hd
    refine ⟨u₁, [], hu₁_len, ?_, by simpa [List.append_assoc] using horb⟩
    rw [List.append_nil, wordToTreeAut_append, hu₁_one, one_mul]
  | cons y b ih =>
    intro P x next_hd hP
    obtain ⟨u₁, hu₁_len, hu₁_one, horb1⟩ := orbital_bridge_trivial hInv hRev hCard hd hd_pos hRed
      hSup hv_len hv_orb hv_nat (by simpa [List.append_assoc] using hP) y
    obtain ⟨u₂, rest₂, _, htree₂, horb2⟩ := ih (P ++ [x] ++ u₁) y next_hd
      (by simpa [List.append_assoc] using horb1)
    refine ⟨u₁, [y] ++ u₂ ++ rest₂, hu₁_len, ?_, by simpa [List.append_assoc] using horb2⟩
    calc
      A.wordToTreeAut hInv ([x] ++ u₁ ++ ([y] ++ u₂ ++ rest₂))
        = A.wordToTreeAut hInv ([y] ++ u₂ ++ rest₂) * A.wordToTreeAut hInv ([x] ++ u₁) :=
          A.wordToTreeAut_append hInv _ _
      _ = A.wordToTreeAut hInv (y :: b) * (A.wordToTreeAut hInv u₁ * A.wordToTreeAut hInv [x]) := by
          rw [htree₂, A.wordToTreeAut_append hInv [x] u₁]
      _ = A.wordToTreeAut hInv (x :: y :: b) := by
          rw [hu₁_one, one_mul, ← A.wordToTreeAut_append hInv [x] (y :: b), List.singleton_append]

private theorem wordToTreeAut_flatten {A : Mealy Q X} (hInv : A.IsInvertible)
    (l : List (List Q)) (a : List Q)
    (h : ∀ w ∈ l, A.wordToTreeAut hInv w = A.wordToTreeAut hInv a) :
    A.wordToTreeAut hInv l.flatten = A.wordToTreeAut hInv (wordPow a l.length) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.flatten_cons, List.length_cons, wordPow_succ, wordToTreeAut_append,
      wordToTreeAut_append, h w (by simp), ih fun z hz ↦ h z (by simp [hz])]

/-- When `0 < cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = N`, every non-empty word
`w` induces the same tree automorphism as an orbital word `w'` whose connected component has
cardinality at most `Nat.card Q ^ (d + N)`. -/
theorem IsReversible.exists_equiv_isOrbital [Finite Q] [Finite X] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3)
    {d N : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) {w : List Q} (hw : w ≠ []) :
    ∃ w' : List Q, A.IsOrbital d hRed w' ∧
      A.wordToTreeAut hInv w' = A.wordToTreeAut hInv w ∧
      A.wordComponentSize w' ≤ Nat.card Q ^ (d + N) := by
  rcases w with _ | ⟨a₀, b⟩
  · exact absurd rfl hw
  obtain ⟨v, hv_len, hv_orb, hv_nat⟩ := exists_maximal_orbital_prefix_nat hRev hCard hd hRed
  obtain ⟨u₀, hu₀⟩ := hRev.exists_orbital_extension_ending_with hInv hCard hd hd_pos hRed hv_orb a₀
  obtain ⟨u₁, rest, _, htree, horb⟩ :=
    extend_block hInv hRev hCard hd hd_pos hRed hSup hv_len hv_orb hv_nat b u₀ a₀ a₀ hu₀
  let w' := [a₀] ++ u₁ ++ rest
  have hw'_orb : A.IsOrbital d hRed w' :=
    hRev.isOrbital_of_infix hRed ⟨v ++ u₀, [a₀], by simp only [w', List.append_assoc]⟩ horb
  exact ⟨w', hw'_orb, htree,
    hRev.wordComponentSize_le_of_isE2Liftable hCard hd hd_pos hRed hSup hw'_orb⟩

/-- When `0 < cd(A) = d < ∞`, `HasReductionEdge d`, and `twoBlockSup = N`, there exists a constant
`B > 0` (`Nat.card Q ^ d`) such that every non-empty word `w` admits a power `1 ≤ k ≤ B` inducing
the same tree automorphism as some non-empty cyclically orbital word `c`. -/
theorem IsReversible.exists_pow_equiv_cyclicallyOrbital [Finite Q] [Finite X] {A : Mealy Q X}
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (hCard : Nat.card Q = 3)
    {d N : ℕ} (hd : A.connectionDegree = (d : ℕ∞)) (hd_pos : 0 < d) (hRed : A.HasReductionEdge d)
    (hSup : A.twoBlockSup = (N : ℕ∞)) :
    ∃ B : ℕ, 0 < B ∧ ∀ w : List Q, w ≠ [] →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ∃ c : List Q, c ≠ [] ∧ A.IsCyclicallyOrbital d hRed c ∧
        A.wordToTreeAut hInv (wordPow w k) = A.wordToTreeAut hInv c := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let M := Nat.card Q ^ d
  have hM_pos : 0 < M := pow_pos (by omega : 0 < Nat.card Q) d
  refine ⟨M, hM_pos, fun w hw ↦ ?_⟩
  rcases w with _ | ⟨a₀, b⟩
  · exact absurd rfl hw
  obtain ⟨v, hv_len, hv_orb, hv_nat⟩ := exists_maximal_orbital_prefix_nat hRev hCard hd hRed
  obtain ⟨u₀, hu₀⟩ := hRev.exists_orbital_extension_ending_with hInv hCard hd hd_pos hRed hv_orb a₀
  let State := { P : List Q // A.IsOrbital d hRed (v ++ P ++ [a₀]) }
  let step : State → State × (List Q × List.Vector Q d) := fun s ↦
    let hex := extend_block hInv hRev hCard hd hd_pos hRed hSup hv_len hv_orb hv_nat b s.1 a₀ a₀ s.2
    let u₁ := Classical.choose hex
    let rest := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    let blk := [a₀] ++ u₁ ++ rest
    let r : List.Vector Q d := ⟨u₁.take d, by rw [List.length_take, Nat.min_eq_left hspec.1]⟩
    (⟨s.1 ++ blk, by simpa [blk, u₁, rest, List.append_assoc] using hspec.2.2⟩, (blk, r))
  let P₀ : ℕ → State :=
    Nat.rec ⟨u₀, by simpa [List.append_assoc] using hu₀⟩ fun _ prev ↦ (step prev).1
  let block : ℕ → List Q := fun i ↦ (step (P₀ i)).2.1
  let pfxR : ℕ → List.Vector Q d := fun i ↦ (step (P₀ i)).2.2
  have hP_succ : ∀ i : ℕ, (P₀ (i + 1)).1 = (P₀ i).1 ++ block i := fun _ ↦ rfl
  have hP_add : ∀ i k : ℕ, (P₀ (i + k)).1 =
      (P₀ i).1 ++ (List.ofFn fun t : Fin k ↦ block (i + t.1)).flatten := fun i k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hP_succ, ih, List.ofFn_succ', List.concat_eq_append,
        List.flatten_append, List.flatten_singleton, List.append_assoc]
  have hblock_spec : ∀ i : ℕ, A.wordToTreeAut hInv (block i) = A.wordToTreeAut hInv (a₀ :: b) ∧
      ([a₀] ++ (pfxR i).toList) <+: block i := fun i ↦ by
    dsimp only [block, pfxR, step]
    let prev := P₀ i
    let hex := extend_block hInv hRev hCard hd hd_pos hRed hSup hv_len hv_orb hv_nat b
      prev.1 a₀ a₀ prev.2
    let u₁ := Classical.choose hex
    let rest := Classical.choose (Classical.choose_spec hex)
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    refine ⟨hspec.2.1, ?_⟩
    change [a₀] ++ u₁.take d <+: [a₀] ++ u₁ ++ rest
    rw [List.append_assoc]
    exact list_prefix_append_left [a₀] ((List.take_prefix d u₁).trans (List.prefix_append u₁ rest))
  have hlt : Fintype.card (List.Vector Q d) < Fintype.card (Fin (M + 1)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.vectorEquivFin Q d), Nat.card_fun,
      Nat.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self M
  obtain ⟨i, j, hij_ne, hij_r⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (M + 1) ↦ pfxR k.1) hlt
  have hfin : ∀ {i₀ j₀ : ℕ}, i₀ < j₀ → j₀ ≤ M → pfxR i₀ = pfxR j₀ →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ ∃ c : List Q, c ≠ [] ∧ A.IsCyclicallyOrbital d hRed c ∧
        A.wordToTreeAut hInv (wordPow (a₀ :: b) k) = A.wordToTreeAut hInv c := by
    intro i₀ j₀ hij hjM hr_eq
    let k := j₀ - i₀
    let blks := List.ofFn fun t : Fin k ↦ block (i₀ + t.1)
    let c := blks.flatten
    have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hij
    have hkM : k ≤ M := by omega
    let r := [a₀] ++ (pfxR i₀).toList
    have hr_len : d ≤ r.length := by simp [r, (pfxR i₀).toList_length]
    have hr_pfx_c : r <+: c := by
      have hblks : blks = block i₀ :: List.ofFn fun t : Fin (k - 1) ↦ block (i₀ + (t.1 + 1)) := by
        refine List.ext_getElem (by simp [blks]; omega) fun t h₁ h₂ ↦ ?_
        rcases t with _ | t
        · simp [blks]
        · simp [blks]
      rw [show c = blks.flatten from rfl, hblks, List.flatten_cons]
      exact (hblock_spec i₀).2.trans (List.prefix_append _ _)
    have hc_ne : c ≠ [] := fun h0 ↦ by
      have := hr_pfx_c.length_le; rw [h0, List.length_nil] at this; simp [r] at this
    have hr_pfx_j : r <+: block j₀ := by
      have := (hblock_spec j₀).2; rwa [← hr_eq] at this
    obtain ⟨rem, hrem⟩ := hr_pfx_j
    have hdecomp : (P₀ j₀).1 = (P₀ i₀).1 ++ c := by
      simpa [c, blks, k, Nat.add_sub_of_le hij.le] using hP_add i₀ k
    have hcr_inf : c ++ r <:+: v ++ (P₀ (j₀ + 1)).1 ++ [a₀] := by
      refine ⟨v ++ (P₀ i₀).1, rem ++ [a₀], ?_⟩
      rw [hP_succ j₀, hdecomp, ← hrem]
      simp [List.append_assoc]
    have hcr_orb : A.IsOrbital d hRed (c ++ r) :=
      hRev.isOrbital_of_infix hRed hcr_inf (P₀ (j₀ + 1)).2
    have hc_cyc : A.IsCyclicallyOrbital d hRed c :=
      hRev.isCyclicallyOrbital_of_prefix_append hRed hr_pfx_c hr_len hcr_orb
    have htree_c : A.wordToTreeAut hInv (wordPow (a₀ :: b) k) = A.wordToTreeAut hInv c := by
      have hw := wordToTreeAut_flatten hInv blks (a₀ :: b) fun w hw ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_ofFn.mp hw
        exact (hblock_spec (i₀ + t.1)).1
      simpa [c, blks, List.length_ofFn] using hw.symm
    exact ⟨k, hk1, hkM, c, hc_ne, hc_cyc, htree_c⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt' | hgt'
  · exact hfin hlt' (Nat.lt_succ_iff.mp j.2) hij_r
  · exact hfin hgt' (Nat.lt_succ_iff.mp i.2) hij_r.symm

end Mealy
end Papers.arxiv_1409_6142

end
