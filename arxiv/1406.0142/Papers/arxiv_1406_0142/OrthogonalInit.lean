module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
public import Papers.arxiv_1406_0142.Influence
public import Papers.arxiv_1406_0142.NonVacuity
public import Papers.arxiv_1406_0142.TopSets
public import Papers.arxiv_1406_0142.OrthogonalGraph
public import Papers.arxiv_1406_0142.OrthogonalPath
public import Papers.arxiv_1406_0142.OrthogonalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of Young's Basis (Theorem 3.1)

This file proves **Theorem 3.1** (`thm:orthogonal`) of Filmus (2014):
* `IsExchangeable.chiB_orthogonal`: for distinct top sets `B₁ ≠ B₂` of degree `d`,
  `E (chiB B₁ * chiB B₂) = 0` under any exchangeable expectation `E`.
* `IsExchangeable.chiB_orthogonal_of_ne_deg`: for top sets of distinct degrees `d₁ ≠ d₂`,
  `E (chiB B₁ * chiB B₂) = 0` under any exchangeable expectation `E`.
* `chiB_orthogonal_sliceExpectation`: specialization to `sliceExpectation n k`.
* `harmonicSubspace_orthogonal_decomposition`: unique orthogonal decomposition of any
  `P ∈ harmonicSubspace n` into homogeneous harmonic components `P_d ∈ Ĥ_{n,d}`.
-/

namespace Papers.arxiv_1406_0142

open MvPolynomial Finset Equiv

section GraphInvolution

public section

variable {n : ℕ}

/-- Reversing an even alternating path with `EndLt` preserves `inDeg` at EVERY vertex `v : Fin n`.
-/
theorem inDeg_map {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀)
    (v : Fin n) : (G.map (revPerm vs hpath.1)).inDeg v = G.inDeg v := by
  let π := revPerm vs hpath.1
  let G' := G.map π
  have hsymm : π.symm = π := rfl
  have hpath' : IsAltPath G' vs c₀ := isAltPath_map hpath heven
  have hend' : EndLt G' vs c₀ := endLt_map hpath heven hend
  have hlen : 2 ≤ vs.length := hpath.2.1
  by_cases hv : v ∈ vs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hc_eq : G'.edgeColor c₀ vs[i] = G.edgeColor c₀ vs[i] := map_edgeColor_c₀ hpath heven vs[i]
    have hother : ∀ (g : QuadGraph n), IsAltPath g vs c₀ → EndLt g vs c₀ →
        (match g.edgeColor (!c₀) vs[i] with
          | some u => if u < vs[i] then 1 else 0
          | none => 0) =
        (if h0 : i = 0 then 0 else if hlast : i = vs.length - 1 then 0 else
          if (if i % 2 = 0 then vs[i - 1] else vs[i + 1]) < vs[i] then 1 else 0) := by
      intro g hg hge
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte]
        cases hc : g.edgeColor (!c₀) vs[0] with
        | none => rfl
        | some u =>
          have hlt := ((hge hg.2.1).1 u hc).2.1
          simp [not_lt_of_gt hlt]
      · by_cases hilast : i = vs.length - 1
        · subst hilast
          simp only [hi0, ↓reduceDIte]
          cases hc : g.edgeColor (!c₀) vs[vs.length - 1] with
          | none => rfl
          | some u =>
            have hlt := ((hge hg.2.1).2 u hc).2.2
            simp [not_lt_of_gt hlt]
        · simp only [hi0, hilast, ↓reduceDIte]
          rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
          · have hi_pos : 0 < i := by omega
            have he := g.sym _ (hg.2.2 (i - 1) (by omega))
            have hmod' : (i - 1) % 2 = 1 := by omega
            simp only [hmod', one_ne_zero, ↓reduceIte, Nat.sub_add_cancel hi_pos] at he
            simp [hmod, he]
          · have hi1 : i + 1 < vs.length := by omega
            have he := hg.2.2 i hi1
            simp only [hmod, one_ne_zero, ↓reduceIte] at he
            simp [hmod, he]
    have ho1 := hother G' hpath' hend'
    have ho2 := hother G hpath hend
    have heq_other : (match G'.edgeColor (!c₀) vs[i] with
          | some u => if u < vs[i] then 1 else 0
          | none => 0) =
        (match G.edgeColor (!c₀) vs[i] with
          | some u => if u < vs[i] then 1 else 0
          | none => 0) := ho1.trans ho2.symm
    dsimp only [QuadGraph.inDeg]
    cases c₀
    · simp only [Bool.not_false] at hc_eq heq_other
      change (match G'.edgeColor true vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0) +
          (match G'.edgeColor false vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0) =
        (match G.edgeColor true vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0) +
          (match G.edgeColor false vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0)
      rw [hc_eq, heq_other]
    · simp only [Bool.not_true] at hc_eq heq_other
      change (match G'.edgeColor true vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0) +
          (match G'.edgeColor false vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0) =
        (match G.edgeColor true vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0) +
          (match G.edgeColor false vs[i] with
            | some u => if u < vs[i] then 1 else 0 | none => 0)
      rw [hc_eq, heq_other]
  · have hm1 : G'.m₁ v = (G.m₁ v).map π := by
      simp only [G', QuadGraph.map]; rw [hsymm, revPerm_apply_notMem hpath.1 hv]
    have hm2 : G'.m₂ v = (G.m₂ v).map π := by
      simp only [G', QuadGraph.map]; rw [hsymm, revPerm_apply_notMem hpath.1 hv]
    have hlt : ∀ (c : Bool) w, G.edgeColor c v = some w → (π w < v ↔ w < v) := by
      intro c w hw
      by_cases hwv : w ∈ vs
      · have hc_ne : c = !c₀ := by
          by_contra hc_eq
          have hceq : c = c₀ := by cases c <;> cases c₀ <;> simp_all
          subst hceq
          have hmap := map_edgeColor_c₀ hpath heven v
          rw [QuadGraph.map_edgeColor, hsymm, revPerm_apply_notMem hpath.1 hv, hw,
            Option.map_some] at hmap
          have hπw : π w = w := Option.some.inj hmap
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwv
          rw [revPerm_apply_getElem hpath.1 hi] at hπw
          have hinj := hpath.1.getElem_inj_iff.mp hπw
          obtain ⟨m, hm⟩ := heven; omega
        subst hc_ne
        have hcol' : G.edgeColor (!c₀) w = some v := G.sym (!c₀) hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwv
        rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hi hcol' with
          hv_mem | ⟨_, hi_end, _, h0, h1⟩
        · exact absurd hv_mem hv
        · have hπw_lt : π vs[i] < v := by
            rcases hi_end with rfl | rfl
            · rw [revPerm_apply_getElem hpath.1 (by omega)]; simp only [Nat.sub_zero]; exact h1
            · rw [revPerm_apply_getElem hpath.1 (by omega)]; simp only [Nat.sub_self]; exact h0
          have hw_lt : vs[i] < v := by rcases hi_end with rfl | rfl <;> assumption
          simp [hπw_lt, hw_lt]
      · rw [revPerm_apply_notMem hpath.1 hwv]
    dsimp only [QuadGraph.inDeg]
    have h1_eq : (match G'.m₁ v with | some u => if u < v then 1 else 0 | none => 0) =
        (match G.m₁ v with | some u => if u < v then 1 else 0 | none => 0) := by
      rw [hm1]; cases h1 : G.m₁ v with
      | none => rfl
      | some w => simp [hlt true w h1]
    have h2_eq : (match G'.m₂ v with | some u => if u < v then 1 else 0 | none => 0) =
        (match G.m₂ v with | some u => if u < v then 1 else 0 | none => 0) := by
      rw [hm2]; cases h2 : G.m₂ v with
      | none => rfl
      | some w => simp [hlt false w h2]
    exact congrArg₂ (· + ·) h1_eq h2_eq

/-- Every vertex reachable from `M = compMax G hex` lies in `walkDir`-closed subsets. -/
private theorem mem_of_quadReach_closed {G : QuadGraph n} {S : Finset (Fin n)} {M u : Fin n}
    (hM : M ∈ S) (hclosed : ∀ v ∈ S, ∀ c z, G.edgeColor c v = some z → z ∈ S)
    (hreach : quadReach G M u) : u ∈ S := by
  induction hreach with
  | refl => exact hM
  | tail _ hstep ih =>
    rcases quadAdj_iff.mp hstep with h1 | h2
    · exact hclosed _ ih true _ h1
    · exact hclosed _ ih false _ h2

private lemma initInterval_spec_noncycle {n : ℕ} (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1)
    (hcycle : ¬ (G.edgeColor (if ((walkDir G ∅ (compMax G hex) true n).length - 1) % 2 = 0
        then true else false)
        ((walkDir G ∅ (compMax G hex) true n)[(walkDir G ∅ (compMax G hex) true n).length - 1]'(
          Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
            Nat.one_pos))).isSome = true) :
    let M := compMax G hex
    let f := walkDir G ∅ M true n
    let b := walkDir G ∅ M false n
    let W := b.tail.reverse ++ f
    let c₀ := if b.tail.length % 2 = 0 then true else false
    2 ≤ W.length ∧ W.Nodup ∧
      (∀ i : ℕ, (hi : i + 1 < W.length) →
        G.edgeColor (if i % 2 = 0 then c₀ else !c₀) W[i] = some W[i + 1]) ∧
      (Even W.length → EndLtStrong G W c₀) ∧
      (Odd W.length → EndLtOdd G W c₀ ∧ ∃ v ∈ W, G.inDeg v = 1) ∧
      ((G.edgeColor (if ((walkDir G ∅ (compMax G hex) true n).length - 1) % 2 = 0
          then true else false)
          ((walkDir G ∅ (compMax G hex) true n)[(walkDir G ∅ (compMax G hex) true n).length - 1]'(
            Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
              Nat.one_pos))).isSome = false →
        ∀ (hpos : 0 < W.length),
          G.edgeColor (!c₀) W[0] = none ∧
          G.edgeColor (if (W.length - 1) % 2 = 0 then c₀ else !c₀) W[W.length - 1] = none) := by
  set M := compMax G hex
  set f := walkDir G ∅ M true n
  have hM_mem : ∃ u, quadReach G M u ∧ G.inDeg u = 1 := compMax_mem G hex
  have hf_nd : f.Nodup := walkDir_nodup n ∅ M true (by simp)
  have hf_ne : f ≠ [] := walkDir_nonempty (G := G)
  have hf_pos : 0 < f.length := List.length_pos_of_ne_nil hf_ne
  have hf_edge : ∀ i, (hi : i + 1 < f.length) →
      G.edgeColor (if i % 2 = 0 then true else false) f[i] = some f[i + 1] :=
    fun i hi ↦ walkDir_edges n ∅ M true i hi
  have hf_head : f[0] = M := by
    have hh := walkDir_head (G := G) (seen := ∅) (u := M) (c := true) (k := n)
    rw [List.head?_eq_some_iff] at hh
    obtain ⟨t, ht⟩ := hh
    have h0 : (walkDir G ∅ M true n)[0]? = some M := by rw [ht]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hf_pos).symm.trans h0)
  have hf_stop := walkDir_last_stopped (G := G) n ∅ M true (by simp) (by simp)
  set b := walkDir G ∅ M false n
  set c_start := if b.tail.length % 2 = 0 then true else false
  have hb_nd : b.Nodup := walkDir_nodup n ∅ M false (by simp)
  have hb_ne : b ≠ [] := walkDir_nonempty (G := G)
  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
  have hb_edge : ∀ i, (hi : i + 1 < b.length) →
      G.edgeColor (if i % 2 = 0 then false else true) b[i] = some b[i + 1] :=
    fun i hi ↦ walkDir_edges n ∅ M false i hi
  have hb_head : b[0] = M := by
    have hh := walkDir_head (G := G) (seen := ∅) (u := M) (c := false) (k := n)
    rw [List.head?_eq_some_iff] at hh
    obtain ⟨t, ht⟩ := hh
    have h0 : (walkDir G ∅ M false n)[0]? = some M := by rw [ht]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hb_pos).symm.trans h0)
  have hf_last_none : G.edgeColor (if (f.length - 1) % 2 = 0 then true else false)
      (f[f.length - 1]'(Nat.sub_lt hf_pos Nat.one_pos)) = none :=
    Option.not_isSome_iff_eq_none.mp hcycle
  have hb_last_none : G.edgeColor (if (b.length - 1) % 2 = 0 then false else true)
      (b[b.length - 1]'(Nat.sub_lt hb_pos Nat.one_pos)) = none := by
    by_contra hne
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
    have hzM : z = M := walkDir_cycle_only_start b rfl z hz
    subst hzM
    by_cases hb1 : b.length = 1
    · have h0 : b.length - 1 = 0 := by omega
      simp only [h0, Nat.zero_mod, ↓reduceIte] at hz
      rw [hb_head] at hz
      exact G.irrefl false M hz
    · have hb2 : 2 ≤ b.length := by omega
      by_cases hmod_b : (b.length - 1) % 2 = 0
      · simp only [hmod_b, ↓reduceIte] at hz
        have hM0 : G.edgeColor false M = some b[b.length - 1] := G.sym false hz
        have hb0 : G.edgeColor false M = some (b[1]'(by omega)) := by
          simpa [hb_head] using hb_edge 0 (by omega)
        have heq : b[b.length - 1] = b[1]'(by omega) := Option.some.inj (hM0.symm.trans hb0)
        rw [hb_nd.getElem_inj_iff] at heq
        omega
      · have hmod1 : (b.length - 1) % 2 = 1 := by omega
        simp only [hmod1, one_ne_zero, ↓reduceIte] at hz
        have hM1 : G.edgeColor true M = some b[b.length - 1] := G.sym true hz
        have hf2 : 2 ≤ f.length := by
          by_contra hlt2
          have hf1 : f.length = 1 := by omega
          have h0f : f.length - 1 = 0 := by omega
          simp only [h0f, Nat.zero_mod, ↓reduceIte] at hf_last_none
          rw [hf_head] at hf_last_none
          exact absurd (hf_last_none.symm.trans hM1) (by simp)
        have h0_f : G.edgeColor true M = some (f[1]'(by omega)) := by
          simpa [hf_head] using hf_edge 0 (by omega)
        have hb_last_eq : b[b.length - 1] = f[1]'(by omega) :=
          Option.some.inj (hM1.symm.trans h0_f)
        have hrev_eq : ∀ k, k ≤ b.length - 2 →
            ∃ (hkf : k + 1 < f.length), f[k + 1] = b[b.length - 1 - k]'(by omega) := by
          intro k
          induction k with
          | zero => intro _; exact ⟨by omega, hb_last_eq.symm⟩
          | succ k ih =>
            intro hk
            obtain ⟨hkf, hfk⟩ := ih (by omega)
            have hbe := G.sym _ (hb_edge (b.length - 2 - k) (by omega))
            have hcol_eq : (if (b.length - 2 - k) % 2 = 0 then false else true) =
                (if (k + 1) % 2 = 0 then true else false) := by
              rcases Nat.mod_two_eq_zero_or_one k with hmk | hmk
              · have h1 : (b.length - 2 - k) % 2 = 0 := by omega
                have h2 : (k + 1) % 2 = 1 := by omega
                simp [h1, h2]
              · have h1 : (b.length - 2 - k) % 2 = 1 := by omega
                have h2 : (k + 1) % 2 = 0 := by omega
                simp [h1, h2]
            rw [hcol_eq] at hbe
            have hidx : b[b.length - 2 - k + 1] = b[b.length - 1 - k] := by congr 1; omega
            rw [hidx, ← hfk] at hbe
            have hkf2 : k + 2 < f.length := by
              by_contra hle
              have hfl : f.length - 1 = k + 1 := by omega
              have hfl' : f[f.length - 1]'(Nat.sub_lt hf_pos Nat.one_pos) = f[k + 1] := by
                congr 1
              rw [hfl'] at hf_last_none
              rw [hfl] at hf_last_none
              exact absurd (hf_last_none.symm.trans hbe) (by simp)
            refine ⟨hkf2, ?_⟩
            have hfe := hf_edge (k + 1) hkf2
            have hidx2 : b[b.length - 2 - k] = b[b.length - 1 - (k + 1)] := by congr 1; omega
            rw [hidx2] at hbe
            exact Option.some.inj (hfe.symm.trans hbe)
        obtain ⟨hkf, hfk⟩ := hrev_eq (b.length - 2) le_rfl
        have hidx_b : b[b.length - 1 - (b.length - 2)] = b[1] := by congr 1; omega
        rw [hidx_b] at hfk
        have hbe0 := G.sym false (hb_edge 0 (by omega))
        rw [hb_head] at hbe0
        rw [← hfk] at hbe0
        by_cases hlen_eq : f.length = b.length
        · have hmod_f : (f.length - 1) % 2 = 1 := by omega
          simp only [hmod_f, one_ne_zero, ↓reduceIte] at hf_last_none
          have hidx_f : f[f.length - 1] = f[b.length - 2 + 1] := by congr 1; omega
          rw [hidx_f] at hf_last_none
          exact absurd (hf_last_none.symm.trans hbe0) (by simp)
        · have hkf_lt : b.length - 1 + 1 < f.length := by omega
          have hfe := hf_edge (b.length - 1) hkf_lt
          have hmod_f : (b.length - 1) % 2 = 1 := hmod1
          simp only [hmod_f, one_ne_zero, ↓reduceIte] at hfe
          have hidx_f : f[b.length - 1] = f[b.length - 2 + 1] := by congr 1; omega
          rw [hidx_f] at hfe
          have hf_M : f[b.length - 1 + 1] = M := Option.some.inj (hfe.symm.trans hbe0)
          rw [← hf_head] at hf_M
          have := hf_nd.getElem_inj_iff.mp hf_M
          omega
  have hdisj : Disjoint b.tail.toFinset f.toFinset := by
    rw [Finset.disjoint_left]
    intro v hvb hvf
    rw [List.mem_toFinset] at hvb hvf
    obtain ⟨_, t, ht⟩ := List.exists_cons_of_ne_nil hb_ne
    have hvb' : v ∈ t := by rw [ht, List.tail_cons] at hvb; exact hvb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvb'
    have hblen : b.length = t.length + 1 := by rw [ht, List.length_cons]
    have hb_get : t[k] = b[k + 1]'(by omega) := by
      simp only [ht, List.getElem_cons_succ]
    rw [hb_get] at hvf
    have hback : ∀ m, (hm : m + 1 < b.length) → b[m + 1] ∈ f → False := by
      intro m
      induction m with
      | zero =>
        intro hm hmem
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        have hj0 : j ≠ 0 := by
          rintro rfl
          rw [hf_head, ← hb_head] at hj_eq
          have := hb_nd.getElem_inj_iff.mp hj_eq.symm
          omega
        have hbe0 := G.sym false (hb_edge 0 hm)
        rw [hb_head] at hbe0
        rw [← hj_eq] at hbe0
        rcases Nat.mod_two_eq_zero_or_one j with hmj | hmj
        · have hfe := G.sym _ (hf_edge (j - 1) (by omega))
          have hmj1 : (j - 1) % 2 = 1 := by omega
          have hidx_j : f[j - 1 + 1] = f[j] := by congr 1; omega
          simp only [hmj1, one_ne_zero, ↓reduceIte, hidx_j] at hfe
          have hfj : f[j - 1] = M := Option.some.inj (hfe.symm.trans hbe0)
          rw [← hf_head] at hfj
          have := hf_nd.getElem_inj_iff.mp hfj
          omega
        · by_cases hj_last : j = f.length - 1
          · subst hj_last
            have hmod_f : (f.length - 1) % 2 = 1 := hmj
            simp only [hmod_f, one_ne_zero, ↓reduceIte] at hf_last_none
            exact absurd (hf_last_none.symm.trans hbe0) (by simp)
          · have hfe := hf_edge j (by omega)
            simp only [hmj, one_ne_zero, ↓reduceIte] at hfe
            have hfj : f[j + 1] = M := Option.some.inj (hfe.symm.trans hbe0)
            rw [← hf_head] at hfj
            have := hf_nd.getElem_inj_iff.mp hfj
            omega
      | succ m ih =>
        intro hm hmem
        apply ih (by omega)
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        have hj0 : j ≠ 0 := by
          rintro rfl
          rw [hf_head, ← hb_head] at hj_eq
          have := hb_nd.getElem_inj_iff.mp hj_eq.symm
          omega
        have hbe := G.sym _ (hb_edge (m + 1) hm)
        rw [← hj_eq] at hbe
        by_cases hc : (if (m + 1) % 2 = 0 then false else true) =
            (if j % 2 = 0 then false else true)
        · rw [hc] at hbe
          have hfe := G.sym _ (hf_edge (j - 1) (by omega))
          have hmod' : (if (j - 1) % 2 = 0 then true else false) =
              (if j % 2 = 0 then false else true) := by
            rcases Nat.mod_two_eq_zero_or_one j with hmj | hmj
            · have h1 : (j - 1) % 2 = 1 := by omega
              simp [hmj, h1]
            · have h1 : (j - 1) % 2 = 0 := by omega
              simp [hmj, h1]
          have hidx_j : f[j - 1 + 1] = f[j] := by congr 1; omega
          rw [hmod', hidx_j] at hfe
          have hfj : b[m + 1] = f[j - 1] := Option.some.inj (hbe.symm.trans hfe)
          rw [hfj]; exact List.getElem_mem (by omega)
        · have hc' : (if (m + 1) % 2 = 0 then false else true) =
              (if j % 2 = 0 then true else false) := by
            rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm1 | hm1 <;>
            rcases Nat.mod_two_eq_zero_or_one j with hj1 | hj1 <;>
            simp [hm1, hj1] at hc ⊢
          rw [hc'] at hbe
          by_cases hj_last : j = f.length - 1
          · subst hj_last; rw [hf_last_none] at hbe; cases hbe
          · have hfe := hf_edge j (by omega)
            have hfj : b[m + 1] = f[j + 1] := Option.some.inj (hbe.symm.trans hfe)
            rw [hfj]; exact List.getElem_mem (by omega)
    have hblen : b.length = t.length + 1 := by rw [ht, List.length_cons]
    exact hback k (by omega) hvf
  set W := b.tail.reverse ++ f
  have hW_nd : W.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hb_nd.tail, hf_nd,
      fun x hx1 y hy hxy ↦ ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_reverse.mp hx1))
      (List.mem_toFinset.mpr hy)
  have hW_len : W.length = b.tail.length + f.length := by simp [W]
  have hW_ge2 : 2 ≤ W.length := by
    by_contra hlt2
    have hb_len1 : b.length = 1 := by simp only [List.length_tail] at hW_len; omega
    have hf_len1 : f.length = 1 := by simp only [List.length_tail] at hW_len; omega
    have hb0 : b.length - 1 = 0 := by omega
    have hf0 : f.length - 1 = 0 := by omega
    simp only [hb0, Nat.zero_mod, ↓reduceIte] at hb_last_none
    simp only [hf0, Nat.zero_mod, ↓reduceIte] at hf_last_none
    rw [hb_head] at hb_last_none; rw [hf_head] at hf_last_none
    obtain ⟨u, hu_reach, hu1⟩ := hM_mem
    have hM0 : G.inDeg M = 0 := by
      dsimp only [QuadGraph.inDeg]
      change (match G.m₁ M with | some u => if u < M then 1 else 0 | none => 0) +
          (match G.m₂ M with | some u => if u < M then 1 else 0 | none => 0) = 0
      change G.m₁ M = none at hf_last_none; change G.m₂ M = none at hb_last_none
      rw [hf_last_none, hb_last_none]; rfl
    have hu_ne_M : u ≠ M := fun h ↦ by rw [h, hM0] at hu1; omega
    rcases Relation.ReflTransGen.cases_head hu_reach with rfl | ⟨v, hadj, _⟩
    · exact hu_ne_M rfl
    · rcases quadAdj_iff.mp hadj with h1 | h2
      · change G.edgeColor true M = some v at h1; rw [hf_last_none] at h1; cases h1
      · change G.edgeColor false M = some v at h2; rw [hb_last_none] at h2; cases h2
  have hW_edge : ∀ i, (hi : i + 1 < W.length) →
      G.edgeColor (if i % 2 = 0 then c_start else !c_start) W[i] = some W[i + 1] := by
    intro i hi
    set L₁ := b.tail.length
    have hL1_eq : L₁ = b.length - 1 := by simp [L₁]
    have hbt_get : ∀ j (hj : j < L₁), b.tail[j] = b[j + 1]'(by simp [L₁] at hj; omega) := by
      intro j hj; rw [List.getElem_tail]
    have hrev_get : ∀ j (hj : j < L₁),
        b.tail.reverse[j]'(by simp; omega) =
        b[L₁ - j]'(by rw [hL1_eq]; omega) := by
      intro j hj; rw [List.getElem_reverse, hbt_get _ (by omega)]; congr 1; omega
    by_cases hi1 : i + 1 < L₁
    · have hL1_le : L₁ ≤ b.length - 1 := by simp [L₁]
      have hW1 : W[i] = b[L₁ - i]'(by omega) := by
        rw [List.getElem_append_left (by simp only [List.length_reverse]; omega)]
        exact hrev_get i (by omega)
      have hW2 : W[i + 1] = b[L₁ - (i + 1)]'(by omega) := by
        rw [List.getElem_append_left (by simp only [List.length_reverse]; omega)]
        exact hrev_get (i + 1) hi1
      rw [hW1, hW2]
      have hbe := G.sym _ (hb_edge (L₁ - (i + 1)) (by omega))
      have hidx_eq : L₁ - (i + 1) + 1 = L₁ - i := by omega
      simp only [hidx_eq] at hbe
      have hcol : (if i % 2 = 0 then c_start else !c_start) =
          (if (L₁ - (i + 1)) % 2 = 0 then false else true) := by
        dsimp only [c_start]
        rw [hL1_eq]
        rcases Nat.mod_two_eq_zero_or_one (b.length - 1) with hm1 | hm1 <;>
        rcases Nat.mod_two_eq_zero_or_one i with hm2 | hm2
        · have hm3 : (b.length - 1 - (i + 1)) % 2 = 1 := by omega
          simp [hm1, hm2, hm3]
        · have hm3 : (b.length - 1 - (i + 1)) % 2 = 0 := by omega
          simp [hm1, hm2, hm3]
        · have hm3 : (b.length - 1 - (i + 1)) % 2 = 0 := by omega
          simp [hm1, hm2, hm3]
        · have hm3 : (b.length - 1 - (i + 1)) % 2 = 1 := by omega
          simp [hm1, hm2, hm3]
      rwa [hcol]
    · by_cases hi_eq : i + 1 = L₁
      · have hL1_pos : 0 < L₁ := by omega
        have hW1 : W[i] = b[1]'(by simp [L₁] at hL1_pos ⊢; omega) := by
          rw [List.getElem_append_left (by simp only [List.length_reverse]; omega),
            hrev_get i (by omega)]
          congr 1; omega
        have hW2 : W[i + 1] = M := by
          have h0 : i + 1 - b.tail.reverse.length = 0 := by
            simp only [List.length_reverse]; omega
          rw [List.getElem_append_right (by simp only [List.length_reverse]; omega)]
          simp only [h0]; exact hf_head
        rw [hW1, hW2]
        have hbe := G.sym false (hb_edge 0 (by simp [L₁] at hL1_pos ⊢; omega))
        rw [hb_head] at hbe
        have hcol : (if i % 2 = 0 then c_start else !c_start) = false := by
          dsimp only [c_start]
          change (if i % 2 = 0 then (if L₁ % 2 = 0 then true else false)
            else !(if L₁ % 2 = 0 then true else false)) = false
          rcases Nat.mod_two_eq_zero_or_one L₁ with hm1 | hm1 <;>
          rcases Nat.mod_two_eq_zero_or_one i with hm2 | hm2
          · exfalso; omega
          · simp [hm1, hm2]
          · simp [hm1, hm2]
          · exfalso; omega
        rw [hcol]; simpa only [Nat.zero_add] using hbe
      · have hiL : L₁ ≤ i :=
          Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi1) (Ne.symm hi_eq))
        have hfl : i - L₁ + 1 < f.length := by rw [hW_len] at hi; omega
        have hL1_rev : b.tail.reverse.length = L₁ := List.length_reverse
        have hW1 : W[i] = f[i - L₁]'(by omega) := by
          rw [List.getElem_append_right (by rw [hL1_rev]; exact hiL)]
          simp only [hL1_rev]
        have hidx_f : i + 1 - L₁ = i - L₁ + 1 := by omega
        have hW2 : W[i + 1] = f[i - L₁ + 1]'hfl := by
          rw [List.getElem_append_right (by rw [hL1_rev]; omega)]
          simp only [hL1_rev, hidx_f]
        rw [hW1, hW2]
        have hfe := hf_edge (i - L₁) hfl
        have hcol : (if i % 2 = 0 then c_start else !c_start) =
            (if (i - L₁) % 2 = 0 then true else false) := by
          dsimp only [c_start]
          have hL1_def : L₁ = b.tail.length := rfl
          rw [hL1_def] at hiL ⊢
          simp only [List.length_tail] at hiL ⊢
          rcases Nat.mod_two_eq_zero_or_one (b.length - 1) with hm1 | hm1 <;>
          rcases Nat.mod_two_eq_zero_or_one i with hm2 | hm2
          · have hm3 : (i - (b.length - 1)) % 2 = 0 := by omega
            simp [hm1, hm2, hm3]
          · have hm3 : (i - (b.length - 1)) % 2 = 1 := by omega
            simp [hm1, hm2, hm3]
          · have hm3 : (i - (b.length - 1)) % 2 = 1 := by omega
            simp [hm1, hm2, hm3]
          · have hm3 : (i - (b.length - 1)) % 2 = 0 := by omega
            simp [hm1, hm2, hm3]
        rwa [hcol]
  have hW_end_none :
      (∀ z, G.edgeColor (!c_start) (W[0]'(by omega)) = some z → False) ∧
      (∀ z, G.edgeColor (if (W.length - 1) % 2 = 0 then c_start else !c_start)
        (W[W.length - 1]'(by omega)) = some z → False) := by
    constructor
    · intro z hz
      set L₁ := b.tail.length
      by_cases hL1 : L₁ = 0
      · have hW0 : W[0] = M := by
          rw [List.getElem_append_right (by simp [L₁, hL1])]
          convert hf_head using 2; simp [L₁, hL1]
        have hcs : c_start = true := by simp [c_start, L₁, hL1]
        have hb1 : b.length = 1 := by simp [L₁] at hL1; omega
        have h0b : b.length - 1 = 0 := by omega
        have hbM : b[b.length - 1] = M := by convert hb_head using 2
        have hbM0 : b[0] = M := hb_head
        simp only [h0b, Nat.zero_mod, ↓reduceIte] at hb_last_none
        rw [hbM0] at hb_last_none
        rw [hcs, Bool.not_true, hW0, hb_last_none] at hz; cases hz
      · have hW0 : W[0] = b[b.length - 1] := by
          rw [List.getElem_append_left (by simp only [List.length_reverse]; omega),
            List.getElem_reverse, List.getElem_tail]
          congr 1; have hL1_def : L₁ = b.length - 1 := by simp [L₁]
          omega
        have hcol : (!c_start) = (if (b.length - 1) % 2 = 0 then false else true) := by
          dsimp only [c_start]
          have hb_len : b.length - 1 = b.tail.length := by simp
          rw [hb_len]
          rcases Nat.mod_two_eq_zero_or_one b.tail.length with hm | hm
          · simp only [hm, ↓reduceIte]; rfl
          · simp only [hm, one_ne_zero, ↓reduceIte]; rfl
        rw [hcol, hW0, hb_last_none] at hz; cases hz
    · intro z hz
      have hlen_le : b.tail.reverse.length ≤ W.length - 1 := by
        simp only [List.length_reverse]; rw [hW_len]; omega
      have hidx_r : W.length - 1 - b.tail.reverse.length = f.length - 1 := by
        simp only [List.length_reverse]; rw [hW_len]; omega
      have hWlast : W[W.length - 1] = f[f.length - 1] := by
        rw [List.getElem_append_right hlen_le]
        simp only [hidx_r]
      have hcol : (if (W.length - 1) % 2 = 0 then c_start else !c_start) =
          (if (f.length - 1) % 2 = 0 then true else false) := by
        dsimp only [c_start]
        rw [hW_len]
        rcases Nat.mod_two_eq_zero_or_one b.tail.length with hm1 | hm1 <;>
        rcases Nat.mod_two_eq_zero_or_one (f.length - 1) with hm2 | hm2
        · have hmod : (b.tail.length + f.length - 1) % 2 = 0 := by have := hf_pos; omega
          simp only [hmod, hm1, hm2, ↓reduceIte]
        · have hmod : (b.tail.length + f.length - 1) % 2 = 1 := by have := hf_pos; omega
          simp only [hmod, hm1, hm2, ↓reduceIte, one_ne_zero]; rfl
        · have hmod : (b.tail.length + f.length - 1) % 2 = 1 := by have := hf_pos; omega
          simp only [hmod, hm1, hm2, ↓reduceIte, one_ne_zero]; rfl
        · have hmod : (b.tail.length + f.length - 1) % 2 = 0 := by have := hf_pos; omega
          simp only [hmod, hm1, hm2, ↓reduceIte, one_ne_zero]
      rw [hcol, hWlast, hf_last_none] at hz; cases hz
  have hclosed_W : ∀ v ∈ W.toFinset, ∀ c w, G.edgeColor c v = some w → w ∈ W.toFinset := by
    intro v hv c w hw
    rw [List.mem_toFinset] at hv ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hi0 : i = 0
    · subst hi0
      have hc_eq : c = c_start := by
        by_contra hc_ne
        have hnot : c = !c_start := by
          rcases Bool.dichotomy c with rfl | rfl <;>
          rcases Bool.dichotomy c_start with hcs | hcs <;> simp [hcs] at hc_ne ⊢
        subst hnot; exact hW_end_none.1 w hw
      subst hc_eq
      have he := hW_edge 0 (by omega)
      simp only [Nat.zero_mod, ↓reduceIte] at he
      rw [he] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
    · by_cases hilast : i = W.length - 1
      · subst hilast
        have hne_c : c ≠ (if (W.length - 1) % 2 = 0 then c_start else !c_start) := by
          intro h; subst h; exact hW_end_none.2 w hw
        have he := G.sym _ (hW_edge (W.length - 2) (by omega))
        have hcol_eq : (if (W.length - 2) % 2 = 0 then c_start else !c_start) = c := by
          rcases Nat.mod_two_eq_zero_or_one (W.length - 1) with hm | hm
          · have hm2 : (W.length - 2) % 2 = 1 := by omega
            simp only [hm, ↓reduceIte] at hne_c
            simp only [hm2, one_ne_zero, ↓reduceIte]
            rcases Bool.dichotomy c with rfl | rfl <;>
            rcases Bool.dichotomy c_start with hcs | hcs <;> simp [hcs] at hne_c ⊢
          · have hm2 : (W.length - 2) % 2 = 0 := by omega
            simp only [hm, one_ne_zero, ↓reduceIte] at hne_c
            simp only [hm2, ↓reduceIte]
            rcases Bool.dichotomy c with rfl | rfl <;>
            rcases Bool.dichotomy c_start with hcs | hcs <;> simp [hcs] at hne_c ⊢
        rw [hcol_eq] at he
        have hidx : W[W.length - 2 + 1] = W[W.length - 1] := by congr 1; omega
        rw [hidx] at he
        rw [he] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
      · by_cases hc : c = (if i % 2 = 0 then c_start else !c_start)
        · subst hc
          have he := hW_edge i (by omega)
          rw [he] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
        · have hcol_eq : (if (i - 1) % 2 = 0 then c_start else !c_start) = c := by
            rcases Nat.mod_two_eq_zero_or_one i with hm | hm
            · have hm2 : (i - 1) % 2 = 1 := by omega
              simp only [hm, ↓reduceIte] at hc
              simp only [hm2, one_ne_zero, ↓reduceIte]
              rcases Bool.dichotomy c with rfl | rfl <;>
              rcases Bool.dichotomy c_start with hcs | hcs <;> simp [hcs] at hc ⊢
            · have hm2 : (i - 1) % 2 = 0 := by omega
              simp only [hm, one_ne_zero, ↓reduceIte] at hc
              simp only [hm2, ↓reduceIte]
              rcases Bool.dichotomy c with rfl | rfl <;>
              rcases Bool.dichotomy c_start with hcs | hcs <;> simp [hcs] at hc ⊢
          have he := G.sym _ (hW_edge (i - 1) (by omega))
          have hidx : W[i - 1 + 1] = W[i] := by congr 1; omega
          rw [hcol_eq, hidx] at he
          rw [he] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
  obtain ⟨u, hu_reach, hu1⟩ := hM_mem
  have hM_in_W : M ∈ W := by simp [W, ← hf_head, List.getElem_mem hf_pos]
  have hu_mem : u ∈ W := List.mem_toFinset.mp (mem_of_quadReach_closed
    (List.mem_toFinset.mpr hM_in_W) hclosed_W hu_reach)
  refine ⟨hW_ge2, hW_nd, hW_edge, ?_, ?_⟩
  · intro heven _
    change Even W.length at heven
    have hmod : (W.length - 1) % 2 = 1 := by obtain ⟨m, hm⟩ := heven; omega
    refine ⟨fun z hz ↦ False.elim (hW_end_none.1 z hz), fun z hz ↦ ?_⟩
    have h2 := hW_end_none.2 z
    simp only [hmod, one_ne_zero, ↓reduceIte] at h2
    exact False.elim (h2 hz)
  refine ⟨?_, ?_⟩
  · intro hodd
    change Odd W.length at hodd
    have hmod : (W.length - 1) % 2 = 0 := by obtain ⟨m, hm⟩ := hodd; omega
    refine ⟨fun _ ↦ ⟨fun z hz ↦ False.elim (hW_end_none.1 z hz), fun z hz ↦ ?_⟩, u, hu_mem, hu1⟩
    have h2 := hW_end_none.2 z
    simp only [hmod, ↓reduceIte] at h2
    exact False.elim (h2 hz)
  · intro _ _
    exact ⟨Option.eq_none_iff_forall_ne_some.mpr hW_end_none.1,
      Option.eq_none_iff_forall_ne_some.mpr hW_end_none.2⟩

private theorem initInterval_spec_full (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    let (W, c₀) := initInterval G hex
    2 ≤ W.length ∧ W.Nodup ∧
      (∀ i : ℕ, (hi : i + 1 < W.length) →
        G.edgeColor (if i % 2 = 0 then c₀ else !c₀) W[i] = some W[i + 1]) ∧
      (Even W.length → EndLtStrong G W c₀) ∧
      (Odd W.length → EndLtOdd G W c₀ ∧ ∃ v ∈ W, G.inDeg v = 1) ∧
      ((G.edgeColor (if ((walkDir G ∅ (compMax G hex) true n).length - 1) % 2 = 0
          then true else false)
          ((walkDir G ∅ (compMax G hex) true n)[(walkDir G ∅ (compMax G hex) true n).length - 1]'(
            Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
              Nat.one_pos))).isSome = false →
        ∀ (hpos : 0 < W.length),
          G.edgeColor (!c₀) W[0] = none ∧
          G.edgeColor (if (W.length - 1) % 2 = 0 then c₀ else !c₀) W[W.length - 1] = none) := by
  dsimp only [initInterval]
  set M := compMax G hex
  set f := walkDir G ∅ M true n
  have hM_mem : ∃ u, quadReach G M u ∧ G.inDeg u = 1 := compMax_mem G hex
  have hf_nd : f.Nodup := walkDir_nodup n ∅ M true (by simp)
  have hf_ne : f ≠ [] := walkDir_nonempty (G := G)
  have hf_pos : 0 < f.length := List.length_pos_of_ne_nil hf_ne
  have hf_edge : ∀ i, (hi : i + 1 < f.length) →
      G.edgeColor (if i % 2 = 0 then true else false) f[i] = some f[i + 1] :=
    fun i hi ↦ walkDir_edges n ∅ M true i hi
  have hf_head : f[0] = M := by
    have hh := walkDir_head (G := G) (seen := ∅) (u := M) (c := true) (k := n)
    rw [List.head?_eq_some_iff] at hh
    obtain ⟨t, ht⟩ := hh
    have h0 : (walkDir G ∅ M true n)[0]? = some M := by rw [ht]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hf_pos).symm.trans h0)
  have hf_stop := walkDir_last_stopped (G := G) n ∅ M true (by simp) (by simp)
  by_cases hcycle : (G.edgeColor (if (f.length - 1) % 2 = 0 then true else false)
      (f[f.length - 1]'(Nat.sub_lt hf_pos Nat.one_pos))).isSome
  · have hcycle' : (G.edgeColor (if ((walkDir G ∅ (compMax G hex) true n).length - 1) % 2 = 0
        then true else false)
        ((walkDir G ∅ (compMax G hex) true n)[(walkDir G ∅ (compMax G hex) true n).length - 1]'(
          Nat.sub_lt hf_pos Nat.one_pos))).isSome = true := hcycle
    simp only [hcycle', ↓reduceIte]
    rw [Option.isSome_iff_exists] at hcycle
    obtain ⟨z, hz⟩ := hcycle
    have hzM : z = M := walkDir_cycle_only_start f rfl z hz
    subst hzM
    have hc_last_false : (if (f.length - 1) % 2 = 0 then true else false) = false := by
      by_contra htrue
      have hc : (if (f.length - 1) % 2 = 0 then true else false) = true := by
        cases h : (f.length - 1) % 2 == 0 <;> simp_all
      rw [hc] at hz
      have hf2 : 2 ≤ f.length := by
        by_contra hlt1
        have hlen1 : f.length = 1 := by omega
        have hlast0 : f.length - 1 = 0 := by omega
        have hM_eq : f[f.length - 1] = M := by convert hf_head using 2
        rw [hM_eq] at hz
        exact G.irrefl true M hz
      have hsym := G.sym true hz
      have he0 := hf_edge 0 (by omega)
      simp only [Nat.zero_mod, ↓reduceIte, hf_head] at he0
      have hflast1 : f[f.length - 1] = f[1] := Option.some.inj (hsym.symm.trans he0)
      have hidx := hf_nd.getElem_inj_iff.mp hflast1
      have hlen2 : f.length = 2 := by omega
      simp [hlen2] at hc
    have hf_even : Even f.length := by
      by_contra hodd
      have hmod : (f.length - 1) % 2 = 0 := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd; omega
      simp [hmod] at hc_last_false
    have hclosed_f : ∀ v ∈ f.toFinset, ∀ c w, G.edgeColor c v = some w → w ∈ f.toFinset := by
      intro v hv c w hw
      rw [List.mem_toFinset] at hv ⊢
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases hi0 : i = 0
      · subst hi0; rw [hf_head] at hw
        cases c
        · have h2 := G.sym false (by simpa [hc_last_false] using hz)
          change G.m₂ M = some w at hw; change G.m₂ M = some f[f.length - 1] at h2
          rw [h2] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
        · have hf_ge2 : 2 ≤ f.length := by obtain ⟨m, hm⟩ := hf_even; omega
          have h1 := hf_edge 0 (by omega)
          simp only [hf_head] at h1
          change G.m₁ M = some w at hw; change G.m₁ M = some f[1] at h1
          rw [h1] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
      · by_cases hilast : i = f.length - 1
        · subst hilast
          cases c
          · have hz' : G.edgeColor false f[f.length - 1] = some M := by
              simpa [hc_last_false] using hz
            change G.m₂ f[f.length - 1] = some w at hw
            change G.m₂ f[f.length - 1] = some M at hz'
            rw [hz'] at hw; rw [← Option.some.inj hw, ← hf_head]; exact List.getElem_mem hf_pos
          · have h1 := G.sym _ (hf_edge (f.length - 2) (by omega))
            have hmod : (f.length - 2) % 2 = 0 := by obtain ⟨m, hm⟩ := hf_even; omega
            simp only [hmod, ↓reduceIte] at h1
            have hidx : f[f.length - 2 + 1] = f[f.length - 1] := by congr 1; omega
            rw [hidx] at h1
            change G.m₁ f[f.length - 1] = some w at hw
            change G.m₁ f[f.length - 1] = some f[f.length - 2] at h1
            rw [h1] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
        · rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
          · cases c
            · have h2 := G.sym _ (hf_edge (i - 1) (by omega))
              have hmod' : (i - 1) % 2 = 1 := by omega
              simp only [hmod', one_ne_zero, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 0 < i)] at h2
              change G.m₂ f[i] = some w at hw; change G.m₂ f[i] = some f[i - 1] at h2
              rw [h2] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
            · have h1 := hf_edge i (by omega)
              simp only [hmod, ↓reduceIte] at h1
              change G.m₁ f[i] = some w at hw; change G.m₁ f[i] = some f[i + 1] at h1
              rw [h1] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
          · cases c
            · have h2 := hf_edge i (by omega)
              simp only [hmod, one_ne_zero, ↓reduceIte] at h2
              change G.m₂ f[i] = some w at hw; change G.m₂ f[i] = some f[i + 1] at h2
              rw [h2] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
            · have h1 := G.sym _ (hf_edge (i - 1) (by omega))
              have hmod' : (i - 1) % 2 = 0 := by omega
              simp only [hmod', ↓reduceIte, Nat.sub_add_cancel (by omega : 0 < i)] at h1
              change G.m₁ f[i] = some w at hw; change G.m₁ f[i] = some f[i - 1] at h1
              rw [h1] at hw; rw [← Option.some.inj hw]; exact List.getElem_mem (by omega)
    obtain ⟨u, hu_reach, hu1⟩ := hM_mem
    have hu_mem : u ∈ f := List.mem_toFinset.mp (mem_of_quadReach_closed
      (List.mem_toFinset.mpr (hf_head ▸ List.getElem_mem hf_pos)) hclosed_f hu_reach)
    have hM_inDeg2 : G.inDeg M = 2 := by
      have hlt1 : f[1]'(by obtain ⟨m, hm⟩ := hf_even; omega) < M := by
        have hle : f[1]'(by obtain ⟨m, hm⟩ := hf_even; omega) ≤ M := by
          have hf_ge2 : 2 ≤ f.length := by obtain ⟨m, hm⟩ := hf_even; omega
          have h1 := hf_edge 0 (by omega)
          simp only [hf_head] at h1
          have hr1 : quadReach G (f[1]'(by obtain ⟨m, hm⟩ := hf_even; omega)) M :=
            Relation.ReflTransGen.single (quadAdj_iff.mpr (Or.inl (G.sym true h1)))
          exact le_compMax G hex (hr1.trans hu_reach) hu1
        have hne1 : f[1]'(by obtain ⟨m, hm⟩ := hf_even; omega) ≠ M := by
          intro heq
          have h1' : f[1]'(by obtain ⟨m, hm⟩ := hf_even; omega) = f[0] := heq.trans hf_head.symm
          have := hf_nd.getElem_inj_iff.mp h1'
          omega
        exact lt_of_le_of_ne hle hne1
      have hlt_last : f[f.length - 1] < M := by
        have hle : f[f.length - 1] ≤ M := by
          have hz' : G.edgeColor false f[f.length - 1] = some M := by
            simpa [hc_last_false] using hz
          have hr1 : quadReach G f[f.length - 1] M :=
            Relation.ReflTransGen.single (quadAdj_iff.mpr (Or.inr hz'))
          exact le_compMax G hex (hr1.trans hu_reach) hu1
        have hne1 : f[f.length - 1] ≠ M := by
          rw [← hf_head]; exact hf_nd.getElem_inj_iff.ne.mpr (by obtain ⟨m, hm⟩ := hf_even; omega)
        exact lt_of_le_of_ne hle hne1
      have hf_ge2 : 2 ≤ f.length := by obtain ⟨m, hm⟩ := hf_even; omega
      have h1 := hf_edge 0 (by omega)
      simp only [hf_head, Nat.zero_mod, ↓reduceIte] at h1
      have h2 := G.sym false (by simpa [hc_last_false] using hz)
      dsimp only [QuadGraph.inDeg]
      change (match G.m₁ M with | some u => if u < M then 1 else 0 | none => 0) +
          (match G.m₂ M with | some u => if u < M then 1 else 0 | none => 0) = 2
      change G.m₁ M = some f[1] at h1
      change G.m₂ M = some f[f.length - 1] at h2
      rw [h1, h2]; simp [hlt1, hlt_last]
    have hu_ne_M : u ≠ M := fun h ↦ by rw [h, hM_inDeg2] at hu1; omega
    have hf_ge3 : 3 ≤ f.length := by
      by_contra hlt3
      have hlen2 : f.length = 2 := by obtain ⟨m, hm⟩ := hf_even; omega
      have h1 := hf_edge 0 (by omega)
      simp only [hf_head, Nat.zero_mod, ↓reduceIte, Nat.zero_add] at h1
      have h2 := G.sym false (by simpa [hc_last_false] using hz)
      have hidx : f[f.length - 1] = f[1] := by congr 1; omega
      rw [hidx] at h2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu_mem
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hu_ne_M hf_head
      · have hnot : ¬ M < f[1] := by
          have hlt1 : f[1] < M := by
            have hr1 : quadReach G f[1] M :=
              Relation.ReflTransGen.single (quadAdj_iff.mpr (Or.inl (G.sym true h1)))
            have hle := le_compMax G hex (hr1.trans hu_reach) hu1
            exact lt_of_le_of_ne hle (fun h ↦ G.irrefl true M (h ▸ h1))
          omega
        have h1' := G.sym true h1
        have h2' := G.sym false h2
        dsimp only [QuadGraph.inDeg] at hu1
        change (match G.m₁ f[1] with | some u => if u < f[1] then 1 else 0 | none => 0) +
            (match G.m₂ f[1] with | some u => if u < f[1] then 1 else 0 | none => 0) = 1 at hu1
        change G.m₁ f[1] = some M at h1'
        change G.m₂ f[1] = some M at h2'
        rw [h1', h2'] at hu1; simp [hnot] at hu1
    have hf_tail_len : f.tail.length = f.length - 1 := List.length_tail
    have hft_get : ∀ i (hi : i < f.tail.length),
        f.tail[i] = f[1 + i]'(by rw [hf_tail_len] at hi; omega) := by
      intro i hi; rw [List.getElem_tail]; congr 1; omega
    have hft_lt_M : ∀ w ∈ f.tail, w < M := by
      intro w hw
      have hw_f : w ∈ f := List.mem_of_mem_tail hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw_f
      have hj0 : j ≠ 0 := by
        rintro rfl
        rw [hf_head] at hw
        obtain ⟨hd, t, ht⟩ := List.exists_cons_of_ne_nil hf_ne
        have ht0 : f[0] = hd := by simp [ht]
        have hnd' := hf_nd
        rw [ht, List.nodup_cons] at hnd'
        rw [ht, List.tail_cons] at hw
        rw [← hf_head] at hw
        exact hnd'.1 (ht0 ▸ hw)
      have hneM : f[j] ≠ M := by rw [← hf_head]; exact hf_nd.getElem_inj_iff.ne.mpr hj0
      have hreach_j : quadReach G f[j] M := by
        have hreach_0j : ∀ k (hk : k < f.length), quadReach G f[0] f[k] := by
          intro k
          induction k with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ k ih =>
            intro hk
            refine Relation.ReflTransGen.tail (ih (by omega)) ?_
            have he := hf_edge k hk
            cases hc : (if k % 2 = 0 then true else false)
            · rw [hc] at he; exact quadAdj_iff.mpr (Or.inr he)
            · rw [hc] at he; exact quadAdj_iff.mpr (Or.inl he)
        rw [← hf_head]
        exact quadReach_symm (hreach_0j j hj)
      exact lt_of_le_of_ne (le_compMax G hex (hreach_j.trans hu_reach) hu1) hneM
    refine ⟨by rw [hf_tail_len]; have := hf_ge3; omega, hf_nd.tail, ?_, ?_, ?_⟩
    · intro i hi
      rw [hft_get i (Nat.lt_of_succ_lt hi), hft_get (i + 1) hi]
      have he := hf_edge (1 + i) (by rw [hf_tail_len] at hi; omega)
      have hmod : (if (1 + i) % 2 = 0 then true else false) =
          (if i % 2 = 0 then false else !false) := by
        rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;> simp [hm, Nat.add_mod]
      rwa [← hmod]
    · intro hev
      exfalso
      obtain ⟨m, hm⟩ := hev; obtain ⟨r, hr⟩ := hf_even; rw [hf_tail_len] at hm; omega
    · refine ⟨?_, fun hfalse ↦ by cases hfalse⟩
      intro _
      refine ⟨fun _ ↦ ?_, u, ?_, hu1⟩
      · constructor
        · intro w hw
          rw [hft_get 0 (by omega)] at hw
          have h1 := G.sym true (hf_edge 0 (by omega))
          simp only [hf_head] at h1
          have hwM : w = M := Option.some.inj (hw.symm.trans h1)
          subst hwM
          exact ⟨fun hmem ↦ (hft_lt_M M hmem).false, hft_lt_M⟩
        · intro w hw
          rw [hft_get (f.tail.length - 1) (by omega)] at hw
          have hidx : f[1 + (f.tail.length - 1)] = f[f.length - 1] := by congr 1; omega
          rw [hidx] at hw
          have hz' : G.edgeColor false f[f.length - 1] = some M := by
            simpa [hc_last_false] using hz
          have hwM : w = M := Option.some.inj (hw.symm.trans hz')
          subst hwM
          exact ⟨fun hmem ↦ (hft_lt_M M hmem).false, hft_lt_M⟩
      · obtain ⟨hd, t, ht⟩ := List.exists_cons_of_ne_nil hf_ne
        rw [ht, List.mem_cons] at hu_mem
        rcases hu_mem with rfl | hu_t
        · have hhd : u = f[0] := by simp [ht]
          exact absurd (hhd.trans hf_head) hu_ne_M
        · change u ∈ f.tail; rw [ht, List.tail_cons]; exact hu_t
  · have hcycle' : (G.edgeColor (if ((walkDir G ∅ (compMax G hex) true n).length - 1) % 2 = 0
        then true else false)
        ((walkDir G ∅ (compMax G hex) true n)[(walkDir G ∅ (compMax G hex) true n).length - 1]'(
          Nat.sub_lt hf_pos Nat.one_pos))).isSome = false :=
      Bool.eq_false_iff.mpr hcycle
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hcycle'))]
    exact initInterval_spec_noncycle G hex hcycle

/-- `initInterval G hex` produces a valid path `(W, c₀)` satisfying the preconditions of
`splitInterval_spec`. -/
theorem initInterval_spec (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    let (W, c₀) := initInterval G hex
    2 ≤ W.length ∧ W.Nodup ∧
      (∀ i : ℕ, (hi : i + 1 < W.length) →
        G.edgeColor (if i % 2 = 0 then c₀ else !c₀) W[i] = some W[i + 1]) ∧
      (Even W.length → EndLtStrong G W c₀) ∧
      (Odd W.length → EndLtOdd G W c₀ ∧ ∃ v ∈ W, G.inDeg v = 1) :=
  let h := initInterval_spec_full G hex
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem initInterval_noncycle_end_none (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    let (W, c₀) := initInterval G hex
    (G.edgeColor (if ((walkDir G ∅ (compMax G hex) true n).length - 1) % 2 = 0
        then true else false)
        ((walkDir G ∅ (compMax G hex) true n)[(walkDir G ∅ (compMax G hex) true n).length - 1]'(
          Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
            Nat.one_pos))).isSome = false →
      ∀ (hpos : 0 < W.length),
        G.edgeColor (!c₀) W[0] = none ∧
        G.edgeColor (if (W.length - 1) % 2 = 0 then c₀ else !c₀) W[W.length - 1] = none :=
  (initInterval_spec_full G hex).2.2.2.2.2

/-- `findOddInterval G hex` produces an even-length alternating path `(vs, c)` with
`EndLtStrong G vs c`. -/
theorem findOddInterval_spec (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    let (vs, c) := findOddInterval G hex
    IsAltPath G vs c ∧ Even vs.length ∧ EndLtStrong G vs c ∧
      ∃ pfx sfx, (initInterval G hex).1 = pfx ++ vs ++ sfx := by
  have hinit := initInterval_spec G hex
  dsimp only [findOddInterval]
  exact splitInterval_spec G (initInterval G hex).1.length (initInterval G hex).1
    (initInterval G hex).2 rfl hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2.1 hinit.2.2.2.2

theorem revPerm_reverse {vs : List (Fin n)} (hnd : vs.Nodup) :
    revPerm vs.reverse (List.nodup_reverse.mpr hnd) = revPerm vs hnd := by
  ext x
  by_cases hx : x ∈ vs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hidx : vs.reverse[vs.length - 1 - i]'(by simp; omega) = vs[i] := by
      rw [List.getElem_reverse]; congr 1; omega
    conv_lhs => rw [← hidx]
    rw [revPerm_apply_getElem (List.nodup_reverse.mpr hnd) (by simp; omega),
      revPerm_apply_getElem hnd hi]
    simp only [List.length_reverse, List.getElem_reverse]
    congr 2; omega
  · have hx' : x ∉ vs.reverse := fun h ↦ hx (List.mem_reverse.mp h)
    rw [revPerm_apply_notMem (List.nodup_reverse.mpr hnd) hx', revPerm_apply_notMem hnd hx]

theorem QuadGraph.map_revPerm_sq (G : QuadGraph n) {vs : List (Fin n)} (hnd : vs.Nodup) :
    (G.map (revPerm vs hnd)).map (revPerm vs hnd) = G := by
  have hsymm : (revPerm vs hnd).symm = revPerm vs hnd := rfl
  have hsq : ∀ x, revPerm vs hnd (revPerm vs hnd x) = x := fun x ↦ by
    have := (revPerm vs hnd).apply_symm_apply x; rwa [hsymm] at this
  have hcomp : (⇑(revPerm vs hnd) ∘ ⇑(revPerm vs hnd)) = id := funext hsq
  apply QuadGraph.ext <;> funext u <;> simp [QuadGraph.map, hsymm, hcomp, hsq]

theorem mkTopQuadGraph_inj {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂)
    {A₁ A₁' : Fin d₁ → Fin n} (hA₁ : A₁ ∈ lowerSeqs B₁) (hA₁' : A₁' ∈ lowerSeqs B₁)
    {A₂ A₂' : Fin d₂ → Fin n} (hA₂ : A₂ ∈ lowerSeqs B₂) (hA₂' : A₂' ∈ lowerSeqs B₂)
    (heq : mkTopQuadGraph hB₁ hB₂ hA₁ hA₂ = mkTopQuadGraph hB₁ hB₂ hA₁' hA₂') :
    A₁ = A₁' ∧ A₂ = A₂' := by
  constructor <;> funext r
  · have h1 := congrArg (fun G : QuadGraph n ↦ G.m₁ (B₁ r)) heq
    dsimp only [mkTopQuadGraph] at h1
    rw [mkQuadGraph_m₁_B r, mkQuadGraph_m₁_B r] at h1
    exact Option.some.inj h1
  · have h2 := congrArg (fun G : QuadGraph n ↦ G.m₂ (B₂ r)) heq
    dsimp only [mkTopQuadGraph] at h2
    rw [mkQuadGraph_m₂_B r, mkQuadGraph_m₂_B r] at h2
    exact Option.some.inj h2


end

end GraphInvolution

end Papers.arxiv_1406_0142
