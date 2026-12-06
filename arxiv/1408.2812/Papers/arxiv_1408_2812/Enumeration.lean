module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wrochna, "Homomorphism
   Reconfiguration via Homotopy", arXiv:1408.2812 (v2), https://arxiv.org/abs/1408.2812, DOI:
   https://doi.org/10.1137/17m1122578. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2812.Characterization
public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.SimultaneousConjugacy
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Conjugacy

/-!
# Homomorphism Reconfiguration: Enumeration of Topologically Valid and Realizable Walks

Formalizes Section 7 (Fact 7.1, Fact 7.2, Lemma 7.4, Lemma 7.5) and Section 8 (Theorem 8.1 and
the optimization bounds for Theorem 8.3) of *Homomorphism reconfiguration via homotopy*
(`arXiv:1408.2812` v2, `homoReconf.tex`).

## Main declarations

- `isTopologicallyValid_iff_fundamentalCycles`, `fundCycleEquations`, `fundCycleEquations_def`,
  `isTopologicallyValid_iff_isSimulConjSolution`,
  `exists_isTopologicallyValid_iff_solveSimulConj?`,
  `length_le_of_mem_scsCandidates_fundCycle`, `exists_isTopologicallyValid_bounded`
- `isTopologicallyValid_iff_zpow_primitiveRoot`, `TopoValidClass`, `TopoValidClass.mem`,
  `treeTopoValidClass`, `topoValidClass_of_tree`, `exists_topoValidClass`
- `RealizableClass`, `RealizableClass.mem`, `even_zpow_iff_of_odd`, `even_zpow_of_even`,
  `exists_realizableClass`, `reachComponent`, `exists_realizable_allEven_iff`
- `coset_min_natAbs_bound`, `allEven_opt_candidate_of_shortest`, `allEven_opt_candidate`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2):
  lines 671–675 (Fact 7.1), 679–682 (Fact 7.2), 719–729 (Lemma 7.4), 758–770 (Lemma 7.5),
  813–825 (Theorem 8.1), and 861–880 (Theorem 8.3 optimization bounds).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph

variable {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}

private noncomputable def mapPi1 (α : toLoopHom G H) (q : V) :
    Pi1 (toLoopGraph G) q →* Pi1 H (α q) where
  toFun g := ReducedWalk.ofWalk (g.walk.map α)
  map_one' := ReducedWalk.ext (by simp)
  map_mul' _ _ := ReducedWalk.ext <| by
    simp [Pi1.walk_mul, ← LoopGraph.Walk.reduce_map_reduce, LoopGraph.Walk.map_append,
      LoopGraph.Walk.reduce_append_reduce]
private lemma mapPi1_ofWalk (α : toLoopHom G H) {q : V} (C : G.Walk q q) :
    mapPi1 α q (ReducedWalk.ofWalk (SimpleGraph.Walk.toLoopGraph C)) =
      ReducedWalk.ofWalk (mapWalk α C) :=
  ReducedWalk.ext (by simp [mapPi1, mapWalk_def, ← LoopGraph.Walk.reduce_map_reduce])
private noncomputable def conjPi1 {a b : W} (Q : ReducedWalk H a b) : Pi1 H a →* Pi1 H b where
  toFun u := Q.inv.mul (u.mul Q)
  map_one' := by rw [Pi1.one_eq, ReducedWalk.id_mul, ReducedWalk.inv_mul, Pi1.one_eq]
  map_mul' u v := by
    simp only [Pi1.mul_eq, ReducedWalk.mul_assoc]
    rw [← ReducedWalk.mul_assoc Q Q.inv, ReducedWalk.mul_inv, ReducedWalk.id_mul]
private lemma conjPi1_apply {a b : W} (Q : ReducedWalk H a b) (u : Pi1 H a) :
    conjPi1 Q u = Q.inv.mul (u.mul Q) := by rfl
private lemma conjPi1_mul {a b c : W} (P : ReducedWalk H a b) (Q : ReducedWalk H b c)
    (u : Pi1 H a) : conjPi1 (P.mul Q) u = conjPi1 Q (conjPi1 P u) := by
  simp only [conjPi1_apply, ReducedWalk.inv_mul_rev, ReducedWalk.mul_assoc]
private lemma eq_inv_mul_iff_mul_eq {a b : W} {u : Pi1 H a} {v : Pi1 H b}
    {Q : ReducedWalk H a b} : v = Q.inv.mul (u.mul Q) ↔ u.mul Q = Q.mul v :=
  ⟨fun hv ↦ by rw [hv, ← ReducedWalk.mul_assoc Q Q.inv, ReducedWalk.mul_inv, ReducedWalk.id_mul],
    fun h ↦ by rw [h, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]⟩
private lemma hm1 {x y z : W} (s : ReducedWalk H x y) (r : ReducedWalk H y z) :
    s.inv.mul (s.mul r) = r := by rw [← ReducedWalk.mul_assoc, ReducedWalk.inv_mul]; simp
private lemma hm2 {x y z : W} (s : ReducedWalk H x y) (r : ReducedWalk H x z) :
    s.mul (s.inv.mul r) = r := by rw [← ReducedWalk.mul_assoc, ReducedWalk.mul_inv]; simp

/-- **Fundamental-cycle characterization (`fact:topoEquivAlgo`)**: `Q` is topologically valid iff
conjugacy holds on all co-tree fundamental cycles `SimpleGraph.rootedFundamentalCycle`. -/
theorem isTopologicallyValid_iff_fundamentalCycles {T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (α β : toLoopHom G H) (q : V) (Q : ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid G H α β q Q ↔ ∀ e : (G.coTree T).edgeSet,
      ReducedWalk.ofWalk (mapWalk β (SimpleGraph.rootedFundamentalCycle hTG hT q e)) =
        Q.inv.mul ((ReducedWalk.ofWalk
          (mapWalk α (SimpleGraph.rootedFundamentalCycle hTG hT q e))).mul Q) := by
  rw [isTopologicallyValid_iff]; refine ⟨fun h e ↦ h _, fun h C ↦ ?_⟩
  obtain ⟨L, hL⟩ := SimpleGraph.toLoopGraph_reduce_eq_prod_fundamentalCycles hTG hT q C
  have hα := (mapPi1_ofWalk α C).symm.trans (congrArg (mapPi1 α q) hL)
  have hβ := (mapPi1_ofWalk β C).symm.trans (congrArg (mapPi1 β q) hL)
  rw [map_list_prod, List.map_map] at hα hβ
  change ReducedWalk.ofWalk (mapWalk β C) = conjPi1 Q (ReducedWalk.ofWalk (mapWalk α C))
  rw [hα, hβ, map_list_prod, List.map_map]; congr 1; refine List.map_congr_left fun eb _ ↦ ?_
  have he : mapPi1 β q (ReducedWalk.ofWalk
      (SimpleGraph.Walk.toLoopGraph (SimpleGraph.rootedFundamentalCycle hTG hT q eb.1))) =
      conjPi1 Q (mapPi1 α q (ReducedWalk.ofWalk
        (SimpleGraph.Walk.toLoopGraph (SimpleGraph.rootedFundamentalCycle hTG hT q eb.1)))) := by
    rw [mapPi1_ofWalk, mapPi1_ofWalk]; exact h eb.1
  dsimp only [Function.comp_def]; cases eb.2 <;> simp [he]

/-- System of simultaneous conjugacy equations `(α(C_e), β(C_e))` for co-tree edges `es`. -/
noncomputable def fundCycleEquations {T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet) :
    List (Pi1 H (α q) × Pi1 H (β q)) :=
  es.map fun e ↦ (ReducedWalk.ofWalk (mapWalk α (SimpleGraph.rootedFundamentalCycle hTG hT q e)),
    ReducedWalk.ofWalk (mapWalk β (SimpleGraph.rootedFundamentalCycle hTG hT q e)))
theorem fundCycleEquations_def {T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet) :
    fundCycleEquations hTG hT α β q es = es.map fun e ↦
      (ReducedWalk.ofWalk (mapWalk α (SimpleGraph.rootedFundamentalCycle hTG hT q e)),
        ReducedWalk.ofWalk (mapWalk β (SimpleGraph.rootedFundamentalCycle hTG hT q e))) := by rfl

/-- Topological validity iff `fundCycleEquations` is solved when `es` covers co-tree edges. -/
theorem isTopologicallyValid_iff_isSimulConjSolution {T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet)
    (hes : ∀ e : (G.coTree T).edgeSet, e ∈ es) (Q : ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid G H α β q Q ↔
      LoopGraph.IsSimulConjSolution (fundCycleEquations hTG hT α β q es) Q := by
  rw [isTopologicallyValid_iff_fundamentalCycles hTG hT α β q Q,
    LoopGraph.isSimulConjSolution_iff, fundCycleEquations_def]
  refine ⟨fun h _ hp ↦ ?_,
    fun h e ↦ eq_inv_mul_iff_mul_eq.mpr (h _ (List.mem_map.mpr ⟨e, hes e, rfl⟩))⟩
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact eq_inv_mul_iff_mul_eq.mp (h e)

/-- Existence of a topologically valid walk is decided by `LoopGraph.solveSimulConj?`. -/
theorem exists_isTopologicallyValid_iff_solveSimulConj? {T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet)
    (hes : ∀ e : (G.coTree T).edgeSet, e ∈ es) :
    (∃ Q, IsTopologicallyValid G H α β q Q) ↔
      (LoopGraph.solveSimulConj? (fundCycleEquations hTG hT α β q es)).isSome := by
  simp_rw [isTopologicallyValid_iff_isSimulConjSolution hTG hT α β q es hes]
  exact LoopGraph.exists_simulConjSolution_iff _

private lemma sum_fundCycleEquations_le {T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet) {B : ℕ}
    (hB : ∀ e ∈ es, (SimpleGraph.rootedFundamentalCycle hTG hT q e).length ≤ B) :
    ((fundCycleEquations hTG hT α β q es).map fun p ↦ p.1.walk.length + p.2.walk.length).sum ≤
      2 * B * es.length := by
  have hs := List.sum_le_length_nsmul
    ((fundCycleEquations hTG hT α β q es).map fun p ↦ p.1.walk.length + p.2.walk.length)
    (2 * B) fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (fundCycleEquations_def hTG hT α β q es ▸ hp)
      have h1 := LoopGraph.Walk.length_reduce_le
        (mapWalk α (SimpleGraph.rootedFundamentalCycle hTG hT q e))
      have h2 := LoopGraph.Walk.length_reduce_le
        (mapWalk β (SimpleGraph.rootedFundamentalCycle hTG hT q e))
      have := hB e he; simp only [ReducedWalk.walk_ofWalk, length_mapWalk] at h1 h2 ⊢; omega
  simpa [fundCycleEquations_def, smul_eq_mul, Nat.mul_comm] using hs

/-- Polynomial length bound via `LoopGraph.length_le_of_mem_scsCandidates` on `scsCandidates`. -/
theorem length_le_of_mem_scsCandidates_fundCycle [Fintype W] {T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet) {B : ℕ}
    (hB : ∀ e ∈ es, (SimpleGraph.rootedFundamentalCycle hTG hT q e).length ≤ B)
    {Q : ReducedWalk H (α q) (β q)}
    (hmem : Q ∈ LoopGraph.scsCandidates (fundCycleEquations hTG hT α β q es)) :
    Q.walk.length ≤ (5 * (2 * B * es.length) + 2) * (2 * B * es.length) + Fintype.card W := by
  have hcand := LoopGraph.length_le_of_mem_scsCandidates hmem; dsimp only at hcand
  have hL := sum_fundCycleEquations_le hTG hT α β q es hB
  have := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hL) 2) hL; omega

private lemma core_decomp_len {x : W} (r : Pi1 H x) :
    let su := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced r.isReduced)
    let cu : Pi1 H _ := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore r.isReduced).1
    r = su.mul (cu.mul su.inv) ∧ 2 * su.walk.length + cu.walk.length = r.walk.length :=
  ⟨ReducedWalk.ext <| by
    rw [ReducedWalk.walk_mul, ReducedWalk.walk_mul, LoopGraph.Walk.reduce_append_right,
      ReducedWalk.walk_mk, ReducedWalk.walk_mk, ReducedWalk.walk_inv, ReducedWalk.walk_mk,
      ← LoopGraph.Walk.eq_reducedCore_decomp r.isReduced,
      LoopGraph.Walk.reduce_eq_self_of_isReduced r.isReduced],
   by have h := congrArg LoopGraph.Walk.length (LoopGraph.Walk.eq_reducedCore_decomp r.isReduced)
      simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse] at h
      rw [ReducedWalk.walk_mk, ReducedWalk.walk_mk]; omega⟩
private lemma pi1_len1_or_cy {x : W} {c : Pi1 H x} (hc : c ≠ 1) :
    c.walk.length = 1 ∨ 2 ≤ c.walk.length := by
  cases hcw : c.walk with
  | nil => exact (hc (ReducedWalk.ext hcw)).elim
  | cons _ r => cases r with | nil => exact .inl rfl | cons _ _ => exact .inr (by simp)
private lemma cy_of_core {x : W} {c : Pi1 H x} (hc : c.walk.IsReducedCore)
    (h2 : 2 ≤ c.walk.length) : c.walk.IsCyclicallyReduced ∧ c * c ≠ 1 := by
  have hcy := hc.isCyclicallyReduced_of_two_le h2; refine ⟨hcy, fun hsq ↦ ?_⟩
  have hlen := congrArg (fun z : Pi1 H x ↦ z.walk.length) hsq
  rw [Pi1.mul_eq, ReducedWalk.walk_mul, LoopGraph.Walk.reduce_eq_self_of_isReduced hcy.2,
    LoopGraph.Walk.length_append, Pi1.walk_one, LoopGraph.Walk.length_nil] at hlen; omega
private lemma len_conj_mul {a b c d : W} (s : ReducedWalk H a b) (q : ReducedWalk H b c)
    (t : ReducedWalk H d c) : (s.mul (q.mul t.inv)).walk.length ≤
      s.walk.length + q.walk.length + t.walk.length := by
  have := ReducedWalk.length_mul_le s (q.mul t.inv); have := ReducedWalk.length_mul_le q t.inv
  rw [ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse] at *; omega

private lemma exists_simulConjSolution_bounded [Fintype W] {a b : W}
    (eqs : List (Pi1 H a × Pi1 H b)) {Q₀ : ReducedWalk H a b}
    (hQ₀ : LoopGraph.IsSimulConjSolution eqs Q₀) :
    ∃ Q : ReducedWalk H a b, LoopGraph.IsSimulConjSolution eqs Q ∧ Q.walk.length ≤
      (5 * (eqs.map fun p ↦ p.1.walk.length + p.2.walk.length).sum + 2) *
        (eqs.map fun p ↦ p.1.walk.length + p.2.walk.length).sum + Fintype.card W := by
  classical
  have hQ₀' := LoopGraph.isSimulConjSolution_iff.mp hQ₀
  set L := (eqs.map fun p ↦ p.1.walk.length + p.2.walk.length).sum
  by_cases hall1 : ∀ eq ∈ eqs, eq.1 = 1
  · have hall2 : ∀ eq ∈ eqs, eq.2 = 1 := fun eq heq ↦ by
      have h := hQ₀' eq heq; rw [hall1 eq heq, Pi1.one_eq, ReducedWalk.id_mul] at h
      exact (ReducedWalk.mul_left_cancel Q₀ ((ReducedWalk.mul_id Q₀).trans h)).symm
    obtain ⟨p, hp⟩ :=
      Option.isSome_iff_exists.mp (LoopGraph.isSome_shortestWalk?_iff.mpr ⟨Q₀.walk⟩)
    refine ⟨ReducedWalk.ofWalk p, LoopGraph.isSimulConjSolution_iff.mpr fun eq heq ↦ by
      simp [hall1 eq heq, hall2 eq heq, Pi1.one_eq], ?_⟩
    have := LoopGraph.Walk.length_reduce_le p; have := LoopGraph.length_shortestWalk?_lt_card hp
    rw [ReducedWalk.walk_ofWalk]; omega
  · push Not at hall1; obtain ⟨⟨u₀, v₀⟩, hu₀_mem, hu₀_ne⟩ := hall1
    have hv₀_ne : v₀ ≠ 1 := fun hv1 ↦ hu₀_ne <| by
      have h := hQ₀' (u₀, v₀) hu₀_mem; rw [hv1, Pi1.one_eq, ReducedWalk.mul_id] at h
      exact ReducedWalk.mul_right_cancel Q₀ (h.trans (ReducedWalk.id_mul Q₀).symm)
    let su := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced u₀.isReduced)
    let cu : Pi1 H _ := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore u₀.isReduced).1
    let sv := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced v₀.isReduced)
    let cv : Pi1 H _ := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore v₀.isReduced).1
    let Q' := su.inv.mul (Q₀.mul sv)
    obtain ⟨hu₀_de, hdu⟩ := core_decomp_len u₀; obtain ⟨hv₀_de, hdv⟩ := core_decomp_len v₀
    change u₀ = su.mul (cu.mul su.inv) at hu₀_de; change v₀ = sv.mul (cv.mul sv.inv) at hv₀_de
    change 2 * su.walk.length + cu.walk.length = u₀.walk.length at hdu
    change 2 * sv.walk.length + cv.walk.length = v₀.walk.length at hdv
    have hQ₀_eq : Q₀ = su.mul (Q'.mul sv.inv) := by
      simp only [Q', ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id, hm2]
    have hconj : cu.mul Q' = Q'.mul cv := by
      have hsol := hQ₀' (u₀, v₀) hu₀_mem; dsimp only at hsol; rw [hu₀_de, hv₀_de] at hsol
      have h1 := congrArg (fun z ↦ su.inv.mul (z.mul sv)) hsol
      simpa only [Q', ReducedWalk.mul_assoc, hm1 su, ReducedWalk.inv_mul,
        ReducedWalk.mul_id] using h1
    have hcu_ne : cu ≠ 1 := fun h1 ↦ hu₀_ne (by simp [hu₀_de, h1, Pi1.one_eq])
    have hcv_ne : cv ≠ 1 := fun h1 ↦ hv₀_ne (by simp [hv₀_de, h1, Pi1.one_eq])
    have hL₀ : u₀.walk.length + v₀.walk.length ≤ L := List.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨(u₀, v₀), hu₀_mem, rfl⟩)
    have hL_quad : L ≤ (5 * L + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    have hcu_core := LoopGraph.Walk.reducedCore_isReducedCore u₀.isReduced
    have hcv_core := LoopGraph.Walk.reducedCore_isReducedCore v₀.isReduced
    have hsq1 : ∀ {x : W} {c : Pi1 H x}, c.walk.length = 1 → c * c = 1 := fun {x c} hc ↦ by
      cases hcw : c.walk with | nil => simp [hcw] at hc | cons h r =>
      cases r with | cons _ _ => simp [hcw] at hc | nil =>
      rw [show c = ReducedWalk.singleLoop h from ReducedWalk.ext
        (hcw.trans (ReducedWalk.walk_singleLoop h).symm), ReducedWalk.singleLoop_mul_self]
    rcases pi1_len1_or_cy hcu_ne with hcu1 | hcu2
    · have hcv_sq : cv * cv = 1 := ReducedWalk.mul_left_cancel Q' <| by
        rw [Pi1.mul_eq, ← ReducedWalk.mul_assoc, ← hconj, ReducedWalk.mul_assoc, ← hconj,
          ← ReducedWalk.mul_assoc, ← Pi1.mul_eq, hsq1 hcu1, Pi1.one_eq, ReducedWalk.id_mul]
        exact (ReducedWalk.mul_id Q').symm
      have hcv1 : cv.walk.length = 1 := (pi1_len1_or_cy hcv_ne).resolve_right fun h2 ↦
        (cy_of_core (c := cv) hcv_core h2).2 hcv_sq
      obtain ⟨hy, _, hQ'_cases⟩ := LoopGraph.loop_conj_cases cu cv hcu1 hcv1 Q' hconj
      have hQ'_le : Q'.walk.length ≤ 1 := by
        have hf : ∀ {x y : W} (h : x = y) {c : Pi1 H x} {q : ReducedWalk H x y}, c.walk.length = 1
            → (q = h ▸ (1 : Pi1 H x) ∨ q = h ▸ c) → q.walk.length ≤ 1 := by
          rintro _ _ rfl _ _ hc (rfl | rfl) <;> [simp; omega]
        exact hf hy hcu1 hQ'_cases
      have := len_conj_mul su Q' sv; exact ⟨Q₀, hQ₀, by rw [hQ₀_eq]; omega⟩
    · obtain ⟨hcu_cy, hcu_nsq⟩ := cy_of_core (c := cu) hcu_core hcu2
      have hcv2 : 2 ≤ cv.walk.length := (pi1_len1_or_cy hcv_ne).resolve_left fun hcv1 ↦
        hcu_nsq <| ReducedWalk.mul_right_cancel Q' <| by
          rw [Pi1.mul_eq, ReducedWalk.mul_assoc, hconj, ← ReducedWalk.mul_assoc, hconj,
            ReducedWalk.mul_assoc, ← Pi1.mul_eq, hsq1 hcv1, Pi1.one_eq, ReducedWalk.mul_id]
          exact (ReducedWalk.id_mul Q').symm
      obtain ⟨n, k, hk, _, hQ'_form⟩ := LoopGraph.conj_cyclicallyReduced_structure hcu_cy
        (cy_of_core (c := cv) hcv_core hcv2).1 hcu2 hconj
      let p : ReducedWalk H _ _ := hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)
      have hp_len : p.walk.length ≤ cu.walk.length := by
        have hf : ∀ {x y z : W} {w : H.Walk x y} (hw : w.IsReduced) (he : y = z),
            (he ▸ ReducedWalk.mk hw).walk.length = w.length := fun _ he ↦ by cases he; rfl
        rw [hf _ hk, LoopGraph.Walk.length_splitAt_fst]; exact Nat.min_le_right _ _
      by_cases hcomm : ∀ eq ∈ eqs, eq.1 * u₀ = u₀ * eq.1
      · let Q := su.mul (p.mul sv.inv)
        have hQ_eq : Q = (u₀ ^ (-n)).mul Q₀ := by
          have hu_zn : u₀ ^ (-n) = su.mul ((cu ^ (-n) : Pi1 H _).mul su.inv) := by
            conv_lhs => rw [hu₀_de]; exact LoopGraph.Pi1.conj_zpow su cu (-n)
          rw [hu_zn, hQ₀_eq, hQ'_form]; dsimp only [Q]; simp only [ReducedWalk.mul_assoc]
          rw [hm1 su, ← ReducedWalk.mul_assoc (cu ^ (-n)), ← Pi1.mul_eq, ← zpow_add,
            neg_add_cancel, zpow_zero, Pi1.one_eq, ReducedWalk.id_mul]
        have := len_conj_mul su p sv
        refine ⟨Q, LoopGraph.isSimulConjSolution_iff.mpr fun eq heq ↦ ?_,
          by dsimp only [Q]; omega⟩
        rw [hQ_eq, ← ReducedWalk.mul_assoc, ← Pi1.mul_eq, Commute.zpow_right (hcomm eq heq) (-n),
          Pi1.mul_eq, ReducedWalk.mul_assoc, hQ₀' eq heq, ← ReducedWalk.mul_assoc]
      · push Not at hcomm; obtain ⟨⟨u₁, v₁⟩, huv₁_mem, huv₁_nc⟩ := hcomm
        let A := su.inv.mul (u₁.mul su); let B := sv.inv.mul (v₁.mul sv)
        have hnc_A : A * cu ≠ cu * A := fun hc ↦ huv₁_nc <| by
          have h1 := congrArg (fun z : Pi1 H _ ↦ su.mul (z.mul su.inv)) hc
          simp only [A, Pi1.mul_eq, ReducedWalk.mul_assoc, hm2, ReducedWalk.mul_inv,
            ReducedWalk.mul_id] at h1
          rw [Pi1.mul_eq, Pi1.mul_eq, hu₀_de]; simpa only [ReducedWalk.mul_assoc] using h1
        have hconj_AB : (cu ^ n).inv.mul (A.mul (cu ^ n)) = p.mul (B.mul p.inv) := by
          have hsol₁ := hQ₀' (u₁, v₁) huv₁_mem; rw [hQ₀_eq, hQ'_form] at hsol₁
          have h1 := congrArg (fun z ↦ (su.mul (cu ^ n)).inv.mul (z.mul (sv.mul p.inv))) hsol₁
          change _ = _ at h1; simpa only [cu, p, A, B, ReducedWalk.inv_mul_rev,
            ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id, hm1] using h1
        have hn_bnd := LoopGraph.zpow_conj_natAbs_le_of_eq hcu_cy hcu2 hnc_A hconj_AB
        have hL₁ : u₁.walk.length + v₁.walk.length ≤ L := List.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨(u₁, v₁), huv₁_mem, rfl⟩)
        have hconj_len : ∀ {x y : W} (s : ReducedWalk H x y) (w : Pi1 H x),
            (s.inv.mul (w.mul s)).walk.length ≤ w.walk.length + 2 * s.walk.length := fun s w ↦ by
          have := ReducedWalk.length_mul_le s.inv (w.mul s); have := ReducedWalk.length_mul_le w s
          rw [ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse] at *; omega
        have hA_le : A.walk.length ≤ u₁.walk.length + 2 * su.walk.length := hconj_len su u₁
        have hB_le : B.walk.length ≤ v₁.walk.length + 2 * sv.walk.length := hconj_len sv v₁
        have hcn_len : (cu ^ n).walk.length = n.natAbs * cu.walk.length := by
          conv_lhs => rw [← ReducedWalk.ofWalk_walk cu]
          rw [LoopGraph.Walk.ReducedWalk.ofWalk_zPow_eq_zPow hcu_cy n, LoopGraph.Walk.length_zPow]
        have := len_conj_mul su ((cu ^ n).mul p) sv; have := ReducedWalk.length_mul_le (cu ^ n) p
        have hprod := Nat.mul_le_mul (show n.natAbs ≤ 5 * L + 1 by omega)
          (show cu.walk.length ≤ L by omega)
        have hquad : (5 * L + 1) * L + L = (5 * L + 2) * L := by ring
        refine ⟨Q₀, hQ₀, ?_⟩; rw [hQ₀_eq, hQ'_form]
        change (su.mul (((cu ^ n).mul p).mul sv.inv)).walk.length ≤ _; omega

/-- Polynomial walk-length bound for topological validity when fundamental-cycle lengths `≤ B`. -/
theorem exists_isTopologicallyValid_bounded [Fintype W] {T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet)
    (hes : ∀ e : (G.coTree T).edgeSet, e ∈ es) {B : ℕ}
    (hB : ∀ e ∈ es, (SimpleGraph.rootedFundamentalCycle hTG hT q e).length ≤ B)
    (hex : ∃ Q, IsTopologicallyValid G H α β q Q) :
    (LoopGraph.solveSimulConj? (fundCycleEquations hTG hT α β q es)).isSome ∧
      ∃ Q, IsTopologicallyValid G H α β q Q ∧ Q.walk.length ≤
        (5 * (2 * B * es.length) + 2) * (2 * B * es.length) + Fintype.card W := by
  obtain ⟨Q₀, hQ₀⟩ := hex; obtain ⟨Q, hQsol, hQlen⟩ := exists_simulConjSolution_bounded _
    ((isTopologicallyValid_iff_isSimulConjSolution hTG hT α β q es hes Q₀).mp hQ₀)
  have hL := sum_fundCycleEquations_le hTG hT α β q es hB
  have := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hL) 2) hL
  exact ⟨(exists_isTopologicallyValid_iff_solveSimulConj? hTG hT α β q es hes).mp ⟨Q₀, hQ₀⟩,
    Q, (isTopologicallyValid_iff_isSimulConjSolution hTG hT α β q es hes Q).mpr hQsol, by omega⟩

private lemma conj_zpow_mul_eq {a b : W} {R A : Pi1 H a} {P : ReducedWalk H a b} {z : ℤ}
    (hA : A = R ^ z) (n : ℤ) :
    P.inv.mul (A.mul P) = ((R ^ n).mul P).inv.mul (A.mul ((R ^ n).mul P)) := by
  have hcomm : conjPi1 (R ^ n) A = A := by
    rw [conjPi1_apply, ← Pi1.mul_eq, ← Pi1.inv_eq, ← Pi1.mul_eq, hA, ← zpow_add, add_comm z n,
      zpow_add, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [← conjPi1_apply, ← conjPi1_apply, conjPi1_mul, hcomm]

/-- **Lemma 7.4 (`lem:cycleTopoValid`)**: `Q` is topologically valid iff it shifts `P` by an
integer power of `primitiveRoot α(C)` for every `C` with `α(C) ≠ 1`. -/
theorem isTopologicallyValid_iff_zpow_primitiveRoot {α β : toLoopHom G H} {q : V}
    {P : ReducedWalk H (α q) (β q)} (hP : IsTopologicallyValid G H α β q P)
    (Q : ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid G H α β q Q ↔
      ∀ (C : G.Walk q q), ReducedWalk.ofWalk (mapWalk α C) ≠ 1 →
        ∃ n : ℤ, Q = (primitiveRoot (ReducedWalk.ofWalk (mapWalk α C)) ^ n).mul P := by
  rw [isTopologicallyValid_iff] at hP ⊢; refine ⟨fun hQ C hAC ↦ ?_, fun h C ↦ ?_⟩
  · let A : Pi1 H (α q) := ReducedWalk.ofWalk (mapWalk α C); let D : Pi1 H (α q) := Q.mul P.inv
    have h1 := eq_inv_mul_iff_mul_eq.mp ((hP C).symm.trans (hQ C))
    have hcomm : A * D = D * A := by
      calc A * D = (A.mul Q).mul P.inv := by simp only [D, Pi1.mul_eq, ReducedWalk.mul_assoc]
        _ = (Q.mul (P.inv.mul (A.mul P))).mul P.inv := by rw [← h1]
        _ = D * A := by simp [D, Pi1.mul_eq, ReducedWalk.mul_assoc]
    obtain ⟨n, hn⟩ := Pi1.commute_eq_zpow_of_commute hAC hcomm
    exact ⟨n, by rw [← hn]; simp [D, ReducedWalk.mul_assoc]⟩
  · let A : Pi1 H (α q) := ReducedWalk.ofWalk (mapWalk α C)
    by_cases hA : A = 1
    · rw [hP C, ← conjPi1_apply P A, ← conjPi1_apply Q A, hA, map_one, map_one]
    · obtain ⟨n, rfl⟩ := h C hA; rw [hP C]; obtain ⟨k, _, hAk⟩ := exists_pow_primitiveRoot hA
      exact conj_zpow_mul_eq (by rw [zpow_natCast]; exact hAk) n

/-- Classification of topologically valid walks `Q ∈ π(H)(a, b)` in Lemma 7.5. -/
inductive TopoValidClass (H : LoopGraph W) (a b : W) : Type _
  | empty | singleton (Q : ReducedWalk H a b)
  | coset (R : Pi1 H a) (hR : R ≠ 1) (hprim : IsPrimitiveRoot R R) (P : ReducedWalk H a b) | all
/-- Membership predicate on `TopoValidClass H a b`. -/
def TopoValidClass.mem {a b : W} : TopoValidClass H a b → ReducedWalk H a b → Prop
  | .empty, _ => False | .singleton Q₀, Q => Q = Q₀
  | .coset R _ _ P, Q => ∃ n : ℤ, Q = (R ^ n).mul P | .all, _ => True
@[simp] theorem TopoValidClass.mem_empty {a b : W} (Q : ReducedWalk H a b) :
    (TopoValidClass.empty : TopoValidClass H a b).mem Q ↔ False := by rfl
@[simp] theorem TopoValidClass.mem_singleton {a b : W} (Q₀ Q : ReducedWalk H a b) :
    (TopoValidClass.singleton Q₀).mem Q ↔ Q = Q₀ := by rfl
@[simp] theorem TopoValidClass.mem_coset {a b : W} (R : Pi1 H a) (hR : R ≠ 1)
    (hprim : IsPrimitiveRoot R R) (P Q : ReducedWalk H a b) :
    (TopoValidClass.coset R hR hprim P).mem Q ↔ ∃ n : ℤ, Q = (R ^ n).mul P := by rfl
@[simp] theorem TopoValidClass.mem_all {a b : W} (Q : ReducedWalk H a b) :
    (TopoValidClass.all : TopoValidClass H a b).mem Q ↔ True := by rfl

/-- Algorithmic `TopoValidClass` from a spanning tree `T ≤ G` and co-tree edge list. -/
noncomputable def treeTopoValidClass {T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet) :
    TopoValidClass H (α q) (β q) :=
  let _ := Classical.propDecidable
  match LoopGraph.solveSimulConj? (fundCycleEquations hTG hT α β q es) with
  | none => .empty | some P =>
    let cycImg : (G.coTree T).edgeSet → Pi1 H (α q) := fun e ↦
      ReducedWalk.ofWalk (mapWalk α (SimpleGraph.rootedFundamentalCycle hTG hT q e))
    if hne : ∃ e₀ ∈ es, cycImg e₀ ≠ 1 then
      let e₀ := Classical.choose hne; let he₀ : cycImg e₀ ≠ 1 := (Classical.choose_spec hne).2
      if ∀ e ∈ es, cycImg e * cycImg e₀ = cycImg e₀ * cycImg e then
        .coset (primitiveRoot (cycImg e₀)) (primitiveRoot_ne_one he₀)
          (isPrimitiveRoot_self_of_ne_one he₀) P
      else .singleton P
    else .all

/-- **Algorithmic Lemma 7.5 (`topoValidClass_of_tree`)**: `treeTopoValidClass` classifies all
topologically valid walks when `es` covers `(G.coTree T).edgeSet`. -/
theorem topoValidClass_of_tree {T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (α β : toLoopHom G H) (q : V) (es : List (G.coTree T).edgeSet)
    (hes : ∀ e : (G.coTree T).edgeSet, e ∈ es) (Q : ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid G H α β q Q ↔ (treeTopoValidClass hTG hT α β q es).mem Q := by
  classical
  let cycImg : (G.coTree T).edgeSet → Pi1 H (α q) := fun e ↦
    ReducedWalk.ofWalk (mapWalk α (SimpleGraph.rootedFundamentalCycle hTG hT q e))
  dsimp only [treeTopoValidClass]
  cases hsol : LoopGraph.solveSimulConj? (fundCycleEquations hTG hT α β q es) with
  | none =>
    simp only [TopoValidClass.mem_empty, iff_false]; intro hQ
    have := (exists_isTopologicallyValid_iff_solveSimulConj? hTG hT α β q es hes).mp ⟨Q, hQ⟩
    simp [hsol] at this
  | some P =>
    have hP := (isTopologicallyValid_iff_isSimulConjSolution hTG hT α β q es hes P).mpr
      (LoopGraph.isSimulConjSolution_of_solveSimulConj?_eq_some hsol)
    dsimp only; split_ifs with hne hcomm
    · have he₀_ne : cycImg (Classical.choose hne) ≠ 1 := (Classical.choose_spec hne).2
      simp only [TopoValidClass.mem_coset]
      refine ⟨fun hQ ↦ (isTopologicallyValid_iff_zpow_primitiveRoot hP Q).mp hQ _ he₀_ne,
        fun ⟨n, hn⟩ ↦ ?_⟩
      rw [hn, isTopologicallyValid_iff_fundamentalCycles hTG hT]; intro e
      obtain ⟨z, hz⟩ := Pi1.commute_eq_zpow_of_commute he₀_ne (hcomm e (hes e)).symm
      rw [(isTopologicallyValid_iff_fundamentalCycles hTG hT α β q P).mp hP e]
      exact conj_zpow_mul_eq hz n
    · have he₀_ne : cycImg (Classical.choose hne) ≠ 1 := (Classical.choose_spec hne).2
      push Not at hcomm; obtain ⟨e₁, _, hnc⟩ := hcomm
      have he₁_ne : cycImg e₁ ≠ 1 := fun h1 ↦ hnc <| by
        change cycImg e₁ * _ = _ * cycImg e₁; rw [h1, one_mul, mul_one]
      simp only [TopoValidClass.mem_singleton]; refine ⟨fun hQ ↦ ?_, fun hQP ↦ hQP ▸ hP⟩
      obtain ⟨n₀, hn₀⟩ := (isTopologicallyValid_iff_zpow_primitiveRoot hP Q).mp hQ _ he₀_ne
      obtain ⟨n₁, hn₁⟩ := (isTopologicallyValid_iff_zpow_primitiveRoot hP Q).mp hQ _ he₁_ne
      rw [hn₀, Pi1.zpow_eq_one_of_zpow_eq_of_not_commute (Ne.symm hnc)
        (ReducedWalk.mul_right_cancel P (hn₀.symm.trans hn₁)), Pi1.one_eq, ReducedWalk.id_mul]
    · simp only [TopoValidClass.mem_all, iff_true]; push Not at hne
      rw [isTopologicallyValid_iff_fundamentalCycles hTG hT]; intro e
      have he1 : cycImg e = 1 := hne e (hes e)
      change ReducedWalk.ofWalk (mapWalk β _) = conjPi1 Q (cycImg e)
      rw [he1, map_one, (isTopologicallyValid_iff_fundamentalCycles hTG hT α β q P).mp hP e]
      change conjPi1 P (cycImg e) = _; rw [he1, map_one]

/-- **Lemma 7.5 (`lem:topoValidEnumeration`)**: on a finite connected simple graph `G`, the set of
topologically valid walks `Q ∈ π(H)(α q, β q)` belongs to one of the four `TopoValidClass`es. -/
theorem exists_topoValidClass [Finite V] (hconn : G.Connected) (α β : toLoopHom G H) (q : V) :
    ∃ cls : TopoValidClass H (α q) (β q), ∀ Q, IsTopologicallyValid G H α β q Q ↔ cls.mem Q := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_spanning_tree
  have : Fintype (G.coTree T).edgeSet := Fintype.ofFinite _
  exact ⟨treeTopoValidClass hTG hT α β q (Finset.univ : Finset (G.coTree T).edgeSet).toList,
    topoValidClass_of_tree hTG hT α β q _ fun e ↦ Finset.mem_toList.mpr (Finset.mem_univ e)⟩

private lemma even_npow_iff {a : W} (R : Pi1 H a) :
    ∀ k : ℕ, Even (R ^ k).walk.length ↔ Even R.walk.length ∨ Even k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', Pi1.mul_eq, ReducedWalk.even_length_mul_iff, even_npow_iff R k,
      Nat.even_add_one]; tauto
/-- If `R : Pi1 H a` has even reduced walk length, every integer power `R ^ n` has even length. -/
theorem even_zpow_of_even {a : W} {R : Pi1 H a} (hR : Even R.walk.length) (n : ℤ) :
    Even (R ^ n).walk.length := by cases n with
  | ofNat k => simpa [zpow_natCast] using (even_npow_iff R k).mpr (.inl hR)
  | negSucc k => simp [zpow_negSucc, Pi1.walk_inv, even_npow_iff R (k + 1), hR]
/-- If `R : Pi1 H a` has odd reduced walk length, `Even (R ^ n).walk.length ↔ Even n`. -/
theorem even_zpow_iff_of_odd {a : W} {R : Pi1 H a} (hR : ¬Even R.walk.length) (n : ℤ) :
    Even (R ^ n).walk.length ↔ Even n := by cases n with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast, zpow_natCast, Int.even_natCast, hR] using even_npow_iff R k
  | negSucc k =>
    rw [zpow_negSucc, Pi1.walk_inv, LoopGraph.Walk.length_reverse, even_npow_iff R (k + 1)]
    simp only [hR, false_or, Int.negSucc_eq, even_neg]
    rw [← Int.even_natCast, Int.natCast_add, Nat.cast_one, add_comm]

/-- Classification of realizable walks `Q ∈ π(H)(a, b)` in Theorem 8.1. -/
inductive RealizableClass (H : LoopGraph W) (a b : W) : Type _
  | empty | singleton (Q : ReducedWalk H a b)
  | coset (R : Pi1 H a) (P : ReducedWalk H a b) | allEven
/-- Membership predicate on `RealizableClass H a b`. -/
def RealizableClass.mem {a b : W} : RealizableClass H a b → ReducedWalk H a b → Prop
  | .empty, _ => False | .singleton Q₀, Q => Q = Q₀
  | .coset R P, Q => ∃ n : ℤ, Q = (R ^ n).mul P | .allEven, Q => Even Q.walk.length
@[simp] theorem RealizableClass.mem_empty {a b : W} (Q : ReducedWalk H a b) :
    (RealizableClass.empty : RealizableClass H a b).mem Q ↔ False := by rfl
@[simp] theorem RealizableClass.mem_singleton {a b : W} (Q₀ Q : ReducedWalk H a b) :
    (RealizableClass.singleton Q₀).mem Q ↔ Q = Q₀ := by rfl
@[simp] theorem RealizableClass.mem_coset {a b : W} (R : Pi1 H a) (P Q : ReducedWalk H a b) :
    (RealizableClass.coset R P).mem Q ↔ ∃ n : ℤ, Q = (R ^ n).mul P := by rfl
@[simp] theorem RealizableClass.mem_allEven {a b : W} (Q : ReducedWalk H a b) :
    (RealizableClass.allEven : RealizableClass H a b).mem Q ↔ Even Q.walk.length := by rfl

/-- **Theorem 8.1 (`thm:realizableEnumeration`)**: classification of realizable walks into empty,
singleton, cyclic coset, or all even-length reduced walks. -/
theorem exists_realizableClass [Finite V] (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) (α β : toLoopHom G H) (q : V) :
    ∃ cls : RealizableClass H (α q) (β q),
      ∀ Q, IsRealizable hmnp hconn hedge α β q Q ↔ cls.mem Q := by
  by_cases htight : ∃ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C
  · obtain ⟨u, C, hC⟩ := htight; obtain ⟨W⟩ := hconn u q
    by_cases hex : ∃ Q₀, IsRealizable hmnp hconn hedge α β q Q₀
    · obtain ⟨Q₀, hQ₀⟩ := hex; refine ⟨.singleton Q₀, fun Q ↦ ⟨fun hQ ↦ ?_, fun h ↦ h ▸ hQ₀⟩⟩
      obtain ⟨hu₁, hQ₁⟩ := eq_of_isRealizable_of_isTightClosedWalk hQ hC C.start_mem_support W
      obtain ⟨hu₂, hQ₂⟩ := eq_of_isRealizable_of_isTightClosedWalk hQ₀ hC C.start_mem_support W
      simp only [RealizableClass.mem_singleton]; rw [hQ₁, Subsingleton.elim hu₁ hu₂, ← hQ₂]
    · exact ⟨.empty, fun Q ↦ by simpa using fun h ↦ hex ⟨Q, h⟩⟩
  · have hchar : ∀ Q, IsRealizable hmnp hconn hedge α β q Q ↔
        IsTopologicallyValid G H α β q Q ∧ Even Q.walk.length :=
      fun Q ↦ isRealizable_iff_of_no_tightClosedWalk hmnp hconn hedge α β q Q htight
    obtain ⟨tcls, htcls⟩ := exists_topoValidClass hconn α β q; cases tcls with
    | empty => exact ⟨.empty, fun Q ↦ by rw [hchar, htcls]; simp⟩
    | singleton P =>
      by_cases hPe : Even P.walk.length
      · exact ⟨.singleton P, fun Q ↦ by rw [hchar, htcls]; simpa using fun h ↦ h ▸ hPe⟩
      · exact ⟨.empty, fun Q ↦ by rw [hchar, htcls]; simp only [TopoValidClass.mem_singleton,
          RealizableClass.mem_empty, iff_false, not_and]; exact fun h he ↦ hPe (h ▸ he)⟩
    | coset R _ _ P =>
      by_cases hRe : Even R.walk.length <;> by_cases hPe : Even P.walk.length
      · refine ⟨.coset R P, fun Q ↦ ?_⟩; rw [hchar, htcls]
        simp only [TopoValidClass.mem_coset, RealizableClass.mem_coset, and_iff_left_iff_imp]
        rintro ⟨n, rfl⟩; rw [ReducedWalk.even_length_mul_iff]
        exact ⟨fun _ ↦ hPe, fun _ ↦ even_zpow_of_even hRe n⟩
      · refine ⟨.empty, fun Q ↦ ?_⟩; rw [hchar, htcls]
        simp only [TopoValidClass.mem_coset, RealizableClass.mem_empty, iff_false, not_and]
        rintro ⟨n, rfl⟩ he; rw [ReducedWalk.even_length_mul_iff] at he
        exact hPe (he.mp (even_zpow_of_even hRe n))
      · refine ⟨.coset (R ^ (2 : ℤ)) P, fun Q ↦ ?_⟩; rw [hchar, htcls]
        simp only [TopoValidClass.mem_coset, RealizableClass.mem_coset]
        refine ⟨fun ⟨⟨n, hn⟩, he⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
        · rw [hn, ReducedWalk.even_length_mul_iff] at he
          obtain ⟨m, rfl⟩ := (even_zpow_iff_of_odd hRe n).mp (he.mpr hPe)
          exact ⟨m, by rw [hn, ← two_mul, zpow_mul]⟩
        · have h2m : Q = (R ^ (2 * m)).mul P := by rwa [zpow_mul]
          refine ⟨⟨2 * m, h2m⟩, ?_⟩; rw [h2m, ReducedWalk.even_length_mul_iff]
          exact ⟨fun _ ↦ hPe, fun _ ↦ (even_zpow_iff_of_odd hRe (2 * m)).mpr ⟨m, two_mul m⟩⟩
      · refine ⟨.coset (R ^ (2 : ℤ)) (R.mul P), fun Q ↦ ?_⟩; rw [hchar, htcls]
        simp only [TopoValidClass.mem_coset, RealizableClass.mem_coset]
        refine ⟨fun ⟨⟨n, hn⟩, he⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
        · rw [hn, ReducedWalk.even_length_mul_iff] at he
          obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp fun hne ↦
            hPe (he.mp ((even_zpow_iff_of_odd hRe n).mpr hne))
          exact ⟨m, by rw [hn, zpow_add, zpow_one, zpow_mul, Pi1.mul_eq, ReducedWalk.mul_assoc]⟩
        · have h2m1 : Q = (R ^ (2 * m + 1)).mul P := by
            rw [hm, zpow_add, zpow_one, zpow_mul, Pi1.mul_eq, ReducedWalk.mul_assoc]
          refine ⟨⟨2 * m + 1, h2m1⟩, ?_⟩; rw [h2m1, ReducedWalk.even_length_mul_iff]
          rw [even_zpow_iff_of_odd hRe]; simp [hPe, Int.not_even_iff_odd.mpr ⟨m, rfl⟩]
    | all => exact ⟨.allEven, fun Q ↦ by rw [hchar, htcls]; simp⟩

/-- Induced `LoopGraph` on the connected component `{ x : W // H.Reachable a x }` of `a`. -/
def reachComponent (H : LoopGraph W) (a : W) : LoopGraph { x : W // H.Reachable a x } where
  edgePairs := {p | H.Adj p.1.1 p.2.1}; symm := ⟨fun _ _ h ↦ H.adj_symm h⟩
@[simp] theorem reachComponent_adj (H : LoopGraph W) (a : W)
    (u v : { x : W // H.Reachable a x }) : (reachComponent H a).Adj u v ↔ H.Adj u.1 v.1 := Iff.rfl
private def liftWalkReach {a : W} : ∀ {u v : W} (hu : H.Reachable a u) (w : H.Walk u v),
    (reachComponent H a).Walk ⟨u, hu⟩ ⟨v, hu.trans ⟨w⟩⟩
  | _, _, _, .nil => .nil
  | _, _, hu, .cons h w =>
    .cons ((reachComponent_adj H a _ _).mpr h) (liftWalkReach (hu.trans h.reachable) w)
private lemma len_liftWalkReach {a : W} : ∀ {u v : W} (hu : H.Reachable a u) (w : H.Walk u v),
    (liftWalkReach hu w).length = w.length
  | _, _, _, .nil => rfl
  | _, _, hu, .cons h w => by simp [liftWalkReach, len_liftWalkReach (hu.trans h.reachable) w]
/-- Connectedness of `reachComponent H a`. -/
theorem reachComponent_connected (H : LoopGraph W) (a : W) : (reachComponent H a).Connected :=
  ⟨⟨⟨a, .rfl⟩⟩, fun u v ↦ (u.2.symm.trans v.2).elim fun w ↦ ⟨liftWalkReach u.2 w⟩⟩

/-- **Reachability criterion in `allEven` (`exists_realizable_allEven_iff`)**: an even walk
exists iff `a` reaches `b` and either `reachComponent H a` is non-bipartite or all walks even. -/
theorem exists_realizable_allEven_iff (H : LoopGraph W) (a b : W) :
    (∃ Q : ReducedWalk H a b, (RealizableClass.allEven : RealizableClass H a b).mem Q) ↔
      ∃ _ : H.Reachable a b,
        ¬(reachComponent H a).IsBipartite ∨ ∀ w : H.Walk a b, Even w.length := by
  have hev : (∃ Q : ReducedWalk H a b, (RealizableClass.allEven).mem Q) ↔
      ∃ w : H.Walk a b, Even w.length := ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q.walk, hQ⟩, fun ⟨w, hw⟩ ↦
    ⟨ReducedWalk.ofWalk w, by rwa [RealizableClass.mem_allEven, ReducedWalk.walk_ofWalk,
      LoopGraph.Walk.even_length_reduce_iff]⟩⟩
  rw [hev]; refine ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w⟩, ?_⟩, ?_⟩
  · exact (((reachComponent_connected H a).exists_even_walk_iff ⟨a, .rfl⟩ ⟨b, ⟨w⟩⟩).mp
      ⟨liftWalkReach .rfl w, by rwa [len_liftWalkReach]⟩).imp id fun hall w' ↦ by
        simpa [len_liftWalkReach] using hall (liftWalkReach .rfl w')
  · rintro ⟨hr, hnb | hall⟩
    · obtain ⟨wc, hwc⟩ := ((reachComponent_connected H a).exists_even_walk_iff
        ⟨a, .rfl⟩ ⟨b, hr⟩).mpr (.inl hnb)
      exact ⟨wc.map ⟨Subtype.val, fun _ _ h ↦ (reachComponent_adj H a _ _).mp h⟩, by simpa⟩
    · exact hr.elim fun w ↦ ⟨w, hall w⟩

/-- **Case 2 coset minimization bound (`coset_min_natAbs_bound`)**: loop-torsion dichotomy
`R * R = 1` vs linear exponent bound `2 * n.natAbs ≤ B + |P|` when core length `≥ 2`. -/
theorem coset_min_natAbs_bound [Fintype V] {α β : toLoopHom G H} {q : V}
    (R : Pi1 H (α q)) (P : ReducedWalk H (α q) (β q))
    (walks : ∀ v : V, G.Walk q v) (hq : walks q = .nil) :
    (R * R = 1 → ∀ n : ℤ, (R ^ n).mul P = P ∨ (R ^ n).mul P = R.mul P) ∧
      (2 ≤ (R.walk.reducedCore R.isReduced).length → ∀ (B : ℕ) (n : ℤ),
        ∑ v : V, (vertexTarget α β (walks v) ((R ^ n).mul P)).walk.length ≤ B →
          2 * n.natAbs ≤ B + P.walk.length) := by
  refine ⟨fun hR2 n ↦ ?_, fun h2 B n hB ↦ ?_⟩
  · have hz2 : R ^ (2 : ℤ) = 1 := by rw [zpow_two, hR2]
    have hRn : R ^ n = R ^ (n % 2) := by conv_lhs =>
      rw [show n = 2 * (n / 2) + n % 2 by omega, zpow_add, zpow_mul, hz2, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one n with hm | hm
    · left; rw [hRn, hm, zpow_zero, Pi1.one_eq, ReducedWalk.id_mul]
    · right; rw [hRn, hm, zpow_one]
  · have hnat : ∀ k : ℕ, 2 * k ≤ (R ^ k).walk.length := fun k ↦ by
      cases k with | zero => omega | succ k =>
        have hw := congrArg LoopGraph.Walk.length
          (LoopGraph.Walk.pow_walk_of_two_le_core h2 (Nat.succ_pos k))
        simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_pow,
          LoopGraph.Walk.length_reverse] at hw; nlinarith [h2]
    have hzpow : 2 * n.natAbs ≤ (R ^ n).walk.length := by cases n with
      | ofNat k => simpa [zpow_natCast] using hnat k
      | negSucc k => simpa [zpow_negSucc, Pi1.walk_inv] using hnat (k + 1)
    have hq_le := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans hB
    rw [hq, vertexTarget_nil] at hq_le; have := ReducedWalk.le_length_mul_left (R ^ n) P; omega

private lemma vertexTarget_cancel_mid {α β : toLoopHom G H} {q v : V} (walk : G.Walk q v)
    {x y : W} (k : H.Walk (α q) x) (a' : H.Walk x (α v)) (m : H.Walk (β q) y)
    (b' : H.Walk y (β v)) (mid : H.Walk x y)
    (hA : (ReducedWalk.ofWalk (mapWalk α walk)).walk = k.append a')
    (hB : (ReducedWalk.ofWalk (mapWalk β walk)).walk = m.append b') :
    vertexTarget α β walk (ReducedWalk.ofWalk (k.append (mid.append m.reverse))) =
      ReducedWalk.ofWalk (a'.reverse.append (mid.append b')) := by
  have hmk : ∀ {u w z : W} (w₀ : H.Walk u z) (p₁ : H.Walk u w) (p₂ : H.Walk w z),
      (ReducedWalk.ofWalk w₀).walk = p₁.append p₂ → ReducedWalk.ofWalk w₀ =
        (ReducedWalk.ofWalk p₁).mul (ReducedWalk.ofWalk p₂) := fun w₀ _ _ h ↦ by
    rw [← ReducedWalk.ofWalk_walk (ReducedWalk.ofWalk w₀), h, ReducedWalk.ofWalk_append]
  rw [vertexTarget_def, hmk _ _ _ hA, hmk _ _ _ hB, ReducedWalk.inv_mul_rev,
    ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_reverse]
  simp only [ReducedWalk.mul_assoc]; rw [hm1 (ReducedWalk.ofWalk m), hm1 (ReducedWalk.ofWalk k),
    ← ReducedWalk.ofWalk_reverse, ← ReducedWalk.ofWalk_append, ← ReducedWalk.ofWalk_append]

private lemma exists_walk_same_parity_lt_two_card [Fintype W] :
    ∀ (L : ℕ) {a b : W} (p : H.Walk a b), p.length ≤ L → ∃ q : H.Walk a b,
      q.length < 2 * Fintype.card W ∧ q.length ≤ p.length ∧ (Even q.length ↔ Even p.length) := by
  intro L; induction L using Nat.strong_induction_on with | ind L ih =>
    intro a b p hpL; by_cases hlt : p.length < 2 * Fintype.card W
    · exact ⟨p, hlt, le_rfl, Iff.rfl⟩
    · push Not at hlt
      let f : Fin (p.length + 1) → W × Bool := fun i ↦ ((p.splitAt i.1).1, decide (Even i.1))
      have hcard : Fintype.card (W × Bool) < Fintype.card (Fin (p.length + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
      obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hij : i₁.1 < i₂.1 generalizing i₁ i₂
      · exact this i₂ i₁ hne.symm hfeq.symm (by have := Fin.val_ne_of_ne hne; omega)
      have hv : (p.splitAt i₁.1).1 = (p.splitAt i₂.1).1 := (Prod.mk.inj hfeq).1
      have hev : Even i₁.1 ↔ Even i₂.1 := decide_eq_decide.mp (Prod.mk.inj hfeq).2
      let p' : H.Walk a b :=
        (hv ▸ (p.splitAt i₁.1).2.1 : H.Walk a (p.splitAt i₂.1).1).append (p.splitAt i₂.1).2.2
      have hp'_len : p'.length = i₁.1 + (p.length - i₂.1) := by
        have hr : ∀ {x y : W} (h : x = y) (w : H.Walk a x), (h ▸ w : H.Walk a y).length =
            w.length := fun h _ ↦ by cases h; rfl
        dsimp only [p']; rw [LoopGraph.Walk.length_append, hr hv,
          LoopGraph.Walk.length_splitAt_fst, LoopGraph.Walk.length_splitAt_snd]; omega
      have hp'_ev : Even p'.length ↔ Even p.length := by
        rw [Nat.even_iff, Nat.even_iff] at hev ⊢; omega
      obtain ⟨q, hq_lt, hq_le, hq_ev⟩ := ih p'.length (by omega) p' le_rfl
      exact ⟨q, hq_lt, hq_le.trans (by omega), hq_ev.trans hp'_ev⟩

/-- **Case 3 `allEven` shortest-bridge candidate (`allEven_opt_candidate_of_shortest`)**: for any
even reduced walk `Q`, there exist `u, w, j, l` such that **any** shortest walk `Q''` in `H`
bridging the `j`-prefix of `α(walks u)` to the `l`-prefix of `β(walks w)` with matching parity
`Even (j + l + Q''.length)` yields an even `Q' = P₁ · Q'' · P₂` of no larger total
`vertexTarget` cost. This enables uniform polynomial-time optimization via BFS on `H × K_2`. -/
theorem allEven_opt_candidate_of_shortest [Fintype V] {α β : toLoopHom G H} {q : V}
    (walks : ∀ v : V, G.Walk q v) (Q : ReducedWalk H (α q) (β q)) (heven : Even Q.walk.length) :
    ∃ (u w : V) (j l : ℕ),
      j ≤ (ReducedWalk.ofWalk (mapWalk α (walks u))).walk.length ∧
      l ≤ (ReducedWalk.ofWalk (mapWalk β (walks w))).walk.length ∧
      let P₁ := ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).2.1
      let P₂ := (((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).2.1).reverse
      (∃ q₀ : H.Walk
          ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).1
          ((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).1,
        Even (j + l + q₀.length)) ∧
      ∀ Q'' : H.Walk
          ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).1
          ((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).1,
        Even (j + l + Q''.length) →
        (∀ w₀ : H.Walk
            ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).1
            ((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).1,
          Even (j + l + w₀.length) → Q''.length ≤ w₀.length) →
        let Q' := ReducedWalk.ofWalk (P₁.append (Q''.append P₂))
        Even Q'.walk.length ∧
        ∑ v : V, (vertexTarget α β (walks v) Q').walk.length ≤
          ∑ v : V, (vertexTarget α β (walks v) Q).walk.length := by
  classical
  let Av : ∀ v : V, ReducedWalk H (α q) (α v) := fun v ↦ ReducedWalk.ofWalk (mapWalk α (walks v))
  let Bv : ∀ v : V, ReducedWalk H (β q) (β v) := fun v ↦ ReducedWalk.ofWalk (mapWalk β (walks v))
  have hdeL : ∀ v : V, ∃ d : Σ x : W, H.Walk (α q) x × H.Walk x (α v) × H.Walk x (β q),
      (Av v).walk = d.2.1.append d.2.2.1 ∧ Q.walk = d.2.1.append d.2.2.2 ∧
      (d.2.2.1.reverse.append d.2.2.2).IsReduced := fun v ↦ by
    obtain ⟨x, k, a', q₁, hA_r, hQ, hr, _⟩ := (Av v).inv.exists_mul_decomp Q
    exact ⟨⟨x, k, a', q₁⟩, by simpa using congrArg LoopGraph.Walk.reverse hA_r, hQ, hr⟩
  have hdeR : ∀ v : V, ∃ d : Σ y : W, H.Walk (β q) y × H.Walk y (α q) × H.Walk y (β v),
      Q.walk = d.2.2.1.reverse.append d.2.1.reverse ∧ (Bv v).walk = d.2.1.append d.2.2.2 ∧
      (d.2.2.1.reverse.append d.2.2.2).IsReduced := fun v ↦ by
    obtain ⟨y, m, q₂, b', hQ, hB, hr, _⟩ := Q.exists_mul_decomp (Bv v)
    exact ⟨⟨y, m, q₂, b'⟩, hQ, hB, hr⟩
  choose dL hL_d using hdeL; choose dR hR_d using hdeR
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ (dL v).2.1.length) ⟨q, Finset.mem_univ q⟩
  obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ (dR v).2.1.length) ⟨q, Finset.mem_univ q⟩
  let l := (dR w).2.1.length
  have hku_Au : (dL u).2.1.length ≤ (Av u).walk.length := by
    have := congrArg LoopGraph.Walk.length (hL_d u).1
    rw [LoopGraph.Walk.length_append] at this; omega
  have hl_Bw : l ≤ (Bv w).walk.length := by
    have := congrArg LoopGraph.Walk.length (hR_d w).2.1
    rw [LoopGraph.Walk.length_append] at this; omega
  have hQ_rw : Q.walk.length = (dR w).2.2.1.reverse.length + l := by
    have := congrArg LoopGraph.Walk.length (hR_d w).1
    rwa [LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse (dR w).2.1] at this
  have hBw_sp : (Bv w).walk.splitAt l = ⟨(dR w).1, (dR w).2.1, (dR w).2.2.2⟩ := by
    dsimp only [l]; conv_lhs => rw [(hR_d w).2.1]; exact LoopGraph.Walk.splitAt_eq_of_append _ _
  have hcast : ∀ {a a' b b' y₁ y₂ : W} (s₁ : Σ z : W, H.Walk a z × H.Walk z a')
      (s₂ : Σ z : W, H.Walk b z × H.Walk z b') {p₁ : H.Walk a y₁} {r₁ : H.Walk y₁ a'}
      {m : H.Walk b y₂} {r₂ : H.Walk y₂ b'},
      s₁ = ⟨y₁, p₁, r₁⟩ → s₂ = ⟨y₂, m, r₂⟩ →
      (∀ q₀ : H.Walk y₁ y₂, ∃ q' : H.Walk s₁.1 s₂.1, q'.length = q₀.length) ∧
      ∀ Q'' : H.Walk s₁.1 s₂.1, ∃ Q''₀ : H.Walk y₁ y₂, Q''₀.length = Q''.length ∧
        s₁.2.1.append (Q''.append s₂.2.1.reverse) = p₁.append (Q''₀.append m.reverse) := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl
    exact ⟨fun q₀ ↦ ⟨q₀, rfl⟩, fun Q'' ↦ ⟨Q'', rfl, rfl⟩⟩
  by_cases hcov : Q.walk.length ≤ (dL u).2.1.length + l
  · let j := (dR w).2.2.1.reverse.length
    have hq2_len : j ≤ (dL u).2.1.length := by dsimp only [j]; omega
    obtain ⟨r_rem, hku_eq, _⟩ := LoopGraph.Walk.append_eq_append_iff_le hq2_len
      ((hR_d w).1.symm.trans (hL_d u).2.1)
    have hAu_sp : (Av u).walk.splitAt j =
        ⟨(dR w).1, (dR w).2.2.1.reverse, r_rem.append (dL u).2.2.1⟩ := by
      dsimp only [j]; rw [(hL_d u).1, hku_eq, LoopGraph.Walk.append_assoc]
      exact LoopGraph.Walk.splitAt_eq_of_append _ _
    obtain ⟨hcast_ex, hcast_back⟩ := hcast ((Av u).walk.splitAt j) ((Bv w).walk.splitAt l)
      hAu_sp hBw_sp
    obtain ⟨q₀, hq₀_len⟩ := hcast_ex .nil
    have hjl_ev : Even (j + l) := by dsimp only [j]; rwa [← hQ_rw]
    refine ⟨u, w, j, l, hq2_len.trans hku_Au, hl_Bw,
      ⟨q₀, by simpa [hq₀_len] using hjl_ev⟩, fun Q'' _ hmin ↦ ?_⟩
    obtain ⟨Q''₀, hQ''₀_len, hQ''_app⟩ := hcast_back Q''
    have hle0 : Q''₀.length = 0 := by
      have := hmin q₀ (by simpa [hq₀_len] using hjl_ev)
      rw [LoopGraph.Walk.length_nil] at hq₀_len; omega
    have hQ''₀_nil : Q''₀ = .nil := by
      cases Q''₀ with | nil => rfl | cons _ _ => simp at hle0
    dsimp only; rw [hQ''_app, hQ''₀_nil, LoopGraph.Walk.nil_append, ← (hR_d w).1,
      ReducedWalk.ofWalk_walk]
    exact ⟨heven, le_rfl⟩
  · push Not at hcov; let j := (dL u).2.1.length
    have hAu_sp : (Av u).walk.splitAt j = ⟨(dL u).1, (dL u).2.1, (dL u).2.2.1⟩ := by
      dsimp only [j]; conv_lhs => rw [(hL_d u).1]; exact LoopGraph.Walk.splitAt_eq_of_append _ _
    have hj_lt : (dL u).2.1.length < (dR w).2.2.1.reverse.length := by omega
    obtain ⟨Q_mid, hqw2_eq, hqu1_eq⟩ := LoopGraph.Walk.append_eq_append_iff_le
      (Nat.le_of_lt hj_lt) ((hL_d u).2.1.symm.trans (hR_d w).1)
    have hQmid_pos : 0 < Q_mid.length := by
      have := congrArg LoopGraph.Walk.length hqw2_eq
      rw [LoopGraph.Walk.length_append] at this; omega
    have hQ_de : Q.walk = (dL u).2.1.append (Q_mid.append (dR w).2.1.reverse) := by
      rw [(hL_d u).2.1, hqu1_eq]
    have hQmid_ev : Even (j + l + Q_mid.length) := by
      have hlen := congrArg LoopGraph.Walk.length hQ_de
      simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse] at hlen
      have heq : j + l + Q_mid.length = Q.walk.length := by dsimp only [j, l]; omega
      rwa [heq]
    obtain ⟨hcast_ex, hcast_back⟩ := hcast ((Av u).walk.splitAt j) ((Bv w).walk.splitAt l)
      hAu_sp hBw_sp
    obtain ⟨q₀, hq₀_len⟩ := hcast_ex Q_mid
    have hnnil : ∀ {a b : W} {p : H.Walk a b}, 0 < p.length → ¬p.Nil := fun {a b p} h ↦ by
      cases p with | nil => simp at h | cons _ _ => simp
    refine ⟨u, w, j, l, hku_Au, hl_Bw,
      ⟨q₀, by rwa [hq₀_len]⟩, fun Q'' hQ''_ev hmin ↦ ?_⟩
    obtain ⟨Q''₀, hQ''₀_len, hQ''_app⟩ := hcast_back Q''
    have hQ''₀_le : Q''₀.length ≤ Q_mid.length := by
      have := hmin q₀ (by rwa [hq₀_len]); omega
    dsimp only; rw [hQ''_app]; refine ⟨?_, Finset.sum_le_sum fun v _ ↦ ?_⟩
    · rw [ReducedWalk.walk_ofWalk, LoopGraph.Walk.even_length_reduce_iff]
      simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse]
      have heq : (dL u).2.1.length + (Q''₀.length + (dR w).2.1.length) = j + l + Q''.length := by
        dsimp only [j, l]; omega
      rwa [heq]
    · obtain ⟨p1_rem, hku_eq, hqv1_eq⟩ := LoopGraph.Walk.append_eq_append_iff_le
        (hu_max v (Finset.mem_univ v)) ((hL_d v).2.1.symm.trans hQ_de)
      have hQ_rev : (dR v).2.1.append (dR v).2.2.1 =
          (dR w).2.1.append (Q_mid.reverse.append (dL u).2.1.reverse) := by
        simpa only [LoopGraph.Walk.reverse_append, LoopGraph.Walk.reverse_reverse,
          LoopGraph.Walk.append_assoc] using
          congrArg LoopGraph.Walk.reverse ((hR_d v).1.symm.trans hQ_de)
      obtain ⟨r2, hmw_eq, hqv2_rev⟩ :=
        LoopGraph.Walk.append_eq_append_iff_le (hw_max v (Finset.mem_univ v)) hQ_rev
      have hmw_rev : (dR w).2.1.reverse = r2.reverse.append (dR v).2.1.reverse := by
        simpa [LoopGraph.Walk.reverse_append] using congrArg LoopGraph.Walk.reverse hmw_eq
      let mid_v := p1_rem.append (Q_mid.append r2.reverse)
      let mid_v' := p1_rem.append (Q''₀.append r2.reverse)
      have hmid_nnil : ¬mid_v.Nil := hnnil (by simp [mid_v, LoopGraph.Walk.length_append]; omega)
      have hqv1_mid : (dL v).2.2.2 = mid_v.append (dR v).2.1.reverse := by
        rw [hqv1_eq, hmw_rev]; simp [mid_v, LoopGraph.Walk.append_assoc]
      have hqv2_mid : (dR v).2.2.1.reverse = (dL v).2.1.append mid_v := by
        simpa [LoopGraph.Walk.reverse_append, LoopGraph.Walk.reverse_reverse, hku_eq,
          LoopGraph.Walk.append_assoc] using congrArg LoopGraph.Walk.reverse hqv2_rev
      have hQ_mid_v :
          Q = ReducedWalk.ofWalk ((dL v).2.1.append (mid_v.append (dR v).2.1.reverse)) := by
        rw [← hqv1_mid, ← (hL_d v).2.1, ReducedWalk.ofWalk_walk]
      have hQ'_mid_v : (dL u).2.1.append (Q''₀.append (dR w).2.1.reverse) =
          (dL v).2.1.append (mid_v'.append (dR v).2.1.reverse) := by
        rw [hku_eq, hmw_rev]; simp [mid_v', LoopGraph.Walk.append_assoc]
      have hmid_bv_red : (mid_v.append (dR v).2.2.2).IsReduced := by
        refine LoopGraph.Walk.isReduced_append_of_isReduced
          (hqv1_mid ▸ ((hL_d v).2.1 ▸ Q.isReduced).of_append_right).of_append_left
          (hR_d v).2.2.of_append_right fun _ hbv ↦ ?_
        have hpen := LoopGraph.Walk.penultimate_append_of_not_nil (dL v).2.1 hmid_nnil
        rw [← hqv2_mid] at hpen; rw [← hpen]
        exact ((LoopGraph.Walk.isReduced_append_iff _ _).mp (hR_d v).2.2).2.2
          (hnnil (by rw [hqv2_mid]; simp [mid_v, LoopGraph.Walk.length_append]; omega)) hbv
      have hfull_red : ((dL v).2.2.1.reverse.append (mid_v.append (dR v).2.2.2)).IsReduced := by
        refine LoopGraph.Walk.isReduced_append_of_isReduced (hL_d v).2.2.of_append_left
          hmid_bv_red fun hav _ ↦ ?_
        rw [LoopGraph.Walk.snd_append_of_not_nil hmid_nnil,
          ← LoopGraph.Walk.snd_append_of_not_nil hmid_nnil (dR v).2.1.reverse, ← hqv1_mid]
        exact ((LoopGraph.Walk.isReduced_append_iff _ _).mp (hL_d v).2.2).2.2 hav
          (hnnil (by rw [hqv1_mid]; simp [mid_v, LoopGraph.Walk.length_append]; omega))
      have hvt_Q := (congrArg (vertexTarget α β (walks v)) hQ_mid_v).trans
        (vertexTarget_cancel_mid (walks v) _ _ _ _ mid_v (hL_d v).1 (hR_d v).2.1)
      have hvt_Q' := (congrArg (fun x ↦ vertexTarget α β (walks v) (ReducedWalk.ofWalk x))
        hQ'_mid_v).trans
        (vertexTarget_cancel_mid (walks v) _ _ _ _ mid_v' (hL_d v).1 (hR_d v).2.1)
      rw [hvt_Q', hvt_Q, ReducedWalk.walk_ofWalk, ReducedWalk.walk_ofWalk,
        LoopGraph.Walk.reduce_eq_self_of_isReduced hfull_red]
      have hle_red := LoopGraph.Walk.length_reduce_le
        ((dL v).2.2.1.reverse.append (mid_v'.append (dR v).2.2.2))
      simp only [mid_v, mid_v', LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse]
        at hle_red ⊢; omega

/-- **Case 3 `allEven` candidate (`allEven_opt_candidate`)**: replaces even `Q` with a reduced
`P₁ · Q'' · P₂` (`|Q''| < 2 |W|`, `Even |Q'|`) of no larger total `vertexTarget` cost. -/
theorem allEven_opt_candidate [Fintype V] [Fintype W] {α β : toLoopHom G H} {q : V}
    (walks : ∀ v : V, G.Walk q v) (Q : ReducedWalk H (α q) (β q)) (heven : Even Q.walk.length) :
    ∃ (u w : V) (j l : ℕ),
      j ≤ (ReducedWalk.ofWalk (mapWalk α (walks u))).walk.length ∧
      l ≤ (ReducedWalk.ofWalk (mapWalk β (walks w))).walk.length ∧
      let P₁ := ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).2.1
      let P₂ := (((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).2.1).reverse
      ∃ Q'' : H.Walk
          ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).1
          ((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).1,
        Q''.length < 2 * Fintype.card W ∧
        let Q' := ReducedWalk.ofWalk (P₁.append (Q''.append P₂))
        Even Q'.walk.length ∧
        ∑ v : V, (vertexTarget α β (walks v) Q').walk.length ≤
          ∑ v : V, (vertexTarget α β (walks v) Q).walk.length := by
  classical
  obtain ⟨u, w, j, l, hj, hl, ⟨q₀, hq₀⟩, hall⟩ := allEven_opt_candidate_of_shortest walks Q heven
  have hex : ∃ n : ℕ, ∃ q : H.Walk
      ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).1
      ((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).1,
      Even (j + l + q.length) ∧ q.length = n := ⟨q₀.length, q₀, hq₀, rfl⟩
  obtain ⟨Q'', hQ''_ev, hQ''_eq⟩ := Nat.find_spec hex
  have hQ''_min : ∀ w₀ : H.Walk
      ((ReducedWalk.ofWalk (mapWalk α (walks u))).walk.splitAt j).1
      ((ReducedWalk.ofWalk (mapWalk β (walks w))).walk.splitAt l).1,
      Even (j + l + w₀.length) → Q''.length ≤ w₀.length := fun w₀ hw₀ ↦
    hQ''_eq ▸ Nat.find_min' hex ⟨w₀, hw₀, rfl⟩
  obtain ⟨q_short, hq_lt, _, hq_ev⟩ :=
    exists_walk_same_parity_lt_two_card Q''.length Q'' le_rfl
  have hq_jl : Even (j + l + q_short.length) := by
    rw [Nat.even_add] at hQ''_ev ⊢; exact hQ''_ev.trans hq_ev.symm
  exact ⟨u, w, j, l, hj, hl, Q'', (hQ''_min q_short hq_jl).trans_lt hq_lt,
    hall Q'' hQ''_ev hQ''_min⟩

end Papers.arxiv_1408_2812
end
