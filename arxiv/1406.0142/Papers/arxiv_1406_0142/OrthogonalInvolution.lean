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

public import Papers.arxiv_1406_0142.OrthogonalInit
public import Papers.arxiv_1406_0142.OrthogonalGraph
public import Papers.arxiv_1406_0142.OrthogonalPath
public import Papers.arxiv_1406_0142.OrthogonalSplit
public import Papers.arxiv_1406_0142.TopSets
public import Papers.arxiv_1406_0142.Basic

namespace Papers.arxiv_1406_0142

section GraphInvolution

public section

variable {n : ℕ}

theorem walkDir_map {G : QuadGraph n} (π : Equiv.Perm (Fin n)) (_hπ : π.symm = π) :
    ∀ (k : ℕ) (seen : Finset (Fin n)) (u : Fin n) (c : Bool),
      walkDir (G.map π) (seen.image π) (π u) c k = (walkDir G seen u c k).map π := by
  intro k
  induction k with
  | zero => intro seen u c; simp [walkDir]
  | succ k ih =>
    intro seen u c
    rw [walkDir.eq_2, walkDir.eq_2]
    have hcol : (G.map π).edgeColor c (π u) = Option.map π (G.edgeColor c u) := by
      rw [QuadGraph.map_edgeColor, Equiv.symm_apply_apply]
    rw [hcol]
    cases h : G.edgeColor c u with
    | none => simp
    | some v =>
      simp only [Option.map_some]
      have hmem : π v ∈ seen.image π ↔ v ∈ seen := by
        simp only [Finset.mem_image, π.apply_eq_iff_eq]
        exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hw, fun h ↦ ⟨v, h, rfl⟩⟩
      by_cases hv : v ∈ seen
      · simp only [hv, hmem.mpr hv, ↓reduceIte, List.map_cons, List.map_nil]
      · simp only [hv, hmem.not.mpr hv, ↓reduceIte, List.map_cons]
        congr 1
        rw [← Finset.image_insert]
        exact ih (insert u seen) v (!c)

theorem findOddInterval_exists_inDeg (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    ∃ u, (G.map (revPerm (findOddInterval G hex).1
      (findOddInterval_spec G hex).1.1)).inDeg u = 1 := by
  have hspec := findOddInterval_spec G hex
  obtain ⟨u, hu⟩ := hex
  exact ⟨u, (inDeg_map hspec.1 hspec.2.1 (endLt_of_endLtStrong hspec.2.2.1) u).trans hu⟩

theorem findOddInterval_involution (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    let π := revPerm (findOddInterval G hex).1 (findOddInterval_spec G hex).1.1
    let G' := G.map π
    (findOddInterval G' (findOddInterval_exists_inDeg G hex)).1 = (findOddInterval G hex).1 ∨
      (findOddInterval G' (findOddInterval_exists_inDeg G hex)).1 =
        (findOddInterval G hex).1.reverse := by
  intro π G'
  let hex' := findOddInterval_exists_inDeg G hex
  set vs := (findOddInterval G hex).1
  set c := (findOddInterval G hex).2
  have hspec := findOddInterval_spec G hex
  set vs' := (findOddInterval G' hex').1
  have hπ : π.symm = π := rfl
  have hend : EndLt G vs c := endLt_of_endLtStrong hspec.2.2.1
  have hin : ∀ v, G'.inDeg v = G.inDeg v := inDeg_map hspec.1 hspec.2.1 hend
  have hM_eq : compMax G' hex' = compMax G hex :=
    compMax_map G hspec.1 hspec.2.1 hend hex hex'
  let M := compMax G hex
  by_cases hM_vs : M ∈ vs
  · have hinit := initInterval_spec G hex
    set W := (initInterval G hex).1
    set c₀ := (initInterval G hex).2
    have hM_W : M ∈ W := by
      obtain ⟨pfx, sfx, hW⟩ := hspec.2.2.2
      change W = pfx ++ vs ++ sfx at hW
      rw [hW]; simp [hM_vs]
    have hcycle_false : (G.edgeColor (if ((walkDir G ∅ M true n).length - 1) % 2 = 0
        then true else false)
        ((walkDir G ∅ M true n)[(walkDir G ∅ M true n).length - 1]'(
          Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G))) Nat.one_pos))).isSome =
        false := by
      by_contra htrue
      have ht : (G.edgeColor (if ((walkDir G ∅ M true n).length - 1) % 2 = 0
          then true else false)
          ((walkDir G ∅ M true n)[(walkDir G ∅ M true n).length - 1]'(
            Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
              Nat.one_pos))).isSome = true := by
        cases hc : (G.edgeColor _ _).isSome
        · exact absurd hc htrue
        · rfl
      have hW_tail : W = (walkDir G ∅ M true n).tail := by
        dsimp only [W, initInterval]
        dsimp only [M] at ht
        simp only [ht, ↓reduceIte]; rfl
      rw [hW_tail] at hM_W
      have hf_nd := walkDir_nodup (G := G) n ∅ M true (by simp)
      have hf_head := walkDir_head (G := G) (seen := ∅) (u := M) (c := true) (k := n)
      obtain ⟨hd, t, hft⟩ := List.exists_cons_of_ne_nil (walkDir_nonempty (G := G))
      rw [hft] at hf_nd hf_head hM_W
      simp only [List.head?_cons, Option.some.injEq] at hf_head
      subst hf_head
      exact (List.nodup_cons.mp hf_nd).1 hM_W
    have hW_reach : ∀ i, (hi : i < W.length) → quadReach G M W[i] := by
      intro i hi
      have hreach_0 : ∀ j, (hj : j < W.length) → quadReach G W[0] W[j] := by
        intro j hj
        induction j with
        | zero => exact Relation.ReflTransGen.refl
        | succ j ih =>
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          have he := hinit.2.2.1 j hj
          cases hc : (if j % 2 = 0 then (initInterval G hex).2 else !(initInterval G hex).2)
          · change G.edgeColor (if j % 2 = 0 then (initInterval G hex).2
              else !(initInterval G hex).2) W[j] = some W[j + 1] at he
            rw [hc] at he
            change G.m₂ W[j] = some W[j + 1] at he
            exact quadAdj_iff.mpr (Or.inr he)
          · change G.edgeColor (if j % 2 = 0 then (initInterval G hex).2
              else !(initInterval G hex).2) W[j] = some W[j + 1] at he
            rw [hc] at he
            change G.m₁ W[j] = some W[j + 1] at he
            exact quadAdj_iff.mpr (Or.inl he)
      obtain ⟨k, hk, hkM⟩ := List.mem_iff_getElem.mp hM_W
      exact (hkM ▸ quadReach_symm (hreach_0 k hk)).trans (hreach_0 i hi)
    have hW_max : ∀ v ∈ W, v ≤ M := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨u, hu_reach, hu1⟩ := compMax_mem G hex
      exact le_compMax G hex ((quadReach_symm (hW_reach i hi)).trans hu_reach) hu1
    have heven_W : Even W.length := by
      by_contra hodd_W
      have hW_ge2 : 2 ≤ W.length := hinit.1
      have hne_W : W.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]
        exact List.ne_nil_of_length_pos (by omega)
      have hmax_W : W.toFinset.max' hne_W = M := by
        refine le_antisymm (Finset.max'_le _ hne_W _ fun x hx ↦
          hW_max x (List.mem_toFinset.mp hx)) (Finset.le_max' _ _ (List.mem_toFinset.mpr hM_W))
      have hcond_W : ¬(W.length ≤ 1 ∨ Even W.length) := by
        rintro (h1 | h2)
        · omega
        · exact hodd_W h2
      have hvs_eq : vs = (splitInterval G W c₀).1 := rfl
      have hk_lt : W.idxOf M < W.length := List.idxOf_lt_length_iff.mpr hM_W
      have hM_not : M ∉ (splitInterval G W c₀).1 := by
        rw [splitInterval.eq_1]
        simp only [show ¬(W.length ≤ 1 ∨ Even W.length) from hcond_W, ↓reduceDIte]
        have hk_lt' : W.idxOf (W.toFinset.max' (by
          rw [List.toFinset_nonempty_iff]
          intro hnil; simp [hnil] at hcond_W)) < W.length := by
          rw [hmax_W]; exact hk_lt
        have hget' : W[W.idxOf (W.toFinset.max' (by
          rw [List.toFinset_nonempty_iff]
          intro hnil; simp [hnil] at hcond_W))]'hk_lt' = M := by
          rw [List.getElem_idxOf hk_lt', hmax_W]
        split_ifs with hk0 hklast hkeven hc1 <;> intro hm
        all_goals
          first
          | (dsimp only at hm
             obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
             simp only [List.length_drop, List.length_take, List.getElem_drop,
               List.getElem_take] at hj hjeq
             have := hinit.2.1.getElem_inj_iff.mp (hjeq.trans hget'.symm)
             omega)
          | (have hsub := splitInterval_subset G _ _ _ rfl M hm
             obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hsub
             simp only [List.length_drop, List.length_take, List.getElem_drop,
               List.getElem_take] at hj hjeq
             have := hinit.2.1.getElem_inj_iff.mp (hjeq.trans hget'.symm)
             omega)
      exact hM_not (hvs_eq ▸ hM_vs)
    have hvs_eq_W : vs = W ∧ c = c₀ := by
      have h : findOddInterval G hex = (W, c₀) := by
        change splitInterval G W c₀ = (W, c₀)
        rw [splitInterval.eq_1]
        simp only [show W.length ≤ 1 ∨ Even W.length from Or.inr heven_W, ↓reduceDIte]
      exact Prod.mk.inj h
    have hvs_W : vs = W := hvs_eq_W.1
    have hc_W : c = c₀ := hvs_eq_W.2
    have hW_ge2 : 2 ≤ W.length := hinit.1
    have hnone := initInterval_noncycle_end_none G hex hcycle_false (by change 0 < W.length; omega)
    have hmod_W : (W.length - 1) % 2 = 1 := by
      obtain ⟨m, hm⟩ := heven_W
      have : W.length = m + m := hm
      have : 2 ≤ W.length := hW_ge2
      omega
    have hnone_0 : G.edgeColor (!c₀) (W[0]'(by omega)) = none := hnone.1
    have hnone_last : G.edgeColor (!c₀) (W[W.length - 1]'(by omega)) = none := by
      have h2 := hnone.2
      change G.edgeColor (if (W.length - 1) % 2 = 0 then c₀ else !c₀)
        (W[W.length - 1]'(by omega)) = none at h2
      simp only [hmod_W, one_ne_zero, ↓reduceIte] at h2
      exact h2
    have hpath_W : IsAltPath G W c₀ := ⟨hinit.2.1, hinit.1, hinit.2.2.1⟩
    have hπ_eq : π = revPerm W hpath_W.1 := by
      dsimp only [π]; congr 1
    have hpath' : IsAltPath G' W c₀ := by
      dsimp only [G']; rw [hπ_eq]
      exact isAltPath_map hpath_W heven_W
    have hnone'_0 : G'.edgeColor (!c₀) (W[0]'(by omega)) = none := by
      have h0 : W[0]'(by omega) = π (W[W.length - 1]'(by omega)) := by
        rw [hπ_eq, revPerm_apply_getElem hpath_W.1 (by omega)]
        congr 1; omega
      rw [h0, QuadGraph.map_edgeColor]
      change Option.map π (G.edgeColor (!c₀) (π.symm (π (W[W.length - 1]'(by omega))))) = none
      rw [Equiv.symm_apply_apply, hnone_last]; rfl
    have hnone'_last : G'.edgeColor (!c₀) (W[W.length - 1]'(by omega)) = none := by
      have hlast : W[W.length - 1]'(by omega) = π (W[0]'(by omega)) := by
        rw [hπ_eq, revPerm_apply_getElem hpath_W.1 (by omega)]
        congr 1
      rw [hlast, QuadGraph.map_edgeColor]
      change Option.map π (G.edgeColor (!c₀) (π.symm (π (W[0]'(by omega))))) = none
      rw [Equiv.symm_apply_apply, hnone_0]; rfl
    have hW_len_le : W.length ≤ n := by
      have h : W.length ≤ Fintype.card (Fin n) := hinit.2.1.length_le_card
      rwa [Fintype.card_fin] at h
    obtain ⟨k, hk_lt, hkM⟩ := List.mem_iff_getElem.mp hM_W
    have hfwd : ∀ (c_f : Bool), (if k % 2 = 0 then c₀ else !c₀) = c_f →
        walkDir G' ∅ M c_f n = W.drop k := by
      intro c_f hcf
      have hne_d : W.drop k ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      have h0_d : (W.drop k)[0]'(List.length_pos_of_ne_nil hne_d) = M := by
        simpa [List.getElem_drop] using hkM
      rw [← h0_d]
      apply walkDir_eq_of_path n ∅ (W.drop k) c_f hne_d (hinit.2.1.sublist (List.drop_sublist k W))
        (by simp [List.length_drop]; omega)
      · intro i hi
        simp only [List.length_drop] at hi
        refine ⟨by simp, ?_⟩
        simp only [List.getElem_drop]
        have he := hpath'.2.2 (k + i) (by omega)
        have hcol : (if i % 2 = 0 then c_f else !c_f) =
            (if (k + i) % 2 = 0 then c₀ else !c₀) := by
          rw [← hcf]
          rcases Nat.mod_two_eq_zero_or_one k with hmk | hmk <;>
          rcases Nat.mod_two_eq_zero_or_one i with hmi | hmi <;>
          simp [hmk, hmi, Nat.add_mod]
        rw [hcol]
        exact he
      · dsimp only; intro v hv
        exfalso
        have hlen_d : (W.drop k).length = W.length - k := List.length_drop
        simp only [hlen_d] at hv
        have hidx_d : (W.drop k)[W.length - k - 1]'(by rw [hlen_d]; omega) =
            W[k + (W.length - k - 1)]'(by omega) := List.getElem_drop
        rw [hidx_d] at hv
        have hcol : (if (W.length - k - 1) % 2 = 0 then c_f else !c_f) = !c₀ := by
          rw [← hcf]
          rcases Nat.mod_two_eq_zero_or_one k with hmk | hmk <;>
          have hmW : W.length % 2 = 0 := Nat.even_iff.mp heven_W
          · have : (W.length - k - 1) % 2 = 1 := by omega
            simp [hmk, this]
          · have : (W.length - k - 1) % 2 = 0 := by omega
            simp [hmk, this]
        rw [hcol] at hv
        have hv'' : G'.edgeColor (!c₀) (W[W.length - 1]'(by omega)) = some v := by
          have : W[k + (W.length - k - 1)]'(by omega) = W[W.length - 1]'(by omega) := by
            congr 1; omega
          rwa [← this]
        rw [hnone'_last] at hv''; cases hv''
    have hbwd : ∀ (c_b : Bool), (if k % 2 = 0 then !c₀ else c₀) = c_b →
        walkDir G' ∅ M c_b n = (W.take (k + 1)).reverse := by
      intro c_b hcb
      have hW2 : 2 ≤ W.length := hinit.1
      have hne_t : (W.take (k + 1)).reverse ≠ [] := by
        rw [ne_eq, List.reverse_eq_nil_iff, List.take_eq_nil_iff]
        rintro (h | h)
        · omega
        · rw [h] at hW2; simp at hW2
      have h0_t : (W.take (k + 1)).reverse[0]'(List.length_pos_of_ne_nil hne_t) = M := by
        simp only [List.getElem_reverse, List.length_take,
          min_eq_left (by omega : k + 1 ≤ W.length),
          Nat.sub_zero, Nat.add_sub_cancel, List.getElem_take]
        exact hkM
      rw [← h0_t]
      apply walkDir_eq_of_path n ∅ (W.take (k + 1)).reverse c_b hne_t
        (List.nodup_reverse.mpr (hinit.2.1.sublist (List.take_sublist (k + 1) W)))
        (by simp [List.length_take]; omega)
      · intro i hi
        simp only [List.length_reverse, List.length_take,
          min_eq_left (by omega : k + 1 ≤ W.length)] at hi
        refine ⟨by simp, ?_⟩
        simp only [List.getElem_reverse, List.length_take,
          min_eq_left (by omega : k + 1 ≤ W.length), List.getElem_take]
        have he := G'.sym _ (hpath'.2.2 (k - 1 - i) (by omega))
        have hidx1 : k + 1 - 1 - i = k - i := by omega
        have hidx2 : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
        have hidx3 : k - 1 - i + 1 = k - i := by omega
        have he' : G'.edgeColor (if (k - 1 - i) % 2 = 0 then c₀ else !c₀)
            (W[k - i]'(by omega)) = some (W[k - 1 - i]'(by omega)) := by
          convert he using 2
          congr 1; omega
        simp only [hidx1, hidx2]
        have hcol : (if i % 2 = 0 then c_b else !c_b) =
            (if (k - 1 - i) % 2 = 0 then c₀ else !c₀) := by
          rw [← hcb]
          rcases Nat.mod_two_eq_zero_or_one k with hmk | hmk <;>
          rcases Nat.mod_two_eq_zero_or_one i with hmi | hmi
          · have : (k - 1 - i) % 2 = 1 := by omega
            simp [hmk, hmi, this]
          · have : (k - 1 - i) % 2 = 0 := by omega
            simp [hmk, hmi, this]
          · have : (k - 1 - i) % 2 = 0 := by omega
            simp [hmk, hmi, this]
          · have : (k - 1 - i) % 2 = 1 := by omega
            simp [hmk, hmi, this]
        rw [hcol]; exact he'
      · dsimp only; intro v hv
        exfalso
        have hlen_r : (W.take (k + 1)).reverse.length = k + 1 := by
          rw [List.length_reverse, List.length_take, min_eq_left (by omega : k + 1 ≤ W.length)]
        simp only [hlen_r] at hv
        have hidx_r : ((W.take (k + 1)).reverse)[k + 1 - 1]'(by rw [hlen_r]; omega) =
            W[k + 1 - 1 - (k + 1 - 1)]'(by omega) := by
          rw [List.getElem_reverse, List.getElem_take]
          simp only [List.length_take, min_eq_left (by omega : k + 1 ≤ W.length)]
        rw [hidx_r] at hv
        have hcol : (if (k + 1 - 1) % 2 = 0 then c_b else !c_b) = !c₀ := by
          rw [← hcb]
          rcases Nat.mod_two_eq_zero_or_one k with hmk | hmk
          · simp [hmk]
          · simp [hmk]
        rw [hcol] at hv
        have hv'' : G'.edgeColor (!c₀) (W[0]'(by omega)) = some v := by
          have : W[k + 1 - 1 - (k + 1 - 1)]'(by omega) = W[0]'(by omega) := by congr 1; omega
          rwa [← this]
        rw [hnone'_0] at hv''; cases hv''
    by_cases hck : (if k % 2 = 0 then c₀ else !c₀) = true
    · have hf' := hfwd true hck
      have hb' := hbwd false (by
        by_cases hk0 : k % 2 = 0
        · simp only [hk0, ↓reduceIte] at hck ⊢; rw [hck]; rfl
        · simp only [hk0, ↓reduceIte] at hck ⊢; simpa using congrArg Bool.not hck)
      have hcy' : (G'.edgeColor (if ((walkDir G' ∅ M true n).length - 1) % 2 = 0
          then true else false)
          ((walkDir G' ∅ M true n)[(walkDir G' ∅ M true n).length - 1]'
            (Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G')))
              Nat.one_pos))).isSome = false := by
        have hlast : (walkDir G' ∅ M true n)[(walkDir G' ∅ M true n).length - 1]'
            (Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G')))
              Nat.one_pos) = W[W.length - 1]'(by omega) := by
          simp only [hf', List.length_drop, List.getElem_drop]
          congr 1; omega
        have hcol :
            (if ((walkDir G' ∅ M true n).length - 1) % 2 = 0 then true else false) = !c₀ := by
          rw [hf', List.length_drop]
          have hmW : W.length % 2 = 0 := Nat.even_iff.mp heven_W
          by_cases hk0 : k % 2 = 0
          · have hpar : (W.length - k - 1) % 2 = 1 := by omega
            simp only [hk0, ↓reduceIte] at hck
            simp only [hpar, one_ne_zero, ↓reduceIte, hck, Bool.not_true]
          · have hpar : (W.length - k - 1) % 2 = 0 := by omega
            simp only [hk0, ↓reduceIte] at hck
            simp only [hpar, ↓reduceIte]
            exact hck.symm
        rw [hlast, hcol, hnone'_last]; rfl
      have hinit' : (initInterval G' hex').1 = W := by
        dsimp only [initInterval]
        simp only [hM_eq]
        dsimp only [M] at hcy' hf' hb'
        rw [hcy']
        simp only [Bool.false_eq_true, ↓reduceIte, hf', hb']
        have htl : ((W.take (k + 1)).reverse).tail.reverse = W.take k := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
            List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons,
            List.reverse_reverse]
        rw [htl, List.take_append_drop]
      have hsplit' : vs' = W := by
        dsimp only [vs', findOddInterval]
        rw [hinit', splitInterval.eq_1]
        simp only [show W.length ≤ 1 ∨ Even W.length from Or.inr heven_W, ↓reduceDIte]
      exact Or.inl (hsplit'.trans hvs_W.symm)
    · have hck_f : (if k % 2 = 0 then c₀ else !c₀) = false := by
        cases h : (if k % 2 = 0 then c₀ else !c₀) <;> simp_all
      have hf' := hbwd true (by
        by_cases hk0 : k % 2 = 0
        · simp only [hk0, ↓reduceIte] at hck_f ⊢; rw [hck_f]; rfl
        · simp only [hk0, ↓reduceIte] at hck_f ⊢; simpa using congrArg Bool.not hck_f)
      have hb' := hfwd false hck_f
      have hcy' : (G'.edgeColor (if ((walkDir G' ∅ M true n).length - 1) % 2 = 0
          then true else false)
          ((walkDir G' ∅ M true n)[(walkDir G' ∅ M true n).length - 1]'
            (Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G')))
              Nat.one_pos))).isSome = false := by
        have hlast : (walkDir G' ∅ M true n)[(walkDir G' ∅ M true n).length - 1]'
            (Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G')))
              Nat.one_pos) = W[0]'(by omega) := by
          simp only [hf', List.length_reverse, List.length_take,
            min_eq_left (by omega : k + 1 ≤ W.length), List.getElem_reverse, List.getElem_take]
          congr 1; omega
        have hcol :
            (if ((walkDir G' ∅ M true n).length - 1) % 2 = 0 then true else false) = !c₀ := by
          rw [hf', List.length_reverse, List.length_take,
            min_eq_left (by omega : k + 1 ≤ W.length), Nat.add_sub_cancel]
          by_cases hk0 : k % 2 = 0
          · simp only [hk0, ↓reduceIte] at hck_f ⊢; rw [hck_f]; rfl
          · simp only [hk0, ↓reduceIte] at hck_f ⊢; exact hck_f.symm
        rw [hlast, hcol, hnone'_0]; rfl
      have hinit' : (initInterval G' hex').1 = W.reverse := by
        dsimp only [initInterval]
        simp only [hM_eq]
        dsimp only [M] at hcy' hf' hb'
        rw [hcy']
        simp only [Bool.false_eq_true, ↓reduceIte, hf', hb']
        have htl : (W.drop k).tail.reverse = (W.drop (k + 1)).reverse := by
          rw [← List.drop_one, List.drop_drop]
        rw [htl, ← List.reverse_append, List.take_append_drop]
      have hsplit' : vs' = W.reverse := by
        dsimp only [vs', findOddInterval]
        rw [hinit', splitInterval.eq_1]
        have heven_rev : Even W.reverse.length := by simpa using heven_W
        simp only [show W.reverse.length ≤ 1 ∨ Even W.reverse.length from Or.inr heven_rev,
          ↓reduceDIte]
      exact Or.inr (hsplit'.trans (congrArg List.reverse hvs_W.symm))
  · have hπM : π M = M := revPerm_apply_notMem hspec.1.1 hM_vs
    have hf_map : walkDir G' ∅ M true n = (walkDir G ∅ M true n).map π := by
      have h := walkDir_map (G := G) π hπ n ∅ M true
      simpa [hπM] using h
    have hb_map : walkDir G' ∅ M false n = (walkDir G ∅ M false n).map π := by
      have h := walkDir_map (G := G) π hπ n ∅ M false
      simpa [hπM] using h
    have hinit_eq : initInterval G' hex' =
        ((initInterval G hex).1.map π, (initInterval G hex).2) := by
      dsimp only [initInterval]
      simp only [hM_eq]
      have hcol_eq : (G'.edgeColor (if ((walkDir G' ∅ M true n).length - 1) % 2 = 0
            then true else false)
            ((walkDir G' ∅ M true n)[(walkDir G' ∅ M true n).length - 1]'
              (Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G')))
                Nat.one_pos))).isSome =
          (G.edgeColor (if ((walkDir G ∅ M true n).length - 1) % 2 = 0 then true else false)
            ((walkDir G ∅ M true n)[(walkDir G ∅ M true n).length - 1]'
              (Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
                Nat.one_pos))).isSome := by
        simp only [hf_map, List.length_map, List.getElem_map]
        rw [QuadGraph.map_edgeColor, hπ]
        have hππ : ∀ x, π (π x) = x := fun x ↦ by
          conv_lhs => rw [← hπ]
          exact Equiv.symm_apply_apply π x
        rw [hππ, Option.isSome_map]
      dsimp only [M] at hcol_eq
      rw [hcol_eq]
      dsimp only [M] at hf_map hb_map
      simp only [hf_map, hb_map, List.length_map, List.length_tail]
      split_ifs <;> simp [List.map_tail, List.map_reverse]
    obtain ⟨pfx, sfx, hW⟩ := hspec.2.2.2
    have hW_nd : (initInterval G hex).1.Nodup := (initInterval_spec G hex).2.1
    have hmap_W : (initInterval G hex).1.map π = pfx ++ vs.reverse ++ sfx := by
      rw [hW, List.map_append, List.map_append]
      rw [hW] at hW_nd
      have hp_nd := List.nodup_append.mp hW_nd
      have hp_disj := List.disjoint_of_nodup_append hp_nd.1
      have hs_disj := List.disjoint_of_nodup_append hW_nd
      have hp_fix : pfx.map π = pfx :=
        (List.map_congr_left fun x hx ↦
          revPerm_apply_notMem hspec.1.1 (fun h ↦ hp_disj hx h)).trans (List.map_id' pfx)
      have hs_fix : sfx.map π = sfx :=
        (List.map_congr_left fun x hx ↦
          revPerm_apply_notMem hspec.1.1 (fun h ↦ hs_disj (List.mem_append_right _ h) hx)).trans
          (List.map_id' sfx)
      have hvs_rev : vs.map π = vs.reverse := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        simp only [List.getElem_map, List.getElem_reverse]
        exact revPerm_apply_getElem hspec.1.1 (by simp only [List.length_map] at hi; exact hi)
      have hvs_rev' : List.map π (splitInterval G (initInterval G hex).1 (initInterval G hex).2).1 =
          vs.reverse := hvs_rev
      rw [hp_fix, hvs_rev', hs_fix]
    have hsplit_eq : findOddInterval G' hex' = (vs.reverse, c) := by
      dsimp only [findOddInterval]
      rw [hinit_eq, hmap_W]
      rw [splitInterval_congr_inDeg hin _ _ _ rfl]
      exact splitInterval_replace_vs G (initInterval G hex).1.length (initInterval G hex).1
        pfx vs sfx (initInterval G hex).2 c rfl hW hW_nd hspec.1.2.1 hspec.2.1 rfl
    right
    exact congrArg Prod.fst hsplit_eq

private lemma odd_sum_symm_iff (m : ℕ) (hm : 1 ≤ m) (P : ℕ → Prop) [DecidablePred P] :
    Odd (∑ i ∈ Finset.range (2 * m - 1),
      if (P i ↔ P (2 * m - 2 - i)) then (1 : ℕ) else 0) := by
  let f : ℕ → ℕ := fun i ↦ if (P i ↔ P (2 * m - 2 - i)) then 1 else 0
  have hsplit1 : Finset.range (2 * m - 1) =
      Finset.range (m - 1) ∪ insert (m - 1) (Finset.Ico m (2 * m - 1)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range (m - 1)) (insert (m - 1) (Finset.Ico m (2 * m - 1))) := by
    rw [Finset.disjoint_left]
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : m - 1 ∉ Finset.Ico m (2 * m - 1) := by
    simp only [Finset.mem_Ico]; omega
  change Odd (∑ i ∈ Finset.range (2 * m - 1), f i)
  rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_insert hnot]
  have hmid : f (m - 1) = 1 := by
    have : 2 * m - 2 - (m - 1) = m - 1 := by omega
    simp [f, this]
  have hsymm : ∑ i ∈ Finset.Ico m (2 * m - 1), f i = ∑ i ∈ Finset.range (m - 1), f i := by
    refine Finset.sum_bij (fun i _ ↦ 2 * m - 2 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨2 * m - 2 - j, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have h1 : 2 * m - 2 - (2 * m - 2 - i) = i := by omega
      simp [f, h1, iff_comm]
  rw [hmid, hsymm]
  exact ⟨∑ i ∈ Finset.range (m - 1), f i, by omega⟩

private lemma mkQuadGraph_m₁_cases {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂)
    {A₁ : Fin d₁ → Fin n} (hA₁ : A₁ ∈ lowerSeqs B₁)
    {A₂ : Fin d₂ → Fin n} (hA₂ : A₂ ∈ lowerSeqs B₂)
    {u v : Fin n} (h : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₁ u = some v) :
    (∃ r, A₁ r = u ∧ B₁ r = v) ∨ (∃ r, B₁ r = u ∧ A₁ r = v) := by
  classical
  by_cases h1 : ∃ r, A₁ r = u
  · obtain ⟨r, rfl⟩ := h1
    have hm : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₁ (A₁ r) = some (B₁ r) := by
      dsimp only [mkTopQuadGraph]; exact mkQuadGraph_m₁_A r
    rw [hm] at h
    exact Or.inl ⟨r, rfl, Option.some.inj h⟩
  · by_cases h2 : ∃ r, B₁ r = u
    · obtain ⟨r, rfl⟩ := h2
      have hm : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₁ (B₁ r) = some (A₁ r) := by
        dsimp only [mkTopQuadGraph]; exact mkQuadGraph_m₁_B r
      rw [hm] at h
      exact Or.inr ⟨r, rfl, Option.some.inj h⟩
    · have hm : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₁ u = none := by
        dsimp only [mkTopQuadGraph]
        exact mkQuadGraph_m₁_none (fun r hr ↦ h1 ⟨r, hr⟩) (fun r hr ↦ h2 ⟨r, hr⟩)
      rw [hm] at h
      cases h

private lemma mkQuadGraph_m₂_cases {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂)
    {A₁ : Fin d₁ → Fin n} (hA₁ : A₁ ∈ lowerSeqs B₁)
    {A₂ : Fin d₂ → Fin n} (hA₂ : A₂ ∈ lowerSeqs B₂)
    {u v : Fin n} (h : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₂ u = some v) :
    (∃ s, A₂ s = u ∧ B₂ s = v) ∨ (∃ s, B₂ s = u ∧ A₂ s = v) := by
  classical
  by_cases h1 : ∃ s, A₂ s = u
  · obtain ⟨s, rfl⟩ := h1
    have hm : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₂ (A₂ s) = some (B₂ s) := by
      dsimp only [mkTopQuadGraph]; exact mkQuadGraph_m₂_A s
    rw [hm] at h
    exact Or.inl ⟨s, rfl, Option.some.inj h⟩
  · by_cases h2 : ∃ s, B₂ s = u
    · obtain ⟨s, rfl⟩ := h2
      have hm : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₂ (B₂ s) = some (A₂ s) := by
        dsimp only [mkTopQuadGraph]; exact mkQuadGraph_m₂_B s
      rw [hm] at h
      exact Or.inr ⟨s, rfl, Option.some.inj h⟩
    · have hm : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).m₂ u = none := by
        dsimp only [mkTopQuadGraph]
        exact mkQuadGraph_m₂_none (fun s hs ↦ h1 ⟨s, hs⟩) (fun s hs ↦ h2 ⟨s, hs⟩)
      rw [hm] at h
      cases h

private lemma card_flip_eq_sum {G : QuadGraph n} {d : ℕ} {A B : Fin d → Fin n}
    (hlt : ∀ r, A r < B r) {vs : List (Fin n)} {c₀ targetColor : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀)
    {m : ℕ} (hm_pos : 1 ≤ m) (hlen : vs.length = 2 * m)
    (hA_edge : ∀ r, G.edgeColor targetColor (A r) = some (B r))
    (hB_edge : ∀ r, G.edgeColor targetColor (B r) = some (A r))
    (hed_iff : ∀ i (hi : i < 2 * m - 1),
      (if i % 2 = 0 then c₀ else !c₀) = targetColor →
      ∃! r : Fin d,
        (A r = vs[i]'(by omega) ∧ B r = vs[i + 1]'(by omega)) ∨
        (B r = vs[i]'(by omega) ∧ A r = vs[i + 1]'(by omega))) :
    let π := revPerm vs hpath.1
    let P : ℕ → Prop := fun i ↦ if hi : i + 1 < vs.length then vs[i] < vs[i + 1] else False
    (Finset.univ.filter fun r ↦ π (B r) < π (A r)).card =
      ∑ i ∈ (Finset.range (2 * m - 1)).filter
        (fun i ↦ (if i % 2 = 0 then c₀ else !c₀) = targetColor),
        if (P i ↔ P (2 * m - 2 - i)) then 1 else 0 := by
  classical
  intro π P
  have hbi : ∀ r ∈ (Finset.univ.filter fun r ↦ π (B r) < π (A r)),
      ∃! i, i ∈ (Finset.range (2 * m - 1)).filter
          (fun i ↦ (if i % 2 = 0 then c₀ else !c₀) = targetColor) ∧
        if hi : i < 2 * m - 1 then
          (A r = vs[i]'(by omega) ∧ B r = vs[i + 1]'(by omega)) ∨
          (B r = vs[i]'(by omega) ∧ A r = vs[i + 1]'(by omega))
        else False := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hlt_r := hr.2
    have hBvs : B r ∈ vs := by
      by_contra hnot
      have hπB : π (B r) = B r := revPerm_apply_notMem hpath.1 hnot
      have hπA : π (A r) < B r := by
        by_cases hAvs : A r ∈ vs
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hAvs
          have hcol' : G.edgeColor targetColor vs[j] = some (B r) := hj_eq ▸ hA_edge r
          rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hj hcol' with
            hBm | ⟨_, hj_end, _, h0, h1⟩
          · exact absurd hBm hnot
          · have hπA : π (A r) = π (vs[j]'hj) := congrArg π hj_eq.symm
            rw [hπA, revPerm_apply_getElem hpath.1 hj]
            rcases hj_end with rfl | rfl
            · simpa [hlen] using h1
            · simpa using h0
        · rw [revPerm_apply_notMem hpath.1 hAvs]; exact hlt r
      rw [hπB] at hlt_r; omega
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hBvs
    have hcol : G.edgeColor targetColor vs[j] = some (A r) := hj_eq ▸ hB_edge r
    rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hj hcol with
      hAm | ⟨_, hj_end, _, h0, h1⟩
    · obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hAm
      have hadj_jk : k = j + 1 ∨ j = k + 1 := by
        by_cases hkj : j + 1 < vs.length ∧ (if j % 2 = 0 then c₀ else !c₀) = targetColor
        · have hlt_j : j + 1 < vs.length := hkj.1
          have he := hpath.2.2 j hlt_j
          simp only [hkj.2] at he
          have := Option.some.inj (he.symm.trans hcol)
          rw [← hk_eq] at this
          left; exact (hpath.1.getElem_inj_iff.mp this).symm
        · have hj_pos : 0 < j := by
            by_contra hj0
            have rfl0 : j = 0 := by omega
            subst rfl0
            by_cases hc0 : c₀ = targetColor
            · exact hkj ⟨by omega, by simp [hc0]⟩
            · have hnc : c₀ = !targetColor := by
                cases c₀ <;> cases targetColor <;> simp_all
              have he := ((hend hpath.2.1).1 (A r) (by simpa [hnc] using hcol)).2.1
              have := hlt r; rw [hj_eq] at he; omega
          have he := G.sym _ (hpath.2.2 (j - 1) (by omega))
          have hcol_prev : (if (j - 1) % 2 = 0 then c₀ else !c₀) = targetColor := by
            by_contra hnot_c
            have hc_j : (if j % 2 = 0 then c₀ else !c₀) = targetColor := by
              rcases Nat.mod_two_eq_zero_or_one j with hm | hm <;>
              cases c₀ <;> cases targetColor <;> simp_all <;> omega
            exact hkj ⟨by
              by_contra hjlast
              have hlast : j = vs.length - 1 := by omega
              subst hlast
              have hc_last : (if (vs.length - 1) % 2 = 0 then c₀ else !c₀) = targetColor := by
                have hmod : (vs.length - 1) % 2 = 1 := by omega
                have hmod_prev : (vs.length - 1 - 1) % 2 = 0 := by omega
                simp only [hmod, one_ne_zero, ↓reduceIte]
                simp only [hmod_prev, ↓reduceIte] at hnot_c
                cases c₀ <;> cases targetColor <;> simp_all
              have hc0_eq : (!c₀) = targetColor := by
                have hmod : (vs.length - 1) % 2 = 1 := by omega
                simp only [hmod, one_ne_zero, ↓reduceIte] at hc_last
                exact hc_last
              have hcol' : G.edgeColor (!c₀) vs[vs.length - 1] = some (A r) := hc0_eq ▸ hcol
              have h_end := ((hend hpath.2.1).2 (A r) hcol').2.2
              have := hlt r; rw [hj_eq] at h_end; omega, hc_j⟩
          rw [hcol_prev] at he
          simp only [Nat.sub_add_cancel hj_pos] at he
          have := Option.some.inj (he.symm.trans hcol)
          rw [← hk_eq] at this
          right
          have hkj_eq := hpath.1.getElem_inj_iff.mp this
          omega
      rcases hadj_jk with rfl | rfl
      · refine ⟨j, ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
          by simp only [show j < 2 * m - 1 from by omega, ↓reduceDIte]
             exact Or.inr ⟨hj_eq.symm, hk_eq.symm⟩⟩, ?_⟩
        · by_contra hnot_c
          have hf : (if j % 2 = 0 then c₀ else !c₀) = !targetColor := by
            cases h : (if j % 2 = 0 then c₀ else !c₀) <;> cases targetColor <;> simp_all
          by_cases hj0 : j = 0
          · subst hj0
            have hcf : c₀ = !targetColor := by simpa using hf
            have hlt_end := ((hend hpath.2.1).1 (A r) (by simpa [hcf] using hcol)).2.1
            have := hlt r; rw [hj_eq] at hlt_end; omega
          · have he_prev := G.sym _ (hpath.2.2 (j - 1) (by omega))
            have hc_prev : (if (j - 1) % 2 = 0 then c₀ else !c₀) = targetColor := by
              rcases Nat.mod_two_eq_zero_or_one j with hm | hm <;>
              cases c₀ <;> cases targetColor <;> simp_all <;> omega
            rw [hc_prev] at he_prev
            simp only [Nat.sub_add_cancel (by omega : 0 < j)] at he_prev
            have heq_v := Option.some.inj (he_prev.symm.trans hcol)
            rw [← hk_eq] at heq_v
            have := hpath.1.getElem_inj_iff.mp heq_v
            omega
        · intro i' hi'
          rcases hi' with ⟨hi_f, hmem'⟩
          rw [Finset.mem_filter, Finset.mem_range] at hi_f
          simp only [hi_f.1, ↓reduceDIte] at hmem'
          rcases hmem' with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have h1 := hpath.1.getElem_inj_iff.mp (ha.symm.trans hk_eq.symm)
            have h2 := hpath.1.getElem_inj_iff.mp (hb.symm.trans hj_eq.symm)
            omega
          · exact hpath.1.getElem_inj_iff.mp (hb.symm.trans hj_eq.symm)
      · refine ⟨k, ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
          by simp only [show k < 2 * m - 1 from by omega, ↓reduceDIte]
             exact Or.inl ⟨hk_eq.symm, hj_eq.symm⟩⟩, ?_⟩
        · by_contra hnot_c
          have hf : (if k % 2 = 0 then c₀ else !c₀) = !targetColor := by
            cases h : (if k % 2 = 0 then c₀ else !c₀) <;> cases targetColor <;> simp_all
          have hcol_A : G.edgeColor targetColor vs[k] = some vs[k + 1] := by
            rw [hk_eq, hj_eq]; exact hA_edge r
          by_cases hk0 : k = 0
          · subst hk0
            have hcf : c₀ = !targetColor := by simpa using hf
            have := (hend hpath.2.1).1 (B r) (by simpa [hcf, hk_eq, hj_eq] using hcol_A)
            exact this.1 hBvs
          · have he_prev := G.sym _ (hpath.2.2 (k - 1) (by omega))
            have hc_prev : (if (k - 1) % 2 = 0 then c₀ else !c₀) = targetColor := by
              rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;>
              cases c₀ <;> cases targetColor <;> simp_all <;> omega
            rw [hc_prev] at he_prev
            simp only [Nat.sub_add_cancel (by omega : 0 < k)] at he_prev
            have heq_v := Option.some.inj (he_prev.symm.trans hcol_A)
            have := hpath.1.getElem_inj_iff.mp heq_v
            omega
        · intro i' hi'
          rcases hi' with ⟨hi_f, hmem'⟩
          rw [Finset.mem_filter, Finset.mem_range] at hi_f
          simp only [hi_f.1, ↓reduceDIte] at hmem'
          rcases hmem' with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact hpath.1.getElem_inj_iff.mp (ha.symm.trans hk_eq.symm)
          · have h1 := hpath.1.getElem_inj_iff.mp (hb.symm.trans hj_eq.symm)
            have h2 := hpath.1.getElem_inj_iff.mp (ha.symm.trans hk_eq.symm)
            omega
    · exfalso
      have h_lt := hlt r
      rcases hj_end with rfl | rfl
      · rw [hj_eq] at h0; omega
      · rw [hj_eq] at h1; omega
  have hflip_iff : ∀ (i : ℕ) (hi : i < 2 * m - 1) (r : Fin d),
      ((A r = vs[i]'(by omega) ∧ B r = vs[i + 1]'(by omega)) ∨
       (B r = vs[i]'(by omega) ∧ A r = vs[i + 1]'(by omega))) →
      (π (B r) < π (A r) ↔ (P i ↔ P (2 * m - 2 - i))) := by
    intro i hi r hor
    have hPi_def : P i ↔ vs[i]'(by omega) < vs[i + 1]'(by omega) := by
      dsimp only [P]
      simp only [show i + 1 < vs.length from by omega, ↓reduceDIte]
    have hPflip_def : P (2 * m - 2 - i) ↔
        vs[2 * m - 2 - i]'(by omega) < vs[2 * m - 1 - i]'(by omega) := by
      have hidx : 2 * m - 2 - i + 1 = 2 * m - 1 - i := by omega
      dsimp only [P]
      simp only [hidx, show 2 * m - 1 - i < vs.length from by omega, ↓reduceDIte]
    have hne_flip : vs[2 * m - 2 - i]'(by omega) ≠ vs[2 * m - 1 - i]'(by omega) := by
      intro heq
      have := hpath.1.getElem_inj_iff.mp heq
      omega
    rcases hor with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have hlt_i : vs[i]'(by omega) < vs[i + 1]'(by omega) := by
        rw [← ha, ← hb]; exact hlt r
      have hπA : π (A r) = vs[2 * m - 1 - i]'(by omega) := by
        rw [ha, revPerm_apply_getElem hpath.1 (by omega)]; congr 1; omega
      have hπB : π (B r) = vs[2 * m - 2 - i]'(by omega) := by
        rw [hb, revPerm_apply_getElem hpath.1 (by omega)]; congr 1; omega
      rw [hπA, hπB, hPi_def, hPflip_def]
      simp [hlt_i]
    · have hnot_i : ¬ vs[i]'(by omega) < vs[i + 1]'(by omega) := by
        rw [← ha, ← hb]; exact not_lt_of_gt (hlt r)
      have hπA : π (A r) = vs[2 * m - 2 - i]'(by omega) := by
        rw [ha, revPerm_apply_getElem hpath.1 (by omega)]; congr 1; omega
      have hπB : π (B r) = vs[2 * m - 1 - i]'(by omega) := by
        rw [hb, revPerm_apply_getElem hpath.1 (by omega)]; congr 1; omega
      rw [hπA, hπB, hPi_def, hPflip_def]
      simp only [hnot_i, false_iff]
      exact ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hne_flip.symm⟩
  rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_const_zero, add_zero]
  refine Finset.card_bij (fun r hr ↦ (hbi r hr).choose) ?_ ?_ ?_
  · intro r hr
    have hspec := (hbi r hr).choose_spec.1
    dsimp only at hspec
    rcases hspec with ⟨hspec1, hspec2⟩
    rw [Finset.mem_filter]
    refine ⟨hspec1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range] at hspec1
    rw [Finset.mem_filter] at hr
    simp only [hspec1.1, ↓reduceDIte] at hspec2
    exact (hflip_iff _ hspec1.1 r hspec2).mp hr.2
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (hbi r₁ hr₁).choose_spec.1
    have h2 := (hbi r₂ hr₂).choose_spec.1
    dsimp only at h1 h2
    rw [heq] at h1
    rcases h1 with ⟨_, h1_2⟩
    rcases h2 with ⟨h2_1, h2_2⟩
    rw [Finset.mem_filter, Finset.mem_range] at h2_1
    simp only [h2_1.1, ↓reduceDIte] at h1_2 h2_2
    exact (hed_iff _ h2_1.1 h2_1.2).unique h1_2 h2_2
  · intro i hi
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨hi_f, hP⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi_f
    obtain ⟨r, hr, _⟩ := (hed_iff i hi_f.1 hi_f.2)
    have hlt_r : π (B r) < π (A r) := (hflip_iff i hi_f.1 r hr).mpr hP
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt_r⟩, ?_⟩
    exact ((hbi r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt_r⟩)).choose_spec.2 i
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_f.1, hi_f.2⟩,
       by simp only [hi_f.1, ↓reduceDIte]; exact hr⟩).symm

theorem rename_revPerm_chiAB_prod {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂)
    {A₁ A₁' : Fin d₁ → Fin n} (hA₁ : A₁ ∈ lowerSeqs B₁) (hA₁' : A₁' ∈ lowerSeqs B₁)
    {A₂ A₂' : Fin d₂ → Fin n} (hA₂ : A₂ ∈ lowerSeqs B₂) (hA₂' : A₂' ∈ lowerSeqs B₂)
    {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂) vs c₀)
    (heven : Even vs.length)
    (hend : EndLt (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂) vs c₀)
    (hmap : (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).map (revPerm vs hpath.1) =
      mkTopQuadGraph hB₁ hB₂ hA₁' hA₂') :
    MvPolynomial.rename (revPerm vs hpath.1)
        ((chiAB A₁ B₁ : MvPolynomial (Fin n) ℝ) * chiAB A₂ B₂) =
      -((chiAB A₁' B₁ : MvPolynomial (Fin n) ℝ) * chiAB A₂' B₂) := by
  classical
  let G := mkTopQuadGraph hB₁ hB₂ hA₁ hA₂
  let π := revPerm vs hpath.1
  let G' := mkTopQuadGraph hB₁ hB₂ hA₁' hA₂'
  have hsymm : π.symm = π := rfl
  have hlt1 : ∀ r, A₁ r < B₁ r := fun r ↦ seqLT_iff.mp (mem_lowerSeqs.mp hA₁).2.2 r
  have hlt1' : ∀ r, A₁' r < B₁ r := fun r ↦ seqLT_iff.mp (mem_lowerSeqs.mp hA₁').2.2 r
  have hlt2 : ∀ s, A₂ s < B₂ s := fun s ↦ seqLT_iff.mp (mem_lowerSeqs.mp hA₂).2.2 s
  have hlt2' : ∀ s, A₂' s < B₂ s := fun s ↦ seqLT_iff.mp (mem_lowerSeqs.mp hA₂').2.2 s
  have hren1 : MvPolynomial.rename π (chiAB A₁ B₁ : MvPolynomial (Fin n) ℝ) =
      (-1 : ℝ) ^ (Finset.univ.filter fun r ↦ π (B₁ r) < π (A₁ r)).card • chiAB A₁' B₁ := by
    have hm1 : ∀ r, ∃ r',
        (π (A₁ r) = A₁' r' ∧ π (B₁ r) = B₁ r') ∨ (π (A₁ r) = B₁ r' ∧ π (B₁ r) = A₁' r') := by
      intro r
      have he : G'.m₁ (π (A₁ r)) = some (π (B₁ r)) := by
        change G'.edgeColor true (π (A₁ r)) = some (π (B₁ r))
        dsimp only [G']
        rw [← hmap, QuadGraph.map_edgeColor]
        change Option.map π (G.edgeColor true (π.symm (π (A₁ r)))) = some (π (B₁ r))
        rw [Equiv.symm_apply_apply]
        dsimp only [G, mkTopQuadGraph]
        change Option.map π ((mkQuadGraph A₁ B₁ A₂ B₂ _ _ _ _ _ _).m₁ (A₁ r)) = some (π (B₁ r))
        rw [mkQuadGraph_m₁_A r]; rfl
      rcases mkQuadGraph_m₁_cases hB₁ hB₂ hA₁' hA₂' he with ⟨r', h1, h2⟩ | ⟨r', h1, h2⟩
      · exact ⟨r', Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨r', Or.inr ⟨h1.symm, h2.symm⟩⟩
    choose σ hσ using hm1
    have hσ_inj : Function.Injective σ := by
      intro r₁ r₂ heq
      have hB1 := hσ r₁
      have hB2 := hσ r₂
      rw [heq] at hB1
      have hset : ({π (A₁ r₁), π (B₁ r₁)} : Finset (Fin n)) = {π (A₁ r₂), π (B₁ r₂)} := by
        rcases hB1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hB2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
        simp [ha1, hb1, ha2, hb2, Finset.pair_comm]
      have hset0 : ({A₁ r₁, B₁ r₁} : Finset (Fin n)) = {A₁ r₂, B₁ r₂} := by
        have := congrArg (Finset.image π.symm) hset
        simpa [Finset.image_insert, Finset.image_singleton] using this
      have hBmax : B₁ r₁ = B₁ r₂ := by
        have hm1 : B₁ r₁ ∈ ({A₁ r₂, B₁ r₂} : Finset (Fin n)) := by rw [← hset0]; simp
        have hm2 : B₁ r₂ ∈ ({A₁ r₁, B₁ r₁} : Finset (Fin n)) := by rw [hset0]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exfalso; have := hlt1 r₁; have := hlt1 r₂; omega
        · exact h2.symm
        · exact h1
        · exact h1
      exact (isTopSet_iff.mp hB₁).1.injective hBmax
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
    simp only [chiAB_def, map_prod, map_sub, MvPolynomial.rename_X]
    have hprod : (∏ r : Fin d₁, (MvPolynomial.X (π (A₁ r)) - MvPolynomial.X (π (B₁ r)) :
          MvPolynomial (Fin n) ℝ)) =
        ∏ r : Fin d₁, (if π (B₁ r) < π (A₁ r) then (-1 : ℝ) else 1) •
          (MvPolynomial.X (A₁' (σ r)) - MvPolynomial.X (B₁ (σ r))) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rcases hσ r with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hnot : ¬ π (B₁ r) < π (A₁ r) := by rw [ha, hb]; exact not_lt_of_gt (hlt1' (σ r))
        rw [ite_eq_right hnot, ha, hb, one_smul]
      · have hlt : π (B₁ r) < π (A₁ r) := by rw [ha, hb]; exact hlt1' (σ r)
        rw [ite_eq_left hlt, ha, hb, neg_one_smul, neg_sub]
    rw [hprod]
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
    congr 1
    · congr 1
      simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    · exact Fintype.prod_bijective σ hσ_bij _ _ (fun _ ↦ rfl)
  have hren2 : MvPolynomial.rename π (chiAB A₂ B₂ : MvPolynomial (Fin n) ℝ) =
      (-1 : ℝ) ^ (Finset.univ.filter fun s ↦ π (B₂ s) < π (A₂ s)).card • chiAB A₂' B₂ := by
    have hm2 : ∀ s, ∃ s',
        (π (A₂ s) = A₂' s' ∧ π (B₂ s) = B₂ s') ∨ (π (A₂ s) = B₂ s' ∧ π (B₂ s) = A₂' s') := by
      intro s
      have he : G'.m₂ (π (A₂ s)) = some (π (B₂ s)) := by
        change G'.edgeColor false (π (A₂ s)) = some (π (B₂ s))
        dsimp only [G']
        rw [← hmap, QuadGraph.map_edgeColor]
        change Option.map π (G.edgeColor false (π.symm (π (A₂ s)))) = some (π (B₂ s))
        rw [Equiv.symm_apply_apply]
        dsimp only [G, mkTopQuadGraph]
        change Option.map π ((mkQuadGraph A₁ B₁ A₂ B₂ _ _ _ _ _ _).m₂ (A₂ s)) = some (π (B₂ s))
        rw [mkQuadGraph_m₂_A s]; rfl
      rcases mkQuadGraph_m₂_cases hB₁ hB₂ hA₁' hA₂' he with ⟨s', h1, h2⟩ | ⟨s', h1, h2⟩
      · exact ⟨s', Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨s', Or.inr ⟨h1.symm, h2.symm⟩⟩
    choose σ hσ using hm2
    have hσ_inj : Function.Injective σ := by
      intro s₁ s₂ heq
      have hB1 := hσ s₁
      have hB2 := hσ s₂
      rw [heq] at hB1
      have hset : ({π (A₂ s₁), π (B₂ s₁)} : Finset (Fin n)) = {π (A₂ s₂), π (B₂ s₂)} := by
        rcases hB1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hB2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
        simp [ha1, hb1, ha2, hb2, Finset.pair_comm]
      have hset0 : ({A₂ s₁, B₂ s₁} : Finset (Fin n)) = {A₂ s₂, B₂ s₂} := by
        have := congrArg (Finset.image π.symm) hset
        simpa [Finset.image_insert, Finset.image_singleton] using this
      have hBmax : B₂ s₁ = B₂ s₂ := by
        have hm1 : B₂ s₁ ∈ ({A₂ s₂, B₂ s₂} : Finset (Fin n)) := by rw [← hset0]; simp
        have hm2 : B₂ s₂ ∈ ({A₂ s₁, B₂ s₁} : Finset (Fin n)) := by rw [hset0]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exfalso; have := hlt2 s₁; have := hlt2 s₂; omega
        · exact h2.symm
        · exact h1
        · exact h1
      exact (isTopSet_iff.mp hB₂).1.injective hBmax
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
    simp only [chiAB_def, map_prod, map_sub, MvPolynomial.rename_X]
    have hprod : (∏ s : Fin d₂, (MvPolynomial.X (π (A₂ s)) - MvPolynomial.X (π (B₂ s)) :
          MvPolynomial (Fin n) ℝ)) =
        ∏ s : Fin d₂, (if π (B₂ s) < π (A₂ s) then (-1 : ℝ) else 1) •
          (MvPolynomial.X (A₂' (σ s)) - MvPolynomial.X (B₂ (σ s))) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rcases hσ s with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hnot : ¬ π (B₂ s) < π (A₂ s) := by rw [ha, hb]; exact not_lt_of_gt (hlt2' (σ s))
        rw [ite_eq_right hnot, ha, hb, one_smul]
      · have hlt : π (B₂ s) < π (A₂ s) := by rw [ha, hb]; exact hlt2' (σ s)
        rw [ite_eq_left hlt, ha, hb, neg_one_smul, neg_sub]
    rw [hprod]
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
    congr 1
    · congr 1
      simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    · exact Fintype.prod_bijective σ hσ_bij _ _ (fun _ ↦ rfl)
  rw [map_mul, hren1, hren2, smul_mul_smul_comm, ← pow_add]
  have heven_copy := heven
  obtain ⟨m, hm_len⟩ := heven_copy
  have hm_len' : vs.length = 2 * m := by omega
  have hlen2m : vs.length = 2 * m := hm_len'
  have hlen2m' : vs.length = 2 * m := hm_len'
  have hm_pos : 1 ≤ m := by have := hpath.2.1; omega
  let P : ℕ → Prop := fun i ↦ if hi : i + 1 < vs.length then vs[i] < vs[i + 1] else False
  have hodd_flips : Odd ((Finset.univ.filter fun r ↦ π (B₁ r) < π (A₁ r)).card +
      (Finset.univ.filter fun s ↦ π (B₂ s) < π (A₂ s)).card) := by
    have hP_odd := odd_sum_symm_iff m hm_pos P
    have hed_iff : ∀ (i : ℕ) (hi : i ∈ Finset.range (2 * m - 1)),
        ((if (i % 2 = 0) then c₀ else !c₀) = true →
          ∃! r : Fin d₁, (A₁ r = vs[i]'(by rw [Finset.mem_range] at hi; omega) ∧
            B₁ r = vs[i + 1]'(by rw [Finset.mem_range] at hi; omega)) ∨
            (B₁ r = vs[i]'(by rw [Finset.mem_range] at hi; omega) ∧
            A₁ r = vs[i + 1]'(by rw [Finset.mem_range] at hi; omega))) ∧
        ((if (i % 2 = 0) then c₀ else !c₀) = false →
          ∃! s : Fin d₂, (A₂ s = vs[i]'(by rw [Finset.mem_range] at hi; omega) ∧
            B₂ s = vs[i + 1]'(by rw [Finset.mem_range] at hi; omega)) ∨
            (B₂ s = vs[i]'(by rw [Finset.mem_range] at hi; omega) ∧
            A₂ s = vs[i + 1]'(by rw [Finset.mem_range] at hi; omega))) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have he := hpath.2.2 i (by omega)
      constructor
      · intro hct
        rw [hct] at he
        rcases mkQuadGraph_m₁_cases hB₁ hB₂ hA₁ hA₂ he with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
        · refine ⟨r, Or.inl ⟨hr1, hr2⟩, fun r' hr' ↦ ?_⟩
          rcases hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (isTopSet_iff.mp hB₁).1.injective (h2.trans hr2.symm)
          · exact absurd (hr1.trans h1.symm) (seqDisjoint_iff.mp (mem_lowerSeqs.mp hA₁).2.1 r r')
        · refine ⟨r, Or.inr ⟨hr1, hr2⟩, fun r' hr' ↦ ?_⟩
          rcases hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h1.trans hr1.symm) (seqDisjoint_iff.mp (mem_lowerSeqs.mp hA₁).2.1 r' r)
          · exact (isTopSet_iff.mp hB₁).1.injective (h1.trans hr1.symm)
      · intro hcf
        rw [hcf] at he
        rcases mkQuadGraph_m₂_cases hB₁ hB₂ hA₁ hA₂ he with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
        · refine ⟨s, Or.inl ⟨hs1, hs2⟩, fun s' hs' ↦ ?_⟩
          rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (isTopSet_iff.mp hB₂).1.injective (h2.trans hs2.symm)
          · exact absurd (hs1.trans h1.symm) (seqDisjoint_iff.mp (mem_lowerSeqs.mp hA₂).2.1 s s')
        · refine ⟨s, Or.inr ⟨hs1, hs2⟩, fun s' hs' ↦ ?_⟩
          rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h1.trans hs1.symm) (seqDisjoint_iff.mp (mem_lowerSeqs.mp hA₂).2.1 s' s)
          · exact (isTopSet_iff.mp hB₂).1.injective (h1.trans hs1.symm)
    have hcard1 := card_flip_eq_sum hlt1 hpath heven hend hm_pos hm_len'
      (fun r ↦ by dsimp only [G, mkTopQuadGraph]; exact mkQuadGraph_m₁_A r)
      (fun r ↦ by dsimp only [G, mkTopQuadGraph]; exact mkQuadGraph_m₁_B r)
      (fun i hi hct ↦ (hed_iff i (Finset.mem_range.mpr hi)).1 hct)
    have hcard2 := card_flip_eq_sum hlt2 hpath heven hend hm_pos hm_len'
      (fun s ↦ by dsimp only [G, mkTopQuadGraph]; exact mkQuadGraph_m₂_A s)
      (fun s ↦ by dsimp only [G, mkTopQuadGraph]; exact mkQuadGraph_m₂_B s)
      (fun i hi hcf ↦ (hed_iff i (Finset.mem_range.mpr hi)).2 hcf)
    rw [hcard1, hcard2]
    have hcomb : (∑ i ∈ (Finset.range (2 * m - 1)).filter
          (fun i ↦ (if i % 2 = 0 then c₀ else !c₀) = true),
          if (P i ↔ P (2 * m - 2 - i)) then 1 else 0) +
        (∑ i ∈ (Finset.range (2 * m - 1)).filter
          (fun i ↦ (if i % 2 = 0 then c₀ else !c₀) = false),
          if (P i ↔ P (2 * m - 2 - i)) then 1 else 0) =
        ∑ i ∈ Finset.range (2 * m - 1), if (P i ↔ P (2 * m - 2 - i)) then 1 else 0 := by
      have heq : (Finset.range (2 * m - 1)).filter
            (fun i ↦ (if i % 2 = 0 then c₀ else !c₀) = false) =
          (Finset.range (2 * m - 1)).filter
            (fun i ↦ ¬ ((if i % 2 = 0 then c₀ else !c₀) = true)) := by
        ext i; simp only [Finset.mem_filter]
        cases (if i % 2 = 0 then c₀ else !c₀) <;> simp
      rw [heq]
      exact Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m - 1)) _ _
    rw [hcomb]
    exact hP_odd
  rw [hodd_flips.neg_one_pow, neg_one_smul]


end

end GraphInvolution

end Papers.arxiv_1406_0142
