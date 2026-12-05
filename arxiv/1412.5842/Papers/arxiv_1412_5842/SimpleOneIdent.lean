module

public import Papers.arxiv_1412_5842.DominationBounds

/-!
# Simple Radius-1 Identifying Code Construction (Theorem 3.11)

This module formalizes Theorem 3.11 (`\label{1ident}`, lines 422–440) of Debra Boutin, Victoria
Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`, together with compiling counterexamples and the sharp repaired statement:

1. **Simple `1`-identifying code construction (`simpleOneIdentCode`)**:
   - `simpleOneIdentCode α n = {x | x[0] ≠ x[n - 1]}` (`A_d^n \ {a ⊕ A_d^{n-2} ⊕ a}`).
   - Sharp repaired theorem (`isIdentifyingCode_simpleOneIdentCode`,
     `identCodeNum_one_eq_of_odd_or_card_gt_two`): for `2 ≤ n` and `2 ≤ Fintype.card α` with
     `Odd n ∨ 2 < Fintype.card α`, `simpleOneIdentCode α n` is an optimal `1`-identifying code of
     size `d^{n-1}(d - 1)`.
2. **Boundary and sharpness counterexamples**:
   - Counterexample at `n = 1` (`not_isIdentifyingCode_simpleOneIdentCode_dim_one`): when `n = 1`
     (`Odd 1`) and `d = 2`, `simpleOneIdentCode` is empty and `B(2, 1)` is not `1`-identifiable.
   - Sharpness when `n` is even and `d = 2`
     (`not_isIdentifyingCode_simpleOneIdentCode_fin_two_four`): `(01)^2` and `(10)^2` share the
     same `1`-identifying set in `simpleOneIdentCode (Fin 2) 4`.

## Main declarations

- `simpleOneIdentCode`, `mem_simpleOneIdentCode_iff`, `card_simpleOneIdentCode`
- `isIdentifyingCode_simpleOneIdentCode`, `identCodeNum_one_eq_of_odd_or_card_gt_two`
- `not_isIdentifyingCode_simpleOneIdentCode_dim_one`,
  `not_isIdentifyingCode_simpleOneIdentCode_fin_two_four`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.11 (`\label{1ident}`, lines 422–440): `simpleOneIdentCode`,
    `isIdentifyingCode_simpleOneIdentCode`, `identCodeNum_one_eq_of_odd_or_card_gt_two`,
    `not_isIdentifyingCode_simpleOneIdentCode_dim_one`,
    `not_isIdentifyingCode_simpleOneIdentCode_fin_two_four`.

## Formalization notes

- Theorem 3.11 (`\label{1ident}`, line 422) omits `n ≥ 2` (and `d ≥ 2`): for `n = 1` (odd),
  `B(d, 1)` is the complete looped digraph and has no `1`-identifying code for `d ≥ 2`.
  See `Papers/arxiv_1412_5842/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

section SimpleOneIdent

/-- The complement of `{a ⊕ w ⊕ a}` in `DeBruijnVertex α n`: vertices whose first and last letters
differ (`n ≥ 1`). -/
def simpleOneIdentCode (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (DeBruijnVertex α n) :=
  if hn : 1 ≤ n then
    Finset.univ.filter fun x : DeBruijnVertex α n ↦
      x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[n - 1]'(by rw [x.length_val]; omega)
  else ∅

@[simp]
theorem mem_simpleOneIdentCode_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    {x : DeBruijnVertex α n} :
    x ∈ simpleOneIdentCode α n ↔
      x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[n - 1]'(by rw [x.length_val]; omega) := by
  simp [simpleOneIdentCode, hn]

/-- **Counterexample to Theorem 3.11 at `n = 1`**: for `d = 2, n = 1` (`Odd 1`),
`simpleOneIdentCode (Fin 2) 1 = ∅` is not a `1`-identifying code and `deBruijnDigraph (Fin 2) 1` is
not `1`-identifiable. -/
theorem not_isIdentifyingCode_simpleOneIdentCode_dim_one :
    Odd 1 ∧ ¬ (deBruijnDigraph (Fin 2) 1).IsIdentifyingCode 1
      (simpleOneIdentCode (Fin 2) 1 : Set (DeBruijnVertex (Fin 2) 1)) ∧
    ¬ (deBruijnDigraph (Fin 2) 1).IsIdentifiable 1 := by
  refine ⟨⟨0, rfl⟩, fun hcode ↦ ?_, ?_⟩
  · obtain ⟨s, _, hs⟩ := hcode.1 (DeBruijnVertex.mk [0] rfl)
    rw [Finset.mem_coe, mem_simpleOneIdentCode_iff le_rfl] at hs
    exact hs rfl
  · rw [Digraph.isIdentifiable_iff_forall_inBall_eq_imp_eq]
    intro h
    let u : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [0] rfl
    let v : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [1] rfl
    have hball : (deBruijnDigraph (Fin 2) 1).inBall 1 u =
        (deBruijnDigraph (Fin 2) 1).inBall 1 v := by
      ext w
      simp only [Digraph.mem_inBall_iff]
      exact ⟨fun _ ↦ deBruijn_edist_le_dim 1 w v, fun _ ↦ deBruijn_edist_le_dim 1 w u⟩
    exact absurd (h hball) (by decide)

/-- For `n ≥ 2`, `simpleOneIdentCode α n` has cardinality `d^{n-1}(d - 1)`. -/
theorem card_simpleOneIdentCode {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 2 ≤ n) :
    (simpleOneIdentCode α n).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  have hn1 : 1 ≤ n := by omega
  let extV (p : DeBruijnVertex α (n - 1) × α) : DeBruijnVertex α n :=
    DeBruijnVertex.mk (p.1.val ++ [p.2]) (by simp [p.1.length_val]; omega)
  have hext_bij : Function.Bijective extV := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun x ↦ ?_⟩
    · have hval := congrArg DeBruijnVertex.val h
      simp only [extV, DeBruijnVertex.val_mk] at hval
      have h1 : p₁.1.val = p₂.1.val := by
        have ht := congrArg (List.take (n - 1)) hval
        simpa [List.take_left' p₁.1.length_val, List.take_left' p₂.1.length_val] using ht
      have h2 : p₁.2 = p₂.2 := by
        rw [h1, List.append_cancel_left_eq, List.cons.injEq] at hval
        exact hval.1
      exact Prod.ext (DeBruijnVertex.ext h1) h2
    · refine ⟨(deBruijnPrefix x, x.val[n - 1]'(by rw [x.length_val]; omega)), ?_⟩
      ext1
      simp only [extV, DeBruijnVertex.val_mk, val_deBruijnPrefix]
      have hsplit := (List.take_append_drop (n - 1) x.val).symm
      have hdrop : x.val.drop (n - 1) = [x.val[n - 1]'(by rw [x.length_val]; omega)] := by
        rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega)]
        rw [show n - 1 + 1 = n by omega, List.drop_eq_nil_of_le (by rw [x.length_val])]
      exact (hsplit.trans (congrArg (x.val.take (n - 1) ++ ·) hdrop)).symm
  let e := Equiv.ofBijective extV hext_bij
  have hcard_eq : (simpleOneIdentCode α n).card =
      (Finset.univ.filter fun p : DeBruijnVertex α (n - 1) × α ↦
        p.1.val[0]'(by rw [p.1.length_val]; omega) ≠ p.2).card := by
    refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [mem_simpleOneIdentCode_iff hn1] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx_eq : extV (e.symm x) = x := e.apply_symm_apply x
      have h0 : (extV (e.symm x)).val[0]'(by rw [(extV _).length_val]; omega) =
          (e.symm x).1.val[0]'(by rw [(e.symm x).1.length_val]; omega) := by
        simp only [extV, DeBruijnVertex.val_mk]
        exact List.getElem_append_left (by rw [(e.symm x).1.length_val]; omega)
      have hn_last : (extV (e.symm x)).val[n - 1]'(by rw [(extV _).length_val]; omega) =
          (e.symm x).2 := by
        simp only [extV, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by rw [(e.symm x).1.length_val])]
        simp [(e.symm x).1.length_val]
      intro heq
      apply hx
      have hlhs : x.val[0]'(by rw [x.length_val]; omega) =
          (extV (e.symm x)).val[0]'(by rw [(extV _).length_val]; omega) := by
        congr 1; exact congrArg DeBruijnVertex.val hx_eq.symm
      have hrhs : (extV (e.symm x)).val[n - 1]'(by rw [(extV _).length_val]; omega) =
          x.val[n - 1]'(by rw [x.length_val]; omega) := by
        congr 1; exact congrArg DeBruijnVertex.val hx_eq
      exact hlhs.trans (h0.trans (heq.trans (hn_last.symm.trans hrhs)))
    · intro x₁ _ x₂ _ h; exact e.symm.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rw [mem_simpleOneIdentCode_iff hn1]
      have h0 : (e p).val[0]'(by rw [(e p).length_val]; omega) =
          p.1.val[0]'(by rw [p.1.length_val]; omega) := by
        change (extV p).val[0]'(by rw [(extV p).length_val]; omega) = _
        simp only [extV, DeBruijnVertex.val_mk]
        exact List.getElem_append_left (by rw [p.1.length_val]; omega)
      have hn_last : (e p).val[n - 1]'(by rw [(e p).length_val]; omega) = p.2 := by
        change (extV p).val[n - 1]'(by rw [(extV p).length_val]; omega) = _
        simp only [extV, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by rw [p.1.length_val])]
        simp [p.1.length_val]
      rw [h0, hn_last]
      exact hp.2
  rw [hcard_eq]
  have hprod : (Finset.univ.filter fun p : DeBruijnVertex α (n - 1) × α ↦
      p.1.val[0]'(by rw [p.1.length_val]; omega) ≠ p.2) =
      Finset.univ.biUnion (fun w : DeBruijnVertex α (n - 1) ↦
        (Finset.univ.erase (w.val[0]'(by rw [w.length_val]; omega))).image (fun a ↦ (w, a))) := by
    ext ⟨w, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    refine ⟨fun hne ↦ ⟨w, a, ⟨hne.symm, trivial⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨_, b, ⟨hne, _⟩, rfl, rfl⟩
    exact hne.symm
  rw [hprod, Finset.card_biUnion]
  · have himg : ∀ w : DeBruijnVertex α (n - 1),
        ((Finset.univ.erase (w.val[0]'(by rw [w.length_val]; omega))).image
          (fun a ↦ (w, a))).card = Fintype.card α - 1 := fun w ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp only [himg, Finset.sum_const, Finset.card_univ, DeBruijnVertex.card, smul_eq_mul]
  · intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, hw1⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, hw2⟩ := Finset.mem_image.mp hp₂
    exact (congrArg Prod.fst hw1).trans (congrArg Prod.fst hw2).symm

/-- **Theorem 3.11 (`\label{1ident}`, repaired)**: for `2 ≤ n` and `2 ≤ Fintype.card α` with
`Odd n ∨ 2 < Fintype.card α`, `simpleOneIdentCode α n` is an optimal `1`-identifying code of
size `Fintype.card α ^ (n - 1) * (Fintype.card α - 1)` in `deBruijnDigraph α n`. -/
theorem isIdentifyingCode_simpleOneIdentCode {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ Fintype.card α) (hcond : Odd n ∨ 2 < Fintype.card α) :
    (deBruijnDigraph α n).IsIdentifyingCode 1
      (simpleOneIdentCode α n : Set (DeBruijnVertex α n)) := by
  have hn1 : 1 ≤ n := by omega
  let S := simpleOneIdentCode α n
  let mkPred (c : α) (z : DeBruijnVertex α n) : DeBruijnVertex α n :=
    DeBruijnVertex.mk (c :: z.val.take (n - 1))
      (by rw [List.length_cons, List.length_take, z.length_val]; omega)
  have hpred_mem (c : α) (x : DeBruijnVertex α n) :
      DeBruijnAdj (mkPred c x) x ∧
        (mkPred c x ∈ S ↔ c ≠ x.val[n - 2]'(by rw [x.length_val]; omega)) := by
    refine ⟨?_, ?_⟩
    · rw [deBruijnAdj_iff_drop_eq_take hn1]
      simp [mkPred]
    · rw [mem_simpleOneIdentCode_iff hn1]
      have hu0 : (mkPred c x).val[0]'(by rw [(mkPred c x).length_val]; omega) = c := rfl
      have hun : (mkPred c x).val[n - 1]'(by rw [(mkPred c x).length_val]; omega) =
          x.val[n - 2]'(by rw [x.length_val]; omega) := by
        simp only [mkPred, DeBruijnVertex.val_mk]
        have hn_idx : n - 1 = (n - 2) + 1 := by omega
        simp only [hn_idx, List.getElem_cons_succ, List.getElem_take]
      rw [hu0, hun]
  have hin_ball (u x : DeBruijnVertex α n) :
      u ∈ (deBruijnDigraph α n).identifyingSet 1 (S : Set _) x ↔
        (u = x ∨ DeBruijnAdj u x) ∧ u ∈ S := by
    rw [Digraph.identifyingSet_def, Set.mem_inter_iff, Digraph.inBall_one,
      Digraph.mem_closedInNeighborhood_iff, deBruijnDigraph_adj, Finset.mem_coe]
  refine ⟨fun x ↦ ?_, fun x y heq ↦ ?_⟩
  · have hcard_erase :
        0 < (Finset.univ.erase (x.val[n - 2]'(by rw [x.length_val]; omega))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_erase
    have hc_ne : c ≠ x.val[n - 2]'(by rw [x.length_val]; omega) := (Finset.mem_erase.mp hc).1
    obtain ⟨hadj, huS_iff⟩ := hpred_mem c x
    exact ⟨mkPred c x, (hin_ball (mkPred c x) x).mpr ⟨Or.inr hadj, huS_iff.mpr hc_ne⟩⟩
  · by_contra hxy
    let T (z : DeBruijnVertex α n) : Finset (DeBruijnVertex α n) :=
      S.filter fun u ↦ u = z ∨ DeBruijnAdj u z
    have hT_eq : T x = T y := by
      ext u
      simp only [T, Finset.mem_filter]
      have hiff := Set.ext_iff.mp heq u
      rw [hin_ball, hin_ball] at hiff
      exact ⟨fun ⟨huS, hrel⟩ ↦ ⟨(hiff.mp ⟨hrel, huS⟩).2, (hiff.mp ⟨hrel, huS⟩).1⟩,
        fun ⟨huS, hrel⟩ ↦ ⟨(hiff.mpr ⟨hrel, huS⟩).2, (hiff.mpr ⟨hrel, huS⟩).1⟩⟩
    let N_S (z : DeBruijnVertex α n) : Finset (DeBruijnVertex α n) :=
      (Finset.univ.erase (z.val[n - 2]'(by rw [z.length_val]; omega))).image (fun c ↦ mkPred c z)
    have hN_S_eq (z : DeBruijnVertex α n) :
        S.filter (fun u ↦ DeBruijnAdj u z) = N_S z := by
      ext u
      simp only [Finset.mem_filter, N_S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨huS, hadj⟩
        rw [deBruijnAdj_iff_drop_eq_take hn1] at hadj
        let c := u.val[0]'(by rw [u.length_val]; omega)
        have hu_cons : mkPred c z = u := by
          ext1
          simp only [mkPred, DeBruijnVertex.val_mk, ← hadj]
          exact (List.drop_eq_getElem_cons (i := 0) (by rw [u.length_val]; omega)).symm
        refine ⟨c, ?_, hu_cons⟩
        have hmem_iff := (hpred_mem c z).2
        rw [hu_cons] at hmem_iff
        exact hmem_iff.mp huS
      · rintro ⟨c, hc_ne, rfl⟩
        exact ⟨(hpred_mem c z).2.mpr hc_ne, (hpred_mem c z).1⟩
    have hN_S_card (z : DeBruijnVertex α n) : (N_S z).card = Fintype.card α - 1 := by
      rw [Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ by
          have hv := congrArg DeBruijnVertex.val h
          simpa [mkPred] using hv),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hself_not_mem_NS (z : DeBruijnVertex α n) : z ∉ N_S z := by
      rw [← hN_S_eq z, Finset.mem_filter]
      rintro ⟨hzS, hloop⟩
      rw [deBruijnAdj_iff_drop_eq_take hn1] at hloop
      rw [mem_simpleOneIdentCode_iff hn1] at hzS
      have hconst : ∀ i : ℕ, (hi : i < n) →
          z.val[i]'(by rw [z.length_val]; exact hi) = z.val[0]'(by rw [z.length_val]; omega) := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          have hstep := congrArg (fun l ↦ l[i]?) hloop
          simp only [List.getElem?_eq_getElem (by rw [List.length_drop, z.length_val]; omega :
              i < (z.val.drop 1).length),
            List.getElem?_eq_getElem (by rw [List.length_take, z.length_val]; omega :
              i < (z.val.take (n - 1)).length),
            List.getElem_drop, List.getElem_take, Option.some.injEq] at hstep
          have hadd : 1 + i = i + 1 := by omega
          simp only [hadd] at hstep
          exact hstep.trans (ih (by omega))
      exact hzS (hconst (n - 1) (by omega)).symm
    have hT_split (z : DeBruijnVertex α n) :
        T z = if z ∈ S then insert z (N_S z) else N_S z := by
      ext u
      by_cases hzS : z ∈ S <;> simp only [hzS, ↓reduceIte, T, ← hN_S_eq z, Finset.mem_filter,
        Finset.mem_insert]
      · exact ⟨fun ⟨huS, hrel⟩ ↦ hrel.elim Or.inl (fun hadj ↦ Or.inr ⟨huS, hadj⟩),
          fun h ↦ h.elim (fun huz ↦ ⟨huz ▸ hzS, Or.inl huz⟩) (fun ⟨huS, hadj⟩ ↦ ⟨huS, Or.inr hadj⟩)⟩
      · refine ⟨fun ⟨huS, hrel⟩ ↦ ⟨huS, hrel.resolve_left fun huz ↦ hzS (huz ▸ huS)⟩,
          fun ⟨huS, hadj⟩ ↦ ⟨huS, Or.inr hadj⟩⟩
    have hT_card (z : DeBruijnVertex α n) :
        (T z).card = if z ∈ S then Fintype.card α else Fintype.card α - 1 := by
      rw [hT_split z]
      split_ifs with hzS
      · rw [Finset.card_insert_of_notMem (hself_not_mem_NS z), hN_S_card z]
        omega
      · exact hN_S_card z
    have hcard_xy := congrArg Finset.card hT_eq
    rw [hT_card x, hT_card y] at hcard_xy
    by_cases hxS : x ∈ S
    · have hyS : y ∈ S := by
        by_contra hyS
        simp only [hxS, hyS, ↓reduceIte] at hcard_xy
        omega
      rw [hT_split x, hT_split y] at hT_eq
      simp only [hxS, hyS, ↓reduceIte] at hT_eq
      have hx_in_y : x ∈ insert y (N_S y) := hT_eq ▸ Finset.mem_insert_self x (N_S x)
      have hy_in_x : y ∈ insert x (N_S x) := hT_eq.symm ▸ Finset.mem_insert_self y (N_S y)
      have hxy_adj : DeBruijnAdj x y := by
        have hx_ny : x ∈ N_S y := (Finset.mem_insert.mp hx_in_y).resolve_left hxy
        rw [← hN_S_eq y, Finset.mem_filter] at hx_ny
        exact hx_ny.2
      have hyx_adj : DeBruijnAdj y x := by
        have hy_nx : y ∈ N_S x := (Finset.mem_insert.mp hy_in_x).resolve_left (Ne.symm hxy)
        rw [← hN_S_eq x, Finset.mem_filter] at hy_nx
        exact hy_nx.2
      rw [deBruijnAdj_iff_drop_eq_take hn1] at hxy_adj hyx_adj
      have halt : ∀ i : ℕ, (hi : i + 1 < n) →
          (x.val[i + 1]'(by rw [x.length_val]; exact hi) =
            y.val[i]'(by rw [y.length_val]; omega)) ∧
          (y.val[i + 1]'(by rw [y.length_val]; exact hi) =
            x.val[i]'(by rw [x.length_val]; omega)) := by
        intro i hi
        have h1 := congrArg (fun l ↦ l[i]?) hxy_adj
        have h2 := congrArg (fun l ↦ l[i]?) hyx_adj
        simp only [List.getElem?_eq_getElem (by rw [List.length_drop, x.length_val]; omega :
            i < (x.val.drop 1).length),
          List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; omega :
            i < (y.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by rw [List.length_drop, y.length_val]; omega :
            i < (y.val.drop 1).length),
          List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
            i < (x.val.take (n - 1)).length),
          List.getElem_drop, List.getElem_take, Option.some.injEq, Nat.add_comm 1 i] at h1 h2
        exact ⟨h1, h2⟩
      let a := x.val[0]'(by rw [x.length_val]; omega)
      let b := y.val[0]'(by rw [y.length_val]; omega)
      have hparity : ∀ i : ℕ, (hi : i < n) →
          (Even i → x.val[i]'(by rw [x.length_val]; exact hi) = a ∧
            y.val[i]'(by rw [y.length_val]; exact hi) = b) ∧
          (Odd i → x.val[i]'(by rw [x.length_val]; exact hi) = b ∧
            y.val[i]'(by rw [y.length_val]; exact hi) = a) := by
        intro i hi
        induction i with
        | zero =>
          refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hodd ↦ ?_⟩
          rcases hodd with ⟨k, hk⟩; omega
        | succ i ih =>
          obtain ⟨ih_ev, ih_od⟩ := ih (by omega)
          obtain ⟨hxy_i, hyx_i⟩ := halt i hi
          refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
          · have hi_od : Odd i := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
            exact ⟨hxy_i.trans (ih_od hi_od).2, hyx_i.trans (ih_od hi_od).1⟩
          · have hi_ev : Even i := by rcases hod with ⟨k, hk⟩; exact ⟨k, by omega⟩
            exact ⟨hxy_i.trans (ih_ev hi_ev).2, hyx_i.trans (ih_ev hi_ev).1⟩
      have hab_ne : a ≠ b := by
        intro hab_eq
        apply hxy
        ext1
        refine List.ext_getElem (by rw [x.length_val, y.length_val]) fun i hi _ ↦ ?_
        rw [x.length_val] at hi
        rcases Nat.even_or_odd i with hev | hod
        · rw [(hparity i hi).1 hev |>.1, (hparity i hi).1 hev |>.2, hab_eq]
        · rw [(hparity i hi).2 hod |>.1, (hparity i hi).2 hod |>.2, hab_eq]
      rcases hcond with hodd_n | hd3
      · have hev_last : Even (n - 1) := by rcases hodd_n with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hx_end := ((hparity (n - 1) (by omega)).1 hev_last).1
        rw [mem_simpleOneIdentCode_iff hn1] at hxS
        exact hxS hx_end.symm
      · have hcard_ab : 0 < ((Finset.univ.erase a).erase b).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_ab
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hxn2_ne_c : c ≠ x.val[n - 2]'(by rw [x.length_val]; omega) := by
          rcases Nat.even_or_odd (n - 2) with hev | hod
          · rw [((hparity (n - 2) (by omega)).1 hev).1]; exact hca
          · rw [((hparity (n - 2) (by omega)).2 hod).1]; exact hcb
        have hu_mem_Tx : mkPred c x ∈ insert x (N_S x) := by
          refine Finset.mem_insert_of_mem ?_
          rw [← hN_S_eq x, Finset.mem_filter]
          exact ⟨(hpred_mem c x).2.mpr hxn2_ne_c, (hpred_mem c x).1⟩
        rw [hT_eq] at hu_mem_Tx
        rcases Finset.mem_insert.mp hu_mem_Tx with huy | hu_ny
        · have hc_eq_b : c = b :=
            congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) huy
          exact hcb hc_eq_b
        · rw [← hN_S_eq y, Finset.mem_filter] at hu_ny
          have hadj_uy := (deBruijnAdj_iff_drop_eq_take hn1).mp hu_ny.2
          simp only [mkPred, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero] at hadj_uy
          have h0 := congrArg (fun l ↦ l[0]?) hadj_uy
          simp only [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
              0 < (x.val.take (n - 1)).length),
            List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; omega :
              0 < (y.val.take (n - 1)).length),
            List.getElem_take, Option.some.injEq] at h0
          exact hab_ne h0
    · have hyS : y ∉ S := by
        intro hyS
        simp only [hxS, hyS, ↓reduceIte] at hcard_xy
        omega
      rw [hT_split x, hT_split y] at hT_eq
      simp only [hxS, hyS, ↓reduceIte] at hT_eq
      have hNS_pos : 0 < (N_S x).card := by rw [hN_S_card x]; omega
      obtain ⟨u, hu_nx⟩ := Finset.card_pos.mp hNS_pos
      have hu_ny : u ∈ N_S y := hT_eq ▸ hu_nx
      rw [← hN_S_eq x, Finset.mem_filter] at hu_nx
      rw [← hN_S_eq y, Finset.mem_filter] at hu_ny
      have hx_pref := (deBruijnAdj_iff_drop_eq_take hn1).mp hu_nx.2
      have hy_pref := (deBruijnAdj_iff_drop_eq_take hn1).mp hu_ny.2
      have hsame_pref : x.val.take (n - 1) = y.val.take (n - 1) := hx_pref.symm.trans hy_pref
      rw [mem_simpleOneIdentCode_iff hn1, not_ne_iff] at hxS hyS
      have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; omega) =
          y.val[0]'(by rw [y.length_val]; omega) := by
        have h0 := congrArg (fun l ↦ l[0]?) hsame_pref
        simp only [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
            0 < (x.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; omega :
            0 < (y.val.take (n - 1)).length),
          List.getElem_take, Option.some.injEq] at h0
        exact h0
      apply hxy
      ext1
      refine List.ext_getElem (by rw [x.length_val, y.length_val]) fun i hi _ ↦ ?_
      rw [x.length_val] at hi
      by_cases hi_last : i < n - 1
      · have h := congrArg (fun l ↦ l[i]?) hsame_pref
        simp only [List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
            i < (x.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by rw [List.length_take, y.length_val]; omega :
            i < (y.val.take (n - 1)).length),
          List.getElem_take, Option.some.injEq] at h
        exact h
      · have hi_eq : i = n - 1 := by omega
        subst hi_eq
        exact hxS.symm.trans (hx0_eq_y0.trans hyS)

/-- Optimality of `simpleOneIdentCode`: under `2 ≤ n`, `2 ≤ Fintype.card α`, and
`Odd n ∨ 2 < Fintype.card α`, `(deBruijnDigraph α n).identCodeNum 1 = d^{n-1}(d - 1)`. -/
theorem identCodeNum_one_eq_of_odd_or_card_gt_two {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (hd : 2 ≤ Fintype.card α) (hcond : Odd n ∨ 2 < Fintype.card α) :
    (deBruijnDigraph α n).identCodeNum 1 = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  classical
  have hcode := isIdentifyingCode_simpleOneIdentCode (α := α) hn hd hcond
  have hle := (Digraph.identCodeNum_le_of_isIdentifyingCode hcode).trans_eq
    (card_simpleOneIdentCode (α := α) hn)
  have hge := deBruijn_le_identCodeNum (α := α) (n := n) (t := 1) (by omega) ⟨_, hcode⟩
  exact le_antisymm hle hge

/-- Sharpness when `n` is even and `d = 2`: `simpleOneIdentCode (Fin 2) 4` fails to separate
`[0, 1, 0, 1]` and `[1, 0, 1, 0]`. -/
theorem not_isIdentifyingCode_simpleOneIdentCode_fin_two_four :
    ¬ (deBruijnDigraph (Fin 2) 4).IsIdentifyingCode 1
      (simpleOneIdentCode (Fin 2) 4 : Set (DeBruijnVertex (Fin 2) 4)) := by
  intro hcode
  let x : DeBruijnVertex (Fin 2) 4 := DeBruijnVertex.mk [0, 1, 0, 1] rfl
  let y : DeBruijnVertex (Fin 2) 4 := DeBruijnVertex.mk [1, 0, 1, 0] rfl
  have hdec : ∀ s : DeBruijnVertex (Fin 2) 4,
      s.val[0] ≠ s.val[3] →
      ((s = x ∨ DeBruijnAdj s x) ↔ (s = y ∨ DeBruijnAdj s y)) := by decide
  have heq : (deBruijnDigraph (Fin 2) 4).identifyingSet 1 (simpleOneIdentCode (Fin 2) 4 : Set _) x =
      (deBruijnDigraph (Fin 2) 4).identifyingSet 1 (simpleOneIdentCode (Fin 2) 4 : Set _) y := by
    ext s
    simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Digraph.inBall_one,
      Digraph.mem_closedInNeighborhood_iff, deBruijnDigraph_adj, Finset.mem_coe,
      mem_simpleOneIdentCode_iff (by decide : 1 ≤ 4)]
    exact ⟨fun ⟨hx, hs⟩ ↦ ⟨(hdec s hs).mp hx, hs⟩, fun ⟨hy, hs⟩ ↦ ⟨(hdec s hs).mpr hy, hs⟩⟩
  exact absurd (hcode.2 heq) (by decide)

end SimpleOneIdent

end Papers.arxiv_1412_5842
