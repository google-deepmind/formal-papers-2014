module

public import Papers.arxiv_1412_5842.DeBruijnBasics

/-!
# Automorphism Group and Determining Number of Directed De Bruijn Graphs

This module formalizes Section 4.3 (`\label{Determining}`, lines 585–683) of Debra Boutin,
Victoria Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`, directly on `deBruijnDigraph α n`:

1. **Figure 4**:
   - `{000}` is a minimum determining set of size `1` in `deBruijnDigraph (Fin 2) 3`, giving
     `(deBruijnDigraph (Fin 2) 3).determiningNum = 1` (`isDeterminingSet_fig4FinTwoThree`,
     `determiningNum_deBruijn_fin_two_three`).
2. **Automorphisms of `B(d, 2)` via loop vertices (Lemmas 4.10 and 4.11)**:
   - The diagonal loop set `{aa | a ∈ α}` is a determining set of `deBruijnDigraph α 2`
     (`isDeterminingSet_loopSet_dim_two`).
   - Coordinatewise action `Equiv.Perm α →* (deBruijnDigraph α n).Iso (deBruijnDigraph α n)`
     (`deBruijnPermAutHom`) induces a group isomorphism
     `((deBruijnDigraph α 2).Iso (deBruijnDigraph α 2)) ≃* Equiv.Perm α` (`deBruijnAutMulEquivTwo`).
3. **Line-digraph isomorphism and `Aut(B(d, n)) ≅ Sym(A_d)` (Theorem 4.12)**:
   - For every `1 ≤ n`, `deBruijnDigraph α (n + 1)` is canonically isomorphic via `Digraph.Iso` to
     `(deBruijnDigraph α n).lineDigraph` (`deBruijnSuccIsoLineDigraph`).
   - Combining `deBruijnSuccIsoLineDigraph` with `Digraph.lineDigraphAutMulEquiv` yields the
     inductive step `Aut(B(α, n)) ≃* Aut(B(α, n + 1))` (`1 ≤ n`) and Theorem 4.12: for all `2 ≤ n`
     (and indeed all `1 ≤ n`), `(deBruijnDigraph α n).Iso (deBruijnDigraph α n) ≃* Equiv.Perm α`
     (`deBruijnAutMulEquivOfTwoLe`, `deBruijnAutMulEquiv`).
4. **Determining number of `B(d, n)` (Corollary 4.13)**:
   - A subset `S ⊆ DeBruijnVertex α n` (`1 ≤ n`) is a determining set of `deBruijnDigraph α n` if
     and only if at most one letter of `α` fails to appear in the words of `S`
     (`isDeterminingSet_deBruijn_iff_omits_le_one`).
   - For every nonempty finite alphabet `α` (`1 ≤ Fintype.card α`) and `1 ≤ n`,
     `(deBruijnDigraph α n).determiningNum = (Fintype.card α - 1 + n - 1) / n` (`⌈(d - 1) / n⌉`,
     `determiningNum_deBruijnDigraph`).

## Main declarations

- `deBruijnPermAutHom`, `fig4DetSetFinTwoThree`, `isDeterminingSet_fig4FinTwoThree`,
  `determiningNum_deBruijn_fin_two_three`
- `deBruijnLoopSetTwo`, `isDeterminingSet_loopSet_dim_two`, `deBruijnAutMulEquivTwo`
- `deBruijnSuccIsoLineDigraph`, `deBruijnAutMulEquivOfTwoLe`, `deBruijnAutMulEquiv`
- `isDeterminingSet_deBruijn_iff_omits_le_one`, `determiningNum_deBruijnDigraph`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Figure 4 (`\label{exDetSet}`, lines 597–634): `fig4DetSetFinTwoThree`,
    `isDeterminingSet_fig4FinTwoThree`, `determiningNum_deBruijn_fin_two_three`.
  - Lemma 4.10 (lines 640–642): `deBruijnLoopSetTwo`, `isDeterminingSet_loopSet_dim_two`.
  - Lemma 4.11 (`\label{autBd2}`, lines 648–652): `deBruijnAutMulEquivTwo`.
  - Line-digraph correspondence & Theorem 4.12 (lines 656–671):
    `deBruijnSuccIsoLineDigraph`, `deBruijnAutMulEquivOfTwoLe`, `deBruijnAutMulEquiv`.
  - Corollary 4.13 (`\label{cor:detnum}`, lines 673–677):
    `isDeterminingSet_deBruijn_iff_omits_le_one`, `determiningNum_deBruijnDigraph`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

/-! ### 1. Coordinatewise Permutation Action on `deBruijnDigraph α n` -/

section PermAction

variable {α : Type*}

/-- Mapping an alphabet permutation `σ : Equiv.Perm α` coordinatewise across
`DeBruijnVertex α n`. -/
def deBruijnMapPerm {n : ℕ} (σ : Equiv.Perm α) (x : DeBruijnVertex α n) :
    DeBruijnVertex α n :=
  DeBruijnVertex.mk (x.val.map σ) (by simp [x.length_val])

@[simp]
theorem val_deBruijnMapPerm {n : ℕ} (σ : Equiv.Perm α) (x : DeBruijnVertex α n) :
    (deBruijnMapPerm σ x).val = x.val.map σ := rfl

@[simp]
theorem deBruijnMapPerm_one {n : ℕ} (x : DeBruijnVertex α n) :
    deBruijnMapPerm (1 : Equiv.Perm α) x = x := by
  apply DeBruijnVertex.ext; simp

@[simp]
theorem deBruijnMapPerm_mul {n : ℕ} (σ τ : Equiv.Perm α) (x : DeBruijnVertex α n) :
    deBruijnMapPerm (σ * τ) x = deBruijnMapPerm σ (deBruijnMapPerm τ x) := by
  apply DeBruijnVertex.ext; simp [List.map_map, Equiv.Perm.mul_def]

/-- Coordinatewise group homomorphism `Equiv.Perm α →* Aut(deBruijnDigraph α n)`. -/
def deBruijnPermAutHom (α : Type*) (n : ℕ) :
    Equiv.Perm α →* ((deBruijnDigraph α n).Iso (deBruijnDigraph α n)) where
  toFun σ :=
    { toFun := deBruijnMapPerm σ
      invFun := deBruijnMapPerm σ⁻¹
      left_inv := fun x ↦ by
        rw [← deBruijnMapPerm_mul, inv_mul_cancel, deBruijnMapPerm_one]
      right_inv := fun x ↦ by
        rw [← deBruijnMapPerm_mul, mul_inv_cancel, deBruijnMapPerm_one]
      map_rel_iff' := by
        intro u v
        rcases n with _ | n'
        · have hu0 : u.val = [] := List.length_eq_zero_iff.mp u.length_val
          simp [deBruijnDigraph_adj, deBruijnAdj_iff, hu0]
        · have hn1 : 1 ≤ n' + 1 := Nat.succ_pos n'
          simp only [Equiv.coe_fn_mk, deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn1,
            val_deBruijnMapPerm, ← List.map_drop, ← List.map_take]
          exact (List.map_injective_iff.mpr σ.injective).eq_iff }
  map_one' := RelIso.ext fun x ↦ deBruijnMapPerm_one x
  map_mul' σ τ := RelIso.ext fun x ↦ deBruijnMapPerm_mul σ τ x

@[simp]
theorem deBruijnPermAutHom_apply_val {n : ℕ} (σ : Equiv.Perm α) (x : DeBruijnVertex α n) :
    (deBruijnPermAutHom α n σ x).val = x.val.map σ := rfl

/-- For `1 ≤ n`, `deBruijnPermAutHom α n` is injective because `σ` is recovered on constant words
`a^n`. -/
theorem deBruijnPermAutHom_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (deBruijnPermAutHom α n) := by
  intro σ τ hEq
  ext a
  let constA : DeBruijnVertex α n := DeBruijnVertex.mk (List.replicate n a) List.length_replicate
  have hv := congrArg (fun z : DeBruijnVertex α n ↦ z.val[0]'(by rw [z.length_val]; omega))
    (DFunLike.congr_fun hEq constA)
  simpa [constA, List.map_replicate] using hv

end PermAction

/-! ### 2. Loop Determining Set and `Aut(B(d, 2)) ≅ Sym(A_d)` (Lemmas 4.10 and 4.11) -/

section DimTwo

variable {α : Type*}

/-- The loop set `{[a, a] | a ∈ α}` in `deBruijnDigraph α 2` (Lemma 4.10). -/
def deBruijnLoopSetTwo (α : Type*) : Set (DeBruijnVertex α 2) :=
  Set.range fun a : α ↦ DeBruijnVertex.mk [a, a] rfl

/-- Self-loops in `deBruijnDigraph α 2` are precisely the constant words `[a, a]` (`a ∈ α`). -/
theorem deBruijn_adj_self_dim_two_iff (x : DeBruijnVertex α 2) :
    (deBruijnDigraph α 2).Adj x x ↔ x ∈ deBruijnLoopSetTwo α := by
  rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by decide), deBruijnLoopSetTwo,
    Set.mem_range]
  have hx01 : x = DeBruijnVertex.mk [x.val[0]'(by rw [x.length_val]; omega),
      x.val[1]'(by rw [x.length_val]; omega)] rfl := by
    apply DeBruijnVertex.ext
    refine List.ext_getElem (by simp [x.length_val]) fun i hi _ ↦ ?_
    rw [x.length_val] at hi
    interval_cases i <;> rfl
  constructor
  · intro hadj
    have h01 : x.val[1]'(by rw [x.length_val]; omega) =
        x.val[0]'(by rw [x.length_val]; omega) := by
      have h := congrArg (fun l ↦ l[0]?) hadj
      simpa [List.getElem?_eq_getElem (by simp [x.length_val] : 0 < (x.val.drop 1).length),
        List.getElem?_eq_getElem (by simp [x.length_val] : 0 < (x.val.take 1).length)] using h
    refine ⟨x.val[0]'(by rw [x.length_val]; omega), ?_⟩
    conv_rhs => rw [hx01]
    simp [h01]
  · rintro ⟨a, rfl⟩
    rfl

/-- **Lemma 4.10**: `deBruijnLoopSetTwo α = {[a, a] | a ∈ α}` is a determining set for
`deBruijnDigraph α 2`. -/
theorem isDeterminingSet_loopSet_dim_two :
    (deBruijnDigraph α 2).IsDeterminingSet (deBruijnLoopSetTwo α) := by
  intro φ hfix
  apply RelIso.ext
  intro x
  change φ x = x
  let i := x.val[0]'(by rw [x.length_val]; omega)
  let j := x.val[1]'(by rw [x.length_val]; omega)
  have hx_eq : x = DeBruijnVertex.mk [i, j] rfl := by
    apply DeBruijnVertex.ext
    refine List.ext_getElem (by simp [x.length_val]) fun k hk _ ↦ ?_
    rw [x.length_val] at hk
    interval_cases k <;> rfl
  let ii : DeBruijnVertex α 2 := DeBruijnVertex.mk [i, i] rfl
  let jj : DeBruijnVertex α 2 := DeBruijnVertex.mk [j, j] rfl
  have hii_fix : φ ii = ii := hfix ii ⟨i, rfl⟩
  have hjj_fix : φ jj = jj := hfix jj ⟨j, rfl⟩
  have hadj_left : (deBruijnDigraph α 2).Adj ii x := by
    rw [hx_eq, deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by decide)]; rfl
  have hadj_right : (deBruijnDigraph α 2).Adj x jj := by
    rw [hx_eq, deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by decide)]; rfl
  have hφ_left : (deBruijnDigraph α 2).Adj ii (φ x) := by
    rw [← hii_fix]; exact φ.map_rel_iff.mpr hadj_left
  have hφ_right : (deBruijnDigraph α 2).Adj (φ x) jj := by
    rw [← hjj_fix]; exact φ.map_rel_iff.mpr hadj_right
  rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by decide)] at hφ_left hφ_right
  have hr : (φ x).val[0]'(by rw [(φ x).length_val]; omega) = i := by
    have h := congrArg (fun l ↦ l[0]?) hφ_left
    simpa [ii, List.getElem?_eq_getElem (by simp [(φ x).length_val] :
        0 < ((φ x).val.take 1).length)] using h.symm
  have hs : (φ x).val[1]'(by rw [(φ x).length_val]; omega) = j := by
    have h := congrArg (fun l ↦ l[0]?) hφ_right
    simpa [jj, List.getElem?_eq_getElem (by simp [(φ x).length_val] :
        0 < ((φ x).val.drop 1).length)] using h
  apply DeBruijnVertex.ext
  refine List.ext_getElem (by rw [(φ x).length_val, x.length_val]) fun k hk _ ↦ ?_
  rw [(φ x).length_val] at hk
  interval_cases k
  · exact hr
  · exact hs

/-- Surjectivity of `deBruijnPermAutHom α 2` (Lemma 4.11). -/
theorem deBruijnPermAutHom_surjective_two :
    Function.Surjective (deBruijnPermAutHom α 2) := by
  intro φ
  have hloop_img (a : α) :
      ∃ b : α, φ (DeBruijnVertex.mk [a, a] rfl) = DeBruijnVertex.mk [b, b] rfl := by
    have hadj : (deBruijnDigraph α 2).Adj (DeBruijnVertex.mk [a, a] rfl)
        (DeBruijnVertex.mk [a, a] rfl) :=
      (deBruijn_adj_self_dim_two_iff _).mpr ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (deBruijn_adj_self_dim_two_iff _).mp (φ.map_rel_iff.mpr hadj)
    exact ⟨b, hb.symm⟩
  have hloop_symm (a : α) :
      ∃ b : α, φ.symm (DeBruijnVertex.mk [a, a] rfl) = DeBruijnVertex.mk [b, b] rfl := by
    have hadj : (deBruijnDigraph α 2).Adj (DeBruijnVertex.mk [a, a] rfl)
        (DeBruijnVertex.mk [a, a] rfl) :=
      (deBruijn_adj_self_dim_two_iff _).mpr ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (deBruijn_adj_self_dim_two_iff _).mp (φ.symm.map_rel_iff.mpr hadj)
    exact ⟨b, hb.symm⟩
  let f (a : α) : α := (φ (DeBruijnVertex.mk [a, a] rfl)).val[0]'(by simp)
  let g (a : α) : α := (φ.symm (DeBruijnVertex.mk [a, a] rfl)).val[0]'(by simp)
  have hf_mk (a : α) : φ (DeBruijnVertex.mk [a, a] rfl) = DeBruijnVertex.mk [f a, f a] rfl := by
    obtain ⟨b, hb⟩ := hloop_img a
    have hfb : f a = b := by simp [f, hb]
    rw [hfb, hb]
  have hg_mk (a : α) :
      φ.symm (DeBruijnVertex.mk [a, a] rfl) = DeBruijnVertex.mk [g a, g a] rfl := by
    obtain ⟨b, hb⟩ := hloop_symm a
    have hgb : g a = b := by simp [g, hb]
    rw [hgb, hb]
  let σ : Equiv.Perm α :=
    { toFun := f
      invFun := g
      left_inv := fun a ↦ by
        have h := φ.symm_apply_apply (DeBruijnVertex.mk [a, a] rfl)
        rw [hf_mk a, hg_mk (f a)] at h
        exact (List.cons.inj (congrArg DeBruijnVertex.val h)).1
      right_inv := fun a ↦ by
        have h := φ.apply_symm_apply (DeBruijnVertex.mk [a, a] rfl)
        rw [hg_mk a, hf_mk (g a)] at h
        exact (List.cons.inj (congrArg DeBruijnVertex.val h)).1 }
  refine ⟨σ, ?_⟩
  apply ((deBruijnDigraph α 2).isDeterminingSet_iff_eq_of_eqOn _).mp
    isDeterminingSet_loopSet_dim_two
  rintro _ ⟨a, rfl⟩
  apply DeBruijnVertex.ext
  simpa [σ] using (congrArg DeBruijnVertex.val (hf_mk a)).symm

/-- **Lemma 4.11**: `Aut(deBruijnDigraph α 2) ≃* Equiv.Perm α`. -/
noncomputable def deBruijnAutMulEquivTwo (α : Type*) :
    ((deBruijnDigraph α 2).Iso (deBruijnDigraph α 2)) ≃* Equiv.Perm α :=
  (MulEquiv.ofBijective (deBruijnPermAutHom α 2)
    ⟨deBruijnPermAutHom_injective (by decide), deBruijnPermAutHom_surjective_two⟩).symm

end DimTwo

/-! ### 3. Line-Digraph Isomorphism and `Aut(B(d, n)) ≅ Sym(A_d)` (Theorem 4.12) -/

section LineDigraphAndAut

variable {α : Type*}

/-- Canonical digraph isomorphism `deBruijnDigraph α (n + 1) ≃ (deBruijnDigraph α n).lineDigraph`
for `1 ≤ n`: each `(n + 1)`-word `x` corresponds to the directed arc
`(deBruijnPrefix x, deBruijnSuffix x)` in `deBruijnDigraph α n`. -/
def deBruijnSuccIsoLineDigraph (α : Type*) {n : ℕ} (hn : 1 ≤ n) :
    (deBruijnDigraph α (n + 1)).Iso (deBruijnDigraph α n).lineDigraph where
  toFun x :=
    ⟨(DeBruijnVertex.mk (x.val.take n) (by simp [x.length_val]),
      DeBruijnVertex.mk (x.val.drop 1) (by simp [x.length_val])),
     by
       rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn]
       simp only [DeBruijnVertex.val_mk]
       refine List.ext_getElem (by simp [x.length_val]) fun i hi1 _ ↦ ?_
       simp only [List.length_drop, List.length_take, x.length_val] at hi1
       simp⟩
  invFun e :=
    DeBruijnVertex.mk (e.tail.val ++ [e.head.val[n - 1]'(by rw [e.head.length_val]; omega)])
      (by simp [e.tail.length_val])
  left_inv x := by
    apply DeBruijnVertex.ext
    change x.val.take n ++ [(x.val.drop 1)[n - 1]'(by simp [x.length_val]; omega)] = x.val
    refine List.ext_getElem (by simp [x.length_val]) fun k _ hk2 ↦ ?_
    rw [x.length_val] at hk2
    by_cases hk_lt : k < n
    · rw [List.getElem_append_left (by simp [x.length_val]; omega)]
      simp
    · have hk_eq : k = n := by omega
      simp only [hk_eq]
      rw [List.getElem_append_right (by simp [x.length_val])]
      simp only [List.length_take, x.length_val, Nat.le_add_right, min_eq_left, tsub_self,
        List.getElem_cons_zero, List.getElem_drop]
      congr 1
      omega
  right_inv e := by
    apply Digraph.LineVertex.ext
    · simp only [Digraph.LineVertex.tail_mk]
      apply DeBruijnVertex.ext
      simp [e.tail.length_val]
    · simp only [Digraph.LineVertex.head_mk]
      apply DeBruijnVertex.ext
      have hadj := (deBruijnAdj_iff_drop_eq_take hn).mp e.adj
      simp only [DeBruijnVertex.val_mk]
      refine List.ext_getElem (by simp [e.tail.length_val, e.head.length_val]) fun k _ hk2 ↦ ?_
      rw [e.head.length_val] at hk2
      simp only [List.getElem_drop]
      by_cases hk_lt : k < n - 1
      · rw [List.getElem_append_left (by rw [e.tail.length_val]; omega)]
        have hstep := congrArg (fun l ↦ l[k]?) hadj
        simp only [List.getElem?_eq_getElem (by rw [List.length_drop, e.tail.length_val]; omega :
            k < (e.tail.val.drop 1).length),
          List.getElem?_eq_getElem (by rw [List.length_take, e.head.length_val]; omega :
            k < (e.head.val.take (n - 1)).length),
          List.getElem_drop, List.getElem_take, Option.some.injEq] at hstep
        exact hstep
      · have hk_eq : k = n - 1 := by omega
        simp only [hk_eq]
        rw [List.getElem_append_right (by rw [e.tail.length_val]; omega)]
        simp [e.tail.length_val, show 1 + (n - 1) - n = 0 by omega]
  map_rel_iff' := by
    intro x y
    rw [Digraph.lineDigraph_adj, deBruijnDigraph_adj,
      deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n + 1)]
    rw [DeBruijnVertex.ext_iff]
    rfl

/-- Conjugating automorphisms by a digraph isomorphism `φ : D.Iso E` gives a multiplicative group
isomorphism `(D.Iso D) ≃* (E.Iso E)`. -/
def digraphAutCongr {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (D.Iso D) ≃* (E.Iso E) where
  toFun α := (φ.symm.trans α).trans φ
  invFun β := (φ.trans β).trans φ.symm
  left_inv α := RelIso.ext fun v ↦ by simp
  right_inv β := RelIso.ext fun w ↦ by simp
  map_mul' α₁ α₂ := RelIso.ext fun w ↦ by
    change φ (α₁ (α₂ (φ.symm w))) = φ (α₁ (φ.symm (φ (α₂ (φ.symm w)))))
    rw [φ.symm_apply_apply]

/-- Inductive surjectivity step `n → n + 1` (`1 ≤ n`) via `deBruijnSuccIsoLineDigraph` and
`Digraph.lineDigraphAutMulEquiv`. -/
private theorem deBruijnPermAutHom_surjective_succ {n : ℕ} (hn : 1 ≤ n)
    (ih : Function.Surjective (deBruijnPermAutHom α n)) :
    Function.Surjective (deBruijnPermAutHom α (n + 1)) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    have hsrc : ∀ v : DeBruijnVertex α n, ∃ u, (deBruijnDigraph α n).Adj u v := fun v ↦
      ⟨DeBruijnVertex.mk (a₀ :: v.val.take (n - 1)) (by simp [v.length_val]; omega), by
        rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn]; simp⟩
    have hsink : ∀ v : DeBruijnVertex α n, ∃ w, (deBruijnDigraph α n).Adj v w := fun v ↦
      ⟨DeBruijnVertex.mk (v.val.drop 1 ++ [a₀]) (by simp [v.length_val]; omega), by
        rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn]
        simp [v.length_val]⟩
    let iso := deBruijnSuccIsoLineDigraph α hn
    let stepEquiv : ((deBruijnDigraph α n).Iso (deBruijnDigraph α n)) ≃*
        ((deBruijnDigraph α (n + 1)).Iso (deBruijnDigraph α (n + 1))) :=
      (Digraph.lineDigraphAutMulEquiv hsrc hsink).trans (digraphAutCongr iso.symm)
    have hcomm (σ : Equiv.Perm α) :
        stepEquiv (deBruijnPermAutHom α n σ) = deBruijnPermAutHom α (n + 1) σ := by
      apply RelIso.ext
      intro x
      have hstep_eq : stepEquiv (deBruijnPermAutHom α n σ) x =
          iso.symm ((deBruijnDigraph α n).lineDigraphAutHom
            (deBruijnPermAutHom α n σ) (iso x)) := by
        simp [stepEquiv, digraphAutCongr]
      rw [hstep_eq]
      let e' := (deBruijnDigraph α n).lineDigraphAutHom (deBruijnPermAutHom α n σ) (iso x)
      have he_fst : e'.tail.val = (x.val.take n).map σ := rfl
      have he_snd : e'.head.val = (x.val.drop 1).map σ := rfl
      change (iso.symm e') = deBruijnPermAutHom α (n + 1) σ x
      apply DeBruijnVertex.ext
      have hsymm_val : (iso.symm e').val =
          e'.tail.val ++ [e'.head.val[n - 1]'(by rw [e'.head.length_val]; omega)] := rfl
      rw [hsymm_val, deBruijnPermAutHom_apply_val]
      refine List.ext_getElem (by simp [he_fst, x.length_val]) fun k _ hk2 ↦ ?_
      rw [List.length_map, x.length_val] at hk2
      simp only [List.getElem_map]
      by_cases hk_lt : k < n
      · rw [List.getElem_append_left (by simp [he_fst, x.length_val]; omega)]
        simp [he_fst]
      · have hk_eq : k = n := by omega
        simp only [hk_eq]
        rw [List.getElem_append_right (by simp [he_fst, x.length_val])]
        simp only [he_fst, List.length_map, List.length_take, x.length_val, Nat.le_add_right,
          min_eq_left, tsub_self, List.getElem_cons_zero]
        have hsnd_get : e'.head.val[n - 1]'(by rw [e'.head.length_val]; omega) =
            σ (x.val[n]'(by rw [x.length_val]; omega)) := by
          simp only [he_snd, List.getElem_map, List.getElem_drop]
          congr 2
          omega
        exact hsnd_get
    intro ψ
    obtain ⟨σ, hσ⟩ := ih (stepEquiv.symm ψ)
    refine ⟨σ, ?_⟩
    rw [← hcomm σ, hσ, stepEquiv.apply_symm_apply]
  · rw [not_nonempty_iff] at hne
    have hempty : IsEmpty (DeBruijnVertex α (n + 1)) :=
      ⟨fun x ↦ hne.false (x.val[0]'(by rw [x.length_val]; omega))⟩
    intro ψ
    exact ⟨1, RelIso.ext fun x ↦ (hempty.false x).elim⟩

/-- Surjectivity of `deBruijnPermAutHom α n` for every `1 ≤ n` (covering `n = 1` directly and all
`n ≥ 2` by line-digraph induction from Lemma 4.11). -/
theorem deBruijnPermAutHom_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (deBruijnPermAutHom α n) := by
  rcases n with _ | k
  · omega
  · induction k with
    | zero =>
      intro φ
      let e1 : α ≃ DeBruijnVertex α 1 :=
        { toFun := fun a ↦ DeBruijnVertex.mk [a] rfl
          invFun := fun x ↦ x.val[0]'(by rw [x.length_val]; omega)
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by
            apply DeBruijnVertex.ext
            refine List.ext_getElem (by simp [x.length_val]) fun i hi _ ↦ ?_
            have hi0 : i = 0 := by rw [DeBruijnVertex.val_mk, List.length_singleton] at hi; omega
            subst hi0; rfl }
      refine ⟨(e1.trans φ.toEquiv).trans e1.symm, ?_⟩
      apply RelIso.ext
      intro x
      obtain ⟨a, rfl⟩ := e1.surjective x
      have heq : e1 (e1.symm (φ (e1 a))) = φ (e1 a) := e1.apply_symm_apply (φ (e1 a))
      exact heq
    | succ k ih =>
      rcases k with _ | k'
      · exact deBruijnPermAutHom_surjective_two
      · exact deBruijnPermAutHom_surjective_succ (by omega) (ih (by omega))

/-- **Theorem 4.12** (generalized to all `1 ≤ n`): the automorphism group of `deBruijnDigraph α n`
is canonically isomorphic to `Equiv.Perm α` via coordinatewise letter permutation. -/
noncomputable def deBruijnAutMulEquiv (α : Type*) {n : ℕ} (hn : 1 ≤ n) :
    ((deBruijnDigraph α n).Iso (deBruijnDigraph α n)) ≃* Equiv.Perm α :=
  (MulEquiv.ofBijective (deBruijnPermAutHom α n)
    ⟨deBruijnPermAutHom_injective hn, deBruijnPermAutHom_surjective hn⟩).symm

/-- Specialization of `deBruijnAutMulEquiv` to dimensions `2 ≤ n`. -/
noncomputable def deBruijnAutMulEquivOfTwoLe (α : Type*) {n : ℕ} (hn : 2 ≤ n) :
    ((deBruijnDigraph α n).Iso (deBruijnDigraph α n)) ≃* Equiv.Perm α :=
  deBruijnAutMulEquiv α (by omega)

end LineDigraphAndAut

/-! ### 4. Determining Sets, Figure 4 (`B(2, 3)`), and Determining Number (Corollary 4.13) -/

section DeterminingNumber

/-- An automorphism `deBruijnPermAutHom α n σ` fixes `S : Set (DeBruijnVertex α n)` pointwise if
and only if `σ` fixes every letter occurring in any word of `S`. -/
theorem deBruijnPermAutHom_fixes_iff {α : Type*} {n : ℕ} (σ : Equiv.Perm α)
    (S : Set (DeBruijnVertex α n)) :
    (∀ s ∈ S, deBruijnPermAutHom α n σ s = s) ↔ ∀ s ∈ S, ∀ a ∈ s.val, σ a = a := by
  refine ⟨fun h s hs a ha ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hv := congrArg
      (fun z ↦ z.val[i]'(by rw [z.length_val]; rw [s.length_val] at hi; exact hi)) (h s hs)
    simpa using hv
  · apply DeBruijnVertex.ext
    simp only [deBruijnPermAutHom_apply_val]
    refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
    simp only [List.getElem_map]
    exact h s hs _ (List.getElem_mem hi2)

/-- Characterization of determining sets in `deBruijnDigraph α n` (`1 ≤ n`): `S` is a determining
set if and only if at most one letter of `α` fails to appear in the words of `S`. -/
theorem isDeterminingSet_deBruijn_iff_omits_le_one {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (S : Set (DeBruijnVertex α n)) :
    (deBruijnDigraph α n).IsDeterminingSet S ↔
      ∀ a b : α, (∀ s ∈ S, a ∉ s.val) → (∀ s ∈ S, b ∉ s.val) → a = b := by
  classical
  constructor
  · intro hdet a b ha hb
    by_contra hab
    let σ := Equiv.swap a b
    have hfix : ∀ s ∈ S, deBruijnPermAutHom α n σ s = s := by
      rw [deBruijnPermAutHom_fixes_iff]
      intro s hs c hc
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha s hs (h ▸ hc)) (fun h ↦ hb s hs (h ▸ hc))
    have hid := hdet (deBruijnPermAutHom α n σ) hfix
    have hσ1 : σ = 1 := deBruijnPermAutHom_injective hn (hid.trans (map_one _).symm)
    have hba : σ a = a := DFunLike.congr_fun hσ1 a
    rw [Equiv.swap_apply_left] at hba
    exact hab hba.symm
  · intro homit φ hfix
    obtain ⟨σ, rfl⟩ := deBruijnPermAutHom_surjective hn φ
    have hfix_letters := (deBruijnPermAutHom_fixes_iff σ S).mp hfix
    have hσ1 : σ = 1 := by
      ext a
      by_cases ha : ∃ s ∈ S, a ∈ s.val
      · obtain ⟨s, hs, has⟩ := ha
        exact hfix_letters s hs a has
      · push Not at ha
        have hσa : ∀ s ∈ S, σ a ∉ s.val := by
          intro s hs hmem
          have hfix_sa := hfix_letters s hs (σ a) hmem
          exact ha s hs (σ.injective hfix_sa ▸ hmem)
        exact homit (σ a) a hσa ha
    rw [hσ1, map_one]
    rfl

/-- **Figure 4**: the singleton `{000}` is a determining set of
`deBruijnDigraph (Fin 2) 3`. -/
def fig4DetSetFinTwoThree : Finset (DeBruijnVertex (Fin 2) 3) :=
  {DeBruijnVertex.mk [0, 0, 0] rfl}

/-- `{000}` is a determining set of `deBruijnDigraph (Fin 2) 3`. -/
theorem isDeterminingSet_fig4FinTwoThree :
    (deBruijnDigraph (Fin 2) 3).IsDeterminingSet (fig4DetSetFinTwoThree : Set _) := by
  rw [isDeterminingSet_deBruijn_iff_omits_le_one (by decide)]
  intro a b ha hb
  have ha1 : a ≠ 0 := fun h ↦ ha (DeBruijnVertex.mk [0, 0, 0] rfl)
    (by simp [fig4DetSetFinTwoThree]) (by simp [h])
  have hb1 : b ≠ 0 := fun h ↦ hb (DeBruijnVertex.mk [0, 0, 0] rfl)
    (by simp [fig4DetSetFinTwoThree]) (by simp [h])
  fin_cases a <;> fin_cases b <;> simp_all

/-- `(deBruijnDigraph (Fin 2) 3).determiningNum = 1` (Figure 4). -/
theorem determiningNum_deBruijn_fin_two_three :
    (deBruijnDigraph (Fin 2) 3).determiningNum = 1 := by
  refine le_antisymm ?_ ?_
  · exact (Digraph.determiningNum_le_of_isDeterminingSet isDeterminingSet_fig4FinTwoThree).trans_eq
      rfl
  · by_contra hlt
    have h0 : (deBruijnDigraph (Fin 2) 3).determiningNum = 0 := by omega
    rw [Digraph.determiningNum_eq_zero_iff] at h0
    have hne : deBruijnPermAutHom (Fin 2) 3 (Equiv.swap 0 1) ≠ 1 := by
      intro heq
      have h1 := deBruijnPermAutHom_injective (α := Fin 2) (n := 3) (by decide)
        (heq.trans (map_one _).symm)
      have h01 := DFunLike.congr_fun h1 0
      simp at h01
    exact hne (Subsingleton.elim _ _)

/-- **Corollary 4.13**: for any nonempty finite alphabet `α`
(`1 ≤ Fintype.card α`) and dimension `1 ≤ n`,
`(deBruijnDigraph α n).determiningNum = (Fintype.card α - 1 + n - 1) / n` (`⌈(d - 1) / n⌉`). -/
theorem determiningNum_deBruijnDigraph {α : Type*} [Fintype α] {n : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card α) :
    (deBruijnDigraph α n).determiningNum = (Fintype.card α - 1 + n - 1) / n := by
  classical
  let d := Fintype.card α
  let e : Fin d ≃ α := (Fintype.equivFin α).symm
  let m := (d - 1 + n - 1) / n
  change (deBruijnDigraph α n).determiningNum = m
  refine le_antisymm ?_ ?_
  · by_cases hd1 : d = 1
    · have hm0 : m = 0 := Nat.div_eq_of_lt (by simp [d, hd1]; omega)
      rw [hm0]
      refine (Digraph.determiningNum_le_of_isDeterminingSet (S := ∅) ?_).trans_eq Finset.card_empty
      rw [Finset.coe_empty, isDeterminingSet_deBruijn_iff_omits_le_one hn]
      intro a b _ _
      have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim a b
    · have hd2 : 2 ≤ d := by omega
      let mkWord (k : Fin m) : DeBruijnVertex α n :=
        (DeBruijnVertex.equivTuple α n).symm fun i ↦
          e ⟨min (k.1 * n + i.1) (d - 2), by omega⟩
      let S : Finset (DeBruijnVertex α n) := Finset.univ.image mkWord
      have hcard_le : S.card ≤ m := Finset.card_image_le.trans (by simp)
      refine (Digraph.determiningNum_le_of_isDeterminingSet (S := S) ?_).trans hcard_le
      rw [isDeterminingSet_deBruijn_iff_omits_le_one hn]
      have hcov (r : ℕ) (hr : r < d - 1) :
          ∃ s ∈ (S : Set (DeBruijnVertex α n)), e ⟨r, by omega⟩ ∈ s.val := by
        let k : ℕ := r / n
        let i : ℕ := r % n
        have hk_lt : k < m := by
          let N := d - 1 + n - 1
          change r / n < m
          refine Nat.div_lt_of_lt_mul ?_
          have hdiv : n * m + N % n = N := Nat.div_add_mod N n
          have hmod : N % n < n := Nat.mod_lt N (by omega)
          have hsub : r + n ≤ N + 1 := by simp only [N]; omega
          omega
        have hi_lt : i < n := Nat.mod_lt r (by omega)
        refine ⟨mkWord ⟨k, hk_lt⟩,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        have hget : (mkWord ⟨k, hk_lt⟩).val[i]'(by rw [(mkWord _).length_val]; exact hi_lt) =
            e ⟨r, by omega⟩ := by
          simp only [mkWord, DeBruijnVertex.equivTuple_symm_apply, DeBruijnVertex.val_mk,
            List.getElem_ofFn]
          congr 1
          ext
          simp only [k, i]
          have hr_eq : r / n * n + r % n = r := by
            have hd_eq := Nat.div_add_mod r n
            linarith
          rw [hr_eq, min_eq_left (by omega)]
        rw [← hget]
        exact List.getElem_mem _
      intro a b ha hb
      have ha_idx : (e.symm a).1 = d - 1 := by
        by_contra hne_last
        obtain ⟨s, hs, hmem⟩ := hcov (e.symm a).1 (by omega)
        simp only [Fin.eta, Equiv.apply_symm_apply] at hmem
        exact ha s hs hmem
      have hb_idx : (e.symm b).1 = d - 1 := by
        by_contra hne_last
        obtain ⟨s, hs, hmem⟩ := hcov (e.symm b).1 (by omega)
        simp only [Fin.eta, Equiv.apply_symm_apply] at hmem
        exact hb s hs hmem
      exact e.symm.injective (Fin.ext (ha_idx.trans hb_idx.symm))
  · refine Digraph.le_determiningNum_of_forall_le fun S hS ↦ ?_
    rw [isDeterminingSet_deBruijn_iff_omits_le_one hn] at hS
    let used : Finset α := S.biUnion fun s ↦ s.val.toFinset
    have hused_le : used.card ≤ S.card * n := by
      refine Finset.card_biUnion_le.trans ?_
      have hword : ∀ s ∈ S, s.val.toFinset.card ≤ n := fun s _ ↦
        (List.toFinset_card_le s.val).trans_eq s.length_val
      exact (Finset.sum_le_sum hword).trans_eq (by simp)
    have hcompl_le : ((Finset.univ : Finset α) \ used).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      have ha' : ∀ s ∈ (S : Set (DeBruijnVertex α n)), a ∉ s.val := fun s hs hmem ↦
        (Finset.mem_sdiff.mp ha).2
          (Finset.mem_biUnion.mpr ⟨s, Finset.mem_coe.mp hs, List.mem_toFinset.mpr hmem⟩)
      have hb' : ∀ s ∈ (S : Set (DeBruijnVertex α n)), b ∉ s.val := fun s hs hmem ↦
        (Finset.mem_sdiff.mp hb).2
          (Finset.mem_biUnion.mpr ⟨s, Finset.mem_coe.mp hs, List.mem_toFinset.mpr hmem⟩)
      exact hS a b ha' hb'
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
    rw [Finset.card_univ] at hpart
    have hd_sub_le : d - 1 ≤ n * S.card := by
      calc d - 1 ≤ used.card := by omega
        _ ≤ S.card * n := hused_le
        _ = n * S.card := Nat.mul_comm _ _
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < n)).mpr (by omega)

end DeterminingNumber

end Papers.arxiv_1412_5842
