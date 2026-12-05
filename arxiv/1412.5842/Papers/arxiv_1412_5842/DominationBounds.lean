module

public import Papers.arxiv_1412_5842.IdentifyingLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Distance Domination Bounds on Directed De Bruijn Graphs

This module formalizes Section 4.1 (`\label{Dominating}`, lines 451–521) of Debra Boutin,
Victoria Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`, directly on `deBruijnDigraph`:

1. **Exact `1`-domination number (Theorem 4.2)**:
   - Base-`d` most-significant-digit equivalence `deBruijnMsbEquiv d n : DeBruijnVertex (Fin d) n ≃
     Fin (d ^ n)` (`1 ≤ d`) and the consecutive base-`d` block `oneDomSet d n` (`2 ≤ d`,
     `1 ≤ n`) starting at `m = ∑_{k=1}^{⌊n/2⌋} d^{n - 2k}` of length
     `⌈d^n / (d + 1)⌉ = (d ^ n + d) / (d + 1)`.
   - Every closed `1`-out-ball in `deBruijnDigraph α n` (`1 ≤ n`) has cardinality at most `d + 1`,
     giving `(d ^ n + d) / (d + 1) ≤ (deBruijnDigraph α n).distDomNum 1`, and `oneDomSet d n`
     attains this bound: `(deBruijnDigraph (Fin d) n).distDomNum 1 = (d ^ n + d) / (d + 1)`
     (`distDomNum_one_deBruijnDigraph`).
2. **Upper bound construction for `t`-dominating sets (Theorem 4.3)**:
   - `tDomSet d n t = S ∪ {0^n}` (`1 ≤ d`), where `S` consists of strings starting with
     `k(t + 1) - 1` zeros (`1 ≤ k`) followed by a nonzero letter, is a `t`-dominating set of
     `deBruijnDigraph (Fin d) n` (`isDistDominatingSet_tDomSet`) of cardinality
     `1 + ∑ i ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - i * (t + 1)) * (d - 1)` (`card_tDomSet`),
     which over `ℝ` (`2 ≤ d`) equals
     `1 + (d : ℝ) ^ ((n : ℤ) - t - 1) * (d - 1) *
       ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (n / (t + 1) : ℤ)))) / (1 - (d : ℝ) ^ (-(t + 1 : ℤ))))`
     (`card_tDomSet_real`).
3. **Packing lower bound for `t`-dominating sets (Theorem 4.4)**:
   - Constructing pairwise `t`-in-ball-disjoint words `w ⊕ b ⊕ 0^{j(t+1)-1}` (plus `0^n` when
     `n % (t + 1) = t`) proves `(if n % (t + 1) = t then 1 else 0) +
       ∑ j ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - j * (t + 1)) * (d - 1) ≤
       (deBruijnDigraph α n).distDomNum t` (`distDomNum_deBruijn_ge_nat`,
     `distDomNum_deBruijn_ge_real`), matching Theorem 4.3 with equality whenever `n % (t + 1) = t`
     (`distDomNum_deBruijn_eq_of_mod_eq`).

## Main declarations

- `deBruijnIsoOfEquiv`, `deBruijnMsbEquiv`, `oneDomStart`, `oneDomSet`, `card_oneDomSet`,
  `isDistDominatingSet_oneDomSet`, `distDomNum_one_deBruijnDigraph`
- `tDomSet`, `mem_tDomSet_iff`, `isDistDominatingSet_tDomSet`, `card_tDomSet`, `card_tDomSet_real`
- `distDomNum_deBruijn_ge_nat`, `distDomNum_deBruijn_ge_real`, `distDomNum_deBruijn_eq_of_mod_eq`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 4.2 (`\label{domexact}`, lines 458–470): `oneDomStart`, `oneDomSet`,
    `isDistDominatingSet_oneDomSet`, `distDomNum_one_deBruijnDigraph`.
  - Theorem 4.3 (lines 475–498): `tDomSet`, `isDistDominatingSet_tDomSet`, `card_tDomSet`,
    `card_tDomSet_real`.
  - Theorem 4.4 (lines 502–521): `distDomNum_deBruijn_ge_nat`, `distDomNum_deBruijn_ge_real`,
    `distDomNum_deBruijn_eq_of_mod_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

/-! ### 1. Exact `1`-Domination Number of `B(d, n)` (Theorem 4.2) -/

section OneDomination

/-- Digraph isomorphism between `deBruijnDigraph α n` and `deBruijnDigraph β n` induced by an
alphabet equivalence `e : α ≃ β`. -/
def deBruijnIsoOfEquiv {α β : Type*} (e : α ≃ β) (n : ℕ) :
    (deBruijnDigraph α n).Iso (deBruijnDigraph β n) where
  toFun x := DeBruijnVertex.mk (x.val.map e) (by simp [x.length_val])
  invFun y := DeBruijnVertex.mk (y.val.map e.symm) (by simp [y.length_val])
  left_inv x := by apply DeBruijnVertex.ext; simp [List.map_map]
  right_inv y := by apply DeBruijnVertex.ext; simp [List.map_map]
  map_rel_iff' := by
    intro u v
    rcases n with _ | n'
    · have hu0 : u.val = [] := List.length_eq_zero_iff.mp u.length_val
      simp [deBruijnDigraph_adj, deBruijnAdj_iff, hu0]
    · have hn1 : 1 ≤ n' + 1 := Nat.succ_pos n'
      simp only [Equiv.coe_fn_mk, deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn1,
        DeBruijnVertex.val_mk, ← List.map_drop, ← List.map_take]
      exact (List.map_injective_iff.mpr e.injective).eq_iff

/-- Most-significant-digit base-`d` valuation of a word `w : List (Fin d)`:
`msbVal [] = 0` and `msbVal (a :: w) = a * d ^ w.length + msbVal w`. -/
def listMsbVal {d : ℕ} : List (Fin d) → ℕ
  | [] => 0
  | a :: w => a.1 * d ^ w.length + listMsbVal w

private lemma listMsbVal_lt {d : ℕ} : ∀ w : List (Fin d), 1 ≤ d → listMsbVal w < d ^ w.length
  | [], _ => by simp [listMsbVal]
  | a :: w, hd => by
    have ih := listMsbVal_lt w hd
    have ha : a.1 + 1 ≤ d := a.2
    calc listMsbVal (a :: w) = a.1 * d ^ w.length + listMsbVal w := rfl
      _ < a.1 * d ^ w.length + d ^ w.length := Nat.add_lt_add_left ih _
      _ = (a.1 + 1) * d ^ w.length := by ring
      _ ≤ d * d ^ w.length := Nat.mul_le_mul_right _ ha
      _ = d ^ (a :: w).length := by simp [pow_succ']

private lemma listMsbVal_append {d : ℕ} (u v : List (Fin d)) :
    listMsbVal (u ++ v) = listMsbVal u * d ^ v.length + listMsbVal v := by
  induction u with
  | nil => simp [listMsbVal]
  | cons a u ih =>
    simp only [List.cons_append, listMsbVal, List.length_append, ih, pow_add]
    ring

/-- Inverse base-`d` expansion sending `m < d ^ n` (`1 ≤ d`) to its length-`n` word in `Fin d`. -/
def listOfMsb (d : ℕ) (hd : 1 ≤ d) : ∀ (n : ℕ), Fin (d ^ n) → List (Fin d)
  | 0, _ => []
  | n + 1, m =>
    have hpow : 0 < d ^ n := Nat.pow_pos (by omega)
    have hdiv : m.1 / d ^ n < d := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      simpa [pow_succ'] using m.2
    ⟨m.1 / d ^ n, hdiv⟩ :: listOfMsb d hd n ⟨m.1 % d ^ n, Nat.mod_lt _ hpow⟩

private lemma length_listOfMsb {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ) (m : Fin (d ^ n)), (listOfMsb d hd n m).length = n
  | 0, _ => rfl
  | n + 1, m => by simp [listOfMsb, length_listOfMsb hd n]

private lemma listMsbVal_listOfMsb {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ) (m : Fin (d ^ n)), listMsbVal (listOfMsb d hd n m) = m.1
  | 0, m => by
    have hm : m.1 < 1 := by simpa using m.2
    simp [listOfMsb, listMsbVal]; omega
  | n + 1, m => by
    simp only [listOfMsb, listMsbVal, length_listOfMsb, listMsbVal_listOfMsb hd n]
    have h := Nat.div_add_mod m.1 (d ^ n)
    linarith

private lemma listOfMsb_listMsbVal {d : ℕ} (hd : 1 ≤ d) :
    ∀ (w : List (Fin d)),
      listOfMsb d hd w.length ⟨listMsbVal w, listMsbVal_lt w hd⟩ = w
  | [] => rfl
  | a :: w => by
    have hpow : 0 < d ^ w.length := Nat.pow_pos (by omega)
    have hlt : listMsbVal w < d ^ w.length := listMsbVal_lt w hd
    have hdiv : (a.1 * d ^ w.length + listMsbVal w) / d ^ w.length = a.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (a.1 * d ^ w.length + listMsbVal w) % d ^ w.length = listMsbVal w := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    simp only [List.length_cons, listMsbVal, listOfMsb]
    congr 1
    · ext; exact hdiv
    · have hfin : (⟨(a.1 * d ^ w.length + listMsbVal w) % d ^ w.length,
          Nat.mod_lt _ hpow⟩ : Fin (d ^ w.length)) = ⟨listMsbVal w, hlt⟩ := Fin.ext hmod
      rw [hfin]
      exact listOfMsb_listMsbVal hd w

/-- Most-significant-digit base-`d` equivalence `DeBruijnVertex (Fin d) n ≃ Fin (d ^ n)` for
`1 ≤ d`. -/
def deBruijnMsbEquiv {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    DeBruijnVertex (Fin d) n ≃ Fin (d ^ n) where
  toFun x := ⟨listMsbVal x.val, by
    have h := listMsbVal_lt x.val hd
    rw [x.length_val] at h
    exact h⟩
  invFun m := DeBruijnVertex.mk (listOfMsb d hd n m) (by exact length_listOfMsb hd n m)
  left_inv x := by
    apply DeBruijnVertex.ext
    simp only [DeBruijnVertex.val_mk]
    rcases x with ⟨w, rfl⟩
    exact listOfMsb_listMsbVal hd w
  right_inv m := by exact Fin.ext (listMsbVal_listOfMsb hd n m)

@[simp]
theorem deBruijnMsbEquiv_apply_val {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (x : DeBruijnVertex (Fin d) n) :
    (deBruijnMsbEquiv hd n x).1 = listMsbVal x.val := rfl

private lemma listMsbVal_take_pred_eq_div {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (x : DeBruijnVertex (Fin d) n) :
    listMsbVal (x.val.take (n - 1)) = listMsbVal x.val / d := by
  have hsplit : x.val = x.val.take (n - 1) ++ [x.val[n - 1]'(by rw [x.length_val]; omega)] := by
    have h1 := (List.take_append_drop (n - 1) x.val).symm
    have h2 : x.val.drop (n - 1) = [x.val[n - 1]'(by rw [x.length_val]; omega)] := by
      rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega),
        List.drop_eq_nil_of_le (by rw [x.length_val]; omega)]
    exact h1.trans (congrArg _ h2)
  have hval := congrArg listMsbVal hsplit
  rw [listMsbVal_append] at hval
  simp only [List.length_singleton, List.length_nil, pow_zero, pow_one, listMsbVal, mul_one,
    add_zero] at hval
  have hr : (x.val[n - 1]'(by rw [x.length_val]; omega)).1 < d := (x.val[n - 1]'_).2
  rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < d),
    Nat.div_eq_of_lt hr, zero_add]

/-- The starting base-`d` integer `m = ∑_{k=1}^{⌊n/2⌋} d^{n - 2k}` used in the exact
`1`-dominating construction of Theorem 4.2. -/
def oneDomStart (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => d ^ n + oneDomStart d n

private lemma oneDomStart_mul_sq_sub_one {d : ℕ} (hd : 1 ≤ d) :
    ∀ n : ℕ,
      (d ^ 2 - 1) * oneDomStart d n + (if Even n then 1 else d) = d ^ n
  | 0 => by simp [oneDomStart]
  | 1 => by simp [oneDomStart]
  | n + 2 => by
    have ih := oneDomStart_mul_sq_sub_one hd n
    have heven : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    simp only [oneDomStart, heven]
    have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (by omega)
    zify [hd1] at ih ⊢
    by_cases hn_ev : Even n
    · simp only [hn_ev, ↓reduceIte] at ih ⊢
      calc ((d : ℤ) ^ 2 - 1) * (↑(d ^ n) + ↑(oneDomStart d n)) + 1
          = ((d : ℤ) ^ 2 - 1) * (d : ℤ) ^ n +
              (((d : ℤ) ^ 2 - 1) * ↑(oneDomStart d n) + 1) := by push_cast; ring
        _ = ((d : ℤ) ^ 2 - 1) * (d : ℤ) ^ n + (d : ℤ) ^ n := by rw [ih]
        _ = (d : ℤ) ^ (n + 2) := by ring
    · simp only [hn_ev, ↓reduceIte] at ih ⊢
      calc ((d : ℤ) ^ 2 - 1) * (↑(d ^ n) + ↑(oneDomStart d n)) + (d : ℤ)
          = ((d : ℤ) ^ 2 - 1) * (d : ℤ) ^ n +
              (((d : ℤ) ^ 2 - 1) * ↑(oneDomStart d n) + (d : ℤ)) := by push_cast; ring
        _ = ((d : ℤ) ^ 2 - 1) * (d : ℤ) ^ n + (d : ℤ) ^ n := by rw [ih]
        _ = (d : ℤ) ^ (n + 2) := by ring

private lemma oneDomStart_add_ceil_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    oneDomStart d n + (d ^ n + d) / (d + 1) ≤ d ^ n := by
  have hid := oneDomStart_mul_sq_sub_one (by omega : 1 ≤ d) n
  have hsq : d ^ 2 - 1 = (d - 1) * (d + 1) := by
    zify [show 1 ≤ d ^ 2 by nlinarith, show 1 ≤ d by omega]; ring
  rw [hsq] at hid
  have hm_bound : (d + 1) * oneDomStart d n + 1 ≤ d ^ n := by
    have hd1 : 1 ≤ d - 1 := by omega
    have hrem : 1 ≤ (if Even n then 1 else d) := by split_ifs <;> omega
    have hle : 1 * ((d + 1) * oneDomStart d n) ≤ (d - 1) * ((d + 1) * oneDomStart d n) :=
      Nat.mul_le_mul_right _ hd1
    linarith
  have hc_bound : (d + 1) * ((d ^ n + d) / (d + 1)) ≤ d ^ n + d := Nat.mul_div_le _ _
  have hmul : (d + 1) * (oneDomStart d n + (d ^ n + d) / (d + 1)) < (d + 1) * (d ^ n + 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [oneDomStart, pow_one, zero_add]
      have hc1 : (d + d) / (d + 1) = 1 := by
        refine le_antisymm ?_ ?_
        · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      rw [hc1]; nlinarith
    · have hpow_ge : d ^ 2 ≤ d ^ n := Nat.pow_le_pow_right (by omega) hn2
      have h1_pow : 1 ≤ d ^ n := Nat.one_le_pow n d (by omega)
      have hrem : 1 ≤ (if Even n then 1 else d) := by split_ifs <;> omega
      have hdm : (d - 1) * (d + 1) * oneDomStart d n ≤ d ^ n - 1 := by omega
      have hge1 : 1 ≤ oneDomStart d n := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        simp only [oneDomStart]
        have : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
        omega
      by_cases hd2 : d = 2
      · subst hd2
        linarith
      · have hd3 : 3 ≤ d := by omega
        have h2m : 2 * ((d + 1) * oneDomStart d n) ≤ (d - 1) * (d + 1) * oneDomStart d n := by
          calc 2 * ((d + 1) * oneDomStart d n)
              ≤ (d - 1) * ((d + 1) * oneDomStart d n) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (d - 1) * (d + 1) * oneDomStart d n := by ring
        nlinarith
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega : 0 < d + 1)).mp hmul)

/-- The consecutive base-`d` `1`-dominating set `S = {X_i | m ≤ i < m + ⌈d^n / (d + 1)⌉}` in
`deBruijnDigraph (Fin d) n` (`2 ≤ d`, `1 ≤ n`) from Theorem 4.2. -/
def oneDomSet (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) : Finset (DeBruijnVertex (Fin d) n) :=
  (Finset.Ico (oneDomStart d n) (oneDomStart d n + (d ^ n + d) / (d + 1))).attach.map
    { toFun := fun i ↦
        (deBruijnMsbEquiv (by omega : 1 ≤ d) n).symm
          ⟨i.1, by
            exact lt_of_lt_of_le (Finset.mem_Ico.mp i.2).2 (oneDomStart_add_ceil_le hd hn)⟩
      inj' := fun i j hij ↦ by
        have h := (deBruijnMsbEquiv (by omega : 1 ≤ d) n).symm.injective hij
        exact Subtype.ext (Fin.ext_iff.mp h) }

/-- `oneDomSet d n` has exact cardinality `(d ^ n + d) / (d + 1) = ⌈d^n / (d + 1)⌉`. -/
theorem card_oneDomSet {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (oneDomSet d n hd hn).card = (d ^ n + d) / (d + 1) := by
  simp [oneDomSet]

private lemma mem_oneDomSet_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {x : DeBruijnVertex (Fin d) n} :
    x ∈ oneDomSet d n hd hn ↔
      oneDomStart d n ≤ listMsbVal x.val ∧
        listMsbVal x.val < oneDomStart d n + (d ^ n + d) / (d + 1) := by
  simp only [oneDomSet, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have hlt : i < d ^ n :=
      lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (oneDomStart_add_ceil_le hd hn)
    have hval :
        listMsbVal ((deBruijnMsbEquiv (by omega : 1 ≤ d) n).symm ⟨i, hlt⟩).val = i :=
      congrArg Fin.val ((deBruijnMsbEquiv (by omega : 1 ≤ d) n).apply_symm_apply ⟨i, hlt⟩)
    change oneDomStart d n ≤
        listMsbVal ((deBruijnMsbEquiv (by omega : 1 ≤ d) n).symm ⟨i, hlt⟩).val ∧
      listMsbVal ((deBruijnMsbEquiv (by omega : 1 ≤ d) n).symm ⟨i, hlt⟩).val <
        oneDomStart d n + (d ^ n + d) / (d + 1)
    rw [hval]
    exact Finset.mem_Ico.mp hi
  · intro ⟨hlo, hhi⟩
    refine ⟨⟨listMsbVal x.val, Finset.mem_Ico.mpr ⟨hlo, hhi⟩⟩, ?_⟩
    exact (deBruijnMsbEquiv (by omega : 1 ≤ d) n).symm_apply_apply x

/-- `oneDomSet d n` is a `1`-dominating set of `deBruijnDigraph (Fin d) n` (`2 ≤ d`, `1 ≤ n`). -/
theorem isDistDominatingSet_oneDomSet {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijnDigraph (Fin d) n).IsDistDominatingSet 1 (oneDomSet d n hd hn : Set _) := by
  intro x
  let X := listMsbVal x.val
  let m := oneDomStart d n
  let c := (d ^ n + d) / (d + 1)
  have hid := oneDomStart_mul_sq_sub_one (by omega : 1 ≤ d) n
  have hsq : d ^ 2 - 1 = (d - 1) * (d + 1) := by
    zify [show 1 ≤ d ^ 2 by nlinarith, show 1 ≤ d by omega]; ring
  rw [hsq] at hid
  by_cases hx_mem : m ≤ X ∧ X < m + c
  · exact ⟨x, (deBruijnDigraph (Fin d) n).self_mem_inBall 1 x,
      Finset.mem_coe.mpr ((mem_oneDomSet_iff hd hn).mpr hx_mem)⟩
  · have hX_lt : X < d ^ n := x.length_val ▸ listMsbVal_lt x.val (by omega)
    let pref := x.val.take (n - 1)
    have hpref_len : pref.length = n - 1 := by simp [pref, x.length_val]
    have hpref_val : listMsbVal pref = X / d := listMsbVal_take_pred_eq_div (by omega) hn x
    have hpred_adj (a : Fin d) :
        (deBruijnDigraph (Fin d) n).Adj
          (DeBruijnVertex.mk (a :: pref) (by simp [hpref_len]; omega)) x := by
      rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn]
      simp [pref]
    have hpred_val (a : Fin d) :
        listMsbVal
          (DeBruijnVertex.mk (a :: pref) (by simp [hpref_len]; omega) :
            DeBruijnVertex (Fin d) n).val =
          a.1 * d ^ (n - 1) + X / d := by
      simp [listMsbVal, hpref_len, hpref_val]
    -- Key recursive relation: d * d^(n-1) = d^n = (d^2 - 1) * m + (if Even n then 1 else d)!
    have hd_pow : d * d ^ (n - 1) = d ^ n := by
      conv_rhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hc_lower : d ^ n ≤ (d + 1) * c := by
      have hdiv := Nat.div_add_mod (d ^ n + d) (d + 1)
      have hmod : (d ^ n + d) % (d + 1) < d + 1 := Nat.mod_lt _ (by omega)
      dsimp [c] at *
      omega
    by_cases hlt_m : X < m
    · -- Predecessor with first digit a = 1: value is d^(n-1) + X / d
      let u : DeBruijnVertex (Fin d) n :=
        DeBruijnVertex.mk (⟨1, hd⟩ :: pref) (by simp [hpref_len]; omega)
      refine ⟨u, ?_, Finset.mem_coe.mpr ((mem_oneDomSet_iff hd hn).mpr ?_)⟩
      · rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff]
        exact Or.inr (hpred_adj ⟨1, hd⟩)
      · rw [hpred_val]
        simp only [one_mul]
        have hm_le_pow : m ≤ d ^ (n - 1) := by
          have h1 : d * m ≤ (d - 1) * (d + 1) * m := by
            have hd_le : d ≤ (d - 1) * (d + 1) := by
              zify [show 1 ≤ d by omega]; nlinarith
            exact Nat.mul_le_mul_right m hd_le
          have h2 : d * m ≤ d * d ^ (n - 1) := by dsimp [m] at *; omega
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
        refine ⟨by omega, ?_⟩
        have hXd : d * (X / d) ≤ m - 1 := by
          have := Nat.mul_div_le X d
          omega
        have hr_le : (if Even n then 1 else d) ≤ d := by split_ifs <;> omega
        have hmul_ineq : d * (d + 1) * (d ^ (n - 1) + X / d) < d * (d + 1) * (m + c) := by
          have h1 : d * d ^ (n - 1) ≤ (d - 1) * (d + 1) * m + d := by dsimp [m]; omega
          have h2 : d * (X / d) + 1 ≤ m := by omega
          have hm1 : 1 ≤ m := by omega
          dsimp [m] at *
          zify [hm1] at hXd
          zify [show 1 ≤ d by omega] at hid
          zify at hr_le hc_lower hd_pow ⊢
          nlinarith
        exact (Nat.mul_lt_mul_left (by positivity : 0 < d * (d + 1))).mp hmul_ineq
    · -- Otherwise X >= m + c; predecessor with first digit a = 0 has value X / d
      have hge_mc : m + c ≤ X := by omega
      let u : DeBruijnVertex (Fin d) n :=
        DeBruijnVertex.mk (⟨0, by omega⟩ :: pref) (by simp [hpref_len]; omega)
      refine ⟨u, ?_, Finset.mem_coe.mpr ((mem_oneDomSet_iff hd hn).mpr ?_)⟩
      · rw [Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff]
        exact Or.inr (hpred_adj ⟨0, by omega⟩)
      · rw [hpred_val]
        simp only [zero_mul, zero_add]
        refine ⟨?_, ?_⟩
        · have hdm : d * m ≤ m + c := by
            have h1 : (d - 1) * (d + 1) * m ≤ (d + 1) * c := by dsimp [m] at *; omega
            have h2 : (d + 1) * ((d - 1) * m) ≤ (d + 1) * c := by linarith
            have h3 : (d - 1) * m ≤ c := Nat.le_of_mul_le_mul_left h2 (by omega)
            have hd_split : d * m = (d - 1) * m + m := by
              zify [show 1 ≤ d by omega]; ring
            omega
          dsimp [m] at hdm ⊢
          rw [Nat.mul_comm] at hdm
          exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (hdm.trans hge_mc)
        · have hXd_lt : X / d < d ^ (n - 1) := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d), Nat.mul_comm, hd_pow]
            exact hX_lt
          have hpow_pos : 1 ≤ d ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
          have hr_le : (if Even n then 1 else d) ≤ d := by split_ifs <;> omega
          have hm_ge : d ^ (n - 1) - 1 ≤ (d + 1) * m := by
            have h1 : (d - 1) * (d ^ (n - 1) - 1) ≤ (d - 1) * ((d + 1) * m) := by
              have hsub : d * (d ^ (n - 1) - 1) ≤ (d - 1) * (d + 1) * m := by
                have hd_exp : d * (d ^ (n - 1) - 1) + d = d ^ n := by
                  zify [hpow_pos]
                  calc (d : ℤ) * ((d : ℤ) ^ (n - 1) - 1) + d
                      = (d : ℤ) * (d : ℤ) ^ (n - 1) := by ring
                    _ = (d : ℤ) ^ n := by exact_mod_cast hd_pow
                dsimp [m] at *; omega
              have hle_d : (d - 1) * (d ^ (n - 1) - 1) ≤ d * (d ^ (n - 1) - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              linarith
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          have hlt_mul : (d + 1) * (X / d) < (d + 1) * (m + c) := by
            have hle1 : X / d ≤ d ^ (n - 1) - 1 := by omega
            have hle2 : (d + 1) * (X / d) ≤ d * (d ^ (n - 1) - 1) + (d ^ (n - 1) - 1) := by
              nlinarith
            have hd_exp : d * (d ^ (n - 1) - 1) + d = d ^ n := by
              zify [hpow_pos]
              calc (d : ℤ) * ((d : ℤ) ^ (n - 1) - 1) + d
                  = (d : ℤ) * (d : ℤ) ^ (n - 1) := by ring
                _ = (d : ℤ) ^ n := by exact_mod_cast hd_pow
            linarith
          exact (Nat.mul_lt_mul_left (by omega : 0 < d + 1)).mp hlt_mul

/-- Out-degree upper bound: every closed `1`-out-ball in `deBruijnDigraph α n` (`1 ≤ n`) is
contained in `{u} ∪ {deBruijnSnoc (deBruijnSuffix u) a | a ∈ α}`, so its cardinality is `≤ d + 1`.
-/
private lemma card_outBall_one_le {α : Type*} [Fintype α] {n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex α n)
    [DecidablePred fun v ↦ v ∈ (deBruijnDigraph α n).outBall 1 u] :
    (Finset.univ.filter fun v ↦ v ∈ (deBruijnDigraph α n).outBall 1 u).card ≤
      Fintype.card α + 1 := by
  classical
  let step (a : α) : DeBruijnVertex α n :=
    DeBruijnVertex.mk (u.val.drop 1 ++ [a]) (by simp [u.length_val]; omega)
  have hsub : Finset.univ.filter (fun v ↦ v ∈ (deBruijnDigraph α n).outBall 1 u) ⊆
      insert u (Finset.univ.image step) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Digraph.inBall_reverse,
      Digraph.inBall_one, Digraph.mem_closedInNeighborhood_iff, Digraph.reverse_adj] at hv
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hv with rfl | hadj
    · exact Or.inl rfl
    · right
      rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn] at hadj
      refine ⟨v.val[n - 1]'(by rw [v.length_val]; omega), ?_⟩
      apply DeBruijnVertex.ext
      simp only [step, DeBruijnVertex.val_mk, hadj]
      have h1 := (List.take_append_drop (n - 1) v.val).symm
      have h2 : v.val.drop (n - 1) = [v.val[n - 1]'(by rw [v.length_val]; omega)] := by
        rw [List.drop_eq_getElem_cons (by rw [v.length_val]; omega),
          List.drop_eq_nil_of_le (by rw [v.length_val]; omega)]
      exact (h1.trans (congrArg _ h2)).symm
  calc (Finset.univ.filter fun v ↦ v ∈ (deBruijnDigraph α n).outBall 1 u).card
      ≤ (insert u (Finset.univ.image step)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image step).card + 1 := Finset.card_insert_le _ _
    _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = Fintype.card α + 1 := by rw [Finset.card_univ]

/-- **Theorem 4.2**: for every finite alphabet `α` with `2 ≤ Fintype.card α`
and dimension `1 ≤ n`, the directed `1`-domination number of `deBruijnDigraph α n` equals
`⌈d^n / (d + 1)⌉ = (Fintype.card α ^ n + Fintype.card α) / (Fintype.card α + 1)`. -/
theorem distDomNum_one_deBruijnDigraph {α : Type*} [Fintype α] {n : ℕ}
    (hd : 2 ≤ Fintype.card α) (hn : 1 ≤ n) :
    (deBruijnDigraph α n).distDomNum 1 =
      (Fintype.card α ^ n + Fintype.card α) / (Fintype.card α + 1) := by
  classical
  let d := Fintype.card α
  let iso := deBruijnIsoOfEquiv (Fintype.equivFin α) n
  rw [iso.distDomNum_eq 1]
  refine le_antisymm ?_ ?_
  · exact (Digraph.distDomNum_le_of_isDistDominatingSet
      (isDistDominatingSet_oneDomSet hd hn)).trans_eq (card_oneDomSet hd hn)
  · refine Digraph.le_distDomNum_of_forall_le fun S hS ↦ ?_
    have hcov : (Finset.univ : Finset (DeBruijnVertex (Fin d) n)) ⊆
        S.biUnion fun s ↦ Finset.univ.filter fun v ↦
          v ∈ (deBruijnDigraph (Fin d) n).outBall 1 s := by
      intro v _
      obtain ⟨s, hsv, hsS⟩ := hS v
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_coe.mp hsS, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_outBall_iff]
        exact Digraph.mem_inBall_iff.mp hsv⟩
    have hcard_univ : d ^ n ≤ S.card * (d + 1) := by
      calc d ^ n = (Finset.univ : Finset (DeBruijnVertex (Fin d) n)).card := by
            simp [DeBruijnVertex.card]
        _ ≤ (S.biUnion fun s ↦ Finset.univ.filter fun v ↦
              v ∈ (deBruijnDigraph (Fin d) n).outBall 1 s).card := Finset.card_le_card hcov
        _ ≤ ∑ s ∈ S, (Finset.univ.filter fun v ↦
              v ∈ (deBruijnDigraph (Fin d) n).outBall 1 s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S, (d + 1) := Finset.sum_le_sum fun s _ ↦ by
            simpa [d] using card_outBall_one_le hn s
        _ = S.card * (d + 1) := by simp
    dsimp [d] at hcard_univ
    refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < Fintype.card α + 1)).mpr ?_
    rw [Nat.add_sub_cancel]
    linarith

end OneDomination

/-! ### 2. General `t`-Dominating Set Construction and Packing Bound (Theorems 4.3 and 4.4) -/

section TDomination

/-- All-zeros vertex `0^n` in `DeBruijnVertex (Fin d) n` (`1 ≤ d`). -/
def zeroVertex (d n : ℕ) (hd : 1 ≤ d) : DeBruijnVertex (Fin d) n :=
  DeBruijnVertex.mk (List.replicate n ⟨0, hd⟩) List.length_replicate

private lemma mul_succ_bounds_of_mem_Icc {n t k : ℕ}
    (hk : k ∈ Finset.Icc 1 (n / (t + 1))) :
    1 ≤ k * (t + 1) ∧ k * (t + 1) ≤ n := by
  rw [Finset.mem_Icc] at hk
  refine ⟨Nat.mul_pos hk.1 (Nat.succ_pos t), ?_⟩
  exact (Nat.mul_le_mul_right (t + 1) hk.2).trans (Nat.div_mul_le_self n (t + 1))

private lemma getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l[i]?.getD d = l[i] := by
  simp [List.getElem?_eq_getElem hi]

/-- The `t`-dominating set `S ∪ {0^n}` of Theorem 4.3 (`1 ≤ d`), where `S` consists of all
words of length `n` beginning with `k * (t + 1) - 1` zeros (`1 ≤ k`, `k * (t + 1) ≤ n`) followed by
a nonzero symbol in `Fin d`. -/
def tDomSet (d n t : ℕ) (hd : 1 ≤ d) : Finset (DeBruijnVertex (Fin d) n) :=
  insert (zeroVertex d n hd)
    (Finset.univ.filter fun x : DeBruijnVertex (Fin d) n ↦
      ∃ k ∈ Finset.Icc 1 (n / (t + 1)),
        (∀ j : Fin (k * (t + 1) - 1), x.val[j.1]?.getD ⟨0, hd⟩ = ⟨0, hd⟩) ∧
          x.val[k * (t + 1) - 1]?.getD ⟨0, hd⟩ ≠ ⟨0, hd⟩)

@[simp]
theorem mem_tDomSet_iff {d n t : ℕ} (hd : 1 ≤ d) {x : DeBruijnVertex (Fin d) n} :
    x ∈ tDomSet d n t hd ↔
      x = zeroVertex d n hd ∨
        ∃ k ∈ Finset.Icc 1 (n / (t + 1)),
          ∃ hm : 1 ≤ k * (t + 1) ∧ k * (t + 1) ≤ n,
            (∀ i (hi : i < k * (t + 1) - 1),
              x.val[i]'(by rw [x.length_val]; omega) = ⟨0, hd⟩) ∧
            x.val[k * (t + 1) - 1]'(by rw [x.length_val]; omega) ≠ ⟨0, hd⟩ := by
  simp only [tDomSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr_right (exists_congr fun k ↦ and_congr_right fun hk ↦ ?_)
  have hm := mul_succ_bounds_of_mem_Icc hk
  have h0_iff : (∀ j : Fin (k * (t + 1) - 1), x.val[j.1]?.getD ⟨0, hd⟩ = ⟨0, hd⟩) ↔
      ∀ i (hi : i < k * (t + 1) - 1),
        x.val[i]'(by rw [x.length_val]; omega) = ⟨0, hd⟩ := by
    refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
    · have hj := h ⟨i, hi⟩
      rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hj
    · rw [getD_eq_getElem x.val (by rw [x.length_val]; omega)]
      exact h j.1 j.2
  have hne_eq : x.val[k * (t + 1) - 1]?.getD ⟨0, hd⟩ =
      x.val[k * (t + 1) - 1]'(by rw [x.length_val]; omega) :=
    getD_eq_getElem x.val (by rw [x.length_val]; omega) _
  rw [h0_iff, hne_eq]
  exact ⟨fun h ↦ ⟨hm, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- **Theorem 4.3 (domination)**: for `1 ≤ d` and any `n, t : ℕ`, `tDomSet d n t hd` is a
`t`-dominating set of `deBruijnDigraph (Fin d) n`. -/
theorem isDistDominatingSet_tDomSet {d n : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (deBruijnDigraph (Fin d) n).IsDistDominatingSet t (tDomSet d n t hd : Set _) := by
  classical
  intro x
  by_cases hall0 : ∀ i (hi : i < n), x.val[i]'(by rw [x.length_val]; exact hi) = ⟨0, hd⟩
  · have hx0 : x = zeroVertex d n hd := by
      apply DeBruijnVertex.ext
      refine List.ext_getElem (by simp [x.length_val, zeroVertex]) fun i hi _ ↦ ?_
      rw [x.length_val] at hi
      simp [zeroVertex, hall0 i hi]
    subst hx0
    exact ⟨zeroVertex d n hd, (deBruijnDigraph (Fin d) n).self_mem_inBall t _,
      Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
  · push Not at hall0
    let P (i : ℕ) : Prop := ∃ hi : i < n, x.val[i]'(by rw [x.length_val]; exact hi) ≠ ⟨0, hd⟩
    have hexP : ∃ i, P i := let ⟨i, hi, hne⟩ := hall0; ⟨i, hi, hne⟩
    let k := Nat.find hexP
    obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hexP
    have hk_zero : ∀ i (hi : i < k), x.val[i]'(by rw [x.length_val]; omega) = ⟨0, hd⟩ := by
      intro i hik
      by_contra hne
      exact Nat.find_min hexP hik ⟨by omega, hne⟩
    let r := k % (t + 1)
    have hr_lt : r < t + 1 := Nat.mod_lt k (by omega)
    let l := t - r
    have hl_le : l ≤ t := Nat.sub_le t r
    have hsum : k + l + 1 = (k / (t + 1) + 1) * (t + 1) := by
      have hdiv := Nat.div_add_mod k (t + 1)
      rw [Nat.mul_comm (k / (t + 1) + 1) (t + 1), mul_add, mul_one]
      dsimp [l, r] at hr_lt ⊢
      omega
    by_cases hkl_ge : n ≤ k + l
    · have hstep_le : n - k ≤ t := by omega
      have hdrop_eq : (zeroVertex d n hd).val.drop (n - k) = x.val.take (n - (n - k)) := by
        rw [show n - (n - k) = k by omega]
        refine List.ext_getElem (by simp [zeroVertex, x.length_val]; omega) fun i hi _ ↦ ?_
        simp only [zeroVertex, DeBruijnVertex.val_mk, List.getElem_drop, List.getElem_replicate,
          List.getElem_take]
        simp only [zeroVertex, DeBruijnVertex.val_mk, List.length_drop,
          List.length_replicate] at hi
        exact (hk_zero i (by omega)).symm
      obtain ⟨p, hp⟩ :=
        (deBruijn_exists_walk_length_iff (by omega : n - k ≤ n) (zeroVertex d n hd) x).mpr
          hdrop_eq
      refine ⟨zeroVertex d n hd, ?_, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      rw [Digraph.mem_inBall_iff]
      exact (Digraph.edist_le_length p).trans (Nat.cast_le.mpr (hp ▸ hstep_le))
    · have hkl_lt : k + l < n := Nat.lt_of_not_ge hkl_ge
      let u : DeBruijnVertex (Fin d) n :=
        DeBruijnVertex.mk (List.replicate l ⟨0, hd⟩ ++ x.val.take (n - l))
          (by simp [x.length_val]; omega)
      have hu_drop : u.val.drop l = x.val.take (n - l) := by
        simp only [u, DeBruijnVertex.val_mk]; exact List.drop_left' List.length_replicate
      obtain ⟨p, hp⟩ :=
        (deBruijn_exists_walk_length_iff (by omega : l ≤ n) u x).mpr hu_drop
      refine ⟨u, ?_, Finset.mem_coe.mpr ((mem_tDomSet_iff hd).mpr (Or.inr ?_))⟩
      · rw [Digraph.mem_inBall_iff]
        exact (Digraph.edist_le_length p).trans (Nat.cast_le.mpr (hp ▸ hl_le))
      · let m := k / (t + 1) + 1
        have hm_mul : m * (t + 1) = k + l + 1 := hsum.symm
        have hm_le : m ≤ n / (t + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr (by rw [hm_mul]; omega)
        refine ⟨m, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), hm_le⟩,
          ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos t),
            by rw [hm_mul]; exact Nat.succ_le_of_lt hkl_lt⟩, ?_, ?_⟩
        · intro i hi
          have hi_kl : i < k + l := by rw [hm_mul] at hi; omega
          by_cases hil : i < l
          · simp only [u, DeBruijnVertex.val_mk]
            rw [List.getElem_append_left (by simpa using hil), List.getElem_replicate]
          · have hge_rep : (List.replicate l (⟨0, hd⟩ : Fin d)).length ≤ i := by
              rw [List.length_replicate]; omega
            have hget : u.val[i]'(by rw [u.length_val]; omega) =
                (x.val.take (n - l))[i - l]'(by rw [List.length_take, x.length_val]; omega) := by
              simp only [u, DeBruijnVertex.val_mk]
              rw [List.getElem_append_right hge_rep]
              simp only [List.length_replicate]
            rw [hget, List.getElem_take]
            exact hk_zero (i - l) (by omega)
        · have hidx_eq : m * (t + 1) - 1 = k + l := by rw [hm_mul]; omega
          have hge_rep : (List.replicate l (⟨0, hd⟩ : Fin d)).length ≤ k + l := by
            rw [List.length_replicate]; omega
          have hget : u.val[m * (t + 1) - 1]'(by rw [u.length_val, hm_mul]; omega) =
              (x.val.take (n - l))[k]'(by rw [List.length_take, x.length_val]; omega) := by
            simp only [u, DeBruijnVertex.val_mk, hidx_eq]
            rw [List.getElem_append_right hge_rep]
            simp only [List.length_replicate, show k + l - l = k by omega]
          rw [hget, List.getElem_take]
          exact hk_ne

/-- **Theorem 4.3 (cardinality)**: `(tDomSet d n t hd).card` equals
`1 + ∑ i ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - i * (t + 1)) * (d - 1)`. -/
theorem card_tDomSet {d n : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (tDomSet d n t hd).card =
      1 + ∑ i ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - i * (t + 1)) * (d - 1) := by
  classical
  let fiber (i : ℕ) : Finset (DeBruijnVertex (Fin d) n) :=
    Finset.univ.filter fun x : DeBruijnVertex (Fin d) n ↦
      (∀ j : Fin (i * (t + 1) - 1), x.val[j.1]?.getD ⟨0, hd⟩ = ⟨0, hd⟩) ∧
        x.val[i * (t + 1) - 1]?.getD ⟨0, hd⟩ ≠ ⟨0, hd⟩
  let S_filt : Finset (DeBruijnVertex (Fin d) n) :=
    (Finset.Icc 1 (n / (t + 1))).biUnion fiber
  have htdom_eq : tDomSet d n t hd = insert (zeroVertex d n hd) S_filt := by
    ext x
    simp only [tDomSet, S_filt, fiber, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have h0_notMem : zeroVertex d n hd ∉ S_filt := by
    simp only [S_filt, Finset.mem_biUnion, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, hi, hmem⟩
    obtain ⟨hm1, hm2⟩ := mul_succ_bounds_of_mem_Icc hi
    have hmem2 := hmem.2
    rw [getD_eq_getElem _ (by simp [zeroVertex]; omega)] at hmem2
    exact hmem2 (by simp [zeroVertex])
  have hdisj : (Finset.Icc 1 (n / (t + 1)) : Set ℕ).PairwiseDisjoint fiber := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨hm₁1, hm₁2⟩ := mul_succ_bounds_of_mem_Icc hi₁
    obtain ⟨hm₂1, hm₂2⟩ := mul_succ_bounds_of_mem_Icc hi₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx : i₁ * (t + 1) - 1 < i₂ * (t + 1) - 1 := by
        have : i₁ * (t + 1) + (t + 1) ≤ i₂ * (t + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (t + 1) hlt
        omega
      exact hx₁.2 (hx₂.1 ⟨i₁ * (t + 1) - 1, hidx⟩)
    · have hidx : i₂ * (t + 1) - 1 < i₁ * (t + 1) - 1 := by
        have : i₂ * (t + 1) + (t + 1) ≤ i₁ * (t + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (t + 1) hgt
        omega
      exact hx₂.2 (hx₁.1 ⟨i₂ * (t + 1) - 1, hidx⟩)
  have hcard_fiber : ∀ i ∈ Finset.Icc 1 (n / (t + 1)),
      (fiber i).card = d ^ (n - i * (t + 1)) * (d - 1) := by
    intro i hi
    obtain ⟨hm1, hm2⟩ := mul_succ_bounds_of_mem_Icc hi
    let dom : Finset (DeBruijnVertex (Fin d) (n - i * (t + 1)) × Fin d) :=
      Finset.univ ×ˢ (Finset.univ.erase ⟨0, hd⟩)
    have hdom_card : dom.card = d ^ (n - i * (t + 1)) * (d - 1) := by
      simp [dom, DeBruijnVertex.card, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rw [← hdom_card]
    let mkV (p : DeBruijnVertex (Fin d) (n - i * (t + 1)) × Fin d) :
        DeBruijnVertex (Fin d) n :=
      DeBruijnVertex.mk (List.replicate (i * (t + 1) - 1) ⟨0, hd⟩ ++ p.2 :: p.1.val)
        (by simp [p.1.length_val]; omega)
    refine (Finset.card_bij (fun p _ ↦ mkV p) ?_ ?_ ?_).symm
    · intro p hp
      simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and,
        and_true] at hp
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj : j.1 < (List.replicate (i * (t + 1) - 1) (⟨0, hd⟩ : Fin d)).length := by
          rw [List.length_replicate]; exact j.2
        rw [getD_eq_getElem (mkV p).val (by rw [(mkV p).length_val]; omega)]
        simp only [mkV, DeBruijnVertex.val_mk]
        rw [List.getElem_append_left hj, List.getElem_replicate]
      · have hlen : (List.replicate (i * (t + 1) - 1) (⟨0, hd⟩ : Fin d)).length ≤
            i * (t + 1) - 1 := by rw [List.length_replicate]
        rw [getD_eq_getElem (mkV p).val (by rw [(mkV p).length_val]; omega)]
        simp only [mkV, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right hlen]
        simpa [List.length_replicate] using hp
    · intro p₁ _ p₂ _ heq
      have hval := congrArg (fun v : DeBruijnVertex (Fin d) n ↦
        v.val.drop (i * (t + 1) - 1)) heq
      simp only [mkV, DeBruijnVertex.val_mk,
        List.drop_left' (List.length_replicate :
          (List.replicate (i * (t + 1) - 1) (⟨0, hd⟩ : Fin d)).length = i * (t + 1) - 1),
        List.cons.injEq] at hval
      exact Prod.ext (DeBruijnVertex.ext hval.2) hval.1
    · intro x hx
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let b := x.val[i * (t + 1) - 1]'(by rw [x.length_val]; omega)
      let w : DeBruijnVertex (Fin d) (n - i * (t + 1)) :=
        DeBruijnVertex.mk (x.val.drop (i * (t + 1))) (by simp [x.length_val])
      have hb_ne : b ≠ ⟨0, hd⟩ := by
        have hx2 := hx.2
        rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hx2
      refine ⟨(w, b), by simp [dom, hb_ne], ?_⟩
      apply DeBruijnVertex.ext
      simp only [mkV, DeBruijnVertex.val_mk, w]
      have htake : x.val.take (i * (t + 1) - 1) =
          List.replicate (i * (t + 1) - 1) ⟨0, hd⟩ := by
        refine List.ext_getElem (by simp [x.length_val]; omega) fun j hj _ ↦ ?_
        rw [List.length_take, x.length_val] at hj
        simp only [List.getElem_take, List.getElem_replicate]
        have hx1 := hx.1 ⟨j, by omega⟩
        rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hx1
      have hdrop : x.val.drop (i * (t + 1) - 1) = b :: x.val.drop (i * (t + 1)) := by
        have hsucc : i * (t + 1) - 1 + 1 = i * (t + 1) := by omega
        rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega), hsucc]
      rw [← htake, ← hdrop, List.take_append_drop]
  rw [htdom_eq, Finset.card_insert_of_notMem h0_notMem, add_comm 1,
    Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fiber]

private lemma sum_Icc_pow_sub_mul_eq_real {d : ℕ} (hd : 2 ≤ d) (n t : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n / (t + 1)), (d : ℝ) ^ (n - i * (t + 1)) * ((d : ℝ) - 1)) =
      (d : ℝ) ^ ((n : ℤ) - t - 1) * (d - 1) *
        ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (n / (t + 1) : ℤ)))) /
          (1 - (d : ℝ) ^ (-(t + 1 : ℤ)))) := by
  let m := n / (t + 1)
  let q : ℝ := (d : ℝ) ^ (-(t + 1 : ℤ))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have h1_lt_d : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hq_eq : q = ((d : ℝ) ^ (t + 1))⁻¹ := by
    dsimp [q]; rw [← Nat.cast_succ, zpow_neg, zpow_natCast]
  have hq_ne : q ≠ 1 :=
    (hq_eq ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1_lt_d (Nat.succ_ne_zero t))).ne
  have hterm : ∀ i ∈ Finset.Icc 1 m,
      (d : ℝ) ^ (n - i * (t + 1)) * ((d : ℝ) - 1) =
        ((d : ℝ) ^ (n : ℤ) * ((d : ℝ) - 1)) * q ^ i := by
    intro i hi
    have hm := mul_succ_bounds_of_mem_Icc hi
    have hpow : (d : ℝ) ^ (n - i * (t + 1)) = (d : ℝ) ^ (n : ℤ) * q ^ i := by
      rw [← zpow_natCast (d : ℝ) (n - i * (t + 1)), Nat.cast_sub hm.2, Nat.cast_mul]
      have hq_pow : q ^ i = (d : ℝ) ^ (-((i : ℤ) * ((t : ℤ) + 1))) := by
        dsimp [q]; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [hq_pow, ← zpow_add₀ hd_ne]; congr 1
    rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ i ∈ Finset.Icc 1 m, q ^ i =
      q * ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (m : ℤ)))) / (1 - q)) := by
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hm⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨j, hj, hj_eq⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    simp only [pow_succ', ← Finset.mul_sum]
    rw [geom_sum_eq hq_ne]
    have hfrac : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
      rw [← neg_div_neg_eq (q ^ m - 1) (q - 1)]; congr 1 <;> ring
    have hqm : q ^ m = (d : ℝ) ^ (-((t + 1 : ℤ) * (m : ℤ))) := by
      dsimp [q]; rw [← zpow_natCast, ← zpow_mul]; congr 1
    rw [hfrac, hqm]
  rw [hgeom]
  have hdnq : (d : ℝ) ^ (n : ℤ) * q = (d : ℝ) ^ ((n : ℤ) - t - 1) := by
    dsimp [q]; rw [← zpow_add₀ hd_ne]; congr 1; ring
  calc (d : ℝ) ^ (n : ℤ) * ((d : ℝ) - 1) *
        (q * ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (m : ℤ)))) / (1 - q)))
      = ((d : ℝ) ^ (n : ℤ) * q) * ((d : ℝ) - 1) *
          ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (m : ℤ)))) / (1 - q)) := by ring
    _ = (d : ℝ) ^ ((n : ℤ) - t - 1) * ((d : ℝ) - 1) *
          ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (m : ℤ)))) / (1 - q)) := by rw [hdnq]

/-- **Theorem 4.3 (real closed form)**: for `2 ≤ d`, `((tDomSet d n t _).card : ℝ)` equals
`1 + d^{n - t - 1} (d - 1) (1 - d^{-(t + 1)⌊n / (t + 1)⌋}) / (1 - d^{-(t + 1)})`. -/
theorem card_tDomSet_real {d n : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    ((tDomSet d n t (by omega)).card : ℝ) =
      1 + (d : ℝ) ^ ((n : ℤ) - t - 1) * (d - 1) *
        ((1 - (d : ℝ) ^ (-((t + 1 : ℤ) * (n / (t + 1) : ℤ)))) /
          (1 - (d : ℝ) ^ (-(t + 1 : ℤ)))) := by
  have hnat := card_tDomSet (by omega : 1 ≤ d) (n := n) t
  have hreal : ((tDomSet d n t (by omega)).card : ℝ) =
      1 + ∑ i ∈ Finset.Icc 1 (n / (t + 1)), (d : ℝ) ^ (n - i * (t + 1)) * ((d : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at this
    exact this
  rw [hreal, sum_Icc_pow_sub_mul_eq_real hd n t]

private lemma eq_of_mul_add_eq_of_lt {a b t r₁ r₂ : ℕ} (hr₁ : r₁ < t + 1) (hr₂ : r₂ < t + 1)
    (heq : a * (t + 1) + r₁ = b * (t + 1) + r₂) : a = b ∧ r₁ = r₂ := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right (t + 1) hlt; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right (t + 1) hgt; rw [Nat.succ_mul] at this; omega
  subst hab; exact ⟨rfl, by omega⟩

/-- **Theorem 4.4 (natural packing lower bound)**: for every finite alphabet `α` with
`1 ≤ Fintype.card α`, dimension `n : ℕ`, and radius `t : ℕ`,
`(if n % (t + 1) = t then 1 else 0) +
  ∑ j ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - j * (t + 1)) * (d - 1) ≤
  (deBruijnDigraph α n).distDomNum t`. -/
theorem distDomNum_deBruijn_ge_nat {α : Type*} [Fintype α] {n : ℕ}
    (hd : 1 ≤ Fintype.card α) (t : ℕ) :
    (if n % (t + 1) = t then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 (n / (t + 1)),
        Fintype.card α ^ (n - j * (t + 1)) * (Fintype.card α - 1) ≤
      (deBruijnDigraph α n).distDomNum t := by
  classical
  let d := Fintype.card α
  let iso := deBruijnIsoOfEquiv (Fintype.equivFin α) n
  rw [iso.distDomNum_eq t]
  change (if n % (t + 1) = t then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - j * (t + 1)) * (d - 1) ≤
    (deBruijnDigraph (Fin d) n).distDomNum t
  let packFiber (j : ℕ) : Finset (DeBruijnVertex (Fin d) n) :=
    Finset.univ.filter fun x : DeBruijnVertex (Fin d) n ↦
      x.val[n - j * (t + 1)]?.getD ⟨0, hd⟩ ≠ ⟨0, hd⟩ ∧
        ∀ m : ℕ, n - j * (t + 1) < m → m < n → x.val[m]?.getD ⟨0, hd⟩ = ⟨0, hd⟩
  let A_pack : Finset (DeBruijnVertex (Fin d) n) :=
    (Finset.Icc 1 (n / (t + 1))).biUnion packFiber
  let A : Finset (DeBruijnVertex (Fin d) n) :=
    if n % (t + 1) = t then insert (zeroVertex d n hd) A_pack else A_pack
  have hdisj_fibers : (Finset.Icc 1 (n / (t + 1)) : Set ℕ).PairwiseDisjoint packFiber := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨hm₁1, hm₁2⟩ := mul_succ_bounds_of_mem_Icc hj₁
    obtain ⟨hm₂1, hm₂2⟩ := mul_succ_bounds_of_mem_Icc hj₂
    simp only [packFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul_lt : j₁ * (t + 1) < j₂ * (t + 1) :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos t)
      exact hx₁.1 (hx₂.2 (n - j₁ * (t + 1)) (by omega) (by omega))
    · have hmul_lt : j₂ * (t + 1) < j₁ * (t + 1) :=
        Nat.mul_lt_mul_of_pos_right hgt (Nat.succ_pos t)
      exact hx₂.1 (hx₁.2 (n - j₂ * (t + 1)) (by omega) (by omega))
  have hcard_fiber : ∀ j ∈ Finset.Icc 1 (n / (t + 1)),
      (packFiber j).card = d ^ (n - j * (t + 1)) * (d - 1) := by
    intro j hj
    obtain ⟨hm1, hm2⟩ := mul_succ_bounds_of_mem_Icc hj
    let dom : Finset (DeBruijnVertex (Fin d) (n - j * (t + 1)) × Fin d) :=
      Finset.univ ×ˢ (Finset.univ.erase ⟨0, hd⟩)
    have hdom_card : dom.card = d ^ (n - j * (t + 1)) * (d - 1) := by
      simp [dom, DeBruijnVertex.card, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rw [← hdom_card]
    let mkV (p : DeBruijnVertex (Fin d) (n - j * (t + 1)) × Fin d) :
        DeBruijnVertex (Fin d) n :=
      DeBruijnVertex.mk (p.1.val ++ p.2 :: List.replicate (j * (t + 1) - 1) ⟨0, hd⟩)
        (by simp [p.1.length_val]; omega)
    refine (Finset.card_bij (fun p _ ↦ mkV p) ?_ ?_ ?_).symm
    · intro p hp
      simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and,
        and_true] at hp
      simp only [packFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlen : p.1.val.length ≤ n - j * (t + 1) := by rw [p.1.length_val]
      refine ⟨?_, ?_⟩
      · rw [getD_eq_getElem (mkV p).val (by rw [(mkV p).length_val]; omega)]
        simp only [mkV, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right hlen]
        simpa [p.1.length_val] using hp
      · intro m hm_gt hm_lt
        rw [getD_eq_getElem (mkV p).val (by rw [(mkV p).length_val]; omega)]
        have hm_ge : p.1.val.length ≤ m := by rw [p.1.length_val]; omega
        simp only [mkV, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right hm_ge]
        rw [← getD_eq_getElem _ (by simp [p.1.length_val]; omega) ⟨0, hd⟩]
        rw [show m - p.1.val.length = (m - p.1.val.length - 1) + 1 by
          rw [p.1.length_val]; omega]
        rw [List.getElem?_cons_succ, List.getElem?_replicate]
        split_ifs <;> rfl
    · intro p₁ _ p₂ _ heq
      have hval := congrArg DeBruijnVertex.val heq
      simp only [mkV, DeBruijnVertex.val_mk] at hval
      obtain ⟨hw, htail⟩ := List.append_inj hval (p₁.1.length_val.trans p₂.1.length_val.symm)
      simp only [List.cons.injEq] at htail
      exact Prod.ext (DeBruijnVertex.ext hw) htail.1
    · intro x hx
      simp only [packFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let w : DeBruijnVertex (Fin d) (n - j * (t + 1)) :=
        DeBruijnVertex.mk (x.val.take (n - j * (t + 1))) (by simp [x.length_val])
      let b := x.val[n - j * (t + 1)]'(by rw [x.length_val]; omega)
      have hb_ne : b ≠ ⟨0, hd⟩ := by
        have hx1 := hx.1; rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hx1
      refine ⟨(w, b), by simp [dom, hb_ne], ?_⟩
      apply DeBruijnVertex.ext
      simp only [mkV, DeBruijnVertex.val_mk, w]
      have hdrop : x.val.drop (n - j * (t + 1)) =
          b :: List.replicate (j * (t + 1) - 1) ⟨0, hd⟩ := by
        rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega)]
        congr 1
        refine List.ext_getElem (by simp [x.length_val]; omega) fun k hk _ ↦ ?_
        rw [List.length_drop, x.length_val] at hk
        simp only [List.getElem_drop, List.getElem_replicate]
        have hx2 := hx.2 (n - j * (t + 1) + 1 + k) (by omega) (by omega)
        rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hx2
      rw [← hdrop, List.take_append_drop]
  have h0_notMem_pack : zeroVertex d n hd ∉ A_pack := by
    simp only [A_pack, Finset.mem_biUnion, packFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨j, hj, hmem⟩
    obtain ⟨hm1, hm2⟩ := mul_succ_bounds_of_mem_Icc hj
    have hmem1 := hmem.1
    rw [getD_eq_getElem (zeroVertex d n hd).val
      (by rw [(zeroVertex d n hd).length_val]; omega)] at hmem1
    exact hmem1 (by simp [zeroVertex])
  have hA_card : A.card = (if n % (t + 1) = t then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - j * (t + 1)) * (d - 1) := by
    have hpack_card : A_pack.card =
        ∑ j ∈ Finset.Icc 1 (n / (t + 1)), d ^ (n - j * (t + 1)) * (d - 1) := by
      rw [Finset.card_biUnion hdisj_fibers, Finset.sum_congr rfl hcard_fiber]
    dsimp [A]
    split_ifs with hmod
    · rw [Finset.card_insert_of_notMem h0_notMem_pack, add_comm 1, hpack_card]
    · simp [hpack_card]
  have hpack_witness : ∀ {x u : DeBruijnVertex (Fin d) n} {j : ℕ},
      j ∈ Finset.Icc 1 (n / (t + 1)) → x ∈ packFiber j →
      u ∈ (deBruijnDigraph (Fin d) n).inBall t x →
      ∃ s ≤ t, let idx := s + (n - j * (t + 1))
        ∃ hidx : idx < n, u.val[idx]'(by rw [u.length_val]; exact hidx) ≠ ⟨0, hd⟩ ∧
        (∀ m : ℕ, idx < m → (hm_lt : m < n) →
          u.val[m]'(by rw [u.length_val]; exact hm_lt) = ⟨0, hd⟩) ∧
        u.val.drop s = x.val.take (n - s) := by
    intro x u j hj hx hu
    obtain ⟨hm1, hm2⟩ := mul_succ_bounds_of_mem_Icc hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hmul_le : t + 1 ≤ j * (t + 1) := by
      simpa [one_mul] using Nat.mul_le_mul_right (t + 1) hj1
    have ht_lt_n : t < n := Nat.lt_of_succ_le (hmul_le.trans hm2)
    rw [mem_inBall_deBruijn_iff ht_lt_n.le u x] at hu
    obtain ⟨s, hst, hdrop⟩ := hu
    simp only [packFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨s, hst, by omega, ?_, ?_, hdrop⟩
    · have hopt := congrArg (fun l : List (Fin d) ↦ l[n - j * (t + 1)]?) hdrop
      simp only [List.getElem?_eq_getElem (by rw [List.length_drop, u.length_val]; omega :
          n - j * (t + 1) < (u.val.drop s).length),
        List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
          n - j * (t + 1) < (x.val.take (n - s)).length),
        List.getElem_drop, List.getElem_take, Option.some.injEq] at hopt
      rw [hopt]
      have hx1 := hx.1
      rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hx1
    · intro m hm_gt hm_lt
      have hopt := congrArg (fun l : List (Fin d) ↦ l[m - s]?) hdrop
      simp only [List.getElem?_eq_getElem (by rw [List.length_drop, u.length_val]; omega :
          m - s < (u.val.drop s).length),
        List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
          m - s < (x.val.take (n - s)).length),
        List.getElem_drop, List.getElem_take, show s + (m - s) = m by omega,
        Option.some.injEq] at hopt
      rw [hopt]
      have hx2 := hx.2 (m - s) (by omega) (by omega)
      rwa [getD_eq_getElem x.val (by rw [x.length_val]; omega)] at hx2
  have hA_disj : (A : Set (DeBruijnVertex (Fin d) n)).PairwiseDisjoint
      ((deBruijnDigraph (Fin d) n).inBall t) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun u hux huy ↦ hxy ?_
    have hpairs : ∀ {a b : DeBruijnVertex (Fin d) n},
        a ∈ A_pack → b ∈ A →
        u ∈ (deBruijnDigraph (Fin d) n).inBall t a →
        u ∈ (deBruijnDigraph (Fin d) n).inBall t b → a = b := by
      intro a b ha hb hua hub
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨s, hst, hidx_lt, hne_u, hzero_u, hdrop_a⟩ := hpack_witness hj haj hua
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hmul_le : t + 1 ≤ j * (t + 1) := by
        simpa [one_mul] using Nat.mul_le_mul_right (t + 1) hj1
      obtain ⟨hm_j1, hm_j2⟩ := mul_succ_bounds_of_mem_Icc hj
      by_cases hb0 : b = zeroVertex d n hd
      · subst hb0
        have hmod_eq : n % (t + 1) = t := by
          by_contra hne_mod
          simp only [A, hne_mod, ↓reduceIte] at hb
          exact h0_notMem_pack hb
        rw [mem_inBall_deBruijn_iff (by omega : t ≤ n) u (zeroVertex d n hd)] at hub
        obtain ⟨s₀, hs₀_le, hdrop₀⟩ := hub
        have hdiv := Nat.div_add_mod n (t + 1)
        have hle_j : j * (t + 1) ≤ (n / (t + 1)) * (t + 1) :=
          Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hj).2
        have hidx_ge_s₀ : s₀ ≤ s + (n - j * (t + 1)) := by
          rw [Nat.mul_comm (t + 1) _] at hdiv; omega
        have hopt := congrArg (fun l : List (Fin d) ↦
          l[s + (n - j * (t + 1)) - s₀]?) hdrop₀
        simp only [List.getElem?_eq_getElem (by rw [List.length_drop, u.length_val]; omega :
            s + (n - j * (t + 1)) - s₀ < (u.val.drop s₀).length),
          List.getElem?_eq_getElem (by simp [zeroVertex]; omega :
            s + (n - j * (t + 1)) - s₀ < ((zeroVertex d n hd).val.take (n - s₀)).length),
          List.getElem_drop, List.getElem_take,
          show s₀ + (s + (n - j * (t + 1)) - s₀) = s + (n - j * (t + 1)) by omega,
          Option.some.injEq] at hopt
        have hzero0 : (zeroVertex d n hd).val[s + (n - j * (t + 1)) - s₀]'(
            by simp [zeroVertex]; omega) = ⟨0, hd⟩ := by
          simp [zeroVertex, List.getElem_replicate]
        exact False.elim (hne_u (hopt.trans hzero0))
      · have hb_pack : b ∈ A_pack := by
          dsimp [A] at hb
          split_ifs at hb
          · exact (Finset.mem_insert.mp hb).resolve_left hb0
          · exact hb
        obtain ⟨j', hj', hbj'⟩ := Finset.mem_biUnion.mp hb_pack
        obtain ⟨s', hs't, hidx'_lt, hne'_u, hzero'_u, hdrop_b⟩ := hpack_witness hj' hbj' hub
        have hidx_eq : s + (n - j * (t + 1)) = s' + (n - j' * (t + 1)) := by
          by_contra hne_idx
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · exact hne'_u (hzero_u (s' + (n - j' * (t + 1))) hlt hidx'_lt)
          · exact hne_u (hzero'_u (s + (n - j * (t + 1))) hgt hidx_lt)
        obtain ⟨hm_j'1, hm_j'2⟩ := mul_succ_bounds_of_mem_Icc hj'
        have hj'1 : 1 ≤ j' := (Finset.mem_Icc.mp hj').1
        have heq_mul : (j - 1) * (t + 1) + (t - s) = (j' - 1) * (t + 1) + (t - s') := by
          have hj_split : (j - 1) * (t + 1) + 1 * (t + 1) = j * (t + 1) := by
            rw [← add_mul, Nat.sub_add_cancel hj1]
          have hj'_split : (j' - 1) * (t + 1) + 1 * (t + 1) = j' * (t + 1) := by
            rw [← add_mul, Nat.sub_add_cancel hj'1]
          rw [one_mul] at hj_split hj'_split
          omega
        obtain ⟨hj_sub, hs_sub⟩ := eq_of_mul_add_eq_of_lt (by omega) (by omega) heq_mul
        have hj_eq : j = j' := by omega
        have hs_eq : s = s' := by omega
        subst hj_eq hs_eq
        simp only [packFiber, Finset.mem_filter, Finset.mem_univ, true_and] at haj hbj'
        apply DeBruijnVertex.ext
        refine List.ext_getElem (by rw [a.length_val, b.length_val]) fun m hm_lt _ ↦ ?_
        rw [a.length_val] at hm_lt
        by_cases hm_le : m ≤ n - j * (t + 1)
        · have hopt := congrArg (fun l : List (Fin d) ↦ l[m]?) (hdrop_a.symm.trans hdrop_b)
          simp only [List.getElem?_eq_getElem (by rw [List.length_take, a.length_val]; omega :
              m < (a.val.take (n - s)).length),
            List.getElem?_eq_getElem (by rw [List.length_take, b.length_val]; omega :
              m < (b.val.take (n - s)).length),
            List.getElem_take, Option.some.injEq] at hopt
          exact hopt
        · have hm_gt : n - j * (t + 1) < m := Nat.lt_of_not_ge hm_le
          have ha_m := haj.2 m hm_gt hm_lt
          have hb_m := hbj'.2 m hm_gt hm_lt
          rw [getD_eq_getElem a.val (by rw [a.length_val]; exact hm_lt)] at ha_m
          rw [getD_eq_getElem b.val (by rw [b.length_val]; exact hm_lt)] at hb_m
          exact ha_m.trans hb_m.symm
    by_cases hx_pack : x ∈ A_pack
    · exact hpairs hx_pack hy hux huy
    · by_cases hy_pack : y ∈ A_pack
      · exact (hpairs hy_pack hx huy hux).symm
      · have hx0 : x = zeroVertex d n hd := by
          dsimp [A] at hx; split_ifs at hx
          · exact (Finset.mem_insert.mp hx).resolve_right hx_pack
          · exact False.elim (hx_pack hx)
        have hy0 : y = zeroVertex d n hd := by
          dsimp [A] at hy; split_ifs at hy
          · exact (Finset.mem_insert.mp hy).resolve_right hy_pack
          · exact False.elim (hy_pack hy)
        exact hx0.trans hy0.symm
  rw [← hA_card]
  exact Digraph.card_le_distDomNum_of_pairwise_disjoint_inBall hA_disj

/-- **Theorem 4.4 (real packing lower bound)**: for every finite alphabet `α` with
`2 ≤ Fintype.card α`, dimension `n : ℕ`, and radius `t : ℕ`,
`(if n % (t + 1) = t then (1 : ℝ) else 0) +
  d^{n - t - 1} (d - 1) (1 - d^{-(t + 1)⌊n / (t + 1)⌋}) / (1 - d^{-(t + 1)}) ≤
  ((deBruijnDigraph α n).distDomNum t : ℝ)`. -/
theorem distDomNum_deBruijn_ge_real {α : Type*} [Fintype α] {n : ℕ}
    (hd : 2 ≤ Fintype.card α) (t : ℕ) :
    (if n % (t + 1) = t then (1 : ℝ) else 0) +
      (Fintype.card α : ℝ) ^ ((n : ℤ) - t - 1) * (Fintype.card α - 1) *
        ((1 - (Fintype.card α : ℝ) ^ (-((t + 1 : ℤ) * (n / (t + 1) : ℤ)))) /
          (1 - (Fintype.card α : ℝ) ^ (-(t + 1 : ℤ)))) ≤
      ((deBruijnDigraph α n).distDomNum t : ℝ) := by
  have hnat := distDomNum_deBruijn_ge_nat (α := α) (n := n) (by omega : 1 ≤ Fintype.card α) t
  have hreal : (if n % (t + 1) = t then (1 : ℝ) else 0) +
      ∑ j ∈ Finset.Icc 1 (n / (t + 1)),
        (Fintype.card α : ℝ) ^ (n - j * (t + 1)) * ((Fintype.card α : ℝ) - 1) ≤
      ((deBruijnDigraph α n).distDomNum t : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)] at this
    simpa [apply_ite (Nat.cast (R := ℝ))] using this
  rwa [sum_Icc_pow_sub_mul_eq_real hd n t] at hreal

/-- **Theorem 4.3 / 4.4 equality case**: when `n % (t + 1) = t` (`1 ≤ Fintype.card α`),
`tDomSet` attains the packing lower bound of Theorem 4.4, giving an exact formula for
`(deBruijnDigraph α n).distDomNum t`. -/
theorem distDomNum_deBruijn_eq_of_mod_eq {α : Type*} [Fintype α] {n t : ℕ}
    (hd : 1 ≤ Fintype.card α) (hmod : n % (t + 1) = t) :
    (deBruijnDigraph α n).distDomNum t =
      1 + ∑ j ∈ Finset.Icc 1 (n / (t + 1)),
        Fintype.card α ^ (n - j * (t + 1)) * (Fintype.card α - 1) := by
  refine le_antisymm ?_ ?_
  · let iso := deBruijnIsoOfEquiv (Fintype.equivFin α) n
    rw [iso.distDomNum_eq t]
    exact (Digraph.distDomNum_le_of_isDistDominatingSet
      (isDistDominatingSet_tDomSet hd t)).trans_eq (card_tDomSet hd t)
  · simpa [hmod] using distDomNum_deBruijn_ge_nat (α := α) (n := n) hd t

end TDomination

end Papers.arxiv_1412_5842
