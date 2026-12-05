module

public import Papers.arxiv_1412_5842.DominationBounds

/-!
# Construction and Cardinality of the Optimal `t`-Identifying Code (`n ≥ 2t`)

This module defines the `t`-identifying code `optimalTIdentCode` from Theorem 3.6
(`\label{MPMain}`, lines 259–353) of Debra Boutin, Victoria Horan Goliber, and Mikko Pelto,
*Identifying Codes on Directed De Bruijn Graphs*, `arXiv:1412.5842v3`, and proves its coherence,
shift-pair coverage, unique prefix-fiber omission, and exact cardinality
`Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`.

## Main declarations

- `optimalTIdentCode`, `mem_optimalTIdentCode_iff`
- `not_mem_optimalTIdentCode_of_isMinimalPeriodic_ext`
- `exists_mem_optimalTIdentCode_of_shiftAt_ne`
- `exists_unique_not_mem_optimalTIdentCode_snoc`
- `card_optimalTIdentCode`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.6 (`\label{MPMain}`, lines 259–281): `optimalTIdentCode`,
    `not_mem_optimalTIdentCode_of_isMinimalPeriodic_ext`,
    `exists_unique_not_mem_optimalTIdentCode_snoc`, `card_optimalTIdentCode`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

section OptimalTIdentConstruction

/-- Fin-indexed characterization of `List.HasWordPeriod`. -/
lemma hasWordPeriod_iff_fin {α : Type*} (p : ℕ) (w : List α) :
    w.HasWordPeriod p ↔
      ∀ i : Fin w.length, (hi : i.1 + p < w.length) → w[i.1 + p]'hi = w[i.1]'i.2 :=
  ⟨fun h i hi ↦ (List.hasWordPeriod_iff.mp h) i.1 hi,
   fun h ↦ List.hasWordPeriod_iff.mpr fun i hi ↦ h ⟨i, by omega⟩ hi⟩

/-- Decidability of `List.HasWordPeriod` over types with decidable equality. -/
scoped instance instDecidableHasWordPeriod {α : Type*} [DecidableEq α] (p : ℕ) (w : List α) :
    Decidable (w.HasWordPeriod p) :=
  decidable_of_iff _ (hasWordPeriod_iff_fin p w).symm

/-- Fin-indexed characterization of `List.IsMinimalPeriodic`. -/
lemma isMinimalPeriodic_iff_fin {α : Type*} (l : ℕ) (w : List α) :
    w.IsMinimalPeriodic l ↔
      (0 < l ∧ 2 * l ≤ w.length ∧ w.HasWordPeriod l) ∧
        ∀ k : Fin l, 0 < k.1 → ¬ w.HasWordPeriod k.1 := by
  rw [List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h k hk ↦ h k.1 hk k.2, fun h k hk hkl ↦ h ⟨k, hkl⟩ hk⟩

/-- Decidability of `List.IsMinimalPeriodic` over types with decidable equality. -/
scoped instance instDecidableIsMinimalPeriodic {α : Type*} [DecidableEq α] (l : ℕ) (w : List α) :
    Decidable (w.IsMinimalPeriodic l) :=
  decidable_of_iff _ (isMinimalPeriodic_iff_fin l w).symm

private lemma exists_icc_iff_fin {t : ℕ} (P : ℕ → Prop) :
    (∃ l ∈ Finset.Icc 1 t, P l) ↔ ∃ l : Fin t, P (l.1 + 1) := by
  constructor
  · rintro ⟨l, hl, hP⟩
    rw [Finset.mem_Icc] at hl
    exact ⟨⟨l - 1, by omega⟩, by rwa [show l - 1 + 1 = l by omega]⟩
  · rintro ⟨l, hP⟩
    exact ⟨l.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hP⟩

private lemma forall_icc_iff_fin {t : ℕ} (P : ℕ → Prop) :
    (∀ l ∈ Finset.Icc 1 t, P l) ↔ ∀ l : Fin t, P (l.1 + 1) := by
  constructor
  · intro h l; exact h (l.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro h l hl
    rw [Finset.mem_Icc] at hl
    simpa [show l - 1 + 1 = l by omega] using h ⟨l - 1, by omega⟩

/-- The `t`-identifying code construction `S` from Theorem 3.6 over an
additive commutative group alphabet `α` for `n ≥ 5`, `t ≥ 2`, `2 * t ≤ n`. A vertex
`x : DeBruijnVertex α n` belongs to `S` iff either:
1. for some `m : α` and `l ∈ [1, t]`, `x^{(t, m)}(t + 1 - l : n - 1)` is minimally `l`-periodic
   while `x^{(t, m)}(t + 1 - l : n - 1) ++ [x_n + m]` is not, or
2. `x_t ≠ x_n` and `x^{(t, m)}(t + 1 - l : n - 1)` is not minimally `l`-periodic for any `m` and
   `l ∈ [1, t]`. -/
def optimalTIdentCode (α : Type*) [AddCommGroup α] [Fintype α] [DecidableEq α]
    (n t : ℕ) : Finset (DeBruijnVertex α n) :=
  if hn : 5 ≤ n ∧ 2 ≤ t ∧ 2 * t ≤ n then
    Finset.univ.filter fun x : DeBruijnVertex α n ↦
      (∃ m : α, ∃ l : Fin t,
        (wordSlice (deBruijnShiftAt x (t - 1) m).val
          (t - (l.1 + 1)) (n - 2)).IsMinimalPeriodic (l.1 + 1) ∧
        ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - (l.1 + 1)) (n - 2)) ++
          [x.val[n - 1]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic (l.1 + 1)) ∨
      (x.val[t - 1]'(by rw [x.length_val]; omega) ≠
          x.val[n - 1]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l : Fin t,
          ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - (l.1 + 1)) (n - 2)).IsMinimalPeriodic
            (l.1 + 1))
  else ∅

theorem mem_optimalTIdentCode_iff {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {n t : ℕ} (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n) {x : DeBruijnVertex α n} :
    x ∈ optimalTIdentCode α n t ↔
      (∃ m : α, ∃ l ∈ Finset.Icc 1 t,
        (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)).IsMinimalPeriodic l ∧
        ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)) ++
          [x.val[n - 1]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic l) ∨
      (x.val[t - 1]'(by rw [x.length_val]; omega) ≠
          x.val[n - 1]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l ∈ Finset.Icc 1 t,
          ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)).IsMinimalPeriodic l) := by
  have hcond : 5 ≤ n ∧ 2 ≤ t ∧ 2 * t ≤ n := ⟨hn, ht, hnt⟩
  simp only [optimalTIdentCode, hcond, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr (exists_congr fun m ↦ (exists_icc_iff_fin (fun l ↦
      (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)).IsMinimalPeriodic l ∧
      ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)) ++
        [x.val[n - 1]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic l)).symm)
    (and_congr_right fun _ ↦ forall_congr' fun m ↦ (forall_icc_iff_fin (fun l ↦
      ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)).IsMinimalPeriodic l)).symm)

private lemma isMinimalPeriodic_append_singleton_of_hasWordPeriod {α : Type*} {w : List α}
    {l : ℕ} {a : α} (hmin : w.IsMinimalPeriodic l) (hper : (w ++ [a]).HasWordPeriod l) :
    (w ++ [a]).IsMinimalPeriodic l := by
  refine ⟨⟨hmin.pos, hmin.two_mul_le_length.trans (by simp), hper⟩, fun k hk0 hkl hk_per ↦ ?_⟩
  exact hmin.2 k hk0 hkl (hk_per.of_prefix (List.prefix_append w [a]))

private lemma hasWordPeriod_append_singleton_of_isMinimalPeriodic {α : Type*} {w : List α}
    {l : ℕ} {a : α} (hmin : w.IsMinimalPeriodic l) :
    (w ++ [a]).HasWordPeriod l ↔
      a = w[w.length - l]'(Nat.sub_lt (by have := hmin.pos; have := hmin.two_mul_le_length; omega)
        hmin.pos) := by
  have hl0 := hmin.pos
  have h2l := hmin.two_mul_le_length
  have hsub : w.length - l + l = w.length := Nat.sub_add_cancel (by omega)
  have hlt_sub : w.length - l < w.length := Nat.sub_lt (by omega) hl0
  constructor
  · intro hper
    have heq := (List.hasWordPeriod_iff.mp hper) (w.length - l)
      (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hlt_sub] at heq
    have hright : (w ++ [a])[w.length - l + l]'(by
        simp only [List.length_append, List.length_singleton]; omega) = a := by
      simp only [hsub]
      rw [List.getElem_append_right le_rfl]
      simp
    exact hright.symm.trans heq
  · intro ha
    rw [List.hasWordPeriod_iff]
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i + l < w.length
    · rw [List.getElem_append_left hilt, List.getElem_append_left (by omega)]
      exact (List.hasWordPeriod_iff.mp hmin.hasWordPeriod) i hilt
    · have hi_eq : i = w.length - l := by omega
      subst hi_eq
      rw [List.getElem_append_left hlt_sub]
      have hright : (w ++ [a])[w.length - l + l]'(by
          simp only [List.length_append, List.length_singleton]; omega) = a := by
        simp only [hsub]
        rw [List.getElem_append_right le_rfl]
        simp
      exact hright.trans ha

private lemma wordSlice_shiftAt_eq_of_le {α : Type*} [AddCommGroup α] {n t l₁ l₂ : ℕ}
    (ht : 2 ≤ t) (hnt : 2 * t ≤ n) (hl₁ : 1 ≤ l₁) (hl₁_t : l₁ ≤ t) (hl₂ : 1 ≤ l₂)
    (hl₂₁ : l₂ ≤ l₁) (x : DeBruijnVertex α n) (m₁ m₂ : α) :
    let u := (wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (n - 2)) ++
      [x.val[n - 1]'(by rw [x.length_val]; omega) + m₁]
    wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₂) (n - 2) =
      wordSlice (listShiftAt u (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (n - t + l₁ - 2) := by
  intro u
  let sub₁ := wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (n - 2)
  have hsub₁_len : sub₁.length = n - t + l₁ - 1 := by
    dsimp only [sub₁]
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hu_len : u.length = n - t + l₁ := by
    simp only [u, List.length_append, List.length_singleton]
    change sub₁.length + 1 = n - t + l₁
    omega
  have hleft_len : (wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₂) (n - 2)).length =
      n - t + l₂ - 1 := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hright_len :
      (wordSlice (listShiftAt u (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (n - t + l₁ - 2)).length =
      n - t + l₂ - 1 := by
    rw [length_wordSlice (by omega) (by rw [length_listShiftAt, hu_len]; omega)]; omega
  refine List.ext_getElem (hleft_len.trans hright_len.symm) fun i hi1 hi2 ↦ ?_
  rw [hleft_len] at hi1
  rw [getElem_wordSlice, getElem_wordSlice]
  have hlt_u : (l₁ - l₂) + i < u.length := by rw [hu_len]; omega
  have hlt_sub : (l₁ - l₂) + i < sub₁.length := by rw [hsub₁_len]; omega
  have hlt_x : (t - l₂) + i < x.val.length := by rw [x.length_val]; omega
  have hlt_xt : t - 1 < x.val.length := by rw [x.length_val]; omega
  by_cases hik : (t - l₂) + i = t - 1
  · have hik' : (l₁ - l₂) + i = l₁ - 1 := by omega
    have h1 : (deBruijnShiftAt x (t - 1) m₂).val[(t - l₂) + i]'(by
        rw [val_deBruijnShiftAt, length_listShiftAt]; exact hlt_x) =
        x.val[t - 1]'hlt_xt + m₂ := by
      simp only [hik, val_deBruijnShiftAt]
      exact getElem_listShiftAt_self hlt_xt m₂
    have hu_at : u[l₁ - 1]'(by rw [hu_len]; omega) = x.val[t - 1]'hlt_xt + m₁ := by
      simp only [u]
      rw [List.getElem_append_left (by change l₁ - 1 < sub₁.length; omega)]
      have hsub₁_at : sub₁[l₁ - 1]'(by omega) = x.val[t - 1]'hlt_xt + m₁ := by
        simp only [sub₁, getElem_wordSlice, show (t - l₁) + (l₁ - 1) = t - 1 by omega,
          val_deBruijnShiftAt]
        exact getElem_listShiftAt_self hlt_xt m₁
      exact hsub₁_at
    have h2 : (listShiftAt u (l₁ - 1) (m₂ - m₁))[(l₁ - l₂) + i]'(by
        rw [length_listShiftAt]; exact hlt_u) = x.val[t - 1]'hlt_xt + m₂ := by
      simp only [hik']
      rw [getElem_listShiftAt_self (by rw [hu_len]; omega), hu_at, add_assoc,
        add_sub_cancel, add_comm]
    exact h1.trans h2.symm
  · have hik' : (l₁ - l₂) + i ≠ l₁ - 1 := by omega
    have h1 : (deBruijnShiftAt x (t - 1) m₂).val[(t - l₂) + i]'(by
        rw [(deBruijnShiftAt x _ _).length_val, ← x.length_val]; exact hlt_x) =
        x.val[(t - l₂) + i]'hlt_x := by
      simp only [val_deBruijnShiftAt]
      exact getElem_listShiftAt_ne hlt_x hik m₂
    have h2 : (listShiftAt u (l₁ - 1) (m₂ - m₁))[(l₁ - l₂) + i]'(by
        rw [length_listShiftAt]; exact hlt_u) = u[(l₁ - l₂) + i]'hlt_u :=
      getElem_listShiftAt_ne hlt_u hik' (m₂ - m₁)
    have hu_at : u[(l₁ - l₂) + i]'hlt_u = x.val[(t - l₂) + i]'hlt_x := by
      simp only [u]
      rw [List.getElem_append_left hlt_sub]
      have hsub₁_at : sub₁[(l₁ - l₂) + i]'hlt_sub = x.val[(t - l₂) + i]'hlt_x := by
        simp only [sub₁, getElem_wordSlice,
          show (t - l₁) + ((l₁ - l₂) + i) = (t - l₂) + i by omega, val_deBruijnShiftAt]
        exact getElem_listShiftAt_ne hlt_x hik m₁
      exact hsub₁_at
    exact h1.trans (hu_at.symm.trans h2.symm)

private lemma wordSlice_shiftAt_eq_drop {α : Type*} [Add α] {n t l₁ l₂ : ℕ}
    (ht : 2 ≤ t) (hnt : 2 * t ≤ n) (hl₁ : 1 ≤ l₁) (hl₁_t : l₁ ≤ t) (hl₂ : 1 ≤ l₂)
    (hl₂₁ : l₂ ≤ l₁) (x : DeBruijnVertex α n) (m : α) :
    wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₂) (n - 2) =
      (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₁) (n - 2)).drop (l₁ - l₂) := by
  let sub₁ := wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₁) (n - 2)
  have hsub₁_len : sub₁.length = n - t + l₁ - 1 := by
    dsimp only [sub₁]
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hleft_len : (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₂) (n - 2)).length =
      n - t + l₂ - 1 := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  refine List.ext_getElem (by rw [hleft_len, List.length_drop]; change _ = sub₁.length - _; omega)
    fun i hi1 hi2 ↦ ?_
  rw [hleft_len] at hi1
  rw [getElem_wordSlice, List.getElem_drop, getElem_wordSlice]
  congr 1; omega

private lemma hasWordPeriod_of_hasWordPeriod_slice {α : Type*} {w : List α} {L g s len : ℕ}
    (hL : 0 < L) (hg : 0 < g) (hdvd : g ∣ L) (hs : s < L) (hsl : s + len ≤ w.length)
    (hL_le : L ≤ len) (hw : w.HasWordPeriod L)
    (hslice : ((w.drop s).take len).HasWordPeriod g) :
    w.HasWordPeriod g := by
  let sub := (w.drop s).take len
  have hsub_len : sub.length = len := by rw [List.length_take, List.length_drop]; omega
  rw [List.hasWordPeriod_iff]
  intro i hi
  have hi_lt : i < w.length := by omega
  let f (a : ℕ) : ℕ := (a + (L - s)) % L
  have hf_lt (a : ℕ) : f a < L := Nat.mod_lt _ hL
  have hf_sub (a : ℕ) : f a < sub.length := by rw [hsub_len]; exact lt_of_lt_of_le (hf_lt a) hL_le
  have hmod_step (a : ℕ) (ha : a < w.length) : w[a]'ha = sub[f a]'(hf_sub a) := by
    have hsf_lt : s + f a < w.length := by have := hf_lt a; omega
    have hmod_eq : (s + f a) % L = a % L := by
      calc (s + (a + (L - s)) % L) % L
          = (s % L + (a + (L - s)) % L % L) % L := Nat.add_mod _ _ _
        _ = (s + (a + (L - s))) % L := by rw [Nat.mod_mod, ← Nat.add_mod]
        _ = (a + L) % L := by congr 1; omega
        _ = a % L := Nat.add_mod_right a L
    have h1 := hw.getElem_eq_getElem_mod hL a ha
    have h2 := hw.getElem_eq_getElem_mod hL (s + f a) hsf_lt
    have hmod_val : w[a % L]'(lt_of_le_of_lt (Nat.mod_le a L) ha) =
        w[(s + f a) % L]'(lt_of_le_of_lt (Nat.mod_le _ L) hsf_lt) := by congr 1; exact hmod_eq.symm
    have hget_sub : sub[f a]'(hf_sub a) = w[s + f a]'hsf_lt := by
      simp only [sub, List.getElem_take, List.getElem_drop]
    exact (h1.trans (hmod_val.trans h2.symm)).trans hget_sub.symm
  have hg_lt (a : ℕ) : (a + (L - s)) % g < sub.length := by
    rw [hsub_len]
    exact lt_of_lt_of_le (Nat.mod_lt _ hg) (le_trans (Nat.le_of_dvd hL hdvd) hL_le)
  have hsub_eq (a : ℕ) : sub[f a]'(hf_sub a) = sub[(a + (L - s)) % g]'(hg_lt a) := by
    have h := hslice.getElem_eq_getElem_mod hg (f a) (hf_sub a)
    have hidx : f a % g = (a + (L - s)) % g := Nat.mod_mod_of_dvd _ hdvd
    exact h.trans (by congr 1)
  have hg_mod_add : (i + g + (L - s)) % g = (i + (L - s)) % g := by
    rw [show i + g + (L - s) = (i + (L - s)) + g by omega, Nat.add_mod_right]
  calc w[i + g]'hi
      = sub[f (i + g)]'(hf_sub (i + g)) := hmod_step (i + g) hi
    _ = sub[(i + g + (L - s)) % g]'(hg_lt (i + g)) := hsub_eq (i + g)
    _ = sub[(i + (L - s)) % g]'(hg_lt i) := by congr 1
    _ = sub[f i]'(hf_sub i) := (hsub_eq i).symm
    _ = w[i]'hi_lt := (hmod_step i hi_lt).symm

/-- Key coherence lemma for `optimalTIdentCode`: if for some `(m₁, l₁)` (`l₁ ∈ [1, t]`), the
extended factor `ext(m₁, l₁)` is minimally `l₁`-periodic, then `x ∉ optimalTIdentCode α n t`. -/
theorem not_mem_optimalTIdentCode_of_isMinimalPeriodic_ext {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {n t : ℕ}
    (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n)
    {x : DeBruijnVertex α n} {m₁ : α} {l₁ : ℕ} (hl₁ : l₁ ∈ Finset.Icc 1 t)
    (hext : ((wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (n - 2)) ++
      [x.val[n - 1]'(by rw [x.length_val]; omega) + m₁]).IsMinimalPeriodic l₁) :
    x ∉ optimalTIdentCode α n t := by
  rw [Finset.mem_Icc] at hl₁
  rw [mem_optimalTIdentCode_iff hn ht hnt]
  let sub (m : α) (l : ℕ) := wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (n - 2)
  let ext (m : α) (l : ℕ) := sub m l ++ [x.val[n - 1]'(by rw [x.length_val]; omega) + m]
  have hsub_len (m : α) {l : ℕ} (hl_pos : 1 ≤ l) (hl_t : l ≤ t) :
      (sub m l).length = n - t + l - 1 := by
    dsimp only [sub]
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hext_len (m : α) {l : ℕ} (hl_pos : 1 ≤ l) (hl_t : l ≤ t) :
      (ext m l).length = n - t + l := by
    simp only [ext, List.length_append, List.length_singleton]
    have := hsub_len m hl_pos hl_t; omega
  rintro (⟨m₂, l₂, hl₂, hsub₂, hnot_ext₂⟩ | ⟨hx_ne, hno_sub⟩)
  · rw [Finset.mem_Icc] at hl₂
    have hl₂_lt_nt : l₂ < n - t := by
      have h2l₂ : 2 * l₂ ≤ (sub m₂ l₂).length := hsub₂.two_mul_le_length
      have := hsub_len m₂ hl₂.1 hl₂.2
      omega
    apply hnot_ext₂
    by_cases hm : m₂ = m₁
    · subst hm
      rcases lt_trichotomy l₂ l₁ with hlt | rfl | hgt
      · have hdrop := wordSlice_shiftAt_eq_drop ht hnt hl₁.1 hl₁.2 hl₂.1 hlt.le x m₂
        have hp_sub₁ : (sub m₂ l₁).HasWordPeriod l₁ :=
          hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₂ l₁) _)
        have hper₁ : (sub m₂ l₂).HasWordPeriod l₁ := by
          dsimp only [sub]; rw [hdrop]; exact hp_sub₁.drop (l₁ - l₂)
        have hg_pos : 0 < Nat.gcd l₁ l₂ := Nat.gcd_pos_of_pos_left l₂ hl₁.1
        have hs2_len := hsub_len m₂ hl₂.1 hl₂.2
        have hgcd : (sub m₂ l₂).HasWordPeriod (Nat.gcd l₁ l₂) :=
          hper₁.gcd hl₁.1 hl₂.1 hsub₂.hasWordPeriod (by
            have : Nat.gcd l₁ l₂ ≥ 1 := hg_pos
            change _ ≤ (sub m₂ l₂).length
            omega)
        have hg_eq : Nat.gcd l₁ l₂ = l₂ := by
          by_contra hne
          exact hsub₂.2 (Nat.gcd l₁ l₂) hg_pos
            (lt_of_le_of_ne (Nat.le_of_dvd hl₂.1 (Nat.gcd_dvd_right l₁ l₂)) hne) hgcd
        have hdvd : l₂ ∣ l₁ := hg_eq ▸ Nat.gcd_dvd_left l₁ l₂
        have hs1_len := hsub_len m₂ hl₁.1 hl₁.2
        have hext_slice : sub m₂ l₂ =
            ((ext m₂ l₁).drop (l₁ - l₂)).take (n - t + l₂ - 1) := by
          dsimp only [sub, ext]
          have htake : ((wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₁) (n - 2) ++
              [x.val[n - 1]'(by rw [x.length_val]; omega) + m₂]).drop (l₁ - l₂)).take
              (n - t + l₂ - 1) =
              (wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₁) (n - 2)).drop (l₁ - l₂) := by
            change ((sub m₂ l₁ ++ _).drop _).take _ = (sub m₂ l₁).drop _
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            exact List.take_of_length_le (by rw [List.length_drop]; omega)
          exact hdrop.trans htake.symm
        have hext_per_l₂ : (ext m₂ l₁).HasWordPeriod l₂ := by
          have hle := hext_len m₂ hl₁.1 hl₁.2
          refine hasWordPeriod_of_hasWordPeriod_slice (s := l₁ - l₂) (len := n - t + l₂ - 1)
            hl₁.1 hl₂.1 hdvd (by omega) (by rw [hle]; omega) (by omega) hext.hasWordPeriod ?_
          rw [← hext_slice]
          exact hsub₂.hasWordPeriod
        exact False.elim (hext.2 l₂ hl₂.1 hlt hext_per_l₂)
      · exact hext
      · have hdrop := wordSlice_shiftAt_eq_drop ht hnt hl₂.1 hl₂.2 hl₁.1 hgt.le x m₂
        have hp_sub₁ : (sub m₂ l₁).HasWordPeriod l₁ :=
          hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₂ l₁) _)
        have hp_sub₂_on_1 : (sub m₂ l₁).HasWordPeriod l₂ := by
          dsimp only [sub]; rw [hdrop]; exact hsub₂.hasWordPeriod.drop (l₂ - l₁)
        have hg_pos : 0 < Nat.gcd l₂ l₁ := Nat.gcd_pos_of_pos_left l₁ hl₂.1
        have hs1 := hsub_len m₂ hl₁.1 hl₁.2
        have hs2 := hsub_len m₂ hl₂.1 hl₂.2
        have hgcd : (sub m₂ l₁).HasWordPeriod (Nat.gcd l₂ l₁) :=
          hp_sub₂_on_1.gcd hl₂.1 hl₁.1 hp_sub₁ (by
            have : 1 ≤ Nat.gcd l₂ l₁ := hg_pos
            change _ ≤ (sub m₂ l₁).length
            omega)
        have hsub₁_slice : sub m₂ l₁ =
            ((sub m₂ l₂).drop (l₂ - l₁)).take (n - t + l₁ - 1) := by
          have htake : ((sub m₂ l₂).drop (l₂ - l₁)).take (n - t + l₁ - 1) =
              (sub m₂ l₂).drop (l₂ - l₁) :=
            List.take_of_length_le (by rw [List.length_drop]; omega)
          rw [htake]
          exact hdrop
        have hsub₂_gcd : (sub m₂ l₂).HasWordPeriod (Nat.gcd l₂ l₁) := by
          refine hasWordPeriod_of_hasWordPeriod_slice (s := l₂ - l₁) (len := n - t + l₁ - 1)
            hl₂.1 hg_pos (Nat.gcd_dvd_left l₂ l₁) (by omega) (by rw [hs2]; omega)
            (by have := Nat.le_of_dvd hl₂.1 (Nat.gcd_dvd_left l₂ l₁); omega)
            hsub₂.hasWordPeriod ?_
          rw [← hsub₁_slice]
          exact hgcd
        have hg_lt : Nat.gcd l₂ l₁ < l₂ :=
          lt_of_le_of_lt (Nat.le_of_dvd hl₁.1 (Nat.gcd_dvd_right l₂ l₁)) hgt
        exact False.elim (hsub₂.2 (Nat.gcd l₂ l₁) hg_pos hg_lt hsub₂_gcd)
    · rcases le_or_gt l₂ l₁ with hle | hlt
      · have hslice_eq : sub m₂ l₂ =
            wordSlice (listShiftAt (ext m₁ l₁) (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (n - t + l₁ - 2) :=
          wordSlice_shiftAt_eq_of_le ht hnt hl₁.1 hl₁.2 hl₂.1 hle x m₁ m₂
        by_cases hfull : n = 2 * t ∧ l₁ = t
        · rcases hfull with ⟨hn_eq, rfl⟩
          have hl₂_lt : l₂ < l₁ := by omega
          have he_len := hext_len m₁ hl₁.1 hl₁.2
          have hs_len := hsub_len m₁ hl₁.1 hl₁.2
          have hL8 := dvd_and_hasWordPeriod_append_of_listShiftAt_wordSlice hl₂.1 hl₂_lt
            (by change (ext m₁ l₁).length = 2 * l₁; omega)
            hext.1 (m₂ - m₁) (by
              have hd_eq : wordSlice (listShiftAt (ext m₁ l₁) (l₁ - 1) (m₂ - m₁)) (l₁ - l₂)
                  (2 * l₁ - 2) = sub m₂ l₂ := by
                rw [hslice_eq, show n - l₁ + l₁ - 2 = 2 * l₁ - 2 by omega]
              rwa [hd_eq])
          have hex_end : (ext m₁ l₁)[2 * l₁ - 1]'(by omega) =
              x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ := by
            simp only [ext]
            rw [List.getElem_append_right (by omega)]
            have hidx : 2 * l₁ - 1 - (sub m₁ l₁).length = 0 := by omega
            simp [hidx]
          have hsum : x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ + (m₂ - m₁) =
              x.val[n - 1]'(by rw [x.length_val]; omega) + m₂ := by
            rw [add_assoc, add_sub_cancel]
          have hper₂ : (ext m₂ l₂).HasWordPeriod l₂ := by
            change (sub m₂ l₂ ++ [x.val[n - 1]'(by rw [x.length_val]; omega) + m₂]).HasWordPeriod l₂
            have hd_eq : sub m₂ l₂ =
                wordSlice (listShiftAt (ext m₁ l₁) (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (2 * l₁ - 2) := by
              rw [hslice_eq, show n - l₁ + l₁ - 2 = 2 * l₁ - 2 by omega]
            rw [hd_eq, ← hsum, ← hex_end]
            exact hL8.2.2.2
          exact isMinimalPeriodic_append_singleton_of_hasWordPeriod hsub₂ hper₂
        · have hl₁_lt_nt : l₁ < n - t := by omega
          have he_len := hext_len m₁ hl₁.1 hl₁.2
          have hnot := not_hasWordPeriod_wordSlice_listShiftAt hext.1
            (i := l₁ - l₂) (j := n - t + l₁ - 2) (k := l₁ - 1)
            (by omega) (by omega) (by change _ < (ext m₁ l₁).length; omega)
            (Or.inr (by omega)) (sub_ne_zero.mpr hm) hl₂.1 hle (by omega)
          rw [← hslice_eq] at hnot
          exact False.elim (hnot hsub₂.hasWordPeriod)
      · have hslice_eq : sub m₁ l₁ =
            wordSlice (listShiftAt (ext m₂ l₂) (l₂ - 1) (m₁ - m₂)) (l₂ - l₁) (n - t + l₂ - 2) :=
          wordSlice_shiftAt_eq_of_le ht hnt hl₂.1 hl₂.2 hl₁.1 hlt.le x m₂ m₁
        let w : List α := (sub m₂ l₂).drop (l₂ - l₁)
        have hs1 := hsub_len m₁ hl₁.1 hl₁.2
        have hs2 := hsub_len m₂ hl₂.1 hl₂.2
        have he2 := hext_len m₂ hl₂.1 hl₂.2
        have hw_len : w.length = n - t + l₁ - 1 := by
          dsimp only [w]; rw [List.length_drop]; omega
        have hw_per : w.HasWordPeriod l₂ := hsub₂.hasWordPeriod.drop (l₂ - l₁)
        have hsub₁_eq_w : sub m₁ l₁ = listShiftAt w (l₁ - 1) (m₁ - m₂) := by
          refine List.ext_getElem (by rw [length_listShiftAt]; omega) fun i hi1 hi2 ↦ ?_
          have hhi1 : i < n - t + l₁ - 1 := by
            change i < (sub m₁ l₁).length at hi1; omega
          have hlt_ext : (l₂ - l₁) + i < (ext m₂ l₂).length := by omega
          have hlt_sub₂ : (l₂ - l₁) + i < (sub m₂ l₂).length := by omega
          have hlt_w : i < w.length := by omega
          have hslice_get : (sub m₁ l₁)[i]'hi1 =
              (listShiftAt (ext m₂ l₂) (l₂ - 1) (m₁ - m₂))[(l₂ - l₁) + i]'(by
                rw [length_listShiftAt]; exact hlt_ext) := by
            simp only [hslice_eq, getElem_wordSlice]
          rw [hslice_get]
          by_cases hik : i = l₁ - 1
          · subst hik
            have hidx_eq : l₂ - l₁ + (l₁ - 1) = l₂ - 1 := by omega
            have hL : (listShiftAt (ext m₂ l₂) (l₂ - 1) (m₁ - m₂))[l₂ - l₁ + (l₁ - 1)]'(by
                rw [length_listShiftAt]; exact hlt_ext) =
                (ext m₂ l₂)[l₂ - 1]'(by omega) + (m₁ - m₂) := by
              simp only [hidx_eq]
              exact getElem_listShiftAt_self (by omega) (m₁ - m₂)
            have hR : (listShiftAt w (l₁ - 1) (m₁ - m₂))[l₁ - 1]'hi2 =
                w[l₁ - 1]'hlt_w + (m₁ - m₂) :=
              getElem_listShiftAt_self hlt_w (m₁ - m₂)
            rw [hL, hR]
            simp only [ext, w]
            rw [List.getElem_append_left (by omega), List.getElem_drop]
            congr 2; omega
          · rw [getElem_listShiftAt_ne hlt_ext (by omega), getElem_listShiftAt_ne hlt_w hik]
            simp only [ext, w]
            rw [List.getElem_append_left hlt_sub₂, List.getElem_drop]
        have hw_sa : w.HasStrictPeriod l₂ ∨ w.HasAlmostPeriod l₂ := by
          by_cases hlen2 : 2 * l₂ ≤ w.length
          · exact Or.inl ⟨hl₂.1, hlen2, hw_per⟩
          · exact Or.inr ⟨hl₂.1, Nat.lt_of_not_ge hlen2, hw_per⟩
        have hsub₁_per : (listShiftAt w (l₁ - 1) (m₁ - m₂)).HasStrictPeriod l₁ := by
          rw [← hsub₁_eq_w]
          refine ⟨hl₁.1, ?_, hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₁ l₁) _)⟩
          omega
        have hk_w : l₁ - 1 < w.length := by omega
        obtain ⟨m', hm'⟩ := berstelBoasson_listShiftAt hlt.le (by omega) hw_sa hk_w hsub₁_per
        let g := Nat.gcd l₂ l₁
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₁ hl₂.1
        have hlt_kl2 : (l₁ - 1) + l₂ < w.length := by omega
        have hlt_kl1 : (l₁ - 1) + l₁ < w.length := by omega
        have hw_12 : w[(l₁ - 1) + l₂]'hlt_kl2 = w[(l₁ - 1) + l₁]'hlt_kl1 := by
          have hm1 := hm'.2.2.getElem_eq_getElem_mod hg_pos ((l₁ - 1) + l₂)
            (by rw [length_listShiftAt]; exact hlt_kl2)
          have hm2 := hm'.2.2.getElem_eq_getElem_mod hg_pos ((l₁ - 1) + l₁)
            (by rw [length_listShiftAt]; exact hlt_kl1)
          have hmod_g : ((l₁ - 1) + l₂) % g = ((l₁ - 1) + l₁) % g := by
            have hd1 : Nat.ModEq g l₂ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left l₂ l₁)
            have hd2 : Nat.ModEq g l₁ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right l₂ l₁)
            exact Nat.ModEq.add_left (l₁ - 1) (hd1.trans hd2.symm)
          have heq_m' : (listShiftAt w (l₁ - 1) m')[(l₁ - 1) + l₂]'(by
              rw [length_listShiftAt]; exact hlt_kl2) =
              (listShiftAt w (l₁ - 1) m')[(l₁ - 1) + l₁]'(by
              rw [length_listShiftAt]; exact hlt_kl1) := by
            rw [hm1, hm2]; congr 1
          rw [getElem_listShiftAt_ne hlt_kl2 (by omega) m',
            getElem_listShiftAt_ne hlt_kl1 (by omega) m'] at heq_m'
          exact heq_m'
        have hw_k_l2 : w[l₁ - 1]'hk_w = w[(l₁ - 1) + l₂]'hlt_kl2 :=
          ((List.hasWordPeriod_iff.mp hw_per) (l₁ - 1) hlt_kl2).symm
        have hs1_k_l1 : (listShiftAt w (l₁ - 1) (m₁ - m₂))[l₁ - 1]'(by
            rw [length_listShiftAt]; exact hk_w) =
            (listShiftAt w (l₁ - 1) (m₁ - m₂))[(l₁ - 1) + l₁]'(by
            rw [length_listShiftAt]; exact hlt_kl1) :=
          ((List.hasWordPeriod_iff.mp hsub₁_per.2.2) (l₁ - 1)
            (by rw [length_listShiftAt]; exact hlt_kl1)).symm
        rw [getElem_listShiftAt_self hk_w,
          getElem_listShiftAt_ne hlt_kl1 (by omega) (m₁ - m₂), ← hw_12, ← hw_k_l2] at hs1_k_l1
        have hm_zero : m₁ - m₂ = 0 :=
          add_left_cancel (hs1_k_l1.trans (add_zero (w[l₁ - 1]'hk_w)).symm)
        exact False.elim (hm (sub_eq_zero.mp hm_zero).symm)
  · by_cases hfull : n = 2 * t ∧ l₁ = t
    · rcases hfull with ⟨hn_eq, rfl⟩
      have he_len := hext_len m₁ hl₁.1 hl₁.2
      have hs_len := hsub_len m₁ hl₁.1 hl₁.2
      have hper_t := (List.hasWordPeriod_iff.mp hext.hasWordPeriod) (l₁ - 1)
        (by change l₁ - 1 + l₁ < (ext m₁ l₁).length; omega)
      have hleft : (ext m₁ l₁)[l₁ - 1]'(by omega) =
          x.val[l₁ - 1]'(by rw [x.length_val]; omega) + m₁ := by
        simp only [ext]
        rw [List.getElem_append_left (by omega)]
        simp only [sub, getElem_wordSlice, show (l₁ - l₁) + (l₁ - 1) = l₁ - 1 by omega,
          val_deBruijnShiftAt]
        exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m₁
      have hright : (ext m₁ l₁)[l₁ - 1 + l₁]'(by omega) =
          x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ := by
        simp only [ext]
        rw [List.getElem_append_right (by omega)]
        simp [show l₁ - 1 + l₁ - (sub m₁ l₁).length = 0 by omega]
      rw [hleft, hright] at hper_t
      exact hx_ne (add_right_cancel hper_t.symm)
    · have hl₁_lt_nt : l₁ < n - t := by omega
      have hs_len := hsub_len m₁ hl₁.1 hl₁.2
      have he_len := hext_len m₁ hl₁.1 hl₁.2
      have hsub_per : (sub m₁ l₁).HasWordPeriod l₁ :=
        hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₁ l₁) _)
      have hsub₁_min : (sub m₁ l₁).IsMinimalPeriodic l₁ := by
        refine ⟨⟨hl₁.1, by omega, hsub_per⟩,
          fun k hk0 hkl hk_per ↦ ?_⟩
        let g := Nat.gcd l₁ k
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hl₁.1
        have hg_lt : g < l₁ := lt_of_le_of_lt (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right l₁ k)) hkl
        have hsub_g : (sub m₁ l₁).HasWordPeriod g :=
          hsub_per.gcd hl₁.1 hk0 hk_per (by
            have : 1 ≤ g := hg_pos
            change _ ≤ (sub m₁ l₁).length; omega)
        have hext_g : (ext m₁ l₁).HasWordPeriod g := by
          rw [List.hasWordPeriod_iff]
          intro i hi
          have hi' : i + g < n - t + l₁ := by change i + g < (ext m₁ l₁).length at hi; omega
          by_cases hi_sub : i + g < n - t + l₁ - 1
          · change (sub m₁ l₁ ++ _)[i + g]'(by simp; omega) = (sub m₁ l₁ ++ _)[i]'(by simp; omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact (List.hasWordPeriod_iff.mp hsub_g) i (by omega)
          · have hi_eq : i + g = n - t + l₁ - 1 := by omega
            have hi_lt_sub : i < (sub m₁ l₁).length := by omega
            have hlast : (ext m₁ l₁)[i + g]'hi =
                x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ := by
              change (sub m₁ l₁ ++ _)[i + g]'(by simp; omega) = _
              rw [List.getElem_append_right (by omega)]
              simp [show i + g - (sub m₁ l₁).length = 0 by omega]
            have hext_i : (ext m₁ l₁)[i]'(by omega) = (sub m₁ l₁)[i]'hi_lt_sub := by
              change (sub m₁ l₁ ++ _)[i]'(by simp; omega) = _
              exact List.getElem_append_left hi_lt_sub
            have hidx_sub_lt : (sub m₁ l₁).length - l₁ < (sub m₁ l₁).length := by omega
            have hext_l := (List.hasWordPeriod_iff.mp hext.hasWordPeriod)
              ((sub m₁ l₁).length - l₁) (by change _ < (ext m₁ l₁).length; omega)
            have hext_l_rhs : (ext m₁ l₁)[(sub m₁ l₁).length - l₁]'(by omega) =
                (sub m₁ l₁)[(sub m₁ l₁).length - l₁]'hidx_sub_lt :=
              List.getElem_append_left hidx_sub_lt
            have hext_l_lhs : (ext m₁ l₁)[(sub m₁ l₁).length - l₁ + l₁]'(by omega) =
                x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ := by
              change (sub m₁ l₁ ++ _)[_]'(by simp; omega) = _
              have hadd_len : (sub m₁ l₁).length - l₁ + l₁ = (sub m₁ l₁).length :=
                Nat.sub_add_cancel (by omega)
              rw [List.getElem_append_right (by omega)]
              simp [hadd_len]
            have ha_eq_sub : x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ =
                (sub m₁ l₁)[(sub m₁ l₁).length - l₁]'hidx_sub_lt :=
              hext_l_lhs.symm.trans (hext_l.trans hext_l_rhs)
            have hmod1 := hsub_g.getElem_eq_getElem_mod hg_pos i hi_lt_sub
            have hmod2 := hsub_g.getElem_eq_getElem_mod hg_pos ((sub m₁ l₁).length - l₁)
              hidx_sub_lt
            have hmod_eq : i % g = ((sub m₁ l₁).length - l₁) % g := by
              have hl₁_mod : Nat.ModEq g l₁ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left l₁ k)
              have hadd_mod : Nat.ModEq g (i + g) ((sub m₁ l₁).length - l₁ + l₁) := by
                have hsum : i + g = (sub m₁ l₁).length - l₁ + l₁ := by omega
                rw [hsum]
              have h1 : Nat.ModEq g i (i + g) := by
                change i % g = (i + g) % g
                exact (Nat.add_mod_right i g).symm
              have h2 : Nat.ModEq g ((sub m₁ l₁).length - l₁ + l₁) ((sub m₁ l₁).length - l₁) := by
                simpa using (Nat.ModEq.refl ((sub m₁ l₁).length - l₁)).add hl₁_mod
              exact h1.trans (hadd_mod.trans h2)
            have hsub_val : (sub m₁ l₁)[i]'hi_lt_sub =
                (sub m₁ l₁)[(sub m₁ l₁).length - l₁]'hidx_sub_lt := by
              rw [hmod1, hmod2]; congr 1
            rw [hlast, hext_i, ha_eq_sub, hsub_val]
        exact hext.2 g hg_pos hg_lt hext_g
      exact hno_sub m₁ l₁ (Finset.mem_Icc.mpr hl₁) hsub₁_min

/-- If `m ≠ 0`, at least one of `x` and `deBruijnShiftAt x (t - 1) m` belongs to
`optimalTIdentCode α n t`. -/
theorem exists_mem_optimalTIdentCode_of_shiftAt_ne {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {n t : ℕ}
    (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n)
    (x : DeBruijnVertex α n) {m : α} (hm : m ≠ 0) :
    x ∈ optimalTIdentCode α n t ∨ deBruijnShiftAt x (t - 1) m ∈ optimalTIdentCode α n t := by
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨hx_not, hy_not⟩ := hnone
  let y := deBruijnShiftAt x (t - 1) m
  have hy_sub (m' : α) (l : ℕ) :
      wordSlice (deBruijnShiftAt y (t - 1) m').val (t - l) (n - 2) =
        wordSlice (deBruijnShiftAt x (t - 1) (m + m')).val (t - l) (n - 2) := by
    simp only [y, val_deBruijnShiftAt, listShiftAt_listShiftAt]
  have hy_last : y.val[n - 1]'(by rw [y.length_val]; omega) =
      x.val[n - 1]'(by rw [x.length_val]; omega) := by
    simp only [y, val_deBruijnShiftAt]
    exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega) m
  have hy_t : y.val[t - 1]'(by rw [y.length_val]; omega) =
      x.val[t - 1]'(by rw [x.length_val]; omega) + m := by
    simp only [y, val_deBruijnShiftAt]
    exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m
  rw [mem_optimalTIdentCode_iff hn ht hnt] at hx_not hy_not
  by_cases hex_sub : ∃ m₁ : α, ∃ l₁ ∈ Finset.Icc 1 t,
      (wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (n - 2)).IsMinimalPeriodic l₁
  · obtain ⟨m₁, l₁, hl₁, hsub₁⟩ := hex_sub
    have hext₁ : ((wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (n - 2)) ++
        [x.val[n - 1]'(by rw [x.length_val]; omega) + m₁]).IsMinimalPeriodic l₁ := by
      by_contra hnot
      exact hx_not (Or.inl ⟨m₁, l₁, hl₁, hsub₁, hnot⟩)
    have hsub₂ :
        (wordSlice (deBruijnShiftAt y (t - 1) (m₁ - m)).val
          (t - l₁) (n - 2)).IsMinimalPeriodic l₁ := by
      rw [hy_sub, add_sub_cancel]; exact hsub₁
    have hext₂ : ((wordSlice (deBruijnShiftAt y (t - 1) (m₁ - m)).val (t - l₁) (n - 2)) ++
        [y.val[n - 1]'(by rw [y.length_val]; omega) + (m₁ - m)]).IsMinimalPeriodic l₁ := by
      by_contra hnot
      exact hy_not (Or.inl ⟨m₁ - m, l₁, hl₁, hsub₂, hnot⟩)
    have hp1 := (hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub₁).mp hext₁.hasWordPeriod
    rw [hy_sub, add_sub_cancel] at hext₂
    have hp2 := (hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub₁).mp hext₂.hasWordPeriod
    rw [hy_last] at hp2
    have hm_zero : x.val[n - 1]'(by rw [x.length_val]; omega) + m₁ =
        x.val[n - 1]'(by rw [x.length_val]; omega) + (m₁ - m) := hp1.trans hp2.symm
    have h0 : m₁ = m₁ - m := add_left_cancel hm_zero
    have h1 : m₁ - m + m = m₁ := sub_add_cancel m₁ m
    rw [← h0] at h1
    exact hm (add_left_cancel (h1.trans (add_zero m₁).symm))
  · push Not at hex_sub
    have hx_eq : x.val[t - 1]'(by rw [x.length_val]; omega) =
        x.val[n - 1]'(by rw [x.length_val]; omega) := by
      by_contra hne; exact hx_not (Or.inr ⟨hne, hex_sub⟩)
    have hy_ne : y.val[t - 1]'(by rw [y.length_val]; omega) ≠
        y.val[n - 1]'(by rw [y.length_val]; omega) := by
      rw [hy_t, hy_last, hx_eq]
      intro hadd
      exact hm (add_left_cancel (hadd.trans (add_zero _).symm))
    refine hy_not (Or.inr ⟨hy_ne, fun m' l' hl' ↦ ?_⟩)
    rw [hy_sub]
    exact hex_sub (m + m') l' hl'

/-- Every length-`m` prefix `w` (`4 ≤ m`) has a unique extension `deBruijnSnoc w j` outside
`optimalTIdentCode α (m + 1) t`. -/
theorem exists_unique_not_mem_optimalTIdentCode_snoc {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {m t : ℕ}
    (hm : 4 ≤ m) (ht : 2 ≤ t) (hmt : 2 * t ≤ m + 1) (w : DeBruijnVertex α m) :
    ∃! j : α, deBruijnSnoc w j ∉ optimalTIdentCode α (m + 1) t := by
  have hn : 5 ≤ m + 1 := by omega
  let x₀ : DeBruijnVertex α (m + 1) := deBruijnSnoc w 0
  have hsub_idx : m + 1 - 2 = m - 1 := by omega
  have hsub_eq (j r : α) (l : ℕ) (hl_t : l ≤ t) :
      wordSlice (deBruijnShiftAt (deBruijnSnoc w j) (t - 1) r).val (t - l) (m - 1) =
        wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1) := by
    have hlen1 :
        (wordSlice (deBruijnShiftAt (deBruijnSnoc w j) (t - 1) r).val (t - l) (m - 1)).length =
          m + 1 - t + l - 1 := by
      rw [length_wordSlice (by omega)
        (by rw [(deBruijnShiftAt (deBruijnSnoc w j) _ _).length_val]; omega)]
      omega
    have hlen2 : (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1)).length =
        m + 1 - t + l - 1 := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x₀ _ _).length_val]; omega)]; omega
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun i hi1 hi2 ↦ ?_
    rw [hlen1] at hi1
    rw [getElem_wordSlice, getElem_wordSlice]
    have hi_lt_w : (t - l) + i < w.val.length := by rw [w.length_val]; omega
    have hi_lt_snoc : (t - l) + i < (deBruijnSnoc w j).val.length := by
      rw [(deBruijnSnoc w j).length_val]; omega
    have hi_lt_x0 : (t - l) + i < x₀.val.length := by rw [x₀.length_val]; omega
    by_cases hik : (t - l) + i = t - 1
    · have hL : (deBruijnShiftAt (deBruijnSnoc w j) (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt (deBruijnSnoc w j) _ _).length_val]; omega) =
          w.val[t - 1]'(by rw [w.length_val]; omega) + r := by
        simp only [hik, val_deBruijnShiftAt]
        rw [getElem_listShiftAt_self (by rw [(deBruijnSnoc w j).length_val]; omega)]
        simp only [val_deBruijnSnoc]
        rw [List.getElem_append_left (by rw [w.length_val]; omega)]
      have hR : (deBruijnShiftAt x₀ (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt x₀ _ _).length_val]; omega) =
          w.val[t - 1]'(by rw [w.length_val]; omega) + r := by
        simp only [hik, val_deBruijnShiftAt]
        rw [getElem_listShiftAt_self (by rw [x₀.length_val]; omega)]
        simp only [x₀, val_deBruijnSnoc]
        rw [List.getElem_append_left (by rw [w.length_val]; omega)]
      exact hL.trans hR.symm
    · have hL : (deBruijnShiftAt (deBruijnSnoc w j) (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt (deBruijnSnoc w j) _ _).length_val]; omega) =
          w.val[(t - l) + i]'hi_lt_w := by
        simp only [val_deBruijnShiftAt]
        rw [getElem_listShiftAt_ne hi_lt_snoc hik r]
        simp only [val_deBruijnSnoc]
        exact List.getElem_append_left hi_lt_w
      have hR : (deBruijnShiftAt x₀ (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt x₀ _ _).length_val]; omega) =
          w.val[(t - l) + i]'hi_lt_w := by
        simp only [val_deBruijnShiftAt]
        rw [getElem_listShiftAt_ne hi_lt_x0 hik r]
        simp only [x₀, val_deBruijnSnoc]
        exact List.getElem_append_left hi_lt_w
      exact hL.trans hR.symm
  have hlast (j : α) :
      (deBruijnSnoc w j).val[m]'(by rw [(deBruijnSnoc w j).length_val]; omega) = j := by
    simp only [val_deBruijnSnoc]
    rw [List.getElem_append_right (by rw [w.length_val])]
    simp [w.length_val]
  have ht_coord (j : α) :
      (deBruijnSnoc w j).val[t - 1]'(by rw [(deBruijnSnoc w j).length_val]; omega) =
        w.val[t - 1]'(by rw [w.length_val]; omega) := by
    simp only [val_deBruijnSnoc]
    exact List.getElem_append_left (by rw [w.length_val]; omega)
  by_cases hex : ∃ r : α, ∃ l ∈ Finset.Icc 1 t,
      (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1)).IsMinimalPeriodic l
  · obtain ⟨r, l, hl, hsub⟩ := hex
    have hl_mem := hl
    rw [Finset.mem_Icc] at hl
    have hsub_len : (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1)).length =
        m + 1 - t + l - 1 := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x₀ _ _).length_val]; omega)]; omega
    have hidx_lt : (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1)).length - l <
        (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1)).length :=
      Nat.sub_lt (by omega) hsub.pos
    let a := (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1))[
      (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (m - 1)).length - l]'hidx_lt
    let j₀ := a - r
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · have hext_per : (wordSlice (deBruijnShiftAt (deBruijnSnoc w j₀) (t - 1) r).val
          (t - l) (m + 1 - 2) ++
          [(deBruijnSnoc w j₀).val[m + 1 - 1]'(by
            rw [(deBruijnSnoc w j₀).length_val]; omega) + r]).IsMinimalPeriodic l := by
        simp only [Nat.add_sub_cancel, hsub_idx]
        rw [hsub_eq j₀ r l hl.2, hlast j₀]
        refine isMinimalPeriodic_append_singleton_of_hasWordPeriod hsub ?_
        rw [hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub]
        simp [j₀, a]
      exact not_mem_optimalTIdentCode_of_isMinimalPeriodic_ext hn ht hmt hl_mem hext_per
    · by_contra hne
      apply hj
      rw [mem_optimalTIdentCode_iff hn ht hmt]
      refine Or.inl ⟨r, l, hl_mem, ?_, fun hext_j ↦ ?_⟩
      · simp only [hsub_idx]; rw [hsub_eq j r l hl.2]; exact hsub
      · simp only [Nat.add_sub_cancel, hsub_idx] at hext_j
        rw [hsub_eq j r l hl.2, hlast j] at hext_j
        have hp := (hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub).mp
          hext_j.hasWordPeriod
        exact hne (eq_sub_of_add_eq hp)
  · push Not at hex
    let j₀ := w.val[t - 1]'(by rw [w.length_val]; omega)
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · dsimp only
      rw [mem_optimalTIdentCode_iff hn ht hmt, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, l, hl, hsub, _⟩
        rw [Finset.mem_Icc] at hl
        simp only [hsub_idx] at hsub
        rw [hsub_eq j₀ r l hl.2] at hsub
        exact hex r l (Finset.mem_Icc.mpr hl) hsub
      · rintro ⟨hne, _⟩
        exact hne ((ht_coord j₀).trans (hlast j₀).symm)
    · by_contra hne
      apply hj
      rw [mem_optimalTIdentCode_iff hn ht hmt]
      refine Or.inr ⟨?_, fun r l hl ↦ ?_⟩
      · simp only [Nat.add_sub_cancel]; rw [ht_coord j, hlast j]; exact Ne.symm hne
      · rw [Finset.mem_Icc] at hl
        simp only [hsub_idx]
        rw [hsub_eq j r l hl.2]
        exact hex r l (Finset.mem_Icc.mpr hl)

/-- **Theorem 3.6 (`\label{MPMain}`, cardinality)**: for `5 ≤ n`, `2 ≤ t`, `2 * t ≤ n`,
`(optimalTIdentCode α n t).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem card_optimalTIdentCode {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {n t : ℕ} (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n) :
    (optimalTIdentCode α n t).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  let S := optimalTIdentCode α (m + 1) t
  have hpart : S = Finset.univ.biUnion (fun w : DeBruijnVertex α m ↦
      (Finset.univ : Finset α).image (deBruijnSnoc w) ∩ S) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, Finset.mem_image, true_and]
    constructor
    · intro hx
      refine ⟨deBruijnPrefix x, ⟨x.val[m]'(by rw [x.length_val]; omega), ?_⟩, hx⟩
      exact (deBruijnEq_snoc_prefix x).symm
    · rintro ⟨_, ⟨_, rfl⟩, hx⟩; exact hx
  have hdisj : ((Finset.univ : Finset (DeBruijnVertex α m)) : Set _).PairwiseDisjoint
      (fun w : DeBruijnVertex α m ↦ (Finset.univ : Finset α).image (deBruijnSnoc w) ∩ S) := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).1
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₂).1
    have hp := congrArg deBruijnPrefix h2
    simpa [deBruijnPrefix_snoc] using hp.symm
  have hfiber (w : DeBruijnVertex α m) :
      ((Finset.univ : Finset α).image (deBruijnSnoc w) ∩ S).card = Fintype.card α - 1 := by
    obtain ⟨j₀, hj₀_not, hj₀_uniq⟩ :=
      exists_unique_not_mem_optimalTIdentCode_snoc (by omega) ht hnt w
    have hinj : Function.Injective (deBruijnSnoc w) := fun a b hab ↦ by
      have hval := congrArg DeBruijnVertex.val hab
      simpa [val_deBruijnSnoc] using hval
    have heq : (Finset.univ : Finset α).image (deBruijnSnoc w) ∩ S =
        (Finset.univ.erase j₀).image (deBruijnSnoc w) := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, Finset.mem_erase]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hjS⟩
        exact ⟨j, ⟨fun hj_eq ↦ hj₀_not (hj_eq ▸ hjS), trivial⟩, rfl⟩
      · rintro ⟨j, ⟨hj_ne, _⟩, rfl⟩
        refine ⟨⟨j, trivial, rfl⟩, ?_⟩
        by_contra hj_not
        exact hj_ne (hj₀_uniq j hj_not)
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  change S.card = _
  rw [hpart, Finset.card_biUnion hdisj]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, DeBruijnVertex.card, smul_eq_mul]

end OptimalTIdentConstruction

end Papers.arxiv_1412_5842
