module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, Jonathan I. Hall, Hung-ping
   Tsao, "Combinatorial Interpretation of General Eulerian Numbers", arXiv:1406.7317 (v1),
   https://arxiv.org/abs/1406.7317v1, DOI: https://doi.org/10.1155/2014/870596. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_7317.BoundarySets

/-!
# Permutation Extensions and Swap Weak-Excedance Lemmas

This module provides the shared permutation-extension and right-transposition weak-excedance
transition lemmas used by the Table 1 (`BoundaryRecurrenceAW`) and Table 2 (`BoundaryRecurrenceBW`)
combinatorial bijections for Section 3 of *Combinatorial Interpretation of General Eulerian
Numbers* (`arXiv:1406.7317v1`).

## Main declarations

* `extLast`, `restrictOfFixLast`: extension of `Perm (Fin m)` to `Perm (Fin (m + 1))` fixing
  `Fin.last m`, and its inverse on permutations fixing `Fin.last m`.
* `weakExcedanceCount_extLast`, `weakExcedanceCount_extLast_swap_last`,
  `weakExcedanceCount_extLast_swap_pred`, `weakExcedanceCount_extLast_swap_last_pred`,
  `weakExcedanceCount_extLast_swap_zero_pred_last`: exact weak-excedance count transitions for
  the five right-swap insertion patterns appearing in Tables 1 and 2.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Insertion patterns for Table 1 and Table 2 (`main.tex:344-461`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm

/-! ### Extending and restricting permutations fixing `Fin.last m` -/

/-- Extend a permutation `p : Perm (Fin m)` to `Perm (Fin (m + 1))` by fixing `Fin.last m`. -/
def extLast {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) fun i ↦ (p i).castSucc
  invFun := Fin.lastCases (Fin.last m) fun i ↦ (p⁻¹ i).castSucc
  left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

/-- Action of `extLast p` on `i.castSucc`. -/
@[simp, grind =]
theorem extLast_castSucc {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    extLast p i.castSucc = (p i).castSucc := by
  change Fin.lastCases (Fin.last m) (fun i ↦ (p i).castSucc) i.castSucc = (p i).castSucc
  exact Fin.lastCases_castSucc i

/-- Action of `extLast p` on `Fin.last m`. -/
@[simp, grind =]
theorem extLast_last {m : ℕ} (p : Perm (Fin m)) : extLast p (Fin.last m) = Fin.last m := by
  change Fin.lastCases (Fin.last m) (fun i ↦ (p i).castSucc) (Fin.last m) = Fin.last m
  exact Fin.lastCases_last

/-- Restrict a permutation `π : Perm (Fin (m + 1))` fixing `Fin.last m` to `Perm (Fin m)`. -/
def restrictOfFixLast {m : ℕ} (π : Perm (Fin (m + 1))) (h : π (Fin.last m) = Fin.last m) :
    Perm (Fin m) where
  toFun := fun i ↦
    ⟨(π i.castSucc).val, by
      have hne : π i.castSucc ≠ Fin.last m := fun he ↦
        (Fin.castSucc_lt_last i).ne (π.injective (he.trans h.symm))
      have hlt := (π i.castSucc).isLt
      have hval : (π i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext hv)
      omega⟩
  invFun := fun i ↦
    ⟨(π⁻¹ i.castSucc).val, by
      have hinv : π⁻¹ (Fin.last m) = Fin.last m :=
        (Equiv.symm_apply_eq π).mpr h.symm
      have hne : π⁻¹ i.castSucc ≠ Fin.last m := fun he ↦
        (Fin.castSucc_lt_last i).ne (π⁻¹.injective (he.trans hinv.symm))
      have hlt := (π⁻¹ i.castSucc).isLt
      have hval : (π⁻¹ i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext hv)
      omega⟩
  left_inv := fun i ↦ by
    apply Fin.ext
    have h1 : (⟨(π i.castSucc).val, by
        have hne : π i.castSucc ≠ Fin.last m := fun he ↦
          (Fin.castSucc_lt_last i).ne (π.injective (he.trans h.symm))
        have hlt := (π i.castSucc).isLt
        have hval : (π i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext hv)
        omega⟩ : Fin m).castSucc = π i.castSucc := Fin.ext rfl
    change (π⁻¹ _).val = i.val
    rw [h1, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    rfl
  right_inv := fun i ↦ by
    apply Fin.ext
    have h1 : (⟨(π⁻¹ i.castSucc).val, by
        have hinv : π⁻¹ (Fin.last m) = Fin.last m :=
          (Equiv.symm_apply_eq π).mpr h.symm
        have hne : π⁻¹ i.castSucc ≠ Fin.last m := fun he ↦
          (Fin.castSucc_lt_last i).ne (π⁻¹.injective (he.trans hinv.symm))
        have hlt := (π⁻¹ i.castSucc).isLt
        have hval : (π⁻¹ i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext hv)
        omega⟩ : Fin m).castSucc = π⁻¹ i.castSucc := Fin.ext rfl
    change (π _).val = i.val
    rw [h1, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    rfl

/-- Applying `restrictOfFixLast π h` to `i` preserves `.castSucc`. -/
@[simp, grind =]
theorem restrictOfFixLast_castSucc {m : ℕ} (π : Perm (Fin (m + 1)))
    (h : π (Fin.last m) = Fin.last m) (i : Fin m) :
    (restrictOfFixLast π h i).castSucc = π i.castSucc := by
  rw [restrictOfFixLast]
  exact Fin.ext rfl

/-- `extLast` is left-inverse to `restrictOfFixLast`. -/
@[simp, grind =]
theorem extLast_restrictOfFixLast {m : ℕ} (π : Perm (Fin (m + 1)))
    (h : π (Fin.last m) = Fin.last m) : extLast (restrictOfFixLast π h) = π := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [extLast_last, h]
  · rw [extLast_castSucc, restrictOfFixLast_castSucc]

/-- `restrictOfFixLast` is left-inverse to `extLast`. -/
@[simp, grind =]
theorem restrictOfFixLast_extLast {m : ℕ} (p : Perm (Fin m)) :
    restrictOfFixLast (extLast p) (extLast_last p) = p := by
  ext i
  have h := restrictOfFixLast_castSucc (extLast p) (extLast_last p) i
  rw [extLast_castSucc] at h
  exact congrArg Fin.val (Fin.castSucc_injective m h)

/-! ### Weak-excedance transition lemmas for the five swap insertion patterns -/

private lemma weakExcedanceCount_eq_of_agree_outside {m : ℕ} (p : Perm (Fin m))
    (σ : Perm (Fin (m + 1))) (S : Finset (Fin m))
    (hagree : ∀ i : Fin m, i ∉ S → σ i.castSucc = (p i).castSucc) :
    σ.weakExcedanceCount + (S.filter fun i ↦ i ≤ p i).card =
      p.weakExcedanceCount +
        ((insert (Fin.last m) (S.image Fin.castSucc)).filter fun j ↦ j ≤ σ j).card := by
  let T : Finset (Fin (m + 1)) := insert (Fin.last m) (S.image Fin.castSucc)
  have hsdiff : σ.weakExcedanceSet \ T = (p.weakExcedanceSet \ S).image Fin.castSucc := by
    ext j
    simp only [Finset.mem_sdiff, mem_weakExcedanceSet_iff, Finset.mem_image, T, Finset.mem_insert]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [true_or, not_true_eq_false, and_false, false_iff, not_exists, not_and]
      intro x _ hcast
      exact (Fin.castSucc_lt_last x).ne hcast
    · constructor
      · rintro ⟨hle, hnot⟩
        push Not at hnot
        have hiS : i ∉ S := fun hi ↦ hnot.2 i hi rfl
        refine ⟨i, ⟨?_, hiS⟩, rfl⟩
        rw [hagree i hiS, Fin.castSucc_le_castSucc_iff] at hle
        exact hle
      · rintro ⟨x, ⟨hle, hxS⟩, hcast⟩
        have hxi : x = i := Fin.castSucc_injective m hcast
        subst hxi
        refine ⟨?_, ?_⟩
        · rw [hagree x hxS, Fin.castSucc_le_castSucc_iff]
          exact hle
        · rintro (hlast | ⟨y, hyS, hycast⟩)
          · exact (Fin.castSucc_lt_last x).ne hlast
          · exact hxS (Fin.castSucc_injective m hycast ▸ hyS)
  have hcard_sdiff : (σ.weakExcedanceSet \ T).card = (p.weakExcedanceSet \ S).card := by
    rw [hsdiff, Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
  have hsplit_σ : (σ.weakExcedanceSet \ T).card + (T.filter fun j ↦ j ≤ σ j).card =
      σ.weakExcedanceCount := by
    have hinter : σ.weakExcedanceSet ∩ T = T.filter fun j ↦ j ≤ σ j := by
      ext j; simp [Finset.mem_inter, mem_weakExcedanceSet_iff, and_comm]
    rw [weakExcedanceCount_def, ← hinter, Finset.card_sdiff_add_card_inter]
  have hsplit_p : (p.weakExcedanceSet \ S).card + (S.filter fun i ↦ i ≤ p i).card =
      p.weakExcedanceCount := by
    have hinter : p.weakExcedanceSet ∩ S = S.filter fun i ↦ i ≤ p i := by
      ext i; simp [Finset.mem_inter, mem_weakExcedanceSet_iff, and_comm]
    rw [weakExcedanceCount_def, ← hinter, Finset.card_sdiff_add_card_inter]
  dsimp only [T] at hcard_sdiff hsplit_σ
  omega

/-- Pattern 0 (`b.1`): appending a fixed maximum increases `weakExcedanceCount` by `1`. -/
theorem weakExcedanceCount_extLast {m : ℕ} (p : Perm (Fin m)) :
    (extLast p).weakExcedanceCount = p.weakExcedanceCount + 1 := by
  have h := weakExcedanceCount_eq_of_agree_outside p (extLast p) ∅
    (fun i _ ↦ extLast_castSucc p i)
  simp only [Finset.filter_empty, Finset.card_empty, add_zero, Finset.image_empty] at h
  have hfilt : (insert (Fin.last m) (∅ : Finset (Fin (m + 1)))).filter
      (fun j ↦ j ≤ extLast p j) = {Fin.last m} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, or_false,
      Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; simp
  rw [hfilt, Finset.card_singleton] at h
  exact h

/-- Pattern 1 (`a.1, a.2, c.1, c.2, c.6, d.1`): swapping `i.castSucc` with `Fin.last m` preserves
`weakExcedanceCount` if `i ≤ p i` and increases it by `1` if `p i < i`. -/
theorem weakExcedanceCount_extLast_swap_last {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    (extLast p * Equiv.swap i.castSucc (Fin.last m)).weakExcedanceCount +
        (if i ≤ p i then 1 else 0) = p.weakExcedanceCount + 1 := by
  let σ := extLast p * Equiv.swap i.castSucc (Fin.last m)
  have hagree : ∀ x : Fin m, x ∉ ({i} : Finset (Fin m)) → σ x.castSucc = (p x).castSucc := by
    intro x hx
    have hne1 : x.castSucc ≠ i.castSucc := fun h ↦
      hx (Finset.mem_singleton.mpr (Fin.castSucc_injective m h))
    have hne2 : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, extLast_castSucc]
  have h := weakExcedanceCount_eq_of_agree_outside p σ {i} hagree
  have hS : (({i} : Finset (Fin m)).filter fun x ↦ x ≤ p x).card = if i ≤ p i then 1 else 0 := by
    by_cases hi : i ≤ p i
    · simp only [Finset.filter_singleton, hi, ↓reduceIte, Finset.card_singleton]
    · simp only [Finset.filter_singleton, hi, ↓reduceIte, Finset.card_empty]
  have hT : (insert (Fin.last m) (({i} : Finset (Fin m)).image Fin.castSucc)).filter
      (fun j ↦ j ≤ σ j) = {i.castSucc} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hle⟩
      · exfalso
        have hval : σ (Fin.last m) = (p i).castSucc := by
          simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        rw [hval] at hle
        exact (not_le_of_gt (Fin.castSucc_lt_last (p i))) hle
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, extLast_last]
      exact Fin.le_last _
  rw [hS, hT, Finset.card_singleton] at h
  exact h

/-- Pattern 2 (`b.2, b.3, b.4`): swapping `i.castSucc` with `⟨m - 1, _⟩` when `p ⟨m - 1, _⟩ =
⟨m - 1, _⟩` preserves `weakExcedanceCount` if `i ≤ p i` and increases it by `1` if `p i < i`. -/
theorem weakExcedanceCount_extLast_swap_pred {m : ℕ} (hm : 2 ≤ m) (p : Perm (Fin m))
    (i : Fin m) (hi_ne : i.val ≠ m - 1)
    (hp_last : p ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩) :
    (extLast p * Equiv.swap i.castSucc ⟨m - 1, by omega⟩).weakExcedanceCount +
        (if i ≤ p i then 1 else 0) = p.weakExcedanceCount + 1 := by
  let l : Fin m := ⟨m - 1, by omega⟩
  let σ := extLast p * Equiv.swap i.castSucc l.castSucc
  have hil : i ≠ l := fun h ↦ hi_ne (congrArg Fin.val h)
  have hpi_lt : p i < l :=
    lt_of_le_of_ne (Fin.le_def.mpr (by have := (p i).isLt; change (p i).val ≤ m - 1; omega))
      (fun h ↦ hil (p.injective (h.trans hp_last.symm)))
  have hagree : ∀ x : Fin m, x ∉ ({i, l} : Finset (Fin m)) → σ x.castSucc = (p x).castSucc := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hne1 : x.castSucc ≠ i.castSucc := fun h ↦ hx.1 (Fin.castSucc_injective m h)
    have hne2 : x.castSucc ≠ l.castSucc := fun h ↦ hx.2 (Fin.castSucc_injective m h)
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, extLast_castSucc]
  have h := weakExcedanceCount_eq_of_agree_outside p σ {i, l} hagree
  have hS : (({i, l} : Finset (Fin m)).filter fun x ↦ x ≤ p x).card =
      (if i ≤ p i then 1 else 0) + 1 := by
    have hl_le : l ≤ p l := by rw [hp_last]
    by_cases hi : i ≤ p i
    · have hf : ({i, l} : Finset (Fin m)).filter (fun x ↦ x ≤ p x) = {i, l} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption
      rw [hf, Finset.card_pair hil]
      simp [hi]
    · have hf : ({i, l} : Finset (Fin m)).filter (fun x ↦ x ≤ p x) = {l} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hle⟩
          · exact absurd hle hi
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hl_le⟩
      rw [hf, Finset.card_singleton]
      simp [hi]
  have hT : (insert (Fin.last m) (({i, l} : Finset (Fin m)).image Fin.castSucc)).filter
      (fun j ↦ j ≤ σ j) = {Fin.last m, i.castSucc} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.image_insert, Finset.image_singleton,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hle⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hval : σ l.castSucc = (p i).castSucc := by
          simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        rw [hval, Fin.castSucc_le_castSucc_iff] at hle
        exact (not_le_of_gt hpi_lt) hle
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        have hne1 : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
        have hne2 : Fin.last m ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
        simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        have hval : σ i.castSucc = l.castSucc := by
          simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, extLast_castSucc]
          exact congrArg Fin.castSucc hp_last
        rw [hval, Fin.castSucc_le_castSucc_iff]
        exact Fin.le_def.mpr (by have := i.isLt; change i.val ≤ m - 1; omega)
  have hpair : ({Fin.last m, i.castSucc} : Finset (Fin (m + 1))).card = 2 :=
    Finset.card_pair (Fin.castSucc_lt_last i).ne'
  rw [hS, hT, hpair] at h
  change σ.weakExcedanceCount + _ = _ at h ⊢
  omega

/-- Pattern 3 (`a.3, a.4, c.3, c.4, c.5, d.2`): applying `swap i.castSucc (Fin.last m)` followed by
`swap ⟨m - 1, _⟩ (Fin.last m)` when `p ⟨m - 1, _⟩ < ⟨m - 1, _⟩`. -/
theorem weakExcedanceCount_extLast_swap_last_pred {m : ℕ} (hm : 2 ≤ m) (p : Perm (Fin m))
    (i : Fin m) (hi_ne : i.val ≠ m - 1)
    (hp_last : p ⟨m - 1, by omega⟩ < ⟨m - 1, by omega⟩) :
    (extLast p * Equiv.swap i.castSucc (Fin.last m) *
          Equiv.swap ⟨m - 1, by omega⟩ (Fin.last m)).weakExcedanceCount +
        (if i ≤ p i then 1 else 0) =
      p.weakExcedanceCount + 1 + (if (p i).val = m - 1 then 1 else 0) := by
  let l : Fin m := ⟨m - 1, by omega⟩
  let σ := extLast p * Equiv.swap i.castSucc (Fin.last m) * Equiv.swap l.castSucc (Fin.last m)
  have hil : i ≠ l := fun h ↦ hi_ne (congrArg Fin.val h)
  have hagree : ∀ x : Fin m, x ∉ ({i, l} : Finset (Fin m)) → σ x.castSucc = (p x).castSucc := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hne1 : x.castSucc ≠ i.castSucc := fun h ↦ hx.1 (Fin.castSucc_injective m h)
    have hne2 : x.castSucc ≠ l.castSucc := fun h ↦ hx.2 (Fin.castSucc_injective m h)
    have hne3 : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne2 hne3,
      Equiv.swap_apply_of_ne_of_ne hne1 hne3, extLast_castSucc]
  have h := weakExcedanceCount_eq_of_agree_outside p σ {i, l} hagree
  have hS : (({i, l} : Finset (Fin m)).filter fun x ↦ x ≤ p x).card =
      if i ≤ p i then 1 else 0 := by
    have hnot_l : ¬ l ≤ p l := not_le_of_gt hp_last
    by_cases hi : i ≤ p i
    · have hf : ({i, l} : Finset (Fin m)).filter (fun x ↦ x ≤ p x) = {i} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hle⟩
          · rfl
          · exact absurd hle hnot_l
        · rintro rfl; exact ⟨Or.inl rfl, hi⟩
      rw [hf, Finset.card_singleton]; simp [hi]
    · have hf : ({i, l} : Finset (Fin m)).filter (fun x ↦ x ≤ p x) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hi
        · exact hnot_l
      rw [hf, Finset.card_empty]; simp [hi]
  have hσ_last : σ (Fin.last m) = (p l).castSucc := by
    have hne1 : l.castSucc ≠ i.castSucc := fun h ↦ hil (Fin.castSucc_injective m h).symm
    have hne2 : l.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last l).ne
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hne1 hne2, extLast_castSucc]
  have hσ_i : σ i.castSucc = Fin.last m := by
    have hne1 : i.castSucc ≠ l.castSucc := fun h ↦ hil (Fin.castSucc_injective m h)
    have hne2 : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
      Equiv.swap_apply_left, extLast_last]
  have hσ_l : σ l.castSucc = (p i).castSucc := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      extLast_castSucc]
  have hT : ((insert (Fin.last m) (({i, l} : Finset (Fin m)).image Fin.castSucc)).filter
      fun j ↦ j ≤ σ j).card = 1 + (if (p i).val = m - 1 then 1 else 0) := by
    by_cases hpi : (p i).val = m - 1
    · have hf : (insert (Fin.last m) (({i, l} : Finset (Fin m)).image Fin.castSucc)).filter
          (fun j ↦ j ≤ σ j) = {i.castSucc, l.castSucc} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.image_insert,
          Finset.image_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hle⟩
          · rw [hσ_last] at hle; exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last (p l)))
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨Or.inr (Or.inl rfl), ?_⟩; rw [hσ_i]; exact Fin.le_last _
          · refine ⟨Or.inr (Or.inr rfl), ?_⟩
            rw [hσ_l, Fin.castSucc_le_castSucc_iff]
            exact Fin.le_def.mpr (by simp [l, hpi])
      rw [hf, Finset.card_pair (fun h ↦ hil (Fin.castSucc_injective m h))]; simp [hpi]
    · have hf : (insert (Fin.last m) (({i, l} : Finset (Fin m)).image Fin.castSucc)).filter
          (fun j ↦ j ≤ σ j) = {i.castSucc} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.image_insert,
          Finset.image_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hle⟩
          · rw [hσ_last] at hle; exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last (p l)))
          · rfl
          · rw [hσ_l, Fin.castSucc_le_castSucc_iff] at hle
            have hlt := (p i).isLt
            have hv := Fin.le_def.mp hle
            simp only [l] at hv
            omega
        · rintro rfl
          refine ⟨Or.inr (Or.inl rfl), ?_⟩; rw [hσ_i]; exact Fin.le_last _
      rw [hf, Finset.card_singleton]; simp [hpi]
  rw [hS, hT] at h
  change σ.weakExcedanceCount + _ = _ at h ⊢
  omega

/-- Pattern 4 (`a.5`): swapping `0` with `⟨m - 1, _⟩` and `j.castSucc` with `Fin.last m` when
`0 < j.val < m - 1`, `p j = ⟨m - 1, _⟩`, and `p ⟨m - 1, _⟩ < ⟨m - 1, _⟩` preserves
`weakExcedanceCount`. -/
theorem weakExcedanceCount_extLast_swap_zero_pred_last {m : ℕ} (hm : 2 ≤ m) (p : Perm (Fin m))
    (j : Fin m) (hj0 : 0 < j.val) (hjl : j.val < m - 1)
    (hpj : p j = ⟨m - 1, by omega⟩) (hp_last : p ⟨m - 1, by omega⟩ < ⟨m - 1, by omega⟩) :
    (extLast p * Equiv.swap (⟨0, by omega⟩ : Fin (m + 1)) (⟨m - 1, by omega⟩ : Fin (m + 1)) *
        Equiv.swap j.castSucc (Fin.last m)).weakExcedanceCount = p.weakExcedanceCount := by
  let z : Fin m := ⟨0, by omega⟩
  let l : Fin m := ⟨m - 1, by omega⟩
  let σ := extLast p * Equiv.swap z.castSucc l.castSucc * Equiv.swap j.castSucc (Fin.last m)
  have hzj : z ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [z] at this; omega
  have hjl_ne : j ≠ l := fun h ↦ by have := congrArg Fin.val h; simp [l] at this; omega
  have hp0_lt : p z < l :=
    lt_of_le_of_ne (Fin.le_def.mpr (by have := (p z).isLt; change (p z).val ≤ m - 1; omega))
      (fun h ↦ hzj (p.injective (h.trans hpj.symm)))
  have hagree : ∀ x : Fin m, x ∉ ({z, j, l} : Finset (Fin m)) → σ x.castSucc = (p x).castSucc := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h1 : x.castSucc ≠ z.castSucc := fun h ↦ hx.1 (Fin.castSucc_injective m h)
    have h2 : x.castSucc ≠ j.castSucc := fun h ↦ hx.2.1 (Fin.castSucc_injective m h)
    have h3 : x.castSucc ≠ l.castSucc := fun h ↦ hx.2.2 (Fin.castSucc_injective m h)
    have h4 : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h3, extLast_castSucc]
  have h := weakExcedanceCount_eq_of_agree_outside p σ {z, j, l} hagree
  have hS : (({z, j, l} : Finset (Fin m)).filter fun x ↦ x ≤ p x) = {z, j} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hle⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hle (not_le_of_gt hp_last)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Fin.le_def.mpr (Nat.zero_le _)⟩
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rw [hpj]
        exact Fin.le_def.mpr (by change x.val ≤ m - 1; omega)
  have hσ_j : σ j.castSucc = Fin.last m := by
    have h1 : Fin.last m ≠ z.castSucc := (Fin.castSucc_lt_last z).ne'
    have h2 : Fin.last m ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h1 h2, extLast_last]
  have hσ_l : σ l.castSucc = (p z).castSucc := by
    have h1 : l.castSucc ≠ j.castSucc := fun h ↦ hjl_ne (Fin.castSucc_injective m h).symm
    have h2 : l.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last l).ne
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_right, extLast_castSucc]
  have hσ_last : σ (Fin.last m) = l.castSucc := by
    have h1 : j.castSucc ≠ z.castSucc := fun h ↦ hzj (Fin.castSucc_injective m h).symm
    have h2 : j.castSucc ≠ l.castSucc := fun h ↦ hjl_ne (Fin.castSucc_injective m h)
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h1 h2, extLast_castSucc]
    exact congrArg Fin.castSucc hpj
  have hT : ((insert (Fin.last m) (({z, j, l} : Finset (Fin m)).image Fin.castSucc)).filter
      fun t ↦ t ≤ σ t) = {z.castSucc, j.castSucc} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.image_insert, Finset.image_singleton,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hle⟩
      · rw [hσ_last] at hle; exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last l))
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hσ_l, Fin.castSucc_le_castSucc_iff] at hle; exact absurd hle (not_le_of_gt hp0_lt)
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), Fin.le_def.mpr (Nat.zero_le _)⟩
      · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩; rw [hσ_j]; exact Fin.le_last _
  rw [hS, hT, Finset.card_pair hzj,
    Finset.card_pair (fun h ↦ hzj (Fin.castSucc_injective m h))] at h
  change σ.weakExcedanceCount = p.weakExcedanceCount
  omega

end Papers.arxiv_1406_7317
