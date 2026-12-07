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

public import Papers.arxiv_1406_7317.SwapExtensions

import Mathlib.Tactic.FinCases

/-!
# Combinatorial Bijection for the $AW_{n,k}$ Recurrence

This module formalizes the explicit nine-case combinatorial bijection
$f : \{AW_{n-1,k}, AW_{n-1,k-1}\} \to AW_{n,k}$ from Section 3 of *Combinatorial Interpretation of
General Eulerian Numbers* (`arXiv:1406.7317v1`), yielding a direct bijective proof of the Eulerian
recurrence $k|AW_{n-1,k}| + (n+1-k)|AW_{n-1,k-1}| = |AW_{n,k}|$ for $n \ge 3$.

## Main declarations

* `awRecDomain`: the disjoint union domain indexing weak-excedance positions of permutations in
  `awFinset m k` and non-weak-excedance (plus terminal) positions of permutations in
  `awFinset m (k - 1)`.
* `awRecEquiv`: the nine-case bijection `awRecDomain m k ≃ { π // π ∈ awFinset (m + 1) k }` for
  `2 ≤ m`, implementing Cases `a.1`–`a.5` and `b.1`–`b.4`.
* `card_awFinset_rec_bijective`: bijective proof of the two-term Eulerian recurrence for
  `awFinset` when `3 ≤ n` via `Fintype.card_congr`.
* `awRecEquiv_witness_fin3`: positive non-vacuity witness verifying `awRecDomain` and
  `awRecEquiv` on the sharp minimum boundary `m = 2, k = 2` (`n = 3`) and `m = 3, k = 2` (`n = 4`).
* `table1_literal_a3_counterexample`: concrete `Fin 5` verification of the `π_{n-1}` vs `π_n`
  splitting criterion for Cases `a.3` and `a.4`.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Theorem 3.4, Eq. (11), Cases `a.1`–`a.5` and `b.1`–`b.4`, and Table 1 (`main.tex:315-394`):
    `awRecDomain`, `awRecEquiv`, `card_awFinset_rec_bijective`, `awRecEquiv_witness_fin3`.

## Formalization notes

- In `main.tex:331-332`, Cases `a.3` and `a.4` split on $\pi_n \ge i$ vs $\pi_n < i$, whereas
  Table 1 places $p_i$ in position $n - 1$ ($\pi_{n-1} = p_i$) and $p_{n-1}$ in position $n$
  ($\pi_n = p_{n-1}$); the correct split is $\pi_{n-1} \ge i$ vs $\pi_{n-1} < i$, verified by
  `table1_literal_a3_counterexample`.
- In Table 1 (`main.tex:357, 362, 366`), rows `a.3` and `b.2` omit the
  $p_{n-1} < n - 1$ / $p_{n-1} = n - 1$ case guards and row `a.5` reuses the symbol $i$ for the
  index $j = A^{-1}(n - 1)$ alongside $i = 1$.
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm

/-! ### Domain, canonical boundary indices, and helper lemmas -/

/-- The combinatorial recurrence domain for `AW_{m+1,k}`: weak-excedance positions of permutations
in `awFinset m k`, together with non-weak-excedance (and terminal) positions of permutations in
`awFinset m (k - 1)`. -/
abbrev awRecDomain (m k : ℕ) : Type :=
  (Σ A : { A : Perm (Fin m) // A ∈ awFinset m k }, { i : Fin m // i ≤ A.1 i }) ⊕
    (Σ A : { A : Perm (Fin m) // A ∈ awFinset m (k - 1) }, Option { i : Fin m // A.1 i < i })

private def zeroFin {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨0, by omega⟩

private def predFin {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨m - 1, by omega⟩

private lemma castSucc_ne {m : ℕ} {a b : Fin m} (h : a ≠ b) : a.castSucc ≠ b.castSucc :=
  fun e ↦ h (Fin.castSucc_injective m e)

private lemma zeroFin_le {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : zeroFin hm ≤ x :=
  Fin.le_def.mpr (Nat.zero_le _)

private lemma le_predFin {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : x ≤ predFin hm :=
  Fin.le_def.mpr (by have := x.isLt; change x.val ≤ m - 1; omega)

private lemma lt_predFin_of_ne {m : ℕ} (hm : 2 ≤ m) {x : Fin m} (hx : x ≠ predFin hm) :
    x < predFin hm :=
  lt_of_le_of_ne (le_predFin hm x) hx

private lemma zeroFin_ne_predFin {m : ℕ} (hm : 2 ≤ m) : zeroFin hm ≠ predFin hm := by
  intro h; have hv := congrArg Fin.val h; change 0 = m - 1 at hv; omega

private lemma lt_predFin_castSucc_of_ne {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 1)}
    (hx1 : x ≠ Fin.last m) (hx2 : x ≠ (predFin hm).castSucc) : x < (predFin hm).castSucc := by
  have hlt := x.isLt
  have h1 : x.val ≠ m := fun h ↦ hx1 (Fin.ext h)
  have h2 : x.val ≠ m - 1 := fun h ↦ hx2 (Fin.ext h)
  exact Fin.lt_def.mpr (by change x.val < m - 1; omega)

private lemma lt_of_not_lt_zero_pred {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1)))
    (hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc) :
    π (predFin hm).castSucc < π (zeroFin hm).castSucc :=
  lt_of_le_of_ne (not_lt.mp hzp) (fun h ↦
    (zeroFin_ne_predFin hm).symm (Fin.castSucc_injective m (π.injective h)))

private lemma awFinset_mem_extract {m r : ℕ} (hm : 2 ≤ m) {A : Perm (Fin m)}
    (hA : A ∈ awFinset m r) : A.weakExcedanceCount = r ∧ A (zeroFin hm) < A (predFin hm) := by
  have h := (mem_awFinset_iff (by omega : 1 ≤ m)).mp hA
  exact ⟨mem_weakExcFinset_iff.mp h.1, h.2⟩

private lemma mem_awFinset_of_extract {m r : ℕ} (hm : 2 ≤ m) {A : Perm (Fin m)}
    (hwc : A.weakExcedanceCount = r) (hzl : A (zeroFin hm) < A (predFin hm)) :
    A ∈ awFinset m r :=
  (mem_awFinset_iff (by omega : 1 ≤ m)).mpr ⟨mem_weakExcFinset_iff.mpr hwc, hzl⟩

private lemma awFinset_succ_mem_iff {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))} :
    π ∈ awFinset (m + 1) k ↔
      π.weakExcedanceCount = k ∧ π (zeroFin hm).castSucc < π (Fin.last m) := by
  rw [mem_awFinset_iff (by omega : 1 ≤ m + 1), mem_weakExcFinset_iff]; exact Iff.rfl

private lemma sub_one_add_one_of_mem_awFinset {m k : ℕ} (hm : 2 ≤ m) {A : Perm (Fin m)}
    (hA : A ∈ awFinset m (k - 1)) : k - 1 + 1 = k := by
  have hwc := (awFinset_mem_extract hm hA).1
  have h1 := (one_le_weakExcedanceCount_and_le (by omega : 1 ≤ m) A).1; omega

private lemma weakExc_swap_pred {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (i : Fin m)
    (hil : i ≠ predFin hm) (hAl : A (predFin hm) = predFin hm) :
    (extLast A * Equiv.swap i.castSucc (predFin hm).castSucc).weakExcedanceCount +
        (if i ≤ A i then 1 else 0) = A.weakExcedanceCount + 1 :=
  weakExcedanceCount_extLast_swap_pred hm A i (fun hv ↦ hil (Fin.ext hv)) hAl

private lemma weakExc_swap_last_pred {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (i : Fin m)
    (hil : i ≠ predFin hm) (hAl : A (predFin hm) < predFin hm) (hAi : A i ≠ predFin hm) :
    (extLast A * Equiv.swap i.castSucc (Fin.last m) *
          Equiv.swap (predFin hm).castSucc (Fin.last m)).weakExcedanceCount +
        (if i ≤ A i then 1 else 0) = A.weakExcedanceCount + 1 := by
  have h := weakExcedanceCount_extLast_swap_last_pred hm A i (fun hv ↦ hil (Fin.ext hv)) hAl
  have hne : (A i).val ≠ m - 1 := fun hv ↦ hAi (Fin.ext hv)
  simp only [hne, ↓reduceIte, add_zero] at h; exact h

private lemma weakExc_swap_zero_pred_last {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (j : Fin m)
    (hjz : j ≠ zeroFin hm) (hjl : j ≠ predFin hm) (hAj : A j = predFin hm)
    (hAl : A (predFin hm) < predFin hm) :
    (extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc *
          Equiv.swap j.castSucc (Fin.last m)).weakExcedanceCount = A.weakExcedanceCount :=
  weakExcedanceCount_extLast_swap_zero_pred_last hm A j
    (by have : j.val ≠ 0 := fun hv ↦ hjz (Fin.ext hv); omega)
    (by have : j.val ≠ m - 1 := fun hv ↦ hjl (Fin.ext hv); have := j.isLt; omega) hAj hAl

private lemma mul_swap_cancel {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    σ * Equiv.swap a b * Equiv.swap a b = σ := by
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma mul_swap_swap_cancel {α : Type*} [DecidableEq α] (σ : Perm α) (a b c d : α) :
    σ * Equiv.swap a b * Equiv.swap c d * Equiv.swap c d * Equiv.swap a b = σ := by
  rw [mul_swap_cancel, mul_swap_cancel]

private lemma restrictOfFixLast_eq_of_eq_extLast {m : ℕ} {π : Perm (Fin (m + 1))}
    (h : π (Fin.last m) = Fin.last m) {A : Perm (Fin m)} (hπ : π = extLast A) :
    restrictOfFixLast π h = A := by
  subst hπ; exact restrictOfFixLast_extLast A

private def preimageFin {m : ℕ} (π : Perm (Fin (m + 1))) (y : Fin (m + 1))
    (hne : π (Fin.last m) ≠ y) : Fin m :=
  ⟨(π⁻¹ y).val, by
    have h1 : π⁻¹ y ≠ Fin.last m := fun h ↦
      hne (by rw [← h, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
    have hlt := (π⁻¹ y).isLt
    have hv : (π⁻¹ y).val ≠ m := fun h ↦ h1 (Fin.ext h)
    omega⟩

private lemma preimageFin_castSucc {m : ℕ} (π : Perm (Fin (m + 1))) (y : Fin (m + 1))
    (hne : π (Fin.last m) ≠ y) : (preimageFin π y hne).castSucc = π⁻¹ y := Fin.ext rfl

private lemma apply_preimageFin_castSucc {m : ℕ} (π : Perm (Fin (m + 1))) (y : Fin (m + 1))
    (hne : π (Fin.last m) ≠ y) : π (preimageFin π y hne).castSucc = y := by
  rw [preimageFin_castSucc, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

private lemma preimageFin_eq_of_apply {m : ℕ} (π : Perm (Fin (m + 1))) (y : Fin (m + 1))
    (hne : π (Fin.last m) ≠ y) {i : Fin m} (hi : π i.castSucc = y) :
    preimageFin π y hne = i := by
  apply Fin.castSucc_injective m
  rw [preimageFin_castSucc]
  exact π.injective (by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hi])

private lemma awRecDomain_inl_eq {m k : ℕ}
    {A₁ A₂ : { A : Perm (Fin m) // A ∈ awFinset m k }}
    {i₁ : { i : Fin m // i ≤ A₁.1 i }} {i₂ : { i : Fin m // i ≤ A₂.1 i }}
    (hA : A₁.1 = A₂.1) (hi : i₁.1 = i₂.1) :
    (Sum.inl ⟨A₁, i₁⟩ : awRecDomain m k) = Sum.inl ⟨A₂, i₂⟩ := by
  cases A₁; cases A₂; simp only at hA; subst hA
  cases i₁; cases i₂; simp only at hi; subst hi; rfl

private lemma awRecDomain_inr_none_eq {m k : ℕ}
    {A₁ A₂ : { A : Perm (Fin m) // A ∈ awFinset m (k - 1) }} (hA : A₁.1 = A₂.1) :
    (Sum.inr ⟨A₁, none⟩ : awRecDomain m k) = Sum.inr ⟨A₂, none⟩ := by
  cases A₁; cases A₂; simp only at hA; subst hA; rfl

private lemma awRecDomain_inr_some_eq {m k : ℕ}
    {A₁ A₂ : { A : Perm (Fin m) // A ∈ awFinset m (k - 1) }}
    {i₁ : { i : Fin m // A₁.1 i < i }} {i₂ : { i : Fin m // A₂.1 i < i }}
    (hA : A₁.1 = A₂.1) (hi : i₁.1 = i₂.1) :
    (Sum.inr ⟨A₁, some i₁⟩ : awRecDomain m k) = Sum.inr ⟨A₂, some i₂⟩ := by
  cases A₁; cases A₂; simp only at hA; subst hA
  cases i₁; cases i₂; simp only at hi; subst hi; rfl

/-! ### Evaluation lemmas for the four non-trivial swap patterns -/

private lemma pattern1_eval {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (i : Fin m)
    (hiz : i ≠ zeroFin hm) (hAzl : A (zeroFin hm) < A (predFin hm)) :
    let σ := extLast A * Equiv.swap i.castSucc (Fin.last m)
    σ (Fin.last m) = (A i).castSucc ∧ σ i.castSucc = Fin.last m ∧
      σ (zeroFin hm).castSucc = (A (zeroFin hm)).castSucc ∧
      σ (zeroFin hm).castSucc < σ (predFin hm).castSucc := by
  have hq : (extLast A * Equiv.swap i.castSucc (Fin.last m)) (Fin.last m) = (A i).castSucc := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, extLast_castSucc]
  have hi : (extLast A * Equiv.swap i.castSucc (Fin.last m)) i.castSucc = Fin.last m := by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, extLast_last]
  have hz : (extLast A * Equiv.swap i.castSucc (Fin.last m)) (zeroFin hm).castSucc =
      (A (zeroFin hm)).castSucc := by
    simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (Fin.castSucc_lt_last _).ne,
      extLast_castSucc]
  refine ⟨hq, hi, hz, ?_⟩
  rw [hz]
  by_cases hil : i = predFin hm
  · rw [← hil, hi]; exact Fin.castSucc_lt_last _
  · have hl : (extLast A * Equiv.swap i.castSucc (Fin.last m)) (predFin hm).castSucc =
        (A (predFin hm)).castSucc := by
      simp only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (castSucc_ne (Ne.symm hil)) (Fin.castSucc_lt_last _).ne,
        extLast_castSucc]
    rw [hl, Fin.castSucc_lt_castSucc_iff]; exact hAzl

private lemma pattern2_eval {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (i : Fin m) :
    let σ := extLast A * Equiv.swap i.castSucc (predFin hm).castSucc
    σ (Fin.last m) = Fin.last m ∧ σ i.castSucc = (A (predFin hm)).castSucc ∧
      σ (predFin hm).castSucc = (A i).castSucc ∧
      (i ≠ zeroFin hm → σ (zeroFin hm).castSucc = (A (zeroFin hm)).castSucc) := by
  refine ⟨?_, ?_, ?_, fun hiz ↦ ?_⟩
  · simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last _).ne',
      extLast_last]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, extLast_castSucc]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, extLast_castSucc]
  · simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (castSucc_ne (zeroFin_ne_predFin hm)),
      extLast_castSucc]

private lemma pattern3_eval {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (i : Fin m)
    (hiz : i ≠ zeroFin hm) (hil : i ≠ predFin hm) :
    let σ := extLast A * Equiv.swap i.castSucc (Fin.last m) *
      Equiv.swap (predFin hm).castSucc (Fin.last m)
    σ (Fin.last m) = (A (predFin hm)).castSucc ∧ σ (predFin hm).castSucc = (A i).castSucc ∧
      σ i.castSucc = Fin.last m ∧ σ (zeroFin hm).castSucc = (A (zeroFin hm)).castSucc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hil.symm) (Fin.castSucc_lt_last _).ne,
      extLast_castSucc]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      extLast_castSucc]
  · simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hil) (Fin.castSucc_lt_last i).ne,
      Equiv.swap_apply_left, extLast_last]
  · simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne (zeroFin_ne_predFin hm))
        (Fin.castSucc_lt_last _).ne,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (Fin.castSucc_lt_last _).ne,
      extLast_castSucc]

private lemma pattern4_eval {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (j : Fin m)
    (hjz : j ≠ zeroFin hm) (hjl : j ≠ predFin hm) :
    let σ := extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc *
      Equiv.swap j.castSucc (Fin.last m)
    σ (Fin.last m) = (A j).castSucc ∧ σ j.castSucc = Fin.last m ∧
      σ (zeroFin hm).castSucc = (A (predFin hm)).castSucc ∧
      σ (predFin hm).castSucc = (A (zeroFin hm)).castSucc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hjz) (castSucc_ne hjl), extLast_castSucc]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne',
      extLast_last]
  · simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hjz.symm) (Fin.castSucc_lt_last _).ne,
      Equiv.swap_apply_left, extLast_castSucc]
  · simp only [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hjl.symm) (Fin.castSucc_lt_last _).ne,
      Equiv.swap_apply_right, extLast_castSucc]

/-! ### Forward map and membership in `awFinset (m + 1) k` -/

private def awStepPerm {m : ℕ} (hm : 2 ≤ m) (A : Perm (Fin m)) (i : Fin m) :
    Perm (Fin (m + 1)) :=
  if A (zeroFin hm) < A i then
    extLast A * Equiv.swap i.castSucc (Fin.last m)
  else if A (predFin hm) = predFin hm then
    extLast A * Equiv.swap i.castSucc (predFin hm).castSucc
  else
    extLast A * Equiv.swap i.castSucc (Fin.last m) *
      Equiv.swap (predFin hm).castSucc (Fin.last m)

private lemma awStepPerm_spec {m r : ℕ} (hm : 2 ≤ m) {A : Perm (Fin m)} (hA : A ∈ awFinset m r)
    {i : Fin m} (hiz : i ≠ zeroFin hm) :
    (awStepPerm hm A i).weakExcedanceCount + (if i ≤ A i then 1 else 0) = r + 1 ∧
      (awStepPerm hm A i) (zeroFin hm).castSucc < (awStepPerm hm A i) (Fin.last m) := by
  obtain ⟨hAwc, hAzl⟩ := awFinset_mem_extract hm hA
  dsimp only [awStepPerm]
  by_cases hAzi : A (zeroFin hm) < A i
  · simp only [hAzi, ↓reduceIte]
    have hwc := weakExcedanceCount_extLast_swap_last A i
    have hev := pattern1_eval hm A i hiz hAzl
    exact ⟨by omega, by rw [hev.1, hev.2.2.1, Fin.castSucc_lt_castSucc_iff]; exact hAzi⟩
  · simp only [hAzi, ↓reduceIte]
    have hAiz : A i < A (zeroFin hm) :=
      lt_of_le_of_ne (not_lt.mp hAzi) (fun h ↦ hiz (A.injective h))
    have hil : i ≠ predFin hm := fun h ↦ (not_lt_of_gt hAiz) (h ▸ hAzl)
    by_cases hAl : A (predFin hm) = predFin hm
    · simp only [hAl, ↓reduceIte]
      have hwc := weakExc_swap_pred hm A i hil hAl
      have hev := pattern2_eval hm A i
      exact ⟨by omega, by rw [hev.1, hev.2.2.2 hiz]; exact Fin.castSucc_lt_last _⟩
    · simp only [hAl, ↓reduceIte]
      have hAl_lt : A (predFin hm) < predFin hm := lt_predFin_of_ne hm hAl
      have hAi_ne : A i ≠ predFin hm := ne_of_lt (lt_trans (lt_trans hAiz hAzl) hAl_lt)
      have hwc := weakExc_swap_last_pred hm A i hil hAl_lt hAi_ne
      have hev := pattern3_eval hm A i hiz hil
      exact ⟨by omega, by rw [hev.1, hev.2.2.2, Fin.castSucc_lt_castSucc_iff]; exact hAzl⟩

private def awToFunPerm {m k : ℕ} (hm : 2 ≤ m) : awRecDomain m k → Perm (Fin (m + 1))
  | Sum.inl ⟨⟨A, _⟩, ⟨i, _⟩⟩ =>
      if i = zeroFin hm then
        let j : Fin m := A⁻¹ (predFin hm)
        if j = predFin hm then
          extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc
        else
          extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc *
            Equiv.swap j.castSucc (Fin.last m)
      else
        awStepPerm hm A i
  | Sum.inr ⟨⟨A, _⟩, none⟩ => extLast A
  | Sum.inr ⟨⟨A, _⟩, some ⟨i, _⟩⟩ => awStepPerm hm A i

private lemma awToFunPerm_mem {m k : ℕ} (hm : 2 ≤ m) (x : awRecDomain m k) :
    awToFunPerm hm x ∈ awFinset (m + 1) k := by
  rw [awFinset_succ_mem_iff hm]
  rcases x with ⟨⟨A, hA⟩, ⟨i, hi⟩⟩ | ⟨⟨A, hA⟩, none | ⟨i, hi⟩⟩
  · obtain ⟨hAwc, hAzl⟩ := awFinset_mem_extract hm hA
    dsimp only [awToFunPerm]
    by_cases hiz : i = zeroFin hm
    · simp only [hiz, ↓reduceIte]
      by_cases hjl : A⁻¹ (predFin hm) = predFin hm
      · simp only [hjl, ↓reduceIte]
        have hAl : A (predFin hm) = predFin hm := ((Equiv.symm_apply_eq A).mp hjl).symm
        have hwc := weakExc_swap_pred hm A (zeroFin hm) (zeroFin_ne_predFin hm) hAl
        have hzl : zeroFin hm ≤ A (zeroFin hm) := zeroFin_le hm _
        simp only [hzl, ↓reduceIte, hAwc] at hwc
        have hev := pattern2_eval hm A (zeroFin hm)
        exact ⟨by omega, by rw [hev.1, hev.2.1]; exact Fin.castSucc_lt_last _⟩
      · simp only [hjl, ↓reduceIte]
        set j : Fin m := A⁻¹ (predFin hm)
        have hAj : A j = predFin hm := Equiv.apply_symm_apply A (predFin hm)
        have hAl_lt : A (predFin hm) < predFin hm :=
          lt_predFin_of_ne hm (fun h ↦ hjl (A.injective (hAj.trans h.symm)))
        have hjz : j ≠ zeroFin hm := fun h ↦
          (not_le_of_gt ((h ▸ hAj) ▸ hAzl)) (le_predFin hm (A (predFin hm)))
        have hwc := weakExc_swap_zero_pred_last hm A j hjz hjl hAj hAl_lt
        have hev := pattern4_eval hm A j hjz hjl
        exact ⟨by rw [hwc, hAwc], by
          rw [hev.1, hev.2.2.1, hAj, Fin.castSucc_lt_castSucc_iff]; exact hAl_lt⟩
    · simp only [hiz, ↓reduceIte]
      have hs := awStepPerm_spec hm hA hiz
      simp only [hi, ↓reduceIte] at hs; exact ⟨by omega, hs.2⟩
  · obtain ⟨hAwc, _⟩ := awFinset_mem_extract hm hA
    have hk := sub_one_add_one_of_mem_awFinset hm hA
    dsimp only [awToFunPerm]
    exact ⟨by rw [weakExcedanceCount_extLast, hAwc, hk], by
      rw [extLast_castSucc, extLast_last]; exact Fin.castSucc_lt_last _⟩
  · have hk := sub_one_add_one_of_mem_awFinset hm hA
    have hnot : ¬ i ≤ A i := not_le_of_gt hi
    have hiz : i ≠ zeroFin hm := fun h ↦ by
      have hv := Fin.lt_def.mp (h ▸ hi); change (A (zeroFin hm)).val < 0 at hv; omega
    dsimp only [awToFunPerm]
    have hs := awStepPerm_spec hm hA hiz
    simp only [hnot, ↓reduceIte] at hs; exact ⟨by omega, hs.2⟩

/-! ### Inverse map branches bundled with right-inverse proofs -/

private def awInvSplit {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ awFinset (m + 1) k) (A : Perm (Fin m)) (i : Fin m) (y : Fin (m + 1))
    (hiz : i ≠ zeroFin hm) (hAzl : A (zeroFin hm) < A (predFin hm))
    (hAi : (A i).castSucc = y) (hstep : awStepPerm hm A i = π)
    (hwc : π.weakExcedanceCount + (if i ≤ A i then 1 else 0) = A.weakExcedanceCount + 1) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  if hle : i.castSucc ≤ y then
    have hiA : i ≤ A i := by rwa [← Fin.castSucc_le_castSucc_iff, hAi]
    have hA : A ∈ awFinset m k := by
      have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
      simp only [hiA, ↓reduceIte, hπwc] at hwc; exact mem_awFinset_of_extract hm (by omega) hAzl
    ⟨Sum.inl ⟨⟨A, hA⟩, ⟨i, hiA⟩⟩, by
      dsimp only [awToFunPerm]; simp only [hiz, ↓reduceIte]; exact hstep⟩
  else
    have hiA : A i < i := by rw [← Fin.castSucc_lt_castSucc_iff, hAi]; exact lt_of_not_ge hle
    have hA : A ∈ awFinset m (k - 1) := by
      have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
      have hnot : ¬ i ≤ A i := not_le_of_gt hiA
      simp only [hnot, ↓reduceIte, hπwc] at hwc; exact mem_awFinset_of_extract hm (by omega) hAzl
    ⟨Sum.inr ⟨⟨A, hA⟩, some ⟨i, hiA⟩⟩, hstep⟩

private lemma awInvSplit_eq {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    {hπ : π ∈ awFinset (m + 1) k} {A A₀ : Perm (Fin m)} {i i₀ : Fin m} {y : Fin (m + 1)}
    {hiz hAzl hAi hstep hwc} (hAeq : A = A₀) (hieq : i = i₀) {x : awRecDomain m k}
    (hx_le : ∀ (hA : A₀ ∈ awFinset m k) (hi : i₀ ≤ A₀ i₀), x = Sum.inl ⟨⟨A₀, hA⟩, ⟨i₀, hi⟩⟩)
    (hx_lt : ∀ (hA : A₀ ∈ awFinset m (k - 1)) (hi : A₀ i₀ < i₀),
      x = Sum.inr ⟨⟨A₀, hA⟩, some ⟨i₀, hi⟩⟩) :
    (awInvSplit hm hπ A i y hiz hAzl hAi hstep hwc).1 = x := by
  dsimp only [awInvSplit]
  split_ifs with hle
  · have hiA : i ≤ A i := by rwa [← Fin.castSucc_le_castSucc_iff, hAi]
    have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
    have hA : A ∈ awFinset m k := by
      simp only [hiA, ↓reduceIte, hπwc] at hwc; exact mem_awFinset_of_extract hm (by omega) hAzl
    rw [hx_le (hAeq ▸ hA) (hAeq ▸ hieq ▸ hiA)]; exact awRecDomain_inl_eq hAeq hieq
  · have hiA : A i < i := by rw [← Fin.castSucc_lt_castSucc_iff, hAi]; exact lt_of_not_ge hle
    have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
    have hA : A ∈ awFinset m (k - 1) := by
      have hnot : ¬ i ≤ A i := not_le_of_gt hiA
      simp only [hnot, ↓reduceIte, hπwc] at hwc; exact mem_awFinset_of_extract hm (by omega) hAzl
    rw [hx_lt (hAeq ▸ hA) (hAeq ▸ hieq ▸ hiA)]; exact awRecDomain_inr_some_eq hAeq hieq

private def awInvB1 {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (hπ : π ∈ awFinset (m + 1) k)
    (hq : π (Fin.last m) = Fin.last m)
    (hzp : π (zeroFin hm).castSucc < π (predFin hm).castSucc) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  let A : Perm (Fin m) := restrictOfFixLast π hq
  have hA : A ∈ awFinset m (k - 1) := by
    have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
    have hwc := weakExcedanceCount_extLast A
    rw [extLast_restrictOfFixLast π hq, hπwc] at hwc
    exact mem_awFinset_of_extract hm (by omega) (by
      rw [← Fin.castSucc_lt_castSucc_iff, restrictOfFixLast_castSucc, restrictOfFixLast_castSucc]
      exact hzp)
  ⟨Sum.inr ⟨⟨A, hA⟩, none⟩, extLast_restrictOfFixLast π hq⟩

private def awInvB4 {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (hπ : π ∈ awFinset (m + 1) k)
    (hq : π (Fin.last m) = Fin.last m) (hzeq : π (zeroFin hm).castSucc = (predFin hm).castSucc) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  let σ : Perm (Fin (m + 1)) := π * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc
  have hσq : σ (Fin.last m) = Fin.last m := by
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne', hq]
  let A : Perm (Fin m) := restrictOfFixLast σ hσq
  have hAl : A (predFin hm) = predFin hm := Fin.castSucc_injective m (by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hzeq])
  have hπeq : extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc = π := by
    rw [extLast_restrictOfFixLast σ hσq]
    exact mul_swap_cancel π (zeroFin hm).castSucc (predFin hm).castSucc
  have hA : A ∈ awFinset m k := by
    have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
    have hAz_lt : A (zeroFin hm) < predFin hm := by
      have hne1 : π (predFin hm).castSucc ≠ Fin.last m := fun h ↦
        (Fin.castSucc_lt_last _).ne (π.injective (h.trans hq.symm))
      have hne2 : π (predFin hm).castSucc ≠ (predFin hm).castSucc := fun h ↦
        (zeroFin_ne_predFin hm).symm (Fin.castSucc_injective m (π.injective (h.trans hzeq.symm)))
      rw [← Fin.castSucc_lt_castSucc_iff, restrictOfFixLast_castSucc]
      simpa only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
        lt_predFin_castSucc_of_ne hm hne1 hne2
    have hwc := weakExc_swap_pred hm A (zeroFin hm) (zeroFin_ne_predFin hm) hAl
    have hzl : zeroFin hm ≤ A (zeroFin hm) := zeroFin_le hm _
    rw [hπeq, hπwc] at hwc; simp only [hzl, ↓reduceIte] at hwc
    exact mem_awFinset_of_extract hm (by omega) (by rw [hAl]; exact hAz_lt)
  ⟨Sum.inl ⟨⟨A, hA⟩, ⟨zeroFin hm, zeroFin_le hm _⟩⟩, by
    have hinv : A⁻¹ (predFin hm) = predFin hm := (Equiv.symm_apply_eq A).mpr hAl.symm
    dsimp only [awToFunPerm]; simp only [↓reduceIte, hinv]; exact hπeq⟩

private def awInvB23 {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (hπ : π ∈ awFinset (m + 1) k)
    (hq : π (Fin.last m) = Fin.last m)
    (hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc)
    (hzeq : π (zeroFin hm).castSucc ≠ (predFin hm).castSucc) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  have hqne : π (Fin.last m) ≠ (predFin hm).castSucc := by
    rw [hq]; exact (Fin.castSucc_lt_last _).ne'
  let i : Fin m := preimageFin π (predFin hm).castSucc hqne
  have hi_app : π i.castSucc = (predFin hm).castSucc :=
    apply_preimageFin_castSucc π (predFin hm).castSucc hqne
  have hpz := lt_of_not_lt_zero_pred hm π hzp
  have hzlt : π (zeroFin hm).castSucc < (predFin hm).castSucc := lt_predFin_castSucc_of_ne hm
    (fun h ↦ (Fin.castSucc_lt_last _).ne (π.injective (h.trans hq.symm))) hzeq
  have hiz : i ≠ zeroFin hm := fun h ↦ hzeq (by rw [← h, hi_app])
  have hil : i ≠ predFin hm := fun h ↦ (ne_of_lt (lt_trans hpz hzlt)) (by
    have := hi_app; rw [h] at this; exact this)
  let σ : Perm (Fin (m + 1)) := π * Equiv.swap i.castSucc (predFin hm).castSucc
  have hσq : σ (Fin.last m) = Fin.last m := by
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last _).ne', hq]
  let A : Perm (Fin m) := restrictOfFixLast σ hσq
  have hAl : A (predFin hm) = predFin hm := Fin.castSucc_injective m (by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hi_app])
  have hAz : (A (zeroFin hm)).castSucc = π (zeroFin hm).castSucc := by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (castSucc_ne (zeroFin_ne_predFin hm))]
  have hAi : (A i).castSucc = π (predFin hm).castSucc := by
    rw [restrictOfFixLast_castSucc]; simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hAzl : A (zeroFin hm) < A (predFin hm) := by
    rw [hAl, ← Fin.castSucc_lt_castSucc_iff, hAz]; exact hzlt
  have hnotAzi : ¬ A (zeroFin hm) < A i := by
    rw [← Fin.castSucc_lt_castSucc_iff, hAz, hAi]; exact not_lt_of_gt hpz
  have hπeq : extLast A * Equiv.swap i.castSucc (predFin hm).castSucc = π := by
    rw [extLast_restrictOfFixLast σ hσq]; exact mul_swap_cancel π i.castSucc (predFin hm).castSucc
  awInvSplit hm hπ A i (π (predFin hm).castSucc) hiz hAzl hAi
    (by dsimp only [awStepPerm]; simp only [hnotAzi, hAl, ↓reduceIte]; exact hπeq)
    (by have h := weakExc_swap_pred hm A i hil hAl; rwa [hπeq] at h)

private def awInvA12 {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (hπ : π ∈ awFinset (m + 1) k)
    (hq : π (Fin.last m) ≠ Fin.last m)
    (hzp : π (zeroFin hm).castSucc < π (predFin hm).castSucc) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  let i : Fin m := preimageFin π (Fin.last m) hq
  have hi_app : π i.castSucc = Fin.last m := apply_preimageFin_castSucc π (Fin.last m) hq
  have hzq : π (zeroFin hm).castSucc < π (Fin.last m) := ((awFinset_succ_mem_iff hm).mp hπ).2
  have hiz : i ≠ zeroFin hm := fun h ↦
    (not_le_of_gt hzq) (by rw [← h, hi_app]; exact Fin.le_last _)
  let σ : Perm (Fin (m + 1)) := π * Equiv.swap i.castSucc (Fin.last m)
  have hσq : σ (Fin.last m) = Fin.last m := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hi_app]
  let A : Perm (Fin m) := restrictOfFixLast σ hσq
  have hAz : (A (zeroFin hm)).castSucc = π (zeroFin hm).castSucc := by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (Fin.castSucc_lt_last _).ne]
  have hAi : (A i).castSucc = π (Fin.last m) := by
    rw [restrictOfFixLast_castSucc]; simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hAzi : A (zeroFin hm) < A i := by
    rw [← Fin.castSucc_lt_castSucc_iff, hAz, hAi]; exact hzq
  have hAzl : A (zeroFin hm) < A (predFin hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff, hAz, restrictOfFixLast_castSucc]
    by_cases hil : i = predFin hm
    · rw [← hil]; simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hzq]
    · simp only [σ, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (castSucc_ne (Ne.symm hil)) (Fin.castSucc_lt_last _).ne, hzp]
  have hπeq : extLast A * Equiv.swap i.castSucc (Fin.last m) = π := by
    rw [extLast_restrictOfFixLast σ hσq]; exact mul_swap_cancel π i.castSucc (Fin.last m)
  awInvSplit hm hπ A i (π (Fin.last m)) hiz hAzl hAi
    (by dsimp only [awStepPerm]; simp only [hAzi, ↓reduceIte]; exact hπeq)
    (by have h := weakExcedanceCount_extLast_swap_last A i; rwa [hπeq] at h)

private def awInvA5 {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (hπ : π ∈ awFinset (m + 1) k)
    (hq : π (Fin.last m) ≠ Fin.last m)
    (hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc)
    (hqeq : π (Fin.last m) = (predFin hm).castSucc) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  let i : Fin m := preimageFin π (Fin.last m) hq
  have hi_app : π i.castSucc = Fin.last m := apply_preimageFin_castSucc π (Fin.last m) hq
  have hzq : π (zeroFin hm).castSucc < π (Fin.last m) := ((awFinset_succ_mem_iff hm).mp hπ).2
  have hpz := lt_of_not_lt_zero_pred hm π hzp
  have hiz : i ≠ zeroFin hm := fun h ↦
    (not_le_of_gt hzq) (by rw [← h, hi_app]; exact Fin.le_last _)
  have hil : i ≠ predFin hm := fun h ↦
    (not_le_of_gt hpz) (by rw [← h, hi_app]; exact Fin.le_last _)
  let σ : Perm (Fin (m + 1)) :=
    π * Equiv.swap i.castSucc (Fin.last m) * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc
  have hσq : σ (Fin.last m) = Fin.last m := by
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne',
      Equiv.swap_apply_right, hi_app]
  let A : Perm (Fin m) := restrictOfFixLast σ hσq
  have hAi : A i = predFin hm := Fin.castSucc_injective m (by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz) (castSucc_ne hil),
      Equiv.swap_apply_left, hqeq])
  have hπeq : extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc *
      Equiv.swap i.castSucc (Fin.last m) = π := by
    rw [extLast_restrictOfFixLast σ hσq]
    exact mul_swap_swap_cancel π i.castSucc (Fin.last m)
      (zeroFin hm).castSucc (predFin hm).castSucc
  have hA : A ∈ awFinset m k := by
    have hπwc := ((awFinset_succ_mem_iff hm).mp hπ).1
    have hAz : (A (zeroFin hm)).castSucc = π (predFin hm).castSucc := by
      rw [restrictOfFixLast_castSucc]
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (castSucc_ne hil.symm) (Fin.castSucc_lt_last _).ne]
    have hAl : (A (predFin hm)).castSucc = π (zeroFin hm).castSucc := by
      rw [restrictOfFixLast_castSucc]
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (Fin.castSucc_lt_last _).ne]
    have hAl_lt : A (predFin hm) < predFin hm := by
      rw [← Fin.castSucc_lt_castSucc_iff, hAl, ← hqeq]; exact hzq
    have hwc := weakExc_swap_zero_pred_last hm A i hiz hil hAi hAl_lt
    rw [hπeq, hπwc] at hwc
    exact mem_awFinset_of_extract hm hwc.symm (by
      rw [← Fin.castSucc_lt_castSucc_iff, hAz, hAl]; exact hpz)
  ⟨Sum.inl ⟨⟨A, hA⟩, ⟨zeroFin hm, zeroFin_le hm _⟩⟩, by
    have hinv : A⁻¹ (predFin hm) = i := (Equiv.symm_apply_eq A).mpr hAi.symm
    dsimp only [awToFunPerm]; simp only [↓reduceIte, hinv, hil]; exact hπeq⟩

private def awInvA34 {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (hπ : π ∈ awFinset (m + 1) k)
    (hq : π (Fin.last m) ≠ Fin.last m)
    (hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc)
    (hqne : π (Fin.last m) ≠ (predFin hm).castSucc) :
    { x : awRecDomain m k // awToFunPerm hm x = π } :=
  let i : Fin m := preimageFin π (Fin.last m) hq
  have hi_app : π i.castSucc = Fin.last m := apply_preimageFin_castSucc π (Fin.last m) hq
  have hzq : π (zeroFin hm).castSucc < π (Fin.last m) := ((awFinset_succ_mem_iff hm).mp hπ).2
  have hpz := lt_of_not_lt_zero_pred hm π hzp
  have hqlt : π (Fin.last m) < (predFin hm).castSucc := lt_predFin_castSucc_of_ne hm hq hqne
  have hiz : i ≠ zeroFin hm := fun h ↦
    (not_le_of_gt hzq) (by rw [← h, hi_app]; exact Fin.le_last _)
  have hil : i ≠ predFin hm := fun h ↦
    (not_le_of_gt hpz) (by rw [← h, hi_app]; exact Fin.le_last _)
  let σ : Perm (Fin (m + 1)) :=
    π * Equiv.swap (predFin hm).castSucc (Fin.last m) * Equiv.swap i.castSucc (Fin.last m)
  have hσq : σ (Fin.last m) = Fin.last m := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hil) (Fin.castSucc_lt_last i).ne, hi_app]
  let A : Perm (Fin m) := restrictOfFixLast σ hσq
  have hAz : (A (zeroFin hm)).castSucc = π (zeroFin hm).castSucc := by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hiz.symm) (Fin.castSucc_lt_last _).ne,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne (zeroFin_ne_predFin hm))
        (Fin.castSucc_lt_last _).ne]
  have hAl : (A (predFin hm)).castSucc = π (Fin.last m) := by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (castSucc_ne hil.symm) (Fin.castSucc_lt_last _).ne,
      Equiv.swap_apply_left]
  have hAi : (A i).castSucc = π (predFin hm).castSucc := by
    rw [restrictOfFixLast_castSucc]
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hAzl : A (zeroFin hm) < A (predFin hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff, hAz, hAl]; exact hzq
  have hAl_lt : A (predFin hm) < predFin hm := by
    rw [← Fin.castSucc_lt_castSucc_iff, hAl]; exact hqlt
  have hnotAzi : ¬ A (zeroFin hm) < A i := by
    rw [← Fin.castSucc_lt_castSucc_iff, hAz, hAi]; exact not_lt_of_gt hpz
  have hAi_ne : A i ≠ predFin hm := ne_of_lt (by
    rw [← Fin.castSucc_lt_castSucc_iff, hAi]; exact lt_trans (lt_trans hpz hzq) hqlt)
  have hπeq : extLast A * Equiv.swap i.castSucc (Fin.last m) *
      Equiv.swap (predFin hm).castSucc (Fin.last m) = π := by
    rw [extLast_restrictOfFixLast σ hσq]
    exact mul_swap_swap_cancel π (predFin hm).castSucc (Fin.last m) i.castSucc (Fin.last m)
  awInvSplit hm hπ A i (π (predFin hm).castSucc) hiz hAzl hAi
    (by dsimp only [awStepPerm]; simp only [hnotAzi, ne_of_lt hAl_lt, ↓reduceIte]; exact hπeq)
    (by have h := weakExc_swap_last_pred hm A i hil hAl_lt hAi_ne; rwa [hπeq] at h)

private def awInvPair {m k : ℕ} (hm : 2 ≤ m)
    (π : { π : Perm (Fin (m + 1)) // π ∈ awFinset (m + 1) k }) :
    { x : awRecDomain m k // awToFunPerm hm x = π.1 } :=
  if hq : π.1 (Fin.last m) = Fin.last m then
    if hzp : π.1 (zeroFin hm).castSucc < π.1 (predFin hm).castSucc then
      awInvB1 hm π.1 π.2 hq hzp
    else if hzeq : π.1 (zeroFin hm).castSucc = (predFin hm).castSucc then
      awInvB4 hm π.1 π.2 hq hzeq
    else
      awInvB23 hm π.1 π.2 hq hzp hzeq
  else
    if hzp : π.1 (zeroFin hm).castSucc < π.1 (predFin hm).castSucc then
      awInvA12 hm π.1 π.2 hq hzp
    else if hqeq : π.1 (Fin.last m) = (predFin hm).castSucc then
      awInvA5 hm π.1 π.2 hq hzp hqeq
    else
      awInvA34 hm π.1 π.2 hq hzp hqeq

/-! ### Left-inverse verification -/

private lemma awInvPair_congr {m k : ℕ} (hm : 2 ≤ m) {π₁ π₂ : Perm (Fin (m + 1))}
    (h₁ : π₁ ∈ awFinset (m + 1) k) (heq : π₁ = π₂) :
    (awInvPair hm ⟨π₁, h₁⟩).1 = (awInvPair hm ⟨π₂, heq ▸ h₁⟩).1 := by
  subst heq; rfl

private lemma awInvPair_awStepPerm {m k : ℕ} (hm : 2 ≤ m) {A : Perm (Fin m)} {i : Fin m}
    (hAzl : A (zeroFin hm) < A (predFin hm)) (hiz : i ≠ zeroFin hm)
    (hπ : awStepPerm hm A i ∈ awFinset (m + 1) k) (x : awRecDomain m k)
    (hx_le : ∀ (hA : A ∈ awFinset m k) (hi : i ≤ A i), x = Sum.inl ⟨⟨A, hA⟩, ⟨i, hi⟩⟩)
    (hx_lt : ∀ (hA : A ∈ awFinset m (k - 1)) (hi : A i < i),
      x = Sum.inr ⟨⟨A, hA⟩, some ⟨i, hi⟩⟩) :
    (awInvPair hm ⟨awStepPerm hm A i, hπ⟩).1 = x := by
  by_cases hAzi : A (zeroFin hm) < A i
  · set π := extLast A * Equiv.swap i.castSucc (Fin.last m)
    rw [awInvPair_congr hm hπ
      (by simp only [awStepPerm, hAzi, ↓reduceIte]; rfl : awStepPerm hm A i = π)]
    have hev := pattern1_eval hm A i hiz hAzl
    have hq : π (Fin.last m) ≠ Fin.last m := hev.1 ▸ (Fin.castSucc_lt_last (A i)).ne
    have hzp : π (zeroFin hm).castSucc < π (predFin hm).castSucc := hev.2.2.2
    have hi_eq := preimageFin_eq_of_apply π (Fin.last m) hq hev.2.1
    dsimp only [awInvPair]; simp only [hq, hzp, ↓reduceDIte, awInvA12]
    exact awInvSplit_eq hm (restrictOfFixLast_eq_of_eq_extLast _ (by
      rw [hi_eq]; exact mul_swap_cancel (extLast A) i.castSucc (Fin.last m))) hi_eq hx_le hx_lt
  · have hAiz : A i < A (zeroFin hm) :=
      lt_of_le_of_ne (not_lt.mp hAzi) (fun h ↦ hiz (A.injective h))
    have hil : i ≠ predFin hm := fun h ↦ (not_lt_of_gt hAiz) (h ▸ hAzl)
    by_cases hAl : A (predFin hm) = predFin hm
    · set π := extLast A * Equiv.swap i.castSucc (predFin hm).castSucc
      rw [awInvPair_congr hm hπ
        (by simp only [awStepPerm, hAzi, hAl, ↓reduceIte]; rfl : awStepPerm hm A i = π)]
      have hev := pattern2_eval hm A i
      have hq : π (Fin.last m) = Fin.last m := hev.1
      have hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc := by
        rw [hev.2.2.2 hiz, hev.2.2.1, Fin.castSucc_lt_castSucc_iff]; exact not_lt_of_gt hAiz
      have hzeq : π (zeroFin hm).castSucc ≠ (predFin hm).castSucc := by
        rw [hev.2.2.2 hiz]
        exact fun h ↦ (ne_of_lt (by rw [← hAl]; exact hAzl)) (Fin.castSucc_injective m h)
      have hqne : π (Fin.last m) ≠ (predFin hm).castSucc := by
        rw [hq]; exact (Fin.castSucc_lt_last _).ne'
      have hi_eq := preimageFin_eq_of_apply π (predFin hm).castSucc hqne (by rw [hev.2.1, hAl])
      dsimp only [awInvPair]; simp only [hq, hzp, ↓reduceDIte]
      simp only [hzeq, ↓reduceDIte, awInvB23]
      exact awInvSplit_eq hm (restrictOfFixLast_eq_of_eq_extLast _ (by
        rw [hi_eq]; exact mul_swap_cancel (extLast A) i.castSucc (predFin hm).castSucc))
        hi_eq hx_le hx_lt
    · set π := extLast A * Equiv.swap i.castSucc (Fin.last m) *
        Equiv.swap (predFin hm).castSucc (Fin.last m)
      rw [awInvPair_congr hm hπ
        (by simp only [awStepPerm, hAzi, hAl, ↓reduceIte]; rfl : awStepPerm hm A i = π)]
      have hev := pattern3_eval hm A i hiz hil
      have hq : π (Fin.last m) ≠ Fin.last m := hev.1 ▸ (Fin.castSucc_lt_last (A (predFin hm))).ne
      have hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc := by
        rw [hev.2.2.2, hev.2.1, Fin.castSucc_lt_castSucc_iff]; exact not_lt_of_gt hAiz
      have hqeq : π (Fin.last m) ≠ (predFin hm).castSucc := by
        rw [hev.1]; exact fun h ↦ hAl (Fin.castSucc_injective m h)
      have hi_eq := preimageFin_eq_of_apply π (Fin.last m) hq hev.2.2.1
      dsimp only [awInvPair]; simp only [hq, hzp, ↓reduceDIte]
      simp only [hqeq, ↓reduceDIte, awInvA34]
      exact awInvSplit_eq hm (restrictOfFixLast_eq_of_eq_extLast _ (by
        rw [hi_eq]
        exact mul_swap_swap_cancel (extLast A) i.castSucc (Fin.last m)
          (predFin hm).castSucc (Fin.last m))) hi_eq hx_le hx_lt

private lemma awInvPair_left_inv {m k : ℕ} (hm : 2 ≤ m) (x : awRecDomain m k) :
    (awInvPair hm ⟨awToFunPerm hm x, awToFunPerm_mem hm x⟩).1 = x := by
  rcases x with ⟨⟨A, hA⟩, ⟨i, hi⟩⟩ | ⟨⟨A, hA⟩, none | ⟨i, hi⟩⟩
  · obtain ⟨_, hAzl⟩ := awFinset_mem_extract hm hA
    by_cases hiz : i = zeroFin hm
    · subst hiz
      by_cases hjl : A⁻¹ (predFin hm) = predFin hm
      · have hAl : A (predFin hm) = predFin hm := ((Equiv.symm_apply_eq A).mp hjl).symm
        set π := extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc
        rw [awInvPair_congr hm _ (by simp only [awToFunPerm, hjl, ↓reduceIte]; rfl :
          awToFunPerm hm (Sum.inl ⟨⟨A, hA⟩, ⟨zeroFin hm, hi⟩⟩) = π)]
        have hev := pattern2_eval hm A (zeroFin hm)
        have hq : π (Fin.last m) = Fin.last m := hev.1
        have hzeq : π (zeroFin hm).castSucc = (predFin hm).castSucc := by rw [hev.2.1, hAl]
        have hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc := by
          rw [hzeq, hev.2.2.1, Fin.castSucc_lt_castSucc_iff]
          exact not_lt_of_gt (by rw [← hAl]; exact hAzl)
        dsimp only [awInvPair]; simp only [hq, hzp, ↓reduceDIte]
        simp only [hzeq, ↓reduceDIte, awInvB4]
        exact awRecDomain_inl_eq (restrictOfFixLast_eq_of_eq_extLast _
          (mul_swap_cancel (extLast A) (zeroFin hm).castSucc (predFin hm).castSucc)) rfl
      · set j : Fin m := A⁻¹ (predFin hm)
        have hAj : A j = predFin hm := Equiv.apply_symm_apply A (predFin hm)
        have hjz : j ≠ zeroFin hm := fun h ↦
          (not_le_of_gt ((h ▸ hAj) ▸ hAzl)) (le_predFin hm (A (predFin hm)))
        set π := extLast A * Equiv.swap (zeroFin hm).castSucc (predFin hm).castSucc *
          Equiv.swap j.castSucc (Fin.last m)
        rw [awInvPair_congr hm _ (by
          dsimp only [awToFunPerm]
          simp only [show A⁻¹ (predFin hm) = j from rfl, hjl, ↓reduceIte]; rfl :
          awToFunPerm hm (Sum.inl ⟨⟨A, hA⟩, ⟨zeroFin hm, hi⟩⟩) = π)]
        have hev := pattern4_eval hm A j hjz hjl
        have hqeq : π (Fin.last m) = (predFin hm).castSucc := by rw [hev.1, hAj]
        have hq : π (Fin.last m) ≠ Fin.last m := by rw [hqeq]; exact (Fin.castSucc_lt_last _).ne
        have hzp : ¬ π (zeroFin hm).castSucc < π (predFin hm).castSucc := by
          rw [hev.2.2.1, hev.2.2.2, Fin.castSucc_lt_castSucc_iff]; exact not_lt_of_gt hAzl
        have hj_eq := preimageFin_eq_of_apply π (Fin.last m) hq hev.2.1
        dsimp only [awInvPair]; simp only [hq, hzp, ↓reduceDIte]
        simp only [hqeq, ↓reduceDIte, awInvA5]
        exact awRecDomain_inl_eq (restrictOfFixLast_eq_of_eq_extLast _ (by
          rw [hj_eq]
          exact mul_swap_swap_cancel (extLast A) (zeroFin hm).castSucc (predFin hm).castSucc
            j.castSucc (Fin.last m))) rfl
    · rw [awInvPair_congr hm _ (by simp only [awToFunPerm, hiz, ↓reduceIte] :
        awToFunPerm hm (Sum.inl ⟨⟨A, hA⟩, ⟨i, hi⟩⟩) = awStepPerm hm A i)]
      exact awInvPair_awStepPerm hm hAzl hiz _ _
        (fun _ _ ↦ rfl) (fun _ hlt ↦ absurd hi (not_le_of_gt hlt))
  · obtain ⟨_, hAzl⟩ := awFinset_mem_extract hm hA
    have hq : extLast A (Fin.last m) = Fin.last m := extLast_last A
    have hzp : extLast A (zeroFin hm).castSucc < extLast A (predFin hm).castSucc := by
      rw [extLast_castSucc, extLast_castSucc, Fin.castSucc_lt_castSucc_iff]; exact hAzl
    dsimp only [awToFunPerm, awInvPair]
    simp only [hq, hzp, ↓reduceDIte, awInvB1]
    exact awRecDomain_inr_none_eq (restrictOfFixLast_extLast A)
  · obtain ⟨_, hAzl⟩ := awFinset_mem_extract hm hA
    have hiz : i ≠ zeroFin hm := fun h ↦ by
      have hv := Fin.lt_def.mp (h ▸ hi); change (A (zeroFin hm)).val < 0 at hv; omega
    exact awInvPair_awStepPerm hm hAzl hiz
      (awToFunPerm_mem hm (Sum.inr ⟨⟨A, hA⟩, some ⟨i, hi⟩⟩)) _
      (fun _ hle ↦ absurd hle (not_le_of_gt hi)) (fun _ _ ↦ rfl)

/-! ### Explicit bijection, bijective recurrence, and concrete verification -/

/-- Table 1 (`main.tex:344-394`): explicit nine-case combinatorial bijection between
`awRecDomain m k` and `awFinset (m + 1) k` for `2 ≤ m`. -/
def awRecEquiv {m k : ℕ} (hm : 2 ≤ m) :
    awRecDomain m k ≃ { π : Perm (Fin (m + 1)) // π ∈ awFinset (m + 1) k } where
  toFun x := ⟨awToFunPerm hm x, awToFunPerm_mem hm x⟩
  invFun π := (awInvPair hm π).1
  left_inv := awInvPair_left_inv hm
  right_inv π := Subtype.ext (awInvPair hm π).2

/-- On a terminal insertion `Sum.inr ⟨A, none⟩`, `awRecEquiv` appends a fixed maximum via
`extLast`. -/
@[simp, grind =]
theorem awRecEquiv_inr_none {m k : ℕ} (hm : 2 ≤ m)
    (A : { A : Perm (Fin m) // A ∈ awFinset m (k - 1) }) :
    (awRecEquiv hm (Sum.inr ⟨A, none⟩)).1 = extLast A.1 := by
  rfl

private lemma card_weakExc_subtype {m : ℕ} (A : Perm (Fin m)) :
    Fintype.card { i : Fin m // i ≤ A i } = A.weakExcedanceCount := by
  rw [Fintype.card_subtype, weakExcedanceCount_def]
  exact congrArg Finset.card (by ext i; simp [mem_weakExcedanceSet_iff])

private lemma card_lt_subtype_add {m : ℕ} (A : Perm (Fin m)) :
    Fintype.card { i : Fin m // A i < i } + A.weakExcedanceCount = m := by
  rw [Fintype.card_subtype, weakExcedanceCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ A i < i) A.weakExcedanceSet := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (not_le_of_gt (Finset.mem_filter.mp hi1).2) ((mem_weakExcedanceSet_iff A i).mp hi2)
  have hunion :
      (Finset.univ.filter fun i : Fin m ↦ A i < i) ∪ A.weakExcedanceSet = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_weakExcedanceSet_iff, iff_true]
    exact lt_or_ge (A i) i
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Theorem 3.4 (`main.tex:315-320`, Eq. (11)): bijective proof of the Eulerian two-term recurrence
for `awFinset` when `3 ≤ n`, obtained directly from `Fintype.card_congr (awRecEquiv ...)`. -/
theorem card_awFinset_rec_bijective {n k : ℕ} (hn : 3 ≤ n) :
    k * (awFinset (n - 1) k).card + (n + 1 - k) * (awFinset (n - 1) (k - 1)).card =
      (awFinset n k).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hcard := Fintype.card_congr (awRecEquiv (k := k) hm)
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, Fintype.card_coe] at hcard
  have hsum1 :
      ∑ A : { A : Perm (Fin m) // A ∈ awFinset m k }, Fintype.card { i : Fin m // i ≤ A.1 i } =
        k * (awFinset m k).card := by
    have hconst : ∀ A : { A : Perm (Fin m) // A ∈ awFinset m k },
        Fintype.card { i : Fin m // i ≤ A.1 i } = k := fun A ↦ by
      rw [card_weakExc_subtype, (awFinset_mem_extract hm A.2).1]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  have hsum2 :
      ∑ A : { A : Perm (Fin m) // A ∈ awFinset m (k - 1) },
          Fintype.card (Option { i : Fin m // A.1 i < i }) =
        (m + 1 + 1 - k) * (awFinset m (k - 1)).card := by
    have hconst : ∀ A : { A : Perm (Fin m) // A ∈ awFinset m (k - 1) },
        Fintype.card (Option { i : Fin m // A.1 i < i }) = m + 1 + 1 - k := fun A ↦ by
      rw [Fintype.card_option]
      have hlt := card_lt_subtype_add A.1
      have hwc := (awFinset_mem_extract hm A.2).1
      have h1 := (one_le_weakExcedanceCount_and_le (by omega : 1 ≤ m) A.1).1; omega
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  rw [hsum1, hsum2] at hcard; simpa using hcard

private lemma awRecEquiv_val {m k : ℕ} (hm : 2 ≤ m) (x : awRecDomain m k) :
    (awRecEquiv hm x).1 = awToFunPerm hm x := rfl

private lemma extLast_word {m : ℕ} (w : List (Fin m)) (hw : w.Perm (List.finRange m))
    (j : Fin (m + 1)) : extLast (ofWord w hw) j =
      if h : j.val < m then (ofWord w hw ⟨j.val, h⟩).castSucc else Fin.last m :=
  Fin.lastCases (by simp [extLast_last]) (fun i ↦ by simp [extLast_castSucc, i.isLt]) j

/-- Non-vacuity witness verifying `awRecDomain` and `awRecEquiv` on `m = 2, k = 2` (`n = 3`) and
`m = 3, k = 2` (`n = 4`), with `|AW_{3,2}| = 2`, `|AW_{4,2}| = 4`, and explicit images. -/
theorem awRecEquiv_witness_fin3 :
    let p12 : Perm (Fin 2) := ofWord [0, 1] (by decide)
    let p213 : Perm (Fin 3) := ofWord [1, 0, 2] (by decide)
    let p132 : Perm (Fin 3) := ofWord [0, 2, 1] (by decide)
    let f32 := awRecEquiv (m := 3) (k := 2) (by omega)
    let f33 := awRecEquiv (m := 3) (k := 3) (by omega)
    (awFinset 3 2).card = 2 ∧ (awFinset 4 2).card = 4 ∧
      ∃ (hp12 : p12 ∈ awFinset 2 2) (h12_0 : (0 : Fin 2) ≤ p12 0) (h12_1 : (1 : Fin 2) ≤ p12 1)
        (hp213 : p213 ∈ awFinset 3 2) (hp132 : p132 ∈ awFinset 3 2)
        (h132_0 : (0 : Fin 3) ≤ p132 0) (h132_1 : (1 : Fin 3) ≤ p132 1)
        (h213_0 : (0 : Fin 3) ≤ p213 0) (h213_2 : (2 : Fin 3) ≤ p213 2) (h132_2 : p132 2 < 2),
        (∀ π ∈ [ofWord [1, 3, 0, 2] (by decide), ofWord [0, 3, 1, 2] (by decide),
          ofWord [2, 0, 1, 3] (by decide), ofWord [1, 0, 3, 2] (by decide)],
          π ∈ awFinset 4 2) ∧
        (awRecEquiv (k := 2) (by omega : 2 ≤ 2) (Sum.inl ⟨⟨p12, hp12⟩, ⟨0, h12_0⟩⟩)).1 = p213 ∧
        (awRecEquiv (k := 2) (by omega : 2 ≤ 2) (Sum.inl ⟨⟨p12, hp12⟩, ⟨1, h12_1⟩⟩)).1 = p132 ∧
        (f32 (Sum.inl ⟨⟨p132, hp132⟩, ⟨0, h132_0⟩⟩)).1 = ofWord [1, 3, 0, 2] (by decide) ∧
        (f32 (Sum.inl ⟨⟨p132, hp132⟩, ⟨1, h132_1⟩⟩)).1 = ofWord [0, 3, 1, 2] (by decide) ∧
        (f32 (Sum.inl ⟨⟨p213, hp213⟩, ⟨0, h213_0⟩⟩)).1 = ofWord [2, 0, 1, 3] (by decide) ∧
        (f32 (Sum.inl ⟨⟨p213, hp213⟩, ⟨2, h213_2⟩⟩)).1 = ofWord [1, 0, 3, 2] (by decide) ∧
        (f33 (Sum.inr ⟨⟨p132, hp132⟩, none⟩)).1 = ofWord [0, 2, 1, 3] (by decide) ∧
        (f33 (Sum.inr ⟨⟨p132, hp132⟩, some ⟨2, h132_2⟩⟩)).1 = ofWord [0, 2, 3, 1] (by decide) := by
  intro p12 p213 p132 f32 f33
  have hc : (awFinset 3 2).card = 2 ∧ (awFinset 3 1).card = 0 := by
    simp only [awFinset_def]; decide
  have hrec : 2 * (awFinset 3 2).card + 3 * (awFinset 3 1).card = (awFinset 4 2).card :=
    card_awFinset_rec_bijective (n := 4) (k := 2) (by omega)
  have hp12 : p12 ∈ awFinset 2 2 := (mem_awFinset_iff (by omega)).mpr (by decide)
  have hp213 : p213 ∈ awFinset 3 2 := (mem_awFinset_iff (by omega)).mpr (by decide)
  have hp132 : p132 ∈ awFinset 3 2 := (mem_awFinset_iff (by omega)).mpr (by decide)
  refine ⟨hc.1, by omega, hp12, by decide, by decide, hp213, hp132, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl | rfl | rfl <;> exact (mem_awFinset_iff (by omega)).mpr (by decide)
  all_goals rw [awRecEquiv_val]; dsimp only [awToFunPerm, awStepPerm, p12, p213, p132]; ext x
  all_goals try simp only [apply_ite (fun σ : Perm _ ↦ σ x)]
  all_goals fin_cases x <;> (simp only [mul_apply, extLast_word, ofWord_apply]; decide)

/-- Concrete `Fin 5` witness showing that splitting the `π_1 > π_{n-1}`, `π_n < n - 1` branch on
`π_n ≥ i` vs `π_n < i` misclassifies the image of `A = ofWord [1, 3, 0, 2] ∈ awFinset 4 2` at
position `i = 2` (`A 2 = 0 < 2`): `awRecEquiv` sends `(A, 2)` to `A' = ofWord [1, 3, 4, 0, 2]`,
which satisfies `A' 3 < 2` (`π_4 < i`) while `2 ≤ A' 4` (`π_5 ≥ i`). -/
theorem table1_literal_a3_counterexample :
    let A : Perm (Fin 4) := ofWord ([1, 3, 0, 2] : List (Fin 4)) (by decide)
    ∃ (hA : A ∈ awFinset 4 2) (hi : A ⟨2, by omega⟩ < ⟨2, by omega⟩),
      let A' : Perm (Fin 5) :=
        (awRecEquiv (m := 4) (k := 3) (by omega)
          (Sum.inr ⟨⟨A, hA⟩, some ⟨⟨2, by omega⟩, hi⟩⟩)).1
      A' = ofWord ([1, 3, 4, 0, 2] : List (Fin 5)) (by decide) ∧
        A' ⟨3, by omega⟩ < A' ⟨0, by omega⟩ ∧
        A' ⟨4, by omega⟩ < ⟨3, by omega⟩ ∧
        A' ⟨3, by omega⟩ < ⟨2, by omega⟩ ∧
        (⟨2, by omega⟩ : Fin 5) ≤ A' ⟨4, by omega⟩ := by
  let A : Perm (Fin 4) := ofWord ([1, 3, 0, 2] : List (Fin 4)) (by decide)
  have hA : A ∈ awFinset 4 2 := by
    rw [mem_awFinset_iff (by omega), mem_weakExcFinset_iff]; decide
  have hi : A ⟨2, by omega⟩ < ⟨2, by omega⟩ := by decide
  refine ⟨hA, hi, ?_⟩
  have hnot1 : ¬ A (zeroFin (m := 4) (by omega)) < A ⟨2, by omega⟩ := by decide
  have hnot2 : A (predFin (m := 4) (by omega)) ≠ predFin (m := 4) (by omega) := by decide
  have hA' :
      (awRecEquiv (m := 4) (k := 3) (by omega)
        (Sum.inr ⟨⟨A, hA⟩, some ⟨⟨2, by omega⟩, hi⟩⟩)).1 =
      ofWord ([1, 3, 4, 0, 2] : List (Fin 5)) (by decide) := by
    change awStepPerm (m := 4) (by omega) A ⟨2, by omega⟩ = _
    simp only [awStepPerm, hnot1, hnot2, ↓reduceIte]
    have hev := pattern3_eval (m := 4) (by omega) A ⟨2, by omega⟩ (by decide) (by decide)
    have h1 : (extLast A * Equiv.swap (⟨2, by omega⟩ : Fin 4).castSucc (Fin.last 4) *
        Equiv.swap (predFin (m := 4) (by omega)).castSucc (Fin.last 4))
        (⟨1, by omega⟩ : Fin 4).castSucc = (A ⟨1, by omega⟩).castSucc := by
      simp only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (castSucc_ne (by decide :
          (⟨1, by omega⟩ : Fin 4) ≠ predFin (m := 4) (by omega))) (Fin.castSucc_lt_last _).ne,
        Equiv.swap_apply_of_ne_of_ne (castSucc_ne (by decide :
          (⟨1, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩)) (Fin.castSucc_lt_last _).ne, extLast_castSucc]
    ext x
    fin_cases x
    · exact congrArg Fin.val (hev.2.2.2.trans (by decide))
    · exact congrArg Fin.val (h1.trans (by decide))
    · exact congrArg Fin.val (hev.2.2.1.trans (by decide))
    · exact congrArg Fin.val (hev.2.1.trans (by decide))
    · exact congrArg Fin.val (hev.1.trans (by decide))
  rw [hA']
  exact ⟨rfl, by decide⟩

end Papers.arxiv_1406_7317
