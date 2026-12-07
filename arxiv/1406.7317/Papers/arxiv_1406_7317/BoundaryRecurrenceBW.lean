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
# Combinatorial Table 2 Bijection for $BW_{n,k}$

This module formalizes the explicit combinatorial Table 2 bijection
$g : \{BW_{n-1,k}, BW_{n-1,k-1}\} \to BW_{n,k}$ from Section 3 of *Combinatorial Interpretation
of General Eulerian Numbers* (`arXiv:1406.7317v1`), yielding a direct bijective proof of the
Eulerian two-term recurrence for $|BW_{n,k}|$ when `3 ≤ n` together with full verification of all
seven image arrows in Example 3 (`n = 4, k = 2`).

## Main declarations

* `bwRecDomain`: the disjoint-union domain indexing weak-excedance positions of `bwFinset m k`
  together with deficiency positions plus the extra `B⁻¹ (m - 1)` slot of `bwFinset m (k - 1)`.
* `bwRecEquiv`: the explicit 8-case Table 2 bijection (Cases `c.1`–`c.6` and `d.1`–`d.2`) between
  `bwRecDomain m k` and `{ π : Perm (Fin (m + 1)) // π ∈ bwFinset (m + 1) k }` for `2 ≤ m`.
* `card_bwFinset_rec_bijective`: direct bijective proof of the Eulerian recurrence
  `k * |BW_{n-1,k}| + (n + 1 - k) * |BW_{n-1,k-1}| = |BW_{n,k}|` for `3 ≤ n`.
* `example3_table2_fin4`: verification of all seven Table 2 image arrows for `n = 4, k = 2`.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Theorem 3.4, Eq. (12), and Table 2 (`main.tex:315-461`): `bwRecDomain`, `bwRecEquiv`,
    `card_bwFinset_rec_bijective` (with the sharp hypothesis `3 ≤ n`, i.e. `2 ≤ m`).
  - Example 3 (`main.tex:464-465`): `example3_table2_fin4`.

## Formalization notes

- Theorem 3.4 (`main.tex:315-320`) omits `n ≥ 3` (verified sharp by
  `recursive_aw_bw_counterexample_n2` in `BoundarySets.lean`).
- In the prose classification preceding Table 2 (`main.tex:398, 407-413`), `main.tex:413` writes
  $AW_{n,k}$ in place of $BW_{n,k}$, Case `c` writes $1 < i \le n - 1$ while Table 2 row `c.5` uses
  $1 \le i < n - 1$, and Case `d` omits $\pi_n$ and writes $\pi_{n-2}$ vs $\pi_{n-1}$ in place of
  $\pi_{n-1}$ vs $\pi_n$ (with $\pi_{n-1} < n - 1$ in `d.2`); see `Papers/arxiv_1406_7317/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm

/-! ### Domain and index helpers -/

/-- Domain of the combinatorial recurrence bijection `bwRecEquiv`: pairs `(B, i)` with
`B ∈ bwFinset m k` and `i ≤ B i`, disjoint-unioned with pairs `(B, o)` where
`B ∈ bwFinset m (k - 1)` and `o` is either `none` (the `B⁻¹ (m - 1)` slot) or
`some i` with `B i < i`. -/
abbrev bwRecDomain (m k : ℕ) : Type :=
  (Σ B : { B : Perm (Fin m) // B ∈ bwFinset m k }, { i : Fin m // i ≤ B.1 i }) ⊕
    (Σ B : { B : Perm (Fin m) // B ∈ bwFinset m (k - 1) }, Option { i : Fin m // B.1 i < i })

private abbrev zIdx {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨0, by omega⟩
private abbrev lIdx {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨m - 1, by omega⟩

private lemma perm_apply_inv {α : Type*} (p : Perm α) (a : α) : p (p⁻¹ a) = a :=
  Equiv.apply_symm_apply p a

private lemma zIdx_ne_lIdx {m : ℕ} (hm : 2 ≤ m) : zIdx hm ≠ lIdx hm := fun h ↦ by
  have hv := congrArg Fin.val h; change 0 = m - 1 at hv; omega

private lemma zIdx_le {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : zIdx hm ≤ x :=
  Fin.le_def.mpr (Nat.zero_le _)

private lemma le_lIdx {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : x ≤ lIdx hm :=
  Fin.le_def.mpr (by have := x.isLt; change x.val ≤ m - 1; omega)

private lemma lt_lIdx_of_ne {m : ℕ} (hm : 2 ≤ m) {x : Fin m} (hx : x ≠ lIdx hm) : x < lIdx hm :=
  lt_of_le_of_ne (le_lIdx hm x) hx

private lemma pred_lt_of_ne {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 1)}
    (h1 : x ≠ (lIdx hm).castSucc) (h2 : x ≠ Fin.last m) : x < (lIdx hm).castSucc := by
  apply Fin.lt_def.mpr
  have hx := x.isLt
  have h1v : x.val ≠ m - 1 := fun hv ↦ h1 (Fin.ext hv)
  have h2v : x.val ≠ m := fun hv ↦ h2 (Fin.ext hv)
  change x.val < m - 1; omega

private lemma mem_bwFinset_iff_idx {m k : ℕ} (hm : 2 ≤ m) {B : Perm (Fin m)} :
    B ∈ bwFinset m k ↔ B.weakExcedanceCount = k ∧ B (lIdx hm) < B (zIdx hm) := by
  rw [mem_bwFinset_iff_lt hm, mem_weakExcFinset_iff]

private lemma mem_bwFinset_succ_iff_idx {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))} :
    π ∈ bwFinset (m + 1) k ↔
      π.weakExcedanceCount = k ∧ π (Fin.last m) < π (zIdx hm).castSucc := by
  rw [mem_bwFinset_iff_lt (by omega : 2 ≤ m + 1), mem_weakExcFinset_iff]
  have hlast : (⟨m + 1 - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (m + 1)) =
      Fin.last m := Fin.ext (by simp)
  have hzero : (⟨0, by omega⟩ : Fin (m + 1)) = (zIdx hm).castSucc := Fin.ext rfl
  rw [hlast, hzero]

private lemma bw_last_lt {m k : ℕ} (hm : 2 ≤ m) {B : Perm (Fin m)} (hB : B ∈ bwFinset m k) :
    B (lIdx hm) < lIdx hm :=
  lt_of_lt_of_le ((mem_bwFinset_iff_idx hm).mp hB).2 (le_lIdx hm _)

private lemma bw_succ_sub_one {m k : ℕ} (hm : 2 ≤ m) {B : Perm (Fin m)}
    (hB : B ∈ bwFinset m (k - 1)) : k - 1 + 1 = k := by
  have h1 := (one_le_weakExcedanceCount_and_le (by omega : 1 ≤ m) B).1
  rw [((mem_bwFinset_iff_idx hm).mp hB).1] at h1; omega

private lemma bw_inv_last_ne_last {m k : ℕ} (hm : 2 ≤ m) {B : Perm (Fin m)}
    (hB : B ∈ bwFinset m k) : B⁻¹ (lIdx hm) ≠ lIdx hm := fun he ↦
  (bw_last_lt hm hB).ne (by simpa [he] using perm_apply_inv B (lIdx hm))

/-! ### Swap and unswap primitives -/

private def swapLast {m : ℕ} (B : Perm (Fin m)) (u : Fin m) : Perm (Fin (m + 1)) :=
  extLast B * Equiv.swap u.castSucc (Fin.last m)

private def swapLastPred {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) (u : Fin m) :
    Perm (Fin (m + 1)) :=
  extLast B * Equiv.swap u.castSucc (Fin.last m) * Equiv.swap (lIdx hm).castSucc (Fin.last m)

private lemma swapLast_apply_self {m : ℕ} (B : Perm (Fin m)) (u : Fin m) :
    swapLast B u u.castSucc = Fin.last m := by
  simp only [swapLast, Equiv.Perm.mul_apply, Equiv.swap_apply_left, extLast_last]

private lemma swapLast_apply_last {m : ℕ} (B : Perm (Fin m)) (u : Fin m) :
    swapLast B u (Fin.last m) = (B u).castSucc := by
  simp only [swapLast, Equiv.Perm.mul_apply, Equiv.swap_apply_right, extLast_castSucc]

private lemma swapLast_apply_of_ne {m : ℕ} (B : Perm (Fin m)) {u x : Fin m} (hx : x ≠ u) :
    swapLast B u x.castSucc = (B x).castSucc := by
  simp only [swapLast, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (Fin.castSucc_injective m h))
      (Fin.castSucc_lt_last x).ne, extLast_castSucc]

private lemma weakExcedanceCount_swapLast {m : ℕ} (B : Perm (Fin m)) (u : Fin m) :
    (swapLast B u).weakExcedanceCount + (if u ≤ B u then 1 else 0) = B.weakExcedanceCount + 1 :=
  weakExcedanceCount_extLast_swap_last B u

private lemma swapLastPred_apply_self {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) {u : Fin m}
    (hu : u ≠ lIdx hm) : swapLastPred hm B u u.castSucc = Fin.last m := by
  simp only [swapLastPred, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu (Fin.castSucc_injective m h))
      (Fin.castSucc_lt_last u).ne, Equiv.swap_apply_left, extLast_last]

private lemma swapLastPred_apply_pred {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) (u : Fin m) :
    swapLastPred hm B u (lIdx hm).castSucc = (B u).castSucc := by
  simp only [swapLastPred, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    extLast_castSucc]

private lemma swapLastPred_apply_last {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) {u : Fin m}
    (hu : u ≠ lIdx hm) : swapLastPred hm B u (Fin.last m) = (B (lIdx hm)).castSucc := by
  simp only [swapLastPred, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu (Fin.castSucc_injective m h).symm)
      (Fin.castSucc_lt_last (lIdx hm)).ne, extLast_castSucc]

private lemma swapLastPred_apply_of_ne {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) {u x : Fin m}
    (h1 : x ≠ u) (h2 : x ≠ lIdx hm) : swapLastPred hm B u x.castSucc = (B x).castSucc := by
  have hb : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
  simp only [swapLastPred, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (Fin.castSucc_injective m h)) hb,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Fin.castSucc_injective m h)) hb, extLast_castSucc]

private lemma weakExcedanceCount_swapLastPred {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) (u : Fin m)
    (hu : u ≠ lIdx hm) (hBl : B (lIdx hm) < lIdx hm) :
    (swapLastPred hm B u).weakExcedanceCount + (if u ≤ B u then 1 else 0) =
      B.weakExcedanceCount + 1 + (if B u = lIdx hm then 1 else 0) := by
  have hw := weakExcedanceCount_extLast_swap_last_pred hm B u (fun hv ↦ hu (Fin.ext hv)) hBl
  have heq : (B u).val = m - 1 ↔ B u = lIdx hm := ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
  simp only [heq] at hw; exact hw

private def unswapLast {m : ℕ} (π : Perm (Fin (m + 1))) (u : Fin m)
    (hu : π u.castSucc = Fin.last m) : Perm (Fin m) :=
  restrictOfFixLast (π * Equiv.swap u.castSucc (Fin.last m)) (by
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hu])

private lemma swapLast_unswapLast {m : ℕ} (π : Perm (Fin (m + 1))) (u : Fin m)
    (hu : π u.castSucc = Fin.last m) : swapLast (unswapLast π u hu) u = π := by
  rw [swapLast, unswapLast, extLast_restrictOfFixLast, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma unswapLast_swapLast_eq {m : ℕ} (B : Perm (Fin m)) {u v : Fin m} (hvu : v = u)
    (h : swapLast B u v.castSucc = Fin.last m) : unswapLast (swapLast B u) v h = B := by
  subst hvu; ext x
  have hc : (unswapLast (swapLast B v) v h x).castSucc = (B x).castSucc := by
    calc (unswapLast (swapLast B v) v h x).castSucc
        = (swapLast B v * Equiv.swap v.castSucc (Fin.last m)) x.castSucc :=
          restrictOfFixLast_castSucc _ _ x
      _ = extLast B x.castSucc := by simp only [swapLast, mul_assoc, Equiv.swap_mul_self, mul_one]
      _ = (B x).castSucc := extLast_castSucc B x
  exact congrArg Fin.val (Fin.castSucc_injective m hc)

private lemma unswapLast_apply_self {m : ℕ} (π : Perm (Fin (m + 1))) (u : Fin m)
    (hu : π u.castSucc = Fin.last m) : (unswapLast π u hu u).castSucc = π (Fin.last m) := by
  rw [unswapLast, restrictOfFixLast_castSucc, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private lemma unswapLast_apply_of_ne {m : ℕ} (π : Perm (Fin (m + 1))) {u x : Fin m}
    (hu : π u.castSucc = Fin.last m) (hx : x ≠ u) :
    (unswapLast π u hu x).castSucc = π x.castSucc := by
  rw [unswapLast, restrictOfFixLast_castSucc, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (Fin.castSucc_injective m h))
      (Fin.castSucc_lt_last x).ne]

private def unswapLastPred {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (u : Fin m)
    (hul : u ≠ lIdx hm) (hu : π u.castSucc = Fin.last m) : Perm (Fin m) :=
  restrictOfFixLast
    (π * Equiv.swap (lIdx hm).castSucc (Fin.last m) * Equiv.swap u.castSucc (Fin.last m)) (by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hul (Fin.castSucc_injective m h))
          (Fin.castSucc_lt_last u).ne, hu])

private lemma swapLastPred_unswapLastPred {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1)))
    (u : Fin m) (hul : u ≠ lIdx hm) (hu : π u.castSucc = Fin.last m) :
    swapLastPred hm (unswapLastPred hm π u hul hu) u = π := by
  rw [swapLastPred, unswapLastPred, extLast_restrictOfFixLast]
  simp only [mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma unswapLastPred_swapLastPred_eq {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) {u v : Fin m}
    (hvu : v = u) (hvl : v ≠ lIdx hm) (h : swapLastPred hm B u v.castSucc = Fin.last m) :
    unswapLastPred hm (swapLastPred hm B u) v hvl h = B := by
  subst hvu; ext x
  have hc : (unswapLastPred hm (swapLastPred hm B v) v hvl h x).castSucc = (B x).castSucc := by
    calc (unswapLastPred hm (swapLastPred hm B v) v hvl h x).castSucc
        = (swapLastPred hm B v * Equiv.swap (lIdx hm).castSucc (Fin.last m) *
            Equiv.swap v.castSucc (Fin.last m)) x.castSucc :=
          restrictOfFixLast_castSucc _ _ x
      _ = extLast B x.castSucc := by
          simp only [swapLastPred, mul_assoc, Equiv.swap_mul_self, mul_one]
      _ = (B x).castSucc := extLast_castSucc B x
  exact congrArg Fin.val (Fin.castSucc_injective m hc)

private lemma unswapLastPred_apply_self {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (u : Fin m)
    (hul : u ≠ lIdx hm) (hu : π u.castSucc = Fin.last m) :
    (unswapLastPred hm π u hul hu u).castSucc = π (lIdx hm).castSucc := by
  rw [unswapLastPred, restrictOfFixLast_castSucc]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma unswapLastPred_apply_pred {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1))) (u : Fin m)
    (hul : u ≠ lIdx hm) (hu : π u.castSucc = Fin.last m) :
    (unswapLastPred hm π u hul hu (lIdx hm)).castSucc = π (Fin.last m) := by
  rw [unswapLastPred, restrictOfFixLast_castSucc]
  simp only [Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hul (Fin.castSucc_injective m h).symm)
      (Fin.castSucc_lt_last (lIdx hm)).ne, Equiv.swap_apply_left]

private lemma unswapLastPred_apply_of_ne {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1)))
    {u x : Fin m} (hul : u ≠ lIdx hm) (hu : π u.castSucc = Fin.last m)
    (h1 : x ≠ u) (h2 : x ≠ lIdx hm) :
    (unswapLastPred hm π u hul hu x).castSucc = π x.castSucc := by
  have hb : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
  rw [unswapLastPred, restrictOfFixLast_castSucc]
  simp only [Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Fin.castSucc_injective m h)) hb,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (Fin.castSucc_injective m h)) hb]

private def preimageLast {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1)))
    (hπ : π ∈ bwFinset (m + 1) k) : Fin m :=
  ⟨(π⁻¹ (Fin.last m)).val, by
    have hlt := ((mem_bwFinset_succ_iff_idx hm).mp hπ).2
    have hne : π (Fin.last m) ≠ Fin.last m := (lt_of_lt_of_le hlt (Fin.le_last _)).ne
    have hinv : π⁻¹ (Fin.last m) ≠ Fin.last m := fun he ↦
      hne (by simpa [he] using perm_apply_inv π (Fin.last m))
    have hv : (π⁻¹ (Fin.last m)).val ≠ m := fun h ↦ hinv (Fin.ext h)
    have hlt' := (π⁻¹ (Fin.last m)).isLt; omega⟩

private lemma apply_preimageLast {m k : ℕ} (hm : 2 ≤ m) (π : Perm (Fin (m + 1)))
    (hπ : π ∈ bwFinset (m + 1) k) : π (preimageLast hm π hπ).castSucc = Fin.last m := by
  have hc : (preimageLast hm π hπ).castSucc = π⁻¹ (Fin.last m) := Fin.ext rfl
  rw [hc, perm_apply_inv]

private lemma preimageLast_ne_of_ne {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) {u : Fin m} (hu : π u.castSucc ≠ Fin.last m) :
    preimageLast hm π hπ ≠ u := fun he ↦ hu (he ▸ apply_preimageLast hm π hπ)

private lemma preimageLast_eq_of_apply {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) {u : Fin m} (hu : π u.castSucc = Fin.last m) :
    preimageLast hm π hπ = u :=
  Fin.castSucc_injective m ((Fin.ext rfl : (preimageLast hm π hπ).castSucc = _).trans
    ((Equiv.symm_apply_eq π).mpr hu.symm))

/-! ### Forward map of Table 2 -/

private def bwRecToFunPerm {m k : ℕ} (hm : 2 ≤ m) : bwRecDomain m k → Perm (Fin (m + 1))
  | Sum.inl ⟨⟨B, _⟩, ⟨i, _⟩⟩ =>
    if i = zIdx hm then swapLast B (zIdx hm)
    else if B i < B (zIdx hm) then swapLast B i
    else if B i = lIdx hm then swapLastPred hm B (zIdx hm)
    else swapLastPred hm B i
  | Sum.inr ⟨⟨B, _⟩, none⟩ => swapLastPred hm B (B⁻¹ (lIdx hm))
  | Sum.inr ⟨⟨B, _⟩, some ⟨i, _⟩⟩ =>
    if i = lIdx hm then swapLast B (lIdx hm)
    else if B i < B (zIdx hm) then swapLast B i
    else swapLastPred hm B i

private lemma bwRecToFunPerm_mem {m k : ℕ} (hm : 2 ≤ m) (x : bwRecDomain m k) :
    bwRecToFunPerm hm x ∈ bwFinset (m + 1) k := by
  rw [mem_bwFinset_succ_iff_idx hm]
  rcases x with ⟨⟨B, hB⟩, ⟨i, hi⟩⟩ | ⟨⟨B, hB⟩, o⟩
  · have ⟨hBw, hBinv⟩ := (mem_bwFinset_iff_idx hm).mp hB
    have hBl : B (lIdx hm) < lIdx hm := bw_last_lt hm hB
    have hil : i ≠ lIdx hm := fun he ↦ (not_le_of_gt hBl) (he ▸ hi)
    dsimp only [bwRecToFunPerm]
    by_cases hiz : i = zIdx hm
    · simp only [hiz, ↓reduceIte]
      have hw := weakExcedanceCount_swapLast B (zIdx hm)
      have hzle : zIdx hm ≤ B (zIdx hm) := zIdx_le hm _
      simp only [hzle, ↓reduceIte, hBw] at hw
      rw [swapLast_apply_last, swapLast_apply_self]
      exact ⟨by omega, Fin.castSucc_lt_last _⟩
    · simp only [hiz, ↓reduceIte]
      by_cases hlt : B i < B (zIdx hm)
      · simp only [hlt, ↓reduceIte]
        have hw := weakExcedanceCount_swapLast B i
        simp only [hi, ↓reduceIte, hBw] at hw
        rw [swapLast_apply_last, swapLast_apply_of_ne B (Ne.symm hiz), Fin.castSucc_lt_castSucc_iff]
        exact ⟨by omega, hlt⟩
      · simp only [hlt, ↓reduceIte]
        have hgt : B (zIdx hm) < B i :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hiz (B.injective h.symm))
        by_cases hbil : B i = lIdx hm
        · simp only [hbil, ↓reduceIte]
          have hBz_ne : B (zIdx hm) ≠ lIdx hm := (hbil ▸ hgt).ne
          have hw := weakExcedanceCount_swapLastPred hm B (zIdx hm) (zIdx_ne_lIdx hm) hBl
          have hzle : zIdx hm ≤ B (zIdx hm) := zIdx_le hm _
          simp only [hzle, hBz_ne, ↓reduceIte, hBw] at hw
          rw [swapLastPred_apply_last hm B (zIdx_ne_lIdx hm),
            swapLastPred_apply_self hm B (zIdx_ne_lIdx hm)]
          exact ⟨by omega, Fin.castSucc_lt_last _⟩
        · simp only [hbil, ↓reduceIte]
          have hw := weakExcedanceCount_swapLastPred hm B i hil hBl
          simp only [hi, hbil, ↓reduceIte, hBw] at hw
          rw [swapLastPred_apply_last hm B hil,
            swapLastPred_apply_of_ne hm B (Ne.symm hiz) (zIdx_ne_lIdx hm),
            Fin.castSucc_lt_castSucc_iff]
          exact ⟨by omega, hBinv⟩
  · have ⟨hBw, hBinv⟩ := (mem_bwFinset_iff_idx hm).mp hB
    have hBl : B (lIdx hm) < lIdx hm := bw_last_lt hm hB
    have hk : k - 1 + 1 = k := bw_succ_sub_one hm hB
    cases o with
    | none =>
      dsimp only [bwRecToFunPerm]
      let j := B⁻¹ (lIdx hm)
      have hjl : j ≠ lIdx hm := bw_inv_last_ne_last hm hB
      have hBj : B j = lIdx hm := perm_apply_inv B (lIdx hm)
      have hjle : j ≤ B j := hBj ▸ le_lIdx hm j
      have hw := weakExcedanceCount_swapLastPred hm B j hjl hBl
      have h1 : (if j ≤ B j then 1 else 0) = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hjle h)
      have h2 : (if B j = lIdx hm then 1 else 0) = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hBj h)
      rw [h1, h2, hBw] at hw
      have hw' : (swapLastPred hm B j).weakExcedanceCount = k := by omega
      refine ⟨hw', ?_⟩
      rw [swapLastPred_apply_last hm B hjl]
      by_cases hjz : j = zIdx hm
      · rw [← hjz, swapLastPred_apply_self hm B hjl]; exact Fin.castSucc_lt_last _
      · rw [swapLastPred_apply_of_ne hm B (Ne.symm hjz) (zIdx_ne_lIdx hm),
          Fin.castSucc_lt_castSucc_iff]
        exact hBinv
    | some p =>
      rcases p with ⟨i, hi⟩
      have hiz : i ≠ zIdx hm := fun he ↦ (not_le_of_gt hi) (he ▸ zIdx_le hm _)
      have hnotle : ¬ i ≤ B i := not_le_of_gt hi
      dsimp only [bwRecToFunPerm]
      by_cases hil : i = lIdx hm
      · simp only [hil, ↓reduceIte]
        have hw := weakExcedanceCount_swapLast B (lIdx hm)
        have hnotl : ¬ lIdx hm ≤ B (lIdx hm) := not_le_of_gt hBl
        simp only [hnotl, ↓reduceIte, hBw] at hw
        rw [swapLast_apply_last, swapLast_apply_of_ne B (zIdx_ne_lIdx hm),
          Fin.castSucc_lt_castSucc_iff]
        exact ⟨by omega, hBinv⟩
      · simp only [hil, ↓reduceIte]
        by_cases hlt : B i < B (zIdx hm)
        · simp only [hlt, ↓reduceIte]
          have hw := weakExcedanceCount_swapLast B i
          simp only [hnotle, ↓reduceIte, hBw] at hw
          rw [swapLast_apply_last, swapLast_apply_of_ne B (Ne.symm hiz),
            Fin.castSucc_lt_castSucc_iff]
          exact ⟨by omega, hlt⟩
        · simp only [hlt, ↓reduceIte]
          have hbi_ne : B i ≠ lIdx hm := (lt_trans hi (lt_lIdx_of_ne hm hil)).ne
          have hw := weakExcedanceCount_swapLastPred hm B i hil hBl
          simp only [hnotle, hbi_ne, ↓reduceIte, hBw] at hw
          rw [swapLastPred_apply_last hm B hil,
            swapLastPred_apply_of_ne hm B (Ne.symm hiz) (zIdx_ne_lIdx hm),
            Fin.castSucc_lt_castSucc_iff]
          exact ⟨by omega, hBinv⟩

/-! ### Inverse map of Table 2 -/

private lemma inv_c5_mem {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) (hpp : π (lIdx hm).castSucc = (lIdx hm).castSucc)
    (hil : preimageLast hm π hπ ≠ lIdx hm) :
    unswapLastPred hm π (preimageLast hm π hπ) hil (apply_preimageLast hm π hπ) ∈
      bwFinset m (k - 1) := by
  set i := preimageLast hm π hπ
  set B := unswapLastPred hm π i hil (apply_preimageLast hm π hπ)
  have ⟨hπw, hπinv⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  have hBi : B i = lIdx hm := Fin.castSucc_injective m (by rw [unswapLastPred_apply_self, hpp])
  have hBl_cast : (B (lIdx hm)).castSucc = π (Fin.last m) := unswapLastPred_apply_pred hm π i hil _
  have hBl_lt : B (lIdx hm) < lIdx hm := by
    rw [← Fin.castSucc_lt_castSucc_iff, hBl_cast]
    exact pred_lt_of_ne hm (fun he ↦ (Fin.castSucc_lt_last _).ne' (π.injective (he.trans hpp.symm)))
      (lt_of_lt_of_le hπinv (Fin.le_last _)).ne
  have hBinv : B (lIdx hm) < B (zIdx hm) := by
    by_cases hiz : i = zIdx hm
    · rw [← hiz, hBi]; exact hBl_lt
    · rw [← Fin.castSucc_lt_castSucc_iff, hBl_cast,
        unswapLastPred_apply_of_ne hm π hil _ (Ne.symm hiz) (zIdx_ne_lIdx hm)]
      exact hπinv
  have hw := weakExcedanceCount_swapLastPred hm B i hil hBl_lt
  have hile : i ≤ B i := hBi ▸ le_lIdx hm i
  have hk1 : 1 ≤ k := by
    have h1 := (one_le_weakExcedanceCount_and_le (by omega : 1 ≤ m + 1) π).1
    omega
  have h1 : (if i ≤ B i then 1 else 0) = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hile h)
  have h2 : (if B i = lIdx hm then 1 else 0) = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hBi h)
  rw [swapLastPred_unswapLastPred, hπw, h1, h2] at hw
  have hBw : B.weakExcedanceCount = k - 1 := by omega
  exact (mem_bwFinset_iff_idx hm).mpr ⟨hBw, hBinv⟩

private lemma inv_c6_mem {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) (hpl : π (lIdx hm).castSucc = Fin.last m) :
    unswapLast π (lIdx hm) hpl ∈ bwFinset m (k - 1) ∧
      unswapLast π (lIdx hm) hpl (lIdx hm) < lIdx hm := by
  set B := unswapLast π (lIdx hm) hpl
  have ⟨hπw, hπinv⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  have hBinv : B (lIdx hm) < B (zIdx hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff, unswapLast_apply_self,
      unswapLast_apply_of_ne π hpl (zIdx_ne_lIdx hm)]
    exact hπinv
  have hBl_lt : B (lIdx hm) < lIdx hm := lt_of_lt_of_le hBinv (le_lIdx hm _)
  have hw := weakExcedanceCount_swapLast B (lIdx hm)
  have hnotl : ¬ lIdx hm ≤ B (lIdx hm) := not_le_of_gt hBl_lt
  rw [swapLast_unswapLast, hπw] at hw; simp only [hnotl, ↓reduceIte] at hw
  exact ⟨(mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩, hBl_lt⟩

private lemma inv_d1_mem {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) (hzl : π (zIdx hm).castSucc = Fin.last m)
    (hlt : π (lIdx hm).castSucc < π (Fin.last m)) :
    unswapLast π (zIdx hm) hzl ∈ bwFinset m k := by
  set B := unswapLast π (zIdx hm) hzl
  have ⟨hπw, _⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  have hBinv : B (lIdx hm) < B (zIdx hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff, unswapLast_apply_self,
      unswapLast_apply_of_ne π hzl (zIdx_ne_lIdx hm).symm]
    exact hlt
  have hw := weakExcedanceCount_swapLast B (zIdx hm)
  have hzle : zIdx hm ≤ B (zIdx hm) := zIdx_le hm _
  rw [swapLast_unswapLast, hπw] at hw; simp only [hzle, ↓reduceIte] at hw
  exact (mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩

private lemma inv_d2_mem {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) (hpp : π (lIdx hm).castSucc ≠ (lIdx hm).castSucc)
    (hzl : π (zIdx hm).castSucc = Fin.last m) (hnlt : ¬ π (lIdx hm).castSucc < π (Fin.last m)) :
    unswapLastPred hm π (zIdx hm) (zIdx_ne_lIdx hm) hzl ∈ bwFinset m k := by
  set B := unswapLastPred hm π (zIdx hm) (zIdx_ne_lIdx hm) hzl
  have ⟨hπw, _⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  have hgt : π (Fin.last m) < π (lIdx hm).castSucc :=
    lt_of_le_of_ne (not_lt.mp hnlt) (fun he ↦ (Fin.castSucc_lt_last _).ne' (π.injective he))
  have hBinv : B (lIdx hm) < B (zIdx hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff, unswapLastPred_apply_pred, unswapLastPred_apply_self]
    exact hgt
  have hBz_ne : B (zIdx hm) ≠ lIdx hm := fun he ↦
    hpp (by rw [← unswapLastPred_apply_self hm π _ (zIdx_ne_lIdx hm) hzl]; exact congrArg _ he)
  have hw := weakExcedanceCount_swapLastPred hm B (zIdx hm) (zIdx_ne_lIdx hm)
    (lt_of_lt_of_le hBinv (le_lIdx hm _))
  have hzle : zIdx hm ≤ B (zIdx hm) := zIdx_le hm _
  rw [swapLastPred_unswapLastPred, hπw] at hw; simp only [hzle, hBz_ne, ↓reduceIte] at hw
  exact (mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩

private lemma inv_c12_mem {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) (hpl : π (lIdx hm).castSucc ≠ Fin.last m)
    (hzl : π (zIdx hm).castSucc ≠ Fin.last m) (hlt : π (lIdx hm).castSucc < π (zIdx hm).castSucc) :
    let i := preimageLast hm π hπ
    let B := unswapLast π i (apply_preimageLast hm π hπ)
    (i.castSucc ≤ π (Fin.last m) → B ∈ bwFinset m k ∧ i ≤ B i) ∧
      (¬ i.castSucc ≤ π (Fin.last m) → B ∈ bwFinset m (k - 1) ∧ B i < i) := by
  intro i B
  have ⟨hπw, _⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  have hBinv : B (lIdx hm) < B (zIdx hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff,
      unswapLast_apply_of_ne π _ (preimageLast_ne_of_ne hm hπ hpl).symm,
      unswapLast_apply_of_ne π _ (preimageLast_ne_of_ne hm hπ hzl).symm]
    exact hlt
  have hBi : (B i).castSucc = π (Fin.last m) := unswapLast_apply_self π i _
  have hw := weakExcedanceCount_swapLast B i
  rw [swapLast_unswapLast, hπw] at hw
  refine ⟨fun hle ↦ ?_, fun hnle ↦ ?_⟩
  · have hile : i ≤ B i := by rwa [← Fin.castSucc_le_castSucc_iff, hBi]
    simp only [hile, ↓reduceIte] at hw
    exact ⟨(mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩, hile⟩
  · have hnot : ¬ i ≤ B i := fun h ↦ hnle (by rwa [← hBi, Fin.castSucc_le_castSucc_iff])
    simp only [hnot, ↓reduceIte] at hw
    exact ⟨(mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩, not_le.mp hnot⟩

private lemma inv_c34_mem {m k : ℕ} (hm : 2 ≤ m) {π : Perm (Fin (m + 1))}
    (hπ : π ∈ bwFinset (m + 1) k) (hpp : π (lIdx hm).castSucc ≠ (lIdx hm).castSucc)
    (hzl : π (zIdx hm).castSucc ≠ Fin.last m) (hil : preimageLast hm π hπ ≠ lIdx hm) :
    let i := preimageLast hm π hπ
    let B := unswapLastPred hm π i hil (apply_preimageLast hm π hπ)
    (i.castSucc ≤ π (lIdx hm).castSucc → B ∈ bwFinset m k ∧ i ≤ B i) ∧
      (¬ i.castSucc ≤ π (lIdx hm).castSucc → B ∈ bwFinset m (k - 1) ∧ B i < i) := by
  intro i B
  have ⟨hπw, hπinv⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  have hBinv : B (lIdx hm) < B (zIdx hm) := by
    rw [← Fin.castSucc_lt_castSucc_iff, unswapLastPred_apply_pred,
      unswapLastPred_apply_of_ne hm π hil _ (preimageLast_ne_of_ne hm hπ hzl).symm
        (zIdx_ne_lIdx hm)]
    exact hπinv
  have hBi : (B i).castSucc = π (lIdx hm).castSucc := unswapLastPred_apply_self hm π i hil _
  have hBi_ne : B i ≠ lIdx hm := fun he ↦ hpp (by rw [← hBi, he])
  have hw := weakExcedanceCount_swapLastPred hm B i hil (lt_of_lt_of_le hBinv (le_lIdx hm _))
  rw [swapLastPred_unswapLastPred, hπw] at hw; simp only [hBi_ne, ↓reduceIte] at hw
  refine ⟨fun hle ↦ ?_, fun hnle ↦ ?_⟩
  · have hile : i ≤ B i := by rwa [← Fin.castSucc_le_castSucc_iff, hBi]
    simp only [hile, ↓reduceIte] at hw
    exact ⟨(mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩, hile⟩
  · have hnot : ¬ i ≤ B i := fun h ↦ hnle (by rwa [← hBi, Fin.castSucc_le_castSucc_iff])
    simp only [hnot, ↓reduceIte] at hw
    exact ⟨(mem_bwFinset_iff_idx hm).mpr ⟨by omega, hBinv⟩, not_le.mp hnot⟩

private def bwRecInvFun {m k : ℕ} (hm : 2 ≤ m)
    (πs : { π : Perm (Fin (m + 1)) // π ∈ bwFinset (m + 1) k }) : bwRecDomain m k :=
  let π := πs.1
  let hπ := πs.2
  let i := preimageLast hm π hπ
  if hpp : π (lIdx hm).castSucc = (lIdx hm).castSucc then
    have hil : i ≠ lIdx hm := preimageLast_ne_of_ne hm hπ (hpp.symm ▸ (Fin.castSucc_lt_last _).ne)
    Sum.inr ⟨⟨unswapLastPred hm π i hil (apply_preimageLast hm π hπ),
      inv_c5_mem hm hπ hpp hil⟩, none⟩
  else if hpl : π (lIdx hm).castSucc = Fin.last m then
    let h := inv_c6_mem hm hπ hpl
    Sum.inr ⟨⟨unswapLast π (lIdx hm) hpl, h.1⟩, some ⟨lIdx hm, h.2⟩⟩
  else if hzl : π (zIdx hm).castSucc = Fin.last m then
    if hlt : π (lIdx hm).castSucc < π (Fin.last m) then
      Sum.inl ⟨⟨unswapLast π (zIdx hm) hzl, inv_d1_mem hm hπ hzl hlt⟩, ⟨zIdx hm, zIdx_le hm _⟩⟩
    else
      let B := unswapLastPred hm π (zIdx hm) (zIdx_ne_lIdx hm) hzl
      Sum.inl ⟨⟨B, inv_d2_mem hm hπ hpp hzl hlt⟩,
        ⟨B⁻¹ (lIdx hm), by rw [perm_apply_inv]; exact le_lIdx hm _⟩⟩
  else if hlt : π (lIdx hm).castSucc < π (zIdx hm).castSucc then
    let h := inv_c12_mem hm hπ hpl hzl hlt
    if hle : i.castSucc ≤ π (Fin.last m) then
      Sum.inl ⟨⟨unswapLast π i (apply_preimageLast hm π hπ), (h.1 hle).1⟩, ⟨i, (h.1 hle).2⟩⟩
    else
      Sum.inr ⟨⟨unswapLast π i (apply_preimageLast hm π hπ), (h.2 hle).1⟩, some ⟨i, (h.2 hle).2⟩⟩
  else
    have hil : i ≠ lIdx hm := preimageLast_ne_of_ne hm hπ hpl
    let h := inv_c34_mem hm hπ hpp hzl hil
    if hle : i.castSucc ≤ π (lIdx hm).castSucc then
      Sum.inl ⟨⟨unswapLastPred hm π i hil (apply_preimageLast hm π hπ), (h.1 hle).1⟩,
        ⟨i, (h.1 hle).2⟩⟩
    else
      Sum.inr ⟨⟨unswapLastPred hm π i hil (apply_preimageLast hm π hπ), (h.2 hle).1⟩,
        some ⟨i, (h.2 hle).2⟩⟩

/-! ### Left and right inverse proofs -/

private lemma bwRecDomain_inl_eq {m k : ℕ} {B₁ B₂ : Perm (Fin m)}
    {hB₁ : B₁ ∈ bwFinset m k} {hB₂ : B₂ ∈ bwFinset m k}
    {i₁ i₂ : Fin m} {hi₁ : i₁ ≤ B₁ i₁} {hi₂ : i₂ ≤ B₂ i₂} (hB : B₁ = B₂) (hi : i₁ = i₂) :
    (Sum.inl ⟨⟨B₁, hB₁⟩, ⟨i₁, hi₁⟩⟩ : bwRecDomain m k) = Sum.inl ⟨⟨B₂, hB₂⟩, ⟨i₂, hi₂⟩⟩ := by
  subst hB; subst hi; rfl

private lemma bwRecDomain_inr_none_eq {m k : ℕ} {B₁ B₂ : Perm (Fin m)}
    {hB₁ : B₁ ∈ bwFinset m (k - 1)} {hB₂ : B₂ ∈ bwFinset m (k - 1)} (hB : B₁ = B₂) :
    (Sum.inr ⟨⟨B₁, hB₁⟩, none⟩ : bwRecDomain m k) = Sum.inr ⟨⟨B₂, hB₂⟩, none⟩ := by
  subst hB; rfl

private lemma bwRecDomain_inr_some_eq {m k : ℕ} {B₁ B₂ : Perm (Fin m)}
    {hB₁ : B₁ ∈ bwFinset m (k - 1)} {hB₂ : B₂ ∈ bwFinset m (k - 1)}
    {i₁ i₂ : Fin m} {hi₁ : B₁ i₁ < i₁} {hi₂ : B₂ i₂ < i₂} (hB : B₁ = B₂) (hi : i₁ = i₂) :
    (Sum.inr ⟨⟨B₁, hB₁⟩, some ⟨i₁, hi₁⟩⟩ : bwRecDomain m k) =
      Sum.inr ⟨⟨B₂, hB₂⟩, some ⟨i₂, hi₂⟩⟩ := by
  subst hB; subst hi; rfl

private lemma bwRecInvFun_congr {m k : ℕ} (hm : 2 ≤ m) {π₁ π₂ : Perm (Fin (m + 1))}
    (h₁ : π₁ ∈ bwFinset (m + 1) k) (h₂ : π₂ ∈ bwFinset (m + 1) k) (he : π₁ = π₂) :
    bwRecInvFun hm ⟨π₁, h₁⟩ = bwRecInvFun hm ⟨π₂, h₂⟩ := by subst he; rfl

private lemma swapLast_mid_conds {m k : ℕ} (hm : 2 ≤ m) {B : Perm (Fin m)}
    (hB : B ∈ bwFinset m k) {i : Fin m} (hiz : i ≠ zIdx hm) (hil : i ≠ lIdx hm) :
    swapLast B i (lIdx hm).castSucc ≠ (lIdx hm).castSucc ∧
      swapLast B i (lIdx hm).castSucc ≠ Fin.last m ∧
      swapLast B i (zIdx hm).castSucc ≠ Fin.last m ∧
      swapLast B i (lIdx hm).castSucc < swapLast B i (zIdx hm).castSucc := by
  rw [swapLast_apply_of_ne B (Ne.symm hil), swapLast_apply_of_ne B (Ne.symm hiz),
    Fin.castSucc_lt_castSucc_iff]
  exact ⟨fun h ↦ (bw_last_lt hm hB).ne (Fin.castSucc_injective m h), (Fin.castSucc_lt_last _).ne,
    (Fin.castSucc_lt_last _).ne, ((mem_bwFinset_iff_idx hm).mp hB).2⟩

private lemma swapLastPred_mid_conds {m : ℕ} (hm : 2 ≤ m) (B : Perm (Fin m)) {i : Fin m}
    (hiz : i ≠ zIdx hm) (hgt : B (zIdx hm) < B i) (hbil : B i ≠ lIdx hm) :
    swapLastPred hm B i (lIdx hm).castSucc ≠ (lIdx hm).castSucc ∧
      swapLastPred hm B i (lIdx hm).castSucc ≠ Fin.last m ∧
      swapLastPred hm B i (zIdx hm).castSucc ≠ Fin.last m ∧
      ¬ swapLastPred hm B i (lIdx hm).castSucc < swapLastPred hm B i (zIdx hm).castSucc := by
  rw [swapLastPred_apply_pred, swapLastPred_apply_of_ne hm B (Ne.symm hiz) (zIdx_ne_lIdx hm),
    Fin.castSucc_lt_castSucc_iff]
  exact ⟨fun h ↦ hbil (Fin.castSucc_injective m h), (Fin.castSucc_lt_last _).ne,
    (Fin.castSucc_lt_last _).ne, not_lt_of_gt hgt⟩

private lemma bwRecEquiv_left_inv {m k : ℕ} (hm : 2 ≤ m) (x : bwRecDomain m k) :
    bwRecInvFun hm ⟨bwRecToFunPerm hm x, bwRecToFunPerm_mem hm x⟩ = x := by
  rcases x with ⟨⟨B, hB⟩, ⟨i, hi⟩⟩ | ⟨⟨B, hB⟩, o⟩
  · have ⟨_, hBinv⟩ := (mem_bwFinset_iff_idx hm).mp hB
    have hBl : B (lIdx hm) < lIdx hm := bw_last_lt hm hB
    have hil : i ≠ lIdx hm := fun he ↦ (not_le_of_gt hBl) (he ▸ hi)
    by_cases hiz : i = zIdx hm
    · -- Case d.1
      subst hiz
      have hperm : bwRecToFunPerm hm (Sum.inl ⟨⟨B, hB⟩, ⟨zIdx hm, hi⟩⟩) = swapLast B (zIdx hm) := by
        simp only [bwRecToFunPerm, ↓reduceIte]
      have hπ : swapLast B (zIdx hm) ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
      rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
      have hpp : swapLast B (zIdx hm) (lIdx hm).castSucc ≠ (lIdx hm).castSucc := by
        rw [swapLast_apply_of_ne B (zIdx_ne_lIdx hm).symm]
        exact fun h ↦ hBl.ne (Fin.castSucc_injective m h)
      have hpl : swapLast B (zIdx hm) (lIdx hm).castSucc ≠ Fin.last m := by
        rw [swapLast_apply_of_ne B (zIdx_ne_lIdx hm).symm]; exact (Fin.castSucc_lt_last _).ne
      have hzl : swapLast B (zIdx hm) (zIdx hm).castSucc = Fin.last m := swapLast_apply_self _ _
      have hlt : swapLast B (zIdx hm) (lIdx hm).castSucc < swapLast B (zIdx hm) (Fin.last m) := by
        rw [swapLast_apply_of_ne B (zIdx_ne_lIdx hm).symm, swapLast_apply_last,
          Fin.castSucc_lt_castSucc_iff]; exact hBinv
      simp only [hpp, hpl, hzl, hlt, ↓reduceDIte]
      exact bwRecDomain_inl_eq (unswapLast_swapLast_eq B rfl hzl) rfl
    · by_cases hlt : B i < B (zIdx hm)
      · -- Case c.1
        have hperm : bwRecToFunPerm hm (Sum.inl ⟨⟨B, hB⟩, ⟨i, hi⟩⟩) = swapLast B i := by
          simp only [bwRecToFunPerm, hiz, hlt, ↓reduceIte]
        have hπ : swapLast B i ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
        rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
        have ⟨hpp, hpl, hzl, hcmp⟩ := swapLast_mid_conds hm hB hiz hil
        have hpre := preimageLast_eq_of_apply hm hπ (swapLast_apply_self B i)
        have hle : (preimageLast hm (swapLast B i) hπ).castSucc ≤ swapLast B i (Fin.last m) := by
          rw [hpre, swapLast_apply_last, Fin.castSucc_le_castSucc_iff]; exact hi
        simp only [hpp, hpl, hzl, hcmp, hle, ↓reduceDIte]
        exact bwRecDomain_inl_eq (unswapLast_swapLast_eq B hpre _) hpre
      · have hgt : B (zIdx hm) < B i :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hiz (B.injective h.symm))
        by_cases hbil : B i = lIdx hm
        · -- Case d.2
          have hperm : bwRecToFunPerm hm (Sum.inl ⟨⟨B, hB⟩, ⟨i, hi⟩⟩) =
              swapLastPred hm B (zIdx hm) := by
            dsimp only [bwRecToFunPerm]
            simp only [hiz, hlt, ↓reduceIte]
            simp only [hbil, ↓reduceIte]
          have hπ : swapLastPred hm B (zIdx hm) ∈ bwFinset (m + 1) k :=
            hperm ▸ bwRecToFunPerm_mem hm _
          rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
          have hpp : swapLastPred hm B (zIdx hm) (lIdx hm).castSucc ≠ (lIdx hm).castSucc := by
            rw [swapLastPred_apply_pred]; exact fun h ↦ (hbil ▸ hgt).ne (Fin.castSucc_injective m h)
          have hpl : swapLastPred hm B (zIdx hm) (lIdx hm).castSucc ≠ Fin.last m := by
            rw [swapLastPred_apply_pred]; exact (Fin.castSucc_lt_last _).ne
          have hzl : swapLastPred hm B (zIdx hm) (zIdx hm).castSucc = Fin.last m :=
            swapLastPred_apply_self hm B (zIdx_ne_lIdx hm)
          have hnlt : ¬ swapLastPred hm B (zIdx hm) (lIdx hm).castSucc <
              swapLastPred hm B (zIdx hm) (Fin.last m) := by
            rw [swapLastPred_apply_pred, swapLastPred_apply_last hm B (zIdx_ne_lIdx hm),
              Fin.castSucc_lt_castSucc_iff]; exact not_lt_of_gt hBinv
          simp only [hpp, hpl, hzl, hnlt, ↓reduceDIte]
          have hBrec := unswapLastPred_swapLastPred_eq hm B rfl (zIdx_ne_lIdx hm) hzl
          refine bwRecDomain_inl_eq hBrec ?_
          rw [hBrec]; exact (Equiv.symm_apply_eq B).mpr hbil.symm
        · -- Case c.3
          have hperm : bwRecToFunPerm hm (Sum.inl ⟨⟨B, hB⟩, ⟨i, hi⟩⟩) = swapLastPred hm B i := by
            dsimp only [bwRecToFunPerm]; simp only [hiz, hlt, hbil, ↓reduceIte]
          have hπ : swapLastPred hm B i ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
          rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
          have ⟨hpp, hpl, hzl, hncmp⟩ := swapLastPred_mid_conds hm B hiz hgt hbil
          have hpre := preimageLast_eq_of_apply hm hπ (swapLastPred_apply_self hm B hil)
          have hle : (preimageLast hm (swapLastPred hm B i) hπ).castSucc ≤
              swapLastPred hm B i (lIdx hm).castSucc := by
            rw [hpre, swapLastPred_apply_pred, Fin.castSucc_le_castSucc_iff]; exact hi
          simp only [hpp, hpl, hzl, hncmp, hle, ↓reduceDIte]
          exact bwRecDomain_inl_eq (unswapLastPred_swapLastPred_eq hm B hpre _ _) hpre
  · cases o with
    | none =>
      -- Case c.5
      let j := B⁻¹ (lIdx hm)
      have hjl : j ≠ lIdx hm := bw_inv_last_ne_last hm hB
      have hperm : bwRecToFunPerm hm (Sum.inr ⟨⟨B, hB⟩, none⟩) = swapLastPred hm B j := rfl
      have hπ : swapLastPred hm B j ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
      rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
      have hpp : swapLastPred hm B j (lIdx hm).castSucc = (lIdx hm).castSucc := by
        rw [swapLastPred_apply_pred, perm_apply_inv]
      have hpre := preimageLast_eq_of_apply hm hπ (swapLastPred_apply_self hm B hjl)
      simp only [hpp, ↓reduceDIte]
      exact bwRecDomain_inr_none_eq (unswapLastPred_swapLastPred_eq hm B hpre _ _)
    | some p =>
      rcases p with ⟨i, hi⟩
      have hiz : i ≠ zIdx hm := fun he ↦ (not_le_of_gt hi) (he ▸ zIdx_le hm _)
      by_cases hil : i = lIdx hm
      · -- Case c.6
        subst hil
        have hperm : bwRecToFunPerm hm (Sum.inr ⟨⟨B, hB⟩, some ⟨lIdx hm, hi⟩⟩) =
            swapLast B (lIdx hm) := by simp only [bwRecToFunPerm, ↓reduceIte]
        have hπ : swapLast B (lIdx hm) ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
        rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
        have hpl : swapLast B (lIdx hm) (lIdx hm).castSucc = Fin.last m := swapLast_apply_self _ _
        have hpp : swapLast B (lIdx hm) (lIdx hm).castSucc ≠ (lIdx hm).castSucc := by
          rw [hpl]; exact (Fin.castSucc_lt_last _).ne'
        simp only [hpp, ↓reduceDIte]; simp only [hpl, ↓reduceDIte]
        exact bwRecDomain_inr_some_eq (unswapLast_swapLast_eq B rfl hpl) rfl
      · by_cases hlt : B i < B (zIdx hm)
        · -- Case c.2
          have hperm : bwRecToFunPerm hm (Sum.inr ⟨⟨B, hB⟩, some ⟨i, hi⟩⟩) = swapLast B i := by
            simp only [bwRecToFunPerm, hil, hlt, ↓reduceIte]
          have hπ : swapLast B i ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
          rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
          have ⟨hpp, hpl, hzl, hcmp⟩ := swapLast_mid_conds hm hB hiz hil
          have hpre := preimageLast_eq_of_apply hm hπ (swapLast_apply_self B i)
          have hnle : ¬ (preimageLast hm (swapLast B i) hπ).castSucc ≤
              swapLast B i (Fin.last m) := by
            rw [hpre, swapLast_apply_last, Fin.castSucc_le_castSucc_iff]; exact not_le_of_gt hi
          simp only [hpp, hpl, hzl, hcmp, hnle, ↓reduceDIte]
          exact bwRecDomain_inr_some_eq (unswapLast_swapLast_eq B hpre _) hpre
        · -- Case c.4
          have hgt : B (zIdx hm) < B i :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hiz (B.injective h.symm))
          have hperm : bwRecToFunPerm hm (Sum.inr ⟨⟨B, hB⟩, some ⟨i, hi⟩⟩) =
              swapLastPred hm B i := by simp only [bwRecToFunPerm, hil, hlt, ↓reduceIte]
          have hπ : swapLastPred hm B i ∈ bwFinset (m + 1) k := hperm ▸ bwRecToFunPerm_mem hm _
          rw [bwRecInvFun_congr hm _ hπ hperm, bwRecInvFun]
          have ⟨hpp, hpl, hzl, hncmp⟩ :=
            swapLastPred_mid_conds hm B hiz hgt (lt_trans hi (lt_lIdx_of_ne hm hil)).ne
          have hpre := preimageLast_eq_of_apply hm hπ (swapLastPred_apply_self hm B hil)
          have hnle : ¬ (preimageLast hm (swapLastPred hm B i) hπ).castSucc ≤
              swapLastPred hm B i (lIdx hm).castSucc := by
            rw [hpre, swapLastPred_apply_pred, Fin.castSucc_le_castSucc_iff]; exact not_le_of_gt hi
          simp only [hpp, hpl, hzl, hncmp, hnle, ↓reduceDIte]
          exact bwRecDomain_inr_some_eq (unswapLastPred_swapLastPred_eq hm B hpre _ _) hpre

private lemma bwRecEquiv_right_inv {m k : ℕ} (hm : 2 ≤ m)
    (πs : { π : Perm (Fin (m + 1)) // π ∈ bwFinset (m + 1) k }) :
    bwRecToFunPerm hm (bwRecInvFun hm πs) = πs.1 := by
  rcases πs with ⟨π, hπ⟩
  have ⟨_, hπinv⟩ := (mem_bwFinset_succ_iff_idx hm).mp hπ
  dsimp only [bwRecInvFun]
  by_cases hpp : π (lIdx hm).castSucc = (lIdx hm).castSucc
  · -- Case c.5
    simp only [hpp, ↓reduceDIte, bwRecToFunPerm]
    have hil := preimageLast_ne_of_ne hm hπ (hpp.symm ▸ (Fin.castSucc_lt_last _).ne)
    set B := unswapLastPred hm π (preimageLast hm π hπ) hil (apply_preimageLast hm π hπ)
    have hBi : B (preimageLast hm π hπ) = lIdx hm :=
      Fin.castSucc_injective m (by rw [unswapLastPred_apply_self, hpp])
    have hinv : B⁻¹ (lIdx hm) = preimageLast hm π hπ := (Equiv.symm_apply_eq B).mpr hBi.symm
    change swapLastPred hm B (B⁻¹ (lIdx hm)) = π
    rw [hinv]
    exact swapLastPred_unswapLastPred hm π _ hil _
  · simp only [hpp, ↓reduceDIte]
    by_cases hpl : π (lIdx hm).castSucc = Fin.last m
    · -- Case c.6
      simp only [hpl, ↓reduceDIte, bwRecToFunPerm, ↓reduceIte]
      exact swapLast_unswapLast π (lIdx hm) hpl
    · simp only [hpl, ↓reduceDIte]
      have hil := preimageLast_ne_of_ne hm hπ hpl
      by_cases hzl : π (zIdx hm).castSucc = Fin.last m
      · simp only [hzl, ↓reduceDIte]
        by_cases hlt : π (lIdx hm).castSucc < π (Fin.last m)
        · -- Case d.1
          simp only [hlt, ↓reduceDIte, bwRecToFunPerm, ↓reduceIte]
          exact swapLast_unswapLast π (zIdx hm) hzl
        · -- Case d.2
          simp only [hlt, ↓reduceDIte, bwRecToFunPerm]
          set B := unswapLastPred hm π (zIdx hm) (zIdx_ne_lIdx hm) hzl
          set j := B⁻¹ (lIdx hm)
          have hBj : B j = lIdx hm := perm_apply_inv B (lIdx hm)
          have hBz_lt : B (zIdx hm) < lIdx hm := by
            rw [← Fin.castSucc_lt_castSucc_iff, unswapLastPred_apply_self]
            exact pred_lt_of_ne hm hpp hpl
          have hjz : j ≠ zIdx hm := fun he ↦ hBz_lt.ne (he ▸ hBj)
          have hnlt : ¬ B j < B (zIdx hm) := by rw [hBj]; exact not_lt_of_gt hBz_lt
          simp only [hjz, hnlt, ↓reduceIte]; simp only [hBj, ↓reduceIte]
          exact swapLastPred_unswapLastPred hm π (zIdx hm) (zIdx_ne_lIdx hm) hzl
      · simp only [hzl, ↓reduceDIte]
        have hiz := preimageLast_ne_of_ne hm hπ hzl
        by_cases hlt : π (lIdx hm).castSucc < π (zIdx hm).castSucc
        · -- Cases c.1 / c.2
          simp only [hlt, ↓reduceDIte]
          have hBcmp : unswapLast π (preimageLast hm π hπ) (apply_preimageLast hm π hπ)
              (preimageLast hm π hπ) < unswapLast π (preimageLast hm π hπ)
                (apply_preimageLast hm π hπ) (zIdx hm) := by
            rw [← Fin.castSucc_lt_castSucc_iff, unswapLast_apply_self,
              unswapLast_apply_of_ne π _ (Ne.symm hiz)]
            exact hπinv
          by_cases hle : (preimageLast hm π hπ).castSucc ≤ π (Fin.last m)
          · simp only [hle, ↓reduceDIte]; dsimp only [bwRecToFunPerm]
            simp only [hiz, hBcmp, ↓reduceIte]; exact swapLast_unswapLast π _ _
          · simp only [hle, ↓reduceDIte]; dsimp only [bwRecToFunPerm]
            simp only [hil, hBcmp, ↓reduceIte]; exact swapLast_unswapLast π _ _
        · -- Cases c.3 / c.4
          simp only [hlt, ↓reduceDIte]
          have hgt_pz : π (zIdx hm).castSucc < π (lIdx hm).castSucc :=
            lt_of_le_of_ne (not_lt.mp hlt)
              (fun he ↦ (zIdx_ne_lIdx hm) (Fin.castSucc_injective m (π.injective he)))
          have hBncmp : ¬ unswapLastPred hm π (preimageLast hm π hπ) hil
              (apply_preimageLast hm π hπ) (preimageLast hm π hπ) <
              unswapLastPred hm π (preimageLast hm π hπ) hil
                (apply_preimageLast hm π hπ) (zIdx hm) := by
            rw [← Fin.castSucc_lt_castSucc_iff, unswapLastPred_apply_self,
              unswapLastPred_apply_of_ne hm π hil _ (Ne.symm hiz) (zIdx_ne_lIdx hm)]
            exact not_lt_of_gt hgt_pz
          have hBne_l : unswapLastPred hm π (preimageLast hm π hπ) hil
              (apply_preimageLast hm π hπ) (preimageLast hm π hπ) ≠ lIdx hm := fun he ↦
            hpp (by
              rw [← unswapLastPred_apply_self hm π (preimageLast hm π hπ) hil
                (apply_preimageLast hm π hπ)]
              exact congrArg Fin.castSucc he)
          by_cases hle : (preimageLast hm π hπ).castSucc ≤ π (lIdx hm).castSucc
          · simp only [hle, ↓reduceDIte]; dsimp only [bwRecToFunPerm]
            simp only [hiz, hBncmp, hBne_l, ↓reduceIte]
            exact swapLastPred_unswapLastPred hm π _ hil _
          · simp only [hle, ↓reduceDIte]; dsimp only [bwRecToFunPerm]
            simp only [hil, hBncmp, ↓reduceIte]
            exact swapLastPred_unswapLastPred hm π _ hil _

/-! ### Public Table 2 bijection and bijective recurrence -/

/-- Table 2 (`main.tex:414-461`): the explicit eight-case combinatorial bijection between
`bwRecDomain m k` and `{ π : Perm (Fin (m + 1)) // π ∈ bwFinset (m + 1) k }` for `2 ≤ m`. -/
def bwRecEquiv {m k : ℕ} (hm : 2 ≤ m) :
    bwRecDomain m k ≃ { π : Perm (Fin (m + 1)) // π ∈ bwFinset (m + 1) k } where
  toFun x := ⟨bwRecToFunPerm hm x, bwRecToFunPerm_mem hm x⟩
  invFun := bwRecInvFun hm
  left_inv := bwRecEquiv_left_inv hm
  right_inv πs := Subtype.ext (bwRecEquiv_right_inv hm πs)

private lemma bwRecEquiv_val {m k : ℕ} (hm : 2 ≤ m) (x : bwRecDomain m k) :
    (bwRecEquiv hm x).1 = bwRecToFunPerm hm x := rfl

/-- Theorem 3.4 (`main.tex:315-320`, Eq. (12)): direct bijective proof of the Eulerian two-term
recurrence for `|BW_{n,k}|` when `3 ≤ n` via `Fintype.card_congr (bwRecEquiv ...)`. -/
theorem card_bwFinset_rec_bijective {n k : ℕ} (hn : 3 ≤ n) :
    k * (bwFinset (n - 1) k).card + (n + 1 - k) * (bwFinset (n - 1) (k - 1)).card =
      (bwFinset n k).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hcard := Fintype.card_congr (bwRecEquiv (m := m) (k := k) hm)
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma] at hcard
  have hsub1 : m + 1 - 1 = m := by omega
  rw [hsub1]
  have hsum1 : ∑ B : { B : Perm (Fin m) // B ∈ bwFinset m k },
      Fintype.card { i : Fin m // i ≤ B.1 i } = k * (bwFinset m k).card := by
    have hconst : ∀ B : { B : Perm (Fin m) // B ∈ bwFinset m k },
        Fintype.card { i : Fin m // i ≤ B.1 i } = k := by
      intro B
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter fun i : Fin m ↦ i ≤ B.1 i) = B.1.weakExcedanceSet := by
        ext i; simp [mem_weakExcedanceSet_iff]
      rw [hset, ← weakExcedanceCount_def]
      exact ((mem_bwFinset_iff_idx hm).mp B.2).1
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  have hsum2 : ∑ B : { B : Perm (Fin m) // B ∈ bwFinset m (k - 1) },
      Fintype.card (Option { i : Fin m // B.1 i < i }) =
        (m + 1 + 1 - k) * (bwFinset m (k - 1)).card := by
    have hconst : ∀ B : { B : Perm (Fin m) // B ∈ bwFinset m (k - 1) },
        Fintype.card (Option { i : Fin m // B.1 i < i }) = m + 1 + 1 - k := by
      intro B
      rw [Fintype.card_option]
      have hlt_eq : Fintype.card { i : Fin m // B.1 i < i } =
          Fintype.card { i : Fin m // ¬ i ≤ B.1 i } :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_le.symm)
      have hcompl := Fintype.card_subtype_compl (fun i : Fin m ↦ i ≤ B.1 i)
      have hle_eq : Fintype.card { i : Fin m // i ≤ B.1 i } = B.1.weakExcedanceCount := by
        rw [Fintype.card_subtype, weakExcedanceCount_def]
        have hset : (Finset.univ.filter fun i : Fin m ↦ i ≤ B.1 i) = B.1.weakExcedanceSet := by
          ext i; simp [mem_weakExcedanceSet_iff]
        rw [hset]
      rw [hlt_eq, hcompl, Fintype.card_fin, hle_eq]
      have hBw : B.1.weakExcedanceCount = k - 1 := ((mem_bwFinset_iff_idx hm).mp B.2).1
      have hbd := one_le_weakExcedanceCount_and_le (by omega : 1 ≤ m) B.1
      omega
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  rw [hsum1, hsum2] at hcard; exact hcard

/-! ### Example 3 (`n = 4, k = 2`): verification of all seven Table 2 image arrows -/

private lemma fin3_weakExcedanceCount_eq (p : Perm (Fin 3)) (r : ℕ)
    (h : (Finset.univ.filter fun i : Fin 3 ↦ i ≤ p i).card = r) : p.weakExcedanceCount = r := by
  rw [weakExcedanceCount_def]
  have hset : p.weakExcedanceSet = Finset.univ.filter fun i : Fin 3 ↦ i ≤ p i := by
    ext i; simp [mem_weakExcedanceSet_iff]
  rw [hset]; exact h

private lemma extLast_ofWord_apply {m : ℕ} (w : List (Fin m)) (hw : w.Perm (List.finRange m))
    (j : Fin (m + 1)) :
    extLast (ofWord w hw) j =
      Fin.lastCases (Fin.last m) (fun i ↦ (ofWord w hw i).castSucc) j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [extLast_last, extLast_castSucc]

/-- Example 3 (`main.tex:464-491`, Table 2): concrete verification of all seven image arrows for
`n = 4, k = 2` under `g := bwRecEquiv (m := 3) (k := 2) (by omega)`:
`321` at `0 ↦ 4213` and at `1 ↦ 3412`; `231` at `0 ↦ 4312` and at `1 ↦ 4321`;
`312` at `some 1 ↦ 3421`, at `some 2 ↦ 3142`, and at `none ↦ 4132`. -/
theorem example3_table2_fin4 :
    let g := bwRecEquiv (m := 3) (k := 2) (by omega)
    let p321 := ofWord ([2, 1, 0] : List (Fin 3)) (by decide)
    let p231 := ofWord ([1, 2, 0] : List (Fin 3)) (by decide)
    let p312 := ofWord ([2, 0, 1] : List (Fin 3)) (by decide)
    ∃ (h321 : p321 ∈ bwFinset 3 2) (h231 : p231 ∈ bwFinset 3 2) (h312 : p312 ∈ bwFinset 3 1)
      (h321_0 : (0 : Fin 3) ≤ p321 0) (h321_1 : (1 : Fin 3) ≤ p321 1)
      (h231_0 : (0 : Fin 3) ≤ p231 0) (h231_1 : (1 : Fin 3) ≤ p231 1)
      (h312_1 : p312 1 < 1) (h312_2 : p312 2 < 2),
      (g (Sum.inl ⟨⟨p321, h321⟩, ⟨0, h321_0⟩⟩)).1 =
          ofWord ([3, 1, 0, 2] : List (Fin 4)) (by decide) ∧
      (g (Sum.inl ⟨⟨p321, h321⟩, ⟨1, h321_1⟩⟩)).1 =
          ofWord ([2, 3, 0, 1] : List (Fin 4)) (by decide) ∧
      (g (Sum.inl ⟨⟨p231, h231⟩, ⟨0, h231_0⟩⟩)).1 =
          ofWord ([3, 2, 0, 1] : List (Fin 4)) (by decide) ∧
      (g (Sum.inl ⟨⟨p231, h231⟩, ⟨1, h231_1⟩⟩)).1 =
          ofWord ([3, 2, 1, 0] : List (Fin 4)) (by decide) ∧
      (g (Sum.inr ⟨⟨p312, h312⟩, some ⟨1, h312_1⟩⟩)).1 =
          ofWord ([2, 3, 1, 0] : List (Fin 4)) (by decide) ∧
      (g (Sum.inr ⟨⟨p312, h312⟩, some ⟨2, h312_2⟩⟩)).1 =
          ofWord ([2, 0, 3, 1] : List (Fin 4)) (by decide) ∧
      (g (Sum.inr ⟨⟨p312, h312⟩, none⟩)).1 =
          ofWord ([3, 0, 2, 1] : List (Fin 4)) (by decide) := by
  intro g p321 p231 p312
  have h321 : p321 ∈ bwFinset 3 2 := (mem_bwFinset_iff_idx (by omega : 2 ≤ 3)).mpr
    ⟨fin3_weakExcedanceCount_eq p321 2 (by decide), by decide⟩
  have h231 : p231 ∈ bwFinset 3 2 := (mem_bwFinset_iff_idx (by omega : 2 ≤ 3)).mpr
    ⟨fin3_weakExcedanceCount_eq p231 2 (by decide), by decide⟩
  have h312 : p312 ∈ bwFinset 3 1 := (mem_bwFinset_iff_idx (by omega : 2 ≤ 3)).mpr
    ⟨fin3_weakExcedanceCount_eq p312 1 (by decide), by decide⟩
  have h0z : (0 : Fin 3) = zIdx (by omega : 2 ≤ 3) := rfl
  have h1z : (1 : Fin 3) ≠ zIdx (by omega : 2 ≤ 3) := by decide
  have h1l : (1 : Fin 3) ≠ lIdx (by omega : 2 ≤ 3) := by decide
  have h2l : (2 : Fin 3) = lIdx (by omega : 2 ≤ 3) := rfl
  refine ⟨h321, h231, h312, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 321 at i = 0 (Case d.1) ↦ 4213
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]; simp only [h0z, ↓reduceIte]
    ext j; fin_cases j <;>
      (simp only [swapLast, Equiv.Perm.mul_apply, extLast_ofWord_apply, p321, ofWord_apply];
        decide)
  · -- 321 at i = 1 (Case c.1) ↦ 3412
    have hlt : p321 1 < p321 (zIdx (by omega : 2 ≤ 3)) := by decide
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]; simp only [h1z, hlt, ↓reduceIte]
    ext j; fin_cases j <;>
      (simp only [swapLast, Equiv.Perm.mul_apply, extLast_ofWord_apply, p321, ofWord_apply];
        decide)
  · -- 231 at i = 0 (Case d.1) ↦ 4312
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]; simp only [h0z, ↓reduceIte]
    ext j; fin_cases j <;>
      (simp only [swapLast, Equiv.Perm.mul_apply, extLast_ofWord_apply, p231, ofWord_apply];
        decide)
  · -- 231 at i = 1 (Case d.2) ↦ 4321
    have hnlt : ¬ p231 1 < p231 (zIdx (by omega : 2 ≤ 3)) := by decide
    have heq : p231 1 = lIdx (by omega : 2 ≤ 3) := by decide
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]
    simp only [h1z, hnlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
    ext j; fin_cases j <;>
      (simp only [swapLastPred, Equiv.Perm.mul_apply, extLast_ofWord_apply, p231, ofWord_apply];
        decide)
  · -- 312 at some 1 (Case c.2) ↦ 3421
    have hlt : p312 1 < p312 (zIdx (by omega : 2 ≤ 3)) := by decide
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]; simp only [h1l, hlt, ↓reduceIte]
    ext j; fin_cases j <;>
      (simp only [swapLast, Equiv.Perm.mul_apply, extLast_ofWord_apply, p312, ofWord_apply];
        decide)
  · -- 312 at some 2 (Case c.6) ↦ 3142
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]; simp only [h2l, ↓reduceIte]
    ext j; fin_cases j <;>
      (simp only [swapLast, Equiv.Perm.mul_apply, extLast_ofWord_apply, p312, ofWord_apply];
        decide)
  · -- 312 at none (Case c.5) ↦ 4132
    have hinv : p312⁻¹ (lIdx (by omega : 2 ≤ 3)) = 0 := (Equiv.symm_apply_eq p312).mpr (by decide)
    rw [bwRecEquiv_val]; dsimp only [bwRecToFunPerm]; rw [hinv]
    ext j; fin_cases j <;>
      (simp only [swapLastPred, Equiv.Perm.mul_apply, extLast_ofWord_apply, p312, ofWord_apply];
        decide)

end Papers.arxiv_1406_7317
