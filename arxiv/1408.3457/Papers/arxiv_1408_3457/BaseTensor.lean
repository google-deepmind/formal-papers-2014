module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Zilong He, Lihua You, "New
   result and some open problems on the primitive degree of nonnegative tensors",
   arXiv:1408.3457, https://arxiv.org/abs/1408.3457. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_3457.ModularIntervalsAndSmallExp

import Mathlib.Tactic.Ring

/-!
# Wielandt's Matrix `M_1`, the Base Tensor `𝔸_0`, and Its Reachability Structure

Formalization of Section 2 of `arXiv:1408.3457v1`, proved
under standard Lean axioms:

1. The base majorization-supported hypermatrix `baseTensor m n` (`𝔸_0`) lifted from Wielandt's
   extremal matrix `Matrix.wielandtMatrix n` (`M_1`), together with its nonnegativity,
   majorization-support, and entry evaluation API.
2. Exact one-step reachability operator `Hypermatrix.supportStep (baseTensor m n)` in terms of
   cyclic `+1 (mod n)` shifts on `Fin n` and branching at `resIdx n (n - 1)`.
3. Reachability sets `Hypermatrix.reachSet (baseTensor m n) k j` as cyclic intervals of exact
   cardinality, the column-shift identity, pairwise
   distinctness and properness for `1 ≤ k ≤ n^2 - 3n + 2`, exact columnwise
   index-primitive degrees `indexPrimitiveDegree`, primitivity and primitive
   degree `(n - 1)^2 + 1` of `baseTensor m n`, and exact primitive index `(n - 1)^2 + 1` of
   `Matrix.wielandtMatrix n`.

## Main declarations

* `Papers.arxiv_1408_3457.baseTensor`, `Papers.arxiv_1408_3457.baseTensor_def`,
  `Papers.arxiv_1408_3457.majorizationMatrix_baseTensor`,
  `Papers.arxiv_1408_3457.isNonneg_baseTensor`,
  `Papers.arxiv_1408_3457.isMajorizationSupported_baseTensor`,
  `Papers.arxiv_1408_3457.baseTensor_cons_of_const`
* `Papers.arxiv_1408_3457.mem_supportStep_baseTensor`,
  `Papers.arxiv_1408_3457.supportStep_baseTensor_eq`,
  `Papers.arxiv_1408_3457.mem_supportStep_baseTensor_resIdx`,
  `Papers.arxiv_1408_3457.supportStep_baseTensor_singleton_pred`,
  `Papers.arxiv_1408_3457.supportStep_baseTensor_singleton_of_lt`
* `Papers.arxiv_1408_3457.reachSet_baseTensor_pred`,
  `Papers.arxiv_1408_3457.card_reachSet_baseTensor_pred`,
  `Papers.arxiv_1408_3457.reachSet_baseTensor_shift`,
  `Papers.arxiv_1408_3457.reachSet_baseTensor_pred_ssubset_univ`,
  `Papers.arxiv_1408_3457.injOn_reachSet_baseTensor_pred`,
  `Papers.arxiv_1408_3457.reachSet_baseTensor_max_eq_cyclicInterval`,
  `Papers.arxiv_1408_3457.reachSet_baseTensor_max_eq_erase`
* `Papers.arxiv_1408_3457.isIndexPrimitive_baseTensor_pred`,
  `Papers.arxiv_1408_3457.indexPrimitiveDegree_baseTensor_pred`,
  `Papers.arxiv_1408_3457.indexPrimitiveDegree_baseTensor_pred_int`,
  `Papers.arxiv_1408_3457.isIndexPrimitive_baseTensor_of_le`,
  `Papers.arxiv_1408_3457.indexPrimitiveDegree_baseTensor_of_le`,
  `Papers.arxiv_1408_3457.isPrimitive_baseTensor`,
  `Papers.arxiv_1408_3457.primitiveDegree_baseTensor`,
  `Papers.arxiv_1408_3457.primitiveIndex_wielandtMatrix_eq`

## Source correspondence

* `arXiv:1408.3457v1`, Section 2:
  * Construction of `\mathbb{A}_0` from `M_1`, primitivity and degree `(n - 1)^2 + 1` ->
    `baseTensor`, `majorizationMatrix_baseTensor`, `isNonneg_baseTensor`,
    `isMajorizationSupported_baseTensor`, `isPrimitive_baseTensor`, `primitiveDegree_baseTensor`,
    `primitiveIndex_wielandtMatrix_eq`.
  * `\label{pro212}` -> `isIndexPrimitive_baseTensor_pred`, `indexPrimitiveDegree_baseTensor_pred`,
    `indexPrimitiveDegree_baseTensor_pred_int`.
  * `\label{pro213}` -> `injOn_reachSet_baseTensor_pred`, `reachSet_baseTensor_pred_ssubset_univ`,
    `reachSet_baseTensor_max_eq_cyclicInterval`, `reachSet_baseTensor_max_eq_erase`.
  * `\label{pro214}` & `\label{rem215}` -> `reachSet_baseTensor_pred`,
    `card_reachSet_baseTensor_pred`, `reachSet_baseTensor_shift`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Base tensor `𝔸_0` and majorization API -/

/-- Base majorization-supported hypermatrix `𝔸_0` of order `m` and dimension `n` whose
majorization matrix is Wielandt's extremal matrix `Matrix.wielandtMatrix n`. -/
noncomputable def baseTensor (m n : ℕ) : Hypermatrix m (Fin n) ℝ :=
  Hypermatrix.ofMajorizationMatrix m (Matrix.wielandtMatrix n)

/-- Definitional expansion of `baseTensor`. -/
theorem baseTensor_def (m n : ℕ) :
    baseTensor m n = Hypermatrix.ofMajorizationMatrix m (Matrix.wielandtMatrix n) := by
  rfl

/-- Pointwise evaluation formula for `baseTensor`. -/
theorem baseTensor_apply (m n : ℕ) (idx : Fin m → Fin n) :
    baseTensor m n idx = Hypermatrix.ofMajorizationMatrix m (Matrix.wielandtMatrix n) idx := by
  rfl

/-- When `m < 2`, `baseTensor m n` is identically zero. -/
theorem baseTensor_of_lt_two {m n : ℕ} (hm : m < 2) : baseTensor m n = 0 := by
  funext idx
  rw [baseTensor_apply, Hypermatrix.ofMajorizationMatrix_apply]
  classical
  split_ifs <;> first | omega | rfl

/-- Evaluation of `baseTensor m n` (`2 ≤ m`) on a majorization multi-index `(i, j, ..., j)`. -/
theorem baseTensor_majorizationIdx {m n : ℕ} (hm : 2 ≤ m) (i j : Fin n) :
    baseTensor m n (Hypermatrix.majorizationIdx m i j) = Matrix.wielandtMatrix n i j := by
  rw [← Hypermatrix.majorizationMatrix_apply (baseTensor m n) i j, baseTensor_def,
    Hypermatrix.majorizationMatrix_ofMajorizationMatrix hm]

/-- Evaluation of `baseTensor (d + 1) n` (`1 ≤ d`) on a multi-index `Fin.cons i α` with constant
tail `α`. -/
theorem baseTensor_cons_of_const {d n : ℕ} (hd : 1 ≤ d) (i : Fin n) {α : Fin d → Fin n}
    (hα : ∀ s t : Fin d, α s = α t) :
    baseTensor (d + 1) n (Fin.cons i α) = Matrix.wielandtMatrix n i (α ⟨0, hd⟩) := by
  have hconst : α = fun _ : Fin d ↦ α ⟨0, hd⟩ := funext fun s ↦ hα s ⟨0, hd⟩
  rw [hconst, ← Hypermatrix.majorizationIdx_succ d i (α ⟨0, hd⟩)]
  exact baseTensor_majorizationIdx (by omega) i (α ⟨0, hd⟩)

/-- Evaluation of `baseTensor (d + 1) n` (`1 ≤ d`) on `Fin.cons i (fun _ ↦ j)`. -/
theorem baseTensor_cons_const {d n : ℕ} (hd : 1 ≤ d) (i j : Fin n) :
    baseTensor (d + 1) n (Fin.cons i (fun _ : Fin d ↦ j)) = Matrix.wielandtMatrix n i j :=
  baseTensor_cons_of_const hd i fun _ _ ↦ rfl

/-- `baseTensor (d + 1) n` vanishes on `Fin.cons i α` whenever `α` is non-constant. -/
theorem baseTensor_cons_of_not_const {d n : ℕ} (i : Fin n) {α : Fin d → Fin n}
    (hα : ¬ ∀ s t : Fin d, α s = α t) :
    baseTensor (d + 1) n (Fin.cons i α) = 0 := by
  by_cases hd : 1 ≤ d
  · have hs : ∃ s t : Fin d, α s ≠ α t := by
      by_contra hall
      push Not at hall
      exact hα hall
    obtain ⟨s, t, hst⟩ := hs
    rw [baseTensor_apply]
    exact Hypermatrix.isMajorizationSupported_ofMajorizationMatrix (d + 1)
      (Matrix.wielandtMatrix n) (Fin.cons i α) ⟨s.succ, t.succ, by simp, by simp, hst⟩
  · have hd0 : d = 0 := by omega
    subst hd0
    exact False.elim (hα fun s _ ↦ s.elim0)

/-- For `2 ≤ m`, `(baseTensor m n).majorizationMatrix = Matrix.wielandtMatrix n`. -/
theorem majorizationMatrix_baseTensor {m n : ℕ} (hm : 2 ≤ m) :
    (baseTensor m n).majorizationMatrix = Matrix.wielandtMatrix n := by
  rw [baseTensor_def, Hypermatrix.majorizationMatrix_ofMajorizationMatrix hm]

/-- `baseTensor m n` is entrywise nonnegative for all `m, n`. -/
theorem isNonneg_baseTensor (m n : ℕ) : (baseTensor m n).IsNonneg := by
  by_cases hm : 2 ≤ m
  · rw [baseTensor_def]
    exact (Hypermatrix.isNonneg_ofMajorizationMatrix_iff hm _).mpr (Matrix.wielandtMatrix_nonneg n)
  · rw [baseTensor_of_lt_two (by omega)]
    exact Hypermatrix.isNonneg_zero

/-- `baseTensor m n` is majorization-supported for all `m, n`. -/
theorem isMajorizationSupported_baseTensor (m n : ℕ) :
    (baseTensor m n).IsMajorizationSupported := by
  rw [baseTensor_def]
  exact Hypermatrix.isMajorizationSupported_ofMajorizationMatrix m (Matrix.wielandtMatrix n)

/-! ### Section 2: One-step reachability operator of `baseTensor` -/

private lemma shiftSucc_resIdx (n : ℕ) [NeZero n] (x : ℤ) :
    (⟨((resIdx n x).val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = resIdx n (x + 1) := by
  have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ hn.ne'
  have h2 : (x - 1) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn
  set k : ℕ := ((x - 1) % (n : ℤ)).toNat
  have hmod_eq : x - 1 ≡ (k : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.toNat_of_nonneg h1]
    exact (Int.mod_modEq (x - 1) n).symm
  have hx_mod : x + 1 ≡ ((k + 2 : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    have hadd := hmod_eq.add_right 2
    rw [← show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
      show x - 1 + 2 = x + 1 by ring] at hadd
    exact hadd
  rw [resIdx_congr hx_mod]
  apply Fin.ext
  rw [val_resIdx]
  dsimp only
  rw [val_resIdx]
  change (k + 1) % n = (((((k + 2 : ℕ) : ℤ) - 1) % (n : ℤ)).toNat)
  rw [show (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega]
  by_cases hlast : k + 1 = n
  · rw [hlast, Nat.mod_self, Int.emod_self, Int.toNat_zero]
  · have hlt : k + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Membership characterization for one support step of `baseTensor m n` (`2 ≤ m`). -/
theorem mem_supportStep_baseTensor {m n : ℕ} (hm : 2 ≤ m) (S : Finset (Fin n)) (u : Fin n) :
    u ∈ Hypermatrix.supportStep (baseTensor m n) S ↔
      ∃ v ∈ S, 0 < Matrix.wielandtMatrix n u v := by
  rw [Hypermatrix.mem_supportStep_iff]
  constructor
  · rintro ⟨idx, h0, hrest, hpos⟩
    rw [baseTensor_apply, Hypermatrix.ofMajorizationMatrix_apply] at hpos
    have h0m : 0 < m := by omega
    have h1m : 1 < m := by omega
    classical
    simp only [h0m, ↓reduceDIte, h1m] at hpos
    split_ifs at hpos
    · exact ⟨idx ⟨1, h1m⟩, hrest ⟨1, h1m⟩ (by simp), by rwa [h0 h0m] at hpos⟩
    · exact absurd hpos (lt_irrefl 0)
  · rintro ⟨v, hv, hpos⟩
    refine ⟨Hypermatrix.majorizationIdx m u v, fun _ ↦ rfl, fun p hp ↦ ?_, ?_⟩
    · simp only [Hypermatrix.majorizationIdx_apply, hp, ↓reduceIte, hv]
    · rwa [baseTensor_majorizationIdx hm]

/-- Explicit formula for `Hypermatrix.supportStep (baseTensor m n) S`: shifting `S` forward by
`+1 (mod n)` and adjoining `resIdx n 1` whenever `resIdx n (n - 1) ∈ S`. -/
theorem supportStep_baseTensor_eq {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (S : Finset (Fin n)) :
    Hypermatrix.supportStep (baseTensor m n) S =
      (S.image fun v : Fin n ↦ ⟨(v.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∪
        (if resIdx n ((n : ℤ) - 1) ∈ S then {resIdx n 1} else ∅) := by
  ext u
  rw [mem_supportStep_baseTensor hm, Finset.mem_union, Finset.mem_image]
  have hpred : (resIdx n ((n : ℤ) - 1)).val = n - 2 := val_resIdx_pred_natCast hn
  constructor
  · rintro ⟨v, hv, hpos⟩
    rw [Matrix.wielandtMatrix_apply] at hpos
    split_ifs at hpos with hcond
    · rcases hcond with ⟨hu0, hv2 | hv1⟩ | huv
      · right
        have hv_eq : v = resIdx n ((n : ℤ) - 1) := Fin.ext (by omega)
        simp only [hv_eq ▸ hv, ↓reduceIte, Finset.mem_singleton]
        exact Fin.ext (by simp [hu0])
      · left
        refine ⟨v, hv, Fin.ext ?_⟩
        dsimp only
        rw [hv1, show n - 1 + 1 = n by omega, Nat.mod_self, hu0]
      · left
        refine ⟨v, hv, Fin.ext ?_⟩
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : v.val + 1 < n), huv]
    · exact absurd hpos (lt_irrefl 0)
  · rintro (⟨v, hv, rfl⟩ | hright)
    · refine ⟨v, hv, ?_⟩
      by_cases hv_last : v.val + 1 = n
      · have h0 : (⟨(v.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = 0 :=
          Fin.ext (by simp [hv_last])
        rw [h0, Matrix.wielandtMatrix_apply]
        simp [show (v : ℕ) = n - 1 by omega]
      · rw [Matrix.wielandtMatrix_apply]
        simp [Nat.mod_eq_of_lt (by omega : v.val + 1 < n)]
    · split_ifs at hright with hmem
      · rw [Finset.mem_singleton] at hright
        subst hright
        refine ⟨resIdx n ((n : ℤ) - 1), hmem, ?_⟩
        rw [Matrix.wielandtMatrix_apply, val_resIdx_one, hpred]
        simp
      · exact False.elim (Finset.notMem_empty u hright)

/-- Forward cyclic shift monotonicity: if `resIdx n x ∈ S`, then
`resIdx n (x + 1) ∈ Hypermatrix.supportStep (baseTensor m n) S`. -/
theorem mem_supportStep_baseTensor_resIdx {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    {S : Finset (Fin n)} {x : ℤ} (hx : resIdx n x ∈ S) :
    resIdx n (x + 1) ∈ Hypermatrix.supportStep (baseTensor m n) S := by
  rw [supportStep_baseTensor_eq hm hn]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨resIdx n x, hx, shiftSucc_resIdx n x⟩)

/-- One-step reachability from `resIdx n (n - 1)` is `{resIdx n 0, resIdx n 1}`. -/
theorem supportStep_baseTensor_singleton_pred {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Hypermatrix.supportStep (baseTensor m n) {resIdx n ((n : ℤ) - 1)} =
      {resIdx n 0, resIdx n 1} := by
  rw [supportStep_baseTensor_eq hm hn, Finset.image_singleton]
  have hmem : resIdx n ((n : ℤ) - 1) ∈ ({resIdx n ((n : ℤ) - 1)} : Finset (Fin n)) :=
    Finset.mem_singleton_self _
  simp only [hmem, ↓reduceIte]
  rw [shiftSucc_resIdx, show resIdx n ((n : ℤ) - 1 + 1) = resIdx n 0 from resIdx_congr (by
    rw [show (n : ℤ) - 1 + 1 = 0 + (n : ℤ) * 1 by ring]
    exact Int.modEq_add_fac_self)]
  ext u
  simp

/-- For `j ≤ n - 2`, one-step reachability from `resIdx n j` is `{resIdx n (j + 1)}`. -/
theorem supportStep_baseTensor_singleton_of_lt {m n j : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hj : j ≤ n - 2) :
    Hypermatrix.supportStep (baseTensor m n) {resIdx n (j : ℤ)} = {resIdx n ((j : ℤ) + 1)} := by
  rw [supportStep_baseTensor_eq hm hn, Finset.image_singleton, shiftSucc_resIdx]
  have hne : resIdx n ((n : ℤ) - 1) ∉ ({resIdx n (j : ℤ)} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    intro heq
    have hval := congrArg Fin.val heq
    rw [val_resIdx_pred_natCast hn] at hval
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.cast_zero, val_resIdx_zero] at hval
      omega
    · rw [val_resIdx_of_mem_Icc (by omega) (by omega)] at hval
      omega
  simp [hne]

/-! ### Section 3: Reachability sets and primitive degrees of `baseTensor` -/

private lemma pred_div_mod_decomp {n t : ℕ} (hn : 3 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t ≤ (n - 1) * (n - 2)) :
    t = (n - 1) * ((t - 1) / (n - 1)) + ((t - 1) % (n - 1) + 1) ∧
      1 ≤ (t - 1) % (n - 1) + 1 ∧ (t - 1) % (n - 1) + 1 ≤ n - 1 ∧
      (t - 1) / (n - 1) + 2 ≤ n - 1 := by
  have hdiv := Nat.div_add_mod (t - 1) (n - 1)
  have hmod := Nat.mod_lt (t - 1) (by omega : 0 < n - 1)
  have hq := Nat.lt_of_mul_lt_mul_left (a := n - 1)
    (by omega : (n - 1) * ((t - 1) / (n - 1)) < (n - 1) * (n - 2))
  omega

private lemma three_le_of_le_mul_pred {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t ≤ (n - 1) * (n - 2)) : 3 ≤ n := by
  by_contra hlt
  obtain rfl : n = 2 := by omega
  omega

private lemma reachSet_baseTensor_pred_aux {m n k : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : k ≤ (n - 1) * (n - 2)) :
    Hypermatrix.reachSet (baseTensor m n) k (resIdx n ((n : ℤ) - 1)) =
      cyclicInterval n ((((k - 1) % (n - 1) + 1 : ℕ) : ℤ) - (((k - 1) / (n - 1) : ℕ) : ℤ) - 1)
        ((k - 1) / (n - 1) + 2) := by
  have hn3 : 3 ≤ n := three_le_of_le_mul_pred hn hk hk_ub
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero,
      supportStep_baseTensor_singleton_pred hm hn, show (1 - 1) % (n - 1) + 1 = 1 by simp,
      show (1 - 1) / (n - 1) = 0 by simp, Nat.cast_one, Nat.cast_zero,
      show (1 : ℤ) - 0 - 1 = 0 by ring, Nat.zero_add, cyclicInterval_two,
      show (0 : ℤ) + 1 = 1 by ring]
  | succ k hk1 ih =>
    set q : ℕ := (k - 1) / (n - 1)
    set r : ℕ := (k - 1) % (n - 1) + 1
    have ihk : Hypermatrix.reachSet (baseTensor m n) k (resIdx n ((n : ℤ) - 1)) =
        cyclicInterval n ((r : ℤ) - (q : ℤ) - 1) (q + 2) := ih (by omega)
    obtain ⟨hk_eq, hr1, hr2, _⟩ := pred_div_mod_decomp hn3 hk1 (by omega)
    have hk_eq' : k = (n - 1) * q + r := hk_eq
    rw [Hypermatrix.reachSet_succ, ihk, supportStep_baseTensor_eq hm hn,
      image_shiftSucc_cyclicInterval, sub_add_cancel ((r : ℤ) - (q : ℤ)) 1]
    by_cases hr_lt : r < n - 1
    · have hq_succ : (k + 1 - 1) / (n - 1) = q := by
        rw [Nat.add_sub_cancel, hk_eq', add_comm ((n - 1) * q) r, mul_comm (n - 1) q,
          Nat.add_mul_div_right _ _ (by omega : 0 < n - 1), Nat.div_eq_of_lt hr_lt, zero_add]
      have hr_succ : (k + 1 - 1) % (n - 1) + 1 = r + 1 := by
        rw [Nat.add_sub_cancel, hk_eq', Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      rw [hq_succ, hr_succ, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega,
        show (r : ℤ) + 1 - (q : ℤ) - 1 = (r : ℤ) - (q : ℤ) by ring, Finset.union_eq_left]
      intro u hu
      split_ifs at hu with hmem
      · rw [Finset.mem_singleton] at hu
        subst hu
        rw [mem_cyclicInterval] at hmem ⊢
        rcases hmem with ⟨i, hi, heq⟩
        have hi_lt : i < q + 1 := by
          by_contra hi_ge
          obtain rfl : i = q + 1 := by omega
          rw [show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by omega,
            show (r : ℤ) - (q : ℤ) - 1 + ((q : ℤ) + 1) = (r : ℤ) by ring,
            resIdx_eq_iff_modEq] at heq
          have hmod : (r : ℤ) % (n : ℤ) = ((n : ℤ) - 1) % (n : ℤ) := heq
          rw [Int.emod_eq_of_lt (by omega) (by omega),
            Int.emod_eq_of_lt (by omega) (by omega)] at hmod
          omega
        refine ⟨i + 1, by omega, ?_⟩
        rw [resIdx_eq_iff_modEq] at heq ⊢
        rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega,
          show (r : ℤ) - (q : ℤ) + ((i : ℤ) + 1) =
            (r : ℤ) - (q : ℤ) - 1 + (i : ℤ) + 2 by ring]
        exact (heq.add_right 2).trans (by
          rw [show ((n : ℤ) - 1) + 2 = 1 + (n : ℤ) * 1 by ring]
          exact Int.modEq_add_fac_self)
      · exact False.elim (Finset.notMem_empty u hu)
    · have hr_eq : r = n - 1 := by omega
      have hq_succ : (k + 1 - 1) / (n - 1) = q + 1 := by
        rw [Nat.add_sub_cancel, hk_eq', hr_eq,
          show (n - 1) * q + (n - 1) = (q + 1) * (n - 1) by ring,
          Nat.mul_div_cancel _ (by omega : 0 < n - 1)]
      have hr_succ : (k + 1 - 1) % (n - 1) + 1 = 1 := by
        rw [Nat.add_sub_cancel, hk_eq', hr_eq,
          show (n - 1) * q + (n - 1) = (n - 1) * (q + 1) by ring, Nat.mul_mod_right]
      have hmem : resIdx n ((n : ℤ) - 1) ∈
          cyclicInterval n ((r : ℤ) - (q : ℤ) - 1) (q + 2) :=
        mem_cyclicInterval.mpr ⟨q + 1, by omega, resIdx_congr (by
          rw [hr_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_add, Nat.cast_one,
            show (n : ℤ) - 1 - (q : ℤ) - 1 + ((q : ℤ) + 1) = (n : ℤ) - 1 by ring])⟩
      simp only [hmem, ↓reduceIte]
      rw [hq_succ, hr_succ, show ((1 : ℕ) : ℤ) = 1 by rfl,
        show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by omega]
      have hcong : cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2) =
          cyclicInterval n (1 - ((q : ℤ) + 1) - 1) (q + 2) :=
        cyclicInterval_congr (by
          rw [hr_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
            show (n : ℤ) - 1 - (q : ℤ) = (1 - ((q : ℤ) + 1) - 1) + (n : ℤ) * 1 by ring]
          exact Int.modEq_add_fac_self) (q + 2)
      rw [hcong, show q + 1 + 2 = (q + 2) + 1 by omega,
        cyclicInterval_succ_eq_insert n _ (q + 2),
        show resIdx n (1 - ((q : ℤ) + 1) - 1 + ((q + 2 : ℕ) : ℤ)) = resIdx n 1 from by
          rw [show ((q + 2 : ℕ) : ℤ) = (q : ℤ) + 2 by omega]
          ring_nf,
        Finset.union_comm, Finset.singleton_union]

private lemma le_mul_pred_iff_int {n k : ℕ} (hn : 2 ≤ n) :
    k ≤ (n - 1) * (n - 2) ↔ (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
  have hcast : (((n - 1) * (n - 2) : ℕ) : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hn]
    ring
  omega

/-- Reachability set formula for `baseTensor m n` at column `n - 1`: for `2 ≤ m`, `2 ≤ n`, and
`1 ≤ k ≤ n^2 - 3n + 2` written as `k = (n - 1) * q + r` (`1 ≤ r ≤ n - 1`),
`S_k(𝔸_0, n - 1) = {r - q - 1, ..., r} (mod n)`. -/
theorem reachSet_baseTensor_pred {m n k q r : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    Hypermatrix.reachSet (baseTensor m n) k (resIdx n ((n : ℤ) - 1)) =
      cyclicInterval n ((r : ℤ) - (q : ℤ) - 1) (q + 2) := by
  have haux := reachSet_baseTensor_pred_aux hm hn hk ((le_mul_pred_iff_int hn).mpr hk_ub)
  have hr_lt : r - 1 < n - 1 := by omega
  have hk1 : k - 1 = (r - 1) + (n - 1) * q := by omega
  have hq : (k - 1) / (n - 1) = q := by
    rw [hk1, mul_comm (n - 1) q, Nat.add_mul_div_right _ _ (by omega : 0 < n - 1),
      Nat.div_eq_of_lt hr_lt, zero_add]
  have hr : (k - 1) % (n - 1) + 1 = r := by
    rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    omega
  rwa [hq, hr] at haux

/-- Cardinality of reachability sets of `baseTensor m n` at column `n - 1`: under the hypotheses
of `reachSet_baseTensor_pred`, `|S_k(𝔸_0, n - 1)| = q + 2`. -/
theorem card_reachSet_baseTensor_pred {m n k q r : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    (Hypermatrix.reachSet (baseTensor m n) k (resIdx n ((n : ℤ) - 1))).card = q + 2 := by
  rw [reachSet_baseTensor_pred hm hn hk hk_ub hq_eq hr1 hr2]
  have hk_ub' : k ≤ (n - 1) * (n - 2) := (le_mul_pred_iff_int hn).mpr hk_ub
  have hn3 : 3 ≤ n := three_le_of_le_mul_pred hn hk hk_ub'
  have hq_lt : q < n - 2 := Nat.lt_of_mul_lt_mul_left (a := n - 1) (by omega)
  exact card_cyclicInterval_of_le _ (by omega)

private lemma reachSet_baseTensor_small {m n j d : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hj : j ≤ n - 2) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1 - j) :
    Hypermatrix.reachSet (baseTensor m n) d (resIdx n (j : ℤ)) =
      {resIdx n ((j : ℤ) + (d : ℤ))} := by
  induction d, hd1 using Nat.le_induction with
  | base =>
    rw [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero,
      supportStep_baseTensor_singleton_of_lt hm hn hj, Nat.cast_one]
  | succ d _ ih =>
    rw [Hypermatrix.reachSet_succ, ih (by omega),
      show resIdx n ((j : ℤ) + (d : ℤ)) = resIdx n ((j + d : ℕ) : ℤ) by rw [Nat.cast_add],
      supportStep_baseTensor_singleton_of_lt hm hn (by omega), Nat.cast_add, Nat.cast_add,
      Nat.cast_one, add_assoc]

/-- Column-shift identity for `baseTensor m n`: for `2 ≤ m`, `2 ≤ n`, `1 ≤ t`, and
`0 ≤ j ≤ n - 2`, `S_{t + (n - 1 - j)}(𝔸_0, j) = S_t(𝔸_0, n - 1)`. -/
theorem reachSet_baseTensor_shift {m n t j : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ht : 1 ≤ t) (hj : j ≤ n - 2) :
    Hypermatrix.reachSet (baseTensor m n) (t + (n - 1 - j)) (resIdx n (j : ℤ)) =
      Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1)) := by
  have hnj : Hypermatrix.reachSet (baseTensor m n) (n - j) (resIdx n (j : ℤ)) =
      Hypermatrix.reachSet (baseTensor m n) 1 (resIdx n ((n : ℤ) - 1)) := by
    rw [show n - j = (n - 1 - j) + 1 by omega, Hypermatrix.reachSet_succ,
      reachSet_baseTensor_small hm hn hj (by omega) le_rfl, Hypermatrix.reachSet_succ,
      Hypermatrix.reachSet_zero]
    have hpred_eq : resIdx n ((j : ℤ) + ((n - 1 - j : ℕ) : ℤ)) = resIdx n ((n : ℤ) - 1) := by
      rw [show ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) by omega,
        show (j : ℤ) + ((n : ℤ) - 1 - (j : ℤ)) = (n : ℤ) - 1 by ring]
    rw [hpred_eq]
  have hadd := Hypermatrix.reachSet_eq_reachSet_of_eq hnj (t - 1)
  rwa [show (n - j) + (t - 1) = t + (n - 1 - j) by omega, show 1 + (t - 1) = t by omega] at hadd

/-- For `1 ≤ t ≤ n^2 - 3n + 2`, `S_t(𝔸_0, n - 1)` is a proper subset of `Fin n`. -/
theorem reachSet_baseTensor_pred_ssubset_univ {m n t : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) (ht : 1 ≤ t) (ht_ub : (t : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1)) ⊂ Finset.univ := by
  have ht_ub' : t ≤ (n - 1) * (n - 2) := (le_mul_pred_iff_int hn).mpr ht_ub
  have hn3 : 3 ≤ n := three_le_of_le_mul_pred hn ht ht_ub'
  obtain ⟨ht_eq, hr1, hr2, hq_le⟩ := pred_div_mod_decomp hn3 ht ht_ub'
  have hcard := card_reachSet_baseTensor_pred hm hn ht ht_ub ht_eq hr1 hr2
  rw [Finset.ssubset_univ_iff]
  intro huniv
  have hc := congrArg Finset.card huniv
  rw [hcard, Finset.card_fin] at hc
  omega

/-- Pairwise distinctness of reachability sets: for `2 ≤ m`, `2 ≤ n`, and `k ≤ n^2 - 3n + 2`,
the sets `S_t(𝔸_0, n - 1)` (`1 ≤ t ≤ k`) are pairwise distinct. -/
theorem injOn_reachSet_baseTensor_pred {m n k : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    Set.InjOn (fun t ↦ Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1)))
      (Set.Icc 1 k) := by
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  rw [Set.mem_Icc] at ht₁ ht₂
  have hk_ub' : k ≤ (n - 1) * (n - 2) := (le_mul_pred_iff_int hn).mpr hk_ub
  have hn3 : 3 ≤ n := three_le_of_le_mul_pred hn ht₁.1 (ht₁.2.trans hk_ub')
  obtain ⟨ht₁_eq, hr₁1, hr₁2, _⟩ := pred_div_mod_decomp hn3 ht₁.1 (ht₁.2.trans hk_ub')
  obtain ⟨ht₂_eq, hr₂1, hr₂2, hq₂_le⟩ := pred_div_mod_decomp hn3 ht₂.1 (ht₂.2.trans hk_ub')
  have ht₁_ub := (le_mul_pred_iff_int hn).mp (ht₁.2.trans hk_ub')
  have ht₂_ub := (le_mul_pred_iff_int hn).mp (ht₂.2.trans hk_ub')
  have hcard₁ := card_reachSet_baseTensor_pred hm hn ht₁.1 ht₁_ub ht₁_eq hr₁1 hr₁2
  have hcard₂ := card_reachSet_baseTensor_pred hm hn ht₂.1 ht₂_ub ht₂_eq hr₂1 hr₂2
  have hq_eq : (t₁ - 1) / (n - 1) = (t₂ - 1) / (n - 1) := by
    have hc := congrArg Finset.card heq
    omega
  rw [reachSet_baseTensor_pred hm hn ht₁.1 ht₁_ub ht₁_eq hr₁1 hr₁2,
    reachSet_baseTensor_pred hm hn ht₂.1 ht₂_ub ht₂_eq hr₂1 hr₂2, hq_eq] at heq
  have hlen1 : 1 ≤ (t₂ - 1) / (n - 1) + 2 := Nat.le_add_left 1 _
  have hlen2 : (t₂ - 1) / (n - 1) + 2 < n := lt_of_le_of_lt hq₂_le (by omega)
  rw [cyclicInterval_eq_cyclicInterval_iff hlen1 hlen2] at heq
  have hr_mod : (((t₁ - 1) % (n - 1) + 1 : ℕ) : ℤ) ≡
      (((t₂ - 1) % (n - 1) + 1 : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    simpa [sub_add_cancel] using heq.add_right ((((t₂ - 1) / (n - 1) : ℕ) : ℤ) + 1)
  have hmod_eq : (((t₁ - 1) % (n - 1) + 1 : ℕ) : ℤ) % (n : ℤ) =
      (((t₂ - 1) % (n - 1) + 1 : ℕ) : ℤ) % (n : ℤ) := hr_mod
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod_eq
  have hr_eq : (t₁ - 1) % (n - 1) + 1 = (t₂ - 1) % (n - 1) + 1 := by omega
  rw [ht₁_eq, ht₂_eq, hq_eq, hr_eq]

/-- For `3 ≤ n`, `S_{(n-1)(n-2)}(𝔸_0, n - 1) = cyclicInterval n 1 (n - 1)`. -/
theorem reachSet_baseTensor_max_eq_cyclicInterval {m n : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 3 ≤ n) :
    Hypermatrix.reachSet (baseTensor m n) ((n - 1) * (n - 2)) (resIdx n ((n : ℤ) - 1)) =
      cyclicInterval n 1 (n - 1) := by
  have hk_eq : (n - 1) * (n - 2) = (n - 1) * (n - 3) + (n - 1) := by
    rw [show n - 2 = (n - 3) + 1 by omega, mul_add, mul_one]
  have hpred := reachSet_baseTensor_pred hm (by omega : 2 ≤ n) (q := n - 3) (r := n - 1)
    (Nat.mul_pos (by omega) (by omega)) ((le_mul_pred_iff_int (by omega)).mp le_rfl)
    hk_eq (by omega) le_rfl
  rwa [show ((n - 1 : ℕ) : ℤ) - ((n - 3 : ℕ) : ℤ) - 1 = 1 by omega,
    show n - 3 + 2 = n - 1 by omega] at hpred

/-- For `3 ≤ n`, `S_{(n-1)(n-2)}(𝔸_0, n - 1) = Finset.univ.erase (resIdx n n)`. -/
theorem reachSet_baseTensor_max_eq_erase {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 3 ≤ n) :
    Hypermatrix.reachSet (baseTensor m n) ((n - 1) * (n - 2)) (resIdx n ((n : ℤ) - 1)) =
      Finset.univ.erase (resIdx n (n : ℤ)) := by
  rw [reachSet_baseTensor_max_eq_cyclicInterval hm hn]
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
  · rw [Finset.mem_erase]
    refine ⟨fun heq ↦ ?_, Finset.mem_univ u⟩
    subst heq
    rw [mem_cyclicInterval_resIdx_iff (by omega : n - 1 ≤ n),
      Int.emod_eq_of_lt (by omega) (by omega)] at hu
    omega
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      card_cyclicInterval_of_le _ (by omega : n - 1 ≤ n)]

private lemma reachSet_baseTensor_pred_full {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Hypermatrix.reachSet (baseTensor m n) ((n - 1) * (n - 2) + 1) (resIdx n ((n : ℤ) - 1)) =
      Finset.univ := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [show (2 - 1) * (2 - 2) + 1 = 1 by decide, Hypermatrix.reachSet_succ,
      Hypermatrix.reachSet_zero, supportStep_baseTensor_singleton_pred hm (by decide)]
    exact Finset.eq_univ_of_card _ (by
      rw [← show cyclicInterval 2 0 2 = {resIdx 2 0, resIdx 2 1} from by
        simpa using cyclicInterval_two 2 0,
        card_cyclicInterval_of_le _ le_rfl, Fintype.card_fin])
  · rw [Hypermatrix.reachSet_succ, reachSet_baseTensor_max_eq_erase hm hn3,
      supportStep_baseTensor_eq hm hn]
    have hmem_pred : resIdx n ((n : ℤ) - 1) ∈ Finset.univ.erase (resIdx n (n : ℤ)) := by
      rw [Finset.mem_erase]
      refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have hmod : ((n : ℤ) - 1) % (n : ℤ) = (n : ℤ) % (n : ℤ) :=
        (resIdx_eq_iff_modEq _ _).mp heq
      rw [Int.emod_self, Int.emod_eq_of_lt (by omega) (by omega)] at hmod
      omega
    simp only [hmem_pred, ↓reduceIte]
    refine Finset.eq_univ_iff_forall.mpr fun u ↦ ?_
    obtain ⟨x, rfl⟩ := resIdx_surjective n u
    by_cases hx : resIdx n x = resIdx n 1
    · rw [hx]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rw [Finset.mem_union, Finset.mem_image]
      left
      refine ⟨resIdx n (x - 1), ?_, by rw [shiftSucc_resIdx, sub_add_cancel]⟩
      rw [Finset.mem_erase]
      refine ⟨fun heq ↦ hx ?_, Finset.mem_univ _⟩
      rw [resIdx_eq_iff_modEq] at heq ⊢
      simpa [sub_add_cancel] using heq.add_right 1

/-- For `2 ≤ m` and `2 ≤ n`, `baseTensor m n` is index-primitive at `resIdx n (n - 1)`. -/
theorem isIndexPrimitive_baseTensor_pred {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (baseTensor m n).IsIndexPrimitive (resIdx n ((n : ℤ) - 1)) :=
  (Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega : 1 ≤ m) _).mpr
    ⟨isNonneg_baseTensor m n, (n - 1) * (n - 2) + 1, Nat.succ_pos _,
      reachSet_baseTensor_pred_full hm hn⟩

/-- Exact `(n - 1)`-primitive degree of `baseTensor m n`: for `2 ≤ m` and `2 ≤ n`,
`γ_{n-1}(𝔸_0) = (n - 1)(n - 2) + 1`. -/
theorem indexPrimitiveDegree_baseTensor_pred {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (baseTensor m n).indexPrimitiveDegree (resIdx n ((n : ℤ) - 1)) = (n - 1) * (n - 2) + 1 := by
  have hj := isIndexPrimitive_baseTensor_pred hm hn
  apply le_antisymm
  · exact Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj
      (Nat.succ_pos _) (reachSet_baseTensor_pred_full hm hn)
  · by_contra hlt
    have hpos := Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hj
    have huniv := Hypermatrix.reachSet_indexPrimitiveDegree (by omega : 1 ≤ m) hj
    exact (reachSet_baseTensor_pred_ssubset_univ hm hn hpos
      ((le_mul_pred_iff_int hn).mp (by omega))).ne huniv

/-- Exact integer polynomial form of `γ_{n-1}(𝔸_0)`: `n^2 - 3n + 3` for `2 ≤ m`, `2 ≤ n`. -/
theorem indexPrimitiveDegree_baseTensor_pred_int {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((baseTensor m n).indexPrimitiveDegree (resIdx n ((n : ℤ) - 1)) : ℤ) =
      (n : ℤ) ^ 2 - 3 * (n : ℤ) + 3 := by
  rw [indexPrimitiveDegree_baseTensor_pred hm hn, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]
  ring

/-- For `2 ≤ m`, `2 ≤ n`, and `0 ≤ j ≤ n - 2`, `baseTensor m n` is index-primitive at
`resIdx n j`. -/
theorem isIndexPrimitive_baseTensor_of_le {m n j : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hj : j ≤ n - 2) : (baseTensor m n).IsIndexPrimitive (resIdx n (j : ℤ)) :=
  (Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega : 1 ≤ m) _).mpr
    ⟨isNonneg_baseTensor m n, (n - 1) * (n - 2) + 1 + (n - 1 - j), by omega, by
      rw [reachSet_baseTensor_shift hm hn (Nat.succ_pos _) hj]
      exact reachSet_baseTensor_pred_full hm hn⟩

/-- Exact `j`-primitive degree of `baseTensor m n` for `0 ≤ j ≤ n - 2`:
`γ_j(𝔸_0) = (n - 1)(n - 2) + 1 + (n - 1 - j)`. -/
theorem indexPrimitiveDegree_baseTensor_of_le {m n j : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    (baseTensor m n).indexPrimitiveDegree (resIdx n (j : ℤ)) =
      (n - 1) * (n - 2) + 1 + (n - 1 - j) := by
  have hprim := isIndexPrimitive_baseTensor_of_le hm hn hj
  apply le_antisymm
  · refine Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hprim (by omega) ?_
    rw [reachSet_baseTensor_shift hm hn (Nat.succ_pos _) hj]
    exact reachSet_baseTensor_pred_full hm hn
  · by_contra hlt
    set k := (baseTensor m n).indexPrimitiveDegree (resIdx n (j : ℤ))
    have hk_pos : 0 < k := Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hprim
    have hk_univ : Hypermatrix.reachSet (baseTensor m n) k (resIdx n (j : ℤ)) = Finset.univ :=
      Hypermatrix.reachSet_indexPrimitiveDegree (by omega : 1 ≤ m) hprim
    by_cases hk_small : k ≤ n - 1 - j
    · have hc := congrArg Finset.card hk_univ
      rw [reachSet_baseTensor_small hm hn hj hk_pos hk_small, Finset.card_singleton,
        Finset.card_fin] at hc
      omega
    · set t := k - (n - 1 - j)
      have ht_pos : 1 ≤ t := by omega
      rw [show k = t + (n - 1 - j) by omega,
        reachSet_baseTensor_shift hm hn ht_pos hj] at hk_univ
      exact (reachSet_baseTensor_pred_ssubset_univ hm hn ht_pos
        ((le_mul_pred_iff_int hn).mp (by omega))).ne hk_univ

/-- For `2 ≤ m` and `2 ≤ n`, `baseTensor m n` is primitive. -/
theorem isPrimitive_baseTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (baseTensor m n).IsPrimitive := by
  refine Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix hm (isNonneg_baseTensor m n) ?_
  rw [majorizationMatrix_baseTensor hm]
  exact Matrix.isPrimitive_wielandtMatrix hn

/-- For `2 ≤ m` and `2 ≤ n`, `(baseTensor m n).primitiveDegree = (n - 1)^2 + 1`. -/
theorem primitiveDegree_baseTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (baseTensor m n).primitiveDegree = (n - 1) ^ 2 + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hsq_eq : (n - 1) * (n - 2) + 1 + (n - 1) = (n - 1) ^ 2 + 1 := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    calc (n - 1) * (n - 2) + 1 + (n - 1) = (n - 1) * ((n - 2) + 1) + 1 := by ring
      _ = (n - 1) ^ 2 + 1 := by rw [← hsucc, ← sq]
  rw [primitiveDegree_eq_sup_resIdx hm (isPrimitive_baseTensor hm hn)]
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
  · rw [Finset.mem_range] at hj
    by_cases hj_last : j = n - 1
    · subst hj_last
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, indexPrimitiveDegree_baseTensor_pred hm hn]
      omega
    · rw [indexPrimitiveDegree_baseTensor_of_le hm hn (by omega)]
      omega
  · have h0 := Finset.le_sup
      (f := fun j : ℕ ↦ (baseTensor m n).indexPrimitiveDegree (resIdx n (j : ℤ)))
      (Finset.mem_range.mpr (by omega : 0 < n))
    have hval0 := indexPrimitiveDegree_baseTensor_of_le (j := 0) hm hn (by omega)
    rw [Nat.cast_zero, Nat.sub_zero, hsq_eq] at hval0
    exact hval0 ▸ h0

/-- For `2 ≤ n`, Wielandt's matrix `Matrix.wielandtMatrix n` has primitive index
`(n - 1)^2 + 1`. -/
theorem primitiveIndex_wielandtMatrix_eq {n : ℕ} (hn : 2 ≤ n) :
    (Matrix.wielandtMatrix n).primitiveIndex = (n - 1) ^ 2 + 1 := by
  have hm : 2 ≤ 2 := le_rfl
  rw [← majorizationMatrix_baseTensor (m := 2) hm,
    ← (isMajorizationSupported_baseTensor 2 n).primitiveDegree_eq_majorizationMatrix hm
      (isNonneg_baseTensor 2 n)]
  exact primitiveDegree_baseTensor hm hn

end Papers.arxiv_1408_3457
