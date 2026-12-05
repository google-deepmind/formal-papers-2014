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

public import Papers.arxiv_1408_3457.TensorNonPrimitiveBounds

import Mathlib.Tactic.NormNum

/-!
# Middle-Binomial Subset-Chain Hypermatrix and Bounds on `r(m, n)`

Formalization of Proposition 4.8 from Section 4 of `arXiv:1408.3457v1`
(`arXiv:1408.3457`), proved under standard Lean axioms:

1. Construction of `subsetChainTensor m n` enumerating all size-`\lfloor (n - 1)/2 \rfloor`
   subsets of `{1, ..., n - 1}` (`Finset.powersetCard`), nonnegativity, non-primitivity,
   `0`-primitivity, and exact `0`-primitive degree `\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1`
   for `5 ≤ n` and `(n - 1) / 2 + 1 ≤ m`.
2. Sharp two-sided bound
   `\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1 ≤ maxNonPrimDegree m n ≤ 2 ^ n - 1` for all
   `3 ≤ n` and `(n - 1) / 2 + 1 ≤ m`, plus the `n = 2` boundary counterexample.

## Main declarations

* `Papers.arxiv_1408_3457.subsetChainTensor`,
  `Papers.arxiv_1408_3457.subsetChainTensor_def`,
  `Papers.arxiv_1408_3457.isNonneg_subsetChainTensor`,
  `Papers.arxiv_1408_3457.not_isPrimitive_subsetChainTensor`,
  `Papers.arxiv_1408_3457.isIndexPrimitive_subsetChainTensor`,
  `Papers.arxiv_1408_3457.indexPrimitiveDegree_subsetChainTensor`,
  `Papers.arxiv_1408_3457.choose_add_one_le_maxNonPrimDegree_and_le`,
  `Papers.arxiv_1408_3457.not_choose_add_one_le_maxNonPrimDegree_dim_two`

## Source correspondence

* `arXiv:1408.3457v1`, Section 4, `\label{pro48}` (lines 950–1006) -> all declarations above.

## Formalization Notes

* In `\label{pro48}`, `\binom{1}{0} + 1 = 2 > 1 = r(m, 2)` at `n = 2`
  (`not_choose_add_one_le_maxNonPrimDegree_dim_two`), while
  `choose_add_one_le_maxNonPrimDegree_and_le` proves the two-sided bound for all `3 ≤ n` and
  `(n - 1) / 2 + 1 ≤ m`.
-/

public section

namespace Papers.arxiv_1408_3457

/-- Middle-sized subset-chain hypermatrix of order `m` and dimension `n`: enumerating
`Finset.powersetCard ((n - 1) / 2) (Finset.univ.erase ⟨0, _⟩)` via
`Fintype.equivFinOfCardEq`, assigns `1` to `(i, α)` when `(i ∈ S_0 ∧ α = 0)`,
`(i ∈ S_{t + 1} ∧ image α = S_t)`, or `image α = S_{k - 1}`, and `0` otherwise (`0` if `m = 0` or
`n = 0`). -/
noncomputable def subsetChainTensor : (m n : ℕ) → Hypermatrix m (Fin n) ℝ
  | 0, _ => 0
  | d + 1, n => by
    classical
    exact if hn : 1 ≤ n then
      let p : ℕ := (n - 1) / 2
      let k : ℕ := Nat.choose (n - 1) p
      let hk_pos : 0 < k := Nat.choose_pos (Nat.div_le_self (n - 1) 2)
      let hcard : Fintype.card (Finset.powersetCard p
          ((Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩)) = k := by
        rw [Fintype.card_coe, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      let e := (Fintype.equivFinOfCardEq hcard).symm
      let S : Fin k → Finset (Fin n) := fun t ↦ (e t).1
      fun idx ↦
        let i : Fin n := idx 0
        let α : Fin d → Fin n := Fin.tail idx
        let T : Finset (Fin n) := (Finset.univ : Finset (Fin d)).image α
        if (i ∈ S ⟨0, hk_pos⟩ ∧ ∀ s : Fin d, α s = ⟨0, hn⟩) ∨
            (∃ (t : Fin k) (ht : t.val + 1 < k), i ∈ S ⟨t.val + 1, ht⟩ ∧ T = S t) ∨
            T = S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ then 1 else 0
    else 0

/-- Definitional expansion of `subsetChainTensor`. -/
theorem subsetChainTensor_def (m n : ℕ) :
    subsetChainTensor m n = match m with
      | 0 => 0
      | d + 1 => by
        classical
        exact if hn : 1 ≤ n then
          let p : ℕ := (n - 1) / 2
          let k : ℕ := Nat.choose (n - 1) p
          let hk_pos : 0 < k := Nat.choose_pos (Nat.div_le_self (n - 1) 2)
          let hcard : Fintype.card (Finset.powersetCard p
              ((Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩)) = k := by
            rw [Fintype.card_coe, Finset.card_powersetCard,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          let e := (Fintype.equivFinOfCardEq hcard).symm
          let S : Fin k → Finset (Fin n) := fun t ↦ (e t).1
          fun idx ↦
            let i : Fin n := idx 0
            let α : Fin d → Fin n := Fin.tail idx
            let T : Finset (Fin n) := (Finset.univ : Finset (Fin d)).image α
            if (i ∈ S ⟨0, hk_pos⟩ ∧ ∀ s : Fin d, α s = ⟨0, hn⟩) ∨
                (∃ (t : Fin k) (ht : t.val + 1 < k), i ∈ S ⟨t.val + 1, ht⟩ ∧ T = S t) ∨
                T = S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ then 1 else 0
        else 0 := by
  cases m <;> rfl

/-- `subsetChainTensor m n` is entrywise nonnegative for all `m, n`. -/
theorem isNonneg_subsetChainTensor (m n : ℕ) : (subsetChainTensor m n).IsNonneg := by
  cases m with
  | zero => exact Hypermatrix.isNonneg_zero
  | succ d =>
    rw [subsetChainTensor_def]
    dsimp only
    split_ifs with hn
    · intro _
      dsimp only
      split_ifs <;> norm_num
    · exact Hypermatrix.isNonneg_zero

private lemma mem_supportStep_succ_fin {d n : ℕ} (A : Hypermatrix (d + 1) (Fin n) ℝ)
    (S : Finset (Fin n)) (u : Fin n) :
    u ∈ Hypermatrix.supportStep A S ↔
      ∃ α : Fin d → Fin n, (∀ p : Fin d, α p ∈ S) ∧ 0 < A (Fin.cons u α) := by
  simpa using Hypermatrix.mem_supportStep_iff_cons (Nat.succ_pos d) A S u

private lemma exists_surj_tail {d n : ℕ} {X : Finset (Fin n)} (hne : X.Nonempty)
    (hcard : X.card ≤ d) :
    ∃ α : Fin d → Fin n, (Finset.univ : Finset (Fin d)).image α = X := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let e : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  refine ⟨fun s ↦ if hs : s.val < X.card then (e ⟨s.val, hs⟩).1 else x₀, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    split_ifs with hs
    exacts [(e ⟨s.val, hs⟩).2, hx₀]
  · intro hx
    let r : Fin X.card := e.symm ⟨x, hx⟩
    refine ⟨⟨r.val, lt_of_lt_of_le r.isLt hcard⟩, ?_⟩
    simp only [r.isLt, ↓reduceDIte, Fin.eta]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

private lemma card_powersetCard_erase_zero {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Finset.powersetCard ((n - 1) / 2)
      ((Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩)) = Nat.choose (n - 1) ((n - 1) / 2) := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin]

/-- For `5 ≤ n` and `(n - 1) / 2 + 1 ≤ m`, `subsetChainTensor m n` is not primitive. -/
theorem not_isPrimitive_subsetChainTensor {m n : ℕ} (hn : 5 ≤ n) (hm : (n - 1) / 2 + 1 ≤ m) :
    ¬ (subsetChainTensor m n).IsPrimitive := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hd_pos : 1 ≤ d := by omega
  have hp2 : 2 ≤ (n - 1) / 2 := by omega
  have hn1 : 1 ≤ n := by omega
  intro hprim
  obtain ⟨i, -, hpos⟩ :=
    exists_ne_majorizationMatrix_pos_fin (by omega) (by omega) hprim ⟨1, by omega⟩
  rw [Hypermatrix.majorizationMatrix_succ_apply, subsetChainTensor_def] at hpos
  dsimp only at hpos
  simp only [hn1, ↓reduceDIte, Fin.cons_zero, Fin.tail_cons] at hpos
  split_ifs at hpos with hcond
  · have himg :
        ((Finset.univ : Finset (Fin d)).image fun _ : Fin d ↦ (⟨1, by omega⟩ : Fin n)) =
          {⟨1, by omega⟩} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun hx ↦ ⟨⟨0, hd_pos⟩, hx.symm⟩⟩
    rcases hcond with ⟨-, hall⟩ | ⟨t, -, -, hT⟩ | hT
    · exact absurd (congrArg Fin.val (hall ⟨0, hd_pos⟩)) (by norm_num)
    · have hcard := (Finset.mem_powersetCard.mp
        (((Fintype.equivFinOfCardEq (card_powersetCard_erase_zero hn1)).symm t).2)).2
      rw [← hT, himg, Finset.card_singleton] at hcard
      omega
    · set k := Nat.choose (n - 1) ((n - 1) / 2)
      have hk_pos : 0 < k := Nat.choose_pos (Nat.div_le_self (n - 1) 2)
      have hcard := (Finset.mem_powersetCard.mp
        (((Fintype.equivFinOfCardEq (card_powersetCard_erase_zero hn1)).symm
          ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).2)).2
      rw [← hT, himg, Finset.card_singleton] at hcard
      omega
  · exact absurd hpos (lt_irrefl 0)

private lemma reachSet_subsetChainTensor_aux {m n : ℕ} (hn : 5 ≤ n)
    (hm : (n - 1) / 2 + 1 ≤ m) :
    let hn1 : 1 ≤ n := by omega
    let p : ℕ := (n - 1) / 2
    let k : ℕ := Nat.choose (n - 1) p
    let e := (Fintype.equivFinOfCardEq (card_powersetCard_erase_zero hn1)).symm
    let S : Fin k → Finset (Fin n) := fun t ↦ (e t).1
    (∀ (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k),
      Hypermatrix.reachSet (subsetChainTensor m n) l ⟨0, hn1⟩ = S ⟨l - 1, by omega⟩) ∧
      Hypermatrix.reachSet (subsetChainTensor m n) (k + 1) ⟨0, hn1⟩ = Finset.univ := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hd_ge : (n - 1) / 2 ≤ d := by omega
  have hp2 : 2 ≤ (n - 1) / 2 := by omega
  have hn1 : 1 ≤ n := by omega
  set p : ℕ := (n - 1) / 2
  set k : ℕ := Nat.choose (n - 1) p
  have hk_pos : 0 < k := Nat.choose_pos (Nat.div_le_self (n - 1) 2)
  let e := (Fintype.equivFinOfCardEq (card_powersetCard_erase_zero hn1)).symm
  let S : Fin k → Finset (Fin n) := fun t ↦ (e t).1
  have hS_inj : Function.Injective S := fun _ _ hab ↦ e.injective (Subtype.ext hab)
  have hS_prop : ∀ t : Fin k, ⟨0, hn1⟩ ∉ S t ∧ (S t).card = p := fun t ↦ by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (e t).2
    exact ⟨fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl, hcard⟩
  have hA_cons : ∀ (i : Fin n) (α : Fin d → Fin n),
      subsetChainTensor (d + 1) n (Fin.cons i α) =
        if (i ∈ S ⟨0, hk_pos⟩ ∧ ∀ s : Fin d, α s = ⟨0, hn1⟩) ∨
            (∃ (t : Fin k) (ht : t.val + 1 < k),
              i ∈ S ⟨t.val + 1, ht⟩ ∧ (Finset.univ : Finset (Fin d)).image α = S t) ∨
            (Finset.univ : Finset (Fin d)).image α = S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
        then 1 else 0 := fun i α ↦ by
    rw [subsetChainTensor_def]
    dsimp only
    simp only [hn1, ↓reduceDIte, Fin.cons_zero, Fin.tail_cons]
    rfl
  have hstep_St : ∀ (t : Fin k) (ht : t.val + 1 < k),
      Hypermatrix.supportStep (subsetChainTensor (d + 1) n) (S t) = S ⟨t.val + 1, ht⟩ :=
    fun t ht ↦ by
      ext i
      rw [mem_supportStep_succ_fin]
      constructor
      · rintro ⟨α, hα, hpos⟩
        rw [hA_cons] at hpos
        have himg_sub : (Finset.univ : Finset (Fin d)).image α ⊆ S t := by
          rintro x hx
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
          exact hα s
        split_ifs at hpos with hcond
        · rcases hcond with ⟨-, hall⟩ | ⟨t', ht', hi', hT⟩ | hT
          · exact absurd (hall ⟨0, by omega⟩ ▸ hα ⟨0, by omega⟩) (hS_prop t).1
          · have hSt_eq : S t' = S t := Finset.eq_of_subset_of_card_le (hT ▸ himg_sub)
              (by rw [(hS_prop t).2, (hS_prop t').2])
            obtain rfl : t' = t := hS_inj hSt_eq
            exact hi'
          · have hSt_eq : S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ = S t :=
              Finset.eq_of_subset_of_card_le (hT ▸ himg_sub)
                (by rw [(hS_prop t).2, (hS_prop _).2])
            have ht_eq := congrArg Fin.val (hS_inj hSt_eq)
            dsimp at ht_eq
            omega
        · exact absurd hpos (lt_irrefl 0)
      · intro hi
        have hne : (S t).Nonempty := Finset.card_pos.mp (by rw [(hS_prop t).2]; omega)
        have hle_d : (S t).card ≤ d := (hS_prop t).2.le.trans hd_ge
        obtain ⟨α, hα_img⟩ := exists_surj_tail (d := d) hne hle_d
        refine ⟨α, fun s ↦ hα_img ▸ Finset.mem_image_of_mem α (Finset.mem_univ s), ?_⟩
        rw [hA_cons]
        have hcond : (i ∈ S ⟨0, hk_pos⟩ ∧ ∀ s : Fin d, α s = ⟨0, hn1⟩) ∨
            (∃ (t' : Fin k) (ht' : t'.val + 1 < k),
              i ∈ S ⟨t'.val + 1, ht'⟩ ∧ (Finset.univ : Finset (Fin d)).image α = S t') ∨
            (Finset.univ : Finset (Fin d)).image α =
              S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ :=
          Or.inr (Or.inl ⟨t, ht, hi, hα_img⟩)
        split_ifs
        exact zero_lt_one
  have hstep_last :
      Hypermatrix.supportStep (subsetChainTensor (d + 1) n)
          (S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
    let t_last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    have hne : (S t_last).Nonempty := Finset.card_pos.mp (by rw [(hS_prop t_last).2]; omega)
    have hle_d : (S t_last).card ≤ d := (hS_prop t_last).2.le.trans hd_ge
    obtain ⟨α, hα_img⟩ := exists_surj_tail (d := d) hne hle_d
    rw [mem_supportStep_succ_fin]
    refine ⟨α, fun s ↦ hα_img ▸ Finset.mem_image_of_mem α (Finset.mem_univ s), ?_⟩
    have hcond_last : (i ∈ S ⟨0, hk_pos⟩ ∧ ∀ s : Fin d, α s = ⟨0, hn1⟩) ∨
        (∃ (t' : Fin k) (ht' : t'.val + 1 < k),
          i ∈ S ⟨t'.val + 1, ht'⟩ ∧ (Finset.univ : Finset (Fin d)).image α = S t') ∨
        (Finset.univ : Finset (Fin d)).image α = S ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ :=
      Or.inr (Or.inr hα_img)
    rw [hA_cons]
    split_ifs
    exact zero_lt_one
  have hreach : ∀ (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k),
      Hypermatrix.reachSet (subsetChainTensor (d + 1) n) l ⟨0, hn1⟩ = S ⟨l - 1, by omega⟩ := by
    intro l hl1
    induction l, hl1 using Nat.le_induction with
    | base =>
      intro _
      ext i
      rw [Hypermatrix.mem_reachSet_one_iff (by omega), Hypermatrix.majorizationMatrix_succ_apply,
        hA_cons]
      have himg0 :
          ((Finset.univ : Finset (Fin d)).image fun _ : Fin d ↦ (⟨0, hn1⟩ : Fin n)) =
            {⟨0, hn1⟩} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun hx ↦ ⟨⟨0, by omega⟩, hx.symm⟩⟩
      constructor
      · intro hpos
        split_ifs at hpos with hcond
        · rcases hcond with ⟨hi, -⟩ | ⟨t, -, -, hT⟩ | hT
          · simpa using hi
          · have hcard := (hS_prop t).2
            rw [← hT, himg0, Finset.card_singleton] at hcard
            omega
          · have hcard := (hS_prop ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).2
            rw [← hT, himg0, Finset.card_singleton] at hcard
            omega
        · exact absurd hpos (lt_irrefl 0)
      · intro hi
        have hi' : i ∈ S ⟨0, hk_pos⟩ := by simpa using hi
        split_ifs with hc
        exacts [zero_lt_one, absurd (Or.inl ⟨hi', fun _ ↦ rfl⟩) hc]
    | succ l _ ih =>
      intro hl_succ
      rw [Hypermatrix.reachSet_succ, ih (by omega),
        hstep_St ⟨l - 1, by omega⟩ (by dsimp; omega)]
      exact congrArg S (Fin.ext (by dsimp; omega))
  refine ⟨hreach, ?_⟩
  rw [Hypermatrix.reachSet_succ, hreach k hk_pos le_rfl]
  exact hstep_last

/-- For `5 ≤ n` and `(n - 1) / 2 + 1 ≤ m`, `subsetChainTensor m n` is `0`-primitive. -/
theorem isIndexPrimitive_subsetChainTensor {m n : ℕ} (hn : 5 ≤ n) (hm : (n - 1) / 2 + 1 ≤ m) :
    (subsetChainTensor m n).IsIndexPrimitive ⟨0, by omega⟩ := by
  obtain ⟨-, huniv⟩ := reachSet_subsetChainTensor_aux hn hm
  exact (Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega) _).mpr
    ⟨isNonneg_subsetChainTensor m n, Nat.choose (n - 1) ((n - 1) / 2) + 1, Nat.succ_pos _, huniv⟩

/-- For `5 ≤ n` and `(n - 1) / 2 + 1 ≤ m`, `subsetChainTensor m n` has `0`-primitive degree
`\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1`. -/
theorem indexPrimitiveDegree_subsetChainTensor {m n : ℕ} (hn : 5 ≤ n)
    (hm : (n - 1) / 2 + 1 ≤ m) :
    (subsetChainTensor m n).indexPrimitiveDegree ⟨0, by omega⟩ =
      Nat.choose (n - 1) ((n - 1) / 2) + 1 := by
  obtain ⟨hreach, huniv⟩ := reachSet_subsetChainTensor_aux hn hm
  have hj := isIndexPrimitive_subsetChainTensor hn hm
  apply le_antisymm
  · exact Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj
      (Nat.succ_pos _) huniv
  · by_contra hlt
    set l := (subsetChainTensor m n).indexPrimitiveDegree ⟨0, by omega⟩
    have hl_pos : 0 < l := Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hj
    have hl_univ : Hypermatrix.reachSet (subsetChainTensor m n) l ⟨0, by omega⟩ = Finset.univ :=
      Hypermatrix.reachSet_indexPrimitiveDegree (by omega) hj
    have hSl := hreach l hl_pos (by omega)
    rw [hl_univ] at hSl
    have hn1 : 1 ≤ n := by omega
    let e := (Fintype.equivFinOfCardEq (card_powersetCard_erase_zero hn1)).symm
    have hcard := (Finset.mem_powersetCard.mp (e ⟨l - 1, by omega⟩).2).2
    have hc := congrArg Finset.card hSl
    rw [Finset.card_fin] at hc
    change n = ((e ⟨l - 1, _⟩).1).card at hc
    omega

/-- **Middle-binomial and power-set bounds on `maxNonPrimDegree`**: for `3 ≤ n` and
`(n - 1) / 2 + 1 ≤ m`,
`\binom{n - 1}{\lfloor (n - 1)/2 \rfloor} + 1 ≤ maxNonPrimDegree m n ≤ 2 ^ n - 1`. -/
theorem choose_add_one_le_maxNonPrimDegree_and_le {m n : ℕ} (hn : 3 ≤ n)
    (hm : (n - 1) / 2 + 1 ≤ m) :
    Nat.choose (n - 1) ((n - 1) / 2) + 1 ≤ maxNonPrimDegree m n ∧
      maxNonPrimDegree m n ≤ 2 ^ n - 1 := by
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  refine ⟨?_, maxNonPrimDegree_le_two_pow_sub_one hm2 hn2⟩
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | hn5
  · have hmono := maxNonPrimDegree_mono (le_refl 2) hm2 (by decide : 2 ≤ 3)
    rw [maxNonPrimDegree_two (by decide : 3 ≤ 3)] at hmono
    exact (by decide : Nat.choose (3 - 1) ((3 - 1) / 2) + 1 ≤ (3 - 2) ^ 2 + 2).trans hmono
  · have hmono := maxNonPrimDegree_mono (le_refl 2) hm2 (by decide : 2 ≤ 4)
    rw [maxNonPrimDegree_two (by decide : 3 ≤ 4)] at hmono
    exact (by decide : Nat.choose (4 - 1) ((4 - 1) / 2) + 1 ≤ (4 - 2) ^ 2 + 2).trans hmono
  · refine (isGreatest_nonPrimDegreeSet hm2 hn2).2 ?_
    rw [mem_nonPrimDegreeSet]
    exact ⟨subsetChainTensor m n, isNonneg_subsetChainTensor m n,
      not_isPrimitive_subsetChainTensor hn5 hm, ⟨0, by omega⟩,
      isIndexPrimitive_subsetChainTensor hn5 hm, indexPrimitiveDegree_subsetChainTensor hn5 hm⟩

/-- Boundary witness at `n = 2`: for `2 ≤ m`,
`\binom{2 - 1}{\lfloor (2 - 1)/2 \rfloor} + 1 = 2 > 1 = maxNonPrimDegree m 2`. -/
theorem not_choose_add_one_le_maxNonPrimDegree_dim_two {m : ℕ} (hm : 2 ≤ m) :
    ¬ (Nat.choose (2 - 1) ((2 - 1) / 2) + 1 ≤ maxNonPrimDegree m 2) := by
  rw [maxNonPrimDegree_eq_one_of_dim_two hm]
  decide

end Papers.arxiv_1408_3457
