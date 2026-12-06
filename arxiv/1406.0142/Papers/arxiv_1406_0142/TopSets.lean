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

public import Papers.arxiv_1406_0142.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Top sets (§2)

* `isTopSet_iff`: an increasing sequence `B` is a top set iff `b_i ≥ 2i` for all `i`
  (1-based), i.e. `2 i + 1 ≤ B i` (0-based). This is the characterization behind the
  ballot-sequence encoding in the proof of Lemma `lem:top-sets`.
* `card_topSets`: **Lemma `lem:top-sets`**, `|B_{n,d}| = C(n,d) - C(n,d-1)` for `d ≤ n/2`.
* `ballot_binomial`: the binomial identity used at the end of that proof.
* `cB`, the constant of Theorem `thm:norms`; `cB_std`: `c_{2,4,…,2d} = 1`; `one_le_cB`.
* `chiB_std`: `χ_{2,4,…,2d} = χ_{1,3,…,2d-1; 2,4,…,2d} = ∏ (x_{2i-1} - x_{2i})`
  (Definition `def:young-basis`).
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_1406_0142

variable {n d : ℕ}

/-- In a top set, `b_i ≥ 2i` (1-based): the `2(i+1)` distinct elements `a_0, …, a_i`,
`b_0, …, b_i` all lie in `[0, b_i]`. -/
theorem IsTopSet.two_mul_add_one_le {B : Fin d → Fin n} (hB : IsTopSet B) (i : Fin d) :
    2 * (i : ℕ) + 1 ≤ B i := by
  obtain ⟨hmono, A, hA, hAB, hlt⟩ := isTopSet_def.mp hB
  rw [seqDisjoint_iff] at hAB
  rw [seqLT_iff] at hlt
  have hdisj : Disjoint ((Iic i).image A) ((Iic i).image B) := by
    rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨j, -, rfl⟩ ⟨k, -, hk⟩
    exact hAB j k hk.symm
  have hsub : (Iic i).image A ∪ (Iic i).image B ⊆ Iic (B i) := by
    intro x hx
    simp only [mem_union, mem_image, mem_Iic] at hx ⊢
    rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (hlt j).le.trans (hmono.monotone hj)
    · exact hmono.monotone hj
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hA,
    card_image_of_injective _ hmono.injective, Fin.card_Iic, Fin.card_Iic] at this
  omega

/-- **Characterization of top sets.** An increasing sequence `B` is a top set iff
`2 i + 1 ≤ B i` for every (0-based) index `i`. -/
theorem isTopSet_iff {B : Fin d → Fin n} :
    IsTopSet B ↔ StrictMono B ∧ ∀ i : Fin d, 2 * (i : ℕ) + 1 ≤ B i := by
  refine ⟨fun h ↦ ⟨(isTopSet_def.mp h).1, h.two_mul_add_one_le⟩, fun ⟨hmono, hle⟩ ↦
    isTopSet_def.mpr ⟨hmono, ?_⟩⟩
  let t : Fin d → Finset (Fin n) := fun i ↦ Iio (B i) \ univ.image B
  have hcard : ∀ m : Fin d, (m : ℕ) + 1 ≤ #(t m) := by
    intro m
    have hsub : Iio (B m) ⊆ t m ∪ (Iio m).image B := by
      intro x hx
      by_cases hxB : x ∈ univ.image B
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hxB
        exact mem_union_right _ (mem_image_of_mem _ (mem_Iio.mpr
          (hmono.lt_iff_lt.mp (mem_Iio.mp hx))))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxB⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_image_le (s := Iio m) (f := B)
    rw [Fin.card_Iio] at h1
    rw [Fin.card_Iio] at h2
    have := hle m
    omega
  have hHall : ∀ s : Finset (Fin d), #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hsm : s ⊆ Iic (s.max' hs) := fun x hx ↦ mem_Iic.mpr (s.le_max' x hx)
    calc #s ≤ #(Iic (s.max' hs)) := card_le_card hsm
      _ = (s.max' hs : ℕ) + 1 := Fin.card_Iic _
      _ ≤ #(t (s.max' hs)) := hcard _
      _ ≤ #(s.biUnion t) := card_le_card (subset_biUnion_of_mem t (s.max'_mem hs))
  obtain ⟨A, hA, hAt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨A, hA, seqDisjoint_iff.mpr fun i j h ↦ ?_, seqLT_iff.mpr fun i ↦ ?_⟩
  · have := (mem_sdiff.mp (hAt i)).2
    exact this (h ▸ mem_image_of_mem _ (mem_univ j))
  · exact mem_Iio.mp (mem_sdiff.mp (hAt i)).1

/-! ### Counting top sets -/

/-- The ballot condition on a finite set `S ⊆ ℕ`: for every `x ∈ S`, at least half of the
numbers `0, …, x` lie outside `S`, i.e. `2 |S ∩ [0, x]| ≤ x + 1`. -/
def IsBallot (S : Finset ℕ) : Prop := ∀ x ∈ S, 2 * #{y ∈ S | y ≤ x} ≤ x + 1

instance (S : Finset ℕ) : Decidable (IsBallot S) :=
  inferInstanceAs (Decidable (∀ x ∈ S, 2 * #{y ∈ S | y ≤ x} ≤ x + 1))

/-- The `d`-subsets of `{0, …, n - 1}` satisfying the ballot condition. -/
def ballotSets (n d : ℕ) : Finset (Finset ℕ) := {S ∈ powersetCard d (range n) | IsBallot S}

theorem mem_ballotSets {S : Finset ℕ} :
    S ∈ ballotSets n d ↔ S ⊆ range n ∧ #S = d ∧ IsBallot S := by
  simp [ballotSets, mem_powersetCard, and_assoc]

theorem card_ballotSets_zero (n : ℕ) : #(ballotSets n 0) = 1 := by
  rw [card_eq_one]
  refine ⟨∅, eq_singleton_iff_unique_mem.mpr ⟨?_, fun S hS ↦ ?_⟩⟩
  · exact mem_ballotSets.mpr ⟨empty_subset _, rfl, fun x hx ↦ absurd hx (notMem_empty x)⟩
  · exact card_eq_zero.mp (mem_ballotSets.mp hS).2.1

theorem ballotSets_eq_empty (h : n < 2 * d) : ballotSets n d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨hSn, hcard, hball⟩ := mem_ballotSets.mp hS
  have hne : S.Nonempty := by
    rw [← card_pos]
    omega
  have hmax := hball _ (S.max'_mem hne)
  have hfilt : ({y ∈ S | y ≤ S.max' hne} : Finset ℕ) = S :=
    filter_true_of_mem fun y hy ↦ S.le_max' y hy
  rw [hfilt, hcard] at hmax
  have := mem_range.mp (hSn (S.max'_mem hne))
  omega

theorem filter_insert_le_of_lt {S : Finset ℕ} {x : ℕ} (hx : x < n) :
    ({y ∈ insert n S | y ≤ x} : Finset ℕ) = {y ∈ S | y ≤ x} := by
  rw [filter_insert]
  split_ifs with h
  · omega
  · rfl

theorem card_ballotSets_succ (n d : ℕ) :
    #(ballotSets (n + 1) (d + 1)) =
      #(ballotSets n (d + 1)) + if 2 * (d + 1) ≤ n + 1 then #(ballotSets n d) else 0 := by
  rw [← card_filter_add_card_filter_not (s := ballotSets (n + 1) (d + 1)) (fun S ↦ n ∉ S)]
  congr 1
  · congr 1
    ext S
    simp only [mem_filter, mem_ballotSets, subset_iff, mem_range]
    constructor
    · rintro ⟨⟨hS, h1, h2⟩, hn⟩
      exact ⟨fun x hx ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp (hS hx)) fun h ↦ hn (h ▸ hx), h1, h2⟩
    · rintro ⟨hS, h1, h2⟩
      exact ⟨⟨fun x hx ↦ (hS hx).trans (Nat.lt_succ_self n), h1, h2⟩, fun h ↦
        (lt_irrefl n (hS h))⟩
  · split_ifs with hnd
    · refine card_nbij' (fun S ↦ S.erase n) (fun S ↦ insert n S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq, not_not, mem_coe, mem_ballotSets] at hS ⊢
        obtain ⟨⟨hSn, hcard, hball⟩, hn⟩ := hS
        refine ⟨fun x hx ↦ ?_, by rw [card_erase_of_mem hn, hcard]; rfl, fun x hx ↦ ?_⟩
        · have h1 := mem_range.mp (hSn (mem_of_mem_erase hx))
          exact mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (ne_of_mem_erase hx))
        · have hxn : x < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp
            (mem_range.mp (hSn (mem_of_mem_erase hx)))) (ne_of_mem_erase hx)
          have := hball x (mem_of_mem_erase hx)
          rwa [← insert_erase hn, filter_insert_le_of_lt hxn] at this
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq, not_not, mem_coe, mem_ballotSets] at hS ⊢
        obtain ⟨hSn, hcard, hball⟩ := hS
        have hnS : n ∉ S := fun h ↦ lt_irrefl n (mem_range.mp (hSn h))
        refine ⟨⟨fun x hx ↦ ?_, by rw [card_insert_of_notMem hnS, hcard], fun x hx ↦ ?_⟩,
          mem_insert_self n S⟩
        · rcases mem_insert.mp hx with rfl | hx
          · exact mem_range.mpr (Nat.lt_succ_self _)
          · exact mem_range.mpr ((mem_range.mp (hSn hx)).trans (Nat.lt_succ_self n))
        · rcases mem_insert.mp hx with rfl | hx
          · have hfilt : ({y ∈ insert x S | y ≤ x} : Finset ℕ) = insert x S :=
              filter_true_of_mem fun y hy ↦ by
                rcases mem_insert.mp hy with rfl | hy
                · exact le_rfl
                · exact (mem_range.mp (hSn hy)).le
            rw [hfilt, card_insert_of_notMem hnS, hcard]
            exact hnd
          · rw [filter_insert_le_of_lt (mem_range.mp (hSn hx))]
            exact hball x hx
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq, not_not] at hS
        exact insert_erase hS.2
      · intro S hS
        simp only [mem_coe, mem_ballotSets] at hS
        exact erase_insert fun h ↦ lt_irrefl n (mem_range.mp (hS.1 h))
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro S hS hn
      rw [not_not] at hn
      obtain ⟨hSn, hcard, hball⟩ := mem_ballotSets.mp hS
      have := hball n hn
      have hfilt : ({y ∈ S | y ≤ n} : Finset ℕ) = S :=
        filter_true_of_mem fun y hy ↦ Nat.lt_succ_iff.mp (mem_range.mp (hSn hy))
      rw [hfilt, hcard] at this
      exact hnd this

/-- The number of ballot sets: `#(ballot sets of size d+1) + C(n, d) = C(n, d+1)` whenever
`2 (d + 1) ≤ n + 1`. -/
theorem card_ballotSets_add_choose (h : 2 * (d + 1) ≤ n + 1) :
    #(ballotSets n (d + 1)) + n.choose d = n.choose (d + 1) := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [card_ballotSets_succ]
    split_ifs with hnd
    · have ih1 := ih hnd
      rw [Nat.choose_succ_succ]
      rcases d with _ | e
      · rw [card_ballotSets_zero]
        simp only [Nat.choose_zero_right, zero_add, Nat.succ_eq_add_one] at ih1 ⊢
        omega
      · have ih2 := ih (d := e) (by omega)
        rw [Nat.choose_succ_succ n e]
        simp only [Nat.succ_eq_add_one] at ih1 ih2 ⊢
        omega
    · have hn : n = 2 * d := by omega
      subst hn
      rw [ballotSets_eq_empty (by omega), card_empty, Nat.choose_symm_half]
      simp

/-- The ballot set `{b_0, …, b_{d-1}}` of an increasing sequence. -/
def toFinset' (B : Fin d → Fin n) : Finset ℕ := univ.image fun i ↦ (B i : ℕ)

theorem filter_toFinset'_le {B : Fin d → Fin n} (hB : StrictMono B) (i : Fin d) :
    #{y ∈ toFinset' B | y ≤ (B i : ℕ)} = (i : ℕ) + 1 := by
  have : ({y ∈ toFinset' B | y ≤ (B i : ℕ)} : Finset ℕ) = (Iic i).image fun j ↦ (B j : ℕ) := by
    ext y
    simp only [toFinset', mem_filter, mem_image, mem_univ, true_and, mem_Iic]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, hB.le_iff_le.mp (Fin.le_iff_val_le_val.mpr hj), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, Fin.le_iff_val_le_val.mp (hB.monotone hj)⟩
  rw [this, card_image_of_injective _ (fun a b h ↦ hB.injective (Fin.ext h)), Fin.card_Iic]

theorem card_toFinset' {B : Fin d → Fin n} (hB : StrictMono B) : #(toFinset' B) = d := by
  rw [toFinset', card_image_of_injective _ (fun a b h ↦ hB.injective (Fin.ext h)), card_univ,
    Fintype.card_fin]

theorem toFinset'_mem_ballotSets {B : Fin d → Fin n} (hB : IsTopSet B) :
    toFinset' B ∈ ballotSets n d := by
  rw [isTopSet_iff] at hB
  refine mem_ballotSets.mpr ⟨fun x hx ↦ ?_, card_toFinset' hB.1, fun x hx ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (B i).2
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [filter_toFinset'_le hB.1]
    have := hB.2 i
    omega

/-- The bijection between top sets of length `d` and ballot sets of size `d`. -/
theorem bijective_toFinset' :
    Function.Bijective fun B : {B : Fin d → Fin n // IsTopSet B} ↦
      (⟨toFinset' B.1, toFinset'_mem_ballotSets B.2⟩ : {S // S ∈ ballotSets n d}) := by
  constructor
  · rintro ⟨B, hB⟩ ⟨B', hB'⟩ h
    simp only [Subtype.mk.injEq] at h
    have hmono : ∀ {C : Fin d → Fin n}, StrictMono C → StrictMono fun i ↦ (C i : ℕ) :=
      fun hC _ _ hij ↦ hC hij
    have e1 := orderEmbOfFin_unique (card_toFinset' (isTopSet_def.mp hB).1)
      (fun i ↦ mem_image_of_mem _ (mem_univ i)) (hmono (isTopSet_def.mp hB).1)
    have e2 := orderEmbOfFin_unique (card_toFinset' (isTopSet_def.mp hB).1)
      (f := fun i ↦ (B' i : ℕ)) (fun i ↦ h ▸ mem_image_of_mem _ (mem_univ i))
      (hmono (isTopSet_def.mp hB').1)
    have e3 : (fun i ↦ (B i : ℕ)) = fun i ↦ (B' i : ℕ) := e1.trans e2.symm
    exact Subtype.ext (funext fun i ↦ Fin.ext (congrFun e3 i))
  · rintro ⟨S, hS⟩
    obtain ⟨hSn, hcard, hball⟩ := mem_ballotSets.mp hS
    let B : Fin d → Fin n := fun i ↦
      ⟨S.orderEmbOfFin hcard i, mem_range.mp (hSn (S.orderEmbOfFin_mem hcard i))⟩
    have hBm : StrictMono B := fun i j hij ↦ (S.orderEmbOfFin hcard).strictMono hij
    have himg : toFinset' B = S := image_orderEmbOfFin_univ S hcard
    refine ⟨⟨B, isTopSet_iff.mpr ⟨hBm, fun i ↦ ?_⟩⟩, Subtype.ext himg⟩
    have := hball _ (S.orderEmbOfFin_mem hcard i)
    have h2 := filter_toFinset'_le hBm i
    rw [himg] at h2
    change 2 * #{y ∈ S | y ≤ (B i : ℕ)} ≤ (B i : ℕ) + 1 at this
    rw [h2] at this
    omega

theorem natCard_topSets (n d : ℕ) :
    Nat.card {B : Fin d → Fin n // IsTopSet B} = #(ballotSets n d) := by
  rw [Nat.card_congr (Equiv.ofBijective _ bijective_toFinset'), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- **Lemma `lem:top-sets`.** For `0 ≤ d ≤ n/2`, the number of top sets of length `d` is
`C(n, d) - C(n, d - 1)`, with the convention `C(n, -1) = 0`. -/
theorem card_topSets (h : 2 * d ≤ n) :
    (Nat.card {B : Fin d → Fin n // IsTopSet B} : ℤ) =
      n.choose d - if d = 0 then 0 else n.choose (d - 1) := by
  rw [natCard_topSets]
  rcases d with _ | e
  · simp [card_ballotSets_zero]
  · have := card_ballotSets_add_choose (n := n) (d := e) (by omega)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-- The binomial identity concluding the proof of Lemma `lem:top-sets`:
`((n - d + 1) - d)/(n + 1) · C(n + 1, d) = C(n, d) - C(n, d - 1)` for `1 ≤ d ≤ n + 1`. -/
theorem ballot_binomial (h : d + 1 ≤ n + 1) :
    ((n - (d + 1) + 1 - (d + 1) : ℚ) / (n + 1)) * ((n + 1).choose (d + 1) : ℚ) =
      n.choose (d + 1) - n.choose d := by
  have h1 : ((n + 1 : ℕ) * n.choose d : ℚ) = (n + 1).choose (d + 1) * (d + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n d
  have h2 : (n.choose (d + 1) * (n + 1 : ℕ) : ℚ) =
      (n + 1).choose (d + 1) * ((n + 1 - (d + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n (d + 1)
  rw [Nat.cast_sub h] at h2
  push_cast at h1 h2
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination h1 - h2

/-! ### The constant `c_B` -/

/-- The constant `c_B = ∏ (b_i - 2(i-1))(b_i - 2(i-1) - 1)/2` of Theorem `thm:norms`
(1-based `b_i = B i + 1` and `i ↦ i + 1`). -/
noncomputable def cB (B : Fin d → Fin n) : ℚ :=
  ∏ i : Fin d, (((B i : ℕ) + 1 - 2 * (i : ℕ) : ℚ) * ((B i : ℕ) - 2 * (i : ℕ) : ℚ) / 2)

/-- For a top set, `c_B = ∏ C(b_i - 2(i-1), 2)` is a positive integer. -/
theorem cB_eq_prod_choose {B : Fin d → Fin n} (hB : IsTopSet B) :
    cB B = ∏ i : Fin d, (((B i : ℕ) + 1 - 2 * (i : ℕ)).choose 2 : ℚ) := by
  refine prod_congr rfl fun i _ ↦ ?_
  have := hB.two_mul_add_one_le i
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem one_le_cB {B : Fin d → Fin n} (hB : IsTopSet B) : 1 ≤ cB B := by
  rw [cB_eq_prod_choose hB]
  have : 1 ≤ ∏ i : Fin d, ((B i : ℕ) + 1 - 2 * (i : ℕ)).choose 2 :=
    one_le_prod fun i _ ↦ Nat.choose_pos (by have := hB.two_mul_add_one_le i; omega)
  exact_mod_cast this

/-- The top set `2, 4, …, 2d` (1-based), i.e. `B i = 2 i + 1` (0-based). -/
def stdTop (h : 2 * d ≤ n) : Fin d → Fin n := fun i ↦ ⟨2 * i + 1, by omega⟩

/-- The sequence `1, 3, …, 2d - 1` (1-based), i.e. `A i = 2 i` (0-based). -/
def stdLow (h : 2 * d ≤ n) : Fin d → Fin n := fun i ↦ ⟨2 * i, by omega⟩

theorem isTopSet_stdTop (h : 2 * d ≤ n) : IsTopSet (stdTop h) :=
  isTopSet_iff.mpr ⟨fun i j hij ↦ by
    rw [Fin.lt_def] at hij ⊢; simp only [stdTop]; omega,
    fun i ↦ le_rfl⟩

/-- **`c_{2,4,…,2d} = 1`** (proof of Theorem `thm:norms`). -/
theorem cB_stdTop (h : 2 * d ≤ n) : cB (stdTop h) = 1 := by
  refine prod_eq_one fun i _ ↦ ?_
  simp only [stdTop]
  push_cast
  ring

/-- The only sequence `A < (2, 4, …, 2d)` is `A = (1, 3, …, 2d - 1)`. -/
theorem lowerSeqs_stdTop (h : 2 * d ≤ n) : lowerSeqs (stdTop h) = {stdLow h} := by
  ext A
  rw [mem_singleton, mem_lowerSeqs]
  constructor
  · rintro ⟨hA, hAB, hlt⟩
    rw [seqDisjoint_iff] at hAB
    rw [seqLT_iff] at hlt
    have key : ∀ k, ∀ i : Fin d, (i : ℕ) = k → (A i : ℕ) = 2 * k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hik
        have hlti : (A i : ℕ) < 2 * k + 1 := by
          have := hlt i
          rw [Fin.lt_def] at this
          simpa [stdTop, hik] using this
        rcases Nat.even_or_odd' (A i : ℕ) with ⟨m, hm | hm⟩
        · rcases Nat.lt_or_ge m k with hmk | hmk
          · have hjd : m < d := by omega
            have := ih m hmk ⟨m, hjd⟩ rfl
            have hij : (⟨m, hjd⟩ : Fin d) = i := hA (Fin.ext (by rw [this, hm]))
            rw [← hij] at hik
            simp only at hik
            omega
          · omega
        · have hjd : m < d := by omega
          exact absurd (Fin.ext (by simp [stdTop, hm])) (hAB i ⟨m, hjd⟩)
    exact funext fun i ↦ Fin.ext (by rw [key i i rfl]; rfl)
  · rintro rfl
    refine ⟨fun i j hij ↦ ?_, seqDisjoint_iff.mpr fun i j hij ↦ ?_, seqLT_iff.mpr fun i ↦ ?_⟩
    · simp only [stdLow, Fin.mk.injEq] at hij
      exact Fin.ext (by omega)
    · simp only [stdLow, stdTop, Fin.mk.injEq] at hij
      omega
    · rw [Fin.lt_def]; simp only [stdLow, stdTop]; omega

/-- `χ_{2,4,…,2d} = ∏ (x_{2i-1} - x_{2i})` (Definition `def:young-basis`, 1-based). -/
theorem chiB_stdTop {R : Type*} [CommRing R] (h : 2 * d ≤ n) :
    (chiB (stdTop h) : MvPolynomial (Fin n) R) =
      ∏ i : Fin d, (X ⟨2 * i, by omega⟩ - X ⟨2 * i + 1, by omega⟩) := by
  rw [chiB_def, lowerSeqs_stdTop, sum_singleton, chiAB_def]
  rfl

end Papers.arxiv_1406_0142
