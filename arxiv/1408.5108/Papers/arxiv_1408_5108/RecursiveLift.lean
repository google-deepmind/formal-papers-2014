module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Houston, "Tackling the Minimal
   Superpermutation Problem", arXiv:1408.5108, https://arxiv.org/abs/1408.5108v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Rotate
public import Papers.arxiv_1408_5108.Overlap

/-!
# Recursive Superpermutation Lifting and Palindromic Construction

Houston's recursive cyclic-shift lifting construction, overlap-tightness, injectivity, palindromic
superpermutations, and worked examples for Robin Houston, *Tackling the Minimal Superpermutation
Problem* (`arXiv:1408.5108v1`, `866.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `shiftPerm`, `recursiveLift`, `isSuperpermutation_recursiveLift`, `length_recursiveLift_eq`,
  `length_recursiveLift_le`, `length_recursiveLift_eq_of_isOverlapTight`,
  `count_perm_recursiveLift_eq_one`, `orderedPerms_recursiveLift`, `isOverlapTight_recursiveLift`,
  `recursiveLift_reverse`, `orderedPerms_eq_of_recursiveLift_eq`,
  `recursiveLift_inj_of_isOverlapTight`, `recursiveLift_reverse_ne_of_reverse_ne`.
- `palindromicSuperperm`, `ashlockTillotson_upper_bound`, `example_two_to_three`,
  `palindromicSuperperm_one_eq` .. `palindromicSuperperm_five_eq`,
  `length_recursiveLift_counterexample`.

## Source correspondence

- `866.tex` Section 1 (`section:msp`), L20–36 and Section 3 (`section:short`), L68: `shiftPerm`,
  `recursiveLift`, `isSuperpermutation_recursiveLift`, `length_recursiveLift_le`,
  `length_recursiveLift_eq_of_isOverlapTight`, `palindromicSuperperm`, `example_two_to_three`,
  `ashlockTillotson_upper_bound`, `palindromicSuperperm_one_eq` .. `palindromicSuperperm_five_eq`.

## Formalization notes

- In `866.tex` Section 1, L22, lifting a length-`k` superpermutation on `n - 1` symbols is stated
  to give length `k + n !`; in general `length_recursiveLift_le` gives `≤ w.length + (n + 1)!` with
  equality under `IsOverlapTight`, while the palindromic, multiplicity-one superpermutation
  `[0, 1, 1, 0] : List (Fin 2)` (`1221`, length `4`) lifts to `palindromicSuperperm 3` of length
  `9 < 4 + 3! = 10` (`length_recursiveLift_counterexample`).
-/

public section

namespace Papers.arxiv_1408_5108

open scoped List Nat

/-! ### 1. Cyclic-Shift Expansion and Recursive Lifting -/

/-- Expand `s : List (Fin n)` into the `n + 1` cyclic left-shifts of
`s.map Fin.castSucc ++ [Fin.last n]`. -/
@[expose] def shiftPerm {n : ℕ} (s : List (Fin n)) : List (List (Fin (n + 1))) :=
  (List.range (n + 1)).map (s.map Fin.castSucc ++ [Fin.last n]).rotate

theorem shiftPerm_def {n : ℕ} : (shiftPerm (n := n)) =
    fun s ↦ (List.range (n + 1)).map (s.map Fin.castSucc ++ [Fin.last n]).rotate := rfl

@[simp] theorem shiftPerm_apply {n : ℕ} (s : List (Fin n)) :
    shiftPerm s = (List.range (n + 1)).map (s.map Fin.castSucc ++ [Fin.last n]).rotate := rfl

/-- Lift a word on `Fin n` to `Fin (n + 1)` by expanding `orderedPerms n w` via `shiftPerm` and
collapsing adjacent overlaps. -/
@[expose] def recursiveLift {n : ℕ} (w : List (Fin n)) : List (Fin (n + 1)) :=
  collapseOverlap ((orderedPerms n w).flatMap shiftPerm)

theorem recursiveLift_def {n : ℕ} :
    (recursiveLift (n := n)) = fun w ↦ collapseOverlap ((orderedPerms n w).flatMap shiftPerm) := rfl

@[simp] theorem recursiveLift_apply {n : ℕ} (w : List (Fin n)) :
    recursiveLift w = collapseOverlap ((orderedPerms n w).flatMap shiftPerm) := rfl

private theorem take_eq_of_prefix {α : Type*} {p l : List α} (h : p <+: l) :
    l.take p.length = p := by rcases h with ⟨_, rfl⟩; simp
private theorem pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.Pairwise S
  | [], _, _ => .nil
  | a :: _, h, himp => List.pairwise_cons.mpr
    ⟨fun b hb ↦ himp a (by simp) b (by simp [hb]) ((List.pairwise_cons.mp h).1 b hb),
      pairwise_imp_of_mem (List.pairwise_cons.mp h).2
        fun u hu v hv ↦ himp u (by simp [hu]) v (by simp [hv])⟩
private theorem eq_of_perm_of_pairwise_lt {α : Type*} {f : α → ℕ} :
    ∀ {l₁ l₂ : List α}, l₁ ~ l₂ → l₁.Pairwise (fun a b ↦ f a < f b) →
      l₂.Pairwise (fun a b ↦ f a < f b) → l₁ = l₂
  | [], _, hp, _, _ => hp.nil_eq
  | _ :: _, [], hp, _, _ => by simp at hp
  | a :: _, b :: _, hp, h₁, h₂ => by
    have hab : a = b := by
      by_contra hne
      have := (List.pairwise_cons.mp h₁).1 b
        (by simpa [Ne.symm hne] using hp.symm.subset (a := b) (by simp))
      have := (List.pairwise_cons.mp h₂).1 a (by simpa [hne] using hp.subset (a := a) (by simp))
      omega
    exact hab ▸ congrArg (a :: ·) (eq_of_perm_of_pairwise_lt ((List.perm_cons a).mp (hab ▸ hp))
      (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2)

private theorem not_mem_castSucc {n : ℕ} (s : List (Fin n)) :
    Fin.last n ∉ s.map Fin.castSucc := fun hm ↦ by
  rcases List.mem_map.mp hm with ⟨a, _, ha⟩; exact (Nat.ne_of_lt a.isLt) (congrArg Fin.val ha)
private theorem nodup_castSucc_snoc {n : ℕ} {s : List (Fin n)} (hs : s.Nodup) :
    (s.map Fin.castSucc ++ [Fin.last n]).Nodup :=
  List.nodup_append.mpr ⟨hs.map (Fin.castSucc_injective n), List.nodup_singleton _,
    fun _ ha _ hb he ↦ by
      rcases List.mem_singleton.mp hb with rfl; subst he; exact not_mem_castSucc s ha⟩
private theorem isPermList_of_mem_shiftPerm {n : ℕ} {s : List (Fin n)} {q : List (Fin (n + 1))}
    (hs : IsPermList s) (hq : q ∈ shiftPerm s) : IsPermList q := by
  rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
  exact (isPermList_iff _).mpr
    ⟨List.nodup_rotate.mpr (nodup_castSucc_snoc hs.nodup), by simp [hs.length_fin]⟩
private theorem rotate_castSucc_snoc {n : ℕ} {s : List (Fin n)} (hs : s.length = n)
    {j : ℕ} (hj : j ≤ n) :
    (s.map Fin.castSucc ++ [Fin.last n]).rotate j =
      (s.map Fin.castSucc).drop j ++ [Fin.last n] ++ (s.map Fin.castSucc).take j := by
  rw [List.rotate_eq_drop_append_take (by simp [hs]; omega),
    List.drop_append_of_le_length (by simp [hs]; omega),
    List.take_append_of_le_length (by simp [hs]; omega), List.append_assoc]
private theorem snoc_eq_rotate_last {n : ℕ} {s : List (Fin n)} (hs : s.length = n) :
    [Fin.last n] ++ s.map Fin.castSucc = (s.map Fin.castSucc ++ [Fin.last n]).rotate n := by
  rw [rotate_castSucc_snoc hs (le_refl n), List.drop_of_length_le (by simp [hs]),
    List.take_of_length_le (by simp [hs])]; simp

private theorem maxOverlap_rotate_succ {α : Type*} [DecidableEq α] {m : ℕ} {t : List α}
    (ht : t.Nodup) (hlen : t.length = m + 1) {j : ℕ} (hj : j < m) :
    maxOverlap (t.rotate j) (t.rotate (j + 1)) = m := by
  have hne : t.rotate j ≠ t.rotate (j + 1) := fun heq ↦ by
    have hmod := ht.rotate_congr (by intro h; simp [h] at hlen) j (j + 1) heq
    rw [hlen, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hlt : maxOverlap (t.rotate j) (t.rotate (j + 1)) < m + 1 := by
    simpa [hlen] using maxOverlap_lt_of_ne (by simp [hlen]) hne
  have hrot : t.rotate (j + 1) = (t.rotate j).drop 1 ++ (t.rotate j).take 1 := by
    rw [← List.rotate_rotate, List.rotate_eq_drop_append_take (by simp [hlen])]
  have hge : m ≤ maxOverlap (t.rotate j) (t.rotate (j + 1)) := by
    refine le_maxOverlap (by simp [hlen]) ?_
    rw [List.length_rotate, hlen, show m + 1 - m = 1 by omega, hrot,
      List.take_left' (by simp [hlen])]
  omega
private theorem collapseOverlap_rotate_range {α : Type*} {m : ℕ} (t : List α) [DecidableEq α]
    (ht : t.Nodup) (hlen : t.length = m + 1) :
    ∀ k ≤ m, collapseOverlap ((List.range (k + 1)).map t.rotate) = t ++ t.take k
  | 0, _ => by simp
  | j + 1, hk => by
    have hA_ne : ((List.range (j + 1)).map t.rotate) ≠ [] := by simp
    have hunifA : ∀ x ∈ (List.range (j + 1)).map t.rotate, x.length = m + 1 :=
      fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp [hlen]
    rw [List.range_succ, List.map_append, List.map_singleton,
      collapseOverlap_append hA_ne (by simp) hunifA (by simp [hlen]),
      collapseOverlap_rotate_range t ht hlen j (by omega)]
    have hpre : (t ++ t.take j).length = m + 1 + j := by
      rw [List.length_append, hlen, List.length_take_of_le (by rw [hlen]; omega)]
    have hlast : ((List.range (j + 1)).map t.rotate).getLast hA_ne = t.rotate j := by
      simp [List.range_succ]
    rw [hlast, List.head_cons, maxOverlap_rotate_succ ht hlen (by omega),
      collapseOverlap_singleton, hpre, show m + 1 + j - m = j + 1 by omega,
      List.take_append_of_le_length (by rw [hlen]; omega),
      List.rotate_eq_drop_append_take (by rw [hlen]; omega), ← List.append_assoc,
      List.take_append_drop]
private theorem collapseOverlap_shiftPerm {n : ℕ} {s : List (Fin n)}
    (hs : s.Nodup) (hlen : s.length = n) :
    collapseOverlap (shiftPerm s) = s.map Fin.castSucc ++ [Fin.last n] ++ s.map Fin.castSucc := by
  rw [shiftPerm, collapseOverlap_rotate_range _ (nodup_castSucc_snoc hs) (by simp [hlen]) n
    (le_refl n), List.take_append_of_le_length (by simp [hlen]),
    List.take_of_length_le (by simp [hlen])]
private theorem maxOverlap_shiftPerm_boundary {n : ℕ} {s₁ s₂ : List (Fin n)}
    (h₁ : s₁.length = n) (h₂ : s₂.length = n) (hne : s₁ ≠ s₂) :
    maxOverlap ([Fin.last n] ++ s₁.map Fin.castSucc)
      (s₂.map Fin.castSucc ++ [Fin.last n]) = maxOverlap s₁ s₂ := by
  set a := [Fin.last n] ++ s₁.map Fin.castSucc
  set b := s₂.map Fin.castSucc ++ [Fin.last n] with hb_def
  have ha_len : a.length = n + 1 := by simp [a, h₁]
  have hb_len : b.length = n + 1 := by simp [b, h₂]
  have hab_ne : a ≠ b := fun heq ↦ by
    cases s₂ with
    | nil => exact hne (by rw [List.eq_nil_of_length_eq_zero (h₁.trans h₂.symm)])
    | cons y _ =>
      have h0 := congrArg (·[0]?) heq; simp [a, b] at h0
      exact absurd (congrArg Fin.val h0.symm) (Nat.ne_of_lt y.isLt)
  have hlt := lt_of_lt_of_eq (maxOverlap_lt_of_ne (by rw [ha_len, hb_len]) hab_ne) ha_len
  have hiff : ∀ k ≤ n, a.drop (n + 1 - k) = b.take k ↔ s₁.drop (n - k) = s₂.take k := fun k hk ↦ by
    rw [show a.drop (n + 1 - k) = (s₁.drop (n - k)).map Fin.castSucc by
        simp [a, show n + 1 - k = (n - k) + 1 by omega, List.drop_succ_cons, List.map_drop],
      show b.take k = (s₂.take k).map Fin.castSucc by
        rw [hb_def, List.take_append_of_le_length (by simp [h₂, hk]), List.map_take],
      (List.map_injective_iff.mpr (Fin.castSucc_injective n)).eq_iff]
  have hmo₁ := maxOverlap_le_left s₁ s₂
  refine le_antisymm (le_maxOverlap (by rw [h₁, h₂, min_self]; omega) ?_)
    (le_maxOverlap (by rw [ha_len, hb_len, min_self]; omega) ?_)
  · rw [h₁, ← (hiff _ (by omega)).mp]; simpa [ha_len] using drop_sub_maxOverlap_eq_take a b
  · rw [ha_len, (hiff _ (by omega)).mpr]; simpa [h₁] using drop_sub_maxOverlap_eq_take s₁ s₂
private theorem shiftPerm_getLast {n : ℕ} {s : List (Fin n)} (hlen : s.length = n)
    (h : shiftPerm s ≠ []) : (shiftPerm s).getLast h = [Fin.last n] ++ s.map Fin.castSucc := by
  simp [shiftPerm, List.range_succ, ← snoc_eq_rotate_last hlen]
private theorem flatMap_shiftPerm_head {n : ℕ} (s : List (Fin n)) (rest : List (List (Fin n)))
    (h : (s :: rest).flatMap shiftPerm ≠ []) :
    ((s :: rest).flatMap shiftPerm).head h = s.map Fin.castSucc ++ [Fin.last n] :=
  Option.some.inj
    ((List.head?_eq_some_head h).symm.trans (by simp [shiftPerm, List.range_succ_eq_map]))
private theorem flatMap_shiftPerm_getLast_cons {n : ℕ} (s₀ : List (Fin n))
    (rest : List (List (Fin n))) (h : (s₀ :: rest).flatMap shiftPerm ≠ [])
    (h₁ : rest.flatMap shiftPerm ≠ []) :
    ((s₀ :: rest).flatMap shiftPerm).getLast h = (rest.flatMap shiftPerm).getLast h₁ := by
  have h0 : ((s₀ :: rest).flatMap shiftPerm).getLast? = (rest.flatMap shiftPerm).getLast? := by
    rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ h₁]
  exact Option.some.inj
    ((List.getLast?_eq_some_getLast h).symm.trans (h0.trans (List.getLast?_eq_some_getLast h₁)))
private theorem unif_shiftPerm {n : ℕ} (P : List (List (Fin n)))
    (hP : ∀ s ∈ P, s.length = n) : ∀ x ∈ P.flatMap shiftPerm, x.length = n + 1 := by
  intro x hx; simp only [List.mem_flatMap, shiftPerm, List.mem_map] at hx
  rcases hx with ⟨s, hs, _, _, rfl⟩; simp [hP s hs]

private theorem collapseOverlap_flatMap_shiftPerm_cons_cons {n : ℕ}
    (s₀ s₁ : List (Fin n)) (rest : List (List (Fin n)))
    (hnd : (s₀ :: s₁ :: rest).Nodup) (hperm : ∀ s ∈ s₀ :: s₁ :: rest, IsPermList s) :
    collapseOverlap ((s₀ :: s₁ :: rest).flatMap shiftPerm) =
      (s₀.map Fin.castSucc ++ [Fin.last n] ++
        (s₀.map Fin.castSucc).take (n - maxOverlap s₀ s₁)) ++
        collapseOverlap ((s₁ :: rest).flatMap shiftPerm) := by
  have hs₀ := hperm s₀ (by simp); have hs₁ := hperm s₁ (by simp)
  have hs₀_len := hs₀.length_fin; have hs₁_len := hs₁.length_fin
  have hne : s₀ ≠ s₁ := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ by simp)
  have hA_ne : shiftPerm s₀ ≠ [] := by simp [shiftPerm]
  have hB_ne : ((s₁ :: rest).flatMap shiftPerm) ≠ [] := by simp [shiftPerm]
  rw [List.flatMap_cons, collapseOverlap_append hA_ne hB_ne
    (fun x hx ↦ unif_shiftPerm [s₀] (by simp [hs₀_len]) x (by simpa using hx))
    (unif_shiftPerm (s₁ :: rest) fun z hz ↦ (hperm z (by simp [hz])).length_fin),
    collapseOverlap_shiftPerm hs₀.nodup hs₀_len, shiftPerm_getLast hs₀_len hA_ne,
    flatMap_shiftPerm_head s₁ rest hB_ne, maxOverlap_shiftPerm_boundary hs₀_len hs₁_len hne]
  have := maxOverlap_le_left s₀ s₁
  rw [show (s₀.map Fin.castSucc ++ [Fin.last n] ++ s₀.map Fin.castSucc).length -
      maxOverlap s₀ s₁ = (s₀.map Fin.castSucc ++ [Fin.last n]).length + (n - maxOverlap s₀ s₁) by
    simp [hs₀_len]; omega, List.take_add, List.take_left, List.drop_left]

private theorem length_collapseOverlap_flatMap_shiftPerm {n : ℕ} (P : List (List (Fin n)))
    (hP : P ≠ []) (hnd : P.Nodup) (hperm : ∀ s ∈ P, IsPermList s) :
    (collapseOverlap (P.flatMap shiftPerm)).length =
      (collapseOverlap P).length + (n + 1) * P.length := by
  induction P with
  | nil => exact absurd rfl hP
  | cons s₀ rest ih =>
    have hs₀ := hperm s₀ (by simp)
    cases rest with
    | nil =>
      rw [List.flatMap_singleton, collapseOverlap_shiftPerm hs₀.nodup hs₀.length_fin]
      simp [hs₀.length_fin]
    | cons s₁ rs =>
      have hs₀_len := hs₀.length_fin; have hs₁_len := (hperm s₁ (by simp)).length_fin
      have := maxOverlap_le_left s₀ s₁
      rw [collapseOverlap_flatMap_shiftPerm_cons_cons s₀ s₁ rs hnd hperm, List.length_append,
        ih (by simp) (List.nodup_cons.mp hnd).2 (fun z hz ↦ hperm z (by simp [hz])),
        length_collapseOverlap_cons_cons s₀ s₁ rs hs₁_len
          (fun z hz ↦ (hperm z (by simp [hz])).length_fin)]
      simp [hs₀_len, Nat.mul_add]; omega

/-- Exact length formula for `recursiveLift w` in terms of `collapseOverlap (orderedPerms n w)`. -/
theorem length_recursiveLift_eq {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    (recursiveLift w).length = (collapseOverlap (orderedPerms n w)).length + (n + 1)! := by
  rw [recursiveLift_apply, length_collapseOverlap_flatMap_shiftPerm _ (orderedPerms_ne_nil hw)
    (orderedPerms_nodup n w) (fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1),
    length_orderedPerms hw, Nat.factorial_succ]

/-- For any superpermutation `w` on `Fin n`, `(recursiveLift w).length ≤ w.length + (n + 1)!`. -/
theorem length_recursiveLift_le {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    (recursiveLift w).length ≤ w.length + (n + 1)! := by
  rw [length_recursiveLift_eq hw]
  exact Nat.add_le_add_right (length_collapseOverlap_orderedPerms_le hw) _

/-- For an overlap-tight superpermutation `w`, `(recursiveLift w).length = w.length + (n + 1)!`. -/
theorem length_recursiveLift_eq_of_isOverlapTight {n : ℕ} {w : List (Fin n)}
    (hw : IsOverlapTight w) : (recursiveLift w).length = w.length + (n + 1)! := by
  rw [length_recursiveLift_eq hw.isSuperpermutation,
    collapseOverlap_orderedPerms_eq_of_isOverlapTight hw]

private theorem shiftPerm_nodup {n : ℕ} {s : List (Fin n)} (hs : s.Nodup) (hlen : s.length = n) :
    (shiftPerm s).Nodup :=
  List.nodup_map_iff_inj_on List.nodup_range |>.2 fun i hi j hj heq ↦ by
    simp only [List.mem_range] at hi hj
    have hmod := (nodup_castSucc_snoc hs).rotate_congr (by simp) i j heq
    simp only [List.length_append, List.length_map, List.length_singleton, hlen] at hmod
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
private theorem split_at_not_mem {α : Type*} {a : α} :
    ∀ {u₁ v₁ u₂ v₂ : List α}, a ∉ u₁ → a ∉ u₂ →
      u₁ ++ [a] ++ v₁ = u₂ ++ [a] ++ v₂ → u₁ = u₂ ∧ v₁ = v₂
  | [], _, [], _, _, _, he => ⟨rfl, by simpa using he⟩
  | [], _, _ :: _, _, _, hu₂, he =>
    absurd ((List.cons.inj (by simpa using he)).1 ▸ List.mem_cons_self) hu₂
  | _ :: _, _, [], _, hu₁, _, he =>
    absurd ((List.cons.inj (by simpa using he)).1.symm ▸ List.mem_cons_self) hu₁
  | x :: xs, v₁, y :: ys, v₂, hu₁, hu₂, he => by
    simp only [List.cons_append, List.cons.injEq] at he
    have h := split_at_not_mem (fun m ↦ hu₁ (List.mem_cons_of_mem x m))
      (fun m ↦ hu₂ (List.mem_cons_of_mem y m)) he.2
    exact ⟨he.1 ▸ congrArg (x :: ·) h.1, h.2⟩
private theorem flatMap_shiftPerm_nodup {n : ℕ} :
    ∀ {P : List (List (Fin n))}, P.Nodup → (∀ s ∈ P, IsPermList s) → (P.flatMap shiftPerm).Nodup
  | [], _, _ => by simp
  | s :: rest, hnd, hperm => by
    have hs := hperm s (by simp)
    refine List.nodup_append.mpr ⟨shiftPerm_nodup hs.nodup hs.length_fin,
      flatMap_shiftPerm_nodup (List.nodup_cons.mp hnd).2 (fun z hz ↦ hperm z (by simp [hz])),
      fun b hb₁ c hc₂ hbc ↦ ?_⟩
    subst hbc; rcases List.mem_flatMap.mp hc₂ with ⟨s', hs', hb₂⟩
    simp only [shiftPerm, List.mem_map, List.mem_range] at hb₁ hb₂
    rcases hb₁ with ⟨j₁, hj₁, hj₁_eq⟩; rcases hb₂ with ⟨j₂, hj₂, heq⟩
    have hs'_len := (hperm s' (by simp [hs'])).length_fin
    have heq' := hj₁_eq.trans heq.symm
    rw [rotate_castSucc_snoc hs.length_fin (by omega), rotate_castSucc_snoc hs'_len (by omega)]
      at heq'
    obtain ⟨hd, ht⟩ := split_at_not_mem (fun m ↦ not_mem_castSucc s (List.mem_of_mem_drop m))
      (fun m ↦ not_mem_castSucc s' (List.mem_of_mem_drop m)) heq'
    have hss' : s = s' := (List.map_injective_iff.mpr (Fin.castSucc_injective n)) (by
      rw [← List.take_append_drop j₁ (s.map Fin.castSucc),
        ← List.take_append_drop j₂ (s'.map Fin.castSucc), ht, hd])
    exact (List.nodup_cons.mp hnd).1 (hss' ▸ hs')
private theorem mem_flatMap_shiftPerm_of_isPermList {n : ℕ} {P : List (List (Fin n))}
    (hfull : ∀ s : List (Fin n), IsPermList s → s ∈ P)
    {q : List (Fin (n + 1))} (hq : IsPermList q) : q ∈ P.flatMap shiftPerm := by
  rcases List.append_of_mem ((isPermList_fin_iff_perm.mp hq).symm.subset (List.mem_finRange _))
    with ⟨u, v, huv⟩
  have h1 := congrArg List.length huv; have := hq.length_fin
  simp only [List.length_append, List.length_cons] at h1
  have hnd := List.nodup_append.mp (huv ▸ hq.nodup)
  have hvu_map : ∀ l : List (Fin (n + 1)), (∀ x ∈ l, x.val < n) →
      ∃ s : List (Fin n), s.map Fin.castSucc = l := fun l hl ↦ by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨s, hs⟩ := ih fun z hz ↦ hl z (by simp [hz])
      exact ⟨⟨x.val, hl x (by simp)⟩ :: s, by simp [hs]⟩
  obtain ⟨s, hs⟩ := hvu_map (v ++ u) fun x hx ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
    fun hv ↦ (List.mem_append.mp (Fin.ext (hv.trans (Fin.val_last n).symm) ▸ hx)).elim
      (List.nodup_cons.mp hnd.2.1).1 (fun hm ↦ hnd.2.2 _ hm (Fin.last n) (by simp) rfl)
  have hvu_nd : (v ++ u).Nodup := List.nodup_append.mpr ⟨(List.nodup_cons.mp hnd.2.1).2, hnd.1,
    fun x hx y hy he ↦ hnd.2.2 y hy x (by simp [hx]) he.symm⟩
  have hls := congrArg List.length hs; simp only [List.length_map, List.length_append] at hls
  refine List.mem_flatMap.mpr ⟨s, hfull s ((isPermList_iff s).mpr
    ⟨List.Nodup.of_map Fin.castSucc (hs ▸ hvu_nd), by rw [Fintype.card_fin]; omega⟩),
    List.mem_map.mpr ⟨v.length, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [hs, List.append_assoc, List.rotate_eq_drop_append_take (by simp),
    List.drop_left, List.take_left, huv]; simp [List.append_assoc]
private theorem take_drop_castSucc_snoc {n : ℕ} (s : List (Fin n)) (hs : s.length = n)
    (t : List (Fin (n + 1))) {i : ℕ} (hi : i ≤ n) :
    ((s.map Fin.castSucc ++ [Fin.last n] ++ s.map Fin.castSucc ++ t).drop i).take (n + 1) =
      (s.map Fin.castSucc ++ [Fin.last n]).rotate i := by
  have hd_len : ((s.map Fin.castSucc ++ [Fin.last n]).drop i).length = n + 1 - i := by simp [hs]
  rw [List.rotate_eq_drop_append_take (by simp [hs]; omega),
    show s.map Fin.castSucc ++ [Fin.last n] ++ s.map Fin.castSucc ++ t =
      (s.map Fin.castSucc ++ [Fin.last n]) ++ (s.map Fin.castSucc ++ t) by simp [List.append_assoc],
    List.drop_append_of_le_length (by simp [hs]; omega), List.take_append,
    List.take_of_length_le (by rw [hd_len]; omega), hd_len, show n + 1 - (n + 1 - i) = i by omega,
    List.take_append_of_le_length (by simp [hs]; omega),
    List.take_append_of_le_length (by simp [hs]; omega)]

private theorem collapse_shiftPerm_unique {n : ℕ} (P : List (List (Fin n)))
    (hP : P ≠ []) (hnd : P.Nodup) (hperm : ∀ s ∈ P, IsPermList s) :
    (collapseOverlap (P.flatMap shiftPerm)).take (2 * n + 1) =
      (P.head hP).map Fin.castSucc ++ [Fin.last n] ++ (P.head hP).map Fin.castSucc ∧
    ∀ q : List (Fin (n + 1)), IsPermList q →
      (∀ i ≤ (collapseOverlap (P.flatMap shiftPerm)).length,
        q <+: (collapseOverlap (P.flatMap shiftPerm)).drop i → q ∈ P.flatMap shiftPerm) ∧
      (q ∈ P.flatMap shiftPerm → countSubword (collapseOverlap (P.flatMap shiftPerm)) q = 1) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons s₀ rest ih =>
    have hs₀ := hperm s₀ (by simp); have hs₀_len := hs₀.length_fin
    have hrot_mod : ∀ i j, i ≤ n → j ≤ n →
        (s₀.map Fin.castSucc ++ [Fin.last n]).rotate i =
          (s₀.map Fin.castSucc ++ [Fin.last n]).rotate j → i = j := fun i j hi hj heq ↦ by
      have hmod := (nodup_castSucc_snoc hs₀.nodup).rotate_congr (by simp) i j heq
      simp only [List.length_append, List.length_map, List.length_singleton, hs₀_len] at hmod
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    cases rest with
    | nil =>
      have hR : collapseOverlap ([s₀].flatMap shiftPerm) =
          s₀.map Fin.castSucc ++ [Fin.last n] ++ s₀.map Fin.castSucc := by
        simpa using collapseOverlap_shiftPerm hs₀.nodup hs₀_len
      have hR_len : (collapseOverlap ([s₀].flatMap shiftPerm)).length = 2 * n + 1 := by
        rw [hR]; simp [hs₀_len]; omega
      refine ⟨by rw [hR, List.take_of_length_le (by simp [hs₀_len]; omega), List.head_cons],
        fun q hq ↦ ?_⟩
      have hq_len := hq.length_fin
      have hiff : ∀ i ≤ 2 * n + 1, q <+: (s₀.map Fin.castSucc ++ [Fin.last n] ++
          s₀.map Fin.castSucc).drop i → i ≤ n ∧
            q = (s₀.map Fin.castSucc ++ [Fin.last n]).rotate i := fun i _ hp ↦ by
        have hin : i ≤ n := by
          have hle := hp.length_le; rw [List.length_drop, hq_len] at hle; simp [hs₀_len] at hle
          omega
        exact ⟨hin, (take_eq_of_prefix hp).symm.trans
          (by rw [hq_len]; simpa using take_drop_castSucc_snoc s₀ hs₀_len [] hin)⟩
      refine ⟨fun i hi hp ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨hin, rfl⟩ := hiff i (hR_len ▸ hi) (hR ▸ hp)
        exact List.mem_flatMap.mpr ⟨s₀, by simp, List.mem_map.mpr ⟨i, by simp; omega, rfl⟩⟩
      · simp only [List.flatMap_singleton, shiftPerm, List.mem_map, List.mem_range] at hm
        rcases hm with ⟨j, hj, rfl⟩
        have hwin := take_drop_castSucc_snoc s₀ hs₀_len [] (by omega : j ≤ n)
        simp only [List.append_nil] at hwin
        refine countSubword_eq_one_of_unique (i₀ := j)
          (by rw [hR, ← hwin]; exact List.take_prefix _ _) fun i hi hp ↦ ?_
        obtain ⟨hin, heq⟩ := hiff i (hR_len ▸ hi) (hR ▸ hp)
        exact (hrot_mod j i (by omega) hin heq).symm
    | cons s₁ rs =>
      have hnd' := (List.nodup_cons.mp hnd).2
      have hperm' : ∀ s ∈ s₁ :: rs, IsPermList s := fun s hs ↦ hperm s (by simp [hs])
      obtain ⟨ih_take, ih_q⟩ := ih (by simp) hnd' hperm'
      have hs₁_len := (hperm s₁ (by simp)).length_fin
      have hne : s₀ ≠ s₁ := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ by simp)
      have hlt_mo : maxOverlap s₀ s₁ < n := by
        have := maxOverlap_lt_of_ne (by rw [hs₀_len, hs₁_len]) hne; omega
      set d := n - maxOverlap s₀ s₁
      set u := s₀.map Fin.castSucc ++ [Fin.last n] ++ (s₀.map Fin.castSucc).take d
      set R₁ := collapseOverlap ((s₁ :: rs).flatMap shiftPerm)
      have hu_len : u.length = n + 1 + d := by simp [u, hs₀_len]; omega
      have hR_eq : collapseOverlap ((s₀ :: s₁ :: rs).flatMap shiftPerm) = u ++ R₁ :=
        collapseOverlap_flatMap_shiftPerm_cons_cons s₀ s₁ rs hnd hperm
      have hR₁_hd : R₁.take (n + 1) = s₁.map Fin.castSucc ++ [Fin.last n] := by
        rw [show R₁.take (n + 1) = (R₁.take (2 * n + 1)).take (n + 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)], ih_take, List.head_cons,
          List.take_left' (by simp [hs₁_len])]
      have hu_pre : (u ++ R₁).take (2 * n + 1) =
          s₀.map Fin.castSucc ++ [Fin.last n] ++ s₀.map Fin.castSucc := by
        have htake_s₁ : R₁.take (maxOverlap s₀ s₁) =
            (s₁.map Fin.castSucc).take (maxOverlap s₀ s₁) := by
          rw [show R₁.take (maxOverlap s₀ s₁) = (R₁.take (n + 1)).take (maxOverlap s₀ s₁) by
            rw [List.take_take, Nat.min_eq_left (by omega)], hR₁_hd,
            List.take_append_of_le_length (by simp [hs₁_len]; omega)]
        have hmo := congrArg (List.map Fin.castSucc) (drop_sub_maxOverlap_eq_take s₀ s₁)
        rw [List.map_drop, List.map_take, hs₀_len] at hmo
        rw [List.take_append, hu_len, List.take_of_length_le (by omega),
          show 2 * n + 1 - (n + 1 + d) = maxOverlap s₀ s₁ by omega, htake_s₁]
        simp only [u, List.append_assoc, ← hmo, show n - maxOverlap s₀ s₁ = d from rfl,
          List.take_append_drop]
      refine ⟨by rw [hR_eq, hu_pre, List.head_cons], fun q hq ↦ ?_⟩
      have hq_len := hq.length_fin
      have hwin_pre : ∀ i ≤ n, ((u ++ R₁).drop i).take (n + 1) =
          (s₀.map Fin.castSucc ++ [Fin.last n]).rotate i := fun i hi ↦ by
        rw [show ((u ++ R₁).drop i).take (n + 1) = (((u ++ R₁).take (2 * n + 1)).drop i).take
          (n + 1) by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)], hu_pre]
        simpa using take_drop_castSucc_snoc s₀ hs₀_len [] hi
      have hno_mid : ∀ i, n < i → i < u.length → ¬ (q <+: (u ++ R₁).drop i) :=
        fun i hin hiu hp ↦ by
          have htake_u : (u ++ R₁).take (n + 1 + d + n) = s₀.map Fin.castSucc ++ [Fin.last n] ++
              ((s₀.map Fin.castSucc).take d ++ s₁.map Fin.castSucc) := by
            rw [List.take_append, hu_len, List.take_of_length_le (by omega),
              show n + 1 + d + n - (n + 1 + d) = n by omega,
              show R₁.take n = (R₁.take (n + 1)).take n by
                rw [List.take_take, Nat.min_eq_left (by omega)], hR₁_hd,
              List.take_append_of_le_length (by simp [hs₁_len]),
              List.take_of_length_le (by simp [hs₁_len])]
            simp [u, List.append_assoc]
          have hqp := take_eq_of_prefix hp; rw [hq_len] at hqp
          have hm_last : Fin.last n ∈ ((u ++ R₁).drop i).take (n + 1) := by
            rw [hqp]; exact (isPermList_fin_iff_perm.mp hq).symm.subset (List.mem_finRange _)
          rw [show ((u ++ R₁).drop i).take (n + 1) =
              (((u ++ R₁).take (n + 1 + d + n)).drop i).take (n + 1) by
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)],
            htake_u, show i = (s₀.map Fin.castSucc ++ [Fin.last n]).length + (i - (n + 1)) by
              simp [hs₀_len]; omega, ← List.drop_drop, List.drop_left] at hm_last
          exact (List.mem_append.mp (List.mem_of_mem_drop (List.mem_of_mem_take hm_last))).elim
            (fun h ↦ not_mem_castSucc s₀ (List.mem_of_mem_take h)) (not_mem_castSucc s₁)
      have hocc : ∀ i ≤ (u ++ R₁).length, q <+: (u ++ R₁).drop i →
          (i ≤ n ∧ q = (s₀.map Fin.castSucc ++ [Fin.last n]).rotate i) ∨
          (u.length ≤ i ∧ q <+: R₁.drop (i - u.length)) := fun i _ hp ↦ by
        by_cases hin : i ≤ n
        · exact Or.inl ⟨hin, (take_eq_of_prefix hp).symm.trans (by rw [hq_len, hwin_pre i hin])⟩
        · by_cases hiu : i < u.length
          · exact absurd hp (hno_mid i (by omega) hiu)
          · refine Or.inr ⟨Nat.le_of_not_lt hiu, ?_⟩
            rwa [show i = u.length + (i - u.length) by omega, ← List.drop_drop, List.drop_left]
              at hp
      have hflat_nd := List.nodup_append.mp (by simpa using flatMap_shiftPerm_nodup hnd hperm)
      refine ⟨fun i hi hp ↦ ?_, fun hm ↦ ?_⟩
      · rcases hocc i (hR_eq ▸ hi) (hR_eq ▸ hp) with ⟨hin, rfl⟩ | ⟨_, hp₁⟩
        · exact List.mem_flatMap.mpr ⟨s₀, by simp, List.mem_map.mpr ⟨i, by simp; omega, rfl⟩⟩
        · rw [hR_eq, List.length_append (as := u) (bs := R₁)] at hi
          exact List.mem_append_right _ ((ih_q q hq).1 (i - u.length) (by omega) hp₁)
      · rw [List.flatMap_cons, List.mem_append] at hm; rcases hm with hm₀ | hm₁
        · simp only [shiftPerm, List.mem_map, List.mem_range] at hm₀
          rcases hm₀ with ⟨j, hj, rfl⟩
          refine countSubword_eq_one_of_unique (i₀ := j)
            (by rw [hR_eq, ← hwin_pre j (by omega)]; exact List.take_prefix _ _) fun i hi hp ↦ ?_
          rcases hocc i (hR_eq ▸ hi) (hR_eq ▸ hp) with ⟨hin, heq⟩ | ⟨_, hp₁⟩
          · exact (hrot_mod j i (by omega) hin heq).symm
          · rw [hR_eq, List.length_append (as := u) (bs := R₁)] at hi
            exact absurd ((ih_q _ hq).1 (i - u.length) (by omega) hp₁)
              (hflat_nd.2.2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) _ · rfl)
        · obtain ⟨hinf₁, huniq₁⟩ := (countSubword_eq_one_iff R₁ q).mp ((ih_q q hq).2 hm₁)
          have := firstPos_le_length R₁ q
          refine countSubword_eq_one_of_unique (i₀ := u.length + firstPos R₁ q)
            (by rw [hR_eq, ← List.drop_drop, List.drop_left]; exact prefix_drop_firstPos hinf₁)
            fun i hi hp ↦ ?_
          rcases hocc i (hR_eq ▸ hi) (hR_eq ▸ hp) with ⟨hin, rfl⟩ | ⟨_, hp₁⟩
          · exact absurd (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
              (fun m ↦ hflat_nd.2.2 _ m _ hm₁ rfl)
          · rw [hR_eq, List.length_append (as := u) (bs := R₁)] at hi
            have := huniq₁ (i - u.length) (by omega) hp₁; omega
private theorem shiftPerm_pairwise_isChain {n : ℕ} {s : List (Fin n)} {R : List (Fin (n + 1))}
    (hs_nd : s.Nodup) (hs_len : s.length = n)
    (hfp : ∀ j ≤ n, firstPos R ((s.map Fin.castSucc ++ [Fin.last n]).rotate j) = j) :
    (shiftPerm s).Pairwise (fun a b ↦ firstPos R a < firstPos R b) ∧
    (shiftPerm s).IsChain (fun a b ↦ firstPos R b - firstPos R a = n + 1 - maxOverlap a b) := by
  refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_,
    List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
  · simp only [shiftPerm, List.length_map, List.length_range] at hi hj
    simp only [shiftPerm, List.getElem_map, List.getElem_range]
    rw [hfp i (by omega), hfp j (by omega)]; exact hij
  · simp only [shiftPerm, List.length_map, List.length_range] at hi
    simp only [shiftPerm, List.getElem_map, List.getElem_range]
    rw [hfp i (by omega), hfp (i + 1) (by omega),
      maxOverlap_rotate_succ (m := n) (nodup_castSucc_snoc hs_nd) (by simp [hs_len]) (by omega)]
    omega
private theorem collapse_shiftPerm_tight {n : ℕ} (P : List (List (Fin n)))
    (hP : P ≠ []) (hnd : P.Nodup) (hperm : ∀ s ∈ P, IsPermList s) :
    ∀ hQ : P.flatMap shiftPerm ≠ [],
      (P.flatMap shiftPerm).Pairwise (fun a b ↦
        firstPos (collapseOverlap (P.flatMap shiftPerm)) a <
          firstPos (collapseOverlap (P.flatMap shiftPerm)) b) ∧
      firstPos (collapseOverlap (P.flatMap shiftPerm)) ((P.flatMap shiftPerm).head hQ) = 0 ∧
      firstPos (collapseOverlap (P.flatMap shiftPerm)) ((P.flatMap shiftPerm).getLast hQ) =
        (collapseOverlap (P.flatMap shiftPerm)).length - (n + 1) ∧
      (P.flatMap shiftPerm).IsChain (fun a b ↦
        firstPos (collapseOverlap (P.flatMap shiftPerm)) b -
          firstPos (collapseOverlap (P.flatMap shiftPerm)) a = n + 1 - maxOverlap a b) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons s₀ rest ih =>
    intro hQ
    have hs₀ := hperm s₀ (by simp); have hs₀_len := hs₀.length_fin
    obtain ⟨hpre, hq_all⟩ := collapse_shiftPerm_unique (s₀ :: rest) hP hnd hperm
    rw [List.head_cons] at hpre
    set R := collapseOverlap ((s₀ :: rest).flatMap shiftPerm)
    have hfp₀ : ∀ j ≤ n, firstPos R ((s₀.map Fin.castSucc ++ [Fin.last n]).rotate j) = j :=
      fun j hj ↦ by
        have hjm : (s₀.map Fin.castSucc ++ [Fin.last n]).rotate j ∈ shiftPerm s₀ :=
          List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
        have hcnt := (hq_all _ (isPermList_of_mem_shiftPerm hs₀ hjm)).2
          (List.mem_flatMap.mpr ⟨s₀, by simp, hjm⟩)
        have hpref : (s₀.map Fin.castSucc ++ [Fin.last n]).rotate j <+: R.drop j := by
          rw [← (show (R.drop j).take (n + 1) = (s₀.map Fin.castSucc ++ [Fin.last n]).rotate j by
            rw [show (R.drop j).take (n + 1) = ((R.take (2 * n + 1)).drop j).take (n + 1) by
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)], hpre]
            simpa using take_drop_castSucc_snoc s₀ hs₀_len [] hj)]
          exact List.take_prefix _ _
        have hj_le : j ≤ R.length := by
          have := congrArg List.length hpre; simp [hs₀_len] at this; omega
        exact ((countSubword_eq_one_iff R _).mp hcnt).2 j hj_le hpref |>.symm
    obtain ⟨hpw₀, hch₀⟩ := shiftPerm_pairwise_isChain hs₀.nodup hs₀_len hfp₀
    have hhd₀ : firstPos R (((s₀ :: rest).flatMap shiftPerm).head hQ) = 0 := by
      rw [flatMap_shiftPerm_head]; simpa using hfp₀ 0 (Nat.zero_le n)
    cases rest with
    | nil =>
      refine ⟨by simpa using hpw₀, hhd₀, ?_, by simpa using hch₀⟩
      simp only [List.flatMap_singleton, shiftPerm_getLast hs₀_len (by simp [shiftPerm]),
        snoc_eq_rotate_last hs₀_len, hfp₀ n (le_refl n)]
      have hR : R = s₀.map Fin.castSucc ++ [Fin.last n] ++ s₀.map Fin.castSucc := by
        simpa [R] using collapseOverlap_shiftPerm hs₀.nodup hs₀_len
      rw [hR]; simp [hs₀_len]
    | cons s₁ rs =>
      have hnd' := (List.nodup_cons.mp hnd).2
      have hperm' : ∀ s ∈ s₁ :: rs, IsPermList s := fun s hs ↦ hperm s (by simp [hs])
      have hQ₁ : (s₁ :: rs).flatMap shiftPerm ≠ [] := by simp [shiftPerm]
      obtain ⟨ih_pw, ih_hd, ih_last, ih_ch⟩ := ih (by simp) hnd' hperm' hQ₁
      have hs₁_len := (hperm s₁ (by simp)).length_fin
      have hne : s₀ ≠ s₁ := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ by simp)
      set d := n - maxOverlap s₀ s₁
      set u := s₀.map Fin.castSucc ++ [Fin.last n] ++ (s₀.map Fin.castSucc).take d
      set R₁ := collapseOverlap ((s₁ :: rs).flatMap shiftPerm)
      have hu_len : u.length = n + 1 + d := by simp [u, hs₀_len]; omega
      have hR_eq : R = u ++ R₁ := collapseOverlap_flatMap_shiftPerm_cons_cons s₀ s₁ rs hnd hperm
      have hfp₁ : ∀ q ∈ (s₁ :: rs).flatMap shiftPerm,
          firstPos R q = u.length + firstPos R₁ q := fun q hqm ↦ by
        have hq_perm : IsPermList q := by
          rcases List.mem_flatMap.mp hqm with ⟨s, hs, hqs⟩
          exact isPermList_of_mem_shiftPerm (hperm' s hs) hqs
        have hcnt := (hq_all q hq_perm).2 (List.mem_flatMap.mpr (by
          rcases List.mem_flatMap.mp hqm with ⟨s, hs, hqs⟩; exact ⟨s, by simp [hs], hqs⟩))
        have hcnt₁ :=
          ((collapse_shiftPerm_unique (s₁ :: rs) (by simp) hnd' hperm').2 q hq_perm).2 hqm
        have hpref : q <+: R.drop (u.length + firstPos R₁ q) := by
          rw [hR_eq, ← List.drop_drop, List.drop_left]
          exact prefix_drop_firstPos ((countSubword_eq_one_iff R₁ q).mp hcnt₁).1
        have hle : u.length + firstPos R₁ q ≤ R.length := by
          rw [hR_eq, List.length_append (as := u) (bs := R₁)]
          exact Nat.add_le_add_left (firstPos_le_length R₁ q) u.length
        exact ((countSubword_eq_one_iff R q).mp hcnt).2 _ hle hpref |>.symm
      refine ⟨?_, hhd₀, ?_, ?_⟩
      · rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨hpw₀, pairwise_imp_of_mem ih_pw fun a ha b hb _ ↦ by
          rw [hfp₁ a ha, hfp₁ b hb]; omega, fun a ha b hb ↦ ?_⟩
        simp only [shiftPerm, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨j, hj, rfl⟩; rw [hfp₀ j (by omega), hfp₁ b hb]; omega
      · rw [flatMap_shiftPerm_getLast_cons s₀ (s₁ :: rs) hQ hQ₁,
          hfp₁ _ (List.getLast_mem hQ₁), ih_last, hR_eq, List.length_append (as := u) (bs := R₁)]
        have htk : R₁.take (2 * n + 1) = _ :=
          (collapse_shiftPerm_unique (s₁ :: rs) (by simp) hnd' hperm').1
        have hlen₁ := congrArg List.length htk
        simp only [List.length_take, List.length_append, List.length_map, List.length_singleton,
          List.head_cons, hs₁_len] at hlen₁; omega
      · rw [List.flatMap_cons]; refine List.IsChain.append hch₀ ?_ fun a ha b hb ↦ ?_
        · rw [List.isChain_iff_getElem] at ih_ch ⊢; intro i hi
          have := ih_ch i hi; rw [hfp₁ _ (List.getElem_mem _), hfp₁ _ (List.getElem_mem _)]; omega
        · rw [List.getLast?_eq_some_getLast (by simp [shiftPerm]), Option.mem_def,
            Option.some.injEq] at ha
          rw [List.head?_eq_some_head hQ₁, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb
          have := maxOverlap_le_left s₀ s₁
          rw [shiftPerm_getLast hs₀_len (by simp [shiftPerm]), hfp₁ _ (List.head_mem hQ₁), ih_hd,
            flatMap_shiftPerm_head s₁ rs hQ₁, snoc_eq_rotate_last hs₀_len, hfp₀ n (le_refl n),
            ← snoc_eq_rotate_last hs₀_len, maxOverlap_shiftPerm_boundary hs₀_len hs₁_len hne,
            hu_len]; omega

/-! ### 2. Superpermutation, Uniqueness, Overlap-Tightness, and Injectivity -/

/-- `recursiveLift` lifts any superpermutation on `Fin n` to a superpermutation on `Fin (n + 1)`. -/
theorem isSuperpermutation_recursiveLift {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    IsSuperpermutation (recursiveLift w) :=
  (isSuperpermutation_iff _).mpr fun _ hq ↦ by
    rw [recursiveLift_apply]
    exact mem_infix_collapseOverlap (mem_flatMap_shiftPerm_of_isPermList
      (fun _ hs ↦ mem_orderedPerms_iff.mpr ⟨hs, hw.infix hs⟩) hq)

/-- Every permutation of `Fin (n + 1)` has `countSubword = 1` in `recursiveLift w`. -/
theorem count_perm_recursiveLift_eq_one {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    ∀ q : List (Fin (n + 1)), IsPermList q → countSubword (recursiveLift w) q = 1 := fun q hq ↦
  (collapse_shiftPerm_unique (orderedPerms n w) (orderedPerms_ne_nil hw) (orderedPerms_nodup n w)
    (fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1)).2 q hq |>.2
    (mem_flatMap_shiftPerm_of_isPermList (fun _ hs ↦ mem_orderedPerms_iff.mpr ⟨hs, hw.infix hs⟩) hq)

/-- `orderedPerms (n + 1) (recursiveLift w)` equals `(orderedPerms n w).flatMap shiftPerm`. -/
theorem orderedPerms_recursiveLift {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    orderedPerms (n + 1) (recursiveLift w) = (orderedPerms n w).flatMap shiftPerm := by
  have hP := orderedPerms_ne_nil hw; have hnd := orderedPerms_nodup n w
  have hperm : ∀ s ∈ orderedPerms n w, IsPermList s := fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1
  have hQ : (orderedPerms n w).flatMap shiftPerm ≠ [] := by
    cases h : orderedPerms n w with | nil => exact absurd h hP | cons _ _ => simp [shiftPerm]
  refine eq_of_perm_of_pairwise_lt (f := firstPos (recursiveLift w)) ?_
    (orderedPerms_pairwise_firstPos (n + 1) (recursiveLift w))
    (by simpa [recursiveLift_apply] using
      (collapse_shiftPerm_tight (orderedPerms n w) hP hnd hperm hQ).1)
  refine (orderedPerms_perm_of_isSuperpermutation (isSuperpermutation_recursiveLift hw)).trans ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_permutations _ (List.nodup_finRange (n + 1)))
    (flatMap_shiftPerm_nodup hnd hperm)).2 fun q ↦ ?_
  rw [List.mem_permutations, ← isPermList_fin_iff_perm]
  refine ⟨fun hq ↦ mem_flatMap_shiftPerm_of_isPermList
    (fun _ hs ↦ mem_orderedPerms_iff.mpr ⟨hs, hw.infix hs⟩) hq, fun hq ↦ ?_⟩
  rcases List.mem_flatMap.mp hq with ⟨s, hs, hqs⟩
  exact isPermList_of_mem_shiftPerm (hperm s hs) hqs

/-- For any superpermutation `w` on `Fin n`, `recursiveLift w` is overlap-tight on `Fin (n + 1)`. -/
theorem isOverlapTight_recursiveLift {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    IsOverlapTight (recursiveLift w) := by
  refine (isOverlapTight_iff _).mpr ⟨isSuperpermutation_recursiveLift hw, fun hne ↦ ?_⟩
  have hord := orderedPerms_recursiveLift hw
  have hQ : (orderedPerms n w).flatMap shiftPerm ≠ [] := fun h ↦ hne (hord.trans h)
  have ht := (collapse_shiftPerm_tight (orderedPerms n w) (orderedPerms_ne_nil hw)
    (orderedPerms_nodup n w) (fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1) hQ).2
  simp only [← recursiveLift_apply] at ht; simpa only [hord] using ht

/-- When every permutation of `Fin n` occurs once in `w`, `recursiveLift` commutes with reversal. -/
theorem recursiveLift_reverse {n : ℕ} {w : List (Fin n)}
    (hw : ∀ s : List (Fin n), IsPermList s → countSubword w s = 1) :
    (recursiveLift w).reverse = recursiveLift w.reverse := by
  have hunif := unif_shiftPerm (orderedPerms n w)
    fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1.length_fin
  rw [recursiveLift_apply, collapseOverlap_reverse hunif, recursiveLift_apply,
    orderedPerms_reverse_of_unique hw]; congr 1
  have hshift_rev : ∀ s : List (Fin n), s.length = n →
      ((shiftPerm s).map List.reverse).reverse = shiftPerm s.reverse := fun s hs ↦ by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [shiftPerm, List.length_reverse, List.length_map, List.length_range] at hi₁ hi₂
    simp only [shiftPerm, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, show n + 1 - 1 - i = n - i by omega]
    rw [rotate_castSucc_snoc hs (by omega), rotate_castSucc_snoc (by simp [hs]) (by omega)]
    simp [List.append_assoc, ← List.map_reverse, List.reverse_take, List.reverse_drop, hs,
      show n - (n - i) = i by omega]
  have hflat_rev : ∀ L : List (List (Fin n)), (∀ s ∈ L, s.length = n) →
      ((L.flatMap shiftPerm).map List.reverse).reverse =
        ((L.map List.reverse).reverse).flatMap shiftPerm := fun L hL ↦ by
    induction L with
    | nil => simp
    | cons s rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.reverse_append, List.map_cons,
        List.reverse_cons, List.flatMap_append]
      rw [ih (fun z hz ↦ hL z (by simp [hz])), hshift_rev s (hL s (by simp))]; simp
  exact hflat_rev (orderedPerms n w) fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1.length_fin
private theorem flatMap_shiftPerm_inj {n : ℕ} :
    ∀ {P₁ P₂ : List (List (Fin n))}, P₁.flatMap shiftPerm = P₂.flatMap shiftPerm → P₁ = P₂
  | [], [], _ => rfl
  | [], _ :: _, h => by have := congrArg List.length h; simp [shiftPerm] at this; omega
  | _ :: _, [], h => by have := congrArg List.length h; simp [shiftPerm] at this
  | a :: as, b :: bs, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨hab, hrest⟩ := List.append_inj h (by simp)
    have h0 := congrArg List.head? hab
    simp only [shiftPerm_apply, List.range_succ_eq_map, List.map_cons, List.head?_cons,
      List.rotate_zero, Option.some.injEq] at h0
    have hmap : a.map Fin.castSucc = b.map Fin.castSucc := by simpa using h0
    rw [(List.map_injective_iff.mpr (Fin.castSucc_injective n)) hmap, flatMap_shiftPerm_inj hrest]

/-- Superpermutations on `Fin n` with equal `recursiveLift` have identical `orderedPerms`. -/
theorem orderedPerms_eq_of_recursiveLift_eq {n : ℕ} {u v : List (Fin n)}
    (hu : IsSuperpermutation u) (hv : IsSuperpermutation v)
    (h : recursiveLift u = recursiveLift v) : orderedPerms n u = orderedPerms n v := by
  have hord := congrArg (orderedPerms (n + 1)) h
  rw [orderedPerms_recursiveLift hu, orderedPerms_recursiveLift hv] at hord
  exact flatMap_shiftPerm_inj hord

/-- `recursiveLift` is injective on overlap-tight superpermutations. -/
theorem recursiveLift_inj_of_isOverlapTight {n : ℕ} {u v : List (Fin n)}
    (hu : IsOverlapTight u) (hv : IsOverlapTight v) (h : recursiveLift u = recursiveLift v) :
    u = v := by
  rw [← collapseOverlap_orderedPerms_eq_of_isOverlapTight hu,
    ← collapseOverlap_orderedPerms_eq_of_isOverlapTight hv,
    orderedPerms_eq_of_recursiveLift_eq hu.isSuperpermutation hv.isSuperpermutation h]

/-- Lifting an overlap-tight non-palindromic superpermutation with unique permutation occurrences
preserves non-palindromicity. -/
theorem recursiveLift_reverse_ne_of_reverse_ne {n : ℕ} {w : List (Fin n)}
    (htight : IsOverlapTight w) (huniq : ∀ p : List (Fin n), IsPermList p → countSubword w p = 1)
    (hne : w.reverse ≠ w) : (recursiveLift w).reverse ≠ recursiveLift w := fun heq ↦ hne <| by
  rw [recursiveLift_reverse huniq] at heq
  have hord := orderedPerms_eq_of_recursiveLift_eq
    (IsSuperpermutation.reverse_iff.mpr htight.isSuperpermutation) htight.isSuperpermutation heq
  rw [orderedPerms_reverse_of_unique huniq] at hord
  have hcol := congrArg collapseOverlap hord
  rwa [← collapseOverlap_reverse fun _ hx ↦ (mem_orderedPerms_iff.mp hx).1.length_fin,
    collapseOverlap_orderedPerms_eq_of_isOverlapTight htight] at hcol

/-! ### 3. Iterated Palindromic Superpermutations and Worked Examples -/

/-- Iterated recursive palindromic superpermutation construction on `n` symbols. -/
@[expose] def palindromicSuperperm : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => recursiveLift (palindromicSuperperm n)
theorem palindromicSuperperm_def :
    palindromicSuperperm = Nat.rec [] (fun _ prev ↦ recursiveLift prev) := by
  funext n; induction n <;> simp [palindromicSuperperm, *]
@[simp] theorem palindromicSuperperm_zero : palindromicSuperperm 0 = [] := rfl
@[simp] theorem palindromicSuperperm_succ (n : ℕ) :
    palindromicSuperperm (n + 1) = recursiveLift (palindromicSuperperm n) := rfl

/-- Every permutation of `Fin n` occurs exactly once in `palindromicSuperperm n`. -/
theorem count_perm_palindromicSuperperm_eq_one :
    (n : ℕ) → ∀ p : List (Fin n), IsPermList p → countSubword (palindromicSuperperm n) p = 1
  | 0, p, hp => by obtain rfl := List.eq_nil_of_length_eq_zero hp.length_fin; simp
  | k + 1, p, hp => count_perm_recursiveLift_eq_one
      ((isSuperpermutation_iff _).mpr fun q hq ↦
        ((countSubword_eq_one_iff _ _).mp (count_perm_palindromicSuperperm_eq_one k q hq)).1) p hp

/-- `palindromicSuperperm n` is a superpermutation on `Fin n`. -/
theorem isSuperpermutation_palindromicSuperperm (n : ℕ) :
    IsSuperpermutation (palindromicSuperperm n) :=
  (isSuperpermutation_iff _).mpr fun p hp ↦
    ((countSubword_eq_one_iff _ _).mp (count_perm_palindromicSuperperm_eq_one n p hp)).1

/-- `palindromicSuperperm n` is overlap-tight for every `n`. -/
theorem isOverlapTight_palindromicSuperperm : (n : ℕ) → IsOverlapTight (palindromicSuperperm n)
  | 0 => (isOverlapTight_iff _).mpr ⟨isSuperpermutation_palindromicSuperperm 0, fun _ ↦ by
      have hord : orderedPerms 0 ([] : List (Fin 0)) = [[]] := rfl
      simp [palindromicSuperperm_zero, hord]⟩
  | k + 1 => isOverlapTight_recursiveLift (isSuperpermutation_palindromicSuperperm k)

/-- `palindromicSuperperm n` is a palindrome for every `n`. -/
theorem palindromicSuperperm_reverse :
    (n : ℕ) → (palindromicSuperperm n).reverse = palindromicSuperperm n
  | 0 => rfl
  | k + 1 => by
    rw [palindromicSuperperm_succ, recursiveLift_reverse (count_perm_palindromicSuperperm_eq_one k),
      palindromicSuperperm_reverse k]

/-- `palindromicSuperperm n` has exact length `ashlockTillotsonBound n`. -/
theorem length_palindromicSuperperm :
    (n : ℕ) → (palindromicSuperperm n).length = ashlockTillotsonBound n
  | 0 => by simp
  | k + 1 => by
    rw [palindromicSuperperm_succ,
      length_recursiveLift_eq_of_isOverlapTight (isOverlapTight_palindromicSuperperm k),
      length_palindromicSuperperm k, ashlockTillotsonBound_succ]

/-- Existence of a superpermutation on `Fin n` of length `ashlockTillotsonBound n`. -/
theorem ashlockTillotson_upper_bound (n : ℕ) :
    ∃ w : List (Fin n), IsSuperpermutation w ∧ w.length = ashlockTillotsonBound n :=
  ⟨palindromicSuperperm n, isSuperpermutation_palindromicSuperperm n, length_palindromicSuperperm n⟩

/-- Worked trace lifting `121` to `123121321` via cyclic left-shifts of `[12, 21]`. -/
theorem example_two_to_three :
    (orderedPerms 2 (palindromicSuperperm 2)).map (List.map (·.val + 1)) = [[1, 2], [2, 1]] ∧
    (shiftPerm ([0, 1] : List (Fin 2))).map (List.map (·.val + 1)) =
      [[1, 2, 3], [2, 3, 1], [3, 1, 2]] ∧
    (shiftPerm ([1, 0] : List (Fin 2))).map (List.map (·.val + 1)) =
      [[2, 1, 3], [1, 3, 2], [3, 2, 1]] ∧
    ((orderedPerms 2 (palindromicSuperperm 2)).flatMap shiftPerm).map (List.map (·.val + 1)) =
      [[1, 2, 3], [2, 3, 1], [3, 1, 2], [2, 1, 3], [1, 3, 2], [3, 2, 1]] ∧
    recursiveLift (palindromicSuperperm 2) = palindromicSuperperm 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def collapseFast {α : Type*} [DecidableEq α] : List (List α) → List α
  | [] => []
  | [x] => x
  | x :: y :: xs => x.take (x.length - maxOverlap x y) ++ collapseFast (y :: xs)
private theorem collapseOverlap_eq_collapseFast {α : Type*} [DecidableEq α] {n : ℕ} :
    ∀ {L : List (List α)}, (∀ x ∈ L, x.length = n) → collapseOverlap L = collapseFast L
  | [], _ | [_], _ => rfl
  | x :: y :: xs, hL => by
    rw [collapseOverlap_cons_cons x y xs (hL _ (by simp)) (fun z hz ↦ hL z (by simp [hz])),
      collapseFast, collapseOverlap_eq_collapseFast (fun z hz ↦ hL z (by simp [hz]))]

/-- Explicit 1-indexed string `[1]` for `palindromicSuperperm 1`. -/
theorem palindromicSuperperm_one_eq : (palindromicSuperperm 1).map (·.val + 1) = [1] := rfl
/-- Explicit 1-indexed string `[1, 2, 1]` for `palindromicSuperperm 2`. -/
theorem palindromicSuperperm_two_eq : (palindromicSuperperm 2).map (·.val + 1) = [1, 2, 1] := rfl
/-- Explicit 1-indexed string `[1, 2, 3, 1, 2, 1, 3, 2, 1]` for `palindromicSuperperm 3`. -/
theorem palindromicSuperperm_three_eq :
    (palindromicSuperperm 3).map (·.val + 1) = [1, 2, 3, 1, 2, 1, 3, 2, 1] := rfl
/-- Explicit 1-indexed length-`33` string for `palindromicSuperperm 4`. -/
theorem palindromicSuperperm_four_eq :
    (palindromicSuperperm 4).map (·.val + 1) =
      [1, 2, 3, 4, 1, 2, 3, 1, 4, 2, 3, 1, 2, 4, 3, 1, 2, 1, 3, 4, 2, 1, 3, 2, 4, 1, 3, 2, 1, 4,
        3, 2, 1] := rfl

/-- Explicit 1-indexed length-`153` string for `palindromicSuperperm 5`. -/
theorem palindromicSuperperm_five_eq :
    (palindromicSuperperm 5).map (·.val + 1) =
      [1, 2, 3, 4, 5, 1, 2, 3, 4, 1, 5, 2, 3, 4, 1, 2, 5, 3, 4, 1, 2, 3, 5, 4, 1, 2, 3, 1, 4, 5,
        2, 3, 1, 4, 2, 5, 3, 1, 4, 2, 3, 5, 1, 4, 2, 3, 1, 5, 4, 2, 3, 1, 2, 4, 5, 3, 1, 2, 4, 3,
        5, 1, 2, 4, 3, 1, 5, 2, 4, 3, 1, 2, 5, 4, 3, 1, 2, 1, 3, 4, 5, 2, 1, 3, 4, 2, 5, 1, 3, 4,
        2, 1, 5, 3, 4, 2, 1, 3, 5, 4, 2, 1, 3, 2, 4, 5, 1, 3, 2, 4, 1, 5, 3, 2, 4, 1, 3, 5, 2, 4,
        1, 3, 2, 5, 4, 1, 3, 2, 1, 4, 5, 3, 2, 1, 4, 3, 5, 2, 1, 4, 3, 2, 5, 1, 4, 3, 2, 1, 5, 4,
        3, 2, 1] := by
  rw [palindromicSuperperm_succ, recursiveLift_apply, collapseOverlap_eq_collapseFast
    (unif_shiftPerm _ fun _ hs ↦ (mem_orderedPerms_iff.mp hs).1.length_fin)]; rfl

/-- Counterexample showing `recursiveLift` can have length `< w.length + (n + 1)!` when `w` is not
overlap-tight: the palindromic superpermutation `[0, 1, 1, 0] : List (Fin 2)` (`1221`) contains
every permutation of `Fin 2` with multiplicity `1` and has length `4`, while `recursiveLift`
produces `palindromicSuperperm 3` of length `9 < 4 + 3! = 10`. -/
theorem length_recursiveLift_counterexample :
    IsSuperpermutation ([0, 1, 1, 0] : List (Fin 2)) ∧
      ([0, 1, 1, 0] : List (Fin 2)).reverse = [0, 1, 1, 0] ∧
      (∀ p : List (Fin 2), IsPermList p → countSubword ([0, 1, 1, 0] : List (Fin 2)) p = 1) ∧
      recursiveLift ([0, 1, 1, 0] : List (Fin 2)) = palindromicSuperperm 3 ∧
      (recursiveLift ([0, 1, 1, 0] : List (Fin 2))).length = 9 ∧
      (recursiveLift ([0, 1, 1, 0] : List (Fin 2))).length <
        ([0, 1, 1, 0] : List (Fin 2)).length + (2 + 1)! :=
  ⟨isSuperpermutation_of_allPermsInBST rfl, rfl,
    fun p hp ↦ by
      have hlen := hp.length_fin; have hnd := hp.nodup
      rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hlen; done)
      fin_cases a <;> fin_cases b <;> simp_all [List.nodup_cons] <;> rfl,
    rfl, rfl, by decide⟩

end Papers.arxiv_1408_5108
