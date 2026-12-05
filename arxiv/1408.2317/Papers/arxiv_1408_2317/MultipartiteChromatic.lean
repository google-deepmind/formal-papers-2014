module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan and Nerses A. Khachatryan,
   "Interval Total Colorings of Complete Multipartite Graphs and Hypercubes", arXiv:1408.2317 (v1),
   https://arxiv.org/abs/1408.2317. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2317.EquipartiteBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bermond's Total-Chromatic Theorem for Complete Balanced Multipartite Graphs

This module develops the case analysis and proof of Bermond's theorem
(Theorem 3, Bermond 1974) on `SimpleGraph.completeEquipartiteGraph r n` in
`arXiv:1408.2317v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1408.2317».chromaticNumber_totalGraph_completeEquipartiteGraph`: Bermond's theorem
  (Theorem 3): for $r \ge 2$ and $n \ge 1$, $\chi''(K_{n, \ldots, n}) = (r - 1)n + 2$
  if $r = 2$ or ($r$ is even and $n$ is odd), and $(r - 1)n + 1$ otherwise.

## Source correspondence

- Theorem 3 (`main.tex` lines 161–172):
  `chromaticNumber_totalGraph_completeEquipartiteGraph`.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

/-! ### Theorem 3: Bermond's theorem on $\chi''(K_{n, \ldots, n})$ -/

section Theorem3

/-- Lower bound $\chi''(K_{n, \ldots, n}) \ge (r - 1)n + 2$ when $r \ge 2$ is even and $n \ge 1$ is
odd (`card_verts_add_two_mul_card_edges_of_isRegularOfDegree` parity argument). -/
private theorem add_two_le_chromaticNumber_completeEquipartiteGraph_of_even_odd {r n : ℕ}
    (hr : 2 ≤ r) (hreven : Even r) (hnodd : Odd n) :
    ((r - 1) * n + 2 : ℕ∞) ≤ (completeEquipartiteGraph r n).totalGraph.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hcol : (completeEquipartiteGraph r n).totalGraph.Colorable ((r - 1) * n + 1) := by
    apply (chromaticNumber_le_iff_colorable (G := _)).mp
    cases h : (completeEquipartiteGraph r n).totalGraph.chromaticNumber with
    | top => simp [h] at hlt
    | coe k =>
      rw [h] at hlt
      have hk : k < (r - 1) * n + 2 := by exact_mod_cast hlt
      exact_mod_cast (by omega : k ≤ (r - 1) * n + 1)
  obtain ⟨C⟩ := hcol
  have hreg := isRegularOfDegree_completeEquipartiteGraph r n
  have hclass_even : ∀ c : Fin ((r - 1) * n + 1),
      Even #(univ.filter fun u : Fin r × Fin n ↦ C (Sum.inl u) = c) := by
    intro c
    have hpar := card_verts_add_two_mul_card_edges_of_isRegularOfDegree hreg C c
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hpar
    have hrn_even : Even (r * n) := hreven.mul_right n
    obtain ⟨m, hm⟩ := hrn_even
    let a := #(univ.filter fun u : Fin r × Fin n ↦ C (Sum.inl u) = c)
    let e := #((completeEquipartiteGraph r n).edgeFinset.attach.filter fun ed ↦
      C (Sum.inr ⟨ed.1, (completeEquipartiteGraph r n).mem_edgeFinset.mp ed.2⟩) = c)
    change a + 2 * e = r * n at hpar
    exact ⟨m - e, by omega⟩
  have hfiber_part : ∀ (i : Fin r) (c : Fin ((r - 1) * n + 1)),
      (∃ p : Fin n, C (Sum.inl (i, p)) = c) →
      (univ.filter fun u : Fin r × Fin n ↦ C (Sum.inl u) = c) =
        (univ.filter fun p : Fin n ↦ C (Sum.inl (i, p)) = c).map
          ⟨fun p ↦ (i, p), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    intro i c ⟨p₀, hp₀⟩
    ext ⟨j, q⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hjq
      have hji : j = i := by
        by_contra hne
        exact C.valid (totalGraph_adj_inl_inl.mpr (completeEquipartiteGraph_adj.mpr hne))
          (hjq.trans hp₀.symm)
      subst hji
      exact ⟨q, hjq, rfl⟩
    · rintro ⟨p, hp, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact hp
  have hpart_even : ∀ c : Fin ((r - 1) * n + 1),
      Even #(univ.filter fun p : Fin n ↦ C (Sum.inl (⟨0, by omega⟩, p)) = c) := by
    intro c
    by_cases hex : ∃ p : Fin n, C (Sum.inl (⟨0, by omega⟩, p)) = c
    · have hmap := hfiber_part ⟨0, by omega⟩ c hex
      have hcard := congrArg Finset.card hmap
      rw [card_map] at hcard
      rw [← hcard]
      exact hclass_even c
    · push Not at hex
      have hempty : (univ.filter fun p : Fin n ↦ C (Sum.inl (⟨0, by omega⟩, p)) = c) = ∅ := by
        rw [filter_eq_empty_iff]; intro p _; exact hex p
      rw [hempty, card_empty]
      exact Even.zero
  have hsum_eq : ∑ c : Fin ((r - 1) * n + 1),
      #(univ.filter fun p : Fin n ↦ C (Sum.inl (⟨0, by omega⟩, p)) = c) = n := by
    have hunion : (univ : Finset (Fin ((r - 1) * n + 1))).biUnion
        (fun c ↦ univ.filter fun p : Fin n ↦ C (Sum.inl (⟨0, by omega⟩, p)) = c) = univ := by
      ext p; simp
    have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin ((r - 1) * n + 1)))
        (fun c ↦ univ.filter fun p : Fin n ↦ C (Sum.inl (⟨0, by omega⟩, p)) = c) :=
      fun c₁ _ c₂ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← card_biUnion hdisj, hunion, card_univ, Fintype.card_fin]
  have heven_n : Even n := by
    rw [← hsum_eq]
    exact Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ↦ Even.add) Even.zero
      fun c _ ↦ hpart_even c
  exact (Nat.not_even_iff_odd.mpr hnodd) heven_n

private def evenOddVC (r n : ℕ) (i : Fin r) (_ : Fin n) : ℕ :=
  rrColor r i.val ((i.val + 1) % r) * n + (if r - 2 ≤ i.val then 1 else 0)

private def evenOddEC (r n : ℕ) (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) : ℕ :=
  if j.val = i.val + 1 ∧ (p.val + q.val) % n = (if r - 2 ≤ i.val then 1 else 0) then
    (r - 1) * n + i.val % 2
  else if i.val = 0 ∧ j.val = r - 1 ∧ (p.val + q.val) % n = 1 then
    (r - 1) * n + 1
  else
    rrColor r i.val j.val * n + (p.val + q.val) % n

private lemma evenOdd_base_lt {r n a b : ℕ} (ha : a < r - 1) (hb : b < n) :
    a * n + b < (r - 1) * n := by
  have hle : (a + 1) * n ≤ (r - 1) * n := Nat.mul_le_mul_right n ha
  nlinarith

private lemma evenOdd_rr_ne_succ {r : ℕ} (hr : 4 ≤ r) (i : Fin r) :
    i.val ≠ (i.val + 1) % r := by
  have := i.isLt
  by_cases htop : i.val + 1 = r
  · rw [htop, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma evenOdd_rr_succ_val {r : ℕ} (hr : 4 ≤ r) (hreven : Even r) (i : Fin r) :
    rrColor r i.val ((i.val + 1) % r) =
      if i.val < r / 2 - 1 then i.val + r / 2
      else if i.val < r - 2 then i.val - (r / 2 - 1)
      else if i.val = r - 2 then r - 2
      else 0 := by
  have hi := i.isLt
  obtain ⟨k, rfl⟩ := hreven
  have hk : 2 ≤ k := by omega
  have hk_div : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by ring
  rw [hk_div, rrColor_def]
  have hm_val : k + k - 1 = 2 * k - 1 := by omega
  have hinv_val : (2 * k - 1 + 1) / 2 = k := by omega
  have hadd_inv : ∀ c : ℕ, ((2 * c + 1) * k) % (2 * k - 1) = (c + k) % (2 * k - 1) := by
    intro c
    have h1_le : 1 ≤ 2 * k := by omega
    have h1 : (2 * c + 1) * k = (c + k) + c * (2 * k - 1) := by zify [h1_le]; ring
    rw [h1, Nat.add_mul_mod_self_right]
  by_cases hlast : i.val = 2 * k - 1
  · have hmod : (i.val + 1) % (k + k) = 0 := by
      rw [hlast, h2k, Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod, hm_val, ite_eq_left hlast, Nat.zero_mod]
    have hf1 : ¬(i.val < k - 1) := by omega
    have hf2 : ¬(i.val < k + k - 2) := by omega
    have hf3 : ¬(i.val = k + k - 2) := by omega
    rw [ite_eq_right hf1, ite_eq_right hf2, ite_eq_right hf3]
  · have hi1 : (i.val + 1) % (k + k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hi1, hm_val, ite_eq_right hlast]
    by_cases hpen : i.val = 2 * k - 2
    · have hi1m : i.val + 1 = 2 * k - 1 := by omega
      rw [ite_eq_left hi1m, Nat.mod_eq_of_lt (by omega)]
      have hf1 : ¬(i.val < k - 1) := by omega
      have hf2 : ¬(i.val < k + k - 2) := by omega
      have hf3 : i.val = k + k - 2 := by omega
      rw [ite_eq_right hf1, ite_eq_right hf2, ite_eq_left hf3]; omega
    · have hi1m : i.val + 1 ≠ 2 * k - 1 := by omega
      rw [ite_eq_right hi1m, hinv_val]
      have hsum : i.val + (i.val + 1) = 2 * i.val + 1 := by omega
      rw [hsum, hadd_inv]
      by_cases hlo : i.val < k - 1
      · rw [Nat.mod_eq_of_lt (by omega), ite_eq_left hlo]
      · have heq : i.val + k = (i.val - (k - 1)) + (2 * k - 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ite_eq_right hlo,
          ite_eq_left (by omega : i.val < k + k - 2)]

private lemma evenOdd_hvv {r n : ℕ} (hr : 4 ≤ r) (hreven : Even r) (hn : 3 ≤ n)
    (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) (hij : i.val < j.val) :
    evenOddVC r n i p ≠ evenOddVC r n j q := by
  intro heq
  dsimp [evenOddVC] at heq
  obtain ⟨hrr_eq, hbit_eq⟩ := base_mul_div_unique
    (by split_ifs <;> omega) (by split_ifs <;> omega) heq
  rw [evenOdd_rr_succ_val hr hreven i, evenOdd_rr_succ_val hr hreven j] at hrr_eq
  have hi := i.isLt; have hj := j.isLt
  have hk2 : 2 ≤ r / 2 := by omega
  by_cases h1 : i.val < r / 2 - 1 <;> by_cases h2 : j.val < r / 2 - 1
  · rw [ite_eq_left h1, ite_eq_left h2] at hrr_eq; omega
  · rw [ite_eq_left h1, ite_eq_right h2] at hrr_eq
    split_ifs at hrr_eq hbit_eq <;> omega
  · omega
  · rw [ite_eq_right h1, ite_eq_right h2] at hrr_eq
    split_ifs at hrr_eq hbit_eq <;> omega

private lemma evenOdd_hve_lo {r n : ℕ} (hr : 4 ≤ r) (hreven : Even r) (hn : 3 ≤ n)
    (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) (hij : i.val < j.val) :
    evenOddVC r n i p ≠ evenOddEC r n i p j q := by
  intro heq
  have hr_mod : r % 2 = 0 := Nat.even_iff.mp hreven
  have hn_pos : 0 < n := by omega
  have hbit_lt : (if r - 2 ≤ i.val then 1 else 0) < n := by split_ifs <;> omega
  have hlt_base := evenOdd_base_lt (rrColor_lt (M := r) (u := i.val) (v := (i.val + 1) % r)
    (by omega)) hbit_lt
  dsimp [evenOddVC, evenOddEC] at heq
  by_cases h1 : j.val = i.val + 1 ∧ (p.val + q.val) % n = (if r - 2 ≤ i.val then 1 else 0)
  · rw [ite_eq_left h1] at heq; omega
  · rw [ite_eq_right h1] at heq
    by_cases h2 : i.val = 0 ∧ j.val = r - 1 ∧ (p.val + q.val) % n = 1
    · rw [ite_eq_left h2] at heq; omega
    · rw [ite_eq_right h2] at heq
      obtain ⟨hrr_eq, hrem_eq⟩ := base_mul_div_unique hbit_lt (Nat.mod_lt _ hn_pos) heq
      have hne_succ : (i.val + 1) % r ≠ j.val := by
        intro heq_s
        have hi := i.isLt; have hj := j.isLt
        by_cases htop : i.val + 1 = r
        · rw [htop, Nat.mod_self] at heq_s; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq_s; exact h1 ⟨heq_s.symm, hrem_eq.symm⟩
      exact hne_succ (rrColor_inj (by omega) hr_mod i.isLt (Nat.mod_lt _ (by omega)) j.isLt
        (evenOdd_rr_ne_succ hr i) (by omega) hrr_eq)

private lemma evenOdd_hve_hi {r n : ℕ} (hr : 4 ≤ r) (hreven : Even r) (hn : 3 ≤ n)
    (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) (hij : i.val < j.val) :
    evenOddVC r n j q ≠ evenOddEC r n i p j q := by
  intro heq
  have hr_mod : r % 2 = 0 := Nat.even_iff.mp hreven
  have hn_pos : 0 < n := by omega
  have hbit_lt : (if r - 2 ≤ j.val then 1 else 0) < n := by split_ifs <;> omega
  have hlt_base := evenOdd_base_lt (rrColor_lt (M := r) (u := j.val) (v := (j.val + 1) % r)
    (by omega)) hbit_lt
  dsimp [evenOddVC, evenOddEC] at heq
  by_cases h1 : j.val = i.val + 1 ∧ (p.val + q.val) % n = (if r - 2 ≤ i.val then 1 else 0)
  · rw [ite_eq_left h1] at heq; omega
  · rw [ite_eq_right h1] at heq
    by_cases h2 : i.val = 0 ∧ j.val = r - 1 ∧ (p.val + q.val) % n = 1
    · rw [ite_eq_left h2] at heq; omega
    · rw [ite_eq_right h2] at heq
      obtain ⟨hrr_eq, hrem_eq⟩ := base_mul_div_unique hbit_lt (Nat.mod_lt _ hn_pos) heq
      have hrr_eq' : rrColor r j.val ((j.val + 1) % r) = rrColor r j.val i.val := by
        rw [hrr_eq, rrColor_symm (by omega)]
      have hsucc_eq := rrColor_inj (by omega) hr_mod j.isLt (Nat.mod_lt _ (by omega)) i.isLt
        (evenOdd_rr_ne_succ hr j) (by omega) hrr_eq'
      have hi := i.isLt; have hj := j.isLt
      have hjtop : j.val + 1 = r := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at hsucc_eq; omega
      have hjr : j.val = r - 1 := by omega
      have hi0 : i.val = 0 := by rw [hjtop, Nat.mod_self] at hsucc_eq; omega
      have hbitj : (if r - 2 ≤ j.val then 1 else 0) = 1 := by rw [ite_eq_left (by omega)]
      rw [hbitj] at hrem_eq
      exact h2 ⟨hi0, hjr, hrem_eq.symm⟩

private lemma evenOdd_hee_hi_info {r n : ℕ} (hr : 4 ≤ r) (hn : 3 ≤ n) (i : Fin r) (p : Fin n) :
    ∀ (j : Fin r) (q : Fin n), i ≠ j →
      (r - 1) * n ≤
        (if i.val < j.val then evenOddEC r n i p j q else evenOddEC r n j q i p) →
      ∃ b : ℕ,
        (if i.val < j.val then evenOddEC r n i p j q else evenOddEC r n j q i p) =
          (r - 1) * n + b ∧
        ((j.val = (i.val + 1) % r ∧ b = (if i.val = r - 1 then 1 else i.val % 2)) ∨
         (j.val = (i.val + r - 1) % r ∧ b = (if i.val = 0 then 1 else (i.val - 1) % 2))) ∧
        (p.val + q.val) % n = (if j.val = (i.val + 1) % r then
          (if r - 2 ≤ i.val then 1 else 0) else (if r - 2 ≤ j.val then 1 else 0)) := by
  intro j q hij hv_ge
  have hn_pos : 0 < n := by omega
  have hc0_lt : ∀ (a b : Fin r) (x y : Fin n),
      rrColor r a.val b.val * n + (x.val + y.val) % n < (r - 1) * n := fun a b x y ↦
    evenOdd_base_lt (rrColor_lt (by omega)) (Nat.mod_lt _ hn_pos)
  have hi := i.isLt; have hj := j.isLt
  dsimp [evenOddEC] at hv_ge ⊢
  by_cases hilt : i.val < j.val
  · rw [ite_eq_left hilt] at hv_ge ⊢
    by_cases hA : j.val = i.val + 1 ∧ (p.val + q.val) % n = (if r - 2 ≤ i.val then 1 else 0)
    · rw [ite_eq_left hA]
      have hmod : j.val = (i.val + 1) % r := by
        rw [hA.1, Nat.mod_eq_of_lt (by omega)]
      refine ⟨i.val % 2, rfl, Or.inl ⟨hmod, ?_⟩, ?_⟩
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_left hmod]; exact hA.2
    · rw [ite_eq_right hA] at hv_ge ⊢
      by_cases hB : i.val = 0 ∧ j.val = r - 1 ∧ (p.val + q.val) % n = 1
      · rw [ite_eq_left hB]
        have hmod : j.val = (i.val + r - 1) % r := by
          rw [hB.1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; exact hB.2.1
        have hne_s : j.val ≠ (i.val + 1) % r := by
          rw [hB.1, hB.2.1, Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨1, rfl, Or.inr ⟨hmod, ?_⟩, ?_⟩
        · rw [ite_eq_left hB.1]
        · rw [ite_eq_right hne_s, ite_eq_left (by omega : r - 2 ≤ j.val)]; exact hB.2.2
      · rw [ite_eq_right hB] at hv_ge
        exact False.elim ((hc0_lt i j p q).not_ge hv_ge)
  · have hjlt : j.val < i.val := by omega
    rw [ite_eq_right hilt] at hv_ge ⊢
    by_cases hA : i.val = j.val + 1 ∧ (q.val + p.val) % n = (if r - 2 ≤ j.val then 1 else 0)
    · rw [ite_eq_left hA]
      have hmod : j.val = (i.val + r - 1) % r := by
        have hrw : i.val + r - 1 = j.val + r := by omega
        rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hne_s : j.val ≠ (i.val + 1) % r := by
        by_cases htop : i.val + 1 = r
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨j.val % 2, rfl, Or.inr ⟨hmod, ?_⟩, ?_⟩
      · rw [ite_eq_right (by omega : i.val ≠ 0), hA.1]; simp
      · rw [ite_eq_right hne_s, Nat.add_comm p.val q.val]; exact hA.2
    · rw [ite_eq_right hA] at hv_ge ⊢
      by_cases hB : j.val = 0 ∧ i.val = r - 1 ∧ (q.val + p.val) % n = 1
      · rw [ite_eq_left hB]
        have hmod : j.val = (i.val + 1) % r := by
          rw [hB.2.1, Nat.sub_add_cancel (by omega), Nat.mod_self]; exact hB.1
        refine ⟨1, rfl, Or.inl ⟨hmod, ?_⟩, ?_⟩
        · rw [ite_eq_left hB.2.1]
        · rw [ite_eq_left hmod, ite_eq_left (by omega : r - 2 ≤ i.val), Nat.add_comm p.val]
          exact hB.2.2
      · rw [ite_eq_right hB] at hv_ge
        exact False.elim ((hc0_lt j i q p).not_ge hv_ge)

private lemma evenOdd_hee {r n : ℕ} (hr : 4 ≤ r) (hreven : Even r) (hn : 3 ≤ n)
    (u₁ u₂ u₃ : Fin r × Fin n) (h12 : u₁.1 ≠ u₂.1) (h13 : u₁.1 ≠ u₃.1) (hne : u₂ ≠ u₃) :
    (if u₁.1.val < u₂.1.val then evenOddEC r n u₁.1 u₁.2 u₂.1 u₂.2
      else evenOddEC r n u₂.1 u₂.2 u₁.1 u₁.2) ≠
    (if u₁.1.val < u₃.1.val then evenOddEC r n u₁.1 u₁.2 u₃.1 u₃.2
      else evenOddEC r n u₃.1 u₃.2 u₁.1 u₁.2) := by
  rcases u₁ with ⟨i, p⟩; rcases u₂ with ⟨j₁, q₁⟩; rcases u₃ with ⟨j₂, q₂⟩
  dsimp only at h12 h13 hne ⊢
  intro hcol
  have hr_mod : r % 2 = 0 := Nat.even_iff.mp hreven
  have hn_pos : 0 < n := by omega
  let valEdge (v : Fin r × Fin n) : ℕ :=
    if i.val < v.1.val then evenOddEC r n i p v.1 v.2 else evenOddEC r n v.1 v.2 i p
  change valEdge (j₁, q₁) = valEdge (j₂, q₂) at hcol
  have hmod_pq : ∀ q₁ q₂ : Fin n, (p.val + q₁.val) % n = (p.val + q₂.val) % n → q₁ = q₂ :=
    fun q₁ q₂ hm ↦ Fin.ext (equipartite_mod_add_cancel q₁.isLt q₂.isLt p.isLt
      (by simpa [Nat.add_comm] using hm))
  by_cases hj1_hi : valEdge (j₁, q₁) < (r - 1) * n <;>
    by_cases hj2_hi : valEdge (j₂, q₂) < (r - 1) * n
  · have heval : ∀ (j : Fin r) (q : Fin n), i ≠ j → valEdge (j, q) < (r - 1) * n →
        valEdge (j, q) = rrColor r i.val j.val * n + (p.val + q.val) % n := by
      intro j q hij hv_lt
      dsimp [valEdge, evenOddEC] at hv_lt ⊢
      by_cases hilt : i.val < j.val
      · rw [ite_eq_left hilt] at hv_lt ⊢
        by_cases hA : j.val = i.val + 1 ∧ (p.val + q.val) % n = (if r - 2 ≤ i.val then 1 else 0)
        · rw [ite_eq_left hA] at hv_lt; omega
        · rw [ite_eq_right hA] at hv_lt ⊢
          by_cases hB : i.val = 0 ∧ j.val = r - 1 ∧ (p.val + q.val) % n = 1
          · rw [ite_eq_left hB] at hv_lt; omega
          · rw [ite_eq_right hB]
      · have hjlt : j.val < i.val := by omega
        rw [ite_eq_right hilt] at hv_lt ⊢
        by_cases hA : i.val = j.val + 1 ∧ (q.val + p.val) % n = (if r - 2 ≤ j.val then 1 else 0)
        · rw [ite_eq_left hA] at hv_lt; omega
        · rw [ite_eq_right hA] at hv_lt ⊢
          by_cases hB : j.val = 0 ∧ i.val = r - 1 ∧ (q.val + p.val) % n = 1
          · rw [ite_eq_left hB] at hv_lt; omega
          · rw [ite_eq_right hB, rrColor_symm (fun h ↦ hij (Fin.ext h.symm)), Nat.add_comm q.val]
    rw [heval j₁ q₁ h12 hj1_hi, heval j₂ q₂ h13 hj2_hi] at hcol
    obtain ⟨hrr_eq, hrem_eq⟩ := base_mul_div_unique
      (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) hcol
    have hj_eq : j₁ = j₂ := Fin.ext (rrColor_inj (by omega) hr_mod i.isLt j₁.isLt j₂.isLt
      (fun h ↦ h12 (Fin.ext h)) (fun h ↦ h13 (Fin.ext h)) hrr_eq)
    subst hj_eq
    exact hne (Prod.ext rfl (hmod_pq q₁ q₂ hrem_eq))
  · omega
  · omega
  · dsimp [valEdge] at hcol hj1_hi hj2_hi
    obtain ⟨b₁, hb1_eq, hinfo1, hrem1⟩ := evenOdd_hee_hi_info hr hn i p j₁ q₁ h12 (by omega)
    obtain ⟨b₂, hb2_eq, hinfo2, hrem2⟩ := evenOdd_hee_hi_info hr hn i p j₂ q₂ h13 (by omega)
    rw [hb1_eq, hb2_eq] at hcol
    have hb_eq : b₁ = b₂ := Nat.add_left_cancel hcol
    subst hb_eq
    rcases hinfo1 with ⟨hj1_s, hb1_s⟩ | ⟨hj1_p, hb1_p⟩ <;>
      rcases hinfo2 with ⟨hj2_s, hb2_s⟩ | ⟨hj2_p, hb2_p⟩
    · have hj_eq : j₁ = j₂ := Fin.ext (hj1_s.trans hj2_s.symm)
      subst hj_eq
      exact hne (Prod.ext rfl (hmod_pq q₁ q₂ (hrem1.trans hrem2.symm)))
    · rw [hb1_s] at hb2_p
      have hi := i.isLt; have hr_mod2 : (r - 1) % 2 = 1 := by omega
      split_ifs at hb2_p <;> omega
    · rw [hb1_p] at hb2_s
      have hi := i.isLt; have hr_mod2 : (r - 1) % 2 = 1 := by omega
      split_ifs at hb2_s <;> omega
    · have hj_eq : j₁ = j₂ := Fin.ext (hj1_p.trans hj2_p.symm)
      subst hj_eq
      exact hne (Prod.ext rfl (hmod_pq q₁ q₂ (hrem1.trans hrem2.symm)))

/-- Bermond Case 3: `(r - 1) * n + 2`-total-coloring of `completeEquipartiteGraph r n` for
even `r ≥ 4` and odd `n ≥ 3`. -/
private theorem colorable_completeEquipartiteGraph_even_odd {r n : ℕ}
    (hr : 4 ≤ r) (hreven : Even r) (hn : 3 ≤ n) :
    (completeEquipartiteGraph r n).totalGraph.Colorable ((r - 1) * n + 2) := by
  have hn_pos : 0 < n := by omega
  have hec_spec_lt : ∀ (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n),
      i.val < j.val → evenOddEC r n i p j q < (r - 1) * n + 2 := by
    intro i p j q _
    dsimp [evenOddEC]
    by_cases h1 : j.val = i.val + 1 ∧ (p.val + q.val) % n = (if r - 2 ≤ i.val then 1 else 0)
    · rw [ite_eq_left h1]; have := Nat.mod_lt i.val (by decide : 0 < 2); omega
    · rw [ite_eq_right h1]
      by_cases h2 : i.val = 0 ∧ j.val = r - 1 ∧ (p.val + q.val) % n = 1
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]
        exact lt_trans (evenOdd_base_lt (rrColor_lt (by omega)) (Nat.mod_lt _ hn_pos)) (by omega)
  have hvc_lt : ∀ (i : Fin r) (p : Fin n), evenOddVC r n i p < (r - 1) * n + 2 := fun i p ↦ by
    dsimp [evenOddVC]
    exact lt_trans (evenOdd_base_lt (rrColor_lt (by omega)) (by split_ifs <;> omega)) (by omega)
  exact ⟨mkEquipartiteTotalColoring (evenOddVC r n) (evenOddEC r n) hvc_lt hec_spec_lt
    (evenOdd_hvv hr hreven hn) (evenOdd_hve_lo hr hreven hn) (evenOdd_hve_hi hr hreven hn)
    (evenOdd_hee hr hreven hn)⟩

/-- Bermond Case 4: `(r - 1) * n + 1`-total-coloring for odd `r ≥ 3` and even `n ≥ 2`. -/
private theorem colorable_completeEquipartiteGraph_odd_even {r n : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) (hn : 2 ≤ n) (hneven : Even n) :
    (completeEquipartiteGraph r n).totalGraph.Colorable ((r - 1) * n + 1) := by
  have hr_mod : r % 2 = 1 := Nat.odd_iff.mp hrodd
  have hn_mod : n % 2 = 0 := Nat.even_iff.mp hneven
  let vc (i : Fin r) (_ : Fin n) : ℕ := i.val
  let ec (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) : ℕ :=
    if p = q then ((i.val + j.val) * ((r + 1) / 2)) % r
    else
      let u := if p.val < q.val then i.val else j.val
      let v := if p.val < q.val then j.val else i.val
      r + rrColor n p.val q.val * (r - 1) + ((v + r - u) % r - 1)
  have hec_lt : ∀ i p j q, i.val < j.val → ec i p j q < (r - 1) * n + 1 := by
    intro i p j q hij
    dsimp [ec]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq]
      have h1 := Nat.mod_lt ((i.val + j.val) * ((r + 1) / 2)) (by omega : 0 < r)
      have h2 : r ≤ (r - 1) * n := by
        have : 2 * (r - 1) ≤ (r - 1) * n := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hn
        omega
      omega
    · rw [ite_eq_right hpq]
      have hrr : rrColor n p.val q.val < n - 1 := rrColor_lt hn
      have hd := ordered_cyclic_diff_sub_one_lt (p.val < q.val) (i := i) (j := j) (by omega)
      have hmul : (rrColor n p.val q.val + 1) * (r - 1) ≤ (n - 1) * (r - 1) :=
        Nat.mul_le_mul_right (r - 1) hrr
      have hr1 : 1 ≤ r := by omega
      have hn1 : 1 ≤ n := by omega
      have hrew : (r - 1) * n + 1 = r + (n - 1) * (r - 1) := by zify [hr1, hn1]; ring
      rw [hrew]; nlinarith
  have hve : ∀ (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) (hij : i.val < j.val)
      (k : Fin r), k = i ∨ k = j → vc k (if k = i then p else q) ≠ ec i p j q := by
    intro i p j q hij k hk hcol
    dsimp [vc, ec] at hcol
    by_cases hpq : p = q
    · rw [ite_eq_left hpq] at hcol
      have hdiag := self_add_mul_inv2_eq hr_mod k.isLt
      rcases hk with rfl | rfl
      · have heq := add_mul_inv2_inj hr_mod k.isLt j.isLt
          (by rw [Nat.add_comm k.val j.val] at hcol; exact hdiag.trans hcol)
        omega
      · have heq := add_mul_inv2_inj hr_mod k.isLt i.isLt (hdiag.trans hcol)
        omega
    · rw [ite_eq_right hpq] at hcol
      have := k.isLt; omega
  refine ⟨mkEquipartiteTotalColoring vc ec
    (fun i _ ↦ lt_of_lt_of_le i.isLt (by
      have : 2 * (r - 1) ≤ (r - 1) * n := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hn
      omega))
    hec_lt
    (fun i _ j _ hij hcol ↦ by dsimp [vc] at hcol; omega)
    (fun i p j q hij hcol ↦ hve i p j q hij i (Or.inl rfl) (by simpa using hcol))
    (fun i p j q hij hcol ↦ hve i p j q hij j (Or.inr rfl) (by
      have hne : j ≠ i := fun h ↦ by subst h; omega
      simpa [hne] using hcol))
    ?_⟩
  rintro ⟨i, p⟩ ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ h12 h13 hne hcol
  have heval : ∀ (j : Fin r) (q : Fin n), i ≠ j →
      (if i.val < j.val then ec i p j q else ec j q i p) =
        if p = q then ((i.val + j.val) * ((r + 1) / 2)) % r
        else
          let u := if p.val < q.val then i.val else j.val
          let v := if p.val < q.val then j.val else i.val
          r + rrColor n p.val q.val * (r - 1) + ((v + r - u) % r - 1) := by
    intro j q hij
    dsimp [ec]
    by_cases hilt : i.val < j.val
    · rw [ite_eq_left hilt]
    · rw [ite_eq_right hilt]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq.symm, ite_eq_left hpq, Nat.add_comm j.val i.val]
      · have hqp : q ≠ p := fun h ↦ hpq h.symm
        rw [ite_eq_right hqp, ite_eq_right hpq, rrColor_symm (fun h ↦ hpq (Fin.ext h))]
        by_cases hpq_lt : p.val < q.val
        · simp only [ite_eq_left hpq_lt, ite_eq_right (by omega : ¬q.val < p.val)]
        · simp only [ite_eq_right hpq_lt, ite_eq_left (by omega : q.val < p.val)]
  rw [heval j₁ q₁ h12, heval j₂ q₂ h13] at hcol
  by_cases h1 : p = q₁ <;> by_cases h2 : p = q₂
  · rw [ite_eq_left h1, ite_eq_left h2] at hcol
    have heq := add_mul_inv2_inj hr_mod j₁.isLt j₂.isLt (by
      rw [Nat.add_comm j₁.val i.val, Nat.add_comm j₂.val i.val]; exact hcol)
    exact hne (Prod.ext (Fin.ext heq) (h1.symm.trans h2))
  · rw [ite_eq_left h1, ite_eq_right h2] at hcol
    have hlt_r := Nat.mod_lt ((i.val + j₁.val) * ((r + 1) / 2)) (by omega : 0 < r)
    rw [hcol] at hlt_r
    dsimp only at hlt_r
    have hge1 : r ≤ (r + rrColor n p.val q₂.val * (r - 1)) +
        (((if p.val < q₂.val then j₂.val else i.val) + r -
          (if p.val < q₂.val then i.val else j₂.val)) % r - 1) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hnz : 1 ≤ ((if p.val < q₂.val then j₂.val else i.val) + r -
        (if p.val < q₂.val then i.val else j₂.val)) % r := by
      by_cases hpq_lt : p.val < q₂.val
      · simp only [ite_true, hpq_lt]; exact (cyclic_diff_nz i.isLt j₂.isLt (by omega)).1
      · simp only [ite_false, hpq_lt]; exact (cyclic_diff_nz j₂.isLt i.isLt (by omega)).1
    omega
  · rw [ite_eq_right h1, ite_eq_left h2] at hcol
    have hlt_r := Nat.mod_lt ((i.val + j₂.val) * ((r + 1) / 2)) (by omega : 0 < r)
    rw [← hcol] at hlt_r
    dsimp only at hlt_r
    have hge1 : r ≤ (r + rrColor n p.val q₁.val * (r - 1)) +
        (((if p.val < q₁.val then j₁.val else i.val) + r -
          (if p.val < q₁.val then i.val else j₁.val)) % r - 1) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hnz : 1 ≤ ((if p.val < q₁.val then j₁.val else i.val) + r -
        (if p.val < q₁.val then i.val else j₁.val)) % r := by
      by_cases hpq_lt : p.val < q₁.val
      · simp only [ite_true, hpq_lt]; exact (cyclic_diff_nz i.isLt j₁.isLt (by omega)).1
      · simp only [ite_false, hpq_lt]; exact (cyclic_diff_nz j₁.isLt i.isLt (by omega)).1
    omega
  · rw [ite_eq_right h1, ite_eq_right h2] at hcol
    have hadd := Nat.add_left_cancel (by simpa only [Nat.add_assoc] using hcol)
    have hd1 := ordered_cyclic_diff_sub_one_lt (p.val < q₁.val)
      (fun h ↦ h12 (Fin.ext h))
    have hd2 := ordered_cyclic_diff_sub_one_lt (p.val < q₂.val)
      (fun h ↦ h13 (Fin.ext h))
    obtain ⟨hrr_eq, hdiff_eq⟩ := base_mul_div_unique hd1 hd2 hadd
    have hq_eq : q₁ = q₂ := Fin.ext (rrColor_inj hn hn_mod p.isLt q₁.isLt q₂.isLt
      (fun h ↦ h1 (Fin.ext h)) (fun h ↦ h2 (Fin.ext h)) hrr_eq)
    subst hq_eq
    by_cases hpq : p.val < q₁.val
    · simp only [ite_eq_left hpq] at hdiff_eq
      exact hne (Prod.ext (Fin.ext (cyclic_diff_inj_v i.isLt j₁.isLt j₂.isLt
        (fun h ↦ h12 (Fin.ext h)) (fun h ↦ h13 (Fin.ext h)) hdiff_eq)) rfl)
    · simp only [ite_eq_right hpq] at hdiff_eq
      exact hne (Prod.ext (Fin.ext (cyclic_diff_inj_u j₁.isLt j₂.isLt i.isLt
        (fun h ↦ h12 (Fin.ext h.symm)) (fun h ↦ h13 (Fin.ext h.symm)) hdiff_eq)) rfl)

private def evenEvenVC {r n : ℕ} (i : Fin r) (_ : Fin n) : ℕ := i.val

private def evenEvenEC (r n : ℕ) (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) : ℕ :=
  if p = q then r + rrColor r i.val j.val
  else
    let u := if p.val < q.val then i.val else j.val
    let v := if p.val < q.val then j.val else i.val
    if rrColor n p.val q.val = 0 then idempLatin r u v
    else (2 * r - 1) + (rrColor n p.val q.val - 1) * (r - 1) + ((v + r - u) % r - 1)

private lemma evenEven_hee {r n : ℕ} (hr : 4 ≤ r) (hreven : Even r) (hn : 2 ≤ n) (hneven : Even n)
    (u₁ u₂ u₃ : Fin r × Fin n) (h12 : u₁.1 ≠ u₂.1) (h13 : u₁.1 ≠ u₃.1) (hne : u₂ ≠ u₃) :
    (if u₁.1.val < u₂.1.val then evenEvenEC r n u₁.1 u₁.2 u₂.1 u₂.2
      else evenEvenEC r n u₂.1 u₂.2 u₁.1 u₁.2) ≠
    (if u₁.1.val < u₃.1.val then evenEvenEC r n u₁.1 u₁.2 u₃.1 u₃.2
      else evenEvenEC r n u₃.1 u₃.2 u₁.1 u₁.2) := by
  rcases u₁ with ⟨i, p⟩; rcases u₂ with ⟨j₁, q₁⟩; rcases u₃ with ⟨j₂, q₂⟩
  dsimp only at h12 h13 hne ⊢
  intro hcol
  have hr_mod : r % 2 = 0 := Nat.even_iff.mp hreven
  have hn_mod : n % 2 = 0 := Nat.even_iff.mp hneven
  have heval : ∀ (j : Fin r) (q : Fin n), i ≠ j →
      (if i.val < j.val then evenEvenEC r n i p j q else evenEvenEC r n j q i p) =
        if p = q then r + rrColor r i.val j.val
        else
          let u := if p.val < q.val then i.val else j.val
          let v := if p.val < q.val then j.val else i.val
          if rrColor n p.val q.val = 0 then idempLatin r u v
          else (2 * r - 1) + (rrColor n p.val q.val - 1) * (r - 1) + ((v + r - u) % r - 1) := by
    intro j q hij
    dsimp [evenEvenEC]
    by_cases hilt : i.val < j.val
    · rw [ite_eq_left hilt]
    · rw [ite_eq_right hilt]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq.symm, ite_eq_left hpq, rrColor_symm (fun h ↦ hij (Fin.ext h.symm))]
      · have hqp : q ≠ p := fun h ↦ hpq h.symm
        rw [ite_eq_right hqp, ite_eq_right hpq, rrColor_symm (fun h ↦ hpq (Fin.ext h))]
        by_cases hpq_lt : p.val < q.val
        · simp only [ite_eq_left hpq_lt, ite_eq_right (by omega : ¬q.val < p.val)]
        · simp only [ite_eq_right hpq_lt, ite_eq_left (by omega : q.val < p.val)]
  rw [heval j₁ q₁ h12, heval j₂ q₂ h13] at hcol
  by_cases h1 : p = q₁ <;> by_cases h2 : p = q₂
  · rw [ite_eq_left h1, ite_eq_left h2] at hcol
    have heq := rrColor_inj (by omega) hr_mod i.isLt j₁.isLt j₂.isLt
      (fun h ↦ h12 (Fin.ext h)) (fun h ↦ h13 (Fin.ext h)) (Nat.add_left_cancel hcol)
    exact hne (Prod.ext (Fin.ext heq) (h1.symm.trans h2))
  · rw [ite_eq_left h1, ite_eq_right h2] at hcol
    by_cases hz2 : rrColor n p.val q₂.val = 0
    · rw [ite_eq_left hz2] at hcol
      have := idempLatin_lt hr (a := if p.val < q₂.val then i.val else j₂.val)
        (b := if p.val < q₂.val then j₂.val else i.val)
      omega
    · rw [ite_eq_right hz2] at hcol
      have := rrColor_lt (M := r) (u := i.val) (v := j₁.val) (by omega)
      omega
  · rw [ite_eq_right h1, ite_eq_left h2] at hcol
    by_cases hz1 : rrColor n p.val q₁.val = 0
    · rw [ite_eq_left hz1] at hcol
      have := idempLatin_lt hr (a := if p.val < q₁.val then i.val else j₁.val)
        (b := if p.val < q₁.val then j₁.val else i.val)
      omega
    · rw [ite_eq_right hz1] at hcol
      have := rrColor_lt (M := r) (u := i.val) (v := j₂.val) (by omega)
      omega
  · rw [ite_eq_right h1, ite_eq_right h2] at hcol
    by_cases hz1 : rrColor n p.val q₁.val = 0 <;> by_cases hz2 : rrColor n p.val q₂.val = 0
    · rw [ite_eq_left hz1, ite_eq_left hz2] at hcol
      have hq_eq : q₁ = q₂ := Fin.ext (rrColor_inj hn hn_mod p.isLt q₁.isLt q₂.isLt
        (fun h ↦ h1 (Fin.ext h)) (fun h ↦ h2 (Fin.ext h)) (hz1.trans hz2.symm))
      subst hq_eq
      by_cases hpq : p.val < q₁.val
      · simp only [ite_eq_left hpq] at hcol
        exact hne (Prod.ext (Fin.ext (idempLatin_row_inj hr hr_mod i.isLt j₁.isLt j₂.isLt hcol))
          rfl)
      · simp only [ite_eq_right hpq] at hcol
        exact hne (Prod.ext (Fin.ext (idempLatin_col_inj hr hr_mod j₁.isLt j₂.isLt i.isLt hcol))
          rfl)
    · rw [ite_eq_left hz1, ite_eq_right hz2] at hcol
      have := idempLatin_lt hr (a := if p.val < q₁.val then i.val else j₁.val)
        (b := if p.val < q₁.val then j₁.val else i.val)
      omega
    · rw [ite_eq_right hz1, ite_eq_left hz2] at hcol
      have := idempLatin_lt hr (a := if p.val < q₂.val then i.val else j₂.val)
        (b := if p.val < q₂.val then j₂.val else i.val)
      omega
    · rw [ite_eq_right hz1, ite_eq_right hz2] at hcol
      have hadd := Nat.add_left_cancel (by simpa only [Nat.add_assoc] using hcol)
      have hd1 := ordered_cyclic_diff_sub_one_lt (p.val < q₁.val) (fun h ↦ h12 (Fin.ext h))
      have hd2 := ordered_cyclic_diff_sub_one_lt (p.val < q₂.val) (fun h ↦ h13 (Fin.ext h))
      obtain ⟨hrr_sub, hdiff_eq⟩ := base_mul_div_unique hd1 hd2 hadd
      have hrr_eq : rrColor n p.val q₁.val = rrColor n p.val q₂.val := by omega
      have hq_eq : q₁ = q₂ := Fin.ext (rrColor_inj hn hn_mod p.isLt q₁.isLt q₂.isLt
        (fun h ↦ h1 (Fin.ext h)) (fun h ↦ h2 (Fin.ext h)) hrr_eq)
      subst hq_eq
      by_cases hpq : p.val < q₁.val
      · simp only [ite_eq_left hpq] at hdiff_eq
        exact hne (Prod.ext (Fin.ext (cyclic_diff_inj_v i.isLt j₁.isLt j₂.isLt
          (fun h ↦ h12 (Fin.ext h)) (fun h ↦ h13 (Fin.ext h)) hdiff_eq)) rfl)
      · simp only [ite_eq_right hpq] at hdiff_eq
        exact hne (Prod.ext (Fin.ext (cyclic_diff_inj_u j₁.isLt j₂.isLt i.isLt
          (fun h ↦ h12 (Fin.ext h.symm)) (fun h ↦ h13 (Fin.ext h.symm)) hdiff_eq)) rfl)

/-- Bermond Case 5: `(r - 1) * n + 1`-total-coloring for even `r ≥ 4` and even `n ≥ 2`. -/
private theorem colorable_completeEquipartiteGraph_even_even {r n : ℕ}
    (hr : 4 ≤ r) (hreven : Even r) (hn : 2 ≤ n) (hneven : Even n) :
    (completeEquipartiteGraph r n).totalGraph.Colorable ((r - 1) * n + 1) := by
  have hr_mod : r % 2 = 0 := Nat.even_iff.mp hreven
  have hlt_total : 2 * r - 1 ≤ (r - 1) * n + 1 := by
    have : (r - 1) * 2 ≤ (r - 1) * n := Nat.mul_le_mul_left (r - 1) hn; omega
  have hec_lt : ∀ i p j q, i.val < j.val → evenEvenEC r n i p j q < (r - 1) * n + 1 := by
    intro i p j q hij
    dsimp [evenEvenEC]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq]; have := rrColor_lt (M := r) (u := i.val) (v := j.val) (by omega); omega
    · rw [ite_eq_right hpq]
      by_cases hrr0 : rrColor n p.val q.val = 0
      · rw [ite_eq_left hrr0]
        have := idempLatin_lt (M := r) (a := if p.val < q.val then i.val else j.val)
          (b := if p.val < q.val then j.val else i.val) hr
        omega
      · rw [ite_eq_right hrr0]
        have hrr : rrColor n p.val q.val < n - 1 := rrColor_lt hn
        have hd := ordered_cyclic_diff_sub_one_lt (p.val < q.val) (i := i) (j := j) (by omega)
        have hmul : ((rrColor n p.val q.val - 1) + 1) * (r - 1) ≤ (n - 2) * (r - 1) :=
          Nat.mul_le_mul_right (r - 1) (by omega)
        have hr1 : 1 ≤ r := by omega
        have h2r : 1 ≤ 2 * r := by omega
        have hn2 : 2 ≤ n := hn
        have hrew : (r - 1) * n + 1 = (2 * r - 1) + (n - 2) * (r - 1) := by
          zify [hr1, h2r, hn2]; ring
        rw [hrew]; nlinarith
  have hve : ∀ (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) (hij : i.val < j.val)
      (k : Fin r), k = i ∨ k = j →
      evenEvenVC (r := r) (n := n) k (if k = i then p else q) ≠ evenEvenEC r n i p j q := by
    intro i p j q hij k hk hcol
    dsimp [evenEvenVC, evenEvenEC] at hcol
    by_cases hpq : p = q
    · rw [ite_eq_left hpq] at hcol; have := k.isLt; omega
    · rw [ite_eq_right hpq] at hcol
      by_cases hrr0 : rrColor n p.val q.val = 0
      · rw [ite_eq_left hrr0] at hcol
        rcases hk with rfl | rfl
        · by_cases hpq_lt : p.val < q.val
          · rw [ite_eq_left hpq_lt, ite_eq_left hpq_lt] at hcol
            have hd := (idempLatin_diag hr hr_mod k.isLt).trans hcol
            exact (by omega : k.val ≠ j.val) (idempLatin_row_inj hr hr_mod k.isLt k.isLt j.isLt hd)
          · rw [ite_eq_right hpq_lt, ite_eq_right hpq_lt] at hcol
            have hd := (idempLatin_diag hr hr_mod k.isLt).trans hcol
            exact (by omega : k.val ≠ j.val) (idempLatin_col_inj hr hr_mod k.isLt j.isLt k.isLt hd)
        · by_cases hpq_lt : p.val < q.val
          · rw [ite_eq_left hpq_lt, ite_eq_left hpq_lt] at hcol
            have hd := (idempLatin_diag hr hr_mod k.isLt).trans hcol
            exact (by omega : k.val ≠ i.val) (idempLatin_col_inj hr hr_mod k.isLt i.isLt k.isLt hd)
          · rw [ite_eq_right hpq_lt, ite_eq_right hpq_lt] at hcol
            have hd := (idempLatin_diag hr hr_mod k.isLt).trans hcol
            exact (by omega : k.val ≠ i.val) (idempLatin_row_inj hr hr_mod k.isLt k.isLt i.isLt hd)
      · rw [ite_eq_right hrr0] at hcol
        have := k.isLt; omega
  exact ⟨mkEquipartiteTotalColoring (evenEvenVC (r := r) (n := n)) (evenEvenEC r n)
    (fun i _ ↦ lt_of_lt_of_le i.isLt (by omega))
    hec_lt
    (fun i _ j _ hij hcol ↦ by dsimp [evenEvenVC] at hcol; omega)
    (fun i p j q hij hcol ↦ hve i p j q hij i (Or.inl rfl) (by simpa using hcol))
    (fun i p j q hij hcol ↦ hve i p j q hij j (Or.inr rfl) (by
      have hne : j ≠ i := fun h ↦ by subst h; omega
      simpa [hne] using hcol))
    (evenEven_hee hr hreven hn hneven)⟩

private def threeOddVC (n : ℕ) (i : Fin 3) (p : Fin n) : ℕ :=
  if i.val = 0 then 2 * n else if i.val = 1 then p.val else n + p.val

private def threeOddEC (n : ℕ) (i : Fin 3) (p : Fin n) (j : Fin 3) (q : Fin n) : ℕ :=
  let s := ((p.val + q.val) * ((n + 1) / 2)) % n
  let d := (q.val + n - p.val) % n
  if i.val = 0 ∧ j.val = 1 then
    if d ≠ 0 ∧ d % 2 = 0 then s else n + s
  else if i.val = 0 ∧ j.val = 2 then
    if d = 0 ∨ d % 2 = 1 then s else n + s
  else
    if p = q then 2 * n else if d % 2 = 0 then s else n + s

private lemma threeOdd_hd_opp {n a b : ℕ} (hnodd : Odd n) (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (b + n - a) % n % 2 ≠ (a + n - b) % n % 2 := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  rw [cyclic_diff_val ha hb, cyclic_diff_val hb ha]; split_ifs <;> omega

private lemma threeOdd_hd_zero_iff {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (b + n - a) % n = 0 ↔ a = b := by
  rw [cyclic_diff_val ha hb]; split_ifs <;> omega

private lemma threeOdd_hve_lo {n : ℕ} (hn : 0 < n) (hnodd : Odd n)
    (i : Fin 3) (p : Fin n) (j : Fin 3) (q : Fin n) (hij : i.val < j.val) :
    threeOddVC n i p ≠ threeOddEC n i p j q := by
  intro hcol
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hs_lt := Nat.mod_lt ((p.val + q.val) * ((n + 1) / 2)) hn
  have hdiag := self_add_mul_inv2_eq hn_mod p.isLt
  dsimp [threeOddVC, threeOddEC] at hcol
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0] at hcol
    split_ifs at hcol <;> omega
  · have hi1 : i.val = 1 := by omega
    rw [ite_eq_right hi0, ite_eq_left hi1,
      ite_eq_right (by omega : ¬(i.val = 0 ∧ j.val = 1)),
      ite_eq_right (by omega : ¬(i.val = 0 ∧ j.val = 2))] at hcol
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl] at hcol; omega
    · rw [ite_eq_right hpq] at hcol
      by_cases hpar : (q.val + n - p.val) % n % 2 = 0
      · rw [ite_eq_left hpar] at hcol
        exact hpq (Fin.ext (add_mul_inv2_inj hn_mod p.isLt q.isLt
          (hdiag.trans (by rw [Nat.add_comm p.val q.val] at hcol; exact hcol))))
      · rw [ite_eq_right hpar] at hcol; omega

private lemma threeOdd_hve_hi {n : ℕ} (hn : 0 < n) (hnodd : Odd n)
    (i : Fin 3) (p : Fin n) (j : Fin 3) (q : Fin n) (hij : i.val < j.val) :
    threeOddVC n j q ≠ threeOddEC n i p j q := by
  intro hcol
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hs_lt := Nat.mod_lt ((p.val + q.val) * ((n + 1) / 2)) hn
  have hdiag := self_add_mul_inv2_eq hn_mod q.isLt
  have hs_inj_left : ∀ {p₁ p₂ q' : Fin n},
      ((p₁.val + q'.val) * ((n + 1) / 2)) % n =
        ((p₂.val + q'.val) * ((n + 1) / 2)) % n → p₁ = p₂ :=
    fun {p₁ p₂ _} heq ↦ Fin.ext (add_mul_inv2_inj hn_mod p₁.isLt p₂.isLt heq)
  dsimp [threeOddVC, threeOddEC] at hcol
  by_cases hj1 : j.val = 1
  · have hi0 : i.val = 0 := by omega
    rw [ite_eq_right (by omega : ¬j.val = 0), ite_eq_left hj1,
      ite_eq_left ⟨hi0, hj1⟩] at hcol
    by_cases hA : (q.val + n - p.val) % n ≠ 0 ∧ (q.val + n - p.val) % n % 2 = 0
    · rw [ite_eq_left hA] at hcol
      have hpq : p = q := (hs_inj_left (p₁ := q) (p₂ := p) (hdiag.trans hcol)).symm
      subst hpq; exact hA.1 ((threeOdd_hd_zero_iff p.isLt p.isLt).mpr rfl)
    · rw [ite_eq_right hA] at hcol; omega
  · have hj2 : j.val = 2 := by omega
    rw [ite_eq_right (by omega : ¬j.val = 0), ite_eq_right hj1,
      ite_eq_right (by omega : ¬(i.val = 0 ∧ j.val = 1))] at hcol
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left ⟨hi0, hj2⟩] at hcol
      by_cases hB : (q.val + n - p.val) % n = 0 ∨ (q.val + n - p.val) % n % 2 = 1
      · rw [ite_eq_left hB] at hcol; omega
      · rw [ite_eq_right hB] at hcol
        have hs_eq : q.val = ((p.val + q.val) * ((n + 1) / 2)) % n := by omega
        have hpq : p = q := (hs_inj_left (p₁ := q) (p₂ := p) (hdiag.trans hs_eq)).symm
        subst hpq; exact hB (Or.inl ((threeOdd_hd_zero_iff p.isLt p.isLt).mpr rfl))
    · rw [ite_eq_right (by omega : ¬(i.val = 0 ∧ j.val = 2))] at hcol
      by_cases hpq : p = q
      · subst hpq; rw [ite_eq_left rfl] at hcol; omega
      · rw [ite_eq_right hpq] at hcol
        by_cases hpar : (q.val + n - p.val) % n % 2 = 0
        · rw [ite_eq_left hpar] at hcol; omega
        · rw [ite_eq_right hpar] at hcol
          have hs_eq : q.val = ((p.val + q.val) * ((n + 1) / 2)) % n := by omega
          exact hpq (hs_inj_left (p₁ := q) (p₂ := p) (hdiag.trans hs_eq)).symm

private lemma threeOdd_ec_band {n : ℕ} (hnodd : Odd n) (i j : Fin 3) (p q : Fin n) :
    (p = q → threeOddEC n i p j q =
      if i.val = 0 ∧ j.val = 1 then n + p.val
      else if i.val = 0 ∧ j.val = 2 then p.val
      else 2 * n) ∧
    (p ≠ q → ∃ b : ℕ, b < 2 ∧
      threeOddEC n i p j q = b * n + ((p.val + q.val) * ((n + 1) / 2)) % n) := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hdiag := self_add_mul_inv2_eq hn_mod p.isLt
  constructor
  · rintro rfl; dsimp [threeOddEC]; rw [(threeOdd_hd_zero_iff p.isLt p.isLt).mpr rfl]
    by_cases h01 : i.val = 0 ∧ j.val = 1
    · rw [ite_eq_left h01, ite_eq_left h01, ite_eq_right (by decide : ¬(0 ≠ 0 ∧ 0 % 2 = 0))]
      exact congrArg (n + ·) hdiag
    · by_cases h02 : i.val = 0 ∧ j.val = 2
      · rw [ite_eq_right h01, ite_eq_left h02, ite_eq_right h01, ite_eq_left h02,
          ite_eq_left (Or.inl rfl)]
        exact hdiag
      · rw [ite_eq_right h01, ite_eq_right h02, ite_eq_right h01, ite_eq_right h02,
          ite_eq_left rfl]
  · intro hpq; dsimp [threeOddEC]; split_ifs
    · exact ⟨0, by decide, by ring⟩
    · exact ⟨1, by decide, by ring⟩
    · exact ⟨0, by decide, by ring⟩
    · exact ⟨1, by decide, by ring⟩
    · exact ⟨0, by decide, by ring⟩
    · exact ⟨1, by decide, by ring⟩

private lemma threeOdd_hee_off {n : ℕ} (hn : 0 < n) (hnodd : Odd n)
    (i : Fin 3) (p : Fin n) (j₁ j₂ : Fin 3) (q₁ q₂ : Fin n)
    (h12 : i ≠ j₁) (h13 : i ≠ j₂) (hne : (j₁, q₁) ≠ (j₂, q₂))
    (h1 : p ≠ q₁) (h2 : p ≠ q₂)
    (hcol : (if i.val < j₁.val then threeOddEC n i p j₁ q₁ else threeOddEC n j₁ q₁ i p) =
      (if i.val < j₂.val then threeOddEC n i p j₂ q₂ else threeOddEC n j₂ q₂ i p)) : False := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hs_lt : ∀ p' q' : Fin n, ((p'.val + q'.val) * ((n + 1) / 2)) % n < n :=
    fun _ _ ↦ Nat.mod_lt _ hn
  have hb : ∀ {j : Fin 3} {q : Fin n}, i ≠ j → p ≠ q →
      (if i.val < j.val then threeOddEC n i p j q else threeOddEC n j q i p) % n =
        ((p.val + q.val) * ((n + 1) / 2)) % n := by
    intro j q hij hpq
    by_cases hlt : i.val < j.val
    · obtain ⟨b, _, heq⟩ := (threeOdd_ec_band hnodd i j p q).2 hpq
      rw [ite_eq_left hlt, heq, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hs_lt p q)]
    · obtain ⟨b, _, heq⟩ := (threeOdd_ec_band hnodd j i q p).2 (fun h ↦ hpq h.symm)
      rw [ite_eq_right hlt, heq, Nat.add_comm q.val p.val, Nat.add_comm (b * n),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hs_lt p q)]
  have hs_eq : ((p.val + q₁.val) * ((n + 1) / 2)) % n =
      ((p.val + q₂.val) * ((n + 1) / 2)) % n := by rw [← hb h12 h1, hcol, hb h13 h2]
  have hq_eq : q₁ = q₂ := Fin.ext (add_mul_inv2_inj hn_mod q₁.isLt q₂.isLt
    (by simpa only [Nat.add_comm] using hs_eq))
  subst hq_eq
  have hjne : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext h rfl)
  have hpq_val : p.val ≠ q₁.val := fun h ↦ h1 (Fin.ext h)
  have hi := i.isLt; have hj1 := j₁.isLt; have hj2 := j₂.isLt
  have h12v : i.val ≠ j₁.val := fun h ↦ h12 (Fin.ext h)
  have h13v : i.val ≠ j₂.val := fun h ↦ h13 (Fin.ext h)
  have hjnev : j₁.val ≠ j₂.val := fun h ↦ hjne (Fin.ext h)
  have hdz1 : (q₁.val + n - p.val) % n ≠ 0 :=
    fun hz ↦ h1 (Fin.ext ((threeOdd_hd_zero_iff p.isLt q₁.isLt).mp hz))
  have hdz2 : (p.val + n - q₁.val) % n ≠ 0 :=
    fun hz ↦ h1 (Fin.ext ((threeOdd_hd_zero_iff q₁.isLt p.isLt).mp hz).symm)
  have hpar := threeOdd_hd_opp hnodd p.isLt q₁.isLt hpq_val
  have hpq_sym : q₁ ≠ p := fun h ↦ h1 h.symm
  have h01 : ∀ {a b : Fin 3}, a.val = 0 → b.val = 1 →
      (if a.val < b.val then threeOddEC n a p b q₁ else threeOddEC n b q₁ a p) =
        if (q₁.val + n - p.val) % n ≠ 0 ∧ (q₁.val + n - p.val) % n % 2 = 0 then
          ((p.val + q₁.val) * ((n + 1) / 2)) % n
        else n + ((p.val + q₁.val) * ((n + 1) / 2)) % n :=
    fun ha hb ↦ by dsimp [threeOddEC]; simp [ha, hb]
  have h02 : ∀ {a b : Fin 3}, a.val = 0 → b.val = 2 →
      (if a.val < b.val then threeOddEC n a p b q₁ else threeOddEC n b q₁ a p) =
        if (q₁.val + n - p.val) % n = 0 ∨ (q₁.val + n - p.val) % n % 2 = 1 then
          ((p.val + q₁.val) * ((n + 1) / 2)) % n
        else n + ((p.val + q₁.val) * ((n + 1) / 2)) % n :=
    fun ha hb ↦ by dsimp [threeOddEC]; simp [ha, hb]
  have h12_ev : ∀ {a b : Fin 3}, a.val = 1 → b.val = 2 →
      (if a.val < b.val then threeOddEC n a p b q₁ else threeOddEC n b q₁ a p) =
        if (q₁.val + n - p.val) % n % 2 = 0 then
          ((p.val + q₁.val) * ((n + 1) / 2)) % n
        else n + ((p.val + q₁.val) * ((n + 1) / 2)) % n :=
    fun ha hb ↦ by dsimp [threeOddEC]; simp [ha, hb, h1]
  have h21_ev : ∀ {a b : Fin 3}, a.val = 2 → b.val = 1 →
      (if a.val < b.val then threeOddEC n a p b q₁ else threeOddEC n b q₁ a p) =
        if (p.val + n - q₁.val) % n % 2 = 0 then
          ((p.val + q₁.val) * ((n + 1) / 2)) % n
        else n + ((p.val + q₁.val) * ((n + 1) / 2)) % n :=
    fun ha hb ↦ by dsimp [threeOddEC]; simp [ha, hb, hpq_sym, Nat.add_comm q₁.val p.val]
  have h10_ev : ∀ {a b : Fin 3}, a.val = 1 → b.val = 0 →
      (if a.val < b.val then threeOddEC n a p b q₁ else threeOddEC n b q₁ a p) =
        if (p.val + n - q₁.val) % n ≠ 0 ∧ (p.val + n - q₁.val) % n % 2 = 0 then
          ((p.val + q₁.val) * ((n + 1) / 2)) % n
        else n + ((p.val + q₁.val) * ((n + 1) / 2)) % n :=
    fun ha hb ↦ by dsimp [threeOddEC]; simp [ha, hb, Nat.add_comm q₁.val p.val]
  have h20_ev : ∀ {a b : Fin 3}, a.val = 2 → b.val = 0 →
      (if a.val < b.val then threeOddEC n a p b q₁ else threeOddEC n b q₁ a p) =
        if (p.val + n - q₁.val) % n = 0 ∨ (p.val + n - q₁.val) % n % 2 = 1 then
          ((p.val + q₁.val) * ((n + 1) / 2)) % n
        else n + ((p.val + q₁.val) * ((n + 1) / 2)) % n :=
    fun ha hb ↦ by dsimp [threeOddEC]; simp [ha, hb, Nat.add_comm q₁.val p.val]
  by_cases hi0 : i.val = 0
  · rcases (by omega : j₁.val = 1 ∧ j₂.val = 2 ∨ j₁.val = 2 ∧ j₂.val = 1) with ⟨h1a, h2a⟩ |
      ⟨h1a, h2a⟩
    · rw [h01 hi0 h1a, h02 hi0 h2a] at hcol; split_ifs at hcol <;> omega
    · rw [h02 hi0 h1a, h01 hi0 h2a] at hcol; split_ifs at hcol <;> omega
  · by_cases hi1 : i.val = 1
    · rcases (by omega : j₁.val = 0 ∧ j₂.val = 2 ∨ j₁.val = 2 ∧ j₂.val = 0) with ⟨h1a, h2a⟩ |
        ⟨h1a, h2a⟩
      · rw [h10_ev hi1 h1a, h12_ev hi1 h2a] at hcol; split_ifs at hcol <;> omega
      · rw [h12_ev hi1 h1a, h10_ev hi1 h2a] at hcol; split_ifs at hcol <;> omega
    · have hi2 : i.val = 2 := by omega
      rcases (by omega : j₁.val = 0 ∧ j₂.val = 1 ∨ j₁.val = 1 ∧ j₂.val = 0) with ⟨h1a, h2a⟩ |
        ⟨h1a, h2a⟩
      · rw [h20_ev hi2 h1a, h21_ev hi2 h2a] at hcol; split_ifs at hcol <;> omega
      · rw [h21_ev hi2 h1a, h20_ev hi2 h2a] at hcol; split_ifs at hcol <;> omega

private lemma threeOdd_hee {n : ℕ} (hn : 0 < n) (hnodd : Odd n)
    (u₁ u₂ u₃ : Fin 3 × Fin n) (h12 : u₁.1 ≠ u₂.1) (h13 : u₁.1 ≠ u₃.1) (hne : u₂ ≠ u₃) :
    (if u₁.1.val < u₂.1.val then threeOddEC n u₁.1 u₁.2 u₂.1 u₂.2
      else threeOddEC n u₂.1 u₂.2 u₁.1 u₁.2) ≠
    (if u₁.1.val < u₃.1.val then threeOddEC n u₁.1 u₁.2 u₃.1 u₃.2
      else threeOddEC n u₃.1 u₃.2 u₁.1 u₁.2) := by
  rcases u₁ with ⟨i, p⟩; rcases u₂ with ⟨j₁, q₁⟩; rcases u₃ with ⟨j₂, q₂⟩
  dsimp only at h12 h13 hne ⊢
  intro hcol
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hs_lt : ∀ p' q' : Fin n, ((p'.val + q'.val) * ((n + 1) / 2)) % n < n :=
    fun _ _ ↦ Nat.mod_lt _ hn
  have hs_inj : ∀ {q₁' q₂' : Fin n},
      ((p.val + q₁'.val) * ((n + 1) / 2)) % n =
        ((p.val + q₂'.val) * ((n + 1) / 2)) % n → q₁' = q₂' :=
    fun {q₁' q₂'} heq ↦ Fin.ext (add_mul_inv2_inj hn_mod q₁'.isLt q₂'.isLt
      (by rw [Nat.add_comm q₁'.val p.val, Nat.add_comm q₂'.val p.val]; exact heq))
  have hlt_2n : ∀ (a b : Fin 3) (x y : Fin n), a.val < b.val → x ≠ y →
      threeOddEC n a x b y < 2 * n := by
    intro a b x y hab hxy
    obtain ⟨c, _, heq⟩ := (threeOdd_ec_band hnodd a b x y).2 hxy
    have := hs_lt x y; nlinarith
  have hee_eq_s : ∀ (j : Fin 3) (q : Fin n), i ≠ j →
      ∃ c : ℕ, (if i.val < j.val then threeOddEC n i p j q else threeOddEC n j q i p) =
        if p = q then
          (if i.val ≠ 0 ∧ j.val ≠ 0 then 2 * n
           else if i.val = 1 ∨ j.val = 1 then n + p.val else p.val)
        else c * n + ((p.val + q.val) * ((n + 1) / 2)) % n := by
    intro j q hij
    by_cases hpq : p = q
    · refine ⟨0, ?_⟩; subst hpq; rw [ite_eq_left rfl]
      have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      by_cases hilt : i.val < j.val
      · rw [ite_eq_left hilt, (threeOdd_ec_band hnodd i j p p).1 rfl]; split_ifs <;> omega
      · rw [ite_eq_right hilt, (threeOdd_ec_band hnodd j i p p).1 rfl]
        split_ifs <;> omega
    · by_cases hilt : i.val < j.val
      · obtain ⟨b, _, heq⟩ := (threeOdd_ec_band hnodd i j p q).2 hpq
        exact ⟨b, by rw [ite_eq_left hilt, ite_eq_right hpq, heq]⟩
      · obtain ⟨b, _, heq⟩ := (threeOdd_ec_band hnodd j i q p).2 (fun h ↦ hpq h.symm)
        exact ⟨b, by rw [ite_eq_right hilt, ite_eq_right hpq, heq, Nat.add_comm q.val p.val]⟩
  by_cases h1 : p = q₁ <;> by_cases h2 : p = q₂
  · subst h1; subst h2
    obtain ⟨_, h1e⟩ := hee_eq_s j₁ p h12; obtain ⟨_, h2e⟩ := hee_eq_s j₂ p h13
    rw [ite_eq_left rfl] at h1e h2e; rw [h1e, h2e] at hcol
    have hp := p.isLt
    have h12v : i.val ≠ j₁.val := fun h ↦ h12 (Fin.ext h)
    have h13v : i.val ≠ j₂.val := fun h ↦ h13 (Fin.ext h)
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
    split_ifs at hcol <;> omega
  · obtain ⟨_, h1e⟩ := hee_eq_s j₁ q₁ h12; obtain ⟨c₂, h2e⟩ := hee_eq_s j₂ q₂ h13
    rw [ite_eq_left h1] at h1e; rw [ite_eq_right h2] at h2e; rw [h1e, h2e] at hcol
    have h2lt : (if i.val < j₂.val then threeOddEC n i p j₂ q₂ else threeOddEC n j₂ q₂ i p) <
        2 * n := by
      by_cases hlt : i.val < j₂.val
      · rw [ite_eq_left hlt]; exact hlt_2n i j₂ p q₂ hlt h2
      · rw [ite_eq_right hlt]; exact hlt_2n j₂ i q₂ p (by omega) (fun h ↦ h2 h.symm)
    have hdi := self_add_mul_inv2_eq hn_mod p.isLt
    split_ifs at hcol
    · rw [← h2e] at hcol; omega
    · have hc2 : 1 * n + p.val = c₂ * n + ((p.val + q₂.val) * ((n + 1) / 2)) % n := by omega
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique p.isLt (hs_lt p q₂) hc2
      exact h2 (hs_inj (hdi.trans hs_eq))
    · have hc2 : 0 * n + p.val = c₂ * n + ((p.val + q₂.val) * ((n + 1) / 2)) % n := by omega
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique p.isLt (hs_lt p q₂) hc2
      exact h2 (hs_inj (hdi.trans hs_eq))
  · obtain ⟨c₁, h1e⟩ := hee_eq_s j₁ q₁ h12; obtain ⟨_, h2e⟩ := hee_eq_s j₂ q₂ h13
    rw [ite_eq_right h1] at h1e; rw [ite_eq_left h2] at h2e; rw [h1e, h2e] at hcol
    have h1lt : (if i.val < j₁.val then threeOddEC n i p j₁ q₁ else threeOddEC n j₁ q₁ i p) <
        2 * n := by
      by_cases hlt : i.val < j₁.val
      · rw [ite_eq_left hlt]; exact hlt_2n i j₁ p q₁ hlt h1
      · rw [ite_eq_right hlt]; exact hlt_2n j₁ i q₁ p (by omega) (fun h ↦ h1 h.symm)
    have hdi := self_add_mul_inv2_eq hn_mod p.isLt
    split_ifs at hcol
    · rw [← h1e] at hcol; omega
    · have hc1 : c₁ * n + ((p.val + q₁.val) * ((n + 1) / 2)) % n = 1 * n + p.val := by omega
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique (hs_lt p q₁) p.isLt hc1
      exact h1 (hs_inj (hdi.trans hs_eq.symm))
    · have hc1 : c₁ * n + ((p.val + q₁.val) * ((n + 1) / 2)) % n = 0 * n + p.val := by omega
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique (hs_lt p q₁) p.isLt hc1
      exact h1 (hs_inj (hdi.trans hs_eq.symm))
  · exact threeOdd_hee_off hn hnodd i p j₁ j₂ q₁ q₂ h12 h13 hne h1 h2 hcol

/-- Bermond Case 6a: `(2 * n + 1)`-total-coloring of `completeEquipartiteGraph 3 n` for odd `n`.
-/
private theorem colorable_completeEquipartiteGraph_three_odd {n : ℕ} (hn : 0 < n) (hnodd : Odd n) :
    (completeEquipartiteGraph 3 n).totalGraph.Colorable (2 * n + 1) := by
  have hec_lt : ∀ (i : Fin 3) (p : Fin n) (j : Fin 3) (q : Fin n),
      i.val < j.val → threeOddEC n i p j q < 2 * n + 1 := by
    intro i p j q _; dsimp [threeOddEC]
    split_ifs <;> have := Nat.mod_lt ((p.val + q.val) * ((n + 1) / 2)) hn <;> omega
  have hvc_lt : ∀ (i : Fin 3) (p : Fin n), threeOddVC n i p < 2 * n + 1 := fun i p ↦ by
    dsimp [threeOddVC]; split_ifs <;> omega
  have hvv : ∀ (i : Fin 3) (p : Fin n) (j : Fin 3) (q : Fin n),
      i.val < j.val → threeOddVC n i p ≠ threeOddVC n j q := by
    intro i p j q _ hcol; dsimp [threeOddVC] at hcol; split_ifs at hcol <;> omega
  exact ⟨mkEquipartiteTotalColoring (threeOddVC n) (threeOddEC n) hvc_lt hec_lt hvv
    (threeOdd_hve_lo hn hnodd) (threeOdd_hve_hi hn hnodd) (threeOdd_hee hn hnodd)⟩

private def oddOddVC (r n : ℕ) (i : Fin r) (p : Fin n) : ℕ :=
  if i.val = 0 then (r - 1) * n else (i.val - 1) * n + p.val

private def oddOddEC (r n : ℕ) (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) : ℕ :=
  let s := ((p.val + q.val) * ((n + 1) / 2)) % n
  if p = q then
    let u := ((i.val + j.val) * ((r + 1) / 2)) % r
    if u = 0 then (r - 1) * n else (u - 1) * n + p.val
  else if i.val = 0 then (j.val - 1) * n + s
  else
    let t := ((q.val + n - p.val) * ((n + 1) / 2)) % n
    (if t ≤ (n - 1) / 2 then idempLatin (r - 1) (i.val - 1) (j.val - 1)
     else idempLatin (r - 1) (j.val - 1) (i.val - 1)) * n + s

private lemma oddOdd_base_lt {r n a b : ℕ} (ha : a < r - 1) (hb : b < n) :
    a * n + b < (r - 1) * n := by
  have hle : (a + 1) * n ≤ (r - 1) * n := Nat.mul_le_mul_right n ha; nlinarith

private lemma oddOdd_t_sum {n : ℕ} (hn : 0 < n) (hnodd : Odd n) {p q : Fin n} (hpq : p ≠ q) :
    let t1 := ((q.val + n - p.val) * ((n + 1) / 2)) % n
    let t2 := ((p.val + n - q.val) * ((n + 1) / 2)) % n
    1 ≤ t1 ∧ t1 < n ∧ 1 ≤ t2 ∧ t2 < n ∧ t1 + t2 = n := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  intro t1 t2
  have h1_lt : t1 < n := Nat.mod_lt _ hn; have h2_lt : t2 < n := Nat.mod_lt _ hn
  have hnz : ∀ {a b : Fin n}, a ≠ b → ((b.val + n - a.val) * ((n + 1) / 2)) % n ≠ 0 := by
    intro a b hab hz
    have h2' : ((b.val + n - a.val) * ((n + 1) / 2) * 2) % n = 0 := by
      have hz' : (((b.val + n - a.val) * ((n + 1) / 2)) % n * 2) % n = 0 := by
        rw [hz, Nat.zero_mul, Nat.zero_mod]
      simpa [Nat.mul_mod] using hz'
    rw [show (b.val + n - a.val) * ((n + 1) / 2) * 2 =
        (b.val + n - a.val) * 2 * ((n + 1) / 2) by ring, mul_two_inv2_mod hn_mod,
      cyclic_diff_val a.isLt b.isLt] at h2'
    have hab_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    split_ifs at h2' <;> omega
  have h1_nz := hnz hpq; have h2_nz := hnz (fun h ↦ hpq h.symm)
  have hsum_dvd : (t1 + t2) % n = 0 := by
    dsimp [t1, t2]; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
    have hsum_n : (q.val + n - p.val) + (p.val + n - q.val) = 2 * n := by omega
    rw [hsum_n, show 2 * n * ((n + 1) / 2) = (2 * ((n + 1) / 2)) * n by ring, Nat.mul_mod_left]
  have hsum_eq : t1 + t2 = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.mod_eq_of_lt hlt] at hsum_dvd; omega
    · have heq : t1 + t2 = (t1 + t2 - n) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum_dvd; omega
  exact ⟨Nat.pos_of_ne_zero h1_nz, h1_lt, Nat.pos_of_ne_zero h2_nz, h2_lt, hsum_eq⟩

private lemma oddOdd_hve_diag {r n : ℕ} (hr : 5 ≤ r) (hrodd : Odd r)
    (i j : Fin r) (p : Fin n) (hij : i.val ≠ j.val) :
    oddOddVC r n i p ≠
      (let u := ((i.val + j.val) * ((r + 1) / 2)) % r
       if u = 0 then (r - 1) * n else (u - 1) * n + p.val) := by
  intro hcol
  have hr_mod : r % 2 = 1 := Nat.odd_iff.mp hrodd
  have hdiag_u := self_add_mul_inv2_eq hr_mod i.isLt
  have hu_inj : ∀ {j₁ j₂ : Fin r},
      ((i.val + j₁.val) * ((r + 1) / 2)) % r =
        ((i.val + j₂.val) * ((r + 1) / 2)) % r → j₁ = j₂ :=
    fun {j₁ j₂} heq ↦ Fin.ext (add_mul_inv2_inj hr_mod j₁.isLt j₂.isLt
      (by rw [Nat.add_comm j₁.val i.val, Nat.add_comm j₂.val i.val]; exact heq))
  dsimp [oddOddVC] at hcol
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0] at hcol
    split_ifs at hcol with hu0
    · exact hij (congrArg Fin.val (hu_inj (j₁ := j) (j₂ := i)
        (by rw [hu0, ← hi0]; exact hdiag_u.symm)).symm)
    · have := Nat.mod_lt ((i.val + j.val) * ((r + 1) / 2)) (by omega : 0 < r)
      have := oddOdd_base_lt (by omega : ((i.val + j.val) * ((r + 1) / 2)) % r - 1 < r - 1) p.isLt
      omega
  · rw [ite_eq_right hi0] at hcol
    split_ifs at hcol with hu0
    · have := oddOdd_base_lt (by omega : i.val - 1 < r - 1) p.isLt; omega
    · obtain ⟨_, _⟩ := base_mul_div_unique p.isLt p.isLt hcol
      have := Nat.mod_lt ((i.val + j.val) * ((r + 1) / 2)) (by omega : 0 < r)
      have hu_eq : i.val = ((i.val + j.val) * ((r + 1) / 2)) % r := by omega
      exact hij (congrArg Fin.val (hu_inj (j₁ := j) (j₂ := i)
        (hu_eq.symm.trans hdiag_u.symm)).symm)

private lemma oddOdd_hve_off {r n : ℕ} (hr : 5 ≤ r) (hn : 0 < n) (hnodd : Odd n)
    (i j : Fin r) (p q : Fin n) (hpq : p ≠ q) (hij : i.val < j.val) :
    oddOddVC r n i p ≠ oddOddEC r n i p j q ∧ oddOddVC r n j q ≠ oddOddEC r n i p j q := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hs := Nat.mod_lt ((p.val + q.val) * ((n + 1) / 2)) hn
  have hdp := self_add_mul_inv2_eq hn_mod p.isLt
  have hdq := self_add_mul_inv2_eq hn_mod q.isLt
  have hs_inj : ∀ {q₁ q₂ : Fin n},
      ((p.val + q₁.val) * ((n + 1) / 2)) % n =
        ((p.val + q₂.val) * ((n + 1) / 2)) % n → q₁ = q₂ :=
    fun {q₁ q₂} heq ↦ Fin.ext (add_mul_inv2_inj hn_mod q₁.isLt q₂.isLt
      (by rw [Nat.add_comm q₁.val p.val, Nat.add_comm q₂.val p.val]; exact heq))
  have hs_inj_left : ∀ {p₁ p₂ : Fin n},
      ((p₁.val + q.val) * ((n + 1) / 2)) % n =
        ((p₂.val + q.val) * ((n + 1) / 2)) % n → p₁ = p₂ :=
    fun {p₁ p₂} heq ↦ Fin.ext (add_mul_inv2_inj hn_mod p₁.isLt p₂.isLt heq)
  dsimp [oddOddVC, oddOddEC]; rw [ite_eq_right hpq]; constructor
  · intro hcol
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0] at hcol
      have := oddOdd_base_lt (by have := j.isLt; omega : j.val - 1 < r - 1) hs; omega
    · rw [ite_eq_right hi0, ite_eq_right hi0] at hcol
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique p.isLt hs hcol
      exact hpq (hs_inj (q₁ := p) (q₂ := q) (hdp.trans hs_eq))
  · intro hcol
    rw [ite_eq_right (by omega : j.val ≠ 0)] at hcol
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0] at hcol
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique q.isLt hs hcol
      exact hpq (hs_inj_left (p₁ := q) (p₂ := p) (hdq.trans hs_eq)).symm
    · rw [ite_eq_right hi0] at hcol
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique q.isLt hs hcol
      exact hpq (hs_inj_left (p₁ := q) (p₂ := p) (hdq.trans hs_eq)).symm

private lemma oddOdd_hee_eval {r n : ℕ} (hn : 0 < n) (hnodd : Odd n)
    (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n) (hij : i ≠ j) :
    (if i.val < j.val then oddOddEC r n i p j q else oddOddEC r n j q i p) =
      if p = q then
        let u := ((i.val + j.val) * ((r + 1) / 2)) % r
        if u = 0 then (r - 1) * n else (u - 1) * n + p.val
      else
        let s := ((p.val + q.val) * ((n + 1) / 2)) % n
        let t := ((q.val + n - p.val) * ((n + 1) / 2)) % n
        (if i.val = 0 then j.val - 1
         else if j.val = 0 then i.val - 1
         else if t ≤ (n - 1) / 2 then idempLatin (r - 1) (i.val - 1) (j.val - 1)
         else idempLatin (r - 1) (j.val - 1) (i.val - 1)) * n + s := by
  by_cases hpq : p = q
  · subst hpq; rw [ite_eq_left rfl]; dsimp [oddOddEC]
    by_cases hlt : i.val < j.val
    · rw [ite_eq_left hlt, ite_eq_left rfl]
    · rw [ite_eq_right hlt, ite_eq_left rfl, Nat.add_comm j.val i.val]
  · have hqp : q ≠ p := fun h ↦ hpq h.symm
    rw [ite_eq_right hpq]; dsimp [oddOddEC]
    by_cases hlt : i.val < j.val
    · rw [ite_eq_left hlt, ite_eq_right hpq]
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0]
      · rw [ite_eq_right hi0, ite_eq_right hi0, ite_eq_right (by omega : j.val ≠ 0)]
    · have hjlt : j.val < i.val := by omega
      rw [ite_eq_right hlt, ite_eq_right hqp, Nat.add_comm q.val p.val]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, ite_eq_right (by omega : i.val ≠ 0), ite_eq_left hj0]
      · rw [ite_eq_right hj0, ite_eq_right (by omega : i.val ≠ 0), ite_eq_right hj0]
        obtain ⟨_, _, _, _, hsum⟩ := oddOdd_t_sum hn hnodd hpq
        have hm2 : 2 * ((n - 1) / 2) + 1 = n := by
          have := Nat.odd_iff.mp hnodd; omega
        by_cases ht1 : ((q.val + n - p.val) * ((n + 1) / 2)) % n ≤ (n - 1) / 2
        · rw [ite_eq_left ht1, ite_eq_right (by omega)]
        · rw [ite_eq_right ht1, ite_eq_left (by omega)]

private lemma oddOdd_hee {r n : ℕ} (hr : 5 ≤ r) (hrodd : Odd r) (hn : 0 < n) (hnodd : Odd n)
    (u₁ u₂ u₃ : Fin r × Fin n) (h12 : u₁.1 ≠ u₂.1) (h13 : u₁.1 ≠ u₃.1) (hne : u₂ ≠ u₃) :
    (if u₁.1.val < u₂.1.val then oddOddEC r n u₁.1 u₁.2 u₂.1 u₂.2
      else oddOddEC r n u₂.1 u₂.2 u₁.1 u₁.2) ≠
    (if u₁.1.val < u₃.1.val then oddOddEC r n u₁.1 u₁.2 u₃.1 u₃.2
      else oddOddEC r n u₃.1 u₃.2 u₁.1 u₁.2) := by
  rcases u₁ with ⟨i, p⟩; rcases u₂ with ⟨j₁, q₁⟩; rcases u₃ with ⟨j₂, q₂⟩
  dsimp only at h12 h13 hne ⊢
  intro hcol
  have hr_mod : r % 2 = 1 := Nat.odd_iff.mp hrodd
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hnodd
  have hr_sub_even : (r - 1) % 2 = 0 := by omega
  have hs_lt : ∀ p' q' : Fin n, ((p'.val + q'.val) * ((n + 1) / 2)) % n < n :=
    fun _ _ ↦ Nat.mod_lt _ hn
  have hs_inj : ∀ {q₁' q₂' : Fin n},
      ((p.val + q₁'.val) * ((n + 1) / 2)) % n =
        ((p.val + q₂'.val) * ((n + 1) / 2)) % n → q₁' = q₂' :=
    fun {q₁' q₂'} heq ↦ Fin.ext (add_mul_inv2_inj hn_mod q₁'.isLt q₂'.isLt
      (by rw [Nat.add_comm q₁'.val p.val, Nat.add_comm q₂'.val p.val]; exact heq))
  have hu_inj : ∀ {j₁' j₂' : Fin r},
      ((i.val + j₁'.val) * ((r + 1) / 2)) % r =
        ((i.val + j₂'.val) * ((r + 1) / 2)) % r → j₁' = j₂' :=
    fun {j₁' j₂'} heq ↦ Fin.ext (add_mul_inv2_inj hr_mod j₁'.isLt j₂'.isLt
      (by rw [Nat.add_comm j₁'.val i.val, Nat.add_comm j₂'.val i.val]; exact heq))
  rw [oddOdd_hee_eval hn hnodd i p j₁ q₁ h12, oddOdd_hee_eval hn hnodd i p j₂ q₂ h13] at hcol
  have hdiag_off_contra : ∀ (j₁' j₂' : Fin r) (q' : Fin n),
      i ≠ j₁' → i ≠ j₂' → p ≠ q' →
      (let u := ((i.val + j₁'.val) * ((r + 1) / 2)) % r
       if u = 0 then (r - 1) * n else (u - 1) * n + p.val) =
      (if i.val = 0 then j₂'.val - 1
       else if j₂'.val = 0 then i.val - 1
       else if ((q'.val + n - p.val) * ((n + 1) / 2)) % n ≤ (n - 1) / 2
            then idempLatin (r - 1) (i.val - 1) (j₂'.val - 1)
            else idempLatin (r - 1) (j₂'.val - 1) (i.val - 1)) * n +
        ((p.val + q'.val) * ((n + 1) / 2)) % n → False := by
    intro j₁' j₂' q' _ _ hpq h
    have hs := hs_lt p q'; have hdiag := self_add_mul_inv2_eq hn_mod p.isLt
    have hblk_lt : (if i.val = 0 then j₂'.val - 1
        else if j₂'.val = 0 then i.val - 1
        else if ((q'.val + n - p.val) * ((n + 1) / 2)) % n ≤ (n - 1) / 2
             then idempLatin (r - 1) (i.val - 1) (j₂'.val - 1)
             else idempLatin (r - 1) (j₂'.val - 1) (i.val - 1)) < r - 1 := by
      split_ifs <;> first | (have := j₂'.isLt; omega) | (have := i.isLt; omega) |
        exact idempLatin_lt (M := r - 1) (by omega)
    have hhi := oddOdd_base_lt hblk_lt hs
    dsimp only at h
    by_cases hu0 : ((i.val + j₁'.val) * ((r + 1) / 2)) % r = 0
    · rw [ite_eq_left hu0] at h; omega
    · rw [ite_eq_right hu0] at h
      obtain ⟨_, hs_eq⟩ := base_mul_div_unique p.isLt hs h
      exact hpq (hs_inj (q₁' := p) (q₂' := q') (hdiag.trans hs_eq))
  by_cases h1 : p = q₁ <;> by_cases h2 : p = q₂
  · rw [ite_eq_left h1, ite_eq_left h2] at hcol; dsimp only at hcol
    by_cases hu1 : ((i.val + j₁.val) * ((r + 1) / 2)) % r = 0 <;>
      by_cases hu2 : ((i.val + j₂.val) * ((r + 1) / 2)) % r = 0
    · exact hne (Prod.ext (hu_inj (j₁' := j₁) (j₂' := j₂) (hu1.trans hu2.symm))
        (h1.symm.trans h2))
    · rw [ite_eq_left hu1, ite_eq_right hu2] at hcol
      have := Nat.mod_lt ((i.val + j₂.val) * ((r + 1) / 2)) (by omega : 0 < r)
      have := oddOdd_base_lt
        (by omega : ((i.val + j₂.val) * ((r + 1) / 2)) % r - 1 < r - 1) p.isLt; omega
    · rw [ite_eq_right hu1, ite_eq_left hu2] at hcol
      have := Nat.mod_lt ((i.val + j₁.val) * ((r + 1) / 2)) (by omega : 0 < r)
      have := oddOdd_base_lt
        (by omega : ((i.val + j₁.val) * ((r + 1) / 2)) % r - 1 < r - 1) p.isLt; omega
    · rw [ite_eq_right hu1, ite_eq_right hu2] at hcol
      obtain ⟨hsub_eq, _⟩ := base_mul_div_unique p.isLt p.isLt hcol
      have hu1_lt := Nat.mod_lt ((i.val + j₁.val) * ((r + 1) / 2)) (by omega : 0 < r)
      have hu2_lt := Nat.mod_lt ((i.val + j₂.val) * ((r + 1) / 2)) (by omega : 0 < r)
      exact hne (Prod.ext (hu_inj (j₁' := j₁) (j₂' := j₂) (by omega)) (h1.symm.trans h2))
  · rw [ite_eq_left h1, ite_eq_right h2] at hcol
    exact False.elim (hdiag_off_contra j₁ j₂ q₂ h12 h13 h2 hcol)
  · rw [ite_eq_right h1, ite_eq_left h2] at hcol
    exact False.elim (hdiag_off_contra j₂ j₁ q₁ h13 h12 h1 hcol.symm)
  · rw [ite_eq_right h1, ite_eq_right h2] at hcol
    obtain ⟨hblk_eq, hs_eq⟩ := base_mul_div_unique (hs_lt p q₁) (hs_lt p q₂) hcol
    have hq_eq : q₁ = q₂ := hs_inj hs_eq
    subst hq_eq
    have hi := i.isLt; have hj1 := j₁.isLt; have hj2 := j₂.isLt
    have hi_ne1 : i.val ≠ j₁.val := fun h ↦ h12 (Fin.ext h)
    have hi_ne2 : i.val ≠ j₂.val := fun h ↦ h13 (Fin.ext h)
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
    by_cases hi0 : i.val = 0
    · simp only [ite_eq_left hi0] at hblk_eq; exact hne (Prod.ext (Fin.ext (by omega)) rfl)
    · rw [ite_eq_right hi0, ite_eq_right hi0] at hblk_eq
      by_cases hj10 : j₁.val = 0 <;> by_cases hj20 : j₂.val = 0
      · omega
      · rw [ite_eq_left hj10, ite_eq_right hj20] at hblk_eq
        by_cases ht : ((q₁.val + n - p.val) * ((n + 1) / 2)) % n ≤ (n - 1) / 2
        · rw [ite_eq_left ht] at hblk_eq
          have := idempLatin_row_inj (by omega) hr_sub_even (by omega : i.val - 1 < r - 1)
            (by omega) (by omega) ((idempLatin_diag (by omega) hr_sub_even
              (by omega : i.val - 1 < r - 1)).trans hblk_eq)
          omega
        · rw [ite_eq_right ht] at hblk_eq
          have := idempLatin_col_inj (by omega) hr_sub_even (by omega : i.val - 1 < r - 1)
            (by omega) (by omega) ((idempLatin_diag (by omega) hr_sub_even
              (by omega : i.val - 1 < r - 1)).trans hblk_eq)
          omega
      · rw [ite_eq_right hj10, ite_eq_left hj20] at hblk_eq
        by_cases ht : ((q₁.val + n - p.val) * ((n + 1) / 2)) % n ≤ (n - 1) / 2
        · rw [ite_eq_left ht] at hblk_eq
          have := idempLatin_row_inj (by omega) hr_sub_even (by omega : i.val - 1 < r - 1)
            (by omega) (by omega) ((idempLatin_diag (by omega) hr_sub_even
              (by omega : i.val - 1 < r - 1)).trans hblk_eq.symm)
          omega
        · rw [ite_eq_right ht] at hblk_eq
          have := idempLatin_col_inj (by omega) hr_sub_even (by omega : i.val - 1 < r - 1)
            (by omega) (by omega) ((idempLatin_diag (by omega) hr_sub_even
              (by omega : i.val - 1 < r - 1)).trans hblk_eq.symm)
          omega
      · rw [ite_eq_right hj10, ite_eq_right hj20] at hblk_eq
        by_cases ht : ((q₁.val + n - p.val) * ((n + 1) / 2)) % n ≤ (n - 1) / 2
        · rw [ite_eq_left ht, ite_eq_left ht] at hblk_eq
          have := idempLatin_row_inj (by omega) hr_sub_even (by omega : i.val - 1 < r - 1)
            (by omega) (by omega) hblk_eq
          omega
        · rw [ite_eq_right ht, ite_eq_right ht] at hblk_eq
          have := idempLatin_col_inj (by omega) hr_sub_even (by omega : j₁.val - 1 < r - 1)
            (by omega) (by omega) hblk_eq
          omega

/-- Bermond Case 6b: `(r - 1) * n + 1`-total-coloring for odd `r ≥ 5` and odd `n ≥ 1`. -/
private theorem colorable_completeEquipartiteGraph_odd_odd_ge_five {r n : ℕ}
    (hr : 5 ≤ r) (hrodd : Odd r) (hn : 0 < n) (hnodd : Odd n) :
    (completeEquipartiteGraph r n).totalGraph.Colorable ((r - 1) * n + 1) := by
  have hs_lt : ∀ p q : Fin n, ((p.val + q.val) * ((n + 1) / 2)) % n < n :=
    fun _ _ ↦ Nat.mod_lt _ hn
  have hvc_lt : ∀ (i : Fin r) (p : Fin n), oddOddVC r n i p < (r - 1) * n + 1 := by
    intro i p; dsimp [oddOddVC]; split_ifs
    · omega
    · exact lt_trans (oddOdd_base_lt (r := r) (by have := i.isLt; omega) p.isLt) (by omega)
  have hec_lt : ∀ (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n),
      i.val < j.val → oddOddEC r n i p j q < (r - 1) * n + 1 := by
    intro i p j q _; dsimp [oddOddEC]; split_ifs
    · omega
    · have hu := Nat.mod_lt ((i.val + j.val) * ((r + 1) / 2)) (by omega : 0 < r)
      exact lt_trans (oddOdd_base_lt (r := r) (by omega) p.isLt) (by omega)
    · have := j.isLt; exact lt_trans (oddOdd_base_lt (r := r) (by omega) (hs_lt p q)) (by omega)
    · exact lt_trans (oddOdd_base_lt (idempLatin_lt (M := r - 1) (by omega)) (hs_lt p q))
        (by omega)
    · exact lt_trans (oddOdd_base_lt (idempLatin_lt (M := r - 1) (by omega)) (hs_lt p q))
        (by omega)
  have hvv : ∀ (i : Fin r) (p : Fin n) (j : Fin r) (q : Fin n),
      i.val < j.val → oddOddVC r n i p ≠ oddOddVC r n j q := by
    intro i p j q hij hcol; dsimp [oddOddVC] at hcol
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0, ite_eq_right (by omega : j.val ≠ 0)] at hcol
      have := oddOdd_base_lt (by have := j.isLt; omega : j.val - 1 < r - 1) q.isLt; omega
    · rw [ite_eq_right hi0, ite_eq_right (by omega : j.val ≠ 0)] at hcol
      obtain ⟨_, _⟩ := base_mul_div_unique p.isLt q.isLt hcol; omega
  exact ⟨mkEquipartiteTotalColoring (oddOddVC r n) (oddOddEC r n) hvc_lt hec_lt hvv
    (fun i p j q hij ↦ by
      by_cases hpq : p = q
      · subst hpq; dsimp [oddOddEC]; rw [ite_eq_left rfl]
        exact oddOdd_hve_diag hr hrodd i j p (by omega)
      · exact (oddOdd_hve_off hr hn hnodd i j p q hpq hij).1)
    (fun i p j q hij ↦ by
      by_cases hpq : p = q
      · subst hpq; dsimp [oddOddEC]; rw [ite_eq_left rfl, Nat.add_comm i.val j.val]
        exact oddOdd_hve_diag hr hrodd j i p (by omega)
      · exact (oddOdd_hve_off hr hn hnodd i j p q hpq hij).2)
    (oddOdd_hee hr hrodd hn hnodd)⟩

/-- Bermond's theorem (1974): for any complete balanced $r$-partite graph $K_{n, \ldots, n}$
($r \ge 2$, $n \ge 1$), $\chi''(K_{n, \ldots, n}) = (r - 1)n + 2$ if $r = 2$ or ($r$ is even and
$n$ is odd), and $(r - 1)n + 1$ otherwise. -/
theorem chromaticNumber_totalGraph_completeEquipartiteGraph {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    (completeEquipartiteGraph r n).totalGraph.chromaticNumber =
      if r = 2 ∨ (Even r ∧ Odd n) then ((r - 1) * n + 2 : ℕ∞) else ((r - 1) * n + 1 : ℕ∞) := by
  have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, hn⟩)⟩
  have hreg := isRegularOfDegree_completeEquipartiteGraph r n
  have hlo : ((r - 1) * n + 1 : ℕ∞) ≤
      (completeEquipartiteGraph r n).totalGraph.chromaticNumber := by
    have h := (completeEquipartiteGraph r n).maxDegree_add_one_le_chromaticNumber_totalGraph
    rw [hreg.maxDegree_eq] at h
    exact_mod_cast h
  by_cases hcond : r = 2 ∨ (Even r ∧ Odd n)
  · rw [ite_eq_left hcond]
    rcases hcond with rfl | ⟨hreven, hnodd⟩
    · have hiso := completeEquipartiteGraphTwoIso n
      rw [hiso.chromaticNumber_totalGraph_eq,
        chromaticNumber_totalGraph_completeBipartiteGraph hn hn, ite_eq_left rfl]
      norm_cast; omega
    · apply le_antisymm _
        (add_two_le_chromaticNumber_completeEquipartiteGraph_of_even_odd hr hreven hnodd)
      by_cases hr2 : r = 2
      · subst hr2
        have hiso := completeEquipartiteGraphTwoIso n
        rw [hiso.chromaticNumber_totalGraph_eq,
          chromaticNumber_totalGraph_completeBipartiteGraph hn hn, ite_eq_left rfl]
        norm_cast; omega
      · have hr4 : 4 ≤ r := by obtain ⟨k, rfl⟩ := hreven; omega
        by_cases hn1 : n = 1
        · subst hn1
          have hiso := completeEquipartiteGraphOneIso r
          rw [hiso.chromaticNumber_totalGraph_eq,
            chromaticNumber_totalGraph_top (by omega : 0 < r),
            ite_eq_right (Nat.not_odd_iff_even.mpr hreven)]
          norm_cast; omega
        · have hn3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hnodd; omega
          exact (colorable_completeEquipartiteGraph_even_odd
            hr4 hreven hn3).chromaticNumber_le
  · rw [ite_eq_right hcond]
    have hr3 : 3 ≤ r := by omega
    apply le_antisymm _ hlo
    rcases Nat.even_or_odd r with hreven | hrodd
    · have hneven : Even n := Nat.not_odd_iff_even.mp fun hnodd ↦ hcond (Or.inr ⟨hreven, hnodd⟩)
      have hr4 : 4 ≤ r := by obtain ⟨k, rfl⟩ := hreven; omega
      have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hneven; omega
      exact (colorable_completeEquipartiteGraph_even_even hr4 hreven hn2 hneven).chromaticNumber_le
    · rcases Nat.even_or_odd n with hneven | hnodd
      · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hneven; omega
        exact (colorable_completeEquipartiteGraph_odd_even hr3 hrodd hn2 hneven).chromaticNumber_le
      · by_cases hr3_eq : r = 3
        · subst hr3_eq
          have hcol := (colorable_completeEquipartiteGraph_three_odd hn hnodd).chromaticNumber_le
          exact_mod_cast hcol
        · have hr5 : 5 ≤ r := by obtain ⟨k, rfl⟩ := hrodd; omega
          exact (colorable_completeEquipartiteGraph_odd_odd_ge_five hr5 hrodd hn
            hnodd).chromaticNumber_le

end Theorem3

end Papers.arxiv_1408_2317
