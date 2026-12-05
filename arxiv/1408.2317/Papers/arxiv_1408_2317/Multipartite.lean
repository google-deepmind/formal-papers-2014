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

public import Papers.arxiv_1408_2317.MultipartiteChromatic
import Mathlib.Tactic.Ring

/-!
# Interval Total Colorings of Complete Balanced Multipartite Graphs

This module formalizes all Section 2 complete balanced multipartite theorems and corollaries
(Theorem 10, `main.tex` lines 696–702, and Theorem 11) in `arXiv:1408.2317v1`
over `SimpleGraph.completeEquipartiteGraph` under standard Lean axioms:

- Theorem 10 (`main.tex` lines 438–694): when $r = 2$ or ($r \ge 2$ is even and $n \ge 1$
  is odd), $K_{n, \ldots, n} \in \mathcal{T}$ and $w_\tau(K_{n, \ldots, n}) \le (3r/2 - 2)n + 2$
  (`isIntervalTotalColorable_completeEquipartiteGraph_of_even_odd`,
  `minIntervalTotalSpan_completeEquipartiteGraph_le`).
- Universal interval total colorability corollary (`main.tex` lines 696–702): for **all** $r \ge 2$
  and $n \ge 1$, $K_{n, \ldots, n} \in \mathcal{T}$
  (`isIntervalTotalColorable_completeEquipartiteGraph`), and whenever
  $\neg(r = 2 \lor (r\text{ even} \land n\text{ odd}))$,
  $w_\tau(K_{n, \ldots, n}) = \chi''(K_{n, \ldots, n}) = (r - 1)n + 1$
  (`minIntervalTotalSpan_completeEquipartiteGraph_of_not_even_odd`).
- Theorem 11 (`main.tex` lines 706–1124): whenever $r \ge 2$, $n \ge 1$, and $n \cdot r$
  is even, $W_\tau(K_{n, \ldots, n}) \ge (3r/2 - 1)n + 1$
  (`le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul`).
- Concrete intended-domain evaluations on $K_{3, 3, 3, 3}$
  (`completeEquipartiteGraph_four_three_spans`) and $K_{2, 2, 2}$
  (`completeEquipartiteGraph_three_two_spans`).

## Main declarations

- `Papers.«arxiv-1408.2317».isIntervalTotalColorable_completeEquipartiteGraph_of_even_odd`
- `Papers.«arxiv-1408.2317».minIntervalTotalSpan_completeEquipartiteGraph_le`
- `Papers.«arxiv-1408.2317».isIntervalTotalColorable_completeEquipartiteGraph`
- `Papers.«arxiv-1408.2317».minIntervalTotalSpan_completeEquipartiteGraph_of_not_even_odd`
- `Papers.«arxiv-1408.2317».minIntervalTotalSpan_completeEquipartiteGraph_eq_of_eq_two_or_one`
- `Papers.«arxiv-1408.2317».le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul`
- `Papers.«arxiv-1408.2317».completeEquipartiteGraph_four_three_spans`,
  `Papers.«arxiv-1408.2317».completeEquipartiteGraph_three_two_spans`

## Source correspondence

- Theorem 10 (`main.tex` lines 438–694):
  `isIntervalTotalColorable_completeEquipartiteGraph_of_even_odd`,
  `minIntervalTotalSpan_completeEquipartiteGraph_le`.
- Universal colorability, sharpness remark, and minimum-span corollary (`main.tex` lines 696–702):
  `isIntervalTotalColorable_completeEquipartiteGraph`,
  `minIntervalTotalSpan_completeEquipartiteGraph_of_not_even_odd`,
  `minIntervalTotalSpan_completeEquipartiteGraph_eq_of_eq_two_or_one`.
- Theorem 11 (`main.tex` lines 706–1124):
  `le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul`.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

/-! ### Vertex-color block helpers for Theorems 10 and 11 -/

section MultipartiteHelpers

/-- Block index `b` (`< 3 * h - 1`) and `+0/+1` offset `off` (`≤ 1`) of the vertex coloring on
0-indexed part `u : Fin (2 * h)` (`h ≥ 2`). -/
private def evenPartVertBlockOff (h : ℕ) (u : Fin (2 * h)) : ℕ × ℕ :=
  let i := u.val + 1
  if i = 1 then (0, 0)
  else if i = 2 then (2 * h - 1, 1)
  else if i ≤ h then (i - 2, 0)
  else if i ≤ 2 * h - 2 then (h + i - 1, 1)
  else if i = 2 * h - 1 then (h - 1, 0)
  else (3 * h - 2, 1)

private lemma evenPartVertBlockOff_lt {h : ℕ} (hh : 2 ≤ h) (u : Fin (2 * h)) :
    (evenPartVertBlockOff h u).1 ≤ 3 * h - 2 ∧ (evenPartVertBlockOff h u).2 ≤ 1 := by
  have hu := u.isLt
  dsimp [evenPartVertBlockOff]
  split_ifs <;> omega

private lemma evenPartVertBlockOff_sep {h : ℕ} (hh : 2 ≤ h) (u : Fin (2 * h)) :
    ((evenPartVertBlockOff h u).2 = 0 ∧ (evenPartVertBlockOff h u).1 < h) ∨
    ((evenPartVertBlockOff h u).2 = 1 ∧ h ≤ (evenPartVertBlockOff h u).1) := by
  have hu := u.isLt
  dsimp [evenPartVertBlockOff]
  split_ifs <;> omega

private lemma evenPartVertBlockOff_outside_star {h : ℕ} (hh : 2 ≤ h) {u : Fin (2 * h)} :
    ((evenPartVertBlockOff h u).1 = evenPartBlockLo h u ∧ (evenPartVertBlockOff h u).2 = 0) ∨
    ((evenPartVertBlockOff h u).1 = evenPartBlockLo h u + 2 * h - 1 ∧
      (evenPartVertBlockOff h u).2 = 1) := by
  have hu := u.isLt
  rw [evenPartBlockLo_def]
  dsimp [evenPartVertBlockOff]
  split_ifs <;> omega

private lemma evenPartVertBlockOff_inj {h : ℕ} (hh : 2 ≤ h) {u₁ u₂ : Fin (2 * h)}
    (hne : u₁ ≠ u₂) :
    evenPartVertBlockOff h u₁ ≠ evenPartVertBlockOff h u₂ := by
  have hval : u₁.val ≠ u₂.val := fun hc ↦ hne (Fin.ext hc)
  have hu1 := u₁.isLt; have hu2 := u₂.isLt
  intro hc
  dsimp [evenPartVertBlockOff] at hc
  split_ifs at hc <;> (simp only [Prod.mk.injEq] at hc; omega)

private lemma vert_block_off_ne {M n b₁ o₁ p₁ b₂ o₂ p₂ : ℕ}
    (hp₁ : p₁ < n) (hp₂ : p₂ < n) (hpair : (b₁, o₁) ≠ (b₂, o₂))
    (hsep₁ : (o₁ = 0 ∧ b₁ < M) ∨ (o₁ = 1 ∧ M ≤ b₁))
    (hsep₂ : (o₂ = 0 ∧ b₂ < M) ∨ (o₂ = 1 ∧ M ≤ b₂)) :
    b₁ * n + o₁ + p₁ ≠ b₂ * n + o₂ + p₂ := by
  intro hcol
  rcases hsep₁ with ⟨rfl, hb1⟩ | ⟨rfl, hb1⟩ <;> rcases hsep₂ with ⟨rfl, hb2⟩ | ⟨rfl, hb2⟩
  · exact hpair (Prod.ext (base_mul_div_unique hp₁ hp₂ (by omega)).1 rfl)
  · have hm : (b₁ + 1) * n ≤ b₂ * n := Nat.mul_le_mul_right n (by omega)
    have hm' : b₁ * n + n ≤ b₂ * n := by simpa [Nat.add_mul, Nat.one_mul] using hm
    omega
  · have hm : (b₂ + 1) * n ≤ b₁ * n := Nat.mul_le_mul_right n (by omega)
    have hm' : b₂ * n + n ≤ b₁ * n := by simpa [Nat.add_mul, Nat.one_mul] using hm
    omega
  · have hcol' : b₁ * n + p₁ = b₂ * n + p₂ := by omega
    exact hpair (Prod.ext (base_mul_div_unique hp₁ hp₂ hcol').1 rfl)

private lemma block_add_sum_ne_vert {n lo hi b o m p q : ℕ} (hq : q < n)
    (hm_lo : lo ≤ m) (hm_hi : m ≤ hi) (ho : (b = lo ∧ o = 0) ∨ (b = hi + 1 ∧ o = 1)) :
    b * n + o + p ≠ m * n + p + q + 1 := by
  intro hcol
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hle : b * n ≤ m * n := Nat.mul_le_mul_right n hm_lo
    omega
  · have hm : (m + 1) * n ≤ (hi + 1) * n :=
      Nat.mul_le_mul_right n (Nat.add_le_add_right hm_hi 1)
    have hm' : m * n + n ≤ (hi + 1) * n := by simpa [Nat.add_mul, Nat.one_mul] using hm
    omega

private lemma block_add_sum_mem_Icc {n lo hi m p q : ℕ} (hq : q < n) (hm_lo : lo ≤ m)
    (hm_hi : m ≤ hi) :
    lo * n + p + 1 ≤ m * n + p + q + 1 ∧ m * n + p + q + 1 ≤ (hi + 1) * n + p := by
  have h1 : lo * n ≤ m * n := Nat.mul_le_mul_right n hm_lo
  have h2 : (m + 1) * n ≤ (hi + 1) * n := Nat.mul_le_mul_right n (Nat.add_le_add_right hm_hi 1)
  have h2' : m * n + n ≤ (hi + 1) * n := by simpa [Nat.add_mul, Nat.one_mul] using h2
  omega

/-- Vertex-block index `b` (`≤ 3 * r - 3`) and `+0/+1` offset `o` (`≤ 1`) for the
even-part-size case (`u : Fin (2 * r)`, `r ≥ 2`). -/
private def splitPartVertBlockOff (r : ℕ) (u : Fin (2 * r)) : ℕ × ℕ :=
  let ui := u.val + 1
  if ui = 1 then (0, 0)
  else if ui = 2 then (2 * r - 2, 1)
  else if ui ≤ r then (ui - 2, 0)
  else if ui ≤ 2 * r - 2 then (r + ui - 2, 1)
  else if ui = 2 * r - 1 then (r - 1, 0)
  else (3 * r - 3, 1)

private lemma splitPartVertBlockOff_lt {r : ℕ} (hr : 2 ≤ r) (u : Fin (2 * r)) :
    (splitPartVertBlockOff r u).1 ≤ 3 * r - 3 ∧ (splitPartVertBlockOff r u).2 ≤ 1 := by
  have hu := u.isLt
  dsimp [splitPartVertBlockOff]
  split_ifs <;> omega

private lemma splitPartVertBlockOff_sep {r : ℕ} (hr : 2 ≤ r) (u : Fin (2 * r)) :
    ((splitPartVertBlockOff r u).2 = 0 ∧ (splitPartVertBlockOff r u).1 < r) ∨
    ((splitPartVertBlockOff r u).2 = 1 ∧ r ≤ (splitPartVertBlockOff r u).1) := by
  have hu := u.isLt
  dsimp [splitPartVertBlockOff]
  split_ifs <;> omega

private lemma evenPartBlockLo_le_sub_one {r : ℕ} (hr : 2 ≤ r) (u : Fin (2 * r)) :
    evenPartBlockLo r u ≤ r - 1 := by
  have hu := u.isLt
  rw [evenPartBlockLo_def]
  dsimp only
  split_ifs <;> omega

private lemma splitPartVertBlockOff_outside_star {r : ℕ} (hr : 2 ≤ r) (u : Fin (2 * r)) :
    ((splitPartVertBlockOff r u).1 = evenPartBlockLo r u ∧
      (splitPartVertBlockOff r u).2 = 0) ∨
    ((splitPartVertBlockOff r u).1 = evenPartBlockLo r u + 2 * r - 2 ∧
      (splitPartVertBlockOff r u).2 = 1) := by
  have hu := u.isLt
  rw [evenPartBlockLo_def]
  dsimp [splitPartVertBlockOff]
  split_ifs <;> omega

private lemma splitPartVertBlockOff_inj {r : ℕ} (hr : 2 ≤ r) {u₁ u₂ : Fin (2 * r)}
    (hne : u₁ ≠ u₂) :
    splitPartVertBlockOff r u₁ ≠ splitPartVertBlockOff r u₂ := by
  have hval : u₁.val ≠ u₂.val := fun hc ↦ hne (Fin.ext hc)
  have hu1 := u₁.isLt; have hu2 := u₂.isLt
  intro hc
  dsimp [splitPartVertBlockOff] at hc
  split_ifs at hc <;> (simp only [Prod.mk.injEq] at hc; omega)

end MultipartiteHelpers

/-! ### Theorem 10 and universal interval total colorability of $K_{n, \ldots, n}$ -/

section Theorem10AndCorollary

/-- Explicit interval total `(3 * h - 2) * n + 2`-coloring on `completeEquipartiteGraph (2 * h) n`
(`h ≥ 2`, `n ≥ 1`). -/
private def evenPartMinVC (h n : ℕ) (u : Fin (2 * h)) (_ : Fin n) : ℕ :=
  (evenPartVertBlockOff h u).1 * n + (evenPartVertBlockOff h u).2

private def evenPartMinEC (h n : ℕ) (u : Fin (2 * h)) (p : Fin n) (v : Fin (2 * h)) (q : Fin n) :
    ℕ :=
  evenPartBlockMultSymm h u v * n + (p.val + q.val + 1) % n + 1

private lemma evenPartMin_rem_inj {n : ℕ} (hn : 0 < n) (p q₁ q₂ : Fin n)
    (h : (p.val + q₁.val + 1) % n = (p.val + q₂.val + 1) % n) : q₁ = q₂ := by
  have h1 : (q₁.val + (p.val + 1) % n) % n = (q₂.val + (p.val + 1) % n) % n := by
    rw [← Nat.add_mod_mod, ← Nat.add_mod_mod q₂.val]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  exact Fin.ext (equipartite_mod_add_cancel q₁.isLt q₂.isLt (Nat.mod_lt _ hn) h1)

private lemma evenPartMin_hve {h n : ℕ} (hh : 2 ≤ h) (hn : 0 < n)
    (u v : Fin (2 * h)) (p q : Fin n) (hne : u ≠ v) :
    evenPartMinVC h n u p ≠ evenPartBlockMultSymm h u v * n + (p.val + q.val + 1) % n + 1 := by
  intro hcol
  have hb := evenPartBlockMultSymm_bounds hh hne
  have hrem := Nat.mod_lt (p.val + q.val + 1) hn
  have hout := evenPartVertBlockOff_outside_star hh (u := u)
  dsimp [evenPartMinVC] at hcol
  rcases hout with ⟨hb_eq, ho_eq⟩ | ⟨hb_eq, ho_eq⟩
  · rw [hb_eq, ho_eq] at hcol
    have hle : evenPartBlockLo h u * n ≤ evenPartBlockMultSymm h u v * n :=
      Nat.mul_le_mul_right n hb.1
    omega
  · rw [hb_eq, ho_eq] at hcol
    have h1 : evenPartBlockMultSymm h u v + 1 ≤ evenPartBlockLo h u + 2 * h - 1 := by
      have h2 := hb.2; omega
    have hmul : (evenPartBlockMultSymm h u v + 1) * n ≤
        (evenPartBlockLo h u + 2 * h - 1) * n := Nat.mul_le_mul_right n h1
    have hmul' : evenPartBlockMultSymm h u v * n + n ≤
        (evenPartBlockLo h u + 2 * h - 1) * n := by
      simpa [Nat.add_mul, Nat.one_mul] using hmul
    omega

private lemma evenPartMin_hee {h n : ℕ} (hh : 2 ≤ h) (hn : 0 < n)
    (u₁ u₂ u₃ : Fin (2 * h) × Fin n) (h12 : u₁.1 ≠ u₂.1) (h13 : u₁.1 ≠ u₃.1) (hne : u₂ ≠ u₃) :
    (if u₁.1.val < u₂.1.val then evenPartMinEC h n u₁.1 u₁.2 u₂.1 u₂.2
      else evenPartMinEC h n u₂.1 u₂.2 u₁.1 u₁.2) ≠
    (if u₁.1.val < u₃.1.val then evenPartMinEC h n u₁.1 u₁.2 u₃.1 u₃.2
      else evenPartMinEC h n u₃.1 u₃.2 u₁.1 u₁.2) := by
  rcases u₁ with ⟨u, p⟩; rcases u₂ with ⟨v₁, q₁⟩; rcases u₃ with ⟨v₂, q₂⟩
  dsimp only at h12 h13 hne ⊢
  intro hcol
  have heval : ∀ (v : Fin (2 * h)) (q : Fin n), u ≠ v →
      (if u.val < v.val then evenPartMinEC h n u p v q else evenPartMinEC h n v q u p) =
        evenPartBlockMultSymm h u v * n + (p.val + q.val + 1) % n + 1 := by
    intro v q huv; dsimp [evenPartMinEC]; by_cases hlt : u.val < v.val
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt, evenPartBlockMultSymm_symm huv.symm, Nat.add_comm q.val p.val]
  rw [heval v₁ q₁ h12, heval v₂ q₂ h13] at hcol
  obtain ⟨hm_eq, hrem_eq⟩ := base_mul_div_unique (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    (Nat.add_right_cancel hcol)
  have hv_eq := evenPartBlockMultSymm_inj hh h12 h13 hm_eq
  subst hv_eq
  exact hne (Prod.ext rfl (evenPartMin_rem_inj hn p q₁ q₂ hrem_eq))

private theorem hasIntervalTotalColoring_completeEquipartiteGraph_even_part_min {h n : ℕ}
    (hh : 2 ≤ h) (hn : 0 < n) :
    HasIntervalTotalColoring (completeEquipartiteGraph (2 * h) n) ((3 * h - 2) * n + 2) := by
  have hvc_lt : ∀ u p, evenPartMinVC h n u p < (3 * h - 2) * n + 2 := fun u _ ↦ by
    obtain ⟨hb, ho⟩ := evenPartVertBlockOff_lt hh u
    have hmul : (evenPartVertBlockOff h u).1 * n ≤ (3 * h - 2) * n := Nat.mul_le_mul_right n hb
    dsimp [evenPartMinVC]; omega
  have hec_lt : ∀ u p v q, u.val < v.val →
      evenPartMinEC h n u p v q < (3 * h - 2) * n + 2 := fun u p v q huv ↦ by
    have hne : u ≠ v := fun h ↦ by subst h; omega
    have hm := evenPartBlockMultSymm_lt hh hne
    have hrem := Nat.mod_lt (p.val + q.val + 1) hn
    have hle : (evenPartBlockMultSymm h u v + 1) * n ≤ (3 * h - 2) * n :=
      Nat.mul_le_mul_right n hm
    have hle' : evenPartBlockMultSymm h u v * n + n ≤ (3 * h - 2) * n := by
      simpa [Nat.add_mul, Nat.one_mul] using hle
    dsimp [evenPartMinEC]; omega
  have hvv : ∀ u p v q, u.val < v.val →
      evenPartMinVC h n u p ≠ evenPartMinVC h n v q := fun u _ v _ huv hcol ↦ by
    have hne : u ≠ v := fun he ↦ by subst he; omega
    have hne_col := vert_block_off_ne hn hn (evenPartVertBlockOff_inj hh hne)
      (evenPartVertBlockOff_sep hh u) (evenPartVertBlockOff_sep hh v)
    dsimp [evenPartMinVC] at hcol
    exact hne_col (by rw [Nat.add_zero, Nat.add_zero]; exact hcol)
  let C := mkEquipartiteTotalColoring (r := 2 * h) (n := n) (t := (3 * h - 2) * n + 2)
    (evenPartMinVC h n) (evenPartMinEC h n) hvc_lt hec_lt hvv
    (fun u p v q huv hcol ↦ evenPartMin_hve hh hn u v p q (fun h ↦ by subst h; omega) hcol)
    (fun u p v q huv hcol ↦ by
      have he := evenPartMin_hve hh hn v u q p (fun h ↦ by subst h; omega)
      rw [evenPartBlockMultSymm_symm (fun h ↦ by subst h; omega), Nat.add_comm q.val p.val] at he
      dsimp [evenPartMinEC] at hcol; exact he hcol)
    (evenPartMin_hee hh hn)
  have hspec : ∀ u : Fin (2 * h), ∀ p : Fin n,
      closedStarSpectrum (completeEquipartiteGraph (2 * h) n) C (u, p) =
        Icc (let lo := evenPartBlockLo h u
             if evenPartVertBlockOff h u = (lo, 0) then lo * n else lo * n + 1)
            ((let lo := evenPartBlockLo h u
              if evenPartVertBlockOff h u = (lo, 0) then lo * n else lo * n + 1) +
                (2 * h - 1) * n) := by
    intro u p; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkEquipartite] at hk; rw [mem_Icc]
      have hu := u.isLt
      have hout := evenPartVertBlockOff_outside_star hh (u := u)
      rcases hk with rfl | ⟨⟨v, q⟩, hne, rfl⟩
      · dsimp [evenPartMinVC]
        rcases hout with ⟨hb_eq, ho_eq⟩ | ⟨hb_eq, ho_eq⟩
        · have hpair : evenPartVertBlockOff h u = (evenPartBlockLo h u, 0) :=
            Prod.ext hb_eq ho_eq
          rw [ite_eq_left hpair, hb_eq, ho_eq]; omega
        · have hpair : evenPartVertBlockOff h u ≠ (evenPartBlockLo h u, 0) := fun hc ↦ by
            have := congrArg Prod.snd hc; omega
          rw [ite_eq_right hpair, hb_eq, ho_eq]
          have hmul : (evenPartBlockLo h u + 2 * h - 1) * n =
              evenPartBlockLo h u * n + (2 * h - 1) * n := by
            have h1 : evenPartBlockLo h u + 2 * h - 1 = evenPartBlockLo h u + (2 * h - 1) := by
              omega
            rw [h1, Nat.add_mul]
          omega
      · dsimp only at hne
        have heval : (if u.val < v.val then evenPartMinEC h n u p v q
              else evenPartMinEC h n v q u p) =
            evenPartBlockMultSymm h u v * n + (p.val + q.val + 1) % n + 1 := by
          dsimp [evenPartMinEC]; by_cases hlt : u.val < v.val
          · rw [ite_eq_left hlt]
          · rw [ite_eq_right hlt, evenPartBlockMultSymm_symm hne.symm, Nat.add_comm q.val p.val]
        rw [heval]
        have hb := evenPartBlockMultSymm_bounds hh hne
        have hrem := Nat.mod_lt (p.val + q.val + 1) hn
        have hlo_le : evenPartBlockLo h u * n ≤ evenPartBlockMultSymm h u v * n :=
          Nat.mul_le_mul_right n hb.1
        have hhi_1 : evenPartBlockMultSymm h u v + 1 ≤ evenPartBlockLo h u + (2 * h - 1) := by
          have hb2 : evenPartBlockMultSymm h u v ≤ evenPartBlockLo h u + 2 * h - 2 := hb.2
          omega
        have hhi_le : (evenPartBlockMultSymm h u v + 1) * n ≤
            (evenPartBlockLo h u + (2 * h - 1)) * n := Nat.mul_le_mul_right n hhi_1
        have hhi_le' : evenPartBlockMultSymm h u v * n + n ≤
            evenPartBlockLo h u * n + (2 * h - 1) * n := by
          simpa [Nat.add_mul, Nat.one_mul] using hhi_le
        by_cases hpair : evenPartVertBlockOff h u = (evenPartBlockLo h u, 0)
        · rw [ite_eq_left hpair]; omega
        · rw [ite_eq_right hpair]; omega
    · rw [card_closedStarSpectrum, degree_completeEquipartiteGraph_fin, Nat.card_Icc]; omega
  refine ⟨C, by omega, ?_, ?_⟩
  · intro c; have hc_lt := c.isLt
    by_cases hclo : c.val ≤ (2 * h - 1) * n
    · let u0 : Fin (2 * h) := ⟨0, by omega⟩
      exact exists_preimage_of_mem_closedStarSpectrum_eq C (v := (u0, ⟨0, hn⟩)) (by
        rw [hspec, mem_Icc]
        have hlo0 : evenPartBlockLo h u0 = 0 := by rw [evenPartBlockLo_def]; simp [u0]
        have hv0 : evenPartVertBlockOff h u0 = (0, 0) := by
          dsimp [evenPartVertBlockOff, u0]
        rw [hlo0, hv0, ite_eq_left rfl]; omega)
    · let umax : Fin (2 * h) := ⟨2 * h - 1, by omega⟩
      exact exists_preimage_of_mem_closedStarSpectrum_eq C (v := (umax, ⟨0, hn⟩)) (by
        rw [hspec, mem_Icc]
        have hlo_max : evenPartBlockLo h umax = h - 1 := by
          rw [evenPartBlockLo_def]; dsimp [umax]; split_ifs <;> omega
        have hv_max : evenPartVertBlockOff h umax = (3 * h - 2, 1) := by
          dsimp [evenPartVertBlockOff, umax]
          split_ifs <;> (first | rfl | omega)
        have hne_pair : evenPartVertBlockOff h umax ≠ (evenPartBlockLo h umax, 0) := fun hc ↦ by
          have hsnd := congrArg Prod.snd hc; rw [hv_max] at hsnd; simp at hsnd
        rw [ite_eq_right hne_pair, hlo_max]
        have hrew : (h - 1) * n + (2 * h - 1) * n = (3 * h - 2) * n := by
          have h1 : (h - 1) + (2 * h - 1) = 3 * h - 2 := by omega
          rw [← Nat.add_mul, h1]
        have hle : (h - 1) * n ≤ (2 * h - 1) * n := Nat.mul_le_mul_right n (by omega)
        omega)
  · rintro ⟨u, p⟩
    rw [hspec u p]; exact isNatInterval_Icc _ _

/-- If $r = 2$ or ($r \ge 2$ is even and $n \ge 1$ is odd), then
$K_{n, \ldots, n} \in \mathcal{T}$. -/
theorem isIntervalTotalColorable_completeEquipartiteGraph_of_even_odd {r n : ℕ}
    (hr : 2 ≤ r) (hn : 0 < n) (hcond : r = 2 ∨ (Even r ∧ Odd n)) :
    IsIntervalTotalColorable (completeEquipartiteGraph r n) := by
  by_cases hr2 : r = 2
  · subst hr2
    exact (isIntervalTotalColorable_iff_of_iso (completeEquipartiteGraphTwoIso n)).mpr
      (isIntervalTotalColorable_completeBipartiteGraph_same hn)
  · rcases hcond with rfl | ⟨hreven, _⟩
    · exact False.elim (hr2 rfl)
    · obtain ⟨h, rfl⟩ := hreven
      have hh : 2 ≤ h := by omega
      have h2h : h + h = 2 * h := by ring
      rw [h2h]
      exact (hasIntervalTotalColoring_completeEquipartiteGraph_even_part_min hh
        hn).isIntervalTotalColorable

/-- If $r = 2$ or ($r \ge 2$ is even and $n \ge 1$ is odd), then
$w_\tau(K_{n, \ldots, n}) \le (3r / 2 - 2)n + 2$ (in `ℕ`, written `(3 * r - 4) * n / 2 + 2`). -/
theorem minIntervalTotalSpan_completeEquipartiteGraph_le {r n : ℕ}
    (hr : 2 ≤ r) (hn : 0 < n) (hcond : r = 2 ∨ (Even r ∧ Odd n)) :
    minIntervalTotalSpan (completeEquipartiteGraph r n) ≤ (3 * r - 4) * n / 2 + 2 := by
  by_cases hr2 : r = 2
  · subst hr2
    rw [Iso.minIntervalTotalSpan_eq (completeEquipartiteGraphTwoIso n),
      minIntervalTotalSpan_completeBipartiteGraph_same hn]
    omega
  · rcases hcond with rfl | ⟨hreven, _⟩
    · exact False.elim (hr2 rfl)
    · obtain ⟨h, rfl⟩ := hreven
      have hh : 2 ≤ h := by omega
      have h2h : h + h = 2 * h := by ring
      have hrw : (3 * (h + h) - 4) * n / 2 + 2 = (3 * h - 2) * n + 2 := by
        have h1 : 3 * (h + h) - 4 = 2 * (3 * h - 2) := by omega
        rw [h1, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [hrw, h2h]
      exact minIntervalTotalSpan_le
        (hasIntervalTotalColoring_completeEquipartiteGraph_even_part_min hh hn)

/-- Universal interval total colorability of complete balanced multipartite graphs: for **all**
$r \ge 2$ and $n \ge 1$, $K_{n, \ldots, n} \in \mathcal{T}$. -/
theorem isIntervalTotalColorable_completeEquipartiteGraph {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    IsIntervalTotalColorable (completeEquipartiteGraph r n) := by
  by_cases hcond : r = 2 ∨ (Even r ∧ Odd n)
  · exact isIntervalTotalColorable_completeEquipartiteGraph_of_even_odd hr hn hcond
  · have hchi := chromaticNumber_totalGraph_completeEquipartiteGraph hr hn
    rw [ite_eq_right hcond] at hchi
    have hreg := isRegularOfDegree_completeEquipartiteGraph r n
    have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, hn⟩)⟩
    exact (minIntervalTotalSpan_eq_of_isRegularOfDegree hreg hchi).1

/-- Exact minimum span for non-(bipartite or even-parts/odd-size) balanced multipartite graphs:
whenever $r \ge 2$, $n \ge 1$, and $\neg(r = 2 \lor (\mathrm{Even}\,r \land \mathrm{Odd}\,n))$,
$w_\tau(K_{n, \ldots, n}) = \chi''(K_{n, \ldots, n}) = (r - 1)n + 1$. -/
theorem minIntervalTotalSpan_completeEquipartiteGraph_of_not_even_odd {r n : ℕ}
    (hr : 2 ≤ r) (hn : 0 < n) (hnot : ¬(r = 2 ∨ (Even r ∧ Odd n))) :
    minIntervalTotalSpan (completeEquipartiteGraph r n) = (r - 1) * n + 1 := by
  have hchi := chromaticNumber_totalGraph_completeEquipartiteGraph hr hn
  rw [ite_eq_right hnot] at hchi
  have hreg := isRegularOfDegree_completeEquipartiteGraph r n
  have : Nonempty (Fin r × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, hn⟩)⟩
  exact (minIntervalTotalSpan_eq_of_isRegularOfDegree hreg hchi).2

/-- Sharpness of the minimum-span upper bound for complete balanced multipartite graphs: when
$r = 2$ or ($r \ge 2$ is even and $n = 1$), $w_\tau(K_{n, \ldots, n}) = (3r / 2 - 2)n + 2$
(written `(3 * r - 4) * n / 2 + 2`). -/
theorem minIntervalTotalSpan_completeEquipartiteGraph_eq_of_eq_two_or_one {r n : ℕ}
    (hr : 2 ≤ r) (hn : 0 < n) (hsharp : r = 2 ∨ (Even r ∧ n = 1)) :
    minIntervalTotalSpan (completeEquipartiteGraph r n) = (3 * r - 4) * n / 2 + 2 := by
  rcases hsharp with rfl | ⟨hreven, rfl⟩
  · rw [Iso.minIntervalTotalSpan_eq (completeEquipartiteGraphTwoIso n),
      minIntervalTotalSpan_completeBipartiteGraph_same hn]
    omega
  · obtain ⟨h, rfl⟩ := hreven
    have hh : 1 ≤ h := by omega
    rw [Iso.minIntervalTotalSpan_eq (completeEquipartiteGraphOneIso (h + h)),
      minIntervalTotalSpan_top (by omega : 0 < h + h)]
    have heven : ¬Odd (h + h) := by rw [Nat.not_odd_iff_even]; exact ⟨h, rfl⟩
    rw [ite_eq_right heven]
    have h1 : 3 * (h + h) - 4 = 2 * (3 * h - 2) := by omega
    rw [Nat.mul_one, h1, Nat.mul_div_cancel_left _ (by decide)]
    omega

end Theorem10AndCorollary

/-! ### Theorem 11: Lower bound $W_\tau(K_{n, \ldots, n}) \ge (3r/2 - 1)n + 1$ for even $n \cdot r$
-/

section Theorem11

/-- Interval total $(3h - 1)n + 1$-coloring of `completeEquipartiteGraph (2 * h) n` for
$h \ge 2$ and $n \ge 1$. -/
private theorem hasIntervalTotalColoring_completeEquipartiteGraph_max_even_r {h n : ℕ}
    (hh : 2 ≤ h) (hn : 0 < n) :
    HasIntervalTotalColoring (completeEquipartiteGraph (2 * h) n) ((3 * h - 1) * n + 1) := by
  let vc (u : Fin (2 * h)) (p : Fin n) : ℕ :=
    (evenPartVertBlockOff h u).1 * n + (evenPartVertBlockOff h u).2 + p.val
  let ec (u : Fin (2 * h)) (p : Fin n) (v : Fin (2 * h)) (q : Fin n) : ℕ :=
    evenPartBlockMultSymm h u v * n + p.val + q.val + 1
  have hvc_lt : ∀ u p, vc u p < (3 * h - 1) * n + 1 := fun u p ↦ by
    obtain ⟨hb, ho⟩ := evenPartVertBlockOff_lt hh u
    have hle : (evenPartVertBlockOff h u).1 + 1 ≤ 3 * h - 1 := by omega
    have hmul : ((evenPartVertBlockOff h u).1 + 1) * n ≤ (3 * h - 1) * n :=
      Nat.mul_le_mul_right n hle
    have hmul' : (evenPartVertBlockOff h u).1 * n + n ≤ (3 * h - 1) * n := by
      simpa [Nat.add_mul, Nat.one_mul] using hmul
    have hp := p.isLt
    dsimp [vc]; omega
  have hec_lt : ∀ u p v q, u.val < v.val → ec u p v q < (3 * h - 1) * n + 1 := fun u p v q huv ↦ by
    have hne : u ≠ v := fun h ↦ by subst h; omega
    have hm := evenPartBlockMultSymm_lt hh hne
    have hle : (evenPartBlockMultSymm h u v + 2) * n ≤ (3 * h - 1) * n :=
      Nat.mul_le_mul_right n (by omega)
    have hle' : evenPartBlockMultSymm h u v * n + 2 * n ≤ (3 * h - 1) * n := by
      simpa [Nat.add_mul] using hle
    have hp := p.isLt; have hq := q.isLt
    dsimp [ec]; omega
  have hvv : ∀ u p v q, u.val < v.val → vc u p ≠ vc v q := fun u p v q huv hcol ↦ by
    have hne : u ≠ v := fun h ↦ by subst h; omega
    have hne_col := vert_block_off_ne p.isLt q.isLt (evenPartVertBlockOff_inj hh hne)
      (evenPartVertBlockOff_sep hh u) (evenPartVertBlockOff_sep hh v)
    dsimp [vc] at hcol
    exact hne_col hcol
  have hve : ∀ (u v : Fin (2 * h)) (p q : Fin n), u ≠ v →
      vc u p ≠ evenPartBlockMultSymm h u v * n + p.val + q.val + 1 := by
    intro u v p q hne hcol
    have hb := evenPartBlockMultSymm_bounds hh hne
    have hhi : evenPartBlockMultSymm h u v ≤ evenPartBlockLo h u + 2 * h - 2 := hb.2
    have hlo : evenPartBlockLo h u ≤ evenPartBlockMultSymm h u v := hb.1
    have hout := evenPartVertBlockOff_outside_star hh (u := u)
    have hu := u.isLt
    have hhi_add : evenPartBlockLo h u + 2 * h - 2 + 1 = evenPartBlockLo h u + 2 * h - 1 := by
      omega
    rw [← hhi_add] at hout
    exact block_add_sum_ne_vert q.isLt hlo hhi hout hcol
  let C := mkEquipartiteTotalColoring (r := 2 * h) (n := n) (t := (3 * h - 1) * n + 1) vc ec
    hvc_lt hec_lt hvv
    (fun u p v q huv hcol ↦ hve u v p q (fun h ↦ by subst h; omega) hcol)
    (fun u p v q huv hcol ↦ by
      have he := hve v u q p (fun h ↦ by subst h; omega)
      rw [evenPartBlockMultSymm_symm (fun h ↦ by subst h; omega)] at he
      dsimp [ec] at hcol; exact he (by omega))
    (by
      rintro ⟨u, p⟩ ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ h12 h13 hne hcol
      have heval : ∀ (v : Fin (2 * h)) (q : Fin n), u ≠ v →
          (if u.val < v.val then ec u p v q else ec v q u p) =
            evenPartBlockMultSymm h u v * n + p.val + q.val + 1 := by
        intro v q huv; dsimp [ec]; by_cases hlt : u.val < v.val
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt, evenPartBlockMultSymm_symm huv.symm]; omega
      rw [heval v₁ q₁ h12, heval v₂ q₂ h13] at hcol
      have hcol' : evenPartBlockMultSymm h u v₁ * n + q₁.val =
          evenPartBlockMultSymm h u v₂ * n + q₂.val := by omega
      obtain ⟨hm_eq, hq_eq⟩ := base_mul_div_unique q₁.isLt q₂.isLt hcol'
      have hv_eq := evenPartBlockMultSymm_inj hh h12 h13 hm_eq
      subst hv_eq
      exact hne (Prod.ext rfl (Fin.ext hq_eq)))
  have hspec : ∀ u : Fin (2 * h), ∀ p : Fin n,
      closedStarSpectrum (completeEquipartiteGraph (2 * h) n) C (u, p) =
        Icc (let lo := evenPartBlockLo h u
             if evenPartVertBlockOff h u = (lo, 0) then lo * n + p.val else lo * n + p.val + 1)
            ((let lo := evenPartBlockLo h u
              if evenPartVertBlockOff h u = (lo, 0) then lo * n + p.val else lo * n + p.val + 1) +
                (2 * h - 1) * n) := by
    intro u p; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkEquipartite] at hk; rw [mem_Icc]
      have hout := evenPartVertBlockOff_outside_star hh (u := u)
      rcases hk with rfl | ⟨⟨v, q⟩, hne, rfl⟩
      · dsimp [vc]
        rcases hout with ⟨hb_eq, ho_eq⟩ | ⟨hb_eq, ho_eq⟩
        · have hpair : evenPartVertBlockOff h u = (evenPartBlockLo h u, 0) :=
            Prod.ext hb_eq ho_eq
          rw [ite_eq_left hpair, hb_eq, ho_eq]; omega
        · have hpair : evenPartVertBlockOff h u ≠ (evenPartBlockLo h u, 0) := fun hc ↦ by
            have := congrArg Prod.snd hc; omega
          rw [ite_eq_right hpair, hb_eq, ho_eq]
          have hmul : (evenPartBlockLo h u + 2 * h - 1) * n =
              evenPartBlockLo h u * n + (2 * h - 1) * n := by
            have h1 : evenPartBlockLo h u + 2 * h - 1 = evenPartBlockLo h u + (2 * h - 1) := by
              omega
            rw [h1, Nat.add_mul]
          omega
      · dsimp only at hne
        have heval : (if u.val < v.val then ec u p v q else ec v q u p) =
            evenPartBlockMultSymm h u v * n + p.val + q.val + 1 := by
          dsimp [ec]; by_cases hlt : u.val < v.val
          · rw [ite_eq_left hlt]
          · rw [ite_eq_right hlt, evenPartBlockMultSymm_symm hne.symm]; omega
        rw [heval]
        have hb := evenPartBlockMultSymm_bounds hh hne
        have hlo : evenPartBlockLo h u ≤ evenPartBlockMultSymm h u v := hb.1
        have hhi : evenPartBlockMultSymm h u v ≤ evenPartBlockLo h u + 2 * h - 2 := hb.2
        obtain ⟨hlo_m, hhi_m⟩ := block_add_sum_mem_Icc (p := p.val) q.isLt hlo hhi
        have hrew : (evenPartBlockLo h u + 2 * h - 2 + 1) * n =
            evenPartBlockLo h u * n + (2 * h - 1) * n := by
          have h1 : evenPartBlockLo h u + 2 * h - 2 + 1 = evenPartBlockLo h u + (2 * h - 1) := by
            omega
          rw [h1, Nat.add_mul]
        rw [hrew] at hhi_m
        by_cases hpair : evenPartVertBlockOff h u = (evenPartBlockLo h u, 0)
        · rw [ite_eq_left hpair]; omega
        · rw [ite_eq_right hpair]; omega
    · rw [card_closedStarSpectrum, degree_completeEquipartiteGraph_fin, Nat.card_Icc]; omega
  refine ⟨C, Nat.succ_pos _, ?_, ?_⟩
  · intro c; have hc_lt := c.isLt
    by_cases hc_lo : c.val ≤ (2 * h - 1) * n + (n - 1)
    · let u0 : Fin (2 * h) := ⟨0, by omega⟩
      let p : Fin n := ⟨min c.val (n - 1), by omega⟩
      exact exists_preimage_of_mem_closedStarSpectrum_eq C (v := (u0, p)) (by
        rw [hspec, mem_Icc]
        have hlo0 : evenPartBlockLo h u0 = 0 := by rw [evenPartBlockLo_def]; simp [u0]
        have hv0 : evenPartVertBlockOff h u0 = (0, 0) := by
          dsimp [evenPartVertBlockOff, u0]
        rw [hlo0, hv0, ite_eq_left rfl]; dsimp [p]; omega)
    · let umax : Fin (2 * h) := ⟨2 * h - 1, by omega⟩
      let p : Fin n := ⟨n - 1, by omega⟩
      exact exists_preimage_of_mem_closedStarSpectrum_eq C (v := (umax, p)) (by
        rw [hspec, mem_Icc]
        have hlo_max : evenPartBlockLo h umax = h - 1 := by
          rw [evenPartBlockLo_def]; dsimp [umax]; split_ifs <;> omega
        have hv_max : evenPartVertBlockOff h umax = (3 * h - 2, 1) := by
          dsimp [evenPartVertBlockOff, umax]
          split_ifs <;> (first | rfl | omega)
        have hne_pair : evenPartVertBlockOff h umax ≠ (evenPartBlockLo h umax, 0) := fun hc ↦ by
          have hsnd := congrArg Prod.snd hc; rw [hv_max] at hsnd; simp at hsnd
        rw [ite_eq_right hne_pair, hlo_max]
        have hlo_eq : (h - 1) * n + p.val + 1 = h * n := by
          have h1 : p.val + 1 = n := by dsimp [p]; omega
          have h2 : (h - 1) + 1 = h := by omega
          rw [Nat.add_assoc, h1, ← Nat.add_one_mul, h2]
        have hhi_eq : (h - 1) * n + p.val + 1 + (2 * h - 1) * n = (3 * h - 1) * n := by
          have h1 : h + (2 * h - 1) = 3 * h - 1 := by omega
          rw [hlo_eq, ← Nat.add_mul, h1]
        have hle : h * n ≤ (2 * h - 1) * n := Nat.mul_le_mul_right n (by omega)
        omega)
  · rintro ⟨u, p⟩
    rw [hspec u p]; exact isNatInterval_Icc _ _

private def splitPart {r m : ℕ} (hm : 0 < m) (i : Fin r) (p : Fin (2 * m)) : Fin (2 * r) × Fin m :=
  (⟨if p.val < m then i.val else i.val + r, by have := i.isLt; split_ifs <;> omega⟩,
   ⟨p.val % m, Nat.mod_lt _ hm⟩)

private lemma splitPart_inj {r m : ℕ} (hm : 0 < m) {i₁ i₂ : Fin r} {p₁ p₂ : Fin (2 * m)}
    (heq : splitPart hm i₁ p₁ = splitPart hm i₂ p₂) : i₁ = i₂ ∧ p₁ = p₂ := by
  have h1 := congrArg (fun x : Fin (2 * r) × Fin m ↦ x.1.val) heq
  have h2 := congrArg (fun x : Fin (2 * r) × Fin m ↦ x.2.val) heq
  dsimp [splitPart] at h1 h2
  have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hp1 := p₁.isLt; have hp2 := p₂.isLt
  have hj_eq : i₁.val = i₂.val := by
    by_cases h1lt : p₁.val < m <;> by_cases h2lt : p₂.val < m
    · rw [ite_eq_left h1lt, ite_eq_left h2lt] at h1; exact h1
    · rw [ite_eq_left h1lt, ite_eq_right h2lt] at h1; omega
    · rw [ite_eq_right h1lt, ite_eq_left h2lt] at h1; omega
    · rw [ite_eq_right h1lt, ite_eq_right h2lt] at h1; omega
  have hq_eq : p₁.val = p₂.val := by
    by_cases h1lt : p₁.val < m <;> by_cases h2lt : p₂.val < m
    · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h2; exact h2
    · rw [ite_eq_left h1lt, ite_eq_right h2lt] at h1; omega
    · rw [ite_eq_right h1lt, ite_eq_left h2lt] at h1; omega
    · have h1m : p₁.val % m = p₁.val - m := by
        have hrw : p₁.val = (p₁.val - m) + m := by omega
        conv_lhs => rw [hrw]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2m : p₂.val % m = p₂.val - m := by
        have hrw : p₂.val = (p₂.val - m) + m := by omega
        conv_lhs => rw [hrw]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1m, h2m] at h2; omega
  exact ⟨Fin.ext hj_eq, Fin.ext hq_eq⟩

private lemma splitPart_fst_ne {r m : ℕ} (hm : 0 < m) (i : Fin r) (p : Fin (2 * m))
    (j : Fin r) (q : Fin (2 * m)) (hij : i ≠ j) :
    (splitPart hm i p).1 ≠ (splitPart hm j q).1 := by
  intro h
  have heq := congrArg Fin.val h
  dsimp [splitPart] at heq
  have hi := i.isLt; have hj := j.isLt
  split_ifs at heq <;> exact hij (Fin.ext (by omega))

private lemma splitPart_not_opp {r m : ℕ} (hm : 0 < m) (i : Fin r) (p : Fin (2 * m))
    (j : Fin r) (q : Fin (2 * m)) (hij : i ≠ j) :
    (splitPart hm j q).1.val ≠ (splitPart hm i p).1.val + r ∧
      (splitPart hm i p).1.val ≠ (splitPart hm j q).1.val + r := by
  have hi := i.isLt; have hj := j.isLt
  dsimp [splitPart]; split_ifs <;> constructor <;> intro h <;> exact hij (Fin.ext (by omega))

private def splitCompMult (r : ℕ) (u v : Fin (2 * r)) : ℕ :=
  let m0 := evenPartBlockMultSymm r u v
  if m0 < r - 1 then m0 else m0 - 1

private lemma splitCompMult_bounds {r : ℕ} (hr : 2 ≤ r) {u v : Fin (2 * r)} (hne : u ≠ v)
    (h1 : v.val ≠ u.val + r) (h2 : u.val ≠ v.val + r) :
    evenPartBlockLo r u ≤ splitCompMult r u v ∧
      splitCompMult r u v ≤ evenPartBlockLo r u + 2 * r - 3 := by
  have hb := evenPartBlockMultSymm_bounds hr hne
  have hlo_le := evenPartBlockLo_le_sub_one hr u
  have hnot_eq : evenPartBlockMultSymm r u v ≠ r - 1 :=
    fun heq ↦ ((evenPartBlockMultSymm_eq_sub_one_iff hr hne).mp heq).elim h1 h2
  dsimp [splitCompMult]
  by_cases hm0 : evenPartBlockMultSymm r u v < r - 1
  · rw [ite_eq_left hm0]; omega
  · rw [ite_eq_right hm0]; omega

private lemma splitCompMult_lt {r : ℕ} (hr : 2 ≤ r) {u v : Fin (2 * r)} (hne : u ≠ v)
    (h1 : v.val ≠ u.val + r) (h2 : u.val ≠ v.val + r) : splitCompMult r u v < 3 * r - 3 := by
  have hb := splitCompMult_bounds hr hne h1 h2
  have hlo_le := evenPartBlockLo_le_sub_one hr u
  omega

private lemma splitCompMult_inj {r : ℕ} (hr : 2 ≤ r) {u v₁ v₂ : Fin (2 * r)}
    (h1 : u ≠ v₁) (h2 : u ≠ v₂) (h1a : v₁.val ≠ u.val + r) (h1b : u.val ≠ v₁.val + r)
    (h2a : v₂.val ≠ u.val + r) (h2b : u.val ≠ v₂.val + r)
    (heq : splitCompMult r u v₁ = splitCompMult r u v₂) : v₁ = v₂ := by
  have hn1 : evenPartBlockMultSymm r u v₁ ≠ r - 1 :=
    fun h ↦ ((evenPartBlockMultSymm_eq_sub_one_iff hr h1).mp h).elim h1a h1b
  have hn2 : evenPartBlockMultSymm r u v₂ ≠ r - 1 :=
    fun h ↦ ((evenPartBlockMultSymm_eq_sub_one_iff hr h2).mp h).elim h2a h2b
  dsimp [splitCompMult] at heq
  split_ifs at heq with ha hb
  · exact evenPartBlockMultSymm_inj hr h1 h2 heq
  · omega
  · omega
  · exact evenPartBlockMultSymm_inj hr h1 h2 (by omega)

private def evenNMaxVC {r m : ℕ} (hm : 0 < m) (i : Fin r) (p : Fin (2 * m)) : ℕ :=
  (splitPartVertBlockOff r (splitPart hm i p).1).1 * m +
    (splitPartVertBlockOff r (splitPart hm i p).1).2 + (splitPart hm i p).2.val

private def evenNMaxEC {r m : ℕ} (hm : 0 < m)
    (i : Fin r) (p : Fin (2 * m)) (j : Fin r) (q : Fin (2 * m)) : ℕ :=
  splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 * m +
    (splitPart hm i p).2.val + (splitPart hm j q).2.val + 1

private lemma evenNMax_hve {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (i j : Fin r) (p q : Fin (2 * m)) (hij : i ≠ j) :
    evenNMaxVC hm i p ≠ splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 * m +
      (splitPart hm i p).2.val + (splitPart hm j q).2.val + 1 := by
  intro hcol
  have hne := splitPart_fst_ne hm i p j q hij
  obtain ⟨h1, h2⟩ := splitPart_not_opp hm i p j q hij
  have hb := splitCompMult_bounds hr hne h1 h2
  have hlo : evenPartBlockLo r (splitPart hm i p).1 ≤
      splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 := hb.1
  have hhi : splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 ≤
      evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 3 := hb.2
  have hout := splitPartVertBlockOff_outside_star hr (splitPart hm i p).1
  have hhi_add : evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 3 + 1 =
      evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 2 := by omega
  rw [← hhi_add] at hout
  exact block_add_sum_ne_vert (splitPart hm j q).2.isLt hlo hhi hout hcol

private lemma evenNMax_hee {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (u₁ u₂ u₃ : Fin r × Fin (2 * m)) (h12 : u₁.1 ≠ u₂.1) (h13 : u₁.1 ≠ u₃.1) (hne : u₂ ≠ u₃) :
    (if u₁.1.val < u₂.1.val then evenNMaxEC hm u₁.1 u₁.2 u₂.1 u₂.2
      else evenNMaxEC hm u₂.1 u₂.2 u₁.1 u₁.2) ≠
    (if u₁.1.val < u₃.1.val then evenNMaxEC hm u₁.1 u₁.2 u₃.1 u₃.2
      else evenNMaxEC hm u₃.1 u₃.2 u₁.1 u₁.2) := by
  rcases u₁ with ⟨i, p⟩; rcases u₂ with ⟨j₁, q₁⟩; rcases u₃ with ⟨j₂, q₂⟩
  dsimp only at h12 h13 hne ⊢
  intro hcol
  have heval : ∀ (j : Fin r) (q : Fin (2 * m)), i ≠ j →
      (if i.val < j.val then evenNMaxEC hm i p j q else evenNMaxEC hm j q i p) =
        splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 * m +
          (splitPart hm i p).2.val + (splitPart hm j q).2.val + 1 := by
    intro j q hij; dsimp [evenNMaxEC]; by_cases hlt : i.val < j.val
    · rw [ite_eq_left hlt]
    · have hne' := splitPart_fst_ne hm i p j q hij
      rw [ite_eq_right hlt]; dsimp [splitCompMult]
      rw [evenPartBlockMultSymm_symm hne'.symm]; omega
  rw [heval j₁ q₁ h12, heval j₂ q₂ h13] at hcol
  have hne1 := splitPart_fst_ne hm i p j₁ q₁ h12
  have hne2 := splitPart_fst_ne hm i p j₂ q₂ h13
  obtain ⟨h1a, h1b⟩ := splitPart_not_opp hm i p j₁ q₁ h12
  obtain ⟨h2a, h2b⟩ := splitPart_not_opp hm i p j₂ q₂ h13
  have hcol' : splitCompMult r (splitPart hm i p).1 (splitPart hm j₁ q₁).1 * m +
        (splitPart hm j₁ q₁).2.val =
      splitCompMult r (splitPart hm i p).1 (splitPart hm j₂ q₂).1 * m +
        (splitPart hm j₂ q₂).2.val := by omega
  obtain ⟨hcm_eq, hjp_val_eq⟩ := base_mul_div_unique
    (splitPart hm j₁ q₁).2.isLt (splitPart hm j₂ q₂).2.isLt hcol'
  have hv_eq := splitCompMult_inj hr hne1 hne2 h1a h1b h2a h2b hcm_eq
  have hpair := splitPart_inj hm (Prod.ext hv_eq (Fin.ext hjp_val_eq))
  exact hne (Prod.ext hpair.1 hpair.2)

private def evenNMaxColoring {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    (completeEquipartiteGraph r (2 * m)).totalGraph.Coloring (Fin ((3 * r - 2) * m + 1)) :=
  have hvc_lt : ∀ i p, evenNMaxVC hm i p < (3 * r - 2) * m + 1 := fun i p ↦ by
    obtain ⟨hb, ho⟩ := splitPartVertBlockOff_lt hr (splitPart hm i p).1
    have hle : (splitPartVertBlockOff r (splitPart hm i p).1).1 + 1 ≤ 3 * r - 2 := by omega
    have hmul : ((splitPartVertBlockOff r (splitPart hm i p).1).1 + 1) * m ≤ (3 * r - 2) * m :=
      Nat.mul_le_mul_right m hle
    have hmul' : (splitPartVertBlockOff r (splitPart hm i p).1).1 * m + m ≤ (3 * r - 2) * m := by
      simpa [Nat.add_mul, Nat.one_mul] using hmul
    have hjp := (splitPart hm i p).2.isLt
    dsimp [evenNMaxVC]; omega
  have hec_lt : ∀ i p j q, i.val < j.val →
      evenNMaxEC hm i p j q < (3 * r - 2) * m + 1 := fun i p j q hij ↦ by
    have hij' : i ≠ j := fun h ↦ by subst h; omega
    have hne := splitPart_fst_ne hm i p j q hij'
    obtain ⟨h1, h2⟩ := splitPart_not_opp hm i p j q hij'
    have hcm := splitCompMult_lt hr hne h1 h2
    have hle : (splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 + 2) * m ≤
        (3 * r - 2) * m := Nat.mul_le_mul_right m (by omega)
    have hle' : splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 * m + 2 * m ≤
        (3 * r - 2) * m := by simpa [Nat.add_mul] using hle
    have hp := (splitPart hm i p).2.isLt; have hq := (splitPart hm j q).2.isLt
    dsimp [evenNMaxEC]; omega
  have hvv : ∀ i p j q, i.val < j.val →
      evenNMaxVC hm i p ≠ evenNMaxVC hm j q := fun i p j q hij hcol ↦ by
    have hne := splitPart_fst_ne hm i p j q (fun h ↦ by subst h; omega)
    have h := vert_block_off_ne (splitPart hm i p).2.isLt (splitPart hm j q).2.isLt
      (splitPartVertBlockOff_inj hr hne)
      (splitPartVertBlockOff_sep hr (splitPart hm i p).1)
      (splitPartVertBlockOff_sep hr (splitPart hm j q).1)
    dsimp [evenNMaxVC] at hcol
    exact h hcol
  mkEquipartiteTotalColoring (r := r) (n := 2 * m) (t := (3 * r - 2) * m + 1)
    (evenNMaxVC hm) (evenNMaxEC hm) hvc_lt hec_lt hvv
    (fun i p j q hij hcol ↦ evenNMax_hve hr hm i j p q (fun h ↦ by subst h; omega) hcol)
    (fun i p j q hij hcol ↦ by
      have he := evenNMax_hve hr hm j i q p (fun h ↦ by subst h; omega)
      have hne := splitPart_fst_ne hm i p j q (fun h ↦ by subst h; omega)
      have hcsymm : splitCompMult r (splitPart hm j q).1 (splitPart hm i p).1 =
          splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 := by
        dsimp [splitCompMult]; rw [evenPartBlockMultSymm_symm hne.symm]
      rw [hcsymm] at he
      dsimp [evenNMaxEC] at hcol; exact he (by omega))
    (evenNMax_hee hr hm)

private lemma closedStarSpectrum_evenNMaxColoring {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (i : Fin r) (p : Fin (2 * m)) :
    closedStarSpectrum (completeEquipartiteGraph r (2 * m))
        (evenNMaxColoring hr hm) (i, p) =
      Icc (let u := (splitPart hm i p).1
           let jp := (splitPart hm i p).2.val
           let lo := evenPartBlockLo r u
           if splitPartVertBlockOff r u = (lo, 0) then lo * m + jp else lo * m + jp + 1)
          ((let u := (splitPart hm i p).1
            let jp := (splitPart hm i p).2.val
            let lo := evenPartBlockLo r u
            if splitPartVertBlockOff r u = (lo, 0) then lo * m + jp else lo * m + jp + 1) +
              (r - 1) * (2 * m)) := by
  dsimp only [evenNMaxColoring]
  apply eq_of_subset_of_card_le
  · intro k hk; rw [closedStarSpectrum_mkEquipartite] at hk; rw [mem_Icc]
    have hout := splitPartVertBlockOff_outside_star hr (splitPart hm i p).1
    rcases hk with rfl | ⟨⟨j, q⟩, hne, rfl⟩
    · dsimp [evenNMaxVC]
      rcases hout with ⟨hb_eq, ho_eq⟩ | ⟨hb_eq, ho_eq⟩
      · have hpair : splitPartVertBlockOff r (splitPart hm i p).1 =
            (evenPartBlockLo r (splitPart hm i p).1, 0) := Prod.ext hb_eq ho_eq
        rw [ite_eq_left hpair, hb_eq, ho_eq]; omega
      · have hpair : splitPartVertBlockOff r (splitPart hm i p).1 ≠
            (evenPartBlockLo r (splitPart hm i p).1, 0) := fun hc ↦ by
          have := congrArg Prod.snd hc; omega
        rw [ite_eq_right hpair, hb_eq, ho_eq]
        have hmul : (evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 2) * m =
            evenPartBlockLo r (splitPart hm i p).1 * m + (r - 1) * (2 * m) := by
          have h1 : evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 2 =
              evenPartBlockLo r (splitPart hm i p).1 + 2 * (r - 1) := by omega
          rw [h1, Nat.add_mul, Nat.mul_comm 2 (r - 1), Nat.mul_assoc]
        omega
    · dsimp only at hne
      have heval : (if i.val < j.val then evenNMaxEC hm i p j q
            else evenNMaxEC hm j q i p) =
          splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 * m +
            (splitPart hm i p).2.val + (splitPart hm j q).2.val + 1 := by
        dsimp [evenNMaxEC]; by_cases hlt : i.val < j.val
        · rw [ite_eq_left hlt]
        · have hne' := splitPart_fst_ne hm i p j q hne
          rw [ite_eq_right hlt]; dsimp [splitCompMult]
          rw [evenPartBlockMultSymm_symm hne'.symm]; omega
      rw [heval]
      obtain ⟨h1, h2⟩ := splitPart_not_opp hm i p j q hne
      have hb := splitCompMult_bounds hr (splitPart_fst_ne hm i p j q hne) h1 h2
      have hlo : evenPartBlockLo r (splitPart hm i p).1 ≤
          splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 := hb.1
      have hhi : splitCompMult r (splitPart hm i p).1 (splitPart hm j q).1 ≤
          evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 3 := hb.2
      obtain ⟨hlo_m, hhi_m⟩ := block_add_sum_mem_Icc (p := (splitPart hm i p).2.val)
        (splitPart hm j q).2.isLt hlo hhi
      have hrew : (evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 3 + 1) * m =
          evenPartBlockLo r (splitPart hm i p).1 * m + (r - 1) * (2 * m) := by
        have h1 : evenPartBlockLo r (splitPart hm i p).1 + 2 * r - 3 + 1 =
            evenPartBlockLo r (splitPart hm i p).1 + 2 * (r - 1) := by omega
        rw [h1, Nat.add_mul, Nat.mul_comm 2 (r - 1), Nat.mul_assoc]
      rw [hrew] at hhi_m
      by_cases hpair : splitPartVertBlockOff r (splitPart hm i p).1 =
          (evenPartBlockLo r (splitPart hm i p).1, 0)
      · rw [ite_eq_left hpair]; omega
      · rw [ite_eq_right hpair]; omega
  · rw [card_closedStarSpectrum, degree_completeEquipartiteGraph_fin, Nat.card_Icc]; omega

/-- Interval total `(3 * r - 2) * m + 1`-coloring of `completeEquipartiteGraph r (2 * m)` for
`r ≥ 2` and `m ≥ 1`, obtained by splitting each part into two halves `Fin (2 * r)` and applying the
compressed 8-clause multiplier `evenPartBlockMultSymm r` (skipping `u - v = ±r`). -/
private theorem hasIntervalTotalColoring_completeEquipartiteGraph_max_even_n {r m : ℕ}
    (hr : 2 ≤ r) (hm : 0 < m) :
    HasIntervalTotalColoring (completeEquipartiteGraph r (2 * m)) ((3 * r - 2) * m + 1) := by
  let C := evenNMaxColoring hr hm
  refine ⟨C, Nat.succ_pos _, ?_, ?_⟩
  · intro c; have hc_lt := c.isLt
    by_cases hc_lo : c.val ≤ (2 * r - 2) * m + (m - 1)
    · let i0 : Fin r := ⟨0, by omega⟩
      let u0 : Fin (2 * r) := ⟨0, by omega⟩
      let q : Fin (2 * m) := ⟨min c.val (m - 1), by omega⟩
      exact exists_preimage_of_mem_closedStarSpectrum_eq C (v := (i0, q)) (by
        rw [closedStarSpectrum_evenNMaxColoring hr hm, mem_Icc]
        dsimp only
        have hsp1 : (splitPart hm i0 q).1 = u0 :=
          Fin.ext (by dsimp [splitPart, i0, u0]; rw [ite_eq_left (by dsimp [q]; omega)])
        have hsp2 : (splitPart hm i0 q).2.val = min c.val (m - 1) := by
          dsimp [splitPart, q]; exact Nat.mod_eq_of_lt (by omega)
        have hlo0 : evenPartBlockLo r u0 = 0 := by rw [evenPartBlockLo_def]; simp [u0]
        have hv0 : splitPartVertBlockOff r u0 = (0, 0) := by
          dsimp [splitPartVertBlockOff, u0]
        rw [hsp1, hsp2, hlo0, hv0, ite_eq_left rfl]
        have hle_top : (2 * r - 2) * m + (m - 1) = (r - 1) * (2 * m) + (m - 1) := by
          have h1 : 2 * r - 2 = 2 * (r - 1) := by omega
          rw [h1, Nat.mul_comm 2 (r - 1), Nat.mul_assoc]
        omega)
    · let imax : Fin r := ⟨r - 1, by omega⟩
      let u_max : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
      let q : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      exact exists_preimage_of_mem_closedStarSpectrum_eq C (v := (imax, q)) (by
        rw [closedStarSpectrum_evenNMaxColoring hr hm, mem_Icc]
        dsimp only
        have hsp1 : (splitPart hm imax q).1 = u_max := by
          apply Fin.ext; dsimp [splitPart, imax, q, u_max]; rw [ite_eq_right (by omega)]; omega
        have hsp2 : (splitPart hm imax q).2.val = m - 1 := by
          dsimp [splitPart, q]
          have hadd : 2 * m - 1 = (m - 1) + m := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlo_max : evenPartBlockLo r u_max = r - 1 := by
          rw [evenPartBlockLo_def]; dsimp [u_max]; split_ifs <;> omega
        have hv_max : splitPartVertBlockOff r u_max = (3 * r - 3, 1) := by
          dsimp [splitPartVertBlockOff, u_max]
          split_ifs <;> (first | rfl | omega)
        have hne_pair : splitPartVertBlockOff r u_max ≠ (evenPartBlockLo r u_max, 0) := fun hc ↦ by
          have hsnd := congrArg Prod.snd hc; rw [hv_max] at hsnd; simp at hsnd
        rw [hsp1, hsp2, ite_eq_right hne_pair, hlo_max]
        have hlo_eq : (r - 1) * m + (m - 1) + 1 = r * m := by
          have h1 : (m - 1) + 1 = m := by omega
          have h2 : (r - 1) + 1 = r := by omega
          rw [Nat.add_assoc, h1, ← Nat.add_one_mul, h2]
        have hhi_eq : (r - 1) * m + (m - 1) + 1 + (r - 1) * (2 * m) = (3 * r - 2) * m := by
          have h1 : r * m + (r - 1) * (2 * m) = (r + 2 * (r - 1)) * m := by ring
          have h2 : r + 2 * (r - 1) = 3 * r - 2 := by omega
          rw [hlo_eq, h1, h2]
        have hle_lo : r * m ≤ (2 * r - 2) * m + (m - 1) := by
          have h1 : r * m ≤ (2 * r - 2) * m := Nat.mul_le_mul_right m (by omega)
          omega
        omega)
  · rintro ⟨i, p⟩
    rw [closedStarSpectrum_evenNMaxColoring hr hm i p]; exact isNatInterval_Icc _ _

/-- If $r \ge 2$, $n \ge 1$, and $n \cdot r$ is even, then
$W_\tau(K_{n, \ldots, n}) \ge (3r / 2 - 1)n + 1$ (in `ℕ`, written `(3 * r - 2) * n / 2 + 1`). -/
theorem le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul {r n : ℕ}
    (hr : 2 ≤ r) (hn : 0 < n) (heven : Even (n * r)) :
    (3 * r - 2) * n / 2 + 1 ≤ maxIntervalTotalSpan (completeEquipartiteGraph r n) := by
  rcases Nat.even_mul.mp heven with hneven | hreven
  · obtain ⟨m, rfl⟩ := hneven
    have hm : 0 < m := by omega
    have hm2 : m + m = 2 * m := by ring
    have hrw : (3 * r - 2) * (2 * m) / 2 + 1 = (3 * r - 2) * m + 1 := by
      have h1 : (3 * r - 2) * (2 * m) = 2 * ((3 * r - 2) * m) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    rw [hm2, hrw]
    exact le_maxIntervalTotalSpan
      (hasIntervalTotalColoring_completeEquipartiteGraph_max_even_n hr hm)
  · by_cases hr2 : r = 2
    · subst hr2
      rw [Iso.maxIntervalTotalSpan_eq (completeEquipartiteGraphTwoIso n),
        maxIntervalTotalSpan_completeBipartiteGraph_same hn]
      have hrw : (3 * 2 - 2) * n / 2 + 1 = 2 * n + 1 := by omega
      rw [hrw]
      split_ifs <;> omega
    · obtain ⟨h, rfl⟩ := hreven
      have hh : 2 ≤ h := by omega
      have h2h : h + h = 2 * h := by ring
      have hrw : (3 * (h + h) - 2) * n / 2 + 1 = (3 * h - 1) * n + 1 := by
        have h1 : 3 * (h + h) - 2 = 2 * (3 * h - 1) := by omega
        rw [h1, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [hrw, h2h]
      exact le_maxIntervalTotalSpan
        (hasIntervalTotalColoring_completeEquipartiteGraph_max_even_r hh hn)

end Theorem11

/-! ### Concrete intended-domain evaluations -/

section ConcreteEvaluation

/-- Concrete evaluation on $K_{3, 3, 3, 3}$ ($r = 4$, $n = 3$):
$K_{3, 3, 3, 3} \in \mathcal{T}$, $\chi''(K_{3, 3, 3, 3}) = 11$,
$11 \le w_\tau(K_{3, 3, 3, 3}) \le 14$, and $16 \le W_\tau(K_{3, 3, 3, 3})$. -/
theorem completeEquipartiteGraph_four_three_spans :
    IsIntervalTotalColorable (completeEquipartiteGraph 4 3) ∧
      (completeEquipartiteGraph 4 3).totalGraph.chromaticNumber = 11 ∧
      minIntervalTotalSpan (completeEquipartiteGraph 4 3) ≤ 14 ∧
      16 ≤ maxIntervalTotalSpan (completeEquipartiteGraph 4 3) := by
  refine ⟨isIntervalTotalColorable_completeEquipartiteGraph (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [chromaticNumber_totalGraph_completeEquipartiteGraph (by decide) (by decide)]; decide
  · exact minIntervalTotalSpan_completeEquipartiteGraph_le (by decide) (by decide)
      (Or.inr ⟨by decide, by decide⟩)
  · exact le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul (r := 4) (n := 3)
      (by decide) (by decide) (by decide)

/-- Concrete evaluation on $K_{2, 2, 2}$ ($r = 3$, $n = 2$):
$\chi''(K_{2, 2, 2}) = 5$, $w_\tau(K_{2, 2, 2}) = 5$, and $8 \le W_\tau(K_{2, 2, 2})$. -/
theorem completeEquipartiteGraph_three_two_spans :
    (completeEquipartiteGraph 3 2).totalGraph.chromaticNumber = 5 ∧
      minIntervalTotalSpan (completeEquipartiteGraph 3 2) = 5 ∧
      8 ≤ maxIntervalTotalSpan (completeEquipartiteGraph 3 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chromaticNumber_totalGraph_completeEquipartiteGraph (by decide) (by decide)]; decide
  · exact minIntervalTotalSpan_completeEquipartiteGraph_of_not_even_odd (by decide) (by decide)
      (by decide)
  · exact le_maxIntervalTotalSpan_completeEquipartiteGraph_of_even_mul (r := 3) (n := 2)
      (by decide) (by decide) (by decide)

end ConcreteEvaluation

end Papers.arxiv_1408_2317
