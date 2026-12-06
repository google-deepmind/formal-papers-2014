module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wrochna, "Homomorphism
   Reconfiguration via Homotopy", arXiv:1408.2812 (v2), https://arxiv.org/abs/1408.2812, DOI:
   https://doi.org/10.1137/17m1122578. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2812.Characterization
public import Papers.arxiv_1408_2812.Errata
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases

/-!
# Homomorphism Reconfiguration: 3-Coloring via Reconfiguration (Theorem 9.1)

Formalizes Theorem 9.1 (`\label{lem:3col}`) from Section 9 of *Homomorphism reconfiguration via
homotopy* (`arXiv:1408.2812` v2, `homoReconf.tex`):

> Every finite simple graph `G` with no cycle of length divisible by `3` is `3`-colorable.

Following the paper's proof, we proceed by strong induction on the number of edges of `G`:
deleting an arbitrary edge `e = s(u, v)` yields a `3`-coloring `α` of `G' := G.deleteEdges {e}`.
When `α u = α v` and `u, v` lie in the same connected component of `G'`, we rotate `α` to
`β(x) = α(x) + 1 (mod 3)` on that component and apply Theorem 6.1
(`isRealizable_iff_of_no_tightClosedWalk`) to the length-`2` walk `α(u) → α(u) + 2 → α(u) + 1` in
`K_3`. Absence of cycles of length divisible by `3` rules out any `α`-tight closed walk, yielding
a reconfiguration sequence in `Hom_1(C, K_3)` along which the first color change at `u` or `v`
separates their colors and extends to a valid `3`-coloring of `G`.

## Main declarations

- `Papers.arxiv_1408_2812.exists_hom_completeThree_of_no_cycle_dvd_three`
- `Papers.arxiv_1408_2812.colorable_three_of_no_cycle_dvd_three`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017): Section 9,
  lines 897–911 (Theorem 9.1).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph

private lemma completeThree_adj_iff (a b : Fin 3) : completeThree.Adj a b ↔ a ≠ b := Iff.rfl

/-- Local decidable adjacency instance for `completeThree`. -/
local instance instDecAdjCompleteThree : DecidableRel completeThree.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b))

private def rot3 (c : Fin 3) : Fin 3 :=
  ⟨(c.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩

private lemma rot3_ne (c : Fin 3) : rot3 c ≠ c := by
  fin_cases c <;> decide

private lemma rot3_adj {a b : Fin 3} (h : completeThree.Adj a b) :
    completeThree.Adj (rot3 a) (rot3 b) := by
  rw [completeThree_adj_iff] at h ⊢
  fin_cases a <;> fin_cases b <;> simp_all [rot3]

private def rotWalk (a : Fin 3) : completeThree.Walk a (rot3 a) :=
  .cons (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
      completeThree.Adj a (rot3 (rot3 a)))
    (.cons (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
        completeThree.Adj (rot3 (rot3 a)) (rot3 a))
      .nil)

private lemma rotWalk_isReduced (a : Fin 3) : (rotWalk a).IsReduced := by
  rw [rotWalk, LoopGraph.Walk.isReduced_cons_cons_iff]
  exact ⟨(rot3_ne a).symm, LoopGraph.Walk.isReduced_cons_nil _⟩

private lemma rotWalk_length (a : Fin 3) : (rotWalk a).length = 2 := rfl

private lemma rot3_rot3_rot3 (a : Fin 3) : rot3 (rot3 (rot3 a)) = a := by
  fin_cases a <;> decide

private lemma walk_cons_cons_eq {x y₁ y₂ z : Fin 3} (hy : y₁ = y₂)
    (e₁ : completeThree.Adj x y₁) (e₂ : completeThree.Adj y₁ z)
    (e₁' : completeThree.Adj x y₂) (e₂' : completeThree.Adj y₂ z) :
    (LoopGraph.Walk.cons e₁ (.cons e₂ .nil) : completeThree.Walk x z) =
      .cons e₁' (.cons e₂' .nil) := by
  subst hy; rfl

private lemma rotWalk_natural {a b : Fin 3} (hab : completeThree.Adj a b) :
    (ReducedWalk.mk (rotWalk_isReduced a)).mul
      (ReducedWalk.ofWalk (.cons (rot3_adj hab) .nil)) =
    (ReducedWalk.ofWalk (.cons hab .nil)).mul
      (ReducedWalk.mk (rotWalk_isReduced b)) := by
  rw [← ReducedWalk.ofWalk_walk (ReducedWalk.mk (rotWalk_isReduced a)),
    ← ReducedWalk.ofWalk_walk (ReducedWalk.mk (rotWalk_isReduced b)),
    ← ReducedWalk.ofWalk_append, ← ReducedWalk.ofWalk_append,
    ReducedWalk.ofWalk_eq_ofWalk_iff]
  have hcases : b = rot3 a ∨ b = rot3 (rot3 a) := by
    rw [completeThree_adj_iff] at hab
    fin_cases a <;> fin_cases b <;> simp_all [rot3]
  rcases hcases with rfl | rfl
  · have h3 := rot3_rot3_rot3 a
    have hL : ((rotWalk a).append (.cons (rot3_adj hab) .nil)).Homotopic
        (.cons (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
          completeThree.Adj a (rot3 (rot3 a))) .nil) := by
      dsimp only [rotWalk]
      have heq := LoopGraph.Walk.Homotopic.cancel_backtrack
        (.cons (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
          completeThree.Adj a (rot3 (rot3 a))) .nil)
        (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
          completeThree.Adj (rot3 (rot3 a)) (rot3 a))
        .nil
      simpa only [LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append,
        LoopGraph.Walk.append_nil] using heq
    have hR : ((LoopGraph.Walk.cons hab .nil).append (rotWalk (rot3 a))).Homotopic
        (.cons (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
          completeThree.Adj a (rot3 (rot3 a))) .nil) := by
      dsimp only [rotWalk]
      rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append,
        walk_cons_cons_eq h3 _ _ (completeThree.adj_symm hab)
          (by rw [completeThree_adj_iff]; fin_cases a <;> decide)]
      simpa only [LoopGraph.Walk.nil_append] using
        LoopGraph.Walk.Homotopic.cancel_backtrack .nil hab
          (.cons (by rw [completeThree_adj_iff]; fin_cases a <;> decide :
            completeThree.Adj a (rot3 (rot3 a))) .nil)
    exact hL.trans hR.symm
  · have h4 : rot3 (rot3 (rot3 (rot3 a))) = rot3 a := congrArg rot3 (rot3_rot3_rot3 a)
    have heq : (rotWalk a).append (.cons (rot3_adj hab) .nil) =
        (LoopGraph.Walk.cons hab .nil).append (rotWalk (rot3 (rot3 a))) := by
      dsimp only [rotWalk]
      rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append,
        LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append,
        walk_cons_cons_eq h4.symm _ _ _ _]
    exact heq ▸ LoopGraph.Walk.Homotopic.refl _

private lemma rotWalk_isTopologicallyValid {U : Type*} {G : SimpleGraph U}
    (α : toLoopHom G completeThree) (q : U) :
    let β : toLoopHom G completeThree := ⟨fun x ↦ rot3 (α x), fun {_ _} h ↦ rot3_adj (α.map_rel' h)⟩
    IsTopologicallyValid G completeThree α β q (ReducedWalk.mk (rotWalk_isReduced (α q))) := by
  intro β
  have hwalk : ∀ {x y : U} (p : G.Walk x y),
      (ReducedWalk.mk (rotWalk_isReduced (α x))).mul (ReducedWalk.ofWalk (mapWalk β p)) =
      (ReducedWalk.ofWalk (mapWalk α p)).mul (ReducedWalk.mk (rotWalk_isReduced (α y))) := by
    intro x y p
    induction p with
    | nil =>
      have hnil : ∀ z : Fin 3, ReducedWalk.ofWalk (.nil : completeThree.Walk z z) =
          ReducedWalk.id completeThree z := fun _ ↦
        ReducedWalk.ext (by rw [ReducedWalk.walk_ofWalk, LoopGraph.Walk.reduce_nil]; rfl)
      rw [mapWalk_nil, mapWalk_nil, hnil, hnil, ReducedWalk.mul_id, ReducedWalk.id_mul]
    | @cons x z y hxz p' ih =>
      have he : (ReducedWalk.mk (rotWalk_isReduced (α x))).mul
          (ReducedWalk.ofWalk (mapWalk β (.cons hxz .nil))) =
          (ReducedWalk.ofWalk (mapWalk α (.cons hxz .nil))).mul
          (ReducedWalk.mk (rotWalk_isReduced (α z))) := by
        simpa [mapWalk_cons, mapWalk_nil, β] using rotWalk_natural (mapSimpleAdj α hxz)
      rw [show SimpleGraph.Walk.cons hxz p' = (SimpleGraph.Walk.cons hxz .nil).append p' from rfl,
        mapWalk_append, mapWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append,
        ← ReducedWalk.mul_assoc, he, ReducedWalk.mul_assoc, ih, ← ReducedWalk.mul_assoc]
  exact isTopologicallyValid_iff.mpr fun C ↦ by
    rw [← hwalk C, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]

/-- In `completeThree`, a reduced walk of length `≥ 1` moves monotonically in `ZMod 3` (step
`+1` or `+2` mod 3), so the color at index `k` is uniquely determined by the first two colors. -/
private lemma reduced_completeThree_step :
    ∀ {a b : Fin 3} (p : completeThree.Walk a b), p.IsReduced →
      ∀ (d : ℕ), (d = 1 ∨ d = 2) →
      (∀ (_ : ¬p.Nil), (p.snd.1) = (a.1 + d) % 3) →
      ∀ (k : ℕ), k ≤ p.length →
        ((p.splitAt k).1).1 = (a.1 + k * d) % 3 := by
  intro a b p hp d hd hfirst k hk
  induction p generalizing k with
  | nil =>
    cases k with
    | zero => simp [Nat.mod_eq_of_lt]
    | succ _ => simp at hk
  | @cons a x b hax q ih =>
    cases k with
    | zero => simp [Nat.mod_eq_of_lt]
    | succ k' =>
      have hx_eq : x.1 = (a.1 + d) % 3 := hfirst (by simp)
      cases q with
      | nil =>
        have hk0 : k' = 0 := by simp at hk; omega
        subst hk0
        simpa [LoopGraph.Walk.splitAt_cons_succ, LoopGraph.Walk.splitAt_zero] using hx_eq
      | @cons _ y _ hxy r =>
        rw [LoopGraph.Walk.isReduced_cons_cons_iff] at hp
        have hay : a ≠ y := hp.1
        have hax' : a ≠ x := (completeThree_adj_iff a x).mp hax
        have hxy' : x ≠ y := (completeThree_adj_iff x y).mp hxy
        have hy_eq : y.1 = (x.1 + d) % 3 := by
          have ha3 := a.2; have hx3 := x.2; have hy3 := y.2
          have h1 : a.1 ≠ x.1 := fun e ↦ hax' (Fin.ext e)
          have h2 : x.1 ≠ y.1 := fun e ↦ hxy' (Fin.ext e)
          have h3 : a.1 ≠ y.1 := fun e ↦ hay (Fin.ext e)
          rcases hd with rfl | rfl <;> omega
        have hstep := ih hp.2 (fun _ ↦ hy_eq) k' (by simp at hk ⊢; omega)
        have hmod : (x.1 + k' * d) % 3 = (a.1 + (k' + 1) * d) % 3 := by
          rw [hx_eq, Nat.add_mul, one_mul, ← Nat.add_assoc]; omega
        simpa [LoopGraph.Walk.splitAt_cons_succ, hmod] using hstep

private lemma splitAt_snd_eq_getVert {U : Type*} {G : SimpleGraph U}
    (α : toLoopHom G completeThree) :
    ∀ {u v : U} (p : G.Walk u v) (k : ℕ),
      ((mapWalk α p).splitAt k).1 = α (p.getVert k)
  | _, _, .nil, 0 => by rw [mapWalk_nil]; rfl
  | _, _, .nil, _ + 1 => by rw [mapWalk_nil]; rfl
  | _, _, .cons _ _, 0 => by rw [mapWalk_cons]; rfl
  | _, _, .cons _ q, k + 1 => by
    simpa [mapWalk_cons, LoopGraph.Walk.splitAt_cons_succ,
      SimpleGraph.Walk.getVert_cons_succ] using splitAt_snd_eq_getVert α q k

private lemma three_dvd_of_isTightClosedWalk_completeThree {U : Type*} {G : SimpleGraph U}
    (α : toLoopHom G completeThree) {u : U} (W : G.Walk u u)
    (hW : IsTightClosedWalk G completeThree α u W) :
    3 ∣ W.length := by
  have hcyc := (isTightClosedWalk_iff.mp hW).2
  have hne : ¬W.Nil := (isTightClosedWalk_iff.mp hW).1
  cases W with
  | nil => exact (hne .nil).elim
  | @cons _ v _ huv q =>
    have hαne : α u ≠ α v := (completeThree_adj_iff _ _).mp (mapSimpleAdj α huv)
    have hd_ex : ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ (α v).1 = ((α u).1 + d) % 3 := by
      have hu3 := (α u).2; have hv3 := (α v).2
      have hne' : (α u).1 ≠ (α v).1 := fun e ↦ hαne (Fin.ext e)
      by_cases h1 : (α v).1 = ((α u).1 + 1) % 3
      · exact ⟨1, .inl rfl, h1⟩
      · exact ⟨2, .inr rfl, by omega⟩
    obtain ⟨d, hd, hdv⟩ := hd_ex
    have hend := reduced_completeThree_step (mapWalk α (.cons huv q)) hcyc.1 d hd
      (fun _ ↦ by simpa [mapWalk_cons] using hdv) (SimpleGraph.Walk.cons huv q).length
      (by rw [length_mapWalk])
    have hget : ((mapWalk α (.cons huv q)).splitAt (SimpleGraph.Walk.cons huv q).length).1 =
        α u := by
      rw [splitAt_snd_eq_getVert α (.cons huv q), SimpleGraph.Walk.getVert_length]
    rw [hget] at hend
    have hu3 := (α u).2
    rcases hd with rfl | rfl <;> omega

private def walkDrop {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) (i : ℕ), G.Walk (W.getVert i) v
  | _, _, .nil, 0 => .nil
  | _, _, .cons h q, 0 => .cons h q
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons _ q, i + 1 => walkDrop q i

private lemma length_walkDrop {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) (i : ℕ), (walkDrop W i).length = W.length - i
  | _, _, .nil, 0 => rfl
  | _, _, .cons _ _, 0 => rfl
  | _, _, .nil, _ + 1 => by simp [walkDrop]
  | _, _, .cons _ q, i + 1 => by
    simpa [walkDrop, SimpleGraph.Walk.length_cons] using length_walkDrop q i

private lemma getVert_walkDrop {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) (i k : ℕ), (walkDrop W i).getVert k = W.getVert (i + k)
  | _, _, .nil, 0, _ => by simp [walkDrop]
  | _, _, .cons _ _, 0, _ => by simp only [walkDrop, Nat.zero_add]; rfl
  | _, _, .nil, _ + 1, _ => by simp [walkDrop]
  | _, _, .cons _ q, i + 1, k => by
    simpa [walkDrop, SimpleGraph.Walk.getVert_cons_succ, Nat.succ_add] using getVert_walkDrop q i k

private def walkTake {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) (k : ℕ), G.Walk u (W.getVert k)
  | _, _, .nil, 0 => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons h q, k + 1 => .cons h (walkTake q k)

private lemma length_walkTake {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) {k : ℕ}, k ≤ W.length → (walkTake W k).length = k
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons _ q, k + 1, hk => by
    simpa [walkTake, SimpleGraph.Walk.length_cons] using
      length_walkTake q (Nat.le_of_succ_le_succ hk)

private lemma getVert_walkTake {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) {m k : ℕ}, k ≤ m → (walkTake W m).getVert k = W.getVert k
  | _, _, .nil, 0, 0, _ => rfl
  | _, _, .cons _ _, 0, 0, _ => rfl
  | _, _, _, 0, _ + 1, hk => by omega
  | _, _, .nil, _ + 1, _, _ => by simp [walkTake]
  | _, _, .cons _ _, _ + 1, 0, _ => rfl
  | _, _, .cons _ q, m + 1, k + 1, hk => by
    simpa [walkTake, SimpleGraph.Walk.getVert_cons_succ] using
      getVert_walkTake q (Nat.le_of_succ_le_succ hk)

/-- Splitting a walk `W : G.Walk u v` at `i ≤ j ≤ W.length` produces a subwalk from
`W.getVert i` to `W.getVert j` of length `j - i` whose `k`-th vertex is `W.getVert (i + k)`. -/
private def subwalk {U : Type*} {G : SimpleGraph U} {u v : U} (W : G.Walk u v) (i j : ℕ)
    (hij : i ≤ j) : G.Walk (W.getVert i) (W.getVert j) :=
  (walkTake (walkDrop W i) (j - i)).copy rfl (by
    rw [getVert_walkDrop, Nat.add_sub_cancel' hij])

private lemma length_subwalk {U : Type*} {G : SimpleGraph U} {u v : U} (W : G.Walk u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length) :
    (subwalk W i j hij).length = j - i := by
  dsimp only [subwalk]
  rw [SimpleGraph.Walk.length_copy, length_walkTake _ (by rw [length_walkDrop]; omega)]

private lemma getVert_subwalk {U : Type*} {G : SimpleGraph U} {u v : U} (W : G.Walk u v)
    {i j k : ℕ} (hij : i ≤ j) (hk : k ≤ j - i) :
    (subwalk W i j hij).getVert k = W.getVert (i + k) := by
  dsimp only [subwalk]
  rw [SimpleGraph.Walk.getVert_copy, getVert_walkTake _ hk, getVert_walkDrop]

private lemma isReduced_of_step_mod3 {U : Type*} {G : SimpleGraph U}
    (α : toLoopHom G completeThree) (d : ℕ) (hd : d = 1 ∨ d = 2) :
    ∀ {u v : U} (p : G.Walk u v),
      (∀ k, k ≤ p.length → (α (p.getVert k)).1 = ((α u).1 + k * d) % 3) →
      (mapWalk α p).IsReduced := by
  intro u v p hmod
  induction p with
  | nil => rw [mapWalk_nil]; exact LoopGraph.Walk.isReduced_nil _
  | @cons a x b hax q ih =>
    cases q with
    | nil => rw [mapWalk_cons, mapWalk_nil]; exact LoopGraph.Walk.isReduced_cons_nil _
    | @cons _ y _ hxy r =>
      rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff]
      have h1 : (α x).1 = ((α a).1 + 1 * d) % 3 := by
        simpa using hmod 1 (by simp)
      have h2 : (α y).1 = ((α a).1 + 2 * d) % 3 := by
        simpa using hmod 2 (by simp)
      have hay : α a ≠ α y := fun e ↦ by
        have := congrArg Fin.val e
        have ha3 := (α a).2
        rcases hd with rfl | rfl <;> omega
      refine ⟨hay, ?_⟩
      rw [← mapWalk_cons]
      refine ih fun k hk ↦ ?_
      have hk' := hmod (k + 1) (by simp at hk ⊢; omega)
      simp only [SimpleGraph.Walk.getVert_cons_succ] at hk'
      rw [hk', h1]
      have ha3 := (α a).2
      rcases hd with rfl | rfl <;> omega

private lemma isTightClosedWalk_subwalk {U : Type*} {G : SimpleGraph U}
    (α : toLoopHom G completeThree) {u : U} (W : G.Walk u u)
    (hW : IsTightClosedWalk G completeThree α u W)
    {i j : ℕ} (hij : i < j) (hj : j ≤ W.length)
    (heq : W.getVert i = W.getVert j) :
    IsTightClosedWalk G completeThree α (W.getVert i)
      ((subwalk W i j (Nat.le_of_lt hij)).copy rfl heq.symm) := by
  have hcyc := (isTightClosedWalk_iff.mp hW).2
  have hne : ¬W.Nil := (isTightClosedWalk_iff.mp hW).1
  cases W with
  | nil => exact (hne .nil).elim
  | @cons _ v _ huv q =>
    have hαne : α u ≠ α v := (completeThree_adj_iff _ _).mp (mapSimpleAdj α huv)
    have hd_ex : ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ (α v).1 = ((α u).1 + d) % 3 := by
      have hu3 := (α u).2; have hv3 := (α v).2
      have hne' : (α u).1 ≠ (α v).1 := fun e ↦ hαne (Fin.ext e)
      by_cases h1 : (α v).1 = ((α u).1 + 1) % 3
      · exact ⟨1, .inl rfl, h1⟩
      · exact ⟨2, .inr rfl, by omega⟩
    obtain ⟨d, hd, hdv⟩ := hd_ex
    have hWmod : ∀ k, k ≤ (SimpleGraph.Walk.cons huv q).length →
        (α ((SimpleGraph.Walk.cons huv q).getVert k)).1 = ((α u).1 + k * d) % 3 := fun k hk ↦ by
      rw [← splitAt_snd_eq_getVert]
      exact reduced_completeThree_step _ hcyc.1 d hd (fun _ ↦ by simpa [mapWalk_cons] using hdv) k
        (by rw [length_mapWalk]; exact hk)
    let W' : G.Walk ((SimpleGraph.Walk.cons huv q).getVert i)
        ((SimpleGraph.Walk.cons huv q).getVert i) :=
      (subwalk (.cons huv q) i j (Nat.le_of_lt hij)).copy rfl heq.symm
    have hW'_len : W'.length = j - i := by
      dsimp only [W']
      rw [SimpleGraph.Walk.length_copy, length_subwalk _ (Nat.le_of_lt hij) hj]
    have hW'_get : ∀ k, k ≤ j - i →
        W'.getVert k = (SimpleGraph.Walk.cons huv q).getVert (i + k) := fun k hk ↦ by
      dsimp only [W']
      rw [SimpleGraph.Walk.getVert_copy, getVert_subwalk _ (Nat.le_of_lt hij) hk]
    have hW'_mod : ∀ k, k ≤ W'.length →
        (α (W'.getVert k)).1 = ((α ((SimpleGraph.Walk.cons huv q).getVert i)).1 + k * d) % 3 := by
      intro k hk
      rw [hW'_get k (by omega), hWmod (i + k) (by omega), hWmod i (by omega)]
      rw [Nat.add_mul]; omega
    have hred : (mapWalk α W').IsReduced := isReduced_of_step_mod3 α d hd W' hW'_mod
    have hne' : ¬W'.Nil := by
      have haux : ∀ {a : U} (p : G.Walk a a), 0 < p.length → ¬p.Nil := fun p hp h ↦ by
        cases h; simp at hp
      exact haux W' (by omega)
    have hlen2 : 2 ≤ (mapWalk α W').length := by
      rw [length_mapWalk, hW'_len]
      have : j - i ≠ 1 := fun h1 ↦ by
        have hstep := hW'_mod 1 (by omega)
        have hget1 : W'.getVert 1 = (SimpleGraph.Walk.cons huv q).getVert i := by
          rw [hW'_get 1 (by omega), show i + 1 = j by omega, ← heq]
        rw [hget1] at hstep
        have hi3 := (α ((SimpleGraph.Walk.cons huv q).getVert i)).2
        rcases hd with rfl | rfl <;> omega
      omega
    have hlast_ne : (mapWalk α W').snd ≠ (mapWalk α W').penultimate := by
      have hsnd : (mapWalk α W').snd = α (W'.getVert 1) := by
        have hs : ∀ {a b : U} (p : G.Walk a b), 1 ≤ p.length →
            (mapWalk α p).snd = α (p.getVert 1) := fun p hp ↦ by
          cases p with
          | nil => simp at hp
          | cons _ _ => simp [mapWalk_cons, SimpleGraph.Walk.getVert_cons_succ]
        exact hs W' (by omega)
      have hpen : (mapWalk α W').penultimate = α (W'.getVert (W'.length - 1)) := by
        have hp : ∀ {a b : U} (p : G.Walk a b), 1 ≤ p.length →
            (mapWalk α p).penultimate = α (p.getVert (p.length - 1)) := by
          intro a b p hp1
          induction p with
          | nil => simp at hp1
          | @cons a x b hax r ihr =>
            cases r with
            | nil => simp [mapWalk_cons, mapWalk_nil]
            | cons hxy r' =>
              have hcat : mapWalk α (.cons hax (.cons hxy r')) =
                  (LoopGraph.Walk.cons (mapSimpleAdj α hax) .nil).append
                    (mapWalk α (.cons hxy r')) := by rw [mapWalk_cons]; rfl
              rw [hcat, LoopGraph.Walk.penultimate_append_of_not_nil _ (by simp [mapWalk_cons]),
                ihr (by simp)]
              simp [SimpleGraph.Walk.getVert_cons_succ]
        exact hp W' (by omega)
      rw [hsnd, hpen]
      have h1 := hW'_mod 1 (by omega)
      have hL := hW'_mod W'.length le_rfl
      have hL1 := hW'_mod (W'.length - 1) (by omega)
      have hgetL : W'.getVert W'.length = (SimpleGraph.Walk.cons huv q).getVert i :=
        SimpleGraph.Walk.getVert_length W'
      rw [hgetL] at hL
      intro hcontra
      have hv := congrArg Fin.val hcontra
      have hi3 := (α ((SimpleGraph.Walk.cons huv q).getVert i)).2
      have hLw : W'.length = (W'.length - 1) + 1 := by omega
      rw [hLw, Nat.add_mul, one_mul] at hL
      rcases hd with rfl | rfl <;> omega
    exact isTightClosedWalk_iff.mpr ⟨hne',
      (LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le _).mpr
        ⟨hred, Or.inr ⟨hlen2, hlast_ne⟩⟩⟩

private lemma walk_edges_getElem {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (W : G.Walk u v) (k : ℕ) (hk : k < W.edges.length),
      W.edges[k] = s(W.getVert k, W.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, k + 1, hk => by
    simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ,
      SimpleGraph.Walk.getVert_cons_succ]
    exact walk_edges_getElem q k (by simp [SimpleGraph.Walk.length_edges] at hk ⊢; omega)

private lemma isCycle_of_support_tail_nodup {U : Type*} {G : SimpleGraph U} {u : U}
    (W : G.Walk u u) (h3 : 3 ≤ W.length) (hnodup : W.support.tail.Nodup) :
    W.IsCycle := by
  have hne : W ≠ .nil := fun h ↦ by subst h; simp at h3
  have htrail : W.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hiL : i < W.length := by simpa [SimpleGraph.Walk.length_edges] using hi
    have hjL : j < W.length := by simpa [SimpleGraph.Walk.length_edges] using hj
    have hgetTail : ∀ (k : ℕ) (hk : k < W.length),
        W.support.tail[k]'(by simp [SimpleGraph.Walk.length_support]; omega) =
          W.getVert (k + 1) := by
      intro k hk
      cases W with
      | nil => simp at hk
      | cons _ q =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.getVert_cons_succ]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem q (by simp at hk; omega)).symm
    have hinj : ∀ a b, a < W.length → b < W.length →
        W.getVert (a + 1) = W.getVert (b + 1) → a = b := fun a b ha hb hab ↦ by
      have hlen_t : W.support.tail.length = W.length := by
        simp [SimpleGraph.Walk.length_support]
      have hfa : a < W.support.tail.length := by omega
      have hfb : b < W.support.tail.length := by omega
      have hfin : (⟨a, hfa⟩ : Fin W.support.tail.length) = ⟨b, hfb⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup
          (by dsimp only; rw [hgetTail a ha, hgetTail b hb]; exact hab)
      exact congrArg Fin.val hfin
    have h0 : W.getVert 0 = W.getVert W.length := by simp
    have hsame : s(W.getVert i, W.getVert (i + 1)) = s(W.getVert j, W.getVert (j + 1)) := by
      simpa [walk_edges_getElem] using heq
    rw [Sym2.eq_iff] at hsame
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hinj i j hiL hjL h2)
    · exfalso
      by_cases hi0 : i = 0
      · subst hi0
        rw [h0] at h1
        have hj1 : j = W.length - 1 := by
          have := hinj (W.length - 1) j (by omega) hjL
            (by simpa [show W.length - 1 + 1 = W.length by omega] using h1)
          omega
        subst hj1
        have h1eq := hinj 0 (W.length - 2) (by omega) (by omega)
          (by simpa [show W.length - 2 + 1 = W.length - 1 by omega] using h2)
        omega
      · by_cases hj0 : j = 0
        · subst hj0
          rw [h0] at h2
          have hi1 : i = W.length - 1 := by
            have := hinj (W.length - 1) i (by omega) hiL
              (by simpa [show W.length - 1 + 1 = W.length by omega] using h2.symm)
            omega
          subst hi1
          have h1eq := hinj 0 (W.length - 2) (by omega) (by omega)
            (by simpa [show W.length - 2 + 1 = W.length - 1 by omega] using h1.symm)
          omega
        · have hia : i - 1 = j := hinj (i - 1) j (by omega) hjL
            (by simpa [show i - 1 + 1 = i by omega] using h1)
          have hja : i = j - 1 := hinj i (j - 1) hiL (by omega)
            (by simpa [show j - 1 + 1 = j by omega] using h2)
          omega
  exact ⟨⟨htrail, hne⟩, hnodup⟩

private lemma no_tightClosedWalk_of_no_cycle_dvd_three {U : Type*} {G : SimpleGraph U}
    (hno3 : ∀ (u : U) (p : G.Walk u u), p.IsCycle → ¬(3 ∣ p.length))
    (α : toLoopHom G completeThree) :
    ¬∃ (u : U) (W : G.Walk u u), IsTightClosedWalk G completeThree α u W := by
  classical
  rintro ⟨u₀, W₀, hW₀⟩
  have hex : ∃ L : ℕ, ∃ (u : U) (W : G.Walk u u),
      IsTightClosedWalk G completeThree α u W ∧ W.length = L := ⟨W₀.length, u₀, W₀, hW₀, rfl⟩
  obtain ⟨u, W, hW, hW_len⟩ := Nat.find_spec hex
  have hmin : ∀ (x : U) (p : G.Walk x x), IsTightClosedWalk G completeThree α x p →
      W.length ≤ p.length := fun x p hp ↦ hW_len ▸ Nat.find_min' hex ⟨x, p, hp, rfl⟩
  have h3dvd : 3 ∣ W.length := three_dvd_of_isTightClosedWalk_completeThree α W hW
  have hpos : 0 < W.length := by
    cases W with
    | nil => exact ((isTightClosedWalk_iff.mp hW).1 .nil).elim
    | cons _ _ => simp
  have hge3 : 3 ≤ W.length := by
    obtain ⟨k, hk⟩ := h3dvd
    rcases k with _ | k <;> omega
  have hnodup : W.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    have hlen_tail : W.support.tail.length = W.length := by
      simp [SimpleGraph.Walk.length_support]
    have haL : a < W.length := by omega
    have hbL : b < W.length := by omega
    have hgetTail : ∀ (k : ℕ) (hk : k < W.support.tail.length),
        W.support.tail[k] = W.getVert (k + 1) := by
      intro k hk
      cases W with
      | nil => simp at hk
      | cons _ q =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.getVert_cons_succ]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem q
          (by simp [SimpleGraph.Walk.length_support] at hk; omega)).symm
    rw [hgetTail a ha, hgetTail b hb] at hab
    apply Fin.ext; dsimp only
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm hbL haL (Ne.symm hne) (by omega)
    have hsub := isTightClosedWalk_subwalk α W hW (Nat.succ_lt_succ hlt)
      (by omega : b + 1 ≤ W.length) hab
    have hle := hmin _ _ hsub
    rw [SimpleGraph.Walk.length_copy, length_subwalk _ (Nat.le_of_lt (Nat.succ_lt_succ hlt))
      (by omega)] at hle
    omega
  exact hno3 u W (isCycle_of_support_tail_nodup W hge3 hnodup) h3dvd

private lemma isCycle_map_injective {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (f : G₁ →g G₂) (hf : Function.Injective f) {u : U₁} {p : G₁.Walk u u}
    (hp : p.IsCycle) : (p.map f).IsCycle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
    exact hp.edges_nodup.map (Sym2.map.injective hf)
  · cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ _ => simp
  · cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ q =>
      have hsup : q.support.Nodup := by
        have := hp.support_nodup
        simpa [SimpleGraph.Walk.support_cons] using this
      simpa [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_map] using hsup.map hf

private lemma exists_separating_of_reconf_walk {U : Type*} {G : SimpleGraph U} {u v : U}
    (huv : u ≠ v) (c : Fin 3) {β : toLoopHom G completeThree} (hβ : β u ≠ c) :
    ∀ {σ : toLoopHom G completeThree},
      (homRecoloringGraph G completeThree).Walk σ β →
      σ u = c → σ v = c →
      ∃ τ : toLoopHom G completeThree, τ u ≠ τ v
  | _, .nil, hσu, _ => (hβ hσu).elim
  | σ, .cons hstep S', hσu, hσv => by
    rename_i τ
    by_cases hsep : τ u ≠ τ v
    · exact ⟨τ, hsep⟩
    · push Not at hsep
      obtain ⟨_, hother⟩ := stepVertex_spec hstep
      have hτu : τ u = c := by
        by_cases hsu : u = stepVertex hstep
        · have hsv : v ≠ stepVertex hstep := fun e ↦ huv (hsu.trans e.symm)
          rw [hsep, ← hother v hsv, hσv]
        · rw [← hother u hsu, hσu]
      exact exists_separating_of_reconf_walk huv c hβ S' hτu (hsep.symm.trans hτu)

private lemma exists_hom_completeThree_fintype {V : Type*} [Finite V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [Fintype G.edgeSet],
      G.edgeFinset.card = m →
      (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬(3 ∣ p.length)) →
      Nonempty (toLoopHom G completeThree) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
    intro G _ hm hno3
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨⟨fun _ ↦ 0, fun {x y} hxy ↦ ?_⟩⟩
      have hmem : s(x, y) ∈ G.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((toLoopGraph_adj G x y).mp hxy)
      simp [hempty] at hmem
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases e with ⟨u, v⟩
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv_ne : u ≠ v := G.ne_of_adj huv
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have : Fintype G'.edgeSet :=
        Set.Finite.fintype (Set.toFinite G.edgeSet |>.subset (SimpleGraph.edgeSet_mono hle))
      have hcard_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · exact SimpleGraph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp hx))
        · have hmem' : s(u, v) ∈ G'.edgeFinset := hsub he
          have hadj' : G'.Adj u v := SimpleGraph.mem_edgeFinset.mp hmem'
          exact (SimpleGraph.deleteEdges_adj.mp hadj').2 (Set.mem_singleton _)
      have hno3' : ∀ (x : V) (p : G'.Walk x x), p.IsCycle → ¬(3 ∣ p.length) := fun x p hp ↦ by
        have hmap := isCycle_map_injective (SimpleGraph.Hom.ofLE hle) Function.injective_id hp
        simpa [SimpleGraph.Walk.length_map] using hno3 x (p.map (SimpleGraph.Hom.ofLE hle)) hmap
      obtain ⟨α⟩ := ih G'.edgeFinset.card hcard_lt G' rfl hno3'
      by_cases hcol : α u ≠ α v
      · refine ⟨⟨α.toFun, fun {x y} hxy ↦ ?_⟩⟩
        have hxy' : G.Adj x y := (toLoopGraph_adj G x y).mp hxy
        by_cases hpair : s(x, y) = s(u, v)
        · rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (completeThree_adj_iff _ _).mpr hcol
          · exact (completeThree_adj_iff _ _).mpr hcol.symm
        · exact mapSimpleAdj α (SimpleGraph.deleteEdges_adj.mpr ⟨hxy', hpair⟩)
      · push Not at hcol
        by_cases hreach : G'.Reachable u v
        · let C : SimpleGraph {x : V // G'.Reachable u x} := G'.induce {x : V | G'.Reachable u x}
          have hC_conn : C.Connected := by
            have : Nonempty {x : V // G'.Reachable u x} := ⟨⟨u, .refl u⟩⟩
            refine ⟨fun a b ↦ ?_⟩
            have hgo : ∀ {x y : V} (p : G'.Walk x y) (hx : G'.Reachable u x)
                (hy : G'.Reachable u y), C.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
              intro x y p
              induction p with
              | nil => intro hx hy; exact .refl _
              | @cons x z y hxz q ihq =>
                intro hx hy
                have hz : G'.Reachable u z := hx.trans hxz.reachable
                exact (show C.Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz).reachable.trans (ihq hz hy)
            obtain ⟨pa⟩ := a.2; obtain ⟨pb⟩ := b.2
            exact (hgo pa (.refl u) a.2).symm.trans (hgo pb (.refl u) b.2)
          have hC_edge : ∃ a b : {x : V // G'.Reachable u x}, C.Adj a b := by
            obtain ⟨p⟩ := hreach
            cases p with
            | nil => exact (huv_ne rfl).elim
            | @cons _ w _ huw _ =>
              exact ⟨⟨u, .refl u⟩, ⟨w, huw.reachable⟩, huw⟩
          let αC : toLoopHom C completeThree :=
            ⟨fun x ↦ α x.1, fun {x y} hxy ↦ mapSimpleAdj α ((toLoopGraph_adj C x y).mp hxy)⟩
          let βC : toLoopHom C completeThree :=
            ⟨fun x ↦ rot3 (α x.1), fun {x y} hxy ↦
              rot3_adj (mapSimpleAdj α ((toLoopGraph_adj C x y).mp hxy))⟩
          have hno3C : ∀ (x : {x : V // G'.Reachable u x}) (p : C.Walk x x),
              p.IsCycle → ¬(3 ∣ p.length) := fun x p hp ↦ by
            let emb : C →g G' := ⟨Subtype.val, fun h ↦ h⟩
            have hmap := isCycle_map_injective emb Subtype.val_injective hp
            simpa [SimpleGraph.Walk.length_map] using hno3' x.1 (p.map emb) hmap
          have hnotight : ¬∃ (x : {x : V // G'.Reachable u x}) (W : C.Walk x x),
              IsTightClosedWalk C completeThree αC x W :=
            no_tightClosedWalk_of_no_cycle_dvd_three hno3C αC
          let Q : ReducedWalk completeThree (αC ⟨u, .refl u⟩) (βC ⟨u, .refl u⟩) :=
            ReducedWalk.mk (rotWalk_isReduced (α u))
          have hQ_real : IsRealizable completeThree_witness.2.2 hC_conn hC_edge αC βC
              ⟨u, .refl u⟩ Q :=
            (isRealizable_iff_of_no_tightClosedWalk completeThree_witness.2.2 hC_conn hC_edge
              αC βC ⟨u, .refl u⟩ Q hnotight).mpr
              ⟨rotWalk_isTopologicallyValid αC ⟨u, .refl u⟩, ⟨1, rotWalk_length (α u)⟩⟩
          obtain ⟨S⟩ := (isRealizable_iff.mp hQ_real)
          obtain ⟨τ, hτ_sep⟩ := exists_separating_of_reconf_walk
            (u := ⟨u, .refl u⟩) (v := ⟨v, hreach⟩)
            (fun e ↦ huv_ne (congrArg Subtype.val e)) (α u) (rot3_ne (α u)) S rfl hcol.symm
          refine ⟨⟨fun x ↦ if hx : G'.Reachable u x then τ ⟨x, hx⟩ else α x, fun {x y} hxy ↦ ?_⟩⟩
          have hxy' : G.Adj x y := (toLoopGraph_adj G x y).mp hxy
          by_cases hpair : s(x, y) = s(u, v)
          · rw [Sym2.eq_iff] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [SimpleGraph.Reachable.refl, hreach, ↓reduceDIte]
              exact (completeThree_adj_iff _ _).mpr hτ_sep
            · simp only [SimpleGraph.Reachable.refl, hreach, ↓reduceDIte]
              exact (completeThree_adj_iff _ _).mpr hτ_sep.symm
          · have hxyG' : G'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy', hpair⟩
            by_cases hx : G'.Reachable u x
            · have hy : G'.Reachable u y := hx.trans hxyG'.reachable
              simp only [hx, hy, ↓reduceDIte]
              exact mapSimpleAdj τ hxyG'
            · have hy : ¬G'.Reachable u y := fun hy' ↦ hx (hy'.trans hxyG'.symm.reachable)
              simp only [hx, hy, ↓reduceDIte]
              exact mapSimpleAdj α hxyG'
        · refine ⟨⟨fun x ↦ if G'.Reachable u x then rot3 (α x) else α x, fun {x y} hxy ↦ ?_⟩⟩
          have hxy' : G.Adj x y := (toLoopGraph_adj G x y).mp hxy
          by_cases hpair : s(x, y) = s(u, v)
          · rw [Sym2.eq_iff] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [SimpleGraph.Reachable.refl, hreach, ↓reduceIte]
              rw [completeThree_adj_iff, ← hcol]
              exact rot3_ne _
            · simp only [SimpleGraph.Reachable.refl, hreach, ↓reduceIte]
              rw [completeThree_adj_iff, ← hcol]
              exact (rot3_ne _).symm
          · have hxyG' : G'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy', hpair⟩
            by_cases hx : G'.Reachable u x
            · have hy : G'.Reachable u y := hx.trans hxyG'.reachable
              simp only [hx, hy, ↓reduceIte]
              exact rot3_adj (mapSimpleAdj α hxyG')
            · have hy : ¬G'.Reachable u y := fun hy' ↦ hx (hy'.trans hxyG'.symm.reachable)
              simp only [hx, hy, ↓reduceIte]
              exact mapSimpleAdj α hxyG'

/-- **Theorem 9.1 (`lem:3col`, homomorphism form)**: every finite simple graph `G` with no cycle
of length divisible by `3` admits a homomorphism `toLoopHom G completeThree`. -/
theorem exists_hom_completeThree_of_no_cycle_dvd_three {V : Type*} [Finite V] (G : SimpleGraph V)
    (hno3 : ∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬(3 ∣ p.length)) :
    Nonempty (toLoopHom G completeThree) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact exists_hom_completeThree_fintype G.edgeFinset.card G rfl hno3

/-- **Theorem 9.1 (`lem:3col`)**: every finite simple graph `G` with no cycle of length divisible
by `3` is `3`-colorable (`G.Colorable 3`). -/
theorem colorable_three_of_no_cycle_dvd_three {V : Type*} [Finite V] (G : SimpleGraph V)
    (hno3 : ∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬(3 ∣ p.length)) :
    G.Colorable 3 := by
  obtain ⟨α⟩ := exists_hom_completeThree_of_no_cycle_dvd_three G hno3
  exact ⟨SimpleGraph.Coloring.mk α.toFun fun {u v} huv ↦
    (completeThree_adj_iff _ _).mp (mapSimpleAdj α huv)⟩

end Papers.arxiv_1408_2812
end
