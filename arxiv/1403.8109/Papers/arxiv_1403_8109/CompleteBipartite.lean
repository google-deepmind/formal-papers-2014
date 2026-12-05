module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, "A Study on
   Sprout Graphs", arXiv:1403.8109v1, https://arxiv.org/abs/1403.8109. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_8109.StarsAndEdgeJoint

/-!
# Sprout Weights of Complete Bipartite Graphs

This module formalizes Section 4.5 (complete bipartite graphs `K_{n,m}`) from Johan Kok and
Naduvath Sudev, *A Study on Sprout Graphs* (`arXiv:1403.8109v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `Papers.arxiv_1403_8109`:
- `minMaturityWeight_completeBipartiteGraph`: repaired closed form for `minMaturityWeight` of
  `completeBipartiteGraph (Fin n) (Fin m)` for all `n, m : ℕ` (with `a = min n m`, `b = max n m`:
  `(3 * a * b ^ 2 + 6 * a ^ 2 * b - a ^ 3 + 4 * a) / 12` if `Even (a + b)`, else `+ a`).
- `maxMaturityWeight_completeBipartiteGraph`: repaired closed form `n * m * (n + m) / 2` for
  `maxMaturityWeight (completeBipartiteGraph (Fin n) (Fin m))`.

## Source correspondence

`main.tex` (Section 4.5, lines 472–546):
- Proposition 4.11 (`minMaturityWeight_completeBipartiteGraph`,
  `maxMaturityWeight_completeBipartiteGraph`).

## Formalization Notes

- Section 4.5 (`arXiv:1403.8109v1`, lines 475–487): the stated `K_{n,m}` formulas fail on small
  cases such as `K_{2,2}` and `K_{2,3}` (formalized in `ErrataCounterexamples.lean`). The repaired
  formulas above hold for all `n, m : ℕ`.
-/

public section

open Finset Function

namespace Papers.arxiv_1403_8109

section CompleteBipartite

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private def ad (x y : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (y : ℤ))

private def bipCutVal (a b r x : ℕ) : ℕ := x * (b - (r - x)) + (r - x) * (a - x)

private lemma bipCutVal_cast {a b r x : ℕ} (hxa : x ≤ a) (hxr : x ≤ r) (hrx : r - x ≤ b) :
    (bipCutVal a b r x : ℤ) =
      2 * (x : ℤ) ^ 2 + ((b : ℤ) - (a : ℤ) - 2 * (r : ℤ)) * (x : ℤ) + (a : ℤ) * (r : ℤ) := by
  unfold bipCutVal; zify [hxa, hxr, hrx]; ring

private lemma sum_fin_sub_one_eq_Ico {m n : ℕ} (h : m = n) (F : ℕ → ℕ) :
    ∑ k : Fin (m - 1), F (k.val + 1) = ∑ r ∈ Finset.Ico 1 n, F r := by
  subst h; exact Finset.sum_bij (fun k _ ↦ k.val + 1)
    (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := k.isLt; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun r hr ↦ let ⟨_, _⟩ := Finset.mem_Ico.mp hr
      ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩) (fun _ _ ↦ rfl)

private lemma cutEdgeCount_completeBipartiteGraph {a b : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj]
    (f : (Fin a ⊕ Fin b) ≃ Fin (Fintype.card (Fin a ⊕ Fin b))) (k : ℕ) (hk : k < a + b) :
    (completeBipartiteGraph (Fin a) (Fin b)).cutEdgeCount
        (Finset.univ.filter fun v ↦ (f v : ℕ) ≤ k)
        (Finset.univ.filter fun v ↦ k < (f v : ℕ)) =
      bipCutVal a b (k + 1)
        (Finset.univ.filter fun i : Fin a ↦ (f (Sum.inl i) : ℕ) ≤ k).card := by
  let L := Finset.univ.filter fun v : Fin a ⊕ Fin b ↦ (f v : ℕ) ≤ k
  let R := Finset.univ.filter fun v : Fin a ⊕ Fin b ↦ k < (f v : ℕ)
  let LL := Finset.univ.filter fun i : Fin a ↦ (f (.inl i) : ℕ) ≤ k
  let LR := Finset.univ.filter fun j : Fin b ↦ (f (.inr j) : ℕ) ≤ k
  have hL_split : L = LL.map Function.Embedding.inl ∪ LR.map Function.Embedding.inr := by
    ext (i | j) <;> simp [L, LL, LR]
  have hdisj : Disjoint (LL.map Function.Embedding.inl) (LR.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]; simp
  have hL_card : L.card = k + 1 :=
    card_filter_le_eq f (k := k) (by simp only [Fintype.card_sum, Fintype.card_fin]; exact hk)
  have hsum : L.card = LL.card + LR.card := by
    rw [hL_split, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hLR : LR.card = k + 1 - LL.card := by omega
  have hdegL : ∀ i : Fin a,
      (completeBipartiteGraph (Fin a) (Fin b)).degreeIn R (.inl i) = b - (k + 1 - LL.card) :=
    fun i ↦ by rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def,
      show R.filter ((completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl i)) =
        LRᶜ.map Function.Embedding.inr from by ext (i' | j) <;> simp [R, LR],
      Finset.card_map, Finset.card_compl, Fintype.card_fin, hLR]
  have hdegR : ∀ j : Fin b,
      (completeBipartiteGraph (Fin a) (Fin b)).degreeIn R (.inr j) = a - LL.card := fun j ↦ by
    rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def,
      show R.filter ((completeBipartiteGraph (Fin a) (Fin b)).Adj (.inr j)) =
        LLᶜ.map Function.Embedding.inl from by ext (i | j') <;> simp [R, LL],
      Finset.card_map, Finset.card_compl, Fintype.card_fin]
  rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left]
  change ∑ v ∈ L, (completeBipartiteGraph (Fin a) (Fin b)).degreeIn R v =
    bipCutVal a b (k + 1) LL.card
  rw [hL_split, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  change ∑ x ∈ LL, (completeBipartiteGraph (Fin a) (Fin b)).degreeIn R (.inl x) +
      ∑ x ∈ LR, (completeBipartiteGraph (Fin a) (Fin b)).degreeIn R (.inr x) = _
  rw [Finset.sum_congr rfl (fun i _ ↦ hdegL i), Finset.sum_congr rfl (fun j _ ↦ hdegR j),
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hLR]; rfl

private lemma bipCutVal_opt_le {a b r x : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hr1 : 1 ≤ r)
    (hr2 : r < a + b) (hxa : x ≤ a) (hxr : x ≤ r) (hrx : r - x ≤ b) :
    bipCutVal a b r (min a ((r + 1 - (b - a + 1) / 2) / 2)) ≤ bipCutVal a b r x := by
  let l := (b - a + 1) / 2; let y := min a ((r + 1 - l) / 2)
  have hy_a : y ≤ a := min_le_left _ _; have hy_r : y ≤ r := (min_le_right _ _).trans (by omega)
  suffices h : 0 ≤ (bipCutVal a b r x : ℤ) - (bipCutVal a b r y : ℤ) from
    Int.ofNat_le.mp (by linarith)
  rw [bipCutVal_cast hxa hxr hrx, bipCutVal_cast hy_a hy_r (by omega), show
    (2 * (x : ℤ) ^ 2 + ((b : ℤ) - (a : ℤ) - 2 * (r : ℤ)) * (x : ℤ) + (a : ℤ) * (r : ℤ)) -
      (2 * (y : ℤ) ^ 2 + ((b : ℤ) - (a : ℤ) - 2 * (r : ℤ)) * (y : ℤ) + (a : ℤ) * (r : ℤ)) =
      ((x : ℤ) - (y : ℤ)) * (2 * ((x : ℤ) + (y : ℤ)) + ((b : ℤ) - (a : ℤ)) - 2 * (r : ℤ))
    by ring]
  by_cases h1 : r ≤ l
  · rw [show y = 0 by dsimp [y]; omega]; simp only [Nat.cast_zero, sub_zero, add_zero]
    rcases Nat.eq_zero_or_pos x with rfl | _ <;>
      [simp; nlinarith [show 1 ≤ 2 * (x : ℤ) + ((b : ℤ) - (a : ℤ)) - 2 * (r : ℤ) by omega]]
  · by_cases h2 : r < l + 2 * a
    · have hy_eq : y = (r + 1 - l) / 2 := by dsimp [y]; omega
      rcases lt_trichotomy x y with _ | rfl | _ <;>
        [nlinarith [show 2 * ((x : ℤ) + (y : ℤ)) + ((b : ℤ) - (a : ℤ)) - 2 * (r : ℤ) ≤ 0 by omega];
          simp;
          nlinarith [show 0 ≤ 2 * ((x : ℤ) + (y : ℤ)) + ((b : ℤ) - (a : ℤ)) - 2 * (r : ℤ) by omega]]
    · rw [show y = a by dsimp [y]; omega]
      nlinarith [show 2 * ((x : ℤ) + (a : ℤ)) + ((b : ℤ) - (a : ℤ)) - 2 * (r : ℤ) ≤ 0 by omega]

private lemma sum_range_two_mul_add_one (m : ℕ) : ∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private def bipMinVal (a d : ℕ) : Fin a ⊕ Fin (a + d) → ℕ
  | .inl i => (d + 1) / 2 + 2 * i.val
  | .inr j => if j.val < (d + 1) / 2 then j.val
    else if j.val < (d + 1) / 2 + a then (d + 1) / 2 + 2 * (j.val - (d + 1) / 2) + 1 else j.val + a

private def bipMinF (a d j : ℕ) : ℕ :=
  if j < (d + 1) / 2 then j
  else if j < (d + 1) / 2 + a then (d + 1) / 2 + 2 * (j - (d + 1) / 2) + 1 else j + a

private lemma maturityWeight_completeBipartite_opt (a d : ℕ) :
    12 * ∑ i : Fin a, ∑ j : Fin (a + d), ad (bipMinVal a d (.inl i)) (bipMinVal a d (.inr j)) =
      8 * a ^ 3 + 12 * a ^ 2 * d + (3 * d ^ 2 + if Even d then 4 else 1) * a := by
  let l := (d + 1) / 2; let l' := d - l; have hl_d : l + l' = d := by dsimp [l', l]; omega
  let W : ℕ → ℕ := fun a ↦ ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range (a + d),
    ad (l + 2 * i) (bipMinF a d j)
  rw [show (∑ i : Fin a, ∑ j : Fin (a + d), ad (bipMinVal a d (.inl i)) (bipMinVal a d (.inr j)))
      = W a from (Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin (a + d),
        ad (l + 2 * i) (bipMinF a d j.val)) a).trans (Finset.sum_congr rfl fun i _ ↦
        Fin.sum_univ_eq_sum_range (fun j ↦ ad (l + 2 * i) (bipMinF a d j)) (a + d))]
  suffices hmain : ∀ a, 12 * W a =
      8 * a ^ 3 + 12 * a ^ 2 * d + (3 * d ^ 2 + if Even d then 4 else 1) * a from hmain a
  intro a; induction a with | zero => simp [W] | succ a ih =>
    have hsplit : ∀ k i, ∑ j ∈ Finset.range (k + d), ad (l + 2 * i) (bipMinF k d j) =
        (∑ j ∈ Finset.range l, ad (l + 2 * i) (bipMinF k d j)) +
        (∑ j ∈ Finset.range k, ad (l + 2 * i) (bipMinF k d (l + j))) +
        ∑ q ∈ Finset.range l', ad (l + 2 * i) (bipMinF k d (l + k + q)) := fun k i ↦ by
      rw [show k + d = l + k + l' by omega, Finset.sum_range_add, Finset.sum_range_add]
    have hrow_old : ∀ i ∈ Finset.range a,
        ∑ j ∈ Finset.range (a + 1 + d), ad (l + 2 * i) (bipMinF (a + 1) d j) =
          (∑ j ∈ Finset.range (a + d), ad (l + 2 * i) (bipMinF a d j)) +
          (2 * (a - i) + 1) + 2 * l' := fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [hsplit (a + 1) i, hsplit a i]
      rw [show ∑ j ∈ Finset.range l, ad (l + 2 * i) (bipMinF (a + 1) d j) =
            ∑ j ∈ Finset.range l, ad (l + 2 * i) (bipMinF a d j) from
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj; dsimp [bipMinF]; split_ifs <;> omega,
        Finset.sum_range_succ,
        show ∑ j ∈ Finset.range a, ad (l + 2 * i) (bipMinF (a + 1) d (l + j)) =
            ∑ j ∈ Finset.range a, ad (l + 2 * i) (bipMinF a d (l + j)) from
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj; dsimp [bipMinF]; split_ifs <;> omega,
        show ad (l + 2 * i) (bipMinF (a + 1) d (l + a)) = 2 * (a - i) + 1 by
          rw [show bipMinF (a + 1) d (l + a) = l + 2 * a + 1 by
            dsimp [bipMinF]; split_ifs <;> omega]
          dsimp [ad]; rcases Int.natAbs_eq (((l + 2 * i : ℕ) : ℤ) - ((l + 2 * a + 1 : ℕ) : ℤ))
            with h | h <;> omega,
        show ∑ q ∈ Finset.range l', ad (l + 2 * i) (bipMinF (a + 1) d (l + (a + 1) + q)) =
            (∑ q ∈ Finset.range l', ad (l + 2 * i) (bipMinF a d (l + a + q))) + 2 * l' from by
          rw [show 2 * l' = ∑ _q ∈ Finset.range l', 2 by simp [Nat.mul_comm],
            ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [show bipMinF (a + 1) d (l + (a + 1) + q) = l + a + q + 2 + a by
              dsimp [bipMinF]; split_ifs <;> omega,
            show bipMinF a d (l + a + q) = l + a + q + a by dsimp [bipMinF]; split_ifs <;> omega]
          dsimp [ad]; rcases Int.natAbs_eq (((l + 2 * i : ℕ) : ℤ) - ((l + a + q + 2 + a : ℕ) : ℤ))
            with h1' | h1' <;> rcases Int.natAbs_eq
              (((l + 2 * i : ℕ) : ℤ) - ((l + a + q + a : ℕ) : ℤ)) with h2' | h2' <;> omega]
      omega
    have hcol : ∑ i ∈ Finset.range a, (2 * (a - i) + 1) = a ^ 2 + 2 * a := by
      rw [← Finset.sum_range_reflect (fun i ↦ 2 * (a - i) + 1) a,
        Finset.sum_congr rfl fun i hi ↦ show 2 * (a - (a - 1 - i)) + 1 = (2 * i + 1) + 2 from by
          rw [Finset.mem_range] at hi; omega,
        Finset.sum_add_distrib, sum_range_two_mul_add_one, Finset.sum_const, Finset.card_range,
        smul_eq_mul, Nat.mul_comm]
    have hrow_new : 2 * ∑ j ∈ Finset.range (a + 1 + d), ad (l + 2 * a) (bipMinF (a + 1) d j) =
        l * (4 * a + l + 1) + 2 * a ^ 2 + 2 + l' * (l' + 3) := by
      rw [hsplit (a + 1) a]
      have h1 : 2 * ∑ j ∈ Finset.range l, ad (l + 2 * a) (bipMinF (a + 1) d j) =
          l * (4 * a + l + 1) := by
        rw [Finset.sum_congr rfl fun j hj ↦ show ad (l + 2 * a) (bipMinF (a + 1) d j) =
              2 * a + (l - 1 - j + 1) from by
            rw [Finset.mem_range] at hj
            rw [show bipMinF (a + 1) d j = j by dsimp [bipMinF]; split_ifs <;> [rfl; omega]]
            dsimp [ad]; rcases Int.natAbs_eq (((l + 2 * a : ℕ) : ℤ) - (j : ℤ)) with h | h <;> omega,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.sum_range_reflect (fun x ↦ x + 1) l, Nat.mul_add, two_mul_sum_range_succ]; ring
      have h2 : ∑ j ∈ Finset.range (a + 1), ad (l + 2 * a) (bipMinF (a + 1) d (l + j)) =
          a ^ 2 + 1 := by
        rw [Finset.sum_range_succ,
          show ∑ j ∈ Finset.range a, ad (l + 2 * a) (bipMinF (a + 1) d (l + j)) = a ^ 2 by
            rw [← sum_range_two_mul_add_one a, ← Finset.sum_range_reflect (fun x ↦ 2 * x + 1) a]
            refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
            rw [show bipMinF (a + 1) d (l + j) = l + 2 * j + 1 by
              dsimp [bipMinF]; split_ifs <;> omega]; dsimp [ad]
            rcases Int.natAbs_eq (((l + 2 * a : ℕ) : ℤ) - ((l + 2 * j + 1 : ℕ) : ℤ)) with
              h | h <;> omega,
          show bipMinF (a + 1) d (l + a) = l + 2 * a + 1 by dsimp [bipMinF]; split_ifs <;> omega,
          show ad (l + 2 * a) (l + 2 * a + 1) = 1 from by
            dsimp [ad]; rw [show (l : ℤ) + 2 * (a : ℤ) - ((l : ℤ) + 2 * (a : ℤ) + 1) = -1 by ring]
            simp]
      have h3 : 2 * ∑ q ∈ Finset.range l', ad (l + 2 * a) (bipMinF (a + 1) d (l + (a + 1) + q)) =
          l' * (l' + 3) := by
        rw [Finset.sum_congr rfl fun q _ ↦
            show ad (l + 2 * a) (bipMinF (a + 1) d (l + (a + 1) + q)) = q + 1 + 1 from by
          rw [show bipMinF (a + 1) d (l + (a + 1) + q) = l + 2 * a + 2 + q by
            dsimp [bipMinF]; split_ifs <;> omega]; dsimp [ad]
          rcases Int.natAbs_eq (((l + 2 * a : ℕ) : ℤ) - ((l + 2 * a + 2 + q : ℕ) : ℤ)) with
            h | h <;> omega,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_add,
          two_mul_sum_range_succ]; ring
      omega
    have hW : W (a + 1) = W a + (a ^ 2 + 2 * a) + 2 * a * l' +
        ∑ j ∈ Finset.range (a + 1 + d), ad (l + 2 * a) (bipMinF (a + 1) d j) := by
      dsimp [W]; rw [Finset.sum_range_succ, Finset.sum_congr rfl hrow_old, Finset.sum_add_distrib,
        Finset.sum_add_distrib, hcol, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    rw [show 12 * W (a + 1) = 12 * W a + 12 * (a ^ 2 + 2 * a + 2 * a * l') +
      6 * (2 * ∑ j ∈ Finset.range (a + 1 + d), ad (l + 2 * a) (bipMinF (a + 1) d j)) by omega,
      ih, hrow_new]
    rcases Nat.even_or_odd d with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · simp only [Even.add_self, ↓reduceIte, show l = q by dsimp [l]; omega,
        show l' = q by dsimp [l', l]; omega]; ring
    · simp only [show ¬ Even (2 * q + 1) from by rw [Nat.not_even_iff_odd]; exact ⟨q, rfl⟩,
        ↓reduceIte, show l = q + 1 by dsimp [l]; omega, show l' = q by dsimp [l', l]; omega]; ring

private lemma minMaturityWeight_completeBipartiteGraph_le_case {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    minMaturityWeight (completeBipartiteGraph (Fin a) (Fin b)) =
      if Even (a + b) then (3 * a * b ^ 2 + 6 * a ^ 2 * b - a ^ 3 + 4 * a) / 12
      else (3 * a * b ^ 2 + 6 * a ^ 2 * b - a ^ 3 + a) / 12 := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; let l := (d + 1) / 2
  have hlt : ∀ v, bipMinVal a d v < a + (a + d) := fun v ↦ by
    rcases v with i | j <;> [have := i.isLt; have := j.isLt] <;> simp only [bipMinVal] <;>
      first | omega | split_ifs <;> omega
  have hinj : Injective (fun v ↦ (⟨bipMinVal a d v, hlt v⟩ : Fin (a + (a + d)))) := fun u v huv ↦ by
    have hval := congrArg Fin.val huv
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp only [bipMinVal] at hval <;>
      first | exact congrArg Sum.inl (Fin.ext (by omega)) | split_ifs at hval <;>
        first | omega | exact congrArg Sum.inr (Fin.ext (by omega))
  let e : (Fin a ⊕ Fin (a + d)) ≃ Fin (Fintype.card (Fin a ⊕ Fin (a + d))) :=
    (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp⟩)).trans (finCongr (by simp))
  have hedge : (completeBipartiteGraph (Fin a) (Fin (a + d))).edgeFinset =
      (Finset.univ : Finset (Fin a × Fin (a + d))).image (fun p ↦ s(.inl p.1, .inr p.2)) := by
    ext x; induction x using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    rcases u with i | j <;> rcases v with i' | j' <;>
      [simp; exact ⟨fun _ ↦ ⟨i, j', rfl⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩;
       exact ⟨fun _ ↦ ⟨i', j, Sym2.eq_swap⟩, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩; simp]
  have hinj_e : ∀ p ∈ (Finset.univ : Finset (Fin a × Fin (a + d))),
      ∀ q ∈ (Finset.univ : Finset (Fin a × Fin (a + d))),
      s(Sum.inl p.1, Sum.inr p.2) = s(Sum.inl q.1, Sum.inr q.2) → p = q := by
    intro p _ q _ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  have hmw_e : maturityWeight (completeBipartiteGraph (Fin a) (Fin (a + d))) (toIndexPattern e) =
      ∑ i : Fin a, ∑ j : Fin (a + d), ad (bipMinVal a d (.inl i)) (bipMinVal a d (.inr j)) := by
    rw [maturityWeight_eq_sum_edgeFinset, hedge, Finset.sum_image hinj_e, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [edgeWeight_mk, arcWeight_def, toIndexPattern_apply, e, ad]
  have hsum_opt := maturityWeight_completeBipartite_opt a d
  have he_cut : maturityWeight (completeBipartiteGraph (Fin a) (Fin (a + d))) (toIndexPattern e) =
      ∑ r ∈ Finset.Ico 1 (a + (a + d)), bipCutVal a (a + d) r (min a ((r + 1 - l) / 2)) := by
    rw [maturityWeight_eq_sum_cutEdgeCount, Finset.sum_congr rfl (fun k _ ↦ by
      have hk : k.val < a + (a + d) := by
        have := k.isLt; simp only [Fintype.card_sum, Fintype.card_fin] at this; omega
      have he_inl : ∀ i : Fin a, (e (.inl i) : ℕ) = l + 2 * i.val := fun i ↦ by
        simp [e, bipMinVal, l]
      rw [cutEdgeCount_completeBipartiteGraph e k.val hk,
        show (Finset.univ.filter fun i : Fin a ↦ (e (.inl i) : ℕ) ≤ k.val).card =
            min a ((k.val + 1 + 1 - l) / 2) from (Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_inl] at hi
            have := i.isLt; omega)) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            by rw [Finset.mem_range] at hm; simp [he_inl]; omega, rfl⟩)).trans
          (Finset.card_range _)])]
    exact sum_fin_sub_one_eq_Ico (show Fintype.card (Fin a ⊕ Fin (a + d)) = a + (a + d) by simp)
      (fun r ↦ bipCutVal a (a + d) r (min a ((r + 1 - l) / 2)))
  have hparity : Even (a + (a + d)) ↔ Even d := by
    rw [show a + (a + d) = 2 * a + d by omega, Nat.even_add, iff_true_left (even_two_mul a)]
  have hpow : a ^ 3 ≤ 3 * a * (a + d) ^ 2 + 6 * a ^ 2 * (a + d) := by
    have : a ^ 3 ≤ 6 * a ^ 2 * (a + d) := by nlinarith
    omega
  have hrhs_eq : (if Even (a + (a + d)) then
        (3 * a * (a + d) ^ 2 + 6 * a ^ 2 * (a + d) - a ^ 3 + 4 * a) / 12
      else (3 * a * (a + d) ^ 2 + 6 * a ^ 2 * (a + d) - a ^ 3 + a) / 12) =
      maturityWeight (completeBipartiteGraph (Fin a) (Fin (a + d))) (toIndexPattern e) := by
    by_cases hd : Even d
    · have : 3 * a * (a + d) ^ 2 + 6 * a ^ 2 * (a + d) - a ^ 3 + 4 * a =
          8 * a ^ 3 + 12 * a ^ 2 * d + (3 * d ^ 2 + 4) * a := by zify [hpow]; ring
      simp only [hparity.mpr hd, ↓reduceIte]; simp only [hd, ↓reduceIte] at hsum_opt
      rw [this, hmw_e, ← hsum_opt, Nat.mul_div_right _ (by omega)]
    · have : 3 * a * (a + d) ^ 2 + 6 * a ^ 2 * (a + d) - a ^ 3 + a =
          8 * a ^ 3 + 12 * a ^ 2 * d + (3 * d ^ 2 + 1) * a := by zify [hpow]; ring
      simp only [show ¬ Even (a + (a + d)) from fun h ↦ hd (hparity.mp h), ↓reduceIte]
      simp only [hd, ↓reduceIte] at hsum_opt
      rw [this, hmw_e, ← hsum_opt, Nat.mul_div_right _ (by omega)]
  rw [hrhs_eq]
  refine le_antisymm (minMaturityWeight_le _ e) (le_minMaturityWeight_iff.mpr fun f ↦ ?_)
  rw [he_cut, maturityWeight_eq_sum_cutEdgeCount,
    ← sum_fin_sub_one_eq_Ico (show Fintype.card (Fin a ⊕ Fin (a + d)) = a + (a + d) by simp)
      (fun r ↦ bipCutVal a (a + d) r (min a ((r + 1 - l) / 2)))]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : k.val < a + (a + d) - 1 := by simpa [Fintype.card_sum, Fintype.card_fin] using k.isLt
  rw [cutEdgeCount_completeBipartiteGraph f k.val (by omega)]
  set LL := Finset.univ.filter fun i : Fin a ↦ (f (.inl i) : ℕ) ≤ k.val
  set LR := Finset.univ.filter fun j : Fin (a + d) ↦ (f (.inr j) : ℕ) ≤ k.val
  have hLL_a : LL.card ≤ a :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_fin a)
  have hLR_b : LR.card ≤ a + d :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_fin (a + d))
  have hLs : (Finset.univ.filter fun v : Fin a ⊕ Fin (a + d) ↦ (f v : ℕ) ≤ k.val).card =
      LL.card + LR.card := by
    rw [show (Finset.univ.filter fun v : Fin a ⊕ Fin (a + d) ↦ (f v : ℕ) ≤ k.val) =
        LL.map .inl ∪ LR.map .inr from by ext (i | j) <;> simp [LL, LR],
      Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
      Finset.card_map, Finset.card_map]
  have hLc := card_filter_le_eq f (k := k.val)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hopt := bipCutVal_opt_le ha (by omega : a ≤ a + d) (by omega : 1 ≤ k.val + 1)
    (by omega : k.val + 1 < a + (a + d)) hLL_a (by omega) (by omega)
  rwa [show (a + d - a + 1) / 2 = l from by dsimp [l]; omega] at hopt

/-- Minimum maturity weight of `completeBipartiteGraph (Fin n) (Fin m)` for all `n, m : ℕ`
(repaired closed form for all `n, m`, including `2 ≤ n, 2 ≤ m`). -/
theorem minMaturityWeight_completeBipartiteGraph (n m : ℕ) :
    let a := min n m; let b := max n m
    minMaturityWeight (completeBipartiteGraph (Fin n) (Fin m)) =
      if Even (a + b) then (3 * a * b ^ 2 + 6 * a ^ 2 * b - a ^ 3 + 4 * a) / 12
      else (3 * a * b ^ 2 + 6 * a ^ 2 * b - a ^ 3 + a) / 12 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show completeBipartiteGraph (Fin 0) (Fin m) = ⊥ from by
      ext (i | j) (k | l) <;> [exact i.elim0; exact i.elim0; exact k.elim0; simp]]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [show completeBipartiteGraph (Fin n) (Fin 0) = ⊥ from by
      ext (i | j) (k | l) <;> [simp; exact l.elim0; exact j.elim0; exact j.elim0]]
  by_cases hnm : n ≤ m
  · simpa [min_eq_left hnm, max_eq_right hnm] using
      minMaturityWeight_completeBipartiteGraph_le_case hn hnm
  · have hmn : m ≤ n := le_of_not_ge hnm
    let iso : completeBipartiteGraph (Fin n) (Fin m) ≃g completeBipartiteGraph (Fin m) (Fin n) :=
      { toEquiv := Equiv.sumComm (Fin n) (Fin m)
        map_rel_iff' := by rintro (i | j) (k | l) <;> simp }
    rw [Iso.minMaturityWeight_eq iso]
    simpa [min_eq_right hmn, max_eq_left hmn] using
      minMaturityWeight_completeBipartiteGraph_le_case hm hmn

private lemma maturityWeight_top_six_mul {V : Type*} [Fintype V]
    (f : V ≃ Fin (Fintype.card V)) :
    6 * maturityWeight (⊤ : SimpleGraph V) (toIndexPattern f) =
      (Fintype.card V - 1) * Fintype.card V * (Fintype.card V + 1) := by
  rw [maturityWeight_top_eq_choose f]
  rcases hcard : Fintype.card V with _ | _ | k <;> [simp [Nat.choose]; simp [Nat.choose]; skip]
  have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
  rw [show (3 : ℕ).factorial = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one, show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega] at h
  rw [show k + 1 + 1 + 1 = k + 3 by omega, Nat.add_sub_cancel]; linarith

private lemma strictMono_fin_sub_le {N : ℕ} (φ : Fin N → ℕ) (hφ : StrictMono φ)
    {i j : Fin N} (hij : i ≤ j) : j.val - i.val ≤ φ j - φ i := by
  suffices h : ∀ d a (ha : a + d < N), d ≤ φ ⟨a + d, ha⟩ - φ ⟨a, by omega⟩ by
    simpa [show (⟨i.val + (j.val - i.val), by omega⟩ : Fin N) = j from Fin.ext (by dsimp; omega)]
      using h (j.val - i.val) i.val (by omega)
  intro d; induction d with | zero => simp | succ d ih =>
    intro a ha; have := ih a (by omega)
    have := hφ (Fin.lt_def.mpr (by simp : (⟨a + d, by omega⟩ : Fin N) < ⟨a + d + 1, by omega⟩))
    have := hφ.monotone (show (⟨a, by omega⟩ : Fin N) ≤ ⟨a + d, by omega⟩ from
      Fin.le_iff_val_le_val.mpr (Nat.le_add_right a d))
    rw [show (⟨a + (d + 1), ha⟩ : Fin N) = ⟨a + d + 1, by omega⟩ from
      Fin.ext (Nat.add_assoc a d 1).symm]; omega

private lemma maturityWeight_top_ge {V : Type*} [Fintype V] (f : IndexPattern V)
    (g : V ≃ Fin (Fintype.card V)) :
    maturityWeight (⊤ : SimpleGraph V) (toIndexPattern g) ≤
      maturityWeight (⊤ : SimpleGraph V) f := by
  classical
  let S := Finset.univ.image f
  let iso := S.orderIsoOfFin (Finset.card_image_of_injective _ f.injective)
  let h : V ≃ Fin (Fintype.card V) :=
    { toFun := fun v ↦ iso.symm ⟨f v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
      invFun := fun i ↦ Classical.choose (Finset.mem_image.mp (iso i).2)
      left_inv := fun v ↦ f.injective ((Classical.choose_spec (Finset.mem_image.mp
        (iso (iso.symm ⟨f v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)).2)).2.trans
        (congrArg Subtype.val (iso.apply_symm_apply _)))
      right_inv := fun i ↦ iso.symm_apply_eq.mpr
        (Subtype.ext (Classical.choose_spec (Finset.mem_image.mp (iso i).2)).2) }
  rw [maturityWeight_top_eq_of_equiv g h, maturityWeight_eq_sum_edgeFinset,
    maturityWeight_eq_sum_edgeFinset]
  refine Finset.sum_le_sum fun e _ ↦ ?_; induction e using Sym2.ind with | _ u v =>
  simp only [edgeWeight_mk, arcWeight_def, toIndexPattern_apply]
  have hf_val : ∀ x : V, f x = (iso (h x) : ℕ) := fun x ↦
    (congrArg Subtype.val
      (iso.apply_symm_apply ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)).symm
  rw [hf_val u, hf_val v]; push_cast
  have hcase : ∀ x y : V, h x ≤ h y → Int.natAbs ((h x : ℤ) + 1 - ((h y : ℤ) + 1)) ≤
      Int.natAbs (((iso (h x) : ℕ) : ℤ) - ((iso (h y) : ℕ) : ℤ)) := fun x y hxy ↦ by
    have hsub := strictMono_fin_sub_le (fun i ↦ (iso i : ℕ)) iso.strictMono hxy
    zify [Fin.le_iff_val_le_val.mp hxy, iso.monotone hxy] at hsub
    rcases Int.natAbs_eq ((h x : ℤ) + 1 - ((h y : ℤ) + 1)) with h1 | h1 <;>
      rcases Int.natAbs_eq (((iso (h x) : ℕ) : ℤ) - ((iso (h y) : ℕ) : ℤ)) with h2 | h2 <;> omega
  rcases le_total (h u) (h v) with huv | huv <;> [exact hcase u v huv;
    (rw [← Int.natAbs_neg ((h u : ℤ) + 1 - _), neg_sub,
      ← Int.natAbs_neg (((iso (h u) : ℕ) : ℤ) - _), neg_sub]; exact hcase v u huv)]

private lemma maturityWeight_compl_completeBipartiteGraph (n m : ℕ)
    (f : IndexPattern (Fin n ⊕ Fin m)) :
    maturityWeight (completeBipartiteGraph (Fin n) (Fin m))ᶜ f =
      maturityWeight (⊤ : SimpleGraph (Fin n)) (Function.Embedding.inl.trans f) +
        maturityWeight (⊤ : SimpleGraph (Fin m)) (Function.Embedding.inr.trans f) := by
  classical
  rw [maturityWeight_eq_sum_edgeFinset, maturityWeight_eq_sum_edgeFinset,
    maturityWeight_eq_sum_edgeFinset]
  let EL : Finset (Sym2 (Fin n ⊕ Fin m)) := (⊤ : SimpleGraph (Fin n)).edgeFinset.map
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let ER : Finset (Sym2 (Fin n ⊕ Fin m)) := (⊤ : SimpleGraph (Fin m)).edgeFinset.map
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hunion : (completeBipartiteGraph (Fin n) (Fin m))ᶜ.edgeFinset = EL ∪ ER := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj,
      completeBipartiteGraph_adj, Finset.mem_union, Finset.mem_map, Sym2.exists, EL, ER]
    rcases u with i | j <;> rcases v with i' | j'
    · refine ⟨fun h ↦ Or.inl ⟨i, i', ne_of_apply_ne Sum.inl h.1, rfl⟩, by
        rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩) <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [ne_comm]⟩
    · refine ⟨fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h.2, by
        rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩) <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩
    · refine ⟨fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h.2, by
        rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩) <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩
    · refine ⟨fun h ↦ Or.inr ⟨j, j', ne_of_apply_ne Sum.inr h.1, rfl⟩, by
        rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩) <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [ne_comm]⟩
  have hdisj : Disjoint EL ER := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_map, Sym2.exists, EL, ER] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by
    induction e using Sym2.ind with | _ a b => simp [edgeWeight_mk, arcWeight_def]

/-- Maximum maturity weight of `completeBipartiteGraph (Fin n) (Fin m)` equals
`n * m * (n + m) / 2` for all `n, m : ℕ`. -/
theorem maxMaturityWeight_completeBipartiteGraph (n m : ℕ) :
    maxMaturityWeight (completeBipartiteGraph (Fin n) (Fin m)) = n * m * (n + m) / 2 := by
  classical
  have h6 : 6 * (n * m * (n + m) / 2) =
      (n + m - 1) * (n + m) * (n + m + 1) - (n - 1) * n * (n + 1) - (m - 1) * m * (m + 1) := by
    rcases n with _ | n <;> rcases m with _ | m <;> [simp; simp; simp; skip]
    have h2 : 2 * ((n + 1) * (m + 1) * (n + 1 + (m + 1)) / 2) =
        (n + 1) * (m + 1) * (n + 1 + (m + 1)) := by
      have : (n + 1) * (m + 1) * (n + 1 + (m + 1)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
          simp [Nat.mul_mod, Nat.add_mod, hn, hm]
      omega
    have hge : (n + 1 - 1) * (n + 1) * (n + 1 + 1) +
          (m + 1 - 1) * (m + 1) * (m + 1 + 1) ≤
        (n + 1 + (m + 1) - 1) * (n + 1 + (m + 1)) * (n + 1 + (m + 1) + 1) := by
      zify [show 1 ≤ n + 1 by omega, show 1 ≤ m + 1 by omega,
        show 1 ≤ n + 1 + (m + 1) by omega]
      linarith [show (0 : ℤ) ≤ 3 * (n + 1) * (m + 1) * (n + m + 2) by positivity,
        show ((n : ℤ) + m + 1) * (n + m + 2) * (n + m + 3) -
          (n : ℤ) * (n + 1) * (n + 2) - (m : ℤ) * (m + 1) * (m + 2) =
          3 * (n + 1) * (m + 1) * (n + m + 2) by ring]
    zify [Nat.le_trans (Nat.le_add_right _ _) hge, Nat.le_sub_of_add_le' hge,
      show 1 ≤ n + 1 by omega, show 1 ≤ m + 1 by omega, show 1 ≤ n + 1 + (m + 1) by omega] at h2 ⊢
    linarith
  apply le_antisymm
  · rw [maxMaturityWeight_le_iff]; intro f
    have := maturityWeight_add_compl_eq_top (completeBipartiteGraph (Fin n) (Fin m))
      (toIndexPattern f)
    have := maturityWeight_compl_completeBipartiteGraph n m (toIndexPattern f)
    have htop := maturityWeight_top_six_mul f
    have := maturityWeight_top_ge (Function.Embedding.inl.trans (toIndexPattern f))
      (finCongr (Fintype.card_fin n).symm)
    have := maturityWeight_top_ge (Function.Embedding.inr.trans (toIndexPattern f))
      (finCongr (Fintype.card_fin m).symm)
    have hL6 := maturityWeight_top_six_mul (finCongr (Fintype.card_fin n).symm)
    have hR6 := maturityWeight_top_six_mul (finCongr (Fintype.card_fin m).symm)
    simp only [Fintype.card_sum, Fintype.card_fin] at htop hL6 hR6; omega
  · let f₁ := finCongr (Fintype.card_fin n).symm; let f₂ := finCongr (Fintype.card_fin m).symm
    let f := (ofEquivFinSum f₁ f₂).trans (finCongr Fintype.card_sum.symm)
    refine le_trans (le_of_eq ?_) (le_maxMaturityWeight (completeBipartiteGraph (Fin n) (Fin m)) f)
    have := maturityWeight_add_compl_eq_top (completeBipartiteGraph (Fin n) (Fin m))
      (toIndexPattern f)
    have hc := maturityWeight_compl_completeBipartiteGraph n m (toIndexPattern f)
    have htop := maturityWeight_top_six_mul f
    rw [show Function.Embedding.inl.trans (toIndexPattern f) = toIndexPattern f₁ from by
        ext i; simp [f, toIndexPattern_apply, ofEquivFinSum_inl],
      show Function.Embedding.inr.trans (toIndexPattern f) =
        shiftIndexPattern (toIndexPattern f₂) (Fintype.card (Fin n)) from by
        ext j; simp [f, toIndexPattern_apply, ofEquivFinSum_inr]; omega,
      maturityWeight_shiftIndexPattern] at hc
    have hL6 := maturityWeight_top_six_mul f₁; have hR6 := maturityWeight_top_six_mul f₂
    simp only [Fintype.card_sum, Fintype.card_fin] at htop hL6 hR6; omega

end CompleteBipartite

end Papers.arxiv_1403_8109
