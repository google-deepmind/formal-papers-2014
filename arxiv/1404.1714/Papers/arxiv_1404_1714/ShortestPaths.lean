module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Paul Fisher, Bettina Wilkens,
   Mokhwetha Mabula, Vivian Mukungunugwa, "Characteristics of Jaco Graphs, $J_\infty(a), a \in
   \Bbb N$", arXiv:1404.1714 (v1), https://arxiv.org/abs/1404.1714v1. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_1714.EdgesAndBettina

/-!
# Liz Numbers, Shortest Paths in Finite Jaco Graphs, and Non-Repetitivity

Formalization of Section 4 (`main.tex:247-289`, `arXiv:1404.1714v1`) covering the Liz sequence
`(B_i)`, distance-root vertices `𝔻(J_n(a))`, exact distances from `v_1` in `J_n(a)`,
shortest-path counts `ψ(v_n)` in `J_n(1)`, Propositions 4.2 and 4.3 (repaired), and an
unconditional proof of Proposition 4.4 on non-repetitivity of `d^+(v_k)` and `ψ(v_k)` for `k ≥ 7`.

## Main declarations

* `Papers.arxiv_1404_1714.lizSeq_pos`, `lizSeq_strictMono_from_two`, `lizSeq_le_of_le`,
  `property_5_distanceRootVertices`, `property_6_lizSeq_one_eq_fib`, `jacoSeq_lizSeq_succ`,
  `lizSeq_reach`: properties of Liz numbers and distance-root vertices.
* `Papers.arxiv_1404_1714.underlyingJacoGraph_connected`, `walk_end_le_lizSeq`,
  `exists_walk_v1_length_sub_one`, `dist_v1_eq_of_lizSeq_lt_le`, `dist_v1_le_iff_le_lizSeq`,
  `dist_v1_mono`, `le_add_finiteJacoGraph_outDegree_iff`, `lemma_4_1_dist_eq_succ`:
  connectedness, exact distance from `v_1`, and Lemma 4.1.
* `Papers.arxiv_1404_1714.walkSet_length_finite`, `numShortestPaths_eq_psi`, `psi_one`,
  `psi_pos`, `psi_eq_sum_Icc`, `numShortestPaths_eq_sum_Icc`, `jacoSeq_one_not_mem_range_fib_iff`,
  `proposition_4_2_unique_shortest_path_iff`: shortest-path counts and Propositions 4.2 and 4.3.
* `Papers.arxiv_1404_1714.psi_eq_succ_iff_jacoSeq_eq`, `jacoSeq_one_fib_add_one`,
  `jacoSeq_one_fib_add_two`, `psi_fib`, `two_le_psi_fib_add_one`,
  `proposition_4_4_nonRepetitive_iff`: unconditional proof of Proposition 4.4.

## Source correspondence

* `main.tex` (`arXiv:1404.1714v1`):
  * Section 4, Properties 5–6 (`main.tex:255-256`): `property_5_distanceRootVertices`,
    `property_6_lizSeq_one_eq_fib`.
  * Section 4, Lemma 4.1 (`main.tex:258-260`): `lemma_4_1_dist_eq_succ`.
  * Section 4, Proposition 4.2 (`main.tex:267-269`): `proposition_4_2_unique_shortest_path_iff`.
  * Section 4, Proposition 4.3 (`main.tex:275-277`): `psi_eq_sum_Icc`,
    `numShortestPaths_eq_sum_Icc`, `jacoSeq_one_not_mem_range_fib_iff`.
  * Section 4, Proposition 4.4 (`main.tex:282-284`, conjectured in source):
    `proposition_4_4_nonRepetitive_iff`.

## Implementation notes

* Lemma 4.1 (`main.tex:258-260`) omits `i ≥ 2`; at `i = 1`, `k = 1` minimizes `k + d^+(v_k) ≥ 1`,
  yet `d(v_1, v_1) = 0 ≠ 1`. `lemma_4_1_dist_eq_succ` includes `2 ≤ (i.1 : ℕ)`.
* Proposition 4.3 (`main.tex:275-277`) states `d^+(v_j) ∉ 𝔽 ↔ ψ(v_j) = ∑_{i=l}^{f_t} ψ(v_i)`.
  The sum formula holds unconditionally for all `j ≥ 2` (at `j = 2` in `J_2(1)`, `d^+(v_2) = 1 ∈ 𝔽`,
  `l = f_t = 1`, `ψ(v_2) = 1`), while `d^+(v_j) ∉ 𝔽 ↔ l < f_t`.
* See `Papers/arxiv_1404_1714/README.md` (`## Formalization Notes`) for full context.
-/

public section

namespace Papers.arxiv_1404_1714

open Finset

private lemma icc_val_eq_of_eq {n : ℕ+} {u v : Set.Icc (1 : ℕ+) n} (h : u = v) :
    (u.1 : ℕ) = (v.1 : ℕ) :=
  congrArg (fun z : Set.Icc (1 : ℕ+) n ↦ (z.1 : ℕ)) h

/-! ### Liz Numbers and Section 4 Properties 5–6 -/

/-- Every Liz number `B_k` with `k ≥ 1` is at least `1`. -/
theorem lizSeq_pos {a : ℕ+} {k : ℕ} (hk : 1 ≤ k) : 1 ≤ lizSeq a k := by
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more m _ ih1 =>
    rcases m with _ | m'
    · simp
    · rw [lizSeq_add_three]
      have ha : 1 ≤ (a : ℕ) := a.pos; have hm1 : 1 ≤ lizSeq a (m' + 2) := ih1 (by omega); nlinarith

/-- The shifted Liz sequence `k ↦ B_{k + 2}` is strictly increasing on `ℕ`. -/
theorem lizSeq_strictMono_from_two (a : ℕ+) : StrictMono fun k ↦ lizSeq a (k + 2) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have ha : 1 ≤ (a : ℕ) := a.pos; have hk1 := lizSeq_pos (a := a) (by omega : 1 ≤ k + 1)
  have hk2 := lizSeq_pos (a := a) (by omega : 1 ≤ k + 2)
  rw [show k + 1 + 2 = k + 3 from rfl, lizSeq_add_three]; nlinarith

/-- Monotonicity of `lizSeq a` on `{i : ℕ | 2 ≤ i}`. -/
theorem lizSeq_le_of_le {a : ℕ+} {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    lizSeq a i ≤ lizSeq a j := by
  have h1 : lizSeq a ((i - 2) + 2) ≤ lizSeq a ((j - 2) + 2) :=
    (lizSeq_strictMono_from_two a).monotone (by omega)
  rwa [show i - 2 + 2 = i by omega, show j - 2 + 2 = j by omega] at h1

/-- **Property 5** (`main.tex:255`): every distance-root vertex in `𝔻(J_n(a))` other than `v_n`
has a Liz-number index `B_i` with `i ≥ 2`. -/
theorem property_5_distanceRootVertices {a n : ℕ+} {v : Set.Icc (1 : ℕ+) n}
    (hv : v ∈ distanceRootVertices a n) (hne : v.1 ≠ n) :
    ∃ i, 2 ≤ i ∧ (v.1 : ℕ) = lizSeq a i :=
  ((mem_distanceRootVertices_iff a n v).mp hv).resolve_right hne

/-- **Property 6** (`main.tex:256`): for `a = 1`, the Liz sequence coincides with the Fibonacci
sequence `B_k = F_k` for all `k : ℕ`. -/
theorem property_6_lizSeq_one_eq_fib (k : ℕ) : lizSeq 1 k = Nat.fib k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rcases m with _ | m'
    · simp
    · rw [lizSeq_add_three, PNat.one_coe, one_mul, ih0, ih1, add_comm, ← Nat.fib_add_two]

/-- For `m ≥ 2`, `c_{a, B_{m + 1}} = B_m`. -/
theorem jacoSeq_lizSeq_succ {a : ℕ+} {m : ℕ} (hm : 2 ≤ m) :
    jacoSeq a (lizSeq a (m + 1)) = lizSeq a m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hlem := jacoSeq_mul_add_jacoSeq_sub a 1 (b := 0) a.pos
    rw [PNat.one_coe, mul_one, jacoSeq_one, Nat.sub_zero] at hlem
    rw [show (2 + 1 : ℕ) = 3 from rfl, lizSeq_add_three, lizSeq_two, lizSeq_one, mul_one]
    exact hlem
  | succ k _ ih =>
    let b : ℕ+ := ⟨lizSeq a (k + 1), lizSeq_pos (by omega)⟩
    have hlem := jacoSeq_mul_add_jacoSeq_sub a b (b := 0) a.pos
    have hstep : lizSeq a (k + 1 + 1) = (a : ℕ) * (b : ℕ) + jacoSeq a b := by
      rw [show k + 1 + 1 = (k - 1) + 3 by omega, lizSeq_add_three,
        show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
      exact congrArg ((a : ℕ) * lizSeq a (k + 1) + ·) ih.symm
    rw [Nat.sub_zero, ← hstep] at hlem; exact hlem

/-- Reach identity `B_m + d^+(v_{B_m}) = B_{m + 1}` in `J_∞(a)` for all `m ≥ 2`. -/
theorem lizSeq_reach {a : ℕ+} {m : ℕ} (hm : 2 ≤ m) :
    lizSeq a m + infOutDegree a ⟨lizSeq a m, lizSeq_pos (by omega)⟩ = lizSeq a (m + 1) := by
  let v : ℕ+ := ⟨lizSeq a m, lizSeq_pos (by omega)⟩
  change (v : ℕ) + infOutDegree a v = lizSeq a (m + 1)
  rw [infOutDegree_eq_pred_mul_add_jacoSeq]
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hmul : (v : ℕ) + ((a : ℕ) - 1) * (v : ℕ) = (a : ℕ) * (v : ℕ) := by zify [ha]; ring
  rw [← add_assoc, hmul]; change (a : ℕ) * lizSeq a m + jacoSeq a (lizSeq a m) = lizSeq a (m + 1)
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp [lizSeq_add_three]
  · have hsucc := jacoSeq_lizSeq_succ (a := a) (by omega : 2 ≤ m - 1)
    rw [show m - 1 + 1 = m by omega] at hsucc
    rw [hsucc, show m + 1 = (m - 2) + 3 by omega, lizSeq_add_three,
      show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega]

/-! ### Connectedness, Exact Distances from `v_1`, and Lemma 4.1 -/

/-- Consecutive vertices `v_i` and `v_{i + 1}` are adjacent in `underlyingJacoGraph a n`. -/
theorem underlyingJacoGraph_adj_succ (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n)
    (hv : (v.1 : ℕ) < (n : ℕ)) :
    (underlyingJacoGraph a n).Adj v
      ⟨v.1 + 1, one_le, Subtype.coe_le_coe.mp (by change (v.1 : ℕ) + 1 ≤ (n : ℕ); omega)⟩ := by
  rw [underlyingJacoGraph_adj_iff]; refine ⟨fun h ↦ ?_, .inl ?_⟩
  · have hval : (v.1 : ℕ) = (v.1 : ℕ) + 1 := (icc_val_eq_of_eq h).trans (PNat.add_coe v.1 1)
    omega
  · rw [finiteJacoGraph_adj_iff]; exact infiniteJacoGraph_adj_succ a v.1

private lemma reachable_v1_of_val (a n : ℕ+) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ (n : ℕ)),
      (underlyingJacoGraph a n).Reachable ⟨1, le_rfl, one_le⟩
        ⟨⟨k, hk1⟩, one_le, Subtype.coe_le_coe.mp hkn⟩
  | 0, hk1, _ => by omega
  | 1, _, _ => SimpleGraph.Reachable.refl _
  | k + 2, _, hkn => by
    have ih := reachable_v1_of_val a n (k + 1) (by omega) (by omega)
    let u : Set.Icc (1 : ℕ+) n :=
      ⟨⟨k + 1, by omega⟩, one_le, Subtype.coe_le_coe.mp (show k + 1 ≤ (n : ℕ) by omega)⟩
    exact ih.trans (underlyingJacoGraph_adj_succ a n u (by change k + 1 < (n : ℕ); omega)).reachable

/-- The underlying simple graph of `J_n(a)` is connected for all `a, n : ℕ+`. -/
theorem underlyingJacoGraph_connected (a n : ℕ+) : (underlyingJacoGraph a n).Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (reachable_v1_of_val a n (u.1 : ℕ) u.1.pos (Set.mem_Icc.mp u.2).2).symm.trans
      (reachable_v1_of_val a n (v.1 : ℕ) v.1.pos (Set.mem_Icc.mp v.2).2)

private lemma exists_concat_of_length_succ {V : Type*} {G : SimpleGraph V} {u v : V} {d : ℕ}
    (p : G.Walk u v) (hp : p.length = d + 1) :
    ∃ (w : V) (q : G.Walk u w) (h : G.Adj w v), p = q.concat h ∧ q.length = d := by
  cases p with
  | nil => simp at hp
  | @cons _ x _ hux r =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
    obtain ⟨w, q, h, heq⟩ := SimpleGraph.Walk.exists_cons_eq_concat hux r
    refine ⟨w, q, h, heq, ?_⟩
    have hlen : (q.concat h).length = d + 1 := heq ▸ by simp [hp]
    rw [SimpleGraph.Walk.length_concat] at hlen; omega

private lemma walk_end_le_lizSeq_of_len (a n : ℕ+) :
    ∀ (d : ℕ) (v : Set.Icc (1 : ℕ+) n)
      (p : (underlyingJacoGraph a n).Walk ⟨1, le_rfl, one_le⟩ v),
      p.length = d → (v.1 : ℕ) ≤ lizSeq a (d + 2)
  | 0, v, p, hp => by
    have hval : (v.1 : ℕ) = 1 := icc_val_eq_of_eq (p.eq_of_length_eq_zero hp).symm
    simp [hval]
  | d + 1, v, p, hp => by
    obtain ⟨u, q, huv, _, hq_len⟩ := exists_concat_of_length_succ p hp
    have hu_le : (u.1 : ℕ) ≤ lizSeq a (d + 2) := walk_end_le_lizSeq_of_len a n d u q hq_len
    rw [show d + 1 + 2 = d + 3 by omega]
    rw [underlyingJacoGraph_adj_iff] at huv
    rcases huv.2 with hdir | hdir
    · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree] at hdir
      let w : ℕ+ := ⟨lizSeq a (d + 2), lizSeq_pos (by omega)⟩
      exact hdir.2.trans
        (((add_infOutDegree_strictMono a).monotone (show u.1 ≤ w from hu_le)).trans_eq
          (lizSeq_reach (by omega : 2 ≤ d + 2)))
    · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff] at hdir
      have hmono := lizSeq_le_of_le (a := a) (i := d + 2) (j := d + 3) (by omega) (by omega)
      have hlt : (v.1 : ℕ) < (u.1 : ℕ) := hdir.1; omega

/-- Every walk starting at `v_1` in `J_n(a)` ends at a vertex of index at most
`B_{p.length + 2}`. -/
theorem walk_end_le_lizSeq {a n : ℕ+} {v : Set.Icc (1 : ℕ+) n}
    (p : (underlyingJacoGraph a n).Walk ⟨1, le_rfl, one_le⟩ v) :
    (v.1 : ℕ) ≤ lizSeq a (p.length + 2) :=
  walk_end_le_lizSeq_of_len a n p.length v p rfl

/-- Whenever `B_m < v ≤ B_{m + 1}` (`m ≥ 2`), there is a walk of length `m - 1` from `v_1` to
`v` in `underlyingJacoGraph a n`. -/
theorem exists_walk_v1_length_sub_one {a n : ℕ+} {m : ℕ} (hm : 2 ≤ m)
    {v : Set.Icc (1 : ℕ+) n} (hlo : lizSeq a m < (v.1 : ℕ)) (hhi : (v.1 : ℕ) ≤ lizSeq a (m + 1)) :
    ∃ p : (underlyingJacoGraph a n).Walk ⟨1, le_rfl, one_le⟩ v, p.length = m - 1 := by
  induction m, hm using Nat.le_induction generalizing v with
  | base =>
    let v1 : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
    have hadj : (underlyingJacoGraph a n).Adj v1 v := by
      rw [underlyingJacoGraph_adj_iff]; refine ⟨fun h ↦ ?_, .inl ?_⟩
      · have hval : 1 = (v.1 : ℕ) := icc_val_eq_of_eq h
        simp only [lizSeq_two] at hlo; omega
      · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff]
        have hv1 : (v1.1 : ℕ) = 1 := rfl; rw [hv1, mul_one, infInDegree_one, tsub_zero]
        simp only [lizSeq_two, show (2 + 1 : ℕ) = 3 from rfl, lizSeq_add_three] at hlo hhi
        have h02 : lizSeq a (0 + 2) = 1 := lizSeq_two a
        have h01 : lizSeq a (0 + 1) = 1 := lizSeq_one a
        rw [h02, h01] at hhi; exact ⟨hlo, by omega⟩
    exact ⟨hadj.toWalk, by simp⟩
  | succ k _ ih =>
    have hw_le_n : lizSeq a (k + 1) ≤ (n : ℕ) := le_trans (le_of_lt hlo) (Set.mem_Icc.mp v.2).2
    let w : Set.Icc (1 : ℕ+) n :=
      ⟨⟨lizSeq a (k + 1), lizSeq_pos (by omega)⟩, one_le, Subtype.coe_le_coe.mp hw_le_n⟩
    have hw_lo : lizSeq a k < (w.1 : ℕ) := by
      have hlt : lizSeq a ((k - 2) + 2) < lizSeq a ((k - 1) + 2) :=
        (lizSeq_strictMono_from_two a) (show k - 2 < k - 1 by omega)
      rwa [show k - 2 + 2 = k by omega, show k - 1 + 2 = k + 1 by omega] at hlt
    obtain ⟨q, hq⟩ := ih hw_lo le_rfl
    have hadj : (underlyingJacoGraph a n).Adj w v := by
      rw [underlyingJacoGraph_adj_iff]; refine ⟨fun h ↦ ?_, .inl ?_⟩
      · have hval : lizSeq a (k + 1) = (v.1 : ℕ) := icc_val_eq_of_eq h; omega
      · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree]
        exact ⟨hlo, hhi.trans_eq (lizSeq_reach (a := a) (by omega : 2 ≤ k + 1)).symm⟩
    exact ⟨q.concat hadj, by simp [hq]; omega⟩

/-- Exact distance from `v_1` in `J_n(a)`: if `B_m < v ≤ B_{m + 1}` with `m ≥ 2`, then
`d_{J_n(a)}(v_1, v) = m - 1`. -/
theorem dist_v1_eq_of_lizSeq_lt_le {a n : ℕ+} {m : ℕ} (hm : 2 ≤ m)
    {v : Set.Icc (1 : ℕ+) n} (hlo : lizSeq a m < (v.1 : ℕ)) (hhi : (v.1 : ℕ) ≤ lizSeq a (m + 1)) :
    (underlyingJacoGraph a n).dist ⟨1, le_rfl, one_le⟩ v = m - 1 := by
  obtain ⟨p, hp⟩ := exists_walk_v1_length_sub_one hm hlo hhi
  refine le_antisymm ((SimpleGraph.dist_le p).trans_eq hp) ?_
  obtain ⟨q, _⟩ := (underlyingJacoGraph_connected a n).exists_walk_length_eq_dist
    ⟨1, le_rfl, one_le⟩ v
  have hbound := walk_end_le_lizSeq q; by_contra hlt
  have hmono := lizSeq_le_of_le (a := a) (i := q.length + 2) (j := m) (by omega) (by omega); omega

private lemma exists_lizSeq_lt_le_of_gt_one {a : ℕ+} :
    ∀ (d x : ℕ), 1 < x → x ≤ lizSeq a (d + 2) →
      ∃ m, 2 ≤ m ∧ m ≤ d + 1 ∧ lizSeq a m < x ∧ x ≤ lizSeq a (m + 1)
  | 0, x, hx1, hxd => by simp only [zero_add, lizSeq_two] at hxd; omega
  | d + 1, x, hx1, hxd => by
    rcases le_or_gt x (lizSeq a (d + 2)) with hle | hgt
    · obtain ⟨m, hm2, hmd, hlo, hhi⟩ := exists_lizSeq_lt_le_of_gt_one d x hx1 hle
      exact ⟨m, hm2, by omega, hlo, hhi⟩
    · exact ⟨d + 2, by omega, by omega, hgt, hxd⟩

/-- Distance threshold characterization from `v_1` in `J_n(a)`:
`d_{J_n(a)}(v_1, v) ≤ d ↔ v ≤ B_{d + 2}`. -/
theorem dist_v1_le_iff_le_lizSeq (a n : ℕ+) (v : Set.Icc (1 : ℕ+) n) (d : ℕ) :
    (underlyingJacoGraph a n).dist ⟨1, le_rfl, one_le⟩ v ≤ d ↔
      (v.1 : ℕ) ≤ lizSeq a (d + 2) := by
  constructor
  · intro hd
    obtain ⟨q, _⟩ := (underlyingJacoGraph_connected a n).exists_walk_length_eq_dist
      ⟨1, le_rfl, one_le⟩ v
    exact (walk_end_le_lizSeq q).trans (lizSeq_le_of_le (by omega) (by omega))
  · intro hle
    rcases eq_or_lt_of_le (show 1 ≤ (v.1 : ℕ) from v.1.pos) with hv1 | hv_gt
    · have hv_eq : (⟨1, le_rfl, one_le⟩ : Set.Icc (1 : ℕ+) n) = v := Subtype.ext (Subtype.ext hv1)
      rw [← hv_eq, SimpleGraph.dist_self]; exact Nat.zero_le d
    · obtain ⟨m, hm2, hmd, hlo, hhi⟩ := exists_lizSeq_lt_le_of_gt_one d (v.1 : ℕ) hv_gt hle
      rw [dist_v1_eq_of_lizSeq_lt_le hm2 hlo hhi]; omega

/-- Distance from `v_1` in `J_n(a)` is monotone nondecreasing in the vertex index. -/
theorem dist_v1_mono (a n : ℕ+) {u v : Set.Icc (1 : ℕ+) n} (huv : u ≤ v) :
    (underlyingJacoGraph a n).dist ⟨1, le_rfl, one_le⟩ u ≤
      (underlyingJacoGraph a n).dist ⟨1, le_rfl, one_le⟩ v := by
  rw [dist_v1_le_iff_le_lizSeq]
  exact le_trans huv ((dist_v1_le_iff_le_lizSeq a n v _).mp le_rfl)

/-- In `J_n(a)`, `i ≤ k + d^+_{J_n(a)}(v_k)` is equivalent to `i ≤ k + d^+_{J_∞(a)}(v_k)`. -/
theorem le_add_finiteJacoGraph_outDegree_iff (a n : ℕ+) (i k : Set.Icc (1 : ℕ+) n) :
    (i.1 : ℕ) ≤ (k.1 : ℕ) + (finiteJacoGraph a n).outDegree k ↔
      (i.1 : ℕ) ≤ (k.1 : ℕ) + infOutDegree a k.1 := by
  rw [finiteJacoGraph_outDegree_eq]
  have hin : (i.1 : ℕ) ≤ (n : ℕ) := (Set.mem_Icc.mp i.2).2
  have hkn : (k.1 : ℕ) ≤ (n : ℕ) := (Set.mem_Icc.mp k.2).2; omega

/-- **Lemma 4.1** (`main.tex:258-260`): for `2 ≤ i` in `J_n(a)`, if `k` is the smallest vertex
with `k + d^+(v_k) ≥ i`, then `k = c_{a, i}` and
`d_{J_n(a)}(v_1, v_i) = d_{J_n(a)}(v_1, v_k) + 1`. -/
theorem lemma_4_1_dist_eq_succ {a n : ℕ+} {i k : Set.Icc (1 : ℕ+) n} (hi : 2 ≤ (i.1 : ℕ))
    (hk : (i.1 : ℕ) ≤ (k.1 : ℕ) + infOutDegree a k.1)
    (hmin : ∀ j : Set.Icc (1 : ℕ+) n, (i.1 : ℕ) ≤ (j.1 : ℕ) + infOutDegree a j.1 → k ≤ j) :
    (k.1 : ℕ) = jacoSeq a i.1 ∧
      (underlyingJacoGraph a n).dist ⟨1, le_rfl, one_le⟩ i =
        (underlyingJacoGraph a n).dist ⟨1, le_rfl, one_le⟩ k + 1 := by
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hmul_eq : ∀ x : ℕ+, (x : ℕ) + infOutDegree a x = (a : ℕ) * (x : ℕ) + jacoSeq a x := by
    intro x; rw [infOutDegree_eq_pred_mul_add_jacoSeq]; zify [ha]; ring
  have hc_lt : jacoSeq a i.1 < (i.1 : ℕ) := jacoSeq_lt_self hi
  let c_vtx : Set.Icc (1 : ℕ+) n :=
    ⟨⟨jacoSeq a i.1, one_le_jacoSeq i.1.pos⟩, one_le,
      Subtype.coe_le_coe.mp (le_trans (le_of_lt hc_lt) (Set.mem_Icc.mp i.2).2)⟩
  have hk_le_c : (k.1 : ℕ) ≤ jacoSeq a i.1 :=
    hmin c_vtx (by rw [hmul_eq]; exact le_mul_jacoSeq_add hi)
  have hki : (k.1 : ℕ) < (i.1 : ℕ) := lt_of_le_of_lt hk_le_c hc_lt
  have hk_mul : (i.1 : ℕ) ≤ (a : ℕ) * (k.1 : ℕ) + jacoSeq a k.1 := by
    have hk' := hk; rw [hmul_eq] at hk'; exact hk'
  refine ⟨le_antisymm hk_le_c
      (jacoSeq_le_of_le_mul_add (a := a) (n := i.1) (k := k.1) hi hki hk_mul), ?_⟩
  let v1 : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
  change (underlyingJacoGraph a n).dist v1 i = (underlyingJacoGraph a n).dist v1 k + 1
  have hadj_ki : (underlyingJacoGraph a n).Adj k i := by
    rw [underlyingJacoGraph_adj_iff]; refine ⟨fun h ↦ ?_, .inl ?_⟩
    · have hval := icc_val_eq_of_eq h; omega
    · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree]; exact ⟨hki, hk⟩
  have hle_succ : (underlyingJacoGraph a n).dist v1 i ≤
      (underlyingJacoGraph a n).dist v1 k + 1 := by
    have htri := (underlyingJacoGraph_connected a n).dist_triangle (u := v1) (v := k) (w := i)
    rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ki] at htri
  have hge_succ : (underlyingJacoGraph a n).dist v1 k + 1 ≤
      (underlyingJacoGraph a n).dist v1 i := by
    obtain ⟨p, _⟩ := (underlyingJacoGraph_connected a n).exists_walk_length_eq_dist v1 i
    have hp_pos : 1 ≤ p.length := by
      have hpos := (underlyingJacoGraph_connected a n).pos_dist_of_ne (u := v1) (v := i)
        (fun h ↦ by have hval : 1 = (i.1 : ℕ) := icc_val_eq_of_eq h; omega)
      omega
    obtain ⟨j, q, hji, _, _⟩ :=
      exists_concat_of_length_succ p (by omega : p.length = p.length - 1 + 1)
    have hkj : k ≤ j := by
      rw [underlyingJacoGraph_adj_iff] at hji; rcases hji.2 with hdir | hdir
      · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree] at hdir
        exact hmin j hdir.2
      · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff] at hdir
        have hlt : (i.1 : ℕ) < (j.1 : ℕ) := hdir.1; change (k.1 : ℕ) ≤ (j.1 : ℕ); omega
    have h1 : (underlyingJacoGraph a n).dist v1 k ≤ (underlyingJacoGraph a n).dist v1 j :=
      dist_v1_mono a n hkj
    have h2 : (underlyingJacoGraph a n).dist v1 j ≤ q.length := SimpleGraph.dist_le q
    omega
  exact le_antisymm hle_succ hge_succ

/-! ### Shortest-Path Counts `numShortestPaths`, `psi`, Proposition 4.2, and Proposition 4.3 -/

/-- For all `u, v` and `d : ℕ`, the set of walks of length `d` from `u` to `v` in
`underlyingJacoGraph a n` is finite. -/
theorem walkSet_length_finite (a n : ℕ+) (u v : Set.Icc (1 : ℕ+) n) (d : ℕ) :
    {p : (underlyingJacoGraph a n).Walk u v | p.length = d}.Finite := by
  induction d generalizing u with
  | zero =>
    by_cases huv : u = v
    · subst huv; refine (Set.finite_singleton SimpleGraph.Walk.nil).subset fun p hp ↦ ?_
      cases p with | nil => rfl | cons _ _ => simp at hp
    · have hemp : {p : (underlyingJacoGraph a n).Walk u v | p.length = 0} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hp ↦ huv (p.eq_of_length_eq_zero hp)
      rw [hemp]; exact Set.finite_empty
  | succ d ih =>
    have hsub : {p : (underlyingJacoGraph a n).Walk u v | p.length = d + 1} ⊆
        ⋃ (w : Set.Icc (1 : ℕ+) n) (h : (underlyingJacoGraph a n).Adj u w),
          (SimpleGraph.Walk.cons h) '' {q : (underlyingJacoGraph a n).Walk w v | q.length = d} := by
      intro p hp; cases p with
      | nil => simp at hp
      | @cons _ w _ huw q =>
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
        exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨huw, ⟨q, hp, rfl⟩⟩⟩
    exact (Set.finite_iUnion fun w ↦ Set.finite_iUnion fun _ ↦ (ih w).image _).subset hsub

private lemma exists_append_of_mem_support {V : Type*} {G : SimpleGraph V} {u v z : V} :
    ∀ (p : G.Walk u v), z ∈ p.support →
      ∃ (p₁ : G.Walk u z) (p₂ : G.Walk z v), p = p₁.append p₂
  | .nil, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
    exact ⟨.nil, .nil, rfl⟩
  | .cons h q, hz => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz; rcases hz with rfl | hz
    · exact ⟨.nil, .cons h q, rfl⟩
    · obtain ⟨q₁, q₂, rfl⟩ := exists_append_of_mem_support q hz; exact ⟨.cons h q₁, q₂, rfl⟩

private def prefixGraphHom {m n : ℕ+} (hmn : m ≤ n) :
    underlyingJacoGraph 1 m →g underlyingJacoGraph 1 n where
  toFun x := ⟨x.1, one_le, le_trans (Set.mem_Icc.mp x.2).2 hmn⟩
  map_rel' {x y} hxy := by
    rw [underlyingJacoGraph_adj_iff] at hxy ⊢
    refine ⟨fun h ↦ hxy.1 (Subtype.ext (Subtype.ext (icc_val_eq_of_eq (n := n) h))), ?_⟩
    simpa [finiteJacoGraph_adj_iff] using hxy.2

private lemma prefixGraphHom_injective {m n : ℕ+} (hmn : m ≤ n) :
    Function.Injective (prefixGraphHom hmn) :=
  fun _ _ hxy ↦ Subtype.ext (Subtype.ext (icc_val_eq_of_eq (n := n) hxy))

private lemma walk_map_prefixGraphHom_injective_aux {m n : ℕ+} (hmn : m ≤ n) :
    ∀ (d : ℕ) {u w : Set.Icc (1 : ℕ+) m} (p q : (underlyingJacoGraph 1 m).Walk u w),
      p.length = d → q.length = d →
      p.map (prefixGraphHom hmn) = q.map (prefixGraphHom hmn) → p = q
  | 0, _, _, p, q, hp, hq, _ => SimpleGraph.Walk.eq_of_length_le_one (by omega) (by omega)
  | d + 1, _, _, p, q, hp, hq, hpq => by
    cases p with
    | nil => simp at hp
    | cons h₁ p₁ =>
      cases q with
      | nil => simp at hq
      | cons h₂ q₁ =>
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons.injEq] at hpq
        obtain ⟨hw, hrest⟩ := hpq
        have hw' := prefixGraphHom_injective hmn hw; subst hw'
        have hrest' : p₁.map (prefixGraphHom hmn) = q₁.map (prefixGraphHom hmn) := eq_of_heq hrest
        rw [walk_map_prefixGraphHom_injective_aux hmn d p₁ q₁ (by simpa using hp)
          (by simpa using hq) hrest']

private lemma exists_walk_map_prefixGraphHom {m n : ℕ+} (hmn : m ≤ n) :
    ∀ {u' w' : Set.Icc (1 : ℕ+) n} (p : (underlyingJacoGraph 1 n).Walk u' w')
      (hp : ∀ z ∈ p.support, (z.1 : ℕ) ≤ (m : ℕ)),
      ∃ p₀ : (underlyingJacoGraph 1 m).Walk
        ⟨u'.1, one_le, Subtype.coe_le_coe.mp (hp u' (by simp))⟩
        ⟨w'.1, one_le, Subtype.coe_le_coe.mp (hp w' (by simp))⟩,
        p₀.map (prefixGraphHom hmn) = p
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | u', _, @SimpleGraph.Walk.cons _ _ _ z _ hux q, hp => by
    let u₀ : Set.Icc (1 : ℕ+) m := ⟨u'.1, one_le, Subtype.coe_le_coe.mp (hp u' (by simp))⟩
    let z₀ : Set.Icc (1 : ℕ+) m := ⟨z.1, one_le, Subtype.coe_le_coe.mp (hp z (by simp))⟩
    have hux₀ : (underlyingJacoGraph 1 m).Adj u₀ z₀ := by
      rw [underlyingJacoGraph_adj_iff] at hux ⊢
      refine ⟨fun h ↦ hux.1 (Subtype.ext (Subtype.ext (icc_val_eq_of_eq (n := m) h))), ?_⟩
      simpa [finiteJacoGraph_adj_iff, u₀, z₀] using hux.2
    obtain ⟨q₀, hq₀⟩ := exists_walk_map_prefixGraphHom hmn q (fun y hy ↦ hp y (by simp [hy]))
    refine ⟨.cons hux₀ q₀, ?_⟩; simp only [SimpleGraph.Walk.map_cons, hq₀]; rfl

/-- The number of shortest paths from `v_1` to `v` in `J_n(1)` depends only on `v` and equals
`ψ(v)`: `numShortestPaths n v = psi v.1`. -/
theorem numShortestPaths_eq_psi (n : ℕ+) (v : Set.Icc (1 : ℕ+) n) :
    numShortestPaths n v = psi v.1 := by
  have hvn : v.1 ≤ n := (Set.mem_Icc.mp v.2).2
  let v1n : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
  let v1v : Set.Icc (1 : ℕ+) v.1 := ⟨1, le_rfl, one_le⟩
  let vv : Set.Icc (1 : ℕ+) v.1 := ⟨v.1, one_le, le_rfl⟩
  rw [numShortestPaths_def, psi_def, numShortestPaths_def]
  change Set.ncard {p : (underlyingJacoGraph 1 n).Walk v1n v |
      p.length = (underlyingJacoGraph 1 n).dist v1n v} =
    Set.ncard {p : (underlyingJacoGraph 1 v.1).Walk v1v vv |
      p.length = (underlyingJacoGraph 1 v.1).dist v1v vv}
  have hdist_eq : (underlyingJacoGraph 1 n).dist v1n v =
      (underlyingJacoGraph 1 v.1).dist v1v vv := by
    refine le_antisymm ?_ ?_
    · obtain ⟨p₀, hp₀⟩ := (underlyingJacoGraph_connected 1 v.1).exists_walk_length_eq_dist v1v vv
      exact (SimpleGraph.dist_le (p₀.map (prefixGraphHom hvn))).trans_eq
        ((SimpleGraph.Walk.length_map (prefixGraphHom hvn) p₀).trans hp₀)
    · rw [dist_v1_le_iff_le_lizSeq]
      exact (dist_v1_le_iff_le_lizSeq 1 n v ((underlyingJacoGraph 1 n).dist v1n v)).mp le_rfl
  have himg : (fun p : (underlyingJacoGraph 1 v.1).Walk v1v vv ↦ p.map (prefixGraphHom hvn)) ''
      {p | p.length = (underlyingJacoGraph 1 v.1).dist v1v vv} =
      {p | p.length = (underlyingJacoGraph 1 n).dist v1n v} := by
    ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨p₀, hp₀, rfl⟩
      exact (SimpleGraph.Walk.length_map (prefixGraphHom hvn) p₀).trans (hp₀.trans hdist_eq.symm)
    · intro hp; have hsupp : ∀ z ∈ p.support, (z.1 : ℕ) ≤ (v.1 : ℕ) := by
        intro z hz; by_contra hgt; obtain ⟨p₁, p₂, hp_eq⟩ := exists_append_of_mem_support p hz
        have hp_len : p.length = p₁.length + p₂.length := by
          rw [hp_eq, SimpleGraph.Walk.length_append]
        have hzv : z ≠ v := fun h ↦ hgt (by rw [h])
        have hp₂_pos : 1 ≤ p₂.length := by
          cases p₂ with | nil => exact (hzv rfl).elim | cons _ _ => simp
        have h1 : (underlyingJacoGraph 1 n).dist v1n v ≤ (underlyingJacoGraph 1 n).dist v1n z :=
          dist_v1_mono 1 n (show v ≤ z by change (v.1 : ℕ) ≤ (z.1 : ℕ); omega)
        have h2 : (underlyingJacoGraph 1 n).dist v1n z ≤ p₁.length := SimpleGraph.dist_le p₁; omega
      obtain ⟨p₀, hp₀⟩ := exists_walk_map_prefixGraphHom hvn p hsupp
      have hp₀_len : p₀.length = p.length :=
        (SimpleGraph.Walk.length_map (prefixGraphHom hvn) p₀).symm.trans
          (congrArg SimpleGraph.Walk.length hp₀)
      exact ⟨p₀, hp₀_len.trans (hp.trans hdist_eq), hp₀⟩
  exact (congrArg Set.ncard himg).symm.trans (Set.ncard_image_of_injective _ (fun p q h ↦
    walk_map_prefixGraphHom_injective_aux hvn p.length p q rfl
      ((SimpleGraph.Walk.length_map _ q).symm.trans
        ((congrArg SimpleGraph.Walk.length h).symm.trans (SimpleGraph.Walk.length_map _ p))) h))

/-- `ψ(v_1) = 1`. -/
@[simp]
theorem psi_one : psi 1 = 1 := by
  rw [psi_def, numShortestPaths_def]
  change Set.ncard {p : (underlyingJacoGraph 1 1).Walk ⟨1, le_rfl, one_le⟩ ⟨1, one_le, le_rfl⟩ |
    p.length = (underlyingJacoGraph 1 1).dist ⟨1, le_rfl, one_le⟩ ⟨1, one_le, le_rfl⟩} = 1
  have hdist : (underlyingJacoGraph 1 1).dist ⟨1, le_rfl, one_le⟩ ⟨1, one_le, le_rfl⟩ = 0 := by
    have hv : (⟨1, le_rfl, one_le⟩ : Set.Icc (1 : ℕ+) 1) = ⟨1, one_le, le_rfl⟩ := rfl
    rw [hv, SimpleGraph.dist_self]
  have hset : {p : (underlyingJacoGraph 1 1).Walk ⟨1, le_rfl, one_le⟩ ⟨1, one_le, le_rfl⟩ |
      p.length = (underlyingJacoGraph 1 1).dist ⟨1, le_rfl, one_le⟩ ⟨1, one_le, le_rfl⟩} =
      {SimpleGraph.Walk.nil} := by
    rw [hdist]; ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    cases p with | nil => simp | cons _ _ => simp
  rw [hset, Set.ncard_singleton]

/-- Every vertex `v_j` (`j : ℕ+`) has at least one shortest path from `v_1` in `J_j(1)`. -/
theorem psi_pos (j : ℕ+) : 1 ≤ psi j := by
  rw [psi_def, numShortestPaths_def]
  change 1 ≤ Set.ncard {p : (underlyingJacoGraph 1 j).Walk ⟨1, le_rfl, one_le⟩ ⟨j, one_le, le_rfl⟩ |
    p.length = (underlyingJacoGraph 1 j).dist ⟨1, le_rfl, one_le⟩ ⟨j, one_le, le_rfl⟩}
  obtain ⟨p, hp⟩ := (underlyingJacoGraph_connected 1 j).exists_walk_length_eq_dist
    ⟨1, le_rfl, one_le⟩ ⟨j, one_le, le_rfl⟩
  exact (Set.ncard_pos (walkSet_length_finite 1 j _ _ _)).mpr ⟨p, hp⟩

private lemma numShortestPaths_eq_sum_pred_neighbors {n : ℕ+} {v : Set.Icc (1 : ℕ+) n}
    (hv : 2 ≤ (v.1 : ℕ)) :
    let v1 : Set.Icc (1 : ℕ+) n := ⟨1, le_rfl, one_le⟩
    numShortestPaths n v =
      ∑ w ∈ Finset.univ.filter (fun w : Set.Icc (1 : ℕ+) n ↦
          (underlyingJacoGraph 1 n).Adj w v ∧
            (underlyingJacoGraph 1 n).dist v1 w + 1 = (underlyingJacoGraph 1 n).dist v1 v),
        numShortestPaths n w := by
  intro v1; let d := (underlyingJacoGraph 1 n).dist v1 v
  have hd_pos : 1 ≤ d :=
    (underlyingJacoGraph_connected 1 n).pos_dist_of_ne (u := v1) (v := v)
      (fun h ↦ by have hval : 1 = (v.1 : ℕ) := icc_val_eq_of_eq h; omega)
  let S_v := {p : (underlyingJacoGraph 1 n).Walk v1 v | p.length = d}
  classical
  let F := Finset.univ.filter fun w : Set.Icc (1 : ℕ+) n ↦
    (underlyingJacoGraph 1 n).Adj w v ∧ (underlyingJacoGraph 1 n).dist v1 w + 1 = d
  let T := Σ w : {w : Set.Icc (1 : ℕ+) n // w ∈ F},
    {q : (underlyingJacoGraph 1 n).Walk v1 w.1 | q.length = d - 1}
  let φ : T → S_v := fun ⟨⟨w, hw⟩, ⟨q, hq⟩⟩ ↦
    ⟨q.concat (Finset.mem_filter.mp hw).2.1, by
      change (q.concat _).length = d; rw [SimpleGraph.Walk.length_concat, hq]; omega⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w₁, hw₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨q₂, hq₂⟩⟩ h
      have hwalk : q₁.concat (Finset.mem_filter.mp hw₁).2.1 =
          q₂.concat (Finset.mem_filter.mp hw₂).2.1 := congrArg Subtype.val h
      have hrev := congrArg SimpleGraph.Walk.reverse hwalk
      simp only [SimpleGraph.Walk.reverse_concat] at hrev
      injection hrev with _ hw_eq _ hq_rev; subst hw_eq
      obtain rfl := SimpleGraph.Walk.reverse_injective (eq_of_heq hq_rev); rfl
    · rintro ⟨p, hp⟩
      obtain ⟨w, q, hwv, hp_eq, hq_len⟩ :=
        exists_concat_of_length_succ p (by change p.length = d at hp; omega : p.length = d - 1 + 1)
      have hdist_w : (underlyingJacoGraph 1 n).dist v1 w + 1 = d := by
        have hle1 : (underlyingJacoGraph 1 n).dist v1 w ≤ d - 1 :=
          (SimpleGraph.dist_le q).trans_eq hq_len
        have htri := (underlyingJacoGraph_connected 1 n).dist_triangle (u := v1) (v := w) (w := v)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwv] at htri
        change d ≤ (underlyingJacoGraph 1 n).dist v1 w + 1 at htri; omega
      exact ⟨⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hdist_w⟩⟩, ⟨q, hq_len⟩⟩,
        Subtype.ext hp_eq.symm⟩
  have hcard_S : S_v.ncard = Nat.card T := by
    rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  have hcard_T : Nat.card T =
      ∑ w ∈ F, {q : (underlyingJacoGraph 1 n).Walk v1 w | q.length = d - 1}.ncard := by
    rw [Nat.card_sigma]; simp_rw [Nat.card_coe_set_eq]
    exact (Finset.sum_subtype F (fun _ ↦ Iff.rfl)
      (fun w ↦ {q : (underlyingJacoGraph 1 n).Walk v1 w | q.length = d - 1}.ncard)).symm
  rw [numShortestPaths_def]; change S_v.ncard = _; rw [hcard_S, hcard_T]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hdist_w : (underlyingJacoGraph 1 n).dist v1 w = d - 1 := by
    have := (Finset.mem_filter.mp hw).2.2; omega
  rw [numShortestPaths_def]
  change {q : (underlyingJacoGraph 1 n).Walk v1 w | q.length = d - 1}.ncard =
    {q : (underlyingJacoGraph 1 n).Walk v1 w |
      q.length = (underlyingJacoGraph 1 n).dist v1 w}.ncard
  rw [hdist_w]

private lemma fib_sub_two_add_fib_sub_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.fib (m - 2) + Nat.fib (m - 1) = Nat.fib m := by
  have h := Nat.fib_add_one (n := m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at h; exact h.symm

private lemma fib_pred_lt_jacoSeq_one {m x : ℕ} (hm : 3 ≤ m) (hlo : Nat.fib m < x) :
    Nat.fib (m - 1) < jacoSeq 1 x := by
  by_contra hle
  have hfm_ge : 2 ≤ Nat.fib m := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono hm)
  have hsat := le_mul_jacoSeq_add (a := 1) (n := x) (by omega); rw [PNat.one_coe, one_mul] at hsat
  have hmono := (mul_add_jacoSeq_strictMono 1).monotone (by omega : jacoSeq 1 x ≤ Nat.fib (m - 1))
  rw [PNat.one_coe, one_mul, one_mul, jacoSeq_one_fib (by omega),
    show m - 1 - 1 = m - 2 by omega, add_comm (Nat.fib (m - 1)),
    fib_sub_two_add_fib_sub_one (m := m) (by omega)] at hmono; omega

private lemma two_le_sum_Icc_psi {l ft : ℕ+} (hlt : l < ft) :
    2 ≤ ∑ i ∈ Finset.Icc l ft, psi i := by
  have hsplit := Finset.add_sum_erase (Finset.Icc l ft) psi
    (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hlt⟩)
  have hsplit2 := Finset.add_sum_erase ((Finset.Icc l ft).erase l) psi
    (Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, Finset.mem_Icc.mpr ⟨le_of_lt hlt, le_rfl⟩⟩)
  have hp1 := psi_pos l; have hp2 := psi_pos ft; omega

private lemma greatestFib_pred_pos {x : ℕ} (hx : 2 ≤ x) :
    0 < Nat.fib (Nat.greatestFib (x - 1)) :=
  Nat.fib_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two
    (Nat.le_greatestFib.mpr (by rw [Nat.fib_two]; exact Nat.le_sub_one_of_lt hx)))

private lemma greatestFib_pred_spec {x : ℕ} (hx : 2 ≤ x) :
    2 ≤ Nat.greatestFib (x - 1) ∧
      Nat.fib (Nat.greatestFib (x - 1)) < x ∧
      x ≤ Nat.fib (Nat.greatestFib (x - 1) + 1) := by
  have hm2 : 2 ≤ Nat.greatestFib (x - 1) := Nat.le_greatestFib.mpr (by rw [Nat.fib_two]; omega)
  have hle := Nat.fib_greatestFib_le (x - 1); have hlt := Nat.lt_fib_greatestFib_add_one (x - 1)
  exact ⟨hm2, by omega, by omega⟩

private lemma greatestFib_pred_eq_of_fib_lt_le {m x : ℕ} (hm : 2 ≤ m)
    (hlo : Nat.fib m < x) (hhi : x ≤ Nat.fib (m + 1)) :
    Nat.greatestFib (x - 1) = m := by
  have hx1 : 1 ≤ x := by have := Nat.fib_pos.mpr (by omega : 0 < m); omega
  refine le_antisymm ?_ (Nat.le_greatestFib.mpr (by omega))
  rw [← Nat.lt_succ_iff, Nat.greatestFib_lt, Nat.succ_eq_add_one]; omega

private lemma dist_v1_eq_pred_iff {n : ℕ+} {m : ℕ} (hm3 : 2 < m) (w : Set.Icc (1 : ℕ+) n) :
    (underlyingJacoGraph 1 n).dist ⟨1, le_rfl, one_le⟩ w + 1 = m - 1 ↔
      Nat.fib (m - 1) < (w.1 : ℕ) ∧ (w.1 : ℕ) ≤ Nat.fib m := by
  constructor
  · intro hd
    have hle_m : (w.1 : ℕ) ≤ Nat.fib m := by
      have h1 := (dist_v1_le_iff_le_lizSeq 1 n w (m - 2)).mp (by omega)
      rwa [property_6_lizSeq_one_eq_fib, show m - 2 + 2 = m by omega] at h1
    have hgt_m1 : Nat.fib (m - 1) < (w.1 : ℕ) := by
      by_contra hle_m1
      have h1 := (dist_v1_le_iff_le_lizSeq 1 n w (m - 3)).mpr (by
        rw [property_6_lizSeq_one_eq_fib, show m - 3 + 2 = m - 1 by omega]; omega)
      change (underlyingJacoGraph 1 n).dist ⟨1, le_rfl, one_le⟩ w ≤ m - 3 at h1; omega
    exact ⟨hgt_m1, hle_m⟩
  · rintro ⟨hgt_m1, hle_m⟩
    have hd_w := dist_v1_eq_of_lizSeq_lt_le (a := 1) (n := n) (v := w) (m := m - 1) (by omega)
      (by rw [property_6_lizSeq_one_eq_fib]; exact hgt_m1)
      (by rw [property_6_lizSeq_one_eq_fib, show m - 1 + 1 = m by omega]; exact hle_m)
    change (underlyingJacoGraph 1 n).dist ⟨1, le_rfl, one_le⟩ w = m - 1 - 1 at hd_w; omega

/-- **Proposition 4.3 (repaired, `ψ` form)** (`main.tex:275-277`): unconditionally for every
`j ≥ 2`, `ψ(v_j) = ∑_{i = c_{1, j}}^{F_m} ψ(v_i)` where `m = Nat.greatestFib (j - 1)`. -/
theorem psi_eq_sum_Icc {j : ℕ+} (hj : 2 ≤ (j : ℕ)) :
    psi j =
      ∑ i ∈ Finset.Icc ⟨jacoSeq 1 j, one_le_jacoSeq j.pos⟩
        ⟨Nat.fib (Nat.greatestFib ((j : ℕ) - 1)),
          Nat.fib_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two
            (Nat.le_greatestFib.mpr (by rw [Nat.fib_two]; exact Nat.le_sub_one_of_lt hj)))⟩,
        psi i := by
  rw [psi_def]
  obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.greatestFib ((j : ℕ) - 1) := ⟨_, rfl⟩
  obtain ⟨hm2, hfm_lt, hj_le_fm1⟩ := hm_def ▸ greatestFib_pred_spec hj
  let l : ℕ+ := ⟨jacoSeq 1 j, one_le_jacoSeq j.pos⟩
  let ft : ℕ+ := ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩
  have hft_eq : (⟨Nat.fib (Nat.greatestFib ((j : ℕ) - 1)), greatestFib_pred_pos hj⟩ : ℕ+) = ft :=
    Subtype.ext (by change Nat.fib _ = Nat.fib m; rw [← hm_def])
  rw [hft_eq]; let v1 : Set.Icc (1 : ℕ+) j := ⟨1, le_rfl, one_le⟩
  let vj : Set.Icc (1 : ℕ+) j := ⟨j, one_le, le_rfl⟩
  have hdist_j : (underlyingJacoGraph 1 j).dist v1 vj = m - 1 :=
    dist_v1_eq_of_lizSeq_lt_le hm2 (by rwa [property_6_lizSeq_one_eq_fib])
      (by rwa [property_6_lizSeq_one_eq_fib])
  have hdist_w_iff : ∀ w : Set.Icc (1 : ℕ+) j,
      (underlyingJacoGraph 1 j).dist v1 w + 1 = m - 1 ↔
        (m = 2 ∧ (w.1 : ℕ) = 1) ∨
          (2 < m ∧ Nat.fib (m - 1) < (w.1 : ℕ) ∧ (w.1 : ℕ) ≤ Nat.fib m) := by
    intro w; rcases eq_or_lt_of_le hm2 with rfl | hm3
    · constructor
      · intro hd; have hw1 : (underlyingJacoGraph 1 j).dist v1 w = 0 := by omega
        have hw_eq := ((underlyingJacoGraph_connected 1 j).dist_eq_zero_iff).mp hw1
        have hval : 1 = (w.1 : ℕ) := icc_val_eq_of_eq hw_eq; exact .inl ⟨rfl, hval.symm⟩
      · rintro (⟨_, hw1⟩ | ⟨hlt, _⟩)
        · have hw_eq : v1 = w := Subtype.ext (Subtype.ext hw1.symm)
          rw [← hw_eq, SimpleGraph.dist_self]
        · omega
    · constructor
      · intro hd; exact .inr ⟨hm3, (dist_v1_eq_pred_iff hm3 w).mp hd⟩
      · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
        · omega
        · exact (dist_v1_eq_pred_iff hm3 w).mpr h
  have hpred_iff : ∀ w : Set.Icc (1 : ℕ+) j,
      ((underlyingJacoGraph 1 j).Adj w vj ∧
        (underlyingJacoGraph 1 j).dist v1 w + 1 = (underlyingJacoGraph 1 j).dist v1 vj) ↔
        (l : ℕ) ≤ (w.1 : ℕ) ∧ (w.1 : ℕ) ≤ (ft : ℕ) := by
    intro w; rw [hdist_j, hdist_w_iff]; constructor
    · rintro ⟨hadj, hcase⟩
      have hle_m : (w.1 : ℕ) ≤ Nat.fib m := by
        rcases hcase with ⟨rfl, hw1⟩ | ⟨_, _, hle⟩
        · rw [Nat.fib_two]; omega
        · exact hle
      have hw_lt_j : (w.1 : ℕ) < (j : ℕ) := lt_of_le_of_lt hle_m hfm_lt
      rw [underlyingJacoGraph_adj_iff] at hadj; rcases hadj.2 with hdir | hdir
      · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree,
          infOutDegree_one_eq_jacoSeq] at hdir
        exact ⟨jacoSeq_le_of_le_mul_add (a := 1) hj hw_lt_j
          (by rw [PNat.one_coe, one_mul]; exact hdir.2), hle_m⟩
      · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff] at hdir
        have hlt : (j : ℕ) < (w.1 : ℕ) := hdir.1; omega
    · rintro ⟨hlw, hwf⟩; refine ⟨?_, ?_⟩
      · have hw_lt_j : (w.1 : ℕ) < (j : ℕ) := lt_of_le_of_lt hwf hfm_lt
        rw [underlyingJacoGraph_adj_iff]; refine ⟨fun h ↦ ?_, .inl ?_⟩
        · have hval : (w.1 : ℕ) = (j : ℕ) := icc_val_eq_of_eq h; omega
        · rw [finiteJacoGraph_adj_iff, infiniteJacoGraph_adj_iff_le_add_infOutDegree,
            infOutDegree_one_eq_jacoSeq]
          have hsat := le_mul_jacoSeq_add (a := 1) hj; rw [PNat.one_coe, one_mul] at hsat
          have hmono := (mul_add_jacoSeq_strictMono 1).monotone hlw
          rw [PNat.one_coe, one_mul, one_mul] at hmono; exact ⟨hw_lt_j, hsat.trans hmono⟩
      · rcases eq_or_lt_of_le hm2 with rfl | hm3
        · have hwf2 : (w.1 : ℕ) ≤ 1 := by
            change (w.1 : ℕ) ≤ Nat.fib 2 at hwf; rw [Nat.fib_two] at hwf; exact hwf
          exact .inl ⟨rfl, by have := w.1.pos; omega⟩
        · exact .inr ⟨hm3, lt_of_lt_of_le (fib_pred_lt_jacoSeq_one hm3 hfm_lt) hlw, hwf⟩
  rw [numShortestPaths_eq_sum_pred_neighbors (v := vj) hj]
  refine Finset.sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
  · intro w hw; obtain ⟨hlw, hwf⟩ := (hpred_iff w).mp (Finset.mem_filter.mp hw).2
    exact Finset.mem_Icc.mpr ⟨Subtype.coe_le_coe.mp hlw, Subtype.coe_le_coe.mp hwf⟩
  · intro _ _ _ _ huw; exact Subtype.ext huw
  · intro i hi; obtain ⟨hli, hif⟩ := Finset.mem_Icc.mp hi
    let w : Set.Icc (1 : ℕ+) j :=
      ⟨i, one_le, le_trans hif (Subtype.coe_le_coe.mp (le_of_lt hfm_lt))⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpred_iff w).mpr ⟨hli, hif⟩⟩, rfl⟩
  · intro w _; exact numShortestPaths_eq_psi j w

/-- **Proposition 4.3 (repaired, finite graph form)** (`main.tex:275-277`): unconditionally for
every `v_j` (`2 ≤ j ≤ n`) in `J_n(1)`, `numShortestPaths n j = ∑_{i = c_{1, j}}^{f_t} ψ(v_i)`
where `f_t` is the largest Fibonacci number `< j`. -/
theorem numShortestPaths_eq_sum_Icc {n : ℕ+} {j : Set.Icc (1 : ℕ+) n} (hj : 2 ≤ (j.1 : ℕ)) :
    numShortestPaths n j =
      ∑ i ∈ Finset.Icc ⟨jacoSeq 1 j.1, one_le_jacoSeq j.1.pos⟩
        ⟨Nat.fib (Nat.greatestFib ((j.1 : ℕ) - 1)),
          Nat.fib_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two
            (Nat.le_greatestFib.mpr (by rw [Nat.fib_two]; exact Nat.le_sub_one_of_lt hj)))⟩,
        psi i := by
  rw [numShortestPaths_eq_psi]; exact psi_eq_sum_Icc hj

private lemma psi_eq_sum_Icc_of_greatestFib {j : ℕ+} (hj : 2 ≤ (j : ℕ)) {m : ℕ}
    (hm : Nat.greatestFib ((j : ℕ) - 1) = m) (hm_pos : 0 < Nat.fib m) :
    psi j = ∑ i ∈ Finset.Icc ⟨jacoSeq 1 j, one_le_jacoSeq j.pos⟩ ⟨Nat.fib m, hm_pos⟩, psi i := by
  have h := psi_eq_sum_Icc hj
  have hft : (⟨Nat.fib (Nat.greatestFib ((j : ℕ) - 1)), greatestFib_pred_pos hj⟩ : ℕ+) =
      ⟨Nat.fib m, hm_pos⟩ := Subtype.ext (congrArg Nat.fib hm)
  rwa [hft] at h

/-- **Proposition 4.3 (criterion for multiple summands)** (`main.tex:275-277`): for `j ≥ 2`,
`d^+(v_j) ∉ 𝔽` holds if and only if `c_{1, j} < F_{greatestFib (j - 1)}`. -/
theorem jacoSeq_one_not_mem_range_fib_iff {j : ℕ+} (hj : 2 ≤ (j : ℕ)) :
    infOutDegree 1 j ∉ Set.range Nat.fib ↔
      jacoSeq 1 j < Nat.fib (Nat.greatestFib ((j : ℕ) - 1)) := by
  rw [infOutDegree_one_eq_jacoSeq]
  obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.greatestFib ((j : ℕ) - 1) := ⟨_, rfl⟩
  rw [← hm_def]; obtain ⟨hm2, hfm_lt, hj_le_fm1⟩ := hm_def ▸ greatestFib_pred_spec hj
  have hc_le : jacoSeq 1 j ≤ Nat.fib m := by
    refine jacoSeq_le_of_le_mul_add (a := 1) hj hfm_lt ?_
    rw [PNat.one_coe, one_mul, jacoSeq_one_fib hm2, add_comm, ← Nat.fib_add_one (by omega)]
    exact hj_le_fm1
  constructor
  · intro hnot; exact lt_of_le_of_ne hc_le fun heq ↦ hnot ⟨m, heq.symm⟩
  · rintro hlt ⟨r, hr⟩
    rcases eq_or_lt_of_le hm2 with rfl | hm3
    · have hc1 : 1 ≤ jacoSeq 1 j := one_le_jacoSeq j.pos; rw [Nat.fib_two] at hlt; omega
    · have hfm1_lt := fib_pred_lt_jacoSeq_one hm3 hfm_lt; rw [← hr] at hfm1_lt hlt
      have hr_gt : m - 1 < r := by
        by_contra hle_r; have := Nat.fib_mono (show r ≤ m - 1 by omega); omega
      have hr_lt : r < m := by
        by_contra hge_r; have := Nat.fib_mono (show m ≤ r by omega); omega
      omega

private theorem psi_eq_one_iff_mem_range_fib :
    ∀ (k : ℕ) (j : ℕ+), (j : ℕ) = k →
      (psi j = 1 ↔ infOutDegree 1 j ∈ Set.range Nat.fib)
  | 0, j, hj => by have := j.pos; omega
  | 1, j, hj => by
    obtain rfl : j = 1 := Subtype.ext hj
    rw [psi_one, infOutDegree_one_eq_jacoSeq, PNat.one_coe, jacoSeq_one]
    exact iff_of_true rfl ⟨1, rfl⟩
  | k + 2, j, hj => by
    have hj2 : 2 ≤ (j : ℕ) := by omega
    obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.greatestFib ((j : ℕ) - 1) := ⟨_, rfl⟩
    obtain ⟨hm2, hfm_lt, hj_le_fm1⟩ := hm_def ▸ greatestFib_pred_spec hj2
    let l : ℕ+ := ⟨jacoSeq 1 j, one_le_jacoSeq j.pos⟩
    let ft : ℕ+ := ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩
    have hl_le_ft : l ≤ ft := by
      refine Subtype.coe_le_coe.mp (jacoSeq_le_of_le_mul_add (a := 1) hj2 hfm_lt ?_)
      rw [PNat.one_coe, one_mul, jacoSeq_one_fib hm2, add_comm, ← Nat.fib_add_one (by omega)]
      exact hj_le_fm1
    have hsum : psi j = ∑ i ∈ Finset.Icc l ft, psi i :=
      psi_eq_sum_Icc_of_greatestFib hj2 hm_def.symm ft.pos
    have hnot_iff := jacoSeq_one_not_mem_range_fib_iff hj2; rw [← hm_def] at hnot_iff
    constructor
    · intro hpsi1; by_contra hnot
      have h2 := two_le_sum_Icc_psi (show l < ft from hnot_iff.mp hnot); omega
    · intro hmem
      have hnot_lt : ¬ jacoSeq 1 j < Nat.fib m := fun hlt ↦ hnot_iff.mpr hlt hmem
      have hl_eq_ft : l = ft := Subtype.ext (le_antisymm hl_le_ft
        (by change Nat.fib m ≤ jacoSeq 1 j; omega))
      rw [hsum, hl_eq_ft, Finset.Icc_self, Finset.sum_singleton]
      exact (psi_eq_one_iff_mem_range_fib (ft : ℕ) ft rfl).mpr (by
        rw [infOutDegree_one_eq_jacoSeq]
        change jacoSeq 1 (Nat.fib m) ∈ Set.range Nat.fib
        rw [jacoSeq_one_fib hm2]; exact ⟨m - 1, rfl⟩)
termination_by k _ _ => k
decreasing_by
  change Nat.fib m < k + 2; omega

/-- **Proposition 4.2** (`main.tex:267-269`): for every vertex `v_j` (`1 ≤ j ≤ n`) in `J_n(1)`,
the shortest path between `v_1` and `v_j` is unique if and only if `d^+(v_j) ∈ 𝔽`. -/
theorem proposition_4_2_unique_shortest_path_iff (n : ℕ+) (j : Set.Icc (1 : ℕ+) n) :
    numShortestPaths n j = 1 ↔ infOutDegree 1 j.1 ∈ Set.range Nat.fib := by
  rw [numShortestPaths_eq_psi]; exact psi_eq_one_iff_mem_range_fib (j.1 : ℕ) j.1 rfl

/-! ### Proposition 4.4 — Unconditional Proof (`main.tex:282-289`) -/

/-- Inside a single Fibonacci interval `F_m < u < F_{m + 1}` (`m ≥ 2`), `ψ(v_u) = ψ(v_{u + 1})`
holds if and only if `c_{1, u} = c_{1, u + 1}`. -/
theorem psi_eq_succ_iff_jacoSeq_eq {m u : ℕ} (hm : 2 ≤ m)
    (hlo : Nat.fib m < u) (hhi : u < Nat.fib (m + 1)) :
    psi ⟨u, by have := Nat.fib_pos.mpr (by omega : 0 < m); omega⟩ =
      psi ⟨u + 1, Nat.succ_pos u⟩ ↔
      jacoSeq 1 u = jacoSeq 1 (u + 1) := by
  have hu2 : 2 ≤ u := by
    have hfm : Nat.fib 2 ≤ Nat.fib m := Nat.fib_mono hm; rw [Nat.fib_two] at hfm; omega
  have hgf_u : Nat.greatestFib (u - 1) = m := greatestFib_pred_eq_of_fib_lt_le hm hlo (by omega)
  have hgf_u1 : Nat.greatestFib ((u + 1) - 1) = m :=
    greatestFib_pred_eq_of_fib_lt_le hm (by omega) (by omega)
  let ju : ℕ+ := ⟨u, by omega⟩; let ju1 : ℕ+ := ⟨u + 1, Nat.succ_pos u⟩
  let lu : ℕ+ := ⟨jacoSeq 1 u, one_le_jacoSeq (by omega)⟩
  let lu1 : ℕ+ := ⟨jacoSeq 1 (u + 1), one_le_jacoSeq (by omega)⟩
  let ft : ℕ+ := ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩
  have hsum_u : psi ju = ∑ i ∈ Finset.Icc lu ft, psi i :=
    psi_eq_sum_Icc_of_greatestFib (j := ju) hu2 hgf_u ft.pos
  have hsum_u1 : psi ju1 = ∑ i ∈ Finset.Icc lu1 ft, psi i :=
    psi_eq_sum_Icc_of_greatestFib (j := ju1) (by change 2 ≤ u + 1; omega) hgf_u1 ft.pos
  have hlu1_le : lu1 ≤ ft := by
    refine Subtype.coe_le_coe.mp (jacoSeq_le_of_le_mul_add (a := 1) (n := u + 1) (by omega)
      (by change Nat.fib m < u + 1; omega) ?_)
    change u + 1 ≤ 1 * Nat.fib m + jacoSeq 1 (Nat.fib m)
    rw [one_mul, jacoSeq_one_fib hm, add_comm (Nat.fib m), ← Nat.fib_add_one (n := m) (by omega)]
    omega
  rcases jacoSeq_succ_eq_or_add_one 1 u with heq | hsucc
  · exact ⟨fun _ ↦ heq.symm, fun _ ↦ by
      have hlu_eq : lu = lu1 := Subtype.ext heq.symm; rw [hsum_u, hsum_u1, hlu_eq]⟩
  · have hlu1_eq : lu1 = lu + 1 := Subtype.ext hsucc
    have hlt_lu : lu < lu1 := by
      change (lu : ℕ) < (lu1 : ℕ); rw [hlu1_eq]; change (lu : ℕ) < (lu : ℕ) + 1; omega
    have hsplit : Finset.Icc lu ft = insert lu (Finset.Icc lu1 ft) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact .inl rfl
        · exact .inr ⟨show (lu1 : ℕ) ≤ (x : ℕ) by
            rw [show (lu1 : ℕ) = (lu : ℕ) + 1 from hsucc]; exact hgt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, le_trans (le_of_lt hlt_lu) hlu1_le⟩
        · exact ⟨le_trans (le_of_lt hlt_lu) h1, h2⟩
    have hnot_mem : lu ∉ Finset.Icc lu1 ft := by
      simp only [Finset.mem_Icc, not_and_or]; exact .inl (not_le.mpr hlt_lu)
    rw [hsum_u, hsum_u1, hsplit, Finset.sum_insert hnot_mem]
    have hpos_lu := psi_pos lu; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- Boundary value `c_{1, F_m + 1} = F_{m - 1} + 1` for all `m ≥ 3`. -/
theorem jacoSeq_one_fib_add_one {m : ℕ} (hm : 3 ≤ m) :
    jacoSeq 1 (Nat.fib m + 1) = Nat.fib (m - 1) + 1 := by
  have hle : jacoSeq 1 (Nat.fib m + 1) ≤ Nat.fib (m - 1) + 1 := by
    have hstep := jacoSeq_succ_eq_or_add_one 1 (Nat.fib m)
    rw [jacoSeq_one_fib (by omega)] at hstep; omega
  have hge : Nat.fib (m - 1) + 1 ≤ jacoSeq 1 (Nat.fib m + 1) := by
    have h1 := fib_pred_lt_jacoSeq_one hm (by omega : Nat.fib m < Nat.fib m + 1); omega
  exact le_antisymm hle hge

/-- Boundary value `c_{1, F_m + 2} = F_{m - 1} + 1` for all `m ≥ 4`. -/
theorem jacoSeq_one_fib_add_two {m : ℕ} (hm : 4 ≤ m) :
    jacoSeq 1 (Nat.fib m + 2) = Nat.fib (m - 1) + 1 := by
  have hge : Nat.fib (m - 1) + 1 ≤ jacoSeq 1 (Nat.fib m + 2) := by
    rw [← jacoSeq_one_fib_add_one (by omega : 3 ≤ m)]; exact jacoSeq_mono 1 (by omega)
  have hle : jacoSeq 1 (Nat.fib m + 2) ≤ Nat.fib (m - 1) + 1 := by
    have hprev := jacoSeq_one_fib_add_one (by omega : 3 ≤ m - 1)
    rw [show m - 1 - 1 = m - 2 by omega] at hprev
    have hfm := fib_sub_two_add_fib_sub_one (m := m) (by omega : 2 ≤ m)
    refine jacoSeq_le_of_le_mul_add (a := 1) (by omega) (by omega) ?_
    rw [PNat.one_coe, one_mul, hprev]; omega
  exact le_antisymm hle hge

/-- At every Fibonacci number `F_m` (`m ≥ 2`), `ψ(v_{F_m}) = 1`. -/
theorem psi_fib {m : ℕ} (hm : 2 ≤ m) :
    psi ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩ = 1 := by
  let j : ℕ+ := ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩
  rw [← numShortestPaths_eq_psi j ⟨j, one_le, le_rfl⟩, proposition_4_2_unique_shortest_path_iff,
    infOutDegree_one_eq_jacoSeq]
  change jacoSeq 1 (Nat.fib m) ∈ Set.range Nat.fib; rw [jacoSeq_one_fib hm]; exact ⟨m - 1, rfl⟩

/-- For every `m ≥ 5`, `ψ(v_{F_m + 1}) ≥ 2`. -/
theorem two_le_psi_fib_add_one {m : ℕ} (hm : 5 ≤ m) :
    2 ≤ psi ⟨Nat.fib m + 1, Nat.succ_pos _⟩ := by
  let j : ℕ+ := ⟨Nat.fib m + 1, Nat.succ_pos _⟩
  have hfm_ge : 5 ≤ Nat.fib m := (by decide : 5 ≤ Nat.fib 5).trans (Nat.fib_mono hm)
  have hgf : Nat.greatestFib ((j : ℕ) - 1) = m := by
    change Nat.greatestFib (Nat.fib m + 1 - 1) = m
    rw [Nat.add_sub_cancel]; exact Nat.greatestFib_fib (by omega)
  let l : ℕ+ := ⟨jacoSeq 1 j, one_le_jacoSeq j.pos⟩
  let ft : ℕ+ := ⟨Nat.fib m, Nat.fib_pos.mpr (by omega)⟩
  have hsum : psi j = ∑ i ∈ Finset.Icc l ft, psi i :=
    psi_eq_sum_Icc_of_greatestFib (j := j) (by change 2 ≤ Nat.fib m + 1; omega) hgf ft.pos
  have hl_val : (l : ℕ) = Nat.fib (m - 1) + 1 := jacoSeq_one_fib_add_one (by omega)
  have hfm2_ge : 2 ≤ Nat.fib (m - 2) :=
    (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega : 3 ≤ m - 2))
  have hfm_eq := fib_sub_two_add_fib_sub_one (m := m) (by omega : 2 ≤ m)
  have hlt : l < ft := by
    change (l : ℕ) < (ft : ℕ); rw [hl_val]; change Nat.fib (m - 1) + 1 < Nat.fib m; omega
  have h2 := two_le_sum_Icc_psi hlt; change 2 ≤ psi j; omega

/-- **Proposition 4.4** (`main.tex:282-284`, conjectured in source, proved unconditionally here):
for every `k ≥ 7`, `d^+(v_{k - 1}) ≠ d^+(v_k) ≠ d^+(v_{k + 1})` if and only if
`ψ(v_{k - 1}) ≠ ψ(v_k) ≠ ψ(v_{k + 1})`. -/
theorem proposition_4_4_nonRepetitive_iff {k : ℕ+} (hk : 7 ≤ (k : ℕ)) :
    (infOutDegree 1 ⟨(k : ℕ) - 1, by omega⟩ ≠ infOutDegree 1 k ∧
      infOutDegree 1 k ≠ infOutDegree 1 (k + 1)) ↔
    (psi ⟨(k : ℕ) - 1, by omega⟩ ≠ psi k ∧ psi k ≠ psi (k + 1)) := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = Nat.greatestFib ((k : ℕ) - 1) := ⟨_, rfl⟩
  obtain ⟨_, hfm_lt, hk_le_fm1⟩ := hm_def ▸ greatestFib_pred_spec (by omega : 2 ≤ (k : ℕ))
  have hm5 : 5 ≤ m := hm_def ▸ Nat.le_greatestFib.mpr (by rw [show Nat.fib 5 = 5 from rfl]; omega)
  have hfm1_ge : 3 ≤ Nat.fib (m - 1) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega : 4 ≤ m - 1))
  have hfm1_eq := fib_sub_two_add_fib_sub_one (m := m + 1) (by omega)
  rw [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega] at hfm1_eq
  let kPred : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt (by omega : 1 < (k : ℕ))⟩
  change (infOutDegree 1 kPred ≠ infOutDegree 1 k ∧ infOutDegree 1 k ≠ infOutDegree 1 (k + 1)) ↔
    (psi kPred ≠ psi k ∧ psi k ≠ psi (k + 1))
  rw [infOutDegree_one_eq_jacoSeq kPred, infOutDegree_one_eq_jacoSeq k,
    infOutDegree_one_eq_jacoSeq (k + 1), PNat.add_coe, PNat.one_coe]
  change (jacoSeq 1 ((k : ℕ) - 1) ≠ jacoSeq 1 (k : ℕ) ∧
      jacoSeq 1 (k : ℕ) ≠ jacoSeq 1 ((k : ℕ) + 1)) ↔
    (psi kPred ≠ psi k ∧ psi k ≠ psi (k + 1))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hfm_lt) with hk_start | hk_gt_start
  · have hk_eq : (k : ℕ) = Nat.fib m + 1 := hk_start.symm
    have hjaco_eq : jacoSeq 1 (k : ℕ) = jacoSeq 1 ((k : ℕ) + 1) := by
      rw [hk_eq, jacoSeq_one_fib_add_one (by omega), jacoSeq_one_fib_add_two (by omega)]
    have hpsi_eq : psi k = psi (k + 1) := by
      have hsame := (psi_eq_succ_iff_jacoSeq_eq (m := m) (u := (k : ℕ)) (by omega)
        hfm_lt (by omega)).mpr hjaco_eq
      rwa [(Subtype.ext rfl : (⟨(k : ℕ), by omega⟩ : ℕ+) = k),
        (Subtype.ext rfl : (⟨(k : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) = (k + 1 : ℕ+))] at hsame
    exact iff_of_false (fun h ↦ h.2 hjaco_eq) (fun h ↦ h.2 hpsi_eq)
  · have hsame1 := psi_eq_succ_iff_jacoSeq_eq (m := m) (u := (k : ℕ) - 1) (by omega)
      (by omega) (by omega)
    rw [(Subtype.ext rfl : (⟨(k : ℕ) - 1, by omega⟩ : ℕ+) = kPred),
      (Subtype.ext (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega) :
        (⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k),
      show (k : ℕ) - 1 + 1 = (k : ℕ) by omega] at hsame1
    rcases eq_or_lt_of_le hk_le_fm1 with hk_end | hk_mid
    · have hjaco_ne : jacoSeq 1 (k : ℕ) ≠ jacoSeq 1 ((k : ℕ) + 1) := by
        rw [hk_end, jacoSeq_one_fib (by omega), jacoSeq_one_fib_add_one (by omega)]; omega
      have hpsi_ne : psi k ≠ psi (k + 1) := by
        let fm1 : ℕ+ := ⟨Nat.fib (m + 1), Nat.fib_pos.mpr (by omega)⟩
        let fm1_succ : ℕ+ := ⟨Nat.fib (m + 1) + 1, Nat.succ_pos _⟩
        rw [(Subtype.ext (by change (k : ℕ) + 1 = Nat.fib (m + 1) + 1; omega) :
          (k + 1 : ℕ+) = fm1_succ), (Subtype.ext hk_end : k = fm1), psi_fib (by omega)]
        have h2 : 2 ≤ psi fm1_succ := two_le_psi_fib_add_one (m := m + 1) (by omega); omega
      exact ⟨fun h ↦ ⟨fun hpsi ↦ h.1 (hsame1.mp hpsi), hpsi_ne⟩,
        fun h ↦ ⟨fun hjaco ↦ h.1 (hsame1.mpr hjaco), hjaco_ne⟩⟩
    · have hsame2 := psi_eq_succ_iff_jacoSeq_eq (m := m) (u := (k : ℕ)) (by omega)
        hfm_lt hk_mid
      rw [(Subtype.ext rfl : (⟨(k : ℕ), by omega⟩ : ℕ+) = k),
        (Subtype.ext rfl : (⟨(k : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) = (k + 1 : ℕ+))] at hsame2
      exact and_congr hsame1.symm.not hsame2.symm.not

end Papers.arxiv_1404_1714
