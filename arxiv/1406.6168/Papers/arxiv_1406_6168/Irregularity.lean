module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Total Irregularity and
   $f_t$-Irregularity of Linear Jaco Graphs", arXiv:1406.6168 (submitted 2014-06-24; revised
   2016-01-12), https://arxiv.org/abs/1406.6168. Original paper copyright (c) 2014-2016 Johan Kok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Data.Nat.Fib.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Total Irregularity, Fibonacci Weight Irregularity, and Signed Fibonacci Irregularity

This module formalizes the general vertex-weight irregularity framework and the graph-theoretic
irregularity invariants studied in Sections 1, 3, 3.1, and 4 of Johan Kok, *"Total Irregularity
and $f_t$-Irregularity of Linear Jaco Graphs"* (`arXiv:1406.6168`, staged revision updated
`2016-01-12`):

1. **General vertex-weight total irregularity** (`totalWeightIrregularity`): half the double sum of
   pairwise absolute differences $|w(u) - w(v)|$ for $w : V \to \mathbb{Z}$ on a finite type $V$,
   with ordered-index reductions on `Fin n`, `Fin (n + 1)` recursion, disjoint-sum identities, and
   the gap-guarded single-vertex update identity `cast_totalWeightIrregularity_update_add_of_gap`.
2. **Total irregularity** (`totalIrregularity`): Abdo–Dimitrov total irregularity
   $\mathrm{irr}_t(G) = \frac{1}{2} \sum_{u, v \in V(G)} |d_G(u) - d_G(v)|$, vanishing
   characterization by `SimpleGraph.IsRegular`, parity of odd-degree vertices
   (`even_card_odd_degree`), and disjoint-sum identities including the Abdo–Dimitrov superadditivity
   bound (`add_totalIrregularity_le_sum`).
3. **Fibonacci weight, $f_t$-irregularity, and $f$-regularity** (`fibWeight`,
   `fibTotalIrregularity`, `IsFibRegular`): vertex Fibonacci weights $f_{d_G(v)}$, vanishing
   characterization, classification of connected non-regular $f$-regular graphs as path graphs
   $P_n$ for $n \ge 3$ (`connected_nonregular_isFibRegular_iff_iso_pathGraph`), and closed-form
   formulas for stars $S_{1,n}$ and complete bipartite graphs $K_{n,m}$ ($m \le n$).
4. **Signed $\pm$-Fibonacci irregularity** (`signedFibWeight`, `signedFibTotalIrregularity`):
   parity-signed Fibonacci vertex weights, vanishing on regular graphs and cycle graphs $C_n$
   (`cycleGraph_irregularities_eq_zero`), and the exact formula $4(n - 2)$ on path graphs $P_n$
   for $n \ge 2$ (`signedFibTotalIrregularity_pathGraph`).

## Main declarations

- `totalWeightIrregularity`, `two_mul_totalWeightIrregularity`,
  `totalWeightIrregularity_eq_zero_iff`, `totalWeightIrregularity_fin_eq`,
  `totalWeightIrregularity_fin_Ico_eq`, `totalWeightIrregularity_fin_succ`,
  `totalWeightIrregularity_sum`, `totalWeightIrregularity_sum_self`,
  `cast_totalWeightIrregularity_update_add_of_gap`.
- `totalIrregularity`, `totalIrregularity_eq_zero_iff_isRegular`, `even_card_odd_degree`,
  `totalIrregularity_sum`, `add_totalIrregularity_le_sum`, `totalIrregularity_sum_self`.
- `fibWeight`, `fibTotalIrregularity`, `IsFibRegular`,
  `fibTotalIrregularity_eq_zero_iff_isFibRegular`, `isFibRegular_pathGraph`,
  `not_isRegular_pathGraph`, `connected_nonregular_isFibRegular_iff_iso_pathGraph`,
  `fibTotalIrregularity_starGraph`, `fibTotalIrregularity_completeBipartiteGraph`.
- `signedFibWeight`, `signedFibTotalIrregularity`,
  `signedFibTotalIrregularity_eq_zero_of_isRegular`, `isRegular_cycleGraph`,
  `cycleGraph_irregularities_eq_zero`, `signedFibTotalIrregularity_pathGraph`,
  `cast_signedFibTotalIrregularity_pathGraph`.

## Source correspondence

- Abstract & Section 1 (`main.tex`, lines 40–48): definition of $\mathrm{irr}_t(G)$,
  upper-triangular index forms on $v_1, \dots, v_n$, vanishing on $1$-vertex and regular graphs,
  and even cardinality of odd-degree vertices (`totalIrregularity`, `totalIrregularity_fin_eq`,
  `totalIrregularity_fin_Ico_eq`, `even_card_odd_degree`).
- Section 3 (`main.tex`, lines 106–110): Fibonacci weight $f_{d(v)}$, total fibonaccian irregularity
  $\mathrm{firr}_t(G)$, $f$-regularity, uniqueness of $P_n$ ($n \ge 3$) among connected non-regular
  $f$-regular graphs, $\mathrm{firr}_t(S_{1,n}) = n(f_n - 1)$, and
  $\mathrm{firr}_t(K_{n,m}) = nm(f_n - f_m)$ for $n \ge m$.
- Section 3.1 (`main.tex`, lines 156–157, 164, 239): disjoint-union decomposition, Abdo–Dimitrov
  superadditivity $\mathrm{irr}_t(G \cup H) \ge \mathrm{irr}_t(G) + \mathrm{irr}_t(H)$, and the
  self-union identities $\mathrm{irr}_t(G \cup G) = 4\,\mathrm{irr}_t(G)$ and
  $\mathrm{firr}_t(G \cup G) = 4\,\mathrm{firr}_t(G)$.
- Section 4 (`main.tex`, lines 266–272): $\pm$-Fibonacci weights $f_i^\pm$, total $\pm$-Fibonacci
  irregularity $\mathrm{firr}_t^\pm(G)$, $\mathrm{firr}_t^\pm(P_n) = 4(n - 2)$ ($n \ge 2$), and
  $\mathrm{firr}_t^\pm(C_n) = \mathrm{firr}_t(C_n) = \mathrm{irr}_t(C_n) = 0$.
-/

public section

open scoped Finset

namespace Papers.arxiv_1406_6168

/-! ### 1. General Vertex-Weight Total Irregularity -/

private lemma natAbs_sub_symm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

private lemma sum_fin_natAbs_sub_eq_two_mul {n : ℕ} (w : Fin n → ℤ) :
    ∑ i : Fin n, ∑ j : Fin n, (w i - w j).natAbs =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (w i - w j).natAbs := by
  have hpart : ∀ i : Fin n, ∑ j : Fin n, (w i - w j).natAbs =
      ∑ j ∈ Finset.Iio i, (w i - w j).natAbs + ∑ j ∈ Finset.Ioi i, (w i - w j).natAbs := fun i ↦ by
    have h1 : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
      (Finset.insert_erase (Finset.mem_univ i)).symm
    have h2 : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, ne_iff_lt_or_gt, or_comm]
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
        lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
    rw [h1, Finset.sum_insert (Finset.notMem_erase i _), sub_self, Int.natAbs_zero, zero_add, h2,
      Finset.sum_union hdisj]
  simp_rw [hpart, Finset.sum_add_distrib, two_mul]; congr 1
  calc ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (w i - w j).natAbs
      = ∑ i : Fin n, ∑ j : Fin n, if j < i then (w i - w j).natAbs else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then (w j - w i).natAbs else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [natAbs_sub_symm]
    _ = ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, (w j - w i).natAbs :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

section General
variable {V : Type*} [Fintype V]

/-- The **total weight irregularity** of an integer-valued vertex weight `w : V → ℤ` on a finite
type `V`, defined as $\frac{1}{2} \sum_{u \in V} \sum_{v \in V} |w(u) - w(v)|$. -/
@[expose] def totalWeightIrregularity (w : V → ℤ) : ℕ :=
  (∑ u : V, ∑ v : V, (w u - w v).natAbs) / 2

/-- Definitional unfolding of `totalWeightIrregularity`. -/
theorem totalWeightIrregularity_def (w : V → ℤ) :
    totalWeightIrregularity w = (∑ u : V, ∑ v : V, (w u - w v).natAbs) / 2 := rfl

/-- Twice `totalWeightIrregularity w` equals the full ordered double sum of `|w u - w v|`
with zero remainder. -/
theorem two_mul_totalWeightIrregularity (w : V → ℤ) :
    2 * totalWeightIrregularity w = ∑ u : V, ∑ v : V, (w u - w v).natAbs := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hsum : ∑ u : V, ∑ v : V, (w u - w v).natAbs =
      2 * ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.Ioi i, (w (e i) - w (e j)).natAbs := by
    rw [← e.sum_comp,
      Finset.sum_congr rfl fun i _ ↦ (e.sum_comp fun v ↦ (w (e i) - w v).natAbs).symm]
    exact sum_fin_natAbs_sub_eq_two_mul (w ∘ e)
  rw [totalWeightIrregularity_def, hsum, Nat.mul_div_right _ zero_lt_two]

/-- Integer-cast form of `two_mul_totalWeightIrregularity`. -/
theorem two_mul_cast_totalWeightIrregularity_int (w : V → ℤ) :
    2 * (totalWeightIrregularity w : ℤ) = ∑ u : V, ∑ v : V, |w u - w v| := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Int.natCast_natAbs] using
    congrArg (Nat.cast : ℕ → ℤ) (two_mul_totalWeightIrregularity w)

/-- Real-cast identity $\mathrm{irr}(w) = \frac{1}{2} \sum_{u, v \in V} |w(u) - w(v)|$. -/
theorem cast_totalWeightIrregularity_real (w : V → ℤ) :
    (totalWeightIrregularity w : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(w u : ℝ) - (w v : ℝ)| := by
  have h := congrArg (Int.cast : ℤ → ℝ) (two_mul_cast_totalWeightIrregularity_int w)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum, Int.cast_abs,
    Int.cast_sub] at h
  linarith

/-- On a subsingleton type `V`, `totalWeightIrregularity w` vanishes. -/
@[simp] theorem totalWeightIrregularity_of_subsingleton [Subsingleton V] (w : V → ℤ) :
    totalWeightIrregularity w = 0 := by
  rw [totalWeightIrregularity_def, Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
    rw [Subsingleton.elim u v, sub_self, Int.natAbs_zero], Nat.zero_div]

/-- `totalWeightIrregularity w` vanishes if and only if `w` is constant on `V`. -/
theorem totalWeightIrregularity_eq_zero_iff (w : V → ℤ) :
    totalWeightIrregularity w = 0 ↔ ∀ u v : V, w u = w v := by
  rw [show totalWeightIrregularity w = 0 ↔ 2 * totalWeightIrregularity w = 0 by omega,
    two_mul_totalWeightIrregularity]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Int.natAbs_eq_zero, sub_eq_zero]

/-- Reindexing `V` along an equivalence preserves `totalWeightIrregularity`. -/
theorem totalWeightIrregularity_comp_equiv {W : Type*} [Fintype W] (e : W ≃ V) (w : V → ℤ) :
    totalWeightIrregularity (w ∘ e) = totalWeightIrregularity w := by
  apply Nat.mul_left_cancel zero_lt_two
  rw [two_mul_totalWeightIrregularity, two_mul_totalWeightIrregularity, ← e.sum_comp]
  exact Finset.sum_congr rfl fun u _ ↦ e.sum_comp fun v ↦ (w (e u) - w v).natAbs

/-- Self-duplicating a weight function across `V ⊕ V` multiplies total weight irregularity by `4`.
-/
theorem totalWeightIrregularity_sum_self (w : V → ℤ) :
    totalWeightIrregularity (Sum.elim w w) = 4 * totalWeightIrregularity w := by
  apply Nat.mul_left_cancel zero_lt_two
  have h1 := two_mul_totalWeightIrregularity (Sum.elim w w)
  have h2 := two_mul_totalWeightIrregularity w
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr] at h1
  omega

end General

section FinAndSum

/-- Upper-triangular evaluation of `totalWeightIrregularity` on `Fin n`. -/
theorem totalWeightIrregularity_fin_eq {n : ℕ} (w : Fin n → ℤ) :
    totalWeightIrregularity w = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (w i - w j).natAbs :=
  Nat.mul_left_cancel zero_lt_two
    ((two_mul_totalWeightIrregularity w).trans (sum_fin_natAbs_sub_eq_two_mul w))

/-- Integer-cast upper-triangular evaluation of `totalWeightIrregularity` on `Fin n`. -/
theorem cast_totalWeightIrregularity_fin_eq {n : ℕ} (w : Fin n → ℤ) :
    (totalWeightIrregularity w : ℤ) = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, |w i - w j| := by
  rw [totalWeightIrregularity_fin_eq]; simp only [Nat.cast_sum, Int.natCast_natAbs]

/-- Upper-triangular evaluation of `totalWeightIrregularity` on `Fin n` omitting the empty final
row `(i : ℕ) + 1 = n`. -/
theorem totalWeightIrregularity_fin_Ico_eq {n : ℕ} (w : Fin n → ℤ) :
    totalWeightIrregularity w =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
        ∑ j ∈ Finset.Ioi i, (w i - w j).natAbs := by
  rw [totalWeightIrregularity_fin_eq]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
  have hlt := j.isLt; omega

/-- One-vertex extension formula for `totalWeightIrregularity` on `Fin (n + 1)`. -/
theorem totalWeightIrregularity_fin_succ {n : ℕ} (w : Fin (n + 1) → ℤ) :
    totalWeightIrregularity w =
      totalWeightIrregularity (fun i : Fin n ↦ w i.castSucc) +
        ∑ i : Fin n, (w (Fin.last n) - w i.castSucc).natAbs := by
  apply Nat.mul_left_cancel zero_lt_two
  rw [two_mul_totalWeightIrregularity, mul_add, two_mul_totalWeightIrregularity]
  simp_rw [Fin.sum_univ_castSucc, sub_self, Int.natAbs_zero, add_zero, Finset.sum_add_distrib]
  have hsym : ∑ x : Fin n, (w x.castSucc - w (Fin.last n)).natAbs =
      ∑ x : Fin n, (w (Fin.last n) - w x.castSucc).natAbs :=
    Finset.sum_congr rfl fun _ _ ↦ natAbs_sub_symm _ _
  omega

/-- Disjoint-sum decomposition of `totalWeightIrregularity` on `V ⊕ W`. -/
theorem totalWeightIrregularity_sum {V W : Type*} [Fintype V] [Fintype W] (w : V ⊕ W → ℤ) :
    totalWeightIrregularity w =
      totalWeightIrregularity (w ∘ Sum.inl) +
        totalWeightIrregularity (w ∘ Sum.inr) +
        ∑ u : V, ∑ v : W, (w (Sum.inl u) - w (Sum.inr v)).natAbs := by
  apply Nat.mul_left_cancel zero_lt_two
  have h1 := two_mul_totalWeightIrregularity w
  have h2 := two_mul_totalWeightIrregularity (w ∘ Sum.inl)
  have h3 := two_mul_totalWeightIrregularity (w ∘ Sum.inr)
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Function.comp_apply] at h1 h2 h3
  have hcross : ∑ x : W, ∑ y : V, (w (Sum.inr x) - w (Sum.inl y)).natAbs =
      ∑ u : V, ∑ v : W, (w (Sum.inl u) - w (Sum.inr v)).natAbs := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ natAbs_sub_symm _ _
  omega

/-- Single-vertex increment formula for `totalWeightIrregularity`: increasing `w v₀` by `δ ≥ 0`
when no strictly larger value lies in `(w v₀, w v₀ + δ)` shifts total weight irregularity by
`(#{u ≠ v₀ | w u ≤ w v₀} - #{u ≠ v₀ | w v₀ < w u}) * δ`. -/
theorem cast_totalWeightIrregularity_update_add_of_gap {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℤ} {v₀ : V} {δ : ℤ} (hδ : 0 ≤ δ) (hgap : ∀ u : V, w v₀ < w u → w v₀ + δ ≤ w u) :
    (totalWeightIrregularity (Function.update w v₀ (w v₀ + δ)) : ℤ) =
      (totalWeightIrregularity w : ℤ) +
        (((Finset.univ.erase v₀).filter fun u ↦ w u ≤ w v₀).card : ℤ) * δ -
        (((Finset.univ.erase v₀).filter fun u ↦ w v₀ < w u).card : ℤ) * δ := by
  set w' := Function.update w v₀ (w v₀ + δ)
  have hexpand : ∀ f : V → ℤ, ∑ u : V, ∑ v : V, |f u - f v| =
      2 * (∑ u ∈ Finset.univ.erase v₀, |f v₀ - f u|) +
        ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, |f u - f v| := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have h0 : ∑ v : V, |f v₀ - f v| = ∑ u ∈ Finset.univ.erase v₀, |f v₀ - f u| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), sub_self, abs_zero, zero_add]
    have hr : ∑ u ∈ Finset.univ.erase v₀, ∑ v : V, |f u - f v| =
        (∑ u ∈ Finset.univ.erase v₀, |f v₀ - f u|) +
          ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, |f u - f v| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), abs_sub_comm]
    rw [h0, hr]; ring
  have hrest : ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, |w' u - w' v| =
      ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, |w u - w v| :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
      simp [w', Finset.ne_of_mem_erase hu, Finset.ne_of_mem_erase hv]
  have hrow' : ∑ u ∈ Finset.univ.erase v₀, |w' v₀ - w' u| =
      ∑ u ∈ Finset.univ.erase v₀, |(w v₀ + δ) - w u| :=
    Finset.sum_congr rfl fun u hu ↦ by simp [w', Finset.ne_of_mem_erase hu]
  have hdiff : (totalWeightIrregularity w' : ℤ) - (totalWeightIrregularity w : ℤ) =
      ∑ u ∈ Finset.univ.erase v₀, (|(w v₀ + δ) - w u| - |w v₀ - w u|) := by
    have hw' := two_mul_cast_totalWeightIrregularity_int w'
    have hw := two_mul_cast_totalWeightIrregularity_int w
    rw [hexpand w', hrest, hrow'] at hw'; rw [hexpand w] at hw; rw [Finset.sum_sub_distrib]
    linarith
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v₀)
    (fun u ↦ w u ≤ w v₀) (fun u ↦ |(w v₀ + δ) - w u| - |w v₀ - w u|)).symm
  have hle_sum : ∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ w u ≤ w v₀),
      (|(w v₀ + δ) - w u| - |w v₀ - w u|) =
      (((Finset.univ.erase v₀).filter fun u ↦ w u ≤ w v₀).card : ℤ) * δ := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ δ) fun u hu ↦ by
      have := (Finset.mem_filter.mp hu).2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring,
      Finset.sum_const, nsmul_eq_mul]
  have hgt_filter : (Finset.univ.erase v₀).filter (fun u ↦ ¬ w u ≤ w v₀) =
      (Finset.univ.erase v₀).filter (fun u ↦ w v₀ < w u) := by ext u; simp [not_le]
  have hgt_sum : ∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ w v₀ < w u),
      (|(w v₀ + δ) - w u| - |w v₀ - w u|) =
      -((((Finset.univ.erase v₀).filter fun u ↦ w v₀ < w u).card : ℤ) * δ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ -δ) fun u hu ↦ by
      have hwu := (Finset.mem_filter.mp hu).2; have := hgap u hwu
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring,
      Finset.sum_const, nsmul_eq_mul, mul_neg]
  rw [hgt_filter, hle_sum, hgt_sum] at hsplit; linarith

end FinAndSum

/-! ### 2. Graph Total Irregularity -/

open SimpleGraph

private lemma degree_bot_vertex {V : Type*} (v : V)
    [Fintype ((⊥ : SimpleGraph V).neighborSet v)] : (⊥ : SimpleGraph V).degree v = 0 := by
  rw [← ncard_neighborSet, neighborSet_bot, Set.ncard_empty]

private lemma degree_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (v : V)
    [Fintype (G.neighborSet v)] [Fintype ((G ⊕g H).neighborSet (Sum.inl v))] :
    (G ⊕g H).degree (Sum.inl v) = G.degree v := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_sum_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma degree_sum_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype (H.neighborSet w)] [Fintype ((G ⊕g H).neighborSet (Sum.inr w))] :
    (G ⊕g H).degree (Sum.inr w) = H.degree w := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_sum_inr,
    Set.ncard_image_of_injective _ Sum.inr_injective]

section TotalIrregularity
variable {V : Type*} [Fintype V]

/-- The **total irregularity** $\mathrm{irr}_t(G) = \frac{1}{2} \sum_{u, v \in V} |d_G(u) - d_G(v)|$
of a finite simple graph `G` (Abdo and Dimitrov). -/
@[expose] def totalIrregularity (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  totalWeightIrregularity fun v : V ↦ (G.degree v : ℤ)

/-- Definitional unfolding of `totalIrregularity`. -/
theorem totalIrregularity_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalIrregularity G = totalWeightIrregularity fun v : V ↦ (G.degree v : ℤ) := rfl

/-- Twice `totalIrregularity G` equals the full double sum of `|d_G(u) - d_G(v)|`. -/
theorem two_mul_totalIrregularity (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * totalIrregularity G = ∑ u : V, ∑ v : V, ((G.degree u : ℤ) - G.degree v).natAbs :=
  two_mul_totalWeightIrregularity _

/-- Real-valued Abdo–Dimitrov formula $\mathrm{irr}_t(G) = \frac{1}{2} \sum_{u, v} |d(u) - d(v)|$.
-/
theorem cast_totalIrregularity_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (totalIrregularity G : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)| := by
  rw [totalIrregularity_def, cast_totalWeightIrregularity_real]
  simp only [Int.cast_natCast]

/-- On a subsingleton vertex type, `totalIrregularity G` vanishes. -/
@[simp] theorem totalIrregularity_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : totalIrregularity G = 0 :=
  totalWeightIrregularity_of_subsingleton _

/-- A finite simple graph has total irregularity `0` if and only if it is regular. -/
theorem totalIrregularity_eq_zero_iff_isRegular (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalIrregularity G = 0 ↔ G.IsRegular := by
  rw [totalIrregularity_def, totalWeightIrregularity_eq_zero_iff, isRegular_iff]
  refine ⟨fun h ↦ ?_, fun ⟨d, hd⟩ u v ↦ by rw [hd u, hd v]⟩
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨0, IsRegularOfDegree.of_isEmpty⟩
  | inr hne => exact ⟨G.degree hne.some, fun v ↦ Int.ofNat.inj (h v hne.some)⟩

/-- Every regular finite simple graph has total irregularity `0`. -/
theorem totalIrregularity_eq_zero_of_isRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) : totalIrregularity G = 0 :=
  (totalIrregularity_eq_zero_iff_isRegular G).mpr h

/-- The empty graph `⊥` has total irregularity `0`. -/
@[simp] theorem totalIrregularity_bot : totalIrregularity (⊥ : SimpleGraph V) = 0 :=
  totalIrregularity_eq_zero_of_isRegular isRegular_bot

/-- The complete graph `⊤` has total irregularity `0`. -/
@[simp] theorem totalIrregularity_top [DecidableEq V] :
    totalIrregularity (⊤ : SimpleGraph V) = 0 :=
  totalIrregularity_eq_zero_of_isRegular isRegular_top

/-- Every finite simple graph has an even number of vertices of odd degree. -/
theorem even_card_odd_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card :=
  G.even_card_odd_degree_vertices

/-- Self-disjoint-union identity $\mathrm{irr}_t(G \oplus_g G) = 4\,\mathrm{irr}_t(G)$. -/
theorem totalIrregularity_sum_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalIrregularity (G ⊕g G) = 4 * totalIrregularity G := by
  have hfun : (fun x : V ⊕ V ↦ ((G ⊕g G).degree x : ℤ)) =
      Sum.elim (fun v : V ↦ (G.degree v : ℤ)) (fun v : V ↦ (G.degree v : ℤ)) := by
    ext (u | v) <;> simp [degree_sum_inl, degree_sum_inr]
  rw [totalIrregularity_def, hfun, totalWeightIrregularity_sum_self, totalIrregularity_def]

end TotalIrregularity

section TotalIrregularityFinAndSum

/-- Upper-triangular formula for `totalIrregularity` on `Fin n`. -/
theorem totalIrregularity_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    totalIrregularity G = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ((G.degree i : ℤ) - G.degree j).natAbs :=
  totalWeightIrregularity_fin_eq _

/-- Upper-triangular formula for `totalIrregularity` on `Fin n` over `(i : ℕ) + 1 < n`. -/
theorem totalIrregularity_fin_Ico_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    totalIrregularity G =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
        ∑ j ∈ Finset.Ioi i, ((G.degree i : ℤ) - G.degree j).natAbs :=
  totalWeightIrregularity_fin_Ico_eq _

/-- Graph isomorphisms preserve `totalIrregularity`. -/
theorem totalIrregularity_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    totalIrregularity G = totalIrregularity H := by
  have hdeg : (fun v : V ↦ (G.degree v : ℤ)) = (fun w : W ↦ (H.degree w : ℤ)) ∘ e.toEquiv := by
    ext v; simp [e.degree_eq v]
  rw [totalIrregularity_def, hdeg, totalWeightIrregularity_comp_equiv, totalIrregularity_def]

/-- Exact disjoint-union formula for `totalIrregularity` on `G ⊕g H`. -/
theorem totalIrregularity_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    totalIrregularity (G ⊕g H) =
      totalIrregularity G + totalIrregularity H +
        ∑ u : V, ∑ v : W, ((G.degree u : ℤ) - H.degree v).natAbs := by
  rw [totalIrregularity_def, totalWeightIrregularity_sum]
  have hinl : ((fun x : V ⊕ W ↦ ((G ⊕g H).degree x : ℤ)) ∘ Sum.inl) =
      fun u : V ↦ (G.degree u : ℤ) := by ext u; simp [degree_sum_inl]
  have hinr : ((fun x : V ⊕ W ↦ ((G ⊕g H).degree x : ℤ)) ∘ Sum.inr) =
      fun v : W ↦ (H.degree v : ℤ) := by ext v; simp [degree_sum_inr]
  rw [hinl, hinr, ← totalIrregularity_def, ← totalIrregularity_def]
  simp only [degree_sum_inl, degree_sum_inr]

/-- Abdo–Dimitrov superadditivity $\mathrm{irr}_t(G) + \mathrm{irr}_t(H) \le
\mathrm{irr}_t(G \oplus_g H)$. -/
theorem add_totalIrregularity_le_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    totalIrregularity G + totalIrregularity H ≤ totalIrregularity (G ⊕g H) := by
  rw [totalIrregularity_sum]; exact Nat.le_add_right _ _

end TotalIrregularityFinAndSum

/-! ### 3. Fibonacci Weight, $f_t$-Irregularity, and $f$-Regularity -/

section FibWeight

/-- The **Fibonacci weight** $f_{d_G(v)} = \mathrm{fib}(d_G(v))$ of a vertex `v` in `G`. -/
@[expose] def fibWeight {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] : ℕ :=
  Nat.fib (G.degree v)

/-- Definitional unfolding of `fibWeight`. -/
theorem fibWeight_def {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    fibWeight G v = Nat.fib (G.degree v) := rfl

/-- Graph isomorphisms preserve vertex Fibonacci weights. -/
@[simp] theorem fibWeight_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] :
    fibWeight H (e v) = fibWeight G v := by
  rw [fibWeight_def, fibWeight_def, e.degree_eq v]

/-- Every vertex in the empty graph `⊥` has Fibonacci weight `0`. -/
@[simp, grind =] theorem fibWeight_bot {V : Type*} (v : V)
    [Fintype ((⊥ : SimpleGraph V).neighborSet v)] : fibWeight (⊥ : SimpleGraph V) v = 0 := by
  rw [fibWeight_def, degree_bot_vertex, Nat.fib_zero]

/-- Fibonacci weight of a left-summand vertex in `G ⊕g H`. -/
@[simp, grind =] theorem fibWeight_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) [Fintype (G.neighborSet v)] [Fintype ((G ⊕g H).neighborSet (Sum.inl v))] :
    fibWeight (G ⊕g H) (Sum.inl v) = fibWeight G v := by
  rw [fibWeight_def, fibWeight_def, degree_sum_inl]

/-- Fibonacci weight of a right-summand vertex in `G ⊕g H`. -/
@[simp, grind =] theorem fibWeight_sum_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (w : W) [Fintype (H.neighborSet w)] [Fintype ((G ⊕g H).neighborSet (Sum.inr w))] :
    fibWeight (G ⊕g H) (Sum.inr w) = fibWeight H w := by
  rw [fibWeight_def, fibWeight_def, degree_sum_inr]

/-- A locally finite simple graph is **$f$-regular** if all vertices carry equal Fibonacci weight.
-/
@[expose] def IsFibRegular {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ u v : V, fibWeight G u = fibWeight G v

/-- Definitional unfolding of `IsFibRegular`. -/
theorem isFibRegular_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    IsFibRegular G ↔ ∀ u v : V, fibWeight G u = fibWeight G v := Iff.rfl

/-- Characterization of `IsFibRegular` via equal vertex Fibonacci weights. -/
@[grind =] theorem isFibRegular_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    IsFibRegular G ↔ ∀ u v : V, fibWeight G u = fibWeight G v := Iff.rfl

/-- Graph isomorphisms preserve `IsFibRegular`. -/
theorem isFibRegular_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) : IsFibRegular G ↔ IsFibRegular H := by
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · simpa [e.apply_symm_apply] using
      (fibWeight_eq_of_iso e (e.symm u)).trans ((h (e.symm u) (e.symm v)).trans
        (fibWeight_eq_of_iso e (e.symm v)).symm)
  · exact (fibWeight_eq_of_iso e u).symm.trans ((h (e u) (e v)).trans (fibWeight_eq_of_iso e v))

/-- Every regular locally finite simple graph is $f$-regular. -/
theorem isFibRegular_of_isRegular {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (h : G.IsRegular) : IsFibRegular G := fun u v ↦ by
  obtain ⟨d, hd⟩ := h; rw [fibWeight_def, fibWeight_def, hd u, hd v]

end FibWeight

section FibTotalIrregularity
variable {V : Type*} [Fintype V]

/-- The **total fibonaccian irregularity** ($f_t$-irregularity)
$\mathrm{firr}_t(G) = \frac{1}{2} \sum_{u, v \in V} |f_{d_G(u)} - f_{d_G(v)}|$ of `G`. -/
@[expose] def fibTotalIrregularity (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  totalWeightIrregularity fun v : V ↦ (fibWeight G v : ℤ)

/-- Definitional unfolding of `fibTotalIrregularity`. -/
theorem fibTotalIrregularity_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    fibTotalIrregularity G = totalWeightIrregularity fun v : V ↦ (fibWeight G v : ℤ) := rfl

/-- Twice `fibTotalIrregularity G` equals the full ordered double sum of Fibonacci weight
differences. -/
theorem two_mul_fibTotalIrregularity (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * fibTotalIrregularity G =
      ∑ u : V, ∑ v : V, ((fibWeight G u : ℤ) - fibWeight G v).natAbs :=
  two_mul_totalWeightIrregularity _

/-- Real-valued formula for `fibTotalIrregularity`. -/
theorem cast_fibTotalIrregularity_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fibTotalIrregularity G : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(fibWeight G u : ℝ) - (fibWeight G v : ℝ)| := by
  rw [fibTotalIrregularity_def, cast_totalWeightIrregularity_real]
  simp only [Int.cast_natCast]

/-- On a subsingleton vertex type, `fibTotalIrregularity G` vanishes. -/
@[simp] theorem fibTotalIrregularity_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : fibTotalIrregularity G = 0 :=
  totalWeightIrregularity_of_subsingleton _

/-- `fibTotalIrregularity G` vanishes if and only if `G` is $f$-regular. -/
theorem fibTotalIrregularity_eq_zero_iff_isFibRegular (G : SimpleGraph V) [DecidableRel G.Adj] :
    fibTotalIrregularity G = 0 ↔ IsFibRegular G := by
  rw [fibTotalIrregularity_def, totalWeightIrregularity_eq_zero_iff, isFibRegular_iff]
  exact ⟨fun h u v ↦ Int.ofNat.inj (h u v), fun h u v ↦ congrArg Nat.cast (h u v)⟩

/-- Every regular finite simple graph has total fibonaccian irregularity `0`. -/
theorem fibTotalIrregularity_eq_zero_of_isRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) : fibTotalIrregularity G = 0 :=
  (fibTotalIrregularity_eq_zero_iff_isFibRegular G).mpr (isFibRegular_of_isRegular h)

/-- The empty graph `⊥` has total fibonaccian irregularity `0`. -/
@[simp] theorem fibTotalIrregularity_bot : fibTotalIrregularity (⊥ : SimpleGraph V) = 0 :=
  fibTotalIrregularity_eq_zero_of_isRegular isRegular_bot

/-- The complete graph `⊤` has total fibonaccian irregularity `0`. -/
@[simp] theorem fibTotalIrregularity_top [DecidableEq V] :
    fibTotalIrregularity (⊤ : SimpleGraph V) = 0 :=
  fibTotalIrregularity_eq_zero_of_isRegular isRegular_top

/-- Self-disjoint-union identity $\mathrm{firr}_t(G \oplus_g G) = 4\,\mathrm{firr}_t(G)$. -/
theorem fibTotalIrregularity_sum_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    fibTotalIrregularity (G ⊕g G) = 4 * fibTotalIrregularity G := by
  have hfun : (fun x : V ⊕ V ↦ (fibWeight (G ⊕g G) x : ℤ)) =
      Sum.elim (fun v : V ↦ (fibWeight G v : ℤ)) (fun v : V ↦ (fibWeight G v : ℤ)) := by
    ext (u | v) <;> simp
  rw [fibTotalIrregularity_def, hfun, totalWeightIrregularity_sum_self, fibTotalIrregularity_def]

end FibTotalIrregularity

section FibTotalIrregularityFinAndSum

/-- Upper-triangular formula for `fibTotalIrregularity` on `Fin n`. -/
theorem fibTotalIrregularity_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    fibTotalIrregularity G =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ((fibWeight G i : ℤ) - fibWeight G j).natAbs :=
  totalWeightIrregularity_fin_eq _

/-- Upper-triangular formula for `fibTotalIrregularity` on `Fin n` over `(i : ℕ) + 1 < n`. -/
theorem fibTotalIrregularity_fin_Ico_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    fibTotalIrregularity G =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
        ∑ j ∈ Finset.Ioi i, ((fibWeight G i : ℤ) - fibWeight G j).natAbs :=
  totalWeightIrregularity_fin_Ico_eq _

/-- Graph isomorphisms preserve `fibTotalIrregularity`. -/
theorem fibTotalIrregularity_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    fibTotalIrregularity G = fibTotalIrregularity H := by
  have hfib : (fun v : V ↦ (fibWeight G v : ℤ)) =
      (fun w : W ↦ (fibWeight H w : ℤ)) ∘ e.toEquiv := by
    ext v; simp [fibWeight_eq_of_iso e v]
  rw [fibTotalIrregularity_def, hfib, totalWeightIrregularity_comp_equiv, fibTotalIrregularity_def]

/-- Exact disjoint-union formula for `fibTotalIrregularity` on `G ⊕g H`. -/
theorem fibTotalIrregularity_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    fibTotalIrregularity (G ⊕g H) =
      fibTotalIrregularity G + fibTotalIrregularity H +
        ∑ u : V, ∑ v : W, ((fibWeight G u : ℤ) - fibWeight H v).natAbs := by
  rw [fibTotalIrregularity_def, totalWeightIrregularity_sum]
  have hinl : ((fun x : V ⊕ W ↦ (fibWeight (G ⊕g H) x : ℤ)) ∘ Sum.inl) =
      fun u : V ↦ (fibWeight G u : ℤ) := by ext u; simp
  have hinr : ((fun x : V ⊕ W ↦ (fibWeight (G ⊕g H) x : ℤ)) ∘ Sum.inr) =
      fun v : W ↦ (fibWeight H v : ℤ) := by ext v; simp
  rw [hinl, hinr, ← fibTotalIrregularity_def, ← fibTotalIrregularity_def]
  simp only [fibWeight_sum_inl, fibWeight_sum_inr]

/-- Superadditivity $\mathrm{firr}_t(G) + \mathrm{firr}_t(H) \le \mathrm{firr}_t(G \oplus_g H)$. -/
theorem add_fibTotalIrregularity_le_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    fibTotalIrregularity G + fibTotalIrregularity H ≤ fibTotalIrregularity (G ⊕g H) := by
  rw [fibTotalIrregularity_sum]; exact Nat.le_add_right _ _

end FibTotalIrregularityFinAndSum

/-! #### Path Graph $P_n$ Characterization -/

section PathGraphCharacterization

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, show (pathGraph n).neighborFinset ⟨0, by omega⟩ =
    {⟨1, by omega⟩} by ext ⟨j, _⟩; simp [pathGraph_adj]; omega, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, show (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ =
    {⟨n - 2, by omega⟩} by ext ⟨j, _⟩; simp [pathGraph_adj]; omega, Finset.card_singleton]

private lemma degree_pathGraph_internal {n : ℕ} {i : Fin n} (h0 : 0 < (i : ℕ))
    (hi : (i : ℕ) + 1 < n) : (pathGraph n).degree i = 2 := by
  let a : Fin n := ⟨(i : ℕ) - 1, by omega⟩
  let b : Fin n := ⟨(i : ℕ) + 1, hi⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  rw [← card_neighborFinset_eq_degree, show (pathGraph n).neighborFinset i = {a, b} by
    ext ⟨j, _⟩; simp [pathGraph_adj, Fin.ext_iff, a, b]; omega, Finset.card_pair hab]

private lemma fib_eq_fib_iff {a b : ℕ} :
    Nat.fib a = Nat.fib b ↔ a = b ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  match a, b with
  | 0, 0 | 1, 1 => exact Or.inl rfl
  | 1, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 2, 1 => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | 0, n + 1 => exact absurd h.symm (Nat.fib_eq_zero.not.mpr (Nat.succ_ne_zero n))
  | n + 1, 0 => exact absurd h (Nat.fib_eq_zero.not.mpr (Nat.succ_ne_zero n))
  | 1, n + 3 | n + 3, 1 =>
    have hlt : 1 < Nat.fib (n + 3) := (Nat.fib_lt_fib (le_refl 2)).mpr (by omega)
    rw [Nat.fib_one] at h; omega
  | a + 2, b + 2 => exact Or.inl (Nat.fib_strictMonoOn.injOn (by simp) (by simp) h)

/-- Every path graph `pathGraph n` is $f$-regular. -/
theorem isFibRegular_pathGraph (n : ℕ) : IsFibRegular (pathGraph n) := by
  match n with
  | 0 => intro u; exact u.elim0
  | 1 => intro u v; rw [Subsingleton.elim u v]
  | n + 2 =>
    have hw : ∀ u : Fin (n + 2), fibWeight (pathGraph (n + 2)) u = 1 := fun ⟨u, hu⟩ ↦ by
      rw [fibWeight_def]
      rcases Nat.eq_zero_or_pos u with rfl | hupos
      · rw [degree_pathGraph_zero (by omega), Nat.fib_one]
      · rcases Nat.lt_or_ge (u + 1) (n + 2) with hult | _
        · rw [degree_pathGraph_internal (i := ⟨u, hu⟩) hupos hult, Nat.fib_two]
        · rw [show (⟨u, hu⟩ : Fin (n + 2)) = ⟨n + 2 - 1, by omega⟩ from Fin.ext (by dsimp; omega),
            degree_pathGraph_last (by omega), Nat.fib_one]
    intro u v; rw [hw u, hw v]

/-- Every path graph `pathGraph n` has total fibonaccian irregularity `0`. -/
@[simp] theorem fibTotalIrregularity_pathGraph (n : ℕ) :
    fibTotalIrregularity (pathGraph n) = 0 :=
  (fibTotalIrregularity_eq_zero_iff_isFibRegular _).mpr (isFibRegular_pathGraph n)

/-- For `n ≥ 3`, `pathGraph n` is not regular. -/
theorem not_isRegular_pathGraph {n : ℕ} (hn : 3 ≤ n) : ¬ (pathGraph n).IsRegular := fun ⟨_, hd⟩ ↦ by
  have h0 := (degree_pathGraph_zero (n := n) (by omega)).symm.trans (hd ⟨0, by omega⟩)
  have h1 := (degree_pathGraph_internal (i := (⟨1, by omega⟩ : Fin n)) zero_lt_one hn).symm.trans
    (hd ⟨1, by omega⟩)
  omega

/-- A finite connected simple graph is non-regular and $f$-regular if and only if it has at least
`3` vertices and is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem connected_nonregular_isFibRegular_iff_iso_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (¬ G.IsRegular ∧ IsFibRegular G) ↔
      3 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  refine ⟨fun ⟨hnotreg, hfib⟩ ↦ ?_, fun ⟨hcard3, ⟨e⟩⟩ ↦
    ⟨fun hreg ↦ not_isRegular_pathGraph hcard3 (e.isRegular_iff.mp hreg),
      (isFibRegular_iff_of_iso e).mpr (isFibRegular_pathGraph _)⟩⟩
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u₀, v₀, huv_ne⟩ : ∃ u v : V, G.degree u ≠ G.degree v := by
    by_contra! hall; exact hnotreg ⟨G.degree hne.some, fun v ↦ hall v hne.some⟩
  obtain ⟨u₁, u₂, hu₁, hu₂⟩ : ∃ u₁ u₂ : V, G.degree u₁ = 1 ∧ G.degree u₂ = 2 := by
    rcases fib_eq_fib_iff.mp (hfib u₀ v₀) with heq | ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact absurd heq huv_ne
    · exact ⟨u₀, v₀, h1, h2⟩
    · exact ⟨v₀, u₀, h1, h2⟩
  have hdeg_le : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
    rcases fib_eq_fib_iff.mp (hfib x u₁) with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hcard3 : 3 ≤ Fintype.card V := by have := G.degree_lt_card_verts u₂; omega
  obtain ⟨v₁, hv₁_ne, ⟨k, hk⟩⟩ :=
    G.exists_ne_odd_degree_of_exists_odd_degree u₁ (by rw [hu₁]; exact odd_one)
  have hv₁ : G.degree v₁ = 1 := by have := hdeg_le v₁; omega
  have hsum_le : ∑ x : V, G.degree x ≤ 2 * (Fintype.card V - 1) := by
    have hv₁_mem : v₁ ∈ Finset.univ.erase u₁ := Finset.mem_erase.mpr ⟨hv₁_ne, Finset.mem_univ v₁⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁), ← Finset.add_sum_erase _ _ hv₁_mem,
      hu₁, hv₁]
    have hrest : ∑ x ∈ (Finset.univ.erase u₁).erase v₁, G.degree x ≤
        ((Finset.univ.erase u₁).erase v₁).card * 2 :=
      (Finset.sum_le_sum fun x _ ↦ hdeg_le x).trans_eq (by simp)
    have hcard_rest : ((Finset.univ.erase u₁).erase v₁).card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem hv₁_mem, Finset.card_erase_of_mem (Finset.mem_univ u₁),
        Finset.card_univ]
      omega
    omega
  have hedge_le : Nat.card G.edgeSet + 1 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet]
    have := G.sum_degrees_eq_twice_card_edges; omega
  have htree : G.IsTree := isTree_iff_connected_and_card.mpr
    ⟨hconn, le_antisymm hedge_le hconn.card_vert_le_card_edgeSet_add_one⟩
  exact ⟨hcard3, htree.nonempty_iso_pathGraph_of_degree_le_two hdeg_le⟩

end PathGraphCharacterization

/-! #### Star Graph $S_{1,n}$ and Complete Bipartite Graph $K_{n,m}$ -/

section CompleteBipartite

/-- Scoped decidable adjacency instance for `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj
  | .inl _, .inl _ | .inr _, .inr _ => isFalse (by simp)
  | .inl _, .inr _ | .inr _, .inl _ => isTrue (by simp)

private lemma degree_completeBipartite_inl {V W : Type*} [Fintype V] [Fintype W] (u : V) :
    (completeBipartiteGraph V W).degree (Sum.inl u) = Fintype.card W := by
  rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph V W).neighborFinset
    (Sum.inl u) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext x; rcases x with x | x <;> simp, Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartite_inr {V W : Type*} [Fintype V] [Fintype W] (w : W) :
    (completeBipartiteGraph V W).degree (Sum.inr w) = Fintype.card V := by
  rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph V W).neighborFinset
    (Sum.inr w) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
      ext x; rcases x with x | x <;> simp, Finset.card_map, Finset.card_univ]

private lemma fibTotalIrregularity_completeBipartite_card {V W : Type*} [Fintype V] [Fintype W] :
    fibTotalIrregularity (completeBipartiteGraph V W) =
      Fintype.card V * Fintype.card W *
        ((Nat.fib (Fintype.card V) : ℤ) - Nat.fib (Fintype.card W)).natAbs := by
  rw [fibTotalIrregularity_def, totalWeightIrregularity_sum]
  have hinl : ((fun x : V ⊕ W ↦ (fibWeight (completeBipartiteGraph V W) x : ℤ)) ∘ Sum.inl) =
      fun _ : V ↦ (Nat.fib (Fintype.card W) : ℤ) := by
    ext u; simp [fibWeight_def, degree_completeBipartite_inl]
  have hinr : ((fun x : V ⊕ W ↦ (fibWeight (completeBipartiteGraph V W) x : ℤ)) ∘ Sum.inr) =
      fun _ : W ↦ (Nat.fib (Fintype.card V) : ℤ) := by
    ext w; simp [fibWeight_def, degree_completeBipartite_inr]
  rw [hinl, hinr, (totalWeightIrregularity_eq_zero_iff _).mpr fun _ _ ↦ rfl,
    (totalWeightIrregularity_eq_zero_iff _).mpr fun _ _ ↦ rfl, zero_add, zero_add,
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl (g := fun _ ↦
      ((Nat.fib (Fintype.card V) : ℤ) - Nat.fib (Fintype.card W)).natAbs) fun v _ ↦ by
      rw [fibWeight_def, fibWeight_def, degree_completeBipartite_inl, degree_completeBipartite_inr,
        ← Int.natAbs_neg, neg_sub]]
  simp [mul_assoc]

/-- For the star graph $S_{1,n} = K_{1,n}$, $\mathrm{firr}_t(S_{1,n}) = n (f_n - 1)$. -/
theorem fibTotalIrregularity_starGraph (n : ℕ) :
    fibTotalIrregularity (completeBipartiteGraph Unit (Fin n)) = n * (Nat.fib n - 1) := by
  rw [fibTotalIrregularity_completeBipartite_card, Fintype.card_unit, Fintype.card_fin, one_mul,
    Nat.fib_one, Nat.cast_one, ← Int.natAbs_neg, neg_sub]
  rcases n with _ | n
  · simp
  · have hle : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    rw [show ((Nat.fib (n + 1) : ℤ) - 1).natAbs = Nat.fib (n + 1) - 1 by omega]

/-- Integer-cast formula $\mathrm{firr}_t(S_{1,n}) = n (f_n - 1)$ for $n \ge 1$. -/
theorem cast_fibTotalIrregularity_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (fibTotalIrregularity (completeBipartiteGraph Unit (Fin n)) : ℤ) =
      (n : ℤ) * ((Nat.fib n : ℤ) - 1) := by
  rw [fibTotalIrregularity_starGraph, Nat.cast_mul, Nat.cast_sub (by simpa using Nat.fib_mono hn),
    Nat.cast_one]

/-- For the complete bipartite graph $K_{n,m}$ with $m \le n$,
$\mathrm{firr}_t(K_{n,m}) = n m (f_n - f_m)$. -/
theorem fibTotalIrregularity_completeBipartiteGraph {n m : ℕ} (hmn : m ≤ n) :
    fibTotalIrregularity (completeBipartiteGraph (Fin n) (Fin m)) =
      n * m * (Nat.fib n - Nat.fib m) := by
  have hfib : Nat.fib m ≤ Nat.fib n := Nat.fib_mono hmn
  rw [fibTotalIrregularity_completeBipartite_card, Fintype.card_fin, Fintype.card_fin,
    show ((Nat.fib n : ℤ) - Nat.fib m).natAbs = Nat.fib n - Nat.fib m by omega]

/-- Integer-cast formula $\mathrm{firr}_t(K_{n,m}) = n m (f_n - f_m)$ for $m \le n$. -/
theorem cast_fibTotalIrregularity_completeBipartiteGraph {n m : ℕ} (hmn : m ≤ n) :
    (fibTotalIrregularity (completeBipartiteGraph (Fin n) (Fin m)) : ℤ) =
      (n : ℤ) * (m : ℤ) * ((Nat.fib n : ℤ) - (Nat.fib m : ℤ)) := by
  rw [fibTotalIrregularity_completeBipartiteGraph hmn, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Nat.fib_mono hmn)]

end CompleteBipartite

/-! ### 4. Signed $\pm$-Fibonacci Irregularity -/

section SignedFib

/-- The **$\pm$-Fibonacci weight** $f_i^\pm$ of a vertex `v` in a simple graph `G`:
$-f_{d_G(v)}$ when $d_G(v)$ is odd, and $+f_{d_G(v)}$ when $d_G(v)$ is even. -/
@[expose] def signedFibWeight {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : ℤ :=
  if Odd (G.degree v) then -(Nat.fib (G.degree v) : ℤ) else (Nat.fib (G.degree v) : ℤ)

/-- Definitional unfolding of `signedFibWeight`. -/
theorem signedFibWeight_def {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    signedFibWeight G v =
      if Odd (G.degree v) then -(Nat.fib (G.degree v) : ℤ) else (Nat.fib (G.degree v) : ℤ) := rfl

/-- Graph isomorphisms preserve vertex $\pm$-Fibonacci weights. -/
@[simp] theorem signedFibWeight_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] :
    signedFibWeight H (e v) = signedFibWeight G v := by
  rw [signedFibWeight_def, signedFibWeight_def, e.degree_eq v]

/-- Every vertex in the empty graph `⊥` has $\pm$-Fibonacci weight `0`. -/
@[simp, grind =] theorem signedFibWeight_bot {V : Type*} (v : V)
    [Fintype ((⊥ : SimpleGraph V).neighborSet v)] :
    signedFibWeight (⊥ : SimpleGraph V) v = 0 := by
  rw [signedFibWeight_def, degree_bot_vertex]; simp

/-- $\pm$-Fibonacci weight of a left-summand vertex in `G ⊕g H`. -/
@[simp, grind =] theorem signedFibWeight_sum_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (v : V) [Fintype (G.neighborSet v)]
    [Fintype ((G ⊕g H).neighborSet (Sum.inl v))] :
    signedFibWeight (G ⊕g H) (Sum.inl v) = signedFibWeight G v := by
  rw [signedFibWeight_def, signedFibWeight_def, degree_sum_inl]

/-- $\pm$-Fibonacci weight of a right-summand vertex in `G ⊕g H`. -/
@[simp, grind =] theorem signedFibWeight_sum_inr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (w : W) [Fintype (H.neighborSet w)]
    [Fintype ((G ⊕g H).neighborSet (Sum.inr w))] :
    signedFibWeight (G ⊕g H) (Sum.inr w) = signedFibWeight H w := by
  rw [signedFibWeight_def, signedFibWeight_def, degree_sum_inr]

/-- The **total $\pm$-Fibonacci irregularity**
$\mathrm{firr}_t^\pm(G) = \frac{1}{2} \sum_{u, v \in V} |f_u^\pm - f_v^\pm|$ of `G`. -/
@[expose] def signedFibTotalIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  totalWeightIrregularity fun v : V ↦ signedFibWeight G v

/-- Definitional unfolding of `signedFibTotalIrregularity`. -/
theorem signedFibTotalIrregularity_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signedFibTotalIrregularity G = totalWeightIrregularity fun v : V ↦ signedFibWeight G v := rfl

/-- Twice `signedFibTotalIrregularity G` equals the full ordered double sum of $\pm$-Fibonacci
weight differences. -/
theorem two_mul_signedFibTotalIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * signedFibTotalIrregularity G =
      ∑ u : V, ∑ v : V, (signedFibWeight G u - signedFibWeight G v).natAbs :=
  two_mul_totalWeightIrregularity _

/-- Real-valued formula for `signedFibTotalIrregularity`. -/
theorem cast_signedFibTotalIrregularity_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (signedFibTotalIrregularity G : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(signedFibWeight G u : ℝ) - (signedFibWeight G v : ℝ)| :=
  cast_totalWeightIrregularity_real _

/-- Upper-triangular formula for `signedFibTotalIrregularity` on `Fin n`. -/
theorem signedFibTotalIrregularity_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    signedFibTotalIrregularity G =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (signedFibWeight G i - signedFibWeight G j).natAbs :=
  totalWeightIrregularity_fin_eq _

/-- Upper-triangular formula for `signedFibTotalIrregularity` on `Fin n` over `(i : ℕ) + 1 < n`. -/
theorem signedFibTotalIrregularity_fin_Ico_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    signedFibTotalIrregularity G =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
        ∑ j ∈ Finset.Ioi i, (signedFibWeight G i - signedFibWeight G j).natAbs :=
  totalWeightIrregularity_fin_Ico_eq _

/-- On a subsingleton vertex type, `signedFibTotalIrregularity G` vanishes. -/
@[simp] theorem signedFibTotalIrregularity_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : signedFibTotalIrregularity G = 0 :=
  totalWeightIrregularity_of_subsingleton _

/-- Graph isomorphisms preserve `signedFibTotalIrregularity`. -/
theorem signedFibTotalIrregularity_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : signedFibTotalIrregularity G = signedFibTotalIrregularity H := by
  have hsw : (fun v : V ↦ signedFibWeight G v) =
      (fun w : W ↦ signedFibWeight H w) ∘ e.toEquiv := by
    ext v; simp [signedFibWeight_eq_of_iso e v]
  rw [signedFibTotalIrregularity_def, hsw, totalWeightIrregularity_comp_equiv,
    signedFibTotalIrregularity_def]

/-- Every regular finite simple graph has total $\pm$-Fibonacci irregularity `0`. -/
theorem signedFibTotalIrregularity_eq_zero_of_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : signedFibTotalIrregularity G = 0 := by
  obtain ⟨d, hd⟩ := h
  rw [signedFibTotalIrregularity_def, totalWeightIrregularity_eq_zero_iff]
  intro u v; rw [signedFibWeight_def, signedFibWeight_def, hd u, hd v]

/-- The empty graph `⊥` has total $\pm$-Fibonacci irregularity `0`. -/
@[simp] theorem signedFibTotalIrregularity_bot {V : Type*} [Fintype V] :
    signedFibTotalIrregularity (⊥ : SimpleGraph V) = 0 :=
  signedFibTotalIrregularity_eq_zero_of_isRegular isRegular_bot

/-- The complete graph `⊤` has total $\pm$-Fibonacci irregularity `0`. -/
@[simp] theorem signedFibTotalIrregularity_top {V : Type*} [Fintype V] [DecidableEq V] :
    signedFibTotalIrregularity (⊤ : SimpleGraph V) = 0 :=
  signedFibTotalIrregularity_eq_zero_of_isRegular isRegular_top

/-- Every cycle graph `cycleGraph n` is regular. -/
theorem isRegular_cycleGraph (n : ℕ) : (cycleGraph n).IsRegular := by
  match n with
  | 0 => exact ⟨0, fun v ↦ v.elim0⟩
  | 1 => exact ⟨0, fun v ↦ degree_eq_zero_of_subsingleton v⟩
  | 2 => exact ⟨1, fun v ↦ by fin_cases v <;> decide⟩
  | m + 3 => exact ⟨2, fun _ ↦ cycleGraph_degree_three_le⟩

/-- On every cycle graph $C_n$, $\mathrm{firr}_t^\pm(C_n) = \mathrm{firr}_t(C_n) =
\mathrm{irr}_t(C_n) = 0$. -/
theorem cycleGraph_irregularities_eq_zero (n : ℕ) :
    signedFibTotalIrregularity (cycleGraph n) = 0 ∧
      fibTotalIrregularity (cycleGraph n) = 0 ∧
      totalIrregularity (cycleGraph n) = 0 :=
  ⟨signedFibTotalIrregularity_eq_zero_of_isRegular (isRegular_cycleGraph n),
    fibTotalIrregularity_eq_zero_of_isRegular (isRegular_cycleGraph n),
    totalIrregularity_eq_zero_of_isRegular (isRegular_cycleGraph n)⟩

/-- For the path graph $P_n$ with $n \ge 2$, $\mathrm{firr}_t^\pm(P_n) = 4(n - 2)$. -/
theorem signedFibTotalIrregularity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    signedFibTotalIrregularity (pathGraph n) = 4 * (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let e : Bool ⊕ Fin m ≃ Fin (m + 2) :=
    { toFun := fun
        | .inl false => ⟨0, by omega⟩
        | .inl true => ⟨m + 1, by omega⟩
        | .inr k => ⟨(k : ℕ) + 1, by omega⟩
      invFun := fun i ↦
        if h0 : (i : ℕ) = 0 then .inl false
        else if hm : (i : ℕ) = m + 1 then .inl true
        else .inr ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
      left_inv := by
        rintro ((_ | _) | ⟨k, hk⟩)
        · simp
        · simp
        · simp [Nat.ne_of_lt hk]
      right_inv := fun ⟨i, hi⟩ ↦ by
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases hm : i = m + 1
          · subst hm; simp
          · simp only [h0, ↓reduceDIte, hm, Fin.mk.injEq]; omega }
  rw [signedFibTotalIrregularity_def, ← totalWeightIrregularity_comp_equiv e,
    totalWeightIrregularity_sum]
  have hinl : (((fun v : Fin (m + 2) ↦ signedFibWeight (pathGraph (m + 2)) v) ∘ e) ∘ Sum.inl) =
      fun _ : Bool ↦ (-1 : ℤ) := by
    ext (_ | _)
    · change signedFibWeight (pathGraph (m + 2)) ⟨0, by omega⟩ = -1
      rw [signedFibWeight_def, degree_pathGraph_zero (by omega)]; simp
    · change signedFibWeight (pathGraph (m + 2)) ⟨m + 2 - 1, by omega⟩ = -1
      rw [signedFibWeight_def, degree_pathGraph_last (by omega)]; simp
  have hinr : (((fun v : Fin (m + 2) ↦ signedFibWeight (pathGraph (m + 2)) v) ∘ e) ∘ Sum.inr) =
      fun _ : Fin m ↦ (1 : ℤ) := by
    ext ⟨k, hk⟩
    change signedFibWeight (pathGraph (m + 2)) ⟨k + 1, by omega⟩ = 1
    rw [signedFibWeight_def, degree_pathGraph_internal
      (i := (⟨k + 1, by omega⟩ : Fin (m + 2))) (Nat.succ_pos k) (by dsimp; omega)]
    simp
  have hcross : ∑ b : Bool, ∑ k : Fin m,
      (((fun v : Fin (m + 2) ↦ signedFibWeight (pathGraph (m + 2)) v) ∘ e) (Sum.inl b) -
        ((fun v : Fin (m + 2) ↦ signedFibWeight (pathGraph (m + 2)) v) ∘ e) (Sum.inr k)).natAbs =
      ∑ _ : Bool, ∑ _ : Fin m, 2 :=
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      have hb := congrFun hinl b; have hk := congrFun hinr k
      simp only [Function.comp_apply] at hb hk ⊢; rw [hb, hk]; rfl
  rw [hinl, hinr, (totalWeightIrregularity_eq_zero_iff _).mpr fun _ _ ↦ rfl,
    (totalWeightIrregularity_eq_zero_iff _).mpr fun _ _ ↦ rfl, zero_add, zero_add, hcross]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  omega

/-- Integer-cast formula $\mathrm{firr}_t^\pm(P_n) = 4(n - 2)$ for $n \ge 2$. -/
theorem cast_signedFibTotalIrregularity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (signedFibTotalIrregularity (pathGraph n) : ℤ) = 4 * ((n : ℤ) - 2) := by
  rw [signedFibTotalIrregularity_pathGraph hn, Nat.cast_mul, Nat.cast_sub hn]; rfl

end SignedFib

end Papers.arxiv_1406_6168
