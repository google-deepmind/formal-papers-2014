module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil P Michnicki, "3-d topological quantum
   memory with a power-law energy barrier", arXiv:1406.4227, https://arxiv.org/abs/1406.4227,
   DOI: https://doi.org/10.1103/PhysRevLett.113.130501. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1406_4227.WeldedExamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit 3D Local Lattice Embedding of the Cubic Welded Solid Code

This module constructs an explicit finite-density, geometrically local embedding of the 3D cubic
lattice of welded solid codes `cubicWeldedCode R N hR hN` into the integer lattice
$[0, 6 R N)^3 \subset \mathbb{Z}^3$ for all $R \ge 2$ and $N \ge 5$ (`main.tex:141-149`, Fig. 4).

## Main definitions

* `Papers.«arxiv-1406.4227».linfDist`: $\ell_\infty$ distance on $\mathbb{Z}^3$.
* `Papers.«arxiv-1406.4227».weldPos`, `Papers.«arxiv-1406.4227».edgePos`,
  `Papers.«arxiv-1406.4227».embedCubicQubit`: explicit embedding of
  `WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N` into $[0, 6 R N)^3 \subset \mathbb{Z}^3$.

## Main results

* `Papers.«arxiv-1406.4227».embedCubicQubit_mem_box`: every qubit lies in $[0, 6 R N)^3$.
* `Papers.«arxiv-1406.4227».embedCubicQubit_finite_density`: every $\mathbb{Z}^3$ lattice site
  hosts at most `31` qubits.
* `Papers.«arxiv-1406.4227».cubicWeldedCode_xCheck_locality`,
  `Papers.«arxiv-1406.4227».cubicWeldedCode_zCheck_locality`: every $X$-check and $Z$-check has
  $\ell_\infty$ diameter at most `62`.
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped Matrix

namespace Papers.arxiv_1406_4227

/-! ### 1. Integer $\ell_\infty$ Metric and Discrete Interpolation Helpers -/

/-- The $\ell_\infty$ distance between two sites in $\mathbb{Z}^3$. -/
def linfDist (p q : ℤ × ℤ × ℤ) : ℕ :=
  max (Int.natAbs (p.1 - q.1)) (max (Int.natAbs (p.2.1 - q.2.1)) (Int.natAbs (p.2.2 - q.2.2)))

theorem linfDist_eq (p q : ℤ × ℤ × ℤ) :
    linfDist p q =
      max (Int.natAbs (p.1 - q.1))
        (max (Int.natAbs (p.2.1 - q.2.1)) (Int.natAbs (p.2.2 - q.2.2))) := by rfl

theorem linfDist_self (p : ℤ × ℤ × ℤ) : linfDist p p = 0 := by
  simp [linfDist]

theorem linfDist_comm (p q : ℤ × ℤ × ℤ) : linfDist p q = linfDist q p := by
  simp only [linfDist]
  congr 1
  · rw [← Int.natAbs_neg, neg_sub]
  · congr 1
    · rw [← Int.natAbs_neg, neg_sub]
    · rw [← Int.natAbs_neg, neg_sub]

theorem linfDist_triangle (p q r : ℤ × ℤ × ℤ) :
    linfDist p r ≤ linfDist p q + linfDist q r := by
  simp only [linfDist]
  have h1 : Int.natAbs (p.1 - r.1) ≤ Int.natAbs (p.1 - q.1) + Int.natAbs (q.1 - r.1) := by
    have heq : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by ring
    rw [heq]; exact Int.natAbs_add_le _ _
  have h2 : Int.natAbs (p.2.1 - r.2.1) ≤
      Int.natAbs (p.2.1 - q.2.1) + Int.natAbs (q.2.1 - r.2.1) := by
    have heq : p.2.1 - r.2.1 = (p.2.1 - q.2.1) + (q.2.1 - r.2.1) := by ring
    rw [heq]; exact Int.natAbs_add_le _ _
  have h3 : Int.natAbs (p.2.2 - r.2.2) ≤
      Int.natAbs (p.2.2 - q.2.2) + Int.natAbs (q.2.2 - r.2.2) := by
    have heq : p.2.2 - r.2.2 = (p.2.2 - q.2.2) + (q.2.2 - r.2.2) := by ring
    rw [heq]; exact Int.natAbs_add_le _ _
  omega

private lemma nat_div_step_ge (a b m : ℕ) (hm : 0 < m) (hbm : m ≤ b) :
    (a * b) / m + 1 ≤ ((a + 1) * b) / m := by
  have h1 : a * b + m ≤ (a + 1) * b := by nlinarith
  calc (a * b) / m + 1 = (a * b + m) / m := (Nat.add_div_right (a * b) hm).symm
    _ ≤ ((a + 1) * b) / m := Nat.div_le_div_right h1

private lemma nat_div_strictMono {b m : ℕ} (hm : 0 < m) (hbm : m ≤ b) :
    StrictMono (fun a : ℕ ↦ (a * b) / m) := by
  refine strictMono_nat_of_lt_succ fun a ↦ ?_
  have h := nat_div_step_ge a b m hm hbm
  omega

private lemma nat_div_step_le (a b m : ℕ) (hm : 0 < m) :
    ((a + 1) * b) / m ≤ (a * b) / m + b / m + 1 := by
  have h1 := Nat.div_add_mod (a * b) m
  have h2 := Nat.div_add_mod b m
  have h3 := Nat.mod_lt (a * b) hm
  have h4 := Nat.mod_lt b hm
  have hbound : (a + 1) * b < m * ((a * b) / m + b / m + 2) := by nlinarith
  have hlt := Nat.div_lt_of_lt_mul hbound
  omega

private lemma nat_div_arg_step_le (t b m : ℕ) (ht : t ≤ m) (hm : 0 < m) :
    (t * (b + 1)) / m ≤ (t * b) / m + 1 := by
  have h1 : t * (b + 1) ≤ t * b + m := by nlinarith
  calc (t * (b + 1)) / m ≤ (t * b + m) / m := Nat.div_le_div_right h1
    _ = (t * b) / m + 1 := Nat.add_div_right (t * b) hm

private lemma nat_div_arg_mono (t b m : ℕ) : (t * b) / m ≤ (t * (b + 1)) / m :=
  Nat.div_le_div_right (by nlinarith)

private lemma nat_mul_div_le_self (t b m : ℕ) (ht : t ≤ m) : (t * b) / m ≤ b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Nat.div_le_of_le_mul (by nlinarith)

private lemma nat_mul_div_lt_self (t b m : ℕ) (ht : t < m) (hb : 0 < b) : (t * b) / m < b := by
  have hm : 0 < m := by omega
  exact Nat.div_lt_of_lt_mul (by nlinarith)

private lemma natAbs_sub_nat_le {a b k : ℕ} (h1 : a ≤ b + k) (h2 : b ≤ a + k) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ k := by omega

/-! ### 2. Explicit 3D Integer Lattice Embedding `embedCubicQubit` (`R ≥ 2, N ≥ 5`) -/

section CubicLatticeEmbedding

/-- Weld-surface integer coordinate of vertex `(a, b, c) ∈ Fin R^3`, point `(i, j) ∈ Fin N^2`:
$(6 N a + i,\; 6 N b + j,\; 6 N c)$. -/
def weldPos {R N : ℕ} (v : Fin R × Fin R × Fin R) (i j : Fin N) : ℤ × ℤ × ℤ :=
  ((6 * N * v.1.val + i.val : ℕ), (6 * N * v.2.1.val + j.val : ℕ), (6 * N * v.2.2.val : ℕ))

private def archD (N : ℕ) : ℕ := N - 2
private def archM1 (N : ℕ) : ℕ := (N - 2) / 3
private def archM2 (N : ℕ) : ℕ := (N - 2) - (N - 2) / 3

/-- 3-segment concentric-arch / straight-column coordinate of step `t : Fin (N - 1)` along
3D cubic-grid edge `e : Grid3DEdge R` at transverse coordinates `(i, j) : Fin N × Fin N`
(`R ≥ 2`, `N ≥ 5`, `main.tex:141-148`). -/
def edgePos {R N : ℕ} (e : Grid3DEdge R) (i j : Fin N) (t : Fin (N - 1)) : ℤ × ℤ × ℤ :=
  match e with
  | .xEdge a b c =>
    if t.val ≤ archM1 N then
      ((6 * N * a.val + i.val : ℕ), (6 * N * b.val + j.val : ℕ),
       (6 * N * c.val + (t.val * (2 * N + i.val)) / archM1 N : ℕ))
    else if t.val ≤ archM2 N then
      ((6 * N * a.val + i.val + ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) : ℕ),
       (6 * N * b.val + j.val : ℕ),
       (6 * N * c.val + 2 * N + i.val : ℕ))
    else
      ((6 * N * (a.val + 1) + i.val : ℕ), (6 * N * b.val + j.val : ℕ),
       (6 * N * c.val + ((archD N - t.val) * (2 * N + i.val)) / archM1 N : ℕ))
  | .yEdge a b c =>
    if t.val ≤ archM1 N then
      ((6 * N * a.val + i.val : ℕ), (6 * N * b.val + j.val : ℕ),
       (6 * N * c.val + (t.val * (2 * N + j.val)) / archM1 N : ℕ))
    else if t.val ≤ archM2 N then
      ((6 * N * a.val + i.val : ℕ),
       (6 * N * b.val + j.val + ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) : ℕ),
       (6 * N * c.val + 2 * N + j.val : ℕ))
    else
      ((6 * N * a.val + i.val : ℕ), (6 * N * (b.val + 1) + j.val : ℕ),
       (6 * N * c.val + ((archD N - t.val) * (2 * N + j.val)) / archM1 N : ℕ))
  | .zEdge a b c =>
    ((6 * N * a.val + i.val : ℕ), (6 * N * b.val + j.val : ℕ),
     (6 * N * c.val + (t.val * (6 * N)) / archD N : ℕ))

/-- Explicit embedding of every physical qubit of `cubicWeldedCode R N hR hN` into $\mathbb{Z}^3$
(`main.tex:141-148`). -/
def embedCubicQubit {R N : ℕ} (hN : 5 ≤ N) :
    WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N → ℤ × ℤ × ℤ
  | .weld v i j => weldPos v i j
  | .bulkZ e i j k => edgePos e i j ⟨k.val + 1, by omega⟩
  | .bulkX e i j k => edgePos e ⟨i.val, by omega⟩ j ⟨k.val, by omega⟩
  | .bulkY e i j k => edgePos e i ⟨j.val, by omega⟩ ⟨k.val, by omega⟩

private lemma edgePos_zero {R N : ℕ} (hR : 2 ≤ R) (hN : 5 ≤ N)
    (e : Grid3DEdge R) (i j : Fin N) :
    edgePos e i j ⟨0, by omega⟩ = weldPos ((grid3DOriented R hR).src e) i j := by
  rw [grid3DOriented_src]
  cases e <;>
    simp [edgePos, weldPos, grid3DEdgeSrc_xEdge, grid3DEdgeSrc_yEdge, grid3DEdgeSrc_zEdge]

private lemma edgePos_last {R N : ℕ} (hR : 2 ≤ R) (hN : 5 ≤ N)
    (e : Grid3DEdge R) (i j : Fin N) :
    edgePos e i j ⟨N - 2, by omega⟩ = weldPos ((grid3DOriented R hR).dst e) i j := by
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have h1 : ¬ (N - 2) ≤ archM1 N := by omega
  have h2 : ¬ (N - 2) ≤ archM2 N := by omega
  rw [grid3DOriented_dst]
  cases e with
  | xEdge a b c =>
    simp [edgePos, weldPos, grid3DEdgeDst_xEdge, h1, h2, hd_def]
  | yEdge a b c =>
    simp [edgePos, weldPos, grid3DEdgeDst_yEdge, h1, h2, hd_def]
  | zEdge a b c =>
    have hdiv : ((N - 2) * (6 * N)) / archD N = 6 * N := by
      rw [hd_def]; exact Nat.mul_div_right (6 * N) (by omega)
    simp only [edgePos, weldPos, grid3DEdgeDst_zEdge, hdiv]
    ext <;> push_cast <;> ring

private lemma embedCubicQubit_zEdgeQubit {R N : ℕ} (hR : 2 ≤ R) (hN : 5 ≤ N)
    (e : Grid3DEdge R) (i j : Fin N) (t : Fin (N - 1)) :
    embedCubicQubit hN (zEdgeQubit (grid3DOriented R hR) N (by omega) e i j t) =
      edgePos e i j t := by
  by_cases h0 : t.val = 0
  · rw [zEdgeQubit_of_val_eq_zero _ N (by omega) e i j h0]
    have ht : t = ⟨0, by omega⟩ := Fin.ext h0
    rw [ht]; exact (edgePos_zero hR hN e i j).symm
  · by_cases htop : t.val = N - 2
    · rw [zEdgeQubit_of_val_eq_last _ N (by omega) e i j htop]
      have ht : t = ⟨N - 2, by omega⟩ := Fin.ext htop
      rw [ht]; exact (edgePos_last hR hN e i j).symm
    · rw [zEdgeQubit_of_interior _ N (by omega) e i j h0 htop]
      simp only [embedCubicQubit]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-! #### Bounding Box $[0, 6 R N)^3$ -/

private lemma nat_cast_lt_box {R N x : ℕ} (h : x < 6 * R * N) :
    (x : ℤ) < (6 * R * N : ℤ) := by
  have heq : ((6 * R * N : ℕ) : ℤ) = (6 * R * N : ℤ) := by push_cast; rfl
  rw [← heq]
  exact Nat.cast_lt.mpr h

private lemma edgePos_mem_box {R N : ℕ} (hN : 5 ≤ N) (e : Grid3DEdge R)
    (i j : Fin N) (t : Fin (N - 1)) :
    0 ≤ (edgePos e i j t).1 ∧ (edgePos e i j t).1 < (6 * R * N : ℤ) ∧
    0 ≤ (edgePos e i j t).2.1 ∧ (edgePos e i j t).2.1 < (6 * R * N : ℤ) ∧
    0 ≤ (edgePos e i j t).2.2 ∧ (edgePos e i j t).2.2 < (6 * R * N : ℤ) := by
  have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have hR1 : ∀ u : ℕ, u + 1 ≤ R → 6 * N * u + 6 * N ≤ 6 * R * N := fun u hu ↦ by
    rw [show 6 * R * N = 6 * N * R by ring, show 6 * N * u + 6 * N = 6 * N * (u + 1) by ring]
    exact Nat.mul_le_mul_left (6 * N) hu
  have hR2 : ∀ u : ℕ, u + 2 ≤ R → 6 * N * u + 12 * N ≤ 6 * R * N := fun u hu ↦ by
    rw [show 6 * R * N = 6 * N * R by ring, show 6 * N * u + 12 * N = 6 * N * (u + 2) by ring]
    exact Nat.mul_le_mul_left (6 * N) hu
  cases e with
  | xEdge a b c =>
    have ha1 : 6 * N * a.val + 12 * N ≤ 6 * R * N := hR2 a.val (by have := a.isLt; omega)
    have hb1 : 6 * N * b.val + 6 * N ≤ 6 * R * N := hR1 b.val (by have := b.isLt; omega)
    have hc1 : 6 * N * c.val + 6 * N ≤ 6 * R * N := hR1 c.val (by have := c.isLt; omega)
    simp only [edgePos]
    split_ifs with h1 h2
    · dsimp only
      have hz : (t.val * (2 * N + i.val)) / archM1 N ≤ 2 * N + i.val :=
        nat_mul_div_le_self _ _ _ h1
      exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
        nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩
    · dsimp only
      have hx : ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) ≤ 6 * N :=
        nat_mul_div_le_self _ _ _ (by omega)
      exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
        nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩
    · dsimp only
      have hz : ((archD N - t.val) * (2 * N + i.val)) / archM1 N ≤ 2 * N + i.val :=
        nat_mul_div_le_self _ _ _ (by omega)
      have ha_step : 6 * N * (a.val + 1) = 6 * N * a.val + 6 * N := by ring
      exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
        nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩
  | yEdge a b c =>
    have ha1 : 6 * N * a.val + 6 * N ≤ 6 * R * N := hR1 a.val (by have := a.isLt; omega)
    have hb1 : 6 * N * b.val + 12 * N ≤ 6 * R * N := hR2 b.val (by have := b.isLt; omega)
    have hc1 : 6 * N * c.val + 6 * N ≤ 6 * R * N := hR1 c.val (by have := c.isLt; omega)
    simp only [edgePos]
    split_ifs with h1 h2
    · dsimp only
      have hz : (t.val * (2 * N + j.val)) / archM1 N ≤ 2 * N + j.val :=
        nat_mul_div_le_self _ _ _ h1
      exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
        nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩
    · dsimp only
      have hy : ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) ≤ 6 * N :=
        nat_mul_div_le_self _ _ _ (by omega)
      exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
        nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩
    · dsimp only
      have hz : ((archD N - t.val) * (2 * N + j.val)) / archM1 N ≤ 2 * N + j.val :=
        nat_mul_div_le_self _ _ _ (by omega)
      have hb_step : 6 * N * (b.val + 1) = 6 * N * b.val + 6 * N := by ring
      exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
        nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩
  | zEdge a b c =>
    have ha1 : 6 * N * a.val + 6 * N ≤ 6 * R * N := hR1 a.val (by have := a.isLt; omega)
    have hb1 : 6 * N * b.val + 6 * N ≤ 6 * R * N := hR1 b.val (by have := b.isLt; omega)
    have hc1 : 6 * N * c.val + 12 * N ≤ 6 * R * N := hR2 c.val (by have := c.isLt; omega)
    have hz : (t.val * (6 * N)) / archD N ≤ 6 * N := nat_mul_div_le_self _ _ _ (by omega)
    simp only [edgePos]
    exact ⟨Nat.cast_nonneg _, nat_cast_lt_box (by omega), Nat.cast_nonneg _,
      nat_cast_lt_box (by omega), Nat.cast_nonneg _, nat_cast_lt_box (by omega)⟩

/-- Every physical qubit of `cubicWeldedCode R N hR hN` embeds into $[0, 6 R N)^3$. -/
theorem embedCubicQubit_mem_box {R N : ℕ} (hN : 5 ≤ N)
    (q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N) :
    0 ≤ (embedCubicQubit hN q).1 ∧ (embedCubicQubit hN q).1 < (6 * R * N : ℤ) ∧
    0 ≤ (embedCubicQubit hN q).2.1 ∧ (embedCubicQubit hN q).2.1 < (6 * R * N : ℤ) ∧
    0 ≤ (embedCubicQubit hN q).2.2 ∧ (embedCubicQubit hN q).2.2 < (6 * R * N : ℤ) := by
  cases q with
  | weld v i j =>
    have h1 := v.1.isLt; have h2 := v.2.1.isLt; have h3 := v.2.2.isLt
    have hi := i.isLt; have hj := j.isLt
    simp only [embedCubicQubit, weldPos]
    refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_⟩ <;>
      exact_mod_cast (by nlinarith)
  | bulkZ e i j k => exact edgePos_mem_box hN e i j ⟨k.val + 1, by omega⟩
  | bulkX e i j k => exact edgePos_mem_box hN e ⟨i.val, by omega⟩ j ⟨k.val, by omega⟩
  | bulkY e i j k => exact edgePos_mem_box hN e i ⟨j.val, by omega⟩ ⟨k.val, by omega⟩

/-! #### Finite Qubit Density ($\le 31$ Qubits per $\mathbb{Z}^3$ Site) -/

private lemma weldPos_inj {R N : ℕ} (hN : 5 ≤ N) :
    Function.Injective (fun p : (Fin R × Fin R × Fin R) × Fin N × Fin N ↦
      weldPos p.1 p.2.1 p.2.2) := by
  rintro ⟨⟨a₁, b₁, c₁⟩, i₁, j₁⟩ ⟨⟨a₂, b₂, c₂⟩, i₂, j₂⟩ h
  simp only [weldPos, Prod.mk.injEq, Nat.cast_inj] at h
  have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hj1 := j₁.isLt; have hj2 := j₂.isLt
  have ha : a₁.val = a₂.val ∧ i₁.val = i₂.val := by
    by_cases hlt : a₁.val < a₂.val
    · exfalso; nlinarith
    · by_cases hgt : a₂.val < a₁.val
      · exfalso; nlinarith
      · exact ⟨by omega, by nlinarith⟩
  have hb : b₁.val = b₂.val ∧ j₁.val = j₂.val := by
    by_cases hlt : b₁.val < b₂.val
    · exfalso; nlinarith
    · by_cases hgt : b₂.val < b₁.val
      · exfalso; nlinarith
      · exact ⟨by omega, by nlinarith⟩
  have hc : c₁.val = c₂.val := by nlinarith
  exact Prod.ext (Prod.ext (Fin.ext ha.1) (Prod.ext (Fin.ext hb.1) (Fin.ext hc)))
    (Prod.ext (Fin.ext ha.2) (Fin.ext hb.2))

private lemma mod_6N_uniq {N a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ < 6 * N) (hb₂ : b₂ < 6 * N)
    (h : 6 * N * a₁ + b₁ = 6 * N * a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hlt : a₁ < a₂
  · exfalso; nlinarith
  · by_cases hgt : a₂ < a₁
    · exfalso; nlinarith
    · exact ⟨by omega, by nlinarith⟩

private def edgePosTag {R N : ℕ} : Grid3DEdge R × Fin N × Fin N × Fin (N - 1) → Fin 10
  | ⟨.xEdge _ _ _, _, _, t⟩ =>
    if t.val ≤ archM1 N then 0
    else if t.val < archM2 N then 1
    else if t.val = archM2 N then 2
    else 3
  | ⟨.yEdge _ _ _, _, _, t⟩ =>
    if t.val ≤ archM1 N then 4
    else if t.val < archM2 N then 5
    else if t.val = archM2 N then 6
    else 7
  | ⟨.zEdge _ _ _, _, _, t⟩ => if t.val < archD N then 8 else 9

private lemma edgeTuple_ext {E : Type*} {N : ℕ} {e₁ e₂ : E} {i₁ i₂ j₁ j₂ : Fin N}
    {t₁ t₂ : Fin (N - 1)} (he : e₁ = e₂) (hi : i₁.val = i₂.val) (hj : j₁.val = j₂.val)
    (ht : t₁.val = t₂.val) : (e₁, i₁, j₁, t₁) = (e₂, i₂, j₂, t₂) :=
  Prod.ext he (Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext ht)))

private lemma edgePos_xEdge_inj {R N : ℕ} (hN : 5 ≤ N)
    {a₁ a₂ : Fin (R - 1)} {b₁ b₂ c₁ c₂ : Fin R} {i₁ i₂ j₁ j₂ : Fin N} {t₁ t₂ : Fin (N - 1)}
    (heq : edgePos (.xEdge a₁ b₁ c₁) i₁ j₁ t₁ = edgePos (.xEdge a₂ b₂ c₂) i₂ j₂ t₂)
    (htag : edgePosTag (.xEdge a₁ b₁ c₁, i₁, j₁, t₁) = edgePosTag (.xEdge a₂ b₂ c₂, i₂, j₂, t₂)) :
    (Grid3DEdge.xEdge a₁ b₁ c₁, i₁, j₁, t₁) = (.xEdge a₂ b₂ c₂, i₂, j₂, t₂) := by
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have hm1_pos : 0 < archM1 N := by omega
  simp only [edgePosTag] at htag
  by_cases hs1 : t₁.val ≤ archM1 N
  · have hs2 : t₂.val ≤ archM1 N := by
      by_contra hn; simp only [hs1, hn, ↓reduceIte] at htag
      split_ifs at htag <;> exact absurd htag (by decide)
    simp only [edgePos, hs1, hs2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
    obtain ⟨ha, hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
    obtain ⟨hb, hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
    have hz1 : (t₁.val * (2 * N + i₁.val)) / archM1 N < 6 * N := by
      have := nat_mul_div_le_self t₁.val (2 * N + i₁.val) (archM1 N) hs1; omega
    have hz2 : (t₂.val * (2 * N + i₂.val)) / archM1 N < 6 * N := by
      have := nat_mul_div_le_self t₂.val (2 * N + i₂.val) (archM1 N) hs2; omega
    obtain ⟨hc, htdiv⟩ := mod_6N_uniq hz1 hz2 heq.2.2
    rw [hi] at htdiv
    have ht : t₁.val = t₂.val :=
      (nat_div_strictMono hm1_pos (by omega : archM1 N ≤ 2 * N + i₂.val)).injective htdiv
    exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
  · by_cases h2a : t₁.val < archM2 N
    · have h2b : ¬ t₂.val ≤ archM1 N ∧ t₂.val < archM2 N := by
        simp only [hs1, h2a, ↓reduceIte] at htag
        by_cases hA : t₂.val ≤ archM1 N
        · simp [hA] at htag
        · by_cases hB : t₂.val < archM2 N
          · exact ⟨hA, hB⟩
          · simp only [hA, hB, ↓reduceIte] at htag
            split_ifs at htag <;> exact absurd htag (by decide)
      have hle1 : t₁.val ≤ archM2 N := by omega
      have hle2 : t₂.val ≤ archM2 N := by omega
      simp only [edgePos, hs1, hle1, h2b.1, hle2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
      obtain ⟨hb, hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
      have heqz : 6 * N * c₁.val + (2 * N + i₁.val) = 6 * N * c₂.val + (2 * N + i₂.val) := by omega
      obtain ⟨hc, hi'⟩ := mod_6N_uniq (by omega) (by omega) heqz
      have hi : i₁.val = i₂.val := by omega
      have hx1 : ((t₁.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) < 6 * N :=
        nat_mul_div_lt_self _ _ _ (by omega) (by omega)
      have hx2 : ((t₂.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) < 6 * N :=
        nat_mul_div_lt_self _ _ _ (by omega) (by omega)
      have heqx : 6 * N * a₁.val + ((t₁.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) =
          6 * N * a₂.val + ((t₂.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) := by omega
      obtain ⟨ha, htdiv⟩ := mod_6N_uniq hx1 hx2 heqx
      have ht' : t₁.val - archM1 N = t₂.val - archM1 N :=
        (nat_div_strictMono (by omega) (by omega : archM2 N - archM1 N ≤ 6 * N)).injective htdiv
      have ht : t₁.val = t₂.val := by omega
      exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
    · by_cases h3a : t₁.val = archM2 N
      · have h3b : t₂.val = archM2 N := by
          simp only [hs1, h2a, ↓reduceIte] at htag
          simp only [h3a, ↓reduceIte] at htag
          by_cases hA : t₂.val ≤ archM1 N
          · simp [hA] at htag
          · by_cases hB : t₂.val < archM2 N
            · simp [hA, hB] at htag
            · by_cases hC : t₂.val = archM2 N
              · exact hC
              · simp [hA, hB, hC] at htag
        have hns2 : ¬ t₂.val ≤ archM1 N := by omega
        have hle1 : t₁.val ≤ archM2 N := by omega
        have hle2 : t₂.val ≤ archM2 N := by omega
        simp only [edgePos, hs1, hle1, hns2, hle2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
        obtain ⟨hb, hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
        have heqz : 6 * N * c₁.val + (2 * N + i₁.val) =
            6 * N * c₂.val + (2 * N + i₂.val) := by omega
        obtain ⟨hc, hi'⟩ := mod_6N_uniq (by omega) (by omega) heqz
        have hi : i₁.val = i₂.val := by omega
        rw [h3a, h3b, Nat.mul_div_right (6 * N) (by omega)] at heq
        have ha : a₁.val = a₂.val := by nlinarith
        have ht : t₁.val = t₂.val := h3a.trans h3b.symm
        exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
      · have h4a : ¬ t₁.val ≤ archM2 N := by omega
        have h4b : ¬ t₂.val ≤ archM1 N ∧ ¬ t₂.val ≤ archM2 N := by
          simp only [hs1, h2a, h3a, ↓reduceIte] at htag
          by_cases hA : t₂.val ≤ archM1 N
          · simp [hA] at htag
          · by_cases hB : t₂.val < archM2 N
            · simp [hA, hB] at htag
            · by_cases hC : t₂.val = archM2 N
              · simp only [hA, hB, ↓reduceIte] at htag; simp [hC] at htag
              · exact ⟨hA, by omega⟩
        simp only [edgePos, hs1, h4a, h4b.1, h4b.2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
        obtain ⟨ha', hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
        have ha : a₁.val = a₂.val := by omega
        obtain ⟨hb, hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
        have hz1 : ((archD N - t₁.val) * (2 * N + i₁.val)) / archM1 N < 6 * N := by
          have := nat_mul_div_le_self (archD N - t₁.val) (2 * N + i₁.val) (archM1 N) (by omega)
          omega
        have hz2 : ((archD N - t₂.val) * (2 * N + i₂.val)) / archM1 N < 6 * N := by
          have := nat_mul_div_le_self (archD N - t₂.val) (2 * N + i₂.val) (archM1 N) (by omega)
          omega
        obtain ⟨hc, htdiv⟩ := mod_6N_uniq hz1 hz2 heq.2.2
        rw [hi] at htdiv
        have hdt : archD N - t₁.val = archD N - t₂.val :=
          (nat_div_strictMono hm1_pos (by omega : archM1 N ≤ 2 * N + i₂.val)).injective htdiv
        have ht : t₁.val = t₂.val := by have := t₁.isLt; have := t₂.isLt; omega
        exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht

private lemma edgePos_yEdge_inj {R N : ℕ} (hN : 5 ≤ N)
    {a₁ a₂ c₁ c₂ : Fin R} {b₁ b₂ : Fin (R - 1)} {i₁ i₂ j₁ j₂ : Fin N} {t₁ t₂ : Fin (N - 1)}
    (heq : edgePos (.yEdge a₁ b₁ c₁) i₁ j₁ t₁ = edgePos (.yEdge a₂ b₂ c₂) i₂ j₂ t₂)
    (htag : edgePosTag (.yEdge a₁ b₁ c₁, i₁, j₁, t₁) = edgePosTag (.yEdge a₂ b₂ c₂, i₂, j₂, t₂)) :
    (Grid3DEdge.yEdge a₁ b₁ c₁, i₁, j₁, t₁) = (.yEdge a₂ b₂ c₂, i₂, j₂, t₂) := by
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have hm1_pos : 0 < archM1 N := by omega
  simp only [edgePosTag] at htag
  by_cases hs1 : t₁.val ≤ archM1 N
  · have hs2 : t₂.val ≤ archM1 N := by
      by_contra hn; simp only [hs1, hn, ↓reduceIte] at htag
      split_ifs at htag <;> exact absurd htag (by decide)
    simp only [edgePos, hs1, hs2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
    obtain ⟨ha, hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
    obtain ⟨hb, hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
    have hz1 : (t₁.val * (2 * N + j₁.val)) / archM1 N < 6 * N := by
      have := nat_mul_div_le_self t₁.val (2 * N + j₁.val) (archM1 N) hs1; omega
    have hz2 : (t₂.val * (2 * N + j₂.val)) / archM1 N < 6 * N := by
      have := nat_mul_div_le_self t₂.val (2 * N + j₂.val) (archM1 N) hs2; omega
    obtain ⟨hc, htdiv⟩ := mod_6N_uniq hz1 hz2 heq.2.2
    rw [hj] at htdiv
    have ht : t₁.val = t₂.val :=
      (nat_div_strictMono hm1_pos (by omega : archM1 N ≤ 2 * N + j₂.val)).injective htdiv
    exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
  · by_cases h2a : t₁.val < archM2 N
    · have h2b : ¬ t₂.val ≤ archM1 N ∧ t₂.val < archM2 N := by
        simp only [hs1, h2a, ↓reduceIte] at htag
        by_cases hA : t₂.val ≤ archM1 N
        · simp [hA] at htag
        · by_cases hB : t₂.val < archM2 N
          · exact ⟨hA, hB⟩
          · simp only [hA, hB, ↓reduceIte] at htag
            split_ifs at htag <;> exact absurd htag (by decide)
      have hle1 : t₁.val ≤ archM2 N := by omega
      have hle2 : t₂.val ≤ archM2 N := by omega
      simp only [edgePos, hs1, hle1, h2b.1, hle2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
      obtain ⟨ha, hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
      have heqz : 6 * N * c₁.val + (2 * N + j₁.val) = 6 * N * c₂.val + (2 * N + j₂.val) := by omega
      obtain ⟨hc, hj'⟩ := mod_6N_uniq (by omega) (by omega) heqz
      have hj : j₁.val = j₂.val := by omega
      have hy1 : ((t₁.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) < 6 * N :=
        nat_mul_div_lt_self _ _ _ (by omega) (by omega)
      have hy2 : ((t₂.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) < 6 * N :=
        nat_mul_div_lt_self _ _ _ (by omega) (by omega)
      have heqy : 6 * N * b₁.val + ((t₁.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) =
          6 * N * b₂.val + ((t₂.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) := by omega
      obtain ⟨hb, htdiv⟩ := mod_6N_uniq hy1 hy2 heqy
      have ht' : t₁.val - archM1 N = t₂.val - archM1 N :=
        (nat_div_strictMono (by omega) (by omega : archM2 N - archM1 N ≤ 6 * N)).injective htdiv
      have ht : t₁.val = t₂.val := by omega
      exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
    · by_cases h3a : t₁.val = archM2 N
      · have h3b : t₂.val = archM2 N := by
          simp only [hs1, h2a, ↓reduceIte] at htag
          simp only [h3a, ↓reduceIte] at htag
          by_cases hA : t₂.val ≤ archM1 N
          · simp [hA] at htag
          · by_cases hB : t₂.val < archM2 N
            · simp [hA, hB] at htag
            · by_cases hC : t₂.val = archM2 N
              · exact hC
              · simp [hA, hB, hC] at htag
        have hns2 : ¬ t₂.val ≤ archM1 N := by omega
        have hle1 : t₁.val ≤ archM2 N := by omega
        have hle2 : t₂.val ≤ archM2 N := by omega
        simp only [edgePos, hs1, hle1, hns2, hle2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
        obtain ⟨ha, hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
        have heqz : 6 * N * c₁.val + (2 * N + j₁.val) =
            6 * N * c₂.val + (2 * N + j₂.val) := by omega
        obtain ⟨hc, hj'⟩ := mod_6N_uniq (by omega) (by omega) heqz
        have hj : j₁.val = j₂.val := by omega
        rw [h3a, h3b, Nat.mul_div_right (6 * N) (by omega)] at heq
        have hb : b₁.val = b₂.val := by nlinarith
        have ht : t₁.val = t₂.val := h3a.trans h3b.symm
        exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
      · have h4a : ¬ t₁.val ≤ archM2 N := by omega
        have h4b : ¬ t₂.val ≤ archM1 N ∧ ¬ t₂.val ≤ archM2 N := by
          simp only [hs1, h2a, h3a, ↓reduceIte] at htag
          by_cases hA : t₂.val ≤ archM1 N
          · simp [hA] at htag
          · by_cases hB : t₂.val < archM2 N
            · simp [hA, hB] at htag
            · by_cases hC : t₂.val = archM2 N
              · simp only [hA, hB, ↓reduceIte] at htag; simp [hC] at htag
              · exact ⟨hA, by omega⟩
        simp only [edgePos, hs1, h4a, h4b.1, h4b.2, ↓reduceIte, Prod.mk.injEq, Nat.cast_inj] at heq
        obtain ⟨ha, hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
        obtain ⟨hb', hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
        have hb : b₁.val = b₂.val := by omega
        have hz1 : ((archD N - t₁.val) * (2 * N + j₁.val)) / archM1 N < 6 * N := by
          have := nat_mul_div_le_self (archD N - t₁.val) (2 * N + j₁.val) (archM1 N) (by omega)
          omega
        have hz2 : ((archD N - t₂.val) * (2 * N + j₂.val)) / archM1 N < 6 * N := by
          have := nat_mul_div_le_self (archD N - t₂.val) (2 * N + j₂.val) (archM1 N) (by omega)
          omega
        obtain ⟨hc, htdiv⟩ := mod_6N_uniq hz1 hz2 heq.2.2
        rw [hj] at htdiv
        have hdt : archD N - t₁.val = archD N - t₂.val :=
          (nat_div_strictMono hm1_pos (by omega : archM1 N ≤ 2 * N + j₂.val)).injective htdiv
        have ht : t₁.val = t₂.val := by have := t₁.isLt; have := t₂.isLt; omega
        exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht

private lemma edgePos_zEdge_inj {R N : ℕ} (hN : 5 ≤ N)
    {a₁ a₂ b₁ b₂ : Fin R} {c₁ c₂ : Fin (R - 1)} {i₁ i₂ j₁ j₂ : Fin N} {t₁ t₂ : Fin (N - 1)}
    (heq : edgePos (.zEdge a₁ b₁ c₁) i₁ j₁ t₁ = edgePos (.zEdge a₂ b₂ c₂) i₂ j₂ t₂)
    (htag : edgePosTag (.zEdge a₁ b₁ c₁, i₁, j₁, t₁) = edgePosTag (.zEdge a₂ b₂ c₂, i₂, j₂, t₂)) :
    (Grid3DEdge.zEdge a₁ b₁ c₁, i₁, j₁, t₁) = (.zEdge a₂ b₂ c₂, i₂, j₂, t₂) := by
  have hd_def : archD N = N - 2 := rfl
  have hd_pos : 0 < archD N := by omega
  simp only [edgePosTag] at htag
  simp only [edgePos, Prod.mk.injEq, Nat.cast_inj] at heq
  obtain ⟨ha, hi⟩ := mod_6N_uniq (by omega) (by omega) heq.1
  obtain ⟨hb, hj⟩ := mod_6N_uniq (by omega) (by omega) heq.2.1
  by_cases hlt1 : t₁.val < archD N
  · have hlt2 : t₂.val < archD N := by
      by_contra hn; simp [hlt1, hn] at htag
    have hz1 : (t₁.val * (6 * N)) / archD N < 6 * N := nat_mul_div_lt_self _ _ _ hlt1 (by omega)
    have hz2 : (t₂.val * (6 * N)) / archD N < 6 * N := nat_mul_div_lt_self _ _ _ hlt2 (by omega)
    obtain ⟨hc, htdiv⟩ := mod_6N_uniq hz1 hz2 heq.2.2
    have ht : t₁.val = t₂.val :=
      (nat_div_strictMono hd_pos (by omega : archD N ≤ 6 * N)).injective htdiv
    exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj ht
  · have hlt2 : ¬ t₂.val < archD N := by
      intro h; simp [hlt1, h] at htag
    have hd1 : t₁.val = archD N := by have := t₁.isLt; omega
    have hd2 : t₂.val = archD N := by have := t₂.isLt; omega
    rw [hd1, hd2, Nat.mul_div_right (6 * N) hd_pos] at heq
    have hc : c₁.val = c₂.val := by nlinarith
    exact edgeTuple_ext (by rw [Fin.ext ha, Fin.ext hb, Fin.ext hc]) hi hj (hd1.trans hd2.symm)

private lemma edgePos_fiber_card_le {R N : ℕ} (hN : 5 ≤ N) (p : ℤ × ℤ × ℤ) :
    (Finset.univ.filter fun u : Grid3DEdge R × Fin N × Fin N × Fin (N - 1) ↦
      edgePos u.1 u.2.1 u.2.2.1 u.2.2.2 = p).card ≤ 10 := by
  let S := Finset.univ.filter fun u : Grid3DEdge R × Fin N × Fin N × Fin (N - 1) ↦
    edgePos u.1 u.2.1 u.2.2.1 u.2.2.2 = p
  have hinj : Set.InjOn (@edgePosTag R N) (S : Set _) := by
    intro ⟨e₁, i₁, j₁, t₁⟩ h₁ ⟨e₂, i₂, j₂, t₂⟩ h₂ htag
    have heq : edgePos e₁ i₁ j₁ t₁ = edgePos e₂ i₂ j₂ t₂ :=
      (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    cases e₁ <;> cases e₂
    · exact edgePos_xEdge_inj hN heq htag
    · exfalso; simp only [edgePosTag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · exfalso; simp only [edgePosTag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · exfalso; simp only [edgePosTag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · exact edgePos_yEdge_inj hN heq htag
    · exfalso; simp only [edgePosTag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · exfalso; simp only [edgePosTag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · exfalso; simp only [edgePosTag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · exact edgePos_zEdge_inj hN heq htag
  have h := Finset.card_le_card_of_injOn edgePosTag (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using h

private def isWeldQubit {V E : Type*} {N : ℕ} : WeldedQubit V E N → Bool
  | .weld _ _ _ => true
  | _ => false

private def isBulkZQubit {V E : Type*} {N : ℕ} : WeldedQubit V E N → Bool
  | .bulkZ _ _ _ _ => true
  | _ => false

private def isBulkXQubit {V E : Type*} {N : ℕ} : WeldedQubit V E N → Bool
  | .bulkX _ _ _ _ => true
  | _ => false

private def isBulkYQubit {V E : Type*} {N : ℕ} : WeldedQubit V E N → Bool
  | .bulkY _ _ _ _ => true
  | _ => false

/-- **Finite Density Theorem (`main.tex:141-148`)**: Every integer lattice site
$p \in \mathbb{Z}^3$ hosts at most `31` physical qubits of `cubicWeldedCode R N hR hN`
(uniformly independent of $R$ and $N$). -/
theorem embedCubicQubit_finite_density {R N : ℕ} (hN : 5 ≤ N) (p : ℤ × ℤ × ℤ) :
    (Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
      embedCubicQubit hN q = p).card ≤ 31 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    embedCubicQubit hN q = p
  let SW := S.filter fun q ↦ isWeldQubit q = true
  let SZ := S.filter fun q ↦ isBulkZQubit q = true
  let SX := S.filter fun q ↦ isBulkXQubit q = true
  let SY := S.filter fun q ↦ isBulkYQubit q = true
  have hsub : S ⊆ SW ∪ (SZ ∪ (SX ∪ SY)) := by
    intro q hq
    cases q with
    | weld _ _ _ => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, rfl⟩)
    | bulkZ _ _ _ _ =>
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, rfl⟩))
    | bulkX _ _ _ _ =>
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, rfl⟩)))
    | bulkY _ _ _ _ =>
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, rfl⟩)))
  have hW : SW.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro q₁ h₁ q₂ h₂
    have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    have ht₁ := (Finset.mem_filter.mp h₁).2
    have ht₂ := (Finset.mem_filter.mp h₂).2
    cases q₁ with
    | weld v₁ i₁ j₁ =>
      cases q₂ with
      | weld v₂ i₂ j₂ =>
        have heq : weldPos v₁ i₁ j₁ = weldPos v₂ i₂ j₂ := hp₁.trans hp₂.symm
        have hinj := weldPos_inj hN (a₁ := (v₁, i₁, j₁)) (a₂ := (v₂, i₂, j₂)) heq
        simp only [Prod.mk.injEq] at hinj
        rw [hinj.1, hinj.2.1, hinj.2.2]
      | bulkZ _ _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => simp [isWeldQubit] at ht₂
    | bulkZ _ _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => simp [isWeldQubit] at ht₁
  let Ep := Finset.univ.filter fun u : Grid3DEdge R × Fin N × Fin N × Fin (N - 1) ↦
    edgePos u.1 u.2.1 u.2.2.1 u.2.2.2 = p
  have hE : Ep.card ≤ 10 := edgePos_fiber_card_le hN p
  have hZ : SZ.card ≤ 10 := by
    rcases SZ.eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
    · simp [hemp]
    · have ht₀ := (Finset.mem_filter.mp hq₀).2
      cases q₀ with
      | weld _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => simp [isBulkZQubit] at ht₀
      | bulkZ e₀ i₀ j₀ k₀ =>
        let f : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N →
            Grid3DEdge R × Fin N × Fin N × Fin (N - 1) := fun
          | .bulkZ e i j k => (e, i, j, ⟨k.val + 1, by omega⟩)
          | _ => (e₀, i₀, j₀, ⟨k₀.val + 1, by omega⟩)
        have hmem : ∀ q ∈ SZ, f q ∈ Ep := by
          intro q hq
          have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have ht := (Finset.mem_filter.mp hq).2
          cases q with
          | bulkZ _ _ _ _ => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
          | weld _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => simp [isBulkZQubit] at ht
        have hinj : Set.InjOn f (SZ : Set _) := by
          intro q₁ h₁ q₂ h₂ hf
          have ht₁ := (Finset.mem_filter.mp h₁).2
          have ht₂ := (Finset.mem_filter.mp h₂).2
          cases q₁ with
          | bulkZ e₁ i₁ j₁ k₁ =>
            cases q₂ with
            | bulkZ e₂ i₂ j₂ k₂ =>
              simp only [f, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl, rfl, hk⟩ := hf
              have hk' := congrArg Fin.val hk
              dsimp only at hk'
              congr 1; exact Fin.ext (by omega)
            | weld _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => simp [isBulkZQubit] at ht₂
          | weld _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => simp [isBulkZQubit] at ht₁
        exact (Finset.card_le_card_of_injOn f hmem hinj).trans hE
  have hX : SX.card ≤ 10 := by
    rcases SX.eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
    · simp [hemp]
    · have ht₀ := (Finset.mem_filter.mp hq₀).2
      cases q₀ with
      | weld _ _ _ | bulkZ _ _ _ _ | bulkY _ _ _ _ => simp [isBulkXQubit] at ht₀
      | bulkX e₀ i₀ j₀ k₀ =>
        let f : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N →
            Grid3DEdge R × Fin N × Fin N × Fin (N - 1) := fun
          | .bulkX e i j k => (e, ⟨i.val, by omega⟩, j, ⟨k.val, by omega⟩)
          | _ => (e₀, ⟨i₀.val, by omega⟩, j₀, ⟨k₀.val, by omega⟩)
        have hmem : ∀ q ∈ SX, f q ∈ Ep := by
          intro q hq
          have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have ht := (Finset.mem_filter.mp hq).2
          cases q with
          | bulkX _ _ _ _ => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
          | weld _ _ _ | bulkZ _ _ _ _ | bulkY _ _ _ _ => simp [isBulkXQubit] at ht
        have hinj : Set.InjOn f (SX : Set _) := by
          intro q₁ h₁ q₂ h₂ hf
          have ht₁ := (Finset.mem_filter.mp h₁).2
          have ht₂ := (Finset.mem_filter.mp h₂).2
          cases q₁ with
          | bulkX e₁ i₁ j₁ k₁ =>
            cases q₂ with
            | bulkX e₂ i₂ j₂ k₂ =>
              simp only [f, Prod.mk.injEq] at hf
              obtain ⟨rfl, hi, rfl, hk⟩ := hf
              have hi' := congrArg Fin.val hi
              have hk' := congrArg Fin.val hk
              dsimp only at hi' hk'
              rw [Fin.ext hi', Fin.ext hk']
            | weld _ _ _ | bulkZ _ _ _ _ | bulkY _ _ _ _ => simp [isBulkXQubit] at ht₂
          | weld _ _ _ | bulkZ _ _ _ _ | bulkY _ _ _ _ => simp [isBulkXQubit] at ht₁
        exact (Finset.card_le_card_of_injOn f hmem hinj).trans hE
  have hY : SY.card ≤ 10 := by
    rcases SY.eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
    · simp [hemp]
    · have ht₀ := (Finset.mem_filter.mp hq₀).2
      cases q₀ with
      | weld _ _ _ | bulkZ _ _ _ _ | bulkX _ _ _ _ => simp [isBulkYQubit] at ht₀
      | bulkY e₀ i₀ j₀ k₀ =>
        let f : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N →
            Grid3DEdge R × Fin N × Fin N × Fin (N - 1) := fun
          | .bulkY e i j k => (e, i, ⟨j.val, by omega⟩, ⟨k.val, by omega⟩)
          | _ => (e₀, i₀, ⟨j₀.val, by omega⟩, ⟨k₀.val, by omega⟩)
        have hmem : ∀ q ∈ SY, f q ∈ Ep := by
          intro q hq
          have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have ht := (Finset.mem_filter.mp hq).2
          cases q with
          | bulkY _ _ _ _ => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
          | weld _ _ _ | bulkZ _ _ _ _ | bulkX _ _ _ _ => simp [isBulkYQubit] at ht
        have hinj : Set.InjOn f (SY : Set _) := by
          intro q₁ h₁ q₂ h₂ hf
          have ht₁ := (Finset.mem_filter.mp h₁).2
          have ht₂ := (Finset.mem_filter.mp h₂).2
          cases q₁ with
          | bulkY e₁ i₁ j₁ k₁ =>
            cases q₂ with
            | bulkY e₂ i₂ j₂ k₂ =>
              simp only [f, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl, hj, hk⟩ := hf
              have hj' := congrArg Fin.val hj
              have hk' := congrArg Fin.val hk
              dsimp only at hj' hk'
              rw [Fin.ext hj', Fin.ext hk']
            | weld _ _ _ | bulkZ _ _ _ _ | bulkX _ _ _ _ => simp [isBulkYQubit] at ht₂
          | weld _ _ _ | bulkZ _ _ _ _ | bulkX _ _ _ _ => simp [isBulkYQubit] at ht₁
        exact (Finset.card_le_card_of_injOn f hmem hinj).trans hE
  calc S.card ≤ (SW ∪ (SZ ∪ (SX ∪ SY))).card := Finset.card_le_card hsub
    _ ≤ SW.card + (SZ ∪ (SX ∪ SY)).card := Finset.card_union_le _ _
    _ ≤ SW.card + (SZ.card + (SX ∪ SY).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ SW.card + (SZ.card + (SX.card + SY.card)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
    _ ≤ 31 := by omega

/-! #### Geometric Locality ($\ell_\infty$ Check Diameter $\le 62$) -/

private lemma edgePos_step_i {R N : ℕ} (hN : 5 ≤ N) (e : Grid3DEdge R)
    (i : Fin (N - 1)) (j : Fin N) (t : Fin (N - 1)) :
    linfDist (edgePos e ⟨i.val, by omega⟩ j t) (edgePos e ⟨i.val + 1, by omega⟩ j t) ≤ 1 := by
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have hm1_pos : 0 < archM1 N := by omega
  cases e with
  | xEdge a b c =>
    simp only [edgePos, linfDist]
    split_ifs with h1 h2
    · dsimp only
      have hlo := nat_div_arg_mono t.val (2 * N + i.val) (archM1 N)
      have hhi := nat_div_arg_step_le t.val (2 * N + i.val) (archM1 N) h1 hm1_pos
      have hsub1 : Int.natAbs (((6 * N * a.val + i.val : ℕ) : ℤ) -
          ((6 * N * a.val + (i.val + 1) : ℕ) : ℤ)) ≤ 1 := by omega
      have hsub3 : Int.natAbs
          (((6 * N * c.val + (t.val * (2 * N + i.val)) / archM1 N : ℕ) : ℤ) -
           ((6 * N * c.val + (t.val * (2 * N + (i.val + 1))) / archM1 N : ℕ) : ℤ)) ≤ 1 := by
        have heq : 2 * N + (i.val + 1) = (2 * N + i.val) + 1 := by omega
        rw [heq]; omega
      simp only [sub_self, Int.natAbs_zero]
      omega
    · dsimp only
      have hsub1 : Int.natAbs
          (((6 * N * a.val + i.val +
              ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) : ℕ) : ℤ) -
           ((6 * N * a.val + (i.val + 1) +
              ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) : ℕ) : ℤ)) ≤ 1 := by
        omega
      have hsub3 : Int.natAbs (((6 * N * c.val + 2 * N + i.val : ℕ) : ℤ) -
          ((6 * N * c.val + 2 * N + (i.val + 1) : ℕ) : ℤ)) ≤ 1 := by omega
      simp only [sub_self, Int.natAbs_zero]
      omega
    · dsimp only
      have hlo := nat_div_arg_mono (archD N - t.val) (2 * N + i.val) (archM1 N)
      have hhi := nat_div_arg_step_le (archD N - t.val) (2 * N + i.val) (archM1 N)
        (by omega) hm1_pos
      have hsub1 : Int.natAbs (((6 * N * (a.val + 1) + i.val : ℕ) : ℤ) -
          ((6 * N * (a.val + 1) + (i.val + 1) : ℕ) : ℤ)) ≤ 1 := by omega
      have hsub3 : Int.natAbs
          (((6 * N * c.val + ((archD N - t.val) * (2 * N + i.val)) / archM1 N : ℕ) : ℤ) -
           ((6 * N * c.val +
              ((archD N - t.val) * (2 * N + (i.val + 1))) / archM1 N : ℕ) : ℤ)) ≤ 1 := by
        have heq : 2 * N + (i.val + 1) = (2 * N + i.val) + 1 := by omega
        rw [heq]; omega
      simp only [sub_self, Int.natAbs_zero]
      omega
  | yEdge a b c =>
    simp only [edgePos, linfDist]
    split_ifs <;> (dsimp only; simp only [sub_self, Int.natAbs_zero]; omega)
  | zEdge a b c =>
    simp only [edgePos, linfDist, sub_self, Int.natAbs_zero]; omega

private lemma edgePos_step_j {R N : ℕ} (hN : 5 ≤ N) (e : Grid3DEdge R)
    (i : Fin N) (j : Fin (N - 1)) (t : Fin (N - 1)) :
    linfDist (edgePos e i ⟨j.val, by omega⟩ t) (edgePos e i ⟨j.val + 1, by omega⟩ t) ≤ 1 := by
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have hm1_pos : 0 < archM1 N := by omega
  cases e with
  | xEdge a b c =>
    simp only [edgePos, linfDist]
    split_ifs <;> (dsimp only; simp only [sub_self, Int.natAbs_zero]; omega)
  | yEdge a b c =>
    simp only [edgePos, linfDist]
    split_ifs with h1 h2
    · dsimp only
      have hlo := nat_div_arg_mono t.val (2 * N + j.val) (archM1 N)
      have hhi := nat_div_arg_step_le t.val (2 * N + j.val) (archM1 N) h1 hm1_pos
      have hsub2 : Int.natAbs (((6 * N * b.val + j.val : ℕ) : ℤ) -
          ((6 * N * b.val + (j.val + 1) : ℕ) : ℤ)) ≤ 1 := by omega
      have hsub3 : Int.natAbs
          (((6 * N * c.val + (t.val * (2 * N + j.val)) / archM1 N : ℕ) : ℤ) -
           ((6 * N * c.val + (t.val * (2 * N + (j.val + 1))) / archM1 N : ℕ) : ℤ)) ≤ 1 := by
        have heq : 2 * N + (j.val + 1) = (2 * N + j.val) + 1 := by omega
        rw [heq]; omega
      simp only [sub_self, Int.natAbs_zero]
      omega
    · dsimp only
      have hsub2 : Int.natAbs
          (((6 * N * b.val + j.val +
              ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) : ℕ) : ℤ) -
           ((6 * N * b.val + (j.val + 1) +
              ((t.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) : ℕ) : ℤ)) ≤ 1 := by
        omega
      have hsub3 : Int.natAbs (((6 * N * c.val + 2 * N + j.val : ℕ) : ℤ) -
          ((6 * N * c.val + 2 * N + (j.val + 1) : ℕ) : ℤ)) ≤ 1 := by omega
      simp only [sub_self, Int.natAbs_zero]
      omega
    · dsimp only
      have hlo := nat_div_arg_mono (archD N - t.val) (2 * N + j.val) (archM1 N)
      have hhi := nat_div_arg_step_le (archD N - t.val) (2 * N + j.val) (archM1 N)
        (by omega) hm1_pos
      have hsub2 : Int.natAbs (((6 * N * (b.val + 1) + j.val : ℕ) : ℤ) -
          ((6 * N * (b.val + 1) + (j.val + 1) : ℕ) : ℤ)) ≤ 1 := by omega
      have hsub3 : Int.natAbs
          (((6 * N * c.val + ((archD N - t.val) * (2 * N + j.val)) / archM1 N : ℕ) : ℤ) -
           ((6 * N * c.val +
              ((archD N - t.val) * (2 * N + (j.val + 1))) / archM1 N : ℕ) : ℤ)) ≤ 1 := by
        have heq : 2 * N + (j.val + 1) = (2 * N + j.val) + 1 := by omega
        rw [heq]; omega
      simp only [sub_self, Int.natAbs_zero]
      omega
  | zEdge a b c =>
    simp only [edgePos, linfDist, sub_self, Int.natAbs_zero]; omega

private lemma edgePos_step_t {R N : ℕ} (hN : 5 ≤ N) (e : Grid3DEdge R)
    (i j : Fin N) (k : Fin (N - 2)) :
    linfDist (edgePos e i j ⟨k.val, by omega⟩) (edgePos e i j ⟨k.val + 1, by omega⟩) ≤ 31 := by
  have hd_def : archD N = N - 2 := rfl
  have hm1_def : archM1 N = (N - 2) / 3 := rfl
  have hm2_def : archM2 N = (N - 2) - (N - 2) / 3 := rfl
  have hm1_pos : 0 < archM1 N := by omega
  have hm2_sub : 0 < archM2 N - archM1 N := by omega
  have h6N_m2 : (6 * N) / (archM2 N - archM1 N) ≤ 30 := Nat.div_le_of_le_mul (by omega)
  have h3N_m1 : ∀ r < N, (2 * N + r) / archM1 N ≤ 20 := fun r hr ↦ Nat.div_le_of_le_mul (by omega)
  have h6N_d : (6 * N) / archD N ≤ 10 := Nat.div_le_of_le_mul (by omega)
  cases e with
  | xEdge a b c =>
    simp only [edgePos, linfDist]
    by_cases hk1 : k.val + 1 ≤ archM1 N
    · have hk0 : k.val ≤ archM1 N := by omega
      simp only [hk0, hk1, ↓reduceIte, sub_self, Int.natAbs_zero]
      have hge := nat_div_step_ge k.val (2 * N + i.val) (archM1 N) hm1_pos (by omega)
      have hle := nat_div_step_le k.val (2 * N + i.val) (archM1 N) hm1_pos
      have hbd := h3N_m1 i.val i.isLt
      omega
    · by_cases hk0 : k.val = archM1 N
      · have hle1 : k.val ≤ archM1 N := by omega
        have hle2 : k.val + 1 ≤ archM2 N := by omega
        simp only [hle1, hk1, hle2, ↓reduceIte, sub_self, Int.natAbs_zero]
        have hz1 : (k.val * (2 * N + i.val)) / archM1 N = 2 * N + i.val := by
          rw [hk0]; exact Nat.mul_div_right _ hm1_pos
        have hx2 : ((k.val + 1 - archM1 N) * (6 * N)) / (archM2 N - archM1 N) =
            (6 * N) / (archM2 N - archM1 N) := by
          rw [show k.val + 1 - archM1 N = 1 by omega, one_mul]
        rw [hz1, hx2]
        have hsub1 : Int.natAbs (((6 * N * a.val + i.val : ℕ) : ℤ) -
            ((6 * N * a.val + i.val + (6 * N) / (archM2 N - archM1 N) : ℕ) : ℤ)) ≤ 30 :=
          natAbs_sub_nat_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
            (Nat.add_le_add_left h6N_m2 _)
        have hsub3 : Int.natAbs (((6 * N * c.val + (2 * N + i.val) : ℕ) : ℤ) -
            ((6 * N * c.val + 2 * N + i.val : ℕ) : ℤ)) = 0 := by
          have : 6 * N * c.val + (2 * N + i.val) = 6 * N * c.val + 2 * N + i.val := by omega
          rw [this, sub_self, Int.natAbs_zero]
        omega
      · by_cases hk2 : k.val + 1 ≤ archM2 N
        · have hn0 : ¬ k.val ≤ archM1 N := by omega
          have hle0 : k.val ≤ archM2 N := by omega
          simp only [hn0, hle0, hk1, hk2, ↓reduceIte, sub_self, Int.natAbs_zero]
          have hsh : k.val + 1 - archM1 N = (k.val - archM1 N) + 1 := by omega
          rw [hsh]
          have hge := nat_div_step_ge (k.val - archM1 N) (6 * N) (archM2 N - archM1 N) hm2_sub
            (by omega)
          have hle := nat_div_step_le (k.val - archM1 N) (6 * N) (archM2 N - archM1 N) hm2_sub
          omega
        · by_cases hk2eq : k.val = archM2 N
          · have hn0 : ¬ k.val ≤ archM1 N := by omega
            have hle0 : k.val ≤ archM2 N := by omega
            simp only [hn0, hle0, hk1, hk2, ↓reduceIte, sub_self, Int.natAbs_zero]
            have hx1 : ((k.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) = 6 * N := by
              rw [hk2eq]; exact Nat.mul_div_right _ hm2_sub
            have hx_eq : 6 * N * a.val + i.val + 6 * N = 6 * N * (a.val + 1) + i.val := by ring
            rw [hx1, hx_eq, sub_self, Int.natAbs_zero]
            have hdt : archD N - (k.val + 1) + 1 = archM1 N := by omega
            have hge := nat_div_step_ge (archD N - (k.val + 1)) (2 * N + i.val) (archM1 N)
              hm1_pos (by omega)
            have hle := nat_div_step_le (archD N - (k.val + 1)) (2 * N + i.val) (archM1 N) hm1_pos
            rw [hdt, Nat.mul_div_right _ hm1_pos] at hge hle
            have hbd := h3N_m1 i.val i.isLt
            omega
          · have hn0 : ¬ k.val ≤ archM1 N := by omega
            have hn2 : ¬ k.val ≤ archM2 N := by omega
            simp only [hn0, hn2, hk1, hk2, ↓reduceIte, sub_self, Int.natAbs_zero]
            have hdt : archD N - k.val = (archD N - (k.val + 1)) + 1 := by have := k.isLt; omega
            rw [hdt]
            have hge := nat_div_step_ge (archD N - (k.val + 1)) (2 * N + i.val) (archM1 N)
              hm1_pos (by omega)
            have hle := nat_div_step_le (archD N - (k.val + 1)) (2 * N + i.val) (archM1 N) hm1_pos
            have hbd := h3N_m1 i.val i.isLt
            omega
  | yEdge a b c =>
    simp only [edgePos, linfDist]
    by_cases hk1 : k.val + 1 ≤ archM1 N
    · have hk0 : k.val ≤ archM1 N := by omega
      simp only [hk0, hk1, ↓reduceIte, sub_self, Int.natAbs_zero]
      have hge := nat_div_step_ge k.val (2 * N + j.val) (archM1 N) hm1_pos (by omega)
      have hle := nat_div_step_le k.val (2 * N + j.val) (archM1 N) hm1_pos
      have hbd := h3N_m1 j.val j.isLt
      omega
    · by_cases hk0 : k.val = archM1 N
      · have hle1 : k.val ≤ archM1 N := by omega
        have hle2 : k.val + 1 ≤ archM2 N := by omega
        simp only [hle1, hk1, hle2, ↓reduceIte, sub_self, Int.natAbs_zero]
        have hz1 : (k.val * (2 * N + j.val)) / archM1 N = 2 * N + j.val := by
          rw [hk0]; exact Nat.mul_div_right _ hm1_pos
        have hy2 : ((k.val + 1 - archM1 N) * (6 * N)) / (archM2 N - archM1 N) =
            (6 * N) / (archM2 N - archM1 N) := by
          rw [show k.val + 1 - archM1 N = 1 by omega, one_mul]
        rw [hz1, hy2]
        have hsub2 : Int.natAbs (((6 * N * b.val + j.val : ℕ) : ℤ) -
            ((6 * N * b.val + j.val + (6 * N) / (archM2 N - archM1 N) : ℕ) : ℤ)) ≤ 30 :=
          natAbs_sub_nat_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
            (Nat.add_le_add_left h6N_m2 _)
        have hsub3 : Int.natAbs (((6 * N * c.val + (2 * N + j.val) : ℕ) : ℤ) -
            ((6 * N * c.val + 2 * N + j.val : ℕ) : ℤ)) = 0 := by
          have : 6 * N * c.val + (2 * N + j.val) = 6 * N * c.val + 2 * N + j.val := by omega
          rw [this, sub_self, Int.natAbs_zero]
        omega
      · by_cases hk2 : k.val + 1 ≤ archM2 N
        · have hn0 : ¬ k.val ≤ archM1 N := by omega
          have hle0 : k.val ≤ archM2 N := by omega
          simp only [hn0, hle0, hk1, hk2, ↓reduceIte, sub_self, Int.natAbs_zero]
          have hsh : k.val + 1 - archM1 N = (k.val - archM1 N) + 1 := by omega
          rw [hsh]
          have hge := nat_div_step_ge (k.val - archM1 N) (6 * N) (archM2 N - archM1 N) hm2_sub
            (by omega)
          have hle := nat_div_step_le (k.val - archM1 N) (6 * N) (archM2 N - archM1 N) hm2_sub
          omega
        · by_cases hk2eq : k.val = archM2 N
          · have hn0 : ¬ k.val ≤ archM1 N := by omega
            have hle0 : k.val ≤ archM2 N := by omega
            simp only [hn0, hle0, hk1, hk2, ↓reduceIte, sub_self, Int.natAbs_zero]
            have hy1 : ((k.val - archM1 N) * (6 * N)) / (archM2 N - archM1 N) = 6 * N := by
              rw [hk2eq]; exact Nat.mul_div_right _ hm2_sub
            have hy_eq : 6 * N * b.val + j.val + 6 * N = 6 * N * (b.val + 1) + j.val := by ring
            rw [hy1, hy_eq, sub_self, Int.natAbs_zero]
            have hdt : archD N - (k.val + 1) + 1 = archM1 N := by omega
            have hge := nat_div_step_ge (archD N - (k.val + 1)) (2 * N + j.val) (archM1 N)
              hm1_pos (by omega)
            have hle := nat_div_step_le (archD N - (k.val + 1)) (2 * N + j.val) (archM1 N) hm1_pos
            rw [hdt, Nat.mul_div_right _ hm1_pos] at hge hle
            have hbd := h3N_m1 j.val j.isLt
            omega
          · have hn0 : ¬ k.val ≤ archM1 N := by omega
            have hn2 : ¬ k.val ≤ archM2 N := by omega
            simp only [hn0, hn2, hk1, hk2, ↓reduceIte, sub_self, Int.natAbs_zero]
            have hdt : archD N - k.val = (archD N - (k.val + 1)) + 1 := by have := k.isLt; omega
            rw [hdt]
            have hge := nat_div_step_ge (archD N - (k.val + 1)) (2 * N + j.val) (archM1 N)
              hm1_pos (by omega)
            have hle := nat_div_step_le (archD N - (k.val + 1)) (2 * N + j.val) (archM1 N) hm1_pos
            have hbd := h3N_m1 j.val j.isLt
            omega
  | zEdge a b c =>
    simp only [edgePos, linfDist, sub_self, Int.natAbs_zero]
    have hge := nat_div_step_ge k.val (6 * N) (archD N) (by omega) (by omega)
    have hle := nat_div_step_le k.val (6 * N) (archD N) (by omega)
    omega

/-- **Geometric Locality of $X$-Checks (`main.tex:141-148`)**: Every pair of physical qubits in the
support of any $X$-star check has $\ell_\infty$ distance at most `62`. -/
theorem cubicWeldedCode_xCheck_locality {R N : ℕ} (hR : 2 ≤ R) (hN : 5 ≤ N)
    (s : WeldedXCheck (Grid3DEdge R) N)
    {q₁ q₂ : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N}
    (h₁ : (cubicWeldedCode R N hR (by omega)).hX s q₁ ≠ 0)
    (h₂ : (cubicWeldedCode R N hR (by omega)).hX s q₂ ≠ 0) :
    linfDist (embedCubicQubit hN q₁) (embedCubicQubit hN q₂) ≤ 62 := by
  let anchor := edgePos s.edge s.i s.j ⟨s.k.val, by omega⟩
  have hanchor : ∀ q, (cubicWeldedCode R N hR (by omega)).hX s q ≠ 0 →
      linfDist (embedCubicQubit hN q) anchor ≤ 31 := by
    intro q hq
    rw [hX_cubicWeldedCode] at hq
    cases q with
    | weld v i' j' =>
      have hcond : i' = s.i ∧ j' = s.j ∧
          ((s.k.val = 0 ∧ v = (grid3DOriented R hR).src s.edge) ∨
           (s.k.val = N - 3 ∧ v = (grid3DOriented R hR).dst s.edge)) := by
        by_contra h; simp [weldedHX_weld, h] at hq
      obtain ⟨rfl, rfl, ⟨hk0, rfl⟩ | ⟨hkt, rfl⟩⟩ := hcond
      · change linfDist (weldPos _ _ _) anchor ≤ 31
        rw [← edgePos_zero hR hN s.edge s.i s.j]
        have : anchor = edgePos s.edge s.i s.j ⟨0, by omega⟩ := by
          dsimp only [anchor]; congr 1; exact Fin.ext hk0
        rw [this, linfDist_self]; omega
      · change linfDist (weldPos _ _ _) anchor ≤ 31
        rw [← edgePos_last hR hN s.edge s.i s.j, linfDist_comm]
        have hstep := edgePos_step_t hN s.edge s.i s.j s.k
        have heq : (⟨s.k.val + 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq] at hstep; exact hstep
    | bulkZ e' i' j' m =>
      have hcond : e' = s.edge ∧ i' = s.i ∧ j' = s.j ∧
          (m.val + 1 = s.k.val ∨ m.val = s.k.val) := by
        by_contra h; simp [weldedHX_bulkZ, h] at hq
      obtain ⟨rfl, rfl, rfl, hm1 | hm2⟩ := hcond
      · simp only [embedCubicQubit]
        have heq : (⟨m.val + 1, by omega⟩ : Fin (N - 1)) = ⟨s.k.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [anchor]; rw [heq, linfDist_self]; omega
      · simp only [embedCubicQubit]
        rw [linfDist_comm]
        have hstep := edgePos_step_t hN s.edge s.i s.j s.k
        have heq : (⟨m.val + 1, by omega⟩ : Fin (N - 1)) = ⟨s.k.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [anchor]; rw [heq]; exact hstep
    | bulkX e' i' j' k' =>
      have hcond : e' = s.edge ∧ j' = s.j ∧ k' = s.k ∧
          (i'.val + 1 = s.i.val ∨ i'.val = s.i.val) := by
        by_contra h; simp [weldedHX_bulkX, h] at hq
      obtain ⟨rfl, rfl, rfl, hi1 | hi2⟩ := hcond
      · simp only [embedCubicQubit]
        have hstep := edgePos_step_i hN s.edge i' s.j ⟨s.k.val, by omega⟩
        have heq : (⟨i'.val + 1, by omega⟩ : Fin N) = s.i := Fin.ext (by dsimp only; omega)
        rw [heq] at hstep; exact hstep.trans (by omega)
      · simp only [embedCubicQubit]
        have heq : (⟨i'.val, by omega⟩ : Fin N) = s.i := Fin.ext (by dsimp only; omega)
        dsimp only [anchor]; rw [heq, linfDist_self]; omega
    | bulkY e' i' j' k' =>
      have hcond : e' = s.edge ∧ i' = s.i ∧ k' = s.k ∧
          (j'.val + 1 = s.j.val ∨ j'.val = s.j.val) := by
        by_contra h; simp [weldedHX_bulkY, h] at hq
      obtain ⟨rfl, rfl, rfl, hj1 | hj2⟩ := hcond
      · simp only [embedCubicQubit]
        have hstep := edgePos_step_j hN s.edge s.i j' ⟨s.k.val, by omega⟩
        have heq : (⟨j'.val + 1, by omega⟩ : Fin N) = s.j := Fin.ext (by dsimp only; omega)
        rw [heq] at hstep; exact hstep.trans (by omega)
      · simp only [embedCubicQubit]
        have heq : (⟨j'.val, by omega⟩ : Fin N) = s.j := Fin.ext (by dsimp only; omega)
        dsimp only [anchor]; rw [heq, linfDist_self]; omega
  calc linfDist (embedCubicQubit hN q₁) (embedCubicQubit hN q₂)
      ≤ linfDist (embedCubicQubit hN q₁) anchor + linfDist anchor (embedCubicQubit hN q₂) :=
        linfDist_triangle _ _ _
    _ = linfDist (embedCubicQubit hN q₁) anchor + linfDist (embedCubicQubit hN q₂) anchor := by
        rw [linfDist_comm anchor]
    _ ≤ 31 + 31 := Nat.add_le_add (hanchor q₁ h₁) (hanchor q₂ h₂)

/-- **Geometric Locality of $Z$-Checks (`main.tex:141-148`)**: Every pair of physical qubits in the
support of any $Z$-plaquette check (bulk or welded) has $\ell_\infty$ distance at most `62`. -/
theorem cubicWeldedCode_zCheck_locality {R N : ℕ} (hR : 2 ≤ R) (hN : 5 ≤ N)
    (c : WeldedZCheck (Fin R × Fin R × Fin R) (Grid3DEdge R) N)
    {q₁ q₂ : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N}
    (h₁ : (cubicWeldedCode R N hR (by omega)).hZ c q₁ ≠ 0)
    (h₂ : (cubicWeldedCode R N hR (by omega)).hZ c q₂ ≠ 0) :
    linfDist (embedCubicQubit hN q₁) (embedCubicQubit hN q₂) ≤ 62 := by
  have htri : ∀ anchor : ℤ × ℤ × ℤ,
      linfDist (embedCubicQubit hN q₁) anchor ≤ 31 →
      linfDist (embedCubicQubit hN q₂) anchor ≤ 31 →
      linfDist (embedCubicQubit hN q₁) (embedCubicQubit hN q₂) ≤ 62 := by
    intro anchor ha1 ha2
    calc linfDist (embedCubicQubit hN q₁) (embedCubicQubit hN q₂)
        ≤ linfDist (embedCubicQubit hN q₁) anchor + linfDist anchor (embedCubicQubit hN q₂) :=
          linfDist_triangle _ _ _
      _ = linfDist (embedCubicQubit hN q₁) anchor + linfDist (embedCubicQubit hN q₂) anchor := by
          rw [linfDist_comm anchor]
      _ ≤ 31 + 31 := Nat.add_le_add ha1 ha2
  cases c with
  | horiz e i j k =>
    let anchor := edgePos (N := N) e ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
    have hanc : ∀ q, (cubicWeldedCode R N hR (by omega)).hZ (.horiz e i j k) q ≠ 0 →
        linfDist (embedCubicQubit hN q) anchor ≤ 31 := by
      intro q hq
      rw [hZ_cubicWeldedCode] at hq
      cases q with
      | weld _ _ _ => rw [weldedHZ_horiz_weld] at hq; exact (hq rfl).elim
      | bulkZ _ _ _ _ => rw [weldedHZ_horiz_bulkZ] at hq; exact (hq rfl).elim
      | bulkX e' i' j' k' =>
        have hc : e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := by
          by_contra h; simp [weldedHZ_horiz_bulkX, h] at hq
        obtain ⟨rfl, rfl, rfl, hj1 | hj2⟩ := hc
        · simp only [embedCubicQubit]
          have heq : j' = ⟨j.val, by omega⟩ := Fin.ext hj1
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
        · simp only [embedCubicQubit]
          have heq : j' = ⟨j.val + 1, by omega⟩ := Fin.ext hj2
          dsimp only [anchor]; rw [heq, linfDist_comm]
          exact (edgePos_step_j hN e' ⟨i'.val, by omega⟩ j ⟨k'.val, by omega⟩).trans (by omega)
      | bulkY e' i' j' k' =>
        have hc : e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) := by
          by_contra h; simp [weldedHZ_horiz_bulkY, h] at hq
        obtain ⟨rfl, rfl, rfl, hi1 | hi2⟩ := hc
        · simp only [embedCubicQubit]
          have heq : i' = ⟨i.val, by omega⟩ := Fin.ext hi1
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
        · simp only [embedCubicQubit]
          have heq : i' = ⟨i.val + 1, by omega⟩ := Fin.ext hi2
          dsimp only [anchor]; rw [heq, linfDist_comm]
          exact (edgePos_step_i hN e' i ⟨j'.val, by omega⟩ ⟨k'.val, by omega⟩).trans (by omega)
    exact htri anchor (hanc q₁ h₁) (hanc q₂ h₂)
  | intXZ e i j k =>
    let anchor := edgePos (N := N) e ⟨i.val, by omega⟩ j ⟨k.val + 1, by omega⟩
    have hanc : ∀ q, (cubicWeldedCode R N hR (by omega)).hZ (.intXZ e i j k) q ≠ 0 →
        linfDist (embedCubicQubit hN q) anchor ≤ 31 := by
      intro q hq
      rw [hZ_cubicWeldedCode] at hq
      cases q with
      | weld _ _ _ => rw [weldedHZ_intXZ_weld] at hq; exact (hq rfl).elim
      | bulkY _ _ _ _ => rw [weldedHZ_intXZ_bulkY] at hq; exact (hq rfl).elim
      | bulkZ e' i' j' k' =>
        have hc : e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) := by
          by_contra h; simp [weldedHZ_intXZ_bulkZ, h] at hq
        obtain ⟨rfl, rfl, rfl, hi1 | hi2⟩ := hc
        · simp only [embedCubicQubit]
          have heq : i' = ⟨i.val, by omega⟩ := Fin.ext hi1
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
        · simp only [embedCubicQubit]
          have heq : i' = ⟨i.val + 1, by omega⟩ := Fin.ext hi2
          dsimp only [anchor]; rw [heq, linfDist_comm]
          exact (edgePos_step_i hN e' i j' ⟨k'.val + 1, by omega⟩).trans (by omega)
      | bulkX e' i' j' k' =>
        have hc : e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) := by
          by_contra h; simp [weldedHZ_intXZ_bulkX, h] at hq
        obtain ⟨rfl, rfl, rfl, hk1 | hk2⟩ := hc
        · simp only [embedCubicQubit]
          have hstep := edgePos_step_t hN e' ⟨i'.val, by omega⟩ j' ⟨k.val, by omega⟩
          have heq : (⟨k'.val, by omega⟩ : Fin (N - 1)) = ⟨k.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [anchor]; rw [heq]; exact hstep
        · simp only [embedCubicQubit]
          have heq : (⟨k'.val, by omega⟩ : Fin (N - 1)) = ⟨k.val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
    exact htri anchor (hanc q₁ h₁) (hanc q₂ h₂)
  | intYZ e i j k =>
    let anchor := edgePos (N := N) e i ⟨j.val, by omega⟩ ⟨k.val + 1, by omega⟩
    have hanc : ∀ q, (cubicWeldedCode R N hR (by omega)).hZ (.intYZ e i j k) q ≠ 0 →
        linfDist (embedCubicQubit hN q) anchor ≤ 31 := by
      intro q hq
      rw [hZ_cubicWeldedCode] at hq
      cases q with
      | weld _ _ _ => rw [weldedHZ_intYZ_weld] at hq; exact (hq rfl).elim
      | bulkX _ _ _ _ => rw [weldedHZ_intYZ_bulkX] at hq; exact (hq rfl).elim
      | bulkZ e' i' j' k' =>
        have hc : e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := by
          by_contra h; simp [weldedHZ_intYZ_bulkZ, h] at hq
        obtain ⟨rfl, rfl, rfl, hj1 | hj2⟩ := hc
        · simp only [embedCubicQubit]
          have heq : j' = ⟨j.val, by omega⟩ := Fin.ext hj1
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
        · simp only [embedCubicQubit]
          have heq : j' = ⟨j.val + 1, by omega⟩ := Fin.ext hj2
          dsimp only [anchor]; rw [heq, linfDist_comm]
          exact (edgePos_step_j hN e' i' j ⟨k'.val + 1, by omega⟩).trans (by omega)
      | bulkY e' i' j' k' =>
        have hc : e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) := by
          by_contra h; simp [weldedHZ_intYZ_bulkY, h] at hq
        obtain ⟨rfl, rfl, rfl, hk1 | hk2⟩ := hc
        · simp only [embedCubicQubit]
          have hstep := edgePos_step_t hN e' i' ⟨j'.val, by omega⟩ ⟨k.val, by omega⟩
          have heq : (⟨k'.val, by omega⟩ : Fin (N - 1)) = ⟨k.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [anchor]; rw [heq]; exact hstep
        · simp only [embedCubicQubit]
          have heq : (⟨k'.val, by omega⟩ : Fin (N - 1)) = ⟨k.val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
    exact htri anchor (hanc q₁ h₁) (hanc q₂ h₂)
  | weldX v i j =>
    let anchor := weldPos (N := N) v ⟨i.val, by omega⟩ j
    have hanc : ∀ q, (cubicWeldedCode R N hR (by omega)).hZ (.weldX v i j) q ≠ 0 →
        linfDist (embedCubicQubit hN q) anchor ≤ 31 := by
      intro q hq
      rw [hZ_cubicWeldedCode] at hq
      cases q with
      | bulkZ _ _ _ _ => rw [weldedHZ_weldX_bulkZ] at hq; exact (hq rfl).elim
      | bulkY _ _ _ _ => rw [weldedHZ_weldX_bulkY] at hq; exact (hq rfl).elim
      | weld v' i' j' =>
        have hc : v' = v ∧ j' = j ∧ (i'.val = i.val ∨ i'.val = i.val + 1) := by
          by_contra h; simp [weldedHZ_weldX_weld, h] at hq
        obtain ⟨rfl, rfl, hi1 | hi2⟩ := hc
        · simp only [embedCubicQubit]
          have heq : i' = ⟨i.val, by omega⟩ := Fin.ext hi1
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
        · simp only [embedCubicQubit, weldPos, anchor, linfDist, sub_self, Int.natAbs_zero]
          omega
      | bulkX e' i' j' k' =>
        have hc : i' = i ∧ j' = j ∧
            (((grid3DOriented R hR).src e' = v ∧ k'.val = 0) ∨
             ((grid3DOriented R hR).dst e' = v ∧ k'.val = N - 3)) := by
          by_contra h; simp [weldedHZ_weldX_bulkX, h] at hq
        obtain ⟨rfl, rfl, ⟨hs, hk0⟩ | ⟨hd, hkt⟩⟩ := hc
        · simp only [embedCubicQubit]
          have heq : (⟨k'.val, by omega⟩ : Fin (N - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [anchor]; rw [heq, edgePos_zero hR hN, hs, linfDist_self]; omega
        · simp only [embedCubicQubit]
          dsimp only [anchor]; rw [← hd, ← edgePos_last hR hN e' ⟨i'.val, by omega⟩ j']
          have hstep := edgePos_step_t hN e' ⟨i'.val, by omega⟩ j' k'
          have heq : (⟨k'.val + 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq] at hstep; exact hstep
    exact htri anchor (hanc q₁ h₁) (hanc q₂ h₂)
  | weldY v i j =>
    let anchor := weldPos (N := N) v i ⟨j.val, by omega⟩
    have hanc : ∀ q, (cubicWeldedCode R N hR (by omega)).hZ (.weldY v i j) q ≠ 0 →
        linfDist (embedCubicQubit hN q) anchor ≤ 31 := by
      intro q hq
      rw [hZ_cubicWeldedCode] at hq
      cases q with
      | bulkZ _ _ _ _ => rw [weldedHZ_weldY_bulkZ] at hq; exact (hq rfl).elim
      | bulkX _ _ _ _ => rw [weldedHZ_weldY_bulkX] at hq; exact (hq rfl).elim
      | weld v' i' j' =>
        have hc : v' = v ∧ i' = i ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := by
          by_contra h; simp [weldedHZ_weldY_weld, h] at hq
        obtain ⟨rfl, rfl, hj1 | hj2⟩ := hc
        · simp only [embedCubicQubit]
          have heq : j' = ⟨j.val, by omega⟩ := Fin.ext hj1
          dsimp only [anchor]; rw [heq, linfDist_self]; omega
        · simp only [embedCubicQubit, weldPos, anchor, linfDist, sub_self, Int.natAbs_zero]
          omega
      | bulkY e' i' j' k' =>
        have hc : i' = i ∧ j' = j ∧
            (((grid3DOriented R hR).src e' = v ∧ k'.val = 0) ∨
             ((grid3DOriented R hR).dst e' = v ∧ k'.val = N - 3)) := by
          by_contra h; simp [weldedHZ_weldY_bulkY, h] at hq
        obtain ⟨rfl, rfl, ⟨hs, hk0⟩ | ⟨hd, hkt⟩⟩ := hc
        · simp only [embedCubicQubit]
          have heq : (⟨k'.val, by omega⟩ : Fin (N - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [anchor]; rw [heq, edgePos_zero hR hN, hs, linfDist_self]; omega
        · simp only [embedCubicQubit]
          dsimp only [anchor]; rw [← hd, ← edgePos_last hR hN e' i' ⟨j'.val, by omega⟩]
          have hstep := edgePos_step_t hN e' i' ⟨j'.val, by omega⟩ k'
          have heq : (⟨k'.val + 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq] at hstep; exact hstep
    exact htri anchor (hanc q₁ h₁) (hanc q₂ h₂)

end CubicLatticeEmbedding

end Papers.arxiv_1406_4227
