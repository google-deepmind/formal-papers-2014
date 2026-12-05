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

public import Papers.arxiv_1406_4227.CubicEmbedding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Stabilizer Weights and Headline Power-Law Energy Barrier Theorem

This module proves the uniform stabilizer check-weight bounds ($\le 6$ for $X$-stars and $\le 8$
for $Z$-plaquettes) on `cubicWeldedCode R N hR hN` (`main.tex:120, 148`) and assembles the
paper's headline result (`main.tex:12-16, 134-149`): instantiating $N = R^2 + 1$ inside the 3D
integer cube $[0, L)^3$ of linear size $L = 6 R (R^2 + 1) = \Theta(R^3)$ produces a 3D local
stabilizer Hamiltonian with bounded check weight ($\le 8$), bounded $\ell_\infty$ interaction
diameter ($\le 62$), bounded qubit density ($\le 31$ qubits per $\mathbb{Z}^3$ site), $k = 1$
encoded qubit (`finrank ℂ codeSubspace = 2`), $n = \Theta(L^3)$ physical qubits, macroscopic code
distance $d_{\min} = (R^2 + 1)^2 = \Theta(L^{4/3})$, and a power-law energy barrier
$\Delta = \Theta(L^{2/3})$.

## Main results

* `Papers.«arxiv-1406.4227».cubicWeldedCode_xCheck_weight_le`: every $X$-star check has Hamming
  weight at most `6`.
* `Papers.«arxiv-1406.4227».cubicWeldedCode_zCheck_weight_le`: every $Z$-plaquette check (bulk
  or welded) has Hamming weight at most `8`.
* `Papers.«arxiv-1406.4227».main_theorem_power_law_energy_barrier`: complete headline theorem of
  `arXiv:1406.4227` with both exact integer-polynomial and real `Real.rpow` scaling bounds.
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped Matrix

namespace Papers.arxiv_1406_4227

/-! ### 1. Bounded Stabilizer Check Weights ($\le 6$ for $X$-Stars, $\le 8$ for $Z$-Plaquettes) -/

section CheckWeights

/-- Every $X$-star check of `cubicWeldedCode R N hR hN` has Hamming weight at most `6`. -/
theorem cubicWeldedCode_xCheck_weight_le {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (s : WeldedXCheck (Grid3DEdge R) N) :
    hammingNorm ((cubicWeldedCode R N hR hN).hX s) ≤ 6 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    (cubicWeldedCode R N hR hN).hX s q ≠ 0
  let tag : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N → Fin 6 := fun
    | .weld v _ _ => if v = (grid3DOriented R hR).src s.edge then 0 else 1
    | .bulkZ _ _ _ m => if m.val + 1 = s.k.val then 0 else 1
    | .bulkX _ i' _ _ => if i'.val + 1 = s.i.val then 2 else 3
    | .bulkY _ _ j' _ => if j'.val + 1 = s.j.val then 4 else 5
  have hinj : Set.InjOn tag (S : Set _) := by
    intro q₁ h₁ q₂ h₂ htag
    have hn₁ := (Finset.mem_filter.mp h₁).2
    have hn₂ := (Finset.mem_filter.mp h₂).2
    rw [hX_cubicWeldedCode] at hn₁ hn₂
    cases q₁ with
    | weld v₁ i₁ j₁ =>
      have h1 : i₁ = s.i ∧ j₁ = s.j ∧
          ((s.k.val = 0 ∧ v₁ = (grid3DOriented R hR).src s.edge) ∨
           (s.k.val = N - 3 ∧ v₁ = (grid3DOriented R hR).dst s.edge)) := by
        by_contra h; simp [weldedHX_weld, h] at hn₁
      cases q₂ with
      | weld v₂ i₂ j₂ =>
        have h2 : i₂ = s.i ∧ j₂ = s.j ∧
            ((s.k.val = 0 ∧ v₂ = (grid3DOriented R hR).src s.edge) ∨
             (s.k.val = N - 3 ∧ v₂ = (grid3DOriented R hR).dst s.edge)) := by
          by_contra h; simp [weldedHX_weld, h] at hn₂
        simp only [tag] at htag
        obtain ⟨rfl, rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := h1 <;>
          obtain ⟨rfl, rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := h2
        · rfl
        · exfalso; simp [Ne.symm ((grid3DOriented R hR).ne_endpoints s.edge)] at htag
        · exfalso; simp [Ne.symm ((grid3DOriented R hR).ne_endpoints s.edge)] at htag
        · rfl
      | bulkZ e₂ i₂ j₂ m₂ =>
        have h2 : e₂ = s.edge ∧ i₂ = s.i ∧ j₂ = s.j ∧
            (m₂.val + 1 = s.k.val ∨ m₂.val = s.k.val) := by
          by_contra h; simp [weldedHX_bulkZ, h] at hn₂
        simp only [tag] at htag
        exfalso
        rcases h1.2.2 with ⟨hk0, hv⟩ | ⟨hkt, hv⟩
        · simp only [hv, ↓reduceIte] at htag
          by_cases hm : m₂.val + 1 = s.k.val
          · omega
          · simp [hm] at htag
        · have hne : (grid3DOriented R hR).dst s.edge ≠ (grid3DOriented R hR).src s.edge :=
            ((grid3DOriented R hR).ne_endpoints s.edge).symm
          simp only [hv, hne, ↓reduceIte] at htag
          rcases h2.2.2.2 with hm | hm
          · simp [hm] at htag
          · have := m₂.isLt; omega
      | bulkX _ _ _ _ | bulkY _ _ _ _ =>
        exfalso; simp only [tag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    | bulkZ e₁ i₁ j₁ m₁ =>
      have h1 : e₁ = s.edge ∧ i₁ = s.i ∧ j₁ = s.j ∧
          (m₁.val + 1 = s.k.val ∨ m₁.val = s.k.val) := by
        by_contra h; simp [weldedHX_bulkZ, h] at hn₁
      cases q₂ with
      | weld v₂ i₂ j₂ =>
        have h2 : i₂ = s.i ∧ j₂ = s.j ∧
            ((s.k.val = 0 ∧ v₂ = (grid3DOriented R hR).src s.edge) ∨
             (s.k.val = N - 3 ∧ v₂ = (grid3DOriented R hR).dst s.edge)) := by
          by_contra h; simp [weldedHX_weld, h] at hn₂
        simp only [tag] at htag
        exfalso
        rcases h2.2.2 with ⟨hk0, hv⟩ | ⟨hkt, hv⟩
        · simp only [hv, ↓reduceIte] at htag
          by_cases hm : m₁.val + 1 = s.k.val
          · omega
          · simp [hm] at htag
        · have hne : (grid3DOriented R hR).dst s.edge ≠ (grid3DOriented R hR).src s.edge :=
            ((grid3DOriented R hR).ne_endpoints s.edge).symm
          simp only [hv, hne, ↓reduceIte] at htag
          rcases h1.2.2.2 with hm | hm
          · simp [hm] at htag
          · have := m₁.isLt; omega
      | bulkZ e₂ i₂ j₂ m₂ =>
        have h2 : e₂ = s.edge ∧ i₂ = s.i ∧ j₂ = s.j ∧
            (m₂.val + 1 = s.k.val ∨ m₂.val = s.k.val) := by
          by_contra h; simp [weldedHX_bulkZ, h] at hn₂
        simp only [tag] at htag
        obtain ⟨rfl, rfl, rfl, hm1 | hm1⟩ := h1 <;> obtain ⟨rfl, rfl, rfl, hm2 | hm2⟩ := h2
        · congr 1; exact Fin.ext (by omega)
        · exfalso; simp [hm1, show m₂.val + 1 ≠ s.k.val by omega] at htag
        · exfalso; simp [hm2, show m₁.val + 1 ≠ s.k.val by omega] at htag
        · congr 1; exact Fin.ext (by omega)
      | bulkX _ _ _ _ | bulkY _ _ _ _ =>
        exfalso; simp only [tag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    | bulkX e₁ i₁ j₁ k₁ =>
      have h1 : e₁ = s.edge ∧ j₁ = s.j ∧ k₁ = s.k ∧
          (i₁.val + 1 = s.i.val ∨ i₁.val = s.i.val) := by
        by_contra h; simp [weldedHX_bulkX, h] at hn₁
      cases q₂ with
      | bulkX e₂ i₂ j₂ k₂ =>
        have h2 : e₂ = s.edge ∧ j₂ = s.j ∧ k₂ = s.k ∧
            (i₂.val + 1 = s.i.val ∨ i₂.val = s.i.val) := by
          by_contra h; simp [weldedHX_bulkX, h] at hn₂
        simp only [tag] at htag
        obtain ⟨rfl, rfl, rfl, hi1 | hi1⟩ := h1 <;> obtain ⟨rfl, rfl, rfl, hi2 | hi2⟩ := h2
        · congr 1; exact Fin.ext (by omega)
        · exfalso; simp [hi1, show i₂.val + 1 ≠ s.i.val by omega] at htag
        · exfalso; simp [hi2, show i₁.val + 1 ≠ s.i.val by omega] at htag
        · congr 1; exact Fin.ext (by omega)
      | weld _ _ _ | bulkZ _ _ _ _ | bulkY _ _ _ _ =>
        exfalso; simp only [tag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    | bulkY e₁ i₁ j₁ k₁ =>
      have h1 : e₁ = s.edge ∧ i₁ = s.i ∧ k₁ = s.k ∧
          (j₁.val + 1 = s.j.val ∨ j₁.val = s.j.val) := by
        by_contra h; simp [weldedHX_bulkY, h] at hn₁
      cases q₂ with
      | bulkY e₂ i₂ j₂ k₂ =>
        have h2 : e₂ = s.edge ∧ i₂ = s.i ∧ k₂ = s.k ∧
            (j₂.val + 1 = s.j.val ∨ j₂.val = s.j.val) := by
          by_contra h; simp [weldedHX_bulkY, h] at hn₂
        simp only [tag] at htag
        obtain ⟨rfl, rfl, rfl, hj1 | hj1⟩ := h1 <;> obtain ⟨rfl, rfl, rfl, hj2 | hj2⟩ := h2
        · congr 1; exact Fin.ext (by omega)
        · exfalso; simp [hj1, show j₂.val + 1 ≠ s.j.val by omega] at htag
        · exfalso; simp [hj2, show j₁.val + 1 ≠ s.j.val by omega] at htag
        · congr 1; exact Fin.ext (by omega)
      | weld _ _ _ | bulkZ _ _ _ _ | bulkX _ _ _ _ =>
        exfalso; simp only [tag] at htag; split_ifs at htag <;> exact absurd htag (by decide)
  have h := Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [S, hammingNorm] using h

private lemma grid3D_incident_card_le {R : ℕ} (hR : 2 ≤ R) (v : Fin R × Fin R × Fin R) :
    (Finset.univ.filter fun e : Grid3DEdge R ↦
      (grid3DOriented R hR).src e = v ∨ (grid3DOriented R hR).dst e = v).card ≤ 6 := by
  rcases v with ⟨vx, vy, vz⟩
  let dir : Grid3DEdge R → Fin 6 := fun e ↦
    match e with
    | .xEdge _ _ _ => if (grid3DOriented R hR).src e = (vx, vy, vz) then 0 else 1
    | .yEdge _ _ _ => if (grid3DOriented R hR).src e = (vx, vy, vz) then 2 else 3
    | .zEdge _ _ _ => if (grid3DOriented R hR).src e = (vx, vy, vz) then 4 else 5
  have hinj : Set.InjOn dir
      ((Finset.univ.filter fun e : Grid3DEdge R ↦
        (grid3DOriented R hR).src e = (vx, vy, vz) ∨
          (grid3DOriented R hR).dst e = (vx, vy, vz)) : Set _) := by
    intro e₁ h₁ e₂ h₂ hd
    have he₁ := (Finset.mem_filter.mp h₁).2
    have he₂ := (Finset.mem_filter.mp h₂).2
    cases e₁ <;> cases e₂ <;> simp only [dir] at hd
    all_goals try (exfalso; split_ifs at hd <;> exact absurd hd (by decide))
    · rcases he₁ with hs₁ | hd₁ <;> rcases he₂ with hs₂ | hd₂
      · simp only [grid3DOriented_src, grid3DEdgeSrc_xEdge, Prod.mk.injEq] at hs₁ hs₂
        have hx1 := congrArg Fin.val hs₁.1; have hx2 := congrArg Fin.val hs₂.1
        dsimp only at hx1 hx2
        congr 1
        · exact Fin.ext (by omega)
        · exact hs₁.2.1.trans hs₂.2.1.symm
        · exact hs₁.2.2.trans hs₂.2.2.symm
      · exfalso
        have hne : (grid3DOriented R hR).src _ ≠ (vx, vy, vz) := fun hs ↦
          (grid3DOriented R hR).ne_endpoints _ (hs.trans hd₂.symm)
        simp [hs₁, hne] at hd
      · exfalso
        have hne : (grid3DOriented R hR).src _ ≠ (vx, vy, vz) := fun hs ↦
          (grid3DOriented R hR).ne_endpoints _ (hs.trans hd₁.symm)
        simp [hs₂, hne] at hd
      · simp only [grid3DOriented_dst, grid3DEdgeDst_xEdge, Prod.mk.injEq] at hd₁ hd₂
        have hx1 := congrArg Fin.val hd₁.1; have hx2 := congrArg Fin.val hd₂.1
        dsimp only at hx1 hx2
        congr 1
        · exact Fin.ext (by omega)
        · exact hd₁.2.1.trans hd₂.2.1.symm
        · exact hd₁.2.2.trans hd₂.2.2.symm
    · rcases he₁ with hs₁ | hd₁ <;> rcases he₂ with hs₂ | hd₂
      · simp only [grid3DOriented_src, grid3DEdgeSrc_yEdge, Prod.mk.injEq] at hs₁ hs₂
        have hy1 := congrArg Fin.val hs₁.2.1; have hy2 := congrArg Fin.val hs₂.2.1
        dsimp only at hy1 hy2
        congr 1
        · exact hs₁.1.trans hs₂.1.symm
        · exact Fin.ext (by omega)
        · exact hs₁.2.2.trans hs₂.2.2.symm
      · exfalso
        have hne : (grid3DOriented R hR).src _ ≠ (vx, vy, vz) := fun hs ↦
          (grid3DOriented R hR).ne_endpoints _ (hs.trans hd₂.symm)
        simp [hs₁, hne] at hd
      · exfalso
        have hne : (grid3DOriented R hR).src _ ≠ (vx, vy, vz) := fun hs ↦
          (grid3DOriented R hR).ne_endpoints _ (hs.trans hd₁.symm)
        simp [hs₂, hne] at hd
      · simp only [grid3DOriented_dst, grid3DEdgeDst_yEdge, Prod.mk.injEq] at hd₁ hd₂
        have hy1 := congrArg Fin.val hd₁.2.1; have hy2 := congrArg Fin.val hd₂.2.1
        dsimp only at hy1 hy2
        congr 1
        · exact hd₁.1.trans hd₂.1.symm
        · exact Fin.ext (by omega)
        · exact hd₁.2.2.trans hd₂.2.2.symm
    · rcases he₁ with hs₁ | hd₁ <;> rcases he₂ with hs₂ | hd₂
      · simp only [grid3DOriented_src, grid3DEdgeSrc_zEdge, Prod.mk.injEq] at hs₁ hs₂
        have hz1 := congrArg Fin.val hs₁.2.2; have hz2 := congrArg Fin.val hs₂.2.2
        dsimp only at hz1 hz2
        congr 1
        · exact hs₁.1.trans hs₂.1.symm
        · exact hs₁.2.1.trans hs₂.2.1.symm
        · exact Fin.ext (by omega)
      · exfalso
        have hne : (grid3DOriented R hR).src _ ≠ (vx, vy, vz) := fun hs ↦
          (grid3DOriented R hR).ne_endpoints _ (hs.trans hd₂.symm)
        simp [hs₁, hne] at hd
      · exfalso
        have hne : (grid3DOriented R hR).src _ ≠ (vx, vy, vz) := fun hs ↦
          (grid3DOriented R hR).ne_endpoints _ (hs.trans hd₁.symm)
        simp [hs₂, hne] at hd
      · simp only [grid3DOriented_dst, grid3DEdgeDst_zEdge, Prod.mk.injEq] at hd₁ hd₂
        have hz1 := congrArg Fin.val hd₁.2.2; have hz2 := congrArg Fin.val hd₂.2.2
        dsimp only at hz1 hz2
        congr 1
        · exact hd₁.1.trans hd₂.1.symm
        · exact hd₁.2.1.trans hd₂.2.1.symm
        · exact Fin.ext (by omega)
  have h := Finset.card_le_card_of_injOn dir (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using h

private lemma card_le_four_of_subset_quad {α : Type*} [DecidableEq α]
    {S : Finset α} {a b c d : α} (h : S ⊆ {a, b, c, d}) : S.card ≤ 4 := by
  refine (Finset.card_le_card h).trans ?_
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

private lemma cubicWeldedCode_zCheck_weight_le_horiz {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (e : Grid3DEdge R) (i j : Fin (N - 1)) (k : Fin (N - 2)) :
    hammingNorm ((cubicWeldedCode R N hR hN).hZ (.horiz e i j k)) ≤ 8 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    (cubicWeldedCode R N hR hN).hZ (.horiz e i j k) q ≠ 0
  have hsub : S ⊆
      {.bulkX e i ⟨j.val, by omega⟩ k, .bulkX e i ⟨j.val + 1, by omega⟩ k,
       .bulkY e ⟨i.val, by omega⟩ j k, .bulkY e ⟨i.val + 1, by omega⟩ j k} := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    rw [hZ_cubicWeldedCode] at hn
    cases q with
    | weld _ _ _ => rw [weldedHZ_horiz_weld] at hn; exact (hn rfl).elim
    | bulkZ _ _ _ _ => rw [weldedHZ_horiz_bulkZ] at hn; exact (hn rfl).elim
    | bulkX e' i' j' k' =>
      have hc : e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := by
        by_contra h; simp [weldedHZ_horiz_bulkX, h] at hn
      obtain ⟨rfl, rfl, rfl, hj1 | hj2⟩ := hc
      · simp [show j' = ⟨j.val, by omega⟩ from Fin.ext hj1]
      · simp [show j' = ⟨j.val + 1, by omega⟩ from Fin.ext hj2]
    | bulkY e' i' j' k' =>
      have hc : e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) := by
        by_contra h; simp [weldedHZ_horiz_bulkY, h] at hn
      obtain ⟨rfl, rfl, rfl, hi1 | hi2⟩ := hc
      · simp [show i' = ⟨i.val, by omega⟩ from Fin.ext hi1]
      · simp [show i' = ⟨i.val + 1, by omega⟩ from Fin.ext hi2]
  exact (card_le_four_of_subset_quad hsub).trans (by omega)

private lemma cubicWeldedCode_zCheck_weight_le_intXZ {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (e : Grid3DEdge R) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3)) :
    hammingNorm ((cubicWeldedCode R N hR hN).hZ (.intXZ e i j k)) ≤ 8 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    (cubicWeldedCode R N hR hN).hZ (.intXZ e i j k) q ≠ 0
  have hsub : S ⊆
      {.bulkZ e ⟨i.val, by omega⟩ j k, .bulkZ e ⟨i.val + 1, by omega⟩ j k,
       .bulkX e i j ⟨k.val, by omega⟩, .bulkX e i j ⟨k.val + 1, by omega⟩} := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    rw [hZ_cubicWeldedCode] at hn
    cases q with
    | weld _ _ _ => rw [weldedHZ_intXZ_weld] at hn; exact (hn rfl).elim
    | bulkY _ _ _ _ => rw [weldedHZ_intXZ_bulkY] at hn; exact (hn rfl).elim
    | bulkZ e' i' j' k' =>
      have hc : e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) := by
        by_contra h; simp [weldedHZ_intXZ_bulkZ, h] at hn
      obtain ⟨rfl, rfl, rfl, hi1 | hi2⟩ := hc
      · simp [show i' = ⟨i.val, by omega⟩ from Fin.ext hi1]
      · simp [show i' = ⟨i.val + 1, by omega⟩ from Fin.ext hi2]
    | bulkX e' i' j' k' =>
      have hc : e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) := by
        by_contra h; simp [weldedHZ_intXZ_bulkX, h] at hn
      obtain ⟨rfl, rfl, rfl, hk1 | hk2⟩ := hc
      · simp [show k' = ⟨k.val, by omega⟩ from Fin.ext hk1]
      · simp [show k' = ⟨k.val + 1, by omega⟩ from Fin.ext hk2]
  exact (card_le_four_of_subset_quad hsub).trans (by omega)

private lemma cubicWeldedCode_zCheck_weight_le_intYZ {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (e : Grid3DEdge R) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3)) :
    hammingNorm ((cubicWeldedCode R N hR hN).hZ (.intYZ e i j k)) ≤ 8 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    (cubicWeldedCode R N hR hN).hZ (.intYZ e i j k) q ≠ 0
  have hsub : S ⊆
      {.bulkZ e i ⟨j.val, by omega⟩ k, .bulkZ e i ⟨j.val + 1, by omega⟩ k,
       .bulkY e i j ⟨k.val, by omega⟩, .bulkY e i j ⟨k.val + 1, by omega⟩} := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    rw [hZ_cubicWeldedCode] at hn
    cases q with
    | weld _ _ _ => rw [weldedHZ_intYZ_weld] at hn; exact (hn rfl).elim
    | bulkX _ _ _ _ => rw [weldedHZ_intYZ_bulkX] at hn; exact (hn rfl).elim
    | bulkZ e' i' j' k' =>
      have hc : e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := by
        by_contra h; simp [weldedHZ_intYZ_bulkZ, h] at hn
      obtain ⟨rfl, rfl, rfl, hj1 | hj2⟩ := hc
      · simp [show j' = ⟨j.val, by omega⟩ from Fin.ext hj1]
      · simp [show j' = ⟨j.val + 1, by omega⟩ from Fin.ext hj2]
    | bulkY e' i' j' k' =>
      have hc : e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) := by
        by_contra h; simp [weldedHZ_intYZ_bulkY, h] at hn
      obtain ⟨rfl, rfl, rfl, hk1 | hk2⟩ := hc
      · simp [show k' = ⟨k.val, by omega⟩ from Fin.ext hk1]
      · simp [show k' = ⟨k.val + 1, by omega⟩ from Fin.ext hk2]
  exact (card_le_four_of_subset_quad hsub).trans (by omega)

private lemma cubicWeldedCode_zCheck_weight_le_weldX {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (v : Fin R × Fin R × Fin R) (i : Fin (N - 1)) (j : Fin N) :
    hammingNorm ((cubicWeldedCode R N hR hN).hZ (.weldX v i j)) ≤ 8 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    (cubicWeldedCode R N hR hN).hZ (.weldX v i j) q ≠ 0
  let inc := Finset.univ.filter fun e : Grid3DEdge R ↦
    (grid3DOriented R hR).src e = v ∨ (grid3DOriented R hR).dst e = v
  let mapFn : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N → Bool ⊕ Grid3DEdge R := fun
    | .weld _ i' _ => .inl (decide (i'.val = i.val))
    | .bulkX e' _ _ _ => .inr e'
    | _ => .inl false
  have hmem : ∀ q ∈ S, mapFn q ∈
      (Finset.univ : Finset Bool).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      inc.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    rw [hZ_cubicWeldedCode] at hn
    cases q with
    | bulkZ _ _ _ _ => rw [weldedHZ_weldX_bulkZ] at hn; exact (hn rfl).elim
    | bulkY _ _ _ _ => rw [weldedHZ_weldX_bulkY] at hn; exact (hn rfl).elim
    | weld _ _ _ => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    | bulkX e' i' j' k' =>
      have hc : i' = i ∧ j' = j ∧
          (((grid3DOriented R hR).src e' = v ∧ k'.val = 0) ∨
           ((grid3DOriented R hR).dst e' = v ∧ k'.val = N - 3)) := by
        by_contra h; simp [weldedHZ_weldX_bulkX, h] at hn
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc.2.2.imp And.left And.left⟩, rfl⟩)
  have hinj : Set.InjOn mapFn (S : Set _) := by
    intro q₁ h₁ q₂ h₂ heq
    have hn₁ := (Finset.mem_filter.mp h₁).2; have hn₂ := (Finset.mem_filter.mp h₂).2
    rw [hZ_cubicWeldedCode] at hn₁ hn₂
    cases q₁ with
    | bulkZ _ _ _ _ => rw [weldedHZ_weldX_bulkZ] at hn₁; exact (hn₁ rfl).elim
    | bulkY _ _ _ _ => rw [weldedHZ_weldX_bulkY] at hn₁; exact (hn₁ rfl).elim
    | weld v₁ i₁ j₁ =>
      have h1 : v₁ = v ∧ j₁ = j ∧ (i₁.val = i.val ∨ i₁.val = i.val + 1) := by
        by_contra h; simp [weldedHZ_weldX_weld, h] at hn₁
      cases q₂ with
      | weld v₂ i₂ j₂ =>
        have h2 : v₂ = v ∧ j₂ = j ∧ (i₂.val = i.val ∨ i₂.val = i.val + 1) := by
          by_contra h; simp [weldedHZ_weldX_weld, h] at hn₂
        simp only [mapFn] at heq
        obtain ⟨rfl, rfl, hi1 | hi1⟩ := h1 <;> obtain ⟨rfl, rfl, hi2 | hi2⟩ := h2
        · congr 1; exact Fin.ext (by omega)
        · exfalso; simp [hi1, show i₂.val ≠ i.val by omega] at heq
        · exfalso; simp [hi2, show i₁.val ≠ i.val by omega] at heq
        · congr 1; exact Fin.ext (by omega)
      | bulkZ _ _ _ _ => rw [weldedHZ_weldX_bulkZ] at hn₂; exact (hn₂ rfl).elim
      | bulkY _ _ _ _ => rw [weldedHZ_weldX_bulkY] at hn₂; exact (hn₂ rfl).elim
      | bulkX _ _ _ _ => simp only [mapFn] at heq; cases heq
    | bulkX e₁ i₁ j₁ k₁ =>
      have h1 : i₁ = i ∧ j₁ = j ∧
          (((grid3DOriented R hR).src e₁ = v ∧ k₁.val = 0) ∨
           ((grid3DOriented R hR).dst e₁ = v ∧ k₁.val = N - 3)) := by
        by_contra h; simp [weldedHZ_weldX_bulkX, h] at hn₁
      cases q₂ with
      | bulkX e₂ i₂ j₂ k₂ =>
        have h2 : i₂ = i ∧ j₂ = j ∧
            (((grid3DOriented R hR).src e₂ = v ∧ k₂.val = 0) ∨
             ((grid3DOriented R hR).dst e₂ = v ∧ k₂.val = N - 3)) := by
          by_contra h; simp [weldedHZ_weldX_bulkX, h] at hn₂
        simp only [mapFn] at heq
        have he : e₁ = e₂ := Sum.inr.inj heq
        obtain ⟨rfl, rfl, ⟨hs₁, hk₁⟩ | ⟨hd₁, hk₁⟩⟩ := h1 <;>
          obtain ⟨rfl, rfl, ⟨hs₂, hk₂⟩ | ⟨hd₂, hk₂⟩⟩ := h2
        · subst he; congr 1; exact Fin.ext (by omega)
        · subst he; exact ((grid3DOriented R hR).ne_endpoints _ (hs₁.trans hd₂.symm)).elim
        · subst he; exact ((grid3DOriented R hR).ne_endpoints _ (hs₂.trans hd₁.symm)).elim
        · subst he; congr 1; exact Fin.ext (by omega)
      | bulkZ _ _ _ _ => rw [weldedHZ_weldX_bulkZ] at hn₂; exact (hn₂ rfl).elim
      | bulkY _ _ _ _ => rw [weldedHZ_weldX_bulkY] at hn₂; exact (hn₂ rfl).elim
      | weld _ _ _ => simp only [mapFn] at heq; cases heq
  have hcard := Finset.card_le_card_of_injOn mapFn hmem hinj
  have hub : ((Finset.univ : Finset Bool).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      inc.map ⟨Sum.inr, Sum.inr_injective⟩).card ≤ 2 + inc.card := by
    refine (Finset.card_union_le _ _).trans ?_
    simp
  have hinc : inc.card ≤ 6 := grid3D_incident_card_le hR v
  change S.card ≤ 8
  omega

private lemma cubicWeldedCode_zCheck_weight_le_weldY {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (v : Fin R × Fin R × Fin R) (i : Fin N) (j : Fin (N - 1)) :
    hammingNorm ((cubicWeldedCode R N hR hN).hZ (.weldY v i j)) ≤ 8 := by
  let S := Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
    (cubicWeldedCode R N hR hN).hZ (.weldY v i j) q ≠ 0
  let inc := Finset.univ.filter fun e : Grid3DEdge R ↦
    (grid3DOriented R hR).src e = v ∨ (grid3DOriented R hR).dst e = v
  let mapFn : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N → Bool ⊕ Grid3DEdge R := fun
    | .weld _ _ j' => .inl (decide (j'.val = j.val))
    | .bulkY e' _ _ _ => .inr e'
    | _ => .inl false
  have hmem : ∀ q ∈ S, mapFn q ∈
      (Finset.univ : Finset Bool).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      inc.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    rw [hZ_cubicWeldedCode] at hn
    cases q with
    | bulkZ _ _ _ _ => rw [weldedHZ_weldY_bulkZ] at hn; exact (hn rfl).elim
    | bulkX _ _ _ _ => rw [weldedHZ_weldY_bulkX] at hn; exact (hn rfl).elim
    | weld _ _ _ => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    | bulkY e' i' j' k' =>
      have hc : i' = i ∧ j' = j ∧
          (((grid3DOriented R hR).src e' = v ∧ k'.val = 0) ∨
           ((grid3DOriented R hR).dst e' = v ∧ k'.val = N - 3)) := by
        by_contra h; simp [weldedHZ_weldY_bulkY, h] at hn
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc.2.2.imp And.left And.left⟩, rfl⟩)
  have hinj : Set.InjOn mapFn (S : Set _) := by
    intro q₁ h₁ q₂ h₂ heq
    have hn₁ := (Finset.mem_filter.mp h₁).2; have hn₂ := (Finset.mem_filter.mp h₂).2
    rw [hZ_cubicWeldedCode] at hn₁ hn₂
    cases q₁ with
    | bulkZ _ _ _ _ => rw [weldedHZ_weldY_bulkZ] at hn₁; exact (hn₁ rfl).elim
    | bulkX _ _ _ _ => rw [weldedHZ_weldY_bulkX] at hn₁; exact (hn₁ rfl).elim
    | weld v₁ i₁ j₁ =>
      have h1 : v₁ = v ∧ i₁ = i ∧ (j₁.val = j.val ∨ j₁.val = j.val + 1) := by
        by_contra h; simp [weldedHZ_weldY_weld, h] at hn₁
      cases q₂ with
      | weld v₂ i₂ j₂ =>
        have h2 : v₂ = v ∧ i₂ = i ∧ (j₂.val = j.val ∨ j₂.val = j.val + 1) := by
          by_contra h; simp [weldedHZ_weldY_weld, h] at hn₂
        simp only [mapFn] at heq
        obtain ⟨rfl, rfl, hj1 | hj1⟩ := h1 <;> obtain ⟨rfl, rfl, hj2 | hj2⟩ := h2
        · congr 1; exact Fin.ext (by omega)
        · exfalso; simp [hj1, show j₂.val ≠ j.val by omega] at heq
        · exfalso; simp [hj2, show j₁.val ≠ j.val by omega] at heq
        · congr 1; exact Fin.ext (by omega)
      | bulkZ _ _ _ _ => rw [weldedHZ_weldY_bulkZ] at hn₂; exact (hn₂ rfl).elim
      | bulkX _ _ _ _ => rw [weldedHZ_weldY_bulkX] at hn₂; exact (hn₂ rfl).elim
      | bulkY _ _ _ _ => simp only [mapFn] at heq; cases heq
    | bulkY e₁ i₁ j₁ k₁ =>
      have h1 : i₁ = i ∧ j₁ = j ∧
          (((grid3DOriented R hR).src e₁ = v ∧ k₁.val = 0) ∨
           ((grid3DOriented R hR).dst e₁ = v ∧ k₁.val = N - 3)) := by
        by_contra h; simp [weldedHZ_weldY_bulkY, h] at hn₁
      cases q₂ with
      | bulkY e₂ i₂ j₂ k₂ =>
        have h2 : i₂ = i ∧ j₂ = j ∧
            (((grid3DOriented R hR).src e₂ = v ∧ k₂.val = 0) ∨
             ((grid3DOriented R hR).dst e₂ = v ∧ k₂.val = N - 3)) := by
          by_contra h; simp [weldedHZ_weldY_bulkY, h] at hn₂
        simp only [mapFn] at heq
        have he : e₁ = e₂ := Sum.inr.inj heq
        obtain ⟨rfl, rfl, ⟨hs₁, hk₁⟩ | ⟨hd₁, hk₁⟩⟩ := h1 <;>
          obtain ⟨rfl, rfl, ⟨hs₂, hk₂⟩ | ⟨hd₂, hk₂⟩⟩ := h2
        · subst he; congr 1; exact Fin.ext (by omega)
        · subst he; exact ((grid3DOriented R hR).ne_endpoints _ (hs₁.trans hd₂.symm)).elim
        · subst he; exact ((grid3DOriented R hR).ne_endpoints _ (hs₂.trans hd₁.symm)).elim
        · subst he; congr 1; exact Fin.ext (by omega)
      | bulkZ _ _ _ _ | bulkX _ _ _ _ => exact (hn₂ rfl).elim
      | weld _ _ _ => simp only [mapFn] at heq; cases heq
  have hcard := Finset.card_le_card_of_injOn mapFn hmem hinj
  have hub : ((Finset.univ : Finset Bool).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      inc.map ⟨Sum.inr, Sum.inr_injective⟩).card ≤ 2 + inc.card := by
    refine (Finset.card_union_le _ _).trans ?_
    simp
  have hinc : inc.card ≤ 6 := grid3D_incident_card_le hR v
  change S.card ≤ 8
  omega

/-- Every $Z$-plaquette check (bulk or welded) of `cubicWeldedCode R N hR hN` has Hamming weight
at most `8` (`main.tex:120, 148`: $2 + \deg_{G_R}(v) \le 2 + 6 = 8$). -/
theorem cubicWeldedCode_zCheck_weight_le {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N)
    (c : WeldedZCheck (Fin R × Fin R × Fin R) (Grid3DEdge R) N) :
    hammingNorm ((cubicWeldedCode R N hR hN).hZ c) ≤ 8 := by
  cases c with
  | horiz e i j k => exact cubicWeldedCode_zCheck_weight_le_horiz hR hN e i j k
  | intXZ e i j k => exact cubicWeldedCode_zCheck_weight_le_intXZ hR hN e i j k
  | intYZ e i j k => exact cubicWeldedCode_zCheck_weight_le_intYZ hR hN e i j k
  | weldX v i j => exact cubicWeldedCode_zCheck_weight_le_weldX hR hN v i j
  | weldY v i j => exact cubicWeldedCode_zCheck_weight_le_weldY hR hN v i j

end CheckWeights

/-! ### 2. Headline Main Theorem: 3D Topological Quantum Memory with $L^{2/3}$ Energy Barrier -/

section MainTheorem

private lemma rpow_div3_le_of_pow3_le {L X C : ℝ} (hL : 0 ≤ L) (hX : 0 ≤ X) (hC : 0 < C)
    (k : ℕ) (hpow : L ^ k ≤ (C * X) ^ 3) :
    (1 / C) * L ^ ((k : ℝ) / 3) ≤ X := by
  have hL3 : (L ^ ((k : ℝ) / 3)) ^ (3 : ℕ) = L ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have h1 : (L ^ ((k : ℝ) / 3)) ^ (3 : ℕ) ≤ (C * X) ^ (3 : ℕ) := by rw [hL3]; exact hpow
  have h2 : L ^ ((k : ℝ) / 3) ≤ C * X := by
    by_contra hlt; push Not at hlt
    have hpowlt : (C * X) ^ 3 < (L ^ ((k : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hlt (mul_nonneg hC.le hX) (by norm_num)
    linarith
  calc (1 / C) * L ^ ((k : ℝ) / 3) ≤ (1 / C) * (C * X) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = X := by field_simp [hC.ne']

private lemma le_rpow_div3_of_pow3_le {L X C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (k : ℕ) (hpow : (C * X) ^ 3 ≤ L ^ k) :
    X ≤ (1 / C) * L ^ ((k : ℝ) / 3) := by
  have hL3 : (L ^ ((k : ℝ) / 3)) ^ (3 : ℕ) = L ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have h1 : (C * X) ^ (3 : ℕ) ≤ (L ^ ((k : ℝ) / 3)) ^ (3 : ℕ) := by rw [hL3]; exact hpow
  have h2 : C * X ≤ L ^ ((k : ℝ) / 3) := by
    by_contra hlt; push Not at hlt
    have hpowlt : (L ^ ((k : ℝ) / 3)) ^ 3 < (C * X) ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hL _) (by norm_num)
    linarith
  calc X = (1 / C) * (C * X) := by field_simp [hC.ne']
    _ ≤ (1 / C) * L ^ ((k : ℝ) / 3) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma cssGenerators_mem_stabilizer {rowX rowZ ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]
    (C : CSSCode rowX rowZ ι) (a : rowX ⊕ rowZ) :
    cssGenerators C a ∈ C.toStabilizerCode.stabilizer := by
  rcases a with i | j
  · rw [cssGenerators_inl, C.mem_stabilizer_toStabilizerCode_iff]
    exact ⟨PauliOp.phase_pauliX _, by rw [PauliOp.xVec_pauliX]; exact C.hX.row_mem_generatedBy i,
      by simp⟩
  · rw [cssGenerators_inr, C.mem_stabilizer_toStabilizerCode_iff]
    exact ⟨PauliOp.phase_pauliZ _, by simp,
      by rw [PauliOp.zVec_pauliZ]; exact C.hZ.row_mem_generatedBy j⟩

private lemma closure_cssGenerators_eq_stabilizer {rowX rowZ ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]
    (C : CSSCode rowX rowZ ι) :
    Subgroup.closure (Set.range (cssGenerators C)) = C.toStabilizerCode.stabilizer := by
  rw [C.stabilizer_toStabilizerCode_eq_closure]
  congr 1
  ext P
  simp [Sum.exists, cssGenerators_inl, cssGenerators_inr]

private lemma cubic_qubit_count_bounds {R N : ℕ} (hR : 2 ≤ R) (hN : 5 ≤ N) :
    let L := 6 * R * N
    let n := R ^ 3 * N ^ 2 + 3 * R ^ 2 * (R - 1) * N ^ 2 * (N - 3) +
      2 * (3 * R ^ 2 * (R - 1)) * N * (N - 1) * (N - 2)
    L ^ 3 ≤ 108 * n ∧ n ≤ L ^ 3 := by
  intro L n
  set X := R ^ 3 * N ^ 3
  have hL3 : L ^ 3 = 216 * X := by simp only [L, X]; ring
  have hR1 : R ≤ 2 * (R - 1) := by omega
  have hN3 : 2 * N ≤ 5 * (N - 3) := by omega
  have hN1 : 4 * N ≤ 5 * (N - 1) := by omega
  have hN2 : 3 * N ≤ 5 * (N - 2) := by omega
  constructor
  · rw [hL3]; dsimp only [n]
    have h1 : 3 * X ≤ 5 * (3 * R ^ 2 * (R - 1) * N ^ 2 * (N - 3)) := by
      have ha : R * N ≤ 5 * ((R - 1) * (N - 3)) := by nlinarith
      have hb := Nat.mul_le_mul_left (3 * R ^ 2 * N ^ 2) ha
      have heq1 : 3 * X = 3 * R ^ 2 * N ^ 2 * (R * N) := by simp only [X]; ring
      have heq2 : 5 * (3 * R ^ 2 * (R - 1) * N ^ 2 * (N - 3)) =
          3 * R ^ 2 * N ^ 2 * (5 * ((R - 1) * (N - 3))) := by ring
      rw [heq1, heq2]; exact hb
    have h2 : 36 * X ≤ 25 * (2 * (3 * R ^ 2 * (R - 1)) * N * (N - 1) * (N - 2)) := by
      have ha : 12 * N ^ 2 ≤ 25 * ((N - 1) * (N - 2)) := by nlinarith
      have hb : 6 * R * N ^ 2 ≤ 25 * ((R - 1) * ((N - 1) * (N - 2))) := by nlinarith
      have hc := Nat.mul_le_mul_left (6 * R ^ 2 * N) hb
      have heq1 : 36 * X = 6 * R ^ 2 * N * (6 * R * N ^ 2) := by simp only [X]; ring
      have heq2 : 25 * (2 * (3 * R ^ 2 * (R - 1)) * N * (N - 1) * (N - 2)) =
          6 * R ^ 2 * N * (25 * ((R - 1) * ((N - 1) * (N - 2)))) := by ring
      rw [heq1, heq2]; exact hc
    omega
  · rw [hL3]; dsimp only [n]
    have h1 : R ^ 3 * N ^ 2 ≤ X :=
      Nat.mul_le_mul_left (R ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 3 * R ^ 2 * (R - 1) * N ^ 2 * (N - 3) ≤ 3 * X := by
      have ha : (R - 1) * (N - 3) ≤ R * N := Nat.mul_le_mul (by omega) (by omega)
      have hb := Nat.mul_le_mul_left (3 * R ^ 2 * N ^ 2) ha
      have heq1 : 3 * R ^ 2 * (R - 1) * N ^ 2 * (N - 3) =
          3 * R ^ 2 * N ^ 2 * ((R - 1) * (N - 3)) := by ring
      have heq2 : 3 * X = 3 * R ^ 2 * N ^ 2 * (R * N) := by simp only [X]; ring
      rw [heq1, heq2]; exact hb
    have h3 : 2 * (3 * R ^ 2 * (R - 1)) * N * (N - 1) * (N - 2) ≤ 6 * X := by
      have ha : (R - 1) * (N - 1) * (N - 2) ≤ R * N * N :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hb := Nat.mul_le_mul_left (6 * R ^ 2 * N) ha
      have heq1 : 2 * (3 * R ^ 2 * (R - 1)) * N * (N - 1) * (N - 2) =
          6 * R ^ 2 * N * ((R - 1) * (N - 1) * (N - 2)) := by ring
      have heq2 : 6 * X = 6 * R ^ 2 * N * (R * N * N) := by simp only [X]; ring
      rw [heq1, heq2]; exact hb
    omega

private lemma cubic_dist_min_le {R : ℕ} (hR : 2 ≤ R) :
    (R ^ 2 + 1) ^ 2 ≤ R ^ 3 + 3 * R ^ 2 * (R - 1) * ((R ^ 2 + 1) - 3) := by
  have hN_eq : (R ^ 2 + 1) - 3 = R ^ 2 - 2 := by omega
  rw [hN_eq]
  have hR1 : 1 ≤ R - 1 := by omega
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  have hr2 : R ^ 2 = (R ^ 2 - 2) + 2 := by omega
  have ha : R ^ 2 * (R ^ 2 - 2) ≤ R ^ 2 * ((R - 1) * (R ^ 2 - 2)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hR1)
  have hb : 2 * R ^ 2 * (R ^ 2 - 2) ≤ 2 * R ^ 2 * ((R - 1) * (R ^ 2 - 2)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hR1)
  nlinarith

private lemma cubic_dist_poly_bounds {R : ℕ} (hR : 2 ≤ R) :
    let N := R ^ 2 + 1
    let L := 6 * R * N
    let d := N ^ 2
    L ^ 4 ≤ 1296 * d ^ 3 ∧ 800 * d ^ 3 ≤ L ^ 4 := by
  intro N L d
  have hL4 : L ^ 4 = 1296 * R ^ 4 * N ^ 4 := by simp only [L]; ring
  have hd3 : d ^ 3 = N ^ 6 := by simp only [d]; ring
  rw [hL4, hd3]
  have hRN1 : R ^ 4 ≤ N ^ 2 := by simp only [N]; nlinarith
  have hRN_lin : 4 * N ≤ 5 * R ^ 2 := by simp only [N]; nlinarith
  have hRN2 : 16 * N ^ 2 ≤ 25 * R ^ 4 := by nlinarith
  constructor
  · calc 1296 * R ^ 4 * N ^ 4 = 1296 * N ^ 4 * R ^ 4 := by ring
      _ ≤ 1296 * N ^ 4 * N ^ 2 := Nat.mul_le_mul_left _ hRN1
      _ = 1296 * N ^ 6 := by ring
  · calc 800 * N ^ 6 = 50 * N ^ 4 * (16 * N ^ 2) := by ring
      _ ≤ 50 * N ^ 4 * (25 * R ^ 4) := Nat.mul_le_mul_left _ hRN2
      _ = 1250 * (R ^ 4 * N ^ 4) := by ring
      _ ≤ 1296 * (R ^ 4 * N ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 1296 * R ^ 4 * N ^ 4 := by ring

private lemma cubic_barrier_poly_bounds {R Δ : ℕ} (hR : 2 ≤ R)
    (hlo : R ^ 2 ≤ 4 * Δ) (hhi : Δ ≤ R ^ 2 + 2) :
    let N := R ^ 2 + 1
    let L := 6 * R * N
    L ^ 2 ≤ 3600 * Δ ^ 3 ∧ 10 * Δ ^ 3 ≤ L ^ 2 := by
  intro N L
  have hL2 : L ^ 2 = 36 * R ^ 2 * N ^ 2 := by simp only [L]; ring
  rw [hL2]
  have hN_le : 4 * N ≤ 5 * R ^ 2 := by simp only [N]; nlinarith
  have hN2_le : 16 * N ^ 2 ≤ 25 * R ^ 4 := by nlinarith
  have hR6_le : R ^ 6 ≤ 64 * Δ ^ 3 := by
    have h1 : (R ^ 2) ^ 3 ≤ (4 * Δ) ^ 3 := Nat.pow_le_pow_left hlo 3
    calc R ^ 6 = (R ^ 2) ^ 3 := by ring
      _ ≤ (4 * Δ) ^ 3 := h1
      _ = 64 * Δ ^ 3 := by ring
  constructor
  · have h1 : 16 * (36 * R ^ 2 * N ^ 2) ≤ 36 * R ^ 2 * (25 * R ^ 4) := by
      have := Nat.mul_le_mul_left (36 * R ^ 2) hN2_le; linarith
    have h2 : 36 * R ^ 2 * (25 * R ^ 4) = 900 * R ^ 6 := by ring
    have h3 : 900 * R ^ 6 ≤ 900 * (64 * Δ ^ 3) := Nat.mul_le_mul_left 900 hR6_le
    omega
  · have hΔ_le : 2 * Δ ≤ 3 * R ^ 2 := by nlinarith
    have h1 : (2 * Δ) ^ 3 ≤ (3 * R ^ 2) ^ 3 := Nat.pow_le_pow_left hΔ_le 3
    have h2 : 8 * Δ ^ 3 ≤ 27 * R ^ 6 := by
      calc 8 * Δ ^ 3 = (2 * Δ) ^ 3 := by ring
        _ ≤ (3 * R ^ 2) ^ 3 := h1
        _ = 27 * R ^ 6 := by ring
    have h3 : R ^ 6 ≤ R ^ 2 * N ^ 2 := by
      have : R ^ 4 ≤ N ^ 2 := by simp only [N]; nlinarith
      have := Nat.mul_le_mul_left (R ^ 2) this; linarith
    linarith

private lemma cubic_dist_rpow_bounds {L d : ℕ} (h1 : L ^ 4 ≤ 1296 * d ^ 3)
    (h2 : 800 * d ^ 3 ≤ L ^ 4) :
    (1 / 11 : ℝ) * (L : ℝ) ^ ((4 : ℝ) / 3) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ (1 / 9 : ℝ) * (L : ℝ) ^ ((4 : ℝ) / 3) := by
  constructor
  · refine rpow_div3_le_of_pow3_le (Nat.cast_nonneg L) (Nat.cast_nonneg d) (by norm_num) 4 ?_
    have h : (L : ℝ) ^ 4 ≤ 1296 * (d : ℝ) ^ 3 := by exact_mod_cast h1
    have hd0 : 0 ≤ (d : ℝ) ^ 3 := by positivity
    calc (L : ℝ) ^ 4 ≤ 1296 * (d : ℝ) ^ 3 := h
      _ ≤ 1331 * (d : ℝ) ^ 3 := by linarith
      _ = (11 * (d : ℝ)) ^ 3 := by ring
  · refine le_rpow_div3_of_pow3_le (Nat.cast_nonneg L) (by norm_num) 4 ?_
    have h : 800 * (d : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := by exact_mod_cast h2
    have hd0 : 0 ≤ (d : ℝ) ^ 3 := by positivity
    calc (9 * (d : ℝ)) ^ 3 = 729 * (d : ℝ) ^ 3 := by ring
      _ ≤ 800 * (d : ℝ) ^ 3 := by linarith
      _ ≤ (L : ℝ) ^ 4 := h

private lemma cubic_barrier_rpow_bounds {L Δ : ℕ} (h1 : L ^ 2 ≤ 3600 * Δ ^ 3)
    (h2 : 10 * Δ ^ 3 ≤ L ^ 2) :
    (1 / 16 : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3) ≤ (Δ : ℝ) ∧
      (Δ : ℝ) ≤ (1 / 2 : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3) := by
  constructor
  · refine rpow_div3_le_of_pow3_le (Nat.cast_nonneg L) (Nat.cast_nonneg Δ) (by norm_num) 2 ?_
    have h : (L : ℝ) ^ 2 ≤ 3600 * (Δ : ℝ) ^ 3 := by exact_mod_cast h1
    have hΔ0 : 0 ≤ (Δ : ℝ) ^ 3 := by positivity
    calc (L : ℝ) ^ 2 ≤ 3600 * (Δ : ℝ) ^ 3 := h
      _ ≤ 4096 * (Δ : ℝ) ^ 3 := by linarith
      _ = (16 * (Δ : ℝ)) ^ 3 := by ring
  · refine le_rpow_div3_of_pow3_le (Nat.cast_nonneg L) (by norm_num) 2 ?_
    have h : 10 * (Δ : ℝ) ^ 3 ≤ (L : ℝ) ^ 2 := by exact_mod_cast h2
    have hΔ0 : 0 ≤ (Δ : ℝ) ^ 3 := by positivity
    calc (2 * (Δ : ℝ)) ^ 3 = 8 * (Δ : ℝ) ^ 3 := by ring
      _ ≤ 10 * (Δ : ℝ) ^ 3 := by linarith
      _ ≤ (L : ℝ) ^ 2 := h

/-- **Main Theorem of `arXiv:1406.4227` (`main.tex:12-16, 134-149`)**:
For every integer scale $R \ge 2$, setting $N = R^2 + 1$ and $L = 6 R (R^2 + 1)$ yields a 3D
topological stabilizer code `C := cubicWeldedCode R (R ^ 2 + 1) hR _` embedded inside the integer
cube $[0, L)^3 \subset \mathbb{Z}^3$ via `embedCubicQubit` with:
1. **3D volume scaling**: $L^3 / 108 \le n \le L^3$ physical qubits;
2. **Finite density**: at most `31` qubits per integer lattice site;
3. **3D geometric locality & bounded check weight**: every $X$-star (weight $\le 6$) and every
   $Z$-plaquette (weight $\le 8$) has $\ell_\infty$ interaction diameter at most `62`;
4. **Encoded logical qubit & 2-fold ground-state degeneracy**: $k = 1$,
   $\dim_{\mathbb{C}} \mathcal{C} = 2$, matching the ground-state eigenspace of
   `stabilizerHamiltonian (cssGenerators C)`;
5. **Macroscopic code distance**: $d_{\min} = (R^2 + 1)^2$, satisfying both exact polynomial
   scaling $L^4 \le 1296 \cdot d_{\min}^3$ and $800 \cdot d_{\min}^3 \le L^4$ and real
   power-law scaling $\frac{1}{11} L^{4/3} \le d_{\min} \le \frac{1}{9} L^{4/3}$;
6. **Power-law energy barrier**: $\Delta = \min(\Delta^Z, \Delta^X)$ satisfies
   $R^2 / 4 \le \Delta \le R^2 + 2$, exact polynomial scaling
   $L^2 \le 3600 \cdot \Delta^3$ and $10 \cdot \Delta^3 \le L^2$, and real power-law scaling
   $\frac{1}{16} L^{2/3} \le \Delta \le \frac{1}{2} L^{2/3}$. -/
theorem main_theorem_power_law_energy_barrier (R : ℕ) (hR : 2 ≤ R) :
    let N := R ^ 2 + 1
    let L := 6 * R * N
    let hN5 : 5 ≤ N := by dsimp [N]; nlinarith
    let C := cubicWeldedCode R N hR (by omega)
    let n := Fintype.card (WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N)
    let d := C.toStabilizerCode.minDist
    let Δ := energyBarrier C.toStabilizerCode (cssGenerators C)
    -- (1) Bounding box `[0, L)^3` and 3D qubit count `n = Θ(L^3)`
    (∀ q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N,
      0 ≤ (embedCubicQubit hN5 q).1 ∧ (embedCubicQubit hN5 q).1 < (L : ℤ) ∧
      0 ≤ (embedCubicQubit hN5 q).2.1 ∧ (embedCubicQubit hN5 q).2.1 < (L : ℤ) ∧
      0 ≤ (embedCubicQubit hN5 q).2.2 ∧ (embedCubicQubit hN5 q).2.2 < (L : ℤ)) ∧
    (L ^ 3 ≤ 108 * n ∧ n ≤ L ^ 3) ∧
    -- (2) Finite density (`≤ 31` qubits per `ℤ³` site)
    (∀ p : ℤ × ℤ × ℤ,
      (Finset.univ.filter fun q : WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N ↦
        embedCubicQubit hN5 q = p).card ≤ 31) ∧
    -- (3) Bounded check weight (`≤ 6` for X, `≤ 8` for Z) and `ℓ∞` locality (`≤ 62`)
    (∀ s, hammingNorm (C.hX s) ≤ 6) ∧
    (∀ c, hammingNorm (C.hZ c) ≤ 8) ∧
    (∀ s q₁ q₂, C.hX s q₁ ≠ 0 → C.hX s q₂ ≠ 0 →
      linfDist (embedCubicQubit hN5 q₁) (embedCubicQubit hN5 q₂) ≤ 62) ∧
    (∀ c q₁ q₂, C.hZ c q₁ ≠ 0 → C.hZ c q₂ ≠ 0 →
      linfDist (embedCubicQubit hN5 q₁) (embedCubicQubit hN5 q₂) ≤ 62) ∧
    -- (4) Logical dimension `k = 1`, degeneracy `2`, and Hamiltonian ground-state space
    C.toStabilizerCode.numLogicalQubits = 1 ∧
    Module.finrank ℂ C.toStabilizerCode.codeSubspace = 2 ∧
    (∀ ψ : QubitHilbert (WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N),
      ψ ∈ C.toStabilizerCode.codeSubspace ↔
        stabilizerHamiltonian (cssGenerators C) ψ =
          (-(Fintype.card (WeldedXCheck (Grid3DEdge R) N ⊕
              WeldedZCheck (Fin R × Fin R × Fin R) (Grid3DEdge R) N) : ℂ)) • ψ) ∧
    -- (5) Macroscopic code distance `d = (R^2 + 1)^2 = Θ(L^{4/3})`
    d = N ^ 2 ∧
    (L ^ 4 ≤ 1296 * d ^ 3 ∧ 800 * d ^ 3 ≤ L ^ 4) ∧
    ((1 / 11 : ℝ) * (L : ℝ) ^ ((4 : ℝ) / 3) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ (1 / 9 : ℝ) * (L : ℝ) ^ ((4 : ℝ) / 3)) ∧
    -- (6) Power-law energy barrier `Δ = Θ(L^{2/3})`
    (R ^ 2 ≤ 4 * Δ ∧ Δ ≤ R ^ 2 + 2) ∧
    (L ^ 2 ≤ 3600 * Δ ^ 3 ∧ 10 * Δ ^ 3 ≤ L ^ 2) ∧
    ((1 / 16 : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3) ≤ (Δ : ℝ) ∧
      (Δ : ℝ) ≤ (1 / 2 : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3)) := by
  intro N L hN5 C n d Δ
  have hsum := cubicWeldedCode_summary hR (show 3 ≤ N by omega)
  have hcard_V : Fintype.card (Fin R × Fin R × Fin R) = R ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hcard_E : Fintype.card (Grid3DEdge R) = 3 * R ^ 2 * (R - 1) := card_grid3DEdge R
  have hn_eq : n = R ^ 3 * N ^ 2 + 3 * R ^ 2 * (R - 1) * N ^ 2 * (N - 3) +
      2 * (3 * R ^ 2 * (R - 1)) * N * (N - 1) * (N - 2) := by
    dsimp only [n]
    rw [card_weldedQubit, hcard_V, hcard_E]
  have hn_bounds : L ^ 3 ≤ 108 * n ∧ n ≤ L ^ 3 := by
    rw [hn_eq]; exact cubic_qubit_count_bounds hR hN5
  have hd_eq : d = N ^ 2 := by
    have hk : 0 < C.toStabilizerCode.numLogicalQubits := by rw [hsum.1]; omega
    have hmin := C.minDist_toStabilizerCode hk
    rw [hsum.2.2.1, hsum.2.2.2.1] at hmin
    have hle : N ^ 2 ≤ R ^ 3 + 3 * R ^ 2 * (R - 1) * (N - 3) := cubic_dist_min_le hR
    change C.toStabilizerCode.minDist = N ^ 2
    rw [hmin, min_eq_right hle]
  have hd_poly : L ^ 4 ≤ 1296 * d ^ 3 ∧ 800 * d ^ 3 ≤ L ^ 4 := by
    rw [hd_eq]; exact cubic_dist_poly_bounds hR
  have hd_rpow := cubic_dist_rpow_bounds hd_poly.1 hd_poly.2
  have hΔ_eq : Δ = min (zEnergyBarrier C) (xEnergyBarrier C) := by
    have hk : 0 < C.toStabilizerCode.numLogicalQubits := by rw [hsum.1]; omega
    exact css_energyBarrier_eq_min hk
  have hΔ_bounds : R ^ 2 ≤ 4 * Δ ∧ Δ ≤ R ^ 2 + 2 := by
    rw [hΔ_eq]
    have hz : R ^ 2 ≤ 4 * zEnergyBarrier C ∧ zEnergyBarrier C ≤ R ^ 2 + R + 1 := hsum.2.2.2.2.1
    have hx : N ≤ xEnergyBarrier C ∧ xEnergyBarrier C ≤ N + 1 := hsum.2.2.2.2.2
    constructor
    · rcases min_cases (zEnergyBarrier C) (xEnergyBarrier C) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact hz.1
      · rw [h]; dsimp only [N] at hx; omega
    · exact (min_le_right _ _).trans (by dsimp only [N] at hx; omega)
  have hΔ_poly : L ^ 2 ≤ 3600 * Δ ^ 3 ∧ 10 * Δ ^ 3 ≤ L ^ 2 :=
    cubic_barrier_poly_bounds hR hΔ_bounds.1 hΔ_bounds.2
  have hΔ_rpow := cubic_barrier_rpow_bounds hΔ_poly.1 hΔ_poly.2
  have hground : ∀ ψ : QubitHilbert (WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N),
      ψ ∈ C.toStabilizerCode.codeSubspace ↔
        stabilizerHamiltonian (cssGenerators C) ψ =
          (-(Fintype.card (WeldedXCheck (Grid3DEdge R) N ⊕
              WeldedZCheck (Fin R × Fin R × Fin R) (Grid3DEdge R) N) : ℂ)) • ψ := fun ψ ↦
    mem_codeSubspace_iff_hamiltonian_ground (cssGenerators C)
      (cssGenerators_mem_stabilizer C) (closure_cssGenerators_eq_stabilizer C) ψ
  refine ⟨fun q ↦ embedCubicQubit_mem_box hN5 q, hn_bounds,
    fun p ↦ embedCubicQubit_finite_density hN5 p,
    fun s ↦ cubicWeldedCode_xCheck_weight_le hR (by omega) s,
    fun c ↦ cubicWeldedCode_zCheck_weight_le hR (by omega) c,
    fun s q₁ q₂ h₁ h₂ ↦ cubicWeldedCode_xCheck_locality hR hN5 s h₁ h₂,
    fun c q₁ q₂ h₁ h₂ ↦ cubicWeldedCode_zCheck_locality hR hN5 c h₁ h₂,
    hsum.1, hsum.2.1, hground, hd_eq, hd_poly, hd_rpow, hΔ_bounds, hΔ_poly, hΔ_rpow⟩

end MainTheorem

end Papers.arxiv_1406_4227
