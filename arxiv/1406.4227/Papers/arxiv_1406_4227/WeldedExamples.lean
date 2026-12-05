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

public import Papers.arxiv_1406_4227.WeldedEnergyBarrier
public import Papers.arxiv_1406_4227.Welding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Welded Solid Codes (§2A, §2B, §3) and CSS Welding Bridge

This module instantiates the unified graph-welded solid code $\mathcal{W}(G, N)$ and its exact
energy barriers on:
* the single solid code (`solidCode`, §2A, `main.tex:106-112`),
* three welded solid codes (`threeWeldedSolids`, §2B, `main.tex:114-120`), and
* the 3D cubic lattice of welded solid codes (`cubicWeldedCode`, §3, `main.tex:134-149`),

and establishes the formal bridge (`weldedStabilizerCode_two_solids_eq`) showing that welding two
single solid codes via the general `weldedStabilizerCode` construction from `Welding.lean` yields
the exact same stabilizer code as `(weldedSolidCSS path3Oriented N hN).toStabilizerCode`.

## Main definitions

* `Papers.«arxiv-1406.4227».solidCode`, `Papers.«arxiv-1406.4227».threeWeldedSolids`,
  `Papers.«arxiv-1406.4227».cubicWeldedCode`, `Papers.«arxiv-1406.4227».path3Oriented`.

## Main results

* `Papers.«arxiv-1406.4227».solidCode_summary`,
  `Papers.«arxiv-1406.4227».threeWeldedSolids_summary`,
  `Papers.«arxiv-1406.4227».cubicWeldedCode_summary`.
* `Papers.«arxiv-1406.4227».weldedStabilizerCode_two_solids_eq`.
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped Matrix

namespace Papers.arxiv_1406_4227

private lemma zmod2_cases_ex (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma dite_true_ex {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := by simp [h]

private lemma dite_false_ex {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if hp : P then a hp else b hp) = b h := by simp [h]

private lemma isingEnergyBarrier_congr {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    isingEnergyBarrier G₁ = isingEnergyBarrier G₂ := by
  subst h; convert rfl

/-! ### 1. Instantiations for §2A (Single Solid), §2B (Three Welded Solids), and §3 (3D Grid) -/

section ConcreteInstantiations

/-- Single 3D toric solid code $\mathcal{W}(K_2, N)$ (§2A, `main.tex:106-112`). -/
def solidCode (N : ℕ) (hN : 3 ≤ N) :
    CSSCode (WeldedXCheck Unit N) (WeldedZCheck (Fin 2) Unit N) (WeldedQubit (Fin 2) Unit N) :=
  weldedSolidCSS path2Oriented N hN

/-- §2A Single Solid Code summary (`main.tex:106-112`): $k = 1$ (ground-state degeneracy $2$),
$d_Z = N - 1$, $d_X = N^2$, $\Delta^Z = 1$, $N \le \Delta^X \le N + 1$, and $\Delta = 1$. -/
theorem solidCode_summary {N : ℕ} (hN : 3 ≤ N) :
    (solidCode N hN).toStabilizerCode.numLogicalQubits = 1 ∧
    Module.finrank ℂ (solidCode N hN).toStabilizerCode.codeSubspace = 2 ∧
    (solidCode N hN).distX = N - 1 ∧
    (solidCode N hN).distZ = N ^ 2 ∧
    (solidCode N hN).toStabilizerCode.minDist = N - 1 ∧
    zEnergyBarrier (solidCode N hN) = 1 ∧
    (N ≤ xEnergyBarrier (solidCode N hN) ∧ xEnergyBarrier (solidCode N hN) ≤ N + 1) ∧
    energyBarrier (solidCode N hN).toStabilizerCode (cssGenerators (solidCode N hN)) = 1 := by
  have h2D := isingEnergyBarrier_grid2DGraph_bounds (N := N) (by omega)
  have hdistX : (solidCode N hN).distX = N - 1 := by
    rw [solidCode, distX_weldedSolidCSS]; simp; omega
  have hdistZ : (solidCode N hN).distZ = N ^ 2 := distZ_weldedSolidCSS path2Oriented N hN
  have hmin : (solidCode N hN).toStabilizerCode.minDist = N - 1 := by
    rw [solidCode, minDist_weldedSolidCSS]
    simp only [Fintype.card_fin, Fintype.card_unit, one_mul]
    have hle : 2 + (N - 3) ≤ N ^ 2 := by
      have : N - 3 ≤ N := Nat.sub_le N 3
      nlinarith
    rw [min_eq_left hle]; omega
  have hzE : zEnergyBarrier (solidCode N hN) = 1 := by
    rw [solidCode, zEnergyBarrier_weldedSolid_eq,
      isingEnergyBarrier_congr toSimpleGraph_path2Oriented, isingEnergyBarrier_path2Graph]
  have hxE : xEnergyBarrier (solidCode N hN) = isingEnergyBarrier (grid2DGraph N) :=
    xEnergyBarrier_weldedSolid_eq path2Oriented N hN
  have hE :
      energyBarrier (solidCode N hN).toStabilizerCode (cssGenerators (solidCode N hN)) = 1 := by
    rw [solidCode, energyBarrier_weldedSolid_eq,
      isingEnergyBarrier_congr toSimpleGraph_path2Oriented, isingEnergyBarrier_path2Graph]
    exact min_eq_left (by omega)
  exact ⟨numLogicalQubits_weldedSolidCSS path2Oriented N hN,
    finrank_codeSubspace_weldedSolidCSS path2Oriented N hN,
    hdistX, hdistZ, hmin, hzE, by rw [hxE]; exact h2D, hE⟩

/-- Three solid codes welded on a shared surface: $\mathcal{W}(K_{1,3}, N)$ (§2B,
`main.tex:114-120`). -/
def threeWeldedSolids (N : ℕ) (hN : 3 ≤ N) :
    CSSCode (WeldedXCheck (Fin 3) N) (WeldedZCheck (Fin 4) (Fin 3) N)
      (WeldedQubit (Fin 4) (Fin 3) N) :=
  weldedSolidCSS star3Oriented N hN

/-- §2B Three Welded Solid Codes summary (`main.tex:114-120`): $k = 1$, $d_Z = 3 N - 5$,
$d_X = N^2$, $\Delta^Z = 2$ (doubling the single-solid $Z$-barrier), $N \le \Delta^X \le N + 1$,
and $\Delta = 2$. -/
theorem threeWeldedSolids_summary {N : ℕ} (hN : 3 ≤ N) :
    (threeWeldedSolids N hN).toStabilizerCode.numLogicalQubits = 1 ∧
    Module.finrank ℂ (threeWeldedSolids N hN).toStabilizerCode.codeSubspace = 2 ∧
    (threeWeldedSolids N hN).distX = 3 * N - 5 ∧
    (threeWeldedSolids N hN).distZ = N ^ 2 ∧
    zEnergyBarrier (threeWeldedSolids N hN) = 2 ∧
    (N ≤ xEnergyBarrier (threeWeldedSolids N hN) ∧
      xEnergyBarrier (threeWeldedSolids N hN) ≤ N + 1) ∧
    energyBarrier (threeWeldedSolids N hN).toStabilizerCode
      (cssGenerators (threeWeldedSolids N hN)) = 2 := by
  have h2D := isingEnergyBarrier_grid2DGraph_bounds (N := N) (by omega)
  have hdistX : (threeWeldedSolids N hN).distX = 3 * N - 5 := by
    rw [threeWeldedSolids, distX_weldedSolidCSS]; simp; omega
  have hdistZ : (threeWeldedSolids N hN).distZ = N ^ 2 := distZ_weldedSolidCSS star3Oriented N hN
  have hzE : zEnergyBarrier (threeWeldedSolids N hN) = 2 := by
    rw [threeWeldedSolids, zEnergyBarrier_weldedSolid_eq,
      isingEnergyBarrier_congr toSimpleGraph_star3Oriented, isingEnergyBarrier_star3Graph]
  have hxE : xEnergyBarrier (threeWeldedSolids N hN) = isingEnergyBarrier (grid2DGraph N) :=
    xEnergyBarrier_weldedSolid_eq star3Oriented N hN
  have hE : energyBarrier (threeWeldedSolids N hN).toStabilizerCode
      (cssGenerators (threeWeldedSolids N hN)) = 2 := by
    rw [threeWeldedSolids, energyBarrier_weldedSolid_eq,
      isingEnergyBarrier_congr toSimpleGraph_star3Oriented, isingEnergyBarrier_star3Graph]
    exact min_eq_left (by omega)
  exact ⟨numLogicalQubits_weldedSolidCSS star3Oriented N hN,
    finrank_codeSubspace_weldedSolidCSS star3Oriented N hN,
    hdistX, hdistZ, hzE, by rw [hxE]; exact h2D, hE⟩

/-- 3D cubic lattice of welded solid codes $\mathcal{W}(G_R, N)$ (§3, `main.tex:134-149`). -/
def cubicWeldedCode (R N : ℕ) (hR : 2 ≤ R) (hN : 3 ≤ N) :
    CSSCode (WeldedXCheck (Grid3DEdge R) N)
      (WeldedZCheck (Fin R × Fin R × Fin R) (Grid3DEdge R) N)
      (WeldedQubit (Fin R × Fin R × Fin R) (Grid3DEdge R) N) :=
  weldedSolidCSS (grid3DOriented R hR) N hN

theorem hX_cubicWeldedCode (R N : ℕ) (hR : 2 ≤ R) (hN : 3 ≤ N) :
    (cubicWeldedCode R N hR hN).hX = weldedHX (grid3DOriented R hR) N hN := by
  exact hX_weldedSolidCSS (grid3DOriented R hR) N hN

theorem hZ_cubicWeldedCode (R N : ℕ) (hR : 2 ≤ R) (hN : 3 ≤ N) :
    (cubicWeldedCode R N hR hN).hZ = weldedHZ (grid3DOriented R hR) N hN := by
  exact hZ_weldedSolidCSS (grid3DOriented R hR) N hN

/-- §3 3D Cubic Welded Solid Code summary (`main.tex:134-149`): exact $k = 1$, $d_Z$, $d_X = N^2$,
and Ising-controlled $Z$- and $X$-energy barriers. -/
theorem cubicWeldedCode_summary {R N : ℕ} (hR : 2 ≤ R) (hN : 3 ≤ N) :
    (cubicWeldedCode R N hR hN).toStabilizerCode.numLogicalQubits = 1 ∧
    Module.finrank ℂ (cubicWeldedCode R N hR hN).toStabilizerCode.codeSubspace = 2 ∧
    (cubicWeldedCode R N hR hN).distX = R ^ 3 + 3 * R ^ 2 * (R - 1) * (N - 3) ∧
    (cubicWeldedCode R N hR hN).distZ = N ^ 2 ∧
    (R ^ 2 ≤ 4 * zEnergyBarrier (cubicWeldedCode R N hR hN) ∧
      zEnergyBarrier (cubicWeldedCode R N hR hN) ≤ R ^ 2 + R + 1) ∧
    (N ≤ xEnergyBarrier (cubicWeldedCode R N hR hN) ∧
      xEnergyBarrier (cubicWeldedCode R N hR hN) ≤ N + 1) := by
  have h3D := isingEnergyBarrier_grid3DGraph_bounds hR
  have h2D := isingEnergyBarrier_grid2DGraph_bounds (N := N) (by omega)
  have hdistX : (cubicWeldedCode R N hR hN).distX = R ^ 3 + 3 * R ^ 2 * (R - 1) * (N - 3) := by
    rw [cubicWeldedCode, distX_weldedSolidCSS, card_grid3DEdge]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hzE : zEnergyBarrier (cubicWeldedCode R N hR hN) = isingEnergyBarrier (grid3DGraph R) := by
    rw [cubicWeldedCode, zEnergyBarrier_weldedSolid_eq,
      isingEnergyBarrier_congr (toSimpleGraph_grid3DOriented R hR)]
  have hxE : xEnergyBarrier (cubicWeldedCode R N hR hN) = isingEnergyBarrier (grid2DGraph N) :=
    xEnergyBarrier_weldedSolid_eq (grid3DOriented R hR) N hN
  exact ⟨numLogicalQubits_weldedSolidCSS (grid3DOriented R hR) N hN,
    finrank_codeSubspace_weldedSolidCSS (grid3DOriented R hR) N hN,
    hdistX, distZ_weldedSolidCSS (grid3DOriented R hR) N hN,
    by rw [hzE]; exact h3D, by rw [hxE]; exact h2D⟩

end ConcreteInstantiations

/-! ### 4. Formal Bridge Between Abstract CSS Welding (`Welding.lean`) and Welded Solid Codes -/

section WeldingBridge

/-- Oriented 2-edge path graph $P_3$ ($0 \to 1 \to 2$), modeling two single solid codes welded
along the shared middle surface $W_1$. -/
def path3Oriented : OrientedGraph (Fin 3) (Fin 2) where
  src e := if e = 0 then 0 else 1
  dst e := if e = 0 then 1 else 2
  ne_endpoints e := by fin_cases e <;> decide
  edge_inj e₁ e₂ h := by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert h; decide)
  nonempty_V := ⟨0⟩
  connected u v := by
    have hto1 : ∀ x : Fin 3, Relation.ReflTransGen
        (fun a b ↦ ∃ e : Fin 2,
          ((if e = 0 then (0 : Fin 3) else 1) = a ∧ (if e = 0 then (1 : Fin 3) else 2) = b) ∨
          ((if e = 0 then (0 : Fin 3) else 1) = b ∧ (if e = 0 then (1 : Fin 3) else 2) = a))
        x 1 := by
      intro x; fin_cases x
      · exact .single ⟨0, .inl ⟨rfl, rfl⟩⟩
      · exact .refl
      · exact .single ⟨1, .inr ⟨rfl, rfl⟩⟩
    have hfrom1 : ∀ x : Fin 3, Relation.ReflTransGen
        (fun a b ↦ ∃ e : Fin 2,
          ((if e = 0 then (0 : Fin 3) else 1) = a ∧ (if e = 0 then (1 : Fin 3) else 2) = b) ∨
          ((if e = 0 then (0 : Fin 3) else 1) = b ∧ (if e = 0 then (1 : Fin 3) else 2) = a))
        1 x := by
      intro x; fin_cases x
      · exact .single ⟨0, .inr ⟨rfl, rfl⟩⟩
      · exact .refl
      · exact .single ⟨1, .inl ⟨rfl, rfl⟩⟩
    exact (hto1 u).trans (hfrom1 v)

private def isLeftSolidQubit {N : ℕ} : WeldedQubit (Fin 3) (Fin 2) N → Bool
  | .weld v _ _ => decide (v = 0 ∨ v = 1)
  | .bulkZ e _ _ _ => decide (e = 0)
  | .bulkX e _ _ _ => decide (e = 0)
  | .bulkY e _ _ _ => decide (e = 0)

private def isRightSolidQubit {N : ℕ} : WeldedQubit (Fin 3) (Fin 2) N → Bool
  | .weld v _ _ => decide (v = 1 ∨ v = 2)
  | .bulkZ e _ _ _ => decide (e = 1)
  | .bulkX e _ _ _ => decide (e = 1)
  | .bulkY e _ _ _ => decide (e = 1)

/-- Qubit subset `Q₁` of the first solid (edge `0`, endpoints `0` and `1`) inside
`WeldedQubit (Fin 3) (Fin 2) N`. -/
def leftSolidQubits (N : ℕ) : Finset (WeldedQubit (Fin 3) (Fin 2) N) :=
  Finset.univ.filter fun q ↦ isLeftSolidQubit q = true

/-- Qubit subset `Q₂` of the second solid (edge `1`, endpoints `1` and `2`) inside
`WeldedQubit (Fin 3) (Fin 2) N`. -/
def rightSolidQubits (N : ℕ) : Finset (WeldedQubit (Fin 3) (Fin 2) N) :=
  Finset.univ.filter fun q ↦ isRightSolidQubit q = true

/-- Embedding the single solid code qubits into the left solid of `path3Oriented`. -/
def embedLeftQubit {N : ℕ} : WeldedQubit (Fin 2) Unit N → WeldedQubit (Fin 3) (Fin 2) N
  | .weld v i j => .weld (if v = 0 then 0 else 1) i j
  | .bulkZ _ i j k => .bulkZ 0 i j k
  | .bulkX _ i j k => .bulkX 0 i j k
  | .bulkY _ i j k => .bulkY 0 i j k

/-- Embedding the single solid code qubits into the right solid of `path3Oriented`. -/
def embedRightQubit {N : ℕ} : WeldedQubit (Fin 2) Unit N → WeldedQubit (Fin 3) (Fin 2) N
  | .weld v i j => .weld (if v = 0 then 1 else 2) i j
  | .bulkZ _ i j k => .bulkZ 1 i j k
  | .bulkX _ i j k => .bulkX 1 i j k
  | .bulkY _ i j k => .bulkY 1 i j k

private lemma embedLeftQubit_inj {N : ℕ} : Function.Injective (@embedLeftQubit N) := by
  intro q₁ q₂ h
  cases q₁ <;> cases q₂ <;> simp only [embedLeftQubit] at h
  all_goals try cases h
  · rename_i v₁ i₁ j₁ v₂ i₂ j₂
    have hv : (if v₁ = 0 then (0 : Fin 3) else 1) = if v₂ = 0 then 0 else 1 := by
      injection h
    have hi : i₁ = i₂ := by injection h
    have hj : j₁ = j₂ := by injection h
    have hv' : v₁ = v₂ := by fin_cases v₁ <;> fin_cases v₂ <;> simp at hv ⊢
    rw [hv', hi, hj]
  · rfl
  · rfl
  · rfl

private lemma embedRightQubit_inj {N : ℕ} : Function.Injective (@embedRightQubit N) := by
  intro q₁ q₂ h
  cases q₁ <;> cases q₂ <;> simp only [embedRightQubit] at h
  all_goals try cases h
  · rename_i v₁ i₁ j₁ v₂ i₂ j₂
    have hv : (if v₁ = 0 then (1 : Fin 3) else 2) = if v₂ = 0 then 1 else 2 := by
      injection h
    have hi : i₁ = i₂ := by injection h
    have hj : j₁ = j₂ := by injection h
    have hv' : v₁ = v₂ := by fin_cases v₁ <;> fin_cases v₂ <;> simp at hv ⊢
    rw [hv', hi, hj]
  · rfl
  · rfl
  · rfl

/-- Left single solid CSS code embedded on the ambient qubits of `path3Oriented`. -/
def leftEmbeddedSolid (N : ℕ) (hN : 3 ≤ N) :
    CSSCode (WeldedXCheck Unit N) (WeldedZCheck (Fin 2) Unit N)
      (WeldedQubit (Fin 3) (Fin 2) N) where
  hX := Matrix.of fun s q ↦
    if h : ∃ q₀, embedLeftQubit q₀ = q then (solidCode N hN).hX s h.choose else 0
  hZ := Matrix.of fun c q ↦
    if h : ∃ q₀, embedLeftQubit q₀ = q then (solidCode N hN).hZ c h.choose else 0
  orth := by
    ext s c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ q : WeldedQubit (Fin 3) (Fin 2) N,
        (if h : ∃ q₀, embedLeftQubit q₀ = q then (solidCode N hN).hX s h.choose else 0) *
        (if h : ∃ q₀, embedLeftQubit q₀ = q then (solidCode N hN).hZ c h.choose else 0)) =
        ∑ q₀ : WeldedQubit (Fin 2) Unit N,
          (solidCode N hN).hX s q₀ * (solidCode N hN).hZ c q₀ := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image embedLeftQubit) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h ↦ embedLeftQubit_inj h)]
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        have hex : ∃ q', embedLeftQubit q' = embedLeftQubit q₀ := ⟨q₀, rfl⟩
        have hch : hex.choose = q₀ := embedLeftQubit_inj hex.choose_spec
        simp [hex, hch]
      · intro q _ hnot
        have hnex : ¬ ∃ q₀, embedLeftQubit q₀ = q := fun ⟨q₀, hq₀⟩ ↦
          hnot (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, hq₀⟩)
        simp [hnex]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [hsum]
    have horth := congrFun (congrFun (solidCode N hN).orth s) c
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using horth

/-- Right single solid CSS code embedded on the ambient qubits of `path3Oriented`. -/
def rightEmbeddedSolid (N : ℕ) (hN : 3 ≤ N) :
    CSSCode (WeldedXCheck Unit N) (WeldedZCheck (Fin 2) Unit N)
      (WeldedQubit (Fin 3) (Fin 2) N) where
  hX := Matrix.of fun s q ↦
    if h : ∃ q₀, embedRightQubit q₀ = q then (solidCode N hN).hX s h.choose else 0
  hZ := Matrix.of fun c q ↦
    if h : ∃ q₀, embedRightQubit q₀ = q then (solidCode N hN).hZ c h.choose else 0
  orth := by
    ext s c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ q : WeldedQubit (Fin 3) (Fin 2) N,
        (if h : ∃ q₀, embedRightQubit q₀ = q then (solidCode N hN).hX s h.choose else 0) *
        (if h : ∃ q₀, embedRightQubit q₀ = q then (solidCode N hN).hZ c h.choose else 0)) =
        ∑ q₀ : WeldedQubit (Fin 2) Unit N,
          (solidCode N hN).hX s q₀ * (solidCode N hN).hZ c q₀ := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image embedRightQubit) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h ↦ embedRightQubit_inj h)]
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        have hex : ∃ q', embedRightQubit q' = embedRightQubit q₀ := ⟨q₀, rfl⟩
        have hch : hex.choose = q₀ := embedRightQubit_inj hex.choose_spec
        simp [hex, hch]
      · intro q _ hnot
        have hnex : ¬ ∃ q₀, embedRightQubit q₀ = q := fun ⟨q₀, hq₀⟩ ↦
          hnot (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, hq₀⟩)
        simp [hnex]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [hsum]
    have horth := congrFun (congrFun (solidCode N hN).orth s) c
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using horth

private theorem embedLeftQubit_range {N : ℕ} (q : WeldedQubit (Fin 3) (Fin 2) N) :
    (∃ q₀, embedLeftQubit q₀ = q) ↔ q ∈ leftSolidQubits N := by
  simp only [leftSolidQubits, Finset.mem_filter, Finset.mem_univ, true_and]
  cases q with
  | weld v i j =>
    simp only [isLeftSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedLeftQubit] at hq₀
      · rename_i v₀ _ _; have hv : (if v₀ = 0 then (0 : Fin 3) else 1) = v := by injection hq₀
        fin_cases v₀ <;> simp [← hv]
      all_goals cases hq₀
    · rintro (rfl | rfl)
      · exact ⟨.weld 0 i j, rfl⟩
      · exact ⟨.weld 1 i j, rfl⟩
  | bulkZ e i j k =>
    simp only [isLeftSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedLeftQubit] at hq₀ <;> cases hq₀
      rfl
    · rintro rfl; exact ⟨.bulkZ () i j k, rfl⟩
  | bulkX e i j k =>
    simp only [isLeftSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedLeftQubit] at hq₀ <;> cases hq₀
      rfl
    · rintro rfl; exact ⟨.bulkX () i j k, rfl⟩
  | bulkY e i j k =>
    simp only [isLeftSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedLeftQubit] at hq₀ <;> cases hq₀
      rfl
    · rintro rfl; exact ⟨.bulkY () i j k, rfl⟩

private theorem embedRightQubit_range {N : ℕ} (q : WeldedQubit (Fin 3) (Fin 2) N) :
    (∃ q₀, embedRightQubit q₀ = q) ↔ q ∈ rightSolidQubits N := by
  simp only [rightSolidQubits, Finset.mem_filter, Finset.mem_univ, true_and]
  cases q with
  | weld v i j =>
    simp only [isRightSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedRightQubit] at hq₀
      · rename_i v₀ _ _; have hv : (if v₀ = 0 then (1 : Fin 3) else 2) = v := by injection hq₀
        fin_cases v₀ <;> simp [← hv]
      all_goals cases hq₀
    · rintro (rfl | rfl)
      · exact ⟨.weld 0 i j, rfl⟩
      · exact ⟨.weld 1 i j, rfl⟩
  | bulkZ e i j k =>
    simp only [isRightSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedRightQubit] at hq₀ <;> cases hq₀
      rfl
    · rintro rfl; exact ⟨.bulkZ () i j k, rfl⟩
  | bulkX e i j k =>
    simp only [isRightSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedRightQubit] at hq₀ <;> cases hq₀
      rfl
    · rintro rfl; exact ⟨.bulkX () i j k, rfl⟩
  | bulkY e i j k =>
    simp only [isRightSolidQubit, decide_eq_true_eq]
    constructor
    · rintro ⟨q₀, hq₀⟩; cases q₀ <;> simp only [embedRightQubit] at hq₀ <;> cases hq₀
      rfl
    · rintro rfl; exact ⟨.bulkY () i j k, rfl⟩

/-- Every $X$-stabilizer of `leftEmbeddedSolid N hN` is supported inside `leftSolidQubits N`. -/
theorem leftEmbeddedSolid_xStabilizers_support (N : ℕ) (hN : 3 ≤ N) :
    ∀ x ∈ xStabilizers (leftEmbeddedSolid N hN).toStabilizerCode,
      x.support ⊆ leftSolidQubits N := by
  intro x hx q hq
  rw [mem_xStabilizers_iff, (leftEmbeddedSolid N hN).mem_stabilizer_toStabilizerCode_iff] at hx
  obtain ⟨⟨_, hgen, _⟩, hxtype⟩ := hx
  have hz0 : x.zVec q = 0 := congrFun (mem_xTypeSubgroup_iff.mp hxtype).2 q
  have hxne : x.xVec q ≠ 0 := by
    rw [PauliOp.mem_support_iff] at hq
    exact hq.resolve_right (not_not.mpr hz0)
  by_contra hnot
  have hnex : ¬ ∃ q₀, embedLeftQubit q₀ = q := fun h ↦ hnot ((embedLeftQubit_range q).mp h)
  obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hgen
  have hzero : x.xVec q = 0 := by
    rw [← hc]
    simp [Matrix.vecMul, dotProduct, leftEmbeddedSolid, hnex]
  exact hxne hzero

/-- Every $X$-stabilizer of `rightEmbeddedSolid N hN` is supported inside `rightSolidQubits N`. -/
theorem rightEmbeddedSolid_xStabilizers_support (N : ℕ) (hN : 3 ≤ N) :
    ∀ x ∈ xStabilizers (rightEmbeddedSolid N hN).toStabilizerCode,
      x.support ⊆ rightSolidQubits N := by
  intro x hx q hq
  rw [mem_xStabilizers_iff, (rightEmbeddedSolid N hN).mem_stabilizer_toStabilizerCode_iff] at hx
  obtain ⟨⟨_, hgen, _⟩, hxtype⟩ := hx
  have hz0 : x.zVec q = 0 := congrFun (mem_xTypeSubgroup_iff.mp hxtype).2 q
  have hxne : x.xVec q ≠ 0 := by
    rw [PauliOp.mem_support_iff] at hq
    exact hq.resolve_right (not_not.mpr hz0)
  by_contra hnot
  have hnex : ¬ ∃ q₀, embedRightQubit q₀ = q := fun h ↦ hnot ((embedRightQubit_range q).mp h)
  obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hgen
  have hzero : x.xVec q = 0 := by
    rw [← hc]
    simp [Matrix.vecMul, dotProduct, rightEmbeddedSolid, hnex]
  exact hxne hzero

/-- **Concrete-to-Abstract Welding Bridge (`main.tex:105, 114-120, Appendix`)**:
Welding `leftEmbeddedSolid N hN` and `rightEmbeddedSolid N hN` along their shared surface
$W_1 = Q_1 \cap Q_2$ via `weldedStabilizerCode` produces the exact same stabilizer code as
`(weldedSolidCSS path3Oriented N hN).toStabilizerCode`. -/
theorem weldedStabilizerCode_two_solids_eq (N : ℕ) (hN : 3 ≤ N) :
    weldedStabilizerCode (leftEmbeddedSolid N hN).toStabilizerCode
      (rightEmbeddedSolid N hN).toStabilizerCode (leftSolidQubits N) (rightSolidQubits N)
      (leftEmbeddedSolid_xStabilizers_support N hN)
      (rightEmbeddedSolid_xStabilizers_support N hN) =
      (weldedSolidCSS path3Oriented N hN).toStabilizerCode := by
  have hQ₁ := leftEmbeddedSolid_xStabilizers_support N hN
  have hQ₂ := rightEmbeddedSolid_xStabilizers_support N hN
  let C₁ := (leftEmbeddedSolid N hN).toStabilizerCode
  let C₂ := (rightEmbeddedSolid N hN).toStabilizerCode
  let C₃ := weldedStabilizerCode C₁ C₂ (leftSolidQubits N) (rightSolidQubits N) hQ₁ hQ₂
  let W := (weldedSolidCSS path3Oriented N hN).toStabilizerCode
  have hQ12_union : leftSolidQubits N ∪ rightSolidQubits N = Finset.univ := by
    ext q; simp only [Finset.mem_union, leftSolidQubits, rightSolidQubits, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    cases q with
    | weld v _ _ =>
      simp only [isLeftSolidQubit, isRightSolidQubit, decide_eq_true_eq]
      fin_cases v <;> simp
    | bulkZ e _ _ _ | bulkX e _ _ _ | bulkY e _ _ _ =>
      simp only [isLeftSolidQubit, isRightSolidQubit, decide_eq_true_eq]
      fin_cases e <;> simp
  have hL_range := @embedLeftQubit_range N
  have hR_range := @embedRightQubit_range N
  -- Row correspondence: `leftEmbeddedSolid.hX ⟨(), i, j, k⟩ = weldedHX path3 ⟨0, i, j, k⟩`,
  -- `rightEmbeddedSolid.hX ⟨(), i, j, k⟩ = weldedHX path3 ⟨1, i, j, k⟩`.
  have hXL_row : ∀ (i j : Fin N) (k : Fin (N - 2)),
      (leftEmbeddedSolid N hN).hX ⟨(), i, j, k⟩ = weldedHX path3Oriented N hN ⟨0, i, j, k⟩ := by
    intro i j k; ext q
    simp only [leftEmbeddedSolid, Matrix.of_apply, solidCode, hX_weldedSolidCSS]
    by_cases hex : ∃ q₀, embedLeftQubit q₀ = q
    · rw [dite_true_ex hex]
      have hq₀ : embedLeftQubit hex.choose = q := hex.choose_spec
      generalize hex.choose = q₀ at hq₀ ⊢
      clear hex
      subst hq₀
      cases q₀ with
      | weld v i' j' =>
        fin_cases v <;>
          simp [embedLeftQubit, weldedHX_weld, path2Oriented_src, path2Oriented_dst,
            path3Oriented]
      | bulkZ e i' j' m =>
        cases e; simp [embedLeftQubit, weldedHX_bulkZ]
      | bulkX e i' j' k' =>
        cases e; simp [embedLeftQubit, weldedHX_bulkX]
      | bulkY e i' j' k' =>
        cases e; simp [embedLeftQubit, weldedHX_bulkY]
    · rw [dite_false_ex hex]
      have hnot : q ∉ leftSolidQubits N := fun h ↦ hex ((hL_range q).mpr h)
      simp only [leftSolidQubits, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases q with
      | weld v i' j' =>
        simp only [isLeftSolidQubit, decide_eq_true_eq] at hnot
        have hv : v = 2 := by fin_cases v <;> simp at hnot ⊢
        subst hv; simp [weldedHX_weld, path3Oriented]
      | bulkZ e i' j' m | bulkX e i' j' k' | bulkY e i' j' k' =>
        simp only [isLeftSolidQubit, decide_eq_true_eq] at hnot
        have he : e = 1 := by fin_cases e <;> simp at hnot ⊢
        subst he; simp [weldedHX_bulkZ, weldedHX_bulkX, weldedHX_bulkY]
  have hXR_row : ∀ (i j : Fin N) (k : Fin (N - 2)),
      (rightEmbeddedSolid N hN).hX ⟨(), i, j, k⟩ = weldedHX path3Oriented N hN ⟨1, i, j, k⟩ := by
    intro i j k; ext q
    simp only [rightEmbeddedSolid, Matrix.of_apply, solidCode, hX_weldedSolidCSS]
    by_cases hex : ∃ q₀, embedRightQubit q₀ = q
    · rw [dite_true_ex hex]
      have hq₀ : embedRightQubit hex.choose = q := hex.choose_spec
      generalize hex.choose = q₀ at hq₀ ⊢
      clear hex
      subst hq₀
      cases q₀ with
      | weld v i' j' =>
        fin_cases v <;>
          simp [embedRightQubit, weldedHX_weld, path2Oriented_src, path2Oriented_dst,
            path3Oriented]
      | bulkZ e i' j' m =>
        cases e; simp [embedRightQubit, weldedHX_bulkZ]
      | bulkX e i' j' k' =>
        cases e; simp [embedRightQubit, weldedHX_bulkX]
      | bulkY e i' j' k' =>
        cases e; simp [embedRightQubit, weldedHX_bulkY]
    · rw [dite_false_ex hex]
      have hnot : q ∉ rightSolidQubits N := fun h ↦ hex ((hR_range q).mpr h)
      simp only [rightSolidQubits, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases q with
      | weld v i' j' =>
        simp only [isRightSolidQubit, decide_eq_true_eq] at hnot
        have hv : v = 0 := by fin_cases v <;> simp at hnot ⊢
        subst hv; simp [weldedHX_weld, path3Oriented]
      | bulkZ e i' j' m | bulkX e i' j' k' | bulkY e i' j' k' =>
        simp only [isRightSolidQubit, decide_eq_true_eq] at hnot
        have he : e = 0 := by fin_cases e <;> simp at hnot ⊢
        subst he; simp [weldedHX_bulkZ, weldedHX_bulkX, weldedHX_bulkY]
  -- Equal `X`-stabilizers and equal `Z`-stabilizers yield equal `StabilizerCode`s.
  have hX_eq : xStabilizers C₃ = xStabilizers W := by
    rw [xStabilizers_weldedStabilizerCode]
    have hgen : ∀ (rowX rowZ : Type) [Fintype rowX] [Fintype rowZ] [DecidableEq rowX]
        (C : CSSCode rowX rowZ (WeldedQubit (Fin 3) (Fin 2) N)),
        xStabilizers C.toStabilizerCode =
          Subgroup.closure (Set.range fun s : rowX ↦ PauliOp.pauliX (C.hX s)) := by
      intro rowX rowZ _ _ _ C
      refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
      · intro P hP
        obtain ⟨hPs, hPx⟩ := mem_xStabilizers_iff.mp hP
        obtain ⟨hph, hxgen, _⟩ := C.mem_stabilizer_toStabilizerCode_iff.mp hPs
        obtain ⟨_, hz0⟩ := mem_xTypeSubgroup_iff.mp hPx
        obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxgen
        have hPeq : P = PauliOp.pauliX (c ᵥ* C.hX) := by
          ext q
          · rw [PauliOp.phase_pauliX]; exact hph
          · rw [PauliOp.xVec_pauliX, hc]
          · rw [PauliOp.zVec_pauliX, hz0]
        rw [hPeq]
        have hsum : ∀ s : Finset rowX,
            PauliOp.pauliX (∑ i ∈ s, c i • C.hX i) ∈
              Subgroup.closure (Set.range fun i : rowX ↦ PauliOp.pauliX (C.hX i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, ← PauliOp.pauliX_mul_pauliX]
            refine Subgroup.mul_mem _ ?_ ih
            rcases zmod2_cases_ex (c a) with h0 | h1
            · simp [h0]
            · rw [h1, one_smul]; exact Subgroup.subset_closure ⟨a, rfl⟩
        have hvm : c ᵥ* C.hX = ∑ i : rowX, c i • C.hX i := by
          ext q; simp [Matrix.vecMul, dotProduct]
        rw [hvm]; exact hsum Finset.univ
      · rintro _ ⟨s, rfl⟩
        refine mem_xStabilizers_iff.mpr ⟨C.mem_stabilizer_toStabilizerCode_iff.mpr
          ⟨PauliOp.phase_pauliX _, by rw [PauliOp.xVec_pauliX]; exact C.hX.row_mem_generatedBy s,
            by simp⟩, pauliX_mem_xTypeSubgroup _⟩
    rw [weldedXStabilizers_eq]
    dsimp only [C₁, C₂, W]
    rw [hgen _ _ (leftEmbeddedSolid N hN), hgen _ _ (rightEmbeddedSolid N hN),
      hgen _ _ (weldedSolidCSS path3Oriented N hN), ← Subgroup.closure_union]
    congr 1; ext P
    simp only [Set.mem_union, Set.mem_range, hX_weldedSolidCSS]
    constructor
    · rintro (⟨⟨⟨⟩, i, j, k⟩, rfl⟩ | ⟨⟨⟨⟩, i, j, k⟩, rfl⟩)
      · exact ⟨⟨0, i, j, k⟩, by rw [hXL_row]⟩
      · exact ⟨⟨1, i, j, k⟩, by rw [hXR_row]⟩
    · rintro ⟨⟨e, i, j, k⟩, rfl⟩
      fin_cases e
      · exact .inl ⟨⟨(), i, j, k⟩, by rw [hXL_row]; rfl⟩
      · exact .inr ⟨⟨(), i, j, k⟩, by rw [hXR_row]; rfl⟩
  have hZ_eq : zStabilizers C₃ = zStabilizers W := by
    rw [zStabilizers_weldedStabilizerCode]
    ext P
    rw [mem_weldedZStabilizers_iff, mem_zTypeOn_iff, hQ12_union]
    conv_rhs =>
      rw [mem_zStabilizers_iff]
      dsimp only [W]
      rw [(weldedSolidCSS path3Oriented N hN).mem_stabilizer_toStabilizerCode_iff]
    have hL_pull : ∀ (z : WeldedQubit (Fin 3) (Fin 2) N → ZMod 2),
        z ∈ (leftEmbeddedSolid N hN).hZ.generatedBy ↔
        (∀ q ∉ leftSolidQubits N, z q = 0) ∧
          (fun q₀ ↦ z (embedLeftQubit q₀)) ∈ (solidCode N hN).hZ.generatedBy := by
      intro z
      simp only [Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨fun q hq ↦ ?_, ⟨c, ?_⟩⟩
        · have hnex : ¬ ∃ q₀, embedLeftQubit q₀ = q := fun h ↦ hq ((hL_range q).mp h)
          simp [Matrix.vecMul, dotProduct, leftEmbeddedSolid, hnex]
        · ext q₀
          simp only [Matrix.vecMul, dotProduct, leftEmbeddedSolid, Matrix.of_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hex : ∃ q', embedLeftQubit q' = embedLeftQubit q₀ := ⟨q₀, rfl⟩
          have hch : hex.choose = q₀ := embedLeftQubit_inj hex.choose_spec
          simp [hex, hch]
      · rintro ⟨hsupp, ⟨c, hc⟩⟩
        refine ⟨c, ?_⟩
        ext q
        by_cases hq : q ∈ leftSolidQubits N
        · obtain ⟨q₀, rfl⟩ := (hL_range q).mpr hq
          have hq₀ := congrFun hc q₀
          simp only [Matrix.vecMul, dotProduct, leftEmbeddedSolid, Matrix.of_apply] at hq₀ ⊢
          rw [← hq₀]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hex : ∃ q', embedLeftQubit q' = embedLeftQubit q₀ := ⟨q₀, rfl⟩
          have hch : hex.choose = q₀ := embedLeftQubit_inj hex.choose_spec
          simp [hex, hch]
        · have hnex : ¬ ∃ q₀, embedLeftQubit q₀ = q := fun h ↦ hq ((hL_range q).mp h)
          rw [hsupp q hq]
          simp [Matrix.vecMul, dotProduct, leftEmbeddedSolid, hnex]
    have hR_pull : ∀ (z : WeldedQubit (Fin 3) (Fin 2) N → ZMod 2),
        z ∈ (rightEmbeddedSolid N hN).hZ.generatedBy ↔
        (∀ q ∉ rightSolidQubits N, z q = 0) ∧
          (fun q₀ ↦ z (embedRightQubit q₀)) ∈ (solidCode N hN).hZ.generatedBy := by
      intro z
      simp only [Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨fun q hq ↦ ?_, ⟨c, ?_⟩⟩
        · have hnex : ¬ ∃ q₀, embedRightQubit q₀ = q := fun h ↦ hq ((hR_range q).mp h)
          simp [Matrix.vecMul, dotProduct, rightEmbeddedSolid, hnex]
        · ext q₀
          simp only [Matrix.vecMul, dotProduct, rightEmbeddedSolid, Matrix.of_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hex : ∃ q', embedRightQubit q' = embedRightQubit q₀ := ⟨q₀, rfl⟩
          have hch : hex.choose = q₀ := embedRightQubit_inj hex.choose_spec
          simp [hex, hch]
      · rintro ⟨hsupp, ⟨c, hc⟩⟩
        refine ⟨c, ?_⟩
        ext q
        by_cases hq : q ∈ rightSolidQubits N
        · obtain ⟨q₀, rfl⟩ := (hR_range q).mpr hq
          have hq₀ := congrFun hc q₀
          simp only [Matrix.vecMul, dotProduct, rightEmbeddedSolid, Matrix.of_apply] at hq₀ ⊢
          rw [← hq₀]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hex : ∃ q', embedRightQubit q' = embedRightQubit q₀ := ⟨q₀, rfl⟩
          have hch : hex.choose = q₀ := embedRightQubit_inj hex.choose_spec
          simp [hex, hch]
        · have hnex : ¬ ∃ q₀, embedRightQubit q₀ = q := fun h ↦ hq ((hR_range q).mp h)
          rw [hsupp q hq]
          simp [Matrix.vecMul, dotProduct, rightEmbeddedSolid, hnex]
    have hker_split : ∀ (z : WeldedQubit (Fin 3) (Fin 2) N → ZMod 2),
        weldedHX path3Oriented N hN *ᵥ z = 0 ↔
          weldedHX path2Oriented N hN *ᵥ (fun q₀ ↦ z (embedLeftQubit q₀)) = 0 ∧
          weldedHX path2Oriented N hN *ᵥ (fun q₀ ↦ z (embedRightQubit q₀)) = 0 := by
      intro z
      have hL_syn : ∀ (i j : Fin N) (k : Fin (N - 2)),
          (weldedHX path2Oriented N hN *ᵥ (fun q₀ ↦ z (embedLeftQubit q₀))) ⟨(), i, j, k⟩ =
            (weldedHX path3Oriented N hN *ᵥ z) ⟨0, i, j, k⟩ := by
        intro i j k
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← hXL_row i j k]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image embedLeftQubit) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h ↦ embedLeftQubit_inj h)]
          refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
          have hex : ∃ q', embedLeftQubit q' = embedLeftQubit q₀ := ⟨q₀, rfl⟩
          have hch : hex.choose = q₀ := embedLeftQubit_inj hex.choose_spec
          simp [leftEmbeddedSolid, solidCode, hX_weldedSolidCSS, hex, hch]
        · intro q _ hnot
          have hnex : ¬ ∃ q₀, embedLeftQubit q₀ = q := fun ⟨q₀, hq₀⟩ ↦
            hnot (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, hq₀⟩)
          simp [leftEmbeddedSolid, hnex]
      have hR_syn : ∀ (i j : Fin N) (k : Fin (N - 2)),
          (weldedHX path2Oriented N hN *ᵥ (fun q₀ ↦ z (embedRightQubit q₀))) ⟨(), i, j, k⟩ =
            (weldedHX path3Oriented N hN *ᵥ z) ⟨1, i, j, k⟩ := by
        intro i j k
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← hXR_row i j k]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image embedRightQubit) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h ↦ embedRightQubit_inj h)]
          refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
          have hex : ∃ q', embedRightQubit q' = embedRightQubit q₀ := ⟨q₀, rfl⟩
          have hch : hex.choose = q₀ := embedRightQubit_inj hex.choose_spec
          simp [rightEmbeddedSolid, solidCode, hX_weldedSolidCSS, hex, hch]
        · intro q _ hnot
          have hnex : ¬ ∃ q₀, embedRightQubit q₀ = q := fun ⟨q₀, hq₀⟩ ↦
            hnot (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, hq₀⟩)
          simp [rightEmbeddedSolid, hnex]
      constructor
      · intro h0; constructor
        · ext ⟨⟨⟩, i, j, k⟩; rw [hL_syn, h0]; rfl
        · ext ⟨⟨⟩, i, j, k⟩; rw [hR_syn, h0]; rfl
      · rintro ⟨hL0, hR0⟩; ext ⟨e, i, j, k⟩
        fin_cases e
        · change (weldedHX path3Oriented N hN *ᵥ z) ⟨0, i, j, k⟩ = 0
          rw [← hL_syn, hL0]; rfl
        · change (weldedHX path3Oriented N hN *ᵥ z) ⟨1, i, j, k⟩ = 0
          rw [← hR_syn, hR0]; rfl
    constructor
    · rintro ⟨⟨hPz, _⟩, h1, h2⟩
      obtain ⟨hph, hx0⟩ := mem_zTypeSubgroup_iff.mp hPz
      have h1z := (leftEmbeddedSolid N hN).mem_stabilizer_toStabilizerCode_iff.mp
        (mem_zStabilizers_iff.mp h1).1
      have h2z := (rightEmbeddedSolid N hN).mem_stabilizer_toStabilizerCode_iff.mp
        (mem_zStabilizers_iff.mp h2).1
      have hLgen := ((hL_pull _).mp h1z.2.2).2
      have hRgen := ((hR_pull _).mp h2z.2.2).2
      have hL_eq : (fun q₀ ↦ (restrictOp (leftSolidQubits N) P).zVec (embedLeftQubit q₀)) =
          fun q₀ ↦ P.zVec (embedLeftQubit q₀) := by
        ext q₀
        have hm : embedLeftQubit q₀ ∈ leftSolidQubits N := (hL_range _).mp ⟨q₀, rfl⟩
        simp [zVec_restrictOp, hm]
      have hR_eq : (fun q₀ ↦ (restrictOp (rightSolidQubits N) P).zVec (embedRightQubit q₀)) =
          fun q₀ ↦ P.zVec (embedRightQubit q₀) := by
        ext q₀
        have hm : embedRightQubit q₀ ∈ rightSolidQubits N := (hR_range _).mp ⟨q₀, rfl⟩
        simp [zVec_restrictOp, hm]
      rw [hL_eq] at hLgen; rw [hR_eq] at hRgen
      have hLker : weldedHX path2Oriented N hN *ᵥ (fun q₀ ↦ P.zVec (embedLeftQubit q₀)) = 0 := by
        rw [← hX_weldedSolidCSS, ← solidCode]
        exact Matrix.mem_checkedBy_iff.mp
          ((Matrix.generatedBy_le_checkedBy_iff.mpr (solidCode N hN).orth) hLgen)
      have hRker : weldedHX path2Oriented N hN *ᵥ (fun q₀ ↦ P.zVec (embedRightQubit q₀)) = 0 := by
        rw [← hX_weldedSolidCSS, ← solidCode]
        exact Matrix.mem_checkedBy_iff.mp
          ((Matrix.generatedBy_le_checkedBy_iff.mpr (solidCode N hN).orth) hRgen)
      have hker : weldedHX path3Oriented N hN *ᵥ P.zVec = 0 :=
        (hker_split P.zVec).mpr ⟨hLker, hRker⟩
      rw [solidCode, hZ_weldedSolidCSS] at hLgen hRgen
      have hLflux := (mem_generatedBy_weldedHZ_iff path2Oriented N hN hLker).mp hLgen
      have hRflux := (mem_generatedBy_weldedHZ_iff path2Oriented N hN hRker).mp hRgen
      have hflux : ∀ v : Fin 3, vertexFlux path3Oriented N v P.zVec = 0 := by
        intro v; fin_cases v
        · simpa [vertexFlux_eq, embedLeftQubit] using hLflux 0
        · simpa [vertexFlux_eq, embedLeftQubit] using hLflux 1
        · simpa [vertexFlux_eq, embedRightQubit] using hRflux 1
      have hZmem : P.zVec ∈ (weldedSolidCSS path3Oriented N hN).hZ.generatedBy := by
        rw [hZ_weldedSolidCSS]
        exact mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero path3Oriented N hN hker hflux
      refine ⟨⟨hph, by rw [hx0]; exact (weldedSolidCSS path3Oriented N hN).hX.generatedBy.zero_mem,
        hZmem⟩, hPz⟩
    · rintro ⟨⟨_, _, hgen⟩, hPz⟩
      have hker : weldedHX path3Oriented N hN *ᵥ P.zVec = 0 := by
        rw [← hX_weldedSolidCSS]
        exact Matrix.mem_checkedBy_iff.mp
          ((Matrix.generatedBy_le_checkedBy_iff.mpr (weldedSolidCSS path3Oriented N hN).orth) hgen)
      rw [hZ_weldedSolidCSS] at hgen
      have hflux := (mem_generatedBy_weldedHZ_iff path3Oriented N hN hker).mp hgen
      obtain ⟨hLker, hRker⟩ := (hker_split P.zVec).mp hker
      have hLgen : (fun q₀ ↦ P.zVec (embedLeftQubit q₀)) ∈ (solidCode N hN).hZ.generatedBy := by
        rw [solidCode, hZ_weldedSolidCSS]
        refine mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero path2Oriented N hN hLker fun v ↦ ?_
        fin_cases v
        · simpa [vertexFlux_eq, embedLeftQubit] using hflux 0
        · simpa [vertexFlux_eq, embedLeftQubit] using hflux 1
      have hRgen : (fun q₀ ↦ P.zVec (embedRightQubit q₀)) ∈ (solidCode N hN).hZ.generatedBy := by
        rw [solidCode, hZ_weldedSolidCSS]
        refine mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero path2Oriented N hN hRker fun v ↦ ?_
        fin_cases v
        · simpa [vertexFlux_eq, embedRightQubit] using hflux 1
        · simpa [vertexFlux_eq, embedRightQubit] using hflux 2
      refine ⟨⟨hPz, fun _ _ ↦ Finset.mem_univ _⟩, ?_, ?_⟩
      · refine mem_zStabilizers_iff.mpr
          ⟨(leftEmbeddedSolid N hN).mem_stabilizer_toStabilizerCode_iff.mpr
            ⟨phase_restrictOp _ _,
              by rw [(mem_zTypeSubgroup_iff.mp (restrictOp_mem_zTypeSubgroup hPz)).2]
                 exact Submodule.zero_mem _,
              (hL_pull _).mpr ⟨fun q hq ↦ by simp [zVec_restrictOp, hq], ?_⟩⟩,
            restrictOp_mem_zTypeSubgroup hPz⟩
        have heq : (fun q₀ ↦ (restrictOp (leftSolidQubits N) P).zVec (embedLeftQubit q₀)) =
            fun q₀ ↦ P.zVec (embedLeftQubit q₀) := by
          ext q₀; have hm : embedLeftQubit q₀ ∈ leftSolidQubits N := (hL_range _).mp ⟨q₀, rfl⟩
          simp [zVec_restrictOp, hm]
        rw [heq]; exact hLgen
      · refine mem_zStabilizers_iff.mpr
          ⟨(rightEmbeddedSolid N hN).mem_stabilizer_toStabilizerCode_iff.mpr
            ⟨phase_restrictOp _ _,
              by rw [(mem_zTypeSubgroup_iff.mp (restrictOp_mem_zTypeSubgroup hPz)).2]
                 exact Submodule.zero_mem _,
              (hR_pull _).mpr ⟨fun q hq ↦ by simp [zVec_restrictOp, hq], ?_⟩⟩,
            restrictOp_mem_zTypeSubgroup hPz⟩
        have heq : (fun q₀ ↦ (restrictOp (rightSolidQubits N) P).zVec (embedRightQubit q₀)) =
            fun q₀ ↦ P.zVec (embedRightQubit q₀) := by
          ext q₀; have hm : embedRightQubit q₀ ∈ rightSolidQubits N := (hR_range _).mp ⟨q₀, rfl⟩
          simp [zVec_restrictOp, hm]
        rw [heq]; exact hRgen
  -- Two CSS stabilizer codes with equal `xStabilizers` and equal `zStabilizers` are equal.
  have hstab_eq : C₃.stabilizer = W.stabilizer := by
    ext P
    dsimp only [C₃]
    rw [mem_weldedStabilizerCode_iff, ← xStabilizers_weldedStabilizerCode hQ₁ hQ₂,
      ← zStabilizers_weldedStabilizerCode hQ₁ hQ₂]
    change (P.phase = 0 ∧ PauliOp.pauliX P.xVec ∈ xStabilizers C₃ ∧
      PauliOp.pauliZ P.zVec ∈ zStabilizers C₃) ↔ P ∈ W.stabilizer
    rw [hX_eq, hZ_eq]
    dsimp only [W]
    rw [mem_xStabilizers_iff, mem_zStabilizers_iff,
      (weldedSolidCSS path3Oriented N hN).mem_stabilizer_toStabilizerCode_iff,
      (weldedSolidCSS path3Oriented N hN).mem_stabilizer_toStabilizerCode_iff,
      (weldedSolidCSS path3Oriented N hN).mem_stabilizer_toStabilizerCode_iff]
    simp [pauliX_mem_xTypeSubgroup, pauliZ_mem_zTypeSubgroup]
  change C₃ = W
  revert hstab_eq
  generalize C₃ = A; generalize W = B
  intro h; cases A; cases B; congr 1

end WeldingBridge

end Papers.arxiv_1406_4227
