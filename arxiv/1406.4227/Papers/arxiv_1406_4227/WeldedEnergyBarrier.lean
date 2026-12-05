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

public import Papers.arxiv_1406_4227.WeldedSolidCode

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Energy Barriers of the Welded Solid Code $\mathcal{W}(G, N)$

This module establishes the exact $Z$-logical, $X$-logical, and total Pauli energy barriers of
the unified graph-welded solid code $\mathcal{W}(G, N)$ for every connected finite oriented
simple graph $G$ and side length $N \ge 3$ (`main.tex:105-149`).

## Main results

* `Papers.«arxiv-1406.4227».zEnergyBarrier_weldedSolid_eq`:
  $\Delta^Z(\mathcal{W}(G, N)) = \Delta_{\mathrm{Ising}}(G)$.
* `Papers.«arxiv-1406.4227».xEnergyBarrier_weldedSolid_eq`:
  $\Delta^X(\mathcal{W}(G, N)) = \Delta_{\mathrm{Ising}}(P_N \square P_N)$.
* `Papers.«arxiv-1406.4227».energyBarrier_weldedSolid_eq`:
  $\Delta(\mathcal{W}(G, N)) = \min(\Delta_{\mathrm{Ising}}(G),
  \Delta_{\mathrm{Ising}}(P_N \square P_N))$.
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped Matrix

namespace Papers.arxiv_1406_4227


private lemma zmod2_add_self_eb (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_cases_eb (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_ne_iff_add_one (a b : ZMod 2) : a ≠ b ↔ a + b = 1 := by revert a b; decide

private lemma ite_true_eb {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_false_eb {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma dite_true_eq {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := by simp [h]

private lemma dite_false_eq {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if hp : P then a hp else b hp) = b h := by simp [h]

private lemma isChain_map_eb {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => .nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨hf a b hab, isChain_map_eb hf hbt⟩

private lemma zmod2_telescope_eb : ∀ {m : ℕ} (f : Fin (m + 1) → ZMod 2),
    (∑ k : Fin m, (f k.castSucc + f k.succ)) = f 0 + f (Fin.last m)
  | 0, f => by simp [zmod2_add_self_eb]
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcs]
    rw [zmod2_telescope_eb (fun i : Fin (m + 1) ↦ f i.castSucc)]
    change f 0 + f (Fin.last m).castSucc + (f (Fin.last m).castSucc + f (Fin.last (m + 1))) =
      f 0 + f (Fin.last (m + 1))
    have hcancel : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
    exact hcancel _ _ _

/-! ### 1. Exact $Z$-Logical Energy Barrier: $\Delta^Z = \Delta_{\mathrm{Ising}}(G)$ -/

section ZEnergyBarrier

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Lower bound $\Delta_{\mathrm{Ising}}(G) \le \Delta^Z(\mathcal{W}(G, N))$ via vertex-flux
projection $\sigma_t(v) = \Phi_v(z_t)$ (`main.tex:114, 136`). -/
theorem zEnergyBarrier_weldedSolid_ge (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    isingEnergyBarrier G.toSimpleGraph ≤ zEnergyBarrier (weldedSolidCSS G N hN) := by
  let C := weldedSolidCSS G N hN
  let i₀ : Fin N := ⟨0, by omega⟩
  have hZne : {e : ℕ | ∃ path, IsZLogicalPath C path ∧
      binaryPeakEnergy (xDefectCount C) path = e}.Nonempty := by
    have hk : 0 < C.toStabilizerCode.numLogicalQubits := by
      rw [numLogicalQubits_weldedSolidCSS]; omega
    obtain ⟨z, hker, hnot⟩ := C.exists_mem_ker_HX_notMem_generatedBy_HZ hk
    obtain ⟨path, hp, hlast⟩ := exists_isBinaryPath_to z
    exact ⟨binaryPeakEnergy (xDefectCount C) path, path,
      isZLogicalPath_iff.mpr ⟨hp, z, hlast, hker, hnot⟩, rfl⟩
  rw [zEnergyBarrier_eq]
  obtain ⟨path, hp, hpk⟩ := Nat.sInf_mem hZne
  rw [← hpk]
  obtain ⟨hbin, z_end, hlast, hker_end, hnot_end⟩ := isZLogicalPath_iff.mp hp
  obtain ⟨hne, hhead, hchain⟩ := isBinaryPath_iff.mp hbin
  let proj : (WeldedQubit V E N → ZMod 2) → (V → ZMod 2) := fun z v ↦ vertexFlux G N v z
  have hstep : ∀ z₁ z₂, IsSingleBitStep z₁ z₂ → IsSingleBitStep (proj z₁) (proj z₂) := by
    intro z₁ z₂ hstep12
    rw [isSingleBitStep_iff] at hstep12 ⊢
    by_cases h0 : hammingDist z₁ z₂ = 0
    · have heq : z₁ = z₂ := hammingDist_eq_zero.mp h0
      subst heq; simp [hammingDist_self]
    · have hpos : 0 < (Finset.univ.filter fun q : WeldedQubit V E N ↦ z₁ q ≠ z₂ q).card := by
        rw [← hammingDist]; omega
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hpos
      have hall : ∀ q : WeldedQubit V E N, z₁ q ≠ z₂ q → q = q₀ := by
        intro q hq
        by_contra hne'
        have hpair : ({q, q₀} : Finset _) ⊆ Finset.univ.filter fun x ↦ z₁ x ≠ z₂ x := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
          · exact hq₀
        have h2 : 2 ≤ hammingDist z₁ z₂ :=
          calc 2 = ({q, q₀} : Finset _).card := (Finset.card_pair hne').symm
            _ ≤ hammingDist z₁ z₂ := Finset.card_le_card hpair
        omega
      cases q₀ with
      | weld v₀ i₁ j₁ =>
        have hsub : (Finset.univ.filter fun v : V ↦ proj z₁ v ≠ proj z₂ v) ⊆ {v₀} := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
          by_contra hvne
          apply hv
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_contra hqne
          have heq := hall (.weld v i j) hqne
          cases heq; exact hvne rfl
        exact (Finset.card_le_card hsub).trans (by simp)
      | bulkZ _ _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ =>
        have heq : proj z₁ = proj z₂ := by
          ext v
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_contra hqne
          cases hall (.weld v i j) hqne
        rw [heq, hammingDist_self]; exact Nat.zero_le 1
  have hflux_end : proj z_end = fun _ ↦ 1 := by
    have hker' : weldedHX G N hN *ᵥ z_end = 0 := by
      simpa only [C, hX_weldedSolidCSS] using hker_end
    have hnot' : z_end ∉ (weldedHZ G N hN).generatedBy := by
      simpa only [C, hZ_weldedSolidCSS] using hnot_end
    ext v
    rcases zmod2_cases_eb (vertexFlux G N v z_end) with h0 | h1
    · exfalso; apply hnot'
      refine mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero G N hN hker' fun u ↦ ?_
      rw [vertexFlux_const_of_ker_hX G N hN hker' u v, h0]
    · exact h1
  have hising : IsIsingPath (path.map proj) := by
    refine isIsingPath_iff.mpr ⟨isBinaryPath_iff.mpr ⟨by simpa using hne, ?_,
      isChain_map_eb hstep hchain⟩, ?_⟩
    · rw [List.head?_map, hhead]
      simp only [Option.map_some, Option.some.injEq]
      ext v; exact vertexFlux_zero G N v
    · rw [List.getLast?_map, hlast, Option.map_some, hflux_end]
  have henergy_le : ∀ z : WeldedQubit V E N → ZMod 2,
      isingEnergy G.toSimpleGraph (proj z) ≤ xDefectCount C z := by
    intro z
    rw [G.isingEnergy_toSimpleGraph_eq_card_edges, xDefectCount_eq]
    simp only [C, hX_weldedSolidCSS]
    have hex : ∀ e ∈ Finset.univ.filter (fun e : E ↦ proj z (G.src e) ≠ proj z (G.dst e)),
        ∃ s : WeldedXCheck E N, s.edge = e ∧ (weldedHX G N hN *ᵥ z) s ≠ 0 := by
      intro e he
      have hne' := (Finset.mem_filter.mp he).2
      have hsum := sum_weldedHX_edge_eq_flux_add G N hN z e
      have hsum1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2),
          (weldedHX G N hN *ᵥ z) ⟨e, i, j, k⟩) ≠ 0 := by
        rw [hsum]
        have h1 := (zmod2_ne_iff_add_one _ _).mp hne'
        rw [h1]; decide
      by_contra hall; push Not at hall
      apply hsum1
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ hall ⟨e, i, j, k⟩ rfl
    let F := Finset.univ.filter fun e : E ↦ proj z (G.src e) ≠ proj z (G.dst e)
    let pick : F → WeldedXCheck E N := fun a ↦ (hex a.1 a.2).choose
    have hcard : F.card ≤ (Finset.univ.filter fun s : WeldedXCheck E N ↦
        (weldedHX G N hN *ᵥ z) s ≠ 0).card := by
      have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset F))
        (t := Finset.univ.filter fun s : WeldedXCheck E N ↦ (weldedHX G N hN *ᵥ z) s ≠ 0) pick
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex a.1 a.2).choose_spec.2⟩)
        (fun a _ b _ h ↦ by
          apply Subtype.ext
          have ha : (pick a).edge = a.1 := (hex a.1 a.2).choose_spec.1
          have hb : (pick b).edge = b.1 := (hex b.1 b.2).choose_spec.1
          rw [← ha, ← hb, h])
      simpa using h
    exact hcard
  refine isingEnergyBarrier_le_of_path G.toSimpleGraph hising fun τ hτ ↦ ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hτ
  exact (henergy_le z).trans (energy_le_binaryPeakEnergy (xDefectCount C) hz)

/-- Column-cut $Z$-state `columnState G N hN σ cut`: supported along column `(0, 0)` with
`.weld v 0 0 = σ v` and `.bulkZ e 0 0 k = if k < cut e then σ (src e) else σ (dst e)`. -/
private def columnState (G : OrientedGraph V E) (N : ℕ) (_hN : 3 ≤ N)
    (σ : V → ZMod 2) (cut : E → ℕ) : WeldedQubit V E N → ZMod 2
  | .weld v i j => if i.val = 0 ∧ j.val = 0 then σ v else 0
  | .bulkZ e i j k =>
    if i.val = 0 ∧ j.val = 0 then (if k.val < cut e then σ (G.src e) else σ (G.dst e)) else 0
  | .bulkX _ _ _ _ => 0
  | .bulkY _ _ _ _ => 0

private lemma xDefectCount_columnState (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (σ : V → ZMod 2) (cut : E → ℕ) (hcut : ∀ e, cut e ≤ N - 3) :
    xDefectCount (weldedSolidCSS G N hN) (columnState G N hN σ cut) =
      isingEnergy G.toSimpleGraph σ := by
  rw [xDefectCount_eq, hX_weldedSolidCSS, G.isingEnergy_toSimpleGraph_eq_card_edges]
  have hsyn : ∀ s : WeldedXCheck E N,
      (weldedHX G N hN *ᵥ columnState G N hN σ cut) s =
        if s.i.val = 0 ∧ s.j.val = 0 ∧ s.k.val = cut s.edge then
          σ (G.src s.edge) + σ (G.dst s.edge)
        else 0 := by
    intro ⟨e, i, j, k⟩
    rw [weldedHX_mulVec_apply]
    have hXY :
        (if h : 0 < i.val then columnState G N hN σ cut (.bulkX e ⟨i.val - 1, by omega⟩ j k)
          else 0) = 0 ∧
        (if h : i.val + 1 < N then columnState G N hN σ cut (.bulkX e ⟨i.val, by omega⟩ j k)
          else 0) = 0 ∧
        (if h : 0 < j.val then columnState G N hN σ cut (.bulkY e i ⟨j.val - 1, by omega⟩ k)
          else 0) = 0 ∧
        (if h : j.val + 1 < N then columnState G N hN σ cut (.bulkY e i ⟨j.val, by omega⟩ k)
          else 0) = 0 := by
      refine ⟨by split_ifs <;> rfl, by split_ifs <;> rfl,
        by split_ifs <;> rfl, by split_ifs <;> rfl⟩
    rw [hXY.1, hXY.2.1, hXY.2.2.1, hXY.2.2.2, add_zero, add_zero, add_zero, add_zero]
    have hzval : ∀ t : Fin (N - 1),
        columnState G N hN σ cut (zEdgeQubit G N hN e i j t) =
          if i.val = 0 ∧ j.val = 0 then
            (if t.val ≤ cut e then σ (G.src e) else σ (G.dst e))
          else 0 := by
      intro t
      have hc := hcut e
      by_cases h0 : t.val = 0
      · rw [zEdgeQubit_of_val_eq_zero G N hN e i j h0]
        simp [columnState, h0]
      · by_cases htop : t.val = N - 2
        · rw [zEdgeQubit_of_val_eq_last G N hN e i j htop]
          have hnot : ¬ t.val ≤ cut e := by omega
          simp [columnState, hnot]
        · rw [zEdgeQubit_of_interior G N hN e i j h0 htop]
          have hiff : t.val - 1 < cut e ↔ t.val ≤ cut e := by omega
          simp [columnState, hiff]
    rw [hzval ⟨k.val, by omega⟩, hzval ⟨k.val + 1, by omega⟩]
    dsimp only
    by_cases hij : i.val = 0 ∧ j.val = 0
    · by_cases hk : k.val = cut e
      · simp [hij, hk, show ¬ cut e + 1 ≤ cut e by omega]
      · by_cases hlt : k.val < cut e
        · simp [hij, hk, show k.val ≤ cut e by omega, show k.val + 1 ≤ cut e by omega,
            zmod2_add_self_eb]
        · simp [hij, hk, show ¬ k.val ≤ cut e by omega, show ¬ k.val + 1 ≤ cut e by omega,
            zmod2_add_self_eb]
    · rw [ite_false_eb hij, ite_false_eb hij, ite_false_eb (fun h ↦ hij ⟨h.1, h.2.1⟩), add_zero]
  let i₀ : Fin N := ⟨0, by omega⟩
  refine Finset.card_bij (fun s _ ↦ s.edge) ?_ ?_ ?_
  · intro s hs
    have hne := (Finset.mem_filter.mp hs).2
    rw [hsyn] at hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hcond : s.i.val = 0 ∧ s.j.val = 0 ∧ s.k.val = cut s.edge
    · rw [ite_true_eb hcond] at hne
      exact (zmod2_ne_iff_add_one _ _).mpr ((zmod2_cases_eb _).resolve_left hne)
    · rw [ite_false_eb hcond] at hne; exact (hne rfl).elim
  · intro s₁ h₁ s₂ h₂ hedge
    have hn₁ := (Finset.mem_filter.mp h₁).2; rw [hsyn] at hn₁
    have hn₂ := (Finset.mem_filter.mp h₂).2; rw [hsyn] at hn₂
    have hc₁ : s₁.i.val = 0 ∧ s₁.j.val = 0 ∧ s₁.k.val = cut s₁.edge := by
      by_contra hc; rw [ite_false_eb hc] at hn₁; exact hn₁ rfl
    have hc₂ : s₂.i.val = 0 ∧ s₂.j.val = 0 ∧ s₂.k.val = cut s₂.edge := by
      by_contra hc; rw [ite_false_eb hc] at hn₂; exact hn₂ rfl
    ext
    · exact hedge
    · exact hc₁.1.trans hc₂.1.symm
    · exact hc₁.2.1.trans hc₂.2.1.symm
    · rw [hc₁.2.2, hc₂.2.2, hedge]
  · intro e he
    have hne := (Finset.mem_filter.mp he).2
    have hc := hcut e
    refine ⟨⟨e, i₀, i₀, ⟨cut e, by omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [hsyn]
    have h1 := (zmod2_ne_iff_add_one _ _).mp hne
    simp [i₀, h1]

private lemma isSingleBitStep_columnState_update_cut (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (σ : V → ZMod 2) (cut : E → ℕ) (e₀ : E) (a : ℕ) :
    IsSingleBitStep (columnState G N hN σ (Function.update cut e₀ a))
      (columnState G N hN σ (Function.update cut e₀ (a + 1))) := by
  rw [isSingleBitStep_iff, hammingDist]
  by_cases ha : a < N - 3
  · let q₀ : WeldedQubit V E N := .bulkZ e₀ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨a, ha⟩
    have hsub : (Finset.univ.filter fun q : WeldedQubit V E N ↦
        columnState G N hN σ (Function.update cut e₀ a) q ≠
        columnState G N hN σ (Function.update cut e₀ (a + 1)) q) ⊆ {q₀} := by
      intro q hq
      have hne := (Finset.mem_filter.mp hq).2
      rw [Finset.mem_singleton]
      cases q with
      | weld v i j => exact (hne rfl).elim
      | bulkX _ _ _ _ => exact (hne rfl).elim
      | bulkY _ _ _ _ => exact (hne rfl).elim
      | bulkZ e i j k =>
        simp only [columnState] at hne
        by_cases hij : i.val = 0 ∧ j.val = 0
        · rw [ite_true_eb hij, ite_true_eb hij] at hne
          by_cases he : e = e₀
          · subst he
            simp only [Function.update_self] at hne
            have hka : k.val = a := by
              by_contra hkne
              apply hne
              have hiff : (k.val < a) ↔ (k.val < a + 1) := by omega
              simp [hiff]
            have hi0 : i = ⟨0, by omega⟩ := Fin.ext hij.1
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext hij.2
            have hka' : k = ⟨a, ha⟩ := Fin.ext hka
            dsimp only [q₀]; rw [hi0, hj0, hka']
          · simp [Function.update_of_ne he] at hne
        · rw [ite_false_eb hij, ite_false_eb hij] at hne; exact (hne rfl).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · have heq : columnState G N hN σ (Function.update cut e₀ a) =
        columnState G N hN σ (Function.update cut e₀ (a + 1)) := by
      ext q
      cases q with
      | weld _ _ _ => rfl
      | bulkX _ _ _ _ => rfl
      | bulkY _ _ _ _ => rfl
      | bulkZ e i j k =>
        simp only [columnState]
        by_cases he : e = e₀
        · subst he; simp only [Function.update_self]
          have h1 : k.val < a := by omega
          have h2 : k.val < a + 1 := by omega
          simp [h1, h2]
        · simp [Function.update_of_ne he]
    rw [heq]; simp

private lemma isSingleBitStep_columnState_flip_vertex (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {σ₁ σ₂ : V → ZMod 2} {v₀ : V} (hdiff : ∀ v, v ≠ v₀ → σ₁ v = σ₂ v)
    (cut : E → ℕ) (hsrc : ∀ e, G.src e = v₀ → cut e = 0)
    (hdst : ∀ e, G.dst e = v₀ → cut e = N - 3) :
    IsSingleBitStep (columnState G N hN σ₁ cut) (columnState G N hN σ₂ cut) := by
  rw [isSingleBitStep_iff, hammingDist]
  let q₀ : WeldedQubit V E N := .weld v₀ ⟨0, by omega⟩ ⟨0, by omega⟩
  have hsub : (Finset.univ.filter fun q : WeldedQubit V E N ↦
      columnState G N hN σ₁ cut q ≠ columnState G N hN σ₂ cut q) ⊆ {q₀} := by
    intro q hq
    have hne := (Finset.mem_filter.mp hq).2
    rw [Finset.mem_singleton]
    cases q with
    | weld v i j =>
      simp only [columnState] at hne
      by_cases hij : i.val = 0 ∧ j.val = 0
      · rw [ite_true_eb hij, ite_true_eb hij] at hne
        have hv : v = v₀ := by by_contra hvne; exact hne (hdiff v hvne)
        subst hv
        exact congrArg₂ (WeldedQubit.weld v) (Fin.ext hij.1) (Fin.ext hij.2)
      · rw [ite_false_eb hij, ite_false_eb hij] at hne; exact (hne rfl).elim
    | bulkZ e i j k =>
      exfalso; apply hne
      simp only [columnState]
      by_cases hij : i.val = 0 ∧ j.val = 0
      · rw [ite_true_eb hij, ite_true_eb hij]
        by_cases hs : G.src e = v₀
        · have h0 := hsrc e hs
          have hdst_ne : G.dst e ≠ v₀ := by rw [← hs]; exact (G.ne_endpoints e).symm
          simp [h0, hdiff (G.dst e) hdst_ne]
        · by_cases hd : G.dst e = v₀
          · have htop := hdst e hd
            have hlt : k.val < cut e := by omega
            simp [hlt, hdiff (G.src e) hs]
          · simp [hdiff (G.src e) hs, hdiff (G.dst e) hd]
      · rw [ite_false_eb hij, ite_false_eb hij]
    | bulkX _ _ _ _ => exact (hne rfl).elim
    | bulkY _ _ _ _ => exact (hne rfl).elim
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Helper: concatenate two single-bit-step paths sharing an endpoint. -/
private lemma chain_append_overlap {α : Type*} {R : α → α → Prop} {a b c : α}
    {l₁ l₂ : List α} (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hh₁ : l₁.head? = some a) (hl₁ : l₁.getLast? = some b)
    (hh₂ : l₂.head? = some b) (hl₂ : l₂.getLast? = some c) :
    ∃ l : List α, l.IsChain R ∧ l.head? = some a ∧ l.getLast? = some c ∧
      ∀ x ∈ l, x ∈ l₁ ∨ x ∈ l₂ := by
  cases l₂ with
  | nil => simp at hh₂
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hh₂; subst hh₂
    refine ⟨l₁ ++ ys, ?_, ?_, ?_, ?_⟩
    · refine List.IsChain.append h₁ (List.IsChain.tail h₂) fun u hu v hv ↦ ?_
      have hu' : u = y := by rw [hl₁] at hu; exact Option.some.inj hu.symm
      subst hu'
      cases ys with
      | nil => simp at hv
      | cons z zs =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv; subst hv
        exact (List.isChain_cons_cons.mp h₂).1
    · cases l₁ with
      | nil => simp at hh₁
      | cons x xs => simpa using hh₁
    · cases ys with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl₂; subst hl₂
        simpa using hl₁
      | cons z zs =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using hl₂
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- Helper: slide a single edge's cut `cut e₀` from `a` to `b` (`a, b ≤ N - 3`) while keeping
energy equal to `isingEnergy G.toSimpleGraph σ`. -/
private lemma exists_slide_edge_cut (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (σ : V → ZMod 2) (cut : E → ℕ) (hcut : ∀ e, cut e ≤ N - 3)
    (e₀ : E) (a b : ℕ) (ha : a ≤ N - 3) (hb : b ≤ N - 3) :
    ∃ l : List (WeldedQubit V E N → ZMod 2),
      l.IsChain IsSingleBitStep ∧
      l.head? = some (columnState G N hN σ (Function.update cut e₀ a)) ∧
      l.getLast? = some (columnState G N hN σ (Function.update cut e₀ b)) ∧
      ∀ z ∈ l, xDefectCount (weldedSolidCSS G N hN) z = isingEnergy G.toSimpleGraph σ := by
  have hup : ∀ d (a₀ : ℕ), a₀ + d ≤ N - 3 →
      ∃ l : List (WeldedQubit V E N → ZMod 2),
        l.IsChain IsSingleBitStep ∧
        l.head? = some (columnState G N hN σ (Function.update cut e₀ a₀)) ∧
        l.getLast? = some (columnState G N hN σ (Function.update cut e₀ (a₀ + d))) ∧
        ∀ z ∈ l, xDefectCount (weldedSolidCSS G N hN) z = isingEnergy G.toSimpleGraph σ := by
    intro d
    induction d with
    | zero =>
      intro a₀ ha₀
      refine ⟨[columnState G N hN σ (Function.update cut e₀ a₀)],
        List.isChain_singleton _, rfl, rfl, fun z hz ↦ ?_⟩
      simp only [List.mem_singleton] at hz; subst hz
      exact xDefectCount_columnState G N hN σ _ fun e ↦ by
        by_cases he : e = e₀
        · subst he; simp only [Function.update_self]; simpa using ha₀
        · simp [Function.update_of_ne he, hcut e]
    | succ d ih =>
      intro a₀ ha₀
      obtain ⟨l₁, hc₁, hh₁, hl₁, he₁⟩ := ih a₀ (by omega)
      let z_prev := columnState G N hN σ (Function.update cut e₀ (a₀ + d))
      let z_next := columnState G N hN σ (Function.update cut e₀ (a₀ + d + 1))
      have hstep : IsSingleBitStep z_prev z_next :=
        isSingleBitStep_columnState_update_cut G N hN σ cut e₀ (a₀ + d)
      have he_next : xDefectCount (weldedSolidCSS G N hN) z_next =
          isingEnergy G.toSimpleGraph σ :=
        xDefectCount_columnState G N hN σ _ fun e ↦ by
          by_cases he : e = e₀
          · subst he; simp [show a₀ + d + 1 ≤ N - 3 by omega]
          · simp [Function.update_of_ne he, hcut e]
      obtain ⟨l, hc, hh, hl, hmem⟩ := chain_append_overlap hc₁
        (List.isChain_cons_cons.mpr ⟨hstep, List.isChain_singleton _⟩) hh₁ hl₁ rfl rfl
      refine ⟨l, hc, hh, hl, fun z hz ↦ ?_⟩
      rcases hmem z hz with h | h
      · exact he₁ z h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact xDefectCount_columnState G N hN σ _ fun e ↦ by
            by_cases he : e = e₀
            · subst he; simp [show a₀ + d ≤ N - 3 by omega]
            · simp [Function.update_of_ne he, hcut e]
        · exact he_next
  by_cases hab : a ≤ b
  · obtain ⟨l, hc, hh, hl, he⟩ := hup (b - a) a (by omega)
    rw [show a + (b - a) = b by omega] at hl
    exact ⟨l, hc, hh, hl, he⟩
  · obtain ⟨l, hc, hh, hl, he⟩ := hup (a - b) b (by omega)
    rw [show b + (a - b) = a by omega] at hl
    have hsym : ∀ u v : WeldedQubit V E N → ZMod 2, IsSingleBitStep u v → IsSingleBitStep v u := by
      intro u v h
      rw [isSingleBitStep_iff, hammingDist_comm] at h
      exact isSingleBitStep_iff.mpr h
    have hrev : l.reverse.IsChain IsSingleBitStep :=
      List.isChain_reverse.mpr (hc.imp fun a b h ↦ hsym a b h)
    refine ⟨l.reverse, hrev, ?_, ?_, fun z hz ↦ he z (List.mem_reverse.mp hz)⟩
    · rw [List.head?_reverse]; exact hl
    · rw [List.getLast?_reverse]; exact hh

/-- Helper: transition from `columnState σ₁ (fun _ ↦ N - 3)` to `columnState σ₂ (fun _ ↦ N - 3)`
for any single-spin-flip step `IsSingleBitStep σ₁ σ₂`, with peak energy at most
`max (isingEnergy σ₁) (isingEnergy σ₂)`. -/
private lemma exists_lift_ising_step (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {σ₁ σ₂ : V → ZMod 2} (hstep : IsSingleBitStep σ₁ σ₂) :
    ∃ l : List (WeldedQubit V E N → ZMod 2),
      l.IsChain IsSingleBitStep ∧
      l.head? = some (columnState G N hN σ₁ (fun _ ↦ N - 3)) ∧
      l.getLast? = some (columnState G N hN σ₂ (fun _ ↦ N - 3)) ∧
      ∀ z ∈ l, xDefectCount (weldedSolidCSS G N hN) z ≤
        max (isingEnergy G.toSimpleGraph σ₁) (isingEnergy G.toSimpleGraph σ₂) := by
  by_cases heq : σ₁ = σ₂
  · subst heq
    refine ⟨[columnState G N hN σ₁ (fun _ ↦ N - 3)], List.isChain_singleton _, rfl, rfl,
      fun z hz ↦ ?_⟩
    simp only [List.mem_singleton] at hz; subst hz
    rw [xDefectCount_columnState G N hN σ₁ _ (fun _ ↦ le_refl _)]
    exact le_max_left _ _
  · rw [isSingleBitStep_iff] at hstep
    have hpos : 0 < hammingDist σ₁ σ₂ :=
      Nat.pos_of_ne_zero (fun h0 ↦ heq (hammingDist_eq_zero.mp h0))
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    have hdiff : ∀ v, v ≠ v₀ → σ₁ v = σ₂ v := by
      intro v hvne
      by_contra hne'
      have hpair : ({v, v₀} : Finset V) ⊆ Finset.univ.filter fun x ↦ σ₁ x ≠ σ₂ x := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
        · exact hv₀
      have h2 : 2 ≤ hammingDist σ₁ σ₂ :=
        calc 2 = ({v, v₀} : Finset V).card := (Finset.card_pair hvne).symm
          _ ≤ hammingDist σ₁ σ₂ := Finset.card_le_card hpair
      omega
    -- Slide a list of outgoing edges `es` from `N - 3` down to `0` (and back up).
    have hbatch : ∀ (σ : V → ZMod 2) (a b : ℕ) (ha : a ≤ N - 3) (hb : b ≤ N - 3)
        (es : List E) (cut₀ : E → ℕ) (_hcut₀ : ∀ e, cut₀ e ≤ N - 3),
        (∀ e ∈ es, cut₀ e = a) →
        ∃ l : List (WeldedQubit V E N → ZMod 2),
          l.IsChain IsSingleBitStep ∧
          l.head? = some (columnState G N hN σ cut₀) ∧
          l.getLast? = some (columnState G N hN σ (fun e ↦ if e ∈ es then b else cut₀ e)) ∧
          ∀ z ∈ l, xDefectCount (weldedSolidCSS G N hN) z = isingEnergy G.toSimpleGraph σ := by
      intro σ a b ha hb es
      induction es with
      | nil =>
        intro cut₀ hcut₀ _
        refine ⟨[columnState G N hN σ cut₀], List.isChain_singleton _, rfl, ?_, fun z hz ↦ ?_⟩
        · simp
        · simp only [List.mem_singleton] at hz; subst hz
          exact xDefectCount_columnState G N hN σ cut₀ hcut₀
      | cons e es ih =>
        intro cut₀ hcut₀ hall
        let cut_mid : E → ℕ := Function.update cut₀ e b
        have hcut_mid : ∀ e', cut_mid e' ≤ N - 3 := fun e' ↦ by
          by_cases h : e' = e
          · subst h; simp [cut_mid, hb]
          · simp [cut_mid, Function.update_of_ne h, hcut₀ e']
        have hupd_eq : Function.update cut₀ e a = cut₀ := by
          ext e'; by_cases h : e' = e
          · rw [h, Function.update_self]; exact (hall e List.mem_cons_self).symm
          · simp [Function.update_of_ne h]
        obtain ⟨l₁, hc₁, hh₁, hl₁, he₁⟩ :=
          exists_slide_edge_cut G N hN σ cut₀ hcut₀ e a b ha hb
        rw [hupd_eq] at hh₁
        by_cases hmem_es : e ∈ es
        · have hskip : (fun e' ↦ if e' ∈ e :: es then b else cut₀ e') =
              (fun e' ↦ if e' ∈ es then b else cut₀ e') := by
            ext e'; by_cases h : e' = e <;> simp [h, hmem_es]
          obtain ⟨l, hc, hh, hl, he⟩ :=
            ih cut₀ hcut₀ (fun e' he' ↦ hall e' (List.mem_cons_of_mem _ he'))
          exact ⟨l, hc, hh, by rw [hskip]; exact hl, he⟩
        · have hall_mid : ∀ e' ∈ es, cut_mid e' = a := fun e' he' ↦ by
            have hne' : e' ≠ e := fun h ↦ hmem_es (h ▸ he')
            simp [cut_mid, Function.update_of_ne hne', hall e' (List.mem_cons_of_mem _ he')]
          obtain ⟨l₂, hc₂, hh₂, hl₂, he₂⟩ := ih cut_mid hcut_mid hall_mid
          have hfinal : (fun e' ↦ if e' ∈ es then b else cut_mid e') =
              (fun e' ↦ if e' ∈ e :: es then b else cut₀ e') := by
            ext e'; by_cases h1 : e' = e
            · subst h1; simp [cut_mid, hmem_es]
            · simp [cut_mid, h1]
          rw [hfinal] at hl₂
          obtain ⟨l, hc, hh, hl, hmem⟩ := chain_append_overlap hc₁ hc₂ hh₁ hl₁ hh₂ hl₂
          exact ⟨l, hc, hh, hl, fun z hz ↦ (hmem z hz).elim (he₁ z) (he₂ z)⟩
    let outEdges : List E := (Finset.univ.filter fun e : E ↦ G.src e = v₀).toList
    let cut_mid : E → ℕ := fun e ↦ if e ∈ outEdges then 0 else N - 3
    have hcut_mid_le : ∀ e, cut_mid e ≤ N - 3 := fun e ↦ by
      dsimp only [cut_mid]; split_ifs <;> omega
    -- Phase 1: slide outgoing edges of `v₀` from `N - 3` down to `0` under `σ₁`.
    obtain ⟨l₁, hc₁, hh₁, hl₁, he₁⟩ := hbatch σ₁ (N - 3) 0 (le_refl _) (Nat.zero_le _)
      outEdges (fun _ ↦ N - 3) (fun _ ↦ le_refl _) (fun _ _ ↦ rfl)
    -- Phase 2: single-qubit flip of `.weld v₀ 0 0`.
    have hflip : IsSingleBitStep (columnState G N hN σ₁ cut_mid) (columnState G N hN σ₂ cut_mid) :=
      isSingleBitStep_columnState_flip_vertex G N hN hdiff cut_mid
        (fun e hs ↦ by
          have hm : e ∈ outEdges :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          simp [cut_mid, hm])
        (fun e hd ↦ by
          have hns : G.src e ≠ v₀ := fun hs ↦ G.ne_endpoints e (hs.trans hd.symm)
          have hnm : e ∉ outEdges := fun hm ↦
            hns (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2
          simp [cut_mid, hnm])
    -- Phase 3: slide outgoing edges of `v₀` from `0` back up to `N - 3` under `σ₂`.
    obtain ⟨l₃, hc₃, hh₃, hl₃, he₃⟩ := hbatch σ₂ 0 (N - 3) (Nat.zero_le _) (le_refl _)
      outEdges cut_mid hcut_mid_le (fun e he ↦ by simp [cut_mid, he])
    have hback : (fun e : E ↦ if e ∈ outEdges then N - 3 else cut_mid e) = fun _ ↦ N - 3 := by
      ext e; dsimp only [cut_mid]; split_ifs <;> rfl
    rw [hback] at hl₃
    let l₂ : List (WeldedQubit V E N → ZMod 2) :=
      [columnState G N hN σ₁ cut_mid, columnState G N hN σ₂ cut_mid]
    have hc₂ : l₂.IsChain IsSingleBitStep :=
      List.isChain_cons_cons.mpr ⟨hflip, List.isChain_singleton _⟩
    obtain ⟨l₁₂, hc₁₂, hh₁₂, hl₁₂, hmem₁₂⟩ := chain_append_overlap hc₁ hc₂ hh₁ hl₁ rfl rfl
    obtain ⟨l, hc, hh, hl, hmem⟩ := chain_append_overlap hc₁₂ hc₃ hh₁₂ hl₁₂ hh₃ hl₃
    refine ⟨l, hc, hh, hl, fun z hz ↦ ?_⟩
    rcases hmem z hz with h12 | h3
    · rcases hmem₁₂ z h12 with h1 | h2
      · rw [he₁ z h1]; exact le_max_left _ _
      · simp only [l₂, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · rw [xDefectCount_columnState G N hN σ₁ cut_mid hcut_mid_le]; exact le_max_left _ _
        · rw [xDefectCount_columnState G N hN σ₂ cut_mid hcut_mid_le]; exact le_max_right _ _
    · rw [he₃ z h3]; exact le_max_right _ _

/-- Upper bound $\Delta^Z(\mathcal{W}(G, N)) \le \Delta_{\mathrm{Ising}}(G)$ via exact
single-defect column sliding (`main.tex:112, 120, 136`). -/
theorem zEnergyBarrier_weldedSolid_le (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    zEnergyBarrier (weldedSolidCSS G N hN) ≤ isingEnergyBarrier G.toSimpleGraph := by
  let C := weldedSolidCSS G N hN
  rw [isingEnergyBarrier_eq]
  obtain ⟨σ_path, hσp, hσpk⟩ := Nat.sInf_mem
    (s := {e : ℕ | ∃ path, IsIsingPath path ∧
      binaryPeakEnergy (isingEnergy G.toSimpleGraph) path = e})
    (let ⟨p, hp⟩ := exists_isIsingPath (V := V); ⟨_, p, hp, rfl⟩)
  rw [← hσpk]
  obtain ⟨hbin, hlast⟩ := isIsingPath_iff.mp hσp
  obtain ⟨_, hhead, hchain⟩ := isBinaryPath_iff.mp hbin
  let lift : (V → ZMod 2) → (WeldedQubit V E N → ZMod 2) :=
    fun σ ↦ columnState G N hN σ (fun _ ↦ N - 3)
  -- Lift an arbitrary `IsSingleBitStep` chain of Ising states.
  have hlift_chain : ∀ (l : List (V → ZMod 2)), l.IsChain IsSingleBitStep →
      ∀ a b, l.head? = some a → l.getLast? = some b →
      ∃ p : List (WeldedQubit V E N → ZMod 2),
        p.IsChain IsSingleBitStep ∧ p.head? = some (lift a) ∧ p.getLast? = some (lift b) ∧
        ∀ z ∈ p, z ∈ p → xDefectCount C z ≤ binaryPeakEnergy (isingEnergy G.toSimpleGraph) l := by
    intro l
    induction l with
    | nil => intro _ _ _ hh; simp at hh
    | cons x xs ih =>
      intro hc a b hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        refine ⟨[lift x], List.isChain_singleton _, rfl, rfl, fun z hz _ ↦ ?_⟩
        simp only [List.mem_singleton] at hz; subst hz
        rw [xDefectCount_columnState G N hN x _ (fun _ ↦ le_refl _)]
        exact energy_le_binaryPeakEnergy (isingEnergy G.toSimpleGraph) List.mem_cons_self
      | cons y ys =>
        obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hc
        have hl' : (y :: ys).getLast? = some b := by simpa using hl
        obtain ⟨p₁, hc₁, hh₁, hl₁, he₁⟩ := exists_lift_ising_step G N hN hxy
        obtain ⟨p₂, hc₂, hh₂, hl₂, he₂⟩ := ih htail y b rfl hl'
        obtain ⟨p, hcp, hhp, hlp, hmem⟩ := chain_append_overlap hc₁ hc₂ hh₁ hl₁ hh₂ hl₂
        refine ⟨p, hcp, hhp, hlp, fun z hz _ ↦ ?_⟩
        rcases hmem z hz with h1 | h2
        · refine (he₁ z h1).trans (max_le ?_ ?_)
          · exact energy_le_binaryPeakEnergy (isingEnergy G.toSimpleGraph) List.mem_cons_self
          · exact energy_le_binaryPeakEnergy (isingEnergy G.toSimpleGraph)
              (List.mem_cons_of_mem x List.mem_cons_self)
        · refine (he₂ z h2 h2).trans ?_
          rw [binaryPeakEnergy_le_iff]
          intro σ hσ
          exact energy_le_binaryPeakEnergy (isingEnergy G.toSimpleGraph) (List.mem_cons_of_mem x hσ)
  obtain ⟨p, hcp, hhp, hlp, hep⟩ := hlift_chain σ_path hchain 0 (fun _ ↦ 1) hhead hlast
  have hlift0 : lift 0 = 0 := by
    ext q; cases q <;> simp [lift, columnState]
  let i₀ : Fin N := ⟨0, by omega⟩
  have hlift1 : lift (fun _ ↦ 1) = logicalZ G N i₀ i₀ := by
    ext q; cases q with
    | weld v i j =>
      simp only [lift, columnState, logicalZ_weld, i₀]
      have hiff : (i.val = 0 ∧ j.val = 0) ↔ (i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩) := by
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      simp [hiff]
    | bulkZ e i j k =>
      simp only [lift, columnState, logicalZ_bulkZ, i₀]
      have hiff : (i.val = 0 ∧ j.val = 0) ↔ (i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩) := by
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      simp [hiff, k.isLt]
    | bulkX _ _ _ _ => rfl
    | bulkY _ _ _ _ => rfl
  rw [hlift0] at hhp
  rw [hlift1] at hlp
  have hne : p ≠ [] := by intro h; rw [h] at hhp; simp at hhp
  have hnot : logicalZ G N i₀ i₀ ∉ C.hZ.generatedBy := by
    intro hmem
    have hmem' : logicalZ G N i₀ i₀ ∈ (weldedHZ G N hN).generatedBy := by
      simpa only [C, hZ_weldedSolidCSS] using hmem
    have h0 := (mem_generatedBy_weldedHZ_iff G N hN (logicalZ_mem_ker_hX G N hN i₀ i₀)).mp
      hmem' G.nonempty_V.some
    rw [vertexFlux_logicalZ] at h0; exact absurd h0 (by decide)
  have hpZ : IsZLogicalPath C p :=
    isZLogicalPath_iff.mpr ⟨isBinaryPath_iff.mpr ⟨hne, hhp, hcp⟩, logicalZ G N i₀ i₀, hlp,
      by simpa only [C, hX_weldedSolidCSS] using logicalZ_mem_ker_hX G N hN i₀ i₀, hnot⟩
  rw [zEnergyBarrier_eq]
  calc sInf {e : ℕ | ∃ path, IsZLogicalPath C path ∧ binaryPeakEnergy (xDefectCount C) path = e}
      ≤ binaryPeakEnergy (xDefectCount C) p := Nat.sInf_le ⟨p, hpZ, rfl⟩
    _ ≤ binaryPeakEnergy (isingEnergy G.toSimpleGraph) σ_path :=
        (binaryPeakEnergy_le_iff _).mpr fun z hz ↦ hep z hz hz

/-- **Exact $Z$-Logical Energy Barrier Theorem (`main.tex:112, 120, 136`)**:
$\Delta^Z(\mathcal{W}(G, N)) = \Delta_{\mathrm{Ising}}(G)$ for every connected finite oriented
simple graph $G$ and side length $N \ge 3$. -/
theorem zEnergyBarrier_weldedSolid_eq (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    zEnergyBarrier (weldedSolidCSS G N hN) = isingEnergyBarrier G.toSimpleGraph :=
  le_antisymm (zEnergyBarrier_weldedSolid_le G N hN) (zEnergyBarrier_weldedSolid_ge G N hN)

end ZEnergyBarrier

/-! ### 2. Exact $X$-Logical Energy Barrier: $\Delta^X = \Delta_{\mathrm{Ising}}(P_N^2)$ -/

section XEnergyBarrier

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Vertical $x$-wall syndrome identity: summing `.weldX v i j` over all $v \in V$ and
`.intXZ e i j k` over all $e \in E, k \in \mathrm{Fin}(N - 3)$ equals
$(x \cdot \bar{Z}(i, j)) + (x \cdot \bar{Z}(i + 1, j))$. -/
private lemma sum_xWall_syndromes (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2) (i : Fin (N - 1)) (j : Fin N) :
    (∑ v : V, (weldedHZ G N hN *ᵥ x) (.weldX v i j)) +
    (∑ e : E, ∑ k : Fin (N - 3), (weldedHZ G N hN *ᵥ x) (.intXZ e i j k)) =
      x ⬝ᵥ logicalZ G N ⟨i.val, by omega⟩ j + x ⬝ᵥ logicalZ G N ⟨i.val + 1, by omega⟩ j := by
  simp_rw [weldedHZ_mulVec_weldX, weldedHZ_mulVec_intXZ]
  have hdot : ∀ i' : Fin N, x ⬝ᵥ logicalZ G N i' j =
      (∑ v : V, x (.weld v i' j)) + (∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e i' j k)) := by
    intro i'
    rw [dotProduct, sum_weldedQubit]
    have hW : (∑ v : V, ∑ a : Fin N, ∑ b : Fin N,
        x (.weld v a b) * logicalZ G N i' j (.weld v a b)) = ∑ v : V, x (.weld v i' j) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j]
        · simp [logicalZ_weld]
        · intro b _ hb; simp [logicalZ_weld, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun _ _ ↦ by simp [logicalZ_weld, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hBZ : (∑ e : E, ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin (N - 3),
        x (.bulkZ e a b k) * logicalZ G N i' j (.bulkZ e a b k)) =
        ∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e i' j k) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j]
        · simp [logicalZ_bulkZ]
        · intro b _ hb; refine Finset.sum_eq_zero fun _ _ ↦ by simp [logicalZ_bulkZ, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [logicalZ_bulkZ, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hW, hBZ]; simp [logicalZ_bulkX, logicalZ_bulkY]
  have hsrc_sum : (∑ v : V, ∑ e : E, if G.src e = v then x (.bulkX e i j ⟨0, by omega⟩) else 0) =
      ∑ e : E, x (.bulkX e i j ⟨0, by omega⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (G.src e)]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdst_sum :
      (∑ v : V, ∑ e : E, if G.dst e = v then x (.bulkX e i j ⟨N - 3, by omega⟩) else 0) =
      ∑ e : E, x (.bulkX e i j ⟨N - 3, by omega⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (G.dst e)]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htele : ∀ e : E,
      (∑ k : Fin (N - 3), (x (.bulkX e i j ⟨k.val, by omega⟩) +
        x (.bulkX e i j ⟨k.val + 1, by omega⟩))) =
      x (.bulkX e i j ⟨0, by omega⟩) + x (.bulkX e i j ⟨N - 3, by omega⟩) := by
    intro e
    let f : Fin (N - 3 + 1) → ZMod 2 := fun t ↦ x (.bulkX e i j ⟨t.val, by omega⟩)
    have ht := zmod2_telescope_eb f
    have hlhs : (∑ k : Fin (N - 3),
        (x (.bulkX e i j ⟨k.val, by omega⟩) + x (.bulkX e i j ⟨k.val + 1, by omega⟩))) =
        ∑ k : Fin (N - 3), (f k.castSucc + f k.succ) := rfl
    rw [hlhs, ht]
    rfl
  have hW_exp : (∑ v : V,
      (x (.weld v ⟨i.val, by omega⟩ j) + x (.weld v ⟨i.val + 1, by omega⟩ j) +
        (∑ e : E, if G.src e = v then x (.bulkX e i j ⟨0, by omega⟩) else 0) +
        (∑ e : E, if G.dst e = v then x (.bulkX e i j ⟨N - 3, by omega⟩) else 0))) =
      (∑ v : V, x (.weld v ⟨i.val, by omega⟩ j)) +
      (∑ v : V, x (.weld v ⟨i.val + 1, by omega⟩ j)) +
      (∑ e : E, x (.bulkX e i j ⟨0, by omega⟩)) +
      (∑ e : E, x (.bulkX e i j ⟨N - 3, by omega⟩)) := by
    simp only [Finset.sum_add_distrib, hsrc_sum, hdst_sum]
  have hI_exp : (∑ e : E, ∑ k : Fin (N - 3),
      (x (.bulkZ e ⟨i.val, by omega⟩ j k) + x (.bulkZ e ⟨i.val + 1, by omega⟩ j k) +
        x (.bulkX e i j ⟨k.val, by omega⟩) + x (.bulkX e i j ⟨k.val + 1, by omega⟩))) =
      (∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e ⟨i.val, by omega⟩ j k)) +
      (∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e ⟨i.val + 1, by omega⟩ j k)) +
      (∑ e : E, x (.bulkX e i j ⟨0, by omega⟩)) +
      (∑ e : E, x (.bulkX e i j ⟨N - 3, by omega⟩)) := by
    have hre : ∀ e (k : Fin (N - 3)),
        x (.bulkZ e ⟨i.val, by omega⟩ j k) + x (.bulkZ e ⟨i.val + 1, by omega⟩ j k) +
          x (.bulkX e i j ⟨k.val, by omega⟩) + x (.bulkX e i j ⟨k.val + 1, by omega⟩) =
        (x (.bulkZ e ⟨i.val, by omega⟩ j k) + x (.bulkZ e ⟨i.val + 1, by omega⟩ j k)) +
        (x (.bulkX e i j ⟨k.val, by omega⟩) + x (.bulkX e i j ⟨k.val + 1, by omega⟩)) :=
      fun _ _ ↦ by ring
    simp_rw [hre]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [htele, Finset.sum_add_distrib]
    ring
  rw [hW_exp, hI_exp, hdot ⟨i.val, by omega⟩, hdot ⟨i.val + 1, by omega⟩]
  have hcancel : ∀ a b c d p q : ZMod 2,
      (a + b + p + q) + (c + d + p + q) = (a + c) + (b + d) := fun a b c d p q ↦ by
    have h1 : (a + b + p + q) + (c + d + p + q) = (a + c) + (b + d) + (p + p) + (q + q) := by ring
    rw [h1, zmod2_add_self_eb, zmod2_add_self_eb, add_zero, add_zero]
  exact hcancel _ _ _ _ _ _

/-- Vertical $y$-wall syndrome identity: mirror of `sum_xWall_syndromes`. -/
private lemma sum_yWall_syndromes (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2) (i : Fin N) (j : Fin (N - 1)) :
    (∑ v : V, (weldedHZ G N hN *ᵥ x) (.weldY v i j)) +
    (∑ e : E, ∑ k : Fin (N - 3), (weldedHZ G N hN *ᵥ x) (.intYZ e i j k)) =
      x ⬝ᵥ logicalZ G N i ⟨j.val, by omega⟩ + x ⬝ᵥ logicalZ G N i ⟨j.val + 1, by omega⟩ := by
  simp_rw [weldedHZ_mulVec_weldY, weldedHZ_mulVec_intYZ]
  have hdot : ∀ j' : Fin N, x ⬝ᵥ logicalZ G N i j' =
      (∑ v : V, x (.weld v i j')) + (∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e i j' k)) := by
    intro j'
    rw [dotProduct, sum_weldedQubit]
    have hW : (∑ v : V, ∑ a : Fin N, ∑ b : Fin N,
        x (.weld v a b) * logicalZ G N i j' (.weld v a b)) = ∑ v : V, x (.weld v i j') := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j']
        · simp [logicalZ_weld]
        · intro b _ hb; simp [logicalZ_weld, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun _ _ ↦ by simp [logicalZ_weld, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hBZ : (∑ e : E, ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin (N - 3),
        x (.bulkZ e a b k) * logicalZ G N i j' (.bulkZ e a b k)) =
        ∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e i j' k) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j']
        · simp [logicalZ_bulkZ]
        · intro b _ hb; refine Finset.sum_eq_zero fun _ _ ↦ by simp [logicalZ_bulkZ, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [logicalZ_bulkZ, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hW, hBZ]; simp [logicalZ_bulkX, logicalZ_bulkY]
  have hsrc_sum : (∑ v : V, ∑ e : E, if G.src e = v then x (.bulkY e i j ⟨0, by omega⟩) else 0) =
      ∑ e : E, x (.bulkY e i j ⟨0, by omega⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (G.src e)]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdst_sum :
      (∑ v : V, ∑ e : E, if G.dst e = v then x (.bulkY e i j ⟨N - 3, by omega⟩) else 0) =
      ∑ e : E, x (.bulkY e i j ⟨N - 3, by omega⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (G.dst e)]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htele : ∀ e : E,
      (∑ k : Fin (N - 3), (x (.bulkY e i j ⟨k.val, by omega⟩) +
        x (.bulkY e i j ⟨k.val + 1, by omega⟩))) =
      x (.bulkY e i j ⟨0, by omega⟩) + x (.bulkY e i j ⟨N - 3, by omega⟩) := by
    intro e
    let f : Fin (N - 3 + 1) → ZMod 2 := fun t ↦ x (.bulkY e i j ⟨t.val, by omega⟩)
    have ht := zmod2_telescope_eb f
    have hlhs : (∑ k : Fin (N - 3),
        (x (.bulkY e i j ⟨k.val, by omega⟩) + x (.bulkY e i j ⟨k.val + 1, by omega⟩))) =
        ∑ k : Fin (N - 3), (f k.castSucc + f k.succ) := rfl
    rw [hlhs, ht]
    rfl
  have hW_exp : (∑ v : V,
      (x (.weld v i ⟨j.val, by omega⟩) + x (.weld v i ⟨j.val + 1, by omega⟩) +
        (∑ e : E, if G.src e = v then x (.bulkY e i j ⟨0, by omega⟩) else 0) +
        (∑ e : E, if G.dst e = v then x (.bulkY e i j ⟨N - 3, by omega⟩) else 0))) =
      (∑ v : V, x (.weld v i ⟨j.val, by omega⟩)) +
      (∑ v : V, x (.weld v i ⟨j.val + 1, by omega⟩)) +
      (∑ e : E, x (.bulkY e i j ⟨0, by omega⟩)) +
      (∑ e : E, x (.bulkY e i j ⟨N - 3, by omega⟩)) := by
    simp only [Finset.sum_add_distrib, hsrc_sum, hdst_sum]
  have hI_exp : (∑ e : E, ∑ k : Fin (N - 3),
      (x (.bulkZ e i ⟨j.val, by omega⟩ k) + x (.bulkZ e i ⟨j.val + 1, by omega⟩ k) +
        x (.bulkY e i j ⟨k.val, by omega⟩) + x (.bulkY e i j ⟨k.val + 1, by omega⟩))) =
      (∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e i ⟨j.val, by omega⟩ k)) +
      (∑ e : E, ∑ k : Fin (N - 3), x (.bulkZ e i ⟨j.val + 1, by omega⟩ k)) +
      (∑ e : E, x (.bulkY e i j ⟨0, by omega⟩)) +
      (∑ e : E, x (.bulkY e i j ⟨N - 3, by omega⟩)) := by
    have hre : ∀ e (k : Fin (N - 3)),
        x (.bulkZ e i ⟨j.val, by omega⟩ k) + x (.bulkZ e i ⟨j.val + 1, by omega⟩ k) +
          x (.bulkY e i j ⟨k.val, by omega⟩) + x (.bulkY e i j ⟨k.val + 1, by omega⟩) =
        (x (.bulkZ e i ⟨j.val, by omega⟩ k) + x (.bulkZ e i ⟨j.val + 1, by omega⟩ k)) +
        (x (.bulkY e i j ⟨k.val, by omega⟩) + x (.bulkY e i j ⟨k.val + 1, by omega⟩)) :=
      fun _ _ ↦ by ring
    simp_rw [hre]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [htele, Finset.sum_add_distrib]
    ring
  rw [hW_exp, hI_exp, hdot ⟨j.val, by omega⟩, hdot ⟨j.val + 1, by omega⟩]
  have hcancel : ∀ a b c d p q : ZMod 2,
      (a + b + p + q) + (c + d + p + q) = (a + c) + (b + d) := fun a b c d p q ↦ by
    have h1 : (a + b + p + q) + (c + d + p + q) = (a + c) + (b + d) + (p + p) + (q + q) := by ring
    rw [h1, zmod2_add_self_eb, zmod2_add_self_eb, add_zero, add_zero]
  exact hcancel _ _ _ _ _ _

/-- Exact 2D square-grid Ising energy counted via oriented $x$-edges and $y$-edges. -/
private lemma isingEnergy_grid2D_eq_sum_xy {N : ℕ} (σ : Fin N × Fin N → ZMod 2) :
    isingEnergy (grid2DGraph N) σ =
      (Finset.univ.filter fun p : Fin (N - 1) × Fin N ↦
        σ (⟨p.1.val, by omega⟩, p.2) ≠ σ (⟨p.1.val + 1, by omega⟩, p.2)).card +
      (Finset.univ.filter fun p : Fin N × Fin (N - 1) ↦
        σ (p.1, ⟨p.2.val, by omega⟩) ≠ σ (p.1, ⟨p.2.val + 1, by omega⟩)).card := by
  have h2 := two_mul_isingEnergy_eq_card_pairs (grid2DGraph N) σ
  let FX := Finset.univ.filter fun p : Fin (N - 1) × Fin N ↦
    σ (⟨p.1.val, by omega⟩, p.2) ≠ σ (⟨p.1.val + 1, by omega⟩, p.2)
  let FY := Finset.univ.filter fun p : Fin N × Fin (N - 1) ↦
    σ (p.1, ⟨p.2.val, by omega⟩) ≠ σ (p.1, ⟨p.2.val + 1, by omega⟩)
  let P := Finset.univ.filter fun pq : (Fin N × Fin N) × (Fin N × Fin N) ↦
    (grid2DGraph N).Adj pq.1 pq.2 ∧ σ pq.1 ≠ σ pq.2
  let mapFn : (FX ⊕ FY) × Bool → (Fin N × Fin N) × (Fin N × Fin N) := fun
    | (.inl ⟨⟨i, j⟩, _⟩, false) => ((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j))
    | (.inl ⟨⟨i, j⟩, _⟩, true) => ((⟨i.val + 1, by omega⟩, j), (⟨i.val, by omega⟩, j))
    | (.inr ⟨⟨i, j⟩, _⟩, false) => ((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩))
    | (.inr ⟨⟨i, j⟩, _⟩, true) => ((i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val, by omega⟩))
  have hbij : ((Finset.univ : Finset ((FX ⊕ FY) × Bool)).card) = P.card := by
    refine Finset.card_bij (fun z _ ↦ mapFn z) ?_ ?_ ?_
    · rintro ⟨⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩, b⟩ _
      · have hne := (Finset.mem_filter.mp h).2
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (grid2DGraph_adj_iff _ _).mpr (.inl ⟨rfl, .inl rfl⟩), hne⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (grid2DGraph_adj_iff _ _).mpr (.inl ⟨rfl, .inr rfl⟩), hne.symm⟩
      · have hne := (Finset.mem_filter.mp h).2
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (grid2DGraph_adj_iff _ _).mpr (.inr ⟨rfl, .inl rfl⟩), hne⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (grid2DGraph_adj_iff _ _).mpr (.inr ⟨rfl, .inr rfl⟩), hne.symm⟩
    · rintro ⟨a₁ | a₁, b₁⟩ _ ⟨a₂ | a₂, b₂⟩ _ h
      · cases b₁ <;> cases b₂ <;> dsimp [mapFn] at h
        · have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.2) h
          exact Prod.ext (congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1) h2))) rfl
        · exfalso
          have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.1.val) h
          dsimp only at h1 h2; omega
        · exfalso
          have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.1.val) h
          dsimp only at h1 h2; omega
        · have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.1.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.2) h
          exact Prod.ext (congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1) h2))) rfl
      · exfalso; cases b₁ <;> cases b₂ <;> dsimp [mapFn] at h
        all_goals
          have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.1.val) h
          dsimp only at h1 h2; omega
      · exfalso; cases b₁ <;> cases b₂ <;> dsimp [mapFn] at h
        all_goals
          have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.1.val) h
          dsimp only at h1 h2; omega
      · cases b₁ <;> cases b₂ <;> dsimp [mapFn] at h
        · have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.2.val) h
          exact Prod.ext (congrArg Sum.inr (Subtype.ext (Prod.ext h1 (Fin.ext h2)))) rfl
        · exfalso
          have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.2.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.2.val) h
          dsimp only at h1 h2; omega
        · exfalso
          have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.2.val) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.2.val) h
          dsimp only at h1 h2; omega
        · have h1 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.1.1) h
          have h2 := congrArg (fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦ p.2.2.val) h
          exact Prod.ext (congrArg Sum.inr (Subtype.ext (Prod.ext h1 (Fin.ext h2)))) rfl
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hp
      obtain ⟨_, hadj, hne⟩ := Finset.mem_filter.mp hp
      rw [grid2DGraph_adj_iff] at hadj
      dsimp only at hadj
      rcases hadj with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
      · subst hy
        have hlt : x₁.val < N - 1 := by omega
        refine ⟨(.inl ⟨(⟨x₁.val, hlt⟩, y₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, false),
          Finset.mem_univ _, ?_⟩
        · convert hne using 2; exact Prod.ext (Fin.ext hx) rfl
        · dsimp [mapFn]; exact Prod.ext rfl (Prod.ext (Fin.ext hx) rfl)
      · subst hy
        have hlt : x₂.val < N - 1 := by omega
        refine ⟨(.inl ⟨(⟨x₂.val, hlt⟩, y₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, true),
          Finset.mem_univ _, ?_⟩
        · convert hne.symm using 2; exact Prod.ext (Fin.ext hx) rfl
        · dsimp [mapFn]; exact Prod.ext (Prod.ext (Fin.ext hx) rfl) rfl
      · subst hx
        have hlt : y₁.val < N - 1 := by omega
        refine ⟨(.inr ⟨(x₁, ⟨y₁.val, hlt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, false),
          Finset.mem_univ _, ?_⟩
        · convert hne using 2; exact Prod.ext rfl (Fin.ext hy)
        · dsimp [mapFn]; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hy))
      · subst hx
        have hlt : y₂.val < N - 1 := by omega
        refine ⟨(.inr ⟨(x₁, ⟨y₂.val, hlt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, true),
          Finset.mem_univ _, ?_⟩
        · convert hne.symm using 2; exact Prod.ext rfl (Fin.ext hy)
        · dsimp [mapFn]; exact Prod.ext (Prod.ext rfl (Fin.ext hy)) rfl
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_bool] at hbij
  change 2 * isingEnergy (grid2DGraph N) σ = P.card at h2
  change isingEnergy (grid2DGraph N) σ = FX.card + FY.card
  omega

/-- Lower bound $\Delta_{\mathrm{Ising}}(P_N \square P_N) \le \Delta^X(\mathcal{W}(G, N))$ via
disjoint vertical walls and projection $\sigma_t(i, j) = x_t \cdot \bar{Z}(i, j)$
(`main.tex:112, 138`). -/
theorem xEnergyBarrier_weldedSolid_ge (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    isingEnergyBarrier (grid2DGraph N) ≤ xEnergyBarrier (weldedSolidCSS G N hN) := by
  let C := weldedSolidCSS G N hN
  have hXne : {e : ℕ | ∃ path, IsXLogicalPath C path ∧
      binaryPeakEnergy (zDefectCount C) path = e}.Nonempty := by
    have hk : 0 < C.toStabilizerCode.numLogicalQubits := by
      rw [numLogicalQubits_weldedSolidCSS]; omega
    obtain ⟨x, hker, hnot⟩ := C.exists_mem_ker_HZ_notMem_generatedBy_HX hk
    obtain ⟨path, hp, hlast⟩ := exists_isBinaryPath_to x
    exact ⟨binaryPeakEnergy (zDefectCount C) path, path,
      isXLogicalPath_iff.mpr ⟨hp, x, hlast, hker, hnot⟩, rfl⟩
  rw [xEnergyBarrier_eq]
  obtain ⟨path, hp, hpk⟩ := Nat.sInf_mem hXne
  rw [← hpk]
  obtain ⟨hbin, x_end, hlast, hker_end, hnot_end⟩ := isXLogicalPath_iff.mp hp
  obtain ⟨hne, hhead, hchain⟩ := isBinaryPath_iff.mp hbin
  let projX : (WeldedQubit V E N → ZMod 2) → (Fin N × Fin N → ZMod 2) :=
    fun x p ↦ x ⬝ᵥ logicalZ G N p.1 p.2
  have hstep : ∀ x₁ x₂, IsSingleBitStep x₁ x₂ → IsSingleBitStep (projX x₁) (projX x₂) := by
    intro x₁ x₂ hstep12
    rw [isSingleBitStep_iff] at hstep12 ⊢
    by_cases h0 : hammingDist x₁ x₂ = 0
    · have heq : x₁ = x₂ := hammingDist_eq_zero.mp h0
      subst heq; simp [hammingDist_self]
    · have hpos : 0 < (Finset.univ.filter fun q : WeldedQubit V E N ↦ x₁ q ≠ x₂ q).card := by
        rw [← hammingDist]; omega
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hpos
      have hall : ∀ q : WeldedQubit V E N, x₁ q ≠ x₂ q → q = q₀ := by
        intro q hq
        by_contra hne'
        have hpair : ({q, q₀} : Finset _) ⊆ Finset.univ.filter fun y ↦ x₁ y ≠ x₂ y := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
          · exact hq₀
        have h2 : 2 ≤ hammingDist x₁ x₂ :=
          calc 2 = ({q, q₀} : Finset _).card := (Finset.card_pair hne').symm
            _ ≤ hammingDist x₁ x₂ := Finset.card_le_card hpair
        omega
      have hdot_eq : ∀ p : Fin N × Fin N, logicalZ G N p.1 p.2 q₀ = 0 →
          projX x₁ p = projX x₂ p := by
        intro p hp0
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq : q = q₀
        · subst hq; simp [hp0]
        · have heq : x₁ q = x₂ q := by by_contra hne'; exact hq (hall q hne')
          rw [heq]
      cases q₀ with
      | weld _ i₀ j₀ =>
        have hsub : (Finset.univ.filter fun p : Fin N × Fin N ↦ projX x₁ p ≠ projX x₂ p) ⊆
            {(i₀, j₀)} := by
          intro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hp ⊢
          by_contra hne'; apply hp; apply hdot_eq
          rw [logicalZ_weld]
          exact ite_false_eb fun h ↦ hne' (Prod.ext h.1.symm h.2.symm)
        exact (Finset.card_le_card hsub).trans (by simp)
      | bulkZ _ i₀ j₀ _ =>
        have hsub : (Finset.univ.filter fun p : Fin N × Fin N ↦ projX x₁ p ≠ projX x₂ p) ⊆
            {(i₀, j₀)} := by
          intro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hp ⊢
          by_contra hne'; apply hp; apply hdot_eq
          rw [logicalZ_bulkZ]
          exact ite_false_eb fun h ↦ hne' (Prod.ext h.1.symm h.2.symm)
        exact (Finset.card_le_card hsub).trans (by simp)
      | bulkX _ _ _ _ | bulkY _ _ _ _ =>
        have heq : projX x₁ = projX x₂ := funext fun p ↦ hdot_eq p rfl
        rw [heq, hammingDist_self]; exact Nat.zero_le 1
  have hising : IsIsingPath (path.map projX) := by
    have hker' : weldedHZ G N hN *ᵥ x_end = 0 := by
      simpa only [C, hZ_weldedSolidCSS] using hker_end
    have hnot' : x_end ∉ (weldedHX G N hN).generatedBy := by
      simpa only [C, hX_weldedSolidCSS] using hnot_end
    refine isIsingPath_iff.mpr ⟨isBinaryPath_iff.mpr ⟨by simpa using hne, ?_,
      isChain_map_eb hstep hchain⟩, ?_⟩
    · rw [List.head?_map, hhead]
      simp only [Option.map_some, Option.some.injEq]
      ext p; simp [projX]
    · rw [List.getLast?_map, hlast]
      simp only [Option.map_some, Option.some.injEq]
      ext ⟨i, j⟩
      exact dotProduct_logicalZ_eq_one_of_nontrivial_X G N hN hker' hnot' i j
  have henergy_le : ∀ x : WeldedQubit V E N → ZMod 2,
      isingEnergy (grid2DGraph N) (projX x) ≤ zDefectCount C x := by
    intro x
    rw [isingEnergy_grid2D_eq_sum_xy, zDefectCount_eq]
    simp only [C, hZ_weldedSolidCSS]
    let FX := Finset.univ.filter fun p : Fin (N - 1) × Fin N ↦
      projX x (⟨p.1.val, by omega⟩, p.2) ≠ projX x (⟨p.1.val + 1, by omega⟩, p.2)
    let FY := Finset.univ.filter fun p : Fin N × Fin (N - 1) ↦
      projX x (p.1, ⟨p.2.val, by omega⟩) ≠ projX x (p.1, ⟨p.2.val + 1, by omega⟩)
    have hXex : ∀ p ∈ FX, ∃ c : WeldedZCheck V E N,
        ((∃ v, c = .weldX v p.1 p.2) ∨ (∃ e k, c = .intXZ e p.1 p.2 k)) ∧
        (weldedHZ G N hN *ᵥ x) c ≠ 0 := by
      intro ⟨i, j⟩ hp
      have hne' := (Finset.mem_filter.mp hp).2
      have hsum := sum_xWall_syndromes G N hN x i j
      have hne0 : (∑ v : V, (weldedHZ G N hN *ᵥ x) (.weldX v i j)) +
          (∑ e : E, ∑ k : Fin (N - 3), (weldedHZ G N hN *ᵥ x) (.intXZ e i j k)) ≠ 0 := by
        rw [hsum, (zmod2_ne_iff_add_one _ _).mp hne']; decide
      by_contra hall; push Not at hall
      apply hne0
      have h1 : (∑ v : V, (weldedHZ G N hN *ᵥ x) (.weldX v i j)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ hall (.weldX v i j) (.inl ⟨v, rfl⟩)
      have h2 : (∑ e : E, ∑ k : Fin (N - 3), (weldedHZ G N hN *ᵥ x) (.intXZ e i j k)) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦
          hall (.intXZ e i j k) (.inr ⟨e, k, rfl⟩)
      rw [h1, h2, add_zero]
    have hYex : ∀ p ∈ FY, ∃ c : WeldedZCheck V E N,
        ((∃ v, c = .weldY v p.1 p.2) ∨ (∃ e k, c = .intYZ e p.1 p.2 k)) ∧
        (weldedHZ G N hN *ᵥ x) c ≠ 0 := by
      intro ⟨i, j⟩ hp
      have hne' := (Finset.mem_filter.mp hp).2
      have hsum := sum_yWall_syndromes G N hN x i j
      have hne0 : (∑ v : V, (weldedHZ G N hN *ᵥ x) (.weldY v i j)) +
          (∑ e : E, ∑ k : Fin (N - 3), (weldedHZ G N hN *ᵥ x) (.intYZ e i j k)) ≠ 0 := by
        rw [hsum, (zmod2_ne_iff_add_one _ _).mp hne']; decide
      by_contra hall; push Not at hall
      apply hne0
      have h1 : (∑ v : V, (weldedHZ G N hN *ᵥ x) (.weldY v i j)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ hall (.weldY v i j) (.inl ⟨v, rfl⟩)
      have h2 : (∑ e : E, ∑ k : Fin (N - 3), (weldedHZ G N hN *ᵥ x) (.intYZ e i j k)) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦
          hall (.intYZ e i j k) (.inr ⟨e, k, rfl⟩)
      rw [h1, h2, add_zero]
    let pick : FX ⊕ FY → WeldedZCheck V E N := fun
      | .inl a => (hXex a.1 a.2).choose
      | .inr b => (hYex b.1 b.2).choose
    have hinj : Function.Injective pick := by
      rintro (a₁ | b₁) (a₂ | b₂) heq
      · have h1 : (∃ v, pick (.inl a₁) = .weldX v a₁.1.1 a₁.1.2) ∨
            (∃ e k, pick (.inl a₁) = .intXZ e a₁.1.1 a₁.1.2 k) := (hXex a₁.1 a₁.2).choose_spec.1
        have h2 : (∃ v, pick (.inl a₂) = .weldX v a₂.1.1 a₂.1.2) ∨
            (∃ e k, pick (.inl a₂) = .intXZ e a₂.1.1 a₂.1.2 k) := (hXex a₂.1 a₂.2).choose_spec.1
        rw [← heq] at h2
        rcases h1 with ⟨v₁, hc₁⟩ | ⟨e₁, k₁, hc₁⟩ <;> rcases h2 with ⟨v₂, hc₂⟩ | ⟨e₂, k₂, hc₂⟩
        · rw [hc₁] at hc₂; simp only [WeldedZCheck.weldX.injEq] at hc₂
          exact congrArg Sum.inl (Subtype.ext (Prod.ext hc₂.2.1 hc₂.2.2))
        · rw [hc₁] at hc₂; cases hc₂
        · rw [hc₁] at hc₂; cases hc₂
        · rw [hc₁] at hc₂; simp only [WeldedZCheck.intXZ.injEq] at hc₂
          exact congrArg Sum.inl (Subtype.ext (Prod.ext hc₂.2.1 hc₂.2.2.1))
      · exfalso
        have h1 : (∃ v, pick (.inl a₁) = .weldX v a₁.1.1 a₁.1.2) ∨
            (∃ e k, pick (.inl a₁) = .intXZ e a₁.1.1 a₁.1.2 k) := (hXex a₁.1 a₁.2).choose_spec.1
        have h2 : (∃ v, pick (.inr b₂) = .weldY v b₂.1.1 b₂.1.2) ∨
            (∃ e k, pick (.inr b₂) = .intYZ e b₂.1.1 b₂.1.2 k) := (hYex b₂.1 b₂.2).choose_spec.1
        rw [← heq] at h2
        rcases h1 with ⟨_, hc₁⟩ | ⟨_, _, hc₁⟩ <;> rcases h2 with ⟨_, hc₂⟩ | ⟨_, _, hc₂⟩ <;>
          (rw [hc₁] at hc₂; cases hc₂)
      · exfalso
        have h1 : (∃ v, pick (.inr b₁) = .weldY v b₁.1.1 b₁.1.2) ∨
            (∃ e k, pick (.inr b₁) = .intYZ e b₁.1.1 b₁.1.2 k) := (hYex b₁.1 b₁.2).choose_spec.1
        have h2 : (∃ v, pick (.inl a₂) = .weldX v a₂.1.1 a₂.1.2) ∨
            (∃ e k, pick (.inl a₂) = .intXZ e a₂.1.1 a₂.1.2 k) := (hXex a₂.1 a₂.2).choose_spec.1
        rw [← heq] at h2
        rcases h1 with ⟨_, hc₁⟩ | ⟨_, _, hc₁⟩ <;> rcases h2 with ⟨_, hc₂⟩ | ⟨_, _, hc₂⟩ <;>
          (rw [hc₁] at hc₂; cases hc₂)
      · have h1 : (∃ v, pick (.inr b₁) = .weldY v b₁.1.1 b₁.1.2) ∨
            (∃ e k, pick (.inr b₁) = .intYZ e b₁.1.1 b₁.1.2 k) := (hYex b₁.1 b₁.2).choose_spec.1
        have h2 : (∃ v, pick (.inr b₂) = .weldY v b₂.1.1 b₂.1.2) ∨
            (∃ e k, pick (.inr b₂) = .intYZ e b₂.1.1 b₂.1.2 k) := (hYex b₂.1 b₂.2).choose_spec.1
        rw [← heq] at h2
        rcases h1 with ⟨v₁, hc₁⟩ | ⟨e₁, k₁, hc₁⟩ <;> rcases h2 with ⟨v₂, hc₂⟩ | ⟨e₂, k₂, hc₂⟩
        · rw [hc₁] at hc₂; simp only [WeldedZCheck.weldY.injEq] at hc₂
          exact congrArg Sum.inr (Subtype.ext (Prod.ext hc₂.2.1 hc₂.2.2))
        · rw [hc₁] at hc₂; cases hc₂
        · rw [hc₁] at hc₂; cases hc₂
        · rw [hc₁] at hc₂; simp only [WeldedZCheck.intYZ.injEq] at hc₂
          exact congrArg Sum.inr (Subtype.ext (Prod.ext hc₂.2.1 hc₂.2.2.1))
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (FX ⊕ FY)))
      (t := Finset.univ.filter fun c : WeldedZCheck V E N ↦ (weldedHZ G N hN *ᵥ x) c ≠ 0) pick
      (fun u _ ↦ by
        rcases u with a | b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hXex a.1 a.2).choose_spec.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hYex b.1 b.2).choose_spec.2⟩)
      (fun u _ v _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_coe] at hcard
    exact hcard
  refine isingEnergyBarrier_le_of_path (grid2DGraph N) hising fun τ hτ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτ
  exact (henergy_le x).trans (energy_le_binaryPeakEnergy (zDefectCount C) hx)

/-- Upper bound $\Delta^X(\mathcal{W}(G, N)) \le \Delta_{\mathrm{Ising}}(P_N \square P_N)$ by
lifting any 2D Ising path onto a single weld surface $W_{v_0}$ (`main.tex:112, 138`). -/
theorem xEnergyBarrier_weldedSolid_le (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    xEnergyBarrier (weldedSolidCSS G N hN) ≤ isingEnergyBarrier (grid2DGraph N) := by
  let C := weldedSolidCSS G N hN
  let v₀ : V := G.nonempty_V.some
  let i₀ : Fin N := ⟨0, by omega⟩
  rw [isingEnergyBarrier_eq]
  obtain ⟨σ_path, hσp, hσpk⟩ := Nat.sInf_mem
    (s := {e : ℕ | ∃ path, IsIsingPath path ∧
      binaryPeakEnergy (isingEnergy (grid2DGraph N)) path = e})
    (let ⟨p, hp⟩ := exists_isIsingPath (V := Fin N × Fin N); ⟨_, p, hp, rfl⟩)
  rw [← hσpk]
  obtain ⟨hbin, hlast⟩ := isIsingPath_iff.mp hσp
  obtain ⟨hne, hhead, hchain⟩ := isBinaryPath_iff.mp hbin
  let liftX : (Fin N × Fin N → ZMod 2) → (WeldedQubit V E N → ZMod 2) := fun σ q ↦
    match q with
    | .weld v i j => if v = v₀ then σ (i, j) else 0
    | _ => 0
  have hstep : ∀ σ₁ σ₂, IsSingleBitStep σ₁ σ₂ → IsSingleBitStep (liftX σ₁) (liftX σ₂) := by
    intro σ₁ σ₂ h12
    rw [isSingleBitStep_iff, hammingDist] at h12 ⊢
    have hle : (Finset.univ.filter fun q : WeldedQubit V E N ↦ liftX σ₁ q ≠ liftX σ₂ q).card ≤
        (Finset.univ.filter fun p : Fin N × Fin N ↦ σ₁ p ≠ σ₂ p).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ match q with
        | .weld _ i j => (i, j)
        | _ => (i₀, i₀)) ?_ ?_
      · intro q hq
        have hne' := (Finset.mem_filter.mp hq).2
        cases q with
        | weld v i j =>
          simp only [liftX] at hne'
          by_cases hv : v = v₀
          · rw [ite_true_eb hv, ite_true_eb hv] at hne'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
          · rw [ite_false_eb hv, ite_false_eb hv] at hne'; exact (hne' rfl).elim
        | bulkZ _ _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => exact (hne' rfl).elim
      · intro q₁ h₁ q₂ h₂ heq
        have hn₁ := (Finset.mem_filter.mp h₁).2
        have hn₂ := (Finset.mem_filter.mp h₂).2
        cases q₁ with
        | weld v₁ i₁ j₁ =>
          cases q₂ with
          | weld v₂ i₂ j₂ =>
            simp only [liftX] at hn₁ hn₂ heq
            by_cases hv₁ : v₁ = v₀
            · by_cases hv₂ : v₂ = v₀
              · rw [hv₁, hv₂]
                exact congrArg₂ (WeldedQubit.weld v₀) (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
              · rw [ite_false_eb hv₂, ite_false_eb hv₂] at hn₂; exact (hn₂ rfl).elim
            · rw [ite_false_eb hv₁, ite_false_eb hv₁] at hn₁; exact (hn₁ rfl).elim
          | bulkZ _ _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => exact (hn₂ rfl).elim
        | bulkZ _ _ _ _ | bulkX _ _ _ _ | bulkY _ _ _ _ => exact (hn₁ rfl).elim
    exact hle.trans h12
  have hlift0 : liftX 0 = 0 := by ext q; cases q <;> simp [liftX]
  have hlift1 : liftX (fun _ ↦ 1) = logicalX G N v₀ := by
    ext q; cases q <;> simp [liftX, logicalX_weld, logicalX_bulkZ, logicalX_bulkX, logicalX_bulkY]
  have hnot : logicalX G N v₀ ∉ C.hX.generatedBy := by
    intro hmem
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have hdot : logicalX G N v₀ ⬝ᵥ logicalZ G N i₀ i₀ = 0 := by
      rw [← hc, ← Matrix.dotProduct_mulVec]
      simp only [C, hX_weldedSolidCSS, logicalZ_mem_ker_hX, dotProduct_zero]
    rw [dotProduct_logicalX_logicalZ] at hdot; exact absurd hdot (by decide)
  have hpX : IsXLogicalPath C (σ_path.map liftX) := by
    refine isXLogicalPath_iff.mpr ⟨isBinaryPath_iff.mpr ⟨by simpa using hne, ?_,
      isChain_map_eb hstep hchain⟩, logicalX G N v₀, ?_,
      by simpa only [C, hZ_weldedSolidCSS] using logicalX_mem_ker_hZ G N hN v₀, hnot⟩
    · rw [List.head?_map, hhead, Option.map_some, hlift0]
    · rw [List.getLast?_map, hlast, Option.map_some, hlift1]
  have henergy_eq : ∀ σ : Fin N × Fin N → ZMod 2,
      zDefectCount C (liftX σ) = isingEnergy (grid2DGraph N) σ := by
    intro σ
    rw [zDefectCount_eq, isingEnergy_grid2D_eq_sum_xy]
    simp only [C, hZ_weldedSolidCSS]
    let FX := Finset.univ.filter fun p : Fin (N - 1) × Fin N ↦
      σ (⟨p.1.val, by omega⟩, p.2) ≠ σ (⟨p.1.val + 1, by omega⟩, p.2)
    let FY := Finset.univ.filter fun p : Fin N × Fin (N - 1) ↦
      σ (p.1, ⟨p.2.val, by omega⟩) ≠ σ (p.1, ⟨p.2.val + 1, by omega⟩)
    let D := Finset.univ.filter fun c : WeldedZCheck V E N ↦ (weldedHZ G N hN *ᵥ liftX σ) c ≠ 0
    have hbij : (Finset.univ : Finset (FX ⊕ FY)).card = D.card := by
      refine Finset.card_bij (fun u _ ↦ match u with
        | .inl ⟨⟨i, j⟩, _⟩ => .weldX v₀ i j
        | .inr ⟨⟨i, j⟩, _⟩ => .weldY v₀ i j) ?_ ?_ ?_
      · rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) _
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [weldedHZ_mulVec_weldX]
          have hne' := (Finset.mem_filter.mp h).2
          simp only [liftX, ite_true, ite_self, Finset.sum_const_zero, add_zero]
          rw [(zmod2_ne_iff_add_one _ _).mp hne']; decide
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [weldedHZ_mulVec_weldY]
          have hne' := (Finset.mem_filter.mp h).2
          simp only [liftX, ite_true, ite_self, Finset.sum_const_zero, add_zero]
          rw [(zmod2_ne_iff_add_one _ _).mp hne']; decide
      · rintro (⟨⟨i₁, j₁⟩, _⟩ | ⟨⟨i₁, j₁⟩, _⟩) _ (⟨⟨i₂, j₂⟩, _⟩ | ⟨⟨i₂, j₂⟩, _⟩) _ h
        · simp only [WeldedZCheck.weldX.injEq] at h
          exact congrArg Sum.inl (Subtype.ext (Prod.ext h.2.1 h.2.2))
        · cases h
        · cases h
        · simp only [WeldedZCheck.weldY.injEq] at h
          exact congrArg Sum.inr (Subtype.ext (Prod.ext h.2.1 h.2.2))
      · intro c hc
        have hne' := (Finset.mem_filter.mp hc).2
        cases c with
        | horiz e i j k => rw [weldedHZ_mulVec_horiz] at hne'; simp [liftX] at hne'
        | intXZ e i j k => rw [weldedHZ_mulVec_intXZ] at hne'; simp [liftX] at hne'
        | intYZ e i j k => rw [weldedHZ_mulVec_intYZ] at hne'; simp [liftX] at hne'
        | weldX v i j =>
          rw [weldedHZ_mulVec_weldX] at hne'
          simp only [liftX, ite_self, Finset.sum_const_zero, add_zero] at hne'
          by_cases hv : v = v₀
          · subst hv; simp only [ite_true] at hne'
            have hdiff : σ (⟨i.val, by omega⟩, j) ≠ σ (⟨i.val + 1, by omega⟩, j) :=
              (zmod2_ne_iff_add_one _ _).mpr ((zmod2_cases_eb _).resolve_left hne')
            exact ⟨.inl ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩⟩,
              Finset.mem_univ _, rfl⟩
          · simp [hv] at hne'
        | weldY v i j =>
          rw [weldedHZ_mulVec_weldY] at hne'
          simp only [liftX, ite_self, Finset.sum_const_zero, add_zero] at hne'
          by_cases hv : v = v₀
          · subst hv; simp only [ite_true] at hne'
            have hdiff : σ (i, ⟨j.val, by omega⟩) ≠ σ (i, ⟨j.val + 1, by omega⟩) :=
              (zmod2_ne_iff_add_one _ _).mpr ((zmod2_cases_eb _).resolve_left hne')
            exact ⟨.inr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩⟩,
              Finset.mem_univ _, rfl⟩
          · simp [hv] at hne'
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_coe] at hbij
    exact hbij.symm
  rw [xEnergyBarrier_eq]
  calc sInf {e : ℕ | ∃ path, IsXLogicalPath C path ∧ binaryPeakEnergy (zDefectCount C) path = e}
      ≤ binaryPeakEnergy (zDefectCount C) (σ_path.map liftX) :=
        Nat.sInf_le ⟨σ_path.map liftX, hpX, rfl⟩
    _ ≤ binaryPeakEnergy (isingEnergy (grid2DGraph N)) σ_path := by
        refine (binaryPeakEnergy_le_iff _).mpr fun x hx ↦ ?_
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
        rw [henergy_eq σ]
        exact energy_le_binaryPeakEnergy (isingEnergy (grid2DGraph N)) hσ

/-- **Exact $X$-Logical Energy Barrier Theorem (`main.tex:112, 138`)**:
$\Delta^X(\mathcal{W}(G, N)) = \Delta_{\mathrm{Ising}}(P_N \square P_N)$ for every connected
finite oriented simple graph $G$ and side length $N \ge 3$. -/
theorem xEnergyBarrier_weldedSolid_eq (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    xEnergyBarrier (weldedSolidCSS G N hN) = isingEnergyBarrier (grid2DGraph N) :=
  le_antisymm (xEnergyBarrier_weldedSolid_le G N hN) (xEnergyBarrier_weldedSolid_ge G N hN)

/-- **Combined Pauli Energy Barrier Theorem (`main.tex:112, 120, 136-140`)**:
For every connected finite oriented simple graph $G$ and side length $N \ge 3$, the full
single-qubit Pauli energy barrier of $\mathcal{W}(G, N)$ equals
$\min(\Delta_{\mathrm{Ising}}(G), \Delta_{\mathrm{Ising}}(P_N \square P_N))$. -/
theorem energyBarrier_weldedSolid_eq (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    energyBarrier (weldedSolidCSS G N hN).toStabilizerCode
        (cssGenerators (weldedSolidCSS G N hN)) =
      min (isingEnergyBarrier G.toSimpleGraph) (isingEnergyBarrier (grid2DGraph N)) := by
  have hk : 0 < (weldedSolidCSS G N hN).toStabilizerCode.numLogicalQubits := by
    rw [numLogicalQubits_weldedSolidCSS]; omega
  rw [css_energyBarrier_eq_min hk, zEnergyBarrier_weldedSolid_eq, xEnergyBarrier_weldedSolid_eq]

end XEnergyBarrier

end Papers.arxiv_1406_4227
