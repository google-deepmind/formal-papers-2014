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

public import Papers.arxiv_1406_4227.EnergyBarrier
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Classical Ferromagnetic Ising Energy Barriers and Grid Isoperimetric Bounds

This module formalizes the classical ferromagnetic Ising model energy barrier
$\Delta_{\mathrm{Ising}}(G)$ on finite simple graphs (`main.tex:114, 136-139`) and establishes
exact energy barrier bounds for the two-vertex edge `path2Graph` ($K_2$), the three-branch star
`star3Graph` ($K_{1,3}$), the 2D square grid `grid2DGraph` ($P_N \square P_N$), and the 3D cubic
grid `grid3DGraph` ($P_R \square P_R \square P_R$).

## Main definitions

* `Papers.«arxiv-1406.4227».isingEnergy`, `Papers.«arxiv-1406.4227».IsIsingPath`,
  `Papers.«arxiv-1406.4227».isingEnergyBarrier`.
* `Papers.«arxiv-1406.4227».path2Graph`, `Papers.«arxiv-1406.4227».star3Graph`,
  `Papers.«arxiv-1406.4227».grid2DGraph`, `Papers.«arxiv-1406.4227».grid3DGraph`.

## Main results

* `Papers.«arxiv-1406.4227».exists_mem_isingPath_hammingNorm_eq` (discrete IVT).
* `Papers.«arxiv-1406.4227».isingEnergyBarrier_path2Graph`: $\Delta_{\mathrm{Ising}}(K_2) = 1$.
* `Papers.«arxiv-1406.4227».isingEnergyBarrier_star3Graph`: $\Delta_{\mathrm{Ising}}(K_{1,3}) = 2$.
* `Papers.«arxiv-1406.4227».isingEnergyBarrier_grid2DGraph_bounds`:
  $N \le \Delta_{\mathrm{Ising}}(P_N \square P_N) \le N + 1$ for $N \ge 2$.
* `Papers.«arxiv-1406.4227».isingEnergyBarrier_grid3DGraph_bounds`:
  $R^2 / 4 \le \Delta_{\mathrm{Ising}}(G_R) \le R^2 + R + 1$ for $R \ge 2$.
-/

public section

noncomputable section

open Finset InformationTheory.Coding

namespace Papers.arxiv_1406_4227

private lemma zmod2_cases_ising (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ### 3. Classical Ferromagnetic Ising Energy Barrier and Grid Isoperimetric Bounds -/

section IsingModel

/-- Number of frustrated edges $\{u, v\} \in E(G)$ where $\sigma(u) \neq \sigma(v)$ for the
ferromagnetic Ising model $H = -\sum_{\{u, v\} \in E(G)} Z_u Z_v$ (`main.tex:114, 136`). -/
def isingEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → ZMod 2) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ σ u ≠ σ v, fun u v ↦ propext ne_comm⟩ e).card

/-- A single-spin-flip Ising path flipping all spins from `0` to `1` (`main.tex:114, 136`). -/
def IsIsingPath {V : Type*} [Fintype V] (path : List (V → ZMod 2)) : Prop :=
  IsBinaryPath path ∧ path.getLast? = some (fun _ ↦ 1)

/-- Classical Ising energy barrier $\Delta_{\mathrm{Ising}}(G)$: minimum peak Ising energy over
all single-spin-flip paths from all-`0` to all-`1`. -/
def isingEnergyBarrier {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {e : ℕ | ∃ path, IsIsingPath path ∧ binaryPeakEnergy (isingEnergy G) path = e}

theorem isIsingPath_iff {V : Type*} [Fintype V] {path : List (V → ZMod 2)} :
    IsIsingPath path ↔ IsBinaryPath path ∧ path.getLast? = some (fun _ ↦ 1) :=
  Iff.rfl

theorem isingEnergyBarrier_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    isingEnergyBarrier G =
      sInf {e : ℕ | ∃ path, IsIsingPath path ∧ binaryPeakEnergy (isingEnergy G) path = e} := by rfl

/-- Every finite graph admits an Ising path from `0` to `fun _ ↦ 1`. -/
theorem exists_isIsingPath {V : Type*} [Fintype V] :
    ∃ path : List (V → ZMod 2), IsIsingPath path :=
  exists_isBinaryPath_to (fun _ ↦ 1)

/-- Discrete Intermediate Value Theorem along a single-spin-flip Ising path: for every
$m \le |V|$, there exists a configuration $\sigma$ along the path with Hamming weight $m$. -/
theorem exists_mem_isingPath_hammingNorm_eq {V : Type*} [Fintype V]
    {path : List (V → ZMod 2)} (hp : IsIsingPath path)
    {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃ σ ∈ path, hammingNorm σ = m := by
  obtain ⟨hbin, hlast⟩ := hp
  obtain ⟨_, hhead, hchain⟩ := isBinaryPath_iff.mp hbin
  have haux : ∀ (l : List (V → ZMod 2)), l.IsChain IsSingleBitStep →
      ∀ a b, l.head? = some a → l.getLast? = some b →
      ∀ k, hammingNorm a ≤ k → k ≤ hammingNorm b → ∃ σ ∈ l, hammingNorm σ = k := by
    intro l
    induction l with
    | nil => intro _ _ _ hh; simp at hh
    | cons x xs ih =>
      intro hc a b hh hl k hlo hhi
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        exact ⟨x, List.mem_cons_self, by omega⟩
      | cons y ys =>
        have hstep : hammingDist x y ≤ 1 := isSingleBitStep_iff.mp (List.isChain_cons_cons.mp hc).1
        have htail : (y :: ys).IsChain IsSingleBitStep := (List.isChain_cons_cons.mp hc).2
        have hl' : (y :: ys).getLast? = some b := by simpa using hl
        by_cases hkx : hammingNorm x = k
        · exact ⟨x, List.mem_cons_self, hkx⟩
        · have hle_y : hammingNorm y ≤ hammingNorm x + 1 := by
            have htri := hammingDist_triangle y x 0
            rw [hammingDist_zero_right, hammingDist_zero_right, hammingDist_comm] at htri
            omega
          obtain ⟨σ, hσ, hσk⟩ := ih htail y b rfl hl' k (by omega) hhi
          exact ⟨σ, List.mem_cons_of_mem x hσ, hσk⟩
  have hnorm0 : hammingNorm (0 : V → ZMod 2) = 0 := hammingNorm_zero
  have hnorm1 : hammingNorm (fun _ : V ↦ (1 : ZMod 2)) = Fintype.card V := by
    simp [hammingNorm]
  exact haux path hchain 0 (fun _ ↦ 1) hhead hlast m (by omega) (by omega)

/-- Counting frustrated edges via ordered pairs: `2 * isingEnergy G σ` equals the number of
ordered adjacent pairs `(u, v)` with `σ u ≠ σ v`. -/
theorem two_mul_isingEnergy_eq_card_pairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ZMod 2) :
    2 * isingEnergy G σ =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).card := by
  classical
  let E := G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ σ u ≠ σ v, fun u v ↦ propext ne_comm⟩ e
  let P := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2
  change 2 * E.card = P.card
  have hfib : ∀ e ∈ E, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ⟨heG, hne⟩ := Finset.mem_filter.mp he
      have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
      have huv : u ≠ v := hadj.ne
      have hset : (P.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hadj, hne⟩, .inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hadj.symm, hne.symm⟩, .inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h; exact huv (Prod.mk.inj h).1
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := by
    intro ⟨u, v⟩ hp
    have ⟨hadj, hne⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hne⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

theorem isingEnergy_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    isingEnergy G 0 = 0 := by
  have h2 := two_mul_isingEnergy_eq_card_pairs G 0
  have h0 : (Finset.univ.filter fun p : V × V ↦
      G.Adj p.1 p.2 ∧ (0 : V → ZMod 2) p.1 ≠ (0 : V → ZMod 2) p.2).card = 0 := by
    simp
  omega

theorem isingEnergy_ones {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    isingEnergy G (fun _ ↦ 1) = 0 := by
  have h2 := two_mul_isingEnergy_eq_card_pairs G (fun _ ↦ 1)
  have h0 : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ (1 : ZMod 2) ≠ 1).card = 0 := by
    simp
  omega

/-- Any lower bound `B ≤ isingEnergy G σ` at some intermediate weight `m ≤ |V|` lower-bounds
`isingEnergyBarrier G`. -/
theorem le_isingEnergyBarrier_of_cut_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m B : ℕ} (hm : m ≤ Fintype.card V)
    (hcut : ∀ σ : V → ZMod 2, hammingNorm σ = m → B ≤ isingEnergy G σ) :
    B ≤ isingEnergyBarrier G := by
  obtain ⟨path, hp, hpk⟩ := Nat.sInf_mem (s := {e : ℕ | ∃ path, IsIsingPath path ∧
    binaryPeakEnergy (isingEnergy G) path = e})
    (let ⟨p, hp⟩ := exists_isIsingPath (V := V); ⟨_, p, hp, rfl⟩)
  obtain ⟨σ, hσ, hσm⟩ := exists_mem_isingPath_hammingNorm_eq hp hm
  rw [isingEnergyBarrier, ← hpk]
  exact (hcut σ hσm).trans (energy_le_binaryPeakEnergy (isingEnergy G) hσ)

/-- Upper bound on `isingEnergyBarrier G` from an explicit Ising path. -/
theorem isingEnergyBarrier_le_of_path {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {path : List (V → ZMod 2)} (hp : IsIsingPath path)
    {B : ℕ} (hB : ∀ σ ∈ path, isingEnergy G σ ≤ B) :
    isingEnergyBarrier G ≤ B := by
  have hm : binaryPeakEnergy (isingEnergy G) path ∈
      {e : ℕ | ∃ p, IsIsingPath p ∧ binaryPeakEnergy (isingEnergy G) p = e} := ⟨path, hp, rfl⟩
  exact (Nat.sInf_le hm).trans ((binaryPeakEnergy_le_iff (isingEnergy G)).mpr hB)

/-! #### Exact Ising barriers for `K₂`, `K₁,₃`, 2D square grid, and 3D cubic grid -/

/-- Two-vertex single-edge graph $K_2$ (underlying a single solid code, `main.tex:106`). -/
def path2Graph : SimpleGraph (Fin 2) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

theorem path2Graph_adj_iff (u v : Fin 2) : path2Graph.Adj u v ↔ u ≠ v := Iff.rfl

instance instDecidableRelPath2Graph : DecidableRel path2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- The Ising energy barrier of $K_2$ is exactly `1`. -/
theorem isingEnergyBarrier_path2Graph : isingEnergyBarrier path2Graph = 1 := by
  refine le_antisymm ?_ ?_
  · let σ₁ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    have hp : IsIsingPath [0, σ₁, fun _ ↦ 1] := by
      refine ⟨isBinaryPath_iff.mpr ⟨by simp, rfl, ?_⟩, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, isSingleBitStep_iff]
      exact ⟨by decide, by decide⟩
    refine isingEnergyBarrier_le_of_path path2Graph hp fun σ hσ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · rw [isingEnergy_zero]; omega
    · have h2 := two_mul_isingEnergy_eq_card_pairs path2Graph σ₁
      have hc : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
          path2Graph.Adj p.1 p.2 ∧ σ₁ p.1 ≠ σ₁ p.2).card = 2 := by decide
      omega
    · rw [isingEnergy_ones]; omega
  · refine le_isingEnergyBarrier_of_cut_bound path2Graph (m := 1) (by decide) fun σ hσ ↦ ?_
    have h2 := two_mul_isingEnergy_eq_card_pairs path2Graph σ
    have h01 : σ 0 ≠ σ 1 := by
      intro heq
      have hcard : hammingNorm σ = 0 ∨ hammingNorm σ = 2 := by
        rcases zmod2_cases_ising (σ 0) with h0 | h0
        · left
          have h1 : σ 1 = 0 := heq.symm.trans h0
          have hfun : σ = 0 := funext fun i ↦ by fin_cases i <;> assumption
          rw [hfun]; exact hammingNorm_zero
        · right
          have h1 : σ 1 = 1 := heq.symm.trans h0
          have hfun : σ = fun _ ↦ 1 := funext fun i ↦ by fin_cases i <;> assumption
          rw [hfun]; decide
      omega
    have hmem : (0, 1) ∈ Finset.univ.filter
        (fun p : Fin 2 × Fin 2 ↦ path2Graph.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h01⟩
    have hpos : 0 < (Finset.univ.filter
        fun p : Fin 2 × Fin 2 ↦ path2Graph.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).card :=
      Finset.card_pos.mpr ⟨(0, 1), hmem⟩
    omega

/-- Three-branch star graph $K_{1,3}$ with center `0` and leaves `1, 2, 3` (underlying the
three welded solid codes, `main.tex:114-120, 134`). -/
def star3Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

theorem star3Graph_adj_iff (u v : Fin 4) :
    star3Graph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

instance instDecidableRelStar3Graph : DecidableRel star3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- The Ising energy barrier of the 3-star $K_{1,3}$ is exactly `2` (`main.tex:114, 120`). -/
theorem isingEnergyBarrier_star3Graph : isingEnergyBarrier star3Graph = 2 := by
  refine le_antisymm ?_ ?_
  · let σ₁ : Fin 4 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
    let σ₂ : Fin 4 → ZMod 2 := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
    let σ₃ : Fin 4 → ZMod 2 := fun i ↦ if i = 3 then 0 else 1
    have hp : IsIsingPath [0, σ₁, σ₂, σ₃, fun _ ↦ 1] := by
      refine ⟨isBinaryPath_iff.mpr ⟨by simp, rfl, ?_⟩, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, isSingleBitStep_iff]
      exact ⟨by decide, by decide, by decide, by decide⟩
    refine isingEnergyBarrier_le_of_path star3Graph hp fun σ hσ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl
    · rw [isingEnergy_zero]; omega
    · have h2 := two_mul_isingEnergy_eq_card_pairs star3Graph σ₁
      have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          star3Graph.Adj p.1 p.2 ∧ σ₁ p.1 ≠ σ₁ p.2).card = 2 := by decide
      omega
    · have h2 := two_mul_isingEnergy_eq_card_pairs star3Graph σ₂
      have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          star3Graph.Adj p.1 p.2 ∧ σ₂ p.1 ≠ σ₂ p.2).card = 4 := by decide
      omega
    · have h2 := two_mul_isingEnergy_eq_card_pairs star3Graph σ₃
      have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          star3Graph.Adj p.1 p.2 ∧ σ₃ p.1 ≠ σ₃ p.2).card = 2 := by decide
      omega
    · rw [isingEnergy_ones]; omega
  · refine le_isingEnergyBarrier_of_cut_bound star3Graph (m := 2) (by decide) fun σ hσ ↦ ?_
    have h2 := two_mul_isingEnergy_eq_card_pairs star3Graph σ
    have hcard : 4 ≤ (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        star3Graph.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).card := by
      have hsub : ∀ i : Fin 4, σ i = 0 ∨ σ i = 1 := fun i ↦ zmod2_cases_ising (σ i)
      rcases hsub 0 with h0 | h0 <;> rcases hsub 1 with h1 | h1 <;>
        rcases hsub 2 with h2' | h2' <;> rcases hsub 3 with h3 | h3
      all_goals
        have hfun : σ = fun i : Fin 4 ↦ match i.val with
            | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | _ => σ 3 := by
          ext i; fin_cases i <;> rfl
        rw [hfun, h0, h1, h2', h3] at hσ ⊢
        first | (exfalso; revert hσ; decide) | decide
    omega

/-- Two-dimensional $N \times N$ square grid graph $P_N \square P_N$ (`main.tex:138`). -/
def grid2DGraph (N : ℕ) : SimpleGraph (Fin N × Fin N) where
  Adj u v :=
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
    · exact .inl ⟨h2.symm, .inr h1⟩
    · exact .inl ⟨h2.symm, .inl h1⟩
    · exact .inr ⟨h1.symm, .inr h2⟩
    · exact .inr ⟨h1.symm, .inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

theorem grid2DGraph_adj_iff {N : ℕ} (u v : Fin N × Fin N) :
    (grid2DGraph N).Adj u v ↔
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := Iff.rfl

instance instDecidableRelGrid2DGraph (N : ℕ) : DecidableRel (grid2DGraph N).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))))

private lemma exists_adj_diff_fin {N : ℕ} (f : Fin N → ZMod 2)
    {a b : Fin N} (hab : f a ≠ f b) :
    ∃ k : Fin N, ∃ hk : k.val + 1 < N, f k ≠ f ⟨k.val + 1, hk⟩ := by
  by_contra hall
  push Not at hall
  have hconst : ∀ n (hn : n < N), f ⟨n, hn⟩ = f ⟨0, by omega⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      exact (hall ⟨n, hn'⟩ hn).symm.trans (ih hn')
  exact hab ((hconst a.val a.isLt).trans (hconst b.val b.isLt).symm)

/-- Helper: building a lexicographic single-spin-flip Ising path from any bijection
`e : V ≃ Fin n`. -/
private lemma exists_lex_isingPath {V : Type*} [Fintype V] {n : ℕ} (e : V ≃ Fin n) :
    let σ : ℕ → (V → ZMod 2) := fun k v ↦ if (e v).val < k then 1 else 0
    IsIsingPath ((List.range (n + 1)).map σ) := by
  intro σ
  have hne : ((List.range (n + 1)).map σ) ≠ [] := by simp
  have hhead : ((List.range (n + 1)).map σ).head? = some 0 := by
    rw [List.range_succ_eq_map, List.map_cons, List.head?_cons]
    congr 1
  have hlast : ((List.range (n + 1)).map σ).getLast? = some (fun _ ↦ 1) := by
    rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton]
    simp only [Option.map_some, Option.some.injEq]
    ext v; simp [σ, (e v).isLt]
  have hchain : ((List.range (n + 1)).map σ).IsChain IsSingleBitStep := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, isSingleBitStep_iff, hammingDist]
    have hi_lt : i < n := by omega
    have hsub : (Finset.univ.filter fun v : V ↦ σ i v ≠ σ (i + 1) v) ⊆ {e.symm ⟨i, hi_lt⟩} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, σ] at hv ⊢
      have hev : (e v).val = i := by
        by_contra hne'
        apply hv
        by_cases hlt : (e v).val < i
        · have hlt' : (e v).val < i + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (e v).val < i + 1 := by omega
          simp [hlt, hlt']
      exact e.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hev)
    have hle := Finset.card_le_card hsub
    simpa using hle
  exact ⟨isBinaryPath_iff.mpr ⟨hne, hhead, hchain⟩, hlast⟩

/-- Lower bound for the 2D grid cut at `|S| = ⌊N^2 / 2⌋`: every balanced subset of `Fin N × Fin N`
has edge boundary at least `N` (`main.tex:138`). -/
theorem grid2D_cut_ge {N : ℕ} (hN : 2 ≤ N) (σ : Fin N × Fin N → ZMod 2)
    (hbal : hammingNorm σ = N * N / 2) :
    N ≤ isingEnergy (grid2DGraph N) σ := by
  classical
  let mixRow := Finset.univ.filter fun y : Fin N ↦
    ∃ x₁ x₂ : Fin N, σ (x₁, y) ≠ σ (x₂, y)
  let fullRow := Finset.univ.filter fun y : Fin N ↦ ∀ x : Fin N, σ (x, y) = 1
  let emptyRow := Finset.univ.filter fun y : Fin N ↦ ∀ x : Fin N, σ (x, y) = 0
  let mixCol := Finset.univ.filter fun x : Fin N ↦
    ∃ y₁ y₂ : Fin N, σ (x, y₁) ≠ σ (x, y₂)
  let fullCol := Finset.univ.filter fun x : Fin N ↦ ∀ y : Fin N, σ (x, y) = 1
  let emptyCol := Finset.univ.filter fun x : Fin N ↦ ∀ y : Fin N, σ (x, y) = 0
  have hrow_step : ∀ y ∈ mixRow, ∃ x : Fin N, ∃ hx : x.val + 1 < N,
      σ (x, y) ≠ σ (⟨x.val + 1, hx⟩, y) := fun y hy ↦ by
    obtain ⟨x₁, x₂, hne⟩ := (Finset.mem_filter.mp hy).2
    exact exists_adj_diff_fin (fun x ↦ σ (x, y)) hne
  have hcol_step : ∀ x ∈ mixCol, ∃ y : Fin N, ∃ hy : y.val + 1 < N,
      σ (x, y) ≠ σ (x, ⟨y.val + 1, hy⟩) := fun x hx ↦ by
    obtain ⟨y₁, y₂, hne⟩ := (Finset.mem_filter.mp hx).2
    exact exists_adj_diff_fin (fun y ↦ σ (x, y)) hne
  let P := Finset.univ.filter fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦
    (grid2DGraph N).Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2
  have hmix_le : mixRow.card + mixCol.card ≤ isingEnergy (grid2DGraph N) σ := by
    have h2 := two_mul_isingEnergy_eq_card_pairs (grid2DGraph N) σ
    let fRow : mixRow → (Fin N × Fin N) × (Fin N × Fin N) := fun ⟨y, hy⟩ ↦
      let x := (hrow_step y hy).choose
      let hx := (hrow_step y hy).choose_spec.choose
      ((x, y), (⟨x.val + 1, hx⟩, y))
    let fCol : mixCol → (Fin N × Fin N) × (Fin N × Fin N) := fun ⟨x, hx⟩ ↦
      let y := (hcol_step x hx).choose
      let hy := (hcol_step x hx).choose_spec.choose
      ((x, y), (x, ⟨y.val + 1, hy⟩))
    let mapFn : (mixRow ⊕ mixCol) × Bool → (Fin N × Fin N) × (Fin N × Fin N) := fun
      | (.inl r, false) => fRow r
      | (.inl r, true) => (fRow r).swap
      | (.inr c, false) => fCol c
      | (.inr c, true) => (fCol c).swap
    have hmem : ∀ z, mapFn z ∈ P := by
      rintro ⟨⟨y, hy⟩ | ⟨x, hx⟩, b⟩
      · have hspec := (hrow_step y hy).choose_spec.choose_spec
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨rfl, .inl rfl⟩, hspec⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨rfl, .inr rfl⟩, hspec.symm⟩
      · have hspec := (hcol_step x hx).choose_spec.choose_spec
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨rfl, .inl rfl⟩, hspec⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨rfl, .inr rfl⟩, hspec.symm⟩
    have hinj : Function.Injective mapFn := by
      rintro ⟨r₁ | c₁, b₁⟩ ⟨r₂ | c₂, b₂⟩ h
      · cases b₁ <;> cases b₂
        · have hy : r₁.1 = r₂.1 := congrArg (fun p ↦ p.1.2) h
          simp [Subtype.ext hy]
        · exfalso
          have h1 := congrArg (fun p ↦ p.1.1.val) h
          have h2 := congrArg (fun p ↦ p.2.1.val) h
          dsimp [mapFn, fRow] at h1 h2; omega
        · exfalso
          have h1 := congrArg (fun p ↦ p.1.1.val) h
          have h2 := congrArg (fun p ↦ p.2.1.val) h
          dsimp [mapFn, fRow] at h1 h2; omega
        · have hy : r₁.1 = r₂.1 := congrArg (fun p ↦ p.1.2) h
          simp [Subtype.ext hy]
      · exfalso
        cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p ↦ p.1.1.val) h;
           have h2 := congrArg (fun p ↦ p.2.1.val) h;
           dsimp [mapFn, fRow, fCol] at h1 h2; omega)
      · exfalso
        cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p ↦ p.1.1.val) h;
           have h2 := congrArg (fun p ↦ p.2.1.val) h;
           dsimp [mapFn, fRow, fCol] at h1 h2; omega)
      · cases b₁ <;> cases b₂
        · have hx : c₁.1 = c₂.1 := congrArg (fun p ↦ p.1.1) h
          simp [Subtype.ext hx]
        · exfalso
          have h1 := congrArg (fun p ↦ p.1.2.val) h
          have h2 := congrArg (fun p ↦ p.2.2.val) h
          dsimp [mapFn, fCol] at h1 h2; omega
        · exfalso
          have h1 := congrArg (fun p ↦ p.1.2.val) h
          have h2 := congrArg (fun p ↦ p.2.2.val) h
          dsimp [mapFn, fCol] at h1 h2; omega
        · have hx : c₁.1 = c₂.1 := congrArg (fun p ↦ p.1.1) h
          simp [Subtype.ext hx]
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) mapFn (fun z _ ↦ hmem z)
      (fun a _ b _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_bool] at hcard
    change 2 * isingEnergy (grid2DGraph N) σ = P.card at h2
    omega
  suffices hN_le : N ≤ mixRow.card + mixCol.card by exact hN_le.trans hmix_le
  -- Check if any full row and empty row coexist, or full col and empty col coexist.
  by_cases hfeR : fullRow.Nonempty ∧ emptyRow.Nonempty
  · obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := hfeR
    have hall : mixCol = Finset.univ := by
      ext x; simp only [mixCol, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨y₁, y₂, ?_⟩
      rw [(Finset.mem_filter.mp hy₁).2 x, (Finset.mem_filter.mp hy₂).2 x]
      exact one_ne_zero
    rw [hall, Finset.card_univ, Fintype.card_fin]; omega
  · by_cases hfeC : fullCol.Nonempty ∧ emptyCol.Nonempty
    · obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hfeC
      have hall : mixRow = Finset.univ := by
        ext y; simp only [mixRow, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨x₁, x₂, ?_⟩
        rw [(Finset.mem_filter.mp hx₁).2 y, (Finset.mem_filter.mp hx₂).2 y]
        exact one_ne_zero
      rw [hall, Finset.card_univ, Fintype.card_fin]; omega
    · -- Neither rows nor cols have both a full and an empty line.
      -- Also a full row cannot coexist with an empty col, and an empty row cannot coexist with
      -- a full col. Hence either `(fullRow = ∅ ∧ fullCol = ∅)` or `(emptyRow = ∅ ∧ emptyCol = ∅)`.
      have hdisj_fr_ec : ¬ (fullRow.Nonempty ∧ emptyCol.Nonempty) := by
        rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        have h1 := (Finset.mem_filter.mp hy).2 x
        have h0 := (Finset.mem_filter.mp hx).2 y
        rw [h1] at h0; exact one_ne_zero h0
      have hdisj_er_fc : ¬ (emptyRow.Nonempty ∧ fullCol.Nonempty) := by
        rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        have h0 := (Finset.mem_filter.mp hy).2 x
        have h1 := (Finset.mem_filter.mp hx).2 y
        rw [h1] at h0; exact one_ne_zero h0
      have hcases : (fullRow = ∅ ∧ fullCol = ∅) ∨ (emptyRow = ∅ ∧ emptyCol = ∅) := by
        by_cases hfr : fullRow.Nonempty
        · right
          have her : emptyRow = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hfeR ⟨hfr, h⟩
          have hec : emptyCol = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hdisj_fr_ec ⟨hfr, h⟩
          exact ⟨her, hec⟩
        · by_cases hfc : fullCol.Nonempty
          · right
            have her : emptyRow = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hdisj_er_fc ⟨h, hfc⟩
            have hec : emptyCol = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hfeC ⟨hfc, h⟩
            exact ⟨her, hec⟩
          · exact .inl ⟨Finset.not_nonempty_iff_eq_empty.mp hfr,
              Finset.not_nonempty_iff_eq_empty.mp hfc⟩
      -- Arithmetic lemma: `a + b < N` implies `a * b < N * N / 2` for `N ≥ 2`.
      have hprod_lt : ∀ a b : ℕ, a + b < N → a * b < N * N / 2 := by
        intro a b hab
        have h1 : 4 * (a * b) ≤ (a + b) * (a + b) := by
          zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
        have h2 : (a + b) * (a + b) ≤ (N - 1) * (N - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : (N - 1) * (N - 1) + 4 ≤ 2 * (N * N) := by
          have : 1 ≤ N := by omega
          zify [this]
          nlinarith
        omega
      by_contra hlt
      push Not at hlt
      have hbound := hprod_lt mixRow.card mixCol.card hlt
      rcases hcases with ⟨hfr0, hfc0⟩ | ⟨her0, hec0⟩
      · -- Every `1`-entry lies in `mixCol ×ˢ mixRow`.
        have hsub : (Finset.univ.filter fun p : Fin N × Fin N ↦ σ p ≠ 0) ⊆ mixCol ×ˢ mixRow := by
          intro ⟨x, y⟩ hp
          have h1 : σ (x, y) = 1 := (zmod2_cases_ising _).resolve_left (Finset.mem_filter.mp hp).2
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot; push Not at hnot
            have hfc : x ∈ fullCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun y' ↦ (hnot y' y).trans h1⟩
            rw [hfc0] at hfc; exact Finset.notMem_empty x hfc
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot; push Not at hnot
            have hfr : y ∈ fullRow := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun x' ↦ (hnot x' x).trans h1⟩
            rw [hfr0] at hfr; exact Finset.notMem_empty y hfr
        have hle := Finset.card_le_card hsub
        rw [Finset.card_product] at hle
        change hammingNorm σ ≤ mixCol.card * mixRow.card at hle
        rw [hbal, Nat.mul_comm mixCol.card mixRow.card] at hle
        omega
      · -- Every `0`-entry lies in `mixCol ×ˢ mixRow`.
        have hsub : (Finset.univ.filter fun p : Fin N × Fin N ↦ σ p = 0) ⊆ mixCol ×ˢ mixRow := by
          intro ⟨x, y⟩ hp
          have h0 : σ (x, y) = 0 := (Finset.mem_filter.mp hp).2
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot; push Not at hnot
            have hec : x ∈ emptyCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun y' ↦ (hnot y' y).trans h0⟩
            rw [hec0] at hec; exact Finset.notMem_empty x hec
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot; push Not at hnot
            have her : y ∈ emptyRow := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun x' ↦ (hnot x' x).trans h0⟩
            rw [her0] at her; exact Finset.notMem_empty y her
        have hle := Finset.card_le_card hsub
        rw [Finset.card_product, Nat.mul_comm mixCol.card mixRow.card] at hle
        have hcomp : (Finset.univ.filter fun p : Fin N × Fin N ↦ σ p = 0).card +
            hammingNorm σ = N * N := by
          rw [hammingNorm]
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
            Finset (Fin N × Fin N))) (p := fun p ↦ σ p = 0)
          simpa using h
        rw [hbal] at hcomp
        omega

/-- Exact 2D square-grid Ising energy barrier bounds (`main.tex:138`):
for $N \ge 2$, $N \le \Delta_{\mathrm{Ising}}(P_N \square P_N) \le N + 1$. -/
theorem isingEnergyBarrier_grid2DGraph_bounds {N : ℕ} (hN : 2 ≤ N) :
    N ≤ isingEnergyBarrier (grid2DGraph N) ∧ isingEnergyBarrier (grid2DGraph N) ≤ N + 1 := by
  classical
  constructor
  · refine le_isingEnergyBarrier_of_cut_bound (grid2DGraph N) (m := N * N / 2) ?_
      (grid2D_cut_ge hN)
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.div_le_self (N * N) 2
  · -- Upper bound via lexicographic row-major sweep `e(x, y) = x + N * y`.
    let e : Fin N × Fin N ≃ Fin (N * N) :=
      { toFun := fun p ↦ ⟨p.1.val + N * p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
        invFun := fun i ↦ (⟨i.val % N, Nat.mod_lt _ (by omega)⟩,
          ⟨i.val / N, Nat.div_lt_of_lt_mul (by simp [i.isLt])⟩)
        left_inv := fun ⟨x, y⟩ ↦ by
          ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
          · simp [Nat.add_mul_div_left _ _ (by omega : 0 < N), Nat.div_eq_of_lt x.isLt]
        right_inv := fun i ↦ Fin.ext (by dsimp only; linarith [Nat.mod_add_div i.val N]) }
    let σ : ℕ → (Fin N × Fin N → ZMod 2) := fun k p ↦ if (e p).val < k then 1 else 0
    have hp : IsIsingPath ((List.range (N * N + 1)).map σ) := exists_lex_isingPath e
    refine isingEnergyBarrier_le_of_path (grid2DGraph N) hp fun τ hτ ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hτ
    have h2 := two_mul_isingEnergy_eq_card_pairs (grid2DGraph N) (σ k)
    -- Bound directed frustrated pairs `(u, v)` with `u < v` by `N + 1`:
    -- at most `N` vertical pairs (`y` increases by 1) and `1` horizontal pair (`x` increases).
    let P := Finset.univ.filter fun p : (Fin N × Fin N) × (Fin N × Fin N) ↦
      (grid2DGraph N).Adj p.1 p.2 ∧ σ k p.1 ≠ σ k p.2
    let P_lt := P.filter fun p ↦ (e p.1).val < (e p.2).val
    let P_gt := P.filter fun p ↦ (e p.2).val < (e p.1).val
    have hP_part : P.card = P_lt.card + P_gt.card := by
      have hdisj : Disjoint P_lt P_gt :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          have a := (Finset.mem_filter.mp h1).2
          have b := (Finset.mem_filter.mp h2).2
          omega
      have hunion : P_lt ∪ P_gt = P := by
        ext p
        simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1.ne
          have hval_ne : (e p.1).val ≠ (e p.2).val := fun hv ↦ hne (e.injective (Fin.ext hv))
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · exact .inl ⟨hp, hlt⟩
          · exact .inr ⟨hp, hgt⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsym : P_gt.card = P_lt.card := by
      refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        obtain ⟨hpP, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hadj, hne⟩ := Finset.mem_filter.mp hpP
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hne.symm⟩,
          hlt⟩
      · intro _ _ _ _ h; exact Prod.swap_injective h
      · intro ⟨u, v⟩ hp
        obtain ⟨hpP, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hadj, hne⟩ := Finset.mem_filter.mp hpP
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadj.symm, hne.symm⟩, hlt⟩, rfl⟩
    -- Inject `P_lt` into `Fin N ⊕ Unit`: vertical edges map to `inl x`, horizontal to `inr ()`.
    let tag : (Fin N × Fin N) × (Fin N × Fin N) → Fin N ⊕ Unit := fun p ↦
      if p.1.1 = p.2.1 then .inl p.1.1 else .inr ()
    have hinj_tag : Set.InjOn tag (P_lt : Set _) := by
      intro p₁ hp₁ p₂ hp₂ htag
      obtain ⟨hp₁P, hlt₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hadj₁, hne₁⟩ := Finset.mem_filter.mp hp₁P
      obtain ⟨hp₂P, hlt₂⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨_, hadj₂, hne₂⟩ := Finset.mem_filter.mp hp₂P
      have hcross : ∀ p : (Fin N × Fin N) × (Fin N × Fin N),
          (e p.1).val < (e p.2).val → σ k p.1 ≠ σ k p.2 →
          (e p.1).val < k ∧ k ≤ (e p.2).val := by
        intro p hlt hne
        dsimp [σ] at hne
        by_cases h1 : (e p.1).val < k
        · by_cases h2 : (e p.2).val < k
          · exfalso; exact hne (by simp [h1, h2])
          · exact ⟨h1, by omega⟩
        · exfalso
          have h2 : ¬ (e p.2).val < k := by omega
          exact hne (by simp [h1, h2])
      have hc₁ := hcross p₁ hlt₁ hne₁
      have hc₂ := hcross p₂ hlt₂ hne₂
      dsimp [tag] at htag
      by_cases hv1 : p₁.1.1 = p₁.2.1 <;> by_cases hv2 : p₂.1.1 = p₂.2.1
      · rw [ite_true_eq hv1, ite_true_eq hv2] at htag
        have hxeq : p₁.1.1 = p₂.1.1 := Sum.inl.inj htag
        -- Both are vertical: `p.1.1 = p.2.1`, `p.2.2 = p.1.2 + 1`.
        have hy1 : p₁.1.2.val + 1 = p₁.2.2.val := by
          rcases hadj₁ with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩
          · omega
          · omega
          · exact h2
          · exfalso; dsimp [e] at hlt₁; rw [hv1] at hlt₁; nlinarith
        have hy2 : p₂.1.2.val + 1 = p₂.2.2.val := by
          rcases hadj₂ with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩
          · omega
          · omega
          · exact h2
          · exfalso; dsimp [e] at hlt₂; rw [hv2] at hlt₂; nlinarith
        have hy_eq : p₁.1.2.val = p₂.1.2.val := by
          dsimp [e] at hc₁ hc₂
          rw [← hv1, ← hy1, hxeq] at hc₁
          rw [← hv2, ← hy2] at hc₂
          nlinarith
        have hp1_eq : p₁.1 = p₂.1 := Prod.ext hxeq (Fin.ext hy_eq)
        have hp2_eq : p₁.2 = p₂.2 := Prod.ext (hv1.symm.trans (hxeq.trans hv2))
          (Fin.ext (by omega))
        exact Prod.ext hp1_eq hp2_eq
      · rw [ite_true_eq hv1, ite_false_eq hv2] at htag; exact absurd htag (by simp)
      · rw [ite_false_eq hv1, ite_true_eq hv2] at htag; exact absurd htag (by simp)
      · -- Both are horizontal: `p.1.2 = p.2.2`, `p.2.1 = p.1.1 + 1`, so `e p.2 = e p.1 + 1`,
        -- forcing `(e p.1).val = k - 1` uniquely!
        have hx1 : p₁.1.2 = p₁.2.2 ∧ p₁.1.1.val + 1 = p₁.2.1.val := by
          rcases hadj₁ with ⟨h2, h1 | h1⟩ | ⟨h1, _⟩
          · exact ⟨h2, h1⟩
          · exfalso; dsimp [e] at hlt₁; rw [h2] at hlt₁; omega
          · exact (hv1 h1).elim
        have hx2 : p₂.1.2 = p₂.2.2 ∧ p₂.1.1.val + 1 = p₂.2.1.val := by
          rcases hadj₂ with ⟨h2, h1 | h1⟩ | ⟨h1, _⟩
          · exact ⟨h2, h1⟩
          · exfalso; dsimp [e] at hlt₂; rw [h2] at hlt₂; omega
          · exact (hv2 h1).elim
        have he1 : (e p₁.2).val = (e p₁.1).val + 1 := by
          dsimp [e]; rw [← hx1.1, ← hx1.2]; omega
        have he2 : (e p₂.2).val = (e p₂.1).val + 1 := by
          dsimp [e]; rw [← hx2.1, ← hx2.2]; omega
        have heq1 : (e p₁.1).val = (e p₂.1).val := by omega
        have hp1_eq : p₁.1 = p₂.1 := e.injective (Fin.ext heq1)
        have hp2_eq : p₁.2 = p₂.2 := Prod.ext (Fin.ext (by
          have := congrArg (fun p : Fin N × Fin N ↦ p.1.val) hp1_eq; omega))
          (hx1.1.symm.trans ((congrArg Prod.snd hp1_eq).trans hx2.1))
        exact Prod.ext hp1_eq hp2_eq
    have hcard_lt : P_lt.card ≤ N + 1 := by
      have h := Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) hinj_tag
      simpa using h
    change 2 * isingEnergy (grid2DGraph N) (σ k) = P.card at h2
    omega

/-- Three-dimensional $R \times R \times R$ cubic grid graph $P_R \square P_R \square P_R$
(`main.tex:134-136`). -/
def grid3DGraph (R : ℕ) : SimpleGraph (Fin R × Fin R × Fin R) where
  Adj u v :=
    (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val)) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h2, h3, h1 | h1⟩ | ⟨h1, h3, h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩
    · exact .inl ⟨h2.symm, h3.symm, .inr h1⟩
    · exact .inl ⟨h2.symm, h3.symm, .inl h1⟩
    · exact .inr (.inl ⟨h1.symm, h3.symm, .inr h2⟩)
    · exact .inr (.inl ⟨h1.symm, h3.symm, .inl h2⟩)
    · exact .inr (.inr ⟨h1.symm, h2.symm, .inr h3⟩)
    · exact .inr (.inr ⟨h1.symm, h2.symm, .inl h3⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h1 | h1⟩ | ⟨_, _, h2 | h2⟩ | ⟨_, _, h3 | h3⟩ <;> omega⟩

theorem grid3DGraph_adj_iff {R : ℕ} (u v : Fin R × Fin R × Fin R) :
    (grid3DGraph R).Adj u v ↔
      (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
      (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val)) ∨
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val)) :=
  Iff.rfl

instance instDecidableRelGrid3DGraph (R : ℕ) : DecidableRel (grid3DGraph R).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val)) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val))))

/-- Lower bound for the 3D cubic-grid cut at `|S| = ⌊R^3 / 2⌋` via 3-hop canonical paths:
$4 \cdot \mathrm{isingEnergy}(G_R, \sigma) \ge R^2$ for all $R \ge 2$ (`main.tex:136`). -/
theorem grid3D_cut_ge {R : ℕ} (hR : 2 ≤ R) (σ : Fin R × Fin R × Fin R → ZMod 2)
    (hbal : hammingNorm σ = R * R * R / 2) :
    R ^ 2 ≤ 4 * isingEnergy (grid3DGraph R) σ := by
  classical
  let mixX := Finset.univ.filter fun yz : Fin R × Fin R ↦
    ∃ x₁ x₂ : Fin R, σ (x₁, yz.1, yz.2) ≠ σ (x₂, yz.1, yz.2)
  let mixY := Finset.univ.filter fun xz : Fin R × Fin R ↦
    ∃ y₁ y₂ : Fin R, σ (xz.1, y₁, xz.2) ≠ σ (xz.1, y₂, xz.2)
  let mixZ := Finset.univ.filter fun xy : Fin R × Fin R ↦
    ∃ z₁ z₂ : Fin R, σ (xy.1, xy.2, z₁) ≠ σ (xy.1, xy.2, z₂)
  have hx_step : ∀ yz ∈ mixX, ∃ x : Fin R, ∃ hx : x.val + 1 < R,
      σ (x, yz.1, yz.2) ≠ σ (⟨x.val + 1, hx⟩, yz.1, yz.2) := fun yz h ↦ by
    obtain ⟨x₁, x₂, hne⟩ := (Finset.mem_filter.mp h).2
    exact exists_adj_diff_fin (fun x ↦ σ (x, yz.1, yz.2)) hne
  have hy_step : ∀ xz ∈ mixY, ∃ y : Fin R, ∃ hy : y.val + 1 < R,
      σ (xz.1, y, xz.2) ≠ σ (xz.1, ⟨y.val + 1, hy⟩, xz.2) := fun xz h ↦ by
    obtain ⟨y₁, y₂, hne⟩ := (Finset.mem_filter.mp h).2
    exact exists_adj_diff_fin (fun y ↦ σ (xz.1, y, xz.2)) hne
  have hz_step : ∀ xy ∈ mixZ, ∃ z : Fin R, ∃ hz : z.val + 1 < R,
      σ (xy.1, xy.2, z) ≠ σ (xy.1, xy.2, ⟨z.val + 1, hz⟩) := fun xy h ↦ by
    obtain ⟨z₁, z₂, hne⟩ := (Finset.mem_filter.mp h).2
    exact exists_adj_diff_fin (fun z ↦ σ (xy.1, xy.2, z)) hne
  let V3 := Fin R × Fin R × Fin R
  let P := Finset.univ.filter fun p : V3 × V3 ↦ (grid3DGraph R).Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2
  have hmix_le : mixX.card + mixY.card + mixZ.card ≤ isingEnergy (grid3DGraph R) σ := by
    have h2 := two_mul_isingEnergy_eq_card_pairs (grid3DGraph R) σ
    let fX : mixX → V3 × V3 := fun ⟨yz, h⟩ ↦
      let x := (hx_step yz h).choose
      let hx := (hx_step yz h).choose_spec.choose
      ((x, yz.1, yz.2), (⟨x.val + 1, hx⟩, yz.1, yz.2))
    let fY : mixY → V3 × V3 := fun ⟨xz, h⟩ ↦
      let y := (hy_step xz h).choose
      let hy := (hy_step xz h).choose_spec.choose
      ((xz.1, y, xz.2), (xz.1, ⟨y.val + 1, hy⟩, xz.2))
    let fZ : mixZ → V3 × V3 := fun ⟨xy, h⟩ ↦
      let z := (hz_step xy h).choose
      let hz := (hz_step xy h).choose_spec.choose
      ((xy.1, xy.2, z), (xy.1, xy.2, ⟨z.val + 1, hz⟩))
    let mapFn : ((mixX ⊕ mixY) ⊕ mixZ) × Bool → V3 × V3 := fun
      | (.inl (.inl a), false) => fX a
      | (.inl (.inl a), true) => (fX a).swap
      | (.inl (.inr a), false) => fY a
      | (.inl (.inr a), true) => (fY a).swap
      | (.inr a, false) => fZ a
      | (.inr a, true) => (fZ a).swap
    have hmem : ∀ z, mapFn z ∈ P := by
      rintro ⟨(⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩, b⟩
      · have hs := (hx_step a ha).choose_spec.choose_spec
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨rfl, rfl, .inl rfl⟩, hs⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨rfl, rfl, .inr rfl⟩, hs.symm⟩
      · have hs := (hy_step a ha).choose_spec.choose_spec
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (.inl ⟨rfl, rfl, .inl rfl⟩), hs⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (.inl ⟨rfl, rfl, .inr rfl⟩), hs.symm⟩
      · have hs := (hz_step a ha).choose_spec.choose_spec
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (.inr ⟨rfl, rfl, .inl rfl⟩), hs⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (.inr ⟨rfl, rfl, .inr rfl⟩), hs.symm⟩
    have hinj : Function.Injective mapFn := by
      rintro ⟨(a₁ | a₁) | a₁, b₁⟩ ⟨(a₂ | a₂) | a₂, b₂⟩ h
      · cases b₁ <;> cases b₂
        · have hy := congrArg (fun p : V3 × V3 ↦ p.1.2.1) h
          have hz := congrArg (fun p : V3 × V3 ↦ p.1.2.2) h
          simp [Subtype.ext (Prod.ext hy hz)]
        · exfalso; have h1 := congrArg (fun p : V3 × V3 ↦ p.1.1.val) h
          have h2 := congrArg (fun p : V3 × V3 ↦ p.2.1.val) h
          dsimp [mapFn, fX] at h1 h2; omega
        · exfalso; have h1 := congrArg (fun p : V3 × V3 ↦ p.1.1.val) h
          have h2 := congrArg (fun p : V3 × V3 ↦ p.2.1.val) h
          dsimp [mapFn, fX] at h1 h2; omega
        · have hy := congrArg (fun p : V3 × V3 ↦ p.1.2.1) h
          have hz := congrArg (fun p : V3 × V3 ↦ p.1.2.2) h
          simp [Subtype.ext (Prod.ext hy hz)]
      · exfalso; cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p : V3 × V3 ↦ p.1.1.val) h;
           have h2 := congrArg (fun p : V3 × V3 ↦ p.2.1.val) h;
           dsimp [mapFn, fX, fY] at h1 h2; omega)
      · exfalso; cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p : V3 × V3 ↦ p.1.1.val) h;
           have h2 := congrArg (fun p : V3 × V3 ↦ p.2.1.val) h;
           dsimp [mapFn, fX, fZ] at h1 h2; omega)
      · exfalso; cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p : V3 × V3 ↦ p.1.1.val) h;
           have h2 := congrArg (fun p : V3 × V3 ↦ p.2.1.val) h;
           dsimp [mapFn, fX, fY] at h1 h2; omega)
      · cases b₁ <;> cases b₂
        · have hx := congrArg (fun p : V3 × V3 ↦ p.1.1) h
          have hz := congrArg (fun p : V3 × V3 ↦ p.1.2.2) h
          simp [Subtype.ext (Prod.ext hx hz)]
        · exfalso; have h1 := congrArg (fun p : V3 × V3 ↦ p.1.2.1.val) h
          have h2 := congrArg (fun p : V3 × V3 ↦ p.2.2.1.val) h
          dsimp [mapFn, fY] at h1 h2; omega
        · exfalso; have h1 := congrArg (fun p : V3 × V3 ↦ p.1.2.1.val) h
          have h2 := congrArg (fun p : V3 × V3 ↦ p.2.2.1.val) h
          dsimp [mapFn, fY] at h1 h2; omega
        · have hx := congrArg (fun p : V3 × V3 ↦ p.1.1) h
          have hz := congrArg (fun p : V3 × V3 ↦ p.1.2.2) h
          simp [Subtype.ext (Prod.ext hx hz)]
      · exfalso; cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p : V3 × V3 ↦ p.1.2.1.val) h;
           have h2 := congrArg (fun p : V3 × V3 ↦ p.2.2.1.val) h;
           dsimp [mapFn, fY, fZ] at h1 h2; omega)
      · exfalso; cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p : V3 × V3 ↦ p.1.1.val) h;
           have h2 := congrArg (fun p : V3 × V3 ↦ p.2.1.val) h;
           dsimp [mapFn, fX, fZ] at h1 h2; omega)
      · exfalso; cases b₁ <;> cases b₂ <;>
          (have h1 := congrArg (fun p : V3 × V3 ↦ p.1.2.1.val) h;
           have h2 := congrArg (fun p : V3 × V3 ↦ p.2.2.1.val) h;
           dsimp [mapFn, fY, fZ] at h1 h2; omega)
      · cases b₁ <;> cases b₂
        · have hx := congrArg (fun p : V3 × V3 ↦ p.1.1) h
          have hy := congrArg (fun p : V3 × V3 ↦ p.1.2.1) h
          simp [Subtype.ext (Prod.ext hx hy)]
        · exfalso; have h1 := congrArg (fun p : V3 × V3 ↦ p.1.2.2.val) h
          have h2 := congrArg (fun p : V3 × V3 ↦ p.2.2.2.val) h
          dsimp [mapFn, fZ] at h1 h2; omega
        · exfalso; have h1 := congrArg (fun p : V3 × V3 ↦ p.1.2.2.val) h
          have h2 := congrArg (fun p : V3 × V3 ↦ p.2.2.2.val) h
          dsimp [mapFn, fZ] at h1 h2; omega
        · have hx := congrArg (fun p : V3 × V3 ↦ p.1.1) h
          have hy := congrArg (fun p : V3 × V3 ↦ p.1.2.1) h
          simp [Subtype.ext (Prod.ext hx hy)]
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) mapFn (fun z _ ↦ hmem z)
      (fun a _ b _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_bool] at hcard
    change 2 * isingEnergy (grid3DGraph R) σ = P.card at h2
    omega
  -- Canonical 3-hop path counting on `S ×ˢ Sᶜ`:
  let S := Finset.univ.filter fun v : V3 ↦ σ v ≠ 0
  let Sc := Finset.univ.filter fun v : V3 ↦ σ v = 0
  let Bx := Finset.univ.filter fun pq : V3 × V3 ↦ (pq.1.2.1, pq.1.2.2) ∈ mixX
  let By := Finset.univ.filter fun pq : V3 × V3 ↦ (pq.2.1, pq.1.2.2) ∈ mixY
  let Bz := Finset.univ.filter fun pq : V3 × V3 ↦ (pq.2.1, pq.2.2.1) ∈ mixZ
  have hcov : S ×ˢ Sc ⊆ Bx ∪ By ∪ Bz := by
    intro ⟨p, q⟩ hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have hsp : σ p ≠ 0 := (Finset.mem_filter.mp hp).2
    have hsq : σ q = 0 := (Finset.mem_filter.mp hq).2
    have hne : σ p ≠ σ q := fun h ↦ hsp (h.trans hsq)
    simp only [Bx, By, Bz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : σ p ≠ σ (q.1, p.2.1, p.2.2)
    · exact .inl (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, q.1, h1⟩⟩))
    · push Not at h1
      by_cases h2 : σ (q.1, p.2.1, p.2.2) ≠ σ (q.1, q.2.1, p.2.2)
      · exact .inl (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2.1, q.2.1, h2⟩⟩))
      · push Not at h2
        have h3 : σ (q.1, q.2.1, p.2.2) ≠ σ q := by rw [← h2, ← h1]; exact hne
        exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2.2, q.2.2, h3⟩⟩)
  have hcard_Bx : Bx.card = mixX.card * R ^ 4 := by
    let eX : {pq : V3 × V3 // pq ∈ Bx} ≃ mixX × (Fin R × Fin R × Fin R × Fin R) :=
      { toFun := fun ⟨⟨p, q⟩, h⟩ ↦
          (⟨(p.2.1, p.2.2), (Finset.mem_filter.mp h).2⟩, (p.1, q.1, q.2.1, q.2.2))
        invFun := fun ⟨⟨yz, hyz⟩, (p1, q1, q2, q3)⟩ ↦
          ⟨((p1, yz.1, yz.2), (q1, q2, q3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩⟩
        left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl }
    have h := Fintype.card_congr eX
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
    rw [h]; ring
  have hcard_By : By.card = mixY.card * R ^ 4 := by
    let eY : {pq : V3 × V3 // pq ∈ By} ≃ mixY × (Fin R × Fin R × Fin R × Fin R) :=
      { toFun := fun ⟨⟨p, q⟩, h⟩ ↦
          (⟨(q.1, p.2.2), (Finset.mem_filter.mp h).2⟩, (p.1, p.2.1, q.2.1, q.2.2))
        invFun := fun ⟨⟨xz, hxz⟩, (p1, p2, q2, q3)⟩ ↦
          ⟨((p1, p2, xz.2), (xz.1, q2, q3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩⟩
        left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl }
    have h := Fintype.card_congr eY
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
    rw [h]; ring
  have hcard_Bz : Bz.card = mixZ.card * R ^ 4 := by
    let eZ : {pq : V3 × V3 // pq ∈ Bz} ≃ mixZ × (Fin R × Fin R × Fin R × Fin R) :=
      { toFun := fun ⟨⟨p, q⟩, h⟩ ↦
          (⟨(q.1, q.2.1), (Finset.mem_filter.mp h).2⟩, (p.1, p.2.1, p.2.2, q.2.2))
        invFun := fun ⟨⟨xy, hxy⟩, (p1, p2, p3, q3)⟩ ↦
          ⟨((p1, p2, p3), (xy.1, xy.2, q3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
        left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl }
    have h := Fintype.card_congr eZ
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
    rw [h]; ring
  have hprod_le : S.card * Sc.card ≤ (mixX.card + mixY.card + mixZ.card) * R ^ 4 := by
    calc S.card * Sc.card
        = (S ×ˢ Sc).card := (Finset.card_product S Sc).symm
      _ ≤ (Bx ∪ By ∪ Bz).card := Finset.card_le_card hcov
      _ ≤ (Bx ∪ By).card + Bz.card := Finset.card_union_le _ _
      _ ≤ Bx.card + By.card + Bz.card := by linarith [Finset.card_union_le Bx By]
      _ = (mixX.card + mixY.card + mixZ.card) * R ^ 4 := by
            rw [hcard_Bx, hcard_By, hcard_Bz]; ring
  have hSc : S.card + Sc.card = R * R * R := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V3))
      (p := fun v ↦ σ v ≠ 0)
    simp only [not_ne_iff, Finset.card_univ, V3, Fintype.card_prod, Fintype.card_fin] at h
    change S.card + Sc.card = R * (R * R) at h
    linarith [mul_assoc R R R]
  have hS : S.card = R * R * R / 2 := hbal
  have h4S : R ^ 6 - 1 ≤ 4 * (S.card * Sc.card) := by
    set M := R * R * R
    have hM2 : M ^ 2 = R ^ 6 := by simp only [M]; ring
    have hq : S.card = M / 2 := hS
    have hr : Sc.card = M - M / 2 := by omega
    have hmul : 4 * ((M / 2) * (M - M / 2)) = M * M - (M % 2) ^ 2 := by
      have hdiv := Nat.div_add_mod M 2
      set q := M / 2
      rcases Nat.mod_two_eq_zero_or_one M with hm | hm
      · have h1 : M - q = q := by omega
        have h2 : M = 2 * q := by omega
        rw [hm, h1, h2]; simp only [sq, mul_zero, Nat.sub_zero]; ring
      · have h1 : M - q = q + 1 := by omega
        have h2 : M = 2 * q + 1 := by omega
        rw [hm, h1, h2]
        have hring : 4 * (q * (q + 1)) + 1 = (2 * q + 1) * (2 * q + 1) := by ring
        simp only [one_pow]; omega
    have hmod : (M % 2) ^ 2 ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one M with hm | hm <;> simp [hm]
    rw [hq, hr, hmul, ← hM2]
    have : M ^ 2 = M * M := by ring
    omega
  have hR4_gt1 : 1 < R ^ 4 := by
    have h2 : 2 ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hR 4
    omega
  have hfinal : R ^ 6 - 1 ≤ 4 * isingEnergy (grid3DGraph R) σ * R ^ 4 := by
    calc R ^ 6 - 1
        ≤ 4 * (S.card * Sc.card) := h4S
      _ ≤ 4 * ((mixX.card + mixY.card + mixZ.card) * R ^ 4) := Nat.mul_le_mul_left 4 hprod_le
      _ ≤ 4 * (isingEnergy (grid3DGraph R) σ * R ^ 4) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hmix_le)
      _ = 4 * isingEnergy (grid3DGraph R) σ * R ^ 4 := by ring
  by_contra hlt
  push Not at hlt
  have hle1 : 4 * isingEnergy (grid3DGraph R) σ + 1 ≤ R ^ 2 := by omega
  have hmul_le : (4 * isingEnergy (grid3DGraph R) σ + 1) * R ^ 4 ≤ R ^ 2 * R ^ 4 :=
    Nat.mul_le_mul_right (R ^ 4) hle1
  have hpow6 : R ^ 2 * R ^ 4 = R ^ 6 := by ring
  rw [hpow6, add_mul, one_mul] at hmul_le
  omega

private lemma grid3D_lex_step_energy_le {R : ℕ} (hR : 2 ≤ R)
    (e : (Fin R × Fin R × Fin R) ≃ Fin (R * R * R))
    (he_val : ∀ p : Fin R × Fin R × Fin R,
      (e p).val = p.1.val + R * p.2.1.val + R * R * p.2.2.val)
    (k : ℕ) :
    isingEnergy (grid3DGraph R) (fun p ↦ if (e p).val < k then 1 else 0) ≤ R ^ 2 + R + 1 := by
  classical
  let V3 := Fin R × Fin R × Fin R
  let σ : V3 → ZMod 2 := fun p ↦ if (e p).val < k then 1 else 0
  have h2 := two_mul_isingEnergy_eq_card_pairs (grid3DGraph R) σ
  let P := Finset.univ.filter fun p : V3 × V3 ↦ (grid3DGraph R).Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2
  let P_lt := P.filter fun p ↦ (e p.1).val < (e p.2).val
  let P_gt := P.filter fun p ↦ (e p.2).val < (e p.1).val
  have hP_part : P.card = P_lt.card + P_gt.card := by
    have hdisj : Disjoint P_lt P_gt :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hunion : P_lt ∪ P_gt = P := by
      ext p; simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1.ne
        have hval_ne : (e p.1).val ≠ (e p.2).val := fun hv ↦ hne (e.injective (Fin.ext hv))
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact .inl ⟨hp, hlt⟩
        · exact .inr ⟨hp, hgt⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsym : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpP, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hadj, hne⟩ := Finset.mem_filter.mp hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hne.symm⟩,
        hlt⟩
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro ⟨u, v⟩ hp
      obtain ⟨hpP, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hadj, hne⟩ := Finset.mem_filter.mp hpP
      exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hadj.symm, hne.symm⟩, hlt⟩, rfl⟩
  let tag : V3 × V3 → (Fin R × Fin R) ⊕ (Fin R ⊕ Unit) := fun p ↦
    if p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.1 then .inl (p.1.1, p.1.2.1)
    else if p.1.1 = p.2.1 ∧ p.1.2.2 = p.2.2.2 then .inr (.inl p.1.1)
    else .inr (.inr ())
  have hcross : ∀ p : V3 × V3, (e p.1).val < (e p.2).val → σ p.1 ≠ σ p.2 →
      (e p.1).val < k ∧ k ≤ (e p.2).val := by
    intro p hlt hne
    dsimp [σ] at hne
    by_cases h1 : (e p.1).val < k
    · by_cases h2 : (e p.2).val < k
      · rw [ite_true_eq h1, ite_true_eq h2] at hne; exact (hne rfl).elim
      · exact ⟨h1, by omega⟩
    · have h2 : ¬ (e p.2).val < k := by omega
      rw [ite_false_eq h1, ite_false_eq h2] at hne; exact (hne rfl).elim
  have hinj_tag : Set.InjOn tag (P_lt : Set _) := by
    intro p₁ hp₁ p₂ hp₂ htag
    obtain ⟨hp₁P, hlt₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hadj₁, hne₁⟩ := Finset.mem_filter.mp hp₁P
    obtain ⟨hp₂P, hlt₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨_, hadj₂, hne₂⟩ := Finset.mem_filter.mp hp₂P
    have hc₁ := hcross p₁ hlt₁ hne₁
    have hc₂ := hcross p₂ hlt₂ hne₂
    dsimp only [tag] at htag
    by_cases hz1 : p₁.1.1 = p₁.2.1 ∧ p₁.1.2.1 = p₁.2.2.1
    · by_cases hz2 : p₂.1.1 = p₂.2.1 ∧ p₂.1.2.1 = p₂.2.2.1
      · rw [ite_true_eq hz1, ite_true_eq hz2] at htag
        have hxy := Prod.mk.inj (Sum.inl.inj htag)
        have hd1 : p₁.1.2.2.val + 1 = p₁.2.2.2.val := by
          rcases hadj₁ with ⟨_, _, h1 | h1⟩ | ⟨_, _, h2 | h2⟩ | ⟨_, _, h3 | h3⟩
          · omega
          · omega
          · omega
          · omega
          · exact h3
          · exfalso; rw [he_val, he_val, hz1.1, hz1.2, ← h3] at hlt₁
            have : R * R * (p₁.2.2.2.val + 1) = R * R * p₁.2.2.2.val + R * R := by ring
            omega
        have hd2 : p₂.1.2.2.val + 1 = p₂.2.2.2.val := by
          rcases hadj₂ with ⟨_, _, h1 | h1⟩ | ⟨_, _, h2 | h2⟩ | ⟨_, _, h3 | h3⟩
          · omega
          · omega
          · omega
          · omega
          · exact h3
          · exfalso; rw [he_val, he_val, hz2.1, hz2.2, ← h3] at hlt₂
            have : R * R * (p₂.2.2.2.val + 1) = R * R * p₂.2.2.2.val + R * R := by ring
            omega
        have hzeq : p₁.1.2.2.val = p₂.1.2.2.val := by
          rw [he_val, he_val, ← hz1.1, ← hz1.2, ← hd1, hxy.1, hxy.2] at hc₁
          rw [he_val, he_val, ← hz2.1, ← hz2.2, ← hd2] at hc₂
          have hR2 : 0 < R * R := Nat.mul_pos (by omega) (by omega)
          have h1 : R * R * p₁.1.2.2.val < R * R * (p₂.1.2.2.val + 1) := by omega
          have h2 : R * R * p₂.1.2.2.val < R * R * (p₁.1.2.2.val + 1) := by omega
          have h1' := Nat.lt_of_mul_lt_mul_left h1
          have h2' := Nat.lt_of_mul_lt_mul_left h2
          omega
        have h1eq : p₁.1 = p₂.1 := Prod.ext hxy.1 (Prod.ext hxy.2 (Fin.ext hzeq))
        have h2eq : p₁.2 = p₂.2 := Prod.ext (hz1.1.symm.trans (hxy.1.trans hz2.1))
          (Prod.ext (hz1.2.symm.trans (hxy.2.trans hz2.2)) (Fin.ext (by omega)))
        exact Prod.ext h1eq h2eq
      · rw [ite_true_eq hz1, ite_false_eq hz2] at htag
        by_cases hy2 : p₂.1.1 = p₂.2.1 ∧ p₂.1.2.2 = p₂.2.2.2
        · rw [ite_true_eq hy2] at htag; cases htag
        · rw [ite_false_eq hy2] at htag; cases htag
    · by_cases hy1 : p₁.1.1 = p₁.2.1 ∧ p₁.1.2.2 = p₁.2.2.2
      · by_cases hz2 : p₂.1.1 = p₂.2.1 ∧ p₂.1.2.1 = p₂.2.2.1
        · rw [ite_false_eq hz1, ite_true_eq hy1, ite_true_eq hz2] at htag; cases htag
        · by_cases hy2 : p₂.1.1 = p₂.2.1 ∧ p₂.1.2.2 = p₂.2.2.2
          · rw [ite_false_eq hz1, ite_true_eq hy1, ite_false_eq hz2, ite_true_eq hy2] at htag
            have hxeq : p₁.1.1 = p₂.1.1 := Sum.inl.inj (Sum.inr.inj htag)
            have hd1 : p₁.1.2.1.val + 1 = p₁.2.2.1.val := by
              rcases hadj₁ with ⟨_, _, h1 | h1⟩ | ⟨_, _, h2 | h2⟩ | ⟨_, h2, _⟩
              · omega
              · omega
              · exact h2
              · exfalso; rw [he_val, he_val, hy1.1, hy1.2, ← h2] at hlt₁
                have : R * (p₁.2.2.1.val + 1) = R * p₁.2.2.1.val + R := by ring
                omega
              · exact (hz1 ⟨hy1.1, h2⟩).elim
            have hd2 : p₂.1.2.1.val + 1 = p₂.2.2.1.val := by
              rcases hadj₂ with ⟨_, _, h1 | h1⟩ | ⟨_, _, h2 | h2⟩ | ⟨_, h2, _⟩
              · omega
              · omega
              · exact h2
              · exfalso; rw [he_val, he_val, hy2.1, hy2.2, ← h2] at hlt₂
                have : R * (p₂.2.2.1.val + 1) = R * p₂.2.2.1.val + R := by ring
                omega
              · exact (hz2 ⟨hy2.1, h2⟩).elim
            have hyeq : p₁.1.2.1.val + R * p₁.1.2.2.val = p₂.1.2.1.val + R * p₂.1.2.2.val := by
              rw [he_val, he_val, ← hy1.1, ← hy1.2, ← hd1, hxeq] at hc₁
              rw [he_val, he_val, ← hy2.1, ← hy2.2, ← hd2] at hc₂
              set A := p₁.1.2.1.val + R * p₁.1.2.2.val
              set B := p₂.1.2.1.val + R * p₂.1.2.2.val
              have hA1 : p₂.1.1.val + R * A < k := by
                have : p₂.1.1.val + R * p₁.1.2.1.val + R * R * p₁.1.2.2.val =
                    p₂.1.1.val + R * A := by simp only [A]; ring
                omega
              have hA2 : k ≤ p₂.1.1.val + R * (A + 1) := by
                have : p₂.1.1.val + R * (p₁.1.2.1.val + 1) + R * R * p₁.1.2.2.val =
                    p₂.1.1.val + R * (A + 1) := by simp only [A]; ring
                omega
              have hB1 : p₂.1.1.val + R * B < k := by
                have : p₂.1.1.val + R * p₂.1.2.1.val + R * R * p₂.1.2.2.val =
                    p₂.1.1.val + R * B := by simp only [B]; ring
                omega
              have hB2 : k ≤ p₂.1.1.val + R * (B + 1) := by
                have : p₂.1.1.val + R * (p₂.1.2.1.val + 1) + R * R * p₂.1.2.2.val =
                    p₂.1.1.val + R * (B + 1) := by simp only [B]; ring
                omega
              have h1 := Nat.lt_of_mul_lt_mul_left (show R * A < R * (B + 1) by omega)
              have h2 := Nat.lt_of_mul_lt_mul_left (show R * B < R * (A + 1) by omega)
              omega
            have hy_val : p₁.1.2.1.val = p₂.1.2.1.val ∧ p₁.1.2.2.val = p₂.1.2.2.val := by
              have hlt_a := p₁.1.2.1.isLt; have hlt_b := p₂.1.2.1.isLt
              have hmod := congrArg (· % R) hyeq
              have hdiv := congrArg (· / R) hyeq
              rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hmod
              rw [Nat.add_mul_div_left _ _ (by omega : 0 < R),
                Nat.add_mul_div_left _ _ (by omega : 0 < R),
                Nat.div_eq_of_lt hlt_a, Nat.div_eq_of_lt hlt_b, zero_add, zero_add] at hdiv
              exact ⟨hmod, hdiv⟩
            have h1eq : p₁.1 = p₂.1 := Prod.ext hxeq
              (Prod.ext (Fin.ext hy_val.1) (Fin.ext hy_val.2))
            have h2eq : p₁.2 = p₂.2 := Prod.ext (hy1.1.symm.trans (hxeq.trans hy2.1))
              (Prod.ext (Fin.ext (by omega))
                (hy1.2.symm.trans ((Fin.ext hy_val.2).trans hy2.2)))
            exact Prod.ext h1eq h2eq
          · rw [ite_false_eq hz1, ite_true_eq hy1, ite_false_eq hz2, ite_false_eq hy2] at htag
            cases htag
      · have hnot2 : ¬ (p₂.1.1 = p₂.2.1 ∧ p₂.1.2.1 = p₂.2.2.1) ∧
            ¬ (p₂.1.1 = p₂.2.1 ∧ p₂.1.2.2 = p₂.2.2.2) := by
          rw [ite_false_eq hz1, ite_false_eq hy1] at htag
          constructor
          · intro h; rw [ite_true_eq h] at htag; cases htag
          · intro h; by_cases hz2 : p₂.1.1 = p₂.2.1 ∧ p₂.1.2.1 = p₂.2.2.1
            · rw [ite_true_eq hz2] at htag; cases htag
            · rw [ite_false_eq hz2, ite_true_eq h] at htag; cases htag
        have hx1 : p₁.1.2.1 = p₁.2.2.1 ∧ p₁.1.2.2 = p₁.2.2.2 ∧ p₁.1.1.val + 1 = p₁.2.1.val := by
          rcases hadj₁ with ⟨h2, h3, h1 | h1⟩ | ⟨h1, h3, _⟩ | ⟨h1, h2, _⟩
          · exact ⟨h2, h3, h1⟩
          · exfalso; rw [he_val, he_val, h2, h3] at hlt₁; omega
          · exact (hy1 ⟨h1, h3⟩).elim
          · exact (hz1 ⟨h1, h2⟩).elim
        have hx2 : p₂.1.2.1 = p₂.2.2.1 ∧ p₂.1.2.2 = p₂.2.2.2 ∧ p₂.1.1.val + 1 = p₂.2.1.val := by
          rcases hadj₂ with ⟨h2, h3, h1 | h1⟩ | ⟨h1, h3, _⟩ | ⟨h1, h2, _⟩
          · exact ⟨h2, h3, h1⟩
          · exfalso; rw [he_val, he_val, h2, h3] at hlt₂; omega
          · exact (hnot2.2 ⟨h1, h3⟩).elim
          · exact (hnot2.1 ⟨h1, h2⟩).elim
        have he1 : (e p₁.2).val = (e p₁.1).val + 1 := by
          rw [he_val, he_val, ← hx1.1, ← hx1.2.1, ← hx1.2.2]; omega
        have he2 : (e p₂.2).val = (e p₂.1).val + 1 := by
          rw [he_val, he_val, ← hx2.1, ← hx2.2.1, ← hx2.2.2]; omega
        have h1eq : p₁.1 = p₂.1 := e.injective (Fin.ext (by omega))
        have h2eq : p₁.2 = p₂.2 := Prod.ext
          (Fin.ext (by have := congrArg (fun p : V3 ↦ p.1.val) h1eq; omega))
          (Prod.ext (hx1.1.symm.trans ((congrArg (fun p : V3 ↦ p.2.1) h1eq).trans hx2.1))
            (hx1.2.1.symm.trans ((congrArg (fun p : V3 ↦ p.2.2) h1eq).trans hx2.2.1)))
        exact Prod.ext h1eq h2eq
  have hcard_lt : P_lt.card ≤ R ^ 2 + R + 1 := by
    have h := Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) hinj_tag
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit] at h
    nlinarith
  change 2 * isingEnergy (grid3DGraph R) σ = P.card at h2
  change isingEnergy (grid3DGraph R) σ ≤ R ^ 2 + R + 1
  omega

/-- Exact 3D cubic-grid Ising energy barrier bounds (`main.tex:136`):
for $R \ge 2$, $R^2 / 4 \le \Delta_{\mathrm{Ising}}(G_R) \le R^2 + R + 1$. -/
theorem isingEnergyBarrier_grid3DGraph_bounds {R : ℕ} (hR : 2 ≤ R) :
    R ^ 2 ≤ 4 * isingEnergyBarrier (grid3DGraph R) ∧
      isingEnergyBarrier (grid3DGraph R) ≤ R ^ 2 + R + 1 := by
  classical
  constructor
  · have hcut : ∀ σ : Fin R × Fin R × Fin R → ZMod 2,
        hammingNorm σ = R * R * R / 2 → (R ^ 2 + 3) / 4 ≤ isingEnergy (grid3DGraph R) σ := by
      intro σ hσ
      have h := grid3D_cut_ge hR σ hσ
      omega
    have hle := le_isingEnergyBarrier_of_cut_bound (grid3DGraph R) (m := R * R * R / 2)
      (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        rw [← mul_assoc]
        exact Nat.div_le_self _ 2)
      hcut
    omega
  · let V3 := Fin R × Fin R × Fin R
    let e : V3 ≃ Fin (R * R * R) :=
      { toFun := fun p ↦
          ⟨p.1.val + R * p.2.1.val + R * R * p.2.2.val, by
            have h1 := p.1.isLt; have h2 := p.2.1.isLt; have h3 := p.2.2.isLt
            have hxy : p.1.val + R * p.2.1.val < R * R := by nlinarith
            nlinarith⟩
        invFun := fun i ↦
          (⟨i.val % R, Nat.mod_lt _ (by omega)⟩,
           ⟨(i.val / R) % R, Nat.mod_lt _ (by omega)⟩,
           ⟨i.val / (R * R), Nat.div_lt_of_lt_mul (by
             have hi := i.isLt; nlinarith)⟩)
        left_inv := fun ⟨x, y, z⟩ ↦ by
          have hRpos : 0 < R := by omega
          have hR2pos : 0 < R * R := by nlinarith
          have hxy : x.val + R * y.val < R * R := by nlinarith [x.isLt, y.isLt]
          ext
          · dsimp only
            have h1 : x.val + R * y.val + R * R * z.val = x.val + R * (y.val + R * z.val) := by
              ring
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
          · dsimp only
            have h1 : x.val + R * y.val + R * R * z.val = x.val + R * (y.val + R * z.val) := by
              ring
            rw [h1, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt x.isLt, zero_add,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
          · dsimp only
            rw [Nat.add_mul_div_left _ _ hR2pos, Nat.div_eq_of_lt hxy, zero_add]
        right_inv := fun i ↦ Fin.ext (by
          dsimp only
          have h1 : i.val / (R * R) = (i.val / R) / R := Nat.div_div_eq_div_mul i.val R R |>.symm
          rw [h1]
          have h2 := Nat.mod_add_div i.val R
          have h3 := Nat.mod_add_div (i.val / R) R
          nlinarith) }
    let σ : ℕ → (V3 → ZMod 2) := fun k p ↦ if (e p).val < k then 1 else 0
    have hp : IsIsingPath ((List.range (R * R * R + 1)).map σ) := exists_lex_isingPath e
    refine isingEnergyBarrier_le_of_path (grid3DGraph R) hp fun τ hτ ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hτ
    exact grid3D_lex_step_energy_le hR e (fun _ ↦ rfl) k

end IsingModel

end Papers.arxiv_1406_4227
