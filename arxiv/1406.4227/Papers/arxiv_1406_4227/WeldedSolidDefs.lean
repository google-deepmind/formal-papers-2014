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

public import Papers.arxiv_1406_4227.IsingBarrier
public import Mathlib.Logic.Relation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oriented Graphs, Qubits, and Local Stabilizer Checks of $\mathcal{W}(G, N)$

This module defines finite connected oriented simple graphs `OrientedGraph` (with concrete
instances `path2Oriented` for $K_2$, `star3Oriented` for $K_{1,3}$, and `grid3DOriented` for the
3D cubic lattice $G_R = P_R \square P_R \square P_R$) together with the physical qubits
`WeldedQubit`, $X$-star checks `WeldedXCheck`, $Z$-plaquette checks `WeldedZCheck`, parity-check
matrices `weldedHX` and `weldedHZ`, and their exact closed-form matrix-vector syndrome formulas
(`main.tex:105-149`).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped Matrix

namespace Papers.arxiv_1406_4227

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by revert a b; decide

private lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

private lemma zmod2_ne_iff_add_eq_one (a b : ZMod 2) : a ≠ b ↔ a + b = 1 := by revert a b; decide

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma dite_true_eq {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := by simp [h]

private lemma dite_false_eq {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if hp : P then a hp else b hp) = b h := by simp [h]


/-! ### 2. Connected Finite Oriented Simple Graphs -/

section OrientedGraph

/-- A finite connected simple graph equipped with an orientation `src, dst : E → V` of each edge
(used to orient the $z$-axes of solid codes welded along the vertices of $G$). -/
structure OrientedGraph (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] where
  /-- Source vertex of each edge. -/
  src : E → V
  /-- Target vertex of each edge. -/
  dst : E → V
  /-- No self-loops. -/
  ne_endpoints : ∀ e, src e ≠ dst e
  /-- Simple graph: distinct edges have distinct unordered endpoint pairs. -/
  edge_inj : ∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂
  /-- Nonempty vertex set. -/
  nonempty_V : Nonempty V
  /-- Connectivity via undirected edge traversals. -/
  connected : ∀ u v : V,
    Relation.ReflTransGen
      (fun a b ↦ ∃ e : E, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) u v

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Underlying undirected `SimpleGraph V` of an `OrientedGraph V E`. -/
def OrientedGraph.toSimpleGraph (G : OrientedGraph V E) : SimpleGraph V where
  Adj u v := ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact G.ne_endpoints e (h1.trans h2.symm)⟩

theorem OrientedGraph.toSimpleGraph_adj_iff (G : OrientedGraph V E) (u v : V) :
    G.toSimpleGraph.Adj u v ↔
      ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := Iff.rfl

instance OrientedGraph.instDecidableRelToSimpleGraph (G : OrientedGraph V E) :
    DecidableRel G.toSimpleGraph.Adj := fun u v ↦
  decidable_of_iff' _ (G.toSimpleGraph_adj_iff u v)

/-- Any function on `V` that agrees across every edge of a connected `OrientedGraph` is constant. -/
theorem OrientedGraph.const_of_eq_endpoints {α : Type*} (G : OrientedGraph V E) (f : V → α)
    (heq : ∀ e : E, f (G.src e) = f (G.dst e)) (u v : V) : f u = f v := by
  induction G.connected u v with
  | refl => rfl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih.trans (heq e)
    · exact ih.trans (heq e).symm

/-- The ferromagnetic Ising energy on `G.toSimpleGraph` equals the number of frustrated edges
`e : E` with `σ (G.src e) ≠ σ (G.dst e)`. -/
theorem OrientedGraph.isingEnergy_toSimpleGraph_eq_card_edges (G : OrientedGraph V E)
    (σ : V → ZMod 2) :
    isingEnergy G.toSimpleGraph σ =
      (Finset.univ.filter fun e : E ↦ σ (G.src e) ≠ σ (G.dst e)).card := by
  have h2 := two_mul_isingEnergy_eq_card_pairs G.toSimpleGraph σ
  let F := Finset.univ.filter fun e : E ↦ σ (G.src e) ≠ σ (G.dst e)
  let P := Finset.univ.filter fun p : V × V ↦ G.toSimpleGraph.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2
  have hbij : (F ×ˢ (Finset.univ : Finset Bool)).card = P.card := by
    refine Finset.card_bij
      (fun eb _ ↦ if eb.2 then (G.dst eb.1, G.src eb.1) else (G.src eb.1, G.dst eb.1))
      ?_ ?_ ?_
    · rintro ⟨e, b⟩ heb
      have he : σ (G.src e) ≠ σ (G.dst e) := (Finset.mem_filter.mp (Finset.mem_product.mp heb).1).2
      cases b
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, .inl ⟨rfl, rfl⟩⟩, he⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, .inr ⟨rfl, rfl⟩⟩, he.symm⟩
    · rintro ⟨e₁, b₁⟩ _ ⟨e₂, b₂⟩ _ h
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        have he : e₁ = e₂ := G.edge_inj e₁ e₂ (by rw [h.1, h.2])
        exact Prod.ext he rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        have he : e₁ = e₂ := G.edge_inj e₁ e₂ (by rw [h.1, h.2, Sym2.eq_swap])
        subst he
        exact (G.ne_endpoints e₁ h.1).elim
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        have he : e₁ = e₂ := G.edge_inj e₁ e₂ (by rw [h.1, h.2, Sym2.eq_swap])
        subst he
        exact (G.ne_endpoints e₁ h.2).elim
      · simp only [↓reduceIte, Prod.mk.injEq] at h
        have he : e₁ = e₂ := G.edge_inj e₁ e₂ (by rw [h.1, h.2])
        exact Prod.ext he rfl
    · rintro ⟨u, v⟩ hp
      obtain ⟨_, ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hne⟩ := Finset.mem_filter.mp hp
      · exact ⟨(e, false), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
          Finset.mem_univ _⟩, rfl⟩
      · exact ⟨(e, true), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, Finset.mem_univ _⟩, rfl⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hbij
  change 2 * isingEnergy G.toSimpleGraph σ = P.card at h2
  change isingEnergy G.toSimpleGraph σ = F.card
  omega

/-! #### Concrete Graph Instances: `K₂`, `K₁,₃`, and 3D Cubic Grid `G_R` -/

/-- Oriented single-edge graph $K_2$ (underlying a single solid code, `main.tex:106`). -/
def path2Oriented : OrientedGraph (Fin 2) Unit where
  src _ := 0
  dst _ := 1
  ne_endpoints _ := by decide
  edge_inj e₁ e₂ _ := by cases e₁; cases e₂; rfl
  nonempty_V := ⟨0⟩
  connected u v := by
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨(), .inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨(), .inr ⟨rfl, rfl⟩⟩
    · exact .refl

theorem path2Oriented_src : path2Oriented.src () = 0 := by rfl

theorem path2Oriented_dst : path2Oriented.dst () = 1 := by rfl

theorem toSimpleGraph_path2Oriented : path2Oriented.toSimpleGraph = path2Graph := by
  ext u v
  rw [OrientedGraph.toSimpleGraph_adj_iff, path2Graph_adj_iff]
  fin_cases u <;> fin_cases v <;> simp [path2Oriented]

/-- Oriented 3-star $K_{1,3}$ with center `0` and leaves `1, 2, 3` (`main.tex:114-120`). -/
def star3Oriented : OrientedGraph (Fin 4) (Fin 3) where
  src _ := 0
  dst e := e.succ
  ne_endpoints e := by fin_cases e <;> decide
  edge_inj e₁ e₂ h := by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert h; decide)
  nonempty_V := ⟨0⟩
  connected u v := by
    have hto0 : ∀ x : Fin 4, Relation.ReflTransGen
        (fun a b ↦ ∃ e : Fin 3, ((0 : Fin 4) = a ∧ e.succ = b) ∨ ((0 : Fin 4) = b ∧ e.succ = a))
        x 0 := by
      intro x; fin_cases x
      · exact .refl
      · exact .single ⟨0, .inr ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, .inr ⟨rfl, rfl⟩⟩
      · exact .single ⟨2, .inr ⟨rfl, rfl⟩⟩
    have hfrom0 : ∀ x : Fin 4, Relation.ReflTransGen
        (fun a b ↦ ∃ e : Fin 3, ((0 : Fin 4) = a ∧ e.succ = b) ∨ ((0 : Fin 4) = b ∧ e.succ = a))
        0 x := by
      intro x; fin_cases x
      · exact .refl
      · exact .single ⟨0, .inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, .inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨2, .inl ⟨rfl, rfl⟩⟩
    exact (hto0 u).trans (hfrom0 v)

theorem toSimpleGraph_star3Oriented : star3Oriented.toSimpleGraph = star3Graph := by
  ext u v
  rw [OrientedGraph.toSimpleGraph_adj_iff, star3Graph_adj_iff]
  fin_cases u <;> fin_cases v <;> simp [star3Oriented, Fin.exists_fin_succ]

/-- Oriented edges of the 3D cubic lattice $G_R = P_R \square P_R \square P_R$, directed in the
positive $+x$, $+y$, and $+z$ directions (`main.tex:134-136`). -/
inductive Grid3DEdge (R : ℕ) : Type
  | xEdge (x : Fin (R - 1)) (y z : Fin R)
  | yEdge (x : Fin R) (y : Fin (R - 1)) (z : Fin R)
  | zEdge (x y : Fin R) (z : Fin (R - 1))
  deriving DecidableEq

/-- Explicit bijection enumerating `Grid3DEdge R`. -/
def grid3DEdgeEquiv (R : ℕ) :
    Grid3DEdge R ≃
      (Fin (R - 1) × Fin R × Fin R) ⊕
      ((Fin R × Fin (R - 1) × Fin R) ⊕ (Fin R × Fin R × Fin (R - 1))) where
  toFun
    | .xEdge x y z => .inl (x, y, z)
    | .yEdge x y z => .inr (.inl (x, y, z))
    | .zEdge x y z => .inr (.inr (x, y, z))
  invFun
    | .inl (x, y, z) => .xEdge x y z
    | .inr (.inl (x, y, z)) => .yEdge x y z
    | .inr (.inr (x, y, z)) => .zEdge x y z
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance instFintypeGrid3DEdge (R : ℕ) : Fintype (Grid3DEdge R) :=
  Fintype.ofEquiv _ (grid3DEdgeEquiv R).symm

theorem card_grid3DEdge (R : ℕ) : Fintype.card (Grid3DEdge R) = 3 * R ^ 2 * (R - 1) := by
  rw [Fintype.card_congr (grid3DEdgeEquiv R)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Source endpoint of a 3D grid edge. -/
def grid3DEdgeSrc {R : ℕ} (e : Grid3DEdge R) : Fin R × Fin R × Fin R :=
  match e with
  | .xEdge x y z => (⟨x.val, by omega⟩, y, z)
  | .yEdge x y z => (x, ⟨y.val, by omega⟩, z)
  | .zEdge x y z => (x, y, ⟨z.val, by omega⟩)

theorem grid3DEdgeSrc_xEdge {R : ℕ} (x : Fin (R - 1)) (y z : Fin R) :
    grid3DEdgeSrc (.xEdge x y z) = (⟨x.val, by omega⟩, y, z) := by rfl

theorem grid3DEdgeSrc_yEdge {R : ℕ} (x : Fin R) (y : Fin (R - 1)) (z : Fin R) :
    grid3DEdgeSrc (.yEdge x y z) = (x, ⟨y.val, by omega⟩, z) := by rfl

theorem grid3DEdgeSrc_zEdge {R : ℕ} (x y : Fin R) (z : Fin (R - 1)) :
    grid3DEdgeSrc (.zEdge x y z) = (x, y, ⟨z.val, by omega⟩) := by rfl

/-- Target endpoint of a 3D grid edge. -/
def grid3DEdgeDst {R : ℕ} (e : Grid3DEdge R) : Fin R × Fin R × Fin R :=
  match e with
  | .xEdge x y z => (⟨x.val + 1, by omega⟩, y, z)
  | .yEdge x y z => (x, ⟨y.val + 1, by omega⟩, z)
  | .zEdge x y z => (x, y, ⟨z.val + 1, by omega⟩)

theorem grid3DEdgeDst_xEdge {R : ℕ} (x : Fin (R - 1)) (y z : Fin R) :
    grid3DEdgeDst (.xEdge x y z) = (⟨x.val + 1, by omega⟩, y, z) := by rfl

theorem grid3DEdgeDst_yEdge {R : ℕ} (x : Fin R) (y : Fin (R - 1)) (z : Fin R) :
    grid3DEdgeDst (.yEdge x y z) = (x, ⟨y.val + 1, by omega⟩, z) := by rfl

theorem grid3DEdgeDst_zEdge {R : ℕ} (x y : Fin R) (z : Fin (R - 1)) :
    grid3DEdgeDst (.zEdge x y z) = (x, y, ⟨z.val + 1, by omega⟩) := by rfl

/-- Oriented 3D cubic lattice $G_R = P_R \square P_R \square P_R$ for $R \ge 2$ (`main.tex:134`). -/
def grid3DOriented (R : ℕ) (hR : 2 ≤ R) :
    OrientedGraph (Fin R × Fin R × Fin R) (Grid3DEdge R) where
  src := grid3DEdgeSrc
  dst := grid3DEdgeDst
  ne_endpoints e h := by
    cases e with
    | xEdge x y z =>
      have := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.1.val) h
      dsimp [grid3DEdgeSrc, grid3DEdgeDst] at this; omega
    | yEdge x y z =>
      have := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.2.1.val) h
      dsimp [grid3DEdgeSrc, grid3DEdgeDst] at this; omega
    | zEdge x y z =>
      have := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.2.2.val) h
      dsimp [grid3DEdgeSrc, grid3DEdgeDst] at this; omega
  edge_inj e₁ e₂ h := by
    have hsum : ∀ e : Grid3DEdge R,
        (grid3DEdgeDst e).1.val + (grid3DEdgeDst e).2.1.val + (grid3DEdgeDst e).2.2.val =
        (grid3DEdgeSrc e).1.val + (grid3DEdgeSrc e).2.1.val + (grid3DEdgeSrc e).2.2.val + 1 := by
      intro e; cases e <;> dsimp [grid3DEdgeSrc, grid3DEdgeDst] <;> omega
    rcases Sym2.eq_iff.mp h with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · cases e₁ <;> cases e₂ <;> dsimp [grid3DEdgeSrc, grid3DEdgeDst] at hs hd
      all_goals
        have hx1 := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.1.val) hs
        have hy1 := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.2.1.val) hs
        have hz1 := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.2.2.val) hs
        have hx2 := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.1.val) hd
        have hy2 := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.2.1.val) hd
        have hz2 := congrArg (fun p : Fin R × Fin R × Fin R ↦ p.2.2.val) hd
        dsimp only at hx1 hy1 hz1 hx2 hy2 hz2
      · congr 1 <;> exact Fin.ext (by omega)
      · omega
      · omega
      · omega
      · congr 1 <;> exact Fin.ext (by omega)
      · omega
      · omega
      · omega
      · congr 1 <;> exact Fin.ext (by omega)
    · exfalso
      have h1 := hsum e₁; have h2 := hsum e₂
      rw [hs, hd] at h1; omega
  nonempty_V := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  connected u v := by
    let rel : (Fin R × Fin R × Fin R) → (Fin R × Fin R × Fin R) → Prop :=
      fun a b ↦ ∃ e : Grid3DEdge R,
        (grid3DEdgeSrc e = a ∧ grid3DEdgeDst e = b) ∨
        (grid3DEdgeSrc e = b ∧ grid3DEdgeDst e = a)
    have hsym : ∀ a b, Relation.ReflTransGen rel a b → Relation.ReflTransGen rel b a := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        refine Relation.ReflTransGen.head ?_ ih
        obtain ⟨e, h⟩ := hxy; exact ⟨e, h.symm⟩
    let h0 : Fin R := ⟨0, by omega⟩
    have hreach0 : ∀ p : Fin R × Fin R × Fin R,
        Relation.ReflTransGen rel (h0, h0, h0) p := by
      rintro ⟨x, y, z⟩
      have hx : ∀ k (hk : k < R), Relation.ReflTransGen rel (h0, h0, h0) (⟨k, hk⟩, h0, h0) := by
        intro k; induction k with
        | zero => intro _; exact .refl
        | succ k ih =>
          intro hk
          exact (ih (by omega)).tail ⟨.xEdge ⟨k, by omega⟩ h0 h0, .inl ⟨rfl, rfl⟩⟩
      have hy : ∀ k (hk : k < R), Relation.ReflTransGen rel (x, h0, h0) (x, ⟨k, hk⟩, h0) := by
        intro k; induction k with
        | zero => intro _; exact .refl
        | succ k ih =>
          intro hk
          exact (ih (by omega)).tail ⟨.yEdge x ⟨k, by omega⟩ h0, .inl ⟨rfl, rfl⟩⟩
      have hz : ∀ k (hk : k < R), Relation.ReflTransGen rel (x, y, h0) (x, y, ⟨k, hk⟩) := by
        intro k; induction k with
        | zero => intro _; exact .refl
        | succ k ih =>
          intro hk
          exact (ih (by omega)).tail ⟨.zEdge x y ⟨k, by omega⟩, .inl ⟨rfl, rfl⟩⟩
      exact ((hx x.val x.isLt).trans (hy y.val y.isLt)).trans (hz z.val z.isLt)
    exact (hsym _ _ (hreach0 u)).trans (hreach0 v)

theorem grid3DOriented_src (R : ℕ) (hR : 2 ≤ R) (e : Grid3DEdge R) :
    (grid3DOriented R hR).src e = grid3DEdgeSrc e := by rfl

theorem grid3DOriented_dst (R : ℕ) (hR : 2 ≤ R) (e : Grid3DEdge R) :
    (grid3DOriented R hR).dst e = grid3DEdgeDst e := by rfl

theorem toSimpleGraph_grid3DOriented (R : ℕ) (hR : 2 ≤ R) :
    (grid3DOriented R hR).toSimpleGraph = grid3DGraph R := by
  ext ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
  rw [OrientedGraph.toSimpleGraph_adj_iff, grid3DGraph_adj_iff]
  change (∃ e : Grid3DEdge R,
      (grid3DEdgeSrc e = (x₁, y₁, z₁) ∧ grid3DEdgeDst e = (x₂, y₂, z₂)) ∨
      (grid3DEdgeSrc e = (x₂, y₂, z₂) ∧ grid3DEdgeDst e = (x₁, y₁, z₁))) ↔ _
  constructor
  · rintro ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
    · cases e <;> simp only [grid3DEdgeSrc, grid3DEdgeDst, Prod.mk.injEq] at hs hd
      · exact .inl ⟨hs.2.1.symm.trans hd.2.1, hs.2.2.symm.trans hd.2.2,
          .inl (by rw [← hs.1, ← hd.1])⟩
      · exact .inr (.inl ⟨hs.1.symm.trans hd.1, hs.2.2.symm.trans hd.2.2,
          .inl (by rw [← hs.2.1, ← hd.2.1])⟩)
      · exact .inr (.inr ⟨hs.1.symm.trans hd.1, hs.2.1.symm.trans hd.2.1,
          .inl (by rw [← hs.2.2, ← hd.2.2])⟩)
    · cases e <;> simp only [grid3DEdgeSrc, grid3DEdgeDst, Prod.mk.injEq] at hs hd
      · exact .inl ⟨hd.2.1.symm.trans hs.2.1, hd.2.2.symm.trans hs.2.2,
          .inr (by rw [← hs.1, ← hd.1])⟩
      · exact .inr (.inl ⟨hd.1.symm.trans hs.1, hd.2.2.symm.trans hs.2.2,
          .inr (by rw [← hs.2.1, ← hd.2.1])⟩)
      · exact .inr (.inr ⟨hd.1.symm.trans hs.1, hd.2.1.symm.trans hs.2.1,
          .inr (by rw [← hs.2.2, ← hd.2.2])⟩)
  · dsimp only
    rintro (⟨hy, hz, hx | hx⟩ | ⟨hx, hz, hy | hy⟩ | ⟨hx, hy, hz | hz⟩)
    · exact ⟨.xEdge ⟨x₁.val, by omega⟩ y₁ z₁, .inl ⟨rfl, Prod.ext (Fin.ext hx) (Prod.ext hy hz)⟩⟩
    · exact ⟨.xEdge ⟨x₂.val, by omega⟩ y₂ z₂,
        .inr ⟨rfl, Prod.ext (Fin.ext hx) (Prod.ext hy.symm hz.symm)⟩⟩
    · exact ⟨.yEdge x₁ ⟨y₁.val, by omega⟩ z₁, .inl ⟨rfl, Prod.ext hx (Prod.ext (Fin.ext hy) hz)⟩⟩
    · exact ⟨.yEdge x₂ ⟨y₂.val, by omega⟩ z₂,
        .inr ⟨rfl, Prod.ext hx.symm (Prod.ext (Fin.ext hy) hz.symm)⟩⟩
    · exact ⟨.zEdge x₁ y₁ ⟨z₁.val, by omega⟩, .inl ⟨rfl, Prod.ext hx (Prod.ext hy (Fin.ext hz))⟩⟩
    · exact ⟨.zEdge x₂ y₂ ⟨z₂.val, by omega⟩,
        .inr ⟨rfl, Prod.ext hx.symm (Prod.ext hy.symm (Fin.ext hz))⟩⟩

end OrientedGraph

/-! ### 3. Qubits, Local Stabilizer Checks, and CSS Code $\mathcal{W}(G, N)$ -/

section WeldedSolidDef

/-- Physical qubits of the graph-welded solid code $\mathcal{W}(G, N)$ (`main.tex:105-149`).
Each vertex $v \in V$ hosts a shared $N \times N$ weld surface $W_v$; each edge $e \in E$ hosts
the interior bulk qubits of a 3D toric solid code welded to $W_{\mathrm{src}(e)}$ at the bottom
and $W_{\mathrm{dst}(e)}$ at the top. -/
inductive WeldedQubit (V E : Type*) (N : ℕ) : Type _
  /-- Weld-surface qubit at vertex $v \in V$, coordinates $(i, j) \in \mathrm{Fin}\,N^2$. -/
  | weld (v : V) (i j : Fin N)
  /-- Interior $z$-edge qubit in solid $e$ between interior layers $k$ and $k + 1$. -/
  | bulkZ (e : E) (i j : Fin N) (k : Fin (N - 3))
  /-- Horizontal $x$-edge qubit in solid $e$ at interior layer $k$. -/
  | bulkX (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 2))
  /-- Horizontal $y$-edge qubit in solid $e$ at interior layer $k$. -/
  | bulkY (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 2))
  deriving DecidableEq

/-- Explicit equivalence enumerating `WeldedQubit V E N`. -/
def weldedQubitEquiv (V E : Type*) (N : ℕ) :
    WeldedQubit V E N ≃
      ((V × Fin N × Fin N) ⊕ (E × Fin N × Fin N × Fin (N - 3))) ⊕
      ((E × Fin (N - 1) × Fin N × Fin (N - 2)) ⊕ (E × Fin N × Fin (N - 1) × Fin (N - 2))) where
  toFun
    | .weld v i j => .inl (.inl (v, i, j))
    | .bulkZ e i j k => .inl (.inr (e, i, j, k))
    | .bulkX e i j k => .inr (.inl (e, i, j, k))
    | .bulkY e i j k => .inr (.inr (e, i, j, k))
  invFun
    | .inl (.inl (v, i, j)) => .weld v i j
    | .inl (.inr (e, i, j, k)) => .bulkZ e i j k
    | .inr (.inl (e, i, j, k)) => .bulkX e i j k
    | .inr (.inr (e, i, j, k)) => .bulkY e i j k
  left_inv q := by cases q <;> rfl
  right_inv s := by
    rcases s with (⟨_, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> rfl

instance instFintypeWeldedQubit {V E : Type*} [Fintype V] [Fintype E] {N : ℕ} :
    Fintype (WeldedQubit V E N) :=
  Fintype.ofEquiv _ (weldedQubitEquiv V E N).symm

theorem card_weldedQubit {V E : Type*} [Fintype V] [Fintype E] (N : ℕ) :
    Fintype.card (WeldedQubit V E N) =
      Fintype.card V * N ^ 2 +
      Fintype.card E * N ^ 2 * (N - 3) +
      2 * Fintype.card E * N * (N - 1) * (N - 2) := by
  rw [Fintype.card_congr (weldedQubitEquiv V E N)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem sum_weldedQubit {V E M : Type*} [Fintype V] [Fintype E] [AddCommMonoid M] {N : ℕ}
    (f : WeldedQubit V E N → M) :
    ∑ q : WeldedQubit V E N, f q =
      (∑ v : V, ∑ i : Fin N, ∑ j : Fin N, f (.weld v i j)) +
      (∑ e : E, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 3), f (.bulkZ e i j k)) +
      (∑ e : E, ∑ i : Fin (N - 1), ∑ j : Fin N, ∑ k : Fin (N - 2), f (.bulkX e i j k)) +
      (∑ e : E, ∑ i : Fin N, ∑ j : Fin (N - 1), ∑ k : Fin (N - 2), f (.bulkY e i j k)) := by
  rw [← Equiv.sum_comp (weldedQubitEquiv V E N).symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weldedQubitEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

/-- $X$-type star check index of $\mathcal{W}(G, N)$: one vertex check per interior bulk site
`(e, i, j, k)` (weight at most `6`). -/
@[ext]
structure WeldedXCheck (E : Type*) (N : ℕ) : Type _ where
  /-- Edge indexing the solid block containing this interior $X$-star vertex. -/
  edge : E
  /-- Transverse $x$-coordinate in `Fin N` of the interior star vertex. -/
  i : Fin N
  /-- Transverse $y$-coordinate in `Fin N` of the interior star vertex. -/
  j : Fin N
  /-- Interior longitudinal $z$-layer in `Fin (N - 2)` of the star vertex. -/
  k : Fin (N - 2)
  deriving DecidableEq

/-- Explicit equivalence enumerating `WeldedXCheck E N`. -/
def weldedXCheckEquiv (E : Type*) (N : ℕ) :
    WeldedXCheck E N ≃ E × Fin N × Fin N × Fin (N - 2) where
  toFun s := (s.edge, s.i, s.j, s.k)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

instance instFintypeWeldedXCheck {E : Type*} [Fintype E] {N : ℕ} :
    Fintype (WeldedXCheck E N) :=
  Fintype.ofEquiv _ (weldedXCheckEquiv E N).symm

/-- $Z$-type plaquette check index of $\mathcal{W}(G, N)$: bulk horizontal plaquettes, bulk
vertical plaquettes, and welded vertical plaquettes at each vertex surface $W_v$. -/
inductive WeldedZCheck (V E : Type*) (N : ℕ) : Type _
  | horiz (e : E) (i : Fin (N - 1)) (j : Fin (N - 1)) (k : Fin (N - 2))
  | intXZ (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3))
  | intYZ (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3))
  | weldX (v : V) (i : Fin (N - 1)) (j : Fin N)
  | weldY (v : V) (i : Fin N) (j : Fin (N - 1))
  deriving DecidableEq

/-- Explicit equivalence enumerating `WeldedZCheck V E N`. -/
def weldedZCheckEquiv (V E : Type*) (N : ℕ) :
    WeldedZCheck V E N ≃
      ((E × Fin (N - 1) × Fin (N - 1) × Fin (N - 2)) ⊕
       ((E × Fin (N - 1) × Fin N × Fin (N - 3)) ⊕
        (E × Fin N × Fin (N - 1) × Fin (N - 3)))) ⊕
      ((V × Fin (N - 1) × Fin N) ⊕ (V × Fin N × Fin (N - 1))) where
  toFun
    | .horiz e i j k => .inl (.inl (e, i, j, k))
    | .intXZ e i j k => .inl (.inr (.inl (e, i, j, k)))
    | .intYZ e i j k => .inl (.inr (.inr (e, i, j, k)))
    | .weldX v i j => .inr (.inl (v, i, j))
    | .weldY v i j => .inr (.inr (v, i, j))
  invFun
    | .inl (.inl (e, i, j, k)) => .horiz e i j k
    | .inl (.inr (.inl (e, i, j, k))) => .intXZ e i j k
    | .inl (.inr (.inr (e, i, j, k))) => .intYZ e i j k
    | .inr (.inl (v, i, j)) => .weldX v i j
    | .inr (.inr (v, i, j)) => .weldY v i j
  left_inv c := by cases c <;> rfl
  right_inv s := by
    rcases s with (⟨_, _, _, _⟩ | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)) | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl

instance instFintypeWeldedZCheck {V E : Type*} [Fintype V] [Fintype E] {N : ℕ} :
    Fintype (WeldedZCheck V E N) :=
  Fintype.ofEquiv _ (weldedZCheckEquiv V E N).symm

theorem sum_weldedZCheck {V E M : Type*} [Fintype V] [Fintype E] [AddCommMonoid M] {N : ℕ}
    (f : WeldedZCheck V E N → M) :
    ∑ c : WeldedZCheck V E N, f c =
      (∑ e : E, ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), ∑ k : Fin (N - 2), f (.horiz e i j k)) +
      (∑ e : E, ∑ i : Fin (N - 1), ∑ j : Fin N, ∑ k : Fin (N - 3), f (.intXZ e i j k)) +
      (∑ e : E, ∑ i : Fin N, ∑ j : Fin (N - 1), ∑ k : Fin (N - 3), f (.intYZ e i j k)) +
      (∑ v : V, ∑ i : Fin (N - 1), ∑ j : Fin N, f (.weldX v i j)) +
      (∑ v : V, ∑ i : Fin N, ∑ j : Fin (N - 1), f (.weldY v i j)) := by
  rw [← Equiv.sum_comp (weldedZCheckEquiv V E N).symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weldedZCheckEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Unified $z$-edge qubit along vertical column `(e, i, j)` at step `t : Fin (N - 1)`:
`t = 0` is `.weld (G.src e) i j`, `t = N - 2` is `.weld (G.dst e) i j`, and interior `t`
corresponds to `.bulkZ e i j (t - 1)`. Works uniformly for all $N \ge 3$. -/
@[expose] def zEdgeQubit (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin N) (t : Fin (N - 1)) : WeldedQubit V E N :=
  if h0 : t.val = 0 then .weld (G.src e) i j
  else if htop : t.val = N - 2 then .weld (G.dst e) i j
  else .bulkZ e i j ⟨t.val - 1, by omega⟩

theorem zEdgeQubit_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) (e : E) (i j : Fin N) :
    zEdgeQubit G N hN e i j ⟨0, by omega⟩ = .weld (G.src e) i j := by
  simp [zEdgeQubit]

theorem zEdgeQubit_last (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) (e : E) (i j : Fin N) :
    zEdgeQubit G N hN e i j ⟨N - 2, by omega⟩ = .weld (G.dst e) i j := by
  simp [zEdgeQubit, show N - 2 ≠ 0 by omega]

theorem zEdgeQubit_interior (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) (e : E) (i j : Fin N)
    (m : Fin (N - 3)) :
    zEdgeQubit G N hN e i j ⟨m.val + 1, by omega⟩ = .bulkZ e i j m := by
  simp only [zEdgeQubit]
  rw [dite_false_eq (by omega), dite_false_eq (by omega)]
  simp

theorem zEdgeQubit_of_val_eq_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin N) {t : Fin (N - 1)} (ht : t.val = 0) :
    zEdgeQubit G N hN e i j t = .weld (G.src e) i j := by
  have : t = ⟨0, by omega⟩ := Fin.ext ht
  rw [this, zEdgeQubit_zero]

theorem zEdgeQubit_of_val_eq_last (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin N) {t : Fin (N - 1)} (ht : t.val = N - 2) :
    zEdgeQubit G N hN e i j t = .weld (G.dst e) i j := by
  have : t = ⟨N - 2, by omega⟩ := Fin.ext ht
  rw [this, zEdgeQubit_last]

theorem zEdgeQubit_of_interior (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin N) {t : Fin (N - 1)} (h0 : t.val ≠ 0) (htop : t.val ≠ N - 2) :
    zEdgeQubit G N hN e i j t = .bulkZ e i j ⟨t.val - 1, by omega⟩ := by
  simp only [zEdgeQubit]
  rw [dite_false_eq h0, dite_false_eq htop]

/-- $X$-star parity-check matrix `weldedHX` of $\mathcal{W}(G, N)$. -/
@[expose] def weldedHX (G : OrientedGraph V E) (N : ℕ) (_hN : 3 ≤ N) :
    Matrix (WeldedXCheck E N) (WeldedQubit V E N) (ZMod 2) :=
  Matrix.of fun s q ↦
    match q with
    | .weld v i' j' =>
      if i' = s.i ∧ j' = s.j ∧
        ((s.k.val = 0 ∧ v = G.src s.edge) ∨ (s.k.val = N - 3 ∧ v = G.dst s.edge))
      then 1 else 0
    | .bulkZ e' i' j' m =>
      if e' = s.edge ∧ i' = s.i ∧ j' = s.j ∧ (m.val + 1 = s.k.val ∨ m.val = s.k.val)
      then 1 else 0
    | .bulkX e' i' j' k' =>
      if e' = s.edge ∧ j' = s.j ∧ k' = s.k ∧ (i'.val + 1 = s.i.val ∨ i'.val = s.i.val)
      then 1 else 0
    | .bulkY e' i' j' k' =>
      if e' = s.edge ∧ i' = s.i ∧ k' = s.k ∧ (j'.val + 1 = s.j.val ∨ j'.val = s.j.val)
      then 1 else 0

theorem weldedHX_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (v : V) (i' j' : Fin N) :
    weldedHX G N hN s (.weld v i' j') =
      if i' = s.i ∧ j' = s.j ∧
        ((s.k.val = 0 ∧ v = G.src s.edge) ∨ (s.k.val = N - 3 ∧ v = G.dst s.edge))
      then 1 else 0 := by rfl

theorem weldedHX_bulkZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (e' : E) (i' j' : Fin N) (m : Fin (N - 3)) :
    weldedHX G N hN s (.bulkZ e' i' j' m) =
      if e' = s.edge ∧ i' = s.i ∧ j' = s.j ∧ (m.val + 1 = s.k.val ∨ m.val = s.k.val)
      then 1 else 0 := by rfl

theorem weldedHX_bulkX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (e' : E) (i' : Fin (N - 1)) (j' : Fin N) (k' : Fin (N - 2)) :
    weldedHX G N hN s (.bulkX e' i' j' k') =
      if e' = s.edge ∧ j' = s.j ∧ k' = s.k ∧ (i'.val + 1 = s.i.val ∨ i'.val = s.i.val)
      then 1 else 0 := by rfl

theorem weldedHX_bulkY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (e' : E) (i' : Fin N) (j' : Fin (N - 1)) (k' : Fin (N - 2)) :
    weldedHX G N hN s (.bulkY e' i' j' k') =
      if e' = s.edge ∧ i' = s.i ∧ k' = s.k ∧ (j'.val + 1 = s.j.val ∨ j'.val = s.j.val)
      then 1 else 0 := by rfl

/-- $Z$-plaquette parity-check matrix `weldedHZ` of $\mathcal{W}(G, N)$. -/
@[expose] def weldedHZ (G : OrientedGraph V E) (N : ℕ) (_hN : 3 ≤ N) :
    Matrix (WeldedZCheck V E N) (WeldedQubit V E N) (ZMod 2) :=
  Matrix.of fun c q ↦
    match c, q with
    | .horiz e i j k, .bulkX e' i' j' k' =>
      if e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0
    | .horiz e i j k, .bulkY e' i' j' k' =>
      if e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0
    | .intXZ e i j k, .bulkZ e' i' j' k' =>
      if e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0
    | .intXZ e i j k, .bulkX e' i' j' k' =>
      if e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) then 1 else 0
    | .intYZ e i j k, .bulkZ e' i' j' k' =>
      if e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0
    | .intYZ e i j k, .bulkY e' i' j' k' =>
      if e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) then 1 else 0
    | .weldX v i j, .weld v' i' j' =>
      if v' = v ∧ j' = j ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0
    | .weldX v i j, .bulkX e' i' j' k' =>
      if i' = i ∧ j' = j ∧ ((G.src e' = v ∧ k'.val = 0) ∨ (G.dst e' = v ∧ k'.val = N - 3))
      then 1 else 0
    | .weldY v i j, .weld v' i' j' =>
      if v' = v ∧ i' = i ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0
    | .weldY v i j, .bulkY e' i' j' k' =>
      if i' = i ∧ j' = j ∧ ((G.src e' = v ∧ k'.val = 0) ∨ (G.dst e' = v ∧ k'.val = N - 3))
      then 1 else 0
    | _, _ => 0

theorem weldedHZ_horiz_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin (N - 1)) (k : Fin (N - 2)) (v : V) (i' j' : Fin N) :
    weldedHZ G N hN (.horiz e i j k) (.weld v i' j') = 0 := by rfl

theorem weldedHZ_horiz_bulkZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin (N - 1)) (k : Fin (N - 2)) (e' : E) (i' j' : Fin N) (m : Fin (N - 3)) :
    weldedHZ G N hN (.horiz e i j k) (.bulkZ e' i' j' m) = 0 := by rfl

theorem weldedHZ_horiz_bulkX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin (N - 1)) (k : Fin (N - 2))
    (e' : E) (i' : Fin (N - 1)) (j' : Fin N) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.horiz e i j k) (.bulkX e' i' j' k') =
      if e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_horiz_bulkY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin (N - 1)) (k : Fin (N - 2))
    (e' : E) (i' : Fin N) (j' : Fin (N - 1)) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.horiz e i j k) (.bulkY e' i' j' k') =
      if e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_intXZ_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3)) (v : V) (i' j' : Fin N) :
    weldedHZ G N hN (.intXZ e i j k) (.weld v i' j') = 0 := by rfl

theorem weldedHZ_intXZ_bulkZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3))
    (e' : E) (i' j' : Fin N) (k' : Fin (N - 3)) :
    weldedHZ G N hN (.intXZ e i j k) (.bulkZ e' i' j' k') =
      if e' = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_intXZ_bulkX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3))
    (e' : E) (i' : Fin (N - 1)) (j' : Fin N) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.intXZ e i j k) (.bulkX e' i' j' k') =
      if e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_intXZ_bulkY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3))
    (e' : E) (i' : Fin N) (j' : Fin (N - 1)) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.intXZ e i j k) (.bulkY e' i' j' k') = 0 := by rfl

theorem weldedHZ_intYZ_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3)) (v : V) (i' j' : Fin N) :
    weldedHZ G N hN (.intYZ e i j k) (.weld v i' j') = 0 := by rfl

theorem weldedHZ_intYZ_bulkZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3))
    (e' : E) (i' j' : Fin N) (k' : Fin (N - 3)) :
    weldedHZ G N hN (.intYZ e i j k) (.bulkZ e' i' j' k') =
      if e' = e ∧ i' = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_intYZ_bulkX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3))
    (e' : E) (i' : Fin (N - 1)) (j' : Fin N) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.intYZ e i j k) (.bulkX e' i' j' k') = 0 := by rfl

theorem weldedHZ_intYZ_bulkY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3))
    (e' : E) (i' : Fin N) (j' : Fin (N - 1)) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.intYZ e i j k) (.bulkY e' i' j' k') =
      if e' = e ∧ i' = i ∧ j' = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_weldX_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin (N - 1)) (j : Fin N) (v' : V) (i' j' : Fin N) :
    weldedHZ G N hN (.weldX v i j) (.weld v' i' j') =
      if v' = v ∧ j' = j ∧ (i'.val = i.val ∨ i'.val = i.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_weldX_bulkZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin (N - 1)) (j : Fin N) (e' : E) (i' j' : Fin N) (m : Fin (N - 3)) :
    weldedHZ G N hN (.weldX v i j) (.bulkZ e' i' j' m) = 0 := by rfl

theorem weldedHZ_weldX_bulkX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin (N - 1)) (j : Fin N)
    (e' : E) (i' : Fin (N - 1)) (j' : Fin N) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.weldX v i j) (.bulkX e' i' j' k') =
      if i' = i ∧ j' = j ∧ ((G.src e' = v ∧ k'.val = 0) ∨ (G.dst e' = v ∧ k'.val = N - 3))
      then 1 else 0 := by rfl

theorem weldedHZ_weldX_bulkY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin (N - 1)) (j : Fin N)
    (e' : E) (i' : Fin N) (j' : Fin (N - 1)) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.weldX v i j) (.bulkY e' i' j' k') = 0 := by rfl

theorem weldedHZ_weldY_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin N) (j : Fin (N - 1)) (v' : V) (i' j' : Fin N) :
    weldedHZ G N hN (.weldY v i j) (.weld v' i' j') =
      if v' = v ∧ i' = i ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0 := by rfl

theorem weldedHZ_weldY_bulkZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin N) (j : Fin (N - 1)) (e' : E) (i' j' : Fin N) (m : Fin (N - 3)) :
    weldedHZ G N hN (.weldY v i j) (.bulkZ e' i' j' m) = 0 := by rfl

theorem weldedHZ_weldY_bulkX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin N) (j : Fin (N - 1))
    (e' : E) (i' : Fin (N - 1)) (j' : Fin N) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.weldY v i j) (.bulkX e' i' j' k') = 0 := by rfl

theorem weldedHZ_weldY_bulkY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (i : Fin N) (j : Fin (N - 1))
    (e' : E) (i' : Fin N) (j' : Fin (N - 1)) (k' : Fin (N - 2)) :
    weldedHZ G N hN (.weldY v i j) (.bulkY e' i' j' k') =
      if i' = i ∧ j' = j ∧ ((G.src e' = v ∧ k'.val = 0) ∨ (G.dst e' = v ∧ k'.val = N - 3))
      then 1 else 0 := by rfl

/-- Exact closed-form evaluation of an $X$-star syndrome `(weldedHX *ᵥ z) ⟨e, i, j, k⟩`. -/
theorem weldedHX_mulVec_apply (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (z : WeldedQubit V E N → ZMod 2) (s : WeldedXCheck E N) :
    (weldedHX G N hN *ᵥ z) s =
      z (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) +
      z (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) +
      (if h : 0 < s.i.val then z (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k) else 0) +
      (if h : s.i.val + 1 < N then z (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k) else 0) +
      (if h : 0 < s.j.val then z (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k) else 0) +
      (if h : s.j.val + 1 < N then z (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k) else 0) := by
  rw [Matrix.mulVec, dotProduct, sum_weldedQubit]
  -- Evaluate each of the four constructor sums.
  have hW : (∑ v : V, ∑ i' : Fin N, ∑ j' : Fin N,
      weldedHX G N hN s (.weld v i' j') * z (.weld v i' j')) =
      (if s.k.val = 0 then z (.weld (G.src s.edge) s.i s.j) else 0) +
      (if s.k.val = N - 3 then z (.weld (G.dst s.edge) s.i s.j) else 0) := by
    simp only [weldedHX, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hsplit : ∀ v : V, ∀ i' j' : Fin N,
        (if i' = s.i ∧ j' = s.j ∧
          ((s.k.val = 0 ∧ v = G.src s.edge) ∨ (s.k.val = N - 3 ∧ v = G.dst s.edge))
          then z (.weld v i' j') else 0) =
        (if v = G.src s.edge ∧ i' = s.i ∧ j' = s.j ∧ s.k.val = 0
          then z (.weld v i' j') else 0) +
        (if v = G.dst s.edge ∧ i' = s.i ∧ j' = s.j ∧ s.k.val = N - 3
          then z (.weld v i' j') else 0) := by
      intro v i' j'
      by_cases hv1 : v = G.src s.edge
      · subst hv1
        have hne : G.src s.edge ≠ G.dst s.edge := G.ne_endpoints s.edge
        simp [hne]
      · by_cases hv2 : v = G.dst s.edge
        · subst hv2; simp [hv1]
        · simp [hv1, hv2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (G.src s.edge)]
      · rw [Finset.sum_eq_single s.i]
        · rw [Finset.sum_eq_single s.j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hv; refine Finset.sum_eq_zero fun i' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ by simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (G.dst s.edge)]
      · rw [Finset.sum_eq_single s.i]
        · rw [Finset.sum_eq_single s.j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hv; refine Finset.sum_eq_zero fun i' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ by simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hBZ : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin N, ∑ m : Fin (N - 3),
      weldedHX G N hN s (.bulkZ e' i' j' m) * z (.bulkZ e' i' j' m)) =
      (if h : 0 < s.k.val then z (.bulkZ s.edge s.i s.j ⟨s.k.val - 1, by omega⟩) else 0) +
      (if h : s.k.val < N - 3 then z (.bulkZ s.edge s.i s.j ⟨s.k.val, by omega⟩) else 0) := by
    simp only [weldedHX, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single s.edge]
    · rw [Finset.sum_eq_single s.i]
      · rw [Finset.sum_eq_single s.j]
        · have hsp : ∀ m : Fin (N - 3),
              (if s.edge = s.edge ∧ s.i = s.i ∧ s.j = s.j ∧
                (m.val + 1 = s.k.val ∨ m.val = s.k.val)
                then z (.bulkZ s.edge s.i s.j m) else 0) =
              (if m.val + 1 = s.k.val then z (.bulkZ s.edge s.i s.j m) else 0) +
              (if m.val = s.k.val then z (.bulkZ s.edge s.i s.j m) else 0) := by
            intro m
            by_cases h1 : m.val + 1 = s.k.val
            · have h2 : m.val ≠ s.k.val := by omega
              simp [h1, h2]
            · simp [h1]
          rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
          congr 1
          · by_cases hpos : 0 < s.k.val
            · rw [dite_true_eq hpos, Finset.sum_eq_single ⟨s.k.val - 1, by omega⟩]
              · simp [show s.k.val - 1 + 1 = s.k.val by omega]
              · intro m _ hm
                exact ite_false_eq fun h ↦ hm (Fin.ext (by dsimp only; omega))
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [dite_false_eq hpos]
              refine Finset.sum_eq_zero fun m _ ↦ ite_false_eq (by omega)
          · by_cases hlt : s.k.val < N - 3
            · rw [dite_true_eq hlt, Finset.sum_eq_single ⟨s.k.val, hlt⟩]
              · simp
              · intro m _ hm
                exact ite_false_eq fun h ↦ hm (Fin.ext h)
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [dite_false_eq hlt]
              refine Finset.sum_eq_zero fun m _ ↦ ite_false_eq (by omega)
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hBX : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 2),
      weldedHX G N hN s (.bulkX e' i' j' k') * z (.bulkX e' i' j' k')) =
      (if h : 0 < s.i.val then z (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k) else 0) +
      (if h : s.i.val + 1 < N then z (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k) else 0) := by
    simp only [weldedHX, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single s.edge]
    · have hinner : ∀ i' : Fin (N - 1),
          (∑ j' : Fin N, ∑ k' : Fin (N - 2),
            if s.edge = s.edge ∧ j' = s.j ∧ k' = s.k ∧
              (i'.val + 1 = s.i.val ∨ i'.val = s.i.val)
            then z (.bulkX s.edge i' j' k') else 0) =
          (if i'.val + 1 = s.i.val then z (.bulkX s.edge i' s.j s.k) else 0) +
          (if i'.val = s.i.val then z (.bulkX s.edge i' s.j s.k) else 0) := by
        intro i'
        rw [Finset.sum_eq_single s.j]
        · rw [Finset.sum_eq_single s.k]
          · by_cases h1 : i'.val + 1 = s.i.val
            · have h2 : i'.val ≠ s.i.val := by omega
              simp [h1, h2]
            · simp [h1]
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun _ _ ↦ hinner _, Finset.sum_add_distrib]
      congr 1
      · by_cases hpos : 0 < s.i.val
        · rw [dite_true_eq hpos, Finset.sum_eq_single ⟨s.i.val - 1, by omega⟩]
          · simp [show s.i.val - 1 + 1 = s.i.val by omega]
          · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext (by dsimp only; omega))
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [dite_false_eq hpos]; refine Finset.sum_eq_zero fun i' _ ↦ ite_false_eq (by omega)
      · by_cases hlt : s.i.val + 1 < N
        · rw [dite_true_eq hlt, Finset.sum_eq_single ⟨s.i.val, by omega⟩]
          · simp
          · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [dite_false_eq hlt]; refine Finset.sum_eq_zero fun i' _ ↦ ite_false_eq (by omega)
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hBY : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
      weldedHX G N hN s (.bulkY e' i' j' k') * z (.bulkY e' i' j' k')) =
      (if h : 0 < s.j.val then z (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k) else 0) +
      (if h : s.j.val + 1 < N then z (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k) else 0) := by
    simp only [weldedHX, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single s.edge]
    · rw [Finset.sum_eq_single s.i]
      · have hinner : ∀ j' : Fin (N - 1),
            (∑ k' : Fin (N - 2),
              if s.edge = s.edge ∧ s.i = s.i ∧ k' = s.k ∧
                (j'.val + 1 = s.j.val ∨ j'.val = s.j.val)
              then z (.bulkY s.edge s.i j' k') else 0) =
            (if j'.val + 1 = s.j.val then z (.bulkY s.edge s.i j' s.k) else 0) +
            (if j'.val = s.j.val then z (.bulkY s.edge s.i j' s.k) else 0) := by
          intro j'
          rw [Finset.sum_eq_single s.k]
          · by_cases h1 : j'.val + 1 = s.j.val
            · have h2 : j'.val ≠ s.j.val := by omega
              simp [h1, h2]
            · simp [h1]
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl fun _ _ ↦ hinner _, Finset.sum_add_distrib]
        congr 1
        · by_cases hpos : 0 < s.j.val
          · rw [dite_true_eq hpos, Finset.sum_eq_single ⟨s.j.val - 1, by omega⟩]
            · simp [show s.j.val - 1 + 1 = s.j.val by omega]
            · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext (by dsimp only; omega))
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [dite_false_eq hpos]; refine Finset.sum_eq_zero fun j' _ ↦ ite_false_eq (by omega)
        · by_cases hlt : s.j.val + 1 < N
          · rw [dite_true_eq hlt, Finset.sum_eq_single ⟨s.j.val, by omega⟩]
            · simp
            · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [dite_false_eq hlt]; refine Finset.sum_eq_zero fun j' _ ↦ ite_false_eq (by omega)
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hZpair :
      (if s.k.val = 0 then z (.weld (G.src s.edge) s.i s.j) else 0) +
      (if s.k.val = N - 3 then z (.weld (G.dst s.edge) s.i s.j) else 0) +
      ((if h : 0 < s.k.val then z (.bulkZ s.edge s.i s.j ⟨s.k.val - 1, by omega⟩) else 0) +
       (if h : s.k.val < N - 3 then z (.bulkZ s.edge s.i s.j ⟨s.k.val, by omega⟩) else 0)) =
      z (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) +
      z (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) := by
    have hlow : z (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) =
        (if s.k.val = 0 then z (.weld (G.src s.edge) s.i s.j) else 0) +
        (if h : 0 < s.k.val then z (.bulkZ s.edge s.i s.j ⟨s.k.val - 1, by omega⟩) else 0) := by
      simp only [zEdgeQubit]
      by_cases h0 : s.k.val = 0
      · rw [dite_true_eq h0, ite_true_eq h0, dite_false_eq (by omega), add_zero]
      · have hpos : 0 < s.k.val := by omega
        have hnot : s.k.val ≠ N - 2 := by omega
        rw [dite_false_eq h0, dite_false_eq hnot, ite_false_eq h0, dite_true_eq hpos, zero_add]
    have hhi : z (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) =
        (if s.k.val = N - 3 then z (.weld (G.dst s.edge) s.i s.j) else 0) +
        (if h : s.k.val < N - 3 then z (.bulkZ s.edge s.i s.j ⟨s.k.val, by omega⟩) else 0) := by
      simp only [zEdgeQubit]
      rw [dite_false_eq (by omega)]
      by_cases htop : s.k.val = N - 3
      · have htop' : s.k.val + 1 = N - 2 := by omega
        rw [dite_true_eq htop', ite_true_eq htop, dite_false_eq (by omega), add_zero]
      · have hlt : s.k.val < N - 3 := by omega
        have htop' : s.k.val + 1 ≠ N - 2 := by omega
        rw [dite_false_eq htop', ite_false_eq htop, dite_true_eq hlt, zero_add]
        simp
    rw [hlow, hhi]; ring
  rw [hW, hBZ, hBX, hBY, hZpair]
  ring

/-- Exact closed-form evaluation of `weldedHZ *ᵥ x` on each of the 5 plaquette types. -/
theorem weldedHZ_mulVec_horiz (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2)
    (e : E) (i j : Fin (N - 1)) (k : Fin (N - 2)) :
    (weldedHZ G N hN *ᵥ x) (.horiz e i j k) =
      x (.bulkX e i ⟨j.val, by omega⟩ k) + x (.bulkX e i ⟨j.val + 1, by omega⟩ k) +
      x (.bulkY e ⟨i.val, by omega⟩ j k) + x (.bulkY e ⟨i.val + 1, by omega⟩ j k) := by
  rw [Matrix.mulVec, dotProduct, sum_weldedQubit]
  have h1 : (∑ v : V, ∑ i' : Fin N, ∑ j' : Fin N,
      weldedHZ G N hN (.horiz e i j k) (.weld v i' j') * x (.weld v i' j')) = 0 := by
    simp [weldedHZ]
  have h2 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin N, ∑ k' : Fin (N - 3),
      weldedHZ G N hN (.horiz e i j k) (.bulkZ e' i' j' k') * x (.bulkZ e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h3 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.horiz e i j k) (.bulkX e' i' j' k') * x (.bulkX e' i' j' k')) =
      x (.bulkX e i ⟨j.val, by omega⟩ k) + x (.bulkX e i ⟨j.val + 1, by omega⟩ k) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single i]
      · have hsp : ∀ j' : Fin N,
            (∑ k' : Fin (N - 2),
              if e = e ∧ i = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1)
              then x (.bulkX e i j' k') else 0) =
            (if j'.val = j.val then x (.bulkX e i j' k) else 0) +
            (if j'.val = j.val + 1 then x (.bulkX e i j' k) else 0) := by
          intro j'
          rw [Finset.sum_eq_single k]
          · by_cases h : j'.val = j.val
            · simp [h]
            · simp [h]
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
          · simp
          · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
          · simp
          · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h4 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.horiz e i j k) (.bulkY e' i' j' k') * x (.bulkY e' i' j' k')) =
      x (.bulkY e ⟨i.val, by omega⟩ j k) + x (.bulkY e ⟨i.val + 1, by omega⟩ j k) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e]
    · have hsp : ∀ i' : Fin N,
          (∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
            if e = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1)
            then x (.bulkY e i' j' k') else 0) =
          (if i'.val = i.val then x (.bulkY e i' j k) else 0) +
          (if i'.val = i.val + 1 then x (.bulkY e i' j k) else 0) := by
        intro i'
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · by_cases h : i'.val = i.val
            · simp [h]
            · simp [h]
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp
        · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3, h4]; ring

theorem weldedHZ_mulVec_intXZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2)
    (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3)) :
    (weldedHZ G N hN *ᵥ x) (.intXZ e i j k) =
      x (.bulkZ e ⟨i.val, by omega⟩ j k) + x (.bulkZ e ⟨i.val + 1, by omega⟩ j k) +
      x (.bulkX e i j ⟨k.val, by omega⟩) + x (.bulkX e i j ⟨k.val + 1, by omega⟩) := by
  rw [Matrix.mulVec, dotProduct, sum_weldedQubit]
  have h1 : (∑ v : V, ∑ i' : Fin N, ∑ j' : Fin N,
      weldedHZ G N hN (.intXZ e i j k) (.weld v i' j') * x (.weld v i' j')) = 0 := by
    simp [weldedHZ]
  have h4 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.intXZ e i j k) (.bulkY e' i' j' k') * x (.bulkY e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h2 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin N, ∑ k' : Fin (N - 3),
      weldedHZ G N hN (.intXZ e i j k) (.bulkZ e' i' j' k') * x (.bulkZ e' i' j' k')) =
      x (.bulkZ e ⟨i.val, by omega⟩ j k) + x (.bulkZ e ⟨i.val + 1, by omega⟩ j k) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e]
    · have hsp : ∀ i' : Fin N,
          (∑ j' : Fin N, ∑ k' : Fin (N - 3),
            if e = e ∧ j' = j ∧ k' = k ∧ (i'.val = i.val ∨ i'.val = i.val + 1)
            then x (.bulkZ e i' j' k') else 0) =
          (if i'.val = i.val then x (.bulkZ e i' j k) else 0) +
          (if i'.val = i.val + 1 then x (.bulkZ e i' j k) else 0) := by
        intro i'
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · by_cases h : i'.val = i.val
            · simp [h]
            · simp [h]
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp
        · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h3 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.intXZ e i j k) (.bulkX e' i' j' k') * x (.bulkX e' i' j' k')) =
      x (.bulkX e i j ⟨k.val, by omega⟩) + x (.bulkX e i j ⟨k.val + 1, by omega⟩) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have hsp : ∀ k' : Fin (N - 2),
              (if e = e ∧ i = i ∧ j = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1)
                then x (.bulkX e i j k') else 0) =
              (if k'.val = k.val then x (.bulkX e i j k') else 0) +
              (if k'.val = k.val + 1 then x (.bulkX e i j k') else 0) := by
            intro k'
            by_cases h : k'.val = k.val
            · simp [h]
            · simp [h]
          rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
            · simp
            · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
            · simp
            · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h)
            · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3, h4]; ring

theorem weldedHZ_mulVec_intYZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2)
    (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3)) :
    (weldedHZ G N hN *ᵥ x) (.intYZ e i j k) =
      x (.bulkZ e i ⟨j.val, by omega⟩ k) + x (.bulkZ e i ⟨j.val + 1, by omega⟩ k) +
      x (.bulkY e i j ⟨k.val, by omega⟩) + x (.bulkY e i j ⟨k.val + 1, by omega⟩) := by
  rw [Matrix.mulVec, dotProduct, sum_weldedQubit]
  have h1 : (∑ v : V, ∑ i' : Fin N, ∑ j' : Fin N,
      weldedHZ G N hN (.intYZ e i j k) (.weld v i' j') * x (.weld v i' j')) = 0 := by
    simp [weldedHZ]
  have h3 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.intYZ e i j k) (.bulkX e' i' j' k') * x (.bulkX e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h2 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin N, ∑ k' : Fin (N - 3),
      weldedHZ G N hN (.intYZ e i j k) (.bulkZ e' i' j' k') * x (.bulkZ e' i' j' k')) =
      x (.bulkZ e i ⟨j.val, by omega⟩ k) + x (.bulkZ e i ⟨j.val + 1, by omega⟩ k) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single i]
      · have hsp : ∀ j' : Fin N,
            (∑ k' : Fin (N - 3),
              if e = e ∧ i = i ∧ k' = k ∧ (j'.val = j.val ∨ j'.val = j.val + 1)
              then x (.bulkZ e i j' k') else 0) =
            (if j'.val = j.val then x (.bulkZ e i j' k) else 0) +
            (if j'.val = j.val + 1 then x (.bulkZ e i j' k) else 0) := by
          intro j'
          rw [Finset.sum_eq_single k]
          · by_cases h : j'.val = j.val
            · simp [h]
            · simp [h]
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
          · simp
          · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
          · simp
          · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h4 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.intYZ e i j k) (.bulkY e' i' j' k') * x (.bulkY e' i' j' k')) =
      x (.bulkY e i j ⟨k.val, by omega⟩) + x (.bulkY e i j ⟨k.val + 1, by omega⟩) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have hsp : ∀ k' : Fin (N - 2),
              (if e = e ∧ i = i ∧ j = j ∧ (k'.val = k.val ∨ k'.val = k.val + 1)
                then x (.bulkY e i j k') else 0) =
              (if k'.val = k.val then x (.bulkY e i j k') else 0) +
              (if k'.val = k.val + 1 then x (.bulkY e i j k') else 0) := by
            intro k'
            by_cases h : k'.val = k.val
            · simp [h]
            · simp [h]
          rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
            · simp
            · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
            · simp
            · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h)
            · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3, h4]; ring

theorem weldedHZ_mulVec_weldX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2)
    (v : V) (i : Fin (N - 1)) (j : Fin N) :
    (weldedHZ G N hN *ᵥ x) (.weldX v i j) =
      x (.weld v ⟨i.val, by omega⟩ j) + x (.weld v ⟨i.val + 1, by omega⟩ j) +
      (∑ e : E, if G.src e = v then x (.bulkX e i j ⟨0, by omega⟩) else 0) +
      (∑ e : E, if G.dst e = v then x (.bulkX e i j ⟨N - 3, by omega⟩) else 0) := by
  rw [Matrix.mulVec, dotProduct, sum_weldedQubit]
  have h2 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin N, ∑ k' : Fin (N - 3),
      weldedHZ G N hN (.weldX v i j) (.bulkZ e' i' j' k') * x (.bulkZ e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h4 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.weldX v i j) (.bulkY e' i' j' k') * x (.bulkY e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h1 : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin N,
      weldedHZ G N hN (.weldX v i j) (.weld v' i' j') * x (.weld v' i' j')) =
      x (.weld v ⟨i.val, by omega⟩ j) + x (.weld v ⟨i.val + 1, by omega⟩ j) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single v]
    · have hsp : ∀ i' : Fin N,
          (∑ j' : Fin N,
            if v = v ∧ j' = j ∧ (i'.val = i.val ∨ i'.val = i.val + 1)
            then x (.weld v i' j') else 0) =
          (if i'.val = i.val then x (.weld v i' j) else 0) +
          (if i'.val = i.val + 1 then x (.weld v i' j) else 0) := by
        intro i'
        rw [Finset.sum_eq_single j]
        · by_cases h : i'.val = i.val
          · simp [h]
          · simp [h]
        · intro j' _ hj'; simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp
        · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hv']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h3 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.weldX v i j) (.bulkX e' i' j' k') * x (.bulkX e' i' j' k')) =
      (∑ e : E, if G.src e = v then x (.bulkX e i j ⟨0, by omega⟩) else 0) +
      (∑ e : E, if G.dst e = v then x (.bulkX e i j ⟨N - 3, by omega⟩) else 0) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hsp : ∀ k' : Fin (N - 2),
            (if i = i ∧ j = j ∧ ((G.src e = v ∧ k'.val = 0) ∨ (G.dst e = v ∧ k'.val = N - 3))
              then x (.bulkX e i j k') else 0) =
            (if G.src e = v ∧ k'.val = 0 then x (.bulkX e i j k') else 0) +
            (if G.dst e = v ∧ k'.val = N - 3 then x (.bulkX e i j k') else 0) := by
          intro k'
          by_cases hs : G.src e = v
          · have hd : G.dst e ≠ v := by rw [← hs]; exact (G.ne_endpoints e).symm
            simp [hs, hd]
          · simp [hs]
        rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h.2)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single ⟨N - 3, by omega⟩]
          · simp
          · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h.2)
          · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3, h4]; ring

theorem weldedHZ_mulVec_weldY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (x : WeldedQubit V E N → ZMod 2)
    (v : V) (i : Fin N) (j : Fin (N - 1)) :
    (weldedHZ G N hN *ᵥ x) (.weldY v i j) =
      x (.weld v i ⟨j.val, by omega⟩) + x (.weld v i ⟨j.val + 1, by omega⟩) +
      (∑ e : E, if G.src e = v then x (.bulkY e i j ⟨0, by omega⟩) else 0) +
      (∑ e : E, if G.dst e = v then x (.bulkY e i j ⟨N - 3, by omega⟩) else 0) := by
  rw [Matrix.mulVec, dotProduct, sum_weldedQubit]
  have h2 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin N, ∑ k' : Fin (N - 3),
      weldedHZ G N hN (.weldY v i j) (.bulkZ e' i' j' k') * x (.bulkZ e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h3 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.weldY v i j) (.bulkX e' i' j' k') * x (.bulkX e' i' j' k')) = 0 := by
    simp [weldedHZ]
  have h1 : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin N,
      weldedHZ G N hN (.weldY v i j) (.weld v' i' j') * x (.weld v' i' j')) =
      x (.weld v i ⟨j.val, by omega⟩) + x (.weld v i ⟨j.val + 1, by omega⟩) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single i]
      · have hsp : ∀ j' : Fin N,
            (if v = v ∧ i = i ∧ (j'.val = j.val ∨ j'.val = j.val + 1)
              then x (.weld v i j') else 0) =
            (if j'.val = j.val then x (.weld v i j') else 0) +
            (if j'.val = j.val + 1 then x (.weld v i j') else 0) := by
          intro j'
          by_cases h : j'.val = j.val
          · simp [h]
          · simp [h]
        rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
          · simp
          · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
          · simp
          · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
          · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hv']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h4 : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
      weldedHZ G N hN (.weldY v i j) (.bulkY e' i' j' k') * x (.bulkY e' i' j' k')) =
      (∑ e : E, if G.src e = v then x (.bulkY e i j ⟨0, by omega⟩) else 0) +
      (∑ e : E, if G.dst e = v then x (.bulkY e i j ⟨N - 3, by omega⟩) else 0) := by
    simp only [weldedHZ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hsp : ∀ k' : Fin (N - 2),
            (if i = i ∧ j = j ∧ ((G.src e = v ∧ k'.val = 0) ∨ (G.dst e = v ∧ k'.val = N - 3))
              then x (.bulkY e i j k') else 0) =
            (if G.src e = v ∧ k'.val = 0 then x (.bulkY e i j k') else 0) +
            (if G.dst e = v ∧ k'.val = N - 3 then x (.bulkY e i j k') else 0) := by
          intro k'
          by_cases hs : G.src e = v
          · have hd : G.dst e ≠ v := by rw [← hs]; exact (G.ne_endpoints e).symm
            simp [hs, hd]
          · simp [hs]
        rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h.2)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single ⟨N - 3, by omega⟩]
          · simp
          · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h.2)
          · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3, h4]; ring

end WeldedSolidDef

end Papers.arxiv_1406_4227
