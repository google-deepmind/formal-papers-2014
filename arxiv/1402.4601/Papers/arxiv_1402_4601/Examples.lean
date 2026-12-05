module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Love Forsberg, "Effective Representations
   of Path Semigroups", arXiv:1402.4601v1, https://arxiv.org/abs/1402.4601v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_4601.TruncatedEffectiveDim
public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph

import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.List.TakeWhile
import TauCeti.Combinatorics.Quiver.Prefunctor
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Examples and Special Cases for Truncated Path Semigroups

Formalization of Section 4 of Love Forsberg's *Effective Representations of Path Semigroups*:
quivers with cycles at every vertex (Subsection 4.1), quivers of type `A_n` (Subsection 4.2), the
repaired type-`A_n` formula for `P_N` (`main.tex:516` writes `eff.dim_k(P)` for `eff.dim_k(P_N)`,
failing on `A_3` `0 → 1 → 2` at `N = 2` where `eff.dim_k(P) = 3 ≠ 4`), and joint non-vacuity
witnesses over `ℚ` and `ℝ`.

## Main declarations

* `effectiveDim_truncatedPathSemigroup_of_forall_cycle`: formula `eff.dim_k(P_N) = N * |Q_0|`.
* `TypeAVertex`, `orderedSegments`, `typeAFormula`, `IsSimpleOrientedGraph`,
  `nonempty_quiverEquiv_typeA_of_pathGraph_iso`, `effectiveDim_typeA_truncatedPathSemigroup`,
  `effectiveDim_truncatedPathSemigroup_of_pathGraph_iso`: type-`A_n` classification and formula.
* `typeA_pathSemigroup_effectiveDim_eq_three`, `typeA_pathSemigroup_effectiveDim_ne_formula`:
  `A_3` counterexample.

## Source correspondence

* Section 4, `main.tex` lines 509–525 (`arXiv:1402.4601v1`):
  - Subsection 4.1 (`main.tex:511–512`):
    `effectiveDim_truncatedPathSemigroup_of_forall_cycle`.
  - Subsection 4.2 (`main.tex:514–525`): `TypeAVertex`, `orderedSegments`,
    `typeAFormula`, `effectiveDim_typeA_truncatedPathSemigroup`,
    `effectiveDim_truncatedPathSemigroup_of_pathGraph_iso`.

## Formalization notes

* In Subsection 4.2 (`main.tex:516`), the displayed formula writes `eff.dim_k(P)` for the
  untruncated path semigroup instead of `eff.dim_k(P_N)` and omits the field assumption
  `CharZero k ∨ Uncountable k`; refuted as literally printed by
  `typeA_pathSemigroup_effectiveDim_ne_formula` and proved in sharp repaired form by
  `effectiveDim_typeA_truncatedPathSemigroup` and
  `effectiveDim_truncatedPathSemigroup_of_pathGraph_iso`.
-/

public section

namespace Papers.arxiv_1402_4601

open TauCeti TauCeti.Quiver

universe u u' v v' w

/-! ### Quivers with cycles at every vertex -/

/-- Minimal effective dimension of `TruncatedPathSemigroup Q N` when every vertex of `Q` lies on
a nontrivial oriented cycle or loop, over a characteristic-zero or uncountable field. -/
theorem effectiveDim_truncatedPathSemigroup_of_forall_cycle (k : Type w) (Q : Type u) [Field k]
    [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)] [Nonempty Q] {N : ℕ} (hN : 0 < N)
    (hk : CharZero k ∨ Uncountable k) (hcyc : ∀ x : Q, ∃ c : Quiver.Path x x, 0 < c.length) :
    effectiveDim k (TruncatedPathSemigroup Q N) = ((N * Fintype.card Q : ℕ) : ℕ∞) := by
  rw [effectiveDim_truncatedPathSemigroup_eq k Q hN hk]
  have hdim : ∀ x : Q, truncTargetDim Q N x = N := fun x ↦ by
    obtain ⟨c, hc⟩ := hcyc x
    exact truncTargetDim_eq_of_lMinus_top_lPlus_top N
      (lMinus_eq_top_of_cycle Quiver.Path.nil c hc) (lPlus_eq_top_of_cycle Quiver.Path.nil c hc)
  simp [hdim, mul_comm]

/-! ### Quiver isomorphism invariance -/

private lemma totalPath_cons_heq {Q : Type u} [Quiver.{v} Q] {a₁ a₂ u₁ u₂ b₁ b₂ : Q}
    (q₁ : Quiver.Path a₁ u₁) (q₂ : Quiver.Path a₂ u₂) (α₁ : u₁ ⟶ b₁) (α₂ : u₂ ⟶ b₂)
    (hq : (⟨a₁, u₁, q₁⟩ : TotalPath Q) = ⟨a₂, u₂, q₂⟩) (hb : b₁ = b₂) (hα : HEq α₁ α₂) :
    (⟨a₁, b₁, q₁.cons α₁⟩ : TotalPath Q) = ⟨a₂, b₂, q₂.cons α₂⟩ := by
  obtain rfl := congrArg Sigma.fst hq; obtain rfl := congrArg (fun t : TotalPath Q ↦ t.2.1) hq
  obtain rfl : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp hq).2)).2
  subst hb; obtain rfl := eq_of_heq hα; rfl
private lemma totalPath_mapPath_comp {A : Type u} [Quiver.{v} A] {B : Type u'} [Quiver.{v'} B]
    (F : A ⥤q B) (G : B ⥤q A) (hObj : ∀ x, G.obj (F.obj x) = x)
    (hHom : ∀ {u b : A} (α : u ⟶ b), HEq (G.map (F.map α)) α) {a b : A} (p : Quiver.Path a b) :
    (⟨G.obj (F.obj a), G.obj (F.obj b), G.mapPath (F.mapPath p)⟩ : TotalPath A) = ⟨a, b, p⟩ :=
  match p with
  | .nil => (show ∀ {x y : A}, x = y → (⟨x, x, Quiver.Path.nil⟩ : TotalPath A) = ⟨y, y, .nil⟩
      from fun h ↦ by subst h; rfl) (hObj a)
  | .cons q α =>
    totalPath_cons_heq _ _ _ _ (totalPath_mapPath_comp F G hObj hHom q) (hObj _) (hHom α)
private noncomputable def mapPathSemigroup {V : Type u} [Quiver.{v} V] {W : Type u'}
    [Quiver.{v'} W] (e : Quiver.Equiv V W) : PathSemigroup V →ₙ* PathSemigroup W where
  toFun s := s.toOption.elim 0 fun x ↦ PathSemigroup.ofPath
    ⟨e.toPrefunctor.obj x.1, e.toPrefunctor.obj x.2.1, e.toPrefunctor.mapPath x.2.2⟩
  map_mul' a b := by
    rcases a.eq_zero_or_ofPath with rfl | ⟨⟨a₁, a₂, p⟩, rfl⟩; · simp
    rcases b.eq_zero_or_ofPath with rfl | ⟨⟨b₁, b₂, q⟩, rfl⟩; · simp
    by_cases hba : b₂ = a₁
    · subst hba; rw [PathSemigroup.ofPath_mul_ofPath_of_comp]
      simp only [PathSemigroup.toOption_ofPath, Option.elim_some]
      rw [Prefunctor.mapPath_comp, ← PathSemigroup.ofPath_mul_ofPath_of_comp]
    · rw [PathSemigroup.ofPath_mul_ofPath_of_not_comp hba]
      simp only [PathSemigroup.toOption_zero, PathSemigroup.toOption_ofPath, Option.elim_none,
        Option.elim_some]
      exact (PathSemigroup.ofPath_mul_ofPath_of_not_comp (x := ⟨_, _, _⟩) (y := ⟨_, _, _⟩)
        fun h ↦ hba (e.objEquiv.injective h)).symm
private lemma mapPathSemigroup_zero {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
    (e : Quiver.Equiv V W) : mapPathSemigroup e 0 = 0 := by
  change (0 : PathSemigroup V).toOption.elim 0 _ = 0; simp
private lemma mapPathSemigroup_ofPath {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
    (e : Quiver.Equiv V W) (x : TotalPath V) : mapPathSemigroup e (PathSemigroup.ofPath x) =
    PathSemigroup.ofPath ⟨e.toPrefunctor.obj x.1, e.toPrefunctor.obj x.2.1,
      e.toPrefunctor.mapPath x.2.2⟩ := by
  change (PathSemigroup.ofPath x).toOption.elim 0 _ = _; simp
private lemma mapPathSemigroup_reesMk_compat {V : Type u} [Quiver.{v} V] {W : Type u'}
    [Quiver.{v'} W] (e : Quiver.Equiv V W) (N : ℕ) :
    ∀ x ∈ arrowIdealPowSet V N, ∀ y ∈ arrowIdealPowSet V N,
      (TruncatedPathSemigroup.mk (Q := W) (N := N)).comp (mapPathSemigroup e) x =
        (TruncatedPathSemigroup.mk (Q := W) (N := N)).comp (mapPathSemigroup e) y := by
  have hz : ∀ x ∈ arrowIdealPowSet V N,
      (TruncatedPathSemigroup.mk (Q := W) (N := N)).comp (mapPathSemigroup e) x = 0 := by
    intro x hx; rw [mem_arrowIdealPowSet_iff] at hx
    rcases hx with rfl | ⟨⟨a, b, p⟩, rfl, hp⟩; · simp [mapPathSemigroup_zero]
    dsimp; rw [mapPathSemigroup_ofPath, ← TruncatedPathSemigroup.ofPath_def,
      TruncatedPathSemigroup.ofPath_eq_zero_iff]; dsimp only; rwa [Prefunctor.length_mapPath]
  exact fun x hx y hy ↦ by rw [hz x hx, hz y hy]
private lemma reesLift_mapPathSemigroup_cancel {A : Type u} [Quiver.{v} A] {B : Type u'}
    [Quiver.{v'} B] (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B A) (N : ℕ)
    (hObj : ∀ x, e₂.toPrefunctor.obj (e₁.toPrefunctor.obj x) = x)
    (hHom : ∀ {u b : A} (α : u ⟶ b), HEq (e₂.toPrefunctor.map (e₁.toPrefunctor.map α)) α)
    (q : TruncatedPathSemigroup A N) :
    Semigroup.reesLift (isTwoSidedIdeal_arrowIdealPowSet B N) _
      (mapPathSemigroup_reesMk_compat e₂ N)
      (Semigroup.reesLift (isTwoSidedIdeal_arrowIdealPowSet A N) _
        (mapPathSemigroup_reesMk_compat e₁ N) q) = q := by
  induction q using Semigroup.ReesQuotient.inductionOn with | h s =>
  rw [Semigroup.reesLift_reesMk]; dsimp only [MulHom.comp_apply]
  (conv_lhs => arg 2; rw [TruncatedPathSemigroup.mk_def]); rw [Semigroup.reesLift_reesMk]
  rcases s.eq_zero_or_ofPath with rfl | ⟨⟨a, b, p⟩, rfl⟩
  · simp [mapPathSemigroup_zero, ← TruncatedPathSemigroup.mk_def]
  · dsimp only [MulHom.comp_apply]; rw [mapPathSemigroup_ofPath, mapPathSemigroup_ofPath,
      totalPath_mapPath_comp _ _ hObj hHom, ← TruncatedPathSemigroup.mk_def]

/-- Semigroup isomorphism between truncated path semigroups induced by a quiver isomorphism. -/
noncomputable def truncatedPathSemigroupEquivOfQuiverEquiv {V : Type u} [Quiver.{v} V]
    {W : Type u'} [Quiver.{v'} W] (e : Quiver.Equiv V W) (N : ℕ) :
    TruncatedPathSemigroup V N ≃* TruncatedPathSemigroup W N where
  toFun := Semigroup.reesLift (isTwoSidedIdeal_arrowIdealPowSet V N) _
    (mapPathSemigroup_reesMk_compat e N)
  invFun := Semigroup.reesLift (isTwoSidedIdeal_arrowIdealPowSet W N) _
    (mapPathSemigroup_reesMk_compat e.symm N)
  map_mul' := (Semigroup.reesLift (isTwoSidedIdeal_arrowIdealPowSet V N) _
    (mapPathSemigroup_reesMk_compat e N)).map_mul
  left_inv := reesLift_mapPathSemigroup_cancel e e.symm N e.objEquiv.symm_apply_apply
    fun {u b} α ↦ by
      have aux : ∀ {u' b'} (hu : u' = u) (hb : b' = b) {x : e.objEquiv u' ⟶ e.objEquiv b'},
          HEq x (e.homEquiv α) → HEq (e.homEquiv.symm x) α := by
        rintro _ _ rfl rfl _ hx; obtain rfl := eq_of_heq hx
        exact heq_of_eq (e.homEquiv.symm_apply_apply α)
      exact aux (e.objEquiv.symm_apply_apply u) (e.objEquiv.symm_apply_apply b)
        (Quiver.Hom.cast_heq _ _ _)
  right_inv := reesLift_mapPathSemigroup_cancel e.symm e N e.objEquiv.apply_symm_apply
    fun α ↦ (heq_of_eq (e.homEquiv.apply_symm_apply _)).trans (Quiver.Hom.cast_heq _ _ _)

/-- Effective dimension of `TruncatedPathSemigroup Q N` is invariant under quiver isomorphism. -/
theorem effectiveDim_truncatedPathSemigroup_congr (k : Type w) {Q₁ : Type u} {Q₂ : Type u'}
    [Field k] [Quiver.{v} Q₁] [Quiver.{v'} Q₂] (e : Quiver.Equiv Q₁ Q₂) (N : ℕ) :
    effectiveDim k (TruncatedPathSemigroup Q₁ N) =
      effectiveDim k (TruncatedPathSemigroup Q₂ N) :=
  effectiveDim_congr (truncatedPathSemigroupEquivOfQuiverEquiv e N)

/-! ### Quivers of type `A_n` and ordered segments -/

/-- Vertices of the standard type-`A_n` quiver specified by a list `dirs` of `n - 1` edge
orientations (`true` for `i → i + 1`, `false` for `i + 1 → i`). -/
@[ext] structure TypeAVertex (dirs : List Bool) : Type where
  /-- Vertex coordinate in `Fin (dirs.length + 1)`. -/
  val : Fin (dirs.length + 1)
  deriving DecidableEq

/-- Fintype instance on `TypeAVertex dirs` via `Fin (dirs.length + 1)`. -/
instance (dirs : List Bool) : Fintype (TypeAVertex dirs) := Fintype.ofEquiv _
  ⟨TypeAVertex.mk, TypeAVertex.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Nonempty instance on `TypeAVertex dirs` (at least one vertex `0`). -/
instance (dirs : List Bool) : Nonempty (TypeAVertex dirs) := ⟨⟨0⟩⟩

/-- Cardinality of the vertex set of `TypeAVertex dirs`. -/
lemma card_typeAVertex (dirs : List Bool) :
    Fintype.card (TypeAVertex dirs) = dirs.length + 1 := by
  rw [Fintype.card_congr (⟨TypeAVertex.val, TypeAVertex.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    TypeAVertex dirs ≃ Fin (dirs.length + 1)), Fintype.card_fin]

/-- Quiver structure on `TypeAVertex dirs`: edge `i` goes `i → i + 1` when `dirs[i] = true`
and `i + 1 → i` when `dirs[i] = false`. -/
instance (dirs : List Bool) : Quiver.{0} (TypeAVertex dirs) where
  Hom a b := PLift
    ((∃ h : a.val.1 < dirs.length, a.val.1 + 1 = b.val.1 ∧ dirs[a.val.1] = true) ∨
     (∃ h : b.val.1 < dirs.length, b.val.1 + 1 = a.val.1 ∧ dirs[b.val.1] = false))

/-- Arrows between two vertices in `TypeAVertex dirs` are subsingleton. -/
instance (dirs : List Bool) (a b : TypeAVertex dirs) : Subsingleton (a ⟶ b) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Characterization of existence of an arrow between two vertices in `TypeAVertex dirs`. -/
lemma typeAVertex_hom_iff {dirs : List Bool} {a b : TypeAVertex dirs} : Nonempty (a ⟶ b) ↔
    (∃ h : a.val.1 < dirs.length, a.val.1 + 1 = b.val.1 ∧ dirs[a.val.1] = true) ∨
    (∃ h : b.val.1 < dirs.length, b.val.1 + 1 = a.val.1 ∧ dirs[b.val.1] = false) :=
  ⟨fun ⟨f⟩ ↦ f.down, fun h ↦ ⟨⟨h⟩⟩⟩

private def typeAFwd {dirs : List Bool} {i : ℕ} (hi : i < dirs.length) (hd : dirs[i] = true) :
    (⟨⟨i, by omega⟩⟩ : TypeAVertex dirs) ⟶ ⟨⟨i + 1, by omega⟩⟩ := ⟨Or.inl ⟨hi, rfl, hd⟩⟩
private def typeABwd {dirs : List Bool} {i : ℕ} (hi : i < dirs.length) (hd : dirs[i] = false) :
    (⟨⟨i + 1, by omega⟩⟩ : TypeAVertex dirs) ⟶ ⟨⟨i, by omega⟩⟩ := ⟨Or.inr ⟨hi, rfl, hd⟩⟩

/-- A quiver is a simple oriented graph if it has no self-loops and at most one arrow between any
two vertices across both directions. -/
def IsSimpleOrientedGraph (Q : Type u) [Quiver.{v} Q] : Prop :=
  (∀ x : Q, IsEmpty (x ⟶ x)) ∧ ∀ a b : Q, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a))

/-- Definitional characterization of `IsSimpleOrientedGraph`. -/
lemma isSimpleOrientedGraph_def (Q : Type u) [Quiver.{v} Q] : IsSimpleOrientedGraph Q ↔
    (∀ x : Q, IsEmpty (x ⟶ x)) ∧ ∀ a b : Q, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a)) := Iff.rfl

/-- Every `TypeAVertex dirs` quiver is a simple oriented graph. -/
lemma isSimpleOrientedGraph_typeAVertex (dirs : List Bool) :
    IsSimpleOrientedGraph (TypeAVertex dirs) := by
  refine ⟨fun x ↦ ⟨fun f ↦ ?_⟩, fun a b ↦ ⟨fun u v ↦ ?_⟩⟩
  · rcases f.down with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · rcases u with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ <;> rcases v with ⟨⟨v⟩⟩ | ⟨⟨v⟩⟩ <;> try rfl
    all_goals rcases u with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;>
      rcases v with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> first | omega | cases h1.symm.trans h2

/-- Every simple oriented graph whose underlying simple graph is isomorphic to `pathGraph n`
(`0 < n`) is quiver-isomorphic to `TypeAVertex dirs` for some orientation vector `dirs`. -/
theorem nonempty_quiverEquiv_typeA_of_pathGraph_iso {Q : Type u} [Quiver.{v} Q] {n : ℕ}
    (hn : 0 < n) (hsimp : IsSimpleOrientedGraph Q)
    (e : TauCeti.Quiver.underlyingGraph Q ≃g SimpleGraph.pathGraph n) :
    ∃ dirs : List Bool, dirs.length + 1 = n ∧ Nonempty (Quiver.Equiv Q (TypeAVertex dirs)) := by
  classical
  let dirs : List Bool := List.ofFn fun i : Fin (n - 1) ↦
    decide (Nonempty (e.symm ⟨i.1, by omega⟩ ⟶ e.symm ⟨i.1 + 1, by omega⟩))
  have hdirs : dirs.length + 1 = n := by simp [dirs, Nat.sub_add_cancel hn]
  refine ⟨dirs, hdirs, ⟨?_⟩⟩
  let obj : Q ≃ TypeAVertex dirs := ⟨fun q ↦ ⟨⟨(e q).1, by have := (e q).2; omega⟩⟩,
    fun v ↦ e.symm ⟨v.val.1, by have := v.val.2; omega⟩, fun q ↦ by simp, fun v ↦ by ext; simp⟩
  have hsubQ : ∀ a b : Q, Subsingleton (a ⟶ b) := fun a b ↦ ⟨fun f g ↦
    Sum.inl.inj ((hsimp.2 a b).elim (Sum.inl f) (Sum.inl g))⟩
  have hiff : ∀ a b : Q, Nonempty (a ⟶ b) ↔ Nonempty (obj a ⟶ obj b) := fun a b ↦ by
    have hsucc : ∀ (x y : Q) (_ : (e x).1 + 1 = (e y).1),
        (Nonempty (x ⟶ y) ↔ dirs[(e x).1]'(by have := (e y).2; omega) = true) := fun x y hxy ↦ by
      dsimp [dirs]; rw [List.getElem_ofFn, decide_eq_true_eq, show e.symm ⟨(e x).1, (e x).2⟩ = x
        by simp, show e.symm ⟨(e x).1 + 1, by have := (e y).2; omega⟩ = y from
        e.symm_apply_eq.mpr (Fin.ext hxy)]
    constructor
    · intro ⟨f⟩
      have hadj := TauCeti.Quiver.underlyingGraph_adj_of_hom f fun h ↦ (hsimp.1 a).elim (h ▸ f)
      rw [SimpleGraph.Iso.adj_iff_of_pathGraph e] at hadj; rw [typeAVertex_hom_iff]
      rcases hadj with h1 | h2
      · exact Or.inl ⟨by have := (e b).2; dsimp [obj]; omega, h1, (hsucc a b h1).mp ⟨f⟩⟩
      · refine Or.inr ⟨by have := (e a).2; dsimp [obj]; omega, h2, Bool.eq_false_iff.mpr fun ht ↦
          by obtain ⟨g⟩ := (hsucc b a h2).mpr ht
             exact Sum.inl_ne_inr ((hsimp.2 a b).elim (Sum.inl f) (Sum.inr g))⟩
    · intro h; rw [typeAVertex_hom_iff] at h
      rcases h with ⟨_, heq, htrue⟩ | ⟨_, heq, hfalse⟩; · exact (hsucc a b heq).mpr htrue
      · rcases (TauCeti.Quiver.underlyingGraph_adj.mp
          ((SimpleGraph.Iso.adj_iff_of_pathGraph e b a).mpr (Or.inl heq))).2 with hba | hab
        · dsimp [obj] at heq hfalse; cases ((hsucc b a heq).mp hba).symm.trans hfalse
        · exact hab
  refine ⟨obj, fun {a b} ↦ let _ := hsubQ a b; ⟨fun f ↦ Classical.choice ((hiff a b).mp ⟨f⟩),
    fun g ↦ Classical.choice ((hiff a b).mpr ⟨g⟩),
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- Contiguous maximal constant-orientation segment vertex counts `(n₁, ..., n_k)` of `dirs`. -/
def orderedSegments : List Bool → List ℕ
  | [] => []
  | b :: bs => ((bs.takeWhile (· == b)).length + 2) :: orderedSegments (bs.dropWhile (· == b))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le (· == b) bs)

/-- Base case of `orderedSegments` on an empty orientation list. -/
lemma orderedSegments_nil : orderedSegments [] = [] := by rw [orderedSegments]

/-- Recursive unfolding of `orderedSegments` on a nonempty orientation list. -/
lemma orderedSegments_cons (b : Bool) (bs : List Bool) : orderedSegments (b :: bs) =
    ((bs.takeWhile (· == b)).length + 2) :: orderedSegments (bs.dropWhile (· == b)) := by
  rw [orderedSegments]

/-- Type-`A_n` effective dimension formula as a function of truncation level `N` and segment
vertex counts `segs`. -/
def typeAFormula (N : ℕ) (segs : List ℕ) : ℕ :=
  1 + ((segs.filter fun m ↦ decide (N < m)).map fun m ↦ N * (m + 1 - N) - 1).sum +
    ((segs.filter fun m ↦ decide (m ≤ N)).map (· - 1)).sum

/-- Definitional unfolding of `typeAFormula`. -/
lemma typeAFormula_def (N : ℕ) (segs : List ℕ) : typeAFormula N segs =
    1 + ((segs.filter fun m ↦ decide (N < m)).map fun m ↦ N * (m + 1 - N) - 1).sum +
      ((segs.filter fun m ↦ decide (m ≤ N)).map (· - 1)).sum := by rfl

private lemma typeAFormula_cons (N m : ℕ) (segs : List ℕ) : typeAFormula N (m :: segs) =
    (if N < m then N * (m + 1 - N) - 1 else m - 1) + typeAFormula N segs := by
  rw [typeAFormula_def, typeAFormula_def]
  by_cases h : N < m <;> simp [h, show m ≤ N ↔ ¬ N < m by omega] <;> omega
private lemma takeWhile_dropWhile_spec (b : Bool) (bs : List Bool) :
    let k := (bs.takeWhile (· == b)).length; let rest := bs.dropWhile (· == b)
    k + rest.length = bs.length ∧ (∀ i, i < k → ∃ _ : i < bs.length, bs[i] = b) ∧
      (∀ (j : ℕ) (hj : j < rest.length), ∃ _ : k + j < bs.length, bs[k + j] = rest[j]'hj) ∧
      (∀ h0 : 0 < rest.length, rest[0]'h0 = !b) := by
  intro k rest; have hcat : bs.takeWhile (· == b) ++ rest = bs := List.takeWhile_append_dropWhile
  have hlen : k + rest.length = bs.length := by rw [← List.length_append, hcat]
  refine ⟨hlen, fun i hi ↦ ⟨by omega, ?_⟩, fun j hj ↦ ⟨by omega, ?_⟩, fun h0 ↦ ?_⟩
  · have hmem := List.mem_takeWhile_imp (List.getElem_mem hi); simp only [beq_iff_eq] at hmem
    have hget := List.getElem_append_left (as := bs.takeWhile (· == b)) (bs := rest) hi
      (h' := by rw [hcat]; omega); simp only [hcat] at hget; exact hget.trans hmem
  · have hget := List.getElem_append_right (as := bs.takeWhile (· == b)) (bs := rest)
      (Nat.le_add_right k j) (h₂ := by rw [hcat]; omega)
    simp only [hcat, k, Nat.add_sub_cancel_left] at hget; exact hget
  · have hnot := List.dropWhile_get_zero_not (· == b) bs h0
    simp only [List.get_eq_getElem, beq_iff_eq] at hnot
    cases b <;> cases h : rest[0]'h0 <;> simp_all [rest]
private lemma typeA_firstSeg_dirs (b : Bool) (bs : List Bool) :
    (bs.takeWhile (· == b)).length + 1 + (bs.dropWhile (· == b)).length = (b :: bs).length ∧
      (∀ t (ht : t < (bs.takeWhile (· == b)).length + 1),
        (b :: bs)[t]'(by have := (takeWhile_dropWhile_spec b bs).1; simp; omega) = b) ∧
      (∀ hk : (bs.takeWhile (· == b)).length + 1 < (b :: bs).length,
        (b :: bs)[(bs.takeWhile (· == b)).length + 1] = !b) ∧
      (∀ t (ht : t < (bs.dropWhile (· == b)).length),
        (b :: bs)[(bs.takeWhile (· == b)).length + 1 + t]'(by
          have := (takeWhile_dropWhile_spec b bs).1; simp; omega) =
          (bs.dropWhile (· == b))[t]) := by
  obtain ⟨hlen, hpre, hsuf, hhead⟩ := takeWhile_dropWhile_spec b bs
  refine ⟨by simp; omega, fun t ht ↦ ?_, fun hk ↦ ?_, fun t ht ↦ ?_⟩
  · cases t with | zero => rfl | succ t' => obtain ⟨_, hv⟩ := hpre t' (by omega); exact hv
  · have h0 : 0 < (bs.dropWhile (· == b)).length := by simp at hk; omega
    simpa [Nat.add_zero, hhead h0] using (hsuf 0 h0).2
  · obtain ⟨_, hv⟩ := hsuf t ht; simp only [show (bs.takeWhile (· == b)).length + 1 + t =
      ((bs.takeWhile (· == b)).length + t) + 1 by omega, List.getElem_cons_succ]; exact hv
private lemma typeA_path_spec {dirs : List Bool} {a b : TypeAVertex dirs} (p : Quiver.Path a b) :
    (p.length = 0 ∧ a = b) ∨
    (0 < p.length ∧ a.val.1 + p.length = b.val.1 ∧
      ∀ t, t < p.length → ∃ h : a.val.1 + t < dirs.length, dirs[a.val.1 + t] = true) ∨
    (0 < p.length ∧ b.val.1 + p.length = a.val.1 ∧
      ∀ t, t < p.length → ∃ h : b.val.1 + t < dirs.length, dirs[b.val.1 + t] = false) := by
  induction p with | nil => exact Or.inl ⟨rfl, rfl⟩ | @cons u b q α ih =>
    have ha_lt := a.val.2; have hu_lt := u.val.2; have hb_lt := b.val.2
    rcases typeAVertex_hom_iff.mp ⟨α⟩ with ⟨hu, hub, hdt⟩ | ⟨hb, hbu, hdf⟩
    · rcases ih with ⟨hq0, rfl⟩ | ⟨hqpos, hqu, hqt⟩ | ⟨hqpos, _, hqf⟩
      · exact Or.inr (Or.inl ⟨by simp [hq0], by simp [hq0]; omega, fun t ht ↦
          by obtain rfl : t = 0 := (by simp [hq0] at ht; omega); exact ⟨hu, hdt⟩⟩)
      · refine Or.inr (Or.inl ⟨by simp, by simp; omega, fun t ht ↦ ?_⟩)
        rw [Quiver.Path.length_cons] at ht; by_cases hlt : t < q.length; · exact hqt t hlt
        · obtain rfl : t = q.length := (by omega); exact ⟨by omega, by simpa [hqu] using hdt⟩
      · exfalso; obtain ⟨_, hq0⟩ := hqf 0 hqpos; simp [hdt] at hq0
    · rcases ih with ⟨hq0, rfl⟩ | ⟨hqpos, hqu, hqt⟩ | ⟨hqpos, hqu, hqf⟩
      · exact Or.inr (Or.inr ⟨by simp [hq0], by simp [hq0]; omega, fun t ht ↦
          by obtain rfl : t = 0 := (by simp [hq0] at ht; omega); exact ⟨hb, hdf⟩⟩)
      · exfalso; obtain ⟨_, hql⟩ := hqt (q.length - 1) (Nat.sub_lt hqpos Nat.one_pos)
        simp [show a.val.1 + (q.length - 1) = b.val.1 by omega, hdf] at hql
      · refine Or.inr (Or.inr ⟨by simp, by simp; omega, fun t ht ↦ ?_⟩)
        rw [Quiver.Path.length_cons] at ht; rcases t with _ | t'
        · exact ⟨hb, by simpa using hdf⟩
        · obtain ⟨_, hval⟩ := hqf t' (by omega)
          exact ⟨by omega, by simpa [show b.val.1 + (t' + 1) = u.val.1 + t' by omega] using hval⟩
private lemma typeA_path_asc {dirs : List Bool} :
    ∀ (m a : ℕ) (ha : a + m ≤ dirs.length), (∀ t (ht : t < m), dirs[a + t]'(by omega) = true) →
      ∃ p : Quiver.Path (⟨⟨a, by omega⟩⟩ : TypeAVertex dirs) ⟨⟨a + m, by omega⟩⟩, p.length = m
  | 0, _, _, _ => ⟨Quiver.Path.nil, rfl⟩
  | m + 1, a, ha, hd =>
    let ⟨q, hq⟩ := typeA_path_asc m a (by omega) fun t ht ↦ hd t (by omega)
    ⟨q.cons (typeAFwd (dirs := dirs) (i := a + m) (by omega) (hd m (Nat.lt_succ_self m))),
      by simp [hq]⟩
private lemma typeA_path_desc {dirs : List Bool} :
    ∀ (m b : ℕ) (hb : b + m ≤ dirs.length), (∀ t (ht : t < m), dirs[b + t]'(by omega) = false) →
      ∃ p : Quiver.Path (⟨⟨b + m, by omega⟩⟩ : TypeAVertex dirs) ⟨⟨b, by omega⟩⟩, p.length = m
  | 0, _, _, _ => ⟨Quiver.Path.nil, rfl⟩
  | m + 1, b, hb, hd =>
    let ⟨q, hq⟩ := typeA_path_desc (dirs := dirs) m b (by omega) fun t ht ↦ hd t (by omega)
    ⟨(typeABwd (dirs := dirs) (i := b + m) (by omega) (hd m (Nat.lt_succ_self m))).toPath.comp q,
      by simp [hq, Nat.add_comm]⟩
private lemma truncTargetDim_eq_one_of_lMinus_zero {Q : Type u} [Quiver.{v} Q] {N : ℕ}
    (hN : 0 < N) {x : Q} (h : lMinus Q x = 0) : truncTargetDim Q N x = 1 := by
  rw [truncTargetDim_def, truncTargetDimENat_def, h]
  exact congrArg ENat.toNat (le_antisymm (min_le_left _ _) (le_min le_rfl (le_min le_add_self
    (le_min (ENat.natCast_le_natCast.mpr hN) (le_max_right _ _)))))
private lemma truncTargetDim_eq_one_of_lPlus_zero {Q : Type u} [Quiver.{v} Q] {N : ℕ}
    (hN : 0 < N) {x : Q} (h : lPlus Q x = 0) : truncTargetDim Q N x = 1 := by
  rw [truncTargetDim_def, truncTargetDimENat_def, h]
  exact congrArg ENat.toNat (le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
    (le_min le_add_self (le_min le_rfl (le_min (ENat.natCast_le_natCast.mpr hN)
      (le_max_right _ _)))))
private lemma truncTargetDim_of_nat {Q : Type u} [Quiver.{v} Q] (N : ℕ) {x : Q} {a b : ℕ}
    (hm : lMinus Q x = a) (hp : lPlus Q x = b) :
    truncTargetDim Q N x = min (a + 1) (min (b + 1) (min N (max (a + b + 2 - N) 1))) := by
  have hmin : ∀ p q : ℕ, min (p : ℕ∞) (q : ℕ∞) = ((min p q : ℕ) : ℕ∞) :=
    fun p q ↦ by cases le_total p q <;> simp [*]
  have hmax : ∀ p q : ℕ, max (p : ℕ∞) (q : ℕ∞) = ((max p q : ℕ) : ℕ∞) :=
    fun p q ↦ by cases le_total p q <;> simp [*]
  rw [truncTargetDim_def, truncTargetDimENat_def, hm, hp, ← Nat.cast_succ, ← Nat.cast_succ,
    show (a : ℕ∞) + b + 2 - N = ((a + b + 2 - N : ℕ) : ℕ∞) by norm_cast,
    show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, hmax, hmin, hmin, hmin, ENat.toNat_natCast]
private lemma typeA_lMinus_lPlus_first {b : Bool} {bs : List Bool} {i : ℕ}
    (hi : i < (bs.takeWhile (· == b)).length + 1) :
    let dirs := b :: bs; let k := (bs.takeWhile (· == b)).length + 1
    let v : TypeAVertex dirs :=
      ⟨⟨i, by have := (takeWhile_dropWhile_spec b bs).1; dsimp [dirs]; omega⟩⟩
    (b = true → lMinus (TypeAVertex dirs) v = i ∧ lPlus (TypeAVertex dirs) v = (k - i : ℕ)) ∧
    (b = false → lMinus (TypeAVertex dirs) v = (k - i : ℕ) ∧ lPlus (TypeAVertex dirs) v = i) := by
  intro dirs k v; obtain ⟨hk_rest, hdir_lt, hdir_k, _⟩ := typeA_firstSeg_dirs b bs
  have hk_rest' : k + (bs.dropWhile (· == b)).length = dirs.length := hk_rest
  have hk_le : k ≤ dirs.length := by omega
  have hvi : v.val.1 = i := rfl
  have hv' : (⟨⟨0 + i, by omega⟩⟩ : TypeAVertex dirs) = v :=
    TypeAVertex.ext (Fin.ext (Nat.zero_add i))
  have hopp_end : ∀ {u len : ℕ}, 0 < len → u + len = i →
      (∀ t < len, ∃ h : u + t < dirs.length, dirs[u + t] = !b) → False := fun {u len} _ _ hq ↦ by
    obtain ⟨_, hv⟩ := hq (len - 1) (by omega)
    simp only [show u + (len - 1) = i - 1 by omega] at hv; rw [hdir_lt (i - 1) (by omega)] at hv
    cases b <;> cases hv
  have hopp_start : ∀ {len : ℕ}, 0 < len →
      (∀ t < len, ∃ h : i + t < dirs.length, dirs[i + t] = !b) → False := fun hp hq ↦ by
    obtain ⟨_, hv⟩ := hq 0 hp; simp only [Nat.add_zero] at hv; rw [hdir_lt i hi] at hv
    cases b <;> cases hv
  have hle_sub : ∀ {y : TypeAVertex dirs} {len : ℕ}, i + len = y.val.1 →
      (∀ t < len, ∃ h : i + t < dirs.length, dirs[i + t] = b) → len ≤ k - i :=
    fun {y len} hxy hq ↦ by
      by_contra hgt; rw [not_le] at hgt; have := y.val.2; obtain ⟨_, hv⟩ := hq (k - i) hgt
      simp only [show i + (k - i) = k by omega] at hv; rw [hdir_k (by omega)] at hv
      cases b <;> cases hv
  have hd0 : ∀ t (ht : t < i), dirs[0 + t]'(by omega) = b :=
    fun t ht ↦ by simpa using hdir_lt t (by omega)
  have hdk : ∀ t (ht : t < k - i), dirs[i + t]'(by omega) = b := fun t ht ↦ hdir_lt _ (by omega)
  constructor <;> rintro rfl <;> refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [lMinus_def]; exact iSup₂_le fun y p ↦ Nat.cast_le.mpr (by
      rcases typeA_path_spec p with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨hp, _, hq⟩
      exacts [by omega, by omega, (hopp_start hp hq).elim])
  · obtain ⟨p, hp⟩ := typeA_path_asc (dirs := dirs) i 0 (by omega) hd0
    have hle := length_le_lMinus p; rwa [hp, hv'] at hle
  · rw [lPlus_def]; exact iSup₂_le fun y p ↦ Nat.cast_le.mpr (by
      rcases typeA_path_spec p with ⟨_, _⟩ | ⟨_, h, hq⟩ | ⟨hp, h, hq⟩
      exacts [by omega, hle_sub h hq, (hopp_end hp h hq).elim])
  · obtain ⟨p, hp⟩ := typeA_path_asc (dirs := dirs) (k - i) i (by omega) hdk
    have hle := length_le_lPlus p; rwa [hp] at hle
  · rw [lMinus_def]; exact iSup₂_le fun y p ↦ Nat.cast_le.mpr (by
      rcases typeA_path_spec p with ⟨_, _⟩ | ⟨hp, h, hq⟩ | ⟨_, h, hq⟩
      exacts [by omega, (hopp_end hp h hq).elim, hle_sub h hq])
  · obtain ⟨p, hp⟩ := typeA_path_desc (dirs := dirs) (k - i) i (by omega) hdk
    have hle := length_le_lMinus p; rwa [hp] at hle
  · rw [lPlus_def]; exact iSup₂_le fun y p ↦ Nat.cast_le.mpr (by
      rcases typeA_path_spec p with ⟨_, _⟩ | ⟨hp, _, hq⟩ | ⟨_, _, _⟩
      exacts [by omega, (hopp_start hp hq).elim, by omega])
  · obtain ⟨p, hp⟩ := typeA_path_desc (dirs := dirs) i 0 (by omega) hd0
    have hle := length_le_lPlus p; rwa [hp, hv'] at hle
private lemma typeA_lMinus_zero_of {dirs : List Bool} {i : ℕ} (hi : i ≤ dirs.length)
    (hl : ∀ _ : 0 < i, dirs[i - 1]'(by omega) = false)
    (hr : ∀ h : i < dirs.length, dirs[i] = true) :
    lMinus (TypeAVertex dirs) ⟨⟨i, by omega⟩⟩ = 0 := by
  rw [lMinus_def]; refine le_antisymm (iSup₂_le fun y p ↦ Nat.cast_le.mpr ?_) bot_le
  rcases typeA_path_spec p with ⟨_, _⟩ | ⟨hp0, hlen, hqt⟩ | ⟨hp0, _, hqf⟩; · omega
  · obtain ⟨_, hv⟩ := hqt (p.length - 1) (Nat.sub_lt hp0 Nat.one_pos); dsimp at hlen
    simp [show y.val.1 + (p.length - 1) = i - 1 by omega, hl (by omega)] at hv
  · obtain ⟨hlt, hv⟩ := hqf 0 hp0; simp [hr hlt] at hv
private lemma typeA_lPlus_zero_of {dirs : List Bool} {i : ℕ} (hi : i ≤ dirs.length)
    (hl : ∀ _ : 0 < i, dirs[i - 1]'(by omega) = true)
    (hr : ∀ h : i < dirs.length, dirs[i] = false) :
    lPlus (TypeAVertex dirs) ⟨⟨i, by omega⟩⟩ = 0 := by
  rw [lPlus_def]; refine le_antisymm (iSup₂_le fun y p ↦ Nat.cast_le.mpr ?_) bot_le
  rcases typeA_path_spec p with ⟨_, _⟩ | ⟨hp0, _, hqt⟩ | ⟨hp0, hlen, hqf⟩; · omega
  · obtain ⟨hlt, hv⟩ := hqt 0 hp0; simp [hr hlt] at hv
  · obtain ⟨_, hv⟩ := hqf (p.length - 1) (Nat.sub_lt hp0 Nat.one_pos); dsimp at hlen
    simp [show y.val.1 + (p.length - 1) = i - 1 by omega, hl (by omega)] at hv
private lemma typeA_truncTargetDim_junction {N : ℕ} (hN : 0 < N) (b : Bool) (bs : List Bool) :
    let k := (bs.takeWhile (· == b)).length + 1; let rest := bs.dropWhile (· == b)
    have hk_le : k ≤ (b :: bs).length := by
      have := (takeWhile_dropWhile_spec b bs).1; simp only [List.length_cons]; omega
    truncTargetDim (TypeAVertex (b :: bs)) N ⟨⟨k, by omega⟩⟩ = 1 ∧
      truncTargetDim (TypeAVertex rest) N ⟨⟨0, Nat.zero_lt_succ _⟩⟩ = 1 := by
  intro k rest hk_le; obtain ⟨_, hdir_lt, hdir_k, _⟩ := typeA_firstSeg_dirs b bs
  have hhead := (takeWhile_dropWhile_spec b bs).2.2.2
  have hkm1 : (b :: bs)[k - 1]'(by omega) = b := hdir_lt (k - 1) (by dsimp [k]; omega)
  cases b
  · exact ⟨truncTargetDim_eq_one_of_lMinus_zero hN (typeA_lMinus_zero_of hk_le (fun _ ↦ hkm1)
      hdir_k), truncTargetDim_eq_one_of_lMinus_zero hN (typeA_lMinus_zero_of (Nat.zero_le _)
      (fun h ↦ absurd h (by omega)) hhead)⟩
  · exact ⟨truncTargetDim_eq_one_of_lPlus_zero hN (typeA_lPlus_zero_of hk_le (fun _ ↦ hkm1)
      hdir_k), truncTargetDim_eq_one_of_lPlus_zero hN (typeA_lPlus_zero_of (Nat.zero_le _)
      (fun h ↦ absurd h (by omega)) hhead)⟩
private lemma typeA_lMinus_lPlus_shift {b : Bool} {bs : List Bool} {j : ℕ}
    (hj0 : 0 < j) (hj : j < (bs.dropWhile (· == b)).length + 1)
    (hkj : (bs.takeWhile (· == b)).length + 1 + j < (b :: bs).length + 1) :
    lMinus (TypeAVertex (b :: bs)) ⟨⟨(bs.takeWhile (· == b)).length + 1 + j, hkj⟩⟩ =
      lMinus (TypeAVertex (bs.dropWhile (· == b))) ⟨⟨j, hj⟩⟩ ∧
    lPlus (TypeAVertex (b :: bs)) ⟨⟨(bs.takeWhile (· == b)).length + 1 + j, hkj⟩⟩ =
      lPlus (TypeAVertex (bs.dropWhile (· == b))) ⟨⟨j, hj⟩⟩ := by
  let dirs := b :: bs; let k := (bs.takeWhile (· == b)).length + 1
  let rest := bs.dropWhile (· == b)
  obtain ⟨hk_rest, hdir_lt, hdir_k, hshift⟩ := typeA_firstSeg_dirs b bs
  have hk_rest' : k + rest.length = dirs.length := hk_rest
  have hshift' : ∀ t (ht : t < rest.length), dirs[k + t]'(by omega) = rest[t] := hshift
  have hk_lt : k < dirs.length := by dsimp [rest] at hk_rest'; rw [← hk_rest']; omega
  have hkm1 : dirs[k - 1]'(by omega) = b := hdir_lt (k - 1) (by dsimp [k]; omega)
  have hdirk : dirs[k]'hk_lt = !b := hdir_k hk_lt
  have hno_cross : ∀ (c : Bool) (lo m : ℕ), lo ≤ k - 1 → k < lo + m → lo + m ≤ dirs.length →
      (∀ t < m, ∃ h : lo + t < dirs.length, dirs[lo + t] = c) → False := fun c lo m _ _ _ hd ↦ by
    obtain ⟨_, hc1⟩ := hd (k - 1 - lo) (by omega); obtain ⟨_, hc2⟩ := hd (k - lo) (by omega)
    simp only [show lo + (k - 1 - lo) = k - 1 by omega, hkm1] at hc1
    simp only [show lo + (k - lo) = k by omega, hdirk] at hc2; cases b <;> cases c <;> simp_all
  let shiftF : TypeAVertex rest ⥤q TypeAVertex dirs :=
    { obj := fun x ↦ ⟨⟨k + x.val.1, by have := x.val.2; omega⟩⟩
      map := fun {x y} f ↦ PLift.up (by
        rcases f.down with ⟨hx, _, hdt⟩ | ⟨hy, _, hdf⟩
        · exact Or.inl ⟨by dsimp; omega, by dsimp; omega,
            by simpa only [← hshift' _ hx] using hdt⟩
        · exact Or.inr ⟨by dsimp; omega, by dsimp; omega,
            by simpa only [← hshift' _ hy] using hdf⟩) }
  have hpull : ∀ {a b : TypeAVertex dirs} (_ : k < a.val.1 ∨ k < b.val.1) (p : Quiver.Path a b),
      ∃ (a' b' : TypeAVertex rest), a'.val.1 = a.val.1 - k ∧ b'.val.1 = b.val.1 - k ∧
        ∃ q : Quiver.Path a' b', q.length = p.length := by
    intro a b hmax p; have ha_lt := a.val.2; have hb_lt := b.val.2
    rcases typeA_path_spec p with ⟨hp0, rfl⟩ | ⟨_, hlen, hqt⟩ | ⟨_, hlen, hqf⟩
    · exact ⟨⟨⟨a.val.1 - k, by omega⟩⟩, ⟨⟨a.val.1 - k, by omega⟩⟩, rfl, rfl, .nil, by simp [hp0]⟩
    · have ha : k ≤ a.val.1 := by_contra fun hlt ↦
        hno_cross true a.val.1 p.length (by omega) (by omega) (by omega) hqt
      obtain ⟨q, hq⟩ := typeA_path_asc (dirs := rest) p.length (a.val.1 - k) (by omega) fun t ht ↦
        by obtain ⟨_, hv⟩ := hqt t ht; rw [← hshift' (a.val.1 - k + t) (by omega)]
           simpa [show k + (a.val.1 - k + t) = a.val.1 + t by omega] using hv
      exact ⟨_, _, rfl, by dsimp; omega, q, hq⟩
    · have hb : k ≤ b.val.1 := by_contra fun hlt ↦
        hno_cross false b.val.1 p.length (by omega) (by omega) (by omega) hqf
      obtain ⟨q, hq⟩ := typeA_path_desc (dirs := rest) p.length (b.val.1 - k) (by omega)
        fun t ht ↦ by obtain ⟨_, hv⟩ := hqf t ht; rw [← hshift' (b.val.1 - k + t) (by omega)]
                      simpa [show k + (b.val.1 - k + t) = b.val.1 + t by omega] using hv
      exact ⟨_, _, by dsimp; omega, rfl, q, hq⟩
  have hx : ∀ {x' : TypeAVertex rest}, x'.val.1 = k + j - k → x' = ⟨⟨j, hj⟩⟩ := fun h ↦
    TypeAVertex.ext (Fin.ext (by simpa [Nat.add_sub_cancel_left] using h))
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [lMinus_def]; refine iSup₂_le fun y p ↦ ?_
    obtain ⟨_, x', _, hx', q, hq⟩ := hpull (Or.inr (by dsimp; omega)) p
    obtain rfl : x' = ⟨⟨j, hj⟩⟩ := hx hx'; rw [← hq]; exact length_le_lMinus q
  · rw [lMinus_def]; refine iSup₂_le fun y p ↦ ?_
    rw [← Prefunctor.length_mapPath shiftF p]; exact length_le_lMinus (shiftF.mapPath p)
  · rw [lPlus_def]; refine iSup₂_le fun y p ↦ ?_
    obtain ⟨x', _, hx', _, q, hq⟩ := hpull (Or.inl (by dsimp; omega)) p
    obtain rfl : x' = ⟨⟨j, hj⟩⟩ := hx hx'; rw [← hq]; exact length_le_lPlus q
  · rw [lPlus_def]; refine iSup₂_le fun y p ↦ ?_
    rw [← Prefunctor.length_mapPath shiftF p]; exact length_le_lPlus (shiftF.mapPath p)
private lemma sum_segment_min_eq_mul : ∀ n a b : ℕ, a + b ≤ n → 1 ≤ a → 1 ≤ b →
    (∑ r ∈ Finset.range (a + b - 1), min (r + 1) (min (a + b - 1 - r) (min a b))) = a * b
  | _, 1, b, _, _, _ => by
    rw [show (∑ r ∈ Finset.range (1 + b - 1), min (r + 1) (min (1 + b - 1 - r) (min 1 b))) =
        ∑ _ ∈ Finset.range (1 + b - 1), 1 from Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr; omega, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  | _, a + 2, 1, _, _, _ => by
    have h1 : ∀ r ∈ Finset.range (a + 2 + 1 - 1), min (r + 1) (min (a + 2 + 1 - 1 - r)
        (min (a + 2) 1)) = 1 := fun r hr ↦ by rw [Finset.mem_range] at hr; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  | 0, _ + 2, _ + 2, hs, _, _ => by omega
  | n + 1, a + 2, b + 2, hs, _, _ => by
    have ih := sum_segment_min_eq_mul n (a + 1) (b + 1) (by omega) (by omega) (by omega)
    rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega] at ih
    rw [show a + 2 + (b + 2) - 1 = a + b + 2 + 1 by omega, Finset.sum_range_succ',
      show a + b + 2 = (a + b + 1) + 1 by omega, Finset.sum_range_succ]
    have hmid : ∀ x ∈ Finset.range (a + b + 1), min (x + 1 + 1)
        (min (a + b + 1 + 1 + 1 - (x + 1)) (min (a + 2) (b + 2))) =
        min (x + 1) (min (a + b + 1 - x) (min (a + 1) (b + 1))) + 1 :=
      fun x hx ↦ by rw [Finset.mem_range] at hx; omega
    rw [Finset.sum_congr rfl hmid, show min (0 + 1) (min (a + b + 1 + 1 + 1 - 0)
        (min (a + 2) (b + 2))) = 1 by omega, show min (a + b + 1 + 1 + 1)
        (min (a + b + 1 + 1 + 1 - (a + b + 1 + 1)) (min (a + 2) (b + 2))) = 1 by omega,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ih,
      show (a + 2) * (b + 2) = (a + 1) * (b + 1) + (a + 1) + (b + 1) + 1 by ring]; omega
private lemma sum_truncTargetDim_typeA_aux :
    ∀ (n : ℕ) (dirs : List Bool), dirs.length ≤ n → ∀ {N : ℕ}, 0 < N →
      ∑ x : TypeAVertex dirs, truncTargetDim (TypeAVertex dirs) N x =
        typeAFormula N (orderedSegments dirs)
  | _, [], _, N, hN => by
    have h0 : lMinus (TypeAVertex []) ⟨0⟩ = 0 := typeA_lMinus_zero_of (dirs := []) (i := 0) le_rfl
      (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by simp))
    rw [Fintype.sum_equiv (⟨TypeAVertex.val, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        TypeAVertex [] ≃ Fin 1) (fun x ↦ truncTargetDim (TypeAVertex []) N x)
      (fun i ↦ truncTargetDim (TypeAVertex []) N ⟨i⟩) fun _ ↦ rfl]
    simp [truncTargetDim_eq_one_of_lMinus_zero hN h0, orderedSegments_nil, typeAFormula_def]
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, b :: bs, hlen, N, hN => by
    let k := (bs.takeWhile (· == b)).length + 1; let rest := bs.dropWhile (· == b)
    have hdirs_len : (b :: bs).length = k + rest.length := by
      have := (takeWhile_dropWhile_spec b bs).1; simp only [List.length_cons, k, rest]; omega
    have hrest_le : rest.length ≤ n := by
      have := List.length_dropWhile_le (· == b) bs; simp at hlen; dsimp [rest]; omega
    rw [Fintype.sum_equiv (⟨fun x ↦ ⟨x.val.1, by have := x.val.2; omega⟩, fun i ↦
        ⟨⟨i.1, by have := i.2; omega⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : TypeAVertex (b :: bs) ≃
        Fin (k + (rest.length + 1))) (fun x ↦ truncTargetDim (TypeAVertex (b :: bs)) N x)
      (fun i ↦ truncTargetDim (TypeAVertex (b :: bs)) N ⟨⟨i.1, by have := i.2; omega⟩⟩)
      fun _ ↦ rfl, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    have htail : ∑ j : Fin (rest.length + 1), truncTargetDim (TypeAVertex (b :: bs)) N
        ⟨⟨k + j.1, by have := j.2; omega⟩⟩ = typeAFormula N (orderedSegments rest) := by
      have hterm : ∀ j : Fin (rest.length + 1), truncTargetDim (TypeAVertex (b :: bs)) N
          ⟨⟨k + j.1, by have := j.2; omega⟩⟩ = truncTargetDim (TypeAVertex rest) N ⟨⟨j.1, j.2⟩⟩ :=
        fun j ↦ by
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · obtain ⟨h1, h2⟩ := typeA_truncTargetDim_junction hN b bs
            obtain rfl : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0; exact h1.trans h2.symm
          · obtain ⟨hm, hp⟩ := typeA_lMinus_lPlus_shift hjpos j.isLt (by have := j.2; omega)
            simp only [truncTargetDim_def, truncTargetDimENat_def]; rw [hm, hp]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fintype.sum_equiv (⟨fun i ↦ ⟨⟨i.1, i.2⟩⟩,
          TypeAVertex.val, fun _ ↦ rfl, fun _ ↦ rfl⟩ : Fin (rest.length + 1) ≃ TypeAVertex rest)
        (fun i ↦ truncTargetDim (TypeAVertex rest) N ⟨⟨i.1, i.2⟩⟩) _ fun _ ↦ rfl]
      exact sum_truncTargetDim_typeA_aux n rest hrest_le hN
    let g : ℕ → ℕ := fun r ↦ min (r + 1) (min (k - r + 1) (min N (max (k + 2 - N) 1)))
    have hfirst_term : ∀ i : Fin k, truncTargetDim (TypeAVertex (b :: bs)) N
        ⟨⟨i.1, by have := i.2; omega⟩⟩ = g i.1 := fun i ↦ by
      have hfl := typeA_lMinus_lPlus_first i.isLt; by_cases hb : b = true
      · obtain ⟨hm, hp⟩ := hfl.1 hb; dsimp [g]; rw [truncTargetDim_of_nat N hm hp]; congr 2; omega
      · obtain ⟨hm, hp⟩ := hfl.2 (Bool.eq_false_iff.mpr hb); dsimp [g]
        rw [truncTargetDim_of_nat N hm hp, min_left_comm (k - i.1 + 1) (i.1 + 1)]; congr 2; omega
    have hhead_sum : ∑ i : Fin k, truncTargetDim (TypeAVertex (b :: bs)) N
        ⟨⟨i.1, by have := i.2; omega⟩⟩ =
        if N < k + 1 then N * ((k + 1) + 1 - N) - 1 else (k + 1) - 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hfirst_term i, Fin.sum_univ_eq_sum_range]
      by_cases hNk : N < k + 1
      · have htot : (∑ r ∈ Finset.range k, g r) + 1 = ∑ r ∈ Finset.range (k + 1), g r := by
          conv_rhs => rw [Finset.sum_range_succ, (by dsimp [g]; omega : g k = 1)]
        have hcongr : ∑ r ∈ Finset.range (k + 1), g r = ∑ r ∈ Finset.range (N + (k + 2 - N) - 1),
            min (r + 1) (min (N + (k + 2 - N) - 1 - r) (min N (k + 2 - N))) := by
          rw [show N + (k + 2 - N) - 1 = k + 1 by omega]
          exact Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; dsimp [g]; omega
        have hmul := sum_segment_min_eq_mul (N + (k + 2 - N)) N (k + 2 - N) le_rfl hN (by omega)
        rw [hcongr, hmul] at htot; have := Nat.mul_pos hN (by omega)
        rw [show k + 1 + 1 - N = k + 2 - N by omega]; simp only [hNk, ↓reduceIte]; omega
      · rw [show ∑ r ∈ Finset.range k, g r = ∑ _ ∈ Finset.range k, 1 from
            Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; dsimp [g]; omega,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]; simp [hNk]
    rw [htail, hhead_sum, orderedSegments_cons, typeAFormula_cons]
private lemma sum_truncTargetDim_typeA (dirs : List Bool) {N : ℕ} (hN : 0 < N) :
    ∑ x : TypeAVertex dirs, truncTargetDim (TypeAVertex dirs) N x =
      typeAFormula N (orderedSegments dirs) :=
  sum_truncTargetDim_typeA_aux dirs.length dirs le_rfl hN

/-- Exact minimal effective dimension of `TruncatedPathSemigroup (TypeAVertex dirs) N`. -/
theorem effectiveDim_typeA_truncatedPathSemigroup (k : Type w) (dirs : List Bool) [Field k]
    {N : ℕ} (hN : 0 < N) (hk : CharZero k ∨ Uncountable k) :
    effectiveDim k (TruncatedPathSemigroup (TypeAVertex dirs) N) =
      (typeAFormula N (orderedSegments dirs) : ℕ∞) := by
  rw [effectiveDim_truncatedPathSemigroup_eq k (TypeAVertex dirs) hN hk,
    sum_truncTargetDim_typeA dirs hN]

/-- Repaired type-`A_n` effective dimension formula for any simple oriented graph whose underlying
simple graph is isomorphic to `SimpleGraph.pathGraph n`. -/
theorem effectiveDim_truncatedPathSemigroup_of_pathGraph_iso (k : Type w) (Q : Type u) [Field k]
    [Quiver.{v} Q] {n : ℕ} (hn : 0 < n) (hsimp : IsSimpleOrientedGraph Q)
    (e : TauCeti.Quiver.underlyingGraph Q ≃g SimpleGraph.pathGraph n) {N : ℕ} (hN : 0 < N)
    (hk : CharZero k ∨ Uncountable k) :
    ∃ dirs : List Bool, dirs.length + 1 = n ∧ Nonempty (Quiver.Equiv Q (TypeAVertex dirs)) ∧
      effectiveDim k (TruncatedPathSemigroup Q N) =
        (typeAFormula N (orderedSegments dirs) : ℕ∞) := by
  obtain ⟨dirs, hlen, ⟨eqv⟩⟩ := nonempty_quiverEquiv_typeA_of_pathGraph_iso hn hsimp e
  exact ⟨dirs, hlen, ⟨eqv⟩, by rw [effectiveDim_truncatedPathSemigroup_congr k eqv N,
    effectiveDim_typeA_truncatedPathSemigroup k dirs hN hk]⟩

/-! ### Counterexample for untruncated path semigroups and joint non-vacuity witnesses -/

private lemma typeA_allTrue_path_subsingleton {dirs : List Bool}
    (hd : ∀ i (hi : i < dirs.length), dirs[i] = true) {a b : TypeAVertex dirs} :
    Subsingleton (Quiver.Path a b) := ⟨fun p q ↦ by
  have hno : ∀ {x u : TypeAVertex dirs} (r : Quiver.Path x u) (γ : u ⟶ x), False := fun r γ ↦ by
    rcases typeA_path_spec (r.cons γ) with ⟨h0, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hqf⟩
    exacts [by simp at h0, by omega,
      by obtain ⟨hidx, hf⟩ := hqf 0 (by simp); rw [hd _ hidx] at hf; cases hf]
  induction p with
  | nil => cases q with | nil => rfl | cons q' α => exact (hno q' α).elim
  | @cons u c p' α ih =>
    cases q with | nil => exact (hno p' α).elim | @cons u' _ q' β =>
      have hstep : ∀ {x y : TypeAVertex dirs}, (x ⟶ y) → x.val.1 + 1 = y.val.1 := fun γ ↦ by
        rcases typeAVertex_hom_iff.mp ⟨γ⟩ with ⟨_, h, _⟩ | ⟨hidx, _, hf⟩
        exacts [h, by rw [hd _ hidx] at hf; cases hf]
      obtain rfl : u = u' := by ext; have := hstep α; have := hstep β; omega
      rw [ih q', Subsingleton.elim α β]⟩

/-- Minimal effective dimension of the untruncated path semigroup of `0 → 1 → 2` over any field
`k` is `3`. -/
theorem typeA_pathSemigroup_effectiveDim_eq_three (k : Type w) [Field k] :
    effectiveDim k (PathSemigroup (TypeAVertex [true, true])) = 3 := by
  have hd : ∀ i (hi : i < 2), ([true, true] : List Bool)[i] = true :=
    fun i hi ↦ match i, hi with | 0, _ => rfl | 1, _ => rfl
  let f : PathSemigroup (TypeAVertex [true, true]) →ₙ* Matrix (Fin 3) (Fin 3) k :=
    { toFun := fun s ↦ s.toOption.elim 0 fun x ↦ Matrix.single x.2.1.val x.1.val 1
      map_mul' := fun a b ↦ by
        rcases a.eq_zero_or_ofPath with rfl | ⟨⟨a₁, a₂, p⟩, rfl⟩; · simp
        rcases b.eq_zero_or_ofPath with rfl | ⟨⟨b₁, b₂, q⟩, rfl⟩; · simp
        by_cases hba : b₂ = a₁
        · subst hba; rw [PathSemigroup.ofPath_mul_ofPath_of_comp]
          simp [Matrix.single_mul_single_same]
        · have hne : a₁.val ≠ b₂.val := fun h ↦ hba (TypeAVertex.ext h.symm)
          rw [PathSemigroup.ofPath_mul_ofPath_of_not_comp hba]; simp only [Option.elim_none,
            PathSemigroup.toOption_zero, PathSemigroup.toOption_ofPath, Option.elim_some]
          ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_; by_cases hr1 : a₁.val = r
          · simp [Matrix.single_apply, show b₂.val ≠ r from fun h ↦ hne (hr1.trans h.symm)]
          · simp [Matrix.single_apply, hr1] }
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have hnz : ∀ {x : TotalPath (TypeAVertex [true, true])},
        f 0 = f (PathSemigroup.ofPath x) → False := fun {x} h ↦ by
      have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M x.2.1.val x.1.val) h
      simp [f, PathSemigroup.toOption_zero, PathSemigroup.toOption_ofPath] at h0
    rcases a.eq_zero_or_ofPath with rfl | ⟨⟨a₁, a₂, p⟩, rfl⟩
    · rcases b.eq_zero_or_ofPath with rfl | ⟨⟨b₁, b₂, q⟩, rfl⟩; exacts [rfl, (hnz hab).elim]
    rcases b.eq_zero_or_ofPath with rfl | ⟨⟨b₁, b₂, q⟩, rfl⟩; · exact (hnz hab.symm).elim
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k ↦ M a₂.val a₁.val) hab
    simp only [f, MulHom.coe_mk, PathSemigroup.toOption_ofPath, Option.elim_some,
      Matrix.single_apply_same, Matrix.single_apply] at h0
    split_ifs at h0 with hc
    · obtain ⟨rfl, rfl⟩ : a₁ = b₁ ∧ a₂ = b₂ :=
        ⟨TypeAVertex.ext hc.2.symm, TypeAVertex.ext hc.1.symm⟩
      let _ := typeA_allTrue_path_subsingleton (dirs := [true, true]) hd (a := a₁) (b := a₂)
      rw [Subsingleton.elim p q]
    · exact absurd h0 one_ne_zero
  refine le_antisymm (effectiveDim_le_of_injective (by norm_num) f hfinj)
    (le_effectiveDim fun m _ g hg ↦ ?_)
  obtain ⟨V, _, _, _, _, _, heff, hfin⟩ := exists_effectivePathModule_of_injective g hg
  have hge1 (x : TypeAVertex [true, true]) : 1 ≤ vertexDim k _ V x := by_contra fun hlt ↦ by
    have hbot : vertexComponent k V x = ⊥ := Submodule.finrank_eq_zero.mp
      (by rw [← vertexDim_def (Q := TypeAVertex [true, true])]; omega)
    exact PathSemigroup.eps_ne_zero x ((isEffectivePathModule_def V).mp heff (LinearMap.ext
      fun v ↦ by
        have hv := ofPath_smul_mem_vertexComponent (k := k) (Quiver.Path.nil : Quiver.Path x x) v
        rw [hbot, Submodule.mem_bot] at hv; simpa [pathActionHom_apply,
          PathSemigroup.toPathAlgebra_zero, PathSemigroup.toPathAlgebra_eps,
          PathAlgebra.vertexIdempotent_eq_ofPath] using hv))
  refine ENat.natCast_le_natCast.mpr (hfin.trans' ?_)
  calc 3 = ∑ _ : TypeAVertex [true, true], 1 := by simp [card_typeAVertex]
    _ ≤ ∑ x : TypeAVertex [true, true], vertexDim k _ V x := Finset.sum_le_sum fun x _ ↦ hge1 x
    _ = Module.finrank k V := sum_vertexDim_eq_finrank V

private lemma typeA3_formula_two : typeAFormula 2 (orderedSegments [true, true]) = 4 := by
  simp [orderedSegments_cons, orderedSegments_nil, typeAFormula_def]

/-- Counterexample showing the literal displayed formula for `P` fails on `A_3` (`0 → 1 → 2`)
at `N = 2` over every field `k` (`3 ≠ 4`). -/
theorem typeA_pathSemigroup_effectiveDim_ne_formula (k : Type w) [Field k] :
    effectiveDim k (PathSemigroup (TypeAVertex [true, true])) ≠
      (typeAFormula 2 (orderedSegments [true, true]) : ℕ∞) := by
  rw [typeA_pathSemigroup_effectiveDim_eq_three, typeA3_formula_two]; simp

/-- Single-vertex quiver with two self-loops used as a concrete cycle witness. -/
inductive OneVertexTwoLoops : Type
  /-- The unique vertex. -/
  | pt
  deriving DecidableEq

/-- Unique vertex instance for `OneVertexTwoLoops`. -/
instance : Unique OneVertexTwoLoops where default := .pt; uniq | .pt => rfl
/-- Quiver instance on `OneVertexTwoLoops` with two self-loops indexed by `Bool`. -/
instance : Quiver.{0} OneVertexTwoLoops where Hom _ _ := Bool
/-- Fintype instance on self-loops of `OneVertexTwoLoops`. -/
instance (a b : OneVertexTwoLoops) : Fintype (a ⟶ b) := inferInstanceAs (Fintype Bool)

/-- The underlying simple graph of `TypeAVertex dirs` is isomorphic to `SimpleGraph.pathGraph`. -/
def underlyingGraph_typeAVertex_iso_pathGraph (dirs : List Bool) :
    TauCeti.Quiver.underlyingGraph (TypeAVertex dirs) ≃g SimpleGraph.pathGraph (dirs.length + 1)
    where
  toFun := TypeAVertex.val; invFun := TypeAVertex.mk; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {a b} := by
    change (SimpleGraph.pathGraph (dirs.length + 1)).Adj a.val b.val ↔ _
    have ha := a.val.2; have hb := b.val.2
    rw [SimpleGraph.pathGraph_adj, TauCeti.Quiver.underlyingGraph_adj, typeAVertex_hom_iff,
      typeAVertex_hom_iff]
    constructor
    · rintro (h | h) <;> refine ⟨fun heq ↦ by rw [heq] at h; omega, ?_⟩
      · cases hd : dirs[a.val.1]'(by omega)
        exacts [Or.inr (Or.inr ⟨by omega, h, hd⟩), Or.inl (Or.inl ⟨by omega, h, hd⟩)]
      · cases hd : dirs[b.val.1]'(by omega)
        exacts [Or.inl (Or.inr ⟨by omega, h, hd⟩), Or.inr (Or.inl ⟨by omega, h, hd⟩)]
    · rintro ⟨_, (⟨_, heq, _⟩ | ⟨_, heq, _⟩) | (⟨_, heq, _⟩ | ⟨_, heq, _⟩)⟩ <;> omega

private lemma uncountable_real : Uncountable ℝ :=
  ⟨fun _ ↦ Cardinal.not_countable_real Set.countable_univ⟩

/-- Joint non-vacuity witness over `ℚ` for the cycle-at-each-vertex formula (`N = 2`). -/
theorem witness_cycle_rat : effectiveDim ℚ (TruncatedPathSemigroup OneVertexTwoLoops 2) = 2 := by
  simpa using effectiveDim_truncatedPathSemigroup_of_forall_cycle ℚ OneVertexTwoLoops (N := 2)
    (by norm_num) (Or.inl inferInstance) fun x ↦ ⟨Quiver.Hom.toPath (true : x ⟶ x), by simp⟩

/-- Joint non-vacuity witness over `ℝ` for the cycle-at-each-vertex formula (`N = 2`). -/
theorem witness_cycle_real : effectiveDim ℝ (TruncatedPathSemigroup OneVertexTwoLoops 2) = 2 := by
  simpa using effectiveDim_truncatedPathSemigroup_of_forall_cycle ℝ OneVertexTwoLoops (N := 2)
    (by norm_num) (Or.inr uncountable_real) fun x ↦ ⟨Quiver.Hom.toPath (true : x ⟶ x), by simp⟩

/-- Joint non-vacuity witness over `ℚ` for the repaired type-`A_3` formula (`N = 2`). -/
theorem witness_typeA3_rat :
    effectiveDim ℚ (TruncatedPathSemigroup (TypeAVertex [true, true]) 2) = 4 := by
  simpa [typeA3_formula_two] using effectiveDim_typeA_truncatedPathSemigroup ℚ [true, true]
    (N := 2) (by norm_num) (Or.inl inferInstance)

/-- Joint non-vacuity witness over `ℝ` for the repaired type-`A_3` formula (`N = 2`). -/
theorem witness_typeA3_real :
    effectiveDim ℝ (TruncatedPathSemigroup (TypeAVertex [true, true]) 2) = 4 := by
  simpa [typeA3_formula_two] using effectiveDim_typeA_truncatedPathSemigroup ℝ [true, true]
    (N := 2) (by norm_num) (Or.inr uncountable_real)

/-- Joint non-vacuity witness over `ℚ` for the general `pathGraph` classification and the
untruncated counterexample on `A_3`. -/
theorem witness_typeA3_pathGraph_and_counterexample :
    (∃ dirs : List Bool, dirs.length + 1 = 3 ∧
      Nonempty (Quiver.Equiv (TypeAVertex [true, true]) (TypeAVertex dirs)) ∧
      effectiveDim ℚ (TruncatedPathSemigroup (TypeAVertex [true, true]) 2) =
        (typeAFormula 2 (orderedSegments dirs) : ℕ∞)) ∧
    effectiveDim ℚ (PathSemigroup (TypeAVertex [true, true])) = 3 :=
  ⟨effectiveDim_truncatedPathSemigroup_of_pathGraph_iso ℚ (TypeAVertex [true, true])
      (by norm_num) (isSimpleOrientedGraph_typeAVertex [true, true])
      (underlyingGraph_typeAVertex_iso_pathGraph [true, true]) (by norm_num)
      (Or.inl inferInstance),
    typeA_pathSemigroup_effectiveDim_eq_three ℚ⟩

end Papers.arxiv_1402_4601
