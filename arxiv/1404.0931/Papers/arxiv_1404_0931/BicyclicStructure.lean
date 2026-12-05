module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxue Zhu, Lihua You, and Jieshan Yang,
   "The Minimal Total Irregularity of Graphs", arXiv:1404.0931v1 (2014-04-03),
   https://arxiv.org/abs/1404.0931. Original paper copyright (c) 2014 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Shapes
public import Papers.arxiv_1404_0931.BranchTransformation

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bicyclic Core Graphs (`∞(p, q, l)` and `θ(p, q, l)`) and Structural Decomposition (`Section 5`)

Formalization of the bicyclic structure definitions and decomposition in Section 5 (lines 455--573)
of Yingxue Zhu, Lihua You, and Jieshan Yang, *The Minimal Total Irregularity of Graphs*
(`main.tex`, `arXiv:1404.0931v1`, dated 2014-04-03):

* Canonical bicyclic core graphs:
  - `infinityGraph p q l` (`∞(p, q, l)`, Figures 2--3, lines 456--459, `3 ≤ p`, `3 ≤ q`, `1 ≤ l`);
  - `thetaBicyclicGraph p q l` (`θ(p, q, l)`, Figure 4, lines 460--462, `3 ≤ p`, `3 ≤ q`, `2 ≤ l`,
    `l ≤ p`, `l ≤ q`, `1 ≤ (p - l) + (q - l)`).
* Canonical 2-core (`twoCoreSet`, `twoCore`): maximal subset of `V` inducing minimum degree `≥ 2`,
  isomorphic to the iterated pendant-deletion core on connected non-acyclic finite graphs, together
  with invariance under `IsBranchTransformation`.
* The three bicyclic graph families `IsInBPlus`, `IsInBPlusPlus`, `IsInThetaClass` (`B_n^+`,
  `B_n^{++}`, `Θ_n`, lines 567--573), the exhaustive partition theorem
  `isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass`
  ($\mathcal{B}_n = B_n^+ \cup B_n^{++} \cup \Theta_n$), degree and branch-count lower bounds on
  each class, and hanging-tree existence whenever a pendant vertex is present (lines 592--593 and
  654--655).

## Main declarations

* `Papers.«arxiv-1404.0931».infinityGraph`, `Papers.«arxiv-1404.0931».thetaBicyclicGraph`
* `Papers.«arxiv-1404.0931».IsInfinityBasePlus`,
  `Papers.«arxiv-1404.0931».IsInfinityBasePlusPlus`,
  `Papers.«arxiv-1404.0931».IsThetaBase`
* `Papers.«arxiv-1404.0931».isBicyclic_minDegree_two_iff`
* `Papers.«arxiv-1404.0931».twoCoreSet`, `Papers.«arxiv-1404.0931».twoCore`
* `Papers.«arxiv-1404.0931».IsInBPlus`, `Papers.«arxiv-1404.0931».IsInBPlusPlus`,
  `Papers.«arxiv-1404.0931».IsInThetaClass`
* `Papers.«arxiv-1404.0931».isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass`
* `Papers.«arxiv-1404.0931».exists_four_le_ncard_neighborSet_of_isInBPlus`,
  `Papers.«arxiv-1404.0931».two_le_branchCount_of_isInBPlusPlus`,
  `Papers.«arxiv-1404.0931».two_le_branchCount_of_isInThetaClass`
* `Papers.«arxiv-1404.0931».exists_branch_hangingTree_of_connected_not_isAcyclic`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation.isBicyclic`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation.isInBPlus_iff`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation.isInBPlusPlus_iff`,
  `Papers.«arxiv-1404.0931».IsBranchTransformation.isInThetaClass_iff`

## Source correspondence

* Section 5, lines 455--462 (Figures 2--4): `infinityGraph`, `thetaBicyclicGraph`,
  `IsInfinityBasePlus`, `IsInfinityBasePlusPlus`, `IsThetaBase`.
* Section 5, lines 567--573: `twoCoreSet`, `twoCore`, `IsInBPlus`, `IsInBPlusPlus`,
  `IsInThetaClass`, `isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass`.
* Section 5, lines 590--593 & 652--655: `exists_four_le_ncard_neighborSet_of_isInBPlus`,
  `two_le_branchCount_of_isInBPlusPlus`, `two_le_branchCount_of_isInThetaClass`,
  `exists_branch_hangingTree_of_connected_not_isAcyclic`.
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Canonical Basic Bicyclic Core Graphs (`∞(p, q, l)` and `θ(p, q, l)`) -/

section CoreGraphs

/-- Canonical $\infty$-graph $\infty(p, q, l)$: obtained from two cycles $C_p$ and $C_q$ connected
by a path $P_l$ of length $l - 1$ (`l = 1` identifies one vertex of $C_p$ with one vertex of $C_q$;
`l ≥ 2` joins them by an edge-path of `l - 1` edges). -/
abbrev infinityGraph (p q l : ℕ) :=
  (((⊥ : SimpleGraph Unit).attachTadpole () 0 p).attachTadpole (Sum.inl ()) (l - 1) q)

/-- Canonical $\Theta$-graph $\theta(p, q, l)$: two cycles $C_p$ and $C_q$ sharing a common path
$z_1 \text{--} \cdots \text{--} z_l$ of $l \ge 2$ vertices (length $l - 1$), with complementary
chains of lengths $p - l + 1$ and $q - l + 1$ between $z_1$ and $z_l$, giving $(p + q - l)$
vertices in total. -/
abbrev thetaBicyclicGraph (p q l : ℕ) :=
  chainGraph (B := Fin 2) (E := Fin 3) (fun _ ↦ 0) (fun _ ↦ 1)
    ![l - 1, p - l + 1, q - l + 1]

/-- Predicate that `H` is isomorphic to $\infty(p, q, 1)$ for some $p, q \ge 3$. -/
def IsInfinityBasePlus {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ Nonempty (H ≃g infinityGraph p q 1)

/-- Predicate that `H` is isomorphic to $\infty(p, q, l)$ for some $p, q \ge 3$ and $l \ge 2$. -/
def IsInfinityBasePlusPlus {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ p q l : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 2 ≤ l ∧ Nonempty (H ≃g infinityGraph p q l)

/-- Predicate that `H` is isomorphic to a simple $\Theta$-graph $\theta(p, q, l)$ on $p + q - l$
vertices ($p, q \ge 3$, $2 \le l \le \min(p, q)$, and at most one of $p - l, q - l$ equal to $0$ so
the two cycles are distinct). -/
def IsThetaBase {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ p q l : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 2 ≤ l ∧ l ≤ p ∧ l ≤ q ∧ 1 ≤ (p - l) + (q - l) ∧
    Nonempty (H ≃g thetaBicyclicGraph p q l)

theorem isInfinityBasePlus_def {W : Type*} (H : SimpleGraph W) :
    IsInfinityBasePlus H ↔ ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ Nonempty (H ≃g infinityGraph p q 1) :=
  Iff.rfl

@[simp, grind =]
theorem isInfinityBasePlus_iff {W : Type*} {H : SimpleGraph W} :
    IsInfinityBasePlus H ↔ ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ Nonempty (H ≃g infinityGraph p q 1) :=
  Iff.rfl

theorem isInfinityBasePlusPlus_def {W : Type*} (H : SimpleGraph W) :
    IsInfinityBasePlusPlus H ↔
      ∃ p q l : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 2 ≤ l ∧ Nonempty (H ≃g infinityGraph p q l) :=
  Iff.rfl

@[simp, grind =]
theorem isInfinityBasePlusPlus_iff {W : Type*} {H : SimpleGraph W} :
    IsInfinityBasePlusPlus H ↔
      ∃ p q l : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 2 ≤ l ∧ Nonempty (H ≃g infinityGraph p q l) :=
  Iff.rfl

theorem isThetaBase_def {W : Type*} (H : SimpleGraph W) :
    IsThetaBase H ↔
      ∃ p q l : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 2 ≤ l ∧ l ≤ p ∧ l ≤ q ∧ 1 ≤ (p - l) + (q - l) ∧
        Nonempty (H ≃g thetaBicyclicGraph p q l) :=
  Iff.rfl

@[simp, grind =]
theorem isThetaBase_iff {W : Type*} {H : SimpleGraph W} :
    IsThetaBase H ↔
      ∃ p q l : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ 2 ≤ l ∧ l ≤ p ∧ l ≤ q ∧ 1 ≤ (p - l) + (q - l) ∧
        Nonempty (H ≃g thetaBicyclicGraph p q l) :=
  Iff.rfl

/-- Isomorphism invariance of `IsInfinityBasePlus`. -/
theorem Iso.isInfinityBasePlus_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : IsInfinityBasePlus H₁ ↔ IsInfinityBasePlus H₂ :=
  ⟨fun ⟨p, q, hp, hq, ⟨φ⟩⟩ ↦ ⟨p, q, hp, hq, ⟨e.symm.trans φ⟩⟩,
   fun ⟨p, q, hp, hq, ⟨φ⟩⟩ ↦ ⟨p, q, hp, hq, ⟨e.trans φ⟩⟩⟩

/-- Isomorphism invariance of `IsInfinityBasePlusPlus`. -/
theorem Iso.isInfinityBasePlusPlus_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : IsInfinityBasePlusPlus H₁ ↔ IsInfinityBasePlusPlus H₂ :=
  ⟨fun ⟨p, q, l, hp, hq, hl, ⟨φ⟩⟩ ↦ ⟨p, q, l, hp, hq, hl, ⟨e.symm.trans φ⟩⟩,
   fun ⟨p, q, l, hp, hq, hl, ⟨φ⟩⟩ ↦ ⟨p, q, l, hp, hq, hl, ⟨e.trans φ⟩⟩⟩

/-- Isomorphism invariance of `IsThetaBase`. -/
theorem Iso.isThetaBase_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : IsThetaBase H₁ ↔ IsThetaBase H₂ :=
  ⟨fun ⟨p, q, l, hp, hq, hl, hlp, hlq, hsum, ⟨φ⟩⟩ ↦
      ⟨p, q, l, hp, hq, hl, hlp, hlq, hsum, ⟨e.symm.trans φ⟩⟩,
   fun ⟨p, q, l, hp, hq, hl, hlp, hlq, hsum, ⟨φ⟩⟩ ↦
      ⟨p, q, l, hp, hq, hl, hlp, hlq, hsum, ⟨e.trans φ⟩⟩⟩

/-- Every `infinityGraph p q l` with `3 ≤ p`, `3 ≤ q`, `1 ≤ l` is bicyclic with minimum degree `2`,
has `p + q + l - 2` vertices, and has either a unique degree-`4` vertex (`l = 1`) or exactly two
degree-`3` vertices (`l ≥ 2`), with all other vertices of degree `2`. -/
theorem infinityGraph_props {p q l : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hl : 1 ≤ l) :
    (infinityGraph p q l).IsBicyclic ∧
      (∀ x, 2 ≤ (infinityGraph p q l).degree x) ∧
      Fintype.card ((Unit ⊕ Fin (0 + p - 1)) ⊕ Fin ((l - 1) + q - 1)) = p + q + l - 2 ∧
      (if l = 1 then
        (infinityGraph p q l).degree (Sum.inl (Sum.inl ())) = 4 ∧
          ∀ x, x ≠ Sum.inl (Sum.inl ()) → (infinityGraph p q l).degree x = 2
      else
        (infinityGraph p q l).degree (Sum.inl (Sum.inl ())) = 3 ∧
          (infinityGraph p q l).degree (Sum.inr ⟨l - 2, by omega⟩) = 3 ∧
          ∀ x, x ≠ Sum.inl (Sum.inl ()) → x ≠ Sum.inr ⟨l - 2, by omega⟩ →
            (infinityGraph p q l).degree x = 2) := by
  let G1 := (⊥ : SimpleGraph Unit).attachTadpole () 0 p
  have hConn1 : G1.Connected :=
    (connected_attachTadpole_iff (⊥ : SimpleGraph Unit) () 0 p hp).mpr ⟨fun _ _ ↦ Reachable.refl _⟩
  have hConn2 : (infinityGraph p q l).Connected :=
    (connected_attachTadpole_iff G1 (Sum.inl ()) (l - 1) q hq).mpr hConn1
  have hE1 := card_edgeFinset_attachTadpole (⊥ : SimpleGraph Unit) () 0 p hp
  have hE2 := card_edgeFinset_attachTadpole G1 (Sum.inl ()) (l - 1) q hq
  have h0 : @Finset.card _ (@edgeFinset _ (⊥ : SimpleGraph Unit) (fintypeEdgeSet _)) = 0 := by
    rw [Subsingleton.elim (fintypeEdgeSet (⊥ : SimpleGraph Unit)) inferInstance]; simp
  have ec1 : G1.edgeFinset.card = p := by
    change ((⊥ : SimpleGraph Unit).attachTadpole () 0 p).edgeFinset.card = p
    rw [hE1, h0]; omega
  have hdeg_G1_root : G1.degree (Sum.inl ()) = 2 := by
    change ((⊥ : SimpleGraph Unit).attachTadpole () 0 p).degree (Sum.inl ()) = 2
    rw [degree_attachTadpole_inl_self (⊥ : SimpleGraph Unit) () 0 p hp]; simp
  have hdeg_G1_inr : ∀ i : Fin (0 + p - 1), G1.degree (Sum.inr i) = 2 := fun i ↦ by
    change ((⊥ : SimpleGraph Unit).attachTadpole () 0 p).degree (Sum.inr i) = 2
    rw [degree_attachTadpole_inr (⊥ : SimpleGraph Unit) () 0 p hp i]; simp
  have hBicyc : (infinityGraph p q l).IsBicyclic := by
    refine ⟨hConn2, ?_⟩
    change (G1.attachTadpole (Sum.inl ()) (l - 1) q).edgeFinset.card = _
    rw [hE2, ec1]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  have hCard :
      Fintype.card ((Unit ⊕ Fin (0 + p - 1)) ⊕ Fin ((l - 1) + q - 1)) = p + q + l - 2 := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  have hDeg :
      if l = 1 then
        (infinityGraph p q l).degree (Sum.inl (Sum.inl ())) = 4 ∧
          ∀ x, x ≠ Sum.inl (Sum.inl ()) → (infinityGraph p q l).degree x = 2
      else
        (infinityGraph p q l).degree (Sum.inl (Sum.inl ())) = 3 ∧
          (infinityGraph p q l).degree (Sum.inr ⟨l - 2, by omega⟩) = 3 ∧
          ∀ x, x ≠ Sum.inl (Sum.inl ()) → x ≠ Sum.inr ⟨l - 2, by omega⟩ →
            (infinityGraph p q l).degree x = 2 := by
    by_cases hl1 : l = 1
    · rw [ite_eq_left hl1]
      refine ⟨?_, ?_⟩
      · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inl (Sum.inl ())) = 4
        rw [degree_attachTadpole_inl_self G1 (Sum.inl ()) (l - 1) q hq, hdeg_G1_root]
        simp [hl1]
      · rintro ((⟨⟩ | i) | j) hne
        · exact absurd rfl hne
        · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inl (Sum.inr i)) = 2
          rw [degree_attachTadpole_inl_ne G1 (Sum.inl ()) (l - 1) q (by simp), hdeg_G1_inr i]
        · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inr j) = 2
          rw [degree_attachTadpole_inr G1 (Sum.inl ()) (l - 1) q hq j]
          simp [hl1]
    · rw [ite_eq_right hl1]
      have hl_pos : 0 < l - 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inl (Sum.inl ())) = 3
        rw [degree_attachTadpole_inl_self G1 (Sum.inl ()) (l - 1) q hq, hdeg_G1_root]
        rw [ite_eq_right (by omega)]
      · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inr ⟨l - 2, _⟩) = 3
        rw [degree_attachTadpole_inr G1 (Sum.inl ()) (l - 1) q hq]
        exact ite_eq_left ⟨hl_pos, by dsimp; omega⟩
      · rintro ((⟨⟩ | i) | j) hne1 hne2
        · exact absurd rfl hne1
        · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inl (Sum.inr i)) = 2
          rw [degree_attachTadpole_inl_ne G1 (Sum.inl ()) (l - 1) q (by simp), hdeg_G1_inr i]
        · change (G1.attachTadpole (Sum.inl ()) (l - 1) q).degree (Sum.inr j) = 2
          rw [degree_attachTadpole_inr G1 (Sum.inl ()) (l - 1) q hq j]
          refine ite_eq_right fun ⟨_, hj⟩ ↦ hne2 ?_
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  have hMin2 : ∀ x, 2 ≤ (infinityGraph p q l).degree x := fun x ↦ by
    by_cases hl1 : l = 1
    · rw [ite_eq_left hl1] at hDeg
      by_cases hx : x = Sum.inl (Sum.inl ())
      · rw [hx, hDeg.1]; omega
      · rw [hDeg.2 x hx]
    · rw [ite_eq_right hl1] at hDeg
      by_cases hx1 : x = Sum.inl (Sum.inl ())
      · rw [hx1, hDeg.1]; omega
      · by_cases hx2 : x = Sum.inr ⟨l - 2, by omega⟩
        · rw [hx2, hDeg.2.1]; omega
        · rw [hDeg.2.2 x hx1 hx2]
  exact ⟨hBicyc, hMin2, hCard, hDeg⟩

/-- Every `thetaBicyclicGraph p q l` under valid $\Theta$-parameters is bicyclic with minimum
degree `2`, has `p + q - l` vertices, and has two degree-`3` vertices (`Sum.inl 0`, `Sum.inl 1`)
with all internal vertices of degree `2`. -/
theorem thetaBicyclicGraph_props {p q l : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hl : 2 ≤ l)
    (hlp : l ≤ p) (hlq : l ≤ q) (hsum : 1 ≤ (p - l) + (q - l)) :
    (thetaBicyclicGraph p q l).IsBicyclic ∧
      (∀ x, 2 ≤ (thetaBicyclicGraph p q l).degree x) ∧
      Fintype.card (Fin 2 ⊕ Σ e : Fin 3,
        Fin ((![l - 1, p - l + 1, q - l + 1] : Fin 3 → ℕ) e - 1)) = p + q - l ∧
      (thetaBicyclicGraph p q l).degree (Sum.inl 0) = 3 ∧
      (thetaBicyclicGraph p q l).degree (Sum.inl 1) = 3 ∧
      ∀ e i, (thetaBicyclicGraph p q l).degree (Sum.inr ⟨e, i⟩) = 2 := by
  let len : Fin 3 → ℕ := ![l - 1, p - l + 1, q - l + 1]
  have hValid : IsSimpleSubdivision (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) len := by
    refine ⟨fun e ↦ by
        fin_cases e
        · simp [len]; omega
        · simp [len]
        · simp [len],
      fun _ h ↦ absurd h Fin.zero_ne_one, fun e₁ e₂ hne h1 h2 _ ↦ ?_⟩
    fin_cases e₁ <;> fin_cases e₂
    · exact absurd rfl hne
    · simp [len] at h1 h2; omega
    · simp [len] at h1 h2; omega
    · simp [len] at h1 h2; omega
    · exact absurd rfl hne
    · simp [len] at h1 h2; omega
    · simp [len] at h1 h2; omega
    · simp [len] at h1 h2; omega
    · exact absurd rfl hne
  have hConn : (thetaBicyclicGraph p q l).Connected :=
    (connected_chainGraph_iff hValid).mpr fun u v ↦ by
      fin_cases u <;> fin_cases v
      · exact .refl
      · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
      · exact .refl
  have hCardE := card_edgeFinset_chainGraph_add_card_branch hValid
  have hBicyc : (thetaBicyclicGraph p q l).IsBicyclic := by
    refine ⟨hConn, ?_⟩
    change (thetaBicyclicGraph p q l).edgeFinset.card + Fintype.card (Fin 2) =
      Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (len e - 1)) + Fintype.card (Fin 3) at hCardE
    simp only [Fintype.card_fin] at hCardE
    change (thetaBicyclicGraph p q l).edgeFinset.card =
      Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (len e - 1)) + 1
    omega
  have hCardV : Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (len e - 1)) = p + q - l := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three]
    simp only [Fintype.card_fin, len]
    change 2 + ((l - 1 - 1) + (p - l + 1 - 1) + (q - l + 1 - 1)) = p + q - l
    omega
  have hd0 : (thetaBicyclicGraph p q l).degree (Sum.inl 0) = 3 := by
    rw [degree_chainGraph_inl hValid 0]; decide
  have hd1 : (thetaBicyclicGraph p q l).degree (Sum.inl 1) = 3 := by
    rw [degree_chainGraph_inl hValid 1]; decide
  have hdinr : ∀ e i, (thetaBicyclicGraph p q l).degree (Sum.inr ⟨e, i⟩) = 2 :=
    fun e i ↦ degree_chainGraph_inr hValid e i
  have hMin2 : ∀ x, 2 ≤ (thetaBicyclicGraph p q l).degree x := by
    rintro (b | ⟨e, i⟩)
    · fin_cases b
      · change 2 ≤ (thetaBicyclicGraph p q l).degree (Sum.inl 0); rw [hd0]; omega
      · change 2 ≤ (thetaBicyclicGraph p q l).degree (Sum.inl 1); rw [hd1]; omega
    · rw [hdinr e i]
  exact ⟨hBicyc, hMin2, hCardV, hd0, hd1, hdinr⟩

end CoreGraphs

/-! ### 2. Classification of Pendant-Free Bicyclic Graphs (`δ(H) ≥ 2`) -/

section BicyclicBaseClassification

private lemma deg_eq_pairCard_sum_bicyc {r m : ℕ} (src dst : Fin m → Fin r) (b : Fin r) :
    (Finset.univ.filter fun e : Fin m ↦ src e = b).card +
      (Finset.univ.filter fun e : Fin m ↦ dst e = b).card =
    2 * pairCard src dst b b +
      ∑ u ∈ Finset.univ.erase b, pairCard src dst b u := by
  classical
  have h1 : ∀ e : Fin m,
      (if src e = b then 1 else 0) + (if dst e = b then 1 else 0) =
      2 * (if s(src e, dst e) = s(b, b) then 1 else 0) +
        ∑ u ∈ Finset.univ.erase b, (if s(src e, dst e) = s(b, u) then 1 else 0) := by
    intro e
    by_cases hs : src e = b <;> by_cases hd : dst e = b
    · have h0 : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          rw [ite_eq_right_iff]; intro h
          rw [hs, hd, Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h2.symm (Finset.ne_of_mem_erase hu)
          · exact absurd h1.symm (Finset.ne_of_mem_erase hu)
      rw [h0]; simp [hs, hd]
    · have h1' : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (dst e)]
        · simp [hs]
        · intro u _ hne
          rw [ite_eq_right_iff]; intro h; rw [hs, Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd h2.symm hne
          · exact absurd h2 hd
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩) h
      rw [h1']; simp [hs, hd]
    · have h1' : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (src e)]
        · simp [hd, Sym2.eq_swap]
        · intro u _ hne
          rw [ite_eq_right_iff]; intro h; rw [hd, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hs
          · exact absurd h1.symm hne
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩) h
      rw [h1']; simp [hs, hd]
    · have hnot : s(src e, dst e) ≠ s(b, b) := fun h ↦ by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hs h1
        · exact hd h2
      have h0 : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          rw [ite_eq_right_iff]; intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hs
          · exact absurd h2 hd
      rw [h0]; simp [hs, hd, hnot]
  simp only [pairCard_def, Finset.card_filter]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (s := Finset.univ.erase b),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ h1 e

private def emptyFin1IsoBotBicyc {src dst : Fin 0 → Fin 1} {len : Fin 0 → ℕ} :
    chainGraph src dst len ≃g (⊥ : SimpleGraph Unit) where
  toEquiv :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ Sum.inl 0
      left_inv := by
        rintro (u | ⟨e, _⟩)
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · exact e.elim0
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (u | ⟨e, _⟩) (v | ⟨e', _⟩)
    · simp [Subsingleton.elim u v]
    · exact e'.elim0
    · exact e.elim0
    · exact e.elim0

private def attachTadpoleCongrEqBicyc {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v₀ : V} {w₀ : W} (hv : e v₀ = w₀) {L₁ L₂ c₁ c₂ : ℕ}
    (hL : L₁ = L₂) (hc : c₁ = c₂) :
    G.attachTadpole v₀ L₁ c₁ ≃g H.attachTadpole w₀ L₂ c₂ := by
  subst hv; subst hL; subst hc; exact attachTadpoleCongr e v₀ L₁ c₁

private def finCastSuccEquivBicyc (n : ℕ) : {x : Fin (n + 1) // x ≠ Fin.last n} ≃ Fin n where
  toFun x := x.1.castPred x.2
  invFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  left_inv x := Subtype.ext (Fin.castSucc_castPred x.1 x.2)
  right_inv _ := Fin.castPred_castSucc

private def peelLastLoopBicyc {r m : ℕ} {src dst : Fin (m + 1) → Fin r} {len : Fin (m + 1) → ℕ}
    (b₀ : Fin r) (hs : src (Fin.last m) = b₀) (hd : dst (Fin.last m) = b₀)
    (hc : 3 ≤ len (Fin.last m)) :
    chainGraph src dst len ≃g
      (chainGraph (fun e : Fin m ↦ src e.castSucc) (fun e : Fin m ↦ dst e.castSucc)
        (fun e : Fin m ↦ len e.castSucc)).attachTadpole (Sum.inl b₀) 0 (len (Fin.last m)) :=
  (chainGraphLoopIsoAttachTadpole (Fin.last m) b₀ hs hd hc).trans <|
    attachTadpoleCongrEqBicyc
      (chainGraphReindexIso
        (Equiv.refl (Fin r)) (finCastSuccEquivBicyc m) (fun _ ↦ false)
        (fun e ↦ by simp [finCastSuccEquivBicyc])
        (fun e ↦ by simp [finCastSuccEquivBicyc])
        (fun e ↦ by simp [finCastSuccEquivBicyc]))
      rfl rfl rfl

private lemma shape_bPlus {len : Fin 2 → ℕ}
    (hV : IsSimpleSubdivision (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) len) :
    IsInfinityBasePlus (chainGraph (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) len) := by
  have hp : 3 ≤ len 0 := hV.2.1 0 rfl
  have hq : 3 ≤ len 1 := hV.2.1 1 rfl
  let iso1 := peelLastLoopBicyc (src := fun _ : Fin 2 ↦ (0 : Fin 1)) (dst := fun _ ↦ 0)
    (len := len) 0 rfl rfl hq
  let src0 : Fin 1 → Fin 1 := fun e ↦ (fun _ : Fin 2 ↦ (0 : Fin 1)) e.castSucc
  let len0 : Fin 1 → ℕ := fun e ↦ len e.castSucc
  let iso0 := peelLastLoopBicyc (m := 0) (src := src0) (dst := src0) (len := len0) 0 rfl rfl hp
  let isoBot := emptyFin1IsoBotBicyc
    (src := fun e : Fin 0 ↦ src0 e.castSucc)
    (dst := fun e : Fin 0 ↦ src0 e.castSucc)
    (len := fun e : Fin 0 ↦ len0 e.castSucc)
  let eA := attachTadpoleCongrEqBicyc isoBot (v₀ := Sum.inl 0) (w₀ := ()) rfl
    (L₁ := 0) (L₂ := 0) (c₁ := len 0) (c₂ := len 0) rfl rfl
  let eB := iso0.trans eA
  let eC := attachTadpoleCongrEqBicyc eB (v₀ := Sum.inl 0) (w₀ := Sum.inl ()) rfl
    (L₁ := 0) (L₂ := 1 - 1) (c₁ := len 1) (c₂ := len 1) rfl rfl
  exact ⟨len 0, len 1, hp, hq, ⟨iso1.trans eC⟩⟩

private lemma shape_bPlusPlus {len : Fin 3 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 1] : Fin 3 → Fin 2) (![0, 1, 1] : Fin 3 → Fin 2) len) :
    IsInfinityBasePlusPlus
      (chainGraph (![0, 0, 1] : Fin 3 → Fin 2) (![0, 1, 1] : Fin 3 → Fin 2) len) := by
  have hp : 3 ≤ len 0 := hV.2.1 0 rfl
  have hL : 1 ≤ len 1 := hV.1 1
  have hq : 3 ≤ len 2 := hV.2.1 2 rfl
  have hene : (1 : Fin 3) ≠ 2 := by decide
  have hother : ∀ e : Fin 3, e ≠ 1 → e ≠ 2 →
      (![0, 0, 1] : Fin 3 → Fin 2) e ≠ 1 ∧ (![0, 1, 1] : Fin 3 → Fin 2) e ≠ 1 := by
    intro e h1 h2; fin_cases e
    · decide
    · exact absurd rfl h1
    · exact absurd rfl h2
  let isoLeaf := chainGraphLeafLoopIsoAttachTadpole
    (src := (![0, 0, 1] : Fin 3 → Fin 2)) (dst := (![0, 1, 1] : Fin 3 → Fin 2)) (len := len)
    0 1 (by decide) 1 2 hene rfl rfl hL rfl rfl hq hother
  let eB : {b : Fin 2 // b ≠ 1} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, by decide⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        fin_cases b
        · rfl
        · exact absurd rfl hb
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let eE : {e : Fin 3 // e ≠ 1 ∧ e ≠ 2} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, by decide, by decide⟩
      left_inv := fun ⟨e, h1, h2⟩ ↦ by
        fin_cases e
        · rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let isoSub : chainGraph (B := {b : Fin 2 // b ≠ 1}) (E := {e : Fin 3 // e ≠ 1 ∧ e ≠ 2})
      (fun e ↦ ⟨(![0, 0, 1] : Fin 3 → Fin 2) e.1, (hother e.1 e.2.1 e.2.2).1⟩)
      (fun e ↦ ⟨(![0, 1, 1] : Fin 3 → Fin 2) e.1, (hother e.1 e.2.1 e.2.2).2⟩)
      (fun e ↦ len e.1) ≃g
      chainGraph (fun _ : Fin 1 ↦ (0 : Fin 1)) (fun _ ↦ 0) (fun _ ↦ len 0) :=
    chainGraphReindexIso eB eE (fun _ ↦ false)
      (fun ⟨e, h1, h2⟩ ↦ by
        fin_cases e
        · rfl
        · exact absurd rfl h1
        · exact absurd rfl h2)
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
  let isoLoop := peelLastLoopBicyc (m := 0)
    (src := fun _ : Fin 1 ↦ (0 : Fin 1)) (dst := fun _ ↦ 0) (len := fun _ ↦ len 0)
    0 rfl rfl hp
  let isoBot := emptyFin1IsoBotBicyc
    (src := fun e : Fin 0 ↦ (0 : Fin 1))
    (dst := fun e : Fin 0 ↦ (0 : Fin 1))
    (len := fun _ : Fin 0 ↦ len 0)
  let eBot := attachTadpoleCongrEqBicyc isoBot (v₀ := Sum.inl 0) (w₀ := ()) rfl
    (L₁ := 0) (L₂ := 0) (c₁ := len 0) (c₂ := len 0) rfl rfl
  let eCore := isoSub.trans (isoLoop.trans eBot)
  let eFull := attachTadpoleCongrEqBicyc eCore
    (v₀ := Sum.inl ⟨0, by decide⟩) (w₀ := Sum.inl ()) rfl
    (L₁ := len 1) (L₂ := (len 1 + 1) - 1) (c₁ := len 2) (c₂ := len 2) (by omega) rfl
  exact ⟨len 0, len 2, len 1 + 1, hp, hq, by omega, ⟨isoLeaf.trans eFull⟩⟩

private lemma shape_theta {len : Fin 3 → ℕ}
    (hV : IsSimpleSubdivision (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) len) :
    IsThetaBase (chainGraph (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) len) := by
  let σ : Equiv.Perm (Fin 3) := Tuple.sort len
  have hmono : Monotone (len ∘ σ) := Tuple.monotone_sort len
  set a := len (σ 0)
  set b := len (σ 1)
  set c := len (σ 2)
  have hab : a ≤ b := hmono (by decide)
  have hbc : b ≤ c := hmono (by decide)
  have ha1 : 1 ≤ a := hV.1 (σ 0)
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have ha_eq : len (σ 0) = 1 := by omega
    have hb_eq : len (σ 1) = 1 := by omega
    have hne : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; exact Fin.zero_ne_one this
    exact hV.2.2 (σ 0) (σ 1) hne ha_eq hb_eq rfl
  have hc2 : 2 ≤ c := by omega
  let p := a + b
  let q := a + c
  let l := a + 1
  refine ⟨p, q, l, by omega, by omega, by omega, by omega, by omega, by omega, ⟨?_⟩⟩
  refine chainGraphReindexIso (Equiv.refl (Fin 2)) σ.symm (fun _ ↦ false) ?_
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro e
  have hlen_target : (![l - 1, p - l + 1, q - l + 1] : Fin 3 → ℕ) = ![a, b, c] := by
    ext j; fin_cases j <;> simp [p, q, l] <;> omega
  rw [hlen_target]
  have h012 : ∀ j : Fin 3, (![a, b, c] : Fin 3 → ℕ) j = len (σ j) := fun j ↦ by
    fin_cases j <;> rfl
  rw [h012, σ.apply_symm_apply]

private lemma chainGraph_fin2_fin3_base {src' dst' : Fin 3 → Fin 2} {len' : Fin 3 → ℕ}
    (hV' : IsSimpleSubdivision src' dst' len')
    (hD' : ∀ b : Fin 2, 3 ≤ (Finset.univ.filter fun e ↦ src' e = b).card +
      (Finset.univ.filter fun e ↦ dst' e = b).card) :
    IsInfinityBasePlusPlus (chainGraph src' dst' len') ∨
      IsThetaBase (chainGraph src' dst' len') := by
  set a0 := pairCard src' dst' 0 0
  set a1 := pairCard src' dst' 1 1
  set p01 := pairCard src' dst' 0 1
  have hsum3 : a0 + a1 + p01 = 3 := by
    have hs : ∑ p : Sym2 (Fin 2),
        (Finset.univ.filter fun e : Fin 3 ↦ s(src' e, dst' e) = p).card = 3 := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := fun e : Fin 3 ↦ s(src' e, dst' e))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have huniv : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(1, 1), s(0, 1)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hs
    change a0 + (a1 + p01) = 3 at hs; omega
  have hd0 : 3 ≤ 2 * a0 + p01 := by
    have := hD' 0; rw [deg_eq_pairCard_sum_bicyc] at this
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.sum_singleton] at this; exact this
  have hd1 : 3 ≤ 2 * a1 + p01 := by
    have := hD' 1; rw [deg_eq_pairCard_sum_bicyc] at this
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.sum_singleton, pairCard_symm src' dst' 1 0] at this; exact this
  rcases (by omega : (a0 = 1 ∧ a1 = 1 ∧ p01 = 1) ∨ (a0 = 0 ∧ a1 = 0 ∧ p01 = 3)) with
    ⟨h0, h1, hp1⟩ | ⟨h0, h1, hp3⟩
  · obtain ⟨len₂, hV₂, ⟨isoP⟩⟩ := transport_by_pairCard hV'
      (![0, 0, 1] : Fin 3 → Fin 2) (![0, 1, 1] : Fin 3 → Fin 2) 1
      (fun u v huv ↦ by
        fin_cases u <;> fin_cases v
        · exact h0
        · exact hp1
        · exact absurd huv (by decide)
        · exact h1)
    exact Or.inl ((Iso.isInfinityBasePlusPlus_iff isoP).mpr (shape_bPlusPlus hV₂))
  · obtain ⟨len₂, hV₂, ⟨isoP⟩⟩ := transport_by_pairCard hV'
      (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) 1
      (fun u v huv ↦ by
        fin_cases u <;> fin_cases v
        · exact h0
        · exact hp3
        · exact absurd huv (by decide)
        · exact h1)
    exact Or.inr ((Iso.isThetaBase_iff isoP).mpr (shape_theta hV₂))

/-- **Classification of Pendant-Free Bicyclic Graphs**: a finite simple graph `H` is bicyclic with
minimum degree at least `2` if and only if `H` belongs to `IsInfinityBasePlus`,
`IsInfinityBasePlusPlus`, or `IsThetaBase`. -/
theorem isBicyclic_minDegree_two_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] :
    (H.IsBicyclic ∧ ∀ w : W, 2 ≤ H.degree w) ↔
      (IsInfinityBasePlus H ∨ IsInfinityBasePlusPlus H ∨ IsThetaBase H) := by
  classical
  constructor
  · rintro ⟨hBicyc, hMin⟩
    let B := {v : W // 3 ≤ H.degree v}
    have hB_ex : ∃ v : W, 3 ≤ H.degree v := by
      by_contra hEmpty
      push Not at hEmpty
      have hdeg2 : ∀ v : W, H.degree v = 2 := fun v ↦ by
        have h2 := hMin v; have hlt := hEmpty v; omega
      have hhand := H.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : W, H.degree v = 2 * Fintype.card W := by
        calc ∑ v : W, H.degree v = ∑ _v : W, 2 := Finset.sum_congr rfl fun v _ ↦ hdeg2 v
          _ = 2 * Fintype.card W := by simp [mul_comm]
      have hE := hBicyc.2; omega
    obtain ⟨m, src, dst, len, hValid, hDegM, _, ⟨isoH⟩⟩ :=
      exists_iso_chainGraph hBicyc.1 hMin hB_ex
    have hCardCG := card_edgeFinset_chainGraph_add_card_branch hValid
    have hVeq : Fintype.card W = Fintype.card (B ⊕ Σ e : Fin m, Fin (len e - 1)) :=
      Fintype.card_congr isoH.toEquiv
    have hEeq : H.edgeFinset.card = (chainGraph src dst len).edgeFinset.card :=
      isoH.card_edgeFinset_eq
    have hm_eq : m = Fintype.card B + 1 := by
      change (chainGraph src dst len).edgeFinset.card + Fintype.card B =
        Fintype.card (B ⊕ Σ e : Fin m, Fin (len e - 1)) + Fintype.card (Fin m) at hCardCG
      simp only [Fintype.card_fin] at hCardCG
      have := hBicyc.2; omega
    have hsum_deg : ∑ b : B, ((Finset.univ.filter fun e ↦ src e = b).card +
        (Finset.univ.filter fun e ↦ dst e = b).card) = 2 * m := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ src e = b).card = m := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := src) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      have h2 : ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ dst e = b).card = m := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := dst) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      rw [h1, h2]; omega
    have hB_le2 : Fintype.card B ≤ 2 := by
      have hge : 3 * Fintype.card B ≤ ∑ b : B, ((Finset.univ.filter fun e ↦ src e = b).card +
          (Finset.univ.filter fun e ↦ dst e = b).card) := by
        calc 3 * Fintype.card B = ∑ _b : B, 3 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun b _ ↦ by rw [hDegM b]; exact b.2
      omega
    have hB_pos : 1 ≤ Fintype.card B := by
      obtain ⟨v, hv⟩ := hB_ex
      exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    rcases (by omega : Fintype.card B = 1 ∨ Fintype.card B = 2) with hr1 | hr2
    · let eB : B ≃ Fin 1 := Fintype.equivFinOfCardEq hr1
      let eE : Fin m ≃ Fin 2 := finCongr (hm_eq.trans (by omega))
      let len' : Fin 2 → ℕ := fun e ↦ len (eE.symm e)
      let isoR : chainGraph src dst len ≃g
          chainGraph (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) len' :=
        chainGraphReindexIso eB eE (fun _ ↦ false)
          (fun e ↦ by simp [len'])
          (fun _ ↦ Subsingleton.elim _ _)
          (fun _ ↦ Subsingleton.elim _ _)
      have hV' : IsSimpleSubdivision (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) len' := by
        refine ⟨fun e ↦ hValid.1 (eE.symm e), fun e _ ↦ ?_,
          fun e₁ e₂ _ hl1 _ _ ↦ ?_⟩
        · exact hValid.2.1 (eE.symm e) (eB.injective (Subsingleton.elim _ _))
        · have h3 := hValid.2.1 (eE.symm e₁) (eB.injective (Subsingleton.elim _ _))
          dsimp [len'] at hl1; omega
      exact Or.inl
        ((Iso.isInfinityBasePlus_iff (isoH.trans isoR)).mpr (shape_bPlus hV'))
    · let eB : B ≃ Fin 2 := Fintype.equivFinOfCardEq hr2
      let eE : Fin m ≃ Fin 3 := finCongr (hm_eq.trans (by omega))
      let src' : Fin 3 → Fin 2 := fun e ↦ eB (src (eE.symm e))
      let dst' : Fin 3 → Fin 2 := fun e ↦ eB (dst (eE.symm e))
      let len' : Fin 3 → ℕ := fun e ↦ len (eE.symm e)
      let isoR : chainGraph src dst len ≃g chainGraph src' dst' len' :=
        chainGraphReindexIso eB eE (fun _ ↦ false)
          (fun e ↦ by simp [len']) (fun e ↦ by simp [src']) (fun e ↦ by simp [dst'])
      have hV' : IsSimpleSubdivision src' dst' len' := by
        refine ⟨fun e ↦ hValid.1 (eE.symm e), fun e heq ↦ hValid.2.1 _ (eB.injective heq),
          fun e₁ e₂ hne hl1 hl2 hsym ↦
            hValid.2.2 _ _ (fun h ↦ hne (eE.symm.injective h)) hl1 hl2 ?_⟩
        rw [Sym2.eq_iff] at hsym ⊢
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨eB.injective h1, eB.injective h2⟩
        · exact Or.inr ⟨eB.injective h1, eB.injective h2⟩
      have hD' : ∀ b : Fin 2, 3 ≤ (Finset.univ.filter fun e ↦ src' e = b).card +
          (Finset.univ.filter fun e ↦ dst' e = b).card := fun b ↦ by
        have hCard : ∀ f : Fin m → B,
            (Finset.univ.filter fun e : Fin 3 ↦ eB (f (eE.symm e)) = b).card =
            (Finset.univ.filter fun e : Fin m ↦ f e = eB.symm b).card := fun f ↦
          Finset.card_bij (fun e _ ↦ eE.symm e)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact eB.injective (he.trans (eB.apply_symm_apply b).symm))
            (fun _ _ _ _ h ↦ eE.symm.injective h)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              exact ⟨eE e, by simp [he], eE.symm_apply_apply e⟩)
        rw [hCard src, hCard dst, hDegM (eB.symm b)]; exact (eB.symm b).2
      rcases chainGraph_fin2_fin3_base hV' hD' with hPP | hTh
      · exact Or.inr (Or.inl ((Iso.isInfinityBasePlusPlus_iff (isoH.trans isoR)).mpr hPP))
      · exact Or.inr (Or.inr ((Iso.isThetaBase_iff (isoH.trans isoR)).mpr hTh))
  · rintro (⟨p, q, hp, hq, ⟨φ⟩⟩ | ⟨p, q, l, hp, hq, hl, ⟨φ⟩⟩ |
        ⟨p, q, l, hp, hq, hl, hlp, hlq, hsum, ⟨φ⟩⟩)
    · obtain ⟨hB, hM, _, _⟩ := infinityGraph_props hp hq (l := 1) (by omega)
      exact ⟨φ.isBicyclic_iff.mpr hB, fun w ↦ by rw [← φ.degree_eq w]; exact hM (φ w)⟩
    · obtain ⟨hB, hM, _, _⟩ := infinityGraph_props hp hq (l := l) (by omega)
      exact ⟨φ.isBicyclic_iff.mpr hB, fun w ↦ by rw [← φ.degree_eq w]; exact hM (φ w)⟩
    · obtain ⟨hB, hM, _, _, _, _⟩ := thetaBicyclicGraph_props hp hq hl hlp hlq hsum
      exact ⟨φ.isBicyclic_iff.mpr hB, fun w ↦ by rw [← φ.degree_eq w]; exact hM (φ w)⟩

/-- Mutual exclusivity of `IsInfinityBasePlus` and `IsInfinityBasePlusPlus`. -/
theorem not_isInfinityBasePlus_and_plusPlus {W : Type*} {H : SimpleGraph W}
    (h1 : IsInfinityBasePlus H) (h2 : IsInfinityBasePlusPlus H) : False := by
  obtain ⟨p₁, q₁, hp₁, hq₁, ⟨φ₁⟩⟩ := h1
  obtain ⟨p₂, q₂, l₂, hp₂, hq₂, hl₂, ⟨φ₂⟩⟩ := h2
  obtain ⟨_, _, _, hD₁⟩ := infinityGraph_props hp₁ hq₁ (l := 1) le_rfl
  obtain ⟨_, _, _, hD₂⟩ := infinityGraph_props hp₂ hq₂ (l := l₂) (by omega)
  simp only [↓reduceIte] at hD₁
  rw [ite_eq_right (by omega)] at hD₂
  let ψ : infinityGraph p₁ q₁ 1 ≃g infinityGraph p₂ q₂ l₂ := φ₁.symm.trans φ₂
  let x₀ : (Unit ⊕ Fin (0 + p₁ - 1)) ⊕ Fin (1 - 1 + q₁ - 1) := Sum.inl (Sum.inl ())
  have hx4 : (infinityGraph p₂ q₂ l₂).degree (ψ x₀) = 4 :=
    (Iso.degree_eq ψ x₀).trans hD₁.1
  have hx_le3 : (infinityGraph p₂ q₂ l₂).degree (ψ x₀) ≤ 3 := by
    by_cases hx1 : ψ x₀ = Sum.inl (Sum.inl ())
    · rw [hx1, hD₂.1]
    · by_cases hx2 : ψ x₀ = Sum.inr ⟨l₂ - 2, by omega⟩
      · rw [hx2, hD₂.2.1]
      · rw [hD₂.2.2 (ψ x₀) hx1 hx2]; omega
  omega

/-- Mutual exclusivity of `IsInfinityBasePlus` and `IsThetaBase`. -/
theorem not_isInfinityBasePlus_and_thetaBase {W : Type*} {H : SimpleGraph W}
    (h1 : IsInfinityBasePlus H) (h2 : IsThetaBase H) : False := by
  obtain ⟨p₁, q₁, hp₁, hq₁, ⟨φ₁⟩⟩ := h1
  obtain ⟨p₂, q₂, l₂, hp₂, hq₂, hl₂, hlp, hlq, hsum, ⟨φ₂⟩⟩ := h2
  obtain ⟨_, _, _, hD₁⟩ := infinityGraph_props hp₁ hq₁ (l := 1) le_rfl
  obtain ⟨_, _, _, hd0, hd1, hdinr⟩ := thetaBicyclicGraph_props hp₂ hq₂ hl₂ hlp hlq hsum
  simp only [↓reduceIte] at hD₁
  let ψ : infinityGraph p₁ q₁ 1 ≃g thetaBicyclicGraph p₂ q₂ l₂ := φ₁.symm.trans φ₂
  let x₀ : (Unit ⊕ Fin (0 + p₁ - 1)) ⊕ Fin (1 - 1 + q₁ - 1) := Sum.inl (Sum.inl ())
  have hx4 : (thetaBicyclicGraph p₂ q₂ l₂).degree (ψ x₀) = 4 :=
    (Iso.degree_eq ψ x₀).trans hD₁.1
  have hx_le3 : (thetaBicyclicGraph p₂ q₂ l₂).degree (ψ x₀) ≤ 3 := by
    rcases ψ x₀ with b | ⟨e, i⟩
    · fin_cases b
      · change (thetaBicyclicGraph p₂ q₂ l₂).degree (Sum.inl 0) ≤ 3; rw [hd0]
      · change (thetaBicyclicGraph p₂ q₂ l₂).degree (Sum.inl 1) ≤ 3; rw [hd1]
    · rw [hdinr e i]; omega
  omega

end BicyclicBaseClassification

/-! ### 3. The Canonical 2-Core (`twoCoreSet`, `twoCore`) and Invariance -/

section TwoCore

/-- The canonical *2-core* vertex set of `G`: the union of all vertex subsets `K : Set V` whose
induced subgraph `G.induce K` has minimum degree at least `2`. -/
def twoCoreSet {V : Type*} (G : SimpleGraph V) : Set V :=
  {v : V | ∃ K : Set V, v ∈ K ∧ ∀ z : K, 2 ≤ ((G.induce K).neighborSet z).ncard}

theorem twoCoreSet_def {V : Type*} (G : SimpleGraph V) :
    twoCoreSet G = {v : V | ∃ K : Set V, v ∈ K ∧ ∀ z : K, 2 ≤ ((G.induce K).neighborSet z).ncard} :=
  rfl

@[simp, grind =]
theorem mem_twoCoreSet_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    v ∈ twoCoreSet G ↔ ∃ K : Set V, v ∈ K ∧ ∀ z : K, 2 ≤ ((G.induce K).neighborSet z).ncard :=
  Iff.rfl

/-- The canonical 2-core subgraph `G.induce (twoCoreSet G)`. -/
abbrev twoCore {V : Type*} (G : SimpleGraph V) : SimpleGraph (twoCoreSet G) :=
  G.induce (twoCoreSet G)

/-- Every subset `K` with minimum induced degree `≥ 2` is contained in `twoCoreSet G`. -/
theorem subset_twoCoreSet_of_minDegree_two {V : Type*} {G : SimpleGraph V} {K : Set V}
    (hMin2 : ∀ z : K, 2 ≤ ((G.induce K).neighborSet z).ncard) :
    K ⊆ twoCoreSet G :=
  fun _ hv ↦ ⟨K, hv, hMin2⟩

/-- `twoCore G` itself has minimum degree at least `2`. -/
theorem two_le_ncard_neighborSet_twoCore {V : Type*} [Finite V] (G : SimpleGraph V)
    (z : twoCoreSet G) :
    2 ≤ ((twoCore G).neighborSet z).ncard := by
  obtain ⟨K, hzK, hMin2⟩ := z.2
  have hsub : ((G.induce K).neighborSet ⟨z.1, hzK⟩).ncard ≤
      ((twoCore G).neighborSet z).ncard := by
    let f : (G.induce K).neighborSet ⟨z.1, hzK⟩ → (twoCore G).neighborSet z :=
      fun ⟨y, hy⟩ ↦ ⟨⟨y.1, subset_twoCoreSet_of_minDegree_two hMin2 y.2⟩, hy⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun q : (twoCore G).neighborSet z ↦ q.1.1) h))
    simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (s := Set.univ)
      (f := f) (fun _ _ ↦ Set.mem_univ _) hf.injOn
  exact (hMin2 ⟨z.1, hzK⟩).trans hsub

/-- Every vertex in `twoCoreSet G` has at least as many neighbors in `G` as in `twoCore G`. -/
theorem ncard_neighborSet_twoCore_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (z : twoCoreSet G) :
    ((twoCore G).neighborSet z).ncard ≤ (G.neighborSet z.1).ncard := by
  let f : (twoCore G).neighborSet z → G.neighborSet z.1 := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
  have hf : Function.Injective f := fun a b h ↦
    Subtype.ext (Subtype.ext (congrArg (fun q : G.neighborSet z.1 ↦ q.1) h))
  simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (s := Set.univ)
    (f := f) (fun _ _ ↦ Set.mem_univ _) hf.injOn

private lemma notMem_twoCoreSet_of_ncard_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {x : V} (hx : (G.neighborSet x).ncard ≤ 1) : x ∉ twoCoreSet G := by
  rintro ⟨K, hxK, hMin2⟩
  have h2 := hMin2 ⟨x, hxK⟩
  have hle : ((G.induce K).neighborSet ⟨x, hxK⟩).ncard ≤ (G.neighborSet x).ncard := by
    let f : (G.induce K).neighborSet ⟨x, hxK⟩ → G.neighborSet x := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun q : G.neighborSet x ↦ q.1) h))
    simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (s := Set.univ)
      (f := f) (fun _ _ ↦ Set.mem_univ _) hf.injOn
  omega

/-- Every cycle of `G` has all its vertices inside `twoCoreSet G`. -/
theorem mem_twoCoreSet_of_mem_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    x ∈ twoCoreSet G := by
  classical
  cases nonempty_fintype V
  let K : Set V := {z : V | z ∈ c.support}
  refine ⟨K, hx, fun ⟨z, hz⟩ ↦ ?_⟩
  rw [(G.induce K).ncard_neighborSet, ← card_neighborFinset_eq_degree]
  let c' := c.rotate z hz
  have hc' : c'.IsCycle := hc.rotate hz
  have hsnd_mem : c'.snd ∈ K :=
    List.mem_of_mem_tail ((Walk.support_rotate c z hz).mem_iff.mp
      (c'.snd_mem_tail_support hc'.not_nil))
  have hpen_mem : c'.penultimate ∈ K := by
    have hmem : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
    rcases c'.mem_support_iff.mp hmem with heq | htail
    · exact absurd heq (c'.adj_penultimate hc'.not_nil).ne
    · exact List.mem_of_mem_tail ((Walk.support_rotate c z hz).mem_iff.mp htail)
  let y₁ : K := ⟨c'.snd, hsnd_mem⟩
  let y₂ : K := ⟨c'.penultimate, hpen_mem⟩
  have hne : y₁ ≠ y₂ := fun h ↦ hc'.snd_ne_penultimate (congrArg Subtype.val h)
  have hsub : ({y₁, y₂} : Finset K) ⊆ (G.induce K).neighborFinset ⟨z, hz⟩ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact c'.adj_snd hc'.not_nil
    · exact (c'.adj_penultimate hc'.not_nil).symm
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- Every hanging tree of `G` is disjoint from `twoCoreSet G`. -/
theorem disjoint_twoCoreSet_of_isHangingTreeAt {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {u w : V} (hHT : IsHangingTreeAt G S u w) :
    Disjoint (twoCoreSet G) S :=
  disjoint_of_isHangingTreeAt_of_minDegree_two hHT (two_le_ncard_neighborSet_twoCore G)

private lemma isHangingTreeAt_branchTransform {V : Type*}
    {G : SimpleGraph V} {S : Set V} {u v w : V}
    (h3 : 3 ≤ (G.neighborSet u).ncard) (h1 : (G.neighborSet v).ncard = 1)
    (hHT : IsHangingTreeAt G S u w) (hvS : v ∉ S) :
    IsHangingTreeAt (branchTransform G u v w) S v w := by
  have huv : u ≠ v := fun h ↦ by subst h; omega
  have hvw : v ≠ w := fun h ↦ hvS (h ▸ hHT.2.2.1)
  have hind : (branchTransform G u v w).induce S = G.induce S := by
    ext ⟨a, haS⟩ ⟨b, hbS⟩
    simp only [induce_adj, branchTransform_adj, ne_eq, Sym2.eq_iff]
    refine ⟨?_, fun hab ↦ Or.inl ⟨hab, ?_⟩⟩
    · rintro (⟨hab, _⟩ | ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩)
      · exact hab
      · exact absurd haS hvS
      · exact absurd hbS hvS
    · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hHT.2.1 haS
      · exact hHT.2.1 hbS
  refine ⟨hind ▸ hHT.1, hvS, hHT.2.2.1,
    (branchTransform_adj G u v w v w).mpr (Or.inr ⟨rfl, hvw⟩), ?_⟩
  intro x hxS y hyS hxy
  rw [branchTransform_adj] at hxy
  rcases hxy with ⟨hxyG, hne⟩ | ⟨heq, _⟩
  · obtain ⟨rfl, rfl⟩ := hHT.2.2.2.2 x hxS y hyS hxyG
    exact absurd rfl hne
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hyS hvS

/-- **Branch-transformation preserves `twoCoreSet` verbatim**. -/
theorem IsBranchTransformation.twoCoreSet_eq {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    twoCoreSet G' = twoCoreSet G := by
  apply Set.Subset.antisymm
  · intro x hx
    have hK_sub : twoCoreSet G' ⊆ twoCoreSet G := by
      refine subset_twoCoreSet_of_minDegree_two fun z ↦ ?_
      have hind : G.induce (twoCoreSet G') = G'.induce (twoCoreSet G') := by
        obtain ⟨_, h3, h1, S, w, hHT, hvS, rfl⟩ := h
        have hHT' := isHangingTreeAt_branchTransform h3 h1 hHT hvS
        have hdisj := disjoint_twoCoreSet_of_isHangingTreeAt hHT'
        have hw_not : w ∉ twoCoreSet (branchTransform G u v w) :=
          fun hwC ↦ Set.disjoint_left.mp hdisj hwC hHT.2.2.1
        ext ⟨a, haC⟩ ⟨b, hbC⟩
        simp only [induce_adj, branchTransform_adj, ne_eq, Sym2.eq_iff]
        grind
      have h2 := two_le_ncard_neighborSet_twoCore G' z
      change 2 ≤ ((G'.induce (twoCoreSet G')).neighborSet z).ncard at h2
      rwa [← hind] at h2
    exact hK_sub hx
  · intro x hx
    have hK_sub : twoCoreSet G ⊆ twoCoreSet G' := by
      refine subset_twoCoreSet_of_minDegree_two fun z ↦ ?_
      have hind := h.induce_eq_of_minDegree_two (K := twoCoreSet G)
        (two_le_ncard_neighborSet_twoCore G)
      have h2 := two_le_ncard_neighborSet_twoCore G z
      change 2 ≤ ((G.induce (twoCoreSet G)).neighborSet z).ncard at h2
      rwa [← hind] at h2
    exact hK_sub hx

/-- **Branch-transformation preserves the canonical 2-core graph up to isomorphism**. -/
theorem IsBranchTransformation.nonempty_twoCoreIso {V : Type*} [Finite V]
    {G G' : SimpleGraph V} {u v : V} (h : IsBranchTransformation G G' u v) :
    Nonempty (twoCore G' ≃g twoCore G) := by
  have heq := h.twoCoreSet_eq
  have hind := h.induce_eq_of_minDegree_two (K := twoCoreSet G)
    (two_le_ncard_neighborSet_twoCore G)
  exact ⟨{ toEquiv := Set.equivOfEq heq
           map_rel_iff' := fun {a b} ↦ by
             change G.Adj a.1 b.1 ↔ G'.Adj a.1 b.1
             have hiff := congrFun (congrFun (congrArg SimpleGraph.Adj hind) ⟨a.1, heq ▸ a.2⟩)
               ⟨b.1, heq ▸ b.2⟩
             exact eq_iff_iff.mp hiff.symm }⟩

/-- Deleting all pendant vertices (`G.deletePendants`) preserves the canonical `twoCore` up to
graph isomorphism. -/
theorem nonempty_deletePendantsTwoCoreIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Nonempty (twoCore G.deletePendants ≃g twoCore G) := by
  have hmem : ∀ v : V, v ∈ twoCoreSet G → v ∈ G.nonPendantSet := fun v hv hp ↦
    notMem_twoCoreSet_of_ncard_le_one (by rw [G.ncard_neighborSet, hp]) hv
  have hiff_core :
      ∀ v : G.nonPendantSet, v ∈ twoCoreSet G.deletePendants ↔ v.1 ∈ twoCoreSet G := by
    intro v
    constructor
    · rintro ⟨K, hvK, hMin2⟩
      let K' : Set V := Subtype.val '' K
      refine ⟨K', ⟨v, hvK, rfl⟩, ?_⟩
      rintro ⟨_, w, hwK, rfl⟩
      have h2 := hMin2 ⟨w, hwK⟩
      have hle : ((G.deletePendants.induce K).neighborSet ⟨w, hwK⟩).ncard ≤
          ((G.induce K').neighborSet ⟨w.1, w, hwK, rfl⟩).ncard := by
        let f : (G.deletePendants.induce K).neighborSet ⟨w, hwK⟩ →
            (G.induce K').neighborSet ⟨w.1, w, hwK, rfl⟩ :=
          fun ⟨y, hy⟩ ↦ ⟨⟨y.1.1, y.1, y.2, rfl⟩, hy⟩
        have hf : Function.Injective f := fun a b h ↦
          Subtype.ext (Subtype.ext (Subtype.ext
            (congrArg (fun q : (G.induce K').neighborSet ⟨w.1, w, hwK, rfl⟩ ↦ q.1.1) h)))
        simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (s := Set.univ)
          (f := f) (fun _ _ ↦ Set.mem_univ _) hf.injOn
      omega
    · intro hvG
      let K : Set G.nonPendantSet := {w : G.nonPendantSet | w.1 ∈ twoCoreSet G}
      refine ⟨K, hvG, fun ⟨w, hwG⟩ ↦ ?_⟩
      have h2 := two_le_ncard_neighborSet_twoCore G ⟨w.1, hwG⟩
      have hle : ((twoCore G).neighborSet ⟨w.1, hwG⟩).ncard ≤
          ((G.deletePendants.induce K).neighborSet ⟨w, hwG⟩).ncard := by
        let f : (twoCore G).neighborSet ⟨w.1, hwG⟩ →
            (G.deletePendants.induce K).neighborSet ⟨w, hwG⟩ :=
          fun ⟨y, hy⟩ ↦ ⟨⟨⟨y.1, hmem y.1 y.2⟩, y.2⟩, hy⟩
        have hf : Function.Injective f := fun a b h ↦
          Subtype.ext (Subtype.ext
            (congrArg (fun q : (G.deletePendants.induce K).neighborSet ⟨w, hwG⟩ ↦ q.1.1.1) h))
        simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (s := Set.univ)
          (f := f) (fun _ _ ↦ Set.mem_univ _) hf.injOn
      omega
  exact ⟨{ toEquiv :=
             { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1, (hiff_core v).mp hv⟩
               invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hmem x hx⟩, (hiff_core ⟨x, hmem x hx⟩).mpr hx⟩
               left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
               right_inv := fun _ ↦ Subtype.ext rfl }
           map_rel_iff' := Iff.rfl }⟩

/-- **Iterated Pendant Pruning to the Canonical 2-Core**: for every bicyclic finite simple graph
`G`, `twoCore G` belongs to `IsInfinityBasePlus`, `IsInfinityBasePlusPlus`, or `IsThetaBase`. -/
theorem twoCore_base_of_isBicyclic.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBicyclic) :
    IsInfinityBasePlus (twoCore G) ∨ IsInfinityBasePlusPlus (twoCore G) ∨
      IsThetaBase (twoCore G) := by
  classical
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.IsBicyclic →
        (IsInfinityBasePlus (twoCore H) ∨ IsInfinityBasePlusPlus (twoCore H) ∨
          IsThetaBase (twoCore H)) from
    this (Fintype.card V) G rfl hB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hcardW hBH
    by_cases hp : ∃ x : W, H.IsPendant x
    · obtain ⟨x₀, hx₀⟩ := hp
      have hcard_lt : Fintype.card H.nonPendantSet < n := by
        rw [← hcardW, Fintype.card_subtype]
        exact Finset.card_lt_card
          (Finset.filter_ssubset.mpr ⟨x₀, Finset.mem_univ x₀, fun h ↦ h hx₀⟩)
      have hBH' : H.deletePendants.IsBicyclic := hBH.deletePendants
      have hres := ih (Fintype.card H.nonPendantSet) hcard_lt H.deletePendants rfl hBH'
      obtain ⟨iso⟩ := nonempty_deletePendantsTwoCoreIso H
      rcases hres with h1 | h2 | h3
      · exact Or.inl ((Iso.isInfinityBasePlus_iff iso).mp h1)
      · exact Or.inr (Or.inl ((Iso.isInfinityBasePlusPlus_iff iso).mp h2))
      · exact Or.inr (Or.inr ((Iso.isThetaBase_iff iso).mp h3))
    · push Not at hp
      have hMin2 : ∀ w : W, 2 ≤ H.degree w := fun w ↦
        two_le_degree_of_mem_nonPendantSet hBH.1 hBH.not_isAcyclic (hp w)
      have hAll : twoCoreSet H = Set.univ := Set.eq_univ_of_univ_subset
        (subset_twoCoreSet_of_minDegree_two fun z ↦ by
          rw [(H.induce Set.univ).ncard_neighborSet]
          let isoU : H.induce Set.univ ≃g H :=
            { toEquiv := Equiv.Set.univ W, map_rel_iff' := Iff.rfl }
          rw [← isoU.degree_eq z]; exact hMin2 z.1)
      let isoC : twoCore H ≃g H :=
        { toEquiv := (Set.equivOfEq hAll).trans (Equiv.Set.univ W)
          map_rel_iff' := Iff.rfl }
      rcases isBicyclic_minDegree_two_iff.mp ⟨hBH, hMin2⟩ with h1 | h2 | h3
      · exact Or.inl ((Iso.isInfinityBasePlus_iff isoC).mpr h1)
      · exact Or.inr (Or.inl ((Iso.isInfinityBasePlusPlus_iff isoC).mpr h2))
      · exact Or.inr (Or.inr ((Iso.isThetaBase_iff isoC).mpr h3))

/-- In any connected non-acyclic finite simple graph `G` with at least one pendant vertex, there
exists a vertex `u` with `3 ≤ d_G(u)` and a hanging tree of `G` connecting to `u`. -/
theorem exists_branch_hangingTree_of_connected_not_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (hp : 1 ≤ pendantCount G) :
    ∃ u : V, 3 ≤ (G.neighborSet u).ncard ∧ ∃ S : Set V, IsHangingTreeConnectingTo G S u := by
  classical
  cases nonempty_fintype V
  have hbr : ∃ z : V, 3 ≤ (G.neighborSet z).ncard := by
    by_contra! hall2
    obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hCyc
    have hp_pos : 0 < (Finset.univ.filter fun x : V ↦ G.degree x = 1).card := by
      rwa [← pendantCount_eq_card_filter]
    obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp hp_pos
    have hv₁_deg : G.degree v₁ = 1 := (Finset.mem_filter.mp hv₁_mem).2
    have hv₁_not_core : v₁ ∉ twoCoreSet G :=
      notMem_twoCoreSet_of_ncard_le_one (by rw [G.ncard_neighborSet, hv₁_deg])
    obtain ⟨q, _⟩ := (hConn v₁ v₀).exists_isPath
    have hex : ∃ k : ℕ, k ≤ q.length ∧ q.getVert k ∈ c.support :=
      ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact c.start_mem_support⟩
    set k := Nat.find hex
    have hk_spec : k ≤ q.length ∧ q.getVert k ∈ c.support := Nat.find_spec hex
    obtain ⟨hk_le, hk_mem⟩ := hk_spec
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', Walk.getVert_zero] at hk_mem
      exact hv₁_not_core (mem_twoCoreSet_of_mem_cycle hc hk_mem)
    let u₀ := q.getVert k
    let w₀ := q.getVert (k - 1)
    have hw₀_not_c : w₀ ∉ c.support := fun hmem ↦
      Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hmem⟩
    have hadj_wu : G.Adj u₀ w₀ := by
      dsimp [u₀, w₀]
      simpa [show k - 1 + 1 = k by omega] using (q.adj_getVert_succ (i := k - 1) (by omega)).symm
    let c' := c.rotate u₀ hk_mem
    have hc' : c'.IsCycle := hc.rotate hk_mem
    have hsnd_c : c'.snd ∈ c.support :=
      List.mem_of_mem_tail ((Walk.support_rotate c u₀ hk_mem).mem_iff.mp
        (c'.snd_mem_tail_support hc'.not_nil))
    have hpen_c : c'.penultimate ∈ c.support := by
      have hmem : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
      rcases c'.mem_support_iff.mp hmem with heq | htail
      · exact absurd heq (c'.adj_penultimate hc'.not_nil).ne
      · exact List.mem_of_mem_tail ((Walk.support_rotate c u₀ hk_mem).mem_iff.mp htail)
    have hne12 : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    have hne_w1 : w₀ ≠ c'.snd := fun h ↦ hw₀_not_c (h ▸ hsnd_c)
    have hne_w2 : w₀ ≠ c'.penultimate := fun h ↦ hw₀_not_c (h ▸ hpen_c)
    have hsub : ({w₀, c'.snd, c'.penultimate} : Finset V) ⊆ G.neighborFinset u₀ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_neighborFinset]
      rcases hy with rfl | rfl | rfl
      · exact hadj_wu
      · exact c'.adj_snd hc'.not_nil
      · exact (c'.adj_penultimate hc'.not_nil).symm
    have hcard3 : ({w₀, c'.snd, c'.penultimate} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_w1, hne_w2]),
        Finset.card_pair hne12]
    have hdeg_ge3 : 3 ≤ (G.neighborSet u₀).ncard := by
      rw [G.ncard_neighborSet, ← card_neighborFinset_eq_degree]
      exact hcard3 ▸ Finset.card_le_card hsub
    have := hall2 u₀
    omega
  obtain ⟨z, hz3⟩ := hbr
  have hp_pos : 0 < (Finset.univ.filter fun x : V ↦ G.degree x = 1).card := by
    rwa [← pendantCount_eq_card_filter]
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp hp_pos
  have hv₁ : (G.neighborSet v₁).ncard = 1 := by
    rw [G.ncard_neighborSet]; exact (Finset.mem_filter.mp hv₁_mem).2
  obtain ⟨S', u', w', hHT', hu'3, _, _, _⟩ :=
    exists_hangingPath_of_reachable_branch hv₁ (hConn v₁ z) hz3
  exact ⟨u', hu'3, S', w', hHT'⟩

end TwoCore

/-! ### 4. The Three Bicyclic Classes `B_n^+`, `B_n^{++}`, `Θ_n` -/

section BicyclicClasses

/-- Bicyclic graphs in $B_n^+$: finite bicyclic graphs whose canonical 2-core is an $\infty$-graph
$\infty(p, q, 1)$ ($p, q \ge 3$), i.e., $\infty(p, q, 1)$ with trees attached. -/
def IsInBPlus {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsBicyclic ∧ IsInfinityBasePlus (twoCore G)

/-- Bicyclic graphs in $B_n^{++}$: finite bicyclic graphs whose canonical 2-core is an
$\infty$-graph $\infty(p, q, l)$ with $l \ge 2$ ($p, q \ge 3$), i.e., $\infty(p, q, l)$ ($l \ge 2$)
with trees attached. -/
def IsInBPlusPlus {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsBicyclic ∧ IsInfinityBasePlusPlus (twoCore G)

/-- Bicyclic graphs in $\Theta_n$: finite bicyclic graphs whose canonical 2-core is a $\Theta$-graph
$\theta(p, q, l)$ ($p, q \ge 3$, $l \ge 2$), i.e., $\theta(p, q, l)$ with trees attached. -/
def IsInThetaClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsBicyclic ∧ IsThetaBase (twoCore G)

theorem isInBPlus_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsInBPlus G ↔ G.IsBicyclic ∧ IsInfinityBasePlus (twoCore G) := Iff.rfl

@[simp, grind =]
theorem isInBPlus_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsInBPlus G ↔ G.IsBicyclic ∧ IsInfinityBasePlus (twoCore G) := Iff.rfl

theorem isInBPlusPlus_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsInBPlusPlus G ↔ G.IsBicyclic ∧ IsInfinityBasePlusPlus (twoCore G) := Iff.rfl

@[simp, grind =]
theorem isInBPlusPlus_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsInBPlusPlus G ↔ G.IsBicyclic ∧ IsInfinityBasePlusPlus (twoCore G) := Iff.rfl

theorem isInThetaClass_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsInThetaClass G ↔ G.IsBicyclic ∧ IsThetaBase (twoCore G) := Iff.rfl

@[simp, grind =]
theorem isInThetaClass_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsInThetaClass G ↔ G.IsBicyclic ∧ IsThetaBase (twoCore G) := Iff.rfl

/-- Exhaustive partition $\mathcal{B}_n = B_n^+ \cup B_n^{++} \cup \Theta_n$: a finite simple graph
`G` is bicyclic if and only if `G` belongs to `IsInBPlus`, `IsInBPlusPlus`, or `IsInThetaClass`. -/
theorem isBicyclic_iff_bPlus_or_bPlusPlus_or_thetaClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsBicyclic ↔ (IsInBPlus G ∨ IsInBPlusPlus G ∨ IsInThetaClass G) := by
  constructor
  · intro hB
    rcases twoCore_base_of_isBicyclic hB with h1 | h2 | h3
    · exact Or.inl ⟨hB, h1⟩
    · exact Or.inr (Or.inl ⟨hB, h2⟩)
    · exact Or.inr (Or.inr ⟨hB, h3⟩)
  · rintro (⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB

/-- Every graph in $B_n^+$ has a vertex of degree at least `4` ($\Delta(G) \ge 4$). -/
theorem exists_four_le_ncard_neighborSet_of_isInBPlus {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlus G) :
    ∃ u : V, 4 ≤ (G.neighborSet u).ncard := by
  classical
  obtain ⟨_, p, q, hp, hq, ⟨φ⟩⟩ := hG
  obtain ⟨_, _, _, hD⟩ := infinityGraph_props hp hq (l := 1) le_rfl
  simp only [↓reduceIte] at hD
  let z : twoCoreSet G := φ.symm (Sum.inl (Sum.inl ()))
  refine ⟨z.1, ?_⟩
  have h4 : ((twoCore G).neighborSet z).ncard = 4 := by
    rw [(twoCore G).ncard_neighborSet, ← φ.degree_eq z, φ.apply_symm_apply]; exact hD.1
  exact h4 ▸ ncard_neighborSet_twoCore_le G z

/-- Every graph in $B_n^{++}$ has at least two branch vertices ($s \ge 2$). -/
theorem two_le_branchCount_of_isInBPlusPlus {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInBPlusPlus G) :
    2 ≤ branchCount G := by
  classical
  obtain ⟨_, p, q, l, hp, hq, hl, ⟨φ⟩⟩ := hG
  obtain ⟨_, _, _, hD⟩ := infinityGraph_props hp hq (l := l) (by omega)
  rw [ite_eq_right (by omega)] at hD
  let x₁ : (Unit ⊕ Fin (0 + p - 1)) ⊕ Fin ((l - 1) + q - 1) := Sum.inl (Sum.inl ())
  let x₂ : (Unit ⊕ Fin (0 + p - 1)) ⊕ Fin ((l - 1) + q - 1) := Sum.inr ⟨l - 2, by omega⟩
  let z₁ : twoCoreSet G := φ.symm x₁
  let z₂ : twoCoreSet G := φ.symm x₂
  have hne : z₁.1 ≠ z₂.1 := fun h ↦ by
    have hx : x₁ = x₂ := φ.symm.injective (Subtype.ext h)
    have hl_eq := congrArg Sum.isLeft hx
    exact Bool.false_ne_true hl_eq.symm
  have hz₁3 : 3 ≤ (G.neighborSet z₁.1).ncard := by
    have h3 : ((twoCore G).neighborSet z₁).ncard = 3 := by
      rw [(twoCore G).ncard_neighborSet, ← φ.degree_eq z₁, φ.apply_symm_apply]; exact hD.1
    exact h3 ▸ ncard_neighborSet_twoCore_le G z₁
  have hz₂3 : 3 ≤ (G.neighborSet z₂.1).ncard := by
    have h3 : ((twoCore G).neighborSet z₂).ncard = 3 := by
      rw [(twoCore G).ncard_neighborSet, ← φ.degree_eq z₂, φ.apply_symm_apply]; exact hD.2.1
    exact h3 ▸ ncard_neighborSet_twoCore_le G z₂
  have hsub : ({z₁.1, z₂.1} : Set V) ⊆ {w : V | 3 ≤ (G.neighborSet w).ncard} := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hz₁3
    · rw [Set.mem_singleton_iff.mp hw]; exact hz₂3
  rw [branchCount_def]
  exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub)

/-- Every graph in $\Theta_n$ has at least two branch vertices ($s \ge 2$). -/
theorem two_le_branchCount_of_isInThetaClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInThetaClass G) :
    2 ≤ branchCount G := by
  classical
  obtain ⟨_, p, q, l, hp, hq, hl, hlp, hlq, hsum, ⟨φ⟩⟩ := hG
  obtain ⟨_, _, _, hd0, hd1, _⟩ := thetaBicyclicGraph_props hp hq hl hlp hlq hsum
  let x₁ : Fin 2 ⊕ Σ e : Fin 3, Fin ((![l - 1, p - l + 1, q - l + 1] : Fin 3 → ℕ) e - 1) :=
    Sum.inl 0
  let x₂ : Fin 2 ⊕ Σ e : Fin 3, Fin ((![l - 1, p - l + 1, q - l + 1] : Fin 3 → ℕ) e - 1) :=
    Sum.inl 1
  let z₁ : twoCoreSet G := φ.symm x₁
  let z₂ : twoCoreSet G := φ.symm x₂
  have hne : z₁.1 ≠ z₂.1 := fun h ↦ by
    have hx : x₁ = x₂ := φ.symm.injective (Subtype.ext h)
    exact Fin.zero_ne_one (Sum.inl.inj hx)
  have hz₁3 : 3 ≤ (G.neighborSet z₁.1).ncard := by
    have h3 : ((twoCore G).neighborSet z₁).ncard = 3 := by
      rw [(twoCore G).ncard_neighborSet, ← φ.degree_eq z₁, φ.apply_symm_apply]; exact hd0
    exact h3 ▸ ncard_neighborSet_twoCore_le G z₁
  have hz₂3 : 3 ≤ (G.neighborSet z₂.1).ncard := by
    have h3 : ((twoCore G).neighborSet z₂).ncard = 3 := by
      rw [(twoCore G).ncard_neighborSet, ← φ.degree_eq z₂, φ.apply_symm_apply]; exact hd1
    exact h3 ▸ ncard_neighborSet_twoCore_le G z₂
  have hsub : ({z₁.1, z₂.1} : Set V) ⊆ {w : V | 3 ≤ (G.neighborSet w).ncard} := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hz₁3
    · rw [Set.mem_singleton_iff.mp hw]; exact hz₂3
  rw [branchCount_def]
  exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub)

/-- Branch-transformation preserves `IsBicyclic`. -/
theorem IsBranchTransformation.isBicyclic {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
    (h : IsBranchTransformation G G' u v) (hB : G.IsBicyclic) : G'.IsBicyclic :=
  ⟨h.connected hB.1, (h.card_edgeFinset_eq).trans hB.2⟩

/-- Branch-transformation preserves membership in $B_n^+$. -/
theorem IsBranchTransformation.isInBPlus_iff {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
    (h : IsBranchTransformation G G' u v) (hB : G.IsBicyclic) :
    IsInBPlus G' ↔ IsInBPlus G := by
  have hB' := h.isBicyclic hB
  obtain ⟨iso⟩ := h.nonempty_twoCoreIso
  simp only [Papers.arxiv_1404_0931.isInBPlus_iff, hB, hB', true_and]
  exact Iso.isInfinityBasePlus_iff iso

/-- Branch-transformation preserves membership in $B_n^{++}$. -/
theorem IsBranchTransformation.isInBPlusPlus_iff {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
    (h : IsBranchTransformation G G' u v) (hB : G.IsBicyclic) :
    IsInBPlusPlus G' ↔ IsInBPlusPlus G := by
  have hB' := h.isBicyclic hB
  obtain ⟨iso⟩ := h.nonempty_twoCoreIso
  simp only [Papers.arxiv_1404_0931.isInBPlusPlus_iff, hB, hB', true_and]
  exact Iso.isInfinityBasePlusPlus_iff iso

/-- Branch-transformation preserves membership in $\Theta_n$. -/
theorem IsBranchTransformation.isInThetaClass_iff {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
    (h : IsBranchTransformation G G' u v) (hB : G.IsBicyclic) :
    IsInThetaClass G' ↔ IsInThetaClass G := by
  have hB' := h.isBicyclic hB
  obtain ⟨iso⟩ := h.nonempty_twoCoreIso
  simp only [Papers.arxiv_1404_0931.isInThetaClass_iff, hB, hB', true_and]
  exact Iso.isThetaBase_iff iso

end BicyclicClasses

end Papers.arxiv_1404_0931
