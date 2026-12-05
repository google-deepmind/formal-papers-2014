module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian T. Chan, "Congruence Lattices of Certain
Finite Algebras with Three Commutative Binary Operations", arXiv:1409.5920 (v1, 2014-09-20),
https://arxiv.org/abs/1409.5920. Original paper copyright (c) 2014 Brian T. Chan, licensed under
Creative Commons Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/
public import Mathlib.Data.Fintype.WithTopBot
public import Papers.arxiv_1409_5920.Defs

/-!
# Order-Theoretic Governing Inequalities, Forest-Like Posets, and Boolean Characterizations

This module formalizes the order-theoretic inequalities and four-way equivalence characterizations
for the representing `(2, 2, 2)`-algebras $E = \langle D; \#, \$, \vee \rangle$ (`DistribAlg D`)
and $E' = \langle B; (\#), (\$), \curlyvee \rangle$ (`BoolAtomAlg m`) of Brian T. Chan,
*Congruence Lattices of Certain Finite Algebras with Three Commutative Binary Operations*
(`arXiv:1409.5920v1`):

1. **Incomparability, forest-like posets, and governing inequalities (`Incomp`, `IsForestLike`,
   `governing_inequalities_bool`, `governing_inequalities_distrib`,
   `governing_inequalities_of_natCard_eq`)**:
   - Order-incomparability $x \parallel y$ (`Incomp`) and the forest-like poset predicate
     `IsForestLike P` banning V-configurations $x \le y, x \le z$ with $y \parallel z$, together
     with the meet-formulation `isForestLike_joinIrred_iff` on `JoinIrred D`.
   - Set-level, maximal-element, Boolean-algebra, and distributive-lattice governing inequalities
     $a\ (\#)\ b \preceq a\ (\$)\ b \preceq a \curlyvee b$,
     $a\ (\#)\ b \preceq a \curlywedge b \preceq a \curlyvee b$, and
     $c\ \#\ d \le c\ \$\ d \le c \wedge d \le c \vee d$.
2. **Forest-like $J(D)$ characterization and statement discrepancy analysis
   (`isForestLike_lowerSet_tfae`, `forestLike_distrib_tfae`, `forestLike_characterization_tfae`,
   `forall_inf_le_boolDollarOp_iff_complementedLattice`, `forestFin3AtomEquiv`,
   `fin3_forestLike_not_forall_inf_le_boolDollarOp`)**:
   - Equivalence between `IsForestLike (JoinIrred D)`, associativity of `dollarOp`,
     `dollarOp = (· ⊓ ·)`, and the quotient-projected inequality
     `∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m ⟨boolDollarOp m a b⟩` (equivalently
     $X \cap Y \subseteq \downarrow(X\ (\$)\ Y)$ for all $X, Y \subseteq J(D)$).
   - Exact characterization showing that the unprojected inequality
     `∀ a b : B, a ⊓ b ≤ boolDollarOp m a b` holds if and only if `ComplementedLattice D`, and a
     concrete counterexample on `D = Fin 3` and `B = Bool × Bool` via `forestFin3AtomEquiv`.
3. **Boolean lattice $D$ characterization (`boolean_ops_eq_inf_of_complementedLattice`,
   `boolean_characterization_tfae`, `boolean_characterization_tfae_of_natCard_eq`)**:
   - Collapse of `boolSharpOp m`, `boolDollarOp m`, `sharpOp`, and `dollarOp` to `(· ⊓ ·)` when
     `D` is complemented, and the four-way equivalence between
     `∀ a b : B, boolDollarOp m a b ≤ a ⊓ b`, idempotence of `boolSharpOp m` and `boolDollarOp m`,
     `dollarOp = sharpOp`, and `ComplementedLattice D`.
4. **Regime-separation benchmarks (`boolProd_boolean_regime_benchmark`,
   `fin3_forestLike_nonBoolean_regime_benchmark`, `withBotBoolProd_nonForestLike_regime_benchmark`,
   `VPoset`, `lowerSetAlg_vPoset_nonForestLike_regime_benchmark`)**:
   - Non-degenerate finite distributive lattices separating all three order-theoretic regimes:
     Boolean (`Bool × Bool`, 4 elements), forest-like non-Boolean (`Fin 3`, 3 elements), and
     non-forest-like (`WithBot (Bool × Bool)` and `LowerSetAlg VPoset`, 5 elements).

## Main declarations

- `Incomp`, `IsForestLike`, `isForestLike_iff_forall`, `isForestLike_joinIrred_iff`:
  order-incomparability and forest-like poset characterizations.
- `powerset_governing_inclusions`, `maxSet_lowerSet_governing_inclusions`,
  `governing_inequalities_bool`, `governing_inequalities_distrib`,
  `governing_inequalities_of_natCard_eq`: governing inequalities on `Set P`, `LowerSet P`, `B`, `D`.
- `lowerSetDollar_eq_inf_of_isForestLike`, `isForestLike_lowerSet_tfae`,
  `forestLike_distrib_tfae`, `forestLike_characterization_tfae`,
  `forestLike_characterization_tfae_of_natCard_eq`: forest-like equivalence theorems.
- `forall_inf_le_boolDollarOp_iff_complementedLattice`, `forestFin3AtomEquiv`,
  `boolDollarOp_forestFin3AtomEquiv_top_top`, `fin3_forestLike_not_forall_inf_le_boolDollarOp`:
  exact characterization and `Fin 3` counterexample for the unprojected inequality on `B`.
- `boolean_ops_eq_inf_of_complementedLattice`, `boolean_characterization_tfae`,
  `boolean_characterization_tfae_of_natCard_eq`: four-way Boolean lattice characterization.
- `boolProd_boolean_regime_benchmark`, `fin3_forestLike_nonBoolean_regime_benchmark`,
  `withBotBoolProd_nonForestLike_regime_benchmark`, `VPoset`,
  `lowerSet_vPoset_nonForestLike_benchmark`,
  `lowerSetAlg_vPoset_nonForestLike_regime_benchmark`: concrete regime-separation benchmarks.

## Source correspondence

- Section 1 (`arXiv:1409.5920v1`, lines 48, 60): `Incomp`, `not_incomp_iff`,
  `boolean_characterization_tfae`.
- Section 2 (`arXiv:1409.5920v1`, lines 125–171): `IsForestLike`, `isForestLike_joinIrred_iff`,
  `governing_inequalities_bool`, `governing_inequalities_distrib`,
  `governing_inequalities_of_natCard_eq`, `maxSet_lowerSet_governing_inclusions`,
  `powersetDollar_pair_eq_empty_of_incomp_of_le`,
  `lowerSetDollar_Iic_counterexample_of_incomp_of_le`, `lowerSetDollar_eq_inf_of_isForestLike`,
  `forestLike_distrib_tfae`, `forestLike_characterization_tfae`,
  `forestLike_characterization_tfae_of_natCard_eq`, `boolean_ops_eq_inf_of_complementedLattice`,
  `boolean_characterization_tfae`, `boolean_characterization_tfae_of_natCard_eq`.

## Formalization notes

- **Statement discrepancy in the first four-way equivalence (`arXiv:1409.5920v1`, lines 136, 157)**:
  Item 1 of the first four-way equivalence states `for all a, b ∈ B_n: a ⋏ b ≼ a ($) b` (in set
  form, $X \cap Y \subseteq X\ (\$)\ Y$ for all $X, Y \subseteq J(D)$). When $J(D)$ contains two
  comparable elements $x < y$ (for instance on the three-element chain $D = \mathrm{Fin}\ 3$, where
  $J(D) = \{1 < 2\}$ is forest-like), taking $X = Y = J(D)$ (i.e., $a = b = \top$) gives
  $X \cap Y = \{1, 2\}$ while $X\ (\$)\ Y = X^M = \{2\}$, refuting $X \cap Y \subseteq X\ (\$)\ Y$.
  In fact, `forall_inf_le_boolDollarOp_iff_complementedLattice` proves that the unprojected
  inequality `∀ a b : B, a ⊓ b ≤ boolDollarOp m a b` holds if and only if `D` is complemented
  (Boolean), and `fin3_forestLike_not_forall_inf_le_boolDollarOp` gives the concrete counterexample
  on `Fin 3` and `Bool × Bool`. Applying the canonical lower-closure homomorphism
  `quotientHom m : BoolAtomAlg m → DistribAlg D` ($X \cap Y \subseteq \downarrow(X\ (\$)\ Y)$)
  restores the four-way equivalence (`forestLike_characterization_tfae`).
-/

@[expose] public section

namespace Papers.arxiv_1409_5920

/-! ### Incomparability $x \parallel y$ and forest-like posets -/

section IncompAndForestLike

section LE

variable {P : Type*} [LE P]

/-- Order-incomparability $x \parallel y$ on a type equipped with `≤`, meaning
`¬ x ≤ y ∧ ¬ y ≤ x`. -/
def Incomp (x y : P) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

theorem incomp_def (x y : P) : Incomp x y = (¬ x ≤ y ∧ ¬ y ≤ x) := rfl

@[simp, grind =]
theorem incomp_iff {x y : P} : Incomp x y ↔ ¬ x ≤ y ∧ ¬ y ≤ x := Iff.rfl

/-- Symmetry of order-incomparability: `Incomp x y → Incomp y x`. -/
theorem Incomp.symm {x y : P} (h : Incomp x y) : Incomp y x := ⟨h.2, h.1⟩

/-- Order-incomparability is symmetric. -/
theorem incomp_comm {x y : P} : Incomp x y ↔ Incomp y x := ⟨Incomp.symm, Incomp.symm⟩

/-- Two elements fail to be incomparable if and only if they are comparable (`x ≤ y ∨ y ≤ x`). -/
theorem not_incomp_iff {x y : P} : ¬ Incomp x y ↔ x ≤ y ∨ y ≤ x := by
  classical
  rw [incomp_iff, not_and_or, not_not, not_not]

variable (P) in
/-- A relation `(P, ≤)` is forest-like if it contains no V-configuration of an element `x` lying
below two incomparable elements `y` and `z`. -/
def IsForestLike : Prop := ¬ ∃ x y z : P, Incomp y z ∧ x ≤ y ∧ x ≤ z

variable (P) in
theorem isForestLike_def : IsForestLike P = ¬ ∃ x y z : P, Incomp y z ∧ x ≤ y ∧ x ≤ z := rfl

/-- Universal characterization of forest-like relations: any two upper bounds of a common element
are comparable. -/
theorem isForestLike_iff_forall :
    IsForestLike P ↔ ∀ x y z : P, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y := by
  rw [isForestLike_def]
  push Not
  refine forall₃_congr fun x y z ↦ ?_
  rw [← not_incomp_iff]
  tauto

/-- Negation of `IsForestLike P` yields elements `x, y, z : P` with `Incomp y z`, `x ≤ y`, and
`x ≤ z`. -/
theorem not_isForestLike_iff :
    ¬ IsForestLike P ↔ ∃ x y z : P, Incomp y z ∧ x ≤ y ∧ x ≤ z := by
  classical
  rw [isForestLike_def, not_not]

end LE

section Preorder

variable {P : Type*} [Preorder P]

/-- Irreflexivity of order-incomparability in a preorder. -/
theorem incomp_irrefl (x : P) : ¬ Incomp x x := fun h ↦ h.1 le_rfl

/-- Incomparable elements in a preorder are distinct. -/
theorem Incomp.ne {x y : P} (h : Incomp x y) : x ≠ y := fun hxy ↦ h.1 (hxy ▸ le_rfl)

/-- Order isomorphisms preserve `IsForestLike`. -/
theorem isForestLike_congr {Q : Type*} [Preorder Q] (e : P ≃o Q) :
    IsForestLike P ↔ IsForestLike Q := by
  rw [isForestLike_iff_forall, isForestLike_iff_forall]
  refine ⟨fun h x y z hxy hxz ↦ ?_, fun h x y z hxy hxz ↦ ?_⟩
  · exact (h (e.symm x) (e.symm y) (e.symm z)
      (e.symm.le_iff_le.mpr hxy) (e.symm.le_iff_le.mpr hxz)).imp
      (fun hle ↦ by simpa only [OrderIso.apply_symm_apply] using e.le_iff_le.mpr hle)
      (fun hle ↦ by simpa only [OrderIso.apply_symm_apply] using e.le_iff_le.mpr hle)
  · exact (h (e x) (e y) (e z) (e.le_iff_le.mpr hxy) (e.le_iff_le.mpr hxz)).imp
      e.le_iff_le.mp e.le_iff_le.mp

/-- Every discrete preorder (`∀ x y, x ≤ y → x = y`) is forest-like. -/
theorem isForestLike_of_forall_le_imp_eq (h : ∀ x y : P, x ≤ y → x = y) : IsForestLike P := by
  rw [isForestLike_iff_forall]
  intro x y z hxy hxz
  left
  rw [← h x y hxy, ← h x z hxz]

end Preorder

/-- Every linearly ordered type is forest-like. -/
theorem isForestLike_of_linearOrder (P : Type*) [LinearOrder P] : IsForestLike P :=
  isForestLike_iff_forall.mpr fun _ y z _ _ ↦ le_total y z

/-- On any lattice `D`, `JoinIrred D` is forest-like if and only if it is impossible to find three
elements `x, y, z : JoinIrred D` with `Incomp y z` and `(x : D) ≤ (y : D) ⊓ (z : D)`. -/
theorem isForestLike_joinIrred_iff {D : Type*} [Lattice D] :
    IsForestLike (JoinIrred D) ↔
      ¬ ∃ x y z : JoinIrred D, Incomp y z ∧ (x : D) ≤ (y : D) ⊓ (z : D) := by
  rw [isForestLike_def]
  exact not_congr <| exists₃_congr fun x y z ↦ by
    rw [le_inf_iff, Subtype.coe_le_coe, Subtype.coe_le_coe]

end IncompAndForestLike

/-! ### Governing inequalities on `Set P`, `LowerSet P`, `B`, and `D` -/

section GoverningInequalities

/-- Set-level governing inclusions $X\ (\#)\ Y \subseteq X\ (\$)\ Y \subseteq X \cup Y$ and
$X\ (\#)\ Y \subseteq X \cap Y \subseteq X \cup Y$ on a partially ordered set `P`. -/
theorem powerset_governing_inclusions {P : Type*} [PartialOrder P] (X Y : Set P) :
    (powersetSharp X Y ⊆ powersetDollar X Y ∧ powersetDollar X Y ⊆ X ∪ Y) ∧
      (powersetSharp X Y ⊆ X ∩ Y ∧ X ∩ Y ⊆ X ∪ Y) :=
  ⟨⟨powersetSharp_subset_powersetDollar X Y, powersetDollar_subset_union X Y⟩,
   ⟨powersetSharp_subset_inter X Y, Set.inter_subset_left.trans Set.subset_union_left⟩⟩

/-- Maximal-element governing inclusions $(A\ \#\ B)^M \subseteq (A\ \$\ B)^M \subseteq A \cap B$
for lower sets `A, B : LowerSet P`. -/
theorem maxSet_lowerSet_governing_inclusions {P : Type*} [PartialOrder P] (A B : LowerSet P) :
    maxSet (lowerSetSharp A B : Set P) ⊆ maxSet (lowerSetDollar A B : Set P) ∧
      maxSet (lowerSetDollar A B : Set P) ⊆ (A : Set P) ∩ (B : Set P) := by
  refine ⟨fun x hx ↦ ?_,
    (maxSet_subset _).trans (LowerSet.coe_subset_coe.mpr (lowerSetDollar_le_inf A B))⟩
  have hxSharp : x ∈ (lowerSetSharp A B : Set P) := maxSet_subset _ hx
  have hxAB : x ∈ maxSet (A : Set P) ∧ x ∈ maxSet (B : Set P) := by
    rwa [maxSet_lowerSetSharp] at hx
  refine mem_maxSet_iff_forall_le.mpr
    ⟨LowerSet.coe_subset_coe.mpr (lowerSetSharp_le_lowerSetDollar A B) hxSharp,
      fun y hy hxy ↦ ?_⟩
  have hyA : y ∈ (A : Set P) :=
    (LowerSet.coe_subset_coe.mpr (lowerSetDollar_le_inf A B) hy).1
  exact (mem_maxSet_iff_forall_le.mp hxAB.1).2 hyA hxy

/-- Governing inequalities on a finite Boolean algebra `B` equipped with an atom-to-join-irreducible
bijection `m : {b : B // IsAtom b} ≃ JoinIrred D`:
`(a (#) b ≤ a ($) b ∧ a ($) b ≤ a ⊔ b) ∧ (a (#) b ≤ a ⊓ b ∧ a ⊓ b ≤ a ⊔ b)`. -/
theorem governing_inequalities_bool {D B : Type*} [DistribLattice D] [BooleanAlgebra B] [Finite B]
    (m : {b : B // IsAtom b} ≃ JoinIrred D) (a b : B) :
    (boolSharpOp m a b ≤ boolDollarOp m a b ∧ boolDollarOp m a b ≤ a ⊔ b) ∧
      (boolSharpOp m a b ≤ a ⊓ b ∧ a ⊓ b ≤ a ⊔ b) :=
  ⟨⟨boolSharpOp_le_boolDollarOp m a b, boolDollarOp_le_sup m a b⟩,
   ⟨boolSharpOp_le_inf m a b, inf_le_sup⟩⟩

/-- Governing inequalities `c # d ≤ c $ d ≤ c ⊓ d ≤ c ⊔ d` on a finite bounded distributive
lattice `D`. -/
theorem governing_inequalities_distrib {D : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]
    (c d : D) :
    sharpOp c d ≤ dollarOp c d ∧ dollarOp c d ≤ c ⊓ d ∧ c ⊓ d ≤ c ⊔ d :=
  ⟨sharpOp_le_dollarOp c d, dollarOp_le_inf c d, inf_le_sup⟩

/-- Combined governing inequalities on `B` and `D` parameterized directly by the cardinality
hypothesis `Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)`. -/
theorem governing_inequalities_of_natCard_eq {D B : Type*} [DistribLattice D] [BoundedOrder D]
    [Finite D] [BooleanAlgebra B] [Finite B]
    (hcard : Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)) :
    (∀ a b : B,
      (boolSharpOp (atomEquivJoinIrredOfNatCardEq hcard) a b ≤
          boolDollarOp (atomEquivJoinIrredOfNatCardEq hcard) a b ∧
        boolDollarOp (atomEquivJoinIrredOfNatCardEq hcard) a b ≤ a ⊔ b) ∧
      (boolSharpOp (atomEquivJoinIrredOfNatCardEq hcard) a b ≤ a ⊓ b ∧ a ⊓ b ≤ a ⊔ b)) ∧
    (∀ c d : D, sharpOp c d ≤ dollarOp c d ∧ dollarOp c d ≤ c ⊓ d ∧ c ⊓ d ≤ c ⊔ d) :=
  ⟨governing_inequalities_bool (atomEquivJoinIrredOfNatCardEq hcard),
   governing_inequalities_distrib⟩

end GoverningInequalities

/-! ### Forest-like characterization of associativity of `$` and `$ = ⊓` -/

section ForestLikeCharacterization

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- For a strict inequality `x < y` in a poset `P`, the maximal elements of `{x, y}` form `{y}`. -/
theorem maxSet_pair_of_lt {x y : P} (hxy : x < y) : maxSet ({x, y} : Set P) = {y} := by
  ext z
  rw [mem_maxSet_iff_forall_gt, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, hgt⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rcases hz with rfl | rfl
    · exact False.elim (hgt hxy (Or.inr rfl))
    · rfl
  · subst hz
    refine ⟨Or.inr rfl, fun w hzw hw ↦ ?_⟩
    rcases hw with rfl | rfl
    · exact lt_asymm hxy hzw
    · exact lt_irrefl _ hzw

/-- If `y` and `z` are incomparable and `x ≤ y`, `x ≤ z`, then `x < y` and `x < z`. -/
theorem lt_and_lt_of_incomp_of_le {x y z : P} (hyz : Incomp y z) (hxy : x ≤ y) (hxz : x ≤ z) :
    x < y ∧ x < z :=
  ⟨lt_of_le_of_ne hxy fun h ↦ hyz.1 (h ▸ hxz),
   lt_of_le_of_ne hxz fun h ↦ hyz.2 (h ▸ hxy)⟩

/-- Set-level V-configuration witness: if `Incomp y z`, `x ≤ y`, and `x ≤ z`, then setting
`X = {x, y}` and `Y = {x, z}` yields `x ∈ X ∩ Y` while `powersetDollar X Y = ∅`, refuting
`X ∩ Y ⊆ lowerClosure (powersetDollar X Y)`. -/
theorem powersetDollar_pair_eq_empty_of_incomp_of_le {x y z : P} (hyz : Incomp y z)
    (hxy : x ≤ y) (hxz : x ≤ z) :
    x ∈ ({x, y} : Set P) ∩ {x, z} ∧
      powersetDollar ({x, y} : Set P) {x, z} = ∅ ∧
      ¬ (({x, y} : Set P) ∩ {x, z} ⊆
        (lowerClosure (powersetDollar ({x, y} : Set P) {x, z}) : Set P)) := by
  obtain ⟨hx_lt_y, hx_lt_z⟩ := lt_and_lt_of_incomp_of_le hyz hxy hxz
  have hxmem : x ∈ ({x, y} : Set P) ∩ {x, z} := ⟨Or.inl rfl, Or.inl rfl⟩
  have hempty : powersetDollar ({x, y} : Set P) {x, z} = ∅ := by
    rw [powersetDollar_def, maxSet_pair_of_lt hx_lt_y, maxSet_pair_of_lt hx_lt_z]
    refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
    rcases hu with ⟨rfl, hucl⟩ | ⟨hucl, rfl⟩
    · obtain ⟨w, hw, huw⟩ := mem_lowerClosure.mp hucl
      rcases hw with rfl | rfl
      · exact hyz.1 (huw.trans hxz)
      · exact hyz.1 huw
    · obtain ⟨w, hw, huw⟩ := mem_lowerClosure.mp hucl
      rcases hw with rfl | rfl
      · exact hyz.2 (huw.trans hxy)
      · exact hyz.2 huw
  refine ⟨hxmem, hempty, fun hsub ↦ ?_⟩
  have hxbot : x ∈ (⊥ : LowerSet P) := by
    simpa only [hempty, lowerClosure_empty, SetLike.mem_coe] using hsub hxmem
  exact LowerSet.notMem_bot hxbot

/-- Lower-set V-configuration witness: if `Incomp y z`, `x ≤ y`, and `x ≤ z`, then setting
`A = LowerSet.Iic x`, `B = LowerSet.Iic y`, and `C = LowerSet.Iic z` gives
`(A $ B) $ C = A ≠ ⊥ = A $ (B $ C)` (refuting associativity of `lowerSetDollar`) and
`B $ C = ⊥ < A ≤ B ⊓ C` (refuting `lowerSetDollar = (· ⊓ ·)`). -/
theorem lowerSetDollar_Iic_counterexample_of_incomp_of_le {x y z : P} (hyz : Incomp y z)
    (hxy : x ≤ y) (hxz : x ≤ z) :
    lowerSetDollar (lowerSetDollar (LowerSet.Iic x) (LowerSet.Iic y)) (LowerSet.Iic z) =
        LowerSet.Iic x ∧
      LowerSet.Iic x ≠ (⊥ : LowerSet P) ∧
      lowerSetDollar (LowerSet.Iic x) (lowerSetDollar (LowerSet.Iic y) (LowerSet.Iic z)) = ⊥ ∧
      lowerSetDollar (LowerSet.Iic y) (LowerSet.Iic z) = ⊥ ∧
      (⊥ : LowerSet P) < LowerSet.Iic x ∧
      LowerSet.Iic x ≤ LowerSet.Iic y ⊓ LowerSet.Iic z := by
  have hBC : lowerSetDollar (LowerSet.Iic y) (LowerSet.Iic z) = ⊥ :=
    lowerSetDollar_Iic_of_not_le_of_not_ge hyz.1 hyz.2
  have hAne : LowerSet.Iic x ≠ (⊥ : LowerSet P) := fun h ↦
    LowerSet.notMem_bot (h ▸ LowerSet.mem_Iic_iff.mpr le_rfl)
  refine ⟨?_, hAne, ?_, hBC, bot_lt_iff_ne_bot.mpr hAne,
    le_inf (fun _ hw ↦ LowerSet.mem_Iic_iff.mpr ((LowerSet.mem_Iic_iff.mp hw).trans hxy))
      (fun _ hw ↦ LowerSet.mem_Iic_iff.mpr ((LowerSet.mem_Iic_iff.mp hw).trans hxz))⟩
  · rw [lowerSetDollar_Iic_of_le hxy, lowerSetDollar_Iic_of_le hxz]
  · rw [hBC, lowerSetDollar_bot_right]

variable [Finite P]

/-- In a finite forest-like poset `P`, every pair of subsets `X, Y : Set P` satisfies
`X ∩ Y ⊆ lowerClosure (powersetDollar X Y)`. -/
theorem inter_subset_lowerClosure_powersetDollar_of_isForestLike (hF : IsForestLike P)
    (X Y : Set P) : X ∩ Y ⊆ (lowerClosure (powersetDollar X Y) : Set P) := by
  rintro x ⟨hxX, hxY⟩
  obtain ⟨y, hyX, hxy⟩ := exists_le_mem_maxSet hxX
  obtain ⟨z, hzY, hxz⟩ := exists_le_mem_maxSet hxY
  rcases isForestLike_iff_forall.mp hF x y z hxy hxz with hyz | hzy
  · exact mem_lowerClosure.mpr ⟨y, mem_powersetDollar_iff.mpr
      (Or.inl ⟨hyX, mem_lowerClosure.mpr ⟨z, maxSet_subset Y hzY, hyz⟩⟩), hxy⟩
  · exact mem_lowerClosure.mpr ⟨z, mem_powersetDollar_iff.mpr
      (Or.inr ⟨mem_lowerClosure.mpr ⟨y, maxSet_subset X hyX, hzy⟩, hzY⟩), hxz⟩

/-- In a finite forest-like poset `P`, `lowerClosure (X ∩ Y) ≤ lowerClosure (powersetDollar X Y)`
for all `X, Y : Set P`. -/
theorem lowerClosure_inter_le_lowerClosure_powersetDollar_of_isForestLike (hF : IsForestLike P)
    (X Y : Set P) : lowerClosure (X ∩ Y) ≤ lowerClosure (powersetDollar X Y) :=
  lowerClosure_le.mpr (inter_subset_lowerClosure_powersetDollar_of_isForestLike hF X Y)

/-- In a finite forest-like poset `P`, `lowerSetDollar A B = A ⊓ B` for all `A, B : LowerSet P`. -/
theorem lowerSetDollar_eq_inf_of_isForestLike (hF : IsForestLike P) (A B : LowerSet P) :
    lowerSetDollar A B = A ⊓ B := by
  refine le_antisymm (lowerSetDollar_le_inf A B) ?_
  rw [lowerSetDollar_def, ← LowerSet.coe_subset_coe, LowerSet.coe_inf]
  exact inter_subset_lowerClosure_powersetDollar_of_isForestLike hF (A : Set P) (B : Set P)

/-- On a finite poset `P`, `X ∩ Y ⊆ lowerClosure (powersetDollar X Y)` holds for all `X, Y : Set P`
if and only if `IsForestLike P`. -/
theorem forall_inter_subset_lowerClosure_powersetDollar_iff_isForestLike :
    (∀ X Y : Set P, X ∩ Y ⊆ (lowerClosure (powersetDollar X Y) : Set P)) ↔ IsForestLike P := by
  refine ⟨fun h ↦ ?_, inter_subset_lowerClosure_powersetDollar_of_isForestLike⟩
  by_contra hnot
  obtain ⟨x, y, z, hyz, hxy, hxz⟩ := not_isForestLike_iff.mp hnot
  exact (powersetDollar_pair_eq_empty_of_incomp_of_le hyz hxy hxz).2.2 (h {x, y} {x, z})

/-- On a finite poset `P`, `lowerSetDollar` is associative if and only if `IsForestLike P`. -/
theorem lowerSetDollar_assoc_iff_isForestLike :
    (∀ A B C : LowerSet P,
      lowerSetDollar (lowerSetDollar A B) C = lowerSetDollar A (lowerSetDollar B C)) ↔
      IsForestLike P := by
  refine ⟨fun hassoc ↦ ?_, fun hF A B C ↦ by
    simp only [lowerSetDollar_eq_inf_of_isForestLike hF, inf_assoc]⟩
  by_contra hnot
  obtain ⟨x, y, z, hyz, hxy, hxz⟩ := not_isForestLike_iff.mp hnot
  obtain ⟨hL, hne, hR, -⟩ := lowerSetDollar_Iic_counterexample_of_incomp_of_le hyz hxy hxz
  exact hne (hL.symm.trans ((hassoc _ _ _).trans hR))

/-- On a finite poset `P`, `lowerSetDollar = (· ⊓ ·)` if and only if `IsForestLike P`. -/
theorem lowerSetDollar_eq_inf_iff_isForestLike :
    ((lowerSetDollar : LowerSet P → LowerSet P → LowerSet P) = (· ⊓ ·)) ↔ IsForestLike P := by
  refine ⟨fun heq ↦ ?_, fun hF ↦ funext₂ (lowerSetDollar_eq_inf_of_isForestLike hF)⟩
  by_contra hnot
  obtain ⟨x, y, z, hyz, hxy, hxz⟩ := not_isForestLike_iff.mp hnot
  obtain ⟨-, -, -, hBC, hlt, hle⟩ := lowerSetDollar_Iic_counterexample_of_incomp_of_le hyz hxy hxz
  have hlt' : lowerSetDollar (LowerSet.Iic y) (LowerSet.Iic z) < LowerSet.Iic y ⊓ LowerSet.Iic z :=
    hBC.trans_lt (hlt.trans_le hle)
  exact hlt'.ne (congr_fun₂ heq (LowerSet.Iic y) (LowerSet.Iic z))

/-- Four-way equivalence on `Set P` and `LowerSet P` characterizing finite forest-like posets
`P`. -/
theorem isForestLike_lowerSet_tfae :
    [∀ X Y : Set P, X ∩ Y ⊆ (lowerClosure (powersetDollar X Y) : Set P),
     ∀ A B C : LowerSet P,
       lowerSetDollar (lowerSetDollar A B) C = lowerSetDollar A (lowerSetDollar B C),
     (lowerSetDollar : LowerSet P → LowerSet P → LowerSet P) = (· ⊓ ·),
     IsForestLike P].TFAE := by
  refine List.tfae_of_forall (b := IsForestLike P) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact forall_inter_subset_lowerClosure_powersetDollar_iff_isForestLike
  · exact lowerSetDollar_assoc_iff_isForestLike
  · exact lowerSetDollar_eq_inf_iff_isForestLike
  · exact Iff.rfl

end PartialOrder

section DistribLattice

variable {D : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

/-- On a finite bounded distributive lattice `D`, `dollarOp` is associative if and only if
`IsForestLike (JoinIrred D)`. -/
theorem dollarOp_assoc_iff_isForestLike :
    (∀ a b c : D, dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c)) ↔
      IsForestLike (JoinIrred D) := by
  rw [← lowerSetDollar_assoc_iff_isForestLike]
  refine ⟨fun h A B C ↦ ?_, fun h a b c ↦ ?_⟩
  · have h' := h ((birkhoffOrderIso D).symm A) ((birkhoffOrderIso D).symm B)
      ((birkhoffOrderIso D).symm C)
    simpa only [ ← (birkhoffOrderIso D).eq_symm_apply, birkhoffOrderIso_dollarOp,
      OrderIso.apply_symm_apply ] using congrArg (birkhoffOrderIso D) h'
  · apply (birkhoffOrderIso D).injective
    simp only [birkhoffOrderIso_dollarOp]
    exact h _ _ _

/-- On a finite bounded distributive lattice `D`, `dollarOp = (· ⊓ ·)` if and only if
`IsForestLike (JoinIrred D)`. -/
theorem dollarOp_eq_inf_iff_isForestLike :
    ((dollarOp : D → D → D) = (· ⊓ ·)) ↔ IsForestLike (JoinIrred D) := by
  rw [← lowerSetDollar_eq_inf_iff_isForestLike]
  refine ⟨fun h ↦ funext₂ fun A B ↦ ?_, fun h ↦ funext₂ fun a b ↦ ?_⟩
  · have h' := congr_fun₂ h ((birkhoffOrderIso D).symm A) ((birkhoffOrderIso D).symm B)
    simpa only [birkhoffOrderIso_dollarOp, birkhoffOrderIso_inf, OrderIso.apply_symm_apply] using
      congrArg (birkhoffOrderIso D) h'
  · apply (birkhoffOrderIso D).injective
    rw [birkhoffOrderIso_dollarOp, birkhoffOrderIso_inf, congr_fun₂ h]

/-- Three-way equivalence on a finite bounded distributive lattice `D` alone between associativity
of `dollarOp`, `dollarOp = (· ⊓ ·)`, and absence of V-configurations in `JoinIrred D`. -/
theorem forestLike_distrib_tfae :
    [∀ a b c : D, dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c),
     (dollarOp : D → D → D) = (· ⊓ ·),
     ¬ ∃ x y z : JoinIrred D, Incomp y z ∧ (x : D) ≤ (y : D) ⊓ (z : D)].TFAE := by
  refine List.tfae_of_forall (b := IsForestLike (JoinIrred D)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact dollarOp_assoc_iff_isForestLike
  · exact dollarOp_eq_inf_iff_isForestLike
  · exact isForestLike_joinIrred_iff.symm

end DistribLattice

section BoolAndDistrib

variable {D B : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]
  [BooleanAlgebra B] [Finite B] (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- The quotient-projected inequality `∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m
⟨boolDollarOp m a b⟩` holds if and only if `JoinIrred D` is forest-like. -/
theorem forall_quotientHom_inf_le_boolDollarOp_iff_isForestLike :
    (∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m ⟨boolDollarOp m a b⟩) ↔
      IsForestLike (JoinIrred D) := by
  rw [← forall_inter_subset_lowerClosure_powersetDollar_iff_isForestLike]
  refine ⟨fun h X Y ↦ ?_, fun h a b ↦ ?_⟩
  · have h' := h ((atomSetOrderIso m).symm X) ((atomSetOrderIso m).symm Y)
    rw [DistribAlg.le_def, ← (birkhoffOrderIso D).le_iff_le,
      birkhoffOrderIso_val_quotientHom, birkhoffOrderIso_val_quotientHom,
      (atomSetOrderIso m).map_inf, atomSetOrderIso_boolDollarOp,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, lowerClosure_le] at h'
    exact h'
  · rw [DistribAlg.le_def, ← (birkhoffOrderIso D).le_iff_le,
      birkhoffOrderIso_val_quotientHom, birkhoffOrderIso_val_quotientHom,
      (atomSetOrderIso m).map_inf, atomSetOrderIso_boolDollarOp, lowerClosure_le]
    exact h (atomSetOrderIso m a) (atomSetOrderIso m b)

/-- Repaired four-way characterization of forest-like `JoinIrred D`:
1. `∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m ⟨boolDollarOp m a b⟩`
2. `dollarOp` is associative on `D`
3. `dollarOp = (· ⊓ ·)` on `D`
4. `¬ ∃ x y z : JoinIrred D, Incomp y z ∧ (x : D) ≤ (y : D) ⊓ (z : D)`. -/
theorem forestLike_characterization_tfae :
    [∀ a b : B, quotientHom m ⟨a ⊓ b⟩ ≤ quotientHom m ⟨boolDollarOp m a b⟩,
     ∀ a b c : D, dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c),
     (dollarOp : D → D → D) = (· ⊓ ·),
     ¬ ∃ x y z : JoinIrred D, Incomp y z ∧ (x : D) ≤ (y : D) ⊓ (z : D)].TFAE := by
  refine List.tfae_of_forall (b := IsForestLike (JoinIrred D)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact forall_quotientHom_inf_le_boolDollarOp_iff_isForestLike m
  · exact dollarOp_assoc_iff_isForestLike
  · exact dollarOp_eq_inf_iff_isForestLike
  · exact isForestLike_joinIrred_iff.symm

end BoolAndDistrib

/-- Repaired four-way characterization of forest-like `JoinIrred D` parameterized directly by the
cardinality hypothesis `Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)`. -/
theorem forestLike_characterization_tfae_of_natCard_eq {D B : Type*} [DistribLattice D]
    [BoundedOrder D] [Finite D] [BooleanAlgebra B] [Finite B]
    (hcard : Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)) :
    [∀ a b : B,
       quotientHom (atomEquivJoinIrredOfNatCardEq hcard) ⟨a ⊓ b⟩ ≤
         quotientHom (atomEquivJoinIrredOfNatCardEq hcard)
           ⟨boolDollarOp (atomEquivJoinIrredOfNatCardEq hcard) a b⟩,
     ∀ a b c : D, dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c),
     (dollarOp : D → D → D) = (· ⊓ ·),
     ¬ ∃ x y z : JoinIrred D, Incomp y z ∧ (x : D) ≤ (y : D) ⊓ (z : D)].TFAE :=
  forestLike_characterization_tfae (atomEquivJoinIrredOfNatCardEq hcard)

end ForestLikeCharacterization

/-! ### Boolean lattice characterization (`ComplementedLattice D`) -/

section BooleanCharacterization

section DiscretePosetCollapse

variable {P : Type*} [PartialOrder P]

private lemma maxSet_eq_self_of_forall_le_imp_eq (h : ∀ x y : P, x ≤ y → x = y) (S : Set P) :
    maxSet S = S :=
  maxSet_eq_of_isAntichain fun _ _ _ _ hne hle ↦ hne (h _ _ hle)

private lemma coe_lowerClosure_eq_self_of_forall_le_imp_eq (h : ∀ x y : P, x ≤ y → x = y)
    (S : Set P) : (lowerClosure S : Set P) = S := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_lowerClosure
  obtain ⟨y, hyS, hxy⟩ := mem_lowerClosure.mp hx
  exact h x y hxy ▸ hyS

private lemma powersetSharp_eq_inter_of_forall_le_imp_eq (h : ∀ x y : P, x ≤ y → x = y)
    (X Y : Set P) : powersetSharp X Y = X ∩ Y := by
  rw [powersetSharp_def, maxSet_eq_self_of_forall_le_imp_eq h,
    maxSet_eq_self_of_forall_le_imp_eq h]

private lemma powersetDollar_eq_inter_of_forall_le_imp_eq (h : ∀ x y : P, x ≤ y → x = y)
    (X Y : Set P) : powersetDollar X Y = X ∩ Y := by
  rw [powersetDollar_def, maxSet_eq_self_of_forall_le_imp_eq h,
    maxSet_eq_self_of_forall_le_imp_eq h, coe_lowerClosure_eq_self_of_forall_le_imp_eq h,
    coe_lowerClosure_eq_self_of_forall_le_imp_eq h, Set.union_self]

/-- Strict-comparison witness on `Set P` and `LowerSet P`: if `x < y` in `P`, then
1. `{x} ∩ {y} = ∅` while `powersetDollar {x} {y} = {x}` (so `¬ powersetDollar {x} {y} ⊆ {x} ∩ {y}`),
2. `powersetSharp {x, y} {x, y} = {y}` and `powersetDollar {x, y} {x, y} = {y}` with `{y} ≠ {x, y}`,
3. `lowerSetSharp (Iic x) (Iic y) = ⊥ < Iic x = lowerSetDollar (Iic x) (Iic y)`. -/
theorem strict_lt_boolean_counterexamples {x y : P} (hxy : x < y) :
    (({x} : Set P) ∩ {y} = ∅ ∧ powersetDollar ({x} : Set P) {y} = {x} ∧
      ¬ (powersetDollar ({x} : Set P) {y} ⊆ ({x} : Set P) ∩ {y})) ∧
    (powersetSharp ({x, y} : Set P) {x, y} = {y} ∧
      powersetDollar ({x, y} : Set P) {x, y} = {y} ∧ ({y} : Set P) ≠ {x, y}) ∧
    (lowerSetSharp (LowerSet.Iic x) (LowerSet.Iic y) = ⊥ ∧
      lowerSetDollar (LowerSet.Iic x) (LowerSet.Iic y) = LowerSet.Iic x ∧
      (⊥ : LowerSet P) < LowerSet.Iic x) := by
  have hinter : ({x} : Set P) ∩ {y} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hzx, hzy⟩ ↦ hxy.ne (hzx.symm.trans hzy)
  have hdollar_xy : powersetDollar ({x} : Set P) {y} = {x} := by
    rw [powersetDollar_comm]
    exact powersetDollar_singleton_right_of_mem_lowerClosure
      (mem_lowerClosure.mpr ⟨y, Set.mem_singleton y, hxy.le⟩)
  have hpair_ne : ({y} : Set P) ≠ {x, y} := fun h ↦ by
    have hxmem : x ∈ ({y} : Set P) := h.symm ▸ Or.inl rfl
    exact hxy.ne (Set.mem_singleton_iff.mp hxmem)
  have hIic_ne : LowerSet.Iic x ≠ (⊥ : LowerSet P) := fun h ↦
    LowerSet.notMem_bot (h ▸ LowerSet.mem_Iic_iff.mpr le_rfl)
  refine ⟨⟨hinter, hdollar_xy, fun hsub ↦ ?_⟩,
    ⟨by rw [powersetSharp_self, maxSet_pair_of_lt hxy],
     by rw [powersetDollar_self_eq_maxSet, maxSet_pair_of_lt hxy], hpair_ne⟩,
    ⟨lowerSetSharp_Iic_of_ne hxy.ne, lowerSetDollar_Iic_of_le hxy.le,
     bot_lt_iff_ne_bot.mpr hIic_ne⟩⟩
  rw [hdollar_xy, hinter] at hsub
  exact Set.notMem_empty x (hsub (Set.mem_singleton x))

end DiscretePosetCollapse

section ComplementedCollapse

variable {D B : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

/-- When `D` is complemented (hence a Boolean lattice), `sharpOp = (· ⊓ ·)` on `D`. -/
theorem sharpOp_eq_inf_of_complementedLattice [ComplementedLattice D] :
    (sharpOp : D → D → D) = (· ⊓ ·) := by
  have hdisc := complementedLattice_iff_forall_joinIrred_le_imp_eq.mp ‹ComplementedLattice D›
  funext c d
  apply (birkhoffOrderIso D).injective
  rw [birkhoffOrderIso_sharpOp, birkhoffOrderIso_inf, lowerSetSharp_def,
    powersetSharp_eq_inter_of_forall_le_imp_eq hdisc, ← LowerSet.coe_inf,
    LowerSet.lowerClosure]

/-- When `D` is complemented (hence a Boolean lattice), `dollarOp = (· ⊓ ·)` on `D`. -/
theorem dollarOp_eq_inf_of_complementedLattice [ComplementedLattice D] :
    (dollarOp : D → D → D) = (· ⊓ ·) := by
  have hdisc := complementedLattice_iff_forall_joinIrred_le_imp_eq.mp ‹ComplementedLattice D›
  funext c d
  apply (birkhoffOrderIso D).injective
  rw [birkhoffOrderIso_dollarOp, birkhoffOrderIso_inf, lowerSetDollar_def,
    powersetDollar_eq_inter_of_forall_le_imp_eq hdisc, ← LowerSet.coe_inf,
    LowerSet.lowerClosure]

variable [BooleanAlgebra B] [Finite B] (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- When `D` is complemented (hence a Boolean lattice), `boolSharpOp m = (· ⊓ ·)` on `B`. -/
theorem boolSharpOp_eq_inf_of_complementedLattice [ComplementedLattice D] :
    (boolSharpOp m : B → B → B) = (· ⊓ ·) := by
  have hdisc := complementedLattice_iff_forall_joinIrred_le_imp_eq.mp ‹ComplementedLattice D›
  funext a b
  apply (atomSetOrderIso m).injective
  rw [atomSetOrderIso_boolSharpOp, (atomSetOrderIso m).map_inf,
    powersetSharp_eq_inter_of_forall_le_imp_eq hdisc]

/-- When `D` is complemented (hence a Boolean lattice), `boolDollarOp m = (· ⊓ ·)` on `B`. -/
theorem boolDollarOp_eq_inf_of_complementedLattice [ComplementedLattice D] :
    (boolDollarOp m : B → B → B) = (· ⊓ ·) := by
  have hdisc := complementedLattice_iff_forall_joinIrred_le_imp_eq.mp ‹ComplementedLattice D›
  funext a b
  apply (atomSetOrderIso m).injective
  rw [atomSetOrderIso_boolDollarOp, (atomSetOrderIso m).map_inf,
    powersetDollar_eq_inter_of_forall_le_imp_eq hdisc]

/-- When `D` is a finite complemented distributive lattice (i.e., a finite Boolean lattice), all
four operations `boolSharpOp m`, `boolDollarOp m`, `sharpOp`, and `dollarOp` coincide with binary
meet `(· ⊓ ·)`. -/
theorem boolean_ops_eq_inf_of_complementedLattice [ComplementedLattice D] :
    (boolSharpOp m : B → B → B) = (· ⊓ ·) ∧
      (boolDollarOp m : B → B → B) = (· ⊓ ·) ∧
      (sharpOp : D → D → D) = (· ⊓ ·) ∧
      (dollarOp : D → D → D) = (· ⊓ ·) :=
  ⟨boolSharpOp_eq_inf_of_complementedLattice m,
   boolDollarOp_eq_inf_of_complementedLattice m,
   sharpOp_eq_inf_of_complementedLattice,
   dollarOp_eq_inf_of_complementedLattice⟩

end ComplementedCollapse

section equivalences

variable {D B : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

private lemma exists_joinIrred_lt_of_not_complementedLattice (h : ¬ ComplementedLattice D) :
    ∃ x y : JoinIrred D, x < y := by
  rw [complementedLattice_iff_forall_joinIrred_le_imp_eq] at h
  push Not at h
  obtain ⟨x, y, hle, hne⟩ := h
  exact ⟨x, y, lt_of_le_of_ne hle hne⟩

/-- On a finite bounded distributive lattice `D`, `dollarOp = sharpOp` holds if and only if
`ComplementedLattice D`. -/
theorem dollarOp_eq_sharpOp_iff_complementedLattice :
    ((dollarOp : D → D → D) = sharpOp) ↔ ComplementedLattice D := by
  refine ⟨fun heq ↦ ?_, fun _ ↦ by
    rw [dollarOp_eq_inf_of_complementedLattice, sharpOp_eq_inf_of_complementedLattice]⟩
  by_contra hnot
  obtain ⟨x, y, hxy⟩ := exists_joinIrred_lt_of_not_complementedLattice hnot
  obtain ⟨-, -, hsharp, hdollar, hlt⟩ := strict_lt_boolean_counterexamples hxy
  have heq_xy : birkhoffOrderIso D (dollarOp (x : D) (y : D)) =
      birkhoffOrderIso D (sharpOp (x : D) (y : D)) :=
    congrArg (birkhoffOrderIso D) (congr_fun₂ heq (x : D) (y : D))
  rw [birkhoffOrderIso_dollarOp, birkhoffOrderIso_sharpOp, birkhoffOrderIso_coe_joinIrred,
    birkhoffOrderIso_coe_joinIrred, hdollar, hsharp] at heq_xy
  exact hlt.ne' heq_xy

variable [BooleanAlgebra B] [Finite B] (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- On `B`, `∀ a b : B, boolDollarOp m a b ≤ a ⊓ b` holds if and only if `ComplementedLattice D`. -/
theorem forall_boolDollarOp_le_inf_iff_complementedLattice :
    (∀ a b : B, boolDollarOp m a b ≤ a ⊓ b) ↔ ComplementedLattice D := by
  refine ⟨fun h ↦ ?_, fun _ a b ↦ by
    rw [boolDollarOp_eq_inf_of_complementedLattice m]⟩
  by_contra hnot
  obtain ⟨x, y, hxy⟩ := exists_joinIrred_lt_of_not_complementedLattice hnot
  obtain ⟨⟨_, _, hnot_sub⟩, -, -⟩ := strict_lt_boolean_counterexamples hxy
  have hle := h ((atomSetOrderIso m).symm {x}) ((atomSetOrderIso m).symm {y})
  rw [← (atomSetOrderIso m).le_iff_le, atomSetOrderIso_boolDollarOp, (atomSetOrderIso m).map_inf,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hle
  exact hnot_sub hle

/-- On `B`, both `boolSharpOp m` and `boolDollarOp m` are idempotent if and only if
`ComplementedLattice D`. -/
theorem boolSharpOp_and_boolDollarOp_idem_iff_complementedLattice :
    ((∀ a : B, boolSharpOp m a a = a) ∧ (∀ a : B, boolDollarOp m a a = a)) ↔
      ComplementedLattice D := by
  refine ⟨fun ⟨hsharp, _⟩ ↦ ?_, fun _ ↦
    ⟨fun a ↦ by simp only [boolSharpOp_eq_inf_of_complementedLattice m, inf_idem],
     fun a ↦ by simp only [boolDollarOp_eq_inf_of_complementedLattice m, inf_idem]⟩⟩
  by_contra hnot
  obtain ⟨x, y, hxy⟩ := exists_joinIrred_lt_of_not_complementedLattice hnot
  obtain ⟨-, ⟨hsharp_pair, _, hpair_ne⟩, -⟩ := strict_lt_boolean_counterexamples hxy
  have ha := hsharp ((atomSetOrderIso m).symm {x, y})
  have hset := congrArg (atomSetOrderIso m) ha
  rw [atomSetOrderIso_boolSharpOp, OrderIso.apply_symm_apply, hsharp_pair] at hset
  exact hpair_ne hset

/-- Four-way characterization of when a finite bounded distributive lattice `D` is Boolean
(`ComplementedLattice D`):
1. `∀ a b : B, boolDollarOp m a b ≤ a ⊓ b`
2. `boolSharpOp m` and `boolDollarOp m` are idempotent on `B`
3. `dollarOp = sharpOp` on `D`
4. `ComplementedLattice D`. -/
theorem boolean_characterization_tfae :
    [∀ a b : B, boolDollarOp m a b ≤ a ⊓ b,
     (∀ a : B, boolSharpOp m a a = a) ∧ (∀ a : B, boolDollarOp m a a = a),
     (dollarOp : D → D → D) = sharpOp,
     ComplementedLattice D].TFAE := by
  refine List.tfae_of_forall (b := ComplementedLattice D) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact forall_boolDollarOp_le_inf_iff_complementedLattice m
  · exact boolSharpOp_and_boolDollarOp_idem_iff_complementedLattice m
  · exact dollarOp_eq_sharpOp_iff_complementedLattice
  · exact Iff.rfl

/-- Statement-discrepancy characterization: the unprojected inequality
`∀ a b : B, a ⊓ b ≤ boolDollarOp m a b` printed in item 1 of the first four-way equivalence holds
if and only if `ComplementedLattice D` (rather than `IsForestLike (JoinIrred D)`). -/
theorem forall_inf_le_boolDollarOp_iff_complementedLattice :
    (∀ a b : B, a ⊓ b ≤ boolDollarOp m a b) ↔ ComplementedLattice D := by
  refine ⟨fun h ↦ ?_, fun hcomp a b ↦ ?_⟩
  · have hdollar : ∀ a : B, boolDollarOp m a a = a := fun a ↦
      le_antisymm (by simpa only [sup_idem] using boolDollarOp_le_sup m a a)
        (by simpa only [inf_idem] using h a a)
    exact (boolSharpOp_and_boolDollarOp_idem_iff_complementedLattice m).mp
      ⟨fun a ↦ ((boolSharpOp_dollarOp_chain m a).2.1).trans (hdollar a), hdollar⟩
  · let _ : ComplementedLattice D := hcomp
    simp only [boolDollarOp_eq_inf_of_complementedLattice m, le_rfl]

end equivalences

/-- Four-way Boolean characterization parameterized directly by the cardinality hypothesis
`Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)`. -/
theorem boolean_characterization_tfae_of_natCard_eq {D B : Type*} [DistribLattice D]
    [BoundedOrder D] [Finite D] [BooleanAlgebra B] [Finite B]
    (hcard : Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)) :
    [∀ a b : B, boolDollarOp (atomEquivJoinIrredOfNatCardEq hcard) a b ≤ a ⊓ b,
     (∀ a : B, boolSharpOp (atomEquivJoinIrredOfNatCardEq hcard) a a = a) ∧
       (∀ a : B, boolDollarOp (atomEquivJoinIrredOfNatCardEq hcard) a a = a),
     (dollarOp : D → D → D) = sharpOp,
     ComplementedLattice D].TFAE :=
  boolean_characterization_tfae (atomEquivJoinIrredOfNatCardEq hcard)

end BooleanCharacterization

/-! ### Compiling `Fin 3` / `Bool × Bool` counterexample and three-regime benchmarks -/

section CounterexampleAndBenchmarks

/-- `(true, false)` is an atom of the four-element Boolean algebra `Bool × Bool`. -/
theorem order_isAtom_true_false : IsAtom ((true, false) : Bool × Bool) := by
  refine ⟨by decide, fun ⟨b₁, b₂⟩ hlt ↦ ?_⟩
  obtain ⟨⟨_, h₂⟩, hne⟩ := lt_iff_le_not_ge.mp hlt
  rcases b₁ <;> rcases b₂
  · rfl
  · exact absurd h₂ (by decide)
  · exact absurd (le_rfl : (true, false) ≤ (true, false)) hne
  · exact absurd h₂ (by decide)

/-- `(false, true)` is an atom of the four-element Boolean algebra `Bool × Bool`. -/
theorem order_isAtom_false_true : IsAtom ((false, true) : Bool × Bool) := by
  refine ⟨by decide, fun ⟨b₁, b₂⟩ hlt ↦ ?_⟩
  obtain ⟨⟨h₁, _⟩, hne⟩ := lt_iff_le_not_ge.mp hlt
  rcases b₁ <;> rcases b₂
  · rfl
  · exact absurd (le_rfl : (false, true) ≤ (false, true)) hne
  · exact absurd h₁ (by decide)
  · exact absurd h₁ (by decide)

/-- Classification of atoms in `Bool × Bool`: the atoms are `(true, false)` and `(false, true)`. -/
theorem order_isAtom_bool_prod_iff {b : Bool × Bool} :
    IsAtom b ↔ b = (true, false) ∨ b = (false, true) := by
  rcases b with ⟨_ | _, _ | _⟩
  · exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ by rcases h with h | h <;> cases h⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ order_isAtom_false_true⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ order_isAtom_true_false⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    have hlt : ((true, false) : Bool × Bool) < (true, true) :=
      lt_iff_le_not_ge.mpr ⟨⟨by decide, by decide⟩, fun ⟨_, h₂⟩ ↦ absurd h₂ (by decide)⟩
    have hbot : ((true, false) : Bool × Bool) = ⊥ := h.2 (true, false) hlt
    revert hbot; decide

/-- On the three-element chain `Fin 3`, the middle element `1` is join-irreducible. -/
theorem forest_supIrred_one_fin3 : SupIrred (1 : Fin 3) := by
  rw [supIrred_iff_not_isMin]
  intro h
  have h0 := h (Fin.zero_le 1)
  revert h0; decide

/-- Classification of join-irreducible elements of `Fin 3`: `SupIrred d ↔ d = 1 ∨ d = 2`. -/
theorem forest_supIrred_fin3_iff {d : Fin 3} : SupIrred d ↔ d = 1 ∨ d = 2 := by
  rcases d with ⟨_ | _ | _ | n, hn⟩
  · refine ⟨fun h ↦ absurd rfl h.ne_bot, fun h ↦ ?_⟩
    rcases h with h | h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ forest_supIrred_one_fin3⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ supIrred_two_fin3⟩
  · omega

/-- Explicit bijection between the two atoms of `Bool × Bool` and the two join-irreducible
elements `1 < 2` of `Fin 3`, sending `(true, false) ↦ 1` and `(false, true) ↦ 2`. -/
def forestFin3AtomEquiv : {b : Bool × Bool // IsAtom b} ≃ JoinIrred (Fin 3) where
  toFun a := if a.1.1 then ⟨1, forest_supIrred_one_fin3⟩ else ⟨2, supIrred_two_fin3⟩
  invFun x :=
    if x.1 = 1 then ⟨(true, false), order_isAtom_true_false⟩
    else ⟨(false, true), order_isAtom_false_true⟩
  left_inv := by
    rintro ⟨a, ha⟩
    rcases order_isAtom_bool_prod_iff.mp ha with rfl | rfl <;> exact Subtype.ext rfl
  right_inv := by
    rintro ⟨x, hx⟩
    rcases forest_supIrred_fin3_iff.mp hx with rfl | rfl <;> exact Subtype.ext rfl

theorem forestFin3AtomEquiv_def (a : {b : Bool × Bool // IsAtom b}) :
    forestFin3AtomEquiv a =
      if a.1.1 then ⟨1, forest_supIrred_one_fin3⟩ else ⟨2, supIrred_two_fin3⟩ := rfl

@[simp, grind =]
theorem forestFin3AtomEquiv_apply (a : {b : Bool × Bool // IsAtom b}) :
    (forestFin3AtomEquiv a : Fin 3) = if a.1.1 then 1 else 2 := by
  rw [forestFin3AtomEquiv_def]; split_ifs <;> rfl

@[simp, grind =]
theorem forestFin3AtomEquiv_symm_apply (x : JoinIrred (Fin 3)) :
    (forestFin3AtomEquiv.symm x : Bool × Bool) =
      if x.1 = 1 then (true, false) else (false, true) := by
  change (if x.1 = 1 then
      (⟨(true, false), order_isAtom_true_false⟩ : {b : Bool × Bool // IsAtom b})
    else ⟨(false, true), order_isAtom_false_true⟩).1 = _
  split_ifs <;> rfl

/-- Explicit evaluation at `a = b = ⊤` on `Bool × Bool` over `Fin 3`:
`boolDollarOp forestFin3AtomEquiv ⊤ ⊤ = (false, true)`, strictly below `⊤ = (true, true)`. -/
theorem boolDollarOp_forestFin3AtomEquiv_top_top :
    boolDollarOp forestFin3AtomEquiv ⊤ ⊤ = (false, true) := by
  have hmax : maxSet (Set.univ : Set (JoinIrred (Fin 3))) = {⟨2, supIrred_two_fin3⟩} := by
    ext y
    rw [mem_maxSet_iff_forall_le, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hy2 : y ≤ ⟨2, supIrred_two_fin3⟩ := by
        change (y : Fin 3) ≤ 2
        rcases forest_supIrred_fin3_iff.mp y.2 with hy | hy
        · rw [hy]; decide
        · rw [hy]
      exact hle (Set.mem_univ _) hy2
    · subst hy
      refine ⟨Set.mem_univ _, fun z _ hle ↦ Subtype.ext (le_antisymm hle ?_)⟩
      change (z : Fin 3) ≤ 2
      rcases forest_supIrred_fin3_iff.mp z.2 with hz | hz
      · rw [hz]; decide
      · rw [hz]
  have htop : atomSetOrderIso forestFin3AtomEquiv (⊤ : Bool × Bool) = Set.univ :=
    (atomSetOrderIso forestFin3AtomEquiv).map_top
  rw [boolDollarOp_def, htop, powersetDollar_self_eq_maxSet, hmax,
    atomSetOrderIso_symm_singleton, forestFin3AtomEquiv_symm_apply]
  decide

/-- `Fin 3` is not a complemented lattice (`1 : Fin 3` has no complement). -/
theorem not_complementedLattice_fin3 : ¬ ComplementedLattice (Fin 3) := by
  rw [complementedLattice_iff_forall_joinIrred_le_imp_eq]
  intro h
  have heq := h ⟨1, forest_supIrred_one_fin3⟩ ⟨2, supIrred_two_fin3⟩
    (Subtype.coe_le_coe.mp (by decide : (1 : Fin 3) ≤ 2))
  have hval : (1 : Fin 3) = 2 := congrArg Subtype.val heq
  revert hval; decide

/-- Concrete counterexample to the unprojected equivalence `(4) ↔ (1)` on `D = Fin 3` and
`B = Bool × Bool`: `JoinIrred (Fin 3)` is forest-like, `dollarOp = (· ⊓ ·)`, and `dollarOp` is
associative on `Fin 3`, yet `¬ ∀ a b : Bool × Bool, a ⊓ b ≤ boolDollarOp forestFin3AtomEquiv a b`
(refuted at `a = b = ⊤`). -/
theorem fin3_forestLike_not_forall_inf_le_boolDollarOp :
    (¬ ∃ x y z : JoinIrred (Fin 3), Incomp y z ∧ (x : Fin 3) ≤ (y : Fin 3) ⊓ (z : Fin 3)) ∧
      (dollarOp : Fin 3 → Fin 3 → Fin 3) = (· ⊓ ·) ∧
      (∀ a b c : Fin 3, dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c)) ∧
      ¬ ((⊤ : Bool × Bool) ⊓ ⊤ ≤ boolDollarOp forestFin3AtomEquiv ⊤ ⊤) ∧
      ¬ (∀ a b : Bool × Bool, a ⊓ b ≤ boolDollarOp forestFin3AtomEquiv a b) := by
  have hF : IsForestLike (JoinIrred (Fin 3)) := isForestLike_of_linearOrder _
  have hnot_top : ¬ ((⊤ : Bool × Bool) ⊓ ⊤ ≤ boolDollarOp forestFin3AtomEquiv ⊤ ⊤) := by
    rw [boolDollarOp_forestFin3AtomEquiv_top_top]
    decide
  exact ⟨isForestLike_joinIrred_iff.mp hF,
    dollarOp_eq_inf_iff_isForestLike.mpr hF,
    dollarOp_assoc_iff_isForestLike.mpr hF,
    hnot_top,
    fun h ↦ hnot_top (h ⊤ ⊤)⟩

/-- **Regime 1 benchmark (Boolean, non-degenerate)**: the 4-element Boolean algebra `Bool × Bool`
has two incomparable join-irreducible elements, satisfies `ComplementedLattice (Bool × Bool)` and
`IsForestLike (JoinIrred (Bool × Bool))`, and collapses both `sharpOp` and `dollarOp` to
`(· ⊓ ·)`. -/
theorem boolProd_boolean_regime_benchmark :
    Nat.card (Bool × Bool) = 4 ∧
      (∃ y z : JoinIrred (Bool × Bool), Incomp y z) ∧
      ComplementedLattice (Bool × Bool) ∧
      IsForestLike (JoinIrred (Bool × Bool)) ∧
      (sharpOp : Bool × Bool → Bool × Bool → Bool × Bool) = (· ⊓ ·) ∧
      (dollarOp : Bool × Bool → Bool × Bool → Bool × Bool) = (· ⊓ ·) := by
  refine ⟨by simp,
    ⟨⟨(true, false), isAtom_imp_supIrred order_isAtom_true_false⟩,
     ⟨(false, true), isAtom_imp_supIrred order_isAtom_false_true⟩,
     ⟨fun h ↦ by revert h; decide, fun h ↦ by revert h; decide⟩⟩,
    inferInstance,
    isForestLike_of_forall_le_imp_eq
      (complementedLattice_iff_forall_joinIrred_le_imp_eq.mp inferInstance),
    sharpOp_eq_inf_of_complementedLattice,
    dollarOp_eq_inf_of_complementedLattice⟩

/-- **Regime 2 benchmark (forest-like, non-Boolean)**: the 3-element chain `Fin 3` satisfies
`IsForestLike (JoinIrred (Fin 3))` and `dollarOp = (· ⊓ ·)`, while `¬ ComplementedLattice (Fin 3)`
and `dollarOp ≠ sharpOp`. -/
theorem fin3_forestLike_nonBoolean_regime_benchmark :
    Nat.card (Fin 3) = 3 ∧
      IsForestLike (JoinIrred (Fin 3)) ∧
      (dollarOp : Fin 3 → Fin 3 → Fin 3) = (· ⊓ ·) ∧
      ¬ ComplementedLattice (Fin 3) ∧
      (dollarOp : Fin 3 → Fin 3 → Fin 3) ≠ sharpOp := by
  have hF : IsForestLike (JoinIrred (Fin 3)) := isForestLike_of_linearOrder _
  exact ⟨by simp, hF, dollarOp_eq_inf_iff_isForestLike.mpr hF, not_complementedLattice_fin3,
    fun h ↦ not_complementedLattice_fin3 (dollarOp_eq_sharpOp_iff_complementedLattice.mp h)⟩

private lemma supIrred_coe_bot_withBot {L : Type*} [SemilatticeSup L] [OrderBot L] :
    SupIrred ((⊥ : L) : WithBot L) := by
  refine ⟨fun hmin ↦ WithBot.bot_ne_coe (le_bot_iff.mp (hmin bot_le)).symm, fun a b hab ↦ ?_⟩
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe
  · exact absurd hab WithBot.bot_ne_coe
  · rw [bot_sup_eq] at hab; exact Or.inr hab
  · rw [sup_bot_eq] at hab; exact Or.inl hab
  · rw [← WithBot.coe_sup, WithBot.coe_eq_coe] at hab
    exact Or.inl (congrArg WithBot.some (sup_eq_bot_iff.mp hab).1)

private lemma supIrred_coe_withBot {L : Type*} [SemilatticeSup L] {u : L} (hu : SupIrred u) :
    SupIrred (u : WithBot L) := by
  refine ⟨fun hmin ↦ WithBot.bot_ne_coe (le_bot_iff.mp (hmin bot_le)).symm, fun a b hab ↦ ?_⟩
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe
  · exact absurd hab WithBot.bot_ne_coe
  · rw [bot_sup_eq] at hab; exact Or.inr hab
  · rw [sup_bot_eq] at hab; exact Or.inl hab
  · rw [← WithBot.coe_sup, WithBot.coe_eq_coe] at hab
    exact (hu.2 hab).imp (congrArg WithBot.some) (congrArg WithBot.some)

/-- **Regime 3 benchmark (non-forest-like 5-element distributive lattice)**: `WithBot (Bool × Bool)`
has 5 elements and 3 join-irreducibles forming a V-poset (`↑(false, false)` below the incomparable
elements `↑(true, false)` and `↑(false, true)`), so `¬ IsForestLike (JoinIrred (WithBot (Bool ×
Bool)))`, `dollarOp` is not associative, and `dollarOp ≠ (· ⊓ ·)`. -/
theorem withBotBoolProd_nonForestLike_regime_benchmark :
    Nat.card (WithBot (Bool × Bool)) = 5 ∧
      ¬ IsForestLike (JoinIrred (WithBot (Bool × Bool))) ∧
      ¬ (∀ a b c : WithBot (Bool × Bool),
          dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c)) ∧
      (dollarOp : WithBot (Bool × Bool) → WithBot (Bool × Bool) → WithBot (Bool × Bool)) ≠
        (· ⊓ ·) := by
  have hnotF : ¬ IsForestLike (JoinIrred (WithBot (Bool × Bool))) := by
    rw [not_isForestLike_iff]
    refine ⟨⟨((false, false) : Bool × Bool), supIrred_coe_bot_withBot⟩,
      ⟨((true, false) : Bool × Bool),
        supIrred_coe_withBot (isAtom_imp_supIrred order_isAtom_true_false)⟩,
      ⟨((false, true) : Bool × Bool),
        supIrred_coe_withBot (isAtom_imp_supIrred order_isAtom_false_true)⟩, ?_, ?_, ?_⟩
    · rw [incomp_iff, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe, WithBot.coe_le_coe,
        WithBot.coe_le_coe]
      exact ⟨by decide, by decide⟩
    · exact Subtype.coe_le_coe.mp (WithBot.coe_le_coe.mpr bot_le)
    · exact Subtype.coe_le_coe.mp (WithBot.coe_le_coe.mpr bot_le)
  have hcard : Nat.card (WithBot (Bool × Bool)) = 5 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact ⟨hcard, hnotF,
    fun h ↦ hnotF (dollarOp_assoc_iff_isForestLike.mp h),
    fun h ↦ hnotF (dollarOp_eq_inf_iff_isForestLike.mp h)⟩

/-- The canonical 3-element V-poset `WithBot (Unit ⊕ Unit)`, obtained by adjoining a bottom element
`⊥` below the 2-element discrete disjoint-sum antichain `Unit ⊕ Unit`. -/
abbrev VPoset : Type := WithBot (Unit ⊕ Unit)

/-- The 3-element V-poset `VPoset` is not forest-like: `⊥` lies below the incomparable elements
`↑(Sum.inl ())` and `↑(Sum.inr ())`. -/
theorem not_isForestLike_vPoset : ¬ IsForestLike VPoset := by
  rw [not_isForestLike_iff]
  refine ⟨⊥, ((Sum.inl () : Unit ⊕ Unit) : VPoset), ((Sum.inr () : Unit ⊕ Unit) : VPoset),
    ?_, bot_le, bot_le⟩
  rw [incomp_iff, WithBot.coe_le_coe, WithBot.coe_le_coe]
  exact ⟨by simp, by simp⟩

/-- On `LowerSet VPoset`, `lowerSetDollar` is neither associative nor equal to `(· ⊓ ·)`. -/
theorem lowerSet_vPoset_nonForestLike_benchmark :
    ¬ (∀ A B C : LowerSet VPoset,
        lowerSetDollar (lowerSetDollar A B) C = lowerSetDollar A (lowerSetDollar B C)) ∧
      (lowerSetDollar : LowerSet VPoset → LowerSet VPoset → LowerSet VPoset) ≠ (· ⊓ ·) :=
  ⟨fun h ↦ not_isForestLike_vPoset (lowerSetDollar_assoc_iff_isForestLike.mp h),
   fun h ↦ not_isForestLike_vPoset (lowerSetDollar_eq_inf_iff_isForestLike.mp h)⟩

private lemma supIrred_mk_Iic_lowerSetAlg {P : Type*} [PartialOrder P] (p : P) :
    SupIrred (⟨LowerSet.Iic p⟩ : LowerSetAlg P) := by
  refine ⟨fun hmin ↦ ?_, fun A B hAB ↦ ?_⟩
  · have hbot : LowerSet.Iic p ≤ (⊥ : LowerSet P) := LowerSetAlg.mk_le_mk.mp (hmin bot_le)
    exact LowerSet.notMem_bot (hbot (LowerSet.mem_Iic_iff.mpr le_rfl))
  · have hp : p ∈ A.toLowerSet ⊔ B.toLowerSet := by
      have heq : A.toLowerSet ⊔ B.toLowerSet = LowerSet.Iic p := congrArg LowerSetAlg.toLowerSet hAB
      rw [heq]
      exact LowerSet.mem_Iic_iff.mpr le_rfl
    have hAB_le : A.toLowerSet ⊔ B.toLowerSet ≤ LowerSet.Iic p :=
      (congrArg LowerSetAlg.toLowerSet hAB).le
    rcases LowerSet.mem_sup_iff.mp hp with hpA | hpB
    · exact Or.inl (LowerSetAlg.ext (le_antisymm (le_sup_left.trans hAB_le)
        (fun _ hx ↦ A.toLowerSet.lower (LowerSet.mem_Iic_iff.mp hx) hpA)))
    · exact Or.inr (LowerSetAlg.ext (le_antisymm (le_sup_right.trans hAB_le)
        (fun _ hx ↦ B.toLowerSet.lower (LowerSet.mem_Iic_iff.mp hx) hpB)))

/-- **Regime 3 lower-set benchmark (`LowerSetAlg VPoset`)**: the 5-element lower-set distributive
lattice over `VPoset` has a non-forest-like poset of join-irreducible elements, non-associative
`dollarOp`, and `dollarOp ≠ (· ⊓ ·)`. -/
theorem lowerSetAlg_vPoset_nonForestLike_regime_benchmark :
    ¬ IsForestLike (JoinIrred (LowerSetAlg VPoset)) ∧
      ¬ (∀ a b c : LowerSetAlg VPoset,
          dollarOp (dollarOp a b) c = dollarOp a (dollarOp b c)) ∧
      (dollarOp : LowerSetAlg VPoset → LowerSetAlg VPoset → LowerSetAlg VPoset) ≠ (· ⊓ ·) := by
  have hnotF : ¬ IsForestLike (JoinIrred (LowerSetAlg VPoset)) := by
    rw [not_isForestLike_iff]
    refine ⟨⟨⟨LowerSet.Iic ⊥⟩, supIrred_mk_Iic_lowerSetAlg ⊥⟩,
      ⟨⟨LowerSet.Iic ((Sum.inl () : Unit ⊕ Unit) : VPoset)⟩, supIrred_mk_Iic_lowerSetAlg _⟩,
      ⟨⟨LowerSet.Iic ((Sum.inr () : Unit ⊕ Unit) : VPoset)⟩, supIrred_mk_Iic_lowerSetAlg _⟩,
      ?_, ?_, ?_⟩
    · rw [incomp_iff, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe, LowerSetAlg.mk_le_mk,
        LowerSetAlg.mk_le_mk]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hle : ((Sum.inl () : Unit ⊕ Unit) : VPoset) ≤ (Sum.inr () : Unit ⊕ Unit) :=
          LowerSet.mem_Iic_iff.mp (h (LowerSet.mem_Iic_iff.mpr le_rfl))
        rw [WithBot.coe_le_coe] at hle
        exact (by simp : ¬ (Sum.inl () : Unit ⊕ Unit) ≤ Sum.inr ()) hle
      · have hle : ((Sum.inr () : Unit ⊕ Unit) : VPoset) ≤ (Sum.inl () : Unit ⊕ Unit) :=
          LowerSet.mem_Iic_iff.mp (h (LowerSet.mem_Iic_iff.mpr le_rfl))
        rw [WithBot.coe_le_coe] at hle
        exact (by simp : ¬ (Sum.inr () : Unit ⊕ Unit) ≤ Sum.inl ()) hle
    · exact Subtype.coe_le_coe.mp (LowerSetAlg.mk_le_mk.mpr
        fun _ hw ↦ LowerSet.mem_Iic_iff.mpr ((LowerSet.mem_Iic_iff.mp hw).trans bot_le))
    · exact Subtype.coe_le_coe.mp (LowerSetAlg.mk_le_mk.mpr
        fun _ hw ↦ LowerSet.mem_Iic_iff.mpr ((LowerSet.mem_Iic_iff.mp hw).trans bot_le))
  exact ⟨hnotF,
    fun h ↦ hnotF (dollarOp_assoc_iff_isForestLike.mp h),
    fun h ↦ hnotF (dollarOp_eq_inf_iff_isForestLike.mp h)⟩

end CounterexampleAndBenchmarks

end Papers.arxiv_1409_5920
