module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Leike, Matthias Heizmann, "Geometric
   Series as Nontermination Arguments for Linear Lasso Programs", arXiv:1405.4413,
   https://arxiv.org/abs/1405.4413. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_1405_4413.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_1405_4413.Soundness

/-!
# Recurrence Sets and Polyhedral Recurrence Sets

This module formalizes Subsection 5.1 of Jan Leike and Matthias Heizmann,
*Geometric Series as Nontermination Arguments for Linear Lasso Programs* (`arXiv:1405.4413`):

- **Soundness of recurrence sets** (`LinearLassoProgram.IsRecurrenceSet.exists_infiniteExecution`):
  every recurrence set yields an infinite execution of `P`.
- **Recurrence-set Lemma** (`main.tex:432–445`): for any geometric nontermination argument
  `N = (x₀, x₁, y, λ)`, the orbit set
  `S = {x₁ + ∑_{i ∈ range t} λ^i y | t ∈ ℕ}` (which includes `x₁` at `t = 0`) is a recurrence set
  for `P` (`GeometricNonterminationArgument.isRecurrenceSet_orbitSet`). We also provide a
  compiling counterexample (`literalOrbitSet_not_always_recurrenceSet`) showing that the literal
  inclusive sum `∑_{i=0}^t λ^i y` at `main.tex:437` omits `x₁` when `y ≠ 0` and can fail to meet
  the range of `STEM`.
- **Polyhedral recurrence sets** (`main.tex:447–456`): for every geometric nontermination argument
  `N`, the ray polyhedron `rayPolyhedron N z` (for any finite spanning family `z` of `y⊥`) is a
  convex polyhedron (`TauCeti.IsConvexPolyhedron`) and a recurrence set for `P` for all `λ > 0`
  (`GeometricNonterminationArgument.isRecurrenceSet_rayPolyhedron`,
  `GeometricNonterminationArgument.exists_polyhedral_recurrenceSet`). When `λ < 1`, adding the
  repaired upper bound `yᵀ(x - x₁) ≤ yᵀ((1 - λ)⁻¹ y)` yields a bounded polyhedral recurrence set
  (`isRecurrenceSet_boundedRayPolyhedron`), whereas the literal parenthetical inequality
  `yᵀ(x - x₁) ≤ yᵀ(x₁ + (1 - λ)⁻¹ y)` at `main.tex:455` can produce the empty set
  (`literalBoundedRayPolyhedron_not_always_recurrenceSet`).
-/

public section

namespace Papers.arxiv_1405_4413

open Matrix

/-! ### Recurrence Sets Induce Infinite Executions -/

/-- Every recurrence set `S` for a linear lasso program `P` induces an infinite execution of `P`. -/
theorem LinearLassoProgram.IsRecurrenceSet.exists_infiniteExecution {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} {S : Set (Fin n → ℝ)}
    (hRec : P.IsRecurrenceSet S) :
    ∃ x : ℕ → Fin n → ℝ, P.IsInfiniteExecution x := by
  classical
  obtain ⟨⟨x₀, x₁, hstem, hx₁⟩, hnext⟩ := (LinearLassoProgram.isRecurrenceSet_iff P S).mp hRec
  let step : {v : Fin n → ℝ // v ∈ S} → {v : Fin n → ℝ // v ∈ S} := fun v ↦
    ⟨(hnext v.1 v.2).choose, (hnext v.1 v.2).choose_spec.1⟩
  let seq : ℕ → {v : Fin n → ℝ // v ∈ S} := Nat.rec ⟨x₁, hx₁⟩ fun _ prev ↦ step prev
  let exec : ℕ → Fin n → ℝ
    | 0 => x₀
    | t + 1 => (seq t).1
  refine ⟨exec, ?_⟩
  rw [LinearLassoProgram.isInfiniteExecution_iff]
  refine ⟨hstem, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact (hnext (seq k).1 (seq k).2).choose_spec.2

/-! ### Subsection 5.1 Lemma: Geometric Orbit as a Recurrence Set (`main.tex:432–445`) -/

/-- The geometric orbit set `S = {x₁ + ∑_{i ∈ range t} λ^i y | t ∈ ℕ}` (including `x₁` at `t = 0`),
repairing the off-by-one upper summation limit in `main.tex:437`. -/
def GeometricNonterminationArgument.orbitSet {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P) :
    Set (Fin n → ℝ) :=
  {x | ∃ t : ℕ, x = N.x₁ + ∑ i ∈ Finset.range t, (N.lam ^ i) • N.y}

/-- **Subsection 5.1 Lemma** (`main.tex:432–445`, repaired upper summation limit):
For every geometric nontermination argument `N = (x₀, x₁, y, λ)` for `P`, `N.orbitSet` is a
recurrence set for `P`. -/
theorem GeometricNonterminationArgument.isRecurrenceSet_orbitSet {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P) :
    P.IsRecurrenceSet N.orbitSet := by
  rw [LinearLassoProgram.isRecurrenceSet_iff]
  refine ⟨⟨N.x₀, N.x₁, N.init, ⟨0, by simp only [Finset.range_zero, Finset.sum_empty, add_zero]⟩⟩,
    ?_⟩
  rintro x ⟨t, rfl⟩
  refine ⟨N.exec (t + 2), ⟨t + 1, rfl⟩, ?_⟩
  simpa only [GeometricNonterminationArgument.exec_succ] using N.loop_step t

/-- The literal orbit set printed in `main.tex:437` with inclusive upper summation limit `t`:
`S_lit = {x₁ + ∑_{i=0}^t λ^i y | t ∈ ℕ}` (which omits `x₁` whenever `y ≠ 0`). -/
def GeometricNonterminationArgument.literalOrbitSet {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P) :
    Set (Fin n → ℝ) :=
  {x | ∃ t : ℕ, x = N.x₁ + ∑ i ∈ Finset.range (t + 1), (N.lam ^ i) • N.y}

/-- Discrepancy witness for the Subsection 5.1 Lemma (`main.tex:432–439`): under the literal
inclusive sum `∑_{i=0}^t λ^i y` (`t ∈ ℕ`), the set `N.literalOrbitSet` can fail to intersect
the range of `STEM`, and hence fail to be a recurrence set for `P`. -/
theorem literalOrbitSet_not_always_recurrenceSet :
    ∃ (P : LinearLassoProgram 1 2 2) (N : GeometricNonterminationArgument P),
      ¬ P.IsRecurrenceSet N.literalOrbitSet := by
  let stem : LinearTransition 1 2 :=
    LinearTransition.ofBlocks
      (Matrix.of fun _ _ ↦ 0)
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1)
      (fun _ ↦ 0)
  let loop : LinearTransition 1 2 :=
    LinearTransition.ofBlocks
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 1)
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1)
      (fun i ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1)
  let P : LinearLassoProgram 1 2 2 := ⟨stem, loop⟩
  let N : GeometricNonterminationArgument P :=
    { x₀ := 0
      x₁ := 0
      y := ![1]
      lam := 1
      lam_pos := by norm_num
      init := by
        change stem.holds 0 0
        rw [LinearTransition.holds_ofBlocks_iff]
        intro i
        fin_cases i <;> simp
      point := by
        change loop.holds 0 (0 + ![1])
        rw [LinearTransition.holds_ofBlocks_iff]
        intro i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      ray := by
        intro i
        change (loop.mat *ᵥ Sum.elim (![1] : Fin 1 → ℝ) ((1 : ℝ) • ![1])) i ≤ 0
        rw [LinearTransition.ofBlocks_mat, Matrix.fromCols_mulVec_sumElim]
        fin_cases i <;> simp [Matrix.mulVec, dotProduct] }
  refine ⟨P, N, ?_⟩
  intro hRec
  obtain ⟨⟨u, v, hstem, ⟨t, hv⟩⟩, _⟩ := (LinearLassoProgram.isRecurrenceSet_iff P _).mp hRec
  change stem.holds u v at hstem
  rw [LinearTransition.holds_ofBlocks_iff] at hstem
  have h0 := hstem ⟨0, by decide⟩
  have h1 := hstem ⟨1, by decide⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    zero_mul, zero_add] at h0 h1
  have hv0 : v 0 = 0 := by linarith
  have hvt : v 0 = (t : ℝ) + 1 := by
    simpa [N] using congrFun hv 0
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  linarith [hv0, hvt, hpos]

/-! ### Subsection 5.1: Polyhedral Recurrence Sets (`main.tex:447–456`) -/

/-- The orthogonal complement submodule `{v ∈ ℝ^n | yᵀ v = 0}` of a vector `y ∈ ℝ^n`. -/
def orthSubmodule {n : ℕ} (y : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | dotProduct y v = 0}
  add_mem' {u v} hu hv := by
    change dotProduct y (u + v) = 0
    rw [dotProduct_add, hu, hv, add_zero]
  zero_mem' := dotProduct_zero y
  smul_mem' c {v} hv := by
    change dotProduct y (c • v) = 0
    rw [dotProduct_smul, smul_eq_mul, hv, mul_zero]

/-- Characterization of membership in `orthSubmodule`. -/
theorem mem_orthSubmodule_iff {n : ℕ} (y v : Fin n → ℝ) :
    v ∈ orthSubmodule y ↔ dotProduct y v = 0 :=
  Iff.rfl

/-- Every orthogonal complement `orthSubmodule y` in `ℝ^n` admits a finite spanning family
`z : Fin n → ℝ^n` (`main.tex:453`). -/
theorem exists_orthSpan {n : ℕ} (y : Fin n → ℝ) :
    ∃ z : Fin n → Fin n → ℝ, Submodule.span ℝ (Set.range z) = orthSubmodule y := by
  by_cases hy : y = 0
  · refine ⟨fun i ↦ Pi.single i (1 : ℝ), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, mem_orthSubmodule_iff, hy, zero_dotProduct]
    · intro v _
      have hv : v = ∑ i : Fin n, (v i) • Pi.single i (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, rfl⟩
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    let z : Fin n → Fin n → ℝ := fun i ↦
      (y j₀) • Pi.single i (1 : ℝ) - (y i) • Pi.single j₀ (1 : ℝ)
    refine ⟨z, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, mem_orthSubmodule_iff, z, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_single, mul_one]
      ring
    · intro v hv
      have hdot : dotProduct y v = 0 := hv
      have hsum : v = ∑ i : Fin n, (v i / y j₀) • z i := by
        ext j
        simp only [z, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
        have h1 :
            (∑ i : Fin n,
              v i / y j₀ * (y j₀ * (if j = i then (1 : ℝ) else 0) -
                y i * (if j = j₀ then (1 : ℝ) else 0))) =
            (∑ i : Fin n, v i / y j₀ * (y j₀ * (if j = i then (1 : ℝ) else 0))) -
              (∑ i : Fin n, v i / y j₀ * (y i * (if j = j₀ then (1 : ℝ) else 0))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h1]
        have hleft :
            (∑ i : Fin n, v i / y j₀ * (y j₀ * (if j = i then (1 : ℝ) else 0))) = v j := by
          have hsimp :
              (∑ i : Fin n, v i / y j₀ * (y j₀ * (if j = i then (1 : ℝ) else 0))) =
                ∑ i : Fin n, if i = j then v i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hij : j = i
            · subst hij
              simp only [↓reduceIte, mul_one, div_mul_cancel₀ _ hj₀]
            · have hji : i ≠ j := Ne.symm hij
              simp only [hij, hji, ↓reduceIte, mul_zero]
          rw [hsimp, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        have hright :
            (∑ i : Fin n, v i / y j₀ * (y i * (if j = j₀ then (1 : ℝ) else 0))) = 0 := by
          by_cases hjj₀ : j = j₀
          · simp only [hjj₀, ↓reduceIte, mul_one]
            have hfac :
                (∑ i : Fin n, v i / y j₀ * y i) = (y j₀)⁻¹ * dotProduct y v := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              field_simp [hj₀]
            rw [hfac, hdot, mul_zero]
          · simp only [hjj₀, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [hleft, hright, sub_zero]
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, rfl⟩

/-- The polyhedral ray recurrence set `S = {x ∈ ℝ^n | yᵀ(x - x₁) ≥ 0 ∧ ∀ i, zᵢᵀ(x - x₁) = 0}`
associated with `N = (x₀, x₁, y, λ)` and a family `z` (`main.tex:449–453`). -/
def GeometricNonterminationArgument.rayPolyhedron {n mStem mLoop k : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    (z : Fin k → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | 0 ≤ dotProduct N.y (x - N.x₁) ∧ ∀ i : Fin k, dotProduct (z i) (x - N.x₁) = 0}

private def dotAffineFunctional {n : ℕ} (a x₀ : Fin n → ℝ) (c : ℝ) : (Fin n → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := dotProduct a (x - x₀) - c
  linear :=
    { toFun := fun v ↦ dotProduct a v
      map_add' := dotProduct_add a
      map_smul' := fun s v ↦ by
        simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  map_vadd' p v := by
    change dotProduct a ((v + p) - x₀) - c = dotProduct a v + (dotProduct a (p - x₀) - c)
    rw [add_sub_assoc, dotProduct_add]
    ring
  cont := by
    have hfun : (fun x : Fin n → ℝ ↦ dotProduct a (x - x₀) - c) =
        (fun x ↦ (∑ j : Fin n, a j * (x j - x₀ j)) - c) := by
      funext x
      simp only [dotProduct, Pi.sub_apply]
    rw [hfun]
    fun_prop

/-- For any finite family `z`, `N.rayPolyhedron z` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron`). -/
theorem GeometricNonterminationArgument.isConvexPolyhedron_rayPolyhedron {n mStem mLoop k : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    (z : Fin k → Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (N.rayPolyhedron z) := by
  let g : Unit ⊕ Fin k ⊕ Fin k → ((Fin n → ℝ) →ᴬ[ℝ] ℝ)
    | Sum.inl () => dotAffineFunctional (-N.y) N.x₁ 0
    | Sum.inr (Sum.inl i) => dotAffineFunctional (z i) N.x₁ 0
    | Sum.inr (Sum.inr i) => dotAffineFunctional (-(z i)) N.x₁ 0
  have hEq : N.rayPolyhedron z = {x | ∀ idx : Unit ⊕ Fin k ⊕ Fin k, g idx x ≤ 0} := by
    ext x
    simp only [rayPolyhedron, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hz⟩ idx
      rcases idx with ⟨⟩ | (i | i)
      · change dotProduct (-N.y) (x - N.x₁) - 0 ≤ 0
        rw [neg_dotProduct, sub_zero]
        linarith
      · change dotProduct (z i) (x - N.x₁) - 0 ≤ 0
        rw [hz i, sub_zero]
      · change dotProduct (-(z i)) (x - N.x₁) - 0 ≤ 0
        rw [neg_dotProduct, hz i, neg_zero, sub_zero]
    · intro h
      refine ⟨?_, fun i ↦ ?_⟩
      · have h0 : dotProduct (-N.y) (x - N.x₁) - 0 ≤ 0 := h (Sum.inl ())
        rw [neg_dotProduct, sub_zero] at h0
        linarith
      · have hle : dotProduct (z i) (x - N.x₁) - 0 ≤ 0 := h (Sum.inr (Sum.inl i))
        have hge : dotProduct (-(z i)) (x - N.x₁) - 0 ≤ 0 := h (Sum.inr (Sum.inr i))
        rw [neg_dotProduct] at hge
        linarith
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private theorem dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    dotProduct v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext j
    have hsq : v j * v j = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ v i * v i := fun i _ ↦
        mul_self_nonneg (v i)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    exact dotProduct_zero 0

/-- When `z` spans `orthSubmodule N.y`, `N.rayPolyhedron z` equals the geometric ray
`{x₁ + c • y | c ≥ 0}` (for both `y = 0` and `y ≠ 0`). -/
theorem GeometricNonterminationArgument.rayPolyhedron_eq_ray {n mStem mLoop k : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    {z : Fin k → Fin n → ℝ} (hz : Submodule.span ℝ (Set.range z) = orthSubmodule N.y) :
    N.rayPolyhedron z = {x | ∃ c : ℝ, 0 ≤ c ∧ x = N.x₁ + c • N.y} := by
  ext x
  simp only [rayPolyhedron, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy_nonneg, hz_orth⟩
    -- Every `u ∈ orthSubmodule N.y` satisfies `dotProduct u (x - N.x₁) = 0`.
    have horth_all : ∀ u ∈ orthSubmodule N.y, dotProduct u (x - N.x₁) = 0 := by
      intro u hu
      rw [← hz] at hu
      refine Submodule.span_induction (p := fun u _ ↦ dotProduct u (x - N.x₁) = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        exact hz_orth i
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        rw [add_dotProduct, ha, hb, add_zero]
      · intro s a _ ha
        rw [smul_dotProduct, smul_eq_mul, ha, mul_zero]
    by_cases hy0 : N.y = 0
    · have hw_mem : x - N.x₁ ∈ orthSubmodule N.y := by
        simp only [mem_orthSubmodule_iff, hy0, zero_dotProduct]
      have hw0 : x - N.x₁ = 0 :=
        (dotProduct_self_eq_zero_iff (x - N.x₁)).mp (horth_all (x - N.x₁) hw_mem)
      refine ⟨0, le_rfl, ?_⟩
      simp only [zero_smul, add_zero]
      exact sub_eq_zero.mp hw0
    · have hyy_pos : 0 < dotProduct N.y N.y := by
        have hnonneg : 0 ≤ dotProduct N.y N.y :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (N.y i)
        have hne : dotProduct N.y N.y ≠ 0 := mt (dotProduct_self_eq_zero_iff N.y).mp hy0
        exact lt_of_le_of_ne hnonneg hne.symm
      let c : ℝ := dotProduct N.y (x - N.x₁) / dotProduct N.y N.y
      let u : Fin n → ℝ := (x - N.x₁) - c • N.y
      have hu_mem : u ∈ orthSubmodule N.y := by
        rw [mem_orthSubmodule_iff]
        change dotProduct N.y ((x - N.x₁) - c • N.y) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        simp only [c, div_mul_cancel₀ _ (ne_of_gt hyy_pos), sub_self]
      have hu_w : dotProduct u (x - N.x₁) = 0 := horth_all u hu_mem
      have hu_y : dotProduct u N.y = 0 := by
        rw [dotProduct_comm]
        exact hu_mem
      have hu_u : dotProduct u u = 0 := by
        change dotProduct u ((x - N.x₁) - c • N.y) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_w, hu_y, mul_zero, sub_zero]
      have hu0 : u = 0 := (dotProduct_self_eq_zero_iff u).mp hu_u
      refine ⟨c, div_nonneg hy_nonneg (le_of_lt hyy_pos), ?_⟩
      have hsub : x - N.x₁ = c • N.y := sub_eq_zero.mp hu0
      exact eq_add_of_sub_eq' hsub
  · rintro ⟨c, hc, rfl⟩
    simp only [add_sub_cancel_left]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hc (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (N.y j))
    · have hzi : z i ∈ orthSubmodule N.y := by
        rw [← hz]
        exact Submodule.subset_span ⟨i, rfl⟩
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, (mem_orthSubmodule_iff N.y (z i)).mp hzi,
        mul_zero]

private theorem GeometricNonterminationArgument.ray_step {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    {c : ℝ} (hc : 0 ≤ c) :
    P.loop.holds (N.x₁ + c • N.y) (N.x₁ + (1 + c * N.lam) • N.y) := by
  rw [LinearTransition.holds_iff]
  have hnext : N.x₁ + (1 + c * N.lam) • N.y = (N.x₁ + N.y) + c • (N.lam • N.y) := by
    rw [add_smul, one_smul, mul_smul, add_assoc]
  rw [hnext, sumElim_add, sumElim_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  intro j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hpoint : (P.loop.mat *ᵥ Sum.elim N.x₁ (N.x₁ + N.y)) j ≤ P.loop.rhs j :=
    (LinearTransition.holds_iff _ _ _).mp N.point j
  have hray : (P.loop.mat *ᵥ Sum.elim N.y (N.lam • N.y)) j ≤ 0 := N.ray j
  have hterm : c * (P.loop.mat *ᵥ Sum.elim N.y (N.lam • N.y)) j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc hray
  linarith

/-- **Subsection 5.1 (Polyhedral recurrence set, `main.tex:447–453`)**:
For any geometric nontermination argument `N` (with any `λ > 0`, including `λ < 1`) and any
spanning family `z` of `orthSubmodule N.y`, `N.rayPolyhedron z` is a recurrence set for `P`. -/
theorem GeometricNonterminationArgument.isRecurrenceSet_rayPolyhedron {n mStem mLoop k : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    {z : Fin k → Fin n → ℝ} (hz : Submodule.span ℝ (Set.range z) = orthSubmodule N.y) :
    P.IsRecurrenceSet (N.rayPolyhedron z) := by
  rw [LinearLassoProgram.isRecurrenceSet_iff, N.rayPolyhedron_eq_ray hz]
  refine ⟨⟨N.x₀, N.x₁, N.init, ⟨0, le_rfl, by simp only [zero_smul, add_zero]⟩⟩, ?_⟩
  rintro x ⟨c, hc, rfl⟩
  have hc' : 0 ≤ 1 + c * N.lam := by
    have : 0 ≤ c * N.lam := mul_nonneg hc (le_of_lt N.lam_pos)
    linarith
  exact ⟨N.x₁ + (1 + c * N.lam) • N.y, ⟨1 + c * N.lam, hc', rfl⟩, N.ray_step hc⟩

/-- **Subsection 5.1 (Existence of a polyhedral recurrence set, `main.tex:447–453`)**:
For every geometric nontermination argument `N` for `P`, there exists a recurrence set `S` for `P`
that is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem GeometricNonterminationArgument.exists_polyhedral_recurrenceSet {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P) :
    ∃ S : Set (Fin n → ℝ), TauCeti.IsConvexPolyhedron S ∧ P.IsRecurrenceSet S := by
  obtain ⟨z, hz⟩ := exists_orthSpan N.y
  exact ⟨N.rayPolyhedron z, N.isConvexPolyhedron_rayPolyhedron z,
    N.isRecurrenceSet_rayPolyhedron hz⟩

/-- The repaired bounded polyhedral recurrence set for `λ < 1` (`main.tex:454–455`), adding the
upper bound `yᵀ(x - x₁) ≤ yᵀ((1 - λ)⁻¹ y)` (equivalently `yᵀ x ≤ yᵀ(x₁ + (1 - λ)⁻¹ y)`). -/
def GeometricNonterminationArgument.boundedRayPolyhedron {n mStem mLoop k : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    (z : Fin k → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ N.rayPolyhedron z ∧
    dotProduct N.y (x - N.x₁) ≤ dotProduct N.y ((1 - N.lam)⁻¹ • N.y)}

/-- `N.boundedRayPolyhedron z` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem GeometricNonterminationArgument.isConvexPolyhedron_boundedRayPolyhedron
    {n mStem mLoop k : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) (z : Fin k → Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (N.boundedRayPolyhedron z) := by
  let g : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    dotAffineFunctional N.y N.x₁ (dotProduct N.y ((1 - N.lam)⁻¹ • N.y))
  have hEq : N.boundedRayPolyhedron z = N.rayPolyhedron z ∩ {x | g x ≤ 0} := by
    ext x
    simp only [boundedRayPolyhedron, Set.mem_inter_iff, Set.mem_ofPred_eq, g]
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, sub_nonpos.mpr hle⟩
    · rintro ⟨hx, hle⟩
      exact ⟨hx, sub_nonpos.mp hle⟩
  rw [hEq]
  exact (N.isConvexPolyhedron_rayPolyhedron z).inter (TauCeti.isConvexPolyhedron_setOf_le g)

/-- **Subsection 5.1 (Repaired bounded polyhedral recurrence set for `λ < 1`, `main.tex:454–455`)**:
When `N.lam < 1` and `z` spans `orthSubmodule N.y`, `N.boundedRayPolyhedron z` is a recurrence set
for `P`. -/
theorem GeometricNonterminationArgument.isRecurrenceSet_boundedRayPolyhedron
    {n mStem mLoop k : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) (hlam : N.lam < 1)
    {z : Fin k → Fin n → ℝ} (hz : Submodule.span ℝ (Set.range z) = orthSubmodule N.y) :
    P.IsRecurrenceSet (N.boundedRayPolyhedron z) := by
  have h1m : 0 < 1 - N.lam := sub_pos.mpr hlam
  have hyy_nonneg : 0 ≤ dotProduct N.y N.y :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (N.y j)
  rw [LinearLassoProgram.isRecurrenceSet_iff]
  refine ⟨⟨N.x₀, N.x₁, N.init, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [N.rayPolyhedron_eq_ray hz]
      exact ⟨0, le_rfl, by simp only [zero_smul, add_zero]⟩
    · rw [sub_self, dotProduct_zero, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (le_of_lt (inv_pos.mpr h1m)) hyy_nonneg
  · rintro x ⟨hx_ray, hx_ub⟩
    rw [N.rayPolyhedron_eq_ray hz] at hx_ray
    obtain ⟨c, hc, rfl⟩ := hx_ray
    have hc' : 0 ≤ 1 + c * N.lam := by
      have : 0 ≤ c * N.lam := mul_nonneg hc (le_of_lt N.lam_pos)
      linarith
    refine ⟨N.x₁ + (1 + c * N.lam) • N.y, ⟨?_, ?_⟩, N.ray_step hc⟩
    · rw [N.rayPolyhedron_eq_ray hz]
      exact ⟨1 + c * N.lam, hc', rfl⟩
    · simp only [add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at hx_ub ⊢
      have hmul : N.lam * (c * dotProduct N.y N.y) ≤
          N.lam * ((1 - N.lam)⁻¹ * dotProduct N.y N.y) :=
        mul_le_mul_of_nonneg_left hx_ub (le_of_lt N.lam_pos)
      have hident : 1 + N.lam * (1 - N.lam)⁻¹ = (1 - N.lam)⁻¹ := by
        have hne : 1 - N.lam ≠ 0 := ne_of_gt h1m
        field_simp [hne]
        ring
      calc
        (1 + c * N.lam) * dotProduct N.y N.y
          = dotProduct N.y N.y + N.lam * (c * dotProduct N.y N.y) := by ring
        _ ≤ dotProduct N.y N.y + N.lam * ((1 - N.lam)⁻¹ * dotProduct N.y N.y) :=
            add_le_add_right hmul _
        _ = (1 + N.lam * (1 - N.lam)⁻¹) * dotProduct N.y N.y := by ring
        _ = (1 - N.lam)⁻¹ * dotProduct N.y N.y := by rw [hident]

/-- The literal parenthetical bounded constraint printed in `main.tex:455`:
`yᵀ(x - x₁) ≤ yᵀ(x₁ + (1 - λ)⁻¹ y)` (which includes an extra `yᵀ x₁` term on the right-hand
side). -/
def GeometricNonterminationArgument.literalBoundedRayPolyhedron {n mStem mLoop k : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P)
    (z : Fin k → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ N.rayPolyhedron z ∧
    dotProduct N.y (x - N.x₁) ≤ dotProduct N.y (N.x₁ + (1 - N.lam)⁻¹ • N.y)}

/-- Discrepancy witness for `main.tex:454–455`: under the literal parenthetical inequality
`yᵀ(x - x₁) ≤ yᵀ(x₁ + (1 - λ)⁻¹ y)` with `λ < 1`, the resulting set can be empty (and therefore
not a recurrence set). -/
theorem literalBoundedRayPolyhedron_not_always_recurrenceSet :
    ∃ (P : LinearLassoProgram 1 0 2) (N : GeometricNonterminationArgument P),
      N.lam < 1 ∧
      ∀ (k : ℕ) (z : Fin k → Fin 1 → ℝ),
        N.literalBoundedRayPolyhedron z = ∅ ∧
        ¬ P.IsRecurrenceSet (N.literalBoundedRayPolyhedron z) := by
  let loop : LinearTransition 1 2 :=
    LinearTransition.ofBlocks
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => -(1 / 2) | ⟨1, _⟩ => 1 / 2)
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1)
      (fun i ↦ match i with | ⟨0, _⟩ => -4 | ⟨1, _⟩ => 4)
  let P : LinearLassoProgram 1 0 2 := LinearLassoProgram.ofLoop loop
  let N : GeometricNonterminationArgument P :=
    { x₀ := ![-10]
      x₁ := ![-10]
      y := ![1]
      lam := 1 / 2
      lam_pos := by norm_num
      init := LinearTransition.holds_trueRel _ _
      point := by
        change loop.holds ![-10] (![-10] + ![1])
        rw [LinearTransition.holds_ofBlocks_iff]
        intro i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
      ray := by
        intro i
        change (loop.mat *ᵥ Sum.elim (![1] : Fin 1 → ℝ) ((1 / 2 : ℝ) • ![1])) i ≤ 0
        rw [LinearTransition.ofBlocks_mat, Matrix.fromCols_mulVec_sumElim]
        fin_cases i <;> simp [Matrix.mulVec, dotProduct] }
  refine ⟨P, N, by norm_num, fun k z ↦ ?_⟩
  have hempty : N.literalBoundedRayPolyhedron z = ∅ := by
    ext x
    simp only [GeometricNonterminationArgument.literalBoundedRayPolyhedron,
      GeometricNonterminationArgument.rayPolyhedron, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hge, _⟩, hle⟩
    have hrhs : dotProduct N.y (N.x₁ + (1 - N.lam)⁻¹ • N.y) = -8 := by
      simp only [N, dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      norm_num
    linarith
  refine ⟨hempty, ?_⟩
  rw [hempty, LinearLassoProgram.isRecurrenceSet_iff]
  rintro ⟨⟨_, _, _, hmem⟩, _⟩
  exact hmem

end Papers.arxiv_1405_4413
