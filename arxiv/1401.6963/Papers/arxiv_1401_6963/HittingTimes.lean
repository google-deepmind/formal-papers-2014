module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fern Y. Hunt, "Optimal Spread in Network
   Consensus Models", arXiv:1401.6963, https://arxiv.org/abs/1401.6963. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1401_6963.Defs

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hitting Times, Linear Equations, Monotonicity, and Supermodularity

This module proves the probabilistic and analytical foundations of `arXiv:1401.6963`:

* **Path-space bridge** (Section 1 & eq. `E:hitS`): identifies `setSurvival P S l i` with
  `pathLaw P i {ω | l < setHittingTimeRV S ω}` and `setHittingTime P S i` with the Lebesgue
  integral `∫⁻ ω, (setHittingTimeRV S ω : ℝ≥0∞) ∂(pathLaw P i)`.
* **Finiteness and linear system** (eq. `E:lineq`): for an irreducible chain `P` and nonempty
  target `A`, `setHittingTime P A i` is finite, `hittingVec P A` is the unique solution of
  `H = 1 + subTransitionMatrix P A *ᵥ H`, and `F(A) ≥ N - |A|`.
* **Lemma 1** (`\label{L:mono}`, eqs. `E:seteq`–`E:hitsumineq`): proves the event decomposition
  `E_{ij}^l(S) = E_{ij}^l(S ∪ {u}) ⊔ F_{ij}^l(S, u)`, indicator inequalities, hitting-time
  monotonicity `h(i, S ∪ {u}) ≤ h(i, S)`, and `F(S ∪ {u}) ≤ F(S)`.
* **Supermodularity of `F`** (Borkar–Nair–Sanketh 2010, Section 1 & Section 3): proves
  `F(A) + F(B) ≤ F(A ∪ B) + F(A ∩ B)` unconditionally in `ℝ≥0∞` for all `A, B : Finset V`,
  and in `ℝ` whenever `(A ∩ B).Nonempty`, directly from the pathwise indicator inequality.

All proofs rely solely on standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_1401_6963

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Finite-Path Weights and Path-Space Law Bridge -/

section PathBridge

private noncomputable def pathWeight {α : Type*} (P : MarkovChain α) (l : ℕ)
    (w : Fin (l + 1) → α) : ℝ≥0∞ :=
  ∏ k : Fin l, P (w k.castSucc) (w k.succ)

private def finOneFunEquiv (α : Type*) : α ≃ (Fin 1 → α) where
  toFun v _ := v
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := funext fun k ↦ by rw [Fin.eq_zero k]

private def finSuccFunEquiv (α : Type*) (l : ℕ) :
    α × (Fin (l + 1) → α) ≃ (Fin (l + 2) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun k ↦ w k.succ)
  left_inv p := by ext <;> simp
  right_inv w := by
    funext k
    refine Fin.cases ?_ ?_ k <;> simp

omit [Fintype V] [DecidableEq V] in
private lemma pathWeight_cons (P : MarkovChain V) (l : ℕ) (x : V) (w' : Fin (l + 1) → V) :
    pathWeight P (l + 1) (Fin.cons x w') = P x (w' 0) * pathWeight P l w' := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  congr 1

private lemma setSurvival_eq_sum_pathWeight (P : MarkovChain V) (S : Finset V) :
    ∀ (l : ℕ) (i : V), setSurvival P S l i =
      ∑ w : Fin (l + 1) → V,
        if w 0 = i ∧ ∀ r : Fin (l + 1), w r ∉ S then pathWeight P l w else 0
  | 0, i => by
    rw [← Equiv.sum_comp (finOneFunEquiv V)]
    have h0 : ∀ v : V,
        (if finOneFunEquiv V v 0 = i ∧ ∀ r : Fin 1, finOneFunEquiv V v r ∉ S then
          pathWeight P 0 (finOneFunEquiv V v) else 0) =
        if v = i then (if i ∈ S then 0 else 1) else 0 := fun v ↦ by
      by_cases hvi : v = i
      · subst hvi
        by_cases hvS : v ∈ S <;> simp [finOneFunEquiv, pathWeight, hvS]
      · simp [finOneFunEquiv, hvi]
    simp_rw [h0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, setSurvival_zero_of_notMem]
  | l + 1, i => by
    rw [← Equiv.sum_comp (finSuccFunEquiv V l), Fintype.sum_prod_type]
    by_cases hiS : i ∈ S
    · rw [setSurvival_of_mem P hiS]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun w' _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨hx, hall⟩
      simp only [finSuccFunEquiv, Equiv.coe_fn_mk, Fin.cons_zero] at hx
      have h0 := hall 0
      simp only [finSuccFunEquiv, Equiv.coe_fn_mk, Fin.cons_zero] at h0
      exact h0 (hx.symm ▸ hiS)
    · rw [setSurvival_succ_of_notMem P hiS]
      have hx_only : ∀ x : V,
          (∑ w' : Fin (l + 1) → V,
            if finSuccFunEquiv V l (x, w') 0 = i ∧
              ∀ r : Fin (l + 2), finSuccFunEquiv V l (x, w') r ∉ S
            then pathWeight P (l + 1) (finSuccFunEquiv V l (x, w')) else 0) =
          if x = i then
            ∑ w' : Fin (l + 1) → V,
              if ∀ r : Fin (l + 1), w' r ∉ S then P i (w' 0) * pathWeight P l w' else 0
          else 0 := fun x ↦ by
        by_cases hxi : x = i
        · subst hxi
          rw [ite_eq_left rfl]
          refine Finset.sum_congr rfl fun w' _ ↦ ?_
          have hiff : (finSuccFunEquiv V l (x, w') 0 = x ∧
              ∀ r : Fin (l + 2), finSuccFunEquiv V l (x, w') r ∉ S) ↔
              ∀ r : Fin (l + 1), w' r ∉ S := by
            constructor
            · intro h r
              simpa [finSuccFunEquiv] using h.2 r.succ
            · intro h
              refine ⟨by simp [finSuccFunEquiv], fun r ↦ ?_⟩
              refine Fin.cases ?_ ?_ r
              · simpa [finSuccFunEquiv] using hiS
              · intro k; simpa [finSuccFunEquiv] using h k
          by_cases h : ∀ r : Fin (l + 1), w' r ∉ S
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
            exact pathWeight_cons P l x w'
          · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h]
        · rw [ite_eq_right hxi]
          refine Finset.sum_eq_zero fun w' _ ↦ ?_
          rw [ite_eq_right]
          rintro ⟨hx, _⟩
          exact hxi (by simpa [finSuccFunEquiv] using hx)
      simp_rw [hx_only]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hfib : ∀ w' : Fin (l + 1) → V,
          (if ∀ r : Fin (l + 1), w' r ∉ S then P i (w' 0) * pathWeight P l w' else 0) =
          ∑ y : V, if w' 0 = y ∧ ∀ r : Fin (l + 1), w' r ∉ S then
            P i y * pathWeight P l w' else 0 := fun w' ↦ by
        rw [Finset.sum_eq_single (w' 0)]
        · simp
        · intro y _ hy
          simp [hy.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [setSurvival_eq_sum_pathWeight P S l y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      split_ifs <;> simp

/-- Cylinder probability formula: the `pathLaw P i`-measure of any event determined by the first
`l + 1` coordinates equals the finite sum of transition weights over matching paths starting at
`i`. -/
theorem pathLaw_cylinder_eq_sum [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : MarkovChain V) (i : V) (l : ℕ) (Q : (Fin (l + 1) → V) → Prop) [DecidablePred Q] :
    pathLaw P i {ω : ℕ → V | Q (fun k : Fin (l + 1) ↦ ω k.1)} =
      ∑ w : Fin (l + 1) → V,
        if w 0 = i ∧ Q w then ∏ k : Fin l, P (w k.castSucc) (w k.succ) else 0 := by
  let f : (ℕ → V) → (Fin (l + 1) → V) := fun ω k ↦ ω k.1
  have hf : Measurable f := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  let SQ : Finset (Fin (l + 1) → V) := Finset.univ.filter Q
  have hpre : {ω : ℕ → V | Q (fun k : Fin (l + 1) ↦ ω k.1)} = f ⁻¹' (SQ : Set _) := by
    ext ω
    simp [f, SQ]
  have hSQ_meas : MeasurableSet (SQ : Set (Fin (l + 1) → V)) :=
    SQ.finite_toSet.measurableSet
  rw [hpre, ← Measure.map_apply hf hSQ_meas]
  have hU : (SQ : Set (Fin (l + 1) → V)) = ⋃ w ∈ SQ, ({w} : Set (Fin (l + 1) → V)) := by
    ext w
    simp
  rw [hU, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun w _ ↦ measurableSet_singleton w)]
  have hterm : ∀ w : Fin (l + 1) → V,
      ((pathLaw P i).map f) {w} =
        if w 0 = i then ∏ k : Fin l, P (w k.castSucc) (w k.succ) else 0 := fun w ↦ by
    rw [pathLaw_map_prefix_apply_singleton,
      Measure.dirac_apply' i (measurableSet_singleton (w 0))]
    by_cases hw : w 0 = i
    · simp [hw]
    · simp [hw, Ne.symm hw]
  simp_rw [hterm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hQ : Q w <;> by_cases hw : w 0 = i <;> simp [hQ, hw]

/-- Under `pathLaw P i`, the survival probability `\mathbb{P}_i(T_S > l)` equals
`setSurvival P S l i`. -/
theorem pathLaw_lt_setHittingTimeRV_eq_setSurvival [MeasurableSpace V]
    [MeasurableSingletonClass V] (P : MarkovChain V) (S : Finset V) (l : ℕ) (i : V) :
    pathLaw P i {ω : ℕ → V | (l : ℕ∞) < setHittingTimeRV S ω} =
      setSurvival P S l i := by
  have hev : {ω : ℕ → V | (l : ℕ∞) < setHittingTimeRV S ω} =
      {ω : ℕ → V | ∀ k : Fin (l + 1), ω k.1 ∉ S} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_setHittingTimeRV_iff]
    constructor
    · intro h k
      exact h k.1 (Nat.lt_succ_iff.mp k.2)
    · intro h r hr
      exact h ⟨r, Nat.lt_succ_of_le hr⟩
  rw [hev, pathLaw_cylinder_eq_sum (Q := fun w : Fin (l + 1) → V ↦ ∀ k, w k ∉ S),
    setSurvival_eq_sum_pathWeight]
  rfl

private lemma toENNReal_eq_tsum_indicator (x : ℕ∞) :
    ENat.toENNReal x = ∑' l : ℕ, if (l : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
  cases x with
  | top =>
    have hlt : ∀ l : ℕ, (l : ℕ∞) < ⊤ := ENat.natCast_lt_top
    simp_rw [ite_eq_left (hlt _)]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n)]
    · have h1 : ∀ l ∈ Finset.range n,
          (if (l : ℕ∞) < (n : ℕ∞) then (1 : ℝ≥0∞) else 0) = 1 := fun l hl ↦
        ite_eq_left (Nat.cast_lt.mpr (Finset.mem_range.mp hl))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rfl
    · intro l hl
      exact ite_eq_right fun h ↦ (Finset.mem_range.not.mp hl) (Nat.cast_lt.mp h)

/-- The Lebesgue integral of the first hitting time `T_S` under `pathLaw P i` equals
`setHittingTime P S i`. -/
theorem lintegral_setHittingTimeRV_eq_setHittingTime [MeasurableSpace V]
    [MeasurableSingletonClass V] (P : MarkovChain V) (S : Finset V) (i : V) :
    ∫⁻ ω, ENat.toENNReal (setHittingTimeRV S ω) ∂(pathLaw P i) =
      setHittingTime P S i := by
  have hmeas : ∀ l : ℕ,
      MeasurableSet {ω : ℕ → V | (l : ℕ∞) < setHittingTimeRV S ω} := fun l ↦ by
    have heq : {ω : ℕ → V | (l : ℕ∞) < setHittingTimeRV S ω} =
        (fun (ω : ℕ → V) (k : Fin (l + 1)) ↦ ω k.1) ⁻¹'
          {w : Fin (l + 1) → V | ∀ k : Fin (l + 1), w k ∉ S} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_setHittingTimeRV_iff]
      exact ⟨fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.2),
        fun h r hr ↦ h ⟨r, Nat.lt_succ_of_le hr⟩⟩
    rw [heq]
    exact (Set.toFinite _).measurableSet.preimage
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1)
  have hpw : ∀ ω : ℕ → V, ENat.toENNReal (setHittingTimeRV S ω) =
      ∑' l : ℕ, ({ω' : ℕ → V | (l : ℕ∞) < setHittingTimeRV S ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) := fun ω ↦ by
    rw [toENNReal_eq_tsum_indicator]
    refine tsum_congr fun l ↦ ?_
    by_cases h : (l : ℕ∞) < setHittingTimeRV S ω <;> simp [Set.indicator, h]
  simp_rw [hpw]
  rw [lintegral_tsum (fun l ↦ (measurable_const.indicator (hmeas l)).aemeasurable),
    setHittingTime_eq_tsum]
  refine tsum_congr fun l ↦ ?_
  rw [lintegral_indicator (hmeas l), setLIntegral_const, one_mul,
    pathLaw_lt_setHittingTimeRV_eq_setSurvival]

end PathBridge

/-! ### 2. Lemma 1 (`\label{L:mono}`): Event Decomposition and Monotonicity of `F` -/

section LemmaOneEvents

omit [Fintype V] in
/-- Eq. (`E:seteq`, Section 3): every path in `E_{ij}^l(S)` either avoids `u` as well (so lies in
`E_{ij}^l(S ∪ {u})`) or visits `u` at some time in `[0, l]` (so lies in `F_{ij}^l(S, u)`). -/
theorem avoidEvent_eq_union (S : Finset V) (u : V) (l : ℕ) (i j : V) :
    avoidEvent S l i j = avoidEvent (insert u S) l i j ∪ avoidHitEvent S u l i j := by
  ext ω
  simp only [Set.mem_union, mem_avoidHitEvent, mem_avoidEvent, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h0, hl, hj, hall⟩
    by_cases hhit : ∃ m ≤ l, ω m = u
    · right
      exact ⟨⟨h0, hl, hj, hall⟩, hhit⟩
    · left
      push Not at hhit
      exact ⟨h0, hl, ⟨hl ▸ hhit l le_rfl, hj⟩, fun r hr ↦ ⟨hhit r hr, hall r hr⟩⟩
  · rintro (⟨h0, hl, ⟨_, hj⟩, hall⟩ | ⟨⟨h0, hl, hj, hall⟩, _⟩)
    · exact ⟨h0, hl, hj, fun r hr ↦ (hall r hr).2⟩
    · exact ⟨h0, hl, hj, hall⟩

omit [Fintype V] in
/-- The two pieces `E_{ij}^l(S ∪ {u})` and `F_{ij}^l(S, u)` in eq. (`E:seteq`) are disjoint. -/
theorem disjoint_avoidEvent_avoidHitEvent (S : Finset V) (u : V) (l : ℕ) (i j : V) :
    Disjoint (avoidEvent (insert u S) l i j) (avoidHitEvent S u l i j) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp only [mem_avoidEvent, Finset.mem_insert, not_or] at h1
  obtain ⟨_, m, hm, hmu⟩ := mem_avoidHitEvent.mp h2
  exact (h1.2.2.2 m hm).1 hmu

omit [Fintype V] in
/-- Eq. (`E:indeq`, Section 3): indicator equality
`\chi(E_{ij}^l(S)) = \chi(E_{ij}^l(S ∪ {u})) + \chi(F_{ij}^l(S, u))`. -/
theorem indicator_avoidEvent_eq_add (S : Finset V) (u : V) (l : ℕ) (i j : V) (ω : ℕ → V) :
    (avoidEvent S l i j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
      (avoidEvent (insert u S) l i j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
        (avoidHitEvent S u l i j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  rw [avoidEvent_eq_union S u l i j,
    Set.indicator_union_of_disjoint (disjoint_avoidEvent_avoidHitEvent S u l i j)]

omit [Fintype V] in
/-- Eq. (`E:notindeq`, Section 3): indicator monotonicity
`\chi(E_{ij}^l(S ∪ {u})) ≤ \chi(E_{ij}^l(S))`. -/
theorem indicator_avoidEvent_le (S : Finset V) (u : V) (l : ℕ) (i j : V) (ω : ℕ → V) :
    (avoidEvent (insert u S) l i j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      (avoidEvent S l i j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  rw [indicator_avoidEvent_eq_add S u l i j ω]
  exact le_self_add

end LemmaOneEvents

section LemmaOne

/-- Eq. (`E:hitS`, Section 3): `\mathbb{P}_i(T_S > l) = \sum_{j \in V \setminus S}
\mathbb{P}_i(E_{ij}^l(S))`. -/
theorem pathLaw_lt_setHittingTimeRV_eq_sum_avoidEvent [MeasurableSpace V]
    [MeasurableSingletonClass V] (P : MarkovChain V) (S : Finset V) (l : ℕ) (i : V) :
    pathLaw P i {ω : ℕ → V | (l : ℕ∞) < setHittingTimeRV S ω} =
      ∑ j ∈ univ \ S, pathLaw P i (avoidEvent S l i j) := by
  rw [pathLaw_lt_setHittingTimeRV_eq_setSurvival, setSurvival_eq_sum_pathWeight]
  have hterm : ∀ j : V, pathLaw P i (avoidEvent S l i j) =
      ∑ w : Fin (l + 1) → V,
        if w 0 = i ∧ w (Fin.last l) = j ∧ j ∉ S ∧ ∀ r : Fin (l + 1), w r ∉ S
        then pathWeight P l w else 0 := fun j ↦ by
    have hev : avoidEvent S l i j =
        {ω : ℕ → V | ω 0 = i ∧ ω l = j ∧ j ∉ S ∧ ∀ r : Fin (l + 1), ω r.1 ∉ S} := by
      ext ω
      simp only [mem_avoidEvent, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h0, hl, hj, hall⟩ ↦ ⟨h0, hl, hj, fun r ↦ hall r.1 (Nat.lt_succ_iff.mp r.2)⟩,
        fun ⟨h0, hl, hj, hall⟩ ↦ ⟨h0, hl, hj, fun r hr ↦ hall ⟨r, Nat.lt_succ_of_le hr⟩⟩⟩
    rw [hev]
    have hc := pathLaw_cylinder_eq_sum P i l
      (fun w : Fin (l + 1) → V ↦ w 0 = i ∧ w (Fin.last l) = j ∧ j ∉ S ∧ ∀ r, w r ∉ S)
    simpa only [Fin.val_zero, Fin.val_last, and_self_left, pathWeight] using hc
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hcond : w 0 = i ∧ ∀ r : Fin (l + 1), w r ∉ S
  · rw [ite_eq_left hcond]
    have hlast : w (Fin.last l) ∈ univ \ S :=
      mem_sdiff.mpr ⟨mem_univ _, hcond.2 (Fin.last l)⟩
    symm
    rw [Finset.sum_eq_single (w (Fin.last l))]
    · rw [ite_eq_left ⟨hcond.1, rfl, hcond.2 (Fin.last l), hcond.2⟩]
    · intro j _ hne
      rw [ite_eq_right]
      rintro ⟨_, hj, _, _⟩
      exact hne hj.symm
    · intro hnot
      exact absurd hlast hnot
  · rw [ite_eq_right hcond]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨h0, _, _, hall⟩
    exact hcond ⟨h0, hall⟩

/-- Eq. (`E:hitsumineq`, Section 3) in `ℝ≥0∞`: `setHittingTime P (insert u S) i ≤
setHittingTime P S i`. -/
theorem setHittingTime_insert_le (P : MarkovChain V) (S : Finset V) (u i : V) :
    setHittingTime P (insert u S) i ≤ setHittingTime P S i :=
  setHittingTime_anti P (Finset.subset_insert u S) i

/-- **Lemma 1** (`\label{L:mono}`) in `ℝ≥0∞`: adding a node `u` to `S` cannot increase the spread
objective `F`, for any finite Markov chain `P` and any `S : Finset V`. -/
theorem spreadObjectiveENN_insert_le (P : MarkovChain V) (S : Finset V) (u : V) :
    spreadObjectiveENN P (insert u S) ≤ spreadObjectiveENN P S := by
  rw [spreadObjectiveENN_eq_sum_univ, spreadObjectiveENN_eq_sum_univ]
  exact Finset.sum_le_sum fun i _ ↦ setHittingTime_insert_le P S u i

/-- Antitonicity of `spreadObjectiveENN` under subset inclusion. -/
theorem spreadObjectiveENN_anti (P : MarkovChain V) {S T : Finset V} (hST : S ⊆ T) :
    spreadObjectiveENN P T ≤ spreadObjectiveENN P S := by
  rw [spreadObjectiveENN_eq_sum_univ, spreadObjectiveENN_eq_sum_univ]
  exact Finset.sum_le_sum fun i _ ↦ setHittingTime_anti P hST i

end LemmaOne

/-! ### 3. Finiteness and the Linear System `H = 1 + P_A H` (eq. `E:lineq`) -/

section FinitenessAndLinearEq

/-- For an irreducible finite Markov chain and a nonempty target set `A`, every expected hitting
time `setHittingTime P A x` is finite. -/
theorem setHittingTime_ne_top {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) (x : V) :
    setHittingTime P A x ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hA
  have hle : setHittingTime P A x ≤ hittingTime P v x :=
    (setHittingTime_anti P (Finset.singleton_subset_iff.mpr hv) x).trans
      (setHittingTime_singleton_le_hittingTime P v x)
  have hfin : hittingTime P v x ≠ ⊤ :=
    hittingTime_ne_top (S := Set.univ) (by simp) (fun y _ ↦ hP y v) (Set.mem_univ x)
  exact ne_top_of_le_ne_top hfin hle

/-- For an irreducible chain and nonempty `A`, `spreadObjectiveENN P A` is finite. -/
theorem spreadObjectiveENN_ne_top {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) :
    spreadObjectiveENN P A ≠ ⊤ := by
  rw [spreadObjectiveENN_eq_sum_sdiff]
  exact (ENNReal.sum_lt_top.mpr fun i _ ↦ (setHittingTime_ne_top hP hA i).lt_top).ne

/-- Exact `toReal` bridge between `spreadObjectiveENN` and `spreadObjective` on nonempty sets. -/
theorem toReal_spreadObjectiveENN {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) :
    (spreadObjectiveENN P A).toReal = spreadObjective P A := by
  rw [spreadObjectiveENN_eq_sum_sdiff, spreadObjective_eq_sum_sdiff, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ (meanHittingTime_eq_toReal P A i).symm
  · intro i _
    exact setHittingTime_ne_top hP hA i

/-- Exact `ofReal` bridge between `spreadObjective` and `spreadObjectiveENN` on nonempty sets. -/
theorem ofReal_spreadObjective {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) :
    ENNReal.ofReal (spreadObjective P A) = spreadObjectiveENN P A := by
  rw [← toReal_spreadObjectiveENN hP hA, ENNReal.ofReal_toReal (spreadObjectiveENN_ne_top hP hA)]

/-- Eq. (`E:hitsumineq`, Section 3) in `ℝ`: for an irreducible chain and nonempty `S`,
`h(i, S ∪ {u}) ≤ h(i, S)`. -/
theorem meanHittingTime_insert_le {P : MarkovChain V} (hP : IsIrreducible P) {S : Finset V}
    (hS : S.Nonempty) (u i : V) :
    meanHittingTime P (insert u S) i ≤ meanHittingTime P S i := by
  rw [meanHittingTime_eq_toReal, meanHittingTime_eq_toReal]
  exact ENNReal.toReal_mono (setHittingTime_ne_top hP hS i) (setHittingTime_insert_le P S u i)

/-- **Lemma 1** (`\label{L:mono}`) in `ℝ`: for an irreducible chain `P`, nonempty `S ⊆ V`, and
`u ∈ V \ S` (in fact any `u : V`), `F(S ∪ {u}) ≤ F(S)`. -/
theorem spreadObjective_insert_le {P : MarkovChain V} (hP : IsIrreducible P) {S : Finset V}
    (hS : S.Nonempty) (u : V) :
    spreadObjective P (insert u S) ≤ spreadObjective P S := by
  rw [← toReal_spreadObjectiveENN hP (hS.mono (Finset.subset_insert u S)),
    ← toReal_spreadObjectiveENN hP hS]
  exact ENNReal.toReal_mono (spreadObjectiveENN_ne_top hP hS) (spreadObjectiveENN_insert_le P S u)

/-- Antitonicity of `spreadObjective` on nonempty subsets. -/
theorem spreadObjective_anti_of_subset {P : MarkovChain V} (hP : IsIrreducible P)
    {S T : Finset V} (hS : S.Nonempty) (hST : S ⊆ T) :
    spreadObjective P T ≤ spreadObjective P S := by
  rw [← toReal_spreadObjectiveENN hP (hS.mono hST), ← toReal_spreadObjectiveENN hP hS]
  exact ENNReal.toReal_mono (spreadObjectiveENN_ne_top hP hS) (spreadObjectiveENN_anti P hST)

/-- **Eq. (`E:lineq`, Section 1)**: for an irreducible Markov chain `P` and nonempty `A ⊆ V`,
the mean hitting-time vector `\mathsf{H} = (h(i, A))_{i \notin A}` satisfies
`\mathsf{H} = \mathbf{1} + \mathbb{P}_A \mathsf{H}`. -/
theorem hittingVec_eq_one_add_mulVec {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) :
    hittingVec P A = (fun _ ↦ (1 : ℝ)) + subTransitionMatrix P A *ᵥ hittingVec P A := by
  ext i
  simp only [hittingVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    subTransitionMatrix_apply, meanHittingTime_eq_toReal]
  have heq := setHittingTime_eq_of_notMem P i.2
  have hsum_ne_top : (∑ y : V, P i.1 y * setHittingTime P A y) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun y _ ↦
      ENNReal.mul_lt_top (step_ne_top P i.1 y).lt_top (setHittingTime_ne_top hP hA y).lt_top).ne
  rw [heq, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun y _ ↦
      ENNReal.mul_ne_top (step_ne_top P i.1 y) (setHittingTime_ne_top hP hA y))]
  congr 1
  simp_rw [ENNReal.toReal_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : V ↦ y ∉ A)]
  have hzero : ∑ y ∈ Finset.univ.filter (fun y : V ↦ ¬ y ∉ A),
      (P i.1 y).toReal * (setHittingTime P A y).toReal = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hyA : y ∈ A := not_not.mp (Finset.mem_filter.mp hy).2
      simp [hyA]
  rw [hzero, add_zero]
  exact Finset.sum_subtype (Finset.univ.filter fun y : V ↦ y ∉ A)
    (fun y ↦ by simp) (fun y ↦ (P i.1 y).toReal * (setHittingTime P A y).toReal)

/-- **Uniqueness of the solution to eq. (`E:lineq`)**: for an irreducible chain `P` and nonempty
`A ⊆ V`, `hittingVec P A` is the unique vector `H` satisfying `H = 1 + P_A *ᵥ H`. -/
theorem hittingVec_unique {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) {H : {i : V // i ∉ A} → ℝ}
    (hH : H = (fun _ ↦ (1 : ℝ)) + subTransitionMatrix P A *ᵥ H) :
    H = hittingVec P A := by
  let d : {i : V // i ∉ A} → ℝ := H - hittingVec P A
  have hd_eq : d = subTransitionMatrix P A *ᵥ d := by
    ext i
    have h1 := congrFun hH i
    have h2 := congrFun (hittingVec_eq_one_add_mulVec hP hA) i
    simp only [d, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub] at h1 h2 ⊢
    linarith
  let M : ℝ := ∑ j : {i : V // i ∉ A}, |d j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_bound : ∀ j : {i : V // i ∉ A}, |d j| ≤ M := fun j ↦
    Finset.single_le_sum (f := fun k : {i : V // i ∉ A} ↦ |d k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hiter : ∀ (l : ℕ) (i : {x : V // x ∉ A}),
      |d i| ≤ M * (setSurvival P A l i.1).toReal := by
    intro l
    induction l with
    | zero =>
      intro i
      rw [setSurvival_zero_of_notMem P i.2, ENNReal.toReal_one, mul_one]
      exact hM_bound i
    | succ l ih =>
      intro i
      have hsurv_ne_top : ∀ y : V, setSurvival P A l y ≠ ⊤ := fun y ↦
        ne_top_of_le_ne_top ENNReal.one_ne_top (setSurvival_le_one P A l y)
      calc |d i| = |(subTransitionMatrix P A *ᵥ d) i| := by rw [← hd_eq]
        _ = |∑ j : {x : V // x ∉ A}, (P i.1 j.1).toReal * d j| := by
          simp only [Matrix.mulVec, dotProduct, subTransitionMatrix_apply]
        _ ≤ ∑ j : {x : V // x ∉ A}, |(P i.1 j.1).toReal * d j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : {x : V // x ∉ A}, (P i.1 j.1).toReal * |d j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ j : {x : V // x ∉ A}, (P i.1 j.1).toReal * (M * (setSurvival P A l j.1).toReal) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) ENNReal.toReal_nonneg
        _ = M * ∑ j : {x : V // x ∉ A}, (P i.1 j.1).toReal * (setSurvival P A l j.1).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = M * (setSurvival P A (l + 1) i.1).toReal := by
          congr 1
          rw [setSurvival_succ_of_notMem P i.2, ENNReal.toReal_sum
            (fun y _ ↦ ENNReal.mul_ne_top (step_ne_top P i.1 y) (hsurv_ne_top y))]
          simp_rw [ENNReal.toReal_mul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : V ↦ y ∉ A)]
          have hzero : ∑ y ∈ Finset.univ.filter (fun y : V ↦ ¬ y ∉ A),
              (P i.1 y).toReal * (setSurvival P A l y).toReal = 0 :=
            Finset.sum_eq_zero fun y hy ↦ by
              have hyA : y ∈ A := not_not.mp (Finset.mem_filter.mp hy).2
              simp [hyA]
          rw [hzero, add_zero]
          exact (Finset.sum_subtype (Finset.univ.filter fun y : V ↦ y ∉ A)
            (fun y ↦ by simp) (fun y ↦ (P i.1 y).toReal * (setSurvival P A l y).toReal)).symm
  ext i
  have hfin : ∑' l : ℕ, setSurvival P A l i.1 ≠ ⊤ := by
    rw [← setHittingTime_eq_tsum]
    exact setHittingTime_ne_top hP hA i.1
  have hsumm : Summable (fun l : ℕ ↦ (setSurvival P A l i.1).toReal) :=
    ENNReal.summable_toReal hfin
  have htend : Tendsto (fun l : ℕ ↦ M * (setSurvival P A l i.1).toReal) atTop (𝓝 0) := by
    simpa [mul_zero] using hsumm.tendsto_atTop_zero.const_mul M
  have hle0 : |d i| ≤ 0 := ge_of_tendsto' htend (fun l ↦ hiter l i)
  have hd0 : d i = 0 := abs_nonpos_iff.mp hle0
  exact sub_eq_zero.mp hd0

/-- Every node `i ∉ A` has mean hitting time `h(i, A) ≥ 1` (Section 2.1). -/
theorem one_le_meanHittingTime {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) {i : V} (hi : i ∉ A) :
    1 ≤ meanHittingTime P A i := by
  have h1 := one_le_setHittingTime_of_notMem P hi
  simpa only [meanHittingTime_eq_toReal, ENNReal.toReal_one] using
    ENNReal.toReal_mono (setHittingTime_ne_top hP hA i) h1

/-- Universal lower bound `F(A) ≥ N - |A|` for every nonempty `A ⊆ V` (Section 2.1). -/
theorem card_compl_le_spreadObjective {P : MarkovChain V} (hP : IsIrreducible P) {A : Finset V}
    (hA : A.Nonempty) :
    ((Fintype.card V - A.card : ℕ) : ℝ) ≤ spreadObjective P A := by
  have hcard : (univ \ A).card = Fintype.card V - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  rw [← hcard, spreadObjective_eq_sum_sdiff]
  calc ((univ \ A).card : ℝ) = ∑ _i ∈ univ \ A, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ univ \ A, meanHittingTime P A i :=
      Finset.sum_le_sum fun i hi ↦ one_le_meanHittingTime hP hA (Finset.mem_sdiff.mp hi).2

end FinitenessAndLinearEq

/-! ### 4. Supermodularity of `F` (Borkar–Nair–Sanketh 2010) -/

section Supermodularity

/-- Pointwise survival supermodularity: for every finite Markov chain `P`, time `l`, starting
state `i`, and target sets `A, B ⊆ V`,
`\mathbb{P}_i(T_A > l) + \mathbb{P}_i(T_B > l) ≤ \mathbb{P}_i(T_{A ∪ B} > l) +
\mathbb{P}_i(T_{A ∩ B} > l)`. -/
theorem setSurvival_supermodular (P : MarkovChain V) (A B : Finset V) (l : ℕ) (i : V) :
    setSurvival P A l i + setSurvival P B l i ≤
      setSurvival P (A ∪ B) l i + setSurvival P (A ∩ B) l i := by
  simp only [setSurvival_eq_sum_pathWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw0 : w 0 = i
  · by_cases hA : ∀ r : Fin (l + 1), w r ∉ A
    · by_cases hB : ∀ r : Fin (l + 1), w r ∉ B
      · have hAB : ∀ r : Fin (l + 1), w r ∉ A ∪ B := fun r h ↦ by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hA r h1
          · exact hB r h2
        have hAiB : ∀ r : Fin (l + 1), w r ∉ A ∩ B := fun r h ↦
          hA r (Finset.mem_inter.mp h).1
        simp [hw0, hA, hB, hAB, hAiB]
      · have hAiB : ∀ r : Fin (l + 1), w r ∉ A ∩ B := fun r h ↦
          hA r (Finset.mem_inter.mp h).1
        simp [hw0, hA, hB, hAiB]
    · by_cases hB : ∀ r : Fin (l + 1), w r ∉ B
      · have hAiB : ∀ r : Fin (l + 1), w r ∉ A ∩ B := fun r h ↦
          hB r (Finset.mem_inter.mp h).2
        simp [hw0, hA, hB, hAiB]
      · simp [hw0, hA, hB]
  · simp [hw0]

/-- Expected hitting time `h(i, ·)` is supermodular in `ℝ≥0∞` for every finite Markov chain `P`. -/
theorem setHittingTime_supermodular (P : MarkovChain V) (A B : Finset V) (i : V) :
    setHittingTime P A i + setHittingTime P B i ≤
      setHittingTime P (A ∪ B) i + setHittingTime P (A ∩ B) i := by
  simp only [setHittingTime_eq_tsum, ← tsum_add]
  exact tsum_le_tsum fun l ↦ setSurvival_supermodular P A B l i

/-- **Supermodularity of `F`** (Borkar–Nair–Sanketh 2010, Section 1 & Section 3) in `ℝ≥0∞`:
for any finite Markov chain `P` and arbitrary subsets `A, B ⊆ V`,
`F(A) + F(B) ≤ F(A ∪ B) + F(A ∩ B)`. -/
theorem spreadObjectiveENN_supermodular (P : MarkovChain V) (A B : Finset V) :
    spreadObjectiveENN P A + spreadObjectiveENN P B ≤
      spreadObjectiveENN P (A ∪ B) + spreadObjectiveENN P (A ∩ B) := by
  simp only [spreadObjectiveENN_eq_sum_univ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ setHittingTime_supermodular P A B i

/-- **Supermodularity of `F`** in `ℝ`: for an irreducible finite Markov chain `P` and subsets
`A, B ⊆ V` with nonempty intersection `(A ∩ B).Nonempty`,
`F(A) + F(B) ≤ F(A ∪ B) + F(A ∩ B)`. -/
theorem spreadObjective_supermodular {P : MarkovChain V} (hP : IsIrreducible P)
    {A B : Finset V} (hAB : (A ∩ B).Nonempty) :
    spreadObjective P A + spreadObjective P B ≤
      spreadObjective P (A ∪ B) + spreadObjective P (A ∩ B) := by
  have hA : A.Nonempty := hAB.mono Finset.inter_subset_left
  have hB : B.Nonempty := hAB.mono Finset.inter_subset_right
  have hAuB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  rw [← toReal_spreadObjectiveENN hP hA, ← toReal_spreadObjectiveENN hP hB,
    ← toReal_spreadObjectiveENN hP hAuB, ← toReal_spreadObjectiveENN hP hAB,
    ← ENNReal.toReal_add (spreadObjectiveENN_ne_top hP hA) (spreadObjectiveENN_ne_top hP hB),
    ← ENNReal.toReal_add (spreadObjectiveENN_ne_top hP hAuB) (spreadObjectiveENN_ne_top hP hAB)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨spreadObjectiveENN_ne_top hP hAuB, spreadObjectiveENN_ne_top hP hAB⟩)
    (spreadObjectiveENN_supermodular P A B)

end Supermodularity

end Papers.arxiv_1401_6963
