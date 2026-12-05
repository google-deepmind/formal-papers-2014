module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_0946.Defs
public import Papers.arxiv_1402_0946.FiniteRankMatrix
public import Papers.arxiv_1402_0946.RankOneSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Kaplansky's Bounded-Degree Local Algebraicity Theorem (Degree `≤ 2`)

This module formalizes Kaplansky's bounded-degree locally algebraic operator lemma in degree `≤ 2`,
used in Case 2 of Lemma 2.2 of `arXiv:1402.0946v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».exists_quadratic_eq_zero_of_forall_not_linearIndependent`: Kaplansky's
  bounded-degree local algebraicity theorem in degree `≤ 2` — if `![x, A x, (A ^ 2) x]` is linearly
  dependent for every `x : X`, then `A` satisfies a nontrivial quadratic identity
  `α • A ^ 2 + β • A + γ • 1 = 0`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 2, Lemma 2.2, Case 2
  (lines 545–553): `exists_quadratic_eq_zero_of_forall_not_linearIndependent`.
-/

public section

noncomputable section

open Polynomial
open scoped ENNReal Matrix

namespace Papers.arxiv_1402_0946

/-! ### 1. Kaplansky's Locally Algebraic Degree-`≤ 2` Lemma -/

private lemma exists_notMem_biUnion_proper_submodules {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (s : Finset ι) (K : ι → Submodule ℂ V) (hK : ∀ i ∈ s, K i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ K i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)
    by_cases hua : u ∉ K a
    · refine ⟨u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hua
      · exact hu i his
    · push Not at hua
      have hex_v : ∃ v : V, v ∉ K a := by
        by_contra! hall
        exact hK a (Finset.mem_insert_self a s) (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨v, hv⟩ := hex_v
      have hsub : ∀ i ∈ s, ({t : ℂ | v + t • u ∈ K i} : Set ℂ).Subsingleton := by
        intro i hi t₁ ht₁ t₂ ht₂; by_contra hne
        have hdiff : (t₁ - t₂) • u ∈ K i := by
          have hmem := (K i).sub_mem ht₁ ht₂
          have heq : (v + t₁ • u) - (v + t₂ • u) = (t₁ - t₂) • u := by rw [sub_smul]; abel
          rwa [heq] at hmem
        have := (K i).smul_mem (t₁ - t₂)⁻¹ hdiff
        rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at this
        exact hu i hi this
      have hfin : (⋃ i ∈ s, ({t : ℂ | v + t • u ∈ K i} : Set ℂ)).Finite :=
        s.finite_toSet.biUnion fun i hi ↦ (hsub i hi).finite
      obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset hfin.toFinset
      rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂] at ht₀; push Not at ht₀
      refine ⟨v + t₀ • u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        exact hv (by simpa using (K i).sub_mem hmem ((K i).smul_mem t₀ hua))
      · exact ht₀ i his

private lemma sq_mem_span_pair_of_not_linearIndependent {X : Type*} [AddCommGroup X] [Module ℂ X]
    {T : X →ₗ[ℂ] X} {x : X} (h : ¬ LinearIndependent ℂ ![x, T x, T (T x)]) :
    T (T x) ∈ Submodule.span ℂ ({x, T x} : Set X) := by
  by_cases hli2 : LinearIndependent ℂ ![x, T x]
  · rw [Fintype.linearIndependent_iff] at h; push Not at h
    obtain ⟨c, hc0, i, hci⟩ := h
    have hc_sum : c 0 • x + c 1 • T x + c 2 • T (T x) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc0
    have hc2_ne : c 2 ≠ 0 := fun hc2 ↦ by
      rw [hc2, zero_smul, add_zero] at hc_sum
      have hall := Fintype.linearIndependent_iff.mp hli2 ![c 0, c 1]
        (by simpa [Fin.sum_univ_two] using hc_sum)
      have hc0' : c 0 = 0 := hall 0
      have hc1' : c 1 = 0 := hall 1
      fin_cases i <;> simp_all
    have heq : T (T x) = (-(c 2)⁻¹ * c 0) • x + (-(c 2)⁻¹ * c 1) • T x := by
      have hsmul := congrArg ((c 2)⁻¹ • ·) hc_sum
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hc2_ne, one_smul] at hsmul
      have h1 : ((c 2)⁻¹ * c 0) • x + ((c 2)⁻¹ * c 1) • T x + T (T x) = 0 := by
        simpa [add_assoc] using hsmul
      calc
        T (T x) = (((c 2)⁻¹ * c 0) • x + ((c 2)⁻¹ * c 1) • T x + T (T x)) -
            (((c 2)⁻¹ * c 0) • x + ((c 2)⁻¹ * c 1) • T x) := by abel
        _ = (-(c 2)⁻¹ * c 0) • x + (-(c 2)⁻¹ * c 1) • T x := by
          rw [h1, zero_sub, neg_add, ← neg_smul, ← neg_smul, neg_mul, neg_mul]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Fintype.linearIndependent_iff] at hli2; push Not at hli2
    obtain ⟨d, hd0, j, hdj⟩ := hli2
    have hd_sum : d 0 • x + d 1 • T x = 0 := by simpa [Fin.sum_univ_two] using hd0
    by_cases hd1 : d 1 = 0
    · have hd0_ne : d 0 ≠ 0 := by fin_cases j <;> simp_all
      have hd0x : d 0 • x = 0 := by simpa [hd1] using hd_sum
      simp [(smul_eq_zero.mp hd0x).resolve_left hd0_ne]
    · have hTx : T x = (-(d 1)⁻¹ * d 0) • x := by
        have hsmul := congrArg ((d 1)⁻¹ • ·) hd_sum
        simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hd1, one_smul] at hsmul
        calc
          T x = (((d 1)⁻¹ * d 0) • x + T x) - ((d 1)⁻¹ * d 0) • x := by abel
          _ = (-(d 1)⁻¹ * d 0) • x := by rw [hsmul, zero_sub, ← neg_smul, neg_mul]
      rw [congrArg T hTx, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma exists_scalar_of_forall_not_linearIndependent_pair {X : Type*} [AddCommGroup X]
    [Module ℂ X] {T : X →ₗ[ℂ] X} (h : ∀ x : X, ¬ LinearIndependent ℂ ![x, T x]) :
    ∃ c : ℂ, ∀ x : X, T x = c • x := by
  have hpointwise : ∀ x : X, ∃ c : ℂ, T x = c • x := fun x ↦ by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · by_contra! hnot; exact h x ((LinearIndependent.pair_iff' hx).mpr fun c hc ↦ hnot c hc.symm)
  by_cases hall0 : ∀ x : X, x = 0
  · exact ⟨0, fun x ↦ by simp [hall0 x]⟩
  · push Not at hall0; obtain ⟨x₀, hx₀⟩ := hall0; obtain ⟨c₀, hc₀⟩ := hpointwise x₀
    refine ⟨c₀, fun y ↦ ?_⟩
    by_cases hli : LinearIndependent ℂ ![x₀, y]
    · obtain ⟨cy, hcy⟩ := hpointwise y; obtain ⟨cs, hcs⟩ := hpointwise (x₀ + y)
      rw [map_add, hc₀, hcy, smul_add] at hcs
      have hrel : (c₀ - cs) • x₀ + (cy - cs) • y = 0 := by
        calc
          (c₀ - cs) • x₀ + (cy - cs) • y = (c₀ • x₀ + cy • y) - (cs • x₀ + cs • y) := by
            simp [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr hcs
      have h0 := (LinearIndependent.pair_iff.mp hli) (c₀ - cs) (cy - cs) hrel
      rw [hcy, show cy = c₀ by linear_combination h0.2 - h0.1]
    · have hdep : ∃ t : ℂ, t • x₀ = y := by
        by_contra! hno; exact hli ((LinearIndependent.pair_iff' hx₀).mpr hno)
      obtain ⟨t, rfl⟩ := hdep; rw [map_smul, hc₀, smul_comm]

private lemma aeval_sub_eq_coe {X : Type*} [AddCommGroup X] [Module ℂ X] (T : Module.End ℂ X)
    (W : Submodule ℂ X) (hW : ∀ w ∈ W, T w ∈ W) (P : ℂ[X]) (w : W) :
    (((Polynomial.aeval (T.restrict hW) P) w : W) : X) = (Polynomial.aeval T P) (w : X) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ihp, ihq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, ∀ u : W, (((T.restrict hW ^ k) u : W) : X) = (T ^ k) (u : X) := by
      intro k; induction k with
      | zero => intro u; rfl
      | succ k ihk =>
        intro u; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg T (ihk u)
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower, hpow]

/-- **Kaplansky's locally algebraic theorem in degree `≤ 2`**: if `![x, A x, (A ^ 2) x]` is
linearly dependent over `ℂ` for every vector `x` in a complex normed space `X`, then `A` satisfies
a nontrivial quadratic polynomial identity `α • A ^ 2 + β • A + γ • 1 = 0`. -/
theorem exists_quadratic_eq_zero_of_forall_not_linearIndependent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →L[ℂ] X}
    (h : ∀ x : X, ¬ LinearIndependent ℂ ![x, A x, (A ^ 2) x]) :
    ∃ α β γ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧
      α • A ^ 2 + β • A + γ • (1 : X →L[ℂ] X) = 0 := by
  let T : Module.End ℂ X := (A : X →ₗ[ℂ] X)
  have hT : ∀ x : X, ¬ LinearIndependent ℂ ![x, T x, T (T x)] := fun x ↦ by
    simpa [T, sq] using h x
  have hspan : ∀ x : X, T (T x) ∈ Submodule.span ℂ ({x, T x} : Set X) :=
    fun x ↦ sq_mem_span_pair_of_not_linearIndependent (hT x)
  by_cases hex2 : ∃ x₀ : X, LinearIndependent ℂ ![x₀, T x₀]
  · obtain ⟨x₀, hx₀_li⟩ := hex2
    obtain ⟨q, p, hpq⟩ := Submodule.mem_span_pair.mp (hspan x₀)
    have hTTx₀ : T (T x₀) = p • T x₀ + q • x₀ := by rw [← hpq, add_comm]
    refine ⟨1, -p, -q, Or.inl one_ne_zero, ?_⟩
    ext y
    simp only [one_smul, neg_smul, add_apply, neg_apply, smul_apply, one_apply_eq_self, zero_apply]
    change T (T y) + -(p • T y) + -(q • y) = 0
    let S : Set X := {x₀, T x₀, y, T y}
    let W : Submodule ℂ X := Submodule.span ℂ S
    have hS_fin : S.Finite := by
      simp only [S]; exact (((Set.finite_singleton _).insert _).insert _).insert _
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hS_fin
    have hx₀W : x₀ ∈ W := Submodule.subset_span (by simp [S])
    have hTx₀W : T x₀ ∈ W := Submodule.subset_span (by simp [S])
    have hyW : y ∈ W := Submodule.subset_span (by simp [S])
    have hTyW : T y ∈ W := Submodule.subset_span (by simp [S])
    have hinv : ∀ w ∈ W, T w ∈ W := fun w hw ↦ by
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact W.zero_mem)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact W.add_mem hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact W.smul_mem c hu) hw
      intro z hz; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hTx₀W
      · exact Submodule.span_mono (by intro u hu; simp [S] at hu ⊢; tauto) (hspan x₀)
      · exact hTyW
      · exact Submodule.span_mono (by intro u hu; simp [S] at hu ⊢; tauto) (hspan y)
    let TW : Module.End ℂ W := T.restrict hinv
    let m : ℂ[X] := minpoly ℂ TW
    have hm_monic : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral TW)
    have hm_ne : m ≠ 0 := hm_monic.ne_zero
    let R : Finset ℂ := m.roots.toFinset
    have hdiv_root : ∀ r ∈ R, Polynomial.X - Polynomial.C r ∣ m := fun r hr ↦
      Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hm_ne).mp (Multiset.mem_toFinset.mp hr))
    let q_r : ℂ → ℂ[X] := fun r ↦ if hr : r ∈ R then (hdiv_root r hr).choose else 1
    have hqr_spec : ∀ r (hr : r ∈ R), m = (Polynomial.X - Polynomial.C r) * q_r r := by
      intro r hr; dsimp only [q_r]; split_ifs; exact (hdiv_root r hr).choose_spec
    have hker_proper : ∀ r ∈ R, LinearMap.ker (Polynomial.aeval TW (q_r r)) ≠ ⊤ := by
      intro r hr htop
      have hfac := hqr_spec r hr
      have hqr_ne : q_r r ≠ 0 := right_ne_zero_of_mul (hfac ▸ hm_ne)
      have haeval0 : Polynomial.aeval TW (q_r r) = 0 := by
        ext u; exact congrArg Subtype.val (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
      have hdeg_le : (minpoly ℂ TW).natDegree ≤ (q_r r).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ TW haeval0) hqr_ne
      have hdeg_eq : m.natDegree = 1 + (q_r r).natDegree := by
        rw [hfac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hqr_ne,
          Polynomial.natDegree_X_sub_C]
      change m.natDegree ≤ (q_r r).natDegree at hdeg_le
      omega
    obtain ⟨w, hw_avoid⟩ := exists_notMem_biUnion_proper_submodules R
      (fun r ↦ LinearMap.ker (Polynomial.aeval TW (q_r r))) hker_proper
    have hw_dvd : ∀ P : ℂ[X], (Polynomial.aeval TW P) w = 0 → m ∣ P := by
      intro P hPw; by_contra hnot_dvd
      let d : ℂ[X] := EuclideanDomain.gcd m P
      have hdw : (Polynomial.aeval TW d) w = 0 := by
        have hd_comm : d = EuclideanDomain.gcdA m P * m + EuclideanDomain.gcdB m P * P := by
          dsimp only [d]; rw [EuclideanDomain.gcd_eq_gcd_ab m P]; ring
        rw [hd_comm, map_add, map_mul, map_mul, minpoly.aeval ℂ TW, mul_zero, zero_add]
        change (Polynomial.aeval TW (EuclideanDomain.gcdB m P)) ((Polynomial.aeval TW P) w) = 0
        rw [hPw, map_zero]
      obtain ⟨k, hk_eq⟩ := EuclideanDomain.gcd_dvd_left m P
      have hk_deg : k.degree ≠ 0 := fun hdeg0 ↦ by
        obtain ⟨u, rfl⟩ := Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0
        have hm_dvd_d : m ∣ d := ⟨↑u⁻¹, by rw [hk_eq, mul_assoc, Units.mul_inv, mul_one]⟩
        exact hnot_dvd (hm_dvd_d.trans (EuclideanDomain.gcd_dvd_right m P))
      obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root k hk_deg
      have hm_root : m.IsRoot r := by
        rw [Polynomial.IsRoot.def, hk_eq, Polynomial.eval_mul, hr_root, mul_zero]
      have hr_mem : r ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm_ne).mpr hm_root)
      obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
      have hqr_eq : q_r r = u * d := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) <| calc
        (Polynomial.X - Polynomial.C r) * q_r r = m := (hqr_spec r hr_mem).symm
        _ = d * ((Polynomial.X - Polynomial.C r) * u) := by rw [hk_eq, hu]
        _ = (Polynomial.X - Polynomial.C r) * (u * d) := by ring
      apply hw_avoid r hr_mem
      rw [LinearMap.mem_ker, hqr_eq, map_mul]
      change (Polynomial.aeval TW u) ((Polynomial.aeval TW d) w) = 0
      rw [hdw, map_zero]
    have hm_deg_le : m.natDegree ≤ 2 := by
      have hw_dep := hT (w : X)
      rw [Fintype.linearIndependent_iff] at hw_dep; push Not at hw_dep
      obtain ⟨c, hc0, i, hci⟩ := hw_dep
      have hc_sum : c 0 • (w : X) + c 1 • T (w : X) + c 2 • T (T (w : X)) = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc0
      let P : ℂ[X] :=
        Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
          Polynomial.C (c 2) * Polynomial.X ^ 2
      have hP_ne : P ≠ 0 := fun hP0 ↦ by
        have hc0' : c 0 = 0 := by simpa [P] using congrArg (fun q : ℂ[X] ↦ q.coeff 0) hP0
        have hc1' : c 1 = 0 := by simpa [P] using congrArg (fun q : ℂ[X] ↦ q.coeff 1) hP0
        have hc2' : c 2 = 0 := by simpa [P] using congrArg (fun q : ℂ[X] ↦ q.coeff 2) hP0
        fin_cases i <;> simp_all
      have hP_deg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
      have hPw : (Polynomial.aeval TW P) w = 0 := by
        apply Subtype.ext; rw [aeval_sub_eq_coe T W hinv P w]; simpa [P, sq] using hc_sum
      exact (Polynomial.natDegree_le_of_dvd (hw_dvd P hPw) hP_ne).trans hP_deg
    have hmx₀ : (Polynomial.aeval T m) x₀ = 0 := by
      have h0 : (Polynomial.aeval TW m) ⟨x₀, hx₀W⟩ = 0 := by
        rw [minpoly.aeval ℂ TW, LinearMap.zero_apply]
      rw [← aeval_sub_eq_coe T W hinv m ⟨x₀, hx₀W⟩, h0, Submodule.coe_zero]
    have hm_deg_ne0 : m.natDegree ≠ 0 := fun h0 ↦ by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm_monic h0, map_one] at hmx₀
      exact hx₀_li.ne_zero 0 hmx₀
    have hm_deg_ne1 : m.natDegree ≠ 1 := fun h1 ↦ by
      have hmc1 : m.coeff 1 = 1 := by
        rw [← h1, Polynomial.coeff_natDegree, hm_monic.leadingCoeff]
      have hm_lin : m = Polynomial.C (m.coeff 0) + Polynomial.X := by
        ext k; rcases k with _ | _ | k
        · simp [Polynomial.coeff_X]
        · simp [hmc1, Polynomial.coeff_X]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < k + 2),
            Polynomial.coeff_X]
      have hmx₀_lin : m.coeff 0 • x₀ + T x₀ = 0 := by
        rw [hm_lin] at hmx₀; simpa [Algebra.algebraMap_eq_smul_one] using hmx₀
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hx₀_li ![m.coeff 0, 1]
        (by simpa [Fin.sum_univ_two] using hmx₀_lin) 1)
    have hm_deg2 : m.natDegree = 2 := by omega
    have hmc2 : m.coeff 2 = 1 := by
      rw [← hm_deg2, Polynomial.coeff_natDegree, hm_monic.leadingCoeff]
    have hm_form : m = Polynomial.C (m.coeff 0) + Polynomial.C (m.coeff 1) * Polynomial.X +
        Polynomial.X ^ 2 := by
      ext k; rcases k with _ | _ | _ | k
      · simp [Polynomial.coeff_X]
      · simp
      · simp [hmc2]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < k + 3)]
    have hmx₀_exp : m.coeff 0 • x₀ + m.coeff 1 • T x₀ + T (T x₀) = 0 := by
      rw [hm_form] at hmx₀; simpa [sq, add_assoc] using hmx₀
    rw [hTTx₀] at hmx₀_exp
    have hcoeff_rel : (m.coeff 0 + q) • x₀ + (m.coeff 1 + p) • T x₀ = 0 := by
      calc
        (m.coeff 0 + q) • x₀ + (m.coeff 1 + p) • T x₀
            = m.coeff 0 • x₀ + m.coeff 1 • T x₀ + (p • T x₀ + q • x₀) := by simp [add_smul]; abel
        _ = 0 := hmx₀_exp
    have hcoeffs := Fintype.linearIndependent_iff.mp hx₀_li ![m.coeff 0 + q, m.coeff 1 + p]
      (by simpa [Fin.sum_univ_two] using hcoeff_rel)
    have hmy : (Polynomial.aeval T m) y = 0 := by
      have h0 : (Polynomial.aeval TW m) ⟨y, hyW⟩ = 0 := by
        rw [minpoly.aeval ℂ TW, LinearMap.zero_apply]
      rw [← aeval_sub_eq_coe T W hinv m ⟨y, hyW⟩, h0, Submodule.coe_zero]
    rw [hm_form, eq_neg_of_add_eq_zero_left (hcoeffs 0),
      eq_neg_of_add_eq_zero_left (hcoeffs 1)] at hmy
    have hmy_exp : (-q) • y + (-p) • T y + T (T y) = 0 := by simpa [sq, add_assoc] using hmy
    calc
      T (T y) + -(p • T y) + -(q • y) = (-q) • y + (-p) • T y + T (T y) := by simp; abel
      _ = 0 := hmy_exp
  · push Not at hex2
    obtain ⟨c, hc⟩ := exists_scalar_of_forall_not_linearIndependent_pair hex2
    refine ⟨0, 1, -c, Or.inr (Or.inl one_ne_zero), ?_⟩
    ext x
    simp only [zero_smul, zero_add, one_smul, neg_smul, add_apply, neg_apply, smul_apply,
      one_apply_eq_self, zero_apply]
    change T x + -(c • x) = 0; rw [hc x, add_neg_cancel]


end Papers.arxiv_1402_0946
