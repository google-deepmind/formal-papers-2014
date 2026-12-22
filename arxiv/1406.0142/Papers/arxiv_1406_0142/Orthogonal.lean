module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
public import Papers.arxiv_1406_0142.Influence
public import Papers.arxiv_1406_0142.NonVacuity
import Papers.arxiv_1406_0142.TopSets
import Papers.arxiv_1406_0142.OrthogonalGraph
import Papers.arxiv_1406_0142.OrthogonalPath
import Papers.arxiv_1406_0142.OrthogonalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1406_0142.OrthogonalInit
import Papers.arxiv_1406_0142.OrthogonalInvolution

/-!
# Orthogonality of Young's Basis (Theorem 3.1)

This file proves **Theorem 3.1** (`thm:orthogonal`) of Filmus (2014):
* `IsExchangeable.chiB_orthogonal`: for distinct top sets `B₁ ≠ B₂` of degree `d`,
  `E (chiB B₁ * chiB B₂) = 0` under any exchangeable expectation `E`.
* `IsExchangeable.chiB_orthogonal_of_ne_deg`: for top sets of distinct degrees `d₁ ≠ d₂`,
  `E (chiB B₁ * chiB B₂) = 0` under any exchangeable expectation `E`.
* `chiB_orthogonal_sliceExpectation`: specialization to `sliceExpectation n k`.
* `harmonicSubspace_orthogonal_decomposition`: unique orthogonal decomposition of any
  `P ∈ harmonicSubspace n` into homogeneous harmonic components `P_d ∈ Ĥ_{n,d}`.
-/

namespace Papers.arxiv_1406_0142


section PrivateHelpers

private noncomputable def flipPair {n d : ℕ} {B₁ B₂ : Fin d → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂)
    (p : (Fin d → Fin n) × (Fin d → Fin n)) : (Fin d → Fin n) × (Fin d → Fin n) :=
  if hp : p ∈ lowerSeqs B₁ ×ˢ lowerSeqs B₂ then
    let hp' := Finset.mem_product.mp hp
    let G := mkTopQuadGraph hB₁ hB₂ hp'.1 hp'.2
    let hex := inDeg_eq_one_of_symmDiff hp'.1 hp'.2 hB₁ hB₂ hne
    let hspec := findOddInterval_spec G hex
    let hmap := mkQuadGraph_map hB₁ hB₂ hp'.1 hp'.2 hspec.1 hspec.2.1
      (endLt_of_endLtStrong hspec.2.2.1)
    (hmap.choose, hmap.choose_spec.2.choose)
  else p

private theorem flipPair_mem {n d : ℕ} {B₁ B₂ : Fin d → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂)
    {p : (Fin d → Fin n) × (Fin d → Fin n)} (hp : p ∈ lowerSeqs B₁ ×ˢ lowerSeqs B₂) :
    flipPair hB₁ hB₂ hne p ∈ lowerSeqs B₁ ×ˢ lowerSeqs B₂ := by
  rw [flipPair, dite_eq_left_of_eq_true (eq_true hp)]
  dsimp only
  set hp' := Finset.mem_product.mp hp
  set G := mkTopQuadGraph hB₁ hB₂ hp'.1 hp'.2
  set hex := inDeg_eq_one_of_symmDiff hp'.1 hp'.2 hB₁ hB₂ hne
  set hspec := findOddInterval_spec G hex
  set hmap := mkQuadGraph_map hB₁ hB₂ hp'.1 hp'.2 hspec.1 hspec.2.1
    (endLt_of_endLtStrong hspec.2.2.1)
  exact Finset.mem_product.mpr ⟨hmap.choose_spec.1, hmap.choose_spec.2.choose_spec.1⟩

private theorem flipPair_invol {n d : ℕ} {B₁ B₂ : Fin d → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂)
    {p : (Fin d → Fin n) × (Fin d → Fin n)} (hp : p ∈ lowerSeqs B₁ ×ˢ lowerSeqs B₂) :
    flipPair hB₁ hB₂ hne (flipPair hB₁ hB₂ hne p) = p := by
  have hq := flipPair_mem hB₁ hB₂ hne hp
  set hp' := Finset.mem_product.mp hp
  set G := mkTopQuadGraph hB₁ hB₂ hp'.1 hp'.2
  set hex := inDeg_eq_one_of_symmDiff hp'.1 hp'.2 hB₁ hB₂ hne
  set hspec := findOddInterval_spec G hex
  set hmap := mkQuadGraph_map hB₁ hB₂ hp'.1 hp'.2 hspec.1 hspec.2.1
    (endLt_of_endLtStrong hspec.2.2.1)
  have hτp_eq : flipPair hB₁ hB₂ hne p = (hmap.choose, hmap.choose_spec.2.choose) := by
    rw [flipPair, dite_eq_left_of_eq_true (eq_true hp)]
  set hq' := Finset.mem_product.mp hq
  set Gq := mkTopQuadGraph hB₁ hB₂ hq'.1 hq'.2
  set hexq := inDeg_eq_one_of_symmDiff hq'.1 hq'.2 hB₁ hB₂ hne
  set hspecq := findOddInterval_spec Gq hexq
  set hmapq := mkQuadGraph_map hB₁ hB₂ hq'.1 hq'.2 hspecq.1 hspecq.2.1
    (endLt_of_endLtStrong hspecq.2.2.1)
  have hτq_eq : flipPair hB₁ hB₂ hne (flipPair hB₁ hB₂ hne p) =
      (hmapq.choose, hmapq.choose_spec.2.choose) := by
    rw [flipPair, dite_eq_left_of_eq_true (eq_true hq)]
  have hGq_eq : Gq = G.map (revPerm (findOddInterval G hex).1 hspec.1.1) := by
    trans mkTopQuadGraph hB₁ hB₂ hmap.choose_spec.1 hmap.choose_spec.2.choose_spec.1
    · dsimp only [Gq]
      congr 1 <;> [exact congrArg Prod.fst hτp_eq; exact congrArg Prod.snd hτp_eq]
    · exact hmap.choose_spec.2.choose_spec.2.symm
  have hrev_eq : revPerm (findOddInterval Gq hexq).1 hspecq.1.1 =
      revPerm (findOddInterval G hex).1 hspec.1.1 := by
    have hinv := findOddInterval_involution G hex
    have heq_vs : (findOddInterval Gq hexq).1 = (findOddInterval G hex).1 ∨
        (findOddInterval Gq hexq).1 = (findOddInterval G hex).1.reverse := by
      simpa only [hGq_eq] using hinv
    rcases heq_vs with h | h
    · simp_rw [h]
    · simp_rw [h]; exact revPerm_reverse hspec.1.1
  have hGqq_eq :
      mkTopQuadGraph hB₁ hB₂ hmapq.choose_spec.1 hmapq.choose_spec.2.choose_spec.1 = G := by
    rw [← hmapq.choose_spec.2.choose_spec.2]
    change Gq.map (revPerm (findOddInterval Gq hexq).1 hspecq.1.1) = G
    rw [hrev_eq, hGq_eq]
    exact G.map_revPerm_sq hspec.1.1
  have hinj := mkTopQuadGraph_inj hB₁ hB₂ hmapq.choose_spec.1
    hp'.1 hmapq.choose_spec.2.choose_spec.1 hp'.2 hGqq_eq
  rw [hτq_eq]
  exact Prod.ext hinj.1 hinj.2

private theorem flipPair_neg {n d : ℕ} {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) {B₁ B₂ : Fin d → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂)
    {p : (Fin d → Fin n) × (Fin d → Fin n)} (hp : p ∈ lowerSeqs B₁ ×ˢ lowerSeqs B₂) :
    E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂) =
      -E ((chiAB (flipPair hB₁ hB₂ hne p).1 B₁ : MvPolynomial (Fin n) ℝ) *
        chiAB (flipPair hB₁ hB₂ hne p).2 B₂) := by
  set hp' := Finset.mem_product.mp hp
  set G := mkTopQuadGraph hB₁ hB₂ hp'.1 hp'.2
  set hex := inDeg_eq_one_of_symmDiff hp'.1 hp'.2 hB₁ hB₂ hne
  set hspec := findOddInterval_spec G hex
  set hmap := mkQuadGraph_map hB₁ hB₂ hp'.1 hp'.2 hspec.1 hspec.2.1
    (endLt_of_endLtStrong hspec.2.2.1)
  have hτp_eq : flipPair hB₁ hB₂ hne p = (hmap.choose, hmap.choose_spec.2.choose) := by
    rw [flipPair, dite_eq_left_of_eq_true (eq_true hp)]
  have hren := rename_revPerm_chiAB_prod hB₁ hB₂ hp'.1 hmap.choose_spec.1
    hp'.2 hmap.choose_spec.2.choose_spec.1 hspec.1 hspec.2.1
    (endLt_of_endLtStrong hspec.2.2.1) hmap.choose_spec.2.choose_spec.2
  change (MvPolynomial.rename ⇑(revPerm (findOddInterval G hex).1 hspec.1.1)) _ = _ at hren
  have hEx := hE.map_rename (revPerm (findOddInterval G hex).1 hspec.1.1)
    ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂)
  rw [hren, map_neg] at hEx
  rw [hτp_eq]
  exact hEx.symm

end PrivateHelpers

section PublicResults

public section

variable {n : ℕ}

/-- **Theorem 3.1 (same degree).** For distinct top sets `B₁ ≠ B₂` of degree `d`,
`chiB B₁` and `chiB B₂` are orthogonal under any exchangeable expectation `E`. -/
theorem IsExchangeable.chiB_orthogonal {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) {d : ℕ} {B₁ B₂ : Fin d → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂) :
    E (chiB B₁ * chiB B₂) = 0 := by
  classical
  let S := lowerSeqs B₁ ×ˢ lowerSeqs B₂
  have hsum_eq : E (chiB B₁ * chiB B₂) =
      ∑ p ∈ S, E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂) := by
    simp only [chiB_def, Finset.sum_mul, Finset.mul_sum]
    rw [map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_product (s := lowerSeqs B₁) (t := lowerSeqs B₂) (f := fun p ↦
      E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂))).symm
  rw [hsum_eq]
  let τ := flipPair hB₁ hB₂ hne
  have hsum_neg : ∑ p ∈ S, E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂) =
      - ∑ p ∈ S, E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂) := by
    calc ∑ p ∈ S, E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂)
        = ∑ p ∈ S, -E ((chiAB (τ p).1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB (τ p).2 B₂) :=
          Finset.sum_congr rfl fun p hp ↦ flipPair_neg hE hB₁ hB₂ hne hp
      _ = - ∑ p ∈ S, E ((chiAB (τ p).1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB (τ p).2 B₂) := by
          rw [Finset.sum_neg_distrib]
      _ = - ∑ p ∈ S, E ((chiAB p.1 B₁ : MvPolynomial (Fin n) ℝ) * chiAB p.2 B₂) := by
          congr 1
          refine Finset.sum_bij (fun p _ ↦ τ p) (fun _ hp ↦ flipPair_mem hB₁ hB₂ hne hp)
            ?_ ?_ (fun _ _ ↦ rfl)
          · intro p₁ hp₁ p₂ hp₂ heq
            have := congrArg τ heq
            dsimp only [τ] at this
            rwa [flipPair_invol hB₁ hB₂ hne hp₁, flipPair_invol hB₁ hB₂ hne hp₂] at this
          · intro q hq
            exact ⟨τ q, flipPair_mem hB₁ hB₂ hne hq, flipPair_invol hB₁ hB₂ hne hq⟩
  linarith

/-- **Theorem 3.1 (distinct degrees).** For top sets `B₁` of degree `d₁` and `B₂` of
degree `d₂ ≠ d₁`, `chiB B₁` and `chiB B₂` are orthogonal under any exchangeable expectation `E`. -/
theorem IsExchangeable.chiB_orthogonal_of_ne_deg {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : d₁ ≠ d₂) :
    E (chiB B₁ * chiB B₂) = 0 :=
  hE.harmonic_orthogonal_of_ne_deg
    (mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB hB₁))
    (mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB hB₂)) hne

/-- **Theorem 3.1 (slice specialization).** Distinct Young basis polynomials `chiB B₁` and
`chiB B₂` (`B₁ ≠ B₂`) are orthogonal under `sliceExpectation n k`. -/
theorem chiB_orthogonal_sliceExpectation (n k d : ℕ) (hk : k ≤ n) {B₁ B₂ : Fin d → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂) :
    sliceExpectation n k (chiB B₁ * chiB B₂) = 0 :=
  (isExchangeable_sliceExpectation hk).chiB_orthogonal hB₁ hB₂ hne

/-- **Theorem 3.1 (orthogonal basis & harmonic decomposition).** Every `P ∈ harmonicSubspace n`
decomposes uniquely as a sum `∑ d ∈ range (n / 2 + 1), P d` with
`P d ∈ harmonicHomogeneousSubspace n d`, and the components of distinct degrees are pairwise
orthogonal under any exchangeable expectation `E`. -/
theorem harmonicSubspace_orthogonal_decomposition {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubspace n) :
    ∃! f : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ d, d ∉ Finset.range (n / 2 + 1) → f d = 0) ∧
      (∀ d, f d ∈ harmonicHomogeneousSubspace n d) ∧
      P = ∑ d ∈ Finset.range (n / 2 + 1), f d := by
  refine ⟨fun d ↦ if d ∈ Finset.range (n / 2 + 1) then MvPolynomial.homogeneousComponent d P else 0,
    ⟨fun d hd ↦ by simp only [hd, ↓reduceIte], fun d ↦ ?_, ?_⟩, ?_⟩
  · dsimp only
    split_ifs with hd
    · exact mem_harmonicHomogeneousSubspace.mpr
        ⟨homogeneousComponent_isHarmonic ((mem_harmonicSubspace.mp hP)) d,
          MvPolynomial.homogeneousComponent_isHomogeneous d P⟩
    · exact Submodule.zero_mem _
  · have hdeg : P.totalDegree < n / 2 + 1 := by
      have := IsHarmonic.two_mul_totalDegree_le (mem_harmonicSubspace.mp hP)
      omega
    have hsum : ∑ d ∈ Finset.range (P.totalDegree + 1), MvPolynomial.homogeneousComponent d P = P :=
      MvPolynomial.sum_homogeneousComponent P
    conv_lhs => rw [← hsum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : P.totalDegree + 1 ≤ n / 2 + 1))]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hmem : d ∈ Finset.range (n / 2 + 1) :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
      simp only [hmem, ↓reduceIte]
    · intro d hd hnot
      have hmem : d ∈ Finset.range (n / 2 + 1) := hd
      simp only [hmem, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by
        simp only [Finset.mem_range] at hnot; omega)
  · intro g ⟨hg0, hgmem, hP_eq⟩
    funext d
    by_cases hd : d ∈ Finset.range (n / 2 + 1)
    · simp only [hd, ↓reduceIte]
      rw [hP_eq, map_sum]
      rw [Finset.sum_eq_single d]
      · ext m
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hm
        · rfl
        · symm
          by_contra h0
          have hwt := (mem_harmonicHomogeneousSubspace.mp (hgmem d)).2 (Ne.symm h0)
          rw [Finsupp.weight_apply] at hwt
          simp only [smul_eq_mul, Pi.one_apply, mul_one] at hwt
          exact hm hwt
      · intro k _ hkd
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with hm
        · by_contra h0
          have hwt := (mem_harmonicHomogeneousSubspace.mp (hgmem k)).2 h0
          rw [Finsupp.weight_apply] at hwt
          simp only [smul_eq_mul, Pi.one_apply, mul_one] at hwt
          exact hkd (hwt.symm.trans hm)
        · rfl
      · intro hd'; exact absurd hd hd'
    · simp only [hd, ↓reduceIte]
      exact hg0 d hd

end

end PublicResults

end Papers.arxiv_1406_0142
