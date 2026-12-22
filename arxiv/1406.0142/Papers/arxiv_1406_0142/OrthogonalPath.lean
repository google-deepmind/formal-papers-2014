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
public import Papers.arxiv_1406_0142.Influence
import Papers.arxiv_1406_0142.TopSets
public import Papers.arxiv_1406_0142.OrthogonalGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

open MvPolynomial Finset Equiv

public section

section GraphInvolution

variable {n : ℕ}

section CompMax
open Classical in
/-- Maximum vertex in any connected component of `G` that contains a vertex with `inDeg = 1`. -/
@[expose] noncomputable def compMax (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) : Fin n :=
  let S : Finset (Fin n) := univ.filter fun v ↦ ∃ u, quadReach G v u ∧ G.inDeg u = 1
  have hne : S.Nonempty := by
    obtain ⟨u, hu⟩ := hex
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, u, Relation.ReflTransGen.refl, hu⟩⟩
  S.max' hne

open Classical in
theorem compMax_mem (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    ∃ u, quadReach G (compMax G hex) u ∧ G.inDeg u = 1 := by
  dsimp only [compMax]
  exact (mem_filter.mp (Finset.max'_mem
    (univ.filter fun v : Fin n ↦ ∃ u, quadReach G v u ∧ G.inDeg u = 1) _)).2

open Classical in
theorem le_compMax (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1)
    {v u : Fin n} (hvu : quadReach G v u) (hu : G.inDeg u = 1) :
    v ≤ compMax G hex := by
  dsimp only [compMax]
  exact Finset.le_max' _ v (mem_filter.mpr ⟨mem_univ v, u, hvu, hu⟩)
end CompMax

theorem compMax_map (G : QuadGraph n) {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀)
    (hex : ∃ u, G.inDeg u = 1)
    (hex' : ∃ u, (G.map (revPerm vs hpath.1)).inDeg u = 1) :
    compMax (G.map (revPerm vs hpath.1)) hex' = compMax G hex := by
  let π := revPerm vs hpath.1
  let G' := G.map π
  have hin_eq : ∀ u, u ∉ vs → G'.inDeg u = G.inDeg u := by
    intro u hu
    dsimp only [QuadGraph.inDeg, G']
    have hsymm : π.symm = π := rfl
    have hm1 : (G.map π).m₁ u = (G.m₁ u).map π := by
      simp only [QuadGraph.map]
      rw [hsymm, revPerm_apply_notMem hpath.1 hu]
    have hm2 : (G.map π).m₂ u = (G.m₂ u).map π := by
      simp only [QuadGraph.map]
      rw [hsymm, revPerm_apply_notMem hpath.1 hu]
    have hlt1 : ∀ w, G.m₁ u = some w → (π w < u ↔ w < u) := by
      intro w hw
      by_cases hwv : w ∈ vs
      · have hcol : G.edgeColor true u = some w := hw
        have hcol' : G.edgeColor true w = some u := G.sym true hcol
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwv
        rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hi hcol' with
          hu_mem | ⟨_, hi_end, _, h0, h1⟩
        · exact absurd hu_mem hu
        · have hπw_lt : π vs[i] < u := by
            rcases hi_end with rfl | rfl
            · have hlen := hpath.2.1
              rw [revPerm_apply_getElem hpath.1 (by omega)]
              simp only [Nat.sub_zero]
              exact h1
            · have hlen := hpath.2.1
              rw [revPerm_apply_getElem hpath.1 (by omega)]
              simp only [Nat.sub_self]
              exact h0
          have hw_lt : vs[i] < u := by
            rcases hi_end with rfl | rfl <;> assumption
          simp [hπw_lt, hw_lt]
      · rw [revPerm_apply_notMem hpath.1 hwv]
    have hlt2 : ∀ w, G.m₂ u = some w → (π w < u ↔ w < u) := by
      intro w hw
      by_cases hwv : w ∈ vs
      · have hcol : G.edgeColor false u = some w := hw
        have hcol' : G.edgeColor false w = some u := G.sym false hcol
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwv
        rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hi hcol' with
          hu_mem | ⟨_, hi_end, _, h0, h1⟩
        · exact absurd hu_mem hu
        · have hπw_lt : π vs[i] < u := by
            rcases hi_end with rfl | rfl
            · have hlen := hpath.2.1
              rw [revPerm_apply_getElem hpath.1 (by omega)]
              simp only [Nat.sub_zero]
              exact h1
            · have hlen := hpath.2.1
              rw [revPerm_apply_getElem hpath.1 (by omega)]
              simp only [Nat.sub_self]
              exact h0
          have hw_lt : vs[i] < u := by
            rcases hi_end with rfl | rfl <;> assumption
          simp [hπw_lt, hw_lt]
      · rw [revPerm_apply_notMem hpath.1 hwv]
    rw [hm1, hm2]
    cases h1 : G.m₁ u <;> cases h2 : G.m₂ u <;> simp_all
  have hin_iff : ∀ v, (∃ u, quadReach G' v u ∧ G'.inDeg u = 1) ↔
      (∃ u, quadReach G v u ∧ G.inDeg u = 1) := by
    intro v
    constructor
    · rintro ⟨u, hvu, hu⟩
      rw [quadReach_map hpath heven] at hvu
      by_cases huvs : u ∈ vs
      · obtain ⟨w, hw_mem, hw⟩ := inDeg_eq_one_in_vs hpath heven hend
        have hlen := hpath.2.1
        have hreach_uw : quadReach G u w := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huvs
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw_mem
          have hstep : ∀ k : ℕ, (hk : k < vs.length) → quadReach G vs[0] vs[k] := by
            intro k
            induction k with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ k ih =>
              intro hk
              refine Relation.ReflTransGen.tail (ih (by omega)) ?_
              have hcol := hpath.2.2 k hk
              cases hc : (if k % 2 = 0 then c₀ else !c₀)
              · rw [hc] at hcol; exact quadAdj_iff.mpr (Or.inr hcol)
              · rw [hc] at hcol; exact quadAdj_iff.mpr (Or.inl hcol)
          exact (quadReach_symm (hstep i hi)).trans (hstep j hj)
        exact ⟨w, hvu.trans hreach_uw, hw⟩
      · exact ⟨u, hvu, by rwa [← hin_eq u huvs]⟩
    · rintro ⟨u, hvu, hu⟩
      rw [← quadReach_map hpath heven] at hvu
      by_cases huvs : u ∈ vs
      · have hpath' := isAltPath_map hpath heven
        have hend' := endLt_map hpath heven hend
        obtain ⟨w, hw_mem, hw⟩ := inDeg_eq_one_in_vs hpath' heven hend'
        have hreach_uw : quadReach G' u w := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huvs
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw_mem
          have hstep : ∀ k : ℕ, (hk : k < vs.length) → quadReach G' vs[0] vs[k] := by
            intro k
            induction k with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ k ih =>
              intro hk
              refine Relation.ReflTransGen.tail (ih (by omega)) ?_
              have hcol := hpath'.2.2 k hk
              cases hc : (if k % 2 = 0 then c₀ else !c₀)
              · rw [hc] at hcol; exact quadAdj_iff.mpr (Or.inr hcol)
              · rw [hc] at hcol; exact quadAdj_iff.mpr (Or.inl hcol)
          exact (quadReach_symm (hstep i hi)).trans (hstep j hj)
        exact ⟨w, hvu.trans hreach_uw, hw⟩
      · exact ⟨u, hvu, by rwa [hin_eq u huvs]⟩
  apply le_antisymm
  · obtain ⟨u, hvu, hu⟩ := compMax_mem G' hex'
    obtain ⟨w, hvw, hw⟩ := (hin_iff _).mp ⟨u, hvu, hu⟩
    exact le_compMax G hex hvw hw
  · obtain ⟨u, hvu, hu⟩ := compMax_mem G hex
    obtain ⟨w, hvw, hw⟩ := (hin_iff _).mpr ⟨u, hvu, hu⟩
    exact le_compMax G' hex' hvw hw

/-- Stronger endpoint condition requiring external neighbors of path endpoints to exceed every
vertex on the path. -/
@[expose] def EndLtStrong (G : QuadGraph n) (vs : List (Fin n)) (c₀ : Bool) : Prop :=
  ∀ h : 2 ≤ vs.length,
    (∀ z, G.edgeColor (!c₀) vs[0] = some z → z ∉ vs ∧ ∀ u ∈ vs, u < z) ∧
    (∀ z, G.edgeColor (!c₀) vs[vs.length - 1] = some z → z ∉ vs ∧ ∀ u ∈ vs, u < z)

theorem endLt_of_endLtStrong {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (h : EndLtStrong G vs c₀) : EndLt G vs c₀ := fun hlen ↦
  ⟨fun z hz ↦ ⟨((h hlen).1 z hz).1,
      ((h hlen).1 z hz).2 _ (List.getElem_mem (by omega)),
      ((h hlen).1 z hz).2 _ (List.getElem_mem (by omega))⟩,
   fun z hz ↦ ⟨((h hlen).2 z hz).1,
      ((h hlen).2 z hz).2 _ (List.getElem_mem (by omega)),
      ((h hlen).2 z hz).2 _ (List.getElem_mem (by omega))⟩⟩

/-- Endpoint condition for an odd-length alternating interval whose endpoints have opposite
free colors. -/
@[expose] def EndLtOdd (G : QuadGraph n) (W : List (Fin n)) (c₀ : Bool) : Prop :=
  ∀ h : 1 ≤ W.length,
    (∀ z, G.edgeColor (!c₀) W[0] = some z → z ∉ W ∧ ∀ u ∈ W, u < z) ∧
    (∀ z, G.edgeColor c₀ W[W.length - 1] = some z → z ∉ W ∧ ∀ u ∈ W, u < z)

theorem inDeg_zero_of_length_one {G : QuadGraph n} {w : Fin n} {c₀ : Bool}
    (h : EndLtOdd G [w] c₀) : G.inDeg w = 0 := by
  have h1 := h (by simp)
  have h0 : ∀ c z, G.edgeColor c w = some z → w < z := by
    intro c z hz
    cases hc : c == c₀
    · have hne : c = !c₀ := by cases c <;> cases c₀ <;> simp_all
      rw [hne] at hz
      exact (h1.1 z hz).2 w (by simp)
    · have heq : c = c₀ := by cases c <;> cases c₀ <;> simp_all
      rw [heq] at hz
      exact (h1.2 z hz).2 w (by simp)
  dsimp only [QuadGraph.inDeg]
  have h1' : (match G.m₁ w with | some u => if u < w then 1 else 0 | none => 0) = 0 := by
    cases hm : G.m₁ w with
    | none => rfl
    | some z =>
      have hlt := h0 true z hm
      simp [not_lt_of_gt hlt]
  have h2' : (match G.m₂ w with | some u => if u < w then 1 else 0 | none => 0) = 0 := by
    cases hm : G.m₂ w with
    | none => rfl
    | some z =>
      have hlt := h0 false z hm
      simp [not_lt_of_gt hlt]
  exact Nat.add_eq_zero_iff.mpr ⟨h1', h2'⟩

theorem map_edgeColor_c₀ {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (x : Fin n) :
    (G.map (revPerm vs hpath.1)).edgeColor c₀ x = G.edgeColor c₀ x := by
  let π := revPerm vs hpath.1
  have hsymm : π.symm = π := rfl
  rw [QuadGraph.map_edgeColor, hsymm]
  by_cases hx : x ∈ vs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [revPerm_apply_getElem hpath.1 hi]
    obtain ⟨m, hm⟩ := heven
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · have hi1 : i + 1 < vs.length := by omega
      have hji : vs.length - 1 - i = (vs.length - 2 - i) + 1 := by omega
      have hj_lt : (vs.length - 2 - i) + 1 < vs.length := by omega
      have he := G.sym _ (hpath.2.2 (vs.length - 2 - i) hj_lt)
      have hmod2 : (vs.length - 2 - i) % 2 = 0 := by omega
      simp only [hmod2, ↓reduceIte] at he
      have hidx : vs[vs.length - 1 - i]'(by omega) = vs[vs.length - 2 - i + 1] := by
        congr 1
      rw [hidx, he, Option.map_some, revPerm_apply_getElem hpath.1 (by omega)]
      have he_orig := hpath.2.2 i hi1
      simp only [hmod, ↓reduceIte] at he_orig
      rw [he_orig]
      congr 2; omega
    · have hi0 : 0 < i := by omega
      have hj_lt : (vs.length - 1 - i) + 1 < vs.length := by omega
      have he := hpath.2.2 (vs.length - 1 - i) hj_lt
      have hmod2 : (vs.length - 1 - i) % 2 = 0 := by omega
      simp only [hmod2, ↓reduceIte] at he
      rw [he, Option.map_some, revPerm_apply_getElem hpath.1 (by omega)]
      have he_orig := G.sym _ (hpath.2.2 (i - 1) (by omega))
      have hmod_orig : (i - 1) % 2 = 0 := by omega
      simp only [hmod_orig, ↓reduceIte, Nat.sub_add_cancel hi0] at he_orig
      rw [he_orig]
      congr 2; omega
  · rw [revPerm_apply_notMem hpath.1 hx]
    cases hcol : G.edgeColor c₀ x with
    | none => rfl
    | some y =>
      rw [Option.map_some]
      have hy : y ∉ vs := by
        intro hy_mem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy_mem
        obtain ⟨m, hm⟩ := heven
        have hy_in : G.edgeColor c₀ vs[j] ∈ vs.map some := by
          rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
          · have he := hpath.2.2 j (by omega)
            simp only [hmod, ↓reduceIte] at he
            rw [he]; exact List.mem_map.mpr ⟨vs[j + 1], List.getElem_mem (by omega), rfl⟩
          · have he := G.sym _ (hpath.2.2 (j - 1) (by omega))
            have hmod' : (j - 1) % 2 = 0 := by omega
            simp only [hmod', ↓reduceIte, Nat.sub_add_cancel (by omega : 0 < j)] at he
            rw [he]; exact List.mem_map.mpr ⟨vs[j - 1], List.getElem_mem (by omega), rfl⟩
        rw [G.sym c₀ hcol] at hy_in
        obtain ⟨w, hw, hwx⟩ := List.mem_map.mp hy_in
        exact hx (Option.some.inj hwx ▸ hw)
      rw [revPerm_apply_notMem hpath.1 hy]

theorem map_edgeColor_other_of_mem {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀)
    {x : Fin n} (hx : x ∈ vs) {y : Fin n} (hy : G.edgeColor (!c₀) x = some y)
    (hlt : y < x) :
    (G.map (revPerm vs hpath.1)).edgeColor (!c₀) x = some y := by
  let π := revPerm vs hpath.1
  have hsymm : π.symm = π := rfl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen := hpath.2.1
  obtain ⟨m, hm⟩ := heven
  have hi0 : i ≠ 0 := by
    intro h0; subst h0
    have h1 := (hend hlen).1 y hy
    exact absurd hlt (not_lt_of_gt h1.2.1)
  have hi_last : i ≠ vs.length - 1 := by
    rintro rfl
    have h1 := (hend hlen).2 y hy
    exact absurd hlt (not_lt_of_gt h1.2.2)
  rw [QuadGraph.map_edgeColor, hsymm, revPerm_apply_getElem hpath.1 hi]
  rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
  · have hi_pos : 0 < i := by omega
    have he := G.sym _ (hpath.2.2 (i - 1) (by omega))
    have hmod' : (i - 1) % 2 = 1 := by omega
    simp only [hmod', one_ne_zero, ↓reduceIte, Nat.sub_add_cancel hi_pos] at he
    have hy_eq : y = vs[i - 1] := Option.some.inj (hy.symm.trans he)
    have hj_lt : (vs.length - 1 - i) + 1 < vs.length := by omega
    have he2 := hpath.2.2 (vs.length - 1 - i) hj_lt
    have hmod2 : (vs.length - 1 - i) % 2 = 1 := by omega
    simp only [hmod2, one_ne_zero, ↓reduceIte] at he2
    rw [he2, Option.map_some, revPerm_apply_getElem hpath.1 (by omega), hy_eq]
    congr 2; omega
  · have hi1 : i + 1 < vs.length := by omega
    have he := hpath.2.2 i hi1
    simp only [hmod, one_ne_zero, ↓reduceIte] at he
    have hy_eq : y = vs[i + 1] := Option.some.inj (hy.symm.trans he)
    have hji : vs.length - 1 - i = (vs.length - 2 - i) + 1 := by omega
    have he2 := G.sym _ (hpath.2.2 (vs.length - 2 - i) (by omega))
    have hmod2 : (vs.length - 2 - i) % 2 = 1 := by omega
    simp only [hmod2, one_ne_zero, ↓reduceIte] at he2
    have hidx : vs[vs.length - 1 - i]'(by omega) = vs[vs.length - 2 - i + 1] := by
      congr 1
    rw [hidx, he2, Option.map_some, revPerm_apply_getElem hpath.1 (by omega), hy_eq]
    congr 2; omega

/-- Build a `QuadGraph n` from two top sets `B₁, B₂` and lower sequences `A₁, A₂`. -/
noncomputable abbrev mkTopQuadGraph {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) {A₁ : Fin d₁ → Fin n} (hA₁ : A₁ ∈ lowerSeqs B₁)
    {A₂ : Fin d₂ → Fin n} (hA₂ : A₂ ∈ lowerSeqs B₂) : QuadGraph n :=
  mkQuadGraph A₁ B₁ A₂ B₂ (mem_lowerSeqs.mp hA₁).1 (isTopSet_iff.mp hB₁).1.injective
    (mem_lowerSeqs.mp hA₁).2.1 (mem_lowerSeqs.mp hA₂).1 (isTopSet_iff.mp hB₂).1.injective
    (mem_lowerSeqs.mp hA₂).2.1

theorem mkQuadGraph_map {d₁ d₂ : ℕ} {B₁ : Fin d₁ → Fin n} {B₂ : Fin d₂ → Fin n}
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂)
    {A₁ : Fin d₁ → Fin n} (hA₁ : A₁ ∈ lowerSeqs B₁)
    {A₂ : Fin d₂ → Fin n} (hA₂ : A₂ ∈ lowerSeqs B₂)
    {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂) vs c₀)
    (heven : Even vs.length)
    (hend : EndLt (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂) vs c₀) :
    ∃ (A₁' : Fin d₁ → Fin n) (hA₁' : A₁' ∈ lowerSeqs B₁),
      ∃ (A₂' : Fin d₂ → Fin n) (hA₂' : A₂' ∈ lowerSeqs B₂),
        (mkTopQuadGraph hB₁ hB₂ hA₁ hA₂).map (revPerm vs hpath.1) =
          mkTopQuadGraph hB₁ hB₂ hA₁' hA₂' := by
  let G := mkTopQuadGraph hB₁ hB₂ hA₁ hA₂
  let π := revPerm vs hpath.1
  let G' := G.map π
  have hmatch : ∀ (c : Bool) {d : ℕ} (B A : Fin d → Fin n),
      IsTopSet B → A ∈ lowerSeqs B →
      (∀ r, G.edgeColor c (B r) = some (A r)) →
      (∀ u, (∀ r, A r ≠ u) → (∀ r, B r ≠ u) → G.edgeColor c u = none) →
      ∃ A' ∈ lowerSeqs B, ∀ r, G'.edgeColor c (B r) = some (A' r) := by
    intro c d B A hB hA hmB hmNone
    have hlt_orig : ∀ r, A r < B r := fun r ↦ seqLT_iff.mp (mem_lowerSeqs.mp hA).2.2 r
    have hB_some : ∀ r, ∃ a, G'.edgeColor c (B r) = some a ∧ a < B r := by
      intro r
      by_cases hBc : c = c₀
      · subst hBc
        refine ⟨A r, ?_, hlt_orig r⟩
        rw [map_edgeColor_c₀ hpath heven, hmB r]
      · have hnot : c = !c₀ := by cases c <;> cases c₀ <;> simp_all
        subst hnot
        by_cases hBvs : B r ∈ vs
        · refine ⟨A r, ?_, hlt_orig r⟩
          exact map_edgeColor_other_of_mem hpath heven hend hBvs (hmB r) (hlt_orig r)
        · have hsymm : π.symm = π := rfl
          rw [QuadGraph.map_edgeColor, hsymm, revPerm_apply_notMem hpath.1 hBvs, hmB r,
            Option.map_some]
          refine ⟨π (A r), rfl, ?_⟩
          by_cases hAvs : A r ∈ vs
          · have hcol : G.edgeColor (!c₀) (A r) = some (B r) := G.sym (!c₀) (hmB r)
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hAvs
            rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hi (hi_eq ▸ hcol) with
              hB_mem | ⟨_, hi_end, _, h0, h1⟩
            · exact absurd hB_mem hBvs
            · have hlen := hpath.2.1
              have hπ_lt : π (A r) < B r := by
                rw [← hi_eq, revPerm_apply_getElem hpath.1 hi]
                rcases hi_end with rfl | rfl
                · simp only [Nat.sub_zero]; exact h1
                · simp only [Nat.sub_self]; exact h0
              exact hπ_lt
          · rw [revPerm_apply_notMem hpath.1 hAvs]; exact hlt_orig r
    choose A' hA'_eq hA'_lt using hB_some
    refine ⟨A', mem_lowerSeqs.mpr ⟨?_, seqDisjoint_iff.mpr ?_, seqLT_iff.mpr hA'_lt⟩, hA'_eq⟩
    · intro r₁ r₂ heq
      have h1 := G'.sym c (hA'_eq r₁)
      have h2 := G'.sym c (hA'_eq r₂)
      rw [heq] at h1
      exact (isTopSet_iff.mp hB).1.injective (Option.some.inj (h1.symm.trans h2))
    · intro r₁ r₂ heq
      have h1 := G'.sym c (hA'_eq r₁)
      rw [heq] at h1
      have h2 := hA'_eq r₂
      have hlt1 := hA'_lt r₁
      have hlt2 := hA'_lt r₂
      have heq' : B r₁ = A' r₂ := Option.some.inj (h1.symm.trans h2)
      omega
  obtain ⟨A₁', hA₁', hm₁⟩ := hmatch true B₁ A₁ hB₁ hA₁
    (fun r ↦ mkQuadGraph_m₁_B r) (fun u h1 h2 ↦ mkQuadGraph_m₁_none h1 h2)
  obtain ⟨A₂', hA₂', hm₂⟩ := hmatch false B₂ A₂ hB₂ hA₂
    (fun r ↦ mkQuadGraph_m₂_B r) (fun u h1 h2 ↦ mkQuadGraph_m₂_none h1 h2)
  refine ⟨A₁', hA₁', A₂', hA₂', ?_⟩
  have hnone_of_match : ∀ (c : Bool) {d : ℕ} (B A A' : Fin d → Fin n),
      IsTopSet B → A ∈ lowerSeqs B → A' ∈ lowerSeqs B →
      (∀ r, G.edgeColor c (A r) = some (B r)) →
      (∀ r, G.edgeColor c (B r) = some (A r)) →
      (∀ u, (∀ r, A r ≠ u) → (∀ r, B r ≠ u) → G.edgeColor c u = none) →
      (∀ r, G'.edgeColor c (B r) = some (A' r)) →
      (∀ u, G'.edgeColor c u ≠ none ↔ (∃ r, A' r = u) ∨ (∃ r, B r = u)) := by
    intro c d B A A' hB hA hA' hmA hmB hmNone hmB'
    have hinjA : Function.Injective A' := (mem_lowerSeqs.mp hA').1
    have hinjB : Function.Injective B := (isTopSet_iff.mp hB).1.injective
    have hdisj : Disjoint (image A' univ) (image B univ) := by
      rw [Finset.disjoint_iff_ne]
      intro _ h₁ _ h₂
      simp only [mem_image, mem_univ, true_and] at h₁ h₂
      obtain ⟨r₁, rfl⟩ := h₁
      obtain ⟨r₂, rfl⟩ := h₂
      exact seqDisjoint_iff.mp (mem_lowerSeqs.mp hA').2.1 r₁ r₂
    have hsub : image A' univ ∪ image B univ ⊆ univ.filter (fun u ↦ G'.edgeColor c u ≠ none) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image] at hu ⊢
      rcases hu with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
      · rw [G'.sym c (hmB' r)]; simp
      · rw [hmB' r]; simp
    have hcard_sub : #(image A' univ ∪ image B univ) = 2 * d := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinjA,
        card_image_of_injective _ hinjB, card_univ, Fintype.card_fin]
      omega
    have hcard_orig : #(univ.filter fun u ↦ G.edgeColor c u ≠ none) = 2 * d := by
      have heq_set : (univ.filter fun u ↦ G.edgeColor c u ≠ none) =
          image A univ ∪ image B univ := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
        constructor
        · intro hu
          by_contra hnot
          push Not at hnot
          exact hu (hmNone u (fun r h ↦ hnot.1 r h) (fun r h ↦ hnot.2 r h))
        · rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩)
          · rw [hmA r]; simp
          · rw [hmB r]; simp
      have hdisj_orig : Disjoint (image A univ) (image B univ) := by
        rw [Finset.disjoint_iff_ne]
        intro _ h₁ _ h₂
        simp only [mem_image, mem_univ, true_and] at h₁ h₂
        obtain ⟨r₁, rfl⟩ := h₁
        obtain ⟨r₂, rfl⟩ := h₂
        exact seqDisjoint_iff.mp (mem_lowerSeqs.mp hA).2.1 r₁ r₂
      rw [heq_set, card_union_of_disjoint hdisj_orig,
        card_image_of_injective _ (mem_lowerSeqs.mp hA).1,
        card_image_of_injective _ hinjB, card_univ, Fintype.card_fin]
      omega
    have hcard_G' : #(univ.filter fun u ↦ G'.edgeColor c u ≠ none) =
        #(univ.filter fun u ↦ G.edgeColor c u ≠ none) := by
      refine Finset.card_bij (fun u _ ↦ π.symm u) (fun u hu ↦ ?_)
        (fun u₁ _ u₂ _ h ↦ π.symm.injective h) (fun v hv ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hu ⊢
        rw [QuadGraph.map_edgeColor] at hu
        intro hnone; apply hu; simp [hnone]
      · simp only [mem_filter, mem_univ, true_and] at hv
        refine ⟨π v, mem_filter.mpr ⟨mem_univ _, ?_⟩, π.symm_apply_apply v⟩
        rw [QuadGraph.map_edgeColor, π.symm_apply_apply]
        intro h; exact hv (Option.map_eq_none_iff.mp h)
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u
    have := Finset.ext_iff.mp hEq u
    simpa [mem_filter, mem_univ, true_and, mem_union, mem_image] using this.symm
  have hnone₁ := hnone_of_match true B₁ A₁ A₁' hB₁ hA₁ hA₁'
    (fun r ↦ mkQuadGraph_m₁_A r) (fun r ↦ mkQuadGraph_m₁_B r)
    (fun u h1 h2 ↦ mkQuadGraph_m₁_none h1 h2) hm₁
  have hnone₂ := hnone_of_match false B₂ A₂ A₂' hB₂ hA₂ hA₂'
    (fun r ↦ mkQuadGraph_m₂_A r) (fun r ↦ mkQuadGraph_m₂_B r)
    (fun u h1 h2 ↦ mkQuadGraph_m₂_none h1 h2) hm₂
  apply QuadGraph.ext
  · funext u
    by_cases huB : ∃ r, B₁ r = u
    · obtain ⟨r, rfl⟩ := huB
      change G'.edgeColor true (B₁ r) = (mkQuadGraph A₁' B₁ A₂' B₂ _ _ _ _ _ _).m₁ (B₁ r)
      rw [hm₁ r, mkQuadGraph_m₁_B r]
    · by_cases huA : ∃ r, A₁' r = u
      · obtain ⟨r, rfl⟩ := huA
        change G'.edgeColor true (A₁' r) = (mkQuadGraph A₁' B₁ A₂' B₂ _ _ _ _ _ _).m₁ (A₁' r)
        rw [G'.sym true (hm₁ r), mkQuadGraph_m₁_A r]
      · have h1 : G'.edgeColor true u = none := by
          by_contra hne
          rcases (hnone₁ u).mp hne with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact huA ⟨r, hr⟩
          · exact huB ⟨r, hr⟩
        change G'.edgeColor true u = (mkQuadGraph A₁' B₁ A₂' B₂ _ _ _ _ _ _).m₁ u
        rw [h1, mkQuadGraph_m₁_none (fun r h ↦ huA ⟨r, h⟩) (fun r h ↦ huB ⟨r, h⟩)]
  · funext u
    by_cases huB : ∃ r, B₂ r = u
    · obtain ⟨r, rfl⟩ := huB
      change G'.edgeColor false (B₂ r) = (mkQuadGraph A₁' B₁ A₂' B₂ _ _ _ _ _ _).m₂ (B₂ r)
      rw [hm₂ r, mkQuadGraph_m₂_B r]
    · by_cases huA : ∃ r, A₂' r = u
      · obtain ⟨r, rfl⟩ := huA
        change G'.edgeColor false (A₂' r) = (mkQuadGraph A₁' B₁ A₂' B₂ _ _ _ _ _ _).m₂ (A₂' r)
        rw [G'.sym false (hm₂ r), mkQuadGraph_m₂_A r]
      · have h2 : G'.edgeColor false u = none := by
          by_contra hne
          rcases (hnone₂ u).mp hne with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact huA ⟨r, hr⟩
          · exact huB ⟨r, hr⟩
        change G'.edgeColor false u = (mkQuadGraph A₁' B₁ A₂' B₂ _ _ _ _ _ _).m₂ u
        rw [h2, mkQuadGraph_m₂_none (fun r h ↦ huA ⟨r, h⟩) (fun r h ↦ huB ⟨r, h⟩)]

/-- Greedily follows an alternating path from `u` starting with color `c` for up to `k` steps,
stopping at a dead end or a previously seen vertex. -/
@[expose] def walkDir (G : QuadGraph n) (seen : Finset (Fin n)) (u : Fin n) (c : Bool) :
    ℕ → List (Fin n)
  | 0 => [u]
  | k + 1 =>
    match G.edgeColor c u with
    | none => [u]
    | some v => if v ∈ seen then [u] else u :: walkDir G (insert u seen) v (!c) k

theorem walkDir_head {G : QuadGraph n} {seen : Finset (Fin n)} {u : Fin n} {c : Bool}
    {k : ℕ} : (walkDir G seen u c k).head? = some u := by
  cases k with
  | zero => rfl
  | succ k =>
    dsimp only [walkDir]
    cases G.edgeColor c u with
    | none => rfl
    | some v => dsimp; split_ifs <;> rfl

theorem walkDir_nonempty {G : QuadGraph n} {seen : Finset (Fin n)} {u : Fin n} {c : Bool}
    {k : ℕ} : walkDir G seen u c k ≠ [] := by
  cases k with
  | zero => simp [walkDir]
  | succ k =>
    dsimp only [walkDir]
    cases G.edgeColor c u with
    | none => simp
    | some v => dsimp; split_ifs <;> simp

theorem walkDir_disjoint_seen {G : QuadGraph n} :
    ∀ (k : ℕ) (seen : Finset (Fin n)) (u : Fin n) (c : Bool),
      u ∉ seen → ∀ w ∈ walkDir G seen u c k, w ∉ seen := by
  intro k
  induction k with
  | zero =>
    intro seen u c hu w hw
    simp only [walkDir, List.mem_singleton] at hw
    rwa [hw]
  | succ k ih =>
    intro seen u c hu w hw
    dsimp only [walkDir] at hw
    cases hcol : G.edgeColor c u with
    | none =>
      simp only [hcol] at hw
      simp only [List.mem_singleton] at hw
      rwa [hw]
    | some v =>
      simp only [hcol] at hw
      split_ifs at hw with hv
      · simp only [List.mem_singleton] at hw
        rwa [hw]
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hu
        · exact fun hmem ↦ ih (insert u seen) v (!c) (by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun h ↦ G.irrefl c u (h ▸ hcol), hv⟩) w hw' (by simp [hmem])

theorem walkDir_nodup {G : QuadGraph n} :
    ∀ (k : ℕ) (seen : Finset (Fin n)) (u : Fin n) (c : Bool),
      u ∉ seen → (walkDir G seen u c k).Nodup := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [walkDir]
  | succ k ih =>
    intro seen u c hu
    dsimp only [walkDir]
    cases hcol : G.edgeColor c u with
    | none => simp only [List.nodup_singleton]
    | some v =>
      simp only
      split_ifs with hv
      · simp
      · have hv' : v ∉ insert u seen := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ G.irrefl c u (h ▸ hcol), hv⟩
        rw [List.nodup_cons]
        exact ⟨fun hmem ↦ walkDir_disjoint_seen k (insert u seen) v (!c) hv' u hmem
            (Finset.mem_insert_self u seen),
          ih (insert u seen) v (!c) hv'⟩

theorem walkDir_edges {G : QuadGraph n} :
    ∀ (k : ℕ) (seen : Finset (Fin n)) (u : Fin n) (c : Bool) (i : ℕ)
      (hi : i + 1 < (walkDir G seen u c k).length),
      G.edgeColor (if i % 2 = 0 then c else !c) (walkDir G seen u c k)[i] =
        some (walkDir G seen u c k)[i + 1] := by
  intro k
  induction k with
  | zero => intro _ _ _ i hi; simp [walkDir] at hi
  | succ k ih =>
    intro seen u c i hi
    dsimp only [walkDir] at hi ⊢
    rcases Option.eq_none_or_eq_some (G.edgeColor c u) with hcol | ⟨v, hcol⟩
    · simp only [hcol, List.length_singleton] at hi; omega
    · simp only [hcol] at hi ⊢
      by_cases hv : v ∈ seen
      · simp only [hv, ↓reduceIte, List.length_singleton] at hi; omega
      · simp only [hv, ↓reduceIte] at hi ⊢
        cases i with
        | zero =>
          simp only [Nat.zero_mod, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ]
          have hhead := walkDir_head (G := G) (seen := insert u seen) (u := v) (c := !c) (k := k)
          have hne := walkDir_nonempty (G := G) (seen := insert u seen) (u := v) (c := !c) (k := k)
          rw [List.head?_eq_some_iff] at hhead
          obtain ⟨t, ht⟩ := hhead
          have h0 : (walkDir G (insert u seen) v (!c) k)[0]'(
              List.length_pos_of_ne_nil hne) = v := by simp [ht]
          rw [h0]; exact hcol
        | succ i' =>
          simp only [List.getElem_cons_succ]
          have hi' : i' + 1 < (walkDir G (insert u seen) v (!c) k).length := by
            simp only [List.length_cons] at hi; omega
          have he := ih (insert u seen) v (!c) i' hi'
          have hmod : (if (i' + 1) % 2 = 0 then c else !c) =
              (if i' % 2 = 0 then !c else !(!c)) := by
            rcases Nat.mod_two_eq_zero_or_one i' with hm | hm <;>
              rcases Bool.dichotomy c with rfl | rfl <;> simp [hm, Nat.add_mod]
          rwa [hmod]

theorem walkDir_length_le {G : QuadGraph n} (k : ℕ) (seen : Finset (Fin n))
    (u : Fin n) (c : Bool) (hu : u ∉ seen) :
    (walkDir G seen u c k).length + seen.card ≤ n := by
  have hnd := @walkDir_nodup n G k seen u c hu
  have hsub : (walkDir G seen u c k).toFinset ⊆ univ \ seen := by
    intro w hw
    simp only [mem_sdiff, mem_univ, true_and]
    exact walkDir_disjoint_seen k seen u c hu w (List.mem_toFinset.mp hw)
  have hcard := Finset.card_le_card hsub
  have hseen : seen.card ≤ n := (Finset.card_le_univ seen).trans (by simp)
  rw [List.toFinset_card_of_nodup hnd, Finset.card_sdiff_of_subset (Finset.subset_univ seen),
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem walkDir_last_stopped {G : QuadGraph n} :
    ∀ (k : ℕ) (seen : Finset (Fin n)) (u : Fin n) (c : Bool),
      u ∉ seen → n ≤ k + seen.card →
      let W := walkDir G seen u c k
      let c_last := if (W.length - 1) % 2 = 0 then c else !c
      ∀ z, G.edgeColor c_last
          (W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
            Nat.one_pos)) =
        some z → z ∈ seen ∨ z ∈ W := by
  intro k
  induction k with
  | zero =>
    intro seen u c hu hnk W c_last z hz
    exfalso
    have hle : 1 + seen.card ≤ n := by
      have := @walkDir_length_le n G 0 seen u c hu
      simpa [walkDir] using this
    omega
  | succ k ih =>
    intro seen u c hu hnk W c_last z hz
    dsimp only [W, walkDir] at hz ⊢
    cases hcol : G.edgeColor c u with
    | none =>
      simp only [hcol] at hz ⊢
      have hlen : [u].length - 1 = 0 := rfl
      simp only [c_last, W, walkDir, hcol] at hz
      have h0 : ([u].length - 1) % 2 = 0 := rfl
      simp only [h0, ↓reduceIte, List.getElem_singleton] at hz
      rw [hcol] at hz; cases hz
    | some v =>
      simp only [hcol] at hz ⊢
      split_ifs at hz with hv
      · have h0 : ([u].length - 1) % 2 = 0 := rfl
        simp only [c_last, W, walkDir, hcol, hv, ↓reduceIte, List.length_singleton,
          Nat.sub_self, Nat.zero_mod, List.getElem_singleton] at hz
        left; exact Option.some.inj hz ▸ hv
      · have hne := walkDir_nonempty (G := G) (seen := insert u seen) (u := v) (c := !c) (k := k)
        have hlen_pos : 0 < (walkDir G (insert u seen) v (!c) k).length :=
          List.length_pos_of_ne_nil hne
        have hcard : (insert u seen).card = seen.card + 1 := Finset.card_insert_of_notMem hu
        have hv' : v ∉ insert u seen := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ G.irrefl c u (h ▸ hcol), hv⟩
        have ih' := ih (insert u seen) v (!c) hv' (by omega)
        have hlast_eq :
            (u :: walkDir G (insert u seen) v (!c) k)[
              (u :: walkDir G (insert u seen) v (!c) k).length - 1]'(by simp) =
            (walkDir G (insert u seen) v (!c) k)[
              (walkDir G (insert u seen) v (!c) k).length - 1]'(
                Nat.sub_lt hlen_pos Nat.one_pos) := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          have hget : ∀ (l : List (Fin n)) (hl : 0 < l.length),
              (u :: l)[l.length]'(by simp) = l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos) :=
            fun l hl ↦ by cases l with | nil => simp at hl | cons a t => simp
          exact hget _ hlen_pos
        have hc_eq : (if ((u :: walkDir G (insert u seen) v (!c) k).length - 1) % 2 = 0
            then c else !c) =
            (if ((walkDir G (insert u seen) v (!c) k).length - 1) % 2 = 0
            then !c else !(!c)) := by
          have h1 : (u :: walkDir G (insert u seen) v (!c) k).length - 1 =
              ((walkDir G (insert u seen) v (!c) k).length - 1) + 1 := by
            simp only [List.length_cons]; omega
          rw [h1]
          rw [Nat.add_mod]
          rcases Nat.mod_two_eq_zero_or_one ((walkDir G (insert u seen) v (!c) k).length - 1) with
            hm | hm <;> rw [hm] <;> rcases Bool.dichotomy c with rfl | rfl <;> simp
        simp only [c_last, W, walkDir, hcol, hv, ↓reduceIte] at hz
        rw [hlast_eq, hc_eq] at hz
        rcases ih' z hz with hz_ins | hz_w
        · rcases Finset.mem_insert.mp hz_ins with rfl | hz_s
          · right; simp [hv]
          · left; exact hz_s
        · right; simp [hv, hz_w]

theorem walkDir_cycle_only_start {G : QuadGraph n} {M : Fin n} {c : Bool}
    (W : List (Fin n)) (hW : W = walkDir G ∅ M c n) :
    let c_last := if (W.length - 1) % 2 = 0 then c else !c
    ∀ z, G.edgeColor c_last
        (W[W.length - 1]'(hW ▸ Nat.sub_lt (List.length_pos_of_ne_nil (walkDir_nonempty (G := G)))
          Nat.one_pos)) =
      some z → z = M := by
  intro c_last z hz
  have hnd : W.Nodup := hW ▸ walkDir_nodup n ∅ M c (by simp)
  have hedge : ∀ i, (hi : i + 1 < W.length) →
      G.edgeColor (if i % 2 = 0 then c else !c) W[i] = some W[i + 1] :=
    fun i hi ↦ hW ▸ walkDir_edges n ∅ M c i (hW ▸ hi)
  have hstopped := walkDir_last_stopped (G := G) n ∅ M c (by simp) (by simp) z
    (by subst hW; exact hz)
  rw [← hW] at hstopped
  rcases hstopped with h_empty | hz_mem
  · simp at h_empty
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz_mem
    by_contra hj0
    have hj_pos : 0 < j := by
      by_contra h0
      have hjz : j = 0 := by omega
      apply hj0
      have hhead := walkDir_head (G := G) (seen := ∅) (u := M) (c := c) (k := n)
      rw [← hW, List.head?_eq_some_iff] at hhead
      obtain ⟨t, ht⟩ := hhead
      have hW0 : W[0]'(by omega) = M := by simp [ht]
      rw [← hW0]; congr 1
    have hlen2 : 2 ≤ W.length := by omega
    have hj_ne_last : j ≠ W.length - 1 := by
      intro hlast
      have h1 : W[j] = W[W.length - 1] := by congr 1
      rw [h1] at hz
      exact G.irrefl c_last _ hz
    have hc_at_j : c_last = (if j % 2 = 0 then c else !c) ∨
        c_last = (if (j - 1) % 2 = 0 then c else !c) := by
      rcases Nat.mod_two_eq_zero_or_one j with hm1 | hm1 <;>
      rcases Nat.mod_two_eq_zero_or_one (W.length - 1) with hm2 | hm2 <;>
      rcases Bool.dichotomy c with rfl | rfl <;> simp [c_last, hm1, hm2] <;> omega
    rcases hc_at_j with hc1 | hc2
    · have hj1 : j + 1 < W.length := by omega
      have h1 := hedge j hj1
      rw [← hc1] at h1
      have h2 := G.sym c_last hz
      have heq := h1.symm.trans h2
      have hlast_eq : W.length - 1 = j + 1 := hnd.getElem_inj_iff.mp (Option.some.inj heq).symm
      have hmod1 : (W.length - 1) % 2 = j % 2 := by
        rcases Bool.dichotomy c with rfl | rfl <;> simp [c_last] at hc1 <;> omega
      omega
    · have h1 := G.sym _ (hedge (j - 1) (by omega))
      rw [← hc2] at h1
      have hvs : W[j - 1 + 1] = W[j] := by congr 1; omega
      rw [hvs] at h1
      have h2 := G.sym c_last hz
      have heq := h1.symm.trans h2
      have hlast_eq : W.length - 1 = j - 1 := hnd.getElem_inj_iff.mp (Option.some.inj heq).symm
      omega

/-- Recursively splits an odd-length alternating interval at its maximum vertex until reaching a
valid even-length path or length-1 witness. -/
@[expose] noncomputable def splitInterval (G : QuadGraph n)
    (W : List (Fin n)) (c₀ : Bool) : List (Fin n) × Bool :=
  if h : W.length ≤ 1 ∨ Even W.length then (W, c₀)
  else
    have hne : W.toFinset.Nonempty := by
      rw [List.toFinset_nonempty_iff]
      intro hnil; simp [hnil] at h
    let M := W.toFinset.max' hne
    let k := W.idxOf M
    let W₁ := W.take k
    let W₂ := W.drop (k + 1)
    have hk_lt : k < W.length :=
      List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.max'_mem _ hne))
    if hk0 : k = 0 then (W.drop 1, !c₀)
    else if hklast : k = W.length - 1 then (W.take (W.length - 1), c₀)
    else
      have hlen2 : 2 ≤ W.length := by
        by_contra hlt; exact h (Or.inl (by omega))
      have hW₁_len : W₁.length < W.length := by simp [W₁, List.length_take]; omega
      have hW₂_len : W₂.length < W.length := by simp [W₂, List.length_drop]; omega
      let has1₁ := ∃ v ∈ W₁, G.inDeg v = 1
      let has1₂ := ∃ v ∈ W₂, G.inDeg v = 1
      have hne₁ : W₁.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]
        intro hnil
        have hW₁_pos : 0 < min k W.length := by omega
        have : 0 < W₁.length := by simpa [W₁, List.length_take] using hW₁_pos
        simp [hnil] at this
      have hne₂ : W₂.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]
        intro hnil
        have hW₂_pos : 0 < W.length - (k + 1) := by omega
        have : 0 < W₂.length := by simpa [W₂, List.length_drop] using hW₂_pos
        simp [hnil] at this
      let chooseLeft :=
        if has1₁ ∧ has1₂ then W₂.toFinset.max' hne₂ < W₁.toFinset.max' hne₁
        else has1₁
      let c₂ := if (k + 1) % 2 = 0 then c₀ else !c₀
      if Even k then
        if chooseLeft then (W₁, c₀) else (W₂, c₂)
      else
        if chooseLeft then splitInterval G W₁ c₀
        else splitInterval G W₂ c₂
termination_by W.length

/-- Constructs the initial alternating interval containing the maximum in-degree-1 vertex. -/
@[expose] noncomputable def initInterval (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    List (Fin n) × Bool :=
  let M := compMax G hex
  let f := walkDir G ∅ M true n
  let c_last := if (f.length - 1) % 2 = 0 then true else false
  let hlen_pos : 0 < f.length := List.length_pos_of_ne_nil (walkDir_nonempty (G := G))
  if (G.edgeColor c_last (f[f.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos))).isSome then
    (f.tail, false)
  else
    let b := walkDir G ∅ M false n
    let c_start := if b.tail.length % 2 = 0 then true else false
    (b.tail.reverse ++ f, c_start)

/-- Finds an odd-length alternating interval around the maximum in-degree-1 vertex in `G`. -/
@[expose] noncomputable def findOddInterval (G : QuadGraph n) (hex : ∃ u, G.inDeg u = 1) :
    List (Fin n) × Bool :=
  let I₀ := initInterval G hex
  splitInterval G I₀.1 I₀.2

theorem inDeg_map_of_notMem {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀)
    {u : Fin n} (hu : u ∉ vs) :
    (G.map (revPerm vs hpath.1)).inDeg u = G.inDeg u := by
  let π := revPerm vs hpath.1
  have hsymm : π.symm = π := rfl
  dsimp only [QuadGraph.inDeg]
  have hm1 : (G.map π).m₁ u = (G.m₁ u).map π := by
    simp only [QuadGraph.map, hsymm]
    dsimp only [π]
    rw [revPerm_apply_notMem hpath.1 hu]
  have hm2 : (G.map π).m₂ u = (G.m₂ u).map π := by
    simp only [QuadGraph.map, hsymm]
    dsimp only [π]
    rw [revPerm_apply_notMem hpath.1 hu]
  have hlt_c : ∀ c w, G.edgeColor c u = some w → (π w < u ↔ w < u) := by
    intro c w hw
    by_cases hwv : w ∈ vs
    · have hcol' : G.edgeColor c w = some u := G.sym c hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwv
      rcases edgeColor_mem_vs_of_isAltPath hpath heven hend hi hcol' with
        hu_mem | ⟨_, hi_end, _, h0, h1⟩
      · exact absurd hu_mem hu
      · have hlen := hpath.2.1
        have hπw_lt : π vs[i] < u := by
          rw [revPerm_apply_getElem hpath.1 hi]
          rcases hi_end with rfl | rfl
          · simp only [Nat.sub_zero]; exact h1
          · simp only [Nat.sub_self]; exact h0
        have hw_lt : vs[i] < u := by rcases hi_end with rfl | rfl <;> assumption
        simp [hπw_lt, hw_lt]
    · rw [revPerm_apply_notMem hpath.1 hwv]
  rw [hm1, hm2]
  cases h1 : G.m₁ u with
  | none =>
    cases h2 : G.m₂ u with
    | none => rfl
    | some w =>
      have hw := hlt_c false w h2
      simp [hw]
  | some w₁ =>
    have hw₁ := hlt_c true w₁ h1
    cases h2 : G.m₂ u with
    | none => simp [hw₁]
    | some w₂ =>
      have hw₂ := hlt_c false w₂ h2
      simp [hw₁, hw₂]

theorem walkDir_eq_of_path {G : QuadGraph n} :
    ∀ (k : ℕ) (seen : Finset (Fin n)) (P : List (Fin n)) (c : Bool)
      (hne : P ≠ []), P.Nodup → P.length ≤ k + 1 →
      (∀ i : ℕ, (hi : i + 1 < P.length) →
        P[i + 1] ∉ seen ∧ G.edgeColor (if i % 2 = 0 then c else !c) P[i] = some P[i + 1]) →
      (let c_last := if (P.length - 1) % 2 = 0 then c else !c
       ∀ v, G.edgeColor c_last
           (P[P.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) =
         some v → v ∈ seen ∨ ∃ (j : ℕ) (hj : j < P.length - 1), P[j]'(by omega) = v) →
      walkDir G seen (P[0]'(List.length_pos_of_ne_nil hne)) c k = P := by
  intro k
  induction k with
  | zero =>
    intro seen P c hne _ hlen _ _
    cases P with
    | nil => exact absurd rfl hne
    | cons u t =>
      simp only [List.length_cons] at hlen
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht; rfl
  | succ k ih =>
    intro seen P c hne hnd hlen hedge hstop
    cases P with
    | nil => exact absurd rfl hne
    | cons u t =>
      cases t with
      | nil =>
        dsimp only [walkDir]
        simp only [List.getElem_cons_zero]
        have hstop0 := hstop
        simp only [List.length_singleton, Nat.sub_self, List.getElem_singleton] at hstop0
        cases hcol : G.edgeColor c u with
        | none => simp
        | some v =>
          rcases hstop0 v hcol with hv | ⟨j, hj, _⟩
          · simp [hv]
          · omega
      | cons w t' =>
        dsimp only [walkDir]
        have h0 := hedge 0 (by simp)
        simp only [show (0 : ℕ) % 2 = 0 from rfl, ↓reduceIte, List.getElem_cons_zero,
          List.getElem_cons_succ] at h0
        simp only [List.getElem_cons_zero]
        rw [h0.2]
        simp only [h0.1, ↓reduceIte]
        congr 1
        refine ih (insert u seen) (w :: t') (!c) (by simp) (List.nodup_cons.mp hnd).2
          (by simp only [List.length_cons] at hlen ⊢; omega) ?_ ?_
        · intro i hi
          have hi' : (i + 1) + 1 < (u :: w :: t').length := by simp at hi ⊢; omega
          have h1 := hedge (i + 1) hi'
          simp only [List.getElem_cons_succ] at h1
          have hmod : (if (i + 1) % 2 = 0 then c else !c) =
              (if i % 2 = 0 then !c else !(!c)) := by
            rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;>
              rcases Bool.dichotomy c with rfl | rfl <;> simp [hm, Nat.add_mod]
          rw [← hmod]
          refine ⟨?_, h1.2⟩
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun heq ↦ (List.nodup_cons.mp hnd).1 ?_, h1.1⟩
          rw [← heq]
          exact List.getElem_mem (by simp at hi ⊢; omega)
        · dsimp only
          intro z hv
          have hstop' := hstop z
          simp only [List.length_cons, Nat.add_sub_cancel] at hstop' hv
          have hlast_eq : (u :: w :: t')[t'.length + 1] = (w :: t')[t'.length] := by simp
          have hc_eq : (if (t'.length + 1) % 2 = 0 then c else !c) =
              (if t'.length % 2 = 0 then !c else !(!c)) := by
            rcases Nat.mod_two_eq_zero_or_one t'.length with hm | hm <;>
              rcases Bool.dichotomy c with rfl | rfl <;> simp [hm, Nat.add_mod]
          rw [hlast_eq, hc_eq, hv] at hstop'
          rcases hstop' rfl with hmem | ⟨j, hj, hj_eq⟩
          · left; exact Finset.mem_insert_of_mem hmem
          · cases j with
            | zero =>
              left; simp only [List.getElem_cons_zero] at hj_eq
              rw [← hj_eq]; exact Finset.mem_insert_self u seen
            | succ j' =>
              right; exact ⟨j', by simp at hj ⊢; omega, by simpa using hj_eq⟩

theorem splitInterval_spec (G : QuadGraph n) :
    ∀ (L : ℕ) (W : List (Fin n)) (c₀ : Bool),
      W.length = L → 2 ≤ L → W.Nodup →
      (∀ i : ℕ, (hi : i + 1 < W.length) →
        G.edgeColor (if i % 2 = 0 then c₀ else !c₀) W[i] = some W[i + 1]) →
      (Even L → EndLtStrong G W c₀) →
      (Odd L → EndLtOdd G W c₀ ∧ ∃ v ∈ W, G.inDeg v = 1) →
      let (vs, c) := splitInterval G W c₀
      IsAltPath G vs c ∧ Even vs.length ∧ EndLtStrong G vs c ∧ ∃ pfx sfx, W = pfx ++ vs ++ sfx := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro W c₀ hlen hL2 hnd hedge heven_hyp hodd_hyp
    by_cases hLeven : Even L
    · have hcond : W.length ≤ 1 ∨ Even W.length := Or.inr (by rwa [hlen])
      rw [splitInterval]
      simp only [hcond, ↓reduceDIte]
      exact ⟨⟨hnd, by omega, hedge⟩, by rwa [hlen], heven_hyp hLeven, [], [], by simp⟩
    · have hLodd : Odd L := Nat.not_even_iff_odd.mp hLeven
      have hcond : ¬(W.length ≤ 1 ∨ Even W.length) := by
        intro h; rcases h with h1 | h2
        · omega
        · exact hLeven (hlen ▸ h2)
      obtain ⟨hend, hex⟩ := hodd_hyp hLodd
      have hL1 : 1 ≤ W.length := by omega
      have hne : W.toFinset.Nonempty := ⟨W[0], List.mem_toFinset.mpr (List.getElem_mem hL1)⟩
      let M := W.toFinset.max' hne
      let k := W.idxOf M
      have hM_mem : M ∈ W := List.mem_toFinset.mp (Finset.max'_mem _ hne)
      have hk_lt : k < W.length := List.idxOf_lt_length_iff.mpr hM_mem
      have hk_eq : W[k] = M := List.getElem_idxOf hk_lt
      have hM_ge : ∀ u ∈ W, u ≤ M := fun u hu ↦ Finset.le_max' _ u (List.mem_toFinset.mpr hu)
      have hM_lt : ∀ i : ℕ, (hi : i < W.length) → i ≠ k → W[i] < M := fun i hi hne_ik ↦
        lt_of_le_of_ne (hM_ge _ (List.getElem_mem hi))
          (by rw [← hk_eq]; exact hnd.getElem_inj_iff.ne.mpr hne_ik)
      have hL3 : 3 ≤ L := by obtain ⟨m, hm⟩ := hLodd; omega
      rw [splitInterval]
      simp only [hcond, ↓reduceDIte]
      by_cases hk0 : k = 0
      · have hk0' : W.idxOf (W.toFinset.max' hne) = 0 := hk0
        simp only [hk0', ↓reduceDIte]
        let W' := W.drop 1
        have hW'_len : W'.length = L - 1 := by simp [W', hlen]
        have hW'_even : Even W'.length := by obtain ⟨m, hm⟩ := hLodd; exact ⟨m, by omega⟩
        refine ⟨⟨hnd.drop, by simp only [List.length_drop]; omega, ?_⟩,
          hW'_even, ?_, [W[0]], [], ?_⟩
        · intro i hi
          have hi' : i + 1 < W'.length := hi
          have hget : ∀ j (hj : j < W'.length), W'[j] = W[1 + j]'(by simp [W'] at hj; omega) :=
            fun j hj ↦ List.getElem_drop
          change G.edgeColor (if i % 2 = 0 then !c₀ else !(!c₀)) W'[i] = some W'[i + 1]
          rw [hget i (by omega), hget (i + 1) hi']
          have hcol := hedge (1 + i) (by simp [W'] at hi'; omega)
          have hmod : (if (1 + i) % 2 = 0 then c₀ else !c₀) =
              (if i % 2 = 0 then !c₀ else !(!c₀)) := by
            rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;>
              rcases Bool.dichotomy c₀ with rfl | rfl <;> simp [hm, Nat.add_mod]
          rwa [← hmod]
        · intro h2
          have hW0_eq : W'[0] = W[1] := List.getElem_drop
          have hWlast_eq : W'[W'.length - 1] = W[W.length - 1] := by
            simp only [W', List.getElem_drop, List.length_drop]; congr 1; omega
          have hM_eq0 : M = W[0] := by rw [← hk_eq]; congr 1
          have hM_gt_all : ∀ u ∈ W', u < M := fun u hu ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
            rw [List.getElem_drop]; exact hM_lt (1 + j) (by simp [W'] at hj; omega) (by omega)
          constructor
          · intro z hz
            change G.edgeColor (!(!c₀)) W'[0] = some z at hz
            simp only [Bool.not_not] at hz
            rw [hW0_eq] at hz
            have h01 := G.sym _ (hedge 0 (by omega))
            simp only [Nat.zero_mod, ↓reduceIte] at h01
            have hW01 : W[0 + 1] = W[1] := rfl
            rw [hW01, hz] at h01
            have hzM : z = M := (Option.some.inj h01).trans hM_eq0.symm
            subst hzM
            exact ⟨fun hmem ↦ (hM_gt_all M hmem).false, hM_gt_all⟩
          · intro z hz
            change G.edgeColor (!(!c₀)) W'[W'.length - 1] = some z at hz
            simp only [Bool.not_not] at hz
            rw [hWlast_eq] at hz
            have hz_lt := (hend hL1).2 z hz
            exact ⟨fun hmem ↦ hz_lt.1 (List.mem_of_mem_drop hmem),
              fun u hu ↦ hz_lt.2 u (List.mem_of_mem_drop hu)⟩
        · cases W with
          | nil => simp at hlen; omega
          | cons a t => simp
      · have hk0' : W.idxOf (W.toFinset.max' hne) ≠ 0 := hk0
        simp only [hk0', ↓reduceDIte]
        by_cases hklast : k = W.length - 1
        · have hklast' : W.idxOf (W.toFinset.max' hne) = W.length - 1 := hklast
          simp only [hklast', ↓reduceDIte]
          let W' := W.take (W.length - 1)
          have hW'_len : W'.length = L - 1 := by simp [W', hlen]
          have hW'_even : Even W'.length := by obtain ⟨m, hm⟩ := hLodd; exact ⟨m, by omega⟩
          refine ⟨⟨hnd.take,
            by simp only [List.length_take]; rw [min_eq_left (by omega)]; omega, ?_⟩,
            hW'_even,
            ?_, [], [W[W.length - 1]], ?_⟩
          · intro i hi
            have hi' : i + 1 < W'.length := hi
            have hget : ∀ j (hj : j < W'.length), W'[j] = W[j]'(by simp [W'] at hj; omega) :=
              fun j hj ↦ List.getElem_take
            change G.edgeColor (if i % 2 = 0 then c₀ else !c₀) W'[i] = some W'[i + 1]
            rw [hget i (by omega), hget (i + 1) hi']
            exact hedge i (by simp [W'] at hi'; omega)
          · intro h2
            have hW0_eq : W'[0] = W[0] := List.getElem_take
            have hWlast_eq : W'[W'.length - 1] = W[W.length - 2] := by
              simp only [W', List.getElem_take, List.length_take]; congr 1; omega
            have hM_eq_last : M = W[W.length - 1] := by rw [← hk_eq]; congr 1
            have hM_gt_all : ∀ u ∈ W', u < M := fun u hu ↦ by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
              rw [List.getElem_take]
              exact hM_lt j (by simp [W'] at hj; omega) (by omega)
            constructor
            · intro z hz
              change G.edgeColor (!c₀) W'[0] = some z at hz
              rw [hW0_eq] at hz
              have hz_lt := (hend hL1).1 z hz
              exact ⟨fun hmem ↦ hz_lt.1 (List.mem_of_mem_take hmem),
                fun u hu ↦ hz_lt.2 u (List.mem_of_mem_take hu)⟩
            · intro z hz
              change G.edgeColor (!c₀) W'[W'.length - 1] = some z at hz
              rw [hWlast_eq] at hz
              have he := hedge (W.length - 2) (by omega)
              have hmod : (W.length - 2) % 2 = 1 := by obtain ⟨m, hm⟩ := hLodd; omega
              simp only [hmod, one_ne_zero, ↓reduceIte] at he
              have hvs_eq : W[W.length - 2 + 1] = W[W.length - 1] := by congr 1; omega
              rw [hvs_eq, hz] at he
              have hzM : z = M := (Option.some.inj he).trans hM_eq_last.symm
              subst hzM
              exact ⟨fun hmem ↦ (hM_gt_all M hmem).false, hM_gt_all⟩
          · conv_lhs => rw [← List.take_append_drop (W.length - 1) W]
            congr 1
            rw [List.drop_eq_getElem_cons (by omega)]
            simp [List.drop_eq_nil_iff.mpr (by omega : W.length ≤ W.length - 1 + 1)]
        · have hklast' : W.idxOf (W.toFinset.max' hne) ≠ W.length - 1 := hklast
          simp only [hklast', ↓reduceDIte]
          let W₁ := W.take k
          let W₂ := W.drop (k + 1)
          let c₂ := if (k + 1) % 2 = 0 then c₀ else !c₀
          have hk_pos : 0 < k := by omega
          have hk_lt1 : k + 1 < W.length := by omega
          have hW₁_len : W₁.length = k := by simp [W₁]; omega
          have hW₂_len : W₂.length = L - (k + 1) := by simp [W₂, hlen]
          have hW₁_edge : ∀ i, (hi : i + 1 < W₁.length) →
              G.edgeColor (if i % 2 = 0 then c₀ else !c₀) W₁[i] = some W₁[i + 1] := by
            intro i hi
            have hget : ∀ j (hj : j < W₁.length), W₁[j] = W[j]'(by simp [W₁] at hj; omega) :=
              fun j hj ↦ List.getElem_take
            rw [hget i (by omega), hget (i + 1) hi]
            exact hedge i (by simp [W₁] at hi; omega)
          have hW₂_edge : ∀ i, (hi : i + 1 < W₂.length) →
              G.edgeColor (if i % 2 = 0 then c₂ else !c₂) W₂[i] = some W₂[i + 1] := by
            intro i hi
            have hget : ∀ j (hj : j < W₂.length),
                W₂[j] = W[k + 1 + j]'(by simp [W₂] at hj; omega) :=
              fun j hj ↦ List.getElem_drop
            rw [hget i (by omega), hget (i + 1) hi]
            have he := hedge (k + 1 + i) (by simp [W₂] at hi; omega)
            have hmod : (if (k + 1 + i) % 2 = 0 then c₀ else !c₀) =
                (if i % 2 = 0 then c₂ else !c₂) := by
              rcases Nat.mod_two_eq_zero_or_one k with hmk | hmk <;>
              rcases Nat.mod_two_eq_zero_or_one i with hmi | hmi <;>
              rcases Bool.dichotomy c₀ with rfl | rfl <;>
              simp [c₂, hmk, hmi, Nat.add_mod]
            rwa [← hmod]
          have hW₁_lt : ∀ u ∈ W₁, u < M := fun u hu ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
            rw [List.getElem_take]; exact hM_lt j (by simp [W₁] at hj; omega) (by omega)
          have hW₂_lt : ∀ u ∈ W₂, u < M := fun u hu ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
            rw [List.getElem_drop]; exact hM_lt (k + 1 + j) (by simp [W₂] at hj; omega) (by omega)
          have hW_split : W = W₁ ++ [M] ++ W₂ := by
            rw [List.append_assoc]
            conv_lhs => rw [← List.take_append_drop k W]
            congr 1
            rw [List.drop_eq_getElem_cons hk_lt, hk_eq]; rfl
          by_cases hk_even : Even k
          · have hk_even' : Even (W.idxOf (W.toFinset.max' hne)) := hk_even
            simp only [hk_even', ↓reduceIte]
            have hk2 : 2 ≤ k := by obtain ⟨m, hm⟩ := hk_even; omega
            have hW₂_ge2 : 2 ≤ W₂.length := by
              obtain ⟨m, hm⟩ := hk_even; obtain ⟨r, hr⟩ := hLodd; omega
            by_cases hcl : (if (∃ v ∈ W₁, G.inDeg v = 1) ∧ (∃ v ∈ W₂, G.inDeg v = 1) then
                W₂.toFinset.max' (by
                  rw [List.toFinset_nonempty_iff]
                  exact List.ne_nil_of_length_pos (by rw [hW₂_len]; omega)) <
                W₁.toFinset.max' (by
                  rw [List.toFinset_nonempty_iff]
                  exact List.ne_nil_of_length_pos (by rw [hW₁_len]; omega))
                else ∃ v ∈ W₁, G.inDeg v = 1)
            · have hcl' : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                  (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' _ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' _
                  else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) := hcl
              simp only [hcl', ↓reduceIte]
              refine ⟨⟨hnd.take,
                by rw [List.length_take, min_eq_left hk_lt.le]; exact hk2, hW₁_edge⟩,
                by rw [List.length_take, min_eq_left hk_lt.le]; exact hk_even,
                ?_, [], [M] ++ W₂, by simpa using hW_split⟩
              intro h2
              constructor
              · intro z hz
                rw [show W₁[0] = W[0] from List.getElem_take] at hz
                have hz_lt := (hend hL1).1 z hz
                exact ⟨fun hmem ↦ hz_lt.1 (List.mem_of_mem_take hmem),
                  fun u hu ↦ hz_lt.2 u (List.mem_of_mem_take hu)⟩
              · intro z hz
                rw [show W₁[W₁.length - 1] = W[k - 1] from by
                  simp only [W₁, List.getElem_take, List.length_take]; congr 1; omega] at hz
                have he := hedge (k - 1) (by omega)
                have hmod : (k - 1) % 2 = 1 := by obtain ⟨m, hm⟩ := hk_even; omega
                simp only [hmod, one_ne_zero, ↓reduceIte] at he
                have hvs_eq : W[k - 1 + 1] = W[k] := by congr 1; omega
                rw [hvs_eq, hz] at he
                have hzM : z = M := (Option.some.inj he).trans hk_eq
                subst hzM
                exact ⟨fun hmem ↦ (hW₁_lt M hmem).false, hW₁_lt⟩
            · have hcl' : ¬(if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                  (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' _ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' _
                  else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) := hcl
              simp only [hcl', ↓reduceIte]
              have hW₂_even : Even W₂.length := by
                rw [hW₂_len]
                obtain ⟨m, hm⟩ := hk_even
                obtain ⟨r, hr⟩ := hLodd
                exact ⟨r - m, by zify [show m ≤ r by omega, show k + 1 ≤ L by omega]; linarith⟩
              refine ⟨⟨hnd.drop, hW₂_ge2, hW₂_edge⟩, hW₂_even,
                ?_, W₁ ++ [M], [], by simpa using hW_split⟩
              intro h2
              constructor
              · intro z hz
                rw [show W₂[0] = W[k + 1] from List.getElem_drop] at hz
                have he := G.sym _ (hedge k (by omega))
                have hmod : k % 2 = 0 := by obtain ⟨m, hm⟩ := hk_even; omega
                have hc2 : (!c₂) = c₀ := by
                  have hmod1 : (k + 1) % 2 = 1 := by omega
                  dsimp only [c₂]
                  simp [hmod1]
                simp only [hmod, ↓reduceIte] at he
                rw [hc2] at hz
                rw [hz] at he
                have hzM : z = M := (Option.some.inj he).trans hk_eq
                subst hzM
                exact ⟨fun hmem ↦ (hW₂_lt M hmem).false, hW₂_lt⟩
              · intro z hz
                change G.edgeColor (!if (k + 1) % 2 = 0 then c₀ else !c₀)
                  W₂[W₂.length - 1] = some z at hz
                rw [show W₂[W₂.length - 1] = W[W.length - 1] from by
                  simp only [W₂, List.getElem_drop, List.length_drop]; congr 1; omega] at hz
                have hc2 : (!(if (k + 1) % 2 = 0 then c₀ else !c₀)) = c₀ := by
                  have hmod : (k + 1) % 2 = 1 := by obtain ⟨m, hm⟩ := hk_even; omega
                  simp [hmod]
                rw [hc2] at hz
                have hz_lt := (hend hL1).2 z hz
                exact ⟨fun hmem ↦ hz_lt.1 (List.mem_of_mem_drop hmem),
                  fun u hu ↦ hz_lt.2 u (List.mem_of_mem_drop hu)⟩
          · have hk_even' : ¬Even (W.idxOf (W.toFinset.max' hne)) := hk_even
            simp only [hk_even', ↓reduceIte]
            have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
            have hM_inDeg : G.inDeg M = 2 := by
              have he1 := G.sym _ (hedge (k - 1) (by omega))
              have he2 := hedge k (by omega)
              have hvs_eq : W[k - 1 + 1] = W[k] := by congr 1; omega
              rw [hvs_eq, hk_eq] at he1
              rw [hk_eq] at he2
              have hm1 : (k - 1) % 2 = 0 := by obtain ⟨m, hm⟩ := hk_odd; omega
              have hm2 : k % 2 = 1 := by obtain ⟨m, hm⟩ := hk_odd; omega
              simp only [hm1, hm2, ↓reduceIte] at he1 he2
              have hlt1 : W[k - 1] < M := hM_lt (k - 1) (by omega) (by omega)
              have hlt2 : W[k + 1] < M := hM_lt (k + 1) (by omega) (by omega)
              dsimp only [QuadGraph.inDeg]
              cases hc₀ : c₀
              · simp only [hc₀, Bool.not_false] at he1 he2
                change G.m₂ M = some W[k - 1] at he1; change G.m₁ M = some W[k + 1] at he2
                rw [he1, he2]; simp [hlt1, hlt2]
              · simp only [hc₀, Bool.not_true] at he1 he2
                change G.m₁ M = some W[k - 1] at he1; change G.m₂ M = some W[k + 1] at he2
                rw [he1, he2]; simp [hlt1, hlt2]
            obtain ⟨v, hv_mem, hv1⟩ := hex
            have hv_ne : v ≠ M := fun h ↦ by rw [h, hM_inDeg] at hv1; omega
            have hmem12 : (∃ u ∈ W₁, G.inDeg u = 1) ∨ (∃ u ∈ W₂, G.inDeg u = 1) := by
              rw [hW_split] at hv_mem
              simp only [List.mem_append, List.mem_singleton] at hv_mem
              rcases hv_mem with (h1 | rfl) | h2
              · left; exact ⟨v, h1, hv1⟩
              · exact absurd rfl hv_ne
              · right; exact ⟨v, h2, hv1⟩
            have hW₁_odd : EndLtOdd G W₁ c₀ := by
              intro h1
              constructor
              · intro z hz
                rw [show W₁[0] = W[0] from List.getElem_take] at hz
                have hz_lt := (hend hL1).1 z hz
                exact ⟨fun hmem ↦ hz_lt.1 (List.mem_of_mem_take hmem),
                  fun u hu ↦ hz_lt.2 u (List.mem_of_mem_take hu)⟩
              · intro z hz
                rw [show W₁[W₁.length - 1] = W[k - 1] from by
                  simp only [W₁, List.getElem_take, List.length_take]; congr 1; omega] at hz
                have he := hedge (k - 1) (by omega)
                have hmod : (k - 1) % 2 = 0 := by obtain ⟨m, hm⟩ := hk_odd; omega
                simp only [hmod, ↓reduceIte] at he
                have hvs_eq : W[k - 1 + 1] = W[k] := by congr 1; omega
                rw [hvs_eq, hz] at he
                have hzM : z = M := (Option.some.inj he).trans hk_eq
                subst hzM
                exact ⟨fun hmem ↦ (hW₁_lt M hmem).false, hW₁_lt⟩
            have hW₂_odd : EndLtOdd G W₂ c₂ := by
              intro h1
              constructor
              · intro z hz
                rw [show W₂[0] = W[k + 1] from List.getElem_drop] at hz
                have he := G.sym _ (hedge k (by omega))
                have hmod : k % 2 = 1 := by obtain ⟨m, hm⟩ := hk_odd; omega
                have hc2 : (!c₂) = !c₀ := by
                  have hmod1 : (k + 1) % 2 = 0 := by omega
                  dsimp only [c₂]
                  simp [hmod1]
                simp only [hmod, one_ne_zero, ↓reduceIte] at he
                rw [hc2] at hz
                rw [hz] at he
                have hzM : z = M := (Option.some.inj he).trans hk_eq
                subst hzM
                exact ⟨fun hmem ↦ (hW₂_lt M hmem).false, hW₂_lt⟩
              · intro z hz
                rw [show W₂[W₂.length - 1] = W[W.length - 1] from by
                  simp only [W₂, List.getElem_drop, List.length_drop]; congr 1; omega] at hz
                have hc2 : c₂ = c₀ := by
                  have hmod : (k + 1) % 2 = 0 := by obtain ⟨m, hm⟩ := hk_odd; omega
                  rcases Bool.dichotomy c₀ with rfl | rfl <;> simp [c₂, hmod]
                rw [hc2] at hz
                have hz_lt := (hend hL1).2 z hz
                exact ⟨fun hmem ↦ hz_lt.1 (List.mem_of_mem_drop hmem),
                  fun u hu ↦ hz_lt.2 u (List.mem_of_mem_drop hu)⟩
            by_cases hcl : (if (∃ v ∈ W₁, G.inDeg v = 1) ∧ (∃ v ∈ W₂, G.inDeg v = 1) then
                W₂.toFinset.max' (by
                  rw [List.toFinset_nonempty_iff]
                  exact List.ne_nil_of_length_pos (by rw [hW₂_len]; omega)) <
                W₁.toFinset.max' (by
                  rw [List.toFinset_nonempty_iff]
                  exact List.ne_nil_of_length_pos (by rw [hW₁_len]; omega))
                else ∃ v ∈ W₁, G.inDeg v = 1)
            · have hcl' : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                  (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' _ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' _
                  else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) := hcl
              simp only [hcl', ↓reduceIte]
              have hex1 : ∃ u ∈ W₁, G.inDeg u = 1 := by
                rcases hmem12 with h1 | h2
                · exact h1
                · by_contra hno
                  exfalso
                  split_ifs at hcl with hc
                  · exact hno hc.1
                  · exact hno hcl
              have hW₁_ge2 : 2 ≤ k := by
                by_contra hk1
                have hk_eq1 : k = 1 := by omega
                have hW₁_s : W₁ = [W[0]] := by
                  apply List.ext_getElem (by simp [W₁, hk_eq1]; omega)
                  intro i hi _; rw [List.getElem_take]; simp only [List.getElem_singleton]; congr 1
                  simp [W₁, hk_eq1] at hi; omega
                obtain ⟨u, hu, hu1⟩ := hex1
                rw [hW₁_s, List.mem_singleton] at hu
                subst hu
                exact absurd (inDeg_zero_of_length_one (hW₁_s ▸ hW₁_odd)) (by omega)
              have ih1 := ih k (by omega) W₁ c₀ hW₁_len hW₁_ge2 hnd.take hW₁_edge
                (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hk_odd)) (fun _ ↦ ⟨hW₁_odd, hex1⟩)
              rcases ih1 with ⟨hp, hev, hst, pfx, sfx, hW₁_eq⟩
              refine ⟨hp, hev, hst, pfx, sfx ++ [M] ++ W₂, ?_⟩
              change W = pfx ++ (splitInterval G W₁ c₀).1 ++ (sfx ++ [M] ++ W₂)
              conv_lhs => rw [hW_split, hW₁_eq]
              simp only [List.append_assoc]
            · have hcl' : ¬(if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                  (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' _ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' _
                  else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) := hcl
              simp only [hcl', ↓reduceIte]
              have hex2 : ∃ u ∈ W₂, G.inDeg u = 1 := by
                rcases hmem12 with h1 | h2
                · by_contra hno
                  exfalso
                  split_ifs at hcl with hc
                  · exact hno hc.2
                  · exact hcl h1
                · exact h2
              have hW₂_odd_len : Odd (L - (k + 1)) := by
                obtain ⟨m, hm⟩ := hLodd; obtain ⟨r, hr⟩ := hk_odd
                have hrm : r + 1 ≤ m := by
                  have hkl : k + 1 ≤ L := by omega
                  linarith
                refine ⟨m - r - 1, ?_⟩
                zify [show r ≤ m by omega, show 1 ≤ m - r by omega, show k + 1 ≤ L by omega]
                linarith
              have hW₂_ge2 : 2 ≤ L - (k + 1) := by
                by_contra hlt2
                have hlen1 : W₂.length = 1 := by obtain ⟨m, hm⟩ := hW₂_odd_len; omega
                obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen1
                obtain ⟨u, hu, hu1⟩ := hex2
                rw [hw, List.mem_singleton] at hu
                subst hu
                exact absurd (inDeg_zero_of_length_one (hw ▸ hW₂_odd)) (by omega)
              have ih2 := ih (L - (k + 1)) (by omega) W₂ c₂ hW₂_len hW₂_ge2 hnd.drop
                hW₂_edge (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hW₂_odd_len))
                (fun _ ↦ ⟨hW₂_odd, hex2⟩)
              rcases ih2 with ⟨hp, hev, hst, pfx, sfx, hW₂_eq⟩
              refine ⟨hp, hev, hst, W₁ ++ [M] ++ pfx, sfx, ?_⟩
              change W = W₁ ++ [M] ++ pfx ++ (splitInterval G W₂ c₂).1 ++ sfx
              conv_lhs => rw [hW_split, hW₂_eq]
              simp only [List.append_assoc]

end GraphInvolution

end

end Papers.arxiv_1406_0142
