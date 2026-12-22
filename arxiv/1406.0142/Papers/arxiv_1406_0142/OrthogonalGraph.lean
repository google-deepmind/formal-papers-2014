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

public section

open MvPolynomial Finset Equiv

section GraphInvolution

variable {n : ℕ}

/-- A 2-colored partial matching on `Fin n` representing a quadratic product
`(A₁, A₂) ∈ lowerSeqs B₁ ×ˢ lowerSeqs B₂`. -/
structure QuadGraph (n : ℕ) where
  /-- First color partial matching (representing `A₁` paired with `B₁`). -/
  m₁ : Fin n → Option (Fin n)
  /-- Second color partial matching (representing `A₂` paired with `B₂`). -/
  m₂ : Fin n → Option (Fin n)
  sym₁ : ∀ u v, m₁ u = some v → m₁ v = some u
  sym₂ : ∀ u v, m₂ u = some v → m₂ v = some u
  irrefl₁ : ∀ u, m₁ u ≠ some u
  irrefl₂ : ∀ u, m₂ u ≠ some u

theorem QuadGraph.ext {G₁ G₂ : QuadGraph n} (h₁ : G₁.m₁ = G₂.m₁) (h₂ : G₁.m₂ = G₂.m₂) :
    G₁ = G₂ := by
  cases G₁; cases G₂; simp only [mk.injEq]; exact ⟨h₁, h₂⟩

/-- Selects the partial matching for color `c` (`true` for `m₁`, `false` for `m₂`). -/
@[expose] def QuadGraph.edgeColor (G : QuadGraph n) (c : Bool) : Fin n → Option (Fin n) :=
  if c then G.m₁ else G.m₂

theorem QuadGraph.sym (G : QuadGraph n) (c : Bool) {u v : Fin n}
    (h : G.edgeColor c u = some v) : G.edgeColor c v = some u := by
  cases c
  · exact G.sym₂ u v h
  · exact G.sym₁ u v h

theorem QuadGraph.irrefl (G : QuadGraph n) (c : Bool) (u : Fin n) :
    G.edgeColor c u ≠ some u := by
  cases c
  · exact G.irrefl₂ u
  · exact G.irrefl₁ u

/-- A vertex `v` has in-degree 1 in `G` iff exactly one of `m₁ v` and `m₂ v` is `some u`
with `u < v`. -/
@[expose] def QuadGraph.inDeg (G : QuadGraph n) (v : Fin n) : ℕ :=
  (match G.m₁ v with | some u => if u < v then 1 else 0 | none => 0) +
  (match G.m₂ v with | some u => if u < v then 1 else 0 | none => 0)

/-- Relabel a `QuadGraph n` by a permutation `π : Perm (Fin n)`. -/
@[expose] def QuadGraph.map (G : QuadGraph n) (π : Perm (Fin n)) : QuadGraph n where
  m₁ x := (G.m₁ (π.symm x)).map π
  m₂ x := (G.m₂ (π.symm x)).map π
  sym₁ u v huv := by
    simp only [Option.map_eq_some_iff] at huv ⊢
    obtain ⟨w, hw, rfl⟩ := huv
    exact ⟨π.symm u, G.sym₁ _ _ (by simpa using hw), by simp⟩
  sym₂ u v huv := by
    simp only [Option.map_eq_some_iff] at huv ⊢
    obtain ⟨w, hw, rfl⟩ := huv
    exact ⟨π.symm u, G.sym₂ _ _ (by simpa using hw), by simp⟩
  irrefl₁ u hu := by
    simp only [Option.map_eq_some_iff] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    exact G.irrefl₁ (π.symm u) (by rw [hw, ← hwu, π.symm_apply_apply])
  irrefl₂ u hu := by
    simp only [Option.map_eq_some_iff] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    exact G.irrefl₂ (π.symm u) (by rw [hw, ← hwu, π.symm_apply_apply])

theorem QuadGraph.map_edgeColor (G : QuadGraph n) (π : Perm (Fin n)) (c : Bool)
    (x : Fin n) : (G.map π).edgeColor c x = (G.edgeColor c (π.symm x)).map π := by
  cases c <;> rfl

/-- The polynomial associated to a `QuadGraph n`:
`∏_{u < v, m₁ u = some v} (X u - X v) * ∏_{u < v, m₂ u = some v} (X u - X v)`. -/
@[expose] noncomputable def QuadGraph.poly (G : QuadGraph n) : MvPolynomial (Fin n) ℝ :=
  (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.m₁ p.1 = some p.2),
    (X p.1 - X p.2)) *
  (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.m₂ p.1 = some p.2),
    (X p.1 - X p.2))

/-- Build a `QuadGraph n` from `(A₁, B₁)` and `(A₂, B₂)`. -/
noncomputable def mkQuadGraph {d₁ d₂ : ℕ} (A₁ B₁ : Fin d₁ → Fin n)
    (A₂ B₂ : Fin d₂ → Fin n) (hA₁ : Function.Injective A₁) (hB₁ : Function.Injective B₁)
    (hdisj₁ : SeqDisjoint A₁ B₁) (hA₂ : Function.Injective A₂) (hB₂ : Function.Injective B₂)
    (hdisj₂ : SeqDisjoint A₂ B₂) : QuadGraph n := by
  classical
  let m : ∀ {d : ℕ} (A B : Fin d → Fin n), Fin n → Option (Fin n) := fun A B v ↦
    if h1 : ∃ r, A r = v then some (B h1.choose)
    else if h2 : ∃ r, B r = v then some (A h2.choose)
    else none
  have hm_sym : ∀ {d : ℕ} (A B : Fin d → Fin n), Function.Injective A → Function.Injective B →
      SeqDisjoint A B → ∀ u v, m A B u = some v → m A B v = some u := by
    intro d A B hA hB hAB u v huv
    dsimp only [m] at huv ⊢
    split_ifs at huv with h1 h2
    · injection huv with huv'
      subst huv'
      have hdisj_v : ¬∃ r, A r = B h1.choose := fun ⟨r, hr⟩ ↦ seqDisjoint_iff.mp hAB r h1.choose hr
      have h2' : ∃ r, B r = B h1.choose := ⟨h1.choose, rfl⟩
      simp only [hdisj_v, ↓reduceDIte, h2', Option.some.injEq]
      rw [hB h2'.choose_spec, h1.choose_spec]
    · injection huv with huv'
      subst huv'
      have h1' : ∃ r, A r = A h2.choose := ⟨h2.choose, rfl⟩
      simp only [h1', ↓reduceDIte, Option.some.injEq]
      rw [hA h1'.choose_spec, h2.choose_spec]
  have hm_irrefl : ∀ {d : ℕ} (A B : Fin d → Fin n), SeqDisjoint A B →
      ∀ u, m A B u ≠ some u := by
    intro d A B hAB u hu
    dsimp only [m] at hu
    split_ifs at hu with h1 h2
    · injection hu with hu'
      exact seqDisjoint_iff.mp hAB h1.choose h1.choose (h1.choose_spec.trans hu'.symm)
    · injection hu with hu'
      exact seqDisjoint_iff.mp hAB h2.choose h2.choose (hu'.trans h2.choose_spec.symm)
  exact
    { m₁ := m A₁ B₁
      m₂ := m A₂ B₂
      sym₁ := hm_sym A₁ B₁ hA₁ hB₁ hdisj₁
      sym₂ := hm_sym A₂ B₂ hA₂ hB₂ hdisj₂
      irrefl₁ := hm_irrefl A₁ B₁ hdisj₁
      irrefl₂ := hm_irrefl A₂ B₂ hdisj₂ }

theorem mkQuadGraph_m₁_A {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → Fin n} {A₂ B₂ : Fin d₂ → Fin n}
    {hA₁ : Function.Injective A₁} {hB₁ : Function.Injective B₁} {hdisj₁ : SeqDisjoint A₁ B₁}
    {hA₂ : Function.Injective A₂} {hB₂ : Function.Injective B₂} {hdisj₂ : SeqDisjoint A₂ B₂}
    (r : Fin d₁) :
    (mkQuadGraph A₁ B₁ A₂ B₂ hA₁ hB₁ hdisj₁ hA₂ hB₂ hdisj₂).m₁ (A₁ r) = some (B₁ r) := by
  classical
  dsimp only [mkQuadGraph]
  have h1 : ∃ s, A₁ s = A₁ r := ⟨r, rfl⟩
  simp only [h1, ↓reduceDIte, Option.some.injEq]
  exact congrArg B₁ (hA₁ h1.choose_spec)

theorem mkQuadGraph_m₁_B {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → Fin n} {A₂ B₂ : Fin d₂ → Fin n}
    {hA₁ : Function.Injective A₁} {hB₁ : Function.Injective B₁} {hdisj₁ : SeqDisjoint A₁ B₁}
    {hA₂ : Function.Injective A₂} {hB₂ : Function.Injective B₂} {hdisj₂ : SeqDisjoint A₂ B₂}
    (r : Fin d₁) :
    (mkQuadGraph A₁ B₁ A₂ B₂ hA₁ hB₁ hdisj₁ hA₂ hB₂ hdisj₂).m₁ (B₁ r) = some (A₁ r) := by
  classical
  dsimp only [mkQuadGraph]
  have h1 : ¬∃ s, A₁ s = B₁ r := fun ⟨s, hs⟩ ↦ seqDisjoint_iff.mp hdisj₁ s r hs
  have h2 : ∃ s, B₁ s = B₁ r := ⟨r, rfl⟩
  simp only [h1, ↓reduceDIte, h2, Option.some.injEq]
  exact congrArg A₁ (hB₁ h2.choose_spec)

theorem mkQuadGraph_m₂_A {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → Fin n} {A₂ B₂ : Fin d₂ → Fin n}
    {hA₁ : Function.Injective A₁} {hB₁ : Function.Injective B₁} {hdisj₁ : SeqDisjoint A₁ B₁}
    {hA₂ : Function.Injective A₂} {hB₂ : Function.Injective B₂} {hdisj₂ : SeqDisjoint A₂ B₂}
    (r : Fin d₂) :
    (mkQuadGraph A₁ B₁ A₂ B₂ hA₁ hB₁ hdisj₁ hA₂ hB₂ hdisj₂).m₂ (A₂ r) = some (B₂ r) := by
  classical
  dsimp only [mkQuadGraph]
  have h1 : ∃ s, A₂ s = A₂ r := ⟨r, rfl⟩
  simp only [h1, ↓reduceDIte, Option.some.injEq]
  exact congrArg B₂ (hA₂ h1.choose_spec)

theorem mkQuadGraph_m₂_B {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → Fin n} {A₂ B₂ : Fin d₂ → Fin n}
    {hA₁ : Function.Injective A₁} {hB₁ : Function.Injective B₁} {hdisj₁ : SeqDisjoint A₁ B₁}
    {hA₂ : Function.Injective A₂} {hB₂ : Function.Injective B₂} {hdisj₂ : SeqDisjoint A₂ B₂}
    (r : Fin d₂) :
    (mkQuadGraph A₁ B₁ A₂ B₂ hA₁ hB₁ hdisj₁ hA₂ hB₂ hdisj₂).m₂ (B₂ r) = some (A₂ r) := by
  classical
  dsimp only [mkQuadGraph]
  have h1 : ¬∃ s, A₂ s = B₂ r := fun ⟨s, hs⟩ ↦ seqDisjoint_iff.mp hdisj₂ s r hs
  have h2 : ∃ s, B₂ s = B₂ r := ⟨r, rfl⟩
  simp only [h1, ↓reduceDIte, h2, Option.some.injEq]
  exact congrArg A₂ (hB₂ h2.choose_spec)

theorem mkQuadGraph_m₁_none {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → Fin n} {A₂ B₂ : Fin d₂ → Fin n}
    {hA₁ : Function.Injective A₁} {hB₁ : Function.Injective B₁} {hdisj₁ : SeqDisjoint A₁ B₁}
    {hA₂ : Function.Injective A₂} {hB₂ : Function.Injective B₂} {hdisj₂ : SeqDisjoint A₂ B₂}
    {u : Fin n} (h1 : ∀ r, A₁ r ≠ u) (h2 : ∀ r, B₁ r ≠ u) :
    (mkQuadGraph A₁ B₁ A₂ B₂ hA₁ hB₁ hdisj₁ hA₂ hB₂ hdisj₂).m₁ u = none := by
  classical
  dsimp only [mkQuadGraph]
  have h1' : ¬∃ r, A₁ r = u := fun ⟨r, hr⟩ ↦ h1 r hr
  have h2' : ¬∃ r, B₁ r = u := fun ⟨r, hr⟩ ↦ h2 r hr
  simp only [h1', ↓reduceDIte, h2']

theorem mkQuadGraph_m₂_none {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → Fin n} {A₂ B₂ : Fin d₂ → Fin n}
    {hA₁ : Function.Injective A₁} {hB₁ : Function.Injective B₁} {hdisj₁ : SeqDisjoint A₁ B₁}
    {hA₂ : Function.Injective A₂} {hB₂ : Function.Injective B₂} {hdisj₂ : SeqDisjoint A₂ B₂}
    {u : Fin n} (h1 : ∀ r, A₂ r ≠ u) (h2 : ∀ r, B₂ r ≠ u) :
    (mkQuadGraph A₁ B₁ A₂ B₂ hA₁ hB₁ hdisj₁ hA₂ hB₂ hdisj₂).m₂ u = none := by
  classical
  dsimp only [mkQuadGraph]
  have h1' : ¬∃ r, A₂ r = u := fun ⟨r, hr⟩ ↦ h1 r hr
  have h2' : ¬∃ r, B₂ r = u := fun ⟨r, hr⟩ ↦ h2 r hr
  simp only [h1', ↓reduceDIte, h2']

theorem poly_mkQuadGraph {d : ℕ} {A₁ B₁ A₂ B₂ : Fin d → Fin n}
    (hA₁ : A₁ ∈ lowerSeqs B₁) (hA₂ : A₂ ∈ lowerSeqs B₂)
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) :
    (mkQuadGraph A₁ B₁ A₂ B₂ (mem_lowerSeqs.mp hA₁).1
      (isTopSet_iff.mp hB₁).1.injective (mem_lowerSeqs.mp hA₁).2.1
      (mem_lowerSeqs.mp hA₂).1 (isTopSet_iff.mp hB₂).1.injective
      (mem_lowerSeqs.mp hA₂).2.1).poly = chiAB A₁ B₁ * chiAB A₂ B₂ := by
  have prod_match : ∀ (A B : Fin d → Fin n) (hA : Function.Injective A)
      (hB : Function.Injective B) (hdisj : SeqDisjoint A B) (hlt : SeqLT A B)
      (m : Fin n → Option (Fin n)) (hmA : ∀ r, m (A r) = some (B r))
      (hmB : ∀ r, m (B r) = some (A r))
      (hmNone : ∀ u, (∀ r, A r ≠ u) → (∀ r, B r ≠ u) → m u = none),
      (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ m p.1 = some p.2),
        (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) = chiAB A B := by
    intro A B hA hB hdisj hlt m hmA hmB hmNone
    rw [chiAB_def]
    refine (Finset.prod_bij (fun r _ ↦ (A r, B r)) ?_ ?_ ?_ ?_).symm
    · intro r _
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨seqLT_iff.mp hlt r, hmA r⟩
    · intro r₁ _ r₂ _ heq
      exact hA (Prod.ext_iff.mp heq).1
    · intro ⟨u, v⟩ hp
      simp only [mem_filter, mem_univ, true_and] at hp
      by_cases hAu : ∃ r, A r = u
      · obtain ⟨r, rfl⟩ := hAu
        have hv : v = B r := Option.some.inj (hp.2.symm.trans (hmA r))
        subst hv
        exact ⟨r, mem_univ r, rfl⟩
      · by_cases hBu : ∃ r, B r = u
        · obtain ⟨r, rfl⟩ := hBu
          have hv : v = A r := Option.some.inj (hp.2.symm.trans (hmB r))
          subst hv
          exfalso
          exact Nat.not_lt_of_ge (seqLT_iff.mp hlt r).le hp.1
        · exfalso
          have hnone := hmNone u (fun r h ↦ hAu ⟨r, h⟩) (fun r h ↦ hBu ⟨r, h⟩)
          simp [hnone] at hp
    · intro r _; rfl
  dsimp only [QuadGraph.poly]
  rw [prod_match A₁ B₁ (mem_lowerSeqs.mp hA₁).1 (isTopSet_iff.mp hB₁).1.injective
      (mem_lowerSeqs.mp hA₁).2.1 (mem_lowerSeqs.mp hA₁).2.2 _
      (fun r ↦ mkQuadGraph_m₁_A r) (fun r ↦ mkQuadGraph_m₁_B r)
      (fun u h1 h2 ↦ mkQuadGraph_m₁_none h1 h2),
    prod_match A₂ B₂ (mem_lowerSeqs.mp hA₂).1 (isTopSet_iff.mp hB₂).1.injective
      (mem_lowerSeqs.mp hA₂).2.1 (mem_lowerSeqs.mp hA₂).2.2 _
      (fun r ↦ mkQuadGraph_m₂_A r) (fun r ↦ mkQuadGraph_m₂_B r)
      (fun u h1 h2 ↦ mkQuadGraph_m₂_none h1 h2)]

/-- An alternating path segment `vs` of length `≥ 2` starting with color `c₀`. -/
@[expose] def IsAltPath (G : QuadGraph n) (vs : List (Fin n)) (c₀ : Bool) : Prop :=
  vs.Nodup ∧ 2 ≤ vs.length ∧
  ∀ i : ℕ, (hi : i + 1 < vs.length) →
    G.edgeColor (if i % 2 = 0 then c₀ else !c₀) vs[i] = some vs[i + 1]

/-- Any external `!c₀`-edge at the endpoints of `vs` goes to a vertex `z ∉ vs` larger than both
endpoints of `vs`. -/
@[expose] def EndLt (G : QuadGraph n) (vs : List (Fin n)) (c₀ : Bool) : Prop :=
  ∀ h : 2 ≤ vs.length,
    (∀ z, G.edgeColor (!c₀) vs[0] = some z → z ∉ vs ∧ vs[0] < z ∧ vs[vs.length - 1] < z) ∧
    (∀ z, G.edgeColor (!c₀) vs[vs.length - 1] = some z →
      z ∉ vs ∧ vs[0] < z ∧ vs[vs.length - 1] < z)

/-- Any `u ∈ vs` with `G.edgeColor c u = some v` has `v ∈ vs` unless `c = !c₀` and
`u ∈ {vs[0], vs[vs.length - 1]}`. -/
theorem edgeColor_mem_vs_of_isAltPath {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀)
    {c : Bool} {i : ℕ} (hi : i < vs.length) {v : Fin n} (hv : G.edgeColor c vs[i] = some v) :
    v ∈ vs ∨ (c = !c₀ ∧ (i = 0 ∨ i = vs.length - 1) ∧ v ∉ vs ∧
      vs[0]'(by have := hpath.2.1; omega) < v ∧
      vs[vs.length - 1]'(by have := hpath.2.1; omega) < v) := by
  have hlen := hpath.2.1
  by_cases hc : c = (if i % 2 = 0 then c₀ else !c₀)
  · by_cases hi1 : i + 1 < vs.length
    · left
      have h1 := hpath.2.2 i hi1
      rw [← hc] at h1
      rw [h1] at hv
      injection hv with hv'
      subst hv'
      exact List.getElem_mem hi1
    · right
      have hi_last : i = vs.length - 1 := by omega
      obtain ⟨k, hk⟩ := heven
      have hi_even : i % 2 = 1 := by omega
      have hc' : c = !c₀ := by simpa [hi_even] using hc
      have hlast := (hend hlen).2 v (by simp only [← hc', ← hi_last, hv])
      exact ⟨hc', Or.inr hi_last, hlast⟩
  · by_cases hi0 : i = 0
    · right
      subst hi0
      simp only [Nat.zero_mod, ↓reduceIte] at hc
      have hhc : c = !c₀ := by cases c₀ <;> cases c <;> simp_all
      have hfirst := (hend hlen).1 v (by rw [← hhc]; exact hv)
      exact ⟨hhc, Or.inl rfl, hfirst⟩
    · left
      have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hprev := hpath.2.2 (i - 1) (by omega)
      have hsym := G.sym _ hprev
      have hc_prev : (if (i - 1) % 2 = 0 then c₀ else !c₀) = c := by
        have hmod : (i - 1) % 2 ≠ i % 2 := by omega
        cases c₀ <;> cases c <;> simp_all
      simp only [Nat.sub_add_cancel hi_pos, hc_prev, hv] at hsym
      injection hsym with hv'
      subst hv'
      exact List.getElem_mem (by omega)

/-- The permutation of `Fin n` reversing a `Nodup` list `vs : List (Fin n)`. -/
@[expose] def revPerm (vs : List (Fin n)) (hnd : vs.Nodup) : Perm (Fin n) :=
  { toFun := fun x ↦
      if h : x ∈ vs then
        let i := vs.idxOf x
        vs[vs.length - 1 - i]'(by
          have hi := List.idxOf_lt_length_iff.mpr h
          omega)
      else x
    invFun := fun x ↦
      if h : x ∈ vs then
        let i := vs.idxOf x
        vs[vs.length - 1 - i]'(by
          have hi := List.idxOf_lt_length_iff.mpr h
          omega)
      else x
    left_inv := fun x ↦ by
      by_cases hx : x ∈ vs
      · simp only [hx, ↓reduceDIte]
        have hi : vs.idxOf x < vs.length := List.idxOf_lt_length_iff.mpr hx
        set j := vs.length - 1 - vs.idxOf x
        have hj : j < vs.length := by omega
        have hmem : vs[j] ∈ vs := List.getElem_mem hj
        have hidx : vs.idxOf vs[j] = j := List.Nodup.idxOf_getElem hnd j hj
        split_ifs with hmem'
        · have hidx2 : vs.length - 1 - vs.idxOf vs[j] = vs.idxOf x := by rw [hidx]; omega
          have hget : vs[vs.length - 1 - vs.idxOf vs[j]] = vs[vs.idxOf x] := by congr 1
          exact hget.trans (List.getElem_idxOf hi)
        · exact absurd hmem hmem'
      · simp only [hx, ↓reduceDIte]
    right_inv := fun x ↦ by
      by_cases hx : x ∈ vs
      · simp only [hx, ↓reduceDIte]
        have hi : vs.idxOf x < vs.length := List.idxOf_lt_length_iff.mpr hx
        set j := vs.length - 1 - vs.idxOf x
        have hj : j < vs.length := by omega
        have hmem : vs[j] ∈ vs := List.getElem_mem hj
        have hidx : vs.idxOf vs[j] = j := List.Nodup.idxOf_getElem hnd j hj
        split_ifs with hmem'
        · have hidx2 : vs.length - 1 - vs.idxOf vs[j] = vs.idxOf x := by rw [hidx]; omega
          have hget : vs[vs.length - 1 - vs.idxOf vs[j]] = vs[vs.idxOf x] := by congr 1
          exact hget.trans (List.getElem_idxOf hi)
        · exact absurd hmem hmem'
      · simp only [hx, ↓reduceDIte] }

theorem revPerm_apply_getElem {vs : List (Fin n)} (hnd : vs.Nodup) {i : ℕ}
    (hi : i < vs.length) :
    revPerm vs hnd vs[i] = vs[vs.length - 1 - i]'(by omega) := by
  dsimp only [revPerm, Equiv.coe_fn_mk]
  have hmem : vs[i] ∈ vs := List.getElem_mem hi
  simp only [hmem, ↓reduceDIte, List.Nodup.idxOf_getElem hnd i hi]

theorem revPerm_apply_notMem {vs : List (Fin n)} (hnd : vs.Nodup) {x : Fin n}
    (hx : x ∉ vs) : revPerm vs hnd x = x := by
  dsimp only [revPerm, Equiv.coe_fn_mk]
  simp only [hx, ↓reduceDIte]

theorem isAltPath_map {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) :
    IsAltPath (G.map (revPerm vs hpath.1)) vs c₀ := by
  refine ⟨hpath.1, hpath.2.1, fun i hi ↦ ?_⟩
  rw [QuadGraph.map_edgeColor]
  have hsymm : (revPerm vs hpath.1).symm = revPerm vs hpath.1 := rfl
  rw [hsymm, revPerm_apply_getElem hpath.1 (by omega)]
  set j := vs.length - 1 - (i + 1)
  have hj : j + 1 < vs.length := by omega
  have hj1 : j + 1 = vs.length - 1 - i := by omega
  have hprev := G.sym _ (hpath.2.2 j hj)
  have hc : (if j % 2 = 0 then c₀ else !c₀) = (if i % 2 = 0 then c₀ else !c₀) := by
    obtain ⟨k, hk⟩ := heven
    have hmod : j % 2 = i % 2 := by omega
    rw [hmod]
  simp only [hc, hj1] at hprev
  rw [hprev, Option.map_some, revPerm_apply_getElem hpath.1 (by omega : j < vs.length)]
  congr 2; omega

theorem endLt_map {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (_heven : Even vs.length) (hend : EndLt G vs c₀) :
    EndLt (G.map (revPerm vs hpath.1)) vs c₀ := by
  intro hlen
  have hsymm : (revPerm vs hpath.1).symm = revPerm vs hpath.1 := rfl
  constructor
  · intro z hz
    rw [QuadGraph.map_edgeColor, hsymm, revPerm_apply_getElem hpath.1 (by omega)] at hz
    simp only [show vs.length - 1 - 0 = vs.length - 1 by omega] at hz
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hw' := (hend hlen).2 w hw
    rw [revPerm_apply_notMem hpath.1 hw'.1]
    exact hw'
  · intro z hz
    rw [QuadGraph.map_edgeColor, hsymm, revPerm_apply_getElem hpath.1 (by omega)] at hz
    simp only [Nat.sub_self] at hz
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hw' := (hend hlen).1 w hw
    rw [revPerm_apply_notMem hpath.1 hw'.1]
    exact hw'

/-- Helper: for an alternating path `vs` of even length, `revPerm vs hnd` maps `G.poly` to
`- (G.map (revPerm vs hnd)).poly`. -/
theorem rename_revPerm_poly (G : QuadGraph n) (vs : List (Fin n)) (c₀ : Bool)
    (hnd : vs.Nodup) (heven : Even vs.length) (hpath : IsAltPath G vs c₀)
    (hend : EndLt G vs c₀) :
    rename (revPerm vs hnd) G.poly = - (G.map (revPerm vs hnd)).poly := by
  have hlen : 2 ≤ vs.length := hpath.2.1
  let π := revPerm vs hnd
  have hπ_symm : π.symm = π := rfl
  have hpath_map : IsAltPath (G.map π) vs c₀ := isAltPath_map hpath heven
  have hend_map : EndLt (G.map π) vs c₀ := endLt_map hpath heven hend
  have hcolor_prod : ∀ c : Bool,
      rename π (∏ p ∈ univ.filter
          (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.edgeColor c p.1 = some p.2),
        (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) =
      ((-1 : ℝ) ^ #{i : Fin (vs.length - 1) | (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = c}) •
        ∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (G.map π).edgeColor c p.1 = some p.2),
          (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ) := by
    intro c
    let E_G := univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.edgeColor c p.1 = some p.2)
    let E_map := univ.filter
      (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (G.map π).edgeColor c p.1 = some p.2)
    let isInt : Fin n × Fin n → Bool := fun p ↦ decide (p.1 ∈ vs ∧ p.2 ∈ vs)
    have hsplit_prod : ∀ E : Finset (Fin n × Fin n),
        (∏ p ∈ E, (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) =
        (∏ p ∈ E.filter (fun p ↦ isInt p = true), (X p.1 - X p.2)) *
        (∏ p ∈ E.filter (fun p ↦ isInt p = false), (X p.1 - X p.2)) := by
      intro E
      rw [← Finset.prod_filter_mul_prod_filter_not E (fun p ↦ isInt p = true)]
      simp only [Bool.not_eq_true]
    rw [hsplit_prod E_G, hsplit_prod E_map, map_mul]
    have hnonint_lt : ∀ (G' : QuadGraph n), IsAltPath G' vs c₀ → EndLt G' vs c₀ →
        ∀ p : Fin n × Fin n, p.1 < p.2 → G'.edgeColor c p.1 = some p.2 →
          isInt p = false → π p.1 < π p.2 := by
      intro G' hpath' hend' ⟨u, v⟩ huv hcol hnot
      simp only [isInt, decide_eq_false_iff_not, not_and] at hnot
      by_cases hu : u ∈ vs
      · have hv : v ∉ vs := hnot hu
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        rcases edgeColor_mem_vs_of_isAltPath hpath' heven hend' hi hcol with
          hv' | ⟨_, hi0, _, h0, h1⟩
        · exact absurd hv' hv
        · rw [revPerm_apply_notMem hnd hv, revPerm_apply_getElem hnd hi]
          rcases hi0 with rfl | rfl
          · simpa using h1
          · simpa [Nat.sub_self] using h0
      · by_cases hv : v ∈ vs
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          have hcol' := G'.sym c hcol
          rcases edgeColor_mem_vs_of_isAltPath hpath' heven hend' hi hcol' with
            hu' | ⟨_, hi0, _, h0, h1⟩
          · exact absurd hu' hu
          · exfalso
            rcases hi0 with rfl | rfl
            · exact Nat.not_lt_of_ge h0.le huv
            · exact Nat.not_lt_of_ge h1.le huv
        · rw [revPerm_apply_notMem hnd hu, revPerm_apply_notMem hnd hv]
          exact huv
    have hπ_mem : ∀ x, π x ∈ vs ↔ x ∈ vs := fun x ↦ by
      by_cases hx : x ∈ vs
      · simp only [hx, iff_true]
        dsimp only [π, revPerm, Equiv.coe_fn_mk]
        simp only [hx, ↓reduceDIte]
        exact List.getElem_mem _
      · simp only [hx, iff_false]
        exact (revPerm_apply_notMem hnd hx).symm ▸ hx
    have hnonint : rename π (∏ p ∈ E_G.filter (fun p ↦ isInt p = false),
          (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) =
        ∏ p ∈ E_map.filter (fun p ↦ isInt p = false), (X p.1 - X p.2) := by
      rw [map_prod]
      refine Finset.prod_bij (fun p _ ↦ (π p.1, π p.2)) ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [mem_filter, mem_univ, true_and, E_G] at hp
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          hnonint_lt G hpath hend (u, v) hp.1.1 hp.1.2 hp.2, ?_⟩, ?_⟩
        · dsimp only
          rw [QuadGraph.map_edgeColor, hπ_symm]
          have hπ2 : ∀ x, π (π x) = x := fun x ↦ by
            simpa [hπ_symm] using Equiv.apply_symm_apply π x
          rw [hπ2, hp.1.2, Option.map_some]
        · simp only [isInt, decide_eq_false_iff_not, not_and] at hp ⊢
          intro hu' hv'
          exact hp.2 ((hπ_mem u).mp hu') ((hπ_mem v).mp hv')
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
        exact Prod.ext (π.injective (Prod.ext_iff.mp heq).1) (π.injective (Prod.ext_iff.mp heq).2)
      · intro ⟨u, v⟩ hp
        simp only [mem_filter, mem_univ, true_and, E_map] at hp
        have hlt_G : π u < π v := by
          apply hnonint_lt (G.map π) hpath_map hend_map (u, v) hp.1.1 hp.1.2 hp.2
        have hπ2 : ∀ x, π (π x) = x := fun x ↦ by
          simpa [hπ_symm] using Equiv.apply_symm_apply π x
        refine ⟨(π u, π v), ?_, Prod.ext (hπ2 u) (hπ2 v)⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt_G, ?_⟩, ?_⟩
        · have hcol := hp.1.2
          rw [QuadGraph.map_edgeColor, hπ_symm] at hcol
          have hmap := congrArg (Option.map π) hcol
          simp only [Option.map_map, Option.map_some] at hmap
          have hid : (π ∘ π) = id := funext hπ2
          rw [hid, Option.map_id] at hmap
          exact hmap
        · simp only [isInt, decide_eq_false_iff_not, not_and] at hp ⊢
          intro hu' hv'
          exact hp.2 ((hπ_mem u).mp hu') ((hπ_mem v).mp hv')
      · intro p _; rw [map_sub, rename_X, rename_X]
    let I_c := univ.filter fun i : Fin (vs.length - 1) ↦
      (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = c
    let sgn : Fin (vs.length - 1) → ℝ := fun i ↦
      if vs[i.1] < vs[i.1 + 1] then 1 else -1
    have hint_eq : ∀ (G' : QuadGraph n), IsAltPath G' vs c₀ → EndLt G' vs c₀ →
        (∏ p ∈ (univ.filter (fun p : Fin n × Fin n ↦
            p.1 < p.2 ∧ G'.edgeColor c p.1 = some p.2)).filter (fun p ↦ isInt p = true),
          (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) =
        (∏ i ∈ I_c, sgn i) •
          ∏ i ∈ I_c, (X vs[i.1] - X vs[i.1 + 1] : MvPolynomial (Fin n) ℝ) := by
      intro G' hpath' hend'
      have hbij : (∏ p ∈ (univ.filter (fun p : Fin n × Fin n ↦
            p.1 < p.2 ∧ G'.edgeColor c p.1 = some p.2)).filter (fun p ↦ isInt p = true),
          (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) =
          ∏ i ∈ I_c, (X (min vs[i.1] vs[i.1 + 1]) - X (max vs[i.1] vs[i.1 + 1])) := by
        refine (Finset.prod_bij (fun i _ ↦ (min vs[i.1] vs[i.1 + 1], max vs[i.1] vs[i.1 + 1]))
          ?_ ?_ ?_ ?_).symm
        · intro i hi
          simp only [I_c, mem_filter, mem_univ, true_and] at hi
          have hne : vs[i.1] ≠ vs[i.1 + 1] :=
            hpath'.1.getElem_inj_iff.ne.mpr (by omega)
          have hlt : min vs[i.1] vs[i.1 + 1] < max vs[i.1] vs[i.1 + 1] := by
            rcases lt_or_gt_of_ne hne with h | h <;> simp [h]
          have hedge := hpath'.2.2 i.1 (by omega)
          rw [hi] at hedge
          have hedge_sym : G'.edgeColor c (min vs[i.1] vs[i.1 + 1]) =
              some (max vs[i.1] vs[i.1 + 1]) := by
            rcases lt_or_gt_of_ne hne with h | h
            · simp [h.le, hedge]
            · simp [h.le, G'.sym c hedge]
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt, hedge_sym⟩, ?_⟩
          simp only [isInt, decide_eq_true_eq]
          rcases lt_or_gt_of_ne hne with h | h <;>
            simp [h.le, List.getElem_mem]
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [I_c, mem_filter, mem_univ, true_and] at hi₁ hi₂
          have hne1 : vs[i₁.1] ≠ vs[i₁.1 + 1] := hpath'.1.getElem_inj_iff.ne.mpr (by omega)
          have hne2 : vs[i₂.1] ≠ vs[i₂.1 + 1] := hpath'.1.getElem_inj_iff.ne.mpr (by omega)
          have hmin := congrArg Prod.fst heq
          have hmax := congrArg Prod.snd heq
          have h1 : vs[i₁.1] = vs[i₂.1] ∨ vs[i₁.1] = vs[i₂.1 + 1] := by
            rcases lt_or_gt_of_ne hne1 with hlt1 | hlt1 <;>
            rcases lt_or_gt_of_ne hne2 with hlt2 | hlt2
            · left; simpa [hlt1.le, hlt2.le] using hmin
            · right; simpa [hlt1.le, hlt2.le] using hmin
            · right; simpa [hlt1.le, hlt2.le] using hmax
            · left; simpa [hlt1.le, hlt2.le] using hmax
          rcases h1 with heq' | heq'
          · exact Fin.ext (hpath'.1.getElem_inj_iff.mp heq')
          · exfalso
            have hi12 : i₁.1 = i₂.1 + 1 := hpath'.1.getElem_inj_iff.mp heq'
            have hmod : i₁.1 % 2 ≠ i₂.1 % 2 := by omega
            rw [← hi₁] at hi₂
            rcases Nat.mod_two_eq_zero_or_one i₁.1 with h1m | h1m <;>
            rcases Nat.mod_two_eq_zero_or_one i₂.1 with h2m | h2m
            · exact hmod (h1m.trans h2m.symm)
            · simp only [h1m, h2m] at hi₂; cases c₀ <;> cases hi₂
            · simp only [h1m, h2m] at hi₂; cases c₀ <;> cases hi₂
            · exact hmod (h1m.trans h2m.symm)
        · intro ⟨u, v⟩ hp
          simp only [mem_filter, mem_univ, true_and, isInt, decide_eq_true_eq] at hp
          obtain ⟨⟨huv, hcol⟩, hu, hv⟩ := hp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
          rcases edgeColor_mem_vs_of_isAltPath hpath' heven hend' hi hcol with
            hv' | ⟨_, _, hv_not, _, _⟩
          · by_cases hc : c = (if i % 2 = 0 then c₀ else !c₀)
            · have hi1 : i + 1 < vs.length := by
                by_contra hge
                have hi_last : i = vs.length - 1 := by omega
                obtain ⟨k, hk⟩ := heven
                have hmod : i % 2 = 1 := by omega
                have hc' : c = !c₀ := by simpa [hmod] using hc
                have hlast := (hend' hlen).2 v (by simp only [← hc', ← hi_last, hcol])
                exact hlast.1 hv
              have hv_eq : v = vs[i + 1] := by
                have hedge := hpath'.2.2 i hi1
                rw [← hc, hcol] at hedge
                exact Option.some.inj hedge
              subst hv_eq
              refine ⟨⟨i, by omega⟩,
                by simp only [I_c, mem_filter, mem_univ, true_and, hc.symm], ?_⟩
              simp only [min_eq_left huv.le, max_eq_right huv.le]
            · have hi0 : 0 < i := by
                by_contra h0
                have hiz : i = 0 := by omega
                subst hiz
                simp only [Nat.zero_mod, ↓reduceIte] at hc
                have hhc : c = !c₀ := by cases c₀ <;> cases c <;> simp at hc <;> rfl
                exact ((hend' hlen).1 v (by rw [← hhc]; exact hcol)).1 hv
              have hc_prev : (if (i - 1) % 2 = 0 then c₀ else !c₀) = c := by
                have hmod : (i - 1) % 2 ≠ i % 2 := by omega
                rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;>
                rcases Nat.mod_two_eq_zero_or_one (i - 1) with hm' | hm'
                · exact absurd (hm'.trans hm.symm) hmod
                · simp only [hm, ↓reduceIte] at hc; simp only [hm']
                  cases c₀ <;> cases c <;> simp at hc ⊢
                · simp only [hm] at hc; simp only [hm']
                  cases c₀ <;> cases c <;> simp at hc ⊢
                · exact absurd (hm'.trans hm.symm) hmod
              have hv_eq : v = vs[i - 1] := by
                have hprev := G'.sym _ (hpath'.2.2 (i - 1) (by omega))
                simp only [Nat.sub_add_cancel hi0, hc_prev, hcol] at hprev
                exact Option.some.inj hprev
              rw [hv_eq] at huv ⊢
              refine ⟨⟨i - 1, by omega⟩,
                by simp only [I_c, mem_filter, mem_univ, true_and, hc_prev], ?_⟩
              have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi0
              simp only [hsub, min_eq_right huv.le, max_eq_left huv.le]
          · exact absurd hv hv_not
        · intro i _; rfl
      rw [hbij, Algebra.smul_def, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [sgn]
      split_ifs with hlt
      · simp only [min_eq_left hlt.le, max_eq_right hlt.le, map_one, one_mul]
      · have hne : vs[i.1] ≠ vs[i.1 + 1] := hpath'.1.getElem_inj_iff.ne.mpr (by omega)
        have hgt : vs[i.1 + 1] < vs[i.1] := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp only [min_eq_right hgt.le, max_eq_left hgt.le, map_neg, map_one]
        ring
    have hint : rename π (∏ p ∈ E_G.filter (fun p ↦ isInt p = true),
          (X p.1 - X p.2 : MvPolynomial (Fin n) ℝ)) =
        ((-1 : ℝ) ^ #I_c) •
        ∏ p ∈ E_map.filter (fun p ↦ isInt p = true), (X p.1 - X p.2) := by
      rw [hint_eq G hpath hend, hint_eq (G.map π) hpath_map hend_map, map_smul, map_prod]
      have hprod_rev :
          (∏ i ∈ I_c, rename π (X vs[i.1] - X vs[i.1 + 1] : MvPolynomial (Fin n) ℝ)) =
          ((-1 : ℝ) ^ #I_c) •
            ∏ i ∈ I_c, (X vs[i.1] - X vs[i.1 + 1] : MvPolynomial (Fin n) ℝ) := by
        have hrev_bij : (∏ i ∈ I_c,
              rename π (X vs[i.1] - X vs[i.1 + 1] : MvPolynomial (Fin n) ℝ)) =
            ∏ i ∈ I_c, (-(X vs[i.1] - X vs[i.1 + 1] : MvPolynomial (Fin n) ℝ)) := by
          refine Finset.prod_bij (fun i _ ↦ ⟨vs.length - 2 - i.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [I_c, mem_filter, mem_univ, true_and] at hi ⊢
            obtain ⟨k, hk⟩ := heven
            have hmod : (vs.length - 2 - i.1) % 2 = i.1 % 2 := by omega
            simpa [hmod] using hi
          · intro i₁ _ i₂ _ heq
            have hval : vs.length - 2 - i₁.1 = vs.length - 2 - i₂.1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro j hj
            simp only [I_c, mem_filter, mem_univ, true_and] at hj
            refine ⟨⟨vs.length - 2 - j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [I_c, mem_filter, mem_univ, true_and]
            obtain ⟨k, hk⟩ := heven
            have hmod : (vs.length - 2 - j.1) % 2 = j.1 % 2 := by omega
            simpa [hmod] using hj
          · intro i _
            rw [map_sub, rename_X, rename_X, revPerm_apply_getElem hnd (by omega),
              revPerm_apply_getElem hnd (by omega)]
            have ha : vs.length - 1 - i.1 = vs.length - 2 - i.1 + 1 := by omega
            have hb : vs.length - 1 - (i.1 + 1) = vs.length - 2 - i.1 := by omega
            simp only [ha, hb]
            ring
        rw [hrev_bij, Finset.prod_neg]
        simp [Algebra.smul_def]
      rw [hprod_rev, smul_comm]
    rw [hint, hnonint, smul_mul_assoc]
  have hc_sum : #{i : Fin (vs.length - 1) | (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = true} +
      #{i : Fin (vs.length - 1) | (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = false} =
      vs.length - 1 := by
    have hdisj : Disjoint
        (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = true)
        (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = false) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; simp [h1] at h2
    rw [← card_union_of_disjoint hdisj]
    have hunion : (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = true) ∪
        (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = false) = univ := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases (if (i : ℕ) % 2 = 0 then c₀ else !c₀) <;> simp
    rw [hunion, card_fin]
  have hpoly_G : G.poly =
      (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.edgeColor true p.1 = some p.2),
        (X p.1 - X p.2)) *
      (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.edgeColor false p.1 = some p.2),
        (X p.1 - X p.2)) := rfl
  have hpoly_map : (G.map π).poly =
      (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (G.map π).edgeColor true p.1 = some p.2), (X p.1 - X p.2)) *
      (∏ p ∈ univ.filter (fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (G.map π).edgeColor false p.1 = some p.2), (X p.1 - X p.2)) := rfl
  rw [hpoly_G, map_mul, hcolor_prod true, hcolor_prod false, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← pow_add, hc_sum, ← hpoly_map]
  obtain ⟨k, hk⟩ := heven
  have hodd : Odd (vs.length - 1) := by
    have hk1 : 1 ≤ k := by omega
    refine ⟨k - 1, ?_⟩; omega
  rw [hodd.neg_one_pow, neg_one_smul]

theorem inDeg_eq_one_of_symmDiff {d : ℕ} {A₁ B₁ A₂ B₂ : Fin d → Fin n}
    (hA₁ : A₁ ∈ lowerSeqs B₁) (hA₂ : A₂ ∈ lowerSeqs B₂)
    (hB₁ : IsTopSet B₁) (hB₂ : IsTopSet B₂) (hne : B₁ ≠ B₂) :
    ∃ v : Fin n, (mkQuadGraph A₁ B₁ A₂ B₂ (mem_lowerSeqs.mp hA₁).1
      (isTopSet_iff.mp hB₁).1.injective (mem_lowerSeqs.mp hA₁).2.1
      (mem_lowerSeqs.mp hA₂).1 (isTopSet_iff.mp hB₂).1.injective
      (mem_lowerSeqs.mp hA₂).2.1).inDeg v = 1 := by
  have himg : univ.image B₁ ≠ univ.image B₂ :=
    fun h ↦ hne (strictMono_eq_of_image_eq (isTopSet_iff.mp hB₁).1 (isTopSet_iff.mp hB₂).1 h)
  have hsym : (univ.image B₁ \ univ.image B₂).Nonempty ∨
      (univ.image B₂ \ univ.image B₁).Nonempty := by
    by_contra h
    push Not at h
    apply himg
    ext x
    constructor <;> intro hx
    · by_contra hx2
      exact Finset.eq_empty_iff_forall_notMem.mp h.1 x (mem_sdiff.mpr ⟨hx, hx2⟩)
    · by_contra hx1
      exact Finset.eq_empty_iff_forall_notMem.mp h.2 x (mem_sdiff.mpr ⟨hx, hx1⟩)
  rcases hsym with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [mem_sdiff, mem_image, mem_image] at hv
    obtain ⟨⟨r, _, rfl⟩, hv2⟩ := hv
    refine ⟨B₁ r, ?_⟩
    dsimp only [QuadGraph.inDeg]
    rw [mkQuadGraph_m₁_B r]
    have hlt1 : A₁ r < B₁ r := seqLT_iff.mp (mem_lowerSeqs.mp hA₁).2.2 r
    have h2 : (match (mkQuadGraph A₁ B₁ A₂ B₂ (mem_lowerSeqs.mp hA₁).1
        (isTopSet_iff.mp hB₁).1.injective (mem_lowerSeqs.mp hA₁).2.1
        (mem_lowerSeqs.mp hA₂).1 (isTopSet_iff.mp hB₂).1.injective
        (mem_lowerSeqs.mp hA₂).2.1).m₂ (B₁ r) with
        | some u => if u < B₁ r then 1 else 0 | none => 0) = 0 := by
      by_cases hA2 : ∃ s, A₂ s = B₁ r
      · obtain ⟨s, hs⟩ := hA2
        rw [← hs, mkQuadGraph_m₂_A s]
        have hlt2 : A₂ s < B₂ s := seqLT_iff.mp (mem_lowerSeqs.mp hA₂).2.2 s
        rw [hs] at hlt2
        have hnot : ¬ B₂ s < A₂ s := by rw [hs]; omega
        simp only [hnot, ↓reduceIte]
      · rw [mkQuadGraph_m₂_none (fun s hs ↦ hA2 ⟨s, hs⟩)
          (fun s hs ↦ hv2 ⟨s, mem_univ s, hs⟩)]
    simp [hlt1, h2]
  · rw [mem_sdiff, mem_image, mem_image] at hv
    obtain ⟨⟨r, _, rfl⟩, hv1⟩ := hv
    refine ⟨B₂ r, ?_⟩
    dsimp only [QuadGraph.inDeg]
    rw [mkQuadGraph_m₂_B r]
    have hlt2 : A₂ r < B₂ r := seqLT_iff.mp (mem_lowerSeqs.mp hA₂).2.2 r
    have h1 : (match (mkQuadGraph A₁ B₁ A₂ B₂ (mem_lowerSeqs.mp hA₁).1
        (isTopSet_iff.mp hB₁).1.injective (mem_lowerSeqs.mp hA₁).2.1
        (mem_lowerSeqs.mp hA₂).1 (isTopSet_iff.mp hB₂).1.injective
        (mem_lowerSeqs.mp hA₂).2.1).m₁ (B₂ r) with
        | some u => if u < B₂ r then 1 else 0 | none => 0) = 0 := by
      by_cases hA1 : ∃ s, A₁ s = B₂ r
      · obtain ⟨s, hs⟩ := hA1
        rw [← hs, mkQuadGraph_m₁_A s]
        have hlt1 : A₁ s < B₁ s := seqLT_iff.mp (mem_lowerSeqs.mp hA₁).2.2 s
        rw [hs] at hlt1
        have hnot : ¬ B₁ s < A₁ s := by rw [hs]; omega
        simp only [hnot, ↓reduceIte]
      · rw [mkQuadGraph_m₁_none (fun s hs ↦ hA1 ⟨s, hs⟩)
          (fun s hs ↦ hv1 ⟨s, mem_univ s, hs⟩)]
    simp [hlt2, h1]

/-- Adjacency relation in `G` ignoring edge colors. -/
def quadAdj (G : QuadGraph n) (u v : Fin n) : Prop :=
  G.m₁ u = some v ∨ G.m₂ u = some v

theorem quadAdj_iff {G : QuadGraph n} {u v : Fin n} :
    quadAdj G u v ↔ G.m₁ u = some v ∨ G.m₂ u = some v := Iff.rfl

/-- Reflexive-transitive reachability relation in `G`. -/
@[expose] def quadReach (G : QuadGraph n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (quadAdj G) u v

theorem quadReach_symm {G : QuadGraph n} {u v : Fin n} (h : quadReach G u v) :
    quadReach G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with h1 | h2
    · exact Relation.ReflTransGen.single (Or.inl (G.sym₁ _ _ h1))
    · exact Relation.ReflTransGen.single (Or.inr (G.sym₂ _ _ h2))

theorem quadReach_map {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (u v : Fin n) :
    quadReach (G.map (revPerm vs hpath.1)) u v ↔ quadReach G u v := by
  let π := revPerm vs hpath.1
  have hπ_symm : π.symm = π := rfl
  have hvs_reach : ∀ {G' : QuadGraph n}, IsAltPath G' vs c₀ →
      ∀ i j : ℕ, (hi : i < vs.length) → (hj : j < vs.length) →
        quadReach G' vs[i] vs[j] := by
    intro G' hpath'
    have hstep : ∀ k : ℕ, (hk : k < vs.length) → quadReach G' vs[0] vs[k] := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        have hcol := hpath'.2.2 k hk
        cases hc : (if k % 2 = 0 then c₀ else !c₀)
        · rw [hc] at hcol; exact Or.inr hcol
        · rw [hc] at hcol; exact Or.inl hcol
    intro i j hi hj
    exact (quadReach_symm (hstep i hi)).trans (hstep j hj)
  have hπ_reach_of : ∀ {G' : QuadGraph n}, IsAltPath G' vs c₀ →
      ∀ x, quadReach G' (π x) x := by
    intro G' hpath' x
    by_cases hx : x ∈ vs
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [revPerm_apply_getElem hpath.1 hi]
      exact hvs_reach hpath' _ _ (by omega) hi
    · rw [revPerm_apply_notMem hpath.1 hx]
      exact Relation.ReflTransGen.refl
  have hstep_map : ∀ {G' : QuadGraph n} {π' : Perm (Fin n)},
      (∀ x, quadReach G' (π' x) x) →
      (∀ a b, quadAdj (G'.map π') a b → quadReach G' a b) := by
    intro G' π' hreach a b hab
    have hab' : quadAdj G' (π'.symm a) (π'.symm b) := by
      rcases hab with h1 | h2
      · simp only [QuadGraph.map, Option.map_eq_some_iff] at h1
        obtain ⟨w, hw, hwb⟩ := h1
        rw [← Equiv.eq_symm_apply] at hwb
        exact Or.inl (hwb ▸ hw)
      · simp only [QuadGraph.map, Option.map_eq_some_iff] at h2
        obtain ⟨w, hw, hwb⟩ := h2
        rw [← Equiv.eq_symm_apply] at hwb
        exact Or.inr (hwb ▸ hw)
    have h1 : quadReach G' a (π'.symm a) := by
      simpa using hreach (π'.symm a)
    have h2 : quadReach G' (π'.symm b) b := by
      simpa using quadReach_symm (hreach (π'.symm b))
    exact (h1.trans (Relation.ReflTransGen.single hab')).trans h2
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih => exact ih.trans (hstep_map (hπ_reach_of hpath) b c hbc)
  · intro h
    have hpath_map : IsAltPath (G.map π) vs c₀ := isAltPath_map hpath heven
    have hmap_map : (G.map π).map π = G := by
      have hπ2 : ∀ x, π (π x) = x := fun x ↦ by
        simpa [hπ_symm] using Equiv.apply_symm_apply π x
      apply QuadGraph.ext <;> funext x <;>
        simp [QuadGraph.map, hπ_symm, Option.map_map, Function.comp_def, hπ2]
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.trans (hstep_map (hπ_reach_of hpath_map) b c ?_)
      rw [hmap_map]
      exact hbc

theorem inDeg_eq_one_in_vs {G : QuadGraph n} {vs : List (Fin n)} {c₀ : Bool}
    (hpath : IsAltPath G vs c₀) (heven : Even vs.length) (hend : EndLt G vs c₀) :
    ∃ v ∈ vs, G.inDeg v = 1 := by
  have hlen := hpath.2.1
  have hsum_vs : ∑ v ∈ vs.toFinset, G.inDeg v = vs.length - 1 := by
    have hbij : ∑ v ∈ vs.toFinset, G.inDeg v = ∑ i : Fin vs.length, G.inDeg vs[i.1] := by
      refine (Finset.sum_bij (fun i _ ↦ vs[i.1]) ?_ ?_ ?_ ?_).symm
      · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
      · intro i₁ _ i₂ _ heq; exact Fin.ext (hpath.1.getElem_inj_iff.mp heq)
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
        exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
      · intro i _; rfl
    rw [hbij]
    let f : Bool → Fin vs.length → ℕ := fun c i ↦
      match G.edgeColor c vs[i.1] with | some u => if u < vs[i.1] then 1 else 0 | none => 0
    have hsplit : (∑ i : Fin vs.length, G.inDeg vs[i.1]) =
        ∑ c : Bool, ∑ i : Fin vs.length, f c i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [QuadGraph.inDeg, f, QuadGraph.edgeColor]
      simp
    rw [hsplit]
    have hcolor : ∀ c : Bool, (∑ i : Fin vs.length, f c i) =
        #{j : Fin (vs.length - 1) | (if (j : ℕ) % 2 = 0 then c₀ else !c₀) = c} := by
      intro c
      let I_c := univ.filter fun j : Fin (vs.length - 1) ↦
        (if (j : ℕ) % 2 = 0 then c₀ else !c₀) = c
      let maxIdx : Fin (vs.length - 1) → Fin vs.length := fun j ↦
        if vs[j.1] < vs[j.1 + 1] then ⟨j.1 + 1, by omega⟩ else ⟨j.1, by omega⟩
      have hmaxIdx_val : ∀ j : Fin (vs.length - 1),
          vs[(maxIdx j).1] = max vs[j.1] vs[j.1 + 1] := fun j ↦ by
        dsimp only [maxIdx]
        split_ifs with h
        · simp [h.le]
        · simp [not_lt.mp h]
      have hminIdx_edge : ∀ j ∈ I_c,
          G.edgeColor c vs[(maxIdx j).1] = some (min vs[j.1] vs[j.1 + 1]) := by
        intro j hj
        simp only [I_c, mem_filter, mem_univ, true_and] at hj
        have hedge := hpath.2.2 j.1 (by omega)
        rw [hj] at hedge
        dsimp only [maxIdx]
        split_ifs with h
        · simp [h.le, G.sym c hedge]
        · simp [not_lt.mp h, hedge]
      have hmaxIdx_inj : ∀ j₁ ∈ I_c, ∀ j₂ ∈ I_c, maxIdx j₁ = maxIdx j₂ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hv1 := hminIdx_edge j₁ hj₁
        have hv2 := hminIdx_edge j₂ hj₂
        have hvs_eq : vs[(maxIdx j₂).1] = vs[(maxIdx j₁).1] := by
          congr 1; exact congrArg Fin.val heq.symm
        rw [hvs_eq, hv1] at hv2
        have hmin_eq : min vs[j₁.1] vs[j₁.1 + 1] = min vs[j₂.1] vs[j₂.1 + 1] :=
          Option.some.inj hv2
        have h1_lt : vs[j₁.1] < vs[j₁.1 + 1] ∨ vs[j₁.1 + 1] < vs[j₁.1] :=
          lt_or_gt_of_ne (hpath.1.getElem_inj_iff.ne.mpr (by omega))
        have h2_lt : vs[j₂.1] < vs[j₂.1 + 1] ∨ vs[j₂.1 + 1] < vs[j₂.1] :=
          lt_or_gt_of_ne (hpath.1.getElem_inj_iff.ne.mpr (by omega))
        simp only [I_c, mem_filter, mem_univ, true_and] at hj₁ hj₂
        rcases h1_lt with h1 | h1 <;> rcases h2_lt with h2 | h2
        · simp only [min_eq_left h1.le, min_eq_left h2.le] at hmin_eq
          exact Fin.ext (hpath.1.getElem_inj_iff.mp hmin_eq)
        · simp only [min_eq_left h1.le, min_eq_right h2.le] at hmin_eq
          exfalso
          have heq_idx : j₁.1 = j₂.1 + 1 := hpath.1.getElem_inj_iff.mp hmin_eq
          have hmod : j₁.1 % 2 ≠ j₂.1 % 2 := by omega
          rw [← hj₁] at hj₂
          cases c₀ <;> cases c <;> simp_all
        · simp only [min_eq_right h1.le, min_eq_left h2.le] at hmin_eq
          exfalso
          have heq_idx : j₁.1 + 1 = j₂.1 := hpath.1.getElem_inj_iff.mp hmin_eq
          have hmod : j₁.1 % 2 ≠ j₂.1 % 2 := by omega
          rw [← hj₁] at hj₂
          cases c₀ <;> cases c <;> simp_all
        · simp only [min_eq_right h1.le, min_eq_right h2.le] at hmin_eq
          exact Fin.ext (by have := hpath.1.getElem_inj_iff.mp hmin_eq; omega)
      have hf_eq_one : ∀ j ∈ I_c, f c (maxIdx j) = 1 := by
        intro j hj
        dsimp only [f]
        rw [hminIdx_edge j hj, hmaxIdx_val j]
        have hne : vs[j.1] ≠ vs[j.1 + 1] := hpath.1.getElem_inj_iff.ne.mpr (by omega)
        have hlt : min vs[j.1] vs[j.1 + 1] < max vs[j.1] vs[j.1 + 1] := by
          rcases lt_or_gt_of_ne hne with h | h <;> simp [h]
        simp [hlt]
      have hf_eq_zero : ∀ i : Fin vs.length, i ∉ I_c.image maxIdx → f c i = 0 := by
        intro i hi
        dsimp only [f]
        cases hcol : G.edgeColor c vs[i.1] with
        | none => rfl
        | some u =>
          by_cases hlt : u < vs[i.1]
          · exfalso
            apply hi
            rw [mem_image]
            rcases edgeColor_mem_vs_of_isAltPath hpath heven hend i.2 hcol with
              hu_mem | ⟨_, hi0, _, h0, h1⟩
            · by_cases hc : c = (if i.1 % 2 = 0 then c₀ else !c₀)
              · have hi1 : i.1 + 1 < vs.length := by
                  by_contra hge
                  have hi_last : i.1 = vs.length - 1 := by omega
                  obtain ⟨k, hk⟩ := heven
                  have hmod : i.1 % 2 = 1 := by omega
                  have hc' : c = !c₀ := by simpa [hmod] using hc
                  have hlast := (hend hlen).2 u (by simp only [← hc', ← hi_last, hcol])
                  have hlt_u : vs[i.1] < u := by
                    have hvs_last : vs[i.1] = vs[vs.length - 1] := by congr 1
                    rw [hvs_last]; exact hlast.2.2
                  exact absurd hlt (not_lt_of_gt hlt_u)
                have hu_eq : u = vs[i.1 + 1] := by
                  have hedge := hpath.2.2 i.1 hi1
                  rw [← hc, hcol] at hedge
                  exact Option.some.inj hedge
                refine ⟨⟨i.1, by omega⟩, by simp [I_c, hc], ?_⟩
                dsimp only [maxIdx]
                have hnot : ¬ vs[i.1] < vs[i.1 + 1] := by rw [← hu_eq]; omega
                simp [hnot]
              · have hi0 : 0 < i.1 := by
                  by_contra h0
                  have hiz : i.1 = 0 := by omega
                  have hc' : c = !c₀ := by
                    have hmod : i.1 % 2 = 0 := by omega
                    rcases Bool.dichotomy c₀ with rfl | rfl <;>
                      rcases Bool.dichotomy c with rfl | rfl <;> simp [hmod] at hc ⊢
                  have hfirst := (hend hlen).1 u (by simp only [← hc', ← hiz]; exact hcol)
                  have hlt_u : vs[i.1] < u := by
                    have hvs0 : vs[i.1] = vs[0] := by congr 1
                    rw [hvs0]; exact hfirst.2.1
                  exact absurd hlt (not_lt_of_gt hlt_u)
                have hc_prev : (if (i.1 - 1) % 2 = 0 then c₀ else !c₀) = c := by
                  have hmod : (i.1 - 1) % 2 ≠ i.1 % 2 := by omega
                  rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm <;>
                  rcases Nat.mod_two_eq_zero_or_one (i.1 - 1) with hm' | hm'
                  · exact absurd (hm'.trans hm.symm) hmod
                  · rcases Bool.dichotomy c₀ with rfl | rfl <;>
                      rcases Bool.dichotomy c with rfl | rfl <;> simp [hm, hm'] at hc ⊢
                  · rcases Bool.dichotomy c₀ with rfl | rfl <;>
                      rcases Bool.dichotomy c with rfl | rfl <;> simp [hm, hm'] at hc ⊢
                  · exact absurd (hm'.trans hm.symm) hmod
                have hu_eq : u = vs[i.1 - 1] := by
                  have hprev := G.sym _ (hpath.2.2 (i.1 - 1) (by omega))
                  have hvs_eq : vs[(i.1 - 1) + 1] = vs[i.1] := by congr 1; omega
                  rw [hvs_eq, hc_prev, hcol] at hprev
                  exact Option.some.inj hprev
                refine ⟨⟨i.1 - 1, by omega⟩, by simp [I_c, hc_prev], ?_⟩
                dsimp only [maxIdx]
                have hsub : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel hi0
                have hlt' : vs[i.1 - 1] < vs[i.1 - 1 + 1] := by
                  have hvs_eq : vs[i.1 - 1 + 1] = vs[i.1] := by congr 1
                  rw [hvs_eq, ← hu_eq]; exact hlt
                simp only [hlt', ↓reduceIte]
                exact Fin.ext hsub
            · rcases hi0 with hi0 | hi0
              · simp only [hi0] at hlt; exact absurd hlt (not_lt_of_gt h0)
              · simp only [hi0] at hlt; exact absurd hlt (not_lt_of_gt h1)
          · simp [hlt]
      rw [← Finset.sum_subset (subset_univ (I_c.image maxIdx)) (fun i _ hi ↦ hf_eq_zero i hi)]
      rw [Finset.sum_image hmaxIdx_inj]
      rw [Finset.sum_congr rfl hf_eq_one, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Fintype.sum_bool, hcolor true, hcolor false]
    have hdisj : Disjoint
        (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = true)
        (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = false) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
    rw [← card_union_of_disjoint hdisj]
    have hunion : (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = true) ∪
        (univ.filter fun i : Fin (vs.length - 1) ↦
          (if (i : ℕ) % 2 = 0 then c₀ else !c₀) = false) = univ := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases (if (i : ℕ) % 2 = 0 then c₀ else !c₀) <;> simp
    rw [hunion, card_fin]
  obtain ⟨k, hk⟩ := heven
  have hodd : Odd (vs.length - 1) := ⟨k - 1, by omega⟩
  by_contra hnone
  push Not at hnone
  have heven_sum : Even (∑ v ∈ vs.toFinset, G.inDeg v) := by
    have h2 : ∀ v ∈ vs.toFinset, ∃ m, G.inDeg v = 2 * m := by
      intro v hv
      have hne1 := hnone v (List.mem_toFinset.mp hv)
      have hle2 : G.inDeg v ≤ 2 := by
        dsimp only [QuadGraph.inDeg]
        cases G.m₁ v <;> cases G.m₂ v <;> simp <;> split_ifs <;> omega
      rcases (by omega : G.inDeg v = 0 ∨ G.inDeg v = 2) with h0 | h2
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    let m : Fin n → ℕ := fun v ↦ G.inDeg v / 2
    have hm : ∀ v ∈ vs.toFinset, G.inDeg v = 2 * m v := fun v hv ↦ by
      obtain ⟨k, hk⟩ := h2 v hv
      dsimp only [m]
      omega
    rw [Finset.sum_congr rfl hm, ← Finset.mul_sum]
    exact even_two_mul _
  rw [hsum_vs] at heven_sum
  exact Nat.not_even_iff_odd.mpr hodd heven_sum

end GraphInvolution

end

end Papers.arxiv_1406_0142
