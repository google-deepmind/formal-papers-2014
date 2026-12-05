module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan and Nerses A. Khachatryan,
   "Interval Total Colorings of Complete Multipartite Graphs and Hypercubes", arXiv:1408.2317 (v1),
   https://arxiv.org/abs/1408.2317. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2317.CompleteGraph
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Shared Equipartite Arithmetic, Isomorphisms, and Total-Coloring Builders

This module provides modular-arithmetic cancellation helpers, canonical graph isomorphisms
`completeEquipartiteGraphTwoIso` and `completeEquipartiteGraphOneIso`, and the symmetric
equipartite total-coloring builder `mkEquipartiteTotalColoring` with its closed-star spectrum
characterization over `SimpleGraph.completeEquipartiteGraph`.

## Main declarations

- `Papers.«arxiv-1408.2317».equipartite_mod_add_cancel`,
  `Papers.«arxiv-1408.2317».base_mul_div_unique`: modular cancellation and base-`M`
  quotient-remainder uniqueness helpers.
- `Papers.«arxiv-1408.2317».cyclic_diff_nz`, `Papers.«arxiv-1408.2317».cyclic_diff_inj_v`,
  `Papers.«arxiv-1408.2317».cyclic_diff_inj_u`,
  `Papers.«arxiv-1408.2317».ordered_cyclic_diff_sub_one_lt`: cyclic difference injectivity helpers.
- `Papers.«arxiv-1408.2317».degree_completeEquipartiteGraph_fin`,
  `Papers.«arxiv-1408.2317».isRegularOfDegree_completeEquipartiteGraph`: degree and regularity of
  `completeEquipartiteGraph r n`.
- `Papers.«arxiv-1408.2317».completeEquipartiteGraphTwoIso`,
  `Papers.«arxiv-1408.2317».completeEquipartiteGraphOneIso`: canonical isomorphisms
  $K_{n, n} \simeq K_{n, \dots, n}$ ($r = 2$) and $K_r \simeq K_{1, \dots, 1}$ ($n = 1$).
- `Papers.«arxiv-1408.2317».mkEquipartiteTotalColoring`,
  `Papers.«arxiv-1408.2317».closedStarSpectrum_mkEquipartite`,
  `Papers.«arxiv-1408.2317».exists_preimage_of_mem_closedStarSpectrum_eq`: equipartite
  total-coloring constructor and closed-star spectrum characterization.

## Source correspondence

- Shared infrastructure for Theorem 3 (`main.tex` lines 161–172),
  Theorem 10 (`main.tex` lines 438–694), and Theorem 11
  (`main.tex` lines 706–1124).
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

/-! ### Shared arithmetic and modular helpers -/

section EquipartiteArithmetic

/-- Cancellation of `c` in `(a + c) % n = (b + c) % n` when `a, b, c < n`. -/
lemma equipartite_mod_add_cancel {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (heq : (a + c) % n = (b + c) % n) : a = b := by
  have hsub : ∀ {x : ℕ}, x < n → ¬(x + c < n) → (x + c) % n = x + c - n := by
    intro x _ hge
    have hrw : x + c = (x + c - n) + n := by omega
    conv_lhs => rw [hrw]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : a + c < n <;> by_cases h2 : b + c < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_of_lt h1, hsub hb h2] at heq; omega
  · rw [hsub ha h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [hsub ha h1, hsub hb h2] at heq; omega

/-- Uniqueness of quotient and remainder in base `M` (`b₁, b₂ < M`, `a₁ * M + b₁ = a₂ * M + b₂`).
-/
lemma base_mul_div_unique {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (heq : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : a₁ * M + M ≤ a₂ * M := by
        simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right M h
      omega
    · have : a₂ * M + M ≤ a₁ * M := by
        simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right M h
      omega
  subst ha
  exact ⟨rfl, by omega⟩

/-- Closed-form expression for cyclic residue difference `(v + r - u) % r`. -/
lemma cyclic_diff_val {r u v : ℕ} (hu : u < r) (hv : v < r) :
    (v + r - u) % r = if u ≤ v then v - u else v + r - u := by
  by_cases h : u ≤ v
  · rw [ite_eq_left h]
    have heq : v + r - u = (v - u) + r := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- Nonzero bounds for `(v + r - u) % r` when `u ≠ v` and `u, v < r`. -/
lemma cyclic_diff_nz {r u v : ℕ} (hu : u < r) (hv : v < r) (hne : u ≠ v) :
    1 ≤ (v + r - u) % r ∧ (v + r - u) % r < r := by
  rw [cyclic_diff_val hu hv]; split_ifs <;> omega

/-- Injectivity of `(v + r - u) % r - 1` in `v` for fixed `u`. -/
lemma cyclic_diff_inj_v {r u v₁ v₂ : ℕ} (hu : u < r) (hv₁ : v₁ < r) (hv₂ : v₂ < r)
    (h1 : u ≠ v₁) (h2 : u ≠ v₂) (heq : (v₁ + r - u) % r - 1 = (v₂ + r - u) % r - 1) :
    v₁ = v₂ := by
  rw [cyclic_diff_val hu hv₁, cyclic_diff_val hu hv₂] at heq
  split_ifs at heq <;> omega

/-- Injectivity of `(v + r - u) % r - 1` in `u` for fixed `v`. -/
lemma cyclic_diff_inj_u {r u₁ u₂ v : ℕ} (hu₁ : u₁ < r) (hu₂ : u₂ < r) (hv : v < r)
    (h1 : u₁ ≠ v) (h2 : u₂ ≠ v) (heq : (v + r - u₁) % r - 1 = (v + r - u₂) % r - 1) :
    u₁ = u₂ := by
  rw [cyclic_diff_val hu₁ hv, cyclic_diff_val hu₂ hv] at heq
  split_ifs at heq <;> omega

/-- Upper bound `(v + r - u) % r - 1 < r - 1` for ordered `i, j : Fin r`. -/
lemma ordered_cyclic_diff_sub_one_lt {r : ℕ} (P : Prop) [Decidable P]
    {i j : Fin r} (hne : i.val ≠ j.val) :
    (let u := if P then i.val else j.val
     let v := if P then j.val else i.val
     (v + r - u) % r - 1) < r - 1 := by
  by_cases hP : P
  · simp only [ite_true, hP]; have := (cyclic_diff_nz i.isLt j.isLt hne).2; omega
  · simp only [ite_false, hP]; have := (cyclic_diff_nz j.isLt i.isLt hne.symm).2; omega

end EquipartiteArithmetic

/-! ### Structural helpers on `completeEquipartiteGraph r n` -/

section EquipartiteBasics

/-- Every vertex of `completeEquipartiteGraph r n` has degree `(r - 1) * n`. -/
lemma degree_completeEquipartiteGraph_fin {r n : ℕ} (v : Fin r × Fin n) :
    (completeEquipartiteGraph r n).degree v = (r - 1) * n :=
  degree_completeEquipartiteGraph v

/-- `completeEquipartiteGraph r n` is `(r - 1) * n`-regular. -/
lemma isRegularOfDegree_completeEquipartiteGraph (r n : ℕ) :
    (completeEquipartiteGraph r n).IsRegularOfDegree ((r - 1) * n) :=
  fun v ↦ degree_completeEquipartiteGraph_fin v

/-- Canonical graph isomorphism between `completeEquipartiteGraph 2 n` and
`completeBipartiteGraph (Fin n) (Fin n)`. -/
def completeEquipartiteGraphTwoIso (n : ℕ) :
    completeEquipartiteGraph 2 n ≃g completeBipartiteGraph (Fin n) (Fin n) where
  toFun v := if v.1.val = 0 then Sum.inl v.2 else Sum.inr v.2
  invFun
    | Sum.inl p => (⟨0, by decide⟩, p)
    | Sum.inr q => (⟨1, by decide⟩, q)
  left_inv v := by
    rcases v with ⟨⟨i, hi⟩, p⟩
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> rfl
  right_inv
    | Sum.inl p => rfl
    | Sum.inr q => rfl
  map_rel_iff' := by
    rintro ⟨⟨i, hi⟩, p⟩ ⟨⟨j, hj⟩, q⟩
    have hi01 : i = 0 ∨ i = 1 := by omega
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl <;> simp

@[simp]
lemma completeEquipartiteGraphTwoIso_apply (n : ℕ) (v : Fin 2 × Fin n) :
    completeEquipartiteGraphTwoIso n v = if v.1.val = 0 then Sum.inl v.2 else Sum.inr v.2 :=
  rfl

@[simp]
lemma completeEquipartiteGraphTwoIso_symm_inl (n : ℕ) (p : Fin n) :
    (completeEquipartiteGraphTwoIso n).symm (Sum.inl p) = (⟨0, by decide⟩, p) :=
  rfl

@[simp]
lemma completeEquipartiteGraphTwoIso_symm_inr (n : ℕ) (q : Fin n) :
    (completeEquipartiteGraphTwoIso n).symm (Sum.inr q) = (⟨1, by decide⟩, q) :=
  rfl

/-- Canonical graph isomorphism between `completeEquipartiteGraph r 1` and
`(⊤ : SimpleGraph (Fin r))`. -/
def completeEquipartiteGraphOneIso (r : ℕ) :
    completeEquipartiteGraph r 1 ≃g (⊤ : SimpleGraph (Fin r)) where
  toFun v := v.1
  invFun i := (i, 0)
  left_inv v := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp

@[simp]
lemma completeEquipartiteGraphOneIso_apply (r : ℕ) (v : Fin r × Fin 1) :
    completeEquipartiteGraphOneIso r v = v.1 :=
  rfl

@[simp]
lemma completeEquipartiteGraphOneIso_symm_apply (r : ℕ) (i : Fin r) :
    (completeEquipartiteGraphOneIso r).symm i = (i, 0) :=
  rfl

/-- Construct a proper total coloring of `completeEquipartiteGraph r n` from a vertex coloring
`vc` and an edge coloring `ec` defined on ordered part pairs `(i, p, j, q)` with `i.val < j.val`
(and automatically symmetrized when `j.val < i.val`). -/
def mkEquipartiteTotalColoring {r n t : ℕ}
    (vc : Fin r → Fin n → ℕ) (ec : Fin r → Fin n → Fin r → Fin n → ℕ)
    (hvc_lt : ∀ i p, vc i p < t)
    (hec_lt : ∀ i p j q, i.val < j.val → ec i p j q < t)
    (hvv : ∀ i p j q, i.val < j.val → vc i p ≠ vc j q)
    (hve_lo : ∀ i p j q, i.val < j.val → vc i p ≠ ec i p j q)
    (hve_hi : ∀ i p j q, i.val < j.val → vc j q ≠ ec i p j q)
    (hee : ∀ u₁ u₂ u₃ : Fin r × Fin n, u₁.1 ≠ u₂.1 → u₁.1 ≠ u₃.1 → u₂ ≠ u₃ →
      (if u₁.1.val < u₂.1.val then ec u₁.1 u₁.2 u₂.1 u₂.2 else ec u₂.1 u₂.2 u₁.1 u₁.2) ≠
      (if u₁.1.val < u₃.1.val then ec u₁.1 u₁.2 u₃.1 u₃.2 else ec u₃.1 u₃.2 u₁.1 u₁.2)) :
    (completeEquipartiteGraph r n).totalGraph.Coloring (Fin t) :=
  let ecSymm (u v : Fin r × Fin n) : ℕ :=
    if u.1.val < v.1.val then ec u.1 u.2 v.1 v.2 else ec v.1 v.2 u.1 u.2
  mkTotalColoringSymm (G := completeEquipartiteGraph r n)
    (fun u ↦ vc u.1 u.2) ecSymm
    (fun u v hadj ↦ by
      have hne : u.1.val ≠ v.1.val := fun h ↦ hadj (Fin.ext h)
      dsimp [ecSymm]; split_ifs <;> first | rfl | omega)
    (fun u ↦ hvc_lt u.1 u.2)
    (fun u v hadj ↦ by
      have hne : u.1.val ≠ v.1.val := fun h ↦ hadj (Fin.ext h)
      dsimp [ecSymm]; split_ifs with h
      · exact hec_lt u.1 u.2 v.1 v.2 h
      · exact hec_lt v.1 v.2 u.1 u.2 (by omega))
    (fun u v hadj ↦ by
      have hne : u.1.val ≠ v.1.val := fun h ↦ hadj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact hvv u.1 u.2 v.1 v.2 h
      · exact (hvv v.1 v.2 u.1 u.2 h).symm)
    (fun u v hadj ↦ by
      have hne : u.1.val ≠ v.1.val := fun h ↦ hadj (Fin.ext h)
      dsimp [ecSymm]; split_ifs with h
      · exact hve_lo u.1 u.2 v.1 v.2 h
      · exact hve_hi v.1 v.2 u.1 u.2 (by omega))
    (fun u w₁ w₂ h1 h2 hne ↦ hee u w₁ w₂ h1 h2 hne)

/-- Definitional characterization of `mkEquipartiteTotalColoring` on vertex and edge inputs. -/
lemma mkEquipartiteTotalColoring_def {r n t : ℕ}
    (vc : Fin r → Fin n → ℕ) (ec : Fin r → Fin n → Fin r → Fin n → ℕ)
    (hvc_lt : ∀ i p, vc i p < t)
    (hec_lt : ∀ i p j q, i.val < j.val → ec i p j q < t)
    (hvv : ∀ i p j q, i.val < j.val → vc i p ≠ vc j q)
    (hve_lo : ∀ i p j q, i.val < j.val → vc i p ≠ ec i p j q)
    (hve_hi : ∀ i p j q, i.val < j.val → vc j q ≠ ec i p j q)
    (hee : ∀ u₁ u₂ u₃ : Fin r × Fin n, u₁.1 ≠ u₂.1 → u₁.1 ≠ u₃.1 → u₂ ≠ u₃ →
      (if u₁.1.val < u₂.1.val then ec u₁.1 u₁.2 u₂.1 u₂.2 else ec u₂.1 u₂.2 u₁.1 u₁.2) ≠
      (if u₁.1.val < u₃.1.val then ec u₁.1 u₁.2 u₃.1 u₃.2 else ec u₃.1 u₃.2 u₁.1 u₁.2)) :
    (∀ u, (mkEquipartiteTotalColoring vc ec hvc_lt hec_lt hvv hve_lo hve_hi hee
      (Sum.inl u)).val = vc u.1 u.2) ∧
    (∀ ⦃u v⦄ (hadj : (completeEquipartiteGraph r n).Adj u v),
      (mkEquipartiteTotalColoring vc ec hvc_lt hec_lt hvv hve_lo hve_hi hee
        (Sum.inr ⟨s(u, v), (completeEquipartiteGraph r n).mem_edgeSet.mpr hadj⟩)).val =
        if u.1.val < v.1.val then ec u.1 u.2 v.1 v.2 else ec v.1 v.2 u.1 u.2) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by dsimp [mkEquipartiteTotalColoring]; rw [mkTotalColoringSymm_inr]⟩

@[simp]
lemma mkEquipartiteTotalColoring_inl_val {r n t : ℕ}
    (vc : Fin r → Fin n → ℕ) (ec : Fin r → Fin n → Fin r → Fin n → ℕ)
    (hvc_lt : ∀ i p, vc i p < t)
    (hec_lt : ∀ i p j q, i.val < j.val → ec i p j q < t)
    (hvv : ∀ i p j q, i.val < j.val → vc i p ≠ vc j q)
    (hve_lo : ∀ i p j q, i.val < j.val → vc i p ≠ ec i p j q)
    (hve_hi : ∀ i p j q, i.val < j.val → vc j q ≠ ec i p j q)
    (hee : ∀ u₁ u₂ u₃ : Fin r × Fin n, u₁.1 ≠ u₂.1 → u₁.1 ≠ u₃.1 → u₂ ≠ u₃ →
      (if u₁.1.val < u₂.1.val then ec u₁.1 u₁.2 u₂.1 u₂.2 else ec u₂.1 u₂.2 u₁.1 u₁.2) ≠
      (if u₁.1.val < u₃.1.val then ec u₁.1 u₁.2 u₃.1 u₃.2 else ec u₃.1 u₃.2 u₁.1 u₁.2))
    (u : Fin r × Fin n) :
    (mkEquipartiteTotalColoring vc ec hvc_lt hec_lt hvv hve_lo hve_hi hee (Sum.inl u)).val =
      vc u.1 u.2 :=
  rfl

/-- Evaluation of `mkEquipartiteTotalColoring` on an edge of `completeEquipartiteGraph r n`. -/
lemma mkEquipartiteTotalColoring_inr_val {r n t : ℕ}
    (vc : Fin r → Fin n → ℕ) (ec : Fin r → Fin n → Fin r → Fin n → ℕ)
    (hvc_lt : ∀ i p, vc i p < t)
    (hec_lt : ∀ i p j q, i.val < j.val → ec i p j q < t)
    (hvv : ∀ i p j q, i.val < j.val → vc i p ≠ vc j q)
    (hve_lo : ∀ i p j q, i.val < j.val → vc i p ≠ ec i p j q)
    (hve_hi : ∀ i p j q, i.val < j.val → vc j q ≠ ec i p j q)
    (hee : ∀ u₁ u₂ u₃ : Fin r × Fin n, u₁.1 ≠ u₂.1 → u₁.1 ≠ u₃.1 → u₂ ≠ u₃ →
      (if u₁.1.val < u₂.1.val then ec u₁.1 u₁.2 u₂.1 u₂.2 else ec u₂.1 u₂.2 u₁.1 u₁.2) ≠
      (if u₁.1.val < u₃.1.val then ec u₁.1 u₁.2 u₃.1 u₃.2 else ec u₃.1 u₃.2 u₁.1 u₁.2))
    {u v : Fin r × Fin n} (he : s(u, v) ∈ (completeEquipartiteGraph r n).edgeSet) :
    (mkEquipartiteTotalColoring vc ec hvc_lt hec_lt hvv hve_lo hve_hi hee
      (Sum.inr ⟨s(u, v), he⟩)).val =
      if u.1.val < v.1.val then ec u.1 u.2 v.1 v.2 else ec v.1 v.2 u.1 u.2 := by
  dsimp [mkEquipartiteTotalColoring]
  rw [mkTotalColoringSymm_inr]

/-- Definitional characterization of `closedStarSpectrum` for `mkEquipartiteTotalColoring`. -/
lemma closedStarSpectrum_mkEquipartite {r n t : ℕ}
    (vc : Fin r → Fin n → ℕ) (ec : Fin r → Fin n → Fin r → Fin n → ℕ)
    (hvc_lt : ∀ i p, vc i p < t)
    (hec_lt : ∀ i p j q, i.val < j.val → ec i p j q < t)
    (hvv : ∀ i p j q, i.val < j.val → vc i p ≠ vc j q)
    (hve_lo : ∀ i p j q, i.val < j.val → vc i p ≠ ec i p j q)
    (hve_hi : ∀ i p j q, i.val < j.val → vc j q ≠ ec i p j q)
    (hee : ∀ u₁ u₂ u₃ : Fin r × Fin n, u₁.1 ≠ u₂.1 → u₁.1 ≠ u₃.1 → u₂ ≠ u₃ →
      (if u₁.1.val < u₂.1.val then ec u₁.1 u₁.2 u₂.1 u₂.2 else ec u₂.1 u₂.2 u₁.1 u₁.2) ≠
      (if u₁.1.val < u₃.1.val then ec u₁.1 u₁.2 u₃.1 u₃.2 else ec u₃.1 u₃.2 u₁.1 u₁.2))
    (u : Fin r × Fin n) (k : ℕ) :
    k ∈ closedStarSpectrum (completeEquipartiteGraph r n)
      (mkEquipartiteTotalColoring vc ec hvc_lt hec_lt hvv hve_lo hve_hi hee) u ↔
      k = vc u.1 u.2 ∨ ∃ v : Fin r × Fin n, u.1 ≠ v.1 ∧
        k = (if u.1.val < v.1.val then ec u.1 u.2 v.1 v.2 else ec v.1 v.2 u.1 u.2) := by
  rw [mem_closedStarSpectrum]
  constructor
  · rintro (h | ⟨w, hadj, h⟩)
    · exact Or.inl h.symm
    · refine Or.inr ⟨w, hadj, ?_⟩
      dsimp only [mkEquipartiteTotalColoring] at h
      rw [mkTotalColoringSymm_inr] at h
      exact h.symm
  · rintro (rfl | ⟨v, hne, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨v, hne, ?_⟩
      dsimp only [mkEquipartiteTotalColoring]
      rw [mkTotalColoringSymm_inr]

/-- Every color value in `closedStarSpectrum G C v` is realized by some vertex or edge of `G`. -/
lemma exists_preimage_of_mem_closedStarSpectrum_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (C : G.totalGraph.Coloring (Fin t))
    {v : V} {c : Fin t} (hmem : c.val ∈ closedStarSpectrum G C v) :
    ∃ z : V ⊕ G.edgeSet, C z = c := by
  obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hmem
  · exact ⟨Sum.inl v, Fin.ext h⟩
  · exact ⟨Sum.inr ⟨s(v, w), G.mem_edgeSet.mpr hadj⟩, Fin.ext h⟩

end EquipartiteBasics

end Papers.arxiv_1408_2317
