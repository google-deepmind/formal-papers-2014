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

public import Papers.arxiv_1402_4601.Defs

import PaperLib.Combinatorics.Quiver.Subpath
import PaperLib.FieldTheory.Transcendence.RationalFunctionField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Combinatorics.Quiver.LoopPower

/-!
# Effective Dimension of Truncated Path Semigroups

This module formalizes Section 3 of Love Forsberg's *Effective Representations of Path Semigroups*,
establishing the exact minimal effective dimension of the truncated path semigroup
`P_N = P(Q) / J^N` over characteristic-zero or uncountable fields, together with eventual
linearity in `N`.

## Main declarations

* `Papers.arxiv_1402_4601.pathImageSubmodule`, `vertexPathImageSubmodule`: filtration `W^{(i)}`
  and `W_x^{(i)}`.
* `Papers.arxiv_1402_4601.IsGradedComplementFamily`, `finrank_gradedComplement_ge_one`: graded
  complements `V_x^{(i)}` and Lemma 6.
* `Papers.arxiv_1402_4601.truncIndices`, `lMinus`, `lPlus`, `truncTargetDim`: `K(x)`, `l_x^-`,
  `l_x^+`, and `d_x`.
* `Papers.arxiv_1402_4601.MultisetProdInjective`: multiset-product injective scalar maps.
* `Papers.arxiv_1402_4601.sum_truncTargetDim_le_effectiveDim`,
  `effectiveDim_truncatedPathSemigroup_eq`,
  `effectiveDim_truncatedPathSemigroup_eventually_linear`: Theorem 7 and Corollary 8.

## Source correspondence

* Section 3, `main.tex` lines 313–508 (`arXiv:1402.4601v1`):
  - Filtration `W^{(k)}`, `W_x^{(k)}`, `V_x^{(k)}`: lines 319–332.
  - Lemma 6: `finrank_gradedComplement_ge_one`.
  - Theorem 7: `truncTargetDim_le_vertexDim`,
    `sum_truncTargetDim_le_effectiveDim`, `effectiveDim_truncatedPathSemigroup_eq`.
  - Corollary 8: `effectiveDim_truncatedPathSemigroup_eventually_linear`.

## Formalization notes

* In Lemma 6 (`main.tex:336`), the statement says "effective `\mathcal{P}`-module", which is a
  typographical omission for "effective `\mathcal{P}_N`-module" (as assumed at `main.tex:319` and
  used via `W_z^{(N)} = 0` at `main.tex:342`).
-/

public section

namespace Papers.arxiv_1402_4601

open TauCeti TauCeti.Quiver

universe u v w

/-! ### Path-length filtration and graded complements -/

section Filtration

/-- The `i`-th path image submodule `W^{(i)} = span {ω V | l(ω) = i}`. -/
noncomputable def pathImageSubmodule (k : Type w) (Q : Type u) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    (i : ℕ) : Submodule k V :=
  Submodule.span k { w : V | ∃ (x : TotalPath Q) (v : V),
    x.2.2.length = i ∧ PathAlgebra.ofPath (k := k) x • v = w }

lemma pathImageSubmodule_def (k : Type w) (Q : Type u) (V : Type*) [Field k] [Quiver.{v} Q]
    [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V] (i : ℕ) :
    pathImageSubmodule k Q V i = Submodule.span k { w : V | ∃ (x : TotalPath Q) (v : V),
      x.2.2.length = i ∧ PathAlgebra.ofPath (k := k) x • v = w } := by rfl

/-- Vertex-localized filtration piece `W_x^{(i)} = V_x ⊓ W^{(i)}`. -/
noncomputable def vertexPathImageSubmodule (k : Type w) (Q : Type u) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (x : Q) (i : ℕ) : Submodule k V :=
  vertexComponent k V x ⊓ pathImageSubmodule k Q V i

lemma vertexPathImageSubmodule_def (k : Type w) (Q : Type u) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (x : Q) (i : ℕ) :
    vertexPathImageSubmodule k Q V x i = vertexComponent k V x ⊓ pathImageSubmodule k Q V i := by
  rfl

/-- A family `G x i` of vector-space complements of `W_x^{(i + 1)}` inside `W_x^{(i)}`. -/
def IsGradedComplementFamily (k : Type w) (Q : Type u) (V : Type*) [Field k] [Quiver.{v} Q]
    [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (G : Q → ℕ → Submodule k V) : Prop :=
  ∀ x i, G x i ⊓ vertexPathImageSubmodule k Q V x (i + 1) = ⊥ ∧
    G x i ⊔ vertexPathImageSubmodule k Q V x (i + 1) = vertexPathImageSubmodule k Q V x i

lemma isGradedComplementFamily_def (k : Type w) (Q : Type u) (V : Type*) [Field k] [Quiver.{v} Q]
    [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (G : Q → ℕ → Submodule k V) :
    IsGradedComplementFamily k Q V G ↔ ∀ x i,
      G x i ⊓ vertexPathImageSubmodule k Q V x (i + 1) = ⊥ ∧
        G x i ⊔ vertexPathImageSubmodule k Q V x (i + 1) =
          vertexPathImageSubmodule k Q V x i := by rfl

variable {k : Type w} {Q : Type u} {V : Type*} [Field k] [Quiver.{v} Q] [Finite Q]
  [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]

/-- Action of a length-`i` path sends any vector into `W^{(i)}`. -/
lemma ofPath_smul_mem_pathImageSubmodule {i : ℕ} {x : TotalPath Q} (hx : x.2.2.length = i)
    (v : V) : PathAlgebra.ofPath (k := k) x • v ∈ pathImageSubmodule k Q V i := by
  rw [pathImageSubmodule_def]; exact Submodule.subset_span ⟨x, v, hx, rfl⟩
@[simp]
lemma pathImageSubmodule_zero : pathImageSubmodule k Q V 0 = ⊤ := by
  classical
  let _ := Fintype.ofFinite Q
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hv : v = ∑ x : Q, PathAlgebra.ofPath (k := k) ⟨x, x, Quiver.Path.nil⟩ • v := by
    conv_lhs => rw [← one_smul (pathAlgebra k Q) v, PathAlgebra.one_def, Finset.sum_smul]
    simp_rw [PathAlgebra.vertexIdempotent_eq_ofPath]
  rw [hv]; exact Submodule.sum_mem _ fun x _ ↦ ofPath_smul_mem_pathImageSubmodule (by simp) v
/-- The path-length filtration `W^{(i)}` is antitone in `i`. -/
lemma pathImageSubmodule_antitone : Antitone (pathImageSubmodule k Q V) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [pathImageSubmodule_def, Submodule.span_le]
  rintro _ ⟨⟨a, b, p⟩, v, hp, rfl⟩; dsimp only at hp
  obtain ⟨c, p₁, p₂, rfl, _⟩ := p.exists_eq_comp_of_le_length (n := 1) (by omega)
  have hp₂ : p₂.length = i := by have hlen := p₁.length_comp p₂; omega
  rw [← PathAlgebra.ofPath_mul_ofPath_of_comp, mul_smul]
  exact ofPath_smul_mem_pathImageSubmodule hp₂ _

variable [IsScalarTower k (pathAlgebra k Q) V]

/-- Acting by a path `p : y →* x` shifts `W^{(i)}` into `W^{(i + p.length)}`. -/
lemma ofPath_smul_mem_pathImageSubmodule_add {y x : Q} (p : Quiver.Path y x) {i : ℕ}
    {w : V} (hw : w ∈ pathImageSubmodule k Q V i) :
    PathAlgebra.ofPath (k := k) ⟨y, x, p⟩ • w ∈ pathImageSubmodule k Q V (i + p.length) := by
  rw [pathImageSubmodule_def] at hw
  induction hw using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [smul_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ c hu
  | mem u hu =>
    rcases hu with ⟨⟨a, b, q⟩, v, hq, rfl⟩; dsimp only at hq; rw [← mul_smul]
    by_cases hby : b = y
    · subst hby; rw [PathAlgebra.ofPath_mul_ofPath_of_comp]
      exact ofPath_smul_mem_pathImageSubmodule (by simp [hq]) v
    · rw [PathAlgebra.ofPath_mul_ofPath_of_not_composable hby, zero_smul]
      exact Submodule.zero_mem _
/-- In a `P_N`-module, `W^{(i)} = ⊥` whenever `N ≤ i`. -/
lemma pathImageSubmodule_eq_bot_of_isTruncatedPathModule {N : ℕ}
    (hV : IsTruncatedPathModule k Q N V) {i : ℕ} (hi : N ≤ i) :
    pathImageSubmodule k Q V i = ⊥ := by
  rw [eq_bot_iff, pathImageSubmodule_def, Submodule.span_le]
  rintro _ ⟨x, v, hx, rfl⟩
  have hact := (isTruncatedPathModule_iff_ofPath N V).mp hV x (hx ▸ hi)
  have hv : PathAlgebra.ofPath (k := k) x • v =
      pathActionHom k Q V (PathSemigroup.ofPath x) v := by
    rw [pathActionHom_apply, PathSemigroup.toPathAlgebra_ofPath]
  rw [hv, hact, LinearMap.zero_apply]; exact Submodule.zero_mem _
@[simp]
lemma vertexPathImageSubmodule_zero (x : Q) :
    vertexPathImageSubmodule k Q V x 0 = vertexComponent k V x := by
  rw [vertexPathImageSubmodule_def, pathImageSubmodule_zero, inf_top_eq]
/-- The vertex-localized filtration `W_x^{(i)}` is antitone in `i`. -/
lemma vertexPathImageSubmodule_antitone (x : Q) :
    Antitone (vertexPathImageSubmodule k Q V x) := fun _ _ h ↦ by
  rw [vertexPathImageSubmodule_def, vertexPathImageSubmodule_def]
  exact inf_le_inf_left _ (pathImageSubmodule_antitone h)
/-- Dimensions of graded complements `G x i` sum over `i < N` to `vertexDim k Q V x`. -/
theorem sum_finrank_gradedComplement_eq_vertexDim {N : ℕ} (hV : IsTruncatedPathModule k Q N V)
    [Module.Finite k V] {G : Q → ℕ → Submodule k V} (hG : IsGradedComplementFamily k Q V G)
    (x : Q) : ∑ i ∈ Finset.range N, Module.finrank k (G x i) = vertexDim k Q V x := by
  have hstep : ∀ n : ℕ, (∑ i ∈ Finset.range n, Module.finrank k (G x i)) +
      Module.finrank k (vertexPathImageSubmodule k Q V x n) = vertexDim k Q V x := by
    intro n; induction n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, zero_add, vertexPathImageSubmodule_zero,
        vertexDim_def]
    | succ m ih =>
      obtain ⟨hinf, hsup⟩ := (isGradedComplementFamily_def k Q V G).mp hG x m
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq (G x m)
        (vertexPathImageSubmodule k Q V x (m + 1))
      rw [hinf, hsup, finrank_bot, add_zero] at hfin
      rw [Finset.sum_range_succ, add_assoc, ← hfin, ih]
  have hbot : vertexPathImageSubmodule k Q V x N = ⊥ := by
    rw [vertexPathImageSubmodule_def,
      pathImageSubmodule_eq_bot_of_isTruncatedPathModule hV le_rfl, inf_bot_eq]
  have hN := hstep N; rwa [hbot, finrank_bot, add_zero] at hN

/-- Lower bound on graded complements: if there are paths `ω_l : y →* x` of length `i < N` and
`ω_r : x →* z` of length `N - 1 - i`, then `1 ≤ dim(V_x^{(i)})` in every finite-dimensional
effective `P_N`-module `V`. -/
theorem finrank_gradedComplement_ge_one {N : ℕ} [Module.Finite k V]
    (heff : IsEffectiveTruncatedModule k Q N V) {G : Q → ℕ → Submodule k V}
    (hG : IsGradedComplementFamily k Q V G) {x y z : Q} {i : ℕ} (hi : i < N)
    (ω_l : Quiver.Path y x) (hl : ω_l.length = i)
    (ω_r : Quiver.Path x z) (hr : ω_r.length = N - 1 - i) :
    1 ≤ Module.finrank k (G x i) := by
  rcases (isEffectiveTruncatedModule_def N V).mp heff with ⟨hV, hinj⟩
  by_contra hlt
  have hbot : G x i = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hW : vertexPathImageSubmodule k Q V x (i + 1) = vertexPathImageSubmodule k Q V x i := by
    have hsup := ((isGradedComplementFamily_def k Q V G).mp hG x i).2
    rwa [hbot, bot_sup_eq] at hsup
  have hact_zero : truncActionHom k Q N V hV
      (TruncatedPathSemigroup.ofPath ⟨y, z, ω_l.comp ω_r⟩) = 0 := by
    apply LinearMap.ext; intro v
    have hwl : PathAlgebra.ofPath (k := k) ⟨y, x, ω_l⟩ • v ∈
        vertexPathImageSubmodule k Q V x i := by
      rw [vertexPathImageSubmodule_def]
      refine ⟨ofPath_smul_mem_vertexComponent ω_l v, ?_⟩
      have h0 : v ∈ pathImageSubmodule k Q V 0 :=
        pathImageSubmodule_zero (k := k) (Q := Q) (V := V) ▸ Submodule.mem_top
      have hmem := ofPath_smul_mem_pathImageSubmodule_add ω_l h0
      rwa [zero_add, hl] at hmem
    rw [← hW, vertexPathImageSubmodule_def] at hwl
    have hwr : PathAlgebra.ofPath (k := k) ⟨x, z, ω_r⟩ •
        (PathAlgebra.ofPath (k := k) ⟨y, x, ω_l⟩ • v) ∈ pathImageSubmodule k Q V N := by
      have hmem := ofPath_smul_mem_pathImageSubmodule_add ω_r hwl.2
      rwa [show i + 1 + ω_r.length = N by omega] at hmem
    rw [pathImageSubmodule_eq_bot_of_isTruncatedPathModule hV le_rfl, Submodule.mem_bot] at hwr
    rwa [← mul_smul, PathAlgebra.ofPath_mul_ofPath_of_comp, ← PathSemigroup.toPathAlgebra_ofPath,
      ← pathActionHom_apply, ← truncActionHom_mk, ← TruncatedPathSemigroup.ofPath_def] at hwr
  have hne : (TruncatedPathSemigroup.ofPath ⟨y, z, ω_l.comp ω_r⟩ :
      TruncatedPathSemigroup Q N) ≠ 0 := by
    rw [TruncatedPathSemigroup.ofPath_ne_zero_iff]; dsimp only
    rw [Quiver.Path.length_comp, hl, hr]; omega
  exact hne (hinj (hact_zero.trans (truncActionHom_zero N V hV).symm))

end Filtration

/-- Existence of a graded complement family `V_x^{(i)}` decomposing `W_x^{(i)}`. -/
theorem exists_gradedComplementFamily (k : Type w) (Q : Type u) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] :
    ∃ G : Q → ℕ → Submodule k V, IsGradedComplementFamily k Q V G := by
  have hcompl : ∀ x i, ∃ C : Submodule k V,
      C ⊓ vertexPathImageSubmodule k Q V x (i + 1) = ⊥ ∧
        C ⊔ vertexPathImageSubmodule k Q V x (i + 1) = vertexPathImageSubmodule k Q V x i := by
    intro x i
    let W0 := vertexPathImageSubmodule k Q V x i
    let W1 := vertexPathImageSubmodule k Q V x (i + 1)
    have hle : W1 ≤ W0 := vertexPathImageSubmodule_antitone x (Nat.le_succ i)
    let U : Submodule k W0 := W1.comap W0.subtype
    obtain ⟨C, hCU⟩ := Submodule.exists_isCompl U
    refine ⟨C.map W0.subtype, eq_bot_iff.mpr ?_,
      le_antisymm (sup_le (Submodule.map_subtype_le W0 C) hle) ?_⟩
    · rintro v ⟨hvC, hvW1⟩
      rcases Submodule.mem_map.mp hvC with ⟨u, huC, rfl⟩
      have hu0 : u ∈ C ⊓ U := ⟨huC, hvW1⟩
      rw [inf_comm, hCU.inf_eq_bot, Submodule.mem_bot] at hu0; simp [hu0]
    · intro v hv
      obtain ⟨u, huC, w, hwU, huw⟩ := Submodule.mem_sup.mp
        (show (⟨v, hv⟩ : W0) ∈ C ⊔ U from (sup_comm C U ▸ hCU.sup_eq_top) ▸ Submodule.mem_top)
      rw [show v = (u : V) + (w : V) from (congrArg Subtype.val huw).symm]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem huC) hwU
  choose G hG using hcompl; exact ⟨G, (isGradedComplementFamily_def k Q V G).mpr hG⟩

/-! ### Truncation indices `K(x)`, extremal lengths `l_x^-`, `l_x^+`, and target `d_x` -/

section Invariants

/-- The set `K(x) ⊆ {0, ..., N - 1}` of indices `i` admitting a path of length `N - 1` passing
through `x` at position `i`. -/
noncomputable def truncIndices (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : Finset ℕ := by
  classical exact (Finset.range N).filter fun i ↦
    (∃ (y : Q) (p : Quiver.Path y x), p.length = i) ∧
      ∃ (z : Q) (q : Quiver.Path x z), q.length = N - 1 - i

/-- Active vertices `A = {x ∈ Q_0 | K(x) ≠ ∅}`. -/
def truncActive (Q : Type u) [Quiver.{v} Q] (N : ℕ) : Set Q :=
  { x : Q | (truncIndices Q N x).Nonempty }

/-- Maximal length `l_x^-` of paths terminating at `x` (in `ℕ∞`). -/
noncomputable def lMinus (Q : Type u) [Quiver.{v} Q] (x : Q) : ℕ∞ :=
  ⨆ (y : Q) (p : Quiver.Path y x), (p.length : ℕ∞)

/-- Maximal length `l_x^+` of paths originating at `x` (in `ℕ∞`). -/
noncomputable def lPlus (Q : Type u) [Quiver.{v} Q] (x : Q) : ℕ∞ :=
  ⨆ (y : Q) (p : Quiver.Path x y), (p.length : ℕ∞)

/-- Target local dimension `d_x` in `ℕ∞` prior to casting to `ℕ`. -/
noncomputable def truncTargetDimENat (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : ℕ∞ :=
  min (lMinus Q x + 1)
    (min (lPlus Q x + 1) (min (N : ℕ∞) (max (lMinus Q x + lPlus Q x + 2 - (N : ℕ∞)) 1)))

/-- Target local dimension
`d_x = min {l_x^- + 1, l_x^+ + 1, N, max {l_x^- + l_x^+ + 2 - N, 1}}`. -/
noncomputable def truncTargetDim (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : ℕ :=
  (truncTargetDimENat Q N x).toNat

/-- Lower endpoint of the interval `K(x) = [truncLow, truncHigh]`. -/
noncomputable def truncLow (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : ℕ :=
  (((N - 1 : ℕ) : ℕ∞) - lPlus Q x).toNat

/-- Upper endpoint of the interval `K(x) = [truncLow, truncHigh]`. -/
noncomputable def truncHigh (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : ℕ :=
  (min (lMinus Q x) ((N - 1 : ℕ) : ℕ∞)).toNat

lemma truncIndices_def (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    truncIndices Q N x = by classical exact (Finset.range N).filter fun i ↦
      (∃ (y : Q) (p : Quiver.Path y x), p.length = i) ∧
        ∃ (z : Q) (q : Quiver.Path x z), q.length = N - 1 - i := by rfl
lemma mem_truncActive_iff (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    x ∈ truncActive Q N ↔ (truncIndices Q N x).Nonempty := by rfl
lemma lMinus_def (Q : Type u) [Quiver.{v} Q] (x : Q) :
    lMinus Q x = ⨆ (y : Q) (p : Quiver.Path y x), (p.length : ℕ∞) := by rfl
lemma lPlus_def (Q : Type u) [Quiver.{v} Q] (x : Q) :
    lPlus Q x = ⨆ (y : Q) (p : Quiver.Path x y), (p.length : ℕ∞) := by rfl
lemma truncTargetDimENat_def (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    truncTargetDimENat Q N x = min (lMinus Q x + 1) (min (lPlus Q x + 1)
      (min (N : ℕ∞) (max (lMinus Q x + lPlus Q x + 2 - (N : ℕ∞)) 1))) := by rfl
lemma truncTargetDim_def (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    truncTargetDim Q N x = (truncTargetDimENat Q N x).toNat := by rfl
lemma truncLow_def (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    truncLow Q N x = (((N - 1 : ℕ) : ℕ∞) - lPlus Q x).toNat := by rfl
lemma truncHigh_def (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    truncHigh Q N x = (min (lMinus Q x) ((N - 1 : ℕ) : ℕ∞)).toNat := by rfl
lemma mem_truncIndices_iff {Q : Type u} [Quiver.{v} Q] {N : ℕ} {x : Q} {i : ℕ} :
    i ∈ truncIndices Q N x ↔ i < N ∧ (∃ (y : Q) (p : Quiver.Path y x), p.length = i) ∧
      (∃ (z : Q) (q : Quiver.Path x z), q.length = N - 1 - i) := by
  rw [truncIndices_def]; classical simp
/-- Any path ending at `x` has length bounded above by `lMinus Q x`. -/
lemma length_le_lMinus {Q : Type u} [Quiver.{v} Q] {y x : Q} (p : Quiver.Path y x) :
    (p.length : ℕ∞) ≤ lMinus Q x :=
  lMinus_def Q x ▸ le_iSup₂ (f := fun (y : Q) (p : Quiver.Path y x) ↦ (p.length : ℕ∞)) y p
/-- Any path starting at `x` has length bounded above by `lPlus Q x`. -/
lemma length_le_lPlus {Q : Type u} [Quiver.{v} Q] {x z : Q} (p : Quiver.Path x z) :
    (p.length : ℕ∞) ≤ lPlus Q x :=
  lPlus_def Q x ▸ le_iSup₂ (f := fun (z : Q) (p : Quiver.Path x z) ↦ (p.length : ℕ∞)) z p
lemma natCast_le_lMinus_iff {Q : Type u} [Quiver.{v} Q] {x : Q} {i : ℕ} :
    (i : ℕ∞) ≤ lMinus Q x ↔ ∃ (y : Q) (p : Quiver.Path y x), p.length = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨y, p, h⟩ ↦ h ▸ length_le_lMinus p⟩
  cases i with | zero => exact ⟨x, Quiver.Path.nil, rfl⟩ | succ m =>
    have hex : ∃ (y : Q) (p : Quiver.Path y x), m + 1 ≤ p.length := by
      by_contra hno; push Not at hno
      have hle : lMinus Q x ≤ (m : ℕ∞) := lMinus_def Q x ▸
        iSup₂_le fun y p ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hno y p))
      exact absurd (ENat.natCast_le_natCast.mp (hi.trans hle)) (by omega)
    rcases hex with ⟨y, p, hp⟩
    obtain ⟨v, p₁, p₂, hcomp, _⟩ :=
      p.exists_eq_comp_of_le_length (n := p.length - (m + 1)) (Nat.sub_le _ _)
    exact ⟨v, p₂, by have hc := p₁.length_comp p₂; rw [← hcomp] at hc; omega⟩
lemma natCast_le_lPlus_iff {Q : Type u} [Quiver.{v} Q] {x : Q} {i : ℕ} :
    (i : ℕ∞) ≤ lPlus Q x ↔ ∃ (z : Q) (p : Quiver.Path x z), p.length = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨z, p, h⟩ ↦ h ▸ length_le_lPlus p⟩
  cases i with | zero => exact ⟨x, Quiver.Path.nil, rfl⟩ | succ m =>
    have hex : ∃ (z : Q) (p : Quiver.Path x z), m + 1 ≤ p.length := by
      by_contra hno; push Not at hno
      have hle : lPlus Q x ≤ (m : ℕ∞) := lPlus_def Q x ▸
        iSup₂_le fun z p ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hno z p))
      exact absurd (ENat.natCast_le_natCast.mp (hi.trans hle)) (by omega)
    rcases hex with ⟨z, p, hp⟩
    obtain ⟨v, p₁, _, _, hp₁⟩ := p.exists_eq_comp_of_le_length (n := m + 1) hp; exact ⟨v, p₁, hp₁⟩
/-- An arrow `e : x ⟶ y` increases `lMinus` by at least one. -/
lemma lMinus_add_one_le_of_hom {Q : Type u} [Quiver.{v} Q] {x y : Q} (e : x ⟶ y) :
    lMinus Q x + 1 ≤ lMinus Q y := by
  refine ENat.forall_natCast_le_iff_le.mp fun a ha ↦ ?_
  rcases a with _ | m; · exact bot_le
  · obtain ⟨z, p, hp⟩ := natCast_le_lMinus_iff.mp
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (by simpa [Nat.cast_add] using ha))
    exact natCast_le_lMinus_iff.mpr ⟨z, p.cons e, by simp [hp]⟩
/-- An arrow `e : x ⟶ y` makes `lPlus Q y + 1 ≤ lPlus Q x`. -/
lemma lPlus_add_one_le_of_hom {Q : Type u} [Quiver.{v} Q] {x y : Q} (e : x ⟶ y) :
    lPlus Q y + 1 ≤ lPlus Q x := by
  refine ENat.forall_natCast_le_iff_le.mp fun a ha ↦ ?_
  rcases a with _ | m; · exact bot_le
  · obtain ⟨z, p, hp⟩ := natCast_le_lPlus_iff.mp
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (by simpa [Nat.cast_add] using ha))
    exact natCast_le_lPlus_iff.mpr ⟨z, e.toPath.comp p, by simp [hp, add_comm]⟩
/-- Upper endpoint `truncHigh Q N x` is bounded above by `N - 1`. -/
lemma truncHigh_le {Q : Type u} [Quiver.{v} Q] (N : ℕ) (x : Q) : truncHigh Q N x ≤ N - 1 :=
  truncHigh_def Q N x ▸ ENat.toNat_le_of_le_natCast (min_le_right _ _)
lemma le_truncHigh_iff {Q : Type u} [Quiver.{v} Q] {N : ℕ} {x : Q} {i : ℕ} (hi : i ≤ N - 1) :
    i ≤ truncHigh Q N x ↔ (i : ℕ∞) ≤ lMinus Q x := by
  rw [truncHigh_def]
  have hne : min (lMinus Q x) ((N - 1 : ℕ) : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (N - 1)) (min_le_right _ _)
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat_eq_self.mpr hne, le_min_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ENat.natCast_le_natCast.mpr hi⟩⟩
lemma truncLow_le_iff {Q : Type u} [Quiver.{v} Q] {N : ℕ} {x : Q} {i : ℕ} :
    truncLow Q N x ≤ i ↔ ((N - 1 - i : ℕ) : ℕ∞) ≤ lPlus Q x := by
  rw [truncLow_def]; cases lPlus Q x with
  | top => simp [ENat.sub_top]
  | coe b => rw [← ENat.natCast_sub, ENat.toNat_natCast, ENat.natCast_le_natCast]; omega
/-- For `0 < N`, `truncIndices Q N x` equals the closed integer interval `[truncLow, truncHigh]`.
-/
lemma truncIndices_eq_Icc {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) (x : Q) :
    truncIndices Q N x = Finset.Icc (truncLow Q N x) (truncHigh Q N x) := by
  ext i
  rw [mem_truncIndices_iff, Finset.mem_Icc, ← natCast_le_lMinus_iff, ← natCast_le_lPlus_iff]
  refine ⟨fun ⟨hiN, hm, hp⟩ ↦ ⟨truncLow_le_iff.mpr hp, (le_truncHigh_iff (by omega)).mpr hm⟩,
    fun ⟨hl, hu⟩ ↦ ?_⟩
  have hi : i ≤ N - 1 := hu.trans (truncHigh_le N x)
  exact ⟨by omega, (le_truncHigh_iff hi).mp hu, truncLow_le_iff.mp hl⟩
/-- Target dimension `truncTargetDimENat Q N x` is bounded above by `(N : ℕ∞)`. -/
lemma truncTargetDimENat_le_natCast (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) :
    truncTargetDimENat Q N x ≤ (N : ℕ∞) :=
  truncTargetDimENat_def Q N x ▸
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
/-- Casting `truncTargetDim Q N x` back to `ℕ∞` recovers `truncTargetDimENat Q N x`. -/
lemma natCast_truncTargetDim_eq {Q : Type u} [Quiver.{v} Q] (N : ℕ) (x : Q) :
    (truncTargetDim Q N x : ℕ∞) = truncTargetDimENat Q N x :=
  (truncTargetDim_def Q N x).symm ▸ ENat.natCast_toNat_eq_self.mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top N) (truncTargetDimENat_le_natCast Q N x))
/-- Every vertex has positive target dimension when `0 < N`. -/
lemma one_le_truncTargetDim {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) (x : Q) :
    1 ≤ truncTargetDim Q N x := by
  rw [← ENat.natCast_le_natCast, Nat.cast_one, natCast_truncTargetDim_eq, truncTargetDimENat_def]
  exact le_min le_add_self (le_min le_add_self (le_min (ENat.natCast_le_natCast.mpr hN)
    (le_max_right _ _)))
/-- When both `lMinus Q x` and `lPlus Q x` are `⊤`, `truncTargetDim Q N x = N`. -/
lemma truncTargetDim_eq_of_lMinus_top_lPlus_top {Q : Type u} [Quiver.{v} Q] (N : ℕ) {x : Q}
    (hm : lMinus Q x = ⊤) (hp : lPlus Q x = ⊤) : truncTargetDim Q N x = N := by
  rw [truncTargetDim_def, truncTargetDimENat_def, hm, hp]; simp
private lemma min_natCast_enat (a b : ℕ) : min (a : ℕ∞) (b : ℕ∞) = ((min a b : ℕ) : ℕ∞) := by
  cases le_total a b <;> simp [*]
private lemma max_natCast_enat (a b : ℕ) : max (a : ℕ∞) (b : ℕ∞) = ((max a b : ℕ) : ℕ∞) := by
  cases le_total a b <;> simp [*]
private lemma truncTargetDim_top_coe {Q : Type u} [Quiver.{v} Q] (N : ℕ) {x : Q} {b : ℕ}
    (hm : lMinus Q x = ⊤) (hp : lPlus Q x = b) : truncTargetDim Q N x = min (b + 1) N := by
  rw [truncTargetDim_def, truncTargetDimENat_def, hm, hp]
  simp only [top_add, ENat.top_sub_natCast, max_eq_left le_top, min_top_right, min_top_left,
    ← Nat.cast_succ, min_natCast_enat, ENat.toNat_natCast]
private lemma truncTargetDim_coe_top {Q : Type u} [Quiver.{v} Q] (N : ℕ) {x : Q} {a : ℕ}
    (hm : lMinus Q x = a) (hp : lPlus Q x = ⊤) : truncTargetDim Q N x = min (a + 1) N := by
  rw [truncTargetDim_def, truncTargetDimENat_def, hm, hp]
  simp only [top_add, add_top, ENat.top_sub_natCast, max_eq_left le_top, min_top_right,
    min_top_left, ← Nat.cast_succ, min_natCast_enat, ENat.toNat_natCast]
private lemma truncTargetDim_coe_coe {Q : Type u} [Quiver.{v} Q] (N : ℕ) {x : Q} {a b : ℕ}
    (hm : lMinus Q x = a) (hp : lPlus Q x = b) :
    truncTargetDim Q N x = min (a + 1) (min (b + 1) (min N (max (a + b + 2 - N) 1))) := by
  rw [truncTargetDim_def, truncTargetDimENat_def, hm, hp]
  have h3 : (a : ℕ∞) + (b : ℕ∞) + 2 - (N : ℕ∞) = ((a + b + 2 - N : ℕ) : ℕ∞) := by norm_cast
  rw [← Nat.cast_succ, ← Nat.cast_succ, h3, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
    max_natCast_enat, min_natCast_enat, min_natCast_enat, min_natCast_enat, ENat.toNat_natCast]
/-- For active vertices, `truncTargetDim Q N x` equals the cardinality of `truncIndices Q N x`. -/
lemma truncTargetDim_eq_card_truncIndices {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N)
    {x : Q} (hx : x ∈ truncActive Q N) : truncTargetDim Q N x = (truncIndices Q N x).card := by
  rw [truncIndices_eq_Icc hN x, Nat.card_Icc, truncLow_def, truncHigh_def]
  rw [mem_truncActive_iff, truncIndices_eq_Icc hN x, Finset.nonempty_Icc,
    truncLow_def, truncHigh_def] at hx
  cases hm : lMinus Q x <;> cases hp : lPlus Q x <;> simp only [hm, hp] at hx ⊢
  · rw [truncTargetDim_eq_of_lMinus_top_lPlus_top N hm hp]; simp only [ENat.sub_top,
      ENat.toNat_zero, tsub_zero, min_eq_right le_top, ENat.toNat_natCast]; omega
  · rw [truncTargetDim_top_coe N hm hp]; rw [← ENat.natCast_sub, min_eq_right le_top,
      ENat.toNat_natCast, ENat.toNat_natCast] at hx ⊢; omega
  · rw [truncTargetDim_coe_top N hm hp]; simp only [ENat.sub_top, ENat.toNat_zero, tsub_zero,
      min_natCast_enat, ENat.toNat_natCast] at hx ⊢; omega
  · rw [truncTargetDim_coe_coe N hm hp]; rw [← ENat.natCast_sub, min_natCast_enat,
      ENat.toNat_natCast, ENat.toNat_natCast] at hx ⊢; omega
/-- For inactive vertices, `truncTargetDim Q N x` equals `1`. -/
lemma truncTargetDim_eq_one_of_notMem_truncActive {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N)
    {x : Q} (hx : x ∉ truncActive Q N) : truncTargetDim Q N x = 1 := by
  rw [mem_truncActive_iff, truncIndices_eq_Icc hN x, Finset.nonempty_Icc, not_le] at hx
  rw [truncLow_def, truncHigh_def] at hx
  cases hm : lMinus Q x <;> cases hp : lPlus Q x <;> simp only [hm, hp] at hx
  · simp [ENat.sub_top] at hx
  · rw [← ENat.natCast_sub, min_eq_right le_top, ENat.toNat_natCast, ENat.toNat_natCast] at hx
    omega
  · simp [ENat.sub_top] at hx
  · rw [← ENat.natCast_sub, min_natCast_enat, ENat.toNat_natCast, ENat.toNat_natCast] at hx
    rw [truncTargetDim_coe_coe N hm hp]; omega
/-- If a nontrivial cycle reaches `x`, then `lMinus Q x = ⊤`. -/
lemma lMinus_eq_top_of_cycle {Q : Type u} [Quiver.{v} Q] {x v : Q} (p : Quiver.Path v x)
    (c : Quiver.Path v v) (hc : 0 < c.length) : lMinus Q x = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun m ↦ (ENat.natCast_le_natCast.mpr (by
    rw [Quiver.Path.length_comp, Quiver.Path.length_loopPow]
    exact (Nat.le_mul_of_pos_right m hc).trans (Nat.le_add_right _ _))).trans
    (length_le_lMinus ((c.loopPow m).comp p))
/-- If `x` can reach a nontrivial cycle, then `lPlus Q x = ⊤`. -/
lemma lPlus_eq_top_of_cycle {Q : Type u} [Quiver.{v} Q] {x v : Q} (p : Quiver.Path x v)
    (c : Quiver.Path v v) (hc : 0 < c.length) : lPlus Q x = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun m ↦ (ENat.natCast_le_natCast.mpr (by
    rw [Quiver.Path.length_comp, Quiver.Path.length_loopPow]
    exact (Nat.le_mul_of_pos_right m hc).trans (Nat.le_add_left _ _))).trans
    (length_le_lPlus (p.comp (c.loopPow m)))
private lemma exists_cycle_of_card_le_length {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    {a b : Q} (p : Quiver.Path a b) (hp : Fintype.card Q ≤ p.length) :
    ∃ (v : Q) (p₁ : Quiver.Path a v) (c : Quiver.Path v v) (p₂ : Quiver.Path v b),
      0 < c.length ∧ p = p₁.comp (c.comp p₂) := by
  have hlt : Fintype.card Q < p.vertices.length := by rw [Quiver.Path.vertices_length]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin p.vertices.length ↦ p.vertices[k.val]) (by simpa using hlt)
  wlog hij_lt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  obtain ⟨v', p₁, q, rfl, hp₁, hv'⟩ := p.exists_eq_comp_and_length_eq_of_lt_length i.val i.isLt
  have hj_lt : j.val < p₁.length + q.length + 1 :=
    lt_of_lt_of_eq j.isLt (by rw [Quiver.Path.vertices_length, Quiver.Path.length_comp])
  have hj_lt_q : j.val - i.val < q.vertices.length := by
    rw [Quiver.Path.vertices_length q]; omega
  have hj_eq : q.vertices[j.val - i.val] = v' := by
    have hdrop : p₁.vertices.dropLast.length = i.val := by simp [Quiver.Path.vertices_length, hp₁]
    have hidx : i.val + (j.val - i.val) < (p₁.comp q).vertices.length := by
      simpa [Nat.add_sub_of_le hij_lt.le] using j.isLt
    have hget : (p₁.comp q).vertices[i.val + (j.val - i.val)]'hidx =
        q.vertices[j.val - i.val] := by
      simp_rw [Quiver.Path.vertices_comp p₁ q]; rw [List.getElem_append_right (by omega)]
      simp [hdrop]
    have hget2 : (p₁.comp q).vertices[j.val] = (p₁.comp q).vertices[i.val + (j.val - i.val)]'hidx
      := by simp only [Nat.add_sub_of_le hij_lt.le]
    rw [← hget, ← hget2]; exact heq.symm.trans hv'.symm
  obtain ⟨v'', c, p₂, hq_eq, hc_len, hv''⟩ :=
    q.exists_eq_comp_and_length_eq_of_lt_length (j.val - i.val) hj_lt_q
  have hv_eq : v'' = v' := by rw [hv'', hj_eq]
  subst hv_eq; exact ⟨v'', p₁, c, p₂, by omega, by rw [hq_eq]⟩
/-- When both `lMinus Q x` and `lPlus Q x` are finite, their sum is `< Fintype.card Q`. -/
lemma lMinus_add_lPlus_lt_card_of_ne_top {Q : Type u} [Quiver.{v} Q] [Fintype Q] {x : Q}
    (hm : lMinus Q x ≠ ⊤) (hp : lPlus Q x ≠ ⊤) : lMinus Q x + lPlus Q x < Fintype.card Q := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hm; obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hp
  rw [← ha, ← hb]; by_contra hge; rw [not_lt] at hge
  have hge' : Fintype.card Q ≤ a + b := ENat.natCast_le_natCast.mp (by simpa using hge)
  obtain ⟨y, p, hp_len⟩ := natCast_le_lMinus_iff.mp (by rw [ha])
  obtain ⟨z, q, hq_len⟩ := natCast_le_lPlus_iff.mp (by rw [hb])
  obtain ⟨v, r₁, c, r₂, hc, hcomp⟩ := exists_cycle_of_card_le_length (p.comp q)
    (by rw [Quiver.Path.length_comp, hp_len, hq_len]; exact hge')
  by_cases h1 : r₁.length + c.length ≤ p.length
  · obtain ⟨s, ⟨-, hs⟩, -⟩ := Quiver.Path.levi
      (by rw [Quiver.Path.comp_assoc, ← hcomp] : (r₁.comp c).comp r₂ = p.comp q)
      (by simpa using h1)
    exact hm (lMinus_eq_top_of_cycle s c hc)
  · by_cases h2 : p.length ≤ r₁.length
    · obtain ⟨s, ⟨hs, -⟩, -⟩ := Quiver.Path.levi hcomp h2; exact hp (lPlus_eq_top_of_cycle s c hc)
    · obtain ⟨s₁, ⟨hp_eq, hcr₂⟩, -⟩ := Quiver.Path.levi hcomp.symm (by omega)
      have hs₁_len : s₁.length ≤ c.length := by
        have := congrArg Quiver.Path.length hp_eq
        simp only [Quiver.Path.length_comp] at this; omega
      obtain ⟨s₂, ⟨hc_eq, -⟩, -⟩ := Quiver.Path.levi hcr₂.symm hs₁_len
      have hcyc : 0 < (s₂.comp s₁).length := by
        have := congrArg Quiver.Path.length hc_eq; simp only [Quiver.Path.length_comp] at this ⊢
        omega
      exact hm (lMinus_eq_top_of_cycle Quiver.Path.nil (s₂.comp s₁) hcyc)
/-- Whenever `lMinus Q x` is finite, it is strictly smaller than `Fintype.card Q`. -/
lemma lMinus_lt_card_of_ne_top {Q : Type u} [Quiver.{v} Q] [Fintype Q] {x : Q}
    (h : lMinus Q x ≠ ⊤) : lMinus Q x < Fintype.card Q := by
  by_contra hge; rw [not_lt] at hge; obtain ⟨y, p, _⟩ := natCast_le_lMinus_iff.mp hge
  obtain ⟨_, _, c, p₂, hc, rfl⟩ := exists_cycle_of_card_le_length p (by omega)
  exact h (lMinus_eq_top_of_cycle p₂ c hc)
/-- Whenever `lPlus Q x` is finite, it is strictly smaller than `Fintype.card Q`. -/
lemma lPlus_lt_card_of_ne_top {Q : Type u} [Quiver.{v} Q] [Fintype Q] {x : Q}
    (h : lPlus Q x ≠ ⊤) : lPlus Q x < Fintype.card Q := by
  by_contra hge; rw [not_lt] at hge; obtain ⟨y, p, _⟩ := natCast_le_lPlus_iff.mp hge
  obtain ⟨_, p₁, c, _, hc, rfl⟩ := exists_cycle_of_card_le_length p (by omega)
  exact h (lPlus_eq_top_of_cycle p₁ c hc)

end Invariants

/-! ### Target lower bound over arbitrary fields (Theorem 7(i)) -/

section LowerBound

/-- Vertex-wise lower bound: `truncTargetDim Q N x ≤ vertexDim k Q V x` in every
finite-dimensional effective `P_N`-module `V` over any field `k`. -/
theorem truncTargetDim_le_vertexDim {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    {N : ℕ} (hN : 0 < N) (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] [Module.Finite k V]
    (heff : IsEffectiveTruncatedModule k Q N V) (x : Q) :
    truncTargetDim Q N x ≤ vertexDim k Q V x := by
  rcases (isEffectiveTruncatedModule_def N V).mp heff with ⟨hV, hinj⟩
  by_cases hx : x ∈ truncActive Q N
  · obtain ⟨G, hG⟩ := exists_gradedComplementFamily k Q V
    rw [truncTargetDim_eq_card_truncIndices hN hx,
      ← sum_finrank_gradedComplement_eq_vertexDim hV hG x]
    have hsub : truncIndices Q N x ⊆ Finset.range N :=
      fun i hi ↦ Finset.mem_range.mpr (mem_truncIndices_iff.mp hi).1
    calc (truncIndices Q N x).card = ∑ _ ∈ truncIndices Q N x, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ i ∈ truncIndices Q N x, Module.finrank k (G x i) := Finset.sum_le_sum fun i hi ↦ by
          obtain ⟨hiN, ⟨y, ω_l, hl⟩, ⟨z, ω_r, hr⟩⟩ := mem_truncIndices_iff.mp hi
          exact finrank_gradedComplement_ge_one heff hG hiN ω_l hl ω_r hr
      _ ≤ ∑ i ∈ Finset.range N, Module.finrank k (G x i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  · rw [truncTargetDim_eq_one_of_notMem_truncActive hN hx, vertexDim_def]
    by_contra hlt
    have hbot : vertexComponent k V x = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have heps_zero : truncActionHom k Q N V hV (TruncatedPathSemigroup.eps x) = 0 := by
      apply LinearMap.ext; intro v
      have hv := ofPath_smul_mem_vertexComponent (k := k) (Quiver.Path.nil : Quiver.Path x x) v
      rw [hbot, Submodule.mem_bot] at hv
      rwa [TruncatedPathSemigroup.eps_eq_ofPath, TruncatedPathSemigroup.ofPath_def,
        truncActionHom_mk, pathActionHom_apply, PathSemigroup.toPathAlgebra_ofPath]
    let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact TruncatedPathSemigroup.eps_ne_zero x
      (hinj (heps_zero.trans (truncActionHom_zero N V hV).symm))

/-- Global lower bound: the sum of `truncTargetDim Q N x` over `x : Q` is at most
`effectiveDim k (TruncatedPathSemigroup Q N)` over any field `k`. -/
theorem sum_truncTargetDim_le_effectiveDim (k : Type w) (Q : Type u) [Field k] [Quiver.{v} Q]
    [Fintype Q] {N : ℕ} (hN : 0 < N) :
    ((∑ x : Q, truncTargetDim Q N x : ℕ) : ℕ∞) ≤
      effectiveDim k (TruncatedPathSemigroup Q N) := by
  refine le_effectiveDim fun m hm f hf ↦ ?_
  obtain ⟨V, _, _, _, _, _, heff, hfin⟩ := exists_effectiveTruncatedModule_of_injective f hf
  refine ENat.natCast_le_natCast.mpr ?_
  calc ∑ x : Q, truncTargetDim Q N x ≤ ∑ x : Q, vertexDim k Q V x :=
        Finset.sum_le_sum fun x _ ↦ truncTargetDim_le_vertexDim hN V heff x
    _ = Module.finrank k V := sum_vertexDim_eq_finrank V
    _ ≤ m := hfin

end LowerBound

/-! ### Multiset-product injective scalar families -/

section MultisetProdInjective

/-- A map `f : ι → k` is multiset-product injective if all values are nonzero and distinct
multisets have distinct products in `k`. -/
def MultisetProdInjective {k ι : Type*} [CommMonoidWithZero k] (f : ι → k) : Prop :=
  (∀ i, f i ≠ 0) ∧ ∀ s t : Multiset ι, (s.map f).prod = (t.map f).prod → s = t

lemma multisetProdInjective_def {k ι : Type*} [CommMonoidWithZero k] (f : ι → k) :
    MultisetProdInjective f ↔
      (∀ i, f i ≠ 0) ∧ ∀ s t : Multiset ι, (s.map f).prod = (t.map f).prod → s = t := by rfl

private lemma prime_dvd_multiset_prod_nat {p : ℕ} (hp : p.Prime) {s : Multiset ℕ}
    (hdvd : p ∣ s.prod) : ∃ m ∈ s, p ∣ m := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (Nat.dvd_one.mp (by simpa using hdvd)) hp.ne_one
  | cons a s' ih =>
    simp only [Multiset.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with ha | hs'
    · exact ⟨a, Multiset.mem_cons_self a s', ha⟩
    · obtain ⟨m, hm, hdm⟩ := ih hs'; exact ⟨m, Multiset.mem_cons_of_mem hm, hdm⟩

/-- Over a characteristic-zero field, any finite index type admits a multiset-product injective
map via distinct prime numbers. -/
theorem exists_multisetProdInjective_of_charZero (k ι : Type*) [Field k] [CharZero k]
    [Finite ι] : ∃ f : ι → k, MultisetProdInjective f := by
  classical
  let _ := Fintype.ofFinite ι; let e := Fintype.equivFin ι
  let g : ι → ℕ := fun i ↦ Nat.nth Nat.Prime (e i)
  have hgp : ∀ i, (g i).Prime :=
    fun i ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (e i)
  have hgi : Function.Injective g :=
    fun _ _ h ↦ e.injective (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h))
  refine ⟨fun i ↦ (g i : k), fun i ↦ Nat.cast_ne_zero.mpr (hgp i).ne_zero, fun s t hst ↦ ?_⟩
  have hnat : (s.map g).prod = (t.map g).prod :=
    Nat.cast_inj.mp (by simpa using hst : ((s.map g).prod : k) = ((t.map g).prod : k))
  clear hst
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    cases t using Multiset.induction_on with
    | empty => rfl
    | cons b t' =>
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_cons,
        Multiset.prod_cons] at hnat
      exact absurd (mul_eq_one.mp hnat.symm).1 (hgp b).ne_one
  | cons a s' ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at hnat
    rcases prime_dvd_multiset_prod_nat (hgp a) ⟨(s'.map g).prod, hnat.symm⟩ with ⟨m, hm, hdam⟩
    rcases Multiset.mem_map.mp hm with ⟨b, hb, rfl⟩
    obtain rfl : a = b := hgi (((Nat.dvd_prime (hgp b)).mp hdam).resolve_left (hgp a).ne_one)
    rw [← Multiset.cons_erase hb] at hnat ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons] at hnat
    rw [ih (t.erase a) (mul_left_cancel₀ (hgp a).ne_zero hnat)]
private lemma countable_of_finset_sum_surj {κ A L : Type*} [AddCommMonoid L]
    [Countable κ] [Countable A] (term : κ → A → L)
    (hsurj : ∀ l : L, ∃ s : Finset κ, ∃ f : κ → A, l = ∑ x ∈ s, term x (f x)) : Countable L := by
  classical
  let fold : List (κ × A) → L := fun xs ↦ xs.foldr (fun p acc ↦ term p.1 p.2 + acc) 0
  refine Function.Surjective.countable (f := fold) fun l ↦ ?_
  obtain ⟨s, f, rfl⟩ := hsurj l; refine ⟨s.toList.map (fun x ↦ (x, f x)), ?_⟩
  have hfold : ∀ (xs : List κ), xs.Nodup →
      fold (xs.map fun x ↦ (x, f x)) = ∑ x ∈ xs.toFinset, term x (f x) := by
    intro xs hxs; induction xs with
    | nil => simp [fold]
    | cons x xs' ih =>
      rw [List.nodup_cons] at hxs; simp only [List.map_cons, List.foldr_cons, fold] at ih ⊢
      rw [ih hxs.2, List.toFinset_cons, Finset.sum_insert (by simpa using hxs.1)]
  rw [hfold _ (Finset.nodup_toList s), Finset.toList_toFinset]
private lemma countable_bot_subfield (k : Type*) [Field k] : Countable ↥(⊥ : Subfield k) := by
  let S : Subfield k :=
    { carrier := Set.range fun p : ℤ × { b : ℤ // (b : k) ≠ 0 } ↦ (p.1 : k) / (p.2.1 : k)
      zero_mem' := ⟨⟨0, ⟨1, by simp⟩⟩, by simp⟩
      one_mem' := ⟨⟨1, ⟨1, by simp⟩⟩, by simp⟩
      add_mem' := by
        rintro _ _ ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ ⟨⟨c, ⟨d, hd⟩⟩, rfl⟩
        exact ⟨⟨a * d + c * b, ⟨b * d, by simpa using mul_ne_zero hb hd⟩⟩,
          by field_simp [hb, hd]; push_cast; ring⟩
      neg_mem' := by rintro _ ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩; exact ⟨⟨-a, ⟨b, hb⟩⟩, by simp [neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ ⟨⟨c, ⟨d, hd⟩⟩, rfl⟩
        exact ⟨⟨a * c, ⟨b * d, by simpa using mul_ne_zero hb hd⟩⟩, by push_cast; ring⟩
      inv_mem' := by
        rintro _ ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩; by_cases ha : (a : k) = 0
        · exact ⟨⟨0, ⟨1, by simp⟩⟩, by simp [ha]⟩
        · exact ⟨⟨b, ⟨a, ha⟩⟩, by simp [inv_div]⟩ }
  have hcntS : Countable ↥S := (Set.countable_range _).to_subtype
  exact Function.Injective.countable (f := fun x : ↥(⊥ : Subfield k) ↦
    (⟨x.1, (bot_le : (⊥ : Subfield k) ≤ S) x.2⟩ : ↥S))
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥S ↦ (z : k)) h)
private lemma multisetProdInjective_of_algebraicIndependent {F k ι : Type*} [Field F] [Field k]
    [Algebra F k] {f : ι → k} (hf : AlgebraicIndependent F f) : MultisetProdInjective f := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hf
  refine ⟨fun i h0 ↦ MvPolynomial.X_ne_zero i (hinj (by simp [h0] :
    MvPolynomial.aeval f (MvPolynomial.X i : MvPolynomial ι F) =
      MvPolynomial.aeval f (0 : MvPolynomial ι F))), fun s t hst ↦ ?_⟩
  have hprod : ∀ u : Multiset ι, ∃ d : ι →₀ ℕ, (∀ j, d j = u.count j) ∧
      (u.map MvPolynomial.X : Multiset (MvPolynomial ι F)).prod = MvPolynomial.monomial d 1 := by
    intro u; induction u using Multiset.induction_on with
    | empty => exact ⟨0, fun _ ↦ rfl, by simp⟩
    | cons a u' ih =>
      rcases ih with ⟨d, hd, hprod'⟩; refine ⟨Finsupp.single a 1 + d, fun j ↦ ?_, ?_⟩
      · by_cases hj : a = j
        · subst hj; simp [hd]; omega
        · simp [Finsupp.single_eq_of_ne (Ne.symm hj), hd, Multiset.count_cons_of_ne (Ne.symm hj)]
      · rw [Multiset.map_cons, Multiset.prod_cons, hprod', MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  obtain ⟨ds, hds, hps⟩ := hprod s; obtain ⟨dt, hdt, hpt⟩ := hprod t
  have hm : ∀ u : Multiset ι, MvPolynomial.aeval f
      ((u.map MvPolynomial.X : Multiset (MvPolynomial ι F)).prod) = (u.map f).prod := fun u ↦ by
    induction u using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]
  have hmon : MvPolynomial.monomial ds (1 : F) = MvPolynomial.monomial dt 1 :=
    hinj (by rw [← hps, ← hpt, hm s, hm t, hst])
  have hds_dt := (MvPolynomial.monomial_left_inj (one_ne_zero (α := F))).mp hmon
  exact Multiset.ext.mpr fun j ↦ by rw [← hds j, ← hdt j, hds_dt]
/-- Over an uncountable field, any finite index type admits a multiset-product injective map
from an infinite transcendence basis over the prime subfield. -/
theorem exists_multisetProdInjective_of_uncountable (k ι : Type*) [Field k] [Uncountable k]
    [Finite ι] : ∃ f : ι → k, MultisetProdInjective f := by
  classical
  let F := ↥(⊥ : Subfield k); have hcntF : Countable F := countable_bot_subfield k
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have hsinf : s.Infinite := by
    intro hs_fin
    let _ : Finite s := hs_fin.to_subtype; let _ : Countable s := Finite.to_countable
    have hcntDeg : Countable (s →₀ ℕ) := countable_of_finset_sum_surj Finsupp.single
      fun f ↦ ⟨f.support, f, f.sum_single.symm⟩
    have hcntMv : Countable (MvPolynomial s F) := countable_of_finset_sum_surj
      (fun m c ↦ MvPolynomial.monomial m c) fun P ↦ ⟨P.support, P.coeff, P.as_sum⟩
    have hcntFrac : Countable (FractionRing (MvPolynomial s F)) := Function.Surjective.countable
      (f := fun p : MvPolynomial s F × nonZeroDivisors (MvPolynomial s F) ↦
        IsLocalization.mk' (FractionRing (MvPolynomial s F)) p.1 p.2)
      fun q ↦ IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial s F)) q
    let hind : AlgebraicIndependent F ((↑) : s → k) := hs.1
    let E := IntermediateField.adjoin F (Set.range ((↑) : s → k))
    have hrange := PaperLib.MvPolynomial.fieldRange_fractionRingLiftOfAlgIndep hind
    have hcntE : Countable ↥E := Function.Surjective.countable
      (f := fun x : FractionRing (MvPolynomial s F) ↦
        (⟨PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hind x, by
          change _ ∈ IntermediateField.adjoin F (Set.range ((↑) : s → k))
          rw [← hrange]; exact ⟨x, rfl⟩⟩ : ↥E)) fun ⟨y, hy⟩ ↦ by
      change y ∈ IntermediateField.adjoin F (Set.range ((↑) : s → k)) at hy
      rw [← hrange] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩
    have hcntPoly : Countable (Polynomial ↥E) := countable_of_finset_sum_surj
      (fun n c ↦ Polynomial.monomial n c) fun P ↦ ⟨P.support, P.coeff, P.as_sum_support⟩
    have halg : Algebra.IsAlgebraic ↥E k := IsTranscendenceBasis.isAlgebraic_field hs
    have huniv : (Set.univ : Set k) ⊆ ⋃ p : { p : Polynomial ↥E // p ≠ 0 }, p.1.rootSet k :=
      fun x _ ↦ let ⟨p, hp0, hpx⟩ := halg.isAlgebraic x
        Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, Polynomial.mem_rootSet.mpr ⟨hp0, hpx⟩⟩
    exact not_countable ((Set.countable_univ_iff).mp (Set.Countable.mono huniv
      (Set.countable_iUnion fun p ↦ (p.1.rootSet_finite k).countable)))
  let _ := Fintype.ofFinite ι; let e := Fintype.equivFin ι; let emb := hsinf.natEmbedding
  exact ⟨fun i ↦ ((emb (e i) : s) : k), multisetProdInjective_of_algebraicIndependent
    (hs.1.comp (fun i ↦ emb (e i)) (emb.injective.comp (Fin.val_injective.comp e.injective)))⟩

end MultisetProdInjective

/-! ### Explicit sharp effective `P_N`-module (Theorem 7(ii)) and stabilization (Corollary 8) -/

section EffectiveModule

@[ext]
private structure TruncBasisFiber (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : Type where
  idx : ℕ
  valid : (x ∈ truncActive Q N ∧ idx ∈ truncIndices Q N x) ∨ (x ∉ truncActive Q N ∧ idx = 0)
private instance {Q : Type u} [Quiver.{v} Q] {N : ℕ} {x : Q} :
    DecidableEq (TruncBasisFiber Q N x) := fun a b ↦
  if h : a.idx = b.idx then isTrue (TruncBasisFiber.ext h)
  else isFalse (fun hab ↦ h (congrArg TruncBasisFiber.idx hab))
private lemma truncBasisFiber_lt {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N)
    {x : Q} (f : TruncBasisFiber Q N x) : f.idx < N :=
  f.valid.elim (fun h ↦ (mem_truncIndices_iff.mp h.2).1) (fun h ↦ h.2 ▸ hN)
@[instance_reducible]
private noncomputable def fintypeTruncBasisFiber {Q : Type u} [Quiver.{v} Q] {N : ℕ}
    (hN : 0 < N) (x : Q) : Fintype (TruncBasisFiber Q N x) :=
  Fintype.ofInjective (fun f : TruncBasisFiber Q N x ↦ (⟨f.idx, truncBasisFiber_lt hN f⟩ : Fin N))
    fun _ _ h ↦ TruncBasisFiber.ext (congrArg Fin.val h)
private lemma card_truncBasisFiber {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) (x : Q) :
    @Fintype.card (TruncBasisFiber Q N x) (fintypeTruncBasisFiber hN x) =
      truncTargetDim Q N x := by
  classical
  let _ := fintypeTruncBasisFiber hN x
  by_cases hx : x ∈ truncActive Q N
  · have e : TruncBasisFiber Q N x ≃ ↥(truncIndices Q N x) :=
      ⟨fun f ↦ ⟨f.idx, f.valid.elim And.right fun h ↦ absurd hx h.1⟩,
        fun i ↦ ⟨i.1, Or.inl ⟨hx, i.2⟩⟩, fun _ ↦ TruncBasisFiber.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    rw [Fintype.card_congr e, Fintype.card_coe, truncTargetDim_eq_card_truncIndices hN hx]
  · have e : TruncBasisFiber Q N x ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨0, Or.inr ⟨hx, rfl⟩⟩,
        fun f ↦ TruncBasisFiber.ext (f.valid.elim (fun h ↦ absurd h.1 hx) And.right).symm,
        fun () ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_unit,
      truncTargetDim_eq_one_of_notMem_truncActive hN hx]
private noncomputable def truncStepIdx (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x y : Q)
    (i : ℕ) : Option ℕ := by
  classical exact if x ∈ truncActive Q N then
    if y ∈ truncActive Q N then
      let S := (truncIndices Q N y).filter (i < ·)
      if hS : S.Nonempty then some (S.min' hS) else none
    else some 0
  else if hy : y ∈ truncActive Q N then some ((truncIndices Q N y).min' hy) else some 0
private lemma truncStepIdx_valid {Q : Type u} [Quiver.{v} Q] {N : ℕ} {x y : Q} {i j : ℕ}
    (h : truncStepIdx Q N x y i = some j) :
    (y ∈ truncActive Q N ∧ j ∈ truncIndices Q N y) ∨ (y ∉ truncActive Q N ∧ j = 0) := by
  classical dsimp [truncStepIdx] at h
  by_cases hx : x ∈ truncActive Q N <;> by_cases hy : y ∈ truncActive Q N <;>
    simp only [hx, hy, ↓reduceIte, ↓reduceDIte] at h
  · by_cases hS : ((truncIndices Q N y).filter (i < ·)).Nonempty <;>
      simp only [hS, ↓reduceDIte] at h
    · cases h; exact Or.inl ⟨hy, (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1⟩
    · cases h
  · cases h; exact Or.inr ⟨hy, rfl⟩
  · cases h; exact Or.inl ⟨hy, Finset.min'_mem _ hy⟩
  · cases h; exact Or.inr ⟨hy, rfl⟩
private lemma truncStepIdx_lt_of_active {Q : Type u} [Quiver.{v} Q] {N : ℕ} {x y : Q} {i j : ℕ}
    (hx : x ∈ truncActive Q N) (hy : y ∈ truncActive Q N) (h : truncStepIdx Q N x y i = some j) :
    i < j := by
  classical dsimp [truncStepIdx] at h; simp only [hx, hy, ↓reduceIte] at h
  by_cases hS : ((truncIndices Q N y).filter (i < ·)).Nonempty <;>
    simp only [hS, ↓reduceDIte] at h
  · cases h; exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  · cases h
private lemma truncLow_le_sub_of_le_lPlus {Q : Type u} [Quiver.{v} Q] {N m : ℕ} {y : Q}
    (hm : (m : ℕ∞) ≤ lPlus Q y) : truncLow Q N y ≤ N - 1 - m :=
  truncLow_le_iff.mpr (le_trans (ENat.natCast_le_natCast.mpr (by omega)) hm)
private noncomputable def truncHatIdx (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x : Q) : ℕ := by
  classical exact if h : x ∈ truncActive Q N then (truncIndices Q N x).min' h else 0
private lemma truncHatIdx_valid {Q : Type u} [Quiver.{v} Q] (N : ℕ) (x : Q) :
    (x ∈ truncActive Q N ∧ truncHatIdx Q N x ∈ truncIndices Q N x) ∨
      (x ∉ truncActive Q N ∧ truncHatIdx Q N x = 0) := by
  classical dsimp [truncHatIdx]; split_ifs with hx <;>
    [exact Or.inl ⟨hx, Finset.min'_mem _ hx⟩; exact Or.inr ⟨hx, rfl⟩]
private lemma truncHatIdx_le_sub {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) {m : ℕ} {x : Q}
    (hm : (m : ℕ∞) ≤ lPlus Q x) (hx : x ∈ truncActive Q N) : truncHatIdx Q N x ≤ N - 1 - m := by
  classical dsimp [truncHatIdx]; simp only [hx, ↓reduceDIte]
  have hne := hx; rw [mem_truncActive_iff, truncIndices_eq_Icc hN x, Finset.nonempty_Icc] at hne
  exact (Finset.min'_le _ _ ((truncIndices_eq_Icc hN x).symm ▸
    Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)).trans (truncLow_le_sub_of_le_lPlus hm)

private lemma truncStepIdx_of_hom {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) {x y : Q}
    (α : x ⟶ y) {m i : ℕ} (hmN : m + 1 < N) (hm : (m : ℕ∞) ≤ lPlus Q y)
    (hi : (x ∈ truncActive Q N ∧ i ∈ truncIndices Q N x) ∨ (x ∉ truncActive Q N ∧ i = 0))
    (hle : x ∈ truncActive Q N → i ≤ N - 1 - (m + 1)) :
    ∃ j, truncStepIdx Q N x y i = some j ∧
      ((y ∈ truncActive Q N ∧ j ∈ truncIndices Q N y) ∨ (y ∉ truncActive Q N ∧ j = 0)) ∧
      (y ∈ truncActive Q N → j ≤ N - 1 - m) := by
  classical by_cases hy : y ∈ truncActive Q N
  · by_cases hx : x ∈ truncActive Q N
    · have hi_le : (i : ℕ∞) ≤ lMinus Q x := natCast_le_lMinus_iff.mpr
        (mem_truncIndices_iff.mp (hi.elim And.right fun h ↦ absurd hx h.1)).2.1
      have hi1_le : ((i + 1 : ℕ) : ℕ∞) ≤ lMinus Q y := by
        simpa [Nat.cast_add] using (add_le_add hi_le le_rfl).trans (lMinus_add_one_le_of_hom α)
      have hi1_sub : i + 1 ≤ N - 1 - m := by have := hle hx; omega
      have hne := hy
      rw [mem_truncActive_iff, truncIndices_eq_Icc hN y, Finset.nonempty_Icc] at hne
      let j₀ := max (truncLow Q N y) (i + 1)
      have hj₀ : j₀ ∈ (truncIndices Q N y).filter (i < ·) := Finset.mem_filter.mpr
        ⟨(truncIndices_eq_Icc hN y).symm ▸ Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le hne
          ((le_truncHigh_iff (hi1_sub.trans (Nat.sub_le _ _))).mpr hi1_le)⟩,
          lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)⟩
      have hS : ((truncIndices Q N y).filter (i < ·)).Nonempty := ⟨j₀, hj₀⟩
      have hstep : truncStepIdx Q N x y i =
          some (((truncIndices Q N y).filter (i < ·)).min' hS) := by
        dsimp [truncStepIdx]; simp only [hx, hy, hS, ↓reduceIte, ↓reduceDIte]
      exact ⟨_, hstep, truncStepIdx_valid hstep, fun _ ↦
        (Finset.min'_le _ _ hj₀).trans (max_le (truncLow_le_sub_of_le_lPlus hm) hi1_sub)⟩
    · have hstep : truncStepIdx Q N x y i = some ((truncIndices Q N y).min' hy) := by
        dsimp [truncStepIdx]; simp only [hx, hy, ↓reduceIte, ↓reduceDIte]
      refine ⟨_, hstep, truncStepIdx_valid hstep, fun _ ↦ ?_⟩
      rw [show (truncIndices Q N y).min' hy = truncHatIdx Q N y by dsimp [truncHatIdx]; simp [hy]]
      exact truncHatIdx_le_sub hN hm hy
  · have hstep : truncStepIdx Q N x y i = some 0 := by
      dsimp [truncStepIdx]; by_cases hx : x ∈ truncActive Q N <;> simp [hx, hy]
    exact ⟨0, hstep, truncStepIdx_valid hstep, fun h ↦ absurd h hy⟩

private lemma mem_truncActive_of_sum_length_ge {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N)
    {a c b : Q} (p₁ : Quiver.Path a c) (p₂ : Quiver.Path c b)
    (hlen : N - 1 ≤ p₁.length + p₂.length) : c ∈ truncActive Q N := by
  rw [mem_truncActive_iff]; by_cases h1 : p₁.length ≤ N - 1
  · obtain ⟨z, q₁, _, _, hq₁⟩ :=
      p₂.exists_eq_comp_of_le_length (n := N - 1 - p₁.length) (by omega)
    exact ⟨p₁.length, mem_truncIndices_iff.mpr ⟨by omega, ⟨a, p₁, rfl⟩, ⟨z, q₁, hq₁⟩⟩⟩
  · obtain ⟨v, p₁', q₂, hcomp, _⟩ :=
      p₁.exists_eq_comp_of_le_length (n := p₁.length - (N - 1)) (Nat.sub_le _ _)
    have hq₂ : q₂.length = N - 1 := by have hc := p₁'.length_comp q₂; rw [← hcomp] at hc; omega
    exact ⟨N - 1, mem_truncIndices_iff.mpr
      ⟨by omega, ⟨v, q₂, hq₂⟩, ⟨c, Quiver.Path.nil, by simp⟩⟩⟩

private noncomputable def projVertexEnd (k : Type w) (Q : Type u) [Field k] [Quiver.{v} Q]
    [DecidableEq Q] (N : ℕ) (a : Q) : Module.End k ((Σ v : Q, TruncBasisFiber Q N v) → k) where
  toFun v c := if c.1 = a then v c else 0
  map_add' _ _ := by ext c; dsimp; by_cases hc : c.1 = a <;> simp [hc]
  map_smul' _ _ := by ext c; dsimp; by_cases hc : c.1 = a <;> simp [hc]

private lemma projVertexEnd_piSingle {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q]
    [DecidableEq Q] (N : ℕ) (a : Q) (fa : TruncBasisFiber Q N a) :
    projVertexEnd k Q N a (Pi.single ⟨a, fa⟩ (1 : k) :
      (Σ v : Q, TruncBasisFiber Q N v) → k) = Pi.single ⟨a, fa⟩ 1 := by
  ext c; dsimp [projVertexEnd]; by_cases hc : c.1 = a
  · simp [hc]
  · have hne : c ≠ ⟨a, fa⟩ := fun h ↦ hc (congrArg Sigma.fst h); simp [hc, Pi.single_eq_of_ne hne]

section PathEnd

variable {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [DecidableEq Q]

private noncomputable def arrowEnd {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {x y : Q} (α : x ⟶ y) : Module.End k ((Σ v : Q, TruncBasisFiber Q N v) → k) where
  toFun v c := let _ := fintypeTruncBasisFiber hN x
    if c.1 = y then ∑ fi : TruncBasisFiber Q N x, if truncStepIdx Q N x y fi.idx = some c.2.idx
      then p (⟨x, y, α⟩, ⟨fi.idx, truncBasisFiber_lt hN fi⟩) * v ⟨x, fi⟩ else 0 else 0
  map_add' _ _ := by
    let _ := fintypeTruncBasisFiber hN x; ext c; dsimp; by_cases hc : c.1 = y
    · simp only [hc, ↓reduceIte]; simp_rw [mul_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · simp [hc]
  map_smul' _ _ := by
    let _ := fintypeTruncBasisFiber hN x; ext c; dsimp; by_cases hc : c.1 = y
    · simp only [hc, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_left_comm]
    · simp [hc]

private lemma arrowEnd_piSingle_eq_zero {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {x y : Q} (α : x ⟶ y) (fi : TruncBasisFiber Q N x)
    (hnone : truncStepIdx Q N x y fi.idx = none) : arrowEnd hN p α (Pi.single ⟨x, fi⟩ 1) = 0 := by
  let _ := fintypeTruncBasisFiber hN x; ext c; dsimp [arrowEnd]; split_ifs
  · refine Finset.sum_eq_zero fun fi' _ ↦ ?_; by_cases hfi : fi' = fi
    · subst hfi; simp [hnone]
    · simp [Pi.single_eq_of_ne (show (⟨x, fi'⟩ : Σ v, _) ≠ ⟨x, fi⟩ from by simpa using hfi)]
  · rfl

private lemma arrowEnd_piSingle_some {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {x y : Q} (α : x ⟶ y) (fi : TruncBasisFiber Q N x) {j : ℕ}
    (hsome : truncStepIdx Q N x y fi.idx = some j) : arrowEnd hN p α (Pi.single ⟨x, fi⟩ 1) =
      p (⟨x, y, α⟩, ⟨fi.idx, truncBasisFiber_lt hN fi⟩) •
        Pi.single ⟨y, ⟨j, truncStepIdx_valid hsome⟩⟩ 1 := by
  classical let _ := fintypeTruncBasisFiber hN x; ext ⟨y', fc⟩; dsimp [arrowEnd]
  by_cases hcy : y' = y
  · subst hcy; simp only [↓reduceIte]; rw [Finset.sum_eq_single fi]
    · simp only [Pi.single_apply, hsome, Option.some.injEq]
      by_cases hfc : fc.idx = j
      · have hpair : (⟨y', fc⟩ : Σ v : Q, TruncBasisFiber Q N v) =
            ⟨y', ⟨j, truncStepIdx_valid hsome⟩⟩ := by congr 1; exact TruncBasisFiber.ext hfc
        simp [hfc, hpair]
      · have hne' : fc ≠ ⟨j, truncStepIdx_valid hsome⟩ :=
          fun h ↦ hfc (congrArg TruncBasisFiber.idx h)
        simp [Ne.symm hfc, hne']
    · exact fun fi' _ hne ↦ by simp [Pi.single_eq_of_ne (fun h ↦ hne (by simpa using h) :
        (⟨x, fi'⟩ : Σ v : Q, TruncBasisFiber Q N v) ≠ ⟨x, fi⟩)]
    · exact fun h ↦ absurd (Finset.mem_univ fi) h
  · have hp : (⟨y', fc⟩ : Σ v : Q, TruncBasisFiber Q N v) ≠
        ⟨y, ⟨j, truncStepIdx_valid hsome⟩⟩ := fun h ↦ hcy (congrArg Sigma.fst h)
    simp only [hcy, ↓reduceIte]; simp [Pi.single_eq_of_ne hp]

private noncomputable def pathEnd {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {a : Q} : ∀ {b : Q}, Quiver.Path a b → Module.End k ((Σ v : Q, TruncBasisFiber Q N v) → k)
  | _, .nil => projVertexEnd k Q N a
  | _, .cons q α => (arrowEnd hN p α).comp (pathEnd hN p q)

private lemma pathEnd_nil {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k) (a : Q) :
    pathEnd hN p (Quiver.Path.nil : Quiver.Path a a) = projVertexEnd k Q N a := by rw [pathEnd]

private lemma pathEnd_cons {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {a u b : Q} (q : Quiver.Path a u) (α : u ⟶ b) :
    pathEnd hN p (q.cons α) = (arrowEnd hN p α).comp (pathEnd hN p q) := by rw [pathEnd]

private lemma pathEnd_apply_coord_ne {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {a b : Q} (q : Quiver.Path a b) (v : (Σ v : Q, TruncBasisFiber Q N v) → k)
    {c : Σ v : Q, TruncBasisFiber Q N v} (hc : c.1 ≠ b) : pathEnd hN p q v c = 0 := by
  cases q <;> [rw [pathEnd_nil]; rw [pathEnd_cons]] <;>
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hc

private lemma pathEnd_eq_zero_of_coord_eq {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {a b : Q} (q : Quiver.Path a b) {v : (Σ v : Q, TruncBasisFiber Q N v) → k}
    (hv : ∀ c : Σ v : Q, TruncBasisFiber Q N v, c.1 = a → v c = 0) : pathEnd hN p q v = 0 := by
  induction q with
  | nil => rw [pathEnd_nil]; ext c; dsimp [projVertexEnd]; split_ifs with h <;> simp [hv, h]
  | cons _ _ ih => rw [pathEnd_cons, LinearMap.comp_apply, ih, map_zero]

private lemma pathEnd_comp {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k)
    {a b c : Q} (q₁ : Quiver.Path a b) (q₂ : Quiver.Path b c) :
    pathEnd hN p (q₁.comp q₂) = (pathEnd hN p q₂).comp (pathEnd hN p q₁) := by
  induction q₂ with
  | nil =>
    rw [Quiver.Path.comp_nil, pathEnd_nil]; ext v d; dsimp [projVertexEnd]
    split_ifs with hd <;> [rfl; exact pathEnd_apply_coord_ne hN p q₁ v hd]
  | cons _ _ ih =>
    rw [Quiver.Path.comp_cons, pathEnd_cons, pathEnd_cons, ih, LinearMap.comp_assoc]

private lemma linearMap_eq_of_piSingle {ι : Type u} [Finite ι] [DecidableEq ι]
    {f g : Module.End k (ι → k)} (h : ∀ b : ι, f (Pi.single b 1) = g (Pi.single b 1)) :
    f = g := by
  let _ := Fintype.ofFinite ι; apply LinearMap.ext; intro v
  have hv : v = ∑ b : ι, v b • Pi.single b (1 : k) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, map_smul, h b]

private lemma pathEnd_eq_zero_of_length_ge [Finite Q] {N : ℕ} (hN : 0 < N)
    (p : (Quiver.Total Q × Fin N) → k) {a b : Q} (ω : Quiver.Path a b) (hω : N ≤ ω.length) :
    pathEnd hN p ω = 0 := by
  classical let _ := Fintype.ofFinite Q; let _ (v : Q) := fintypeTruncBasisFiber hN v
  refine linearMap_eq_of_piSingle fun ⟨a', fi₀⟩ ↦ ?_
  by_cases hba : a' ≠ a
  · exact pathEnd_eq_zero_of_coord_eq hN p ω fun c hc ↦
      Pi.single_eq_of_ne (fun h ↦ hba (hc.symm.trans (congrArg Sigma.fst h)).symm) 1
  · push Not at hba; subst hba
    have hstep : ∀ {c : Q} (r : Quiver.Path a' c) (s : Quiver.Path c b),
        N ≤ r.length + s.length → pathEnd hN p r (Pi.single ⟨a', fi₀⟩ 1) = 0 ∨
          ∃ (fc : TruncBasisFiber Q N c) (coeff : k), fi₀.idx + r.length ≤ fc.idx ∧
            pathEnd hN p r (Pi.single ⟨a', fi₀⟩ 1) = coeff • Pi.single ⟨c, fc⟩ 1 := by
      intro c r; induction r with
      | nil => exact fun _ _ ↦ Or.inr ⟨fi₀, 1, le_rfl,
          by rw [pathEnd_nil, projVertexEnd_piSingle, one_smul]⟩
      | @cons u c r' α ih =>
        intro s hrs; rcases ih (α.toPath.comp s) (by
            simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath,
              Quiver.Path.length_cons] at *; omega) with
          hr0 | ⟨fu, coeff, hle, heq⟩
        · left; rw [pathEnd_cons, LinearMap.comp_apply, hr0, map_zero]
        · have hu_act := mem_truncActive_of_sum_length_ge hN r' (α.toPath.comp s) (by
            simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath,
              Quiver.Path.length_cons] at *; omega)
          have hc_act := mem_truncActive_of_sum_length_ge hN (r'.cons α) s
            (Nat.le_trans (Nat.sub_le N 1) hrs)
          rw [pathEnd_cons, LinearMap.comp_apply, heq, map_smul]
          cases hst : truncStepIdx Q N u c fu.idx with
          | none => left; rw [arrowEnd_piSingle_eq_zero hN p α fu hst, smul_zero]
          | some j =>
            have hlt : fu.idx < j := truncStepIdx_lt_of_active hu_act hc_act hst
            exact Or.inr ⟨⟨j, truncStepIdx_valid hst⟩,
              coeff * p (⟨u, c, α⟩, ⟨fu.idx, truncBasisFiber_lt hN fu⟩), by simp; omega,
              by rw [arrowEnd_piSingle_some hN p α fu hst, smul_smul]⟩
    rcases hstep ω Quiver.Path.nil (by simpa using hω) with h0 | ⟨fb, _, hle, _⟩
    · exact h0
    · exfalso; have hlt := truncBasisFiber_lt hN fb; omega

end PathEnd

private noncomputable def nextTruncIdx (Q : Type u) [Quiver.{v} Q] (N : ℕ) (x y : Q)
    (i : ℕ) : ℕ := (truncStepIdx Q N x y i).getD 0

private noncomputable def traceList (Q : Type u) [Quiver.{v} Q] (N : ℕ) :
    ℕ → List (Quiver.Total Q) → List (Quiver.Total Q × ℕ)
  | _, [] => []
  | i, α :: l => (α, i) :: traceList Q N (nextTruncIdx Q N α.left α.right i) l

private noncomputable def traceEndIdx (Q : Type u) [Quiver.{v} Q] (N : ℕ) :
    ℕ → List (Quiver.Total Q) → ℕ
  | i, [] => i
  | i, α :: l => traceEndIdx Q N (nextTruncIdx Q N α.left α.right i) l

private lemma length_traceList (Q : Type u) [Quiver.{v} Q] (N i : ℕ)
    (l : List (Quiver.Total Q)) : (traceList Q N i l).length = l.length := by
  induction l generalizing i with | nil => rfl | cons _ _ ih => simp [traceList, ih]

private lemma mem_traceList_iff {Q : Type u} [Quiver.{v} Q] (N : ℕ) :
    ∀ (l : List (Quiver.Total Q)) (i : ℕ) (a : Quiver.Total Q) (k : ℕ),
      (a, k) ∈ traceList Q N i l ↔ ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ k = traceEndIdx Q N i l₁
  | [], _, _, _ => by simp [traceList]
  | b :: bs, i, a, k => by
    simp only [traceList, List.mem_cons, Prod.mk.injEq,
      mem_traceList_iff N bs (nextTruncIdx Q N b.left b.right i) a k]
    exact ⟨by rintro (⟨rfl, rfl⟩ | ⟨l₁, l₂, rfl, rfl⟩) <;>
        [exact ⟨[], bs, rfl, rfl⟩; exact ⟨b :: l₁, l₂, rfl, rfl⟩],
      by rintro ⟨_ | ⟨b', l₁⟩, l₂, hlist, rfl⟩ <;> cases hlist <;>
        [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨l₁, l₂, rfl, rfl⟩]⟩

private def extendWeight {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] (N : ℕ)
    (p : (Quiver.Total Q × Fin N) → k) (tk : Quiver.Total Q × ℕ) : k :=
  if h : tk.2 < N then p (tk.1, ⟨tk.2, h⟩) else 0

private lemma map_extendWeight_ne_zero {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] (N : ℕ)
    {p : (Quiver.Total Q × Fin N) → k} (hp : MultisetProdInjective p)
    {l : List (Quiver.Total Q × ℕ)} (hl : ∀ tk ∈ l, tk.2 < N) :
    (l.map (extendWeight N p)).prod ≠ 0 :=
  List.prod_ne_zero fun h0 ↦ by
    rcases List.mem_map.mp h0 with ⟨tk, hmem, hval⟩
    have hlt := hl tk hmem; simp only [extendWeight, hlt, ↓reduceDIte] at hval; exact hp.1 _ hval

private lemma multiset_eq_of_map_extendWeight_prod_eq {k : Type w} {Q : Type u} [Field k]
    [Quiver.{v} Q] (N : ℕ) {p : (Quiver.Total Q × Fin N) → k} (hp : MultisetProdInjective p)
    {l₁ l₂ : List (Quiver.Total Q × ℕ)} (h₁ : ∀ tk ∈ l₁, tk.2 < N) (h₂ : ∀ tk ∈ l₂, tk.2 < N)
    (hprod : (l₁.map (extendWeight N p)).prod = (l₂.map (extendWeight N p)).prod) :
    (l₁ : Multiset (Quiver.Total Q × ℕ)) = (l₂ : Multiset (Quiver.Total Q × ℕ)) := by
  let lift : ∀ l : List (Quiver.Total Q × ℕ), (∀ tk ∈ l, tk.2 < N) →
      List (Quiver.Total Q × Fin N) := fun l hl ↦ l.pmap (fun tk h ↦ (tk.1, ⟨tk.2, h⟩)) hl
  have hmap_p : ∀ l hl, (lift l hl).map p = l.map (extendWeight N p) := fun l ↦ by
    induction l with | nil => exact fun _ ↦ rfl | cons tk ls ih =>
      intro hl; simp only [lift, List.pmap_cons, List.map_cons, extendWeight, hl tk (by simp),
        ↓reduceDIte]; rw [ih fun x hx ↦ hl x (by simp [hx])]
  have hmap_val : ∀ l hl, (lift l hl).map (fun x ↦ (x.1, (x.2 : ℕ))) = l := fun l ↦ by
    induction l with | nil => exact fun _ ↦ rfl | cons _ _ ih =>
      intro hl; exact congrArg₂ List.cons rfl (ih fun x hx ↦ hl x (by simp [hx]))
  have hms : (lift l₁ h₁ : Multiset _) = (lift l₂ h₂ : Multiset _) :=
    hp.2 _ _ (by simpa [Multiset.map_coe, Multiset.prod_coe, hmap_p] using hprod)
  simpa [Multiset.map_coe, hmap_val] using
    congrArg (Multiset.map fun x : Quiver.Total Q × Fin N ↦ (x.1, (x.2 : ℕ))) hms

private lemma pathEnd_ofPath_trace {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q]
    [DecidableEq Q] {N : ℕ} (hN : 0 < N) (p : (Quiver.Total Q × Fin N) → k) (m : ℕ) :
    ∀ {x y : Q} (ω : Quiver.Path x y), ω.length = m → m < N →
      ∀ (fx : TruncBasisFiber Q N x), (x ∈ truncActive Q N → fx.idx ≤ N - 1 - m) →
      ∃ (fy : TruncBasisFiber Q N y), (∀ tk ∈ traceList Q N fx.idx ω.toTotalList, tk.2 < N) ∧
        pathEnd hN p ω (Pi.single ⟨x, fx⟩ 1) =
          ((traceList Q N fx.idx ω.toTotalList).map (extendWeight N p)).prod •
            Pi.single ⟨y, fy⟩ 1 := by
  classical
  induction m with
  | zero =>
    intro x y ω hω _ fx _; obtain rfl := Quiver.Path.eq_of_length_zero ω hω
    rw [Quiver.Path.eq_nil_of_length_zero ω hω]
    exact ⟨fx, by simp [traceList], by simp [traceList, pathEnd_nil, projVertexEnd_piSingle]⟩
  | succ m' ih =>
    intro x y ω hω hmN fx hle
    obtain ⟨z, e, q, hq_len, rfl⟩ := ω.eq_toPath_comp_of_length_eq_succ hω
    obtain ⟨j, hstep, hj_valid, hj_le⟩ := truncStepIdx_of_hom hN e hmN
      (natCast_le_lPlus_iff.mpr ⟨y, q, hq_len⟩) fx.valid hle
    let fz : TruncBasisFiber Q N z := ⟨j, hj_valid⟩
    obtain ⟨fy, hlt_q, hact_q⟩ := ih q hq_len (by omega) fz hj_le
    have hnext : nextTruncIdx Q N x z fx.idx = fz.idx := by simp [nextTruncIdx, hstep, fz]
    have hfx_lt : fx.idx < N := truncBasisFiber_lt hN fx
    have hcomp_eq : pathEnd hN p (e.toPath.comp q) (Pi.single ⟨x, fx⟩ 1) =
        p (⟨x, z, e⟩, ⟨fx.idx, hfx_lt⟩) • pathEnd hN p q (Pi.single ⟨z, fz⟩ 1) := by
      rw [pathEnd_comp, LinearMap.comp_apply, Quiver.Hom.toPath, pathEnd_cons,
        LinearMap.comp_apply, pathEnd_nil, projVertexEnd_piSingle,
        arrowEnd_piSingle_some hN p e fx hstep, map_smul]
    refine ⟨fy, fun tk htk ↦ ?_, ?_⟩
    · rw [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.singleton_append,
        traceList, List.mem_cons] at htk
      rcases htk with rfl | htk' <;> [exact hfx_lt; exact hlt_q tk (by simpa [hnext] using htk')]
    · rw [hcomp_eq, hact_q, smul_smul, Quiver.Path.toTotalList_comp,
        Quiver.Path.toTotalList_toPath, List.singleton_append, traceList, List.map_cons,
        List.prod_cons, hnext]; simp only [extendWeight, hfx_lt, ↓reduceDIte]

private lemma mem_truncActive_of_cycle {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N)
    {x : Q} (c : Quiver.Path x x) (hc : 0 < c.length) : x ∈ truncActive Q N := by
  rw [mem_truncActive_iff, truncIndices_eq_Icc hN x, Finset.nonempty_Icc, truncLow_def,
    truncHigh_def, lMinus_eq_top_of_cycle Quiver.Path.nil c hc,
    lPlus_eq_top_of_cycle Quiver.Path.nil c hc, ENat.sub_top, min_eq_right le_top]; simp

private lemma traceEndIdx_cycle_strict_lt {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) :
    ∀ (n : ℕ) {u x : Q} (c : Quiver.Path u x) (s : Quiver.Path x u),
      c.length = n → 0 < c.length + s.length →
      ∀ {m_rem : ℕ}, (m_rem : ℕ∞) ≤ lPlus Q x → n + m_rem < N →
      ∀ (fu : TruncBasisFiber Q N u), (u ∈ truncActive Q N → fu.idx ≤ N - 1 - (n + m_rem)) →
      ∃ fx : TruncBasisFiber Q N x, traceEndIdx Q N fu.idx c.toTotalList = fx.idx ∧
        (x ∈ truncActive Q N → fx.idx ≤ N - 1 - m_rem) ∧ (0 < n → fu.idx < fx.idx) := by
  intro n; induction n with
  | zero =>
    intro u x c _ hc _ _ _ _ fu hle; obtain rfl := Quiver.Path.eq_of_length_zero c hc
    rw [Quiver.Path.eq_nil_of_length_zero c hc]
    exact ⟨fu, by simp [traceEndIdx], fun hx ↦ by simpa using hle hx,
      fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
  | succ n' ih =>
    intro u x c s hc hcyc m_rem hm_rem hltN fu hle
    obtain ⟨u', e, c', hc', rfl⟩ := c.eq_toPath_comp_of_length_eq_succ hc
    have hm' : ((n' + m_rem : ℕ) : ℕ∞) ≤ lPlus Q u' := by
      obtain ⟨z, q, hq⟩ := natCast_le_lPlus_iff.mp hm_rem
      exact natCast_le_lPlus_iff.mpr ⟨z, c'.comp q, by simp [hc', hq]⟩
    obtain ⟨j, hstep, hj_valid, hj_le⟩ :=
      truncStepIdx_of_hom hN e (by omega) hm' fu.valid (fun h ↦ by have := hle h; omega)
    have hlt_j : fu.idx < j := truncStepIdx_lt_of_active
      (mem_truncActive_of_cycle hN (e.toPath.comp (c'.comp s)) (by simp))
      (mem_truncActive_of_cycle hN ((c'.comp s).comp e.toPath) (by simp)) hstep
    let fu' : TruncBasisFiber Q N u' := ⟨j, hj_valid⟩
    have hcyc' : 0 < c'.length + (s.comp e.toPath).length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hcyc ⊢; omega
    obtain ⟨fx, hfx_end, hfx_le, hfx_lt⟩ :=
      ih c' (s.comp e.toPath) hc' hcyc' hm_rem (by omega) fu' hj_le
    refine ⟨fx, ?_, hfx_le, fun _ ↦ ?_⟩
    · have hnx : nextTruncIdx Q N u u' fu.idx = fu'.idx := by simp [nextTruncIdx, hstep, fu']
      rw [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.singleton_append,
        traceEndIdx, hnx, hfx_end]
    · by_cases hn' : 0 < n'
      · exact hlt_j.trans (hfx_lt hn')
      · have hn0 : n' = 0 := by omega
        obtain rfl := Quiver.Path.eq_of_length_zero c' (hc'.trans hn0)
        rw [Quiver.Path.eq_nil_of_length_zero c' (hc'.trans hn0)] at hfx_end
        exact (by simpa [traceEndIdx, fu'] using hfx_end.symm : fx.idx = j) ▸ hlt_j

private lemma traceList_inj_of_multiset_eq {Q : Type u} [Quiver.{v} Q] {N : ℕ} (hN : 0 < N) :
    ∀ (n : ℕ) {x y : Q} (ω₁ ω₂ : Quiver.Path x y),
      ω₁.length = n → ω₂.length = n → n < N →
      ∀ (fx : TruncBasisFiber Q N x), (x ∈ truncActive Q N → fx.idx ≤ N - 1 - n) →
      (traceList Q N fx.idx ω₁.toTotalList : Multiset (Quiver.Total Q × ℕ)) =
        (traceList Q N fx.idx ω₂.toTotalList : Multiset (Quiver.Total Q × ℕ)) → ω₁ = ω₂ := by
  intro n; induction n with
  | zero =>
    intro x y ω₁ ω₂ h₁ h₂ _ _ _ _; obtain rfl := Quiver.Path.eq_of_length_zero ω₁ h₁
    rw [Quiver.Path.eq_nil_of_length_zero ω₁ h₁, Quiver.Path.eq_nil_of_length_zero ω₂ h₂]
  | succ n' ih =>
    intro x y ω₁ ω₂ h₁ h₂ hnN fx hle hms
    obtain ⟨z₁, α₁, q₁, hq₁, rfl⟩ := ω₁.eq_toPath_comp_of_length_eq_succ h₁
    obtain ⟨z₂, α₂, q₂, hq₂, rfl⟩ := ω₂.eq_toPath_comp_of_length_eq_succ h₂
    have hmem : ((⟨x, z₁, α₁⟩ : Quiver.Total Q), fx.idx) ∈
        traceList Q N fx.idx (α₂.toPath.comp q₂).toTotalList := by
      have hm1 : ((⟨x, z₁, α₁⟩ : Quiver.Total Q), fx.idx) ∈ (traceList Q N fx.idx
          (α₁.toPath.comp q₁).toTotalList : Multiset (Quiver.Total Q × ℕ)) := by
        simp [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, traceList]
      rw [hms] at hm1; exact Multiset.mem_coe.mp hm1
    rw [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.singleton_append,
      traceList, List.mem_cons] at hmem
    have heq_head : (⟨x, z₁, α₁⟩ : Quiver.Total Q) = ⟨x, z₂, α₂⟩ := by
      rcases hmem with hhead | htail
      · exact (Prod.mk.inj hhead).1
      · exfalso
        obtain ⟨l₁, l₂, hl₂, hidx⟩ := (mem_traceList_iff N q₂.toTotalList _ _ _).mp htail
        have hlen_l₁ : l₁.length ≤ q₂.length := by
          have := congrArg List.length hl₂
          rw [Quiver.Path.length_toTotalList, List.length_append, List.length_cons] at this; omega
        obtain ⟨v, p₁, p₂, hp₂_comp, hp₁_len⟩ := q₂.exists_eq_comp_of_le_length hlen_l₁
        have hp_list : p₁.toTotalList = l₁ ∧ p₂.toTotalList = ⟨x, z₁, α₁⟩ :: l₂ := List.append_inj
          (by rw [← Quiver.Path.toTotalList_comp, ← hp₂_comp, hl₂])
          (by rw [Quiver.Path.length_toTotalList, hp₁_len])
        have hp₂_pos : 0 < p₂.length := by
          have := congrArg List.length hp_list.2
          rw [Quiver.Path.length_toTotalList, List.length_cons] at this; omega
        obtain ⟨_, _, _, _, hp₂_eq⟩ :=
          p₂.eq_toPath_comp_of_length_eq_succ (Nat.succ_pred_eq_of_pos hp₂_pos).symm
        have hv_eq : v = x := by
          have hhd := hp_list.2; rw [hp₂_eq, Quiver.Path.toTotalList_comp,
            Quiver.Path.toTotalList_toPath, List.singleton_append, List.cons.injEq] at hhd
          exact congrArg Quiver.Total.left hhd.1
        subst v; let c : Quiver.Path x x := α₂.toPath.comp p₁
        have hsum_len : c.length + p₂.length = n' + 1 := by
          have hql := congrArg Quiver.Path.length hp₂_comp; rw [Quiver.Path.length_comp] at hql
          simp only [c, Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega
        obtain ⟨fx', hfx'_end, _, hfx'_lt⟩ := traceEndIdx_cycle_strict_lt hN c.length c
          Quiver.Path.nil rfl (by simp [c]) (length_le_lPlus p₂)
          (by omega) fx (fun h ↦ by have := hle h; omega)
        have hfx'_eq : fx'.idx = fx.idx := by
          rw [← hfx'_end]
          change traceEndIdx Q N fx.idx (α₂.toPath.comp p₁).toTotalList = fx.idx
          rw [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.singleton_append,
            traceEndIdx, hp_list.1, ← hidx]
        exact absurd hfx'_eq (hfx'_lt (by simp [c])).ne'
    have hz : z₁ = z₂ := congrArg Quiver.Total.right heq_head
    subst hz; rw [Quiver.Total.mk.injEq] at heq_head
    obtain rfl : α₁ = α₂ := eq_of_heq heq_head.2.2
    obtain ⟨j, hstep, hj_valid, hj_le⟩ := truncStepIdx_of_hom hN α₁ hnN
      (hq₁ ▸ length_le_lPlus q₁) fx.valid (fun h ↦ by have := hle h; omega)
    let fz : TruncBasisFiber Q N z₁ := ⟨j, hj_valid⟩
    have hnext : nextTruncIdx Q N x z₁ fx.idx = fz.idx := by simp [nextTruncIdx, hstep, fz]
    rw [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.singleton_append,
      Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.singleton_append,
      traceList, traceList, hnext] at hms
    simp only [← Multiset.cons_coe, Multiset.cons_inj_right] at hms
    rw [ih q₁ q₂ hq₁ hq₂ (by omega) fz (fun h ↦ by simpa [hq₁] using hj_le h) hms]

private lemma truncatedPathSemigroup_eq_zero_or_ofPath {Q : Type u} [Quiver.{v} Q] {N : ℕ}
    (q : TruncatedPathSemigroup Q N) :
    q = 0 ∨ ∃ x : TotalPath Q, x.2.2.length < N ∧ q = TruncatedPathSemigroup.ofPath x := by
  induction q using Semigroup.ReesQuotient.inductionOn with
  | h s =>
    rw [← TruncatedPathSemigroup.mk_def]
    rcases s.eq_zero_or_ofPath with rfl | ⟨x, rfl⟩
    · exact Or.inl TruncatedPathSemigroup.mk_zero
    · by_cases hx : x.2.2.length < N
      · exact Or.inr ⟨x, hx, (TruncatedPathSemigroup.ofPath_def x).symm⟩
      · exact Or.inl ((TruncatedPathSemigroup.ofPath_def x).symm.trans
          (TruncatedPathSemigroup.ofPath_eq_zero_iff.mpr (Nat.not_lt.mp hx)))

/-- Sharp effective `P_N`-module construction over a characteristic-zero or uncountable field,
realizing `vertexDim k Q V x = truncTargetDim Q N x` at every vertex `x`. -/
theorem exists_effectiveTruncatedModule_eq_truncTargetDim (k : Type w) (Q : Type u) [Field k]
    [Quiver.{v} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] {N : ℕ} (hN : 0 < N)
    (hk : CharZero k ∨ Uncountable k) :
    ∃ (V : Type (max u w)) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
      (_ : Module (pathAlgebra k Q) V) (_ : IsScalarTower k (pathAlgebra k Q) V),
      IsEffectiveTruncatedModule k Q N V ∧ ∀ x : Q, vertexDim k Q V x = truncTargetDim Q N x := by
  classical
  let _ := Fintype.ofFinite Q; let _ := Classical.decEq Q
  let _ (x : Q) := fintypeTruncBasisFiber hN x
  let eTot : Quiver.Total Q ≃ Σ p : Q × Q, (p.1 ⟶ p.2) :=
    ⟨fun t ↦ ⟨(t.1, t.2), t.3⟩, fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Finite (Quiver.Total Q) := Finite.of_equiv _ eTot.symm
  obtain ⟨p, hp⟩ : ∃ p : (Quiver.Total Q × Fin N) → k, MultisetProdInjective p := hk.elim
    (fun _ ↦ exists_multisetProdInjective_of_charZero k _)
    (fun _ ↦ exists_multisetProdInjective_of_uncountable k _)
  let V := (Σ v : Q, TruncBasisFiber Q N v) → k
  let F : TotalPath Q → Module.End k V := fun x ↦ pathEnd hN p x.2.2
  have hcomp : ∀ {a b c : Q} (p₁ : Quiver.Path a b) (q₁ : Quiver.Path c a),
      F ⟨a, b, p₁⟩ * F ⟨c, a, q₁⟩ = F ⟨c, b, q₁.comp p₁⟩ :=
    fun p₁ q₁ ↦ by dsimp [F]; rw [pathEnd_comp]; rfl
  have hzero : ∀ {x y : TotalPath Q}, y.2.1 ≠ x.1 → F x * F y = 0 := fun hne ↦ by
    apply LinearMap.ext; intro v; exact pathEnd_eq_zero_of_coord_eq hN p _ fun c hc ↦
      pathEnd_apply_coord_ne hN p _ v (hc.symm ▸ hne.symm)
  have hone : (∑ q : Q, F ⟨q, q, Quiver.Path.nil⟩) = 1 := by
    simp_rw [F, pathEnd_nil]; apply LinearMap.ext; intro v; ext ⟨c₁, c₂⟩
    change (∑ q : Q, projVertexEnd k Q N q) v ⟨c₁, c₂⟩ = v ⟨c₁, c₂⟩
    simp only [LinearMap.sum_apply, Finset.sum_apply, projVertexEnd, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Finset.sum_eq_single c₁ (fun q _ hq ↦ by simp [Ne.symm hq])
      (fun h ↦ absurd (Finset.mem_univ c₁) h)]; simp
  let algHom : pathAlgebra k Q →ₐ[k] Module.End k V := PathAlgebra.liftAlgHom k F hcomp hzero hone
  let instMod : Module (pathAlgebra k Q) V := Module.compHom V algHom.toRingHom
  have htower : @IsScalarTower k (pathAlgebra k Q) V _ instMod.toSMul _ := by
    let _ := instMod; exact IsScalarTower.mk fun c f v ↦ by
      change (algHom (c • f)) v = c • (algHom f v); rw [map_smul algHom, LinearMap.smul_apply]
  let _ := instMod; let _ := htower
  have hpathAction : ∀ x : TotalPath Q,
      pathActionHom k Q V (PathSemigroup.ofPath x) = pathEnd hN p x.2.2 := fun x ↦ by
    apply LinearMap.ext; intro v; rw [pathActionHom_apply, PathSemigroup.toPathAlgebra_ofPath]
    change algHom (PathAlgebra.ofPath x) v = _; rw [PathAlgebra.liftAlgHom_ofPath]
  have hV_trunc : IsTruncatedPathModule k Q N V := (isTruncatedPathModule_iff_ofPath N V).mpr
    fun x hx ↦ (hpathAction x).trans (pathEnd_eq_zero_of_length_ge hN p x.2.2 hx)
  have hact_ofPath : ∀ x : TotalPath Q,
      truncActionHom k Q N V hV_trunc (TruncatedPathSemigroup.ofPath x) = pathEnd hN p x.2.2 :=
    fun x ↦ by rw [TruncatedPathSemigroup.ofPath_def, truncActionHom_mk, hpathAction]
  have hnonzero : ∀ {x y : Q} (ω : Quiver.Path x y), ω.length < N →
      ∃ fy : TruncBasisFiber Q N y,
        (∀ tk ∈ traceList Q N (truncHatIdx Q N x) ω.toTotalList, tk.2 < N) ∧
        pathEnd hN p ω (Pi.single ⟨x, ⟨truncHatIdx Q N x, truncHatIdx_valid N x⟩⟩ 1) =
          ((traceList Q N (truncHatIdx Q N x) ω.toTotalList).map (extendWeight N p)).prod •
            Pi.single ⟨y, fy⟩ 1 := fun ω hω ↦ pathEnd_ofPath_trace hN p ω.length ω rfl hω
    ⟨truncHatIdx Q N _, truncHatIdx_valid N _⟩
    (fun hx ↦ truncHatIdx_le_sub hN (length_le_lPlus ω) hx)
  have hne_zero_of_path : ∀ {x : TotalPath Q}, x.2.2.length < N →
      truncActionHom k Q N V hV_trunc (TruncatedPathSemigroup.ofPath x) ≠ 0 := by
    intro ⟨a, b, ω⟩ hω h0; obtain ⟨fy, hlt, heq⟩ := hnonzero ω hω; rw [hact_ofPath] at h0
    have hval := congrArg (fun f ↦ (f : Module.End k V)
      (Pi.single ⟨a, ⟨truncHatIdx Q N a, truncHatIdx_valid N a⟩⟩ 1) ⟨b, fy⟩) h0
    rw [heq] at hval; simp only [LinearMap.zero_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one] at hval; exact map_extendWeight_ne_zero N hp hlt hval
  have hinj : Function.Injective (truncActionHom k Q N V hV_trunc) := by
    intro q₁ q₂ hq
    rcases truncatedPathSemigroup_eq_zero_or_ofPath q₁ with rfl | ⟨⟨a₁, b₁, ω₁⟩, h₁, rfl⟩ <;>
      rcases truncatedPathSemigroup_eq_zero_or_ofPath q₂ with rfl | ⟨⟨a₂, b₂, ω₂⟩, h₂, rfl⟩
    · rfl
    · exact absurd (by simpa [truncActionHom_zero] using hq.symm) (hne_zero_of_path h₂)
    · exact absurd (by simpa [truncActionHom_zero] using hq) (hne_zero_of_path h₁)
    · rw [hact_ofPath, hact_ofPath] at hq
      obtain ⟨fy₁, hlt₁, heq₁⟩ := hnonzero ω₁ h₁; obtain ⟨fy₂, hlt₂, heq₂⟩ := hnonzero ω₂ h₂
      let c₁ := ((traceList Q N (truncHatIdx Q N a₁) ω₁.toTotalList).map (extendWeight N p)).prod
      have hc₁ : c₁ ≠ 0 := map_extendWeight_ne_zero N hp hlt₁
      let v₁ : V := Pi.single ⟨a₁, ⟨truncHatIdx Q N a₁, truncHatIdx_valid N a₁⟩⟩ 1
      have ha : a₁ = a₂ := by_contra fun hne ↦ hc₁ (by
        have hz := pathEnd_eq_zero_of_coord_eq hN p ω₂ (v := v₁) fun c hc ↦
          Pi.single_eq_of_ne (fun h ↦ hne (hc.symm.trans (congrArg Sigma.fst h)).symm) 1
        have hv1 : pathEnd hN p ω₁ v₁ ⟨b₁, fy₁⟩ = pathEnd hN p ω₂ v₁ ⟨b₁, fy₁⟩ := by rw [hq]
        dsimp [v₁] at hv1; rw [heq₁, hz] at hv1
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hv1; exact hv1)
      subst ha
      let c₂ :=
        ((traceList Q N (truncHatIdx Q N a₁) ω₂.toTotalList).map (extendWeight N p)).prod
      have heqv : c₁ • (Pi.single ⟨b₁, fy₁⟩ (1 : k) : V) =
          c₂ • (Pi.single ⟨b₂, fy₂⟩ (1 : k) : V) := by rw [← heq₁, ← heq₂, hq]
      have hbfy : (⟨b₁, fy₁⟩ : Σ v : Q, TruncBasisFiber Q N v) = ⟨b₂, fy₂⟩ := by_contra fun hne ↦
        hc₁ (by simpa [Pi.single_eq_of_ne hne] using congrFun heqv ⟨b₁, fy₁⟩)
      have hb : b₁ = b₂ := congrArg Sigma.fst hbfy; subst hb
      obtain rfl : fy₁ = fy₂ := eq_of_heq (Sigma.ext_iff.mp hbfy).2
      have hms := multiset_eq_of_map_extendWeight_prod_eq N hp hlt₁ hlt₂
        (by simpa using congrFun heqv ⟨b₁, fy₁⟩)
      have hlen_eq : ω₁.length = ω₂.length := by
        simpa [Multiset.coe_card, length_traceList, Quiver.Path.length_toTotalList] using
          congrArg Multiset.card hms
      obtain rfl := traceList_inj_of_multiset_eq hN ω₁.length ω₁ ω₂ rfl hlen_eq.symm h₁
        ⟨truncHatIdx Q N a₁, truncHatIdx_valid N a₁⟩
        (fun hx ↦ truncHatIdx_le_sub hN (length_le_lPlus ω₁) hx) hms; rfl
  refine ⟨V, inferInstance, inferInstance, inferInstance, instMod, htower,
    (isEffectiveTruncatedModule_def N V).mpr ⟨hV_trunc, hinj⟩, fun x ↦ ?_⟩
  have hmem_iff : ∀ v : V, v ∈ vertexComponent k V x ↔ ∀ c, c.1 ≠ x → v c = 0 := fun v ↦ by
    rw [mem_vertexComponent_iff_smul_eq_self, PathAlgebra.vertexIdempotent_eq_ofPath]
    have hact_nil : PathAlgebra.ofPath (k := k) ⟨x, x, Quiver.Path.nil⟩ • v =
        projVertexEnd k Q N x v := by
      have h := DFunLike.congr_fun (hpathAction ⟨x, x, Quiver.Path.nil⟩) v
      rwa [pathActionHom_apply, PathSemigroup.toPathAlgebra_ofPath, pathEnd_nil] at h
    rw [hact_nil]; refine ⟨fun hv c hc ↦ ?_, fun hv ↦ ?_⟩
    · have hcv := congrFun hv c; dsimp [projVertexEnd] at hcv; simpa [hc] using hcv.symm
    · ext c; dsimp [projVertexEnd]; split_ifs with hc <;> [rfl; exact (hv c hc).symm]
  let e : (TruncBasisFiber Q N x → k) ≃ₗ[k] vertexComponent k V x :=
    { toFun := fun f ↦ ⟨fun c ↦ if h : c.1 = x then f ⟨c.2.idx, h ▸ c.2.valid⟩ else 0,
        (hmem_iff _).mpr fun c hc ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hc⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun c ↦ by
        change (if h : c.1 = x then (f + g) _ else 0) =
          (if h : c.1 = x then f _ else 0) + (if h : c.1 = x then g _ else 0)
        by_cases h : c.1 = x <;> simp [h])
      map_smul' := fun r f ↦ Subtype.ext (funext fun c ↦ by
        change (if h : c.1 = x then (r • f) _ else 0) = r * (if h : c.1 = x then f _ else 0)
        by_cases h : c.1 = x <;> simp [h])
      invFun := fun v fx ↦ v.1 ⟨x, fx⟩
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun v ↦ Subtype.ext (funext fun ⟨c₁, c₂⟩ ↦ by
        change (if h : c₁ = x then v.1 ⟨x, ⟨c₂.idx, h ▸ c₂.valid⟩⟩ else 0) = v.1 ⟨c₁, c₂⟩
        split_ifs with hc
        · cases hc; rfl
        · exact ((hmem_iff v.1).mp v.2 ⟨c₁, c₂⟩ hc).symm) }
  rw [vertexDim_def, ← e.finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_truncBasisFiber hN x]

/-- Exact minimal effective dimension of `TruncatedPathSemigroup Q N` over a characteristic-zero
or uncountable field `k`. -/
theorem effectiveDim_truncatedPathSemigroup_eq (k : Type w) (Q : Type u) [Field k]
    [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)] [Nonempty Q] {N : ℕ} (hN : 0 < N)
    (hk : CharZero k ∨ Uncountable k) :
    effectiveDim k (TruncatedPathSemigroup Q N) = ((∑ x : Q, truncTargetDim Q N x : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (sum_truncTargetDim_le_effectiveDim k Q hN)
  obtain ⟨V, _, _, _, _, _, heff, hdim⟩ :=
    exists_effectiveTruncatedModule_eq_truncTargetDim k Q hN hk
  have hfin_eq : Module.finrank k V = ∑ x : Q, truncTargetDim Q N x := by
    rw [← sum_vertexDim_eq_finrank (Q := Q) V]; exact Finset.sum_congr rfl fun x _ ↦ hdim x
  have hpos : 0 < Module.finrank k V := by
    rw [hfin_eq]; obtain ⟨x₀⟩ := ‹Nonempty Q›
    exact Nat.lt_of_lt_of_le (one_le_truncTargetDim hN x₀)
      (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (truncTargetDim Q N x)) (Finset.mem_univ x₀))
  simpa [hfin_eq] using effectiveDim_truncatedPathSemigroup_le_of_effectiveModule N V hpos heff

private lemma truncTargetDim_of_card_le {Q : Type u} [Quiver.{v} Q] [Fintype Q] {N : ℕ}
    (hN : Fintype.card Q ≤ N) (x : Q) :
    truncTargetDim Q N x = (if lMinus Q x = ⊤ ∧ lPlus Q x = ⊤ then 1 else 0) * N +
      (if lMinus Q x = ⊤ ∧ lPlus Q x = ⊤ then 0 else if lMinus Q x = ⊤ then (lPlus Q x).toNat + 1
        else if lPlus Q x = ⊤ then (lMinus Q x).toNat + 1 else 1) := by
  by_cases hm : lMinus Q x = ⊤ <;> by_cases hp : lPlus Q x = ⊤
  · simp [hm, hp, truncTargetDim_eq_of_lMinus_top_lPlus_top N hm hp]
  · obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hp
    have hb_lt : b < N := (ENat.natCast_lt_natCast.mp (hb ▸ lPlus_lt_card_of_ne_top hp :
      (b : ℕ∞) < (Fintype.card Q : ℕ∞))).trans_le hN
    simp only [hm, ← hb, ENat.natCast_ne_top, and_false, ↓reduceIte, zero_mul, zero_add,
      ENat.toNat_natCast, truncTargetDim_top_coe N hm hb.symm]; omega
  · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hm
    have ha_lt : a < N := (ENat.natCast_lt_natCast.mp (ha ▸ lMinus_lt_card_of_ne_top hm :
      (a : ℕ∞) < (Fintype.card Q : ℕ∞))).trans_le hN
    simp only [← ha, hp, ENat.natCast_ne_top, false_and, ↓reduceIte, zero_mul, zero_add,
      ENat.toNat_natCast, truncTargetDim_coe_top N ha.symm hp]; omega
  · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hm
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hp
    have hab : a + b < N := (ENat.natCast_lt_natCast.mp (by
      simpa [← ha, ← hb] using lMinus_add_lPlus_lt_card_of_ne_top hm hp)).trans_le hN
    simp only [← ha, ← hb, ENat.natCast_ne_top, and_false, ↓reduceIte, zero_mul, zero_add,
      truncTargetDim_coe_coe N ha.symm hb.symm]; omega

/-- Eventual linearity in `N` of the minimal effective dimension of `TruncatedPathSemigroup Q N`
over a characteristic-zero field `k`. -/
theorem effectiveDim_truncatedPathSemigroup_eventually_linear (k : Type w) (Q : Type u) [Field k]
    [CharZero k] [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Finite (a ⟶ b)] [Nonempty Q] :
    ∃ a b : ℕ, ∀ N : ℕ, Fintype.card Q ≤ N →
      effectiveDim k (TruncatedPathSemigroup Q N) = ((a * N + b : ℕ) : ℕ∞) := by
  classical
  let a : ℕ := ∑ x : Q, if lMinus Q x = ⊤ ∧ lPlus Q x = ⊤ then 1 else 0
  let b : ℕ := ∑ x : Q, if lMinus Q x = ⊤ ∧ lPlus Q x = ⊤ then 0 else if lMinus Q x = ⊤ then
    (lPlus Q x).toNat + 1 else if lPlus Q x = ⊤ then (lMinus Q x).toNat + 1 else 1
  refine ⟨a, b, fun N hN ↦ ?_⟩
  rw [effectiveDim_truncatedPathSemigroup_eq k Q (lt_of_lt_of_le Fintype.card_pos hN)
    (Or.inl inferInstance)]
  congr 1; dsimp only [a, b]
  simp_rw [truncTargetDim_of_card_le hN, Finset.sum_add_distrib, ← Finset.sum_mul]

end EffectiveModule

end Papers.arxiv_1402_4601
