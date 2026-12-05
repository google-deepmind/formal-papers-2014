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

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RepresentationTheory.Quiver.ModuleDecomposition
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Definitions and Module Reductions for Path Semigroups

This module defines the minimal effective dimension `effectiveDim` of a semigroup over a field,
the path semigroup `PathSemigroup Q` of a quiver `Q`, the arrow ideal `arrowIdealSet Q`, the
truncated path semigroup `TruncatedPathSemigroup Q N` (as the Rees quotient `P / J^N` via
`Semigroup.ReesQuotient`), effective modules over the path algebra `TauCeti.pathAlgebra k Q` and
its truncated quotient, and the reductions between injective matrix semigroup homomorphisms and
finite-dimensional effective modules.

## Main declarations

* `Papers.arxiv_1402_4601.effectiveDim`: minimal positive `m : ℕ` (or `⊤`) admitting an
  injective semigroup homomorphism `S →ₙ* Matrix (Fin m) (Fin m) k`.
* `Papers.arxiv_1402_4601.PathSemigroup`: the path semigroup `P(Q)` of a quiver `Q` with zero.
* `Papers.arxiv_1402_4601.arrowIdealSet`, `Papers.arxiv_1402_4601.arrowIdealPowSet`: the
  two-sided arrow ideal `J` and its ideal powers `J^N`.
* `Papers.arxiv_1402_4601.TruncatedPathSemigroup`: the truncated path semigroup `P_N = P / J^N`.
* `Papers.arxiv_1402_4601.IsEffectivePathModule`,
  `Papers.arxiv_1402_4601.IsEffectiveTruncatedModule`: effective `k[Q]`-modules and
  `P_N`-modules.
* `Papers.arxiv_1402_4601.exists_effectivePathModule_of_injective`,
  `Papers.arxiv_1402_4601.exists_effectiveTruncatedModule_of_injective`: reduction from any
  injective semigroup homomorphism into `Matrix (Fin m) (Fin m) k` to an effective module of
  dimension at most `m`.

## Source correspondence

* Section 1, `main.tex` lines 60–103 (`arXiv:1402.4601v1`).
-/

public section

namespace Papers.arxiv_1402_4601

open TauCeti TauCeti.Quiver

universe u v w

/-! ### Minimal effective dimension of a semigroup -/

section EffectiveDim

/-- The minimal effective dimension `eff.dim_k(S)` of a semigroup `S` over a field `k`: the
smallest positive integer `m` (or `⊤` for infinity) for which there exists an injective semigroup
homomorphism `S →ₙ* Matrix (Fin m) (Fin m) k`. -/
noncomputable def effectiveDim (k : Type w) (S : Type u) [Field k] [Semigroup S] : ℕ∞ :=
  ⨅ (m : ℕ) (_ : 0 < m ∧ ∃ f : S →ₙ* Matrix (Fin m) (Fin m) k, Function.Injective f),
    (m : ℕ∞)

lemma effectiveDim_def (k : Type w) (S : Type u) [Field k] [Semigroup S] :
    effectiveDim k S =
      ⨅ (m : ℕ) (_ : 0 < m ∧ ∃ f : S →ₙ* Matrix (Fin m) (Fin m) k, Function.Injective f),
        (m : ℕ∞) := by
  rfl

/-- An injective semigroup homomorphism `S →ₙ* Matrix (Fin m) (Fin m) k` with `0 < m` witnesses
`effectiveDim k S ≤ m`. -/
theorem effectiveDim_le_of_injective {k : Type w} {S : Type u} [Field k] [Semigroup S]
    {m : ℕ} (hm : 0 < m) (f : S →ₙ* Matrix (Fin m) (Fin m) k) (hf : Function.Injective f) :
    effectiveDim k S ≤ m := by
  rw [effectiveDim_def]
  exact iInf_le_of_le m (iInf_le _ ⟨hm, f, hf⟩)

/-- A universal lower bound on `effectiveDim k S` from any injective representation. -/
theorem le_effectiveDim {k : Type w} {S : Type u} [Field k] [Semigroup S] {a : ℕ∞}
    (h : ∀ m : ℕ, 0 < m → ∀ f : S →ₙ* Matrix (Fin m) (Fin m) k,
      Function.Injective f → a ≤ m) :
    a ≤ effectiveDim k S := by
  rw [effectiveDim_def]
  exact le_iInf fun m ↦ le_iInf fun ⟨hm, f, hf⟩ ↦ h m hm f hf

/-- Extracting a minimal-dimension injective matrix representation when `effectiveDim k S` is
bounded above by a natural number. -/
theorem exists_injective_of_effectiveDim_le {k : Type w} {S : Type u} [Field k] [Semigroup S]
    {m : ℕ} (h : effectiveDim k S ≤ m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ m ∧ (n : ℕ∞) = effectiveDim k S ∧
      ∃ f : S →ₙ* Matrix (Fin n) (Fin n) k, Function.Injective f := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ f : S →ₙ* Matrix (Fin n) (Fin n) k, Function.Injective f := by
    by_contra hnone
    have htop : effectiveDim k S = ⊤ := by
      rw [effectiveDim_def]
      refine top_unique (le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
      exact (hnone ⟨n, hn⟩).elim
    rw [htop] at h
    exact absurd h (not_le_of_gt (WithTop.coe_lt_top m))
  let n := Nat.find hex
  have hn : 0 < n ∧ ∃ f : S →ₙ* Matrix (Fin n) (Fin n) k, Function.Injective f :=
    Nat.find_spec hex
  have heff : effectiveDim k S = n := by
    refine le_antisymm (effectiveDim_le_of_injective hn.1 hn.2.choose hn.2.choose_spec) ?_
    refine le_effectiveDim fun k' hk' f hf ↦ ?_
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨hk', f, hf⟩)
  have hnm : n ≤ m := Nat.cast_le.mp (heff ▸ h)
  exact ⟨n, hn.1, hnm, heff.symm, hn.2⟩

/-- Effective dimension is invariant under semigroup isomorphism. -/
theorem effectiveDim_congr {k : Type w} {S₁ : Type u} {S₂ : Type v} [Field k]
    [Semigroup S₁] [Semigroup S₂] (e : S₁ ≃* S₂) :
    effectiveDim k S₁ = effectiveDim k S₂ := by
  refine le_antisymm (le_effectiveDim fun m hm f hf ↦ ?_) (le_effectiveDim fun m hm f hf ↦ ?_)
  · exact effectiveDim_le_of_injective hm (f.comp e.toMulHom) (hf.comp e.injective)
  · exact effectiveDim_le_of_injective hm (f.comp e.symm.toMulHom) (hf.comp e.symm.injective)

/-- Effective dimension is non-increasing along a ring homomorphism of fields. -/
theorem effectiveDim_le_of_ringHom_injective {k₁ k₂ S : Type*} [Field k₁] [Field k₂]
    [Semigroup S] (φ : k₁ →+* k₂) :
    effectiveDim k₂ S ≤ effectiveDim k₁ S := by
  refine le_effectiveDim fun m hm f hf ↦ ?_
  let g : S →ₙ* Matrix (Fin m) (Fin m) k₂ := φ.mapMatrix.toMonoidHom.toMulHom.comp f
  refine effectiveDim_le_of_injective hm g ?_
  intro a b hab
  apply hf
  ext i j
  exact φ.injective (congrArg (fun M : Matrix (Fin m) (Fin m) k₂ ↦ M i j) hab)

end EffectiveDim

/-! ### The path semigroup of a quiver -/

/-- The path semigroup `P(Q)` of a quiver `Q`: all oriented paths (including trivial paths `ε_x`)
together with a formal zero path `0` (for non-composable concatenation). Concatenation follows
the later-factor-first order `TauCeti.Quiver.TotalPath.mul?`. -/
@[ext]
structure PathSemigroup (Q : Type u) [Quiver.{v} Q] : Type max u v where
  /-- Underlying `Option (TotalPath Q)` (`none` represents the zero element `z`). -/
  toOption : Option (TauCeti.Quiver.TotalPath Q)

namespace PathSemigroup

variable {Q : Type u} [Quiver.{v} Q]

/-- The zero element `z` of the path semigroup. -/
def zeroPath : PathSemigroup Q := ⟨none⟩

/-- Embedding a nonzero indexed path `p` into the path semigroup. -/
def ofPath (p : TauCeti.Quiver.TotalPath Q) : PathSemigroup Q := ⟨some p⟩

/-- The trivial path `ε_x` at vertex `x`. -/
def eps (x : Q) : PathSemigroup Q := ⟨some ⟨x, x, Quiver.Path.nil⟩⟩

/-- Viewing a single arrow `a : x ⟶ y` as a length-1 element of the path semigroup. -/
def ofArrow {x y : Q} (a : x ⟶ y) : PathSemigroup Q := ⟨some ⟨x, y, a.toPath⟩⟩

/-- The zero instance on `PathSemigroup Q` given by `zeroPath`. -/
instance : Zero (PathSemigroup Q) where
  zero := zeroPath

/-- The default inhabited element of `PathSemigroup Q` is `0`. -/
instance : Inhabited (PathSemigroup Q) where
  default := 0

/-- Semigroup multiplication on `PathSemigroup Q` via composable path concatenation. -/
noncomputable instance : Mul (PathSemigroup Q) where
  mul a b := match a.toOption, b.toOption with
    | none, _ => 0
    | _, none => 0
    | some x, some y => ⟨x.mul? y⟩

lemma zero_def : (0 : PathSemigroup Q) = ⟨none⟩ := by rfl
lemma ofPath_def (p : TauCeti.Quiver.TotalPath Q) : ofPath p = ⟨some p⟩ := by rfl
lemma eps_def (x : Q) : (eps x : PathSemigroup Q) = ⟨some ⟨x, x, Quiver.Path.nil⟩⟩ := by rfl
lemma ofArrow_def {x y : Q} (a : x ⟶ y) :
    (ofArrow a : PathSemigroup Q) = ⟨some ⟨x, y, a.toPath⟩⟩ := by rfl

@[simp]
lemma toOption_zero : (0 : PathSemigroup Q).toOption = none := by rw [zero_def]

@[simp]
lemma toOption_ofPath (p : TauCeti.Quiver.TotalPath Q) :
    (ofPath p).toOption = some p := by rw [ofPath_def]

@[simp]
lemma ofPath_ne_zero (p : TauCeti.Quiver.TotalPath Q) : ofPath p ≠ 0 := by
  intro h
  have := congrArg PathSemigroup.toOption h
  simp at this

@[simp]
lemma eps_ne_zero (x : Q) : (eps x : PathSemigroup Q) ≠ 0 := by
  rw [eps_def]
  exact ofPath_ne_zero ⟨x, x, Quiver.Path.nil⟩

@[simp]
lemma ofArrow_ne_zero {x y : Q} (a : x ⟶ y) : (ofArrow a : PathSemigroup Q) ≠ 0 := by
  rw [ofArrow_def]
  exact ofPath_ne_zero ⟨x, y, a.toPath⟩

@[simp]
lemma ofPath_inj {p q : TauCeti.Quiver.TotalPath Q} : ofPath p = ofPath q ↔ p = q := by
  refine ⟨fun h ↦ Option.some.inj ?_, fun h ↦ h ▸ rfl⟩
  simpa using congrArg PathSemigroup.toOption h

@[simp]
lemma eps_inj {x y : Q} : (eps x : PathSemigroup Q) = eps y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : (⟨x, x, Quiver.Path.nil⟩ : TauCeti.Quiver.TotalPath Q) =
      ⟨y, y, Quiver.Path.nil⟩ := by
    apply Option.some.inj
    have hopt := congrArg PathSemigroup.toOption h
    rw [eps_def, eps_def] at hopt
    exact hopt
  exact congrArg Sigma.fst h1

lemma eps_eq_ofPath (x : Q) : (eps x : PathSemigroup Q) = ofPath ⟨x, x, Quiver.Path.nil⟩ := by
  rw [eps_def, ofPath_def]

lemma ofArrow_eq_ofPath {x y : Q} (a : x ⟶ y) :
    (ofArrow a : PathSemigroup Q) = ofPath ⟨x, y, a.toPath⟩ := by
  rw [ofArrow_def, ofPath_def]

lemma eq_zero_or_ofPath (s : PathSemigroup Q) : s = 0 ∨ ∃ p, s = ofPath p := by
  rcases s with ⟨_ | p⟩
  · exact Or.inl (by rw [zero_def])
  · exact Or.inr ⟨p, by rw [ofPath_def]⟩

private lemma mul_def_opt (a b : PathSemigroup Q) :
    (a * b).toOption = a.toOption.bind fun x ↦ b.toOption.bind fun y ↦ x.mul? y := by
  change (Mul.mul a b).toOption = _
  dsimp [Mul.mul]
  rcases a with ⟨_ | x⟩
  · rfl
  · rcases b with ⟨_ | y⟩
    · simp [zero_def]
    · simp

/-- Semigroup-with-zero instance on `PathSemigroup Q`. -/
noncomputable instance : SemigroupWithZero (PathSemigroup Q) where
  zero_mul a := by
    ext
    simp [mul_def_opt]
  mul_zero a := by
    ext
    rcases a with ⟨_ | x⟩ <;> simp [mul_def_opt]
  mul_assoc a b c := by
    ext
    rcases a with ⟨_ | x⟩
    · simp [mul_def_opt]
    · rcases b with ⟨_ | y⟩
      · simp [mul_def_opt]
      · rcases c with ⟨_ | z⟩
        · simp [mul_def_opt]
        · simp only [mul_def_opt, Option.bind_some]
          rw [TotalPath.mul?_assoc x y z]

@[simp]
lemma ofPath_mul_ofPath (x y : TauCeti.Quiver.TotalPath Q) :
    (ofPath x * ofPath y : PathSemigroup Q) = (x.mul? y).elim 0 ofPath := by
  ext
  cases h : x.mul? y <;> simp [mul_def_opt, h]

/-- Multiplication of two composable paths in `PathSemigroup Q`. -/
lemma ofPath_mul_ofPath_of_comp {a b c : Q} (p : Quiver.Path a b) (q : Quiver.Path c a) :
    (ofPath ⟨a, b, p⟩ * ofPath ⟨c, a, q⟩ : PathSemigroup Q) = ofPath ⟨c, b, q.comp p⟩ := by
  simp

/-- Multiplication of two non-composable paths in `PathSemigroup Q` evaluates to `0`. -/
lemma ofPath_mul_ofPath_of_not_comp {x y : TauCeti.Quiver.TotalPath Q} (h : y.2.1 ≠ x.1) :
    (ofPath x * ofPath y : PathSemigroup Q) = 0 := by
  simp [TotalPath.mul?_eq_none h]

@[simp]
lemma eps_mul_ofPath {a b : Q} (p : Quiver.Path a b) :
    (eps b * ofPath ⟨a, b, p⟩ : PathSemigroup Q) = ofPath ⟨a, b, p⟩ := by
  simp [eps_eq_ofPath]

@[simp]
lemma ofPath_mul_eps {a b : Q} (p : Quiver.Path a b) :
    (ofPath ⟨a, b, p⟩ * eps a : PathSemigroup Q) = ofPath ⟨a, b, p⟩ := by
  simp [eps_eq_ofPath]

@[simp]
lemma eps_mul_eps_self (x : Q) : (eps x * eps x : PathSemigroup Q) = eps x := by
  simp [eps_eq_ofPath]

@[simp]
lemma eps_mul_eps_of_ne {x y : Q} (h : x ≠ y) : (eps x * eps y : PathSemigroup Q) = 0 := by
  rw [eps_eq_ofPath, eps_eq_ofPath]
  exact ofPath_mul_ofPath_of_not_comp (x := ⟨x, x, Quiver.Path.nil⟩)
    (y := ⟨y, y, Quiver.Path.nil⟩) h.symm

/-- For a finite acyclic quiver `Q`, `PathSemigroup Q` is finite. -/
lemma finite_totalPath_of_finite [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hacyc : Quiver.IsAcyclic Q) : Finite (PathSemigroup Q) := by
  have : Finite (TotalPath Q) := TauCeti.finite_paths_of_isAcyclic hacyc
  exact Finite.of_injective PathSemigroup.toOption fun a b h ↦ PathSemigroup.ext h

/-- Canonical `z`-reduced semigroup homomorphism from `PathSemigroup Q` into the path algebra
`TauCeti.pathAlgebra k Q`. -/
noncomputable def toPathAlgebra (k : Type w) [Semiring k] :
    PathSemigroup Q →ₙ* pathAlgebra k Q where
  toFun s := s.toOption.elim 0 PathAlgebra.ofPath
  map_mul' a b := by
    rcases a.eq_zero_or_ofPath with rfl | ⟨x, rfl⟩
    · simp
    · rcases b.eq_zero_or_ofPath with rfl | ⟨y, rfl⟩
      · simp
      · rw [ofPath_mul_ofPath]
        cases h : x.mul? y with
        | none =>
          have hne : y.2.1 ≠ x.1 := TotalPath.mul?_eq_none_iff.mp h
          simp [PathAlgebra.ofPath_mul_ofPath_of_not_composable hne]
        | some z =>
          simp [PathAlgebra.ofPath_mul_ofPath, h]

@[simp]
lemma toPathAlgebra_zero (k : Type w) [Semiring k] :
    (toPathAlgebra k (0 : PathSemigroup Q) : pathAlgebra k Q) = 0 := by
  change (0 : PathSemigroup Q).toOption.elim 0 PathAlgebra.ofPath = 0
  simp

@[simp]
lemma toPathAlgebra_ofPath (k : Type w) [Semiring k] (x : TotalPath Q) :
    (toPathAlgebra k (ofPath x : PathSemigroup Q) : pathAlgebra k Q) = PathAlgebra.ofPath x := by
  change (ofPath x).toOption.elim 0 PathAlgebra.ofPath = PathAlgebra.ofPath x
  simp

@[simp]
lemma toPathAlgebra_eps (k : Type w) [Semiring k] (v : Q) :
    (toPathAlgebra k (eps v : PathSemigroup Q) : pathAlgebra k Q) =
      PathAlgebra.vertexIdempotent k v := by
  simp [eps_eq_ofPath, PathAlgebra.vertexIdempotent_eq_ofPath]

end PathSemigroup

/-! ### Arrow ideal and truncated path semigroup `P_N = P / J^N` -/

section TruncatedPathSemigroup

variable (Q : Type u) [Quiver.{v} Q]

/-- The two-sided arrow ideal `J ⊂ P(Q)` generated by the arrows (together with `0`). -/
def arrowIdealSet : Set (PathSemigroup Q) :=
  {s | s = 0 ∨ ∃ x, s = PathSemigroup.ofPath x ∧ 1 ≤ x.2.2.length}

/-- The `N`-th power ideal set `J^N = {0} ∪ {p ∈ P^* | N ≤ length p}`. -/
def arrowIdealPowSet (N : ℕ) : Set (PathSemigroup Q) :=
  {s | s = 0 ∨ ∃ x, s = PathSemigroup.ofPath x ∧ N ≤ x.2.2.length}

lemma mem_arrowIdealSet_iff {s : PathSemigroup Q} :
    s ∈ arrowIdealSet Q ↔ s = 0 ∨ ∃ x, s = PathSemigroup.ofPath x ∧ 1 ≤ x.2.2.length := by
  rfl

lemma mem_arrowIdealPowSet_iff {N : ℕ} {s : PathSemigroup Q} :
    s ∈ arrowIdealPowSet Q N ↔ s = 0 ∨ ∃ x, s = PathSemigroup.ofPath x ∧ N ≤ x.2.2.length := by
  rfl

@[simp]
lemma zero_mem_arrowIdealSet : (0 : PathSemigroup Q) ∈ arrowIdealSet Q := by
  rw [mem_arrowIdealSet_iff]
  exact Or.inl rfl

@[simp]
lemma ofPath_mem_arrowIdealSet_iff (x : TotalPath Q) :
    PathSemigroup.ofPath x ∈ arrowIdealSet Q ↔ 1 ≤ x.2.2.length := by
  rw [mem_arrowIdealSet_iff]
  simp

@[simp]
lemma zero_mem_arrowIdealPowSet (N : ℕ) : (0 : PathSemigroup Q) ∈ arrowIdealPowSet Q N := by
  rw [mem_arrowIdealPowSet_iff]
  exact Or.inl rfl

@[simp]
lemma ofPath_mem_arrowIdealPowSet_iff (N : ℕ) (x : TotalPath Q) :
    PathSemigroup.ofPath x ∈ arrowIdealPowSet Q N ↔ N ≤ x.2.2.length := by
  rw [mem_arrowIdealPowSet_iff]
  simp

/-- The first arrow-ideal power `arrowIdealPowSet Q 1` equals `arrowIdealSet Q`. -/
lemma arrowIdealPowSet_one : arrowIdealPowSet Q 1 = arrowIdealSet Q := by
  ext s
  rw [mem_arrowIdealPowSet_iff, mem_arrowIdealSet_iff]

/-- Every power `arrowIdealPowSet Q N` is a two-sided semigroup ideal of `PathSemigroup Q`. -/
theorem isTwoSidedIdeal_arrowIdealPowSet (N : ℕ) :
    Semigroup.IsTwoSidedIdeal (arrowIdealPowSet Q N) := by
  classical
  refine ⟨fun s a ha ↦ ?_, fun a s ha ↦ ?_⟩
  · rw [mem_arrowIdealPowSet_iff] at ha ⊢
    rcases s.eq_zero_or_ofPath with rfl | ⟨y, rfl⟩
    · simp
    · rcases ha with rfl | ⟨x, rfl, hx⟩
      · simp
      · cases h : y.mul? x with
        | none => simp [PathSemigroup.ofPath_mul_ofPath, h]
        | some z =>
          right
          refine ⟨z, by simp [PathSemigroup.ofPath_mul_ofPath, h], ?_⟩
          rw [TotalPath.length_eq_add_of_mul?_eq_some h]
          omega
  · rw [mem_arrowIdealPowSet_iff] at ha ⊢
    rcases s.eq_zero_or_ofPath with rfl | ⟨y, rfl⟩
    · simp
    · rcases ha with rfl | ⟨x, rfl, hx⟩
      · simp
      · cases h : x.mul? y with
        | none => simp [PathSemigroup.ofPath_mul_ofPath, h]
        | some z =>
          right
          refine ⟨z, by simp [PathSemigroup.ofPath_mul_ofPath, h], ?_⟩
          rw [TotalPath.length_eq_add_of_mul?_eq_some h]
          omega

/-- The arrow ideal `arrowIdealSet Q` is a two-sided semigroup ideal of `PathSemigroup Q`. -/
theorem isTwoSidedIdeal_arrowIdealSet : Semigroup.IsTwoSidedIdeal (arrowIdealSet Q) := by
  rw [← arrowIdealPowSet_one]
  exact isTwoSidedIdeal_arrowIdealPowSet Q 1

/-- For `N : ℕ+`, `arrowIdealPowSet Q N` coincides with the `N`-fold multiplicative set power
`Semigroup.setMulPow (arrowIdealSet Q) N`. -/
theorem arrowIdealPowSet_eq_setMulPow (N : ℕ+) :
    arrowIdealPowSet Q (N : ℕ) = Semigroup.setMulPow (arrowIdealSet Q) N := by
  classical
  induction N using PNat.recOn with
  | one =>
    rw [PNat.one_coe, Semigroup.setMulPow_one, arrowIdealPowSet_one]
  | succ k ih =>
    ext s
    rw [Semigroup.mem_setMulPow_succ_iff, ← ih, PNat.add_coe, PNat.one_coe]
    constructor
    · intro hs
      rw [mem_arrowIdealPowSet_iff] at hs
      rcases hs with rfl | ⟨⟨a, b, p⟩, rfl, hlen⟩
      · exact ⟨0, zero_mem_arrowIdealPowSet Q k, 0, zero_mem_arrowIdealSet Q, zero_mul 0⟩
      · obtain ⟨c, e, p', hp', hlenp'⟩ := p.length_ne_zero_iff_eq_comp.1 (by dsimp at hlen; omega)
        refine ⟨PathSemigroup.ofPath ⟨c, b, p'⟩, ?_, PathSemigroup.ofArrow e, ?_, ?_⟩
        · rw [ofPath_mem_arrowIdealPowSet_iff]; dsimp at hlen ⊢; omega
        · rw [PathSemigroup.ofArrow_eq_ofPath, ofPath_mem_arrowIdealSet_iff]; simp
        · rw [PathSemigroup.ofArrow_eq_ofPath, PathSemigroup.ofPath_mul_ofPath_of_comp, ← hp']
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases u.eq_zero_or_ofPath with rfl | ⟨x, rfl⟩
      · simp
      · rcases v.eq_zero_or_ofPath with rfl | ⟨y, rfl⟩
        · simp
        · rw [ofPath_mem_arrowIdealPowSet_iff] at hu
          rw [ofPath_mem_arrowIdealSet_iff] at hv
          cases h : x.mul? y with
          | none =>
            rw [PathSemigroup.ofPath_mul_ofPath, h, Option.elim_none]
            exact zero_mem_arrowIdealPowSet Q (k + 1)
          | some z =>
            rw [PathSemigroup.ofPath_mul_ofPath, h, Option.elim_some,
              ofPath_mem_arrowIdealPowSet_iff, TotalPath.length_eq_add_of_mul?_eq_some h]
            omega

/-- The truncated path semigroup `P_N = P / J^N` realized as the Rees quotient of
`PathSemigroup Q` by `arrowIdealPowSet Q N`. -/
abbrev TruncatedPathSemigroup (Q : Type u) [Quiver.{v} Q] (N : ℕ) : Type max u v :=
  Semigroup.ReesQuotient (isTwoSidedIdeal_arrowIdealPowSet Q N)

namespace TruncatedPathSemigroup

variable {Q} {N : ℕ}

/-- The canonical quotient homomorphism `P(Q) →ₙ* P_N`. -/
noncomputable def mk : PathSemigroup Q →ₙ* TruncatedPathSemigroup Q N :=
  Semigroup.reesMk (isTwoSidedIdeal_arrowIdealPowSet Q N)

/-- The zero element of `P_N`. -/
noncomputable def zeroPath : TruncatedPathSemigroup Q N :=
  Semigroup.reesZero (isTwoSidedIdeal_arrowIdealPowSet Q N) ⟨0, zero_mem_arrowIdealPowSet Q N⟩

/-- The zero instance on `TruncatedPathSemigroup Q N` given by `zeroPath`. -/
noncomputable instance : Zero (TruncatedPathSemigroup Q N) where
  zero := zeroPath

lemma zero_def : (0 : TruncatedPathSemigroup Q N) = Semigroup.reesZero
    (isTwoSidedIdeal_arrowIdealPowSet Q N) ⟨0, zero_mem_arrowIdealPowSet Q N⟩ := by
  rfl

lemma mk_def : (mk : PathSemigroup Q →ₙ* TruncatedPathSemigroup Q N) =
    Semigroup.reesMk (isTwoSidedIdeal_arrowIdealPowSet Q N) := by
  rfl

@[simp]
lemma zero_mul (q : TruncatedPathSemigroup Q N) : (0 : TruncatedPathSemigroup Q N) * q = 0 := by
  rw [zero_def]
  exact Semigroup.reesZero_mul _ q

@[simp]
lemma mul_zero (q : TruncatedPathSemigroup Q N) : q * (0 : TruncatedPathSemigroup Q N) = 0 := by
  rw [zero_def]
  exact Semigroup.mul_reesZero _ q

@[simp]
lemma mk_zero : mk (0 : PathSemigroup Q) = (0 : TruncatedPathSemigroup Q N) := by
  rw [mk_def, zero_def]
  exact Semigroup.reesMk_eq_reesZero_of_mem _ (zero_mem_arrowIdealPowSet Q N)

@[simp]
lemma mk_eq_zero_iff {s : PathSemigroup Q} :
    mk s = (0 : TruncatedPathSemigroup Q N) ↔ s ∈ arrowIdealPowSet Q N := by
  rw [mk_def, zero_def]
  exact Semigroup.reesMk_eq_reesZero_iff _

/-- Embedding a path into `P_N` (mapped to `0` when `N ≤ length`). -/
noncomputable def ofPath (x : TotalPath Q) : TruncatedPathSemigroup Q N :=
  mk (PathSemigroup.ofPath x)

/-- Trivial path `ε_v` in `P_N`. -/
noncomputable def eps (v : Q) : TruncatedPathSemigroup Q N := mk (PathSemigroup.eps v)

lemma ofPath_def (x : TotalPath Q) :
    (ofPath x : TruncatedPathSemigroup Q N) = mk (PathSemigroup.ofPath x) := by
  rfl

lemma eps_def (v : Q) :
    (eps v : TruncatedPathSemigroup Q N) = mk (PathSemigroup.eps v) := by
  rfl

lemma eps_eq_ofPath (v : Q) :
    (eps v : TruncatedPathSemigroup Q N) = ofPath ⟨v, v, Quiver.Path.nil⟩ := by
  rw [eps_def, ofPath_def, PathSemigroup.eps_eq_ofPath]

@[simp]
lemma ofPath_eq_zero_iff {x : TotalPath Q} :
    (ofPath x : TruncatedPathSemigroup Q N) = 0 ↔ N ≤ x.2.2.length := by
  rw [ofPath, mk_eq_zero_iff, ofPath_mem_arrowIdealPowSet_iff]

lemma ofPath_ne_zero_iff {x : TotalPath Q} :
    (ofPath x : TruncatedPathSemigroup Q N) ≠ 0 ↔ x.2.2.length < N := by
  simp [not_le]

@[simp]
lemma ofPath_inj_of_lt {x y : TotalPath Q} (hx : x.2.2.length < N) :
    (ofPath x : TruncatedPathSemigroup Q N) = ofPath y ↔ x = y := by
  have hx' : PathSemigroup.ofPath x ∉ arrowIdealPowSet Q N := by
    simp [not_le, hx]
  rw [ofPath, ofPath, mk_def, Semigroup.reesMk_eq_iff_of_notMem hx', PathSemigroup.ofPath_inj]

@[simp]
lemma eps_ne_zero [NeZero N] (v : Q) : (eps v : TruncatedPathSemigroup Q N) ≠ 0 := by
  rw [eps, PathSemigroup.eps_eq_ofPath]
  change (ofPath ⟨v, v, Quiver.Path.nil⟩ : TruncatedPathSemigroup Q N) ≠ 0
  rw [ofPath_ne_zero_iff]
  exact NeZero.pos N

private noncomputable def shortPathMap (N : ℕ) (s : PathSemigroup Q) : Option (ShortPath Q N) :=
  match s.toOption with
  | none => none
  | some x => by
    classical
    exact if h : x.2.2.length < N then some ⟨x, h⟩ else none

private lemma shortPathMap_zero (N : ℕ) : shortPathMap N (0 : PathSemigroup Q) = none := by
  simp [shortPathMap]

private lemma shortPathMap_ofPath (N : ℕ) (x : TotalPath Q) :
    shortPathMap N (PathSemigroup.ofPath x) =
      by classical exact if h : x.2.2.length < N then some ⟨x, h⟩ else none := by
  simp [shortPathMap]

private lemma shortPathMap_eq_none_of_mem {N : ℕ} {s : PathSemigroup Q}
    (hs : s ∈ arrowIdealPowSet Q N) : shortPathMap N s = none := by
  rw [mem_arrowIdealPowSet_iff] at hs
  rcases hs with rfl | ⟨x, rfl, hx⟩
  · exact shortPathMap_zero N
  · classical
    rw [shortPathMap_ofPath]
    simp [Nat.not_lt.mpr hx]

/-- Bijection between `P_N` and `Option (TauCeti.ShortPath Q N)` (paths of length `< N` plus
zero). -/
noncomputable def equivOptionShortPath :
    TruncatedPathSemigroup Q N ≃ Option (TauCeti.ShortPath Q N) where
  toFun q := Con.liftOn q (shortPathMap N) fun s t hst ↦ by
    rcases Semigroup.reesCon_iff.mp hst with rfl | ⟨hs, ht⟩
    · rfl
    · rw [shortPathMap_eq_none_of_mem hs, shortPathMap_eq_none_of_mem ht]
  invFun o := o.elim 0 fun x ↦ ofPath x.1
  left_inv q := by
    induction q using Semigroup.ReesQuotient.inductionOn with
    | h s =>
      change (Con.liftOn (mk s) (shortPathMap N) _).elim 0 (fun x ↦ ofPath x.1) = mk s
      have hlift : Con.liftOn (Semigroup.reesMk (isTwoSidedIdeal_arrowIdealPowSet Q N) s)
          (shortPathMap N) (fun _ _ hst ↦ by
            rcases Semigroup.reesCon_iff.mp hst with rfl | ⟨hs, ht⟩
            · rfl
            · rw [shortPathMap_eq_none_of_mem hs, shortPathMap_eq_none_of_mem ht]) =
          shortPathMap N s := rfl
      rw [← mk_def] at hlift
      rw [hlift]
      rcases s.eq_zero_or_ofPath with rfl | ⟨x, rfl⟩
      · rw [shortPathMap_zero, Option.elim_none, mk_zero]
      · classical
        rw [shortPathMap_ofPath]
        by_cases h : x.2.2.length < N
        · simp [h, ofPath]
        · have hx : N ≤ x.2.2.length := Nat.not_lt.mp h
          simp only [h, ↓reduceDIte, Option.elim_none]
          exact (mk_eq_zero_iff.mpr ((ofPath_mem_arrowIdealPowSet_iff Q N x).mpr hx)).symm
  right_inv o := by
    rcases o with _ | ⟨x, hx⟩
    · change Con.liftOn (0 : TruncatedPathSemigroup Q N) (shortPathMap N) _ = none
      rw [← mk_zero, mk_def]
      exact shortPathMap_zero N
    · change Con.liftOn (ofPath x) (shortPathMap N) _ = some ⟨x, hx⟩
      rw [ofPath, mk_def]
      change shortPathMap N (PathSemigroup.ofPath x) = some ⟨x, hx⟩
      classical
      rw [shortPathMap_ofPath]
      simp [hx]

/-- For a finite quiver `Q`, `TruncatedPathSemigroup Q N` is finite. -/
instance instFinite [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] :
    Finite (TruncatedPathSemigroup Q N) :=
  Finite.of_equiv (Option (TauCeti.ShortPath Q N)) equivOptionShortPath.symm

end TruncatedPathSemigroup

end TruncatedPathSemigroup

/-! ### Effective modules and matrix-to-module reductions -/

section ModuleReduction

/-- Action of `PathSemigroup Q` on a `TauCeti.pathAlgebra k Q`-module `V` as endomorphisms. -/
noncomputable def pathActionHom (k : Type w) (Q : Type u) (V : Type*) [Field k] [Quiver.{v} Q]
    [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] :
    PathSemigroup Q →ₙ* Module.End k V :=
  (Algebra.lsmul k k V : pathAlgebra k Q →ₐ[k] Module.End k V).toMulHom.comp
    (PathSemigroup.toPathAlgebra k)

@[simp]
lemma pathActionHom_apply {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (s : PathSemigroup Q) (v : V) :
    pathActionHom k Q V s v = PathSemigroup.toPathAlgebra k s • v := by
  rfl

/-- A `TauCeti.pathAlgebra k Q`-module `V` is effective if distinct elements of `PathSemigroup Q`
induce distinct `k`-linear endomorphisms on `V`. -/
def IsEffectivePathModule (k : Type w) (Q : Type u) (V : Type*) [Field k] [Quiver.{v} Q]
    [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] : Prop :=
  Function.Injective (pathActionHom k Q V)

lemma isEffectivePathModule_def {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] :
    IsEffectivePathModule k Q V ↔ Function.Injective (pathActionHom k Q V) := by
  rfl

/-- Vertex dimension `D_x = dim_k (e_x V)` of a `k[Q]`-module `V`. -/
noncomputable def vertexDim (k : Type w) (Q : Type u) (V : Type*) [Field k] [Quiver.{v} Q]
    [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (x : Q) : ℕ :=
  Module.finrank k (vertexComponent k V x)

lemma vertexDim_def {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (x : Q) :
    vertexDim k Q V x = Module.finrank k (vertexComponent k V x) := by
  rfl

/-- Sum of vertex dimensions `D_x` equals `Module.finrank k V`. -/
lemma sum_vertexDim_eq_finrank {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Fintype Q]
    (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] [Module.Finite k V] :
    ∑ x : Q, vertexDim k Q V x = Module.finrank k V := by
  simp_rw [vertexDim_def]
  exact (finrank_eq_sum_finrank_vertexComponent k V).symm

/-- A `k[Q]`-module `V` is a `P_N`-module iff `J^N` (`arrowIdeal k Q ^ N`) annihilates `V`. -/
def IsTruncatedPathModule (k : Type w) (Q : Type u) (N : ℕ) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module (pathAlgebra k Q) V] :
    Prop :=
  ∀ f ∈ arrowIdeal k Q ^ N, ∀ v : V, f • v = 0

lemma isTruncatedPathModule_def {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (N : ℕ) (V : Type*) [AddCommGroup V] [Module (pathAlgebra k Q) V] :
    IsTruncatedPathModule k Q N V ↔ ∀ f ∈ arrowIdeal k Q ^ N, ∀ v : V, f • v = 0 := by
  rfl

/-- Characterization of `IsTruncatedPathModule` by vanishing of `pathActionHom` on all paths of
length at least `N`. -/
lemma isTruncatedPathModule_iff_ofPath {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q]
    [Finite Q] (N : ℕ) (V : Type*) [AddCommGroup V] [Module k V]
    [Module (pathAlgebra k Q) V] [IsScalarTower k (pathAlgebra k Q) V] :
    IsTruncatedPathModule k Q N V ↔
      ∀ x : TotalPath Q, N ≤ x.2.2.length →
        pathActionHom k Q V (PathSemigroup.ofPath x) = 0 := by
  rw [isTruncatedPathModule_def]
  constructor
  · intro h x hx
    ext v
    exact h (PathAlgebra.ofPath x) (ofPath_mem_arrowIdeal_pow_iff.mpr hx) v
  · intro h f hf v
    rw [mem_arrowIdeal_pow, pathSpan_eq_span_image_basis] at hf
    induction hf using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => simp [add_smul, ha, hb]
    | smul c a _ ha =>
      rw [Algebra.smul_def, mul_smul, ha, smul_zero]
    | mem u hu =>
      rcases hu with ⟨x, hx, rfl⟩
      rw [coe_pathAlgebraBasis]
      exact DFunLike.congr_fun (h x hx) v

/-- Action of `TruncatedPathSemigroup Q N` on a `P_N`-module `V`. -/
noncomputable def truncActionHom (k : Type w) (Q : Type u) (N : ℕ) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (hV : IsTruncatedPathModule k Q N V) :
    TruncatedPathSemigroup Q N →ₙ* Module.End k V :=
  Semigroup.reesLift (isTwoSidedIdeal_arrowIdealPowSet Q N) (pathActionHom k Q V) fun x hx y hy ↦ by
    have hz : ∀ s ∈ arrowIdealPowSet Q N, pathActionHom k Q V s = 0 := by
      intro s hs
      rw [mem_arrowIdealPowSet_iff] at hs
      rcases hs with rfl | ⟨p, rfl, hp⟩
      · ext v; simp
      · exact (isTruncatedPathModule_iff_ofPath N V).mp hV p hp
    rw [hz x hx, hz y hy]

@[simp]
lemma truncActionHom_mk {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (N : ℕ) (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (hV : IsTruncatedPathModule k Q N V)
    (s : PathSemigroup Q) :
    truncActionHom k Q N V hV (TruncatedPathSemigroup.mk s) = pathActionHom k Q V s := by
  change Semigroup.reesLift _ _ _ (Semigroup.reesMk _ s) = _
  rw [Semigroup.reesLift_reesMk]

@[simp]
lemma truncActionHom_zero {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (N : ℕ) (V : Type*) [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] (hV : IsTruncatedPathModule k Q N V) :
    truncActionHom k Q N V hV 0 = 0 := by
  rw [← TruncatedPathSemigroup.mk_zero, truncActionHom_mk]
  ext v
  simp

/-- A `P_N`-module `V` is effective if `TruncatedPathSemigroup Q N →ₙ* Module.End k V` is
injective. -/
def IsEffectiveTruncatedModule (k : Type w) (Q : Type u) (N : ℕ) (V : Type*) [Field k]
    [Quiver.{v} Q] [Finite Q] [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] : Prop :=
  ∃ hV : IsTruncatedPathModule k Q N V, Function.Injective (truncActionHom k Q N V hV)

lemma isEffectiveTruncatedModule_def {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]
    (N : ℕ) (V : Type*) [AddCommGroup V] [Module k V]
    [Module (pathAlgebra k Q) V] [IsScalarTower k (pathAlgebra k Q) V] :
    IsEffectiveTruncatedModule k Q N V ↔
      ∃ hV : IsTruncatedPathModule k Q N V, Function.Injective (truncActionHom k Q N V hV) := by
  rfl

/-- A finite-dimensional effective `k[Q]`-module `V` of positive dimension yields an upper bound
`effectiveDim k (PathSemigroup Q) ≤ finrank k V`. -/
theorem effectiveDim_pathSemigroup_le_of_effectiveModule {k : Type w} {Q : Type u} [Field k]
    [Quiver.{v} Q] [Finite Q] (V : Type*) [AddCommGroup V] [Module k V]
    [Module (pathAlgebra k Q) V] [IsScalarTower k (pathAlgebra k Q) V] [Module.Finite k V]
    (hpos : 0 < Module.finrank k V) (heff : IsEffectivePathModule k Q V) :
    effectiveDim k (PathSemigroup Q) ≤ Module.finrank k V := by
  let b := Module.finBasis k V
  let e : Module.End k V ≃ₐ[k] Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    LinearMap.toMatrixAlgEquiv b
  refine effectiveDim_le_of_injective hpos (e.toMulHom.comp (pathActionHom k Q V)) ?_
  exact e.injective.comp heff

/-- A finite-dimensional effective `P_N`-module `V` of positive dimension yields an upper bound
`effectiveDim k (TruncatedPathSemigroup Q N) ≤ finrank k V`. -/
theorem effectiveDim_truncatedPathSemigroup_le_of_effectiveModule {k : Type w} {Q : Type u}
    [Field k] [Quiver.{v} Q] [Finite Q] (N : ℕ) (V : Type*)
    [AddCommGroup V] [Module k V] [Module (pathAlgebra k Q) V]
    [IsScalarTower k (pathAlgebra k Q) V] [Module.Finite k V]
    (hpos : 0 < Module.finrank k V) (heff : IsEffectiveTruncatedModule k Q N V) :
    effectiveDim k (TruncatedPathSemigroup Q N) ≤ Module.finrank k V := by
  rcases (isEffectiveTruncatedModule_def N V).mp heff with ⟨hV, hinj⟩
  let b := Module.finBasis k V
  let e : Module.End k V ≃ₐ[k] Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    LinearMap.toMatrixAlgEquiv b
  refine effectiveDim_le_of_injective hpos (e.toMulHom.comp (truncActionHom k Q N V hV)) ?_
  exact e.injective.comp hinj

private lemma exists_ker_reduced_of_matrix_hom {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q]
    {m : ℕ} (f : PathSemigroup Q →ₙ* Matrix (Fin m) (Fin m) k) :
    ∃ (U : Submodule k (Fin m → k)) (ρ₀ : PathSemigroup Q →ₙ* Module.End k U),
      ρ₀ 0 = 0 ∧
      (∀ s (u : U), ((ρ₀ s u : U) : Fin m → k) = Matrix.toLin' (f s) (u : Fin m → k)) ∧
      (∀ s₁ s₂, ρ₀ s₁ = ρ₀ s₂ → f s₁ = f s₂) := by
  let ρ : PathSemigroup Q →ₙ* Module.End k (Fin m → k) :=
    ⟨fun s ↦ Matrix.toLin' (f s), fun a b ↦ by
      rw [map_mul, Matrix.toLin'_mul]; rfl⟩
  let z := ρ 0
  have hz_idem : z * z = z := by
    change ρ 0 * ρ 0 = ρ 0
    rw [← map_mul, zero_mul]
  have hz_left : ∀ s, z * ρ s = z := fun s ↦ by rw [← map_mul, zero_mul]
  have hz_right : ∀ s, ρ s * z = z := fun s ↦ by rw [← map_mul, mul_zero]
  let U : Submodule k (Fin m → k) := LinearMap.ker z
  have hmap_U : ∀ s (u : U), ρ s (u : Fin m → k) ∈ U := fun s u ↦ by
    change z (ρ s (u : Fin m → k)) = 0
    have h1 := DFunLike.congr_fun (hz_left s) (u : Fin m → k)
    change z (ρ s (u : Fin m → k)) = z (u : Fin m → k) at h1
    rw [h1, LinearMap.mem_ker.mp u.2]
  let ρ₀ : PathSemigroup Q →ₙ* Module.End k U :=
    ⟨fun s ↦ (ρ s).restrict fun x hx ↦ hmap_U s ⟨x, hx⟩, fun a b ↦ by
      ext ⟨u, hu⟩; simp [map_mul]⟩
  refine ⟨U, ρ₀, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    rintro ⟨u, hu⟩
    apply Subtype.ext
    exact LinearMap.mem_ker.mp hu
  · intro s u; rfl
  · intro a b hab
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv_ker : v - z v ∈ U := by
      change z (v - z v) = 0
      rw [map_sub]
      have hz := DFunLike.congr_fun hz_idem v
      change z (z v) = z v at hz
      rw [hz, sub_self]
    have ha : ρ a v = z v + ρ a (v - z v) := by
      have hz_a : ρ a (z v) = z v := DFunLike.congr_fun (hz_right a) v
      have hdecomp : z v + (v - z v) = v := add_sub_cancel (z v) v
      conv_lhs => rw [← hdecomp, map_add, hz_a]
    have hb : ρ b v = z v + ρ b (v - z v) := by
      have hz_b : ρ b (z v) = z v := DFunLike.congr_fun (hz_right b) v
      have hdecomp : z v + (v - z v) = v := add_sub_cancel (z v) v
      conv_lhs => rw [← hdecomp, map_add, hz_b]
    change ρ a v = ρ b v
    rw [ha, hb]
    have hsub : ρ a (v - z v) = ρ b (v - z v) := by
      exact congrArg Subtype.val (DFunLike.congr_fun hab ⟨v - z v, hv_ker⟩)
    rw [hsub]

private theorem exists_pathAlgebraModule_of_reduced_hom {k : Type w} {Q : Type u} [Field k]
    [Quiver.{v} Q] [Finite Q] {U : Type w} [AddCommGroup U]
    [Module k U] (ρ₀ : PathSemigroup Q →ₙ* Module.End k U)
    (hz : ρ₀ 0 = 0) :
    ∃ (V : Submodule k U) (instMod : Module (pathAlgebra k Q) V)
      (_ : IsScalarTower k (pathAlgebra k Q) V),
      let _ := instMod
      (∀ s (v : V), ((pathActionHom k Q V s v : V) : U) = ρ₀ s (v : U)) ∧
      (∀ s₁ s₂, (∀ v : V, ρ₀ s₁ v = ρ₀ s₂ v) → ρ₀ s₁ = ρ₀ s₂) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Module.End k U := ∑ x : Q, ρ₀ (PathSemigroup.eps x)
  have he_idem : e * e = e := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · rw [← map_mul, PathSemigroup.eps_mul_eps_self]
    · intro y _ hyx
      rw [← map_mul, PathSemigroup.eps_mul_eps_of_ne hyx.symm, hz]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have he_left : ∀ s : PathSemigroup Q, e * ρ₀ s = ρ₀ s := by
    intro s
    rcases s.eq_zero_or_ofPath with rfl | ⟨⟨a, b, p⟩, rfl⟩
    · simp [hz]
    · rw [Finset.sum_mul, Finset.sum_eq_single b]
      · rw [← map_mul, PathSemigroup.eps_mul_ofPath]
      · intro x _ hxb
        rw [← map_mul, PathSemigroup.eps_eq_ofPath,
          PathSemigroup.ofPath_mul_ofPath_of_not_comp (x := ⟨x, x, Quiver.Path.nil⟩) hxb.symm, hz]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  have he_right : ∀ s : PathSemigroup Q, ρ₀ s * e = ρ₀ s := by
    intro s
    rcases s.eq_zero_or_ofPath with rfl | ⟨⟨a, b, p⟩, rfl⟩
    · simp [hz]
    · rw [Finset.mul_sum, Finset.sum_eq_single a]
      · rw [← map_mul, PathSemigroup.ofPath_mul_eps]
      · intro y _ hya
        rw [← map_mul, PathSemigroup.eps_eq_ofPath,
          PathSemigroup.ofPath_mul_ofPath_of_not_comp (y := ⟨y, y, Quiver.Path.nil⟩) hya, hz]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  let V : Submodule k U := LinearMap.range e
  have hmap_V : ∀ s (v : V), ρ₀ s (v : U) ∈ V := by
    intro s v
    have hv : (ρ₀ s) (v : U) = e (ρ₀ s (v : U)) := by
      simpa [mul_apply_eq_comp] using (DFunLike.congr_fun (he_left s) (v : U)).symm
    rw [hv]
    exact LinearMap.mem_range.mpr ⟨ρ₀ s (v : U), rfl⟩
  let restrictOp (s : PathSemigroup Q) : Module.End k V :=
    (ρ₀ s).restrict fun x hx ↦ hmap_V s ⟨x, hx⟩
  let F : TotalPath Q → Module.End k V := fun x ↦ restrictOp (PathSemigroup.ofPath x)
  have hcomp : ∀ {a b c : Q} (p : Quiver.Path a b) (q : Quiver.Path c a),
      F ⟨a, b, p⟩ * F ⟨c, a, q⟩ = F ⟨c, b, q.comp p⟩ := by
    intro a b c p q
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    apply Subtype.ext
    dsimp [F, restrictOp]
    rw [← PathSemigroup.ofPath_mul_ofPath_of_comp p q, map_mul]
    rfl
  have hzero : ∀ {x y : TotalPath Q}, y.2.1 ≠ x.1 → F x * F y = 0 := by
    intro x y hne
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    apply Subtype.ext
    dsimp [F, restrictOp]
    change (ρ₀ (PathSemigroup.ofPath x) * ρ₀ (PathSemigroup.ofPath y)) v = 0
    rw [← map_mul, PathSemigroup.ofPath_mul_ofPath_of_not_comp hne, hz]
    rfl
  have hone : (let _ := Fintype.ofFinite Q; ∑ q : Q, F ⟨q, q, Quiver.Path.nil⟩) = 1 := by
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    rcases LinearMap.mem_range.mp hv with ⟨u, rfl⟩
    apply Subtype.ext
    simp only [F, restrictOp, LinearMap.sum_apply, Submodule.coe_sum,
      LinearMap.restrict_apply, Submodule.coe_mk, one_apply_eq_self]
    have hsum : ∑ q : Q, ρ₀ (PathSemigroup.ofPath ⟨q, q, Quiver.Path.nil⟩) (e u) = e (e u) := by
      simp_rw [← PathSemigroup.eps_eq_ofPath]
      simpa [e] using (LinearMap.sum_apply (Finset.univ : Finset Q)
        (fun q : Q ↦ ρ₀ (PathSemigroup.eps q)) (e u)).symm
    rw [hsum]
    exact DFunLike.congr_fun he_idem u
  let algHom : pathAlgebra k Q →ₐ[k] Module.End k V :=
    PathAlgebra.liftAlgHom k F hcomp hzero hone
  let instMod : Module (pathAlgebra k Q) V := Module.compHom V algHom.toRingHom
  have htower : @IsScalarTower k (pathAlgebra k Q) V _ instMod.toSMul _ := by
    let _ := instMod
    refine IsScalarTower.mk fun c f v ↦ ?_
    change (algHom (c • f)) v = c • (algHom f v)
    rw [map_smul algHom, LinearMap.smul_apply]
  refine ⟨V, instMod, htower, ?_, ?_⟩
  · intro s v
    let _ := instMod
    rcases s.eq_zero_or_ofPath with rfl | ⟨x, rfl⟩
    · rw [pathActionHom_apply, PathSemigroup.toPathAlgebra_zero, zero_smul, ZeroMemClass.coe_zero,
        hz]
      rfl
    · rw [pathActionHom_apply, PathSemigroup.toPathAlgebra_ofPath]
      change (algHom (PathAlgebra.ofPath x) v : U) = ρ₀ (PathSemigroup.ofPath x) (v : U)
      rw [PathAlgebra.liftAlgHom_ofPath]
      rfl
  · intro s₁ s₂ h
    apply LinearMap.ext
    intro u
    have hu₁ := DFunLike.congr_fun (he_right s₁) u
    have hu₂ := DFunLike.congr_fun (he_right s₂) u
    change ρ₀ s₁ (e u) = ρ₀ s₁ u at hu₁
    change ρ₀ s₂ (e u) = ρ₀ s₂ u at hu₂
    rw [← hu₁, ← hu₂]
    exact h ⟨e u, LinearMap.mem_range.mpr ⟨u, rfl⟩⟩

/-- Every injective semigroup homomorphism `f : PathSemigroup Q →ₙ* Matrix (Fin m) (Fin m) k`
yields a finite-dimensional effective `k[Q]`-module `V` with `Module.finrank k V ≤ m`. -/
theorem exists_effectivePathModule_of_injective {k : Type w} {Q : Type u} [Field k]
    [Quiver.{v} Q] [Finite Q] {m : ℕ}
    (f : PathSemigroup Q →ₙ* Matrix (Fin m) (Fin m) k) (hf : Function.Injective f) :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
      (_ : Module (pathAlgebra k Q) V) (_ : IsScalarTower k (pathAlgebra k Q) V),
      IsEffectivePathModule k Q V ∧ Module.finrank k V ≤ m := by
  obtain ⟨U, ρ₀, hρ₀_zero, _, hρ₀_inj⟩ := exists_ker_reduced_of_matrix_hom f
  obtain ⟨V, instMod, htower, hact, hred⟩ :=
    exists_pathAlgebraModule_of_reduced_hom (k := k) (Q := Q) ρ₀ hρ₀_zero
  let _ := instMod
  have hfinU : Module.finrank k U ≤ m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
  have hfinV : Module.finrank k V ≤ m := (Submodule.finrank_le V).trans hfinU
  refine ⟨↥V, inferInstance, inferInstance, inferInstance, instMod, htower, ?_, hfinV⟩
  intro s₁ s₂ hs
  apply hf
  apply hρ₀_inj
  apply hred
  intro v
  rw [← hact s₁ v, ← hact s₂ v, hs]

/-- Every injective semigroup homomorphism `f : TruncatedPathSemigroup Q N →ₙ* Matrix (Fin m)
(Fin m) k` yields a finite-dimensional effective `P_N`-module `V` with `Module.finrank k V ≤ m`. -/
theorem exists_effectiveTruncatedModule_of_injective {k : Type w} {Q : Type u} [Field k]
    [Quiver.{v} Q] [Finite Q] {N m : ℕ}
    (f : TruncatedPathSemigroup Q N →ₙ* Matrix (Fin m) (Fin m) k)
    (hf : Function.Injective f) :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
      (_ : Module (pathAlgebra k Q) V) (_ : IsScalarTower k (pathAlgebra k Q) V),
      IsEffectiveTruncatedModule k Q N V ∧ Module.finrank k V ≤ m := by
  let f' : PathSemigroup Q →ₙ* Matrix (Fin m) (Fin m) k := f.comp TruncatedPathSemigroup.mk
  obtain ⟨U, ρ₀, hρ₀_zero, hρ₀_coe, hρ₀_red⟩ := exists_ker_reduced_of_matrix_hom f'
  obtain ⟨V, instMod, htower, hact, hred⟩ :=
    exists_pathAlgebraModule_of_reduced_hom (k := k) (Q := Q) ρ₀ hρ₀_zero
  let _ := instMod
  have hV_trunc : IsTruncatedPathModule k Q N V := by
    rw [isTruncatedPathModule_iff_ofPath]
    intro x hx
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply Subtype.ext
    rw [hact (PathSemigroup.ofPath x) v, hρ₀_coe]
    have hfx : f' (PathSemigroup.ofPath x) = f' 0 := by
      change f (TruncatedPathSemigroup.mk (PathSemigroup.ofPath x)) =
        f (TruncatedPathSemigroup.mk 0)
      rw [TruncatedPathSemigroup.mk_zero, TruncatedPathSemigroup.mk_eq_zero_iff.mpr
        ((ofPath_mem_arrowIdealPowSet_iff Q N x).mpr hx)]
    rw [hfx]
    have h0 := hρ₀_coe 0 (v : U)
    rw [hρ₀_zero] at h0
    exact h0.symm
  have hfinU : Module.finrank k U ≤ m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
  have hfinV : Module.finrank k V ≤ m := (Submodule.finrank_le V).trans hfinU
  refine ⟨↥V, inferInstance, inferInstance, inferInstance, instMod, htower,
    (isEffectiveTruncatedModule_def N ↥V).mpr ⟨hV_trunc, ?_⟩, hfinV⟩
  intro q₁ q₂ hq
  induction q₁ using Semigroup.ReesQuotient.inductionOn with
  | h s₁ =>
    induction q₂ using Semigroup.ReesQuotient.inductionOn with
    | h s₂ =>
      apply hf
      apply hρ₀_red
      apply hred
      intro v
      rw [← hact s₁ v, ← hact s₂ v]
      rw [← TruncatedPathSemigroup.mk_def] at hq
      change ((truncActionHom k Q N ↥V hV_trunc (TruncatedPathSemigroup.mk s₁) v : ↥V) : U) =
        ((truncActionHom k Q N ↥V hV_trunc (TruncatedPathSemigroup.mk s₂) v : ↥V) : U)
      rw [hq]

end ModuleReduction

end Papers.arxiv_1402_4601
