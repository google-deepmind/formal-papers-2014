module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Zsolt Páles, "Additive
   solvability and linear independence of the solutions of a system of functional equations",
   arXiv:1403.3525 (v1), https://arxiv.org/abs/1403.3525. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1403_3525.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Smooth.Field

/-!
# Additive Solvability of the `Γ`-Leibniz System and Characterization of Cocycles on `Δ_n`

Complete formalization of Section 2 of Eszter Gselmann and Zsolt Páles, *Additive solvability and
linear independence of the solutions of a system of functional equations* (`arXiv:1403.3525v1`), in
standard Lean axioms:

1. **Leibniz differences of additive maps and coupled Cauchy–Leibniz differences**:
   characterization of two-variable functions `D : ℝ × ℝ → X` representable as
   `f (x * y) - x • f y - y • f x` for an additive `f : ℝ → X`, and of pairs `C, D : ℝ × ℝ → X`
   jointly representable as the Cauchy difference and Leibniz difference of a single function
   `f : ℝ → X`.
2. **Recursive additive solvability of the `Γ`-Leibniz system**: given a symmetric boundary-one
   cocycle `Γ : deltaTriangle n → ℝ` (`1 ≤ n`) and additive functions `d₀ = id, d₁, …, d_{n-1}`
   satisfying the `Γ`-Leibniz equations up to order `n - 1`, existence of an additive extension
   `d_n : ℝ → ℝ` satisfying the `Γ`-Leibniz equation at order `n`.
3. **Characterization of nowhere-zero cocycles on `Δ_n`**: a nowhere-zero symmetric boundary-one
   weight `Γ : deltaTriangle n → ℝ` satisfies the associative cocycle identity if and only if
   `Γ (i, j) = γ (i + j) / (γ i * γ j)` for a nowhere-zero function `γ` on `[0, n] ∩ ℤ`.
4. **Coboundary solvability and higher-order derivations**: recursive additive solvability for
   coboundary weights `γ k / (γ i * γ (k - i))` with `γ 0 = 1`, and specialization to `γ k = k!`
   yielding step-by-step extendability of higher-order derivations on `ℝ`.

## Main declarations

- `Papers.«arxiv-1403.3525».exists_isAdditive_leibnizDiff_iff`: characterization of Leibniz
  differences of additive maps `ℝ → X`.
- `Papers.«arxiv-1403.3525».exists_cauchy_and_leibnizDiff_iff`: Ebanks / Jessen–Karpf–Thorup
  characterization of joint Cauchy and Leibniz differences `ℝ × ℝ → X`.
- `Papers.«arxiv-1403.3525».exists_isAdditive_step_of_isDeltaCocycle`: recursive additive
  solvability of the `Γ`-weighted Leibniz system under `IsDeltaCocycle Γ`.
- `Papers.«arxiv-1403.3525».fst_mem_Icc_of_mem_deltaTriangle`,
  `Papers.«arxiv-1403.3525».snd_mem_Icc_of_mem_deltaTriangle`,
  `Papers.«arxiv-1403.3525».add_mem_Icc_of_mem_deltaTriangle`: interval membership helpers for
  coordinates on `deltaTriangle n`.
- `Papers.«arxiv-1403.3525».isDeltaCocycle_iff_exists_coboundary`: coboundary characterization of
  nowhere-zero symmetric boundary-one cocycles on `deltaTriangle n`.
- `Papers.«arxiv-1403.3525».exists_isAdditive_step_of_coboundary`: recursive additive solvability
  for coboundary-weighted Leibniz systems.
- `Papers.«arxiv-1403.3525».exists_isHigherOrderDerivation_step`: every real higher-order
  derivation of order `n` extends to order `n + 1`.

## Source correspondence

- `GsePal14.tex`:
  - `\label{L0}`, `\label{ECD1}`, `\label{ECD}` (lines 226–239):
    `exists_cauchy_and_leibnizDiff_iff`.
  - `\label{CLD}`, `\label{EdD}`, `\label{ED}` (lines 244–258):
    `exists_isAdditive_leibnizDiff_iff`.
  - `\label{TSolv}`, `\label{EGam}` (lines 264–303):
    `exists_isAdditive_step_of_isDeltaCocycle`.
  - `\label{TCoc}`, `\label{EGij}` (lines 307–362):
    `isDeltaCocycle_iff_exists_coboundary`.
  - `\label{CSolv}`, `\label{EDK}` (lines 366–375):
    `exists_isAdditive_step_of_coboundary`, `exists_isHigherOrderDerivation_step`.
-/

public section

namespace Papers.arxiv_1403_3525

/-! ### 1. Leibniz differences of additive functions via square-zero algebra extensions -/

section LeibnizDiff

/-- Underlying carrier `ℝ × X` for the square-zero `ℚ`-algebra associated to a normalized
symmetric `ℚ`-bilinear 2-cocycle `D₀ : ℝ × ℝ → X`. -/
@[ext]
private structure SqZeroAlg (X : Type*) where
  fst : ℝ
  snd : X

private theorem normalized_leibniz_cocycle_props {X : Type*} [AddCommGroup X] [Module ℝ X]
    {D₀ : ℝ × ℝ → X}
    (h1 : ∀ x y : ℝ, D₀ (x, y) = D₀ (y, x))
    (h3 : ∀ x y z : ℝ, D₀ (x + y, z) = D₀ (x, z) + D₀ (y, z))
    (h1_left : ∀ z : ℝ, D₀ (1, z) = 0) :
    (∀ z : ℝ, D₀ (z, 1) = 0) ∧ (∀ z : ℝ, D₀ (0, z) = 0) ∧ (∀ z : ℝ, D₀ (z, 0) = 0) ∧
      (∀ x y z : ℝ, D₀ (x, y + z) = D₀ (x, y) + D₀ (x, z)) ∧
      (∀ (q : ℚ) (x y : ℝ), D₀ ((q : ℝ) * x, y) = (q : ℝ) • D₀ (x, y)) := by
  have h1_right : ∀ z : ℝ, D₀ (z, 1) = 0 := fun z ↦ (h1 z 1).trans (h1_left z)
  have h0_left : ∀ z : ℝ, D₀ (0, z) = 0 := fun z ↦ by
    have h := h3 0 0 z; rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero (D₀ (0, z))).symm)
  exact ⟨h1_right, h0_left, fun z ↦ (h1 z 0).trans (h0_left z),
    fun x y z ↦ by rw [h1 x (y + z), h3 y z x, h1 y x, h1 z x], fun q x y ↦ by
      have hadd : IsAdditive (fun t : ℝ ↦ D₀ (t, y)) := fun u v ↦ h3 u v y
      exact hadd.map_ratCast_smul q x⟩

/-- Characterization of two-variable maps `D : ℝ × ℝ → X` into a real vector space `X` that arise
as the Leibniz difference `f (x * y) - x • f y - y • f x` of an additive map `f : ℝ → X`. -/
theorem exists_isAdditive_leibnizDiff_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (D : ℝ × ℝ → X) :
    (∃ f : ℝ → X, IsAdditive f ∧ ∀ x y : ℝ, D (x, y) = f (x * y) - x • f y - y • f x) ↔
      (∀ x y : ℝ, D (x, y) = D (y, x)) ∧
        (∀ x y z : ℝ, D (x * y, z) + z • D (x, y) = D (x, y * z) + x • D (y, z)) ∧
        (∀ x y z : ℝ, D (x + y, z) = D (x, z) + D (y, z)) := by
  constructor
  · rintro ⟨f, hf, hD⟩
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rw [hD x y, hD y x, mul_comm]; abel
    · rw [hD (x * y) z, hD x y, hD x (y * z), hD y z, mul_assoc]
      simp only [smul_sub, ← mul_smul]
      rw [mul_comm z x, mul_comm z y]; abel
    · rw [hD (x + y) z, hD x z, hD y z, add_mul, hf (x * z) (y * z), hf x y, add_smul, smul_add]
      abel
  · rintro ⟨h1, h2, h3⟩
    have hD1 : ∀ z : ℝ, D (1, z) = z • D (1, 1) := fun z ↦ by
      have h := h2 1 1 z; rw [one_mul, one_mul, one_smul] at h; exact add_left_cancel h.symm
    let f₀ : ℝ → X := fun x ↦ -(x • D (1, 1))
    have hf₀_add : IsAdditive f₀ := fun x y ↦ by simp only [f₀, add_smul, neg_add_rev, add_comm]
    let D₀ : ℝ × ℝ → X := fun p ↦ D p - (p.1 * p.2) • D (1, 1)
    have hD₀_1 : ∀ x y : ℝ, D₀ (x, y) = D₀ (y, x) := fun x y ↦ by simp only [D₀, h1 x y, mul_comm]
    have hD₀_2 : ∀ x y z : ℝ, D₀ (x * y, z) + z • D₀ (x, y) = D₀ (x, y * z) + x • D₀ (y, z) :=
      fun x y z ↦ by
        simp only [D₀, smul_sub, ← mul_smul]
        rw [show z * (x * y) = x * y * z by ring, show x * (y * z) = x * y * z by ring]
        have hsub :
            (D (x * y, z) - (x * y * z) • D (1, 1) + (z • D (x, y) - (x * y * z) • D (1, 1))) -
              (D (x, y * z) - (x * y * z) • D (1, 1) + (x • D (y, z) - (x * y * z) • D (1, 1))) =
            (D (x * y, z) + z • D (x, y)) - (D (x, y * z) + x • D (y, z)) := by abel
        exact sub_eq_zero.mp (hsub.trans (sub_eq_zero.mpr (h2 x y z)))
    have hD₀_3 : ∀ x y z : ℝ, D₀ (x + y, z) = D₀ (x, z) + D₀ (y, z) := fun x y z ↦ by
      simp only [D₀, h3 x y z, add_mul, add_smul]; abel
    have hD₀_one_left : ∀ z : ℝ, D₀ (1, z) = 0 := fun z ↦ by
      simp only [D₀, hD1 z, one_mul, sub_self]
    obtain ⟨hD₀_one_right, hD₀_zero_left, hD₀_zero_right, hD₀_3_right, hD₀_rat⟩ :=
      normalized_leibniz_cocycle_props hD₀_1 hD₀_3 hD₀_one_left
    let instAdd : AddCommGroup (SqZeroAlg X) :=
      { add := fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩
        add_assoc := fun a b c ↦ SqZeroAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
        zero := ⟨0, 0⟩
        zero_add := fun a ↦ SqZeroAlg.ext (zero_add _) (zero_add _)
        add_zero := fun a ↦ SqZeroAlg.ext (add_zero _) (add_zero _)
        neg := fun a ↦ ⟨-a.fst, -a.snd⟩
        neg_add_cancel := fun a ↦ SqZeroAlg.ext (neg_add_cancel _) (neg_add_cancel _)
        add_comm := fun a b ↦ SqZeroAlg.ext (add_comm _ _) (add_comm _ _)
        nsmul := fun n a ↦ ⟨n • a.fst, n • a.snd⟩
        nsmul_zero := fun a ↦ SqZeroAlg.ext (zero_smul _ _) (zero_smul _ _)
        nsmul_succ := fun n a ↦ SqZeroAlg.ext (succ_nsmul _ _) (succ_nsmul _ _)
        zsmul := fun n a ↦ ⟨n • a.fst, n • a.snd⟩
        zsmul_zero' := fun a ↦ SqZeroAlg.ext (zero_smul _ _) (zero_smul _ _)
        zsmul_succ' := fun n a ↦ SqZeroAlg.ext (SubNegMonoid.zsmul_succ' n a.fst)
          (SubNegMonoid.zsmul_succ' n a.snd)
        zsmul_neg' := fun n a ↦ SqZeroAlg.ext (SubNegMonoid.zsmul_neg' n a.fst)
          (SubNegMonoid.zsmul_neg' n a.snd) }
    let _ : AddCommGroup (SqZeroAlg X) := instAdd
    let instRing : CommRing (SqZeroAlg X) :=
      { instAdd with
        mul := fun a b ↦ ⟨a.fst * b.fst, a.fst • b.snd + b.fst • a.snd + D₀ (a.fst, b.fst)⟩
        one := ⟨1, 0⟩
        zero_mul := fun a ↦ SqZeroAlg.ext (zero_mul _) (by
          change (0 : ℝ) • a.snd + a.fst • (0 : X) + D₀ (0, a.fst) = 0; simp [hD₀_zero_left])
        mul_zero := fun a ↦ SqZeroAlg.ext (mul_zero _) (by
          change a.fst • (0 : X) + (0 : ℝ) • a.snd + D₀ (a.fst, 0) = 0; simp [hD₀_zero_right])
        one_mul := fun a ↦ SqZeroAlg.ext (one_mul _) (by
          change (1 : ℝ) • a.snd + a.fst • (0 : X) + D₀ (1, a.fst) = a.snd; simp [hD₀_one_left])
        mul_one := fun a ↦ SqZeroAlg.ext (mul_one _) (by
          change a.fst • (0 : X) + (1 : ℝ) • a.snd + D₀ (a.fst, 1) = a.snd; simp [hD₀_one_right])
        mul_comm := fun a b ↦ SqZeroAlg.ext (mul_comm _ _) (by
          change a.fst • b.snd + b.fst • a.snd + D₀ (a.fst, b.fst) =
            b.fst • a.snd + a.fst • b.snd + D₀ (b.fst, a.fst)
          rw [hD₀_1 a.fst b.fst, add_comm (a.fst • b.snd) (b.fst • a.snd)])
        mul_assoc := fun a b c ↦ SqZeroAlg.ext (mul_assoc _ _ _) (by
          change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd +
              D₀ (a.fst, b.fst)) + D₀ (a.fst * b.fst, c.fst) =
            a.fst • (b.fst • c.snd + c.fst • b.snd + D₀ (b.fst, c.fst)) +
              (b.fst * c.fst) • a.snd + D₀ (a.fst, b.fst * c.fst)
          simp only [smul_add, ← mul_smul]
          rw [mul_comm c.fst a.fst, mul_comm c.fst b.fst]
          have hrearr :
              (a.fst * b.fst) • c.snd + ((a.fst * c.fst) • b.snd + (b.fst * c.fst) • a.snd +
                c.fst • D₀ (a.fst, b.fst)) + D₀ (a.fst * b.fst, c.fst) =
              ((a.fst * b.fst) • c.snd + (a.fst * c.fst) • b.snd + (b.fst * c.fst) • a.snd) +
                (D₀ (a.fst * b.fst, c.fst) + c.fst • D₀ (a.fst, b.fst)) := by abel
          rw [hrearr, hD₀_2 a.fst b.fst c.fst]; abel)
        left_distrib := fun a b c ↦ SqZeroAlg.ext (mul_add _ _ _) (by
          change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd + D₀ (a.fst, b.fst + c.fst) =
            (a.fst • b.snd + b.fst • a.snd + D₀ (a.fst, b.fst)) +
              (a.fst • c.snd + c.fst • a.snd + D₀ (a.fst, c.fst))
          rw [smul_add, add_smul, hD₀_3_right]; abel)
        right_distrib := fun a b c ↦ SqZeroAlg.ext (add_mul _ _ _) (by
          change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) + D₀ (a.fst + b.fst, c.fst) =
            (a.fst • c.snd + c.fst • a.snd + D₀ (a.fst, c.fst)) +
              (b.fst • c.snd + c.fst • b.snd + D₀ (b.fst, c.fst))
          rw [add_smul, smul_add, hD₀_3]; abel) }
    let _ : CommRing (SqZeroAlg X) := instRing
    let algHomQ : ℚ →+* SqZeroAlg X :=
      { toFun := fun q ↦ ⟨(q : ℝ), 0⟩
        map_one' := SqZeroAlg.ext Rat.cast_one rfl
        map_mul' := fun p q ↦ SqZeroAlg.ext (Rat.cast_mul p q) (by
          change (0 : X) = (p : ℝ) • (0 : X) + (q : ℝ) • (0 : X) + D₀ ((p : ℝ), (q : ℝ))
          rw [smul_zero, smul_zero, zero_add, zero_add,
            show ((p : ℝ) : ℝ) = (p : ℝ) * 1 from (mul_one _).symm,
            hD₀_rat p 1 (q : ℝ), hD₀_one_left, smul_zero])
        map_zero' := SqZeroAlg.ext Rat.cast_zero rfl
        map_add' := fun p q ↦ SqZeroAlg.ext (Rat.cast_add p q) (zero_add 0).symm }
    let _ : Algebra ℚ (SqZeroAlg X) := algHomQ.toAlgebra
    let π : SqZeroAlg X →ₐ[ℚ] ℝ :=
      { toFun := SqZeroAlg.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hπ_surj : Function.Surjective π := fun x ↦ ⟨⟨x, 0⟩, rfl⟩
    let I : Ideal (SqZeroAlg X) := RingHom.ker π.toRingHom
    have hI_sq : I ^ 2 = ⊥ := by
      rw [sq, eq_bot_iff, Submodule.mul_le]
      intro a ha b hb
      rw [Submodule.mem_bot]
      change a.fst = 0 at ha; change b.fst = 0 at hb
      refine SqZeroAlg.ext (by change a.fst * b.fst = 0; rw [ha, zero_mul]) ?_
      change a.fst • b.snd + b.fst • a.snd + D₀ (a.fst, b.fst) = 0
      rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add, hD₀_zero_left]
    let eQuot : (SqZeroAlg X ⧸ I) ≃ₐ[ℚ] ℝ := Ideal.quotientKerAlgEquivOfSurjective hπ_surj
    obtain ⟨s, hs⟩ := Algebra.FormallySmooth.comp_surjective ℚ ℝ I hI_sq eQuot.symm.toAlgHom
    have hs_fst : ∀ x : ℝ, (s x).fst = x := fun x ↦ by
      have hx : Ideal.Quotient.mk I (s x) = eQuot.symm x := AlgHom.congr_fun hs x
      have hx' := congr_arg eQuot hx
      rwa [AlgEquiv.apply_symm_apply] at hx'
    let g : ℝ → X := fun x ↦ (s x).snd
    have hg_add : IsAdditive g := fun x y ↦ congr_arg SqZeroAlg.snd (s.map_add x y)
    have hg_mul : ∀ x y : ℝ, g (x * y) = x • g y + y • g x + D₀ (x, y) := fun x y ↦ by
      have h := congr_arg SqZeroAlg.snd (s.map_mul x y)
      change g (x * y) = (s x).fst • g y + (s y).fst • g x + D₀ ((s x).fst, (s y).fst) at h
      rwa [hs_fst x, hs_fst y] at h
    refine ⟨f₀ + g, hf₀_add.add hg_add, fun x y ↦ ?_⟩
    simp only [Pi.add_apply, f₀, hg_mul x y, D₀, smul_add, smul_neg, ← mul_smul]
    rw [mul_comm y x]; abel

end LeibnizDiff

/-! ### 2. Coupled Cauchy and Leibniz differences -/

section CauchyLeibnizDiff

/-- Underlying carrier `ℝ × X` for the abelian group extension defined by a symmetric
2-cocycle `C : ℝ × ℝ → X`. -/
@[ext]
private structure AbExt (X : Type*) where
  fst : ℝ
  snd : X

/-- Every real vector space is Baer (hence injective) as a `ℤ`-module, since `ℤ` is a principal
ideal domain and `X` is divisible. -/
private theorem baer_int_of_module_real (X : Type*) [AddCommGroup X] [Module ℝ X] :
    Module.Baer ℤ X := by
  intro I g
  let k : ℤ := Submodule.IsPrincipal.generator I
  have hk_mem : k ∈ I := Submodule.IsPrincipal.generator_mem I
  have hspan_eq : Ideal.span ({k} : Set ℤ) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  by_cases hk0 : k = 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hx_span : x ∈ Ideal.span ({k} : Set ℤ) := hspan_eq.symm ▸ hx
    rw [hk0, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hx_span
    subst hx_span
    exact (map_zero g).symm
  · let u : X := (k : ℝ)⁻¹ • g ⟨k, hk_mem⟩
    refine ⟨LinearMap.toSpanSingleton ℤ X u, fun x hx ↦ ?_⟩
    have hx_span : x ∈ Ideal.span ({k} : Set ℤ) := hspan_eq.symm ▸ hx
    obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.mp hx_span
    have hsub : (⟨k * m, hx⟩ : I) = m • (⟨k, hk_mem⟩ : I) := by ext; simp [mul_comm]
    rw [LinearMap.toSpanSingleton_apply, hsub, map_zsmul]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    calc
      (k * m) • u
        = (((k * m : ℤ) : ℝ) * (k : ℝ)⁻¹) • g ⟨k, hk_mem⟩ := by
            rw [← Int.cast_smul_eq_zsmul ℝ (k * m), smul_smul]
      _ = (m : ℝ) • g ⟨k, hk_mem⟩ := by congr 1; push_cast; field_simp [hkr]
      _ = m • g ⟨k, hk_mem⟩ := Int.cast_smul_eq_zsmul ℝ m _

/-- Symmetry of `C` follows from the coupled Cauchy–Leibniz cocycle equations on `ℝ`. -/
private theorem cauchy_cocycle_symm {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C D : ℝ × ℝ → X}
    (h1 : ∀ x y z : ℝ, C (x + y, z) + C (x, y) = C (x, y + z) + C (y, z))
    (h2 : ∀ x y : ℝ, D (x, y) = D (y, x))
    (h4 : ∀ x y z : ℝ, C (x * z, y * z) - z • C (x, y) = D (x + y, z) - D (x, z) - D (y, z))
    (q r : ℝ) : C (q, r) = C (r, q) := by
  have hstep : ∀ x z : ℝ,
      D (x + 1, z) = D (x, z) + D (1, z) + C (x * z, 1 * z) - z • C (x, 1) := fun x z ↦ by
    have h := sub_eq_zero.mpr (h4 x 1 z)
    have hrew :
        (D (x + 1, z) - (D (x, z) + D (1, z) + C (x * z, 1 * z) - z • C (x, 1))) +
          ((C (x * z, 1 * z) - z • C (x, 1)) - (D (x + 1, z) - D (x, z) - D (1, z))) = 0 := by abel
    rw [h, add_zero] at hrew
    exact sub_eq_zero.mp hrew
  have hexpand : ∀ a b : ℝ,
      D (a + 1, b + 1) =
        D (b, a) + D (1, a) + D (b, 1) + D (1, 1) +
          (C (a * b + a, b + 1) + C (a * b, a) + C (b, 1)) -
          ((b + 1) • C (a, 1) + (a + 1) • C (b, 1)) := fun a b ↦ by
    have ha1 := hstep a (b + 1)
    rw [h2 a (b + 1), h2 1 (b + 1), hstep b a, hstep b 1,
      show a * (b + 1) = a * b + a by ring, mul_comm b a,
      one_mul a, one_mul 1, mul_one b, one_mul (b + 1)] at ha1
    rw [ha1, add_smul, add_smul, one_smul]; abel
  have hsymm_D : D (q + 1, r + 1) = D (r + 1, q + 1) := h2 (q + 1) (r + 1)
  rw [hexpand q r, hexpand r q] at hsymm_D
  have hC_eq :
      C (q * r + q, r + 1) + C (q * r, q) + C (r, 1) =
        C (r * q + r, q + 1) + C (r * q, r) + C (q, 1) := by
    have hsub := sub_eq_zero.mpr hsymm_D
    have hsimp :
        (D (r, q) + D (1, q) + D (r, 1) + D (1, 1) +
            (C (q * r + q, r + 1) + C (q * r, q) + C (r, 1)) -
            ((r + 1) • C (q, 1) + (q + 1) • C (r, 1))) -
          (D (q, r) + D (1, r) + D (q, 1) + D (1, 1) +
            (C (r * q + r, q + 1) + C (r * q, r) + C (q, 1)) -
            ((q + 1) • C (r, 1) + (r + 1) • C (q, 1))) =
          (C (q * r + q, r + 1) + C (q * r, q) + C (r, 1)) -
            (C (r * q + r, q + 1) + C (r * q, r) + C (q, 1)) := by
      rw [h2 r q, h2 1 q, h2 1 r]; abel
    exact sub_eq_zero.mp (hsimp.symm.trans hsub)
  have hreduce : ∀ a b : ℝ,
      C (a * b + a, b + 1) + C (a * b, a) + C (b, 1) =
        C (a * b, a + b + 1) + C (a + b, 1) + C (a, b) := fun a b ↦ by
    rw [h1 (a * b) a (b + 1), show a + (b + 1) = a + b + 1 by ring, add_assoc,
      (h1 a b 1).symm, ← add_assoc]
  rw [hreduce q r, hreduce r q, mul_comm r q, add_comm r q] at hC_eq
  exact add_left_cancel hC_eq

/-- Every symmetric 2-cocycle `C : ℝ × ℝ → X` into a real vector space splits as a Cauchy
difference `C (x, y) = f₁ (x + y) - f₁ x - f₁ y`. -/
private theorem exists_cauchyDiff_of_symm_cocycle {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : ℝ × ℝ → X}
    (h1 : ∀ x y z : ℝ, C (x + y, z) + C (x, y) = C (x, y + z) + C (y, z))
    (hC_symm : ∀ x y : ℝ, C (x, y) = C (y, x)) :
    ∃ f₁ : ℝ → X, ∀ x y : ℝ, C (x, y) = f₁ (x + y) - f₁ x - f₁ y := by
  have hC0_left : ∀ z : ℝ, C (0, z) = C (0, 0) := fun z ↦ by
    have h := h1 0 0 z; rw [zero_add, zero_add] at h; exact add_left_cancel h.symm
  have hC0_right : ∀ z : ℝ, C (z, 0) = C (0, 0) := fun z ↦ (hC_symm z 0).trans (hC0_left z)
  let _ : Zero (AbExt X) := ⟨⟨0, -C (0, 0)⟩⟩
  let _ : Add (AbExt X) := ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd + C (a.fst, b.fst)⟩⟩
  let _ : Neg (AbExt X) := ⟨fun a ↦ ⟨-a.fst, -a.snd - C (a.fst, -a.fst) - C (0, 0)⟩⟩
  have hadd_assoc : ∀ a b c : AbExt X, a + b + c = a + (b + c) := fun a b c ↦ by
    refine AbExt.ext (add_assoc _ _ _) ?_
    change a.snd + b.snd + C (a.fst, b.fst) + c.snd + C (a.fst + b.fst, c.fst) =
      a.snd + (b.snd + c.snd + C (b.fst, c.fst)) + C (a.fst, b.fst + c.fst)
    have rearrange :
        a.snd + b.snd + C (a.fst, b.fst) + c.snd + C (a.fst + b.fst, c.fst) =
          (a.snd + b.snd + c.snd) + (C (a.fst + b.fst, c.fst) + C (a.fst, b.fst)) := by abel
    rw [rearrange, h1 a.fst b.fst c.fst]; abel
  have hzero_add : ∀ a : AbExt X, 0 + a = a := fun a ↦
    AbExt.ext (zero_add _) (by
      change -C (0, 0) + a.snd + C (0, a.fst) = a.snd; rw [hC0_left a.fst]; abel)
  have hadd_comm : ∀ a b : AbExt X, a + b = b + a := fun a b ↦
    AbExt.ext (add_comm _ _) (by
      change a.snd + b.snd + C (a.fst, b.fst) = b.snd + a.snd + C (b.fst, a.fst)
      rw [hC_symm a.fst b.fst, add_comm a.snd b.snd])
  let _ : AddCommGroup (AbExt X) :=
    { add_assoc := hadd_assoc
      zero_add := hzero_add
      add_zero := fun a ↦ (hadd_comm a 0).trans (hzero_add a)
      neg_add_cancel := fun a ↦ AbExt.ext (neg_add_cancel _) (by
        change (-a.snd - C (a.fst, -a.fst) - C (0, 0)) + a.snd + C (-a.fst, a.fst) = -C (0, 0)
        rw [hC_symm (-a.fst) a.fst]; abel)
      add_comm := hadd_comm
      nsmul := nsmulRec
      zsmul := zsmulRec }
  let ι : X →+ AbExt X :=
    { toFun := fun u ↦ ⟨0, u - C (0, 0)⟩
      map_zero' := AbExt.ext rfl (zero_sub _)
      map_add' := fun u v ↦ AbExt.ext (zero_add 0).symm (by
        change u + v - C (0, 0) = (u - C (0, 0)) + (v - C (0, 0)) + C (0, 0); abel) }
  have hι_inj : Function.Injective ι := fun u v huv ↦
    sub_left_inj.mp (congr_arg AbExt.snd huv : u - C (0, 0) = v - C (0, 0))
  obtain ⟨r, hr⟩ := (baer_int_of_module_real X).extension_property_addMonoidHom
    ι hι_inj (AddMonoidHom.id X)
  have hr_ι : ∀ u : X, r (ι u) = u := fun u ↦ DFunLike.congr_fun hr u
  let s0 : ℝ → AbExt X := fun x ↦ ⟨x, 0⟩
  have hs0_rel : ∀ x y : ℝ, s0 x + s0 y = s0 (x + y) + ι (C (x, y)) := fun x y ↦
    AbExt.ext (add_zero (x + y)).symm (by
      change (0 : X) + 0 + C (x, y) = 0 + (C (x, y) - C (0, 0)) + C (x + y, 0)
      rw [hC0_right (x + y)]; abel)
  let f₁ : ℝ → X := fun x ↦ -r (s0 x)
  refine ⟨f₁, fun x y ↦ ?_⟩
  have hmap := congr_arg r (hs0_rel x y)
  rw [map_add, map_add, hr_ι] at hmap
  simp only [f₁]
  have hsub := sub_eq_zero.mpr hmap
  have hrew :
      (r (s0 x) + r (s0 y) - (r (s0 (x + y)) + C (x, y))) +
        (C (x, y) - (-r (s0 (x + y)) - -r (s0 x) - -r (s0 y))) = 0 := by abel
  rw [hsub, zero_add] at hrew
  exact sub_eq_zero.mp hrew

/-- Ebanks / Jessen–Karpf–Thorup characterization of pairs of two-variable maps `C, D : ℝ × ℝ → X`
into a real vector space `X` that are jointly the Cauchy difference and Leibniz difference of a
single function `f : ℝ → X`. -/
theorem exists_cauchy_and_leibnizDiff_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C D : ℝ × ℝ → X) :
    (∃ f : ℝ → X,
        (∀ x y : ℝ, C (x, y) = f (x + y) - f x - f y) ∧
          (∀ x y : ℝ, D (x, y) = f (x * y) - x • f y - y • f x)) ↔
      (∀ x y z : ℝ, C (x + y, z) + C (x, y) = C (x, y + z) + C (y, z)) ∧
        (∀ x y : ℝ, D (x, y) = D (y, x)) ∧
        (∀ x y z : ℝ, D (x * y, z) + z • D (x, y) = D (x, y * z) + x • D (y, z)) ∧
        (∀ x y z : ℝ, C (x * z, y * z) - z • C (x, y) = D (x + y, z) - D (x, z) - D (y, z)) := by
  have hforward : ∀ (f : ℝ → X) (C' D' : ℝ × ℝ → X),
      (∀ x y : ℝ, C' (x, y) = f (x + y) - f x - f y) →
      (∀ x y : ℝ, D' (x, y) = f (x * y) - x • f y - y • f x) →
      (∀ x y z : ℝ, C' (x + y, z) + C' (x, y) = C' (x, y + z) + C' (y, z)) ∧
        (∀ x y : ℝ, D' (x, y) = D' (y, x)) ∧
        (∀ x y z : ℝ, D' (x * y, z) + z • D' (x, y) = D' (x, y * z) + x • D' (y, z)) ∧
        (∀ x y z : ℝ, C' (x * z, y * z) - z • C' (x, y) =
          D' (x + y, z) - D' (x, z) - D' (y, z)) := by
    intro f C' D' hC' hD'
    refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rw [hC' (x + y) z, hC' x y, hC' x (y + z), hC' y z, add_assoc]; abel
    · rw [hD' x y, hD' y x, mul_comm]; abel
    · rw [hD' (x * y) z, hD' x y, hD' x (y * z), hD' y z, mul_assoc]
      simp only [smul_sub, ← mul_smul]
      rw [mul_comm z x, mul_comm z y]; abel
    · rw [hC' (x * z) (y * z), hC' x y, hD' (x + y) z, hD' x z, hD' y z, ← add_mul, add_smul]
      simp only [smul_sub]; abel
  constructor
  · exact fun ⟨f, hC, hD⟩ ↦ hforward f C D hC hD
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨f₁, hf₁⟩ := exists_cauchyDiff_of_symm_cocycle h1 (cauchy_cocycle_symm h1 h2 h4)
    let D₁ : ℝ × ℝ → X := fun p ↦ f₁ (p.1 * p.2) - p.1 • f₁ p.2 - p.2 • f₁ p.1
    obtain ⟨_, hD₁_symm, hD₁_coc, hD₁_dist⟩ := hforward f₁ C D₁ hf₁ (fun _ _ ↦ rfl)
    let D' : ℝ × ℝ → X := fun p ↦ D p - D₁ p
    have hD'_1 : ∀ x y : ℝ, D' (x, y) = D' (y, x) := fun x y ↦ by
      simp only [D', h2 x y, hD₁_symm x y]
    have hD'_2 : ∀ x y z : ℝ, D' (x * y, z) + z • D' (x, y) = D' (x, y * z) + x • D' (y, z) :=
      fun x y z ↦ by
        simp only [D', smul_sub]
        have hdiff :
            (D (x * y, z) - D₁ (x * y, z) + (z • D (x, y) - z • D₁ (x, y))) -
              (D (x, y * z) - D₁ (x, y * z) + (x • D (y, z) - x • D₁ (y, z))) =
            ((D (x * y, z) + z • D (x, y)) - (D (x, y * z) + x • D (y, z))) -
              ((D₁ (x * y, z) + z • D₁ (x, y)) - (D₁ (x, y * z) + x • D₁ (y, z))) := by abel
        rw [sub_eq_zero.mpr (h3 x y z), sub_eq_zero.mpr (hD₁_coc x y z), sub_zero] at hdiff
        exact sub_eq_zero.mp hdiff
    have hD'_3 : ∀ x y z : ℝ, D' (x + y, z) = D' (x, z) + D' (y, z) := fun x y z ↦ by
      simp only [D']
      have heq := (h4 x y z).symm.trans (hD₁_dist x y z)
      have hdiff :
          (D (x + y, z) - D₁ (x + y, z)) - ((D (x, z) - D₁ (x, z)) + (D (y, z) - D₁ (y, z))) =
            (D (x + y, z) - D (x, z) - D (y, z)) -
              (D₁ (x + y, z) - D₁ (x, z) - D₁ (y, z)) := by abel
      rw [sub_eq_zero.mpr heq] at hdiff
      exact sub_eq_zero.mp hdiff
    obtain ⟨g, hg_add, hg_D'⟩ :=
      (exists_isAdditive_leibnizDiff_iff D').mpr ⟨hD'_1, hD'_2, hD'_3⟩
    refine ⟨f₁ + g, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp only [Pi.add_apply, hg_add x y, hf₁ x y]; abel
    · have hD_eq : D (x, y) = D₁ (x, y) + D' (x, y) := by simp only [D']; abel
      rw [hD_eq, hg_D' x y]; simp only [D₁, Pi.add_apply, smul_add]; abel

end CauchyLeibnizDiff

/-! ### 3. Recursive additive solvability of the `Γ`-Leibniz system -/

section RecursiveSolvability

/-- Total extension of `Γ : deltaTriangle n → ℝ` to `ℕ → ℕ → ℝ`, taking value `0` outside `Δ_n`. -/
private def extGamma {n : ℕ} (Γ : deltaTriangle n → ℝ) (i j : ℕ) : ℝ :=
  if h : i + j ≤ n then Γ ⟨((i : ℤ), (j : ℤ)), natPair_mem_deltaTriangle h⟩ else 0

private theorem extGamma_of_le {n : ℕ} (Γ : deltaTriangle n → ℝ) {i j : ℕ} (h : i + j ≤ n) :
    extGamma Γ i j = Γ ⟨((i : ℤ), (j : ℤ)), natPair_mem_deltaTriangle h⟩ := by
  simp only [extGamma, h, dite_true]

private theorem extGamma_symm {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : IsSymmetricOnDelta Γ)
    (i j : ℕ) : extGamma Γ i j = extGamma Γ j i := by
  by_cases h : i + j ≤ n
  · rw [extGamma_of_le Γ h, extGamma_of_le Γ (by omega : j + i ≤ n)]
    exact hΓ.apply_pair (natPair_mem_deltaTriangle h)
  · have h' : ¬ (j + i ≤ n) := by omega
    simp [extGamma, h, h']

private theorem extGamma_zero_left {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : HasBoundaryOne Γ)
    {j : ℕ} (hj : j ≤ n) : extGamma Γ 0 j = 1 := by
  have h0j : 0 + j ≤ n := by omega
  rw [extGamma_of_le Γ h0j]
  exact hΓ.apply_zero_left (natPair_mem_deltaTriangle h0j)

private theorem extGamma_zero_right {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : HasBoundaryOne Γ)
    {i : ℕ} (hi : i ≤ n) : extGamma Γ i 0 = 1 := by
  have hi0 : i + 0 ≤ n := by omega
  rw [extGamma_of_le Γ hi0]
  exact hΓ.apply_zero_right (natPair_mem_deltaTriangle hi0)

private theorem extGamma_cocycle {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : IsDeltaCocycle Γ)
    {a b c : ℕ} (h : a + b + c ≤ n) :
    extGamma Γ (a + b) c * extGamma Γ a b = extGamma Γ a (b + c) * extGamma Γ b c := by
  rw [extGamma_of_le Γ h, extGamma_of_le Γ (by omega : a + b ≤ n),
    extGamma_of_le Γ (by omega : a + (b + c) ≤ n), extGamma_of_le Γ (by omega : b + c ≤ n)]
  exact hΓ.natCast h

/-- Total extension of `d : Fin n → ℝ → ℝ` to `ℕ → ℝ → ℝ`, taking value `0` for indices `≥ n`. -/
private def extD {n : ℕ} (d : Fin n → ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  if hk : k < n then d ⟨k, hk⟩ else 0

private theorem extD_of_lt {n : ℕ} (d : Fin n → ℝ → ℝ) {k : ℕ} (hk : k < n) :
    extD d k = d ⟨k, hk⟩ := by
  simp only [extD, hk, dite_true]

/-- Recursive additive solvability of the `Γ`-weighted Leibniz system: if `1 ≤ n`, `Γ` is a
symmetric boundary-one cocycle on `deltaTriangle n`, and `d₀ = id, d₁, …, d_{n - 1}` are additive
functions satisfying the `Γ`-Leibniz equations up to order `n - 1`, then there exists an additive
function `dn : ℝ → ℝ` extending `d` to a solution of the full `Γ`-Leibniz system of order `n`. -/
theorem exists_isAdditive_step_of_isDeltaCocycle {n : ℕ} (hn : 1 ≤ n)
    {Γ : deltaTriangle n → ℝ} (hΓ_symm : IsSymmetricOnDelta Γ)
    (hΓ_bdry : HasBoundaryOne Γ) (hΓ_cocycle : IsDeltaCocycle Γ)
    {d : Fin n → ℝ → ℝ} (hd₀ : d ⟨0, hn⟩ = id)
    (hd_add : ∀ k : Fin n, 1 ≤ k.1 → IsAdditive (d k))
    (hd_leib : ∀ k : Fin n, 1 ≤ k.1 →
      IsGammaLeibnizAt Γ d k.1 k.2 (Nat.le_of_lt k.2)) :
    ∃ dn : ℝ → ℝ, IsAdditive dn ∧ IsGammaLeibniz Γ (Fin.snoc d dn) := by
  have hd_all_add : ∀ k : ℕ, IsAdditive (extD d k) := fun k ↦ by
    by_cases hk : k < n
    · rw [extD_of_lt d hk]
      by_cases hk0 : k = 0
      · subst hk0; rw [hd₀]; exact isAdditive_id
      · exact hd_add ⟨k, hk⟩ (Nat.pos_of_ne_zero hk0)
    · simp only [extD, hk, dite_false]; exact isAdditive_zero
  have hd0_ext : ∀ x : ℝ, extD d 0 x = x := fun x ↦ by rw [extD_of_lt d hn, hd₀, id_eq]
  have hd_leib_ext : ∀ k : ℕ, k < n → ∀ x y : ℝ,
      extD d k (x * y) =
        ∑ i ∈ Finset.range (k + 1), extGamma Γ i (k - i) * extD d i x * extD d (k - i) y := by
    intro k hk x y
    have hleib_k : IsGammaLeibnizAt Γ d k hk (Nat.le_of_lt hk) := by
      by_cases hk0 : k = 0
      · subst hk0; exact isGammaLeibnizAt_zero hd₀ hΓ_bdry
      · exact hd_leib ⟨k, hk⟩ (Nat.pos_of_ne_zero hk0)
    rw [extD_of_lt d hk, hleib_k x y, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extGamma_of_le Γ (by omega : i.1 + (k - i.1) ≤ n),
      extD_of_lt d (by omega : i.1 < n), extD_of_lt d (by omega : k - i.1 < n)]
  let S : Finset ℕ := (Finset.range n).erase 0
  have hmem_S : ∀ k : ℕ, k ∈ S ↔ 1 ≤ k ∧ k < n := fun k ↦ by
    simp only [S, Finset.mem_erase, Finset.mem_range]; omega
  let Dn : ℝ × ℝ → ℝ :=
    fun p ↦ ∑ i ∈ S, extGamma Γ i (n - i) * extD d i p.1 * extD d (n - i) p.2
  have hDn_symm : ∀ x y : ℝ, Dn (x, y) = Dn (y, x) := fun x y ↦ by
    simp only [Dn]
    refine Finset.sum_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [hmem_S] at hi ⊢; omega
    · rw [hmem_S] at hi hj; omega
    · rw [hmem_S] at hj; exact ⟨n - j, (hmem_S _).mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [hmem_S] at hi
      rw [show n - (n - i) = i by omega, extGamma_symm hΓ_symm i (n - i)]; ring
  have hDn_add : ∀ x y z : ℝ, Dn (x + y, z) = Dn (x, z) + Dn (y, z) := fun x y z ↦ by
    simp only [Dn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd_all_add i x y]; ring
  let T : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter fun p ↦ p.1 + p.2 ≤ n ∧ n - (p.1 + p.2) < n
  have hmem_T : ∀ p : ℕ × ℕ, p ∈ T ↔
      p.1 < n ∧ p.2 < n ∧ p.1 + p.2 ≤ n ∧ n - (p.1 + p.2) < n := fun p ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; tauto
  have hDn_triple : ∀ x y z : ℝ,
      Dn (x * y, z) + z * Dn (x, y) =
        ∑ p ∈ T,
          extGamma Γ (p.1 + p.2) (n - (p.1 + p.2)) * extGamma Γ p.1 p.2 *
            extD d p.1 x * extD d p.2 y * extD d (n - (p.1 + p.2)) z := by
    intro x y z
    have hpart1 : Dn (x * y, z) =
        ∑ k ∈ S, ∑ i ∈ Finset.range (k + 1),
          extGamma Γ k (n - k) * extGamma Γ i (k - i) *
            extD d i x * extD d (k - i) y * extD d (n - k) z := by
      simp only [Dn]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hd_leib_ext k ((hmem_S k).mp hk).2 x y, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpart1, Finset.sum_sigma']
    let T₁ : Finset (ℕ × ℕ) := T.filter fun p ↦ p.1 + p.2 < n
    let T₂ : Finset (ℕ × ℕ) := T.filter fun p ↦ ¬ (p.1 + p.2 < n)
    have hsigma_eq :
        (∑ u ∈ S.sigma (fun k ↦ Finset.range (k + 1)),
          extGamma Γ u.1 (n - u.1) * extGamma Γ u.2 (u.1 - u.2) *
            extD d u.2 x * extD d (u.1 - u.2) y * extD d (n - u.1) z) =
        ∑ p ∈ T₁,
          extGamma Γ (p.1 + p.2) (n - (p.1 + p.2)) * extGamma Γ p.1 p.2 *
            extD d p.1 x * extD d p.2 y * extD d (n - (p.1 + p.2)) z := by
      refine Finset.sum_bij (fun u _ ↦ (u.2, u.1 - u.2)) (fun u hu ↦ ?_)
        (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun u hu ↦ ?_)
      · simp only [Finset.mem_sigma, hmem_S, Finset.mem_range] at hu
        simp only [T₁, Finset.mem_filter, hmem_T]; omega
      · simp only [Finset.mem_sigma, hmem_S, Finset.mem_range] at hu₁ hu₂
        have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
        dsimp only at h1 h2; exact Sigma.ext (by omega) (heq_of_eq h1)
      · simp only [T₁, Finset.mem_filter, hmem_T] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)⟩
        simp only [Finset.mem_sigma, hmem_S, Finset.mem_range]; omega
      · simp only [Finset.mem_sigma, hmem_S, Finset.mem_range] at hu
        rw [show u.2 + (u.1 - u.2) = u.1 by omega]
    have hpart2 :
        z * Dn (x, y) =
          ∑ p ∈ T₂,
            extGamma Γ (p.1 + p.2) (n - (p.1 + p.2)) * extGamma Γ p.1 p.2 *
              extD d p.1 x * extD d p.2 y * extD d (n - (p.1 + p.2)) z := by
      simp only [Dn, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ (i, n - i)) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ heq ↦ congr_arg Prod.fst heq) (fun p hp ↦ ?_) (fun i hi ↦ ?_)
      · rw [hmem_S] at hi; simp only [T₂, Finset.mem_filter, hmem_T]; omega
      · simp only [T₂, Finset.mem_filter, hmem_T] at hp
        exact ⟨p.1, (hmem_S _).mpr ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
      · rw [hmem_S] at hi
        rw [show i + (n - i) = n by omega, Nat.sub_self, extGamma_zero_right hΓ_bdry le_rfl,
          one_mul, hd0_ext z]
        ring
    rw [hsigma_eq, hpart2, Finset.sum_filter_add_sum_filter_not]
  have hDn_cocycle : ∀ x y z : ℝ, Dn (x * y, z) + z • Dn (x, y) = Dn (x, y * z) + x • Dn (y, z) :=
    fun x y z ↦ by
      simp only [smul_eq_mul]
      have hzx : Dn (z * y, x) + x * Dn (z, y) = Dn (x, y * z) + x * Dn (y, z) := by
        rw [mul_comm z y, hDn_symm (y * z) x, hDn_symm z y]
      rw [← hzx, hDn_triple x y z, hDn_triple z y x]
      refine Finset.sum_bij (fun p _ ↦ (n - (p.1 + p.2), p.2)) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      · rw [hmem_T] at hp ⊢; omega
      · rw [hmem_T] at hp₁ hp₂
        have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
        dsimp only at h1 h2; exact Prod.ext (by omega) h2
      · rw [hmem_T] at hq
        exact ⟨(n - (q.1 + q.2), q.2),
          (hmem_T _).mpr ⟨by omega, by omega, by omega, by omega⟩, Prod.ext (by omega) rfl⟩
      · rw [hmem_T] at hp
        let a := p.1; let b := p.2; let c := n - (p.1 + p.2)
        have habc : a + b + c = n := by omega
        change extGamma Γ (a + b) c * extGamma Γ a b * extD d a x * extD d b y * extD d c z =
          extGamma Γ (c + b) (n - (c + b)) * extGamma Γ c b *
            extD d c z * extD d b y * extD d (n - (c + b)) x
        rw [show n - (c + b) = a by omega]
        have hweight : extGamma Γ (a + b) c * extGamma Γ a b =
            extGamma Γ (c + b) a * extGamma Γ c b := by
          rw [extGamma_cocycle hΓ_cocycle (le_of_eq habc),
            extGamma_symm hΓ_symm (c + b) a, add_comm c b, extGamma_symm hΓ_symm c b]
        rw [hweight]; ring
  obtain ⟨dn, hdn_add, hdn_diff⟩ :=
    (exists_isAdditive_leibnizDiff_iff Dn).mpr ⟨hDn_symm, hDn_cocycle, hDn_add⟩
  let dExt : Fin (n + 1) → ℝ → ℝ := Fin.snoc d dn
  have hdExt_cast : ∀ j : Fin n, dExt (Fin.castSucc j) = d j := fun j ↦ by simp [dExt]
  have hdExt_last : dExt (Fin.last n) = dn := by simp [dExt]
  refine ⟨dn, hdn_add, fun k hk1 ↦ ?_⟩
  by_cases hkn : k.1 < n
  · intro x y
    have hk_cast : k = Fin.castSucc ⟨k.1, hkn⟩ := Fin.ext rfl
    change dExt k (x * y) = _
    rw [hk_cast, hdExt_cast ⟨k.1, hkn⟩]
    refine (hd_leib ⟨k.1, hkn⟩ hk1 x y).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i.1, by omega⟩ := Fin.ext rfl
    have hki_eq : (⟨k.1 - i.1, by omega⟩ : Fin (n + 1)) =
        Fin.castSucc ⟨k.1 - i.1, by omega⟩ := Fin.ext rfl
    simp only [Fin.val_castSucc]
    change _ = _ * dExt ⟨i.1, by omega⟩ x * dExt ⟨k.1 - i.1, by omega⟩ y
    rw [hi_eq, hki_eq, hdExt_cast, hdExt_cast]
  · have hkn_val : k.1 = n := by have hk2 := k.2; omega
    have hkn_eq : k = Fin.last n := Fin.ext hkn_val
    subst hkn_eq
    intro x y
    change dExt (Fin.last n) (x * y) =
      ∑ i : Fin (n + 1),
        Γ ⟨((i.1 : ℤ), ((n - i.1 : ℕ) : ℤ)), antidiag_mem_deltaTriangle i.2 le_rfl⟩ *
          dExt ⟨i.1, i.2⟩ x * dExt ⟨n - i.1, by omega⟩ y
    have hsnoc_zero : dExt ⟨0, Nat.zero_lt_succ n⟩ = id := by
      rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = Fin.castSucc ⟨0, hn⟩ from Fin.ext rfl,
        hdExt_cast, hd₀]
    rw [hdExt_last]
    have hdn_xy : dn (x * y) = Dn (x, y) + x * dn y + y * dn x := by
      have h := hdn_diff x y; simp only [smul_eq_mul] at h; linarith
    let term : ℕ → ℝ := fun i ↦
      if hi : i < n + 1 then
        Γ ⟨((i : ℤ), ((n - i : ℕ) : ℤ)), antidiag_mem_deltaTriangle hi le_rfl⟩ *
          dExt ⟨i, hi⟩ x * dExt ⟨n - i, by omega⟩ y
      else 0
    have hsum_fin :
        (∑ i : Fin (n + 1),
          Γ ⟨((i.1 : ℤ), ((n - i.1 : ℕ) : ℤ)), antidiag_mem_deltaTriangle i.2 le_rfl⟩ *
            dExt ⟨i.1, i.2⟩ x * dExt ⟨n - i.1, by omega⟩ y) =
          ∑ i ∈ Finset.range (n + 1), term i := by
      rw [← Fin.sum_univ_eq_sum_range term (n + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [term, i.2, dite_true]
    have hsplit : Finset.range (n + 1) = insert n (insert 0 S) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, hmem_S]; omega
    have hn_not_mem : n ∉ insert 0 S := by simp only [Finset.mem_insert, hmem_S]; omega
    have h0_not_mem : 0 ∉ S := by simp [S]
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    have hterm_n : term n = dn x * y := by
      simp only [term, Nat.lt_succ_self, dite_true, Nat.sub_self, Nat.cast_zero]
      rw [hlast, hdExt_last, hsnoc_zero, id_eq,
        hΓ_bdry.apply_zero_right (natPair_mem_deltaTriangle (by omega : n + 0 ≤ n)), one_mul]
    have hterm_0 : term 0 = x * dn y := by
      simp only [term, Nat.zero_lt_succ, dite_true, Nat.sub_zero, Nat.cast_zero]
      rw [hsnoc_zero, id_eq, hlast, hdExt_last,
        hΓ_bdry.apply_zero_left (natPair_mem_deltaTriangle (by omega : 0 + n ≤ n)), one_mul]
    have hterm_S : ∑ i ∈ S, term i = Dn (x, y) := by
      simp only [Dn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hmem_S] at hi
      have hi_lt : i < n + 1 := by omega
      simp only [term, hi_lt, dite_true]
      have hc1 : dExt ⟨i, hi_lt⟩ = d ⟨i, hi.2⟩ := by
        rw [show (⟨i, hi_lt⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, hi.2⟩ from Fin.ext rfl, hdExt_cast]
      have hc2 : dExt ⟨n - i, by omega⟩ = d ⟨n - i, by omega⟩ := by
        rw [show (⟨n - i, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨n - i, by omega⟩ from
          Fin.ext rfl, hdExt_cast]
      rw [hc1, hc2, extGamma_of_le Γ (by omega : i + (n - i) ≤ n),
        extD_of_lt d hi.2, extD_of_lt d (by omega : n - i < n)]
    rw [hdn_xy, hsum_fin, hsplit, Finset.sum_insert hn_not_mem, Finset.sum_insert h0_not_mem,
      hterm_n, hterm_0, hterm_S]
    ring

end RecursiveSolvability

/-! ### 4. Characterization of nowhere-zero solutions of the cocycle equation on `Δ_n` -/

section CocycleCharacterization

/-- The first coordinate `p.1` of a point `p ∈ deltaTriangle n` lies in `Set.Icc (0 : ℤ) (n : ℤ)`.
-/
theorem fst_mem_Icc_of_mem_deltaTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ deltaTriangle n) :
    p.1 ∈ Set.Icc (0 : ℤ) (n : ℤ) := by
  simp only [mem_deltaTriangle_iff] at hp; exact ⟨hp.1, by omega⟩

/-- The second coordinate `p.2` of a point `p ∈ deltaTriangle n` lies in `Set.Icc (0 : ℤ) (n : ℤ)`.
-/
theorem snd_mem_Icc_of_mem_deltaTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ deltaTriangle n) :
    p.2 ∈ Set.Icc (0 : ℤ) (n : ℤ) := by
  simp only [mem_deltaTriangle_iff] at hp; exact ⟨hp.2.1, by omega⟩

/-- The coordinate sum `p.1 + p.2` of a point `p ∈ deltaTriangle n` lies in
`Set.Icc (0 : ℤ) (n : ℤ)`. -/
theorem add_mem_Icc_of_mem_deltaTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ deltaTriangle n) :
    p.1 + p.2 ∈ Set.Icc (0 : ℤ) (n : ℤ) := by
  simp only [mem_deltaTriangle_iff] at hp; exact ⟨by omega, hp.2.2⟩

/-- Zero lies in `Set.Icc (0 : ℤ) (n : ℤ)` for every `n : ℕ`. -/
theorem zero_mem_Icc_natCast (n : ℕ) : (0 : ℤ) ∈ Set.Icc (0 : ℤ) (n : ℤ) :=
  ⟨le_rfl, Nat.cast_nonneg n⟩

/-- Characterization of nowhere-zero symmetric boundary-one cocycles on `deltaTriangle n`:
`Γ` satisfies `IsDeltaCocycle Γ` if and only if `Γ` is a multiplicative coboundary
`Γ (i, j) = γ (i + j) / (γ i * γ j)` for some nowhere-zero function `γ` on
`Set.Icc (0 : ℤ) (n : ℤ)`. -/
theorem isDeltaCocycle_iff_exists_coboundary {n : ℕ} {Γ : deltaTriangle n → ℝ}
    (hΓ_nz : ∀ p : deltaTriangle n, Γ p ≠ 0)
    (hΓ_symm : IsSymmetricOnDelta Γ) (hΓ_bdry : HasBoundaryOne Γ) :
    IsDeltaCocycle Γ ↔
      ∃ γ : Set.Icc (0 : ℤ) (n : ℤ) → ℝ,
        (∀ k : Set.Icc (0 : ℤ) (n : ℤ), γ k ≠ 0) ∧
          ∀ p : deltaTriangle n,
            Γ p =
              γ ⟨p.1.1 + p.1.2, add_mem_Icc_of_mem_deltaTriangle p.2⟩ /
                (γ ⟨p.1.1, fst_mem_Icc_of_mem_deltaTriangle p.2⟩ *
                  γ ⟨p.1.2, snd_mem_Icc_of_mem_deltaTriangle p.2⟩) := by
  constructor
  · intro hΓ_coc
    have hstep_nz : ∀ ℓ : ℕ, ℓ + 1 ≤ n → extGamma Γ ℓ 1 ≠ 0 := fun ℓ hℓ ↦ by
      rw [extGamma_of_le Γ hℓ]; exact hΓ_nz _
    let γNat : ℕ → ℝ := fun k ↦
      if hk : k ≤ n then ∏ ℓ ∈ Finset.range k, extGamma Γ ℓ 1 else 1
    have hγNat_of_le : ∀ {k : ℕ}, k ≤ n → γNat k = ∏ ℓ ∈ Finset.range k, extGamma Γ ℓ 1 :=
      fun {k} hk ↦ by simp only [γNat, hk, dite_true]
    have hγNat_nz : ∀ {k : ℕ}, k ≤ n → γNat k ≠ 0 := fun {k} hk ↦ by
      rw [hγNat_of_le hk]
      exact Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦
        hstep_nz ℓ (by have := Finset.mem_range.mp hℓ; omega)
    have hprod_rel : ∀ (i j : ℕ), i + j ≤ n →
        extGamma Γ i j * γNat i * γNat j = γNat (i + j) := by
      intro i
      induction i with
      | zero =>
        intro j hj
        rw [zero_add, hγNat_of_le (Nat.zero_le n), Finset.prod_range_zero,
          extGamma_zero_left hΓ_bdry (by omega), one_mul, one_mul]
      | succ i ih =>
        intro j hj
        have h_ih := ih j (by omega)
        have hγ_succ_i : γNat (i + 1) = γNat i * extGamma Γ i 1 := by
          rw [hγNat_of_le (by omega), hγNat_of_le (by omega), Finset.prod_range_succ]
        have hγ_succ_ij : γNat (i + 1 + j) = γNat (i + j) * extGamma Γ (i + j) 1 := by
          rw [show i + 1 + j = (i + j) + 1 by omega, hγNat_of_le (by omega),
            hγNat_of_le (by omega), Finset.prod_range_succ]
        have hcoc : extGamma Γ (i + 1) j * extGamma Γ i 1 =
            extGamma Γ i j * extGamma Γ (i + j) 1 := by
          have hc := extGamma_cocycle hΓ_coc (a := i) (b := 1) (c := j) (by omega)
          have hc' := extGamma_cocycle hΓ_coc (a := i) (b := j) (c := 1) (by omega)
          rw [extGamma_symm hΓ_symm 1 j, add_comm 1 j] at hc
          exact hc.trans (hc'.symm.trans (mul_comm _ _))
        calc
          extGamma Γ (i + 1) j * γNat (i + 1) * γNat j
            = (extGamma Γ (i + 1) j * extGamma Γ i 1) * γNat i * γNat j := by
                rw [hγ_succ_i]; ring
          _ = (extGamma Γ i j * γNat i * γNat j) * extGamma Γ (i + j) 1 := by rw [hcoc]; ring
          _ = γNat (i + j) * extGamma Γ (i + j) 1 := by rw [h_ih]
          _ = γNat (i + 1 + j) := hγ_succ_ij.symm
    let γ : Set.Icc (0 : ℤ) (n : ℤ) → ℝ := fun k ↦ γNat k.1.natAbs
    have hγ_nz : ∀ k : Set.Icc (0 : ℤ) (n : ℤ), γ k ≠ 0 := fun k ↦
      hγNat_nz (by have := k.2.1; have := k.2.2; omega)
    refine ⟨γ, hγ_nz, fun p ↦ ?_⟩
    have hp0 : 0 ≤ p.1.1 := p.2.1
    have hq0 : 0 ≤ p.1.2 := p.2.2.1
    have hpq_le : p.1.1 + p.1.2 ≤ (n : ℤ) := p.2.2.2
    let a := p.1.1.natAbs; let b := p.1.2.natAbs
    have hab_le : a + b ≤ n := by omega
    have hp_eq : p = ⟨((a : ℤ), (b : ℤ)), natPair_mem_deltaTriangle hab_le⟩ :=
      Subtype.ext (Prod.ext (Int.natAbs_of_nonneg hp0).symm (Int.natAbs_of_nonneg hq0).symm)
    have hΓ_eq : Γ p = extGamma Γ a b := by rw [hp_eq, extGamma_of_le Γ hab_le]
    have hγ_sum : γ ⟨p.1.1 + p.1.2, add_mem_Icc_of_mem_deltaTriangle p.2⟩ = γNat (a + b) := by
      change γNat (p.1.1 + p.1.2).natAbs = γNat (a + b)
      rw [Int.natAbs_add_of_nonneg hp0 hq0]
    have hγa_nz : γNat a ≠ 0 := hγNat_nz (by omega)
    have hγb_nz : γNat b ≠ 0 := hγNat_nz (by omega)
    change Γ p = γ ⟨p.1.1 + p.1.2, _⟩ / (γNat a * γNat b)
    rw [hΓ_eq, hγ_sum, eq_div_iff (mul_ne_zero hγa_nz hγb_nz), ← mul_assoc]
    exact hprod_rel a b hab_le
  · rintro ⟨γ, hγ_nz, hΓ_eq⟩
    intro i j k hi hj hk hijk
    rw [hΓ_eq ⟨(i + j, k), cocycle_mem_deltaTriangle_add_left hi hj hk hijk⟩,
      hΓ_eq ⟨(i, j), cocycle_mem_deltaTriangle_fst hi hj hk hijk⟩,
      hΓ_eq ⟨(i, j + k), cocycle_mem_deltaTriangle_add_right hi hj hk hijk⟩,
      hΓ_eq ⟨(j, k), cocycle_mem_deltaTriangle_snd hi hj hk hijk⟩]
    have hsum_assoc :
        (⟨i + j + k, add_mem_Icc_of_mem_deltaTriangle
          (cocycle_mem_deltaTriangle_add_left hi hj hk hijk)⟩ : Set.Icc (0 : ℤ) (n : ℤ)) =
        ⟨i + (j + k), add_mem_Icc_of_mem_deltaTriangle
          (cocycle_mem_deltaTriangle_add_right hi hj hk hijk)⟩ :=
      Subtype.ext (add_assoc i j k)
    let gi := γ ⟨i, ⟨hi, by omega⟩⟩
    let gj := γ ⟨j, ⟨hj, by omega⟩⟩
    let gk := γ ⟨k, ⟨hk, by omega⟩⟩
    let gij := γ ⟨i + j, ⟨by omega, by omega⟩⟩
    let gjk := γ ⟨j + k, ⟨by omega, by omega⟩⟩
    let gijk := γ ⟨i + (j + k), ⟨by omega, by omega⟩⟩
    change (γ ⟨i + j + k, _⟩ / (gij * gk)) * (gij / (gi * gj)) =
      (gijk / (gi * gjk)) * (gjk / (gj * gk))
    rw [hsum_assoc]
    change (gijk / (gij * gk)) * (gij / (gi * gj)) = (gijk / (gi * gjk)) * (gjk / (gj * gk))
    have hgi : gi ≠ 0 := hγ_nz _; have hgj : gj ≠ 0 := hγ_nz _; have hgk : gk ≠ 0 := hγ_nz _
    have hgij : gij ≠ 0 := hγ_nz _; have hgjk : gjk ≠ 0 := hγ_nz _
    field_simp [hgi, hgj, hgk, hgij, hgjk]

end CocycleCharacterization

/-! ### 5. Coboundary recursive solvability and extension of higher-order derivations -/

section CoboundarySolvability

/-- A cast natural number `k ≤ n` belongs to `Set.Icc (0 : ℤ) (n : ℤ)`. -/
theorem natCast_mem_Icc_of_le {n k : ℕ} (hk : k ≤ n) :
    (k : ℤ) ∈ Set.Icc (0 : ℤ) (n : ℤ) :=
  ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk⟩

/-- Recursive additive solvability for coboundary-weighted Leibniz systems: given `1 ≤ n`, a
nowhere-zero sequence `γ : Set.Icc (0 : ℤ) (n : ℤ) → ℝ` with `γ 0 = 1`, and additive functions
`d₀ = id, d₁, …, d_{n - 1}` satisfying
`d_k (x * y) = ∑_{i = 0}^k (γ k / (γ i * γ (k - i))) * d_i x * d_{k - i} y` for `1 ≤ k < n`,
there exists an additive function `dn : ℝ → ℝ` satisfying the same equation at `k = n`. -/
theorem exists_isAdditive_step_of_coboundary {n : ℕ} (hn : 1 ≤ n)
    {γ : Set.Icc (0 : ℤ) (n : ℤ) → ℝ}
    (hγ_nz : ∀ k : Set.Icc (0 : ℤ) (n : ℤ), γ k ≠ 0)
    (hγ₀ : γ ⟨0, zero_mem_Icc_natCast n⟩ = 1)
    {d : Fin n → ℝ → ℝ} (hd₀ : d ⟨0, hn⟩ = id)
    (hd_add : ∀ k : Fin n, 1 ≤ k.1 → IsAdditive (d k))
    (hd_leib : ∀ k : Fin n, 1 ≤ k.1 → ∀ x y : ℝ,
      d k (x * y) =
        ∑ i : Fin (k.1 + 1),
          (γ ⟨(k.1 : ℤ), natCast_mem_Icc_of_le (Nat.le_of_lt k.2)⟩ /
            (γ ⟨(i.1 : ℤ), natCast_mem_Icc_of_le (by omega)⟩ *
              γ ⟨((k.1 - i.1 : ℕ) : ℤ), natCast_mem_Icc_of_le (by omega)⟩)) *
            d ⟨i.1, by omega⟩ x * d ⟨k.1 - i.1, by omega⟩ y) :
    ∃ dn : ℝ → ℝ, IsAdditive dn ∧ ∀ x y : ℝ,
      dn (x * y) =
        ∑ i : Fin (n + 1),
          (γ ⟨(n : ℤ), natCast_mem_Icc_of_le le_rfl⟩ /
            (γ ⟨(i.1 : ℤ), natCast_mem_Icc_of_le (Nat.le_of_lt_succ i.2)⟩ *
              γ ⟨((n - i.1 : ℕ) : ℤ), natCast_mem_Icc_of_le (Nat.sub_le n i.1)⟩)) *
            (Fin.snoc d dn : Fin (n + 1) → ℝ → ℝ) ⟨i.1, i.2⟩ x *
              (Fin.snoc d dn : Fin (n + 1) → ℝ → ℝ) ⟨n - i.1, by omega⟩ y := by
  let Γ : deltaTriangle n → ℝ := fun p ↦
    γ ⟨p.1.1 + p.1.2, add_mem_Icc_of_mem_deltaTriangle p.2⟩ /
      (γ ⟨p.1.1, fst_mem_Icc_of_mem_deltaTriangle p.2⟩ *
        γ ⟨p.1.2, snd_mem_Icc_of_mem_deltaTriangle p.2⟩)
  have hΓ_nz : ∀ p : deltaTriangle n, Γ p ≠ 0 := fun p ↦
    div_ne_zero (hγ_nz _) (mul_ne_zero (hγ_nz _) (hγ_nz _))
  have hΓ_symm : IsSymmetricOnDelta Γ := fun p ↦ by
    simp only [Γ, Prod.fst_swap, Prod.snd_swap]
    have hsum : (⟨p.1.1 + p.1.2, add_mem_Icc_of_mem_deltaTriangle p.2⟩ :
        Set.Icc (0 : ℤ) (n : ℤ)) =
        ⟨p.1.2 + p.1.1, add_mem_Icc_of_mem_deltaTriangle (swap_mem_deltaTriangle p.2)⟩ :=
      Subtype.ext (add_comm _ _)
    rw [hsum, mul_comm (γ ⟨p.1.1, _⟩)]
  have hΓ_bdry : HasBoundaryOne Γ := fun p hp ↦ by
    simp only [Γ]
    rcases mul_eq_zero.mp hp with h1 | h2
    · have hp1 : (⟨p.1.1, fst_mem_Icc_of_mem_deltaTriangle p.2⟩ : Set.Icc (0 : ℤ) (n : ℤ)) =
          ⟨0, zero_mem_Icc_natCast n⟩ := Subtype.ext h1
      have hsum : (⟨p.1.1 + p.1.2, add_mem_Icc_of_mem_deltaTriangle p.2⟩ :
          Set.Icc (0 : ℤ) (n : ℤ)) = ⟨p.1.2, snd_mem_Icc_of_mem_deltaTriangle p.2⟩ := by
        apply Subtype.ext; dsimp only; rw [h1, zero_add]
      rw [hp1, hγ₀, one_mul, hsum, div_self (hγ_nz _)]
    · have hp2 : (⟨p.1.2, snd_mem_Icc_of_mem_deltaTriangle p.2⟩ : Set.Icc (0 : ℤ) (n : ℤ)) =
          ⟨0, zero_mem_Icc_natCast n⟩ := Subtype.ext h2
      have hsum : (⟨p.1.1 + p.1.2, add_mem_Icc_of_mem_deltaTriangle p.2⟩ :
          Set.Icc (0 : ℤ) (n : ℤ)) = ⟨p.1.1, fst_mem_Icc_of_mem_deltaTriangle p.2⟩ := by
        apply Subtype.ext; dsimp only; rw [h2, add_zero]
      rw [hp2, hγ₀, mul_one, hsum, div_self (hγ_nz _)]
  have hΓ_coc : IsDeltaCocycle Γ :=
    (isDeltaCocycle_iff_exists_coboundary hΓ_nz hΓ_symm hΓ_bdry).mpr ⟨γ, hγ_nz, fun _ ↦ rfl⟩
  have hd_leib_Γ : ∀ k : Fin n, 1 ≤ k.1 →
      IsGammaLeibnizAt Γ d k.1 k.2 (Nat.le_of_lt k.2) := fun k hk1 x y ↦ by
    refine (hd_leib k hk1 x y).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hik : i.1 ≤ k.1 := Nat.le_of_lt_succ i.2
    have hsum_k :
        (⟨(i.1 : ℤ) + ((k.1 - i.1 : ℕ) : ℤ),
          add_mem_Icc_of_mem_deltaTriangle
            (antidiag_mem_deltaTriangle i.2 (Nat.le_of_lt k.2))⟩ : Set.Icc (0 : ℤ) (n : ℤ)) =
        ⟨(k.1 : ℤ), natCast_mem_Icc_of_le (Nat.le_of_lt k.2)⟩ := by
      apply Subtype.ext; dsimp only; omega
    simp only [Γ, ← hsum_k]
  obtain ⟨dn, hdn_add, hdn_full⟩ :=
    exists_isAdditive_step_of_isDeltaCocycle hn hΓ_symm hΓ_bdry hΓ_coc hd₀ hd_add hd_leib_Γ
  refine ⟨dn, hdn_add, fun x y ↦ ?_⟩
  have hlast := hdn_full (Fin.last n) (by simp [Fin.val_last, hn]) x y
  have hsnoc_last : (Fin.snoc d dn : Fin (n + 1) → ℝ → ℝ) (Fin.last n) = dn := by simp
  change (Fin.snoc d dn : Fin (n + 1) → ℝ → ℝ) (Fin.last n) (x * y) = _ at hlast
  rw [hsnoc_last] at hlast
  refine hlast.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hin : i.1 ≤ n := Nat.le_of_lt_succ i.2
  have hsum_n :
      (⟨(i.1 : ℤ) + ((n - i.1 : ℕ) : ℤ),
        add_mem_Icc_of_mem_deltaTriangle (antidiag_mem_deltaTriangle i.2 le_rfl)⟩ :
        Set.Icc (0 : ℤ) (n : ℤ)) =
      ⟨(n : ℤ), natCast_mem_Icc_of_le le_rfl⟩ := by
    apply Subtype.ext; dsimp only; omega
  simp only [Fin.val_last, Γ, ← hsum_n]

/-- Every higher-order derivation `d : Fin (n + 1) → ℝ → ℝ` of order `n` extends by an additive
function `dNext : ℝ → ℝ` to a higher-order derivation `Fin.snoc d dNext` of order `n + 1`,
obtained from `exists_isAdditive_step_of_coboundary` by specializing `γ k = k!`. -/
theorem exists_isHigherOrderDerivation_step {n : ℕ} {d : Fin (n + 1) → ℝ → ℝ}
    (hd : IsHigherOrderDerivation n d) :
    ∃ dNext : ℝ → ℝ, IsHigherOrderDerivation (n + 1) (Fin.snoc d dNext) := by
  rcases hd with ⟨hd₀, hd_add, hd_leib⟩
  let γ : Set.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) → ℝ := fun k ↦ (k.1.natAbs.factorial : ℝ)
  have hγ_nz : ∀ k : Set.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ), γ k ≠ 0 := fun k ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchoose_eq : ∀ {m i : ℕ} (hi : i ≤ m) (hm : m ≤ n + 1),
      γ ⟨(m : ℤ), natCast_mem_Icc_of_le hm⟩ /
        (γ ⟨(i : ℤ), natCast_mem_Icc_of_le (hi.trans hm)⟩ *
          γ ⟨((m - i : ℕ) : ℤ), natCast_mem_Icc_of_le ((Nat.sub_le m i).trans hm)⟩) =
        (m.choose i : ℝ) := fun {m i} hi hm ↦ by
    simp only [γ, Int.natAbs_natCast]
    have hfac : m.choose i * (i.factorial * (m - i).factorial) = m.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hi
    have hden_nz : (i.factorial : ℝ) * ((m - i).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [div_eq_iff hden_nz]; exact_mod_cast hfac.symm
  have hd_leib_γ : ∀ k : Fin (n + 1), 1 ≤ k.1 → ∀ x y : ℝ,
      d k (x * y) =
        ∑ i : Fin (k.1 + 1),
          (γ ⟨(k.1 : ℤ), natCast_mem_Icc_of_le (Nat.le_of_lt k.2)⟩ /
            (γ ⟨(i.1 : ℤ), natCast_mem_Icc_of_le (by omega)⟩ *
              γ ⟨((k.1 - i.1 : ℕ) : ℤ), natCast_mem_Icc_of_le (by omega)⟩)) *
            d ⟨i.1, by omega⟩ x * d ⟨k.1 - i.1, by omega⟩ y := fun k hk1 x y ↦
    (hd_leib k hk1 x y).trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [hchoose_eq (Nat.le_of_lt_succ i.2) (Nat.le_of_lt k.2)])
  obtain ⟨dNext, hdNext_add, hdNext_leib⟩ :=
    exists_isAdditive_step_of_coboundary (Nat.le_add_left 1 n) hγ_nz (by simp [γ]) hd₀
      (fun k _ ↦ hd_add k) hd_leib_γ
  let dExt : Fin (n + 2) → ℝ → ℝ := Fin.snoc d dNext
  have hdExt_cast : ∀ j : Fin (n + 1), dExt (Fin.castSucc j) = d j := fun j ↦ by simp [dExt]
  have hdExt_last : dExt (Fin.last (n + 1)) = dNext := by simp [dExt]
  refine ⟨dNext, ?_, ?_, ?_⟩
  · change dExt 0 = id
    rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, hdExt_cast, hd₀]
  · intro k
    by_cases hk : k.1 < n + 1
    · change IsAdditive (dExt k)
      rw [show k = Fin.castSucc ⟨k.1, hk⟩ from Fin.ext rfl, hdExt_cast]
      exact hd_add _
    · have hk_val : k.1 = n + 1 := by have := k.2; omega
      have hk_last : k = Fin.last (n + 1) := Fin.ext hk_val
      change IsAdditive (dExt k)
      rw [hk_last, hdExt_last]; exact hdNext_add
  · intro k hk1 x y
    by_cases hkn : k.1 < n + 1
    · change dExt k (x * y) = _
      rw [show k = Fin.castSucc ⟨k.1, hkn⟩ from Fin.ext rfl, hdExt_cast]
      refine (hd_leib ⟨k.1, hkn⟩ hk1 x y).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨i.1, by omega⟩ := Fin.ext rfl
      have hki_eq : (⟨k.1 - i.1, by omega⟩ : Fin (n + 2)) =
          Fin.castSucc ⟨k.1 - i.1, by omega⟩ := Fin.ext rfl
      simp only [Fin.val_castSucc]
      change _ = _ * dExt ⟨i.1, by omega⟩ x * dExt ⟨k.1 - i.1, by omega⟩ y
      rw [hi_eq, hki_eq, hdExt_cast, hdExt_cast]
    · have hk_val : k.1 = n + 1 := by have := k.2; omega
      have hklast : k = Fin.last (n + 1) := Fin.ext hk_val
      subst hklast
      simp only [Fin.val_last]
      change dExt (Fin.last (n + 1)) (x * y) = _
      rw [hdExt_last]
      exact (hdNext_leib x y).trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [hchoose_eq (Nat.le_of_lt_succ i.2) le_rfl])

end CoboundarySolvability

end Papers.arxiv_1403_3525
