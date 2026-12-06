module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada, Sajad Salami, "On
   $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
   https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_1412_3258.Defs

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_1412_3258.Examples
import Papers.arxiv_1412_3258.MainTheorems
import Papers.arxiv_1412_3258.QuadraticTwist
import Papers.arxiv_1412_3258.RankCriteria
import Papers.arxiv_1412_3258.RankZeroCurves
import Papers.arxiv_1412_3258.ThetaTwoTorsion
import Papers.arxiv_1412_3258.TriangleClassification
import Papers.arxiv_1412_3258.TwoDivisibility
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Counterexamples to Theorem 1.4 (`\label{th3}`) Under Standard Lean Axioms

This module formalizes standard-Lean-axiom refutations of the literal `(2) → (1)` implication in
Theorem 1.4 (`\label{th3}`) of `arXiv:1412.3258v1` in both the acute-angle (`θ ≤ π / 3`) and
obtuse-angle rank-`0` `4`-torsion (`n = 1`) regimes:

1. `exists_counterexample_th3_acute_pi_div_three`: at `(r, s, n, m) = (2, 1, 11, 5)` (`θ = π / 3`),
   both `11` and `55` are `π / 3`-congruent over `ℚ`, yet every `(ℚ(√5), π / 3, 11)`-triangle
   `(U, V, W)` with `U ≤ V` satisfies `W ≤ V`, refuting strict `V < W` in Theorem 1.4(1).
2. `exists_counterexample_th3_obtuse_rank_zero`: at `(r, s, n, m) = (8, -1, 1, 10)` (`s = -1 ≤ 0`,
   `m = 10 ≠ 1 = sqf(144)`), both `1` and `10` are `θ`-congruent over `ℚ`, yet Nagell–Lutz on
   `E_{1,θ}(ℚ)` together with modulo-`7` and modulo-`5` norm-equation obstructions shows that no
   `(ℚ(√10), θ, 1)`-triangle `(U, V, W)` satisfies `W ∉ ℚ ∧ W √10 ∉ ℚ`.

## Main declarations

* `exists_counterexample_th3_acute_pi_div_three`
* `exists_counterexample_th3_obtuse_rank_zero`

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):
* Section 1 & Section 3, `\label{th3}` (lines 182–191, 451–527).

## Formalization notes

* **Literal Theorem 1.4 (`\label{th3}`, lines 182–191) `(2) → (1)` obstruction**:
  when `r ≤ 2s` (e.g., `(r, s, n, m) = (2, 1, 11, 5)`), every ordered triangle satisfies `W ≤ V`
  (`exists_counterexample_th3_acute_pi_div_three`); even for `s ≤ 0`, `(8, -1, 1, 10)` has `1` and
  `10` `θ`-congruent over `ℚ` while `E_{1,θ}(ℚ)` has rank `0` and torsion of order `4` blocking
  `P + σ(P) = R` in `E_{1,θ}(ℚ(√10))` (`exists_counterexample_th3_obtuse_rank_zero`).
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.Nat

open PaperLib.WeierstrassCurve

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Theorem 1.4 (`\label{th3}`) counterexamples under standard Lean axioms -/

section Theorem1_4Counterexamples

/-- **Refutation of literal Theorem 1.4 `(2) → (1)` for acute angles `θ ≤ π / 3`** (proved under
standard Lean axioms): at `(r, s, n, m) = (2, 1, 11, 5)` (`θ = π / 3`, `n ∉ {1, 2, 3, 6}`,
`gcd(5, 11) = 1`, `55 ∉ {2, 3, 6}`, `m = 5 ≠ 1 = sqf(4)`), both `11` and `55` are `π / 3`-congruent
over `ℚ`, yet every `(ℚ(√5), π / 3, 11)`-triangle `(U, V, W)` with `U ≤ V` satisfies `W ≤ V`, so
no triangle satisfies `0 < U ≤ V < W`. -/
theorem exists_counterexample_th3_acute_pi_div_three :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) ∧
        ¬ ∃ U V W : Real.ratSqrtSubfield m,
          0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W :=
  ⟨2, 1, 11, 5, isRationalCosinePair_two_one, by decide,
    le_and_not_lt_of_isThetaTriangle_example42.2.2.1,
    by decide, le_and_not_lt_of_isThetaTriangle_example42.2.1,
    le_and_not_lt_of_isThetaTriangle_example42.2.2.2.1,
    le_and_not_lt_of_isThetaTriangle_example42.2.2.2.2.1,
    le_and_not_lt_of_isThetaTriangle_example42.2.2.2.2.2.1,
    le_and_not_lt_of_isThetaTriangle_example42.2.2.2.2.2.2.1,
    le_and_not_lt_of_isThetaTriangle_example42.2.2.2.2.2.2.2.2⟩

private def hasIntCubicDiv16257024 : ℤ → Bool := fun x ↦
  let v := x * (x + 7) * (x - 9)
  decide (0 ≤ v) && (decide (v = 0) || decide (16257024 % v.toNat = 0))

private lemma check_divisors_3969 :
    ∀ d ∈ ([1, 3, 9, 27, 81, 7, 21, 63, 189, 567, 49, 147, 441, 1323, 3969] : List ℕ),
      ∀ x ∈ ([(d : ℤ), -(d : ℤ), (d : ℤ) - 7, -(d : ℤ) - 7] : List ℤ),
        hasIntCubicDiv16257024 x = true → x ∈ ([-7, -3, 0, 9, 21] : List ℤ) := by
  decide

private lemma dvd_3969_mem_list {d : ℕ} (hd : d ∣ 3969) :
    d ∈ ([1, 3, 9, 27, 81, 7, 21, 63, 189, 567, 49, 147, 441, 1323, 3969] : List ℕ) := by
  rw [show (3969 : ℕ) = 3 ^ 4 * 7 ^ 2 by norm_num] at hd
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd₁
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hd₂
  interval_cases a <;> interval_cases b <;> decide

private lemma dvd_3969_of_dvd_16257024 {k : ℕ} (hk_odd : k % 2 = 1) (hk : k ∣ 16257024) :
    k ∣ 3969 := by
  rw [show (16257024 : ℕ) = 2 ^ 12 * 3969 by norm_num] at hk
  exact ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hk_odd)).pow_right 12).dvd_of_dvd_mul_left hk

private lemma isInteger_of_torsion_eight_neg_one_one {x y : ℚ}
    (hns : (thetaCongruentCurve 8 (-1) 1).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Point.some x y hns)) :
    ∃ x₀ y₀ : ℤ, (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y ∧ (y₀ = 0 ∨ y₀ ^ 2 ∣ 16257024) := by
  let WZ : WeierstrassCurve ℤ := ⟨0, -2, 0, -63, 0⟩
  have : WZ.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have hbc : WZ.baseChange ℚ = thetaCongruentCurve 8 (-1) 1 := by
    rw [thetaCongruentCurve_def]
    ext <;> simp [WZ, WeierstrassCurve.baseChange, WeierstrassCurve.map]; norm_num
  have hΔ : WZ.Δ = 16257024 := by
    have hq : ((WZ.Δ : ℤ) : ℚ) = (16257024 : ℚ) := by
      calc ((WZ.Δ : ℤ) : ℚ) = (WZ.map (Int.castRingHom ℚ)).Δ := (WZ.map_Δ (Int.castRingHom ℚ)).symm
        _ = (thetaCongruentCurve 8 (-1) 1).Δ := by
            change (WZ.baseChange ℚ).Δ = _; rw [hbc]
        _ = 16257024 := by rw [Δ_thetaCongruentCurve]; norm_num
    exact_mod_cast hq
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hbc.symm
  have hnsZ : (WZ.baseChange ℚ).toAffine.Nonsingular x y := hbc.symm ▸ hns
  have heq : e (Point.some x y hns) = Point.some x y hnsZ := by
    refine Point.eq_of_coords (fun h0 ↦ Point.some_ne_zero hns
        (e.injective (h0.trans (map_zero e).symm))) (Point.some_ne_zero hnsZ) ?_ ?_ <;>
      simp [e, AddEquiv.cast_apply, Point.xCoord_cast hbc.symm, Point.yCoord_cast hbc.symm]
  have htorZ : IsOfFinAddOrder (Point.some x y hnsZ) := heq ▸ e.toAddMonoidHom.isOfFinAddOrder htor
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := isInteger_of_torsion hnsZ htorZ
  have hxQ : (x₀ : ℚ) = x := by simpa using hx₀
  have hyQ : (y₀ : ℚ) = y := by simpa using hy₀
  have hdvd := y_eq_zero_or_sq_dvd_Δ_of_torsion hnsZ htorZ hxQ hyQ
  rw [hΔ] at hdvd
  exact ⟨x₀, y₀, hxQ, hyQ, hdvd⟩

private lemma torsion_eight_neg_one_one_xCoord
    {R : (thetaCongruentCurve 8 (-1) 1).toAffine.Point} (hR : IsOfFinAddOrder R) :
    R = 0 ∨ R.xCoord = -7 ∨ R.xCoord = 0 ∨ R.xCoord = 9 ∨ R.xCoord = -3 ∨ R.xCoord = 21 := by
  by_cases hR0 : R = 0
  · exact Or.inl hR0
  right
  obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hR0
  obtain ⟨X, Y, rfl, rfl, hY⟩ := isInteger_of_torsion_eight_neg_one_one hns hR
  rw [Point.xCoord_some]
  have heqQ : ((Y : ℚ) ^ 2) = (X : ℚ) * ((X : ℚ) + 7) * ((X : ℚ) - 9) := by
    have h1 := (equation_thetaCongruentCurve_iff 8 (-1) 1 (X : ℚ) (Y : ℚ)).mp hns.1
    linear_combination h1
  have heqZ : Y ^ 2 = X * (X + 7) * (X - 9) := by exact_mod_cast heqQ
  have hXin : X ∈ ([-7, -3, 0, 9, 21] : List ℤ) := by
    rcases hY with rfl | hY_dvd
    · have h0 : X * (X + 7) * (X - 9) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hX07 | hX9
      · rcases mul_eq_zero.mp hX07 with rfl | hX7
        · simp
        · have : X = -7 := by omega
          simp [this]
      · have : X = 9 := by omega
        simp [this]
    · have hY2_nat : Y.natAbs ^ 2 ∣ 16257024 := by
        exact_mod_cast (show (Y.natAbs ^ 2 : ℤ) ∣ 16257024 from by
          rwa [sq, Int.natAbs_mul_self', ← sq])
      have hhas : hasIntCubicDiv16257024 X = true := by
        have hv : 0 ≤ X * (X + 7) * (X - 9) := by rw [← heqZ]; exact sq_nonneg Y
        have htoNat : (X * (X + 7) * (X - 9)).toNat = Y.natAbs ^ 2 := by
          have hY2 : (Y ^ 2 : ℤ) = ((Y.natAbs ^ 2 : ℕ) : ℤ) := by
            rw [sq, Nat.cast_pow, sq, Int.natAbs_mul_self']
          rw [← heqZ, hY2, Int.toNat_natCast]
        simp only [hasIntCubicDiv16257024, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨hv, ?_⟩
        by_cases hv0 : X * (X + 7) * (X - 9) = 0
        · exact Or.inl hv0
        · right; exact Nat.mod_eq_zero_of_dvd (htoNat ▸ hY2_nat)
      by_cases hX0 : X = 0
      · subst hX0; simp
      by_cases hX7 : X + 7 = 0
      · have : X = -7 := by omega
        simp [this]
      rcases Int.emod_two_eq_zero_or_one X with hX_even | hX_odd
      · have hdvd_Y : (X + 7).natAbs ∣ Y.natAbs ^ 2 := by
          exact_mod_cast (show ((X + 7).natAbs : ℤ) ∣ (Y.natAbs ^ 2 : ℤ) from by
            rw [sq, Int.natAbs_mul_self', ← sq, heqZ]
            exact Int.natAbs_dvd.mpr ⟨X * (X - 9), by ring⟩)
        have hodd : (X + 7).natAbs % 2 = 1 := by omega
        have hd_mem := dvd_3969_mem_list
          (dvd_3969_of_dvd_16257024 hodd (dvd_trans hdvd_Y hY2_nat))
        have hX_mem : X ∈ ([((X + 7).natAbs : ℤ), -((X + 7).natAbs : ℤ),
            ((X + 7).natAbs : ℤ) - 7, -((X + 7).natAbs : ℤ) - 7] : List ℤ) := by
          rcases Int.natAbs_eq (X + 7) with h | h
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
              (Or.inl (by omega))))))
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
              (Or.inr (List.mem_singleton.mpr (by omega)))))))
        exact check_divisors_3969 _ hd_mem X hX_mem hhas
      · have hdvd_Y : X.natAbs ∣ Y.natAbs ^ 2 := by
          exact_mod_cast (show (X.natAbs : ℤ) ∣ (Y.natAbs ^ 2 : ℤ) from by
            rw [sq, Int.natAbs_mul_self', ← sq, heqZ]
            exact Int.natAbs_dvd.mpr ⟨(X + 7) * (X - 9), by ring⟩)
        have hodd : X.natAbs % 2 = 1 := by omega
        have hd_mem := dvd_3969_mem_list
          (dvd_3969_of_dvd_16257024 hodd (dvd_trans hdvd_Y hY2_nat))
        have hX_mem : X ∈ ([(X.natAbs : ℤ), -(X.natAbs : ℤ),
            (X.natAbs : ℤ) - 7, -(X.natAbs : ℤ) - 7] : List ℤ) := by
          rcases Int.natAbs_eq X with h | h
          · exact List.mem_cons.mpr (Or.inl h)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))
        exact check_divisors_3969 _ hd_mem X hX_mem hhas
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hXin
  rcases hXin with rfl | rfl | rfl | rfl | rfl
  · left; norm_num
  · right; right; right; left; norm_num
  · right; left; norm_num
  · right; right; left; norm_num
  · right; right; right; right; norm_num

private lemma not_galois_norm_sq_seven_ten {a b c : ℤ} (hcop : IsCoprime a b)
    (heq : 28 * (a ^ 2 - 10 * b ^ 2) = c ^ 2) : False := by
  have hc_even : (2 : ℤ) ∣ c := Int.Prime.dvd_pow' Nat.prime_two
    (⟨14 * (a ^ 2 - 10 * b ^ 2), by rw [← heq]; ring⟩ : (2 : ℤ) ∣ c ^ 2)
  obtain ⟨c₁, rfl⟩ := hc_even
  have hc2 : (2 * c₁) ^ 2 = 4 * c₁ ^ 2 := by ring
  have heq1 : 7 * (a ^ 2 - 10 * b ^ 2) = c₁ ^ 2 := by linarith
  have hc₁_div7 : (7 : ℤ) ∣ c₁ := Int.Prime.dvd_pow' (by decide : Nat.Prime 7)
    (⟨a ^ 2 - 10 * b ^ 2, by rw [← heq1]⟩ : (7 : ℤ) ∣ c₁ ^ 2)
  obtain ⟨c₂, rfl⟩ := hc₁_div7
  have hc7 : (7 * c₂) ^ 2 = 49 * c₂ ^ 2 := by ring
  have heq2 : a ^ 2 - 10 * b ^ 2 = 7 * c₂ ^ 2 := by linarith
  have hmod : (a : ZMod 7) ^ 2 - 10 * (b : ZMod 7) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod 7) heq2
    push_cast at h
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [h, h7, zero_mul]
  have hz7 : ∀ x y : ZMod 7, x ^ 2 - 10 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha0, hb0⟩ := hz7 _ _ hmod
  have ha7 : (7 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha0
  have hb7 : (7 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp hb0
  obtain ⟨u, v, huv⟩ := hcop
  have h71 : (7 : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right ha7 u) (dvd_mul_of_dvd_right hb7 v)
  omega

private lemma not_galois_norm_sq_neg_three_ten {a b c : ℤ} (hcop : IsCoprime a b)
    (heq : -3 * (a ^ 2 - 10 * b ^ 2) = c ^ 2) : False := by
  have hmod : (-3 : ZMod 5) * (a : ZMod 5) ^ 2 = (c : ZMod 5) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod 5) heq
    push_cast at h
    have h10 : (10 : ZMod 5) = 0 := by decide
    rw [h10, zero_mul, sub_zero] at h
    exact h
  have hz5 : ∀ x y : ZMod 5, (-3 : ZMod 5) * x ^ 2 = y ^ 2 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha0, hc0⟩ := hz5 _ _ hmod
  obtain ⟨a₁, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha0
  obtain ⟨c₁, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 5).mp hc0
  have heq1 : 6 * b ^ 2 = 5 * c₁ ^ 2 + 15 * a₁ ^ 2 := by
    have hmul : 5 * (6 * b ^ 2) = 5 * (5 * c₁ ^ 2 + 15 * a₁ ^ 2) := by
      ring_nf at heq ⊢; linarith
    omega
  have hmodb : (6 : ZMod 5) * (b : ZMod 5) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod 5) heq1
    push_cast at h
    have h5 : (5 : ZMod 5) = 0 := by decide
    have h15 : (15 : ZMod 5) = 0 := by decide
    rw [h, h5, h15, zero_mul, zero_mul, add_zero]
  have hzb : ∀ y : ZMod 5, (6 : ZMod 5) * y ^ 2 = 0 → y = 0 := by decide
  have hb0 := hzb _ hmodb
  have ha5 : (5 : ℤ) ∣ 5 * a₁ := dvd_mul_right 5 a₁
  have hb5 : (5 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb0
  obtain ⟨u, v, huv⟩ := hcop
  have h51 : (5 : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right ha5 u) (dvd_mul_of_dvd_right hb5 v)
  omega

private lemma norm_mul_sub_ratSqrtSubfield_ten {x : Real.ratSqrtSubfield 10} (α₀ : ℚ)
    (hx_ne : x ≠ (α₀ : Real.ratSqrtSubfield 10)) (hd : ¬ IsSquare (10 : ℕ)) :
    ∃ a b : ℤ, ∃ q₀ : ℚ, q₀ ≠ 0 ∧ IsCoprime a b ∧
      (x - (α₀ : Real.ratSqrtSubfield 10)) *
          (ratSqrtConjAlgEquiv hd x - (α₀ : Real.ratSqrtSubfield 10)) =
        (q₀ : Real.ratSqrtSubfield 10) ^ 2 *
          ((a ^ 2 - 10 * b ^ 2 : ℤ) : Real.ratSqrtSubfield 10) := by
  let K := Real.ratSqrtSubfield 10
  obtain ⟨aQ, bQ, hdecomp⟩ := exists_rat_decomp_ratSqrtSubfield (x - (α₀ : K))
  set D : ℕ := aQ.den * bQ.den
  have hD_pos : 0 < D := Nat.mul_pos aQ.den_pos bQ.den_pos
  let A : ℤ := aQ.num * (bQ.den : ℤ)
  let B : ℤ := bQ.num * (aQ.den : ℤ)
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have haQ0 : aQ = 0 := by
      have ha_num : aQ.num = 0 :=
        mul_right_cancel₀ (Int.natCast_ne_zero.mpr bQ.den_pos.ne') (by simpa [A] using hboth.1)
      exact Rat.num_eq_zero.mp ha_num
    have hbQ0 : bQ = 0 := by
      have hb_num : bQ.num = 0 :=
        mul_right_cancel₀ (Int.natCast_ne_zero.mpr aQ.den_pos.ne') (by simpa [B] using hboth.2)
      exact Rat.num_eq_zero.mp hb_num
    apply hx_ne
    rw [← sub_eq_zero, hdecomp, haQ0, hbQ0, Rat.cast_zero, zero_mul, add_zero]
  have hAB_K : x - (α₀ : K) =
      (((A : K) + (B : K) * ratSqrtGen 10) / (D : K)) := by
    have haK : (aQ : K) = (A : K) / (D : K) := by
      have hQ : aQ = (A : ℚ) / (D : ℚ) := by
        dsimp [A, D]; push_cast
        rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr bQ.den_pos.ne')]
        exact (Rat.num_div_den aQ).symm
      exact_mod_cast hQ
    have hbK : (bQ : K) = (B : K) / (D : K) := by
      have hQ : bQ = (B : ℚ) / (D : ℚ) := by
        dsimp [B, D]; push_cast
        rw [mul_comm (aQ.den : ℚ) (bQ.den : ℚ),
          mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr aQ.den_pos.ne')]
        exact (Rat.num_div_den bQ).symm
      exact_mod_cast hQ
    rw [hdecomp, haK, hbK]; ring
  set g : ℕ := A.natAbs.gcd B.natAbs
  have hg_pos : 0 < g := by
    rcases hAB_ne with hA | hB
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hA)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hB)
  let a : ℤ := A / (g : ℤ)
  let b : ℤ := B / (g : ℤ)
  have hA_eq : A = (g : ℤ) * a := by
    refine (Int.mul_ediv_cancel' ?_).symm
    exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hB_eq : B = (g : ℤ) * b := by
    refine (Int.mul_ediv_cancel' ?_).symm
    exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hcop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hcop_nat := Nat.coprime_div_gcd_div_gcd hg_pos
    have ha_nat : a.natAbs = A.natAbs / g := by
      apply mul_right_cancel₀ hg_pos.ne'
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), ← Int.natAbs_natCast g, ← Int.natAbs_mul,
        mul_comm, ← hA_eq]
    have hb_nat : b.natAbs = B.natAbs / g := by
      apply mul_right_cancel₀ hg_pos.ne'
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), ← Int.natAbs_natCast g, ← Int.natAbs_mul,
        mul_comm, ← hB_eq]
    dsimp [Int.gcd]
    rw [ha_nat, hb_nat]
    exact hcop_nat.gcd_eq_one
  refine ⟨a, b, (g : ℚ) / (D : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr hg_pos.ne')
    (Nat.cast_ne_zero.mpr hD_pos.ne'), hcop, ?_⟩
  have hpos_K : x - (α₀ : K) =
      (((g : ℚ) / (D : ℚ) : ℚ) : K) * ((a : K) + (b : K) * ratSqrtGen 10) := by
    rw [hAB_K, hA_eq, hB_eq]; push_cast; ring
  have hneg_K : ratSqrtConjAlgEquiv hd x - (α₀ : K) =
      (((g : ℚ) / (D : ℚ) : ℚ) : K) * ((a : K) - (b : K) * ratSqrtGen 10) := by
    have hcon := congrArg (ratSqrtConjAlgEquiv hd) hpos_K
    simp only [map_sub, map_ratCast, map_mul, map_add, map_intCast,
      ratSqrtConjAlgEquiv_ratSqrtGen hd] at hcon
    convert hcon using 1; ring
  rw [hpos_K, hneg_K]
  calc (((g : ℚ) / (D : ℚ) : ℚ) : K) * ((a : K) + (b : K) * ratSqrtGen 10) *
        ((((g : ℚ) / (D : ℚ) : ℚ) : K) * ((a : K) - (b : K) * ratSqrtGen 10))
    _ = (((g : ℚ) / (D : ℚ) : ℚ) : K) ^ 2 *
          ((a : K) ^ 2 - (b : K) ^ 2 * (ratSqrtGen 10) ^ 2) := by ring
    _ = (((g : ℚ) / (D : ℚ) : ℚ) : K) ^ 2 * ((a ^ 2 - 10 * b ^ 2 : ℤ) : K) := by
        rw [ratSqrtGen_sq]; push_cast; ring

private lemma not_galois_sum_order_four_ten
    {R : (thetaCongruentCurve 8 (-1) 1).toAffine.Point}
    (hRx : R.xCoord = 21 ∨ R.xCoord = -3)
    {P : ((thetaCongruentCurve 8 (-1) 1).baseChange (Real.ratSqrtSubfield 10)).toAffine.Point}
    (hP_gt : 9 < P.xCoord) (hPx_ne : P.xCoord ≠
      (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1)
        (ratSqrtConjAlgEquiv (not_isSquare_of_one_lt_of_squarefree (by decide : 1 < 10)
          (Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree,
            (by decide : Nat.Prime 5).squarefree⟩))) P).xCoord)
    (hsum : P + galoisPointEquiv (thetaCongruentCurve 8 (-1) 1)
        (ratSqrtConjAlgEquiv (not_isSquare_of_one_lt_of_squarefree (by decide : 1 < 10)
          (Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree,
            (by decide : Nat.Prime 5).squarefree⟩))) P =
      ratToQuadPointHom (thetaCongruentCurve 8 (-1) 1) 10 R) : False := by
  have hsq10 : Squarefree (10 : ℕ) := Nat.squarefree_mul_iff.mpr
    ⟨by decide, Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hd := not_isSquare_of_one_lt_of_squarefree (by decide : 1 < 10) hsq10
  let K := Real.ratSqrtSubfield 10
  let σ := ratSqrtConjAlgEquiv hd
  change P.xCoord ≠ (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P).xCoord at hPx_ne
  change P + galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P =
    ratToQuadPointHom (thetaCongruentCurve 8 (-1) 1) 10 R at hsum
  let e := splitEquivTheta (F := K) 8 (-1) 1
  let α₁ : K := -(((8 : ℤ) : K) + ((-1 : ℤ) : K)) * ((1 : ℕ) : K)
  let α₃ : K := (((8 : ℤ) : K) - ((-1 : ℤ) : K)) * ((1 : ℕ) : K)
  have hP_ne0 : P ≠ 0 := by
    intro h0; rw [h0, Point.xCoord_zero] at hP_gt; norm_num at hP_gt
  have hσP_ne0 : galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P ≠ 0 :=
    fun h0 ↦ hP_ne0 ((galoisPointEquiv _ σ).injective (h0.trans (map_zero _).symm))
  have heP_ne0 : e P ≠ 0 := fun h0 ↦ hP_ne0 (e.injective (h0.trans (map_zero e).symm))
  have heσP_ne0 : e (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P) ≠ 0 :=
    fun h0 ↦ hσP_ne0 (e.injective (h0.trans (map_zero e).symm))
  have hns₁ := Point.nonsingular_coords heP_ne0
  have hns₂ := Point.nonsingular_coords heσP_ne0
  have hx₁₂ : (e P).xCoord ≠ (e (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P)).xCoord := by
    dsimp [e]; rw [xCoord_splitEquivTheta, xCoord_splitEquivTheta]; exact hPx_ne
  set ℓ := (splitCubic α₁ 0 α₃).toAffine.slope
    (e P).xCoord (e (galoisPointEquiv _ σ P)).xCoord
    (e P).yCoord (e (galoisPointEquiv _ σ P)).yCoord
  have hℓ_def : ℓ = (P.yCoord - σ P.yCoord) / (P.xCoord - σ P.xCoord) := by
    dsimp [ℓ]; rw [Affine.slope_of_X_ne hx₁₂]
    dsimp [e]
    rw [xCoord_splitEquivTheta, xCoord_splitEquivTheta, yCoord_splitEquivTheta,
      yCoord_splitEquivTheta, xCoord_galoisPointEquiv, yCoord_galoisPointEquiv]
  have hdx : P.xCoord - σ P.xCoord ≠ 0 :=
    sub_ne_zero.mpr (by
      rw [← xCoord_galoisPointEquiv (E := thetaCongruentCurve 8 (-1) 1) (σ := σ) (P := P)]
      exact hPx_ne)
  have hℓ_mul : ℓ * (P.xCoord - σ P.xCoord) = P.yCoord - σ P.yCoord := by
    rw [hℓ_def, div_mul_cancel₀ _ hdx]
  have hσℓ : σ ℓ = ℓ := by
    rw [hℓ_def, map_div₀, map_sub, map_sub, ratSqrtConjAlgEquiv_apply_apply,
      ratSqrtConjAlgEquiv_apply_apply]
    have hden_neg_ne : σ P.xCoord - P.xCoord ≠ 0 := by
      intro h; apply hdx; linear_combination -h
    rw [div_eq_div_iff hden_neg_ne hdx]
    ring
  have haddX : (splitCubic α₁ 0 α₃).toAffine.addX
      (e P).xCoord (e (galoisPointEquiv _ σ P)).xCoord ℓ = ((R.xCoord : ℚ) : K) := by
    have hadd := Point.add_of_X_ne (h₁ := hns₁) (h₂ := hns₂) hx₁₂
    rw [Point.some_coords heP_ne0, Point.some_coords heσP_ne0] at hadd
    have hx_eq := congrArg (fun Q ↦ (e Q).xCoord) hsum
    rw [map_add, hadd, Point.xCoord_some] at hx_eq
    have haddX_eq : (splitCubic α₁ 0 α₃).toAffine.addX
        (e P).xCoord (e (galoisPointEquiv _ σ P)).xCoord ℓ =
        (e (ratToQuadPointHom (thetaCongruentCurve 8 (-1) 1) 10 R)).xCoord := hx_eq
    rw [haddX_eq]; dsimp [e]
    rw [xCoord_splitEquivTheta, xCoord_ratToQuadPointHom]; rfl
  have hcol_rat : ∀ (α₀ : ℚ), ((α₀ : K) ∈ ({(-7 : K), 0, 9} : Set K)) →
      ∃ q : ℚ, (P.xCoord - (α₀ : K)) * (σ P.xCoord - (α₀ : K)) *
        (((R.xCoord : ℚ) : K) - (α₀ : K)) = (q : K) ^ 2 := by
    intro α₀ hα₀
    have hα_mem : (α₀ : K) ∈ ({α₁, (0 : K), α₃} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα₀ ⊢
      rcases hα₀ with h | h | h
      · left; rw [h]; dsimp [α₁]; norm_num
      · right; left; exact h
      · right; right; rw [h]; dsimp [α₃]; norm_num
    have hid := mul_sub_addX_eq_sq_splitCubicCurve hns₁ hns₂ hx₁₂ hα_mem
    dsimp only at hid
    rw [haddX] at hid
    change ((e P).xCoord - (α₀ : K)) *
        ((e (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P)).xCoord - (α₀ : K)) *
        (((R.xCoord : ℚ) : K) - (α₀ : K)) =
      (ℓ * ((α₀ : K) - (e P).xCoord) + (e P).yCoord) ^ 2 at hid
    have heq_s : (e P).xCoord = P.xCoord ∧ (e P).yCoord = P.yCoord ∧
        (e (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P)).xCoord = σ P.xCoord := by
      dsimp [e]
      exact ⟨xCoord_splitEquivTheta _ _ _ _, yCoord_splitEquivTheta _ _ _ _,
        (xCoord_splitEquivTheta _ _ _ _).trans (xCoord_galoisPointEquiv _ _ _)⟩
    rw [heq_s.1, heq_s.2.1, heq_s.2.2] at hid
    have hfix : σ (ℓ * ((α₀ : K) - P.xCoord) + P.yCoord) =
        ℓ * ((α₀ : K) - P.xCoord) + P.yCoord := by
      rw [map_add, map_mul, map_sub, map_ratCast, hσℓ]
      linear_combination hℓ_mul
    obtain ⟨q, hq⟩ := (ratSqrtConjAlgEquiv_eq_self_iff hd _).mp hfix
    have hq' : (q : K) = ℓ * ((α₀ : K) - P.xCoord) + P.yCoord := by exact_mod_cast hq
    exact ⟨q, by rw [hid, ← hq']⟩
  have hsqZ_of : ∀ (α₀ : ℚ) (αZ : ℤ), (α₀ = αZ) → P.xCoord ≠ (α₀ : K) →
      ((α₀ : K) ∈ ({(-7 : K), 0, 9} : Set K)) →
      ∃ a b c : ℤ, IsCoprime a b ∧
        ((if R.xCoord = 21 then (21 : ℤ) else -3) - αZ) * (a ^ 2 - 10 * b ^ 2) = c ^ 2 := by
    intro α₀ αZ rfl hx_ne hα
    obtain ⟨q, hq⟩ := hcol_rat αZ hα
    obtain ⟨a, b, q₀, hq₀, hcop, hnorm⟩ := norm_mul_sub_ratSqrtSubfield_ten (αZ : ℚ) hx_ne hd
    rw [hnorm] at hq
    have hQ : (q₀ : ℚ) ^ 2 *
        ((((if R.xCoord = 21 then (21 : ℤ) else -3) - αZ) * (a ^ 2 - 10 * b ^ 2) : ℤ) : ℚ) =
        q ^ 2 := by
      have hK : ((q₀ : ℚ) ^ 2 *
          ((((if R.xCoord = 21 then (21 : ℤ) else -3) - αZ) *
            (a ^ 2 - 10 * b ^ 2) : ℤ) : ℚ) : K) = (q ^ 2 : K) := by
        have hq' := hq
        push_cast at hq'
        push_cast
        rcases hRx with h21 | hm3
        · simp only [h21, ↓reduceIte] at hq' ⊢; push_cast; linear_combination hq'
        · simp only [hm3] at hq' ⊢
          rw [ite_eq_right (by norm_num : (-3 : ℚ) ≠ 21)]
          push_cast; linear_combination hq'
      exact_mod_cast hK
    have hsqQ : IsSquare
        ((((if R.xCoord = 21 then (21 : ℤ) else -3) - αZ) * (a ^ 2 - 10 * b ^ 2) : ℤ) : ℚ) :=
      ⟨q / q₀, by symm; rw [← sq, div_pow, div_eq_iff (pow_ne_zero 2 hq₀)]; linear_combination -hQ⟩
    obtain ⟨c, hc⟩ := Rat.isSquare_intCast_iff.mp hsqQ
    exact ⟨a, b, c, hcop, by rw [hc, ← sq]⟩
  rcases hRx with h21 | hm3
  · obtain ⟨a, b, c, hcop, heq⟩ :=
      hsqZ_of (-7 : ℚ) (-7) rfl (by intro h; rw [h] at hP_gt; norm_num at hP_gt) (by simp)
    simp only [h21, ↓reduceIte] at heq
    exact not_galois_norm_sq_seven_ten hcop (by rw [← heq]; ring)
  · obtain ⟨a, b, c, hcop, heq⟩ :=
      hsqZ_of (0 : ℚ) 0 rfl (by intro h; rw [h] at hP_gt; norm_num at hP_gt) (by simp)
    have hne : R.xCoord ≠ 21 := by rw [hm3]; norm_num
    simp only [hne, ↓reduceIte] at heq
    exact not_galois_norm_sq_neg_three_ten hcop (by rw [← heq]; ring)

/-- **Refutation of literal Theorem 1.4 `(2) → (1)` for obtuse angles `s ≤ 0` and `n = 1` with
rank-`0` `4`-torsion** (proved under standard Lean axioms): at `(r, s, n, m) = (8, -1, 1, 10)`,
`s = -1 ≤ 0`, `m = 10 ≠ 1 = sqf(144)`, `gcd(10, 1) = 1`, `10 ∉ {2, 3, 6}`, `1` is `θ`-congruent
over `ℚ` via `(4, 4, 6)`, and `10` is `θ`-congruent over `ℚ` via `(5, 32, 33)`, yet **no**
`(ℚ(√10), θ, 1)`-triangle `(U, V, W)` satisfies `W ∉ ℚ ∧ W √10 ∉ ℚ` (even without `U ≤ V < W`).
-/
theorem exists_counterexample_th3_obtuse_rank_zero :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ s ≤ 0 ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        m ≠ sqfreeCore (2 * r * (r - s)).toNat ∧
        IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) ∧
        ¬ ∃ U V W : Real.ratSqrtSubfield m,
          IsThetaTriangle r s n U V W ∧
            W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
            W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  have hrs : IsRationalCosinePair 8 (-1) :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨0, -1, by norm_num⟩⟩
  have hsq10 : Squarefree (10 : ℕ) := Nat.squarefree_mul_iff.mpr
    ⟨by decide, Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hm_ne : (10 : ℕ) ≠ sqfreeCore (2 * (8 : ℤ) * (8 - (-1))).toNat := by
    have hcore : sqfreeCore (2 * (8 : ℤ) * (8 - (-1))).toNat = 1 :=
      sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 12) (by decide) (by norm_num)
    omega
  have h1 : IsThetaCongruentOver ℚ 8 (-1) 1 :=
    isThetaCongruentOver_iff.mpr ⟨by decide, 4, 4, 6, isThetaTriangle_iff.mpr (by norm_num)⟩
  have h10 : IsThetaCongruentOver ℚ 8 (-1) (10 * 1) :=
    isThetaCongruentOver_iff.mpr ⟨by decide, 5, 32, 33, isThetaTriangle_iff.mpr (by norm_num)⟩
  refine ⟨8, -1, 1, 10, hrs, by decide, by decide, squarefree_one, by decide, hsq10,
    by decide, by decide, hm_ne, h1, h10, ?_⟩
  rintro ⟨U, V, W, hT, hW_rat, hW_surd⟩
  let K := Real.ratSqrtSubfield 10
  have hd := not_isSquare_of_one_lt_of_squarefree (by decide : 1 < 10) hsq10
  let σ := ratSqrtConjAlgEquiv hd
  have hσ := zpowers_ratSqrtConjAlgEquiv_eq_top hd
  have hσ_ne := ratSqrtConjAlgEquiv_ne_refl hd
  let P := thetaTriangleLift hrs hT
  have hP_gt : (9 : K) < P.xCoord := by
    have h9 : (9 : K) = (((8 : ℤ) : K) - ((-1 : ℤ) : K)) * ((1 : ℕ) : K) := by norm_num
    rw [h9]
    exact sub_lt_xCoord_thetaTriangleLift hrs hT
  have h2P_x : (2 • P).xCoord = W ^ 2 / 4 := xCoord_two_nsmul_thetaTriangleLift_ratSqrt hrs hT
  have h2P_ne : 2 • P ≠ 0 := two_nsmul_thetaTriangleLift_ne_zero_ratSqrt hrs hT
  have hx_not : (2 • P).xCoord ∉ Set.range (algebraMap ℚ K) := by
    rw [h2P_x]
    rintro ⟨q, hq⟩
    have hW2 : W ^ 2 ∈ Set.range (algebraMap ℚ K) := by
      refine ⟨4 * q, ?_⟩
      change (algebraMap ℚ K) (4 * q) = W ^ 2
      rw [map_mul, map_ofNat, hq]; ring
    rcases mem_range_or_mul_ratSqrtGen_mem_range_of_sq_mem_range hd hW2 with hW1 | hW2'
    · exact hW_rat hW1
    · exact hW_surd hW2'
  have hfix : galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ
      (P + galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P) =
      P + galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P := by
    rw [map_add, galoisPointEquiv_apply_apply, add_comm]
  have hmem : P + galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P ∈
      Set.range (ratToQuadPointHom (thetaCongruentCurve 8 (-1) 1) 10) := by
    rw [range_ratToQuadPointHom (thetaCongruentCurve 8 (-1) 1) hd hσ_ne]
    exact hfix
  obtain ⟨R, hR_eq⟩ := hmem
  have : (thetaCongruentCurve 8 (-1) 1).IsElliptic :=
    isElliptic_thetaCongruentCurve hrs (by decide)
  have hR_tor : IsOfFinAddOrder R :=
    isOfFinAddOrder_of_finrank_eq_zero finrank_thetaCongruentCurve_eight_neg_one_one R
  have h2R_zero_elim : 2 • R = 0 → False := fun h2R0 ↦ by
    have hplus : 2 • (P + galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P) = 0 := by
      rw [← hR_eq, ← map_nsmul, h2R0, map_zero]
    exact ((xCoord_not_mem_rat_iff_galois_two_nsmul_ne_zero (by decide) hsq10 hσ P).mp
      ⟨h2P_ne, hx_not⟩).1 hplus
  have h2R_zero_of_y : ∀ x y (hns : (thetaCongruentCurve 8 (-1) 1).toAffine.Nonsingular x y),
      Point.some x y hns = R → y = 0 → False := fun x y hns hPt hy0 ↦ by
    apply h2R_zero_elim
    rw [← hPt, two_nsmul, Point.add_self_of_Y_eq]
    simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, hy0]
  have hPx_ne_of : R ≠ 0 →
      P.xCoord ≠ (galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P).xCoord := by
    intro hR0 hxc
    have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Point.xCoord_zero] at hP_gt; norm_num at hP_gt
    have hσP0 : galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P ≠ 0 :=
      fun h0 ↦ hP0 ((galoisPointEquiv _ σ).injective (h0.trans (map_zero _).symm))
    rcases Point.eq_or_eq_neg_of_xCoord_eq hσP0 hP0 hxc.symm with heq | hneg
    · have hminus : 2 • (P - galoisPointEquiv (thetaCongruentCurve 8 (-1) 1) σ P) = 0 := by
        rw [heq, sub_self, nsmul_zero]
      exact ((xCoord_not_mem_rat_iff_galois_two_nsmul_ne_zero (by decide) hsq10 hσ P).mp
        ⟨h2P_ne, hx_not⟩).2 hminus
    · rw [hneg, add_neg_cancel] at hR_eq
      exact hR0 (ratToQuadPointHom_injective _ 10 (hR_eq.trans (map_zero _).symm))
  rcases torsion_eight_neg_one_one_xCoord hR_tor with
    rfl | hRx | hRx | hRx | hRx | hRx
  · exact h2R_zero_elim (nsmul_zero 2)
  · have hR0 : R ≠ 0 := by
      intro h0; rw [h0, Point.xCoord_zero] at hRx; norm_num at hRx
    obtain ⟨x, y, hns, hPt⟩ := Point.exists_eq_some_of_ne_zero hR0
    have hy0 : y = 0 := by
      have heq := (equation_thetaCongruentCurve_iff 8 (-1) 1 x y).mp hns.1
      have hx : x = -7 := by rw [hPt, Point.xCoord_some] at hRx; exact hRx
      rw [hx] at heq; norm_num at heq; exact heq
    exact h2R_zero_of_y x y hns hPt.symm hy0
  · have hR0 : R ≠ 0 := fun h0 ↦ h2R_zero_elim (by rw [h0, nsmul_zero])
    obtain ⟨x, y, hns, hPt⟩ := Point.exists_eq_some_of_ne_zero hR0
    have hy0 : y = 0 := by
      have heq := (equation_thetaCongruentCurve_iff 8 (-1) 1 x y).mp hns.1
      have hx : x = 0 := by rw [hPt, Point.xCoord_some] at hRx; exact hRx
      rw [hx] at heq; norm_num at heq; exact heq
    exact h2R_zero_of_y x y hns hPt.symm hy0
  · have hR0 : R ≠ 0 := by
      intro h0; rw [h0, Point.xCoord_zero] at hRx; norm_num at hRx
    obtain ⟨x, y, hns, hPt⟩ := Point.exists_eq_some_of_ne_zero hR0
    have hy0 : y = 0 := by
      have heq := (equation_thetaCongruentCurve_iff 8 (-1) 1 x y).mp hns.1
      have hx : x = 9 := by rw [hPt, Point.xCoord_some] at hRx; exact hRx
      rw [hx] at heq; norm_num at heq; exact heq
    exact h2R_zero_of_y x y hns hPt.symm hy0
  · have hR0 : R ≠ 0 := by
      intro h0; rw [h0, Point.xCoord_zero] at hRx; norm_num at hRx
    exact not_galois_sum_order_four_ten (Or.inr hRx) hP_gt (hPx_ne_of hR0) hR_eq.symm
  · have hR0 : R ≠ 0 := by
      intro h0; rw [h0, Point.xCoord_zero] at hRx; norm_num at hRx
    exact not_galois_sum_order_four_ten (Or.inl hRx) hP_gt (hPx_ne_of hR0) hR_eq.symm

end Theorem1_4Counterexamples

end Papers.arxiv_1412_3258

end
