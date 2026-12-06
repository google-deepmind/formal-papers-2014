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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_1412_3258.Defs
public import Papers.arxiv_1412_3258.QuadraticTwist

import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Papers.arxiv_1412_3258.Examples
import Papers.arxiv_1412_3258.FujiwaraTorsion
import Papers.arxiv_1412_3258.QuadraticTorsion
import Papers.arxiv_1412_3258.RankZeroCurves
import Papers.arxiv_1412_3258.ThetaTwoTorsion
import Papers.arxiv_1412_3258.TriangleClassification
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Main Rank and Rational Criteria for Theorem 1.1 (`\label{th1}`)

This module formalizes Theorem 1.1 (`\label{th1}`) of `arXiv:1412.3258v1`, together with its
sharp Mordell–Weil rank repairs, the lines 132–137 counterexample `(2, -1, 1, 3)`, a
standard-Lean-axiom refutation of the literal rank criterion at `n ∈ {1, 2, 3, 6}`, and a
standard-Lean-axiom intended-domain inhabitation witness:

1. `isThetaCongruentOver_ratSqrtSubfield_iff_or_mul`: verbatim rational criterion — under
   `gcd(m, n) = 1`, `mn ∉ {2, 3, 6}`, and `m ≠ sqf(2r(r - s))`, `n` is `(ℚ(√m), θ)`-congruent
   if and only if either `n` or `mn` is `θ`-congruent over `ℚ`.
2. `isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank` and
   `isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank_of_two_torsion`: sharp rank criteria
   requiring `n ∉ {1, 2, 3, 6}` (no `m ≠ sqf(2r(r - s))` needed) or
   `∀ Q ∈ T_{n,θ}(ℚ), 2 • Q = 0` with `m ≠ sqf(2r(r - s))`.
3. `exists_counterexample_th1_line133_m_eq_sqf` (`(2, -1, 1, 3)`) and
   `exists_counterexample_th1_rank_equiv` (`(2, 1, 1, 5)`): standard-Lean-axiom counterexamples
   to omitting `m ≠ sqf(2r(r - s))` / `mn ∉ {2, 3, 6}` and to applying the rank equivalence when
   `n ∈ {1, 2, 3, 6}` admits rational `4`-torsion.
4. `nonvacuity_th1_real_quadratic` (`(2, 1, 11, 5)`): standard-Lean-axiom joint inhabitation
   witness for all hypotheses and conclusions of Theorem 1.1.

## Main declarations

* `isThetaCongruentOver_ratSqrtSubfield_iff_or_mul`
* `isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank`
* `isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank_of_two_torsion`
* `exists_counterexample_th1_line133_m_eq_sqf`, `exists_counterexample_th1_rank_equiv`
* `nonvacuity_th1_real_quadratic`

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):
* Section 1 & Section 3, `\label{th1}` (lines 123–129, 325–345) and lines 132–137.

## Formalization notes

* **Theorem 1.1 (`\label{th1}`, lines 126–127) rank equivalence at `n ∈ {1, 2, 3, 6}`**:
  the proof invokes `\label{p1}` without assuming `T_{n,θ}(ℚ) ⊆ E_{n,θ}[2]`. At
  `(r, s, n, m) = (2, 1, 1, 5)`, all hypotheses of Theorem 1.1 hold (`m = 5 ≠ 1 = sqf(4)` and
  `mn = 5 ∉ {2, 3, 6}`), `1` is `(ℚ(√5), π / 3)`-congruent via `(2, 2, 2)`, yet
  `rank E_{1,π/3}(ℚ(√5)) = 0` (`exists_counterexample_th1_rank_equiv`). The second part (`n` or
  `mn` `θ`-congruent over `ℚ`) remains valid verbatim
  (`isThetaCongruentOver_ratSqrtSubfield_iff_or_mul`).
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.Nat

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Rank helpers for Mordell–Weil groups -/

section RankHelpers

lemma exists_not_isOfFinAddOrder_of_pos_finrank
    {G : Type*} [AddCommGroup G] (hpos : 0 < Module.finrank ℤ G) :
    ∃ P : G, ¬ IsOfFinAddOrder P := by
  by_contra! htor
  have htop : Submodule.torsion ℤ G = ⊤ := by
    rw [eq_top_iff]
    intro P _
    rw [Submodule.mem_torsion_iff]
    obtain ⟨k, hk0, hkP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor P)
    exact ⟨⟨k, mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk0.ne')⟩,
      by simpa using hkP⟩
  have hsub : Subsingleton (G ⧸ Submodule.torsion ℤ G) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  have h0 : Module.finrank ℤ (G ⧸ Submodule.torsion ℤ G) = 0 := Module.finrank_zero_of_subsingleton
  rw [finrank_quotient_eq_of_le_torsion le_rfl] at h0
  omega

lemma pos_finrank_of_not_isOfFinAddOrder
    {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    {P : G} (hP : ¬ IsOfFinAddOrder P) :
    0 < Module.finrank ℤ G := by
  let f : ℤ →ₗ[ℤ] G := LinearMap.toSpanSingleton ℤ G P
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change c • P = 0 at hc
    by_contra hc0
    exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨c.natAbs, Int.natAbs_pos.mpr hc0, by
        rcases Int.natAbs_eq c with hpos | hneg
        · exact_mod_cast (by rw [← hpos]; exact hc : (c.natAbs : ℤ) • P = 0)
        · exact_mod_cast (by
            have h1 : (-(c.natAbs : ℤ)) • P = 0 := by rw [← hneg]; exact hc
            simpa [neg_smul] using h1 : (c.natAbs : ℤ) • P = 0)⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hle
  omega

lemma isOfFinAddOrder_of_finrank_eq_zero
    {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (h0 : Module.finrank ℤ G = 0) (P : G) :
    IsOfFinAddOrder P := by
  by_contra hinf
  have hpos := pos_finrank_of_not_isOfFinAddOrder hinf
  omega

lemma two_nsmul_point_congr {F : Type*} [Field F] (E : WeierstrassCurve F)
    (d₁ d₂ : DecidableEq F) (P : E.toAffine.Point) :
    (@HSMul.hSMul ℕ E.toAffine.Point E.toAffine.Point
      (@instHSMul ℕ E.toAffine.Point (@NSMul.toSMul E.toAffine.Point
        (@AddMonoid.toNSMul E.toAffine.Point (@SubNegMonoid.toAddMonoid E.toAffine.Point
          (@AddGroup.toSubNegMonoid E.toAffine.Point (@AddCommGroup.toAddGroup E.toAffine.Point
            (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ E.toAffine d₁))))))) 2 P =
        0) ↔
    (@HSMul.hSMul ℕ E.toAffine.Point E.toAffine.Point
      (@instHSMul ℕ E.toAffine.Point (@NSMul.toSMul E.toAffine.Point
        (@AddMonoid.toNSMul E.toAffine.Point (@SubNegMonoid.toAddMonoid E.toAffine.Point
          (@AddGroup.toSubNegMonoid E.toAffine.Point (@AddCommGroup.toAddGroup E.toAffine.Point
            (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ E.toAffine d₂))))))) 2 P =
        0) := by
  have h : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b)
  subst h
  rfl

lemma isThetaCongruentOver_ratSqrtSubfield_iff_exists_two_nsmul_ne_zero
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ↔
      0 < n ∧ ∃ P : ((thetaCongruentCurve r s n).baseChange
        (Real.ratSqrtSubfield m)).toAffine.Point, 2 • P ≠ 0 := by
  rw [isThetaCongruentOver_iff_exists_two_nsmul_ne_zero hrs]
  refine and_congr_right fun _ ↦ exists_congr fun P ↦ not_congr ?_
  exact two_nsmul_point_congr ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m))
    (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
    (fun a b ↦ @Subtype.instDecidableEq ℝ _ Real.decidableEq a b) P

private lemma finrank_thetaCongruentCurve_eq_zero_of_two_nsmul
    {r s : ℤ} {n : ℕ}
    (h2 : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, 2 • Q = 0) :
    Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point = 0 := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := exists_not_isOfFinAddOrder_of_pos_finrank (Nat.pos_of_ne_zero hne)
  exact hQ (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, h2 Q⟩)

private lemma isThetaCongruentOver_of_pos_finrank
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hpos : 0 < Module.finrank ℤ
      ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n := by
  obtain ⟨P, hP⟩ := exists_not_isOfFinAddOrder_of_pos_finrank hpos
  refine (isThetaCongruentOver_ratSqrtSubfield_iff_exists_two_nsmul_ne_zero hrs).mpr
    ⟨hn, P, fun h2P ↦ ?_⟩
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, h2P⟩)

end RankHelpers

/-! ### Theorem 1.1 (`\label{th1}`), sharp repairs, and counterexamples -/

section Theorem1_1

/-- **Theorem 1.1, Part 2 (`\label{th1}`)**: for a rational-cosine pair `(r, s)` and coprime
squarefree integers `m > 1`, `n > 0` with `m * n ∉ {2, 3, 6}` and
`m ≠ sqf(2r(r - s))`, `n` is `(ℚ(√m), θ)`-congruent if and only if either `n` or `m * n` is
`θ`-congruent over `ℚ`. -/
theorem isThetaCongruentOver_ratSqrtSubfield_iff_or_mul
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hm_ne : m ≠ sqfreeCore (2 * r * (r - s)).toNat) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ↔
      IsThetaCongruentOver ℚ r s n ∨ IsThetaCongruentOver ℚ r s (m * n) := by
  constructor
  · intro hK
    by_cases hQ : IsThetaCongruentOver ℚ r s n
    · exact Or.inl hQ
    right
    have h2Q : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, 2 • Q = 0 := by
      intro Q
      by_contra hne
      exact hQ ((isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero hrs hn).mpr ⟨Q, hne⟩)
    have hQtor : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point,
        IsOfFinAddOrder Q → 2 • Q = 0 := fun Q _ ↦ h2Q Q
    have hKtor : ∀ P : ((thetaCongruentCurve r s n).baseChange
        (Real.ratSqrtSubfield m)).toAffine.Point, IsOfFinAddOrder P → 2 • P = 0 :=
      fun _ hP ↦ two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield hrs hn hnsq hm
        hmsq hcop hmn hQtor (fun h ↦ hm_ne h.1) hP
    obtain ⟨_, P, h2P⟩ :=
      (isThetaCongruentOver_ratSqrtSubfield_iff_exists_two_nsmul_ne_zero hrs).mp hK
    have hPinf : ¬ IsOfFinAddOrder P := fun hPtor ↦ h2P (hKtor P hPtor)
    have := numberField_ratSqrtSubfield (not_isSquare_of_one_lt_of_squarefree hm hmsq)
    have := isElliptic_baseChange_thetaCongruentCurve (F := Real.ratSqrtSubfield m) hrs hn
    have hposK : 0 < Module.finrank ℤ
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
      pos_finrank_of_not_isOfFinAddOrder hPinf
    have hrk_add := rank_baseChange_thetaCongruentCurve_eq_add hrs hn hm hmsq
    have hrkQ := finrank_thetaCongruentCurve_eq_zero_of_two_nsmul h2Q
    rw [hrkQ, zero_add] at hrk_add
    have hpos_mn : 0 < Module.finrank ℤ (thetaCongruentCurve r s (m * n)).toAffine.Point := by
      omega
    have hmn_pos : 0 < m * n := Nat.mul_pos (Nat.zero_lt_of_lt hm) hn
    have hmn_sq : Squarefree (m * n) := Nat.squarefree_mul_iff.mpr ⟨hcop, hmsq, hnsq⟩
    have hmn_not : m * n ∉ ({1, 2, 3, 6} : Finset ℕ) := by
      have hgt : 1 < m * n := by nlinarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmn ⊢
      omega
    exact (isThetaCongruentOver_rat_iff_pos_finrank hrs hmn_pos hmn_sq hmn_not).mpr hpos_mn
  · rintro (hQ | hmnQ)
    · exact hQ.of_rat
    · exact hmnQ.of_rat_mul (Nat.zero_lt_of_lt hm)

/-- **Theorem 1.1, Part 1 (repaired for `n ∉ {1, 2, 3, 6}`)**: when squarefree `n > 0` satisfies
`n ∉ {1, 2, 3, 6}`, `m > 1` is squarefree with `gcd(m, n) = 1` and `m * n ∉ {2, 3, 6}`, `n` is
`(ℚ(√m), θ)`-congruent if and only if `E_{n,θ}(ℚ(√m))` has positive Mordell–Weil rank (even
without `m ≠ sqf(2r(r - s))`). -/
theorem isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hn_not : n ∉ ({1, 2, 3, 6} : Finset ℕ)) (hm : 1 < m) (hmsq : Squarefree m)
    (hcop : Nat.Coprime m n) (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ)) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ↔
      0 < Module.finrank ℤ
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point := by
  constructor
  · intro hK
    obtain ⟨_, P, h2P⟩ :=
      (isThetaCongruentOver_ratSqrtSubfield_iff_exists_two_nsmul_ne_zero hrs).mp hK
    have hPinf : ¬ IsOfFinAddOrder P := fun hPtor ↦
      h2P (two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem hrs hn hnsq
        hn_not hm hmsq hcop hmn hPtor)
    have := numberField_ratSqrtSubfield (not_isSquare_of_one_lt_of_squarefree hm hmsq)
    have := isElliptic_baseChange_thetaCongruentCurve (F := Real.ratSqrtSubfield m) hrs hn
    exact pos_finrank_of_not_isOfFinAddOrder hPinf
  · exact isThetaCongruentOver_of_pos_finrank hrs hn

/-- **Theorem 1.1, Part 1 (repaired via rational `2`-torsion hypothesis)**: if `T_{n,θ}(ℚ)` is
annihilated by `2` and `m ≠ sqf(2r(r - s))`, then `n` is `(ℚ(√m), θ)`-congruent if and only if
`E_{n,θ}(ℚ(√m))` has positive Mordell–Weil rank (including squarefree `n ∈ {1, 2, 3, 6}` with no
`3`-, `4`-, `6`-, or `8`-torsion over `ℚ`). -/
theorem isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank_of_two_torsion
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQtor : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (hm_ne : m ≠ sqfreeCore (2 * r * (r - s)).toNat) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ↔
      0 < Module.finrank ℤ
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point := by
  constructor
  · intro hK
    obtain ⟨_, P, h2P⟩ :=
      (isThetaCongruentOver_ratSqrtSubfield_iff_exists_two_nsmul_ne_zero hrs).mp hK
    have hPinf : ¬ IsOfFinAddOrder P := fun hPtor ↦
      h2P (two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield hrs hn hnsq hm hmsq hcop
        hmn hQtor (fun h ↦ hm_ne h.1) hPtor)
    have := numberField_ratSqrtSubfield (not_isSquare_of_one_lt_of_squarefree hm hmsq)
    have := isElliptic_baseChange_thetaCongruentCurve (F := Real.ratSqrtSubfield m) hrs hn
    exact pos_finrank_of_not_isOfFinAddOrder hPinf
  · exact isThetaCongruentOver_of_pos_finrank hrs hn

private lemma lt_of_sq_lt_sq_nonneg' {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

/-- **Paper counterexample (`main.tex`, lines 132–137)** (proved under standard Lean axioms):
at `(r, s, n, m) = (2, -1, 1, 3)` (`θ = 2π / 3`, `m = 3 = sqf(2r(r - s))`), `(2, 2, 2√3)` is an
ordered Type 2 `(ℚ(√3), 2π / 3, 1)`-triangle witnessing `IsThetaCongruentOver (ℚ(√3)) 2 (-1) 1`,
yet `rank E_{1,2π/3}(ℚ(√3)) = rank E_{1,2π/3}(ℚ) + rank E_{3,2π/3}(ℚ) = 0 + 0 = 0`. -/
theorem exists_counterexample_th1_line133_m_eq_sqf :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m = sqfreeCore (2 * r * (r - s)).toNat ∧
        (let U : Real.ratSqrtSubfield m := 2
         let V : Real.ratSqrtSubfield m := 2
         let W : Real.ratSqrtSubfield m := 2 * ratSqrtGen m
         0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W ∧ IsThetaTriangleType2 m U V W) ∧
        IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ∧
        Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point = 0 ∧
        Module.finrank ℤ (thetaCongruentCurve r s (m * n)).toAffine.Point = 0 ∧
        Module.finrank ℤ
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point = 0 := by
  have hrs : IsRationalCosinePair 2 (-1) := isRationalCosinePair_two_neg_one
  have hsq3 : Squarefree (3 : ℕ) := (by decide : Nat.Prime 3).squarefree
  have hm_eq : (3 : ℕ) = sqfreeCore (2 * (2 : ℤ) * (2 - (-1))).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree hsq3 (b := 2) (by decide) (by norm_num)).symm
  have hg_pos : 0 < ratSqrtGen 3 := ratSqrtGen_pos (by decide : 0 < 3)
  have h2_lt : (2 : Real.ratSqrtSubfield 3) < 2 * ratSqrtGen 3 :=
    lt_of_sq_lt_sq_nonneg' (by norm_num) (by positivity)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have hT : IsThetaTriangle 2 (-1) 1
      (2 : Real.ratSqrtSubfield 3) 2 (2 * ratSqrtGen 3) := by
    rw [isThetaTriangle_iff]
    refine ⟨by norm_num, by norm_num, by positivity, by norm_num, ?_⟩
    ring_nf; simp_rw [ratSqrtGen_sq]; norm_num
  have hType2 : IsThetaTriangleType2 3
      (2 : Real.ratSqrtSubfield 3) 2 (2 * ratSqrtGen 3) := by
    rw [isThetaTriangleType2_iff]
    refine ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨6, ?_⟩⟩
    change ((6 : ℚ) : Real.ratSqrtSubfield 3) = 2 * ratSqrtGen 3 * ratSqrtGen 3
    ring_nf; simp_rw [ratSqrtGen_sq]; norm_num
  have hrk1 : Module.finrank ℤ (thetaCongruentCurve 2 (-1) 1).toAffine.Point = 0 :=
    finrank_thetaCongruentCurve_two_neg_one_one
  have hrk3 : Module.finrank ℤ (thetaCongruentCurve 2 (-1) (3 * 1)).toAffine.Point = 0 := by
    simpa using finrank_thetaCongruentCurve_two_neg_one_three
  have hrkK : Module.finrank ℤ
      ((thetaCongruentCurve 2 (-1) 1).baseChange (Real.ratSqrtSubfield 3)).toAffine.Point = 0 := by
    rw [rank_baseChange_thetaCongruentCurve_eq_add hrs (by decide) (by decide) hsq3, hrk1, hrk3]
  exact ⟨2, -1, 1, 3, hrs, by decide, squarefree_one, by decide, hsq3, by decide, hm_eq,
    ⟨by norm_num, by norm_num, h2_lt, hT, hType2⟩,
    isThetaCongruentOver_iff.mpr ⟨by decide, 2, 2, 2 * ratSqrtGen 3, hT⟩,
    hrk1, hrk3, hrkK⟩

/-- **Refutation of Theorem 1.1 Part 1 for `n ∈ {1, 2, 3, 6}`** (proved under standard Lean
axioms): at `(r, s, n, m) = (2, 1, 1, 5)` (`θ = π / 3`), all printed hypotheses of Theorem 1.1
hold (`m = 5 ≠ 1 = sqf(4)` and `m * n = 5 ∉ {2, 3, 6}`), and `1` is `(ℚ(√5), π / 3)`-congruent
via the equilateral triangle `(2, 2, 2)`, yet `rank E_{1,π/3}(ℚ(√5)) = 0`. -/
theorem exists_counterexample_th1_rank_equiv :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        m ≠ sqfreeCore (2 * r * (r - s)).toNat ∧
        IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ∧
        Module.finrank ℤ
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point = 0 := by
  have hrs : IsRationalCosinePair 2 1 := isRationalCosinePair_two_one
  have hsq5 : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hm_ne : (5 : ℕ) ≠ sqfreeCore (2 * (2 : ℤ) * (2 - 1)).toNat := by
    have hcore : sqfreeCore (2 * (2 : ℤ) * (2 - 1)).toNat = 1 :=
      sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 2) (by decide) (by norm_num)
    omega
  have hcongQ : IsThetaCongruentOver ℚ 2 1 1 :=
    isThetaCongruentOver_iff.mpr ⟨by decide, 2, 2, 2, isThetaTriangle_iff.mpr (by norm_num)⟩
  have hrkK : Module.finrank ℤ
      ((thetaCongruentCurve 2 1 1).baseChange (Real.ratSqrtSubfield 5)).toAffine.Point = 0 := by
    rw [rank_baseChange_thetaCongruentCurve_eq_add hrs (by decide) (by decide) hsq5,
      finrank_thetaCongruentCurve_two_one_one,
      show 5 * 1 = 5 by rfl, finrank_thetaCongruentCurve_two_one_five]
  exact ⟨2, 1, 1, 5, hrs, by decide, squarefree_one, by decide, hsq5, by decide, by decide, hm_ne,
    hcongQ.of_rat, hrkK⟩

private lemma not_isOfFinAddOrder_lift_fifty_five :
    let hrs := isRationalCosinePair_two_one
    let hT55 : IsThetaTriangle 2 1 (5 * 11) (8 : ℚ) (55 / 2) (49 / 2) :=
      isThetaTriangle_rat_example42_fifty_five.2.1
    let eQ := Point.equivBaseChangeSelf (thetaCongruentCurve 2 1 (5 * 11)).toAffine
    ¬ IsOfFinAddOrder (eQ.symm (thetaTriangleLift hrs hT55)) := by
  intro hrs hT55 eQ hPtor
  let P := eQ.symm (thetaTriangleLift hrs hT55)
  have h2ne : 2 • thetaTriangleLift hrs hT55 ≠ 0 :=
    two_nsmul_thetaTriangleLift_ne_zero hrs hT55
  have h2P : 2 • P ≠ 0 := fun h0 ↦ h2ne <| by
    rw [← eQ.apply_symm_apply (thetaTriangleLift hrs hT55), ← map_nsmul, h0, map_zero]
  have h2P_tor : IsOfFinAddOrder (2 • P) := hPtor.nsmul
  have h2P_x : (2 • P).xCoord = (2401 / 16 : ℚ) := by
    have hmap : eQ (2 • P) = 2 • thetaTriangleLift hrs hT55 := by
      rw [map_nsmul, eQ.apply_symm_apply]
    have hx := congrArg Point.xCoord hmap
    rw [Point.xCoord_equivBaseChangeSelf, xCoord_two_nsmul_thetaTriangleLift] at hx
    simpa [hrs, hT55] using hx.trans (by norm_num)
  let WZ : WeierstrassCurve ℤ := ⟨0, 110, 0, -9075, 0⟩
  have : WZ.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have hbc : WZ.baseChange ℚ = thetaCongruentCurve 2 1 (5 * 11) := by
    rw [thetaCongruentCurve_def]
    ext <;> simp [WZ, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> norm_num
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hbc.symm
  obtain ⟨x, y, hns, h2P_eq⟩ := Point.exists_eq_some_of_ne_zero h2P
  have hnsZ : (WZ.baseChange ℚ).toAffine.Nonsingular x y := hbc.symm ▸ hns
  have heq : e (2 • P) = Point.some x y hnsZ := by
    rw [h2P_eq]
    refine Point.eq_of_coords (fun h0 ↦ Point.some_ne_zero hns
        (e.injective (h0.trans (map_zero e).symm))) (Point.some_ne_zero hnsZ) ?_ ?_ <;>
      simp [e, AddEquiv.cast_apply, Point.xCoord_cast hbc.symm, Point.yCoord_cast hbc.symm]
  have htorZ : IsOfFinAddOrder (Point.some x y hnsZ) :=
    heq ▸ e.toAddMonoidHom.isOfFinAddOrder h2P_tor
  obtain ⟨⟨x₀, hx₀⟩, _⟩ := isInteger_of_torsion hnsZ htorZ
  have hxQ : (x₀ : ℚ) = 2401 / 16 := by
    have h1 : (x₀ : ℚ) = x := by simpa using hx₀
    rw [h1, ← Point.xCoord_some (h := hns), ← h2P_eq, h2P_x]
  have hxZ : 16 * x₀ = 2401 := by exact_mod_cast (by linarith [hxQ] : (16 * (x₀ : ℚ)) = 2401)
  omega

/-- Joint intended-domain inhabitation witness for Theorem 1.1 (`(r, s, n, m) = (2, 1, 11, 5)`):
all hypotheses of both `isThetaCongruentOver_ratSqrtSubfield_iff_or_mul` and
`isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank` hold simultaneously, with `11` and `55`
`π / 3`-congruent over `ℚ`, `11` `(ℚ(√5), π / 3)`-congruent, and positive Mordell–Weil rank
over `ℚ(√5)` (proved under standard Lean axioms). -/
theorem nonvacuity_th1_real_quadratic :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ n ∉ ({1, 2, 3, 6} : Finset ℕ) ∧
        1 < m ∧ Squarefree m ∧ Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        m ≠ sqfreeCore (2 * r * (r - s)).toNat ∧
        IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n ∧
        IsThetaCongruentOver ℚ r s n ∧
        IsThetaCongruentOver ℚ r s (m * n) ∧
        0 < Module.finrank ℤ
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point := by
  have hrs := isRationalCosinePair_two_one
  have hsq5 : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hsq11 : Squarefree (11 : ℕ) := (by decide : Nat.Prime 11).squarefree
  have hm_ne : (5 : ℕ) ≠ sqfreeCore (2 * (2 : ℤ) * (2 - 1)).toNat := by
    have hcore : sqfreeCore (2 * (2 : ℤ) * (2 - 1)).toNat = 1 :=
      sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 2) (by decide) (by norm_num)
    omega
  have hrk55 : 0 < Module.finrank ℤ (thetaCongruentCurve 2 1 (5 * 11)).toAffine.Point := by
    have : (thetaCongruentCurve 2 1 (5 * 11)).IsElliptic :=
      isElliptic_thetaCongruentCurve hrs (by decide)
    exact pos_finrank_of_not_isOfFinAddOrder not_isOfFinAddOrder_lift_fifty_five
  have hrkK : 0 < Module.finrank ℤ
      ((thetaCongruentCurve 2 1 11).baseChange (Real.ratSqrtSubfield 5)).toAffine.Point := by
    rw [rank_baseChange_thetaCongruentCurve_eq_add hrs (by decide) (by decide) hsq5]
    omega
  exact ⟨2, 1, 11, 5, hrs, by decide, hsq11, by decide, by decide, hsq5, by decide, by decide,
    hm_ne, isThetaTriangle_rat_example42_eleven.2.2.of_rat,
    isThetaTriangle_rat_example42_eleven.2.2, isThetaTriangle_rat_example42_fifty_five.2.2, hrkK⟩

end Theorem1_1

end Papers.arxiv_1412_3258

end
