module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JinHua Fei, "Hardy-Littlewood Conjecture and
   Exceptional real Zero", arXiv:1407.7289 (v2), https://arxiv.org/abs/1407.7289. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Papers.arxiv_1407_7289.GoldbachAdditive

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Shifted Gauss Sums, Quadratic Gauss Sum Signs, and Ramanujan Orthogonality

Formalizes Lemma 4 (shifted primitive Gauss sums `∑_{k=1}^m χ(k) e(nk/m) = conj(χ(n)) τ(χ)`),
the odd-conductor squarefreeness property (`arXiv:1407.7289v2`, line 52), Lemma 5 (sign
determination `τ(χ) = √m` for `m ≡ 1 (mod 4)` and `τ(χ) = i √m` for `m ≡ 3 (mod 4)`, plus the
general odd-primitive-quadratic identity `τ(χ) = i √m` and explicit `τ(χ₄) = 2i`, `τ(χ₈) = 2√2`,
`4q`, and `8q` Gauss sums from the closing remark), and Lemma 6 (Ramanujan sum second moment
`q φ(q)` and character-Ramanujan orthogonality) from `arXiv:1407.7289v2`
(`main.tex`).

## Main declarations

- `Papers.«arxiv-1407.7289».gaussSumStd`: canonical Gauss sum `τ(χ) = gaussSum χ ZMod.stdAddChar`
  and explicit sum equality `τ(χ) = ∑_{k=1}^m χ(k) e(k/m)`.
- `Papers.«arxiv-1407.7289».lemma4_gaussSum_shift`: shifted primitive Gauss sum identity
  `∑_{k=1}^m χ(k) e(nk/m) = star (χ n) * τ(χ)`.
- `Papers.«arxiv-1407.7289».squarefree_of_odd_isPrimitive_isQuadratic`: every odd modulus admitting
  a primitive quadratic Dirichlet character is squarefree.
- `Papers.«arxiv-1407.7289».gaussSum_of_isPrimitive_isQuadratic_odd` and
  `Papers.«arxiv-1407.7289».lemma5_quadratic_gaussSum_sign`: Gauss's sign determination for
  primitive real Dirichlet characters.
- `Papers.«arxiv-1407.7289».gaussSum_extended_four_mul`,
  `Papers.«arxiv-1407.7289».gaussSum_extended_eight_mul_product`,
  `Papers.«arxiv-1407.7289».gaussSum_mod_four_odd`, and
  `Papers.«arxiv-1407.7289».gaussSum_mod_eight_even`: explicit evaluations `τ(χ₄) = 2i`,
  `τ(χ₈) = 2√2`, and extended-modulus Gauss sums for `4q` (`q ≡ 1 (mod 4)`) and `8q`
  (`q ≡ 3 (mod 4)`) cited in the closing remark.
- `Papers.«arxiv-1407.7289».lemma6_part1_ramanujan_sq` and
  `Papers.«arxiv-1407.7289».lemma6_part2_char_ramanujan_orthog`: Ramanujan second moment and
  primitive character orthogonality.

## Source correspondence

- `main.tex` (`arXiv:1407.7289v2`):
  - Line 52 (squarefreeness of odd primitive real moduli):
    `Papers.«arxiv-1407.7289».squarefree_of_odd_isPrimitive_isQuadratic`.
  - Lines 138–145 (`Lemma 4`): `Papers.«arxiv-1407.7289».gaussSumStd`,
    `Papers.«arxiv-1407.7289».lemma4_gaussSum_shift`.
  - Lines 148–159 (`Lemma 5`): `Papers.«arxiv-1407.7289».lemma5_quadratic_gaussSum_sign`,
    `Papers.«arxiv-1407.7289».gaussSum_of_isPrimitive_isQuadratic_odd`.
  - Lines 162–180 (`Lemma 6`): `Papers.«arxiv-1407.7289».lemma6_part1_ramanujan_sq`,
    `Papers.«arxiv-1407.7289».lemma6_part2_char_ramanujan_orthog`.
  - Line 275 (`Remark` on `4q` and `8q` Gauss sums):
    `Papers.«arxiv-1407.7289».gaussSum_mod_four_odd`,
    `Papers.«arxiv-1407.7289».gaussSum_mod_eight_even`,
    `Papers.«arxiv-1407.7289».gaussSum_extended_four_mul`,
    `Papers.«arxiv-1407.7289».gaussSum_extended_eight_mul_product`.
-/

public section

namespace Papers.arxiv_1407_7289

open Complex Finset Real

/-! ### Shifted primitive Gauss sums -/

/-- The standard Dirichlet Gauss sum `τ(χ) = ∑_{k=1}^m χ(k) e(k / m) = gaussSum χ ZMod.stdAddChar`
for `m ≥ 1` (`[NeZero m]`). -/
noncomputable def gaussSumStd {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : ℂ :=
  gaussSum χ ZMod.stdAddChar

/-- Definitional unfolding of `gaussSumStd`. -/
theorem gaussSumStd_def {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    gaussSumStd χ = gaussSum χ ZMod.stdAddChar := by
  rfl

/-- Explicit `1..m` exponential-sum expansion `τ(χ) = ∑_{k=1}^m χ(k) e(k / m)`. -/
theorem gaussSumStd_eq_sum_Icc {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    gaussSumStd χ = ∑ k ∈ Finset.Icc 1 m, χ (k : ZMod m) * eAdd ((k : ℝ) / m) := by
  rw [gaussSumStd_def, gaussSum,
    ← sum_Icc_one_eq_sum_ZMod m (fun x ↦ χ x * ZMod.stdAddChar x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eAdd_natCast_div_eq_stdAddChar]

/-- Shifted primitive Gauss sum identity: if `χ` is a primitive Dirichlet character modulo `m ≥ 1`
(`[NeZero m]`) and `n : ℤ`, then
`∑_{k=1}^m χ(k) e(nk / m) = star (χ (n : ZMod m)) * τ(χ)`. -/
theorem lemma4_gaussSum_shift {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hprim : χ.IsPrimitive) (n : ℤ) :
    ∑ k ∈ Finset.Icc 1 m, χ (k : ZMod m) * eAdd (((n * k : ℤ) : ℝ) / m) =
      star (χ (n : ZMod m)) * gaussSumStd χ := by
  have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (n : ZMod m)
  have hinv_conj : (χ⁻¹ : DirichletCharacter ℂ m) (n : ZMod m) = star (χ (n : ZMod m)) := by
    rw [MulChar.inv_apply]
    by_cases hu : IsUnit (n : ZMod m)
    · rcases hu with ⟨u, hu_eq⟩
      rw [← hu_eq, Ring.inverse_unit]
      have hmul : χ (u : ZMod m) * χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have hinv_u : χ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (χ (u : ZMod m))⁻¹ :=
        (inv_eq_of_mul_eq_one_right hmul).symm
      have hpow : (χ (u : ZMod m)) ^ m.totient = 1 := by
        have hu_pow : u ^ m.totient = 1 := by
          rw [← ZMod.card_units_eq_totient]
          exact pow_card_eq_one
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hu_pow, Units.val_one, map_one]
      have hnorm : ‖χ (u : ZMod m)‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hpow (Nat.totient_pos.mpr (NeZero.pos m)).ne'
      rw [hinv_u, Complex.star_def, Complex.inv_eq_conj hnorm]
    · have : Nontrivial (ZMod m) := not_subsingleton_iff_nontrivial.mp
        fun _ ↦ hu (Subsingleton.elim (n : ZMod m) 1 ▸ isUnit_one)
      rw [Ring.inverse_non_unit _ hu, MulChar.map_nonunit _ not_isUnit_zero,
        MulChar.map_nonunit _ hu, star_zero]
  have hsum : (∑ k ∈ Finset.Icc 1 m, χ (k : ZMod m) * eAdd (((n * k : ℤ) : ℝ) / m)) =
      gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod m)) := by
    rw [gaussSum,
      ← sum_Icc_one_eq_sum_ZMod m (fun x ↦ χ x * ZMod.stdAddChar.mulShift (n : ZMod m) x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddChar.mulShift_apply, eAdd_intCast_div_eq_stdAddChar]
    push_cast
    rfl
  rw [hsum, hshift, hinv_conj, gaussSumStd_def]

/-! ### Sign of quadratic Gauss sums -/

private lemma cpow_half_of_pos {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx.le,
    Real.sqrt_eq_rpow]

/-- General Gauss sum evaluation for any odd primitive quadratic character modulo `m ≥ 1`:
`τ(χ) = I * √m`, and consequently `τ(χ) ^ 2 = -m`. -/
theorem gaussSum_of_isPrimitive_isQuadratic_odd {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : ¬ χ.Even) :
    gaussSumStd χ = Complex.I * (Real.sqrt m : ℂ) ∧ gaussSumStd χ ^ 2 = -(m : ℂ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hgs := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
    hprim hquad
  rw [← gaussSumStd_def, ite_eq_right hodd, pow_one,
    show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, cpow_half_of_pos hm_pos] at hgs
  refine ⟨hgs, ?_⟩
  rw [hgs, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hm_pos.le]
  push_cast
  ring

/-- Every odd modulus `m` admitting a primitive quadratic Dirichlet character is squarefree. -/
theorem squarefree_of_odd_isPrimitive_isQuadratic {m : ℕ} (hm_odd : Odd m)
    {χ : DirichletCharacter ℂ m} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    Squarefree m := by
  have : NeZero m := ⟨hm_odd.pos.ne'⟩
  have hD : χ.associatedFundamentalDiscr.IsFundamentalDiscr :=
    DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have habs : χ.associatedFundamentalDiscr.natAbs = m :=
    DirichletCharacter.natAbs_associatedFundamentalDiscr χ
  rw [Int.isFundamentalDiscr_iff_squarefree] at hD
  rcases hD with h1 | h2
  · exact habs ▸ Int.squarefree_natAbs.mpr h1.2
  · exfalso
    have h2m : 2 ∣ m := habs ▸ Int.natCast_dvd.mp
      (by simpa using dvd_trans ⟨2, by norm_num⟩ (Int.dvd_of_emod_eq_zero h2.1))
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2m) hm_odd

/-- Sign determination for odd quadratic Gauss sums: if `m ≥ 1` is odd and `χ` is a primitive
quadratic character modulo `m`, then `τ(χ) = √m` when `m % 4 = 1` and `τ(χ) = i √m` when
`m % 4 = 3`. -/
theorem lemma5_quadratic_gaussSum_sign {m : ℕ} [NeZero m]
    (hm_odd : Odd m) {χ : DirichletCharacter ℂ m}
    (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    (m % 4 = 1 → gaussSumStd χ = (Real.sqrt m : ℂ)) ∧
      (m % 4 = 3 → gaussSumStd χ = Complex.I * (Real.sqrt m : ℂ)) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hD : χ.associatedFundamentalDiscr.IsFundamentalDiscr :=
    DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have h2 : ¬ (2 : ℤ) ∣ χ.associatedFundamentalDiscr := by
    have habs : χ.associatedFundamentalDiscr.natAbs = m :=
      DirichletCharacter.natAbs_associatedFundamentalDiscr χ
    intro h2dvd
    have h2m : 2 ∣ m := habs ▸ Int.natCast_dvd.mp (by simpa using h2dvd)
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2m) hm_odd
  have hmod4 : χ.associatedFundamentalDiscr % 4 = 1 := by
    rcases hD.modEq_four with h0 | h1
    · exfalso
      exact h2 (dvd_trans ⟨2, by norm_num⟩ (Int.dvd_of_emod_eq_zero h0))
    · exact h1
  constructor
  · intro hm1
    have heven : χ.Even := by
      by_contra hodd
      have hD_eq : χ.associatedFundamentalDiscr = -(m : ℤ) := by
        rw [DirichletCharacter.associatedFundamentalDiscr_def, ite_eq_right hodd]
      rw [hD_eq] at hmod4
      omega
    have hgs := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
      hprim hquad
    rw [← gaussSumStd_def, ite_eq_left heven, pow_zero, one_mul,
      show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, cpow_half_of_pos hm_pos] at hgs
    exact hgs
  · intro hm3
    have hodd : ¬ χ.Even := by
      intro heven
      have hD_eq : χ.associatedFundamentalDiscr = (m : ℤ) := by
        rw [DirichletCharacter.associatedFundamentalDiscr_def, ite_eq_left heven]
      rw [hD_eq] at hmod4
      omega
    exact (gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hodd).1

/-- Sign of the quadratic Gauss sum for extended moduli `m = 4q` with `q` odd (`q % 4 = 1`) and
`χ` primitive quadratic modulo `4q`: `¬ χ.Even` and `τ(χ) = i √(4q)`. -/
theorem gaussSum_extended_four_mul {q : ℕ} [NeZero q] (hq1 : q % 4 = 1)
    {χ : DirichletCharacter ℂ (4 * q)} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ¬ χ.Even ∧ gaussSumStd χ = Complex.I * (Real.sqrt (4 * q : ℕ) : ℂ) ∧
      gaussSumStd χ ^ 2 = -((4 * q : ℕ) : ℂ) := by
  classical
  have hodd : ¬ χ.Even := by
    intro heven
    have hD : χ.associatedFundamentalDiscr.IsFundamentalDiscr :=
      DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
    have hD_eq : χ.associatedFundamentalDiscr = ((4 * q : ℕ) : ℤ) := by
      rw [DirichletCharacter.associatedFundamentalDiscr_def, ite_eq_left heven]
    rw [Int.isFundamentalDiscr_iff_squarefree] at hD
    rcases hD with h1 | h2
    · have hmod : χ.associatedFundamentalDiscr % 4 = 1 := h1.1
      rw [hD_eq] at hmod
      omega
    · have hmod : χ.associatedFundamentalDiscr / 4 % 4 = 2 ∨
          χ.associatedFundamentalDiscr / 4 % 4 = 3 := h2.2.2
      rw [hD_eq] at hmod
      omega
  exact ⟨hodd, gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hodd⟩

/-- Product construction and Gauss sum for extended moduli `m = 8q` (`q` odd, `q % 4 = 3`) formed
from the primitive quadratic character `χ₈` modulo `8` satisfying `τ(χ₈) = 2√2` and a primitive
quadratic character `χ_q` modulo `q`: their product modulo `8q` is an odd primitive quadratic
character with `τ(χ) = i √(8q)`. -/
theorem gaussSum_extended_eight_mul_product {q : ℕ} [NeZero q] (hq_odd : Odd q) (hq3 : q % 4 = 3)
    {χ₈ : DirichletCharacter ℂ 8} (hprim8 : χ₈.IsPrimitive) (hquad8 : χ₈.IsQuadratic)
    (hgs8 : gaussSumStd χ₈ = 2 * (Real.sqrt 2 : ℂ))
    {χ_q : DirichletCharacter ℂ q} (hprim_q : χ_q.IsPrimitive) (hquad_q : χ_q.IsQuadratic) :
    let χ : DirichletCharacter ℂ (8 * q) :=
      χ₈.changeLevel (Nat.dvd_mul_right 8 q) * χ_q.changeLevel (Nat.dvd_mul_left q 8)
    χ.IsPrimitive ∧ χ.IsQuadratic ∧ ¬ χ.Even ∧
      gaussSumStd χ = Complex.I * (Real.sqrt (8 * q : ℕ) : ℂ) ∧
      gaussSumStd χ ^ 2 = -((8 * q : ℕ) : ℂ) := by
  classical
  intro χ
  have heven8 : χ₈.Even := by
    by_contra hodd8
    have hgs_odd := (gaussSum_of_isPrimitive_isQuadratic_odd hprim8 hquad8 hodd8).1
    have heq : (2 * (Real.sqrt 2 : ℂ)).im = (Complex.I * (Real.sqrt ((8 : ℕ) : ℝ) : ℂ)).im :=
      congrArg Complex.im (hgs8.symm.trans hgs_odd)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, show (2 : ℂ).im = 0 by rfl] at heq
    have hpos : 0 < Real.sqrt ((8 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hodd_q : ¬ χ_q.Even := by
    intro heven_q
    have hD_q : χ_q.associatedFundamentalDiscr.IsFundamentalDiscr :=
      DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim_q hquad_q
    have h2_q : ¬ (2 : ℤ) ∣ χ_q.associatedFundamentalDiscr := by
      have habs := DirichletCharacter.natAbs_associatedFundamentalDiscr χ_q
      intro h2dvd
      have h2q : 2 ∣ q := habs ▸ Int.natCast_dvd.mp (by simpa using h2dvd)
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2q) hq_odd
    have hmod4_q : χ_q.associatedFundamentalDiscr % 4 = 1 := by
      rcases hD_q.modEq_four with h0 | h1
      · exfalso
        exact h2_q (dvd_trans ⟨2, by norm_num⟩ (Int.dvd_of_emod_eq_zero h0))
      · exact h1
    rw [DirichletCharacter.associatedFundamentalDiscr_of_even heven_q] at hmod4_q
    omega
  have hD₁_eq : χ₈.associatedFundamentalDiscr = 8 :=
    DirichletCharacter.associatedFundamentalDiscr_of_even heven8
  have hD₁ : (8 : ℤ).IsFundamentalDiscr :=
    hD₁_eq ▸ DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim8 hquad8
  have hD₂_eq : χ_q.associatedFundamentalDiscr = -(q : ℤ) := by
    rw [DirichletCharacter.associatedFundamentalDiscr_def, ite_eq_right hodd_q]
  have hD₂ : (-(q : ℤ)).IsFundamentalDiscr :=
    hD₂_eq ▸ DirichletCharacter.isFundamentalDiscr_associatedFundamentalDiscr hprim_q hquad_q
  have hcop_8q : IsCoprime (8 : ℤ) (-(q : ℤ)) :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_left.mpr hq_odd).pow_left 3)).neg_right
  let D : ℤ := (8 : ℤ) * (-(q : ℤ))
  have hD : D.IsFundamentalDiscr := hD₁.mul hD₂ hcop_8q
  have hD_abs : D.natAbs = 8 * q := by
    dsimp only [D]
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    rfl
  have : NeZero D.natAbs := hD.neZero_natAbs
  let ψ : DirichletCharacter ℂ (8 * q) :=
    DirichletCharacter.changeLevel (dvd_of_eq hD_abs)
      (TauCeti.kroneckerChar ℂ D hD.modEq_four hD.ne_zero)
  have hχ_eq : χ = ψ := by
    refine MulChar.ext fun u ↦ ?_
    set k : ℕ := (u : ZMod (8 * q)).val
    have hcop_nat : Nat.Coprime k (8 * q) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [k, ZMod.natCast_zmod_val] using u.isUnit)
    have hcop_all : IsCoprime (k : ℤ) ((8 * q : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_nat
    have hu_cast : (u : ZMod (8 * q)) = ((k : ℤ) : ZMod (8 * q)) := by simp [k]
    dsimp only [χ, ψ]
    rw [MulChar.mul_apply, hu_cast,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_all,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_all,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_all,
      DirichletCharacter.apply_intCast_eq_kroneckerSym hprim8 hquad8,
      DirichletCharacter.apply_intCast_eq_kroneckerSym hprim_q hquad_q,
      hD₁_eq, hD₂_eq, TauCeti.kroneckerChar_intCast, ← Int.cast_mul,
      ← TauCeti.kroneckerSym_mul_left (by norm_num)
        (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (NeZero.ne q)))]
  have hχ_prim : χ.IsPrimitive := by
    rw [hχ_eq, DirichletCharacter.isPrimitive_def]
    dsimp only [ψ]
    rw [DirichletCharacter.conductor_changeLevel,
      DirichletCharacter.conductor_kroneckerChar_eq_natAbs hD, hD_abs]
  have hχ_quad : χ.IsQuadratic := by
    rw [hχ_eq]
    exact (TauCeti.kroneckerChar_isQuadratic _ _).changeLevel _
  have hχ_odd : ¬ χ.Even := by
    rw [hχ_eq, DirichletCharacter.Even]
    dsimp only [ψ]
    have hcop_neg1 : IsCoprime (-1 : ℤ) ((8 * q : ℕ) : ℤ) := isCoprime_one_left.neg_left
    rw [show (-1 : ZMod (8 * q)) = ((-1 : ℤ) : ZMod (8 * q)) by simp,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop_neg1,
      Int.cast_neg, Int.cast_one, TauCeti.kroneckerChar_neg_one,
      Int.sign_eq_neg_one_of_neg (by dsimp only [D]; nlinarith [hq_odd.pos])]
    norm_num
  obtain ⟨hgs_val, hgs_sq⟩ := gaussSum_of_isPrimitive_isQuadratic_odd hχ_prim hχ_quad hχ_odd
  exact ⟨hχ_prim, hχ_quad, hχ_odd, hgs_val, hgs_sq⟩

/-- Explicit Gauss sum `τ(χ₄) = 2i` for the odd primitive quadratic character modulo `4`. -/
theorem gaussSum_mod_four_odd :
    ∃ χ₄ : DirichletCharacter ℂ 4, χ₄.IsPrimitive ∧ χ₄.IsQuadratic ∧ ¬ χ₄.Even ∧
      gaussSumStd χ₄ = 2 * Complex.I := by
  obtain ⟨χ₄, hprim, hquad, hodd, _, _⟩ := DirichletCharacter.witness_primitive_quadratic_neg_four
  have hnot_even : ¬ χ₄.Even := fun heven ↦ by
    rw [DirichletCharacter.Even] at heven
    rw [DirichletCharacter.Odd] at hodd
    exact (by norm_num : (1 : ℂ) ≠ -1) (heven.symm.trans hodd)
  have hgs := (gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hnot_even).1
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hsqrt4] at hgs
  exact ⟨χ₄, hprim, hquad, hnot_even, by rw [hgs]; push_cast; ring⟩

/-- Explicit Gauss sum `τ(χ₈) = 2√2` for the even primitive quadratic character modulo `8`. -/
theorem gaussSum_mod_eight_even :
    ∃ χ₈ : DirichletCharacter ℂ 8, χ₈.IsPrimitive ∧ χ₈.IsQuadratic ∧ χ₈.Even ∧
      gaussSumStd χ₈ = 2 * (Real.sqrt 2 : ℂ) := by
  classical
  obtain ⟨χ₈, hprim, hquad, heven, _, _⟩ := DirichletCharacter.witness_primitive_quadratic_eight
  have hgs := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
    hprim hquad
  rw [← gaussSumStd_def, ite_eq_left heven, pow_zero, one_mul,
    show ((8 : ℕ) : ℂ) = ((8 : ℝ) : ℂ) by norm_cast, cpow_half_of_pos (by norm_num)] at hgs
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [hsqrt8] at hgs
  exact ⟨χ₈, hprim, hquad, heven, by rw [hgs]; push_cast; rfl⟩

/-! ### Ramanujan sum second moment and character orthogonality -/

/-- Bridge identifying the coprime exponential sum `∑_{a=1, (a,q)=1}^q e(ak/q)` with
`ZMod.ramanujanSum q k`. -/
theorem sum_coprime_eAdd_eq_ramanujanSum (q : ℕ) [NeZero q] (k : ℕ) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        eAdd (((a * k : ℕ) : ℝ) / q) =
      ZMod.ramanujanSum q (k : ZMod q) := by
  rw [ZMod.ramanujanSum_eq_sum_ite_isUnit,
    ← sum_Icc_one_eq_sum_ZMod q
      (fun x ↦ if IsUnit x then ZMod.stdAddChar ((k : ZMod q) * x) else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : Nat.Coprime a q
  · have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    rw [ite_eq_left ha, ite_eq_left hu, eAdd_natCast_div_eq_stdAddChar]
    push_cast
    rw [mul_comm]
  · have hu : ¬ IsUnit (a : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
    rw [ite_eq_right ha, ite_eq_right hu]

/-- When `2 ≤ q`, filtering `Icc 1 (q - 1)` by `Nat.Coprime a q` agrees with filtering
`Icc 1 q`. -/
theorem filter_Icc_pred_coprime_eq {q : ℕ} (hq : 2 ≤ q) :
    (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.Coprime a q) =
      (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q) := by
  have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  have hnc : ¬ Nat.Coprime q q := by
    rw [Nat.coprime_self]
    omega
  rw [ite_eq_right hnc]

/-- Second moment of coprime additive exponential sums: for every integer `q ≥ 2`,
`∑_{k=1}^q (∑_{a=1, (a,q)=1}^{q-1} e(ak/q))² = q * φ(q)`. -/
theorem lemma6_part1_ramanujan_sq {q : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 q,
        (∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.Coprime a q),
          eAdd (((a * k : ℕ) : ℝ) / q)) ^ 2 =
      (q : ℂ) * (q.totient : ℂ) := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  let S := (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.Coprime a q)
  have hsq : ∀ k ∈ Finset.Icc 1 q,
      (∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / q)) ^ 2 =
        ∑ a ∈ S, ∑ b ∈ S, eAdd (((k * (a + b) : ℕ) : ℝ) / q) := by
    intro k _
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← eAdd_add, ← add_div]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  have hswap : (∑ a ∈ S, ∑ k ∈ Finset.Icc 1 q, ∑ b ∈ S,
      eAdd (((k * (a + b) : ℕ) : ℝ) / q)) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ k ∈ Finset.Icc 1 q, eAdd (((k * (a + b) : ℕ) : ℝ) / q) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap]
  have hinner : ∀ a ∈ S,
      (∑ b ∈ S, ∑ k ∈ Finset.Icc 1 q, eAdd (((k * (a + b) : ℕ) : ℝ) / q)) = (q : ℂ) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, ha_cop⟩
    rw [Finset.mem_Icc] at haI
    have hqa_mem : q - a ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hu : IsUnit ((q - a : ℕ) : ZMod q) := by
        have hcast : ((q - a : ℕ) : ZMod q) = -(a : ZMod q) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rw [hcast]
        exact ((ZMod.isUnit_iff_coprime a q).mpr ha_cop).neg
      exact (ZMod.isUnit_iff_coprime (q - a) q).mp hu
    have hterm : ∀ b ∈ S,
        (∑ k ∈ Finset.Icc 1 q, eAdd (((k * (a + b) : ℕ) : ℝ) / q)) =
          if b = q - a then (q : ℂ) else 0 := by
      intro b hb
      have hbI := (Finset.mem_filter.mp hb).1
      rw [Finset.mem_Icc] at hbI
      rw [lemma2_nat_exp_sum_orthogonality q hq_pos (a + b)]
      have hdvd_iff : q ∣ a + b ↔ b = q - a := by
        refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by omega⟩⟩
        have hab_lt : a + b < q * 2 := by omega
        rcases c with _ | _ | k
        · omega
        · omega
        · exfalso
          have hge : q * 2 ≤ q * (k + 1 + 1) := Nat.mul_le_mul_left q (by omega)
          omega
      by_cases hb_eq : b = q - a
      · rw [ite_eq_left (hdvd_iff.mpr hb_eq), ite_eq_left hb_eq]
        norm_cast
      · rw [ite_eq_right (mt hdvd_iff.mp hb_eq), ite_eq_right hb_eq]
        norm_cast
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (q - a), ite_eq_left hqa_mem]
  have hS_card : S.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    have hrange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnc0 : ¬ q.Coprime 0 := by
      rw [Nat.coprime_zero_right]
      omega
    have hcomm : (Finset.Icc 1 (q - 1)).filter (fun a ↦ q.Coprime a) = S :=
      Finset.filter_congr fun _ _ ↦ Nat.coprime_comm
    rw [hrange, Finset.filter_insert, ite_eq_right hnc0, hcomm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hS_card, mul_comm]

/-- Orthogonality of a primitive Dirichlet character against the coprime additive exponential sum:
for every integer `q ≥ 2` and every primitive Dirichlet character `χ` modulo `q`,
`∑_{k=1}^q χ(k) ∑_{a=1, (a,q)=1}^{q-1} e(ak/q) = 0`. -/
theorem lemma6_part2_char_ramanujan_orthog {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    ∑ k ∈ Finset.Icc 1 q, χ (k : ZMod q) *
        (∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.Coprime a q),
          eAdd (((a * k : ℕ) : ℝ) / q)) = 0 := by
  have : NeZero q := ⟨by omega⟩
  simp_rw [filter_Icc_pred_coprime_eq hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ℕ, ∑ k ∈ Finset.Icc 1 q, χ (k : ZMod q) * eAdd (((a * k : ℕ) : ℝ) / q) =
      star (χ (a : ZMod q)) * gaussSumStd χ := fun a ↦ by
    have hshift := lemma4_gaussSum_shift hprim (a : ℤ)
    have hcast : ∀ k : ℕ, (((a : ℤ) * (k : ℤ) : ℤ) : ℝ) = ((a * k : ℕ) : ℝ) := fun k ↦ by
      push_cast; rfl
    simpa [hcast] using hshift
  simp_rw [hinner, ← Finset.sum_mul]
  have hsum_star : ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
      star (χ (a : ZMod q)) = 0 := by
    rw [Finset.sum_filter]
    have hcongr : ∑ a ∈ Finset.Icc 1 q,
        (if Nat.Coprime a q then star (χ (a : ZMod q)) else 0) =
        ∑ a ∈ Finset.Icc 1 q, (starRingEnd ℂ) (χ (a : ZMod q)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : Nat.Coprime a q
      · simp [ha]
      · have hu : ¬ IsUnit (a : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
        simp [ha, MulChar.map_nonunit _ hu]
    rw [hcongr, ← map_sum, sum_Icc_one_eq_sum_ZMod]
    have hchi_ne : χ ≠ 1 := by
      intro h1
      rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
      omega
    rw [MulChar.sum_eq_zero_of_ne_one hchi_ne, map_zero]
  rw [hsum_star, zero_mul]

/-- Coprime-sum orthogonality over `1 ≤ a ≤ q` for `q ≥ 2` and primitive `χ`. -/
theorem lemma6_part2_char_ramanujan_orthog_Icc {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    ∑ k ∈ Finset.Icc 1 q, χ (k : ZMod q) *
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
          eAdd (((a * k : ℕ) : ℝ) / q)) = 0 := by
  simpa only [filter_Icc_pred_coprime_eq hq] using lemma6_part2_char_ramanujan_orthog hq hprim

end Papers.arxiv_1407_7289
