module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Taylor's formula and
   integral inequalities for conformable fractional derivatives", arXiv:1409.5888 (v1),
   https://arxiv.org/abs/1409.5888. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1409_5888.Taylor

/-!
# Conformable Taylor Remainder and Integral Identities

Formalizes Section 3 of Douglas R. Anderson, *Taylor's formula and integral inequalities for
conformable fractional derivatives* (`arXiv:1409.5888v1`, `main.tex`,
lines 283–338): the conformable Taylor remainder `R_{n, f}(t, s)` (on arbitrary subsets `S` and on
`[0, ∞)`), its integral representation `\eqref{remain}`, the recursive integral splitting identity
of Lemma 3.1, the endpoint integral identities of Corollary 3.2, and
intended-domain exponential witnesses. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for arbitrary orders `α > 0`, generalizing the
source restriction `α ∈ (0, 1]`.

## Main declarations

- `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_def`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_ofNat`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_zero`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_negSucc`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_neg_one`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_succ`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_of_eq_add_one`.
- `Papers.arxiv_1409_5888.conformableTaylorRemainder`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_def`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_apply`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_ofNat`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_zero`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_neg_one`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_succ`.
- `Papers.arxiv_1409_5888.continuousOn_conformableTaylorRemainderWithin`,
  `Papers.arxiv_1409_5888.continuousOn_conformableTaylorRemainder`.
- `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_Icc_eq_integral`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_eq_integral`.
- `Papers.arxiv_1409_5888.integral_conformableTaylorRemainderWithin_Icc`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder`.
- `Papers.arxiv_1409_5888.integral_conformableTaylorRemainderWithin_Icc_left`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainderWithin_Icc_right`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder_left`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder_right`.
- `Papers.arxiv_1409_5888.conformableTaylorRemainder_exp_witness`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder_exp_witness`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder_right_exp_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1409.5888v1`, Section 3,
lines 283–338):
- Conformable Taylor remainder and integral representation (`\eqref{remain}`, lines 285–292):
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainder`,
  `Papers.arxiv_1409_5888.conformableTaylorRemainderWithin_Icc_eq_integral`, and
  `Papers.arxiv_1409_5888.conformableTaylorRemainder_eq_integral`.
- Remainder integral splitting identity (`\label{l6}`, lines 298–330):
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainderWithin_Icc` and
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder`.
- Endpoint remainder integral identities (`\label{c7}`, lines 332–338):
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainderWithin_Icc_left`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainderWithin_Icc_right`,
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder_left`, and
  `Papers.arxiv_1409_5888.integral_conformableTaylorRemainder_right`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped Interval

namespace Papers.arxiv_1409_5888

/-! ### Conformable Taylor Remainder Definition and Basic API -/

section TaylorRemainderDef

/-- Conformable Taylor remainder of order `n : ℤ` centered at `t` within `S`, evaluated at `s`:
for negative integer orders `n < 0` (`Int.negSucc _`), this equals `f s`; for nonnegative integer
orders `n = (m : ℤ)`, this subtracts the degree-`m` conformable Taylor polynomial centered at `t`
from `f s`. -/
noncomputable def conformableTaylorRemainderWithin (α : ℝ) (n : ℤ) (f : ℝ → ℝ) (S : Set ℝ)
    (t s : ℝ) : ℝ :=
  match n with
  | Int.ofNat m => f s - ∑ k ∈ Finset.range (m + 1),
      (iteratedConformableDerivWithin α k f S t / (Nat.factorial k : ℝ)) *
        ((s ^ α - t ^ α) / α) ^ k
  | Int.negSucc _ => f s

/-- Global conformable Taylor remainder of order `n : ℤ` centered at `t` on `[0, ∞)`, evaluated
at `s`. -/
noncomputable def conformableTaylorRemainder (α : ℝ) (n : ℤ) (f : ℝ → ℝ) (t s : ℝ) : ℝ :=
  conformableTaylorRemainderWithin α n f (Ici 0) t s

/-- Definitional unfolding of `conformableTaylorRemainderWithin`. -/
lemma conformableTaylorRemainderWithin_def (α : ℝ) (n : ℤ) (f : ℝ → ℝ) (S : Set ℝ) (t s : ℝ) :
    conformableTaylorRemainderWithin α n f S t s =
      match n with
      | Int.ofNat m => f s - ∑ k ∈ Finset.range (m + 1),
          (iteratedConformableDerivWithin α k f S t / (Nat.factorial k : ℝ)) *
            ((s ^ α - t ^ α) / α) ^ k
      | Int.negSucc _ => f s := rfl

/-- Evaluation of `conformableTaylorRemainderWithin` at a nonnegative integer order
`m : ℕ`. -/
@[simp, grind =]
theorem conformableTaylorRemainderWithin_ofNat (α : ℝ) (m : ℕ) (f : ℝ → ℝ) (S : Set ℝ)
    (t s : ℝ) :
    conformableTaylorRemainderWithin α (m : ℤ) f S t s =
      f s - ∑ k ∈ Finset.range (m + 1),
        (iteratedConformableDerivWithin α k f S t / (Nat.factorial k : ℝ)) *
          ((s ^ α - t ^ α) / α) ^ k := rfl

/-- Evaluation of `conformableTaylorRemainderWithin` at order `0`. -/
@[simp, grind =]
theorem conformableTaylorRemainderWithin_zero (α : ℝ) (f : ℝ → ℝ) (S : Set ℝ) (t s : ℝ) :
    conformableTaylorRemainderWithin α 0 f S t s = f s - f t := by
  rw [← Nat.cast_zero, conformableTaylorRemainderWithin_ofNat]
  simp

/-- Evaluation of `conformableTaylorRemainderWithin` at any negative integer order
`Int.negSucc k`. -/
@[simp, grind =]
theorem conformableTaylorRemainderWithin_negSucc (α : ℝ) (k : ℕ) (f : ℝ → ℝ) (S : Set ℝ)
    (t s : ℝ) :
    conformableTaylorRemainderWithin α (Int.negSucc k) f S t s = f s := rfl

/-- Evaluation of `conformableTaylorRemainderWithin` at order `-1`. -/
@[simp, grind =]
theorem conformableTaylorRemainderWithin_neg_one (α : ℝ) (f : ℝ → ℝ) (S : Set ℝ) (t s : ℝ) :
    conformableTaylorRemainderWithin α (-1) f S t s = f s := rfl

/-- Function-level definitional identity for `conformableTaylorRemainder`. -/
lemma conformableTaylorRemainder_def (α : ℝ) (n : ℤ) (f : ℝ → ℝ) :
    conformableTaylorRemainder α n f =
      fun t s ↦ conformableTaylorRemainderWithin α n f (Ici 0) t s := rfl

/-- Pointwise evaluation of `conformableTaylorRemainder`. -/
@[simp, grind =]
theorem conformableTaylorRemainder_apply (α : ℝ) (n : ℤ) (f : ℝ → ℝ) (t s : ℝ) :
    conformableTaylorRemainder α n f t s = conformableTaylorRemainderWithin α n f (Ici 0) t s :=
  rfl

/-- Evaluation of `conformableTaylorRemainder` at a nonnegative integer order `m : ℕ`. -/
theorem conformableTaylorRemainder_ofNat (α : ℝ) (m : ℕ) (f : ℝ → ℝ) (t s : ℝ) :
    conformableTaylorRemainder α (m : ℤ) f t s =
      f s - ∑ k ∈ Finset.range (m + 1),
        (iteratedConformableDeriv α k f t / (Nat.factorial k : ℝ)) *
          ((s ^ α - t ^ α) / α) ^ k := rfl

/-- Evaluation of `conformableTaylorRemainder` at order `0`. -/
theorem conformableTaylorRemainder_zero (α : ℝ) (f : ℝ → ℝ) (t s : ℝ) :
    conformableTaylorRemainder α 0 f t s = f s - f t :=
  conformableTaylorRemainderWithin_zero α f (Ici 0) t s

/-- Evaluation of `conformableTaylorRemainder` at order `-1`. -/
theorem conformableTaylorRemainder_neg_one (α : ℝ) (f : ℝ → ℝ) (t s : ℝ) :
    conformableTaylorRemainder α (-1) f t s = f s := rfl

/-- Step recurrence relating `conformableTaylorRemainderWithin` at order `(k : ℤ)` and
`(k : ℤ) - 1` for `k : ℕ`. -/
theorem conformableTaylorRemainderWithin_succ (α : ℝ) (k : ℕ) (f : ℝ → ℝ) (S : Set ℝ)
    (t s : ℝ) :
    conformableTaylorRemainderWithin α (k : ℤ) f S t s =
      conformableTaylorRemainderWithin α ((k : ℤ) - 1) f S t s -
        (iteratedConformableDerivWithin α k f S t / (Nat.factorial k : ℝ)) *
          ((s ^ α - t ^ α) / α) ^ k := by
  cases k with
  | zero =>
    rw [← Nat.cast_zero, conformableTaylorRemainderWithin_ofNat]
    simp only [Nat.cast_zero, zero_sub, zero_add, Finset.sum_range_one,
      conformableTaylorRemainderWithin_neg_one]
  | succ k =>
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub, conformableTaylorRemainderWithin_ofNat, conformableTaylorRemainderWithin_ofNat,
      Finset.sum_range_succ]
    ring

/-- Step recurrence for `conformableTaylorRemainderWithin` parameterized by `(m : ℤ) = n + 1`. -/
theorem conformableTaylorRemainderWithin_of_eq_add_one {α : ℝ} {n : ℤ} {m : ℕ}
    (f : ℝ → ℝ) (S : Set ℝ) (t s : ℝ) (hm : (m : ℤ) = n + 1) :
    conformableTaylorRemainderWithin α (m : ℤ) f S t s =
      conformableTaylorRemainderWithin α n f S t s -
        (iteratedConformableDerivWithin α m f S t / (Nat.factorial m : ℝ)) *
          ((s ^ α - t ^ α) / α) ^ m := by
  obtain rfl : n = (m : ℤ) - 1 := eq_sub_of_add_eq hm.symm
  exact conformableTaylorRemainderWithin_succ α m f S t s

/-- Step recurrence relating `conformableTaylorRemainder` at order `(k : ℤ)` and `(k : ℤ) - 1`
for `k : ℕ`. -/
theorem conformableTaylorRemainder_succ (α : ℝ) (k : ℕ) (f : ℝ → ℝ) (t s : ℝ) :
    conformableTaylorRemainder α (k : ℤ) f t s =
      conformableTaylorRemainder α ((k : ℤ) - 1) f t s -
        (iteratedConformableDeriv α k f t / (Nat.factorial k : ℝ)) *
          ((s ^ α - t ^ α) / α) ^ k :=
  conformableTaylorRemainderWithin_succ α k f (Ici 0) t s

/-- Continuity of `s ↦ conformableTaylorRemainderWithin α n f S t s` on `S` when `α > 0` and
`f` is continuous on `S`. -/
theorem continuousOn_conformableTaylorRemainderWithin {α : ℝ} {n : ℤ} {f : ℝ → ℝ} {S : Set ℝ}
    {t : ℝ} (hα : 0 < α) (hf : ContinuousOn f S) :
    ContinuousOn (fun s ↦ conformableTaylorRemainderWithin α n f S t s) S := by
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, conformableTaylorRemainderWithin_ofNat]
    refine hf.sub (continuousOn_finsetSum _ fun k _ ↦ ?_)
    exact continuousOn_const.mul
      (((((continuous_rpow_const hα.le).sub continuous_const).div_const α).pow k).continuousOn)
  | negSucc k =>
    simpa only [conformableTaylorRemainderWithin_negSucc] using hf

/-- Continuity of `s ↦ conformableTaylorRemainder α n f t s` on `[0, ∞)` when `α > 0` and `f`
is continuous on `[0, ∞)`. -/
theorem continuousOn_conformableTaylorRemainder {α : ℝ} {n : ℤ} {f : ℝ → ℝ} {t : ℝ}
    (hα : 0 < α) (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun s ↦ conformableTaylorRemainder α n f t s) (Ici 0) :=
  continuousOn_conformableTaylorRemainderWithin hα hf

end TaylorRemainderDef

/-! ### Integral Representation of the Remainder -/

section RemainderIntegral

/-- Integral representation of `conformableTaylorRemainderWithin` on `[a, b]` for `α > 0`,
`0 ≤ a < b`, `t, s ∈ [a, b]`, `m : ℕ`, `f` of conformable differentiability order `m + 1` on
`[a, b]` (right-continuous at `0` if `a = 0`), with `α`-fractionally integrable `(m + 1)`-th
derivative from `t` to `s`. -/
theorem conformableTaylorRemainderWithin_Icc_eq_integral {α a b t s : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hf : ConformableDiffOrderOn α (m + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (m + 1) f (Icc a b)) t s) :
    conformableTaylorRemainderWithin α (m : ℤ) f (Icc a b) t s =
      (1 / (Nat.factorial m : ℝ)) * conformableIntegral α
        (fun τ ↦ ((s ^ α - τ ^ α) / α) ^ m *
          iteratedConformableDerivWithin α (m + 1) f (Icc a b) τ) t s := by
  rw [conformableTaylorRemainderWithin_ofNat,
    conformable_taylor_formula_Icc hα ha hab ht hs hf hf0 hf_int]
  ring

/-- Global integral representation of `conformableTaylorRemainder` on `[0, ∞)` for `α > 0`,
`t, s ≥ 0`, `m : ℕ`, `f` of conformable differentiability order `m + 1` on `[0, ∞)` with
`ContinuousWithinAt f (Ici 0) 0`, and `α`-fractionally integrable `(m + 1)`-th derivative from
`t` to `s`. -/
theorem conformableTaylorRemainder_eq_integral {α t s : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hf : ConformableDiffOrderOn α (m + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α (m + 1) f) t s) :
    conformableTaylorRemainder α (m : ℤ) f t s =
      (1 / (Nat.factorial m : ℝ)) * conformableIntegral α
        (fun τ ↦ ((s ^ α - τ ^ α) / α) ^ m *
          iteratedConformableDeriv α (m + 1) f τ) t s := by
  rw [conformableTaylorRemainder_ofNat, conformable_taylor_formula hα ht hs hf hf0 hf_int]
  ring

end RemainderIntegral

/-! ### Remainder Integral Splitting Identity and Endpoint Corollaries -/

section RemainderSplitting

private lemma hasConformableDerivAt_of_conformableDiffOrderOn_Icc {α a b : ℝ} {k n : ℕ}
    {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α n f (Icc a b))
    (hk : k < n) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasConformableDerivAt α (iteratedConformableDerivWithin α k f (Icc a b))
      (iteratedConformableDerivWithin α (k + 1) f (Icc a b) τ) τ := by
  have hτ_pos : 0 < τ := ha.trans_lt hτ.1
  have hτ_mem : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
  obtain ⟨d, hd⟩ := hf k hk τ hτ_mem
  rw [iteratedConformableDerivWithin_succ_left,
    hd.conformableDerivWithin_of_pos hτ_pos (uniqueDiffOn_Icc hab τ hτ_mem)]
  exact (hasConformableDerivAt_iff_hasDerivAt hτ_pos).mpr
    ((hd.hasDerivWithinAt hτ_pos).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))

private lemma hasConformableDerivAt_sub_rpow_pow_div_factorial {α t : ℝ} (k : ℕ) (hα : 0 < α)
    {τ : ℝ} (hτ : 0 < τ) :
    HasConformableDerivAt α
      (fun x ↦ ((t ^ α - x ^ α) / α) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (-(((t ^ α - τ ^ α) / α) ^ k / (Nat.factorial k : ℝ))) τ := by
  have hbase : HasConformableDerivAt α
      (fun x ↦ conformableTime α t - conformableTime α x) (-1) τ := by
    have hsub := (hasConformableDerivAt_const hτ.le (conformableTime α t)).sub
      (hasConformableDerivAt_conformableTime hα hτ.le)
    rw [zero_sub] at hsub
    exact hsub
  have hpow := (hbase.pow hτ (k + 1)).const_mul (1 / (Nat.factorial (k + 1) : ℝ))
  have heq : EqOn
      (fun x ↦ (1 / (Nat.factorial (k + 1) : ℝ)) *
        (conformableTime α t - conformableTime α x) ^ (k + 1))
      (fun x ↦ ((t ^ α - x ^ α) / α) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) (Ici 0) :=
    fun x _ ↦ by simp only [conformableTime_def, ← sub_div]; ring
  convert hpow.congr heq using 1
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [Nat.add_sub_cancel, conformableTime_def, ← sub_div, Nat.factorial_succ]
  push_cast
  field_simp [hk1, hfac]

private lemma conformableIntegral_rpow_sub_div_pow {α c x y : ℝ} (k : ℕ) (hα : 0 < α)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    conformableIntegral α (fun s ↦ ((s ^ α - c ^ α) / α) ^ k) x y =
      (((y ^ α - c ^ α) / α) ^ (k + 1) - ((x ^ α - c ^ α) / α) ^ (k + 1)) / (k + 1 : ℝ) := by
  have heq : (fun s : ℝ ↦ ((s ^ α - c ^ α) / α) ^ k) =
      fun s ↦ (1 / α ^ k) * (s ^ α - c ^ α) ^ k := by
    ext s; rw [div_pow]; ring
  rw [heq, conformableIntegral_const_mul, conformableIntegral_rpow_sub_pow (c ^ α) k hα hx hy]
  have hαk : α ^ k ≠ 0 := pow_ne_zero k hα.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, div_pow]
  field_simp [hα.ne', hαk, hk1]
  ring

private lemma conformableTaylorRemainderWithin_Icc_eq {α a b : ℝ} {n : ℤ} {m : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Ici 0)) {c s : ℝ} (hc : c ∈ Icc a b) :
    conformableTaylorRemainderWithin α n f (Icc a b) c s =
      conformableTaylorRemainder α n f c s := by
  cases m with
  | zero =>
    obtain rfl : n = -1 := by omega
    rfl
  | succ k =>
    obtain rfl : n = (k : ℤ) := by omega
    simp only [conformableTaylorRemainderWithin_ofNat, conformableTaylorRemainder_ofNat]
    refine congrArg (f s - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_le : j ≤ k + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ k)
    rw [iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf hj_le hc]

/-- Remainder integral splitting identity on `[a, b]` for `α > 0`, `0 ≤ a < b`, `t ∈ [a, b]`,
`n : ℤ` and `m : ℕ` with `(m : ℤ) = n + 1`, `f` of conformable differentiability order `m` on
`[a, b]` (right-continuous at `0` if `a = 0`), and `α`-fractionally integrable `m`-th derivative
on `[a, b]`. -/
theorem integral_conformableTaylorRemainderWithin_Icc {α a b t : ℝ} {n : ℤ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (ht : t ∈ Icc a b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α m f (Icc a b)) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDerivWithin α m f (Icc a b) s / (Nat.factorial m : ℝ)) *
        ((t ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainderWithin α n f (Icc a b) a s) a t +
      conformableIntegral α (fun s ↦ conformableTaylorRemainderWithin α n f (Icc a b) b s) t b := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = -1 := by omega
    have ht_u : t ∈ [[a, b]] := uIcc_of_le hab.le ▸ ht
    simp only [iteratedConformableDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one, conformableTaylorRemainderWithin_neg_one]
    simp only [iteratedConformableDerivWithin_zero] at hf_int
    exact (conformableIntegral_add_adjacent (hf_int.mono_set (uIcc_subset_uIcc_left ht_u))
      (hf_int.mono_set (uIcc_subset_uIcc_right ht_u))).symm
  | succ k ih =>
    obtain rfl : n = (k : ℤ) := by omega
    let v : ℝ → ℝ := iteratedConformableDerivWithin α k f (Icc a b)
    have hv_cont : ContinuousOn v (Icc a b) :=
      hf.continuousOn_Icc ha hab (Nat.lt_succ_self k) fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
    have hv_int : AlphaFractionalIntegrable α v a b :=
      ContinuousOn.alphaFractionalIntegrable hα (by rwa [uIcc_of_le hab.le])
    have h_ih := ih (by omega : (k : ℤ) = ((k : ℤ) - 1) + 1) (hf.of_le (Nat.le_succ k)) hv_int
    let u : ℝ → ℝ := fun s ↦ ((t ^ α - s ^ α) / α) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
    let u' : ℝ → ℝ := fun s ↦ -(((t ^ α - s ^ α) / α) ^ k / (Nat.factorial k : ℝ))
    have hu_cont : Continuous u :=
      (((((continuous_const.sub (continuous_rpow_const hα.le)).div_const α).pow
        (k + 1)).div_const _))
    have hu'_cont : Continuous u' :=
      (((((continuous_const.sub (continuous_rpow_const hα.le)).div_const α).pow k).div_const
        _).neg)
    have hibp := conformableIntegral_mul_eq_sub_of_hasConformableDerivAt hα ha (ha.trans hab.le)
      hu_cont.continuousOn (by rwa [uIcc_of_le hab.le])
      (fun τ hτ ↦ hasConformableDerivAt_sub_rpow_pow_div_factorial k hα
        (ha.trans_lt (min_eq_left hab.le ▸ hτ.1)))
      (fun τ hτ ↦ hasConformableDerivAt_of_conformableDiffOrderOn_Icc ha hab hf
        (Nat.lt_succ_self k) (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hτ))
      (ContinuousOn.alphaFractionalIntegrable hα hu'_cont.continuousOn) hf_int
    have hlhs_eq : conformableIntegral α
          (fun s ↦ (iteratedConformableDerivWithin α (k + 1) f (Icc a b) s /
            (Nat.factorial (k + 1) : ℝ)) * ((t ^ α - s ^ α) / α) ^ (k + 1)) a b =
        conformableIntegral α
          (fun s ↦ u s * iteratedConformableDerivWithin α (k + 1) f (Icc a b) s) a b :=
      conformableIntegral_congr fun s _ ↦ by dsimp only [u]; ring
    have hneg_int : conformableIntegral α (fun s ↦ u' s * v s) a b =
        -conformableIntegral α
          (fun s ↦ (v s / (Nat.factorial k : ℝ)) * ((t ^ α - s ^ α) / α) ^ k) a b := by
      rw [← conformableIntegral_neg]
      refine conformableIntegral_congr fun s _ ↦ ?_
      dsimp only [Pi.neg_apply, u', v]
      ring
    have hf_cont : ContinuousOn f (Icc a b) :=
      hf.continuousOn_Icc ha hab (Nat.zero_lt_succ k) fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
    have hrem_cont : ∀ c, ContinuousOn
        (fun s ↦ conformableTaylorRemainderWithin α ((k : ℤ) - 1) f (Icc a b) c s) (Icc a b) :=
      fun c ↦ continuousOn_conformableTaylorRemainderWithin hα hf_cont
    have hterm_cont : ∀ c, Continuous fun s ↦
        (v c / (Nat.factorial k : ℝ)) * ((s ^ α - c ^ α) / α) ^ k := fun c ↦
      continuous_const.mul
        ((((continuous_rpow_const hα.le).sub continuous_const).div_const α).pow k)
    have hsplit_at : conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α (k : ℤ) f (Icc a b) a s) a t =
        conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α ((k : ℤ) - 1) f (Icc a b) a s) a t -
        conformableIntegral α
          (fun s ↦ (v a / (Nat.factorial k : ℝ)) * ((s ^ α - a ^ α) / α) ^ k) a t := by
      have hcongr : conformableIntegral α
            (fun s ↦ conformableTaylorRemainderWithin α (k : ℤ) f (Icc a b) a s) a t =
          conformableIntegral α
            ((fun s ↦ conformableTaylorRemainderWithin α ((k : ℤ) - 1) f (Icc a b) a s) -
              fun s ↦ (v a / (Nat.factorial k : ℝ)) * ((s ^ α - a ^ α) / α) ^ k) a t :=
        conformableIntegral_congr fun s _ ↦
          conformableTaylorRemainderWithin_succ α k f (Icc a b) a s
      rw [hcongr, conformableIntegral_sub]
      · exact ContinuousOn.alphaFractionalIntegrable hα
          ((hrem_cont a).mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht))
      · exact ContinuousOn.alphaFractionalIntegrable hα (hterm_cont a).continuousOn
    have hsplit_tb : conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α (k : ℤ) f (Icc a b) b s) t b =
        conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α ((k : ℤ) - 1) f (Icc a b) b s) t b -
        conformableIntegral α
          (fun s ↦ (v b / (Nat.factorial k : ℝ)) * ((s ^ α - b ^ α) / α) ^ k) t b := by
      have hcongr : conformableIntegral α
            (fun s ↦ conformableTaylorRemainderWithin α (k : ℤ) f (Icc a b) b s) t b =
          conformableIntegral α
            ((fun s ↦ conformableTaylorRemainderWithin α ((k : ℤ) - 1) f (Icc a b) b s) -
              fun s ↦ (v b / (Nat.factorial k : ℝ)) * ((s ^ α - b ^ α) / α) ^ k) t b :=
        conformableIntegral_congr fun s _ ↦
          conformableTaylorRemainderWithin_succ α k f (Icc a b) b s
      rw [hcongr, conformableIntegral_sub]
      · exact ContinuousOn.alphaFractionalIntegrable hα
          ((hrem_cont b).mono (uIcc_subset_Icc ht (right_mem_Icc.mpr hab.le)))
      · exact ContinuousOn.alphaFractionalIntegrable hα (hterm_cont b).continuousOn
    have hterm_at : conformableIntegral α
          (fun s ↦ (v a / (Nat.factorial k : ℝ)) * ((s ^ α - a ^ α) / α) ^ k) a t = u a * v a := by
      rw [conformableIntegral_const_mul,
        conformableIntegral_rpow_sub_div_pow k hα ha (ha.trans ht.1)]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      dsimp only [u]
      rw [sub_self, zero_div, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
      push_cast
      field_simp [hk1, hfac]
    have hterm_tb : conformableIntegral α
          (fun s ↦ (v b / (Nat.factorial k : ℝ)) * ((s ^ α - b ^ α) / α) ^ k) t b =
        -(u b * v b) := by
      rw [conformableIntegral_const_mul,
        conformableIntegral_rpow_sub_div_pow k hα (ha.trans ht.1) (ha.trans hab.le)]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      dsimp only [u]
      rw [sub_self, zero_div, zero_pow (Nat.succ_ne_zero k), zero_sub, Nat.factorial_succ]
      push_cast
      field_simp [hk1, hfac]
    linarith [hlhs_eq, hibp, hneg_int, h_ih, hsplit_at, hsplit_tb, hterm_at, hterm_tb]

private lemma integral_conformableTaylorRemainder_of_lt {α a b t : ℝ} {n : ℤ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (ht : t ∈ Icc a b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Ici 0)) (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α m f) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDeriv α m f s / (Nat.factorial m : ℝ)) *
        ((t ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f a s) a t +
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f b s) t b := by
  have hf_icc : ConformableDiffOrderOn α m f (Icc a b) := hf.mono_Icc_Ici ha hab
  have heq_Icc : EqOn (iteratedConformableDerivWithin α m f (Icc a b))
      (iteratedConformableDeriv α m f) (Icc a b) :=
    iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl
  have hf_int_icc :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α m f (Icc a b)) a b := by
    rw [alphaFractionalIntegrable_iff] at hf_int ⊢
    refine (intervalIntegrable_congr fun s hs ↦ ?_).mpr hf_int
    rw [heq_Icc (uIcc_of_le hab.le ▸ uIoc_subset_uIcc hs)]
  have hwithin := integral_conformableTaylorRemainderWithin_Icc hα ha hab ht hm hf_icc
    (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1) hf_int_icc
  have hlhs : conformableIntegral α
        (fun s ↦ (iteratedConformableDerivWithin α m f (Icc a b) s / (Nat.factorial m : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α
        (fun s ↦ (iteratedConformableDeriv α m f s / (Nat.factorial m : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ m) a b :=
    conformableIntegral_congr fun s hs ↦ by rw [heq_Icc (uIcc_of_le hab.le ▸ hs)]
  have h1 : conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α n f (Icc a b) a s) a t =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f a s) a t :=
    conformableIntegral_congr fun s _ ↦
      conformableTaylorRemainderWithin_Icc_eq ha hab hm hf (left_mem_Icc.mpr hab.le)
  have h2 : conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α n f (Icc a b) b s) t b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f b s) t b :=
    conformableIntegral_congr fun s _ ↦
      conformableTaylorRemainderWithin_Icc_eq ha hab hm hf (right_mem_Icc.mpr hab.le)
  rwa [hlhs, h1, h2] at hwithin

/-- Global remainder integral splitting identity on `[0, ∞)` for `α > 0`, `a, b ≥ 0`,
`t ∈ [[a, b]]`, `n : ℤ` and `m : ℕ` with `(m : ℤ) = n + 1`, `f` of conformable differentiability
order `m` on `[0, ∞)` with `ContinuousWithinAt f (Ici 0) 0`, and `α`-fractionally integrable
`m`-th derivative on `a..b`. -/
theorem integral_conformableTaylorRemainder {α a b t : ℝ} {n : ℤ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ [[a, b]]) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Ici 0)) (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α m f) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDeriv α m f s / (Nat.factorial m : ℝ)) *
        ((t ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f a s) a t +
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f b s) t b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact integral_conformableTaylorRemainder_of_lt hα ha hab (uIcc_of_le hab.le ▸ ht) hm hf hf0
      hf_int
  · obtain rfl : t = a := by simpa [uIcc_self] using ht
    simp only [conformableIntegral_same, add_zero]
  · have ht_ba : t ∈ Icc b a := by rwa [uIcc_comm, uIcc_of_le hba.le] at ht
    have hba_eq := integral_conformableTaylorRemainder_of_lt hα hb hba ht_ba hm hf hf0 hf_int.symm
    rw [conformableIntegral_symm, conformableIntegral_symm α _ t b,
      conformableIntegral_symm α _ a t] at hba_eq
    linarith [hba_eq]

/-- Left-endpoint remainder integral identity on `[a, b]` (`t = a`). -/
theorem integral_conformableTaylorRemainderWithin_Icc_left {α a b : ℝ} {n : ℤ} {m : ℕ}
    {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α m f (Icc a b)) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDerivWithin α m f (Icc a b) s / (Nat.factorial m : ℝ)) *
        ((a ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainderWithin α n f (Icc a b) b s) a b := by
  have h := integral_conformableTaylorRemainderWithin_Icc hα ha hab (left_mem_Icc.mpr hab.le) hm
    hf hf0 hf_int
  simpa only [conformableIntegral_same, zero_add] using h

/-- Right-endpoint remainder integral identity on `[a, b]` (`t = b`). -/
theorem integral_conformableTaylorRemainderWithin_Icc_right {α a b : ℝ} {n : ℤ} {m : ℕ}
    {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α m f (Icc a b)) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDerivWithin α m f (Icc a b) s / (Nat.factorial m : ℝ)) *
        ((b ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainderWithin α n f (Icc a b) a s) a b := by
  have h := integral_conformableTaylorRemainderWithin_Icc hα ha hab (right_mem_Icc.mpr hab.le) hm
    hf hf0 hf_int
  simpa only [conformableIntegral_same, add_zero] using h

/-- Global left-endpoint remainder integral identity on `[0, ∞)` (`t = a`). -/
theorem integral_conformableTaylorRemainder_left {α a b : ℝ} {n : ℤ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Ici 0)) (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α m f) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDeriv α m f s / (Nat.factorial m : ℝ)) *
        ((a ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f b s) a b := by
  have h := integral_conformableTaylorRemainder hα ha hb left_mem_uIcc hm hf hf0 hf_int
  simpa only [conformableIntegral_same, zero_add] using h

/-- Global right-endpoint remainder integral identity on `[0, ∞)` (`t = b`). -/
theorem integral_conformableTaylorRemainder_right {α a b : ℝ} {n : ℤ} {m : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (m : ℤ) = n + 1)
    (hf : ConformableDiffOrderOn α m f (Ici 0)) (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α m f) a b) :
    conformableIntegral α
      (fun s ↦ (iteratedConformableDeriv α m f s / (Nat.factorial m : ℝ)) *
        ((b ^ α - s ^ α) / α) ^ m) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α n f a s) a b := by
  have h := integral_conformableTaylorRemainder hα ha hb right_mem_uIcc hm hf hf0 hf_int
  simpa only [conformableIntegral_same, add_zero] using h

end RemainderSplitting

/-! ### Intended-Domain Witnesses -/

section Witnesses

private lemma alphaFractionalIntegrable_iterated_exp_half (m : ℕ) :
    AlphaFractionalIntegrable (1 / 2)
      (iteratedConformableDeriv (1 / 2) m (fun x ↦ Real.exp (conformableTime (1 / 2) x))) 0 1 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hcont : ContinuousOn (fun x ↦ Real.exp (conformableTime (1 / 2) x)) (Ici 0) :=
    (Real.continuous_exp.comp (continuous_conformableTime hα.le)).continuousOn
  have hcont_m : ContinuousOn
      (iteratedConformableDeriv (1 / 2) m (fun x ↦ Real.exp (conformableTime (1 / 2) x)))
      (Ici 0) :=
    hcont.congr fun x hx ↦ iteratedConformableDeriv_exp_conformableTime hα m hx
  exact ContinuousOn.alphaFractionalIntegrable hα
    (hcont_m.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact fun _ hx ↦ hx.1))

/-- Intended-domain witness (`α = 1 / 2`, `n = 1`, `t = 0`, `s = 1`): instantiates
`conformableTaylorRemainder_eq_integral` on `f(x) = exp(x ^ (1 / 2) / (1 / 2))` and
evaluates `R_{1, f}(0, 1) = exp 2 - 3`. -/
theorem conformableTaylorRemainder_exp_witness :
    conformableTaylorRemainder (1 / 2) (1 : ℤ)
        (fun x ↦ Real.exp (conformableTime (1 / 2) x)) 0 1 =
      conformableIntegral (1 / 2)
        (fun τ ↦ ((1 ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) *
          Real.exp (conformableTime (1 / 2) τ)) 0 1 ∧
    conformableTaylorRemainder (1 / 2) (1 : ℤ)
        (fun x ↦ Real.exp (conformableTime (1 / 2) x)) 0 1 =
      Real.exp 2 - 3 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let f : ℝ → ℝ := fun x ↦ Real.exp (conformableTime (1 / 2) x)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_conformableTime hα.le)
  have hrem := conformableTaylorRemainder_eq_integral (m := 1) hα le_rfl zero_le_one
    (conformableDiffOrderOn_exp_conformableTime hα 2) hf_cont.continuousAt.continuousWithinAt
    (alphaFractionalIntegrable_iterated_exp_half 2)
  have hint : conformableIntegral (1 / 2) (fun τ ↦
        ((1 ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 1 *
          iteratedConformableDeriv (1 / 2) (1 + 1) f τ) 0 1 =
      conformableIntegral (1 / 2) (fun τ ↦
        ((1 ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) *
          Real.exp (conformableTime (1 / 2) τ)) 0 1 := by
    refine conformableIntegral_congr fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ).1
    dsimp only [f]
    rw [pow_one, iteratedConformableDeriv_exp_conformableTime hα (1 + 1) hτ0]
  have heval : conformableTaylorRemainder (1 / 2) (1 : ℤ) f 0 1 = Real.exp 2 - 3 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, conformableTaylorRemainder_ofNat,
      Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [f]
    rw [iteratedConformableDeriv_exp_conformableTime hα 0 le_rfl,
      iteratedConformableDeriv_exp_conformableTime hα 1 le_rfl,
      conformableTime_zero hα.ne', Real.exp_zero, Real.one_rpow, Real.zero_rpow hα.ne']
    have hct1 : conformableTime (1 / 2) 1 = 2 := by
      rw [conformableTime_def, Real.one_rpow]; norm_num
    rw [hct1]
    norm_num
  refine ⟨?_, heval⟩
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl]
  change conformableTaylorRemainder (1 / 2) ((1 : ℕ) : ℤ) f 0 1 = _
  rw [hrem, Nat.factorial_one, Nat.cast_one, div_one, one_mul]
  exact hint

/-- Intended-domain witness (`α = 1 / 2`, `n = 1`, `m = 2`, `a = 0`, `b = 1`, `t = 1 / 4`):
instantiates `integral_conformableTaylorRemainder` on `f(x) = exp(x ^ (1 / 2) / (1 / 2))`. -/
theorem integral_conformableTaylorRemainder_exp_witness :
    conformableIntegral (1 / 2)
        (fun s ↦ (Real.exp (conformableTime (1 / 2) s) / 2) *
          (((1 / 4 : ℝ) ^ (1 / 2 : ℝ) - s ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2) 0 1 =
      conformableIntegral (1 / 2) (fun s ↦ conformableTaylorRemainder (1 / 2) 1
        (fun x ↦ Real.exp (conformableTime (1 / 2) x)) 0 s) 0 (1 / 4) +
      conformableIntegral (1 / 2) (fun s ↦ conformableTaylorRemainder (1 / 2) 1
        (fun x ↦ Real.exp (conformableTime (1 / 2) x)) 1 s) (1 / 4) 1 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let f : ℝ → ℝ := fun x ↦ Real.exp (conformableTime (1 / 2) x)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_conformableTime hα.le)
  have ht_mem : (1 / 4 : ℝ) ∈ [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ⟨by norm_num, by norm_num⟩
  have hlem := integral_conformableTaylorRemainder hα le_rfl zero_le_one ht_mem
    (by norm_num : (2 : ℤ) = (1 : ℤ) + 1) (conformableDiffOrderOn_exp_conformableTime hα 2)
    hf_cont.continuousAt.continuousWithinAt (alphaFractionalIntegrable_iterated_exp_half 2)
  have hlhs : conformableIntegral (1 / 2) (fun s ↦
        (iteratedConformableDeriv (1 / 2) 2 f s / (Nat.factorial 2 : ℝ)) *
          (((1 / 4 : ℝ) ^ (1 / 2 : ℝ) - s ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2) 0 1 =
      conformableIntegral (1 / 2) (fun s ↦
        (Real.exp (conformableTime (1 / 2) s) / 2) *
          (((1 / 4 : ℝ) ^ (1 / 2 : ℝ) - s ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2) 0 1 := by
    refine conformableIntegral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1
    dsimp only [f]
    rw [iteratedConformableDeriv_exp_conformableTime hα 2 hs0]
    norm_num
  rwa [hlhs] at hlem

/-- Intended-domain witness (`α = 1 / 2`, `n = 1`, `m = 2`, `a = 0`, `b = 1`): instantiates
`integral_conformableTaylorRemainder_right` on `f(x) = exp(x ^ (1 / 2) / (1 / 2))`. -/
theorem integral_conformableTaylorRemainder_right_exp_witness :
    conformableIntegral (1 / 2)
        (fun s ↦ (Real.exp (conformableTime (1 / 2) s) / 2) *
          ((1 ^ (1 / 2 : ℝ) - s ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2) 0 1 =
      conformableIntegral (1 / 2) (fun s ↦ conformableTaylorRemainder (1 / 2) 1
        (fun x ↦ Real.exp (conformableTime (1 / 2) x)) 0 s) 0 1 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let f : ℝ → ℝ := fun x ↦ Real.exp (conformableTime (1 / 2) x)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_conformableTime hα.le)
  have hcor := integral_conformableTaylorRemainder_right hα le_rfl zero_le_one
    (by norm_num : (2 : ℤ) = (1 : ℤ) + 1) (conformableDiffOrderOn_exp_conformableTime hα 2)
    hf_cont.continuousAt.continuousWithinAt (alphaFractionalIntegrable_iterated_exp_half 2)
  have hlhs : conformableIntegral (1 / 2) (fun s ↦
        (iteratedConformableDeriv (1 / 2) 2 f s / (Nat.factorial 2 : ℝ)) *
          ((1 ^ (1 / 2 : ℝ) - s ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2) 0 1 =
      conformableIntegral (1 / 2) (fun s ↦
        (Real.exp (conformableTime (1 / 2) s) / 2) *
          ((1 ^ (1 / 2 : ℝ) - s ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2) 0 1 := by
    refine conformableIntegral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1
    dsimp only [f]
    rw [iteratedConformableDeriv_exp_conformableTime hα 2 hs0]
    norm_num
  rwa [hlhs] at hcor

end Witnesses

end Papers.arxiv_1409_5888
