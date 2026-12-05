module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import Papers.toc_v010a002.Background
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Lemma for Low-Degree Polynomial Threshold Functions (Section 3)

Formalizes Section 3 and Theorem 1.1 of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`), strictly
under standard Lean axioms:

* `Papers.toc_v010a002.lemma_3_2`: geometric decay of tail influence prior to the `τ`-critical
  index.
* `Papers.toc_v010a002.IsGoodRestriction`, `lemma_3_7`, `lemma_3_8`, `lemma_3_5`: Section 3.1
  (large critical index case).
* `Papers.toc_v010a002.lemma_3_10`, `claim_3_12`, `claim_3_13`, `lemma_3_11`, `lemma_3_9`:
  Section 3.2 (small critical index case).
* `Papers.toc_v010a002.lemma_3_14`: Section 3.3 trichotomy.
* `Papers.toc_v010a002.theorem_1_1`: Theorem 1.1 (regularity lemma for degree-`d` PTFs).
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section CriticalIndexAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tail total influence from index `j` onward under a coordinate ordering `e : Fin n ≃ ι`. -/
@[expose] noncomputable def tailInfluence {n : ℕ} (e : Fin n ≃ ι) (p : (ι → Bool) → ℝ) (j : ℕ) :
    ℝ :=
  ∑ i : Fin n with j ≤ i.val, influence (e i) p

/-- `tailInfluence` at `0` equals `totalInfluence`. -/
theorem tailInfluence_zero {n : ℕ} (e : Fin n ≃ ι) (p : (ι → Bool) → ℝ) :
    tailInfluence e p 0 = totalInfluence p := by
  unfold tailInfluence totalInfluence
  have huniv : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  rw [huniv]
  exact Equiv.sum_comp e (fun x ↦ influence x p)

/-- Splitting off the `j`-th coordinate from `tailInfluence`. -/
theorem tailInfluence_eq_add_succ {n : ℕ} (e : Fin n ≃ ι) (p : (ι → Bool) → ℝ)
    {j : ℕ} (hj : j < n) :
    tailInfluence e p j = influence (e ⟨j, hj⟩) p + tailInfluence e p (j + 1) := by
  unfold tailInfluence
  have hmem : (⟨j, hj⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦ j ≤ i.val := by
    simp
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  omega

/-- `tailInfluence` is the sum of influences from index `j` onward. -/
theorem tailInfluence_eq_sum {n : ℕ} (e : Fin n ≃ ι) (p : (ι → Bool) → ℝ) (j : ℕ) :
    tailInfluence e p j = ∑ i : Fin n with j ≤ i.val, influence (e i) p := rfl

/-- `tailInfluence` is nonnegative. -/
theorem tailInfluence_nonneg {n : ℕ} (e : Fin n ≃ ι) (p : (ι → Bool) → ℝ) (j : ℕ) :
    0 ≤ tailInfluence e p j :=
  Finset.sum_nonneg fun _ _ ↦ influence_nonneg _ _

/-- If `(j : ℕ∞) < criticalIndex e τ p` and `j < n`, then `Inf_{e j}(p) > τ * tailInfluence j`. -/
theorem criticalIndex_gt_spec {n : ℕ} (e : Fin n ≃ ι) {τ : ℝ} {p : (ι → Bool) → ℝ}
    {j : ℕ} (hj : j < n) (hlt : (j : ℕ∞) < criticalIndex e τ p) :
    τ * tailInfluence e p j < influence (e ⟨j, hj⟩) p := by
  have h := lt_criticalIndex_imp e hj hlt
  convert h using 2
  rw [tailInfluence_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- If `criticalIndex e τ p = (k : ℕ)` with `k < n`, then `Inf_{e k}(p) ≤ τ * tailInfluence k`. -/
theorem criticalIndex_eq_spec {n : ℕ} (e : Fin n ≃ ι) {τ : ℝ} {p : (ι → Bool) → ℝ}
    {k : ℕ} (heq : criticalIndex e τ p = (k : ℕ∞)) :
    ∃ hk : k < n, influence (e ⟨k, hk⟩) p ≤ τ * tailInfluence e p k := by
  obtain ⟨hk, hcond⟩ := criticalIndex_eq_coe_imp e heq
  refine ⟨hk, ?_⟩
  convert hcond using 2
  rw [tailInfluence_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- If `e` orders coordinates in antitone order of influence, `criticalIndex e τ p = 0` implies
`IsRegular τ p`. -/
theorem isRegular_of_criticalIndex_eq_zero {n : ℕ} (e : Fin n ≃ ι) {τ : ℝ} {p : (ι → Bool) → ℝ}
    (hanti : Antitone fun i ↦ influence (e i) p) (h0 : criticalIndex e τ p = 0) :
    IsRegular τ p := by
  obtain ⟨hpos, hcond⟩ := criticalIndex_eq_spec e (k := 0) h0
  rw [tailInfluence_zero] at hcond
  intro x
  have hle : influence x p ≤ influence (e ⟨0, hpos⟩) p := by
    have := hanti (show (⟨0, hpos⟩ : Fin n) ≤ e.symm x from Nat.zero_le _)
    simpa [Equiv.apply_symm_apply] using this
  exact hle.trans hcond

/-- **Lemma 3.2** (`paper.md:203`): if `j ≤ n` and `j ≤ criticalIndex e τ p`, then
`∑_{i ≥ j} Inf_{e i}(p) ≤ (1 - τ)^j * Inf(p)`. -/
theorem lemma_3_2 {n : ℕ} (e : Fin n ≃ ι) {τ : ℝ} {p : (ι → Bool) → ℝ}
    {j : ℕ} (hjn : j ≤ n) (hjk : (j : ℕ∞) ≤ criticalIndex e τ p) :
    tailInfluence e p j ≤ (1 - τ) ^ j * totalInfluence p := by
  induction j with
  | zero =>
    rw [tailInfluence_zero, pow_zero, one_mul]
  | succ m ih =>
    have hm_lt_n : m < n := by omega
    have hm_lt_k : (m : ℕ∞) < criticalIndex e τ p :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hjk
    have hgt := criticalIndex_gt_spec e hm_lt_n hm_lt_k
    have hsplit := tailInfluence_eq_add_succ e p hm_lt_n
    have hle_sum : influence (e ⟨m, hm_lt_n⟩) p ≤ tailInfluence e p m := by
      linarith [tailInfluence_nonneg e p (m + 1)]
    have hsum_pos : 0 < tailInfluence e p m := by
      by_contra hle
      have h0 : tailInfluence e p m = 0 := le_antisymm (not_lt.1 hle) (tailInfluence_nonneg e p m)
      rw [h0, mul_zero] at hgt
      linarith [influence_nonneg (e ⟨m, hm_lt_n⟩) p]
    have hτ1 : τ < 1 := by
      by_contra hge
      push Not at hge
      have : tailInfluence e p m ≤ τ * tailInfluence e p m := by nlinarith
      linarith
    have hstep : tailInfluence e p (m + 1) ≤ (1 - τ) * tailInfluence e p m := by
      linarith
    have hih := ih (by omega) hm_lt_k.le
    calc tailInfluence e p (m + 1)
        ≤ (1 - τ) * tailInfluence e p m := hstep
      _ ≤ (1 - τ) * ((1 - τ) ^ m * totalInfluence p) := by
          exact mul_le_mul_of_nonneg_left hih (by linarith)
      _ = (1 - τ) ^ (m + 1) * totalInfluence p := by ring

end CriticalIndexAPI

section LargeCriticalIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The head truncation `p'(ρ) = 𝔼_x[p_ρ(x)] = ∑_{S ⊆ H} p̂(S) χ_S(ρ)`. -/
noncomputable def headPoly (p : (ι → Bool) → ℝ) (H : Finset ι) (ρ : ι → Bool) : ℝ :=
  𝔼 x : ι → Bool, restrictPoly p H ρ x

/-- The threshold `t* = 1 / (2 C^d)` from Definition 3.6. -/
noncomputable def tStar (d : ℕ) : ℝ :=
  1 / (2 * constC ^ d)

/-- The tail-concentration multiplier `((2 e) * (log (1 / β) + 1))^{d / 2}` from Definition 3.6.
-/
noncomputable def tailMult (d : ℕ) (β : ℝ) : ℝ :=
  (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ ((d : ℝ) / 2)

/-- The parameter `α(d, β) = d * (log (log (1 / β) + 2) + log (d + 1) + 40)` for Lemma 3.5. -/
@[expose] noncomputable def alphaLarge (d : ℕ) (β : ℝ) : ℝ :=
  (d : ℝ) * (Real.log (Real.log (1 / β) + 2) + Real.log ((d : ℝ) + 1) + 40)

/-- **Definition 3.6** (`paper.md:244`): a restriction `ρ` fixing `H` is good if
`(i) |p'(ρ)| ≥ t*` and `(ii) √Var[p_ρ] ≤ t* / tailMult d β`. -/
def IsGoodRestriction (d : ℕ) (β : ℝ) (p : (ι → Bool) → ℝ) (H : Finset ι) (ρ : ι → Bool) : Prop :=
  tStar d ≤ |headPoly p H ρ| ∧ √(variance (restrictPoly p H ρ)) ≤ tStar d / tailMult d β

/-- `tStar d > 0`. -/
theorem tStar_pos (d : ℕ) : 0 < tStar d := by
  unfold tStar
  have hC : 0 < constC := lt_trans zero_lt_one one_lt_constC
  positivity

/-- `tailMult d β > 0` for `0 < β ≤ 1`. -/
theorem tailMult_pos (d : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : 0 < tailMult d β := by
  unfold tailMult
  have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [one_le_div hβ0]; exact hβ1)
  have hbase : 0 < 2 * Real.exp 1 * (Real.log (1 / β) + 1) := by positivity
  exact Real.rpow_pos_of_pos hbase _

/-- `alphaLarge d β` is nonnegative for `0 < β ≤ 1`. -/
theorem alphaLarge_nonneg (d : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    0 ≤ alphaLarge d β := by
  unfold alphaLarge
  have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [one_le_div hβ0]; exact hβ1)
  have h1 : 0 ≤ Real.log (Real.log (1 / β) + 2) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

/-- Upper bound `alphaLarge d β + 1 ≤ (2000 * d * (log(1/β) + 2))^2` for `d ≥ 1`, `0 < β ≤ 1`. -/
theorem alphaLarge_add_one_le {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    alphaLarge d β + 1 ≤ (2000 * (d : ℝ) * (Real.log (1 / β) + 2)) ^ 2 := by
  unfold alphaLarge
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [one_le_div hβ0]; exact hβ1)
  have hl1 : Real.log (Real.log (1 / β) + 2) ≤ Real.log (1 / β) + 2 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hl2 : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) + 1 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsum : Real.log (Real.log (1 / β) + 2) + Real.log ((d : ℝ) + 1) + 40 ≤
      50 * (d : ℝ) * (Real.log (1 / β) + 2) := by nlinarith
  have hmul : (d : ℝ) * (Real.log (Real.log (1 / β) + 2) + Real.log ((d : ℝ) + 1) + 40) + 1 ≤
      60 * (d : ℝ) ^ 2 * (Real.log (1 / β) + 2) := by nlinarith
  nlinarith

/-- The `headPoly` has Fourier coefficients `p̂(S)` for `S ⊆ H` and `0` otherwise. -/
theorem fourierCoeff_headPoly (p : (ι → Bool) → ℝ) (H S : Finset ι) :
    fourierCoeff (headPoly p H) S = if S ⊆ H then fourierCoeff p S else 0 := by
  have hfun : headPoly p H = fun ρ ↦ 𝔼 x : ι → Bool, p (H.piecewise ρ x) := by
    funext ρ
    unfold headPoly
    simp_rw [restrictPoly_apply]
    refine expect_congr rfl fun x _ ↦ ?_
    congr 1
    funext i
    by_cases hi : i ∈ H <;> simp [Finset.piecewise, hi]
  rw [hfun]
  exact fourierCoeff_expect_piecewise p H S

/-- `headPoly p H` has degree at most `d` when `p` has degree at most `d`. -/
theorem headPoly_mem_lowDegree {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (H : Finset ι) : headPoly p H ∈ lowDegree ℝ ι d := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero] at hp ⊢
  intro S hS
  rw [fourierCoeff_headPoly]
  split_ifs
  · exact hp S hS
  · rfl

/-- If `ρ` is a good restriction (Definition 3.6) of a degree-`d` PTF `f = sign(p)`, then `f_ρ`
is `β`-close to the constant `decide (headPoly p H ρ < 0)`. -/
theorem isCloseToConst_of_isGoodRestriction {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hrep : RepresentsPTF p f) {H : Finset ι} {ρ : ι → Bool}
    (hgood : IsGoodRestriction d β p H ρ) :
    IsCloseToConst β (restrictBool f H ρ) := by
  classical
  obtain ⟨hhead, hvar⟩ := hgood
  let b : Bool := decide (headPoly p H ρ < 0)
  refine ⟨b, ?_⟩
  let q : (ι → Bool) → ℝ := fun x ↦ restrictPoly p H ρ x - headPoly p H ρ
  have hqdeg : q ∈ lowDegree ℝ ι d :=
    Submodule.sub_mem _ (restrictPoly_mem_lowDegree hp H ρ) (const_mem_lowDegree d _)
  have hqnorm : lpNorm 2 q = √(variance (restrictPoly p H ρ)) := by
    rw [lpNorm_two]
    rfl
  have hsub : (Finset.univ.filter fun x : ι → Bool ↦ restrictBool f H ρ x ≠ b) ⊆
      Finset.univ.filter fun x : ι → Bool ↦ |headPoly p H ρ| ≤ |q x| := by
    intro x hx
    have hne : restrictBool f H ρ x ≠ b := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    have hfx : restrictBool f H ρ x = decide (restrictPoly p H ρ x < 0) := by
      rw [restrictBool_apply, restrictPoly_apply, ← hrep (Hᶜ.piecewise x ρ), signRound_apply]
    rw [hfx] at hne
    by_cases hlt : headPoly p H ρ < 0
    · have hb : b = true := decide_eq_true hlt
      rw [hb] at hne
      have hge : 0 ≤ restrictPoly p H ρ x := by
        by_contra h1
        exact hne (decide_eq_true (lt_of_not_ge h1))
      rw [abs_of_neg hlt]
      have hqpos : -headPoly p H ρ ≤ q x := by dsimp [q]; linarith
      exact hqpos.trans (le_abs_self _)
    · have hb : b = false := decide_eq_false hlt
      rw [hb] at hne
      have hpx_lt : restrictPoly p H ρ x < 0 := by
        by_contra h1
        exact hne (decide_eq_false h1)
      have hhead_nn : 0 ≤ headPoly p H ρ := not_lt.1 hlt
      rw [abs_of_nonneg hhead_nn]
      have hqneg : headPoly p H ρ ≤ -q x := by dsimp [q]; linarith
      exact hqneg.trans (neg_le_abs _)
  rw [ptfDist_eq_dens]
  have hdens_le : (dens ({x : ι → Bool | restrictBool f H ρ x ≠ b} : Finset (ι → Bool)) : ℝ) ≤
      (dens ({x : ι → Bool | |headPoly p H ρ| ≤ |q x|} : Finset (ι → Bool)) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  rcases (lpNorm_nonneg 2 q).eq_or_lt with hq0 | hqpos
  · have hqzero : ∀ x, q x = 0 := by
      have hsq : 𝔼 x, q x ^ 2 = 0 := by
        rw [← lpNorm_two_sq, ← hq0]; norm_num
      have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).1 hsq
      intro x
      simpa using congrFun h0 x
    have hempty : (Finset.univ.filter fun x : ι → Bool ↦ |headPoly p H ρ| ≤ |q x|) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqzero, abs_zero,
        Finset.notMem_empty, iff_false, not_le]
      exact lt_of_lt_of_le (tStar_pos d) hhead
    rw [hempty] at hdens_le
    simp only [dens_empty, NNRat.cast_zero] at hdens_le
    exact hdens_le.trans hβ0.le
  · have htm_pos : 0 < tailMult d β := tailMult_pos d hβ0 hβ1
    have hthr : tailMult d β * lpNorm 2 q ≤ |headPoly p H ρ| := by
      rw [hqnorm]
      have h1 : tailMult d β * √(variance (restrictPoly p H ρ)) ≤ tStar d := by
        have := mul_le_mul_of_nonneg_left hvar htm_pos.le
        rwa [mul_div_cancel₀ _ htm_pos.ne'] at this
      exact h1.trans hhead
    have hsub2 : (Finset.univ.filter fun x : ι → Bool ↦ |headPoly p H ρ| ≤ |q x|) ⊆
        Finset.univ.filter fun x : ι → Bool ↦ tailMult d β * lpNorm 2 q ≤ |q x| := by
      intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ x, hthr.trans (Finset.mem_filter.1 hx).2⟩
    have hdens2 : (dens ({x : ι → Bool | |headPoly p H ρ| ≤ |q x|} : Finset (ι → Bool)) : ℝ) ≤
        (dens ({x : ι → Bool | tailMult d β * lpNorm 2 q ≤ |q x|} : Finset (ι → Bool)) : ℝ) := by
      exact_mod_cast dens_le_dens hsub2
    have hlog_nn : 0 ≤ Real.log (1 / β) :=
      Real.log_nonneg (by rw [one_le_div hβ0]; exact hβ1)
    have htm_ge : √(2 * Real.exp 1) ^ d ≤ tailMult d β := by
      unfold tailMult
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hmul : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
      rw [hmul]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      nlinarith [Real.exp_pos 1]
    have htail := lowDegree_tail_bound hqdeg hqpos htm_ge
    have hrpow_id : (tailMult d β) ^ (2 / (d : ℝ)) = 2 * Real.exp 1 * (Real.log (1 / β) + 1) := by
      unfold tailMult
      rw [← Real.rpow_mul (by positivity)]
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hexp : (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rw [hrpow_id] at htail
    have hexp_le : Real.exp (-((d : ℝ) / (2 * Real.exp 1) *
        (2 * Real.exp 1 * (Real.log (1 / β) + 1)))) ≤ β := by
      have hsimp : (d : ℝ) / (2 * Real.exp 1) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) =
          (d : ℝ) * (Real.log (1 / β) + 1) := by
        have h2e : 2 * Real.exp 1 ≠ 0 := by positivity
        field_simp
      rw [hsimp]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      have hle : Real.log (1 / β) ≤ (d : ℝ) * (Real.log (1 / β) + 1) := by nlinarith
      calc Real.exp (-((d : ℝ) * (Real.log (1 / β) + 1)))
          ≤ Real.exp (-Real.log (1 / β)) := Real.exp_le_exp.2 (neg_le_neg hle)
        _ = β := by
            rw [Real.exp_neg, Real.exp_log (div_pos one_pos hβ0), one_div, inv_inv]
    exact hdens_le.trans (hdens2.trans (htail.trans hexp_le))

/-- **Lemma 3.7** (`paper.md:260`): if `Var[p] = 1` and the tail total influence
`∑_{i ∈ Hᶜ} Inf_i(p) ≤ 1 / 2`, then `Pr_ρ[|p'(ρ)| ≥ t*] ≥ 1 / C^d`. -/
theorem lemma_3_7 {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (hvar : variance p = 1) {H : Finset ι}
    (htail : ∑ i ∈ Hᶜ, influence i p ≤ 1 / 2) :
    constC⁻¹ ^ d ≤
      (dens ({ρ : ι → Bool | tStar d ≤ |headPoly p H ρ|} : Finset (ι → Bool)) : ℝ) := by
  classical
  -- Step 1: Show `Var[headPoly p H] ≥ 1 / 2`.
  have hvar_head : 1 / 2 ≤ variance (headPoly p H) := by
    have hdiff : variance p - variance (headPoly p H) =
        ∑ S with S ≠ ∅ ∧ ¬ S ⊆ H, fourierCoeff p S ^ 2 := by
      rw [variance_eq_sum_fourierCoeff_sq, variance_eq_sum_fourierCoeff_sq]
      simp_rw [fourierCoeff_headPoly]
      have hite : ∀ S : Finset ι, (if S ⊆ H then fourierCoeff p S else 0) ^ 2 =
          if S ⊆ H then fourierCoeff p S ^ 2 else 0 := by
        intro S; split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_sub_distrib]
      have hsub_term : ∑ S with S ≠ ∅, (fourierCoeff p S ^ 2 -
          if S ⊆ H then fourierCoeff p S ^ 2 else 0) =
          ∑ S with S ≠ ∅, if ¬ S ⊆ H then fourierCoeff p S ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hSH : S ⊆ H <;> simp [hSH]
      rw [hsub_term, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases h1 : S ≠ ∅ <;> by_cases h2 : S ⊆ H <;> simp [h1, h2]
    have htail_bound : ∑ S with S ≠ ∅ ∧ ¬ S ⊆ H, fourierCoeff p S ^ 2 ≤
        ∑ i ∈ Hᶜ, influence i p := by
      simp_rw [influence_eq_sum_fourierCoeff_sq]
      have hinner : ∑ S : Finset ι, ∑ i ∈ Hᶜ, (if i ∈ S then fourierCoeff p S ^ 2 else 0) =
          ∑ i ∈ Hᶜ, ∑ S with i ∈ S, fourierCoeff p S ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter]
      rw [← hinner]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hcond : S ≠ ∅ ∧ ¬ S ⊆ H
      · rw [ite_eq_left hcond]
        obtain ⟨i, hiS, hiH⟩ := Finset.not_subset.1 hcond.2
        have hiHc : i ∈ Hᶜ := Finset.mem_compl.2 hiH
        calc fourierCoeff p S ^ 2
            = (if i ∈ S then fourierCoeff p S ^ 2 else 0) := by simp [hiS]
          _ ≤ ∑ j ∈ Hᶜ, if j ∈ S then fourierCoeff p S ^ 2 else 0 :=
              Finset.single_le_sum (f := fun j ↦ if j ∈ S then fourierCoeff p S ^ 2 else 0)
                (fun j _ ↦ by split_ifs <;> positivity) hiHc
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    linarith
  -- Step 2: Apply Theorem 2.3 to `± (headPoly p H - 𝔼[headPoly p H])`.
  let μ : ℝ := 𝔼 ρ : ι → Bool, headPoly p H ρ
  let r : (ι → Bool) → ℝ := fun ρ ↦ headPoly p H ρ - μ
  have hrdeg : r ∈ lowDegree ℝ ι d :=
    Submodule.sub_mem _ (headPoly_mem_lowDegree hp H) (const_mem_lowDegree d μ)
  have hrmean : 𝔼 ρ, r ρ = 0 := by
    simp only [r, expect_sub_distrib, Fintype.expect_const, μ, sub_self]
  have hrnorm : √(1 / 2 : ℝ) ≤ lpNorm 2 r := by
    rw [lpNorm_two]
    exact Real.sqrt_le_sqrt hvar_head
  have hr0 : r ≠ 0 := by
    intro h0
    have : lpNorm 2 r = 0 := by rw [h0, lpNorm_two]; simp
    have hpos : (0 : ℝ) < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    linarith
  have htstar_le : tStar d ≤ constC⁻¹ ^ d * lpNorm 2 r := by
    unfold tStar
    have hhalf : (1 / 2 : ℝ) ≤ √(1 / 2 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h1 : (1 / 2 : ℝ) ≤ lpNorm 2 r := hhalf.trans hrnorm
    have h2 : 1 / (2 * constC ^ d) = constC⁻¹ ^ d * (1 / 2) := by
      rw [inv_pow]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity [one_lt_constC])
  by_cases hμ : 0 ≤ μ
  · have h23 := theorem_2_3_constC hrdeg hr0 hrmean
    have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦ constC⁻¹ ^ d * lpNorm 2 r < r ρ) ⊆
        Finset.univ.filter fun ρ : ι → Bool ↦ tStar d ≤ |headPoly p H ρ| := by
      intro ρ hρ
      have hlt : constC⁻¹ ^ d * lpNorm 2 r < headPoly p H ρ - μ := (Finset.mem_filter.1 hρ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, ?_⟩
      have hpos : tStar d ≤ headPoly p H ρ := by linarith
      exact hpos.trans (le_abs_self _)
    have hmono : (dens ({ρ : ι → Bool | constC⁻¹ ^ d * lpNorm 2 r < r ρ} : Finset (ι → Bool)) : ℝ) ≤
        (dens ({ρ : ι → Bool | tStar d ≤ |headPoly p H ρ|} : Finset (ι → Bool)) : ℝ) := by
      exact_mod_cast dens_le_dens hsub
    exact h23.le.trans hmono
  · let nr : (ι → Bool) → ℝ := fun ρ ↦ -r ρ
    have hnrdeg : nr ∈ lowDegree ℝ ι d := Submodule.neg_mem _ hrdeg
    have hnr0 : nr ≠ 0 := fun h ↦ hr0 (funext fun x ↦ neg_eq_zero.1 (congrFun h x))
    have hnrmean : 𝔼 ρ, nr ρ = 0 := by
      simp only [nr, expect_neg_distrib, hrmean, neg_zero]
    have hnrnorm : lpNorm 2 nr = lpNorm 2 r := by
      simp [nr, lpNorm_two]
    have h23 := theorem_2_3_constC hnrdeg hnr0 hnrmean
    rw [hnrnorm] at h23
    have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦ constC⁻¹ ^ d * lpNorm 2 r < nr ρ) ⊆
        Finset.univ.filter fun ρ : ι → Bool ↦ tStar d ≤ |headPoly p H ρ| := by
      intro ρ hρ
      have hlt : constC⁻¹ ^ d * lpNorm 2 r < -(headPoly p H ρ - μ) := (Finset.mem_filter.1 hρ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, ?_⟩
      have hneg : tStar d ≤ -headPoly p H ρ := by linarith
      exact hneg.trans (neg_le_abs _)
    have hmono : (dens ({ρ : ι → Bool | constC⁻¹ ^ d * lpNorm 2 r < nr ρ} : Finset (ι →
      Bool)) : ℝ) ≤
        (dens ({ρ : ι → Bool | tStar d ≤ |headPoly p H ρ|} : Finset (ι → Bool)) : ℝ) := by
      exact_mod_cast dens_le_dens hsub
    exact h23.le.trans hmono

/-- For any degree-`d` polynomial `g`, `‖g^2‖_2 ≤ 3^d * 𝔼[g^2]` (via Bonami's 4th-moment bound).
-/
theorem lpNorm_two_sq_le_three_pow_mul_expect_sq {d : ℕ} {g : (ι → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ ι d) :
    lpNorm 2 (fun x ↦ g x ^ 2) ≤ 3 ^ d * 𝔼 x, g x ^ 2 := by
  rw [lpNorm_two]
  have h4 := expect_pow_four_le hg
  have hpow : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x ↦ by ring
  simp_rw [hpow]
  have h9 : (9 : ℝ) ^ d * (𝔼 x, g x ^ 2) ^ 2 = (3 ^ d * 𝔼 x, g x ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  rw [h9] at h4
  have hnn : 0 ≤ 3 ^ d * 𝔼 x, g x ^ 2 :=
    mul_nonneg (by positivity) (expect_nonneg fun _ _ ↦ sq_nonneg _)
  calc √(𝔼 x, g x ^ 4) ≤ √((3 ^ d * 𝔼 x, g x ^ 2) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 3 ^ d * 𝔼 x, g x ^ 2 := Real.sqrt_sq hnn

/-- Bound on `‖Var[p_ρ]‖_2` from the proof of Lemma 3.8:
`‖Var[p_ρ]‖_2 ≤ 3^d * ∑_{i ∈ Hᶜ} Inf_i(p)`. -/
theorem lpNorm_two_variance_restrictPoly_le {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) (H : Finset ι) :
    lpNorm 2 (fun ρ ↦ variance (restrictPoly p H ρ)) ≤ 3 ^ d * ∑ i ∈ Hᶜ, influence i p := by
  have hvar_eq : (fun ρ ↦ variance (restrictPoly p H ρ)) =
      fun ρ ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ S ≠ ∅),
        fourierCoeff (restrictPoly p H ρ) S ^ 2 :=
    funext fun ρ ↦ variance_eq_sum_fourierCoeff_sq _
  rw [hvar_eq]
  calc lpNorm 2 (fun ρ ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ S ≠ ∅),
          fourierCoeff (restrictPoly p H ρ) S ^ 2)
      ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ S ≠ ∅),
          lpNorm 2 (fun ρ ↦ fourierCoeff (restrictPoly p H ρ) S ^ 2) :=
        lpNorm_two_sum_le _ _
    _ ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ S ≠ ∅),
          3 ^ d * 𝔼 ρ : ι → Bool, fourierCoeff (restrictPoly p H ρ) S ^ 2 := by
        refine Finset.sum_le_sum fun S _ ↦
          lpNorm_two_sq_le_three_pow_mul_expect_sq (fourierCoeff_restrictPoly_mem_lowDegree hp H S)
    _ = 3 ^ d * ∑ S with S ≠ ∅, 𝔼 ρ : ι → Bool, fourierCoeff (restrictPoly p H ρ) S ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 ^ d * 𝔼 ρ : ι → Bool, variance (restrictPoly p H ρ) := by
        rw [← expect_sum_comm]
        congr 1
        refine expect_congr rfl fun ρ _ ↦ (variance_eq_sum_fourierCoeff_sq _).symm
    _ ≤ 3 ^ d * 𝔼 ρ : ι → Bool, totalInfluence (restrictPoly p H ρ) := by
        gcongr with ρ
        exact variance_le_totalInfluence _
    _ = 3 ^ d * ∑ i ∈ Hᶜ, influence i p := by
        congr 1
        have htot : ∀ ρ, totalInfluence (restrictPoly p H ρ) =
            ∑ i ∈ Hᶜ, influence i (restrictPoly p H ρ) := by
          intro ρ
          unfold totalInfluence
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hiH : i ∈ H := by simpa using hi
          exact influence_restrictPoly_of_mem hiH ρ
        simp_rw [htot]
        rw [expect_sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact lemma_3_3 p H (Finset.mem_compl.1 hi)

/-- **Lemma 3.8** (`paper.md:284`): if `∑_{i ∈ Hᶜ} Inf_i(p) ≤ d * exp(-alphaLarge d β)` and
`d ≥ 1`, `0 < β ≤ 1`, then
`Pr_ρ[√Var[p_ρ] > t* / tailMult d β] ≤ 1 / (2 C^d)`. -/
theorem lemma_3_8 {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) {H : Finset ι}
    (htail : ∑ i ∈ Hᶜ, influence i p ≤ (d : ℝ) * Real.exp (-alphaLarge d β)) :
    (dens ({ρ : ι → Bool | tStar d / tailMult d β <
        √(variance (restrictPoly p H ρ))} : Finset (ι → Bool)) : ℝ) ≤
      1 / (2 * constC ^ d) := by
  classical
  let Q : (ι → Bool) → ℝ := fun ρ ↦ variance (restrictPoly p H ρ)
  have hQdeg : Q ∈ lowDegree ℝ ι (2 * d) := by
    have heq : Q = ∑ S with S ≠ ∅, (fun ρ ↦ fourierCoeff (restrictPoly p H ρ) S) ^ 2 := by
      funext ρ
      simp only [Q, variance_eq_sum_fourierCoeff_sq, Finset.sum_apply, Pi.pow_apply]
    rw [heq]
    refine sum_mem_lowDegree _ fun S _ ↦ ?_
    exact pow_mem_lowDegree (fourierCoeff_restrictPoly_mem_lowDegree hp H S) 2
  have hQnorm : lpNorm 2 Q ≤ 3 ^ d * ((d : ℝ) * Real.exp (-alphaLarge d β)) :=
    (lpNorm_two_variance_restrictPoly_le hp H).trans (by gcongr)
  rcases (lpNorm_nonneg 2 Q).eq_or_lt with hQ0 | hQpos
  · have hQzero : ∀ ρ, Q ρ = 0 := by
      have hsq : 𝔼 ρ, Q ρ ^ 2 = 0 := by rw [← lpNorm_two_sq, ← hQ0]; norm_num
      have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).1 hsq
      intro ρ; simpa using congrFun h0 ρ
    have hempty : (Finset.univ.filter fun ρ : ι → Bool ↦
        tStar d / tailMult d β < √(Q ρ)) = ∅ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQzero, Real.sqrt_zero,
        Finset.notMem_empty, iff_false, not_lt]
      exact (div_pos (tStar_pos d) (tailMult_pos d hβ0 hβ1)).le
    rw [hempty]
    simp only [dens_empty, NNRat.cast_zero]
    have hC : 0 < constC := lt_trans zero_lt_one one_lt_constC
    positivity
  · -- Choose `s = (2 e * (log (2 C) + 1))^d` and apply `lowDegree_tail_bound` with degree `2 d`.
    let s : ℝ := (2 * Real.exp 1 * (Real.log (2 * constC) + 1)) ^ d
    have hC_gt1 : 1 < constC := one_lt_constC
    have hlog2C : 0 < Real.log (2 * constC) := Real.log_pos (by linarith)
    have hs_ge : √(2 * Real.exp 1) ^ (2 * d) ≤ s := by
      rw [pow_mul, Real.sq_sqrt (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_pos 1]) d
    have htail_Q := lowDegree_tail_bound hQdeg hQpos hs_ge
    have hs_rpow : s ^ (2 / ((2 * d : ℕ) : ℝ)) = 2 * Real.exp 1 * (Real.log (2 * constC) + 1) := by
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hexp : (2 : ℝ) / ((2 * d : ℕ) : ℝ) = ((d : ℝ))⁻¹ := by
        push_cast; field_simp
      rw [hexp]
      dsimp [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hdne, Real.rpow_one]
    have hexp_prob : Real.exp (-(((2 * d : ℕ) : ℝ) / (2 * Real.exp 1) *
        s ^ (2 / ((2 * d : ℕ) : ℝ)))) ≤ 1 / (2 * constC ^ d) := by
      rw [hs_rpow]
      have hsimp : ((2 * d : ℕ) : ℝ) / (2 * Real.exp 1) *
          (2 * Real.exp 1 * (Real.log (2 * constC) + 1)) =
          2 * (d : ℝ) * (Real.log (2 * constC) + 1) := by
        push_cast
        have h2e : 2 * Real.exp 1 ≠ 0 := by positivity
        field_simp
      rw [hsimp]
      have hlog_le : Real.log (2 * constC ^ d) ≤ 2 * (d : ℝ) * (Real.log (2 * constC) + 1) := by
        have h2le : 2 * constC ^ d ≤ (2 * constC) ^ d := by
          rw [mul_pow]
          have h2d : (2 : ℝ) ≤ 2 ^ d := by
            calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
          gcongr
        calc Real.log (2 * constC ^ d) ≤ Real.log ((2 * constC) ^ d) :=
              Real.log_le_log (by positivity) h2le
          _ = (d : ℝ) * Real.log (2 * constC) := Real.log_pow _ _
          _ ≤ 2 * (d : ℝ) * (Real.log (2 * constC) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      calc Real.exp (-(2 * (d : ℝ) * (Real.log (2 * constC) + 1)))
          ≤ Real.exp (-Real.log (2 * constC ^ d)) := Real.exp_le_exp.2 (neg_le_neg hlog_le)
        _ = 1 / (2 * constC ^ d) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    -- Show `s * lpNorm 2 Q ≤ (tStar d / tailMult d β) ^ 2`.
    have hthresh : s * lpNorm 2 Q ≤ (tStar d / tailMult d β) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (1 / β) :=
        Real.log_nonneg ((one_le_div hβ0).2 hβ1)
      have htm_sq : tailMult d β ^ 2 = (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d := by
        unfold tailMult
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have h2 : (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) := by push_cast; ring
        rw [h2, Real.rpow_natCast]
      have hrhs_eq : (tStar d / tailMult d β) ^ 2 =
          (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d)⁻¹ := by
        rw [div_pow, htm_sq, tStar, one_div, inv_pow, mul_pow, ← pow_mul, mul_comm d 2,
          mul_inv_rev]
        norm_num
        ring
      rw [hrhs_eq]
      have hprod_le : s * (3 ^ d * ((d : ℝ) * Real.exp (-alphaLarge d β))) *
          (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d) ≤ 1 := by
        -- Compare against `exp (alphaLarge d β)`.
        rw [Real.exp_neg]
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlogC : Real.log (2 * constC) + 1 < 12 := by
          have hCeq : 2 * constC = 28800 := by rw [constC_eq]; norm_num
          rw [hCeq]
          have h28 : (28800 : ℝ) < Real.exp 11 := by
            have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            calc (28800 : ℝ) < (2.7 : ℝ) ^ 11 := by norm_num
              _ < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
              _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 28800) |>.2 h28]
        have hbase_le : (2 * Real.exp 1 * (Real.log (2 * constC) + 1)) * 3 *
            (4 * constC ^ 2) * (2 * Real.exp 1) ≤ Real.exp 40 := by
          have hconst : (2 * 3 * 12) * 3 * (4 * (14400 : ℝ) ^ 2) * (2 * 3) < (2.7 : ℝ) ^ 40 := by
            norm_num
          have hCval : constC = 14400 := constC_eq
          have h1 : (2 * Real.exp 1 * (Real.log (2 * constC) + 1)) * 3 *
              (4 * constC ^ 2) * (2 * Real.exp 1) <
              (2 * 3 * 12) * 3 * (4 * (14400 : ℝ) ^ 2) * (2 * 3) := by
            rw [hCval]
            have hpos1 : 0 < 2 * Real.exp 1 := by positivity
            have hpos2 : 0 < Real.log (2 * 14400) + 1 := by
              have : (2 : ℝ) * 14400 = 2 * constC := by rw [hCval]
              rw [this]
              linarith
            have hlt1 : 2 * Real.exp 1 * (Real.log (2 * 14400) + 1) < 2 * 3 * 12 := by
              have hlt' : Real.log (2 * 14400) + 1 < 12 := by rwa [hCval] at hlogC
              nlinarith
            have hlt2 : 2 * Real.exp 1 < 2 * 3 := by linarith
            nlinarith
          have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          refine le_of_lt ?_
          calc (2 * Real.exp 1 * (Real.log (2 * constC) + 1)) * 3 *
                (4 * constC ^ 2) * (2 * Real.exp 1)
              < (2.7 : ℝ) ^ 40 := h1.trans hconst
            _ < (Real.exp 1) ^ 40 := pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
            _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
        have h4d : (4 : ℝ) ≤ 4 ^ d := by
          calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hd
        have hd_le : (d : ℝ) ≤ ((d : ℝ) + 1) ^ d := by
          calc (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
            _ = ((d : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((d : ℝ) + 1) ^ d := pow_le_pow_right₀ (by linarith) hd
        have hlog12 : (Real.log (1 / β) + 1) ^ d ≤ (Real.log (1 / β) + 2) ^ d :=
          pow_le_pow_left₀ (by linarith) (by linarith) d
        have hexp_alpha : Real.exp (alphaLarge d β) =
            (Real.log (1 / β) + 2) ^ d * ((d : ℝ) + 1) ^ d * Real.exp 40 ^ d := by
          unfold alphaLarge
          rw [mul_add, mul_add, Real.exp_add, Real.exp_add,
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
            Real.exp_log (by linarith), Real.exp_log (by positivity)]
        have hLHS_le : s * 3 ^ d * (d : ℝ) *
            (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d) ≤
            Real.exp (alphaLarge d β) := by
          rw [hexp_alpha]
          have hgroup : s * 3 ^ d * (4 ^ d * constC ^ (2 * d) * (2 * Real.exp 1) ^ d) =
              ((2 * Real.exp 1 * (Real.log (2 * constC) + 1)) * 3 *
                (4 * constC ^ 2) * (2 * Real.exp 1)) ^ d := by
            simp only [s, mul_pow, pow_mul]
            ring
          have hpow_base : ((2 * Real.exp 1 * (Real.log (2 * constC) + 1)) * 3 *
              (4 * constC ^ 2) * (2 * Real.exp 1)) ^ d ≤ Real.exp 40 ^ d :=
            pow_le_pow_left₀ (by positivity) hbase_le d
          calc s * 3 ^ d * (d : ℝ) *
                (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d)
              = (s * 3 ^ d * (4 * constC ^ (2 * d) * (2 * Real.exp 1) ^ d)) *
                  (d : ℝ) * (Real.log (1 / β) + 1) ^ d := by
                rw [mul_pow]; ring
            _ ≤ (s * 3 ^ d * (4 ^ d * constC ^ (2 * d) * (2 * Real.exp 1) ^ d)) *
                  ((d : ℝ) + 1) ^ d * (Real.log (1 / β) + 2) ^ d := by
                gcongr
            _ = ((2 * Real.exp 1 * (Real.log (2 * constC) + 1)) * 3 *
                  (4 * constC ^ 2) * (2 * Real.exp 1)) ^ d *
                  ((d : ℝ) + 1) ^ d * (Real.log (1 / β) + 2) ^ d := by
                rw [hgroup]
            _ ≤ Real.exp 40 ^ d * ((d : ℝ) + 1) ^ d * (Real.log (1 / β) + 2) ^ d := by
                gcongr
            _ = (Real.log (1 / β) + 2) ^ d * ((d : ℝ) + 1) ^ d * Real.exp 40 ^ d := by ring
        have hpos_exp : 0 < Real.exp (alphaLarge d β) := Real.exp_pos _
        have hrearr : s * (3 ^ d * ((d : ℝ) * (Real.exp (alphaLarge d β))⁻¹)) *
            (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d) =
            (s * 3 ^ d * (d : ℝ) *
              (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d)) /
              Real.exp (alphaLarge d β) := by
          field_simp
        rw [hrearr, div_le_one hpos_exp]
        exact hLHS_le
      have hpos_denom : 0 < 4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d :=
        by positivity
      rw [← one_div, le_div_iff₀' hpos_denom]
      calc (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d) *
            (s * lpNorm 2 Q)
          ≤ (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d) *
              (s * (3 ^ d * ((d : ℝ) * Real.exp (-alphaLarge d β)))) := by
            gcongr
        _ = s * (3 ^ d * ((d : ℝ) * Real.exp (-alphaLarge d β))) *
              (4 * constC ^ (2 * d) * (2 * Real.exp 1 * (Real.log (1 / β) + 1)) ^ d) := by ring
        _ ≤ 1 := hprod_le
    have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦
          tStar d / tailMult d β < √(Q ρ)) ⊆
        Finset.univ.filter fun ρ : ι → Bool ↦ s * lpNorm 2 Q ≤ |Q ρ| := by
      intro ρ hρ
      have hlt : tStar d / tailMult d β < √(Q ρ) := (Finset.mem_filter.1 hρ).2
      have hnn : 0 ≤ tStar d / tailMult d β := (div_pos (tStar_pos d) (tailMult_pos d hβ0 hβ1)).le
      have hsq : (tStar d / tailMult d β) ^ 2 < Q ρ := by
        have h1 := pow_lt_pow_left₀ hlt hnn two_ne_zero
        rwa [Real.sq_sqrt (variance_nonneg _)] at h1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, ?_⟩
      rw [abs_of_nonneg (variance_nonneg _)]
      exact hthresh.trans hsq.le
    have hmono : (dens ({ρ : ι → Bool | tStar d / tailMult d β < √(Q ρ)} : Finset (ι → Bool)) : ℝ) ≤
        (dens ({ρ : ι → Bool | s * lpNorm 2 Q ≤ |Q ρ|} : Finset (ι → Bool)) : ℝ) := by
      exact_mod_cast dens_le_dens hsub
    exact hmono.trans (htail_Q.trans hexp_prob)

/-- **Lemma 3.5** (`paper.md:239`, large critical index case): if `f = sign(p)` is a degree-`d`
PTF (`d ≥ 1`, `Var[p] = 1`) with `τ`-critical index at least `K = ⌈alphaLarge d β / τ⌉` under
an antitone influence ordering `e`, then for at least a `1 / (2 C^d)` fraction of restrictions `ρ`
fixing the first `min K n` coordinates `H`, `restrictBool f H ρ` is `β`-close to a constant. -/
theorem lemma_3_5 {n d : ℕ} (hd : 1 ≤ d) {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (e : Fin n ≃ ι) {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hvar : variance p = 1) (hrep : RepresentsPTF p f)
    {K : ℕ} (hK_alpha : alphaLarge d β / τ ≤ (K : ℝ))
    (hcrit : (K : ℕ∞) ≤ criticalIndex e τ p) :
    let H : Finset ι := Finset.univ.filter fun x ↦ (e.symm x).val < K
    1 / (2 * constC ^ d) ≤
      cubeProb fun ρ : ι → Bool ↦ IsCloseToConst β (restrictBool f H ρ) := by
  classical
  intro H
  by_cases hKn : n ≤ K
  · -- All variables are fixed, so every restriction is constant (`0`-close to constant).
    have hHuniv : H = Finset.univ := by
      ext x
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le (e.symm x).isLt hKn
    have hall : ∀ ρ : ι → Bool, IsCloseToConst β (restrictBool f H ρ) := by
      intro ρ
      refine ⟨f ρ, ?_⟩
      have hconst : restrictBool f H ρ = fun _ ↦ f ρ := by
        funext x
        rw [restrictBool_apply]
        congr 1
        funext i
        simp [Finset.piecewise, hHuniv]
      rw [hconst, ptfDist_self]
      exact hβ0.le
    rw [cubeProb_of_forall hall]
    have hC : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
    rw [div_le_one (by positivity)]
    linarith
  · have hK_lt_n : K < n := Nat.lt_of_not_le hKn
    -- Tail total influence bound from Lemma 3.2: `∑_{i ∈ Hᶜ} Inf_i(p) ≤ d * exp(-alphaLarge d β)`.
    have htail_eq : ∑ i ∈ Hᶜ, influence i p = tailInfluence e p K := by
      unfold tailInfluence
      refine Finset.sum_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun i hi ↦ ?_) (fun x _ ↦ by simp)
      · have hx' : ¬ (e.symm x).val < K := by
          simpa [H] using Finset.mem_compl.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_not_lt hx'⟩
      · refine ⟨e i, Finset.mem_compl.2 ?_, by simp⟩
        have hiK : K ≤ i.val := (Finset.mem_filter.1 hi).2
        simp [H, not_lt.2 hiK]
    have h1mτ : 0 ≤ 1 - τ := by
      have hK_pos : 0 < K := by
        have hpos : 0 < alphaLarge d β := by
          unfold alphaLarge
          have hlog1 : 0 ≤ Real.log (Real.log (1 / β) + 2) :=
            Real.log_nonneg (by linarith [Real.log_nonneg ((one_le_div hβ0).2 hβ1)])
          have hlog2 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
          positivity
        have hKpos_r : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (div_pos hpos hτ) hK_alpha
        exact_mod_cast hKpos_r
      have h0lt : (0 : ℕ∞) < criticalIndex e τ p :=
        lt_of_lt_of_le (by exact_mod_cast hK_pos) hcrit
      have hgt := criticalIndex_gt_spec e (Nat.lt_of_le_of_lt (Nat.zero_le _) hK_lt_n) h0lt
      rw [tailInfluence_zero] at hgt
      have hle : influence (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hK_lt_n⟩) p ≤
          totalInfluence p := influence_le_totalInfluence _ _
      have htot_pos : 0 < totalInfluence p := by
        by_contra hnp
        have h0 : totalInfluence p = 0 := le_antisymm (not_lt.1 hnp) (totalInfluence_nonneg p)
        rw [h0, mul_zero] at hgt
        linarith [influence_nonneg (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hK_lt_n⟩) p]
      nlinarith
    have htail_exp : ∑ i ∈ Hᶜ, influence i p ≤ (d : ℝ) * Real.exp (-alphaLarge d β) := by
      rw [htail_eq]
      have h32 := lemma_3_2 e hK_lt_n.le hcrit
      have htot : totalInfluence p ≤ (d : ℝ) := by
        simpa [hvar] using totalInfluence_le_deg_mul_variance hp
      have h1e : (1 - τ) ^ K ≤ Real.exp (-alphaLarge d β) := by
        have hbase : 1 - τ ≤ Real.exp (-τ) := by
          linarith [Real.add_one_le_exp (-τ)]
        calc (1 - τ) ^ K ≤ (Real.exp (-τ)) ^ K := pow_le_pow_left₀ h1mτ hbase K
          _ = Real.exp (-(K : ℝ) * τ) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-alphaLarge d β) := by
              refine Real.exp_le_exp.2 ?_
              have hKτ : alphaLarge d β ≤ (K : ℝ) * τ := (div_le_iff₀ hτ).1 hK_alpha
              linarith
      calc tailInfluence e p K ≤ (1 - τ) ^ K * totalInfluence p := h32
        _ ≤ Real.exp (-alphaLarge d β) * (d : ℝ) :=
            mul_le_mul h1e htot (totalInfluence_nonneg p) (Real.exp_pos _).le
        _ = (d : ℝ) * Real.exp (-alphaLarge d β) := mul_comm _ _
    have htail_half : ∑ i ∈ Hᶜ, influence i p ≤ 1 / 2 := by
      refine htail_exp.trans ?_
      have h40 : (d : ℝ) * Real.exp (-alphaLarge d β) ≤
        (d : ℝ) * Real.exp (-(40 * (d : ℝ))) := by
        gcongr
        unfold alphaLarge
        have hlog1 : 0 ≤ Real.log (Real.log (1 / β) + 2) :=
          Real.log_nonneg (by linarith [Real.log_nonneg ((one_le_div hβ0).2 hβ1)])
        have hlog2 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
        nlinarith
      refine h40.trans ?_
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hlin : 1 + 40 * (d : ℝ) ≤ Real.exp (40 * (d : ℝ)) := by
        linarith [Real.add_one_le_exp (40 * (d : ℝ))]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      linarith
    have h37 := lemma_3_7 hp hvar htail_half
    have h38 := lemma_3_8 hd hβ0 hβ1 hp htail_exp
    -- Union bound: `Pr[good] ≥ Pr[(i)] - Pr[¬(ii)] ≥ 1/C^d - 1/(2 C^d) = 1/(2 C^d)`.
    let A : Finset (ι → Bool) := Finset.univ.filter fun ρ ↦ tStar d ≤ |headPoly p H ρ|
    let B : Finset (ι → Bool) :=
      Finset.univ.filter fun ρ ↦ tStar d / tailMult d β < √(variance (restrictPoly p H ρ))
    let G : Finset (ι → Bool) := Finset.univ.filter fun ρ ↦ IsCloseToConst β (restrictBool f H ρ)
    have hsub : A \ B ⊆ G := by
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, ?_⟩
      refine isCloseToConst_of_isGoodRestriction hd hβ0 hβ1 hp hrep ?_
      refine ⟨(Finset.mem_filter.1 hρ.1).2, ?_⟩
      have hnotB : ¬ tStar d / tailMult d β < √(variance (restrictPoly p H ρ)) := by
        intro hlt
        exact hρ.2 (Finset.mem_filter.2 ⟨Finset.mem_univ ρ, hlt⟩)
      exact not_lt.1 hnotB
    have hcard_sdiff : (#A : ℝ) - (#B : ℝ) ≤ (#G : ℝ) := by
      have h1 : #A ≤ #(A \ B) + #B := by
        calc #A ≤ #(A \ B ∪ B) :=
          Finset.card_le_card (by intro x hx; by_cases h : x ∈ B <;> simp [hx, h])
          _ ≤ #(A \ B) + #B := Finset.card_union_le _ _
      have h2 : #(A \ B) ≤ #G := Finset.card_le_card hsub
      have h3 : (#A : ℝ) ≤ (#G : ℝ) + (#B : ℝ) := by exact_mod_cast (h1.trans (by omega))
      linarith
    have hdens_sdiff : (dens A : ℝ) - (dens B : ℝ) ≤ (dens G : ℝ) := by
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hcard_sdiff (by positivity)
    have hCeq : constC⁻¹ ^ d - 1 / (2 * constC ^ d) = 1 / (2 * constC ^ d) := by
      rw [inv_pow]; ring
    rw [cubeProb_eq_dens]
    linarith

end LargeCriticalIndex

end Papers.toc_v010a002
