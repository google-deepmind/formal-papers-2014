module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JinHua Fei, "Hardy-Littlewood Conjecture and
   Exceptional real Zero", arXiv:1407.7289 (v1), https://arxiv.org/abs/1407.7289. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.LandauPageZeros
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_1407_7289.CharacterSums
public import Papers.arxiv_1407_7289.GoldbachAdditive
public import Papers.arxiv_1407_7289.PrimeCountingAsymptotics
public import Papers.arxiv_1407_7289.SecondMomentLower

import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Exponential Sum Second Moments: Landau–Page Second-Part Asymptotic Upper Bound

Formalizes *The second part* of the proof of the main theorem in `arXiv:1407.7289v1`
(`main.tex`, lines 201–236): combining Lemma 3 (Landau–Page prime
counting in APs and logarithmic-integral expansions), Lemma 4 (shifted primitive Gauss sums),
Lemma 5 (`τ(χ) = i √m`, hence `τ(χ)² = -m`), and Lemma 6 (Ramanujan second moment and character
orthogonality), for any odd primitive quadratic character `χ` modulo `m ≥ 3` with real zero
`β ∈ [1 - c₀ / (log m + 2), 1)`, the second moment `primeExpSumSecondMoment x m` is bounded above
up to `m ≤ exp(c₁ √(log x))` by
`m x² / (φ(m) log² x) - m x^{2β} / (φ(m) β² log² x) + O(m x² / (φ(m) log³ x) +`
`m³ x² exp(-c₁ √(log x)))`.

## Main declarations

- `Papers.«arxiv-1407.7289».second_part_primeExpSum_approx`: pointwise Ramanujan–Gauss asymptotic
  approximation of `primeExpSum x m k` (`arXiv:1407.7289v1`, lines 205–213).
- `Papers.«arxiv-1407.7289».second_part_asymptotic_upper_bound`: Second Part unconditional
  Landau–Page upper bound in the presence of an exceptional real zero `β`
  (`arXiv:1407.7289v1`, lines 219–236).

## Source correspondence

- `main.tex` (`arXiv:1407.7289v1`):
  - Lines 203–215 (`PROOF OF THEOREM`, *The second part*, pointwise expansion of
    `∑_{3 ≤ p ≤ x} e(pk / m)`): `Papers.«arxiv-1407.7289».second_part_primeExpSum_approx`.
  - Lines 219–236 (`PROOF OF THEOREM`, *The second part*, second-moment expansion and upper bound):
    `Papers.«arxiv-1407.7289».second_part_asymptotic_upper_bound`.
-/

public section

namespace Papers.arxiv_1407_7289

open Complex Finset Real

private lemma one_le_mul_exp_neg_sqrt_four {x c : ℝ} (hx : 4 ≤ x) (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) :
    (1 : ℝ) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hlog1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
    have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hx_ge : Real.exp (c * Real.sqrt (Real.log x)) ≤ x :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by linarith))
  calc (1 : ℝ) = Real.exp (c * Real.sqrt (Real.log x)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; simp
    _ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le

private lemma sum_chi_sq_eq_totient {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hquad : χ.IsQuadratic) :
    ∑ k ∈ Finset.Icc 1 m, χ (k : ZMod m) ^ 2 = (m.totient : ℂ) := by
  rw [sum_Icc_one_eq_sum_ZMod m (fun x ↦ χ x ^ 2)]
  have h1 : ∑ x : ZMod m, χ x ^ 2 = ∑ x : ZMod m, if IsUnit x then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : IsUnit x
    · rw [ite_eq_left hx]
      rcases hquad x with h0 | h1 | hm1
      · exact absurd h0 (hx.map χ).ne_zero
      · rw [h1, one_pow]
      · rw [hm1]; norm_num
    · rw [ite_eq_right hx, MulChar.map_nonunit _ hx, sq, mul_zero]
  have hcard : (Finset.univ.filter (fun x : ZMod m ↦ IsUnit x)).card = m.totient := by
    rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
    refine (Finset.card_bij (s := (Finset.univ : Finset (ZMod m)ˣ)) (fun u _ ↦ (u : ZMod m))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h ↦ Units.val_injective h)
      (fun x hx ↦ ?_)).symm
    rcases (Finset.mem_filter.mp hx).2 with ⟨u, rfl⟩
    exact ⟨u, Finset.mem_univ _, rfl⟩
  rw [h1, ← Finset.sum_filter (p := IsUnit), Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private lemma primeExpSum_approx_of_landauPage {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {χ : DirichletCharacter ℂ m} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    {c₁ C_lp β x : ℝ} (hc₁_pos : 0 < c₁) (hc₁_4 : c₁ ≤ 1 / 4) (hC_lp_pos : 0 < C_lp)
    (hβ1 : β ≤ 1) (hx4 : 4 ≤ x)
    (hLP_ap : ∀ a : ℤ, IsCoprime a (m : ℤ) →
      ‖(Nat.primeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ)‖ ≤
        C_lp * x * Real.exp (-c₁ * Real.sqrt (Real.log x)))
    (k : ℕ) :
    let Rk : ℂ := ∑ a ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m),
      eAdd (((a * k : ℕ) : ℝ) / m)
    let Mk : ℂ := ((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ) * Rk -
      gaussSumStd χ * χ (k : ZMod m) * ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ)
    ‖primeExpSum x m k - Mk‖ ≤
      (C_lp + 2) * m * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) ∧
    ‖Mk‖ ≤ 202 * m * x := by
  intro Rk Mk
  have hm_pos : 0 < m := by omega
  have hx_pos : 0 < x := by linarith
  have h1_le_exp : (1 : ℝ) ≤ x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
    one_le_mul_exp_neg_sqrt_four hx4 hc₁_pos.le hc₁_4
  obtain ⟨err0, hdecomp, herr0⟩ := primeExpSum_eq_coprime_residue_sum_add x hm_pos k
  let S := (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m)
  have hcardS : (S.card : ℝ) ≤ m := by
    have hsub : S ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
    have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 m)
    exact_mod_cast hle
  have hmain_id : (∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) *
      (((TauCeti.Real.logIntegral x : ℂ) -
        χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ))) = Mk := by
    have hsplit : ∀ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) *
        (((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ)) =
        ((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ) * eAdd (((a * k : ℕ) : ℝ) / m) -
          ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ) *
            (χ (a : ZMod m) * eAdd (((a * k : ℕ) : ℝ) / m)) := fun a _ ↦ by
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hchar_sum : (∑ a ∈ S, χ (a : ZMod m) * eAdd (((a * k : ℕ) : ℝ) / m)) =
        χ (k : ZMod m) * gaussSumStd χ := by
      rw [Finset.sum_filter]
      have hcongr : ∑ a ∈ Finset.Icc 1 m,
          (if Nat.Coprime a m then χ (a : ZMod m) * eAdd (((a * k : ℕ) : ℝ) / m) else 0) =
          ∑ a ∈ Finset.Icc 1 m, χ (a : ZMod m) * eAdd (((k * a : ℕ) : ℝ) / m) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : Nat.Coprime a m
        · rw [ite_eq_left ha, mul_comm a k]
        · have hu : ¬ IsUnit (a : ZMod m) := by rwa [ZMod.isUnit_iff_coprime]
          rw [ite_eq_right ha, MulChar.map_nonunit _ hu, zero_mul]
      rw [hcongr]
      have hshift := lemma4_gaussSum_shift hprim (k : ℤ)
      have hcast : ∀ a : ℕ, (((k : ℤ) * (a : ℤ) : ℤ) : ℝ) = ((k * a : ℕ) : ℝ) := fun a ↦ by
        push_cast; rfl
      simp_rw [hcast] at hshift
      have hstar : star (χ (k : ZMod m)) = χ (k : ZMod m) := by
        rcases hquad (k : ZMod m) with h0 | h1 | hm1
        · simp [h0]
        · simp [h1]
        · simp [hm1]
      have hcast_k : ((k : ℤ) : ZMod m) = (k : ZMod m) := Int.cast_natCast k
      rw [hcast_k, hstar] at hshift
      exact hshift
    rw [hchar_sum]
    dsimp only [Mk, Rk, S]
    ring
  have hdiff_eq : primeExpSum x m k - Mk =
      (∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) *
        ((oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ))) + err0 := by
    rw [hdecomp, ← hmain_id]
    have hsub_sum : (∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) * (oddPrimeCountingMod x m a : ℂ)) -
        (∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) * (((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ))) =
        ∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) *
          ((oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
            χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [← hsub_sum]
    ring
  have hterm_bd : ∀ a ∈ S,
      ‖eAdd (((a * k : ℕ) : ℝ) / m) *
        ((oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ))‖ ≤
        (C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    intro a ha
    have ha_cop : Nat.Coprime a m := (Finset.mem_filter.mp ha).2
    have ha_int : IsCoprime (a : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr ha_cop
    rw [norm_mul, norm_eAdd, one_mul]
    have htri := norm_sub_le
      ((oddPrimeCountingMod x m a : ℂ) - (Nat.primeCountingMod x m a : ℂ))
      (((TauCeti.Real.logIntegral x : ℂ) -
        χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ) -
        (Nat.primeCountingMod x m a : ℂ))
    have h1 : ‖(oddPrimeCountingMod x m a : ℂ) - (Nat.primeCountingMod x m a : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_oddPrimeCountingMod_sub_primeCountingMod_le x m a
    have h2 := hLP_ap a ha_int
    rw [norm_sub_rev, Int.cast_natCast] at h2
    have hid : ((oddPrimeCountingMod x m a : ℂ) - (Nat.primeCountingMod x m a : ℂ)) -
        (((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ) -
          (Nat.primeCountingMod x m a : ℂ)) =
        (oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ) := by
      ring
    rw [hid] at htri
    calc ‖(oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
            χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ)‖
        ≤ 1 + C_lp * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
          htri.trans (add_le_add h1 h2)
      _ ≤ 1 * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) +
            C_lp * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by linarith
      _ = (C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
  have herr_bd : ‖primeExpSum x m k - Mk‖ ≤
      (C_lp + 2) * m * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    rw [hdiff_eq]
    have hsum_le : ‖∑ a ∈ S, eAdd (((a * k : ℕ) : ℝ) / m) *
        ((oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ))‖ ≤
        (S.card : ℝ) * ((C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
      calc _ ≤ ∑ a ∈ S, ‖eAdd (((a * k : ℕ) : ℝ) / m) *
              ((oddPrimeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
                χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ S, (C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
            Finset.sum_le_sum hterm_bd
        _ = (S.card : ℝ) * ((C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
            simp [S]
    have hnn_exp : 0 ≤ (C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by positivity
    have hS_bd : (S.card : ℝ) * ((C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ≤
        m * ((C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
      mul_le_mul_of_nonneg_right hcardS hnn_exp
    have herr0_bd : ‖err0‖ ≤ m * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
      herr0.trans (le_mul_of_one_le_right (by positivity) h1_le_exp)
    calc ‖(∑ a ∈ S, _) + err0‖
        ≤ ‖∑ a ∈ S, _‖ + ‖err0‖ := norm_add_le _ _
      _ ≤ m * ((C_lp + 1) * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) +
            m * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
          add_le_add (hsum_le.trans hS_bd) herr0_bd
      _ = (C_lp + 2) * m * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
  refine ⟨herr_bd, ?_⟩
  have hlogx1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hli_le : TauCeti.Real.logIntegral x ≤ 101 * x := by
    have h1 := (abs_le.mp (lemma3_logIntegral_asymp.2 hx4)).2
    have h2 : x / Real.log x ≤ x := div_le_self hx_pos.le hlogx1
    have h3 : x / Real.log x ^ 2 ≤ x := div_le_self hx_pos.le (by nlinarith)
    linarith
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg (by linarith)
  have hRk_le : ‖Rk‖ ≤ m.totient := by
    have hcard_tot : S.card ≤ m.totient := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_le_card_of_injOn (fun a ↦ a % m) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      · rcases Finset.mem_filter.mp ha with ⟨_, ha_cop⟩
        have hu : IsUnit ((a % m : ℕ) : ZMod m) := by
          simp [(ZMod.isUnit_iff_coprime a m).mpr ha_cop]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hm_pos),
          ((ZMod.isUnit_iff_coprime (a % m) m).mp hu).symm⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
        dsimp only at h
        rcases lt_or_eq_of_le ha₁.1.2 with h1' | rfl <;>
          rcases lt_or_eq_of_le ha₂.1.2 with h2' | rfl
        · rwa [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h
        · rw [Nat.mod_self, Nat.mod_eq_of_lt h1'] at h
          omega
        · rw [Nat.mod_self, Nat.mod_eq_of_lt h2'] at h
          omega
        · rfl
    calc ‖Rk‖ ≤ ∑ _a ∈ S, ‖eAdd (((_a * k : ℕ) : ℝ) / m)‖ := norm_sum_le _ _
      _ = (S.card : ℝ) := by simp [S]
      _ ≤ (m.totient : ℝ) := by exact_mod_cast hcard_tot
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hterm1_bd : ‖((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ) * Rk‖ ≤ 101 * m * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hli_nn htot_pos.le)]
    calc (TauCeti.Real.logIntegral x / m.totient) * ‖Rk‖
        ≤ (TauCeti.Real.logIntegral x / m.totient) * m.totient :=
          mul_le_mul_of_nonneg_left hRk_le (by positivity)
      _ = TauCeti.Real.logIntegral x := div_mul_cancel₀ _ htot_pos.ne'
      _ ≤ 101 * x := hli_le
      _ ≤ 101 * (m * x) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx_pos.le hm_real)
          (by norm_num)
      _ = 101 * m * x := by ring
  have hgs_norm : ‖gaussSumStd χ‖ = Real.sqrt m := by
    rw [gaussSumStd_def]
    exact DirichletCharacter.norm_gaussSum_stdAddChar hprim
  have hsqrt_le : Real.sqrt m ≤ m := Real.sqrt_le_self_iff.mpr (Or.inr hm_real)
  have htot_ge1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm_pos
  have hterm2_bd :
      ‖gaussSumStd χ * χ (k : ZMod m) * ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ)‖ ≤
        101 * m * x := by
    have hlip_nn : 0 ≤ Real.logIntegralPow β x := Real.logIntegralPow_nonneg β (by linarith)
    have hlip_le : Real.logIntegralPow β x ≤ 101 * x := by
      have hsub : Real.logIntegralPow β x ≤ TauCeti.Real.logIntegral x := by
        rw [Real.logIntegralPow_def, TauCeti.Real.logIntegral_def]
        have hint : IntervalIntegrable (fun t ↦ (Real.log t)⁻¹) MeasureTheory.volume 2 x := by
          simpa only [pow_one] using
            TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith)
        refine intervalIntegral.integral_mono_on (by linarith) ?_ hint fun t ht ↦ ?_
        · refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
          rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x)] at ht
          exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).mul
            ((Real.continuousAt_log (by linarith [ht.1])).inv₀
              (Real.log_pos (by linarith [ht.1])).ne'))
        · have ht1 : (1 : ℝ) ≤ t := by linarith [ht.1]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.log_nonneg ht1))
            (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith))
      exact hsub.trans hli_le
    rw [norm_mul, norm_mul, hgs_norm, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hlip_nn htot_pos.le)]
    have hchi_le : ‖χ (k : ZMod m)‖ ≤ 1 := χ.norm_le_one _
    have hdiv_le : Real.logIntegralPow β x / m.totient ≤ 101 * x :=
      (div_le_self hlip_nn htot_ge1).trans hlip_le
    calc Real.sqrt m * ‖χ (k : ZMod m)‖ * (Real.logIntegralPow β x / m.totient)
        ≤ m * 1 * (101 * x) :=
          mul_le_mul (mul_le_mul hsqrt_le hchi_le (norm_nonneg _) (by positivity))
            hdiv_le (by positivity) (by positivity)
      _ = 101 * m * x := by ring
  calc ‖Mk‖
      = ‖((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ) * Rk +
          -(gaussSumStd χ * χ (k : ZMod m) * ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ))‖ := by
        dsimp only [Mk]
        ring_nf
    _ ≤ ‖((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ) * Rk‖ +
          ‖-(gaussSumStd χ * χ (k : ZMod m) *
            ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ 101 * m * x + 101 * m * x := by rw [norm_neg]; exact add_le_add hterm1_bd hterm2_bd
    _ = 202 * m * x := by ring

/-- Pointwise Ramanujan–Gauss asymptotic approximation of `primeExpSum x m k`: there exist
absolute constants `c₀, c₁, C > 0` (`c₀ ≤ 1 / 40`, `c₁ ≤ 1 / 4`) such that for every `m ≥ 3`,
every primitive quadratic character `χ` modulo `m` with real zero `β ∈ [1 - c₀ / (log m + 2), 1)`,
every `x ≥ 4` satisfying `m ≤ exp(c₁ √(log x))`, and every `k : ℕ`, `primeExpSum x m k` agrees
with `(Li x / φ(m)) * ∑_{a=1, (a,m)=1}^m e(ak / m) - (τ(χ) χ(k) / φ(m)) * Li_β(x)` up to norm
error `C * m * x * exp(-c₁ √(log x))`. -/
theorem second_part_primeExpSum_approx :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ (m : ℕ) [NeZero m], 3 ≤ m →
        ∀ (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ.IsQuadratic →
          ∀ β : ℝ, 1 - c₀ / (Real.log m + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ x : ℝ, 4 ≤ x → (m : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              ∀ k : ℕ,
                ‖primeExpSum x m k -
                  (((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ) *
                    (∑ a ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m),
                      eAdd (((a * k : ℕ) : ℝ) / m)) -
                    gaussSumStd χ * χ (k : ZMod m) *
                      ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ))‖ ≤
                  C * m * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
  obtain ⟨c₀, c_lp, C_lp, hc₀_pos, hc₀_40, hc_lp_pos, hC_lp_pos, _, _, hLP_zero⟩ :=
    lemma3_landauPage_primeCountingMod
  let c₁ : ℝ := min c_lp (1 / 4)
  have hc₁_pos : 0 < c₁ := lt_min hc_lp_pos (by norm_num)
  have hc₁_4 : c₁ ≤ 1 / 4 := min_le_right _ _
  have hc₁_lp : c₁ ≤ c_lp := min_le_left _ _
  refine ⟨c₀, c₁, C_lp + 2, hc₀_pos, hc₀_40, hc₁_pos, hc₁_4, by positivity,
    fun m _ hm3 χ hprim hquad β hβ_lo hβ_lt hLβ x hx4 hm_exp k ↦ ?_⟩
  have hchi_ne : χ ≠ 1 := by
    intro h1
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  have hm_lp : (m : ℝ) ≤ Real.exp (c_lp * Real.sqrt (Real.log x)) :=
    hm_exp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hc₁_lp (Real.sqrt_nonneg _)))
  have hLP_ap : ∀ a : ℤ, IsCoprime a (m : ℤ) →
      ‖(Nat.primeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ)‖ ≤
        C_lp * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    intro a ha
    have h := hLP_zero m a ha χ hchi_ne β hβ_lo hβ_lt hLβ x (by linarith) hm_lp
    have hexp : Real.exp (-c_lp * Real.sqrt (Real.log x)) ≤
        Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  exact (primeExpSum_approx_of_landauPage hm3 hprim hquad hc₁_pos hc₁_4 hC_lp_pos hβ_lt.le hx4
    hLP_ap k).1

private lemma sq_sub_sq_le_of_abs_sub {u v R : ℝ} (huv : |u - v| ≤ R) (hv_nn : 0 ≤ v) :
    |u ^ 2 - v ^ 2| ≤ R ^ 2 + 2 * v * R := by
  have hid : u ^ 2 - v ^ 2 = (u - v) ^ 2 + 2 * v * (u - v) := by ring
  have h1 : (u - v) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) huv 2
  have h2 : |2 * v * (u - v)| ≤ 2 * v * R := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hv_nn]
    exact mul_le_mul_of_nonneg_left huv (by positivity)
  calc |u ^ 2 - v ^ 2|
      = |(u - v) ^ 2 + 2 * v * (u - v)| := by rw [hid]
    _ ≤ |(u - v) ^ 2| + |2 * v * (u - v)| := abs_add_le _ _
    _ = (u - v) ^ 2 + |2 * v * (u - v)| := by rw [abs_of_nonneg (sq_nonneg _)]
    _ ≤ R ^ 2 + 2 * v * R := add_le_add h1 h2

/-- Unconditional Landau–Page asymptotic upper bound on `primeExpSumSecondMoment` in the presence
of an exceptional real zero: there exist absolute constants `c₀, c₁, C > 0` (`c₀ ≤ 1 / 40`,
`c₁ ≤ 1 / 4`) such that:
1. at most one nonprincipal character `χ` modulo `m` has a real zero
   `β ∈ [1 - c₀ / (log m + 2), 1)`, and any such `χ` is quadratic and `β` is simple and unique;
2. for every `m ≥ 3`, every odd primitive quadratic character `χ` modulo `m` with real zero
   `β ∈ [1 - c₀ / (log m + 2), 1)`, and every `x ≥ 4` satisfying `m ≤ exp(c₁ √(log x))`,
   `M₂(x, m).re ≤ (m * x²) / (φ(m) * log² x) - (m * x^{2β}) / (φ(m) * β² * log² x) +
     20500 * (m * x²) / (φ(m) * log³ x) + C * m³ * x² * exp(-c₁ √(log x))`. -/
theorem second_part_asymptotic_upper_bound :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (m : ℕ) [NeZero m], 3 ≤ m →
        ∀ (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ.IsQuadratic → ¬ χ.Even →
          ∀ β : ℝ, 1 - c₀ / (Real.log m + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ x : ℝ, 4 ≤ x → (m : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              (primeExpSumSecondMoment x m).re ≤
                ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 2) -
                  ((m : ℝ) * x ^ (2 * β)) / ((m.totient : ℝ) * β ^ 2 * Real.log x ^ 2) +
                  20500 * ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 3) +
                  C * (m : ℝ) ^ 3 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₀, c_lp, C_lp, hc₀_pos, hc₀_40, hc_lp_pos, hC_lp_pos, hLP, _, hLP_zero⟩ :=
    lemma3_landauPage_primeCountingMod
  let c₁ : ℝ := min c_lp (1 / 4)
  have hc₁_pos : 0 < c₁ := lt_min hc_lp_pos (by norm_num)
  have hc₁_4 : c₁ ≤ 1 / 4 := min_le_right _ _
  have hc₁_lp : c₁ ≤ c_lp := min_le_left _ _
  let C_sq : ℝ := (C_lp + 2) * (C_lp + 406)
  refine ⟨c₀, c₁, C_sq, hc₀_pos, hc₀_40, hc₁_pos, hc₁_4, by positivity, hLP,
    fun m _ hm3 χ hprim hquad hodd β hβ_lo hβ_lt hLβ x hx4 hm_exp ↦ ?_⟩
  have hm_pos : 0 < m := by omega
  have hx_pos : 0 < x := by linarith
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have htot_ne : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hβ34 : (3 / 4 : ℝ) ≤ β := by
    have : c₀ / (Real.log m + 2) ≤ 1 / 80 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.log_nonneg (by exact_mod_cast hm_pos : (1 : ℝ) ≤ m)]
    linarith
  have hβ_pos : 0 < β := by linarith
  have hchi_ne : χ ≠ 1 := by
    intro h1
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  have hm_lp : (m : ℝ) ≤ Real.exp (c_lp * Real.sqrt (Real.log x)) :=
    hm_exp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hc₁_lp (Real.sqrt_nonneg _)))
  have hLP_ap : ∀ a : ℤ, IsCoprime a (m : ℤ) →
      ‖(Nat.primeCountingMod x m a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
          χ (a : ZMod m) * (Real.logIntegralPow β x : ℂ)) / (m.totient : ℂ)‖ ≤
        C_lp * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    intro a ha
    have h := hLP_zero m a ha χ hchi_ne β hβ_lo hβ_lt hLβ x (by linarith) hm_lp
    have hexp : Real.exp (-c_lp * Real.sqrt (Real.log x)) ≤
        Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  let Rk : ℕ → ℂ := fun k ↦
    ∑ a ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m), eAdd (((a * k : ℕ) : ℝ) / m)
  let A_c : ℂ := ((TauCeti.Real.logIntegral x / m.totient : ℝ) : ℂ)
  let B_c : ℂ := ((Real.logIntegralPow β x / m.totient : ℝ) : ℂ)
  let Mk : ℕ → ℂ := fun k ↦ A_c * Rk k - gaussSumStd χ * χ (k : ZMod m) * B_c
  have hterm_sq_diff : ∀ k ∈ Finset.Icc 1 m,
      ‖primeExpSum x m k ^ 2 - Mk k ^ 2‖ ≤
        C_sq * (m : ℝ) ^ 2 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    intro k _
    obtain ⟨herr_k, hMk_k⟩ :=
      primeExpSum_approx_of_landauPage hm3 hprim hquad hc₁_pos hc₁_4 hC_lp_pos hβ_lt.le hx4
        hLP_ap k
    have hexp_le1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁_pos.le) (Real.sqrt_nonneg _))
    have herr_mx : ‖primeExpSum x m k - Mk k‖ ≤ (C_lp + 2) * m * x :=
      herr_k.trans (mul_le_of_le_one_right (by positivity) hexp_le1)
    have hsum_norm : ‖primeExpSum x m k + Mk k‖ ≤ (C_lp + 406) * m * x := by
      have hid : primeExpSum x m k + Mk k = (primeExpSum x m k - Mk k) + 2 * Mk k := by ring
      rw [hid]
      calc ‖(primeExpSum x m k - Mk k) + 2 * Mk k‖
          ≤ ‖primeExpSum x m k - Mk k‖ + 2 * ‖Mk k‖ := by
            simpa [norm_mul] using norm_add_le (primeExpSum x m k - Mk k) (2 * Mk k)
        _ ≤ (C_lp + 2) * m * x + 2 * (202 * m * x) :=
            add_le_add herr_mx (mul_le_mul_of_nonneg_left hMk_k zero_le_two)
        _ = (C_lp + 406) * m * x := by ring
    have hsq_id : primeExpSum x m k ^ 2 - Mk k ^ 2 =
        (primeExpSum x m k - Mk k) * (primeExpSum x m k + Mk k) := by ring
    rw [hsq_id, norm_mul]
    calc ‖primeExpSum x m k - Mk k‖ * ‖primeExpSum x m k + Mk k‖
        ≤ ((C_lp + 2) * m * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) *
            ((C_lp + 406) * m * x) :=
          mul_le_mul herr_k hsum_norm (norm_nonneg _) (by positivity)
      _ = C_sq * (m : ℝ) ^ 2 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
          dsimp only [C_sq]; ring
  have hsum_sq_diff : ‖primeExpSumSecondMoment x m - ∑ k ∈ Finset.Icc 1 m, Mk k ^ 2‖ ≤
      C_sq * (m : ℝ) ^ 3 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    rw [primeExpSumSecondMoment_def, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.Icc 1 m, (primeExpSum x m k ^ 2 - Mk k ^ 2)‖
        ≤ ∑ k ∈ Finset.Icc 1 m, ‖primeExpSum x m k ^ 2 - Mk k ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 m,
            C_sq * (m : ℝ) ^ 2 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
          Finset.sum_le_sum hterm_sq_diff
      _ = (m : ℝ) * (C_sq * (m : ℝ) ^ 2 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
          simp
      _ = C_sq * (m : ℝ) ^ 3 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
  have hMk_sq_sum : (∑ k ∈ Finset.Icc 1 m, Mk k ^ 2) =
      ((((m : ℝ) * TauCeti.Real.logIntegral x ^ 2) / (m.totient : ℝ) -
        ((m : ℝ) * Real.logIntegralPow β x ^ 2) / (m.totient : ℝ) : ℝ) : ℂ) := by
    have hexp : ∀ k ∈ Finset.Icc 1 m, Mk k ^ 2 =
        A_c ^ 2 * Rk k ^ 2 -
          (2 * A_c * B_c * gaussSumStd χ) * (χ (k : ZMod m) * Rk k) +
          (B_c ^ 2 * gaussSumStd χ ^ 2) * χ (k : ZMod m) ^ 2 := fun k _ ↦ by
      dsimp only [Mk]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hR2 : ∑ k ∈ Finset.Icc 1 m, Rk k ^ 2 = (m : ℂ) * (m.totient : ℂ) := by
      have h := lemma6_part1_ramanujan_sq (by omega : 2 ≤ m)
      simpa only [Rk, filter_Icc_pred_coprime_eq (by omega : 2 ≤ m)] using h
    have hchiR : ∑ k ∈ Finset.Icc 1 m, χ (k : ZMod m) * Rk k = 0 :=
      lemma6_part2_char_ramanujan_orthog_Icc (by omega : 2 ≤ m) hprim
    have hchi2 : ∑ k ∈ Finset.Icc 1 m, χ (k : ZMod m) ^ 2 = (m.totient : ℂ) :=
      sum_chi_sq_eq_totient hquad
    have hgs2 : gaussSumStd χ ^ 2 = -(m : ℂ) :=
      (gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hodd).2
    rw [hR2, hchiR, hchi2, hgs2]
    dsimp only [A_c, B_c]
    push_cast
    field_simp
    ring
  have hre_diff : (primeExpSumSecondMoment x m).re ≤
      ((m : ℝ) * TauCeti.Real.logIntegral x ^ 2) / (m.totient : ℝ) -
        ((m : ℝ) * Real.logIntegralPow β x ^ 2) / (m.totient : ℝ) +
        C_sq * (m : ℝ) ^ 3 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    have hre1 : (primeExpSumSecondMoment x m).re - (∑ k ∈ Finset.Icc 1 m, Mk k ^ 2).re ≤
        C_sq * (m : ℝ) ^ 3 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hsum_sq_diff)
    rw [hMk_sq_sum, Complex.ofReal_re] at hre1
    linarith
  have hlogx3_le4 : Real.log x ^ 3 ≤ Real.log x ^ 4 :=
    pow_le_pow_right₀ hlogx1 (by norm_num)
  have hlogx3_pos : 0 < Real.log x ^ 3 := pow_pos hlogx_pos 3
  have hli_sq_le : TauCeti.Real.logIntegral x ^ 2 ≤
      x ^ 2 / Real.log x ^ 2 + 10200 * (x ^ 2 / Real.log x ^ 3) := by
    have h1 := lemma3_logIntegral_asymp.2 hx4
    have hsq := sq_sub_sq_le_of_abs_sub h1 (div_nonneg hx_pos.le hlogx_pos.le)
    have hR2 : (100 * (x / Real.log x ^ 2)) ^ 2 ≤ 10000 * (x ^ 2 / Real.log x ^ 3) := by
      have hid : (100 * (x / Real.log x ^ 2)) ^ 2 = 10000 * (x ^ 2 / Real.log x ^ 4) := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg x) hlogx3_pos hlogx3_le4) (by norm_num)
    have h2vR : 2 * (x / Real.log x) * (100 * (x / Real.log x ^ 2)) =
        200 * (x ^ 2 / Real.log x ^ 3) := by ring
    have hv_sq : (x / Real.log x) ^ 2 = x ^ 2 / Real.log x ^ 2 := by ring
    have hdiff := (abs_le.mp hsq).2
    linarith
  have hx2β : x ^ (2 * β) = (x ^ β) ^ 2 := by
    rw [two_mul, Real.rpow_add hx_pos, sq]
  have hxβ_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
  have hxβ_le : x ^ β ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hβ_lt.le
  have hxβ_sq_le : (x ^ β) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxβ_pos.le hxβ_le 2
  have hlib_sq_ge : x ^ (2 * β) / (β ^ 2 * Real.log x ^ 2) - 10300 * (x ^ 2 / Real.log x ^ 3) ≤
      Real.logIntegralPow β x ^ 2 := by
    have h1 := lemma3_logIntegralPow_asymp.2 hβ34 hβ_lt.le hx4
    have hsq := sq_sub_sq_le_of_abs_sub h1 (div_nonneg hxβ_pos.le (by positivity))
    have hR2 : (100 * (x ^ β / Real.log x ^ 2)) ^ 2 ≤ 10000 * (x ^ 2 / Real.log x ^ 3) := by
      have hid : (100 * (x ^ β / Real.log x ^ 2)) ^ 2 =
          10000 * ((x ^ β) ^ 2 / Real.log x ^ 4) := by ring
      rw [hid]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc (x ^ β) ^ 2 / Real.log x ^ 4
          ≤ x ^ 2 / Real.log x ^ 4 :=
            div_le_div_of_nonneg_right hxβ_sq_le (pow_nonneg hlogx_pos.le 4)
        _ ≤ x ^ 2 / Real.log x ^ 3 :=
            div_le_div_of_nonneg_left (sq_nonneg x) hlogx3_pos hlogx3_le4
    have h2vR : 2 * (x ^ β / (β * Real.log x)) * (100 * (x ^ β / Real.log x ^ 2)) ≤
        300 * (x ^ 2 / Real.log x ^ 3) := by
      have hid : 2 * (x ^ β / (β * Real.log x)) * (100 * (x ^ β / Real.log x ^ 2)) =
          (200 / β) * ((x ^ β) ^ 2 / Real.log x ^ 3) := by
        field_simp
        ring
      rw [hid]
      have hcoef : 200 / β ≤ 300 := by
        have h1' : (200 : ℝ) / β ≤ 200 / (3 / 4) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ34
        linarith
      have hfrac : (x ^ β) ^ 2 / Real.log x ^ 3 ≤ x ^ 2 / Real.log x ^ 3 :=
        div_le_div_of_nonneg_right hxβ_sq_le hlogx3_pos.le
      exact mul_le_mul hcoef hfrac (by positivity) (by norm_num)
    have hv_sq : (x ^ β / (β * Real.log x)) ^ 2 = x ^ (2 * β) / (β ^ 2 * Real.log x ^ 2) := by
      rw [hx2β]
      ring
    have hdiff := (abs_le.mp hsq).1
    linarith
  have hm_tot_nn : 0 ≤ (m : ℝ) / (m.totient : ℝ) := by positivity
  have hcomb : ((m : ℝ) * TauCeti.Real.logIntegral x ^ 2) / (m.totient : ℝ) -
      ((m : ℝ) * Real.logIntegralPow β x ^ 2) / (m.totient : ℝ) ≤
      ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 2) -
        ((m : ℝ) * x ^ (2 * β)) / ((m.totient : ℝ) * β ^ 2 * Real.log x ^ 2) +
        20500 * ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 3) := by
    have h1 : ((m : ℝ) * TauCeti.Real.logIntegral x ^ 2) / (m.totient : ℝ) ≤
        ((m : ℝ) / (m.totient : ℝ)) *
          (x ^ 2 / Real.log x ^ 2 + 10200 * (x ^ 2 / Real.log x ^ 3)) := by
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_left hli_sq_le hm_tot_nn
    have h2 : ((m : ℝ) / (m.totient : ℝ)) *
        (x ^ (2 * β) / (β ^ 2 * Real.log x ^ 2) - 10300 * (x ^ 2 / Real.log x ^ 3)) ≤
        ((m : ℝ) * Real.logIntegralPow β x ^ 2) / (m.totient : ℝ) := by
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_left hlib_sq_ge hm_tot_nn
    have halg : ((m : ℝ) / (m.totient : ℝ)) *
          (x ^ 2 / Real.log x ^ 2 + 10200 * (x ^ 2 / Real.log x ^ 3)) -
        ((m : ℝ) / (m.totient : ℝ)) *
          (x ^ (2 * β) / (β ^ 2 * Real.log x ^ 2) - 10300 * (x ^ 2 / Real.log x ^ 3)) =
        ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 2) -
          ((m : ℝ) * x ^ (2 * β)) / ((m.totient : ℝ) * β ^ 2 * Real.log x ^ 2) +
          20500 * ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 3) := by
      ring
    linarith
  linarith

end Papers.arxiv_1407_7289
