module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1404_3296.ProgressionBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Major-Arc Exponential-Sum Asymptotics on Shifted Farey Arcs

This module formalizes the major-arc exponential-sum approximations of Jin Li (`arXiv:1404.3296v1`),
approximating `windowPrimeExpSum` by
$\frac{\mu(q)}{\varphi(q)} u(\alpha - a/q, A)$ and `doubledPrimeExpSum` by
$\frac{C_q(2a)}{\varphi(q)} \tilde{u}(\alpha - a/q, A)$ on shifted Farey arcs
`shiftedMajorArc q a (arcParamTau N ε lam)` up to $O(A \exp(-c_4 \sqrt{\log N}))$.

## Main declarations

- `exists_majorArc_expSum_approx`,
  `exists_windowPrimeExpSum_majorArc_approx`,
  `exists_doubledPrimeExpSum_majorArc_approx`: simultaneous and individual major-arc
  exponential-sum asymptotics for $F(\alpha, A)$ and $\tilde{F}(\alpha, A)$ across moduli
  $1 \le q \le (\log N)^\lambda$ with $\gcd(a, q) = 1$.

## Source correspondence

- `arXiv:1404.3296v1`, Section 3.4 (Major-arc approximations for $F(\alpha, A)$ and
  $\tilde{F}(\alpha, A)$):
  `exists_majorArc_expSum_approx`,
  `exists_windowPrimeExpSum_majorArc_approx`,
  `exists_doubledPrimeExpSum_majorArc_approx`.
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Growth comparison, residue-class splitting, and divisor tail bound -/

private lemma exists_rpow_log_mul_exp_neg_sqrt_log_le {a B δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (Real.log x) ^ B * Real.exp (-a * Real.sqrt (Real.log x)) ≤ δ := by
  set k : ℕ := ⌈2 * B⌉₊ + 2
  have hkB : 2 * B + 1 ≤ (k : ℝ) := by dsimp only [k]; push_cast; linarith [Nat.le_ceil (2 * B)]
  set M : ℝ := (k.factorial : ℝ) / a ^ k
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  set S₀ : ℝ := max 2 (M / δ + 1)
  have hS₀_ge2 : 2 ≤ S₀ := le_max_left _ _
  refine ⟨Real.exp (S₀ ^ 2),
    by linarith [Real.add_one_le_exp (S₀ ^ 2), show (4 : ℝ) ≤ S₀ ^ 2 by nlinarith], fun x hx ↦ ?_⟩
  set u : ℝ := Real.log x
  have hu_ge : S₀ ^ 2 ≤ u := (Real.log_exp (S₀ ^ 2)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hx)
  have hu_pos : 0 < u := by nlinarith
  set s : ℝ := Real.sqrt u
  have hs_ge : S₀ ≤ s := (Real.sqrt_sq (by linarith : 0 ≤ S₀)).symm.trans_le
    (Real.sqrt_le_sqrt hu_ge)
  have hs_pos : 0 < s := by linarith
  have hexp_le : Real.exp (-a * s) ≤ M * s ^ (-(k : ℝ)) := by
    have hpow := Real.pow_div_factorial_le_exp (a * s) (by positivity) k
    rw [mul_pow, ← Real.rpow_natCast s,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    rw [show -a * s = -(a * s) by ring, Real.exp_neg, Real.rpow_neg hs_pos.le,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
      one_mul, show M = (k.factorial : ℝ) / a ^ k from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos ha k)]
    linarith
  have hu_eq : u ^ B = s ^ (2 * B) := by
    rw [show u = s ^ (2 : ℝ) by rw [Real.rpow_two]; exact (Real.sq_sqrt hu_pos.le).symm,
      ← Real.rpow_mul hs_pos.le]
  have hs_pow_le : s ^ (2 * B) * s ^ (-(k : ℝ)) ≤ s ^ (-1 : ℝ) :=
    (Real.rpow_add hs_pos _ _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hM_s : M * s ^ (-1 : ℝ) ≤ δ := by
    have h1 : M / δ ≤ s := by linarith [le_max_right 2 (M / δ + 1)]
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hs_pos]
    linarith [(div_le_iff₀ hδ).mp h1]
  calc u ^ B * Real.exp (-a * s)
      ≤ u ^ B * (M * s ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = M * (s ^ (2 * B) * s ^ (-(k : ℝ))) := by rw [hu_eq]; ring
    _ ≤ M * s ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hs_pow_le hM_pos.le
    _ ≤ δ := hM_s

private lemma sum_prime_log_stdExp_eq_coprime_add_dvd {q : ℕ} (hq1 : 1 ≤ q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m a : ℕ) (β : ℝ) :
    (∑ p ∈ P, (Real.log p : ℂ) * stdExp (((a : ℝ) / q + β) * ((m : ℝ) * (p : ℝ)))) =
      (∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        stdExp ((((m * a : ℕ) : ℤ) : ℝ) * r / q) *
          ∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
            (Real.log p : ℂ) * stdExp ((m * β) * (p : ℝ))) +
      ∑ p ∈ P.filter (· ∣ q),
        (Real.log p : ℂ) * stdExp (((a : ℝ) / q + β) * ((m : ℝ) * (p : ℝ))) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : P = P.filter (Nat.Coprime · q) ∪ P.filter (¬ Nat.Coprime · q) :=
    (Finset.filter_union_filter_not_eq (Nat.Coprime · q) P).symm
  have hdisj : Disjoint (P.filter (Nat.Coprime · q)) (P.filter (¬ Nat.Coprime · q)) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hnot_cop_eq : P.filter (¬ Nat.Coprime · q) = P.filter (· ∣ q) := by
    ext p; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, hnc⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hdvd⟩ ↦
      ⟨hp, fun hc ↦ ((hP p hp).coprime_iff_not_dvd.mp hc) hdvd⟩⟩
    by_contra hndvd; exact hnc ((hP p hp).coprime_iff_not_dvd.mpr hndvd)
  set U : Finset ℕ := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hcop_biUnion :
      P.filter (Nat.Coprime · q) =
        U.biUnion (fun r ↦ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q])) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, U, Finset.mem_Icc]
    constructor
    · rintro ⟨hpP, hcop⟩
      rcases eq_or_lt_of_le hq1 with rfl | hq2
      · exact ⟨1, ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_right 1⟩, hpP, Int.modEq_one⟩
      · set r : ℕ := p % q
        have hr_lt : r < q := Nat.mod_lt p (by omega)
        have hr_cop : r.Coprime q := Nat.coprime_iff_gcd_eq_one.mpr
          ((Nat.gcd_rec q p).symm.trans (Nat.gcd_comm p q ▸ hcop.gcd_eq_one))
        have hr_pos : 1 ≤ r := by
          rcases eq_or_ne r 0 with hr0 | hr0
          · rw [hr0, Nat.coprime_zero_left] at hr_cop; omega
          · omega
        exact ⟨r, ⟨⟨hr_pos, by omega⟩, hr_cop⟩, hpP, by exact_mod_cast (Nat.mod_modEq p q).symm⟩
    · rintro ⟨r, ⟨_, hr_cop⟩, hpP, hmod⟩
      obtain ⟨k, hk⟩ := hmod.symm.dvd
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hr_cop
      exact ⟨hpP, Nat.isCoprime_iff_coprime.mp ⟨u, v - u * k, by linear_combination huv + u * hk⟩⟩
  have hbiUnion_disj :
      (U : Set ℕ).PairwiseDisjoint (fun r ↦ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q])) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, U] at hr₁ hr₂ hp₁ hp₂
    have hmodN : r₁ ≡ r₂ [MOD q] := Int.natCast_modEq_iff.mp (hp₁.2.symm.trans hp₂.2)
    rcases eq_or_lt_of_le hq1 with rfl | hq2
    · omega
    · have hr₁_lt : r₁ < q := lt_of_le_of_ne hr₁.1.2 fun h ↦ by
        have := hr₁.2; rw [h, Nat.coprime_self] at this; omega
      have hr₂_lt : r₂ < q := lt_of_le_of_ne hr₂.1.2 fun h ↦ by
        have := hr₂.2; rw [h, Nat.coprime_self] at this; omega
      have heq_mod : r₁ % q = r₂ % q := hmodN
      rw [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at heq_mod
      exact hne heq_mod
  nth_rw 1 [hsplit]; rw [Finset.sum_union hdisj, hnot_cop_eq]
  congr 1; rw [hcop_biUnion, Finset.sum_biUnion hbiUnion_disj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2.symm.dvd
  have hp_eq : (p : ℝ) = (r : ℝ) + (q : ℝ) * (k : ℝ) := by
    exact_mod_cast (by linarith : (p : ℤ) = (r : ℤ) + (q : ℤ) * k)
  have hexp :
      stdExp (((a : ℝ) / q + β) * ((m : ℝ) * (p : ℝ))) =
        stdExp ((((m * a : ℕ) : ℤ) : ℝ) * r / q) * stdExp ((m * β) * (p : ℝ)) := by
    have harg : ((a : ℝ) / q + β) * ((m : ℝ) * (p : ℝ)) =
        ((((m * a : ℕ) : ℤ) : ℝ) * r / q + (m * β) * (p : ℝ)) +
          (((m : ℤ) * (a : ℤ) * k : ℤ) : ℝ) := by
      rw [hp_eq]; push_cast; field_simp [hq_ne]; ring
    rw [harg, stdExp_add_intCast, stdExp_add]
  rw [hexp]; ring

private lemma norm_sum_prime_dvd_le_log {q : ℕ} (hq1 : 1 ≤ q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (ψ : ℕ → ℝ) :
    ‖∑ p ∈ P.filter (· ∣ q), (Real.log p : ℂ) * stdExp (ψ p)‖ ≤ Real.log q := by
  have hsub : P.filter (· ∣ q) ⊆ q.primeFactors := fun p hp ↦ by
    obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hdvd, by omega⟩
  calc ‖∑ p ∈ P.filter (· ∣ q), (Real.log p : ℂ) * stdExp (ψ p)‖
      ≤ ∑ p ∈ P.filter (· ∣ q), ‖(Real.log p : ℂ) * stdExp (ψ p)‖ := norm_sum_le _ _
    _ = ∑ p ∈ P.filter (· ∣ q), Real.log p := Finset.sum_congr rfl fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p (Finset.mem_filter.mp hp).1).one_le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1),
          norm_stdExp, mul_one]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ Real.log q := sum_primeFactors_log_le_log hq1

private lemma norm_prime_modEq_expSum_sub_integral_le {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b)
    (P : Finset ℕ) (hP : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)
    (q r : ℕ) (γ M : ℝ)
    (hE : ∀ t : ℝ, a ≤ t → t ≤ b → |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤ M) :
    ‖(∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
        (Real.log p : ℂ) * stdExp (γ * (p : ℝ))) -
      (1 / (q.totient : ℂ)) * (∫ t in a..b, stdExp (γ * t))‖ ≤
      2 * M + 2 * Real.pi * |γ| * M * (b - a) := by
  let f : ℕ → ℝ := fun n ↦ if n.Prime ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD q] then Real.log n else 0
  have hS_eq : ∀ t : ℝ, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) = progChebyshevTheta t q (r : ℤ) := by
    intro t; rw [progChebyshevTheta_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, hnt⟩, hp, hmod⟩ ↦ ⟨⟨hp.two_le, hnt⟩, hp, hmod⟩,
      fun ⟨⟨_, hnt⟩, hp, hmod⟩ ↦ ⟨⟨hp.one_le, hnt⟩, hp, hmod⟩⟩
  have hsum_eq :
      (∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
        (Real.log p : ℂ) * stdExp (γ * (p : ℝ))) =
      ∑ n ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun n : ℕ ↦ a < (n : ℝ) ∧ (n : ℝ) ≤ b),
        (f n : ℂ) * stdExp (γ * (n : ℝ)) := by
    symm
    have hrew : ∀ n ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun n : ℕ ↦ a < (n : ℝ) ∧ (n : ℝ) ≤ b),
        (f n : ℂ) * stdExp (γ * (n : ℝ)) =
          if n.Prime ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD q] then
            (Real.log n : ℂ) * stdExp (γ * (n : ℝ))
          else 0 := fun n _ ↦ by dsimp only [f]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, hP]
    exact ⟨fun ⟨⟨⟨_, _⟩, hap, hpb⟩, hp, hmod⟩ ↦ ⟨⟨hp, hap, hpb⟩, hmod⟩,
      fun ⟨⟨hp, hap, hpb⟩, hmod⟩ ↦ ⟨⟨⟨hp.one_le, Nat.le_floor hpb⟩, hap, hpb⟩, hp, hmod⟩⟩
  have hmain := norm_sum_mul_stdExp_sub_const_mul_integral_le (by linarith : 0 ≤ a) hab f
    (1 / (q.totient : ℝ)) γ M
    (fun t hta htb ↦ by rw [hS_eq, one_div_mul_eq_div]; exact hE t hta htb)
  have hcast : ((1 / (q.totient : ℝ) : ℝ) : ℂ) = 1 / (q.totient : ℂ) := by push_cast; rfl
  rwa [← hsum_eq, hcast] at hmain

private lemma intRamanujanSum_of_coprime_nat {q a : ℕ} (hq1 : 1 ≤ q) (hcop : a.Coprime q) :
    ZMod.intRamanujanSum q (a : ℤ) = ArithmeticFunction.moebius q := by
  let _ : NeZero q := ⟨by omega⟩
  apply Int.cast_injective (α := ℂ)
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum q (a : ℤ), Int.cast_natCast,
    ZMod.ramanujanSum_of_isUnit ((ZMod.isUnit_iff_coprime a q).mpr hcop)]

private lemma norm_coprimeSum_prime_expSum_sub_integral_le {a_lo b_hi : ℝ}
    (ha2 : 2 ≤ a_lo) (hab : a_lo ≤ b_hi) (P : Finset ℕ)
    (hP : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ a_lo < (p : ℝ) ∧ (p : ℝ) ≤ b_hi)
    {q : ℕ} (hq1 : 1 ≤ q) (m_int : ℤ) (γ M : ℝ)
    (hE : ∀ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ∀ t : ℝ, a_lo ≤ t → t ≤ b_hi →
      |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤ M) :
    ‖(∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        stdExp ((m_int : ℝ) * r / q) *
          ∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
            (Real.log p : ℂ) * stdExp (γ * (p : ℝ))) -
      ((ZMod.intRamanujanSum q m_int : ℂ) / (q.totient : ℂ)) *
        (∫ t in a_lo..b_hi, stdExp (γ * t))‖ ≤
      (q.totient : ℝ) * (2 * M + 2 * Real.pi * |γ| * M * (b_hi - a_lo)) := by
  set U : Finset ℕ := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  set I_int : ℂ := ∫ t in a_lo..b_hi, stdExp (γ * t)
  have hU_card : (U.card : ℝ) = q.totient := by
    have h1 := coprimeStdExpSum_eq_intRamanujanSum hq1 0
    simp only [Int.cast_zero, zero_mul, zero_div, stdExp_zero, Finset.sum_const, nsmul_one] at h1
    have h2 : ZMod.intRamanujanSum q 0 = (q.totient : ℤ) := by
      let _ : NeZero q := ⟨by omega⟩
      apply Int.cast_injective (α := ℂ)
      rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum q 0, Int.cast_zero,
        ZMod.ramanujanSum_zero, Int.cast_natCast]
    rw [h2] at h1; exact_mod_cast h1
  have hmain_sum :
      (∑ r ∈ U, stdExp ((m_int : ℝ) * r / q) * ((1 / (q.totient : ℂ)) * I_int)) =
        ((ZMod.intRamanujanSum q m_int : ℂ) / (q.totient : ℂ)) * I_int := by
    rw [← Finset.sum_mul, coprimeStdExpSum_eq_intRamanujanSum hq1 m_int]; ring
  rw [← hmain_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ r ∈ U, (stdExp ((m_int : ℝ) * r / q) *
          (∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
            (Real.log p : ℂ) * stdExp (γ * (p : ℝ))) -
          stdExp ((m_int : ℝ) * r / q) * ((1 / (q.totient : ℂ)) * I_int))‖
      ≤ ∑ r ∈ U, ‖stdExp ((m_int : ℝ) * r / q) *
          ((∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
              (Real.log p : ℂ) * stdExp (γ * (p : ℝ))) -
            (1 / (q.totient : ℂ)) * I_int)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [mul_sub])
    _ ≤ ∑ _r ∈ U, (2 * M + 2 * Real.pi * |γ| * M * (b_hi - a_lo)) :=
        Finset.sum_le_sum fun r hr ↦ by
          rw [norm_mul, norm_stdExp, one_mul]
          exact norm_prime_modEq_expSum_sub_integral_le ha2 hab P hP q r γ M (hE r hr)
    _ = (q.totient : ℝ) * (2 * M + 2 * Real.pi * |γ| * M * (b_hi - a_lo)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hU_card]

/-! ### 2. Major-arc scale bundling and prime-sum approximation engine -/

private lemma progChebyshevTheta_sw_on_sqrtN {lam c_sw C_sw : ℝ} (hlam : 0 < lam)
    (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ {t : ℝ}, 2 ≤ t → ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ (2 * lam) →
      ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
        |progChebyshevTheta t q r - t / q.totient| ≤
          C_sw * t * Real.exp (-c_sw * Real.sqrt (Real.log t)))
    {N q r : ℕ} (hexp16 : Real.exp 16 < (N : ℝ)) (hq1 : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ majorCutoffQ N lam) (hr_cop : r.Coprime q) {t : ℝ}
    (ht_lo : Real.sqrt N ≤ t) :
    |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤
      C_sw * t * Real.exp (-(c_sw / 2) * Real.sqrt (Real.log N)) := by
  have hNR_pos : (0 : ℝ) < N := (Real.exp_pos 16).trans hexp16
  have h16_lt_N : (16 : ℝ) < N := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hsqrtN_ge4 : 4 ≤ Real.sqrt N := by
    simpa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
      Real.sqrt_le_sqrt h16_lt_N.le
  have ht2 : 2 ≤ t := by linarith
  set u : ℝ := Real.log N
  have hu_gt16 : 16 < u := by simpa [u] using Real.log_lt_log (Real.exp_pos 16) hexp16
  have hu_pos : 0 < u := by linarith
  set s : ℝ := Real.sqrt u
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hlogt_ge : u / 2 ≤ Real.log t :=
    (Real.log_sqrt hNR_pos.le) ▸ Real.log_le_log (by positivity) ht_lo
  have hu_le_sq : u ≤ (Real.log t) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hqt : (q : ℝ) ≤ (Real.log t) ^ (2 * lam) := by
    rw [majorCutoffQ_def] at hqQ
    calc (q : ℝ) ≤ u ^ lam := hqQ
      _ ≤ ((Real.log t) ^ (2 : ℝ)) ^ lam := Real.rpow_le_rpow hu_pos.le hu_le_sq hlam.le
      _ = (Real.log t) ^ (2 * lam) := (Real.rpow_mul (by linarith) 2 lam).symm
  have hsqrt_logt : s / 2 ≤ Real.sqrt (Real.log t) := by
    have hdiv4 : (s / 2) ^ 2 ≤ Real.log t := by nlinarith [hs_sq]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ s / 2)] using Real.sqrt_le_sqrt hdiv4
  have hexp_cmp : Real.exp (-c_sw * Real.sqrt (Real.log t)) ≤ Real.exp (-(c_sw / 2) * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (hsw ht2 hq1 hqt (Nat.isCoprime_iff_coprime.mpr hr_cop)).trans
    (mul_le_mul_of_nonneg_left hexp_cmp (mul_nonneg hC_sw.le (by linarith)))

private lemma scale_hs_gt4 {lam ε c_sw : ℝ} {N : ℕ} (hlam : 0 < lam) (hε0 : 0 < ε)
    (hc_sw : 0 < c_sw) (hS_gt : 8 + 4 * ε + c_sw + 4 * lam + 4 / ε < Real.sqrt (Real.log N)) :
    4 < Real.sqrt (Real.log N) := by
  have : 0 < 4 * ε + c_sw + 4 * lam + 4 / ε := by positivity
  linarith

private lemma scale_log_bounds {N : ℕ} (hs_gt4 : 4 < Real.sqrt (Real.log N)) :
    (0 : ℝ) < N ∧ 3 ≤ N ∧ 0 < Real.log N ∧ (Real.sqrt (Real.log N)) ^ 2 = Real.log N ∧
      (N : ℝ) = Real.exp ((Real.sqrt (Real.log N)) ^ 2) ∧ Real.exp 16 < (N : ℝ) := by
  have hNR_pos : (0 : ℝ) < N := by
    by_contra! hle
    have hN0 : N = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg N)
    rw [hN0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero] at hs_gt4; linarith
  have hu_pos : 0 < Real.log N := by
    by_contra! hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hs_gt4; linarith
  have hs_sq : (Real.sqrt (Real.log N)) ^ 2 = Real.log N := Real.sq_sqrt hu_pos.le
  have hN_exp : (N : ℝ) = Real.exp ((Real.sqrt (Real.log N)) ^ 2) := by
    rw [hs_sq, Real.exp_log hNR_pos]
  have hexp16 : Real.exp 16 < (N : ℝ) := by rw [hN_exp]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have hN3 : 3 ≤ N := by
    have h16 : (16 : ℝ) < N := by linarith [Real.add_one_le_exp (16 : ℝ)]
    by_contra! hlt
    have : (N : ℝ) ≤ 2 := by exact_mod_cast (by omega : N ≤ 2)
    linarith
  exact ⟨hNR_pos, hN3, hu_pos, hs_sq, hN_exp, hexp16⟩

private lemma scale_A_eq {ε : ℝ} {N : ℕ} (hs_gt4 : 4 < Real.sqrt (Real.log N)) :
    0 < windowWidthA N ε ∧
      windowWidthA N ε = Real.exp ((Real.sqrt (Real.log N)) ^ 2 - ε * Real.sqrt (Real.log N)) ∧
      (N : ℝ) = windowWidthA N ε * Real.exp (ε * Real.sqrt (Real.log N)) := by
  obtain ⟨_, hN3, _, _, hN_exp, _⟩ := scale_log_bounds hs_gt4
  have hA_pos : 0 < windowWidthA N ε := windowWidthA_pos (by omega) ε
  have hA_exp :
      windowWidthA N ε = Real.exp ((Real.sqrt (Real.log N)) ^ 2 - ε * Real.sqrt (Real.log N)) := by
    rw [windowWidthA_def]
    nth_rw 1 [hN_exp]
    rw [← Real.exp_add]; congr 1; ring
  have hN_eq_A : (N : ℝ) = windowWidthA N ε * Real.exp (ε * Real.sqrt (Real.log N)) := by
    rw [hA_exp, ← Real.exp_add, show (Real.sqrt (Real.log N)) ^ 2 -
      ε * Real.sqrt (Real.log N) + ε * Real.sqrt (Real.log N) =
      (Real.sqrt (Real.log N)) ^ 2 by ring, ← hN_exp]
  exact ⟨hA_pos, hA_exp, hN_eq_A⟩

private lemma scale_Q_small {lam ε c_sw c₄ : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hε0 : 0 < ε) (hc_sw : 0 < c_sw) (hc4 : c₄ ≤ c_sw)
    (hS_gt : 8 + 4 * ε + c_sw + 4 * lam + 4 / ε < Real.sqrt (Real.log N)) :
    1 < majorCutoffQ N lam ∧ 0 < majorCutoffQ N lam ∧
      majorCutoffQ N lam * Real.exp (ε * Real.sqrt (Real.log N)) ≤
        windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) ∧
      1 ≤ windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  have hs_gt4 := scale_hs_gt4 hlam hε0 hc_sw hS_gt
  obtain ⟨_, hN3, hu_pos, hs_sq, _, _⟩ := scale_log_bounds hs_gt4
  obtain ⟨_, hA_exp, _⟩ := scale_A_eq (ε := ε) hs_gt4
  have hQ_gt1 : 1 < majorCutoffQ N lam := one_lt_majorCutoffQ hN3 hlam
  have hQ_pos : 0 < majorCutoffQ N lam := zero_lt_one.trans hQ_gt1
  have hsmall_lin : majorCutoffQ N lam * Real.exp (ε * Real.sqrt (Real.log N)) ≤
      windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
    have hQ_le_exp : majorCutoffQ N lam ≤ Real.exp (2 * lam * Real.sqrt (Real.log N)) := by
      rw [majorCutoffQ_def, Real.rpow_def_of_pos hu_pos, ← hs_sq, Real.log_pow, Nat.cast_ofNat]
      have hlogs : Real.log (Real.sqrt (Real.log N)) ≤ Real.sqrt (Real.log N) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hsqrt_sq_eq : Real.sqrt (Real.sqrt (Real.log N) ^ 2) = Real.sqrt (Real.log N) :=
        Real.sqrt_sq (by linarith)
      rw [hsqrt_sq_eq]
      have hmul_log : 2 * Real.log (Real.sqrt (Real.log N)) * lam ≤
          2 * lam * Real.sqrt (Real.log N) := by
        have := mul_le_mul_of_nonneg_left hlogs (by positivity : 0 ≤ 2 * lam)
        linarith
      exact Real.exp_le_exp.mpr hmul_log
    calc majorCutoffQ N lam * Real.exp (ε * Real.sqrt (Real.log N))
        ≤ Real.exp (2 * lam * Real.sqrt (Real.log N)) * Real.exp (ε * Real.sqrt (Real.log N)) :=
          mul_le_mul_of_nonneg_right hQ_le_exp (Real.exp_pos _).le
      _ = Real.exp ((2 * lam + ε) * Real.sqrt (Real.log N)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((Real.sqrt (Real.log N)) ^ 2 - (ε + c₄) * Real.sqrt (Real.log N)) := by
          refine Real.exp_le_exp.mpr ?_
          have hpos_div : 0 < 4 / ε := by positivity
          have : 2 * lam + 2 * ε + c₄ < Real.sqrt (Real.log N) := by linarith
          nlinarith
      _ = windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
          rw [hA_exp, ← Real.exp_add]; congr 1; ring
  exact ⟨hQ_gt1, hQ_pos, hsmall_lin, (one_le_mul_of_one_le_of_one_le hQ_gt1.le
    (Real.one_le_exp (mul_nonneg hε0.le (by linarith)))).trans hsmall_lin⟩

private lemma norm_primeFinset_majorArc_sub_le {lam ε c_sw C_sw c₄ : ℝ}
    {N q a m : ℕ} {α a_lo b_hi M : ℝ} {intSum : ℂ} {P : Finset ℕ}
    (hlam : 0 < lam) (hε0 : 0 < ε) (hc_sw : 0 < c_sw) (hc4 : c₄ ≤ c_sw)
    (hS_gt : 8 + 4 * ε + c_sw + 4 * lam + 4 / ε < Real.sqrt (Real.log N))
    (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ majorCutoffQ N lam)
    (hα : α ∈ shiftedMajorArc q a (arcParamTau N ε lam))
    (ha2 : 2 ≤ a_lo) (hab : a_lo ≤ b_hi) (hM0 : 0 ≤ M)
    (hP : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ a_lo < (p : ℝ) ∧ (p : ℝ) ≤ b_hi)
    (hE : ∀ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ∀ t : ℝ, a_lo ≤ t → t ≤ b_hi →
      |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤ M)
    (hEM : ‖(∫ t in a_lo..b_hi, stdExp (((m : ℝ) * (α - (a : ℝ) / q)) * t)) - intSum‖ ≤
      2 + 4 * Real.pi * |α - (a : ℝ) / q| * windowWidthA N ε)
    (hm_ba : (m : ℝ) * (b_hi - a_lo) ≤ 2 * windowWidthA N ε)
    (hM_b1 : majorCutoffQ N lam * (2 * M) ≤
      2 * (C_sw + 2) * windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)))
    (hM_b2 : (majorCutoffQ N lam) ^ 2 * (4 * Real.pi * M * Real.exp (ε * Real.sqrt (Real.log N))) ≤
      4 * Real.pi * (C_sw + 2) * windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N))) :
    ‖(∑ p ∈ P, (Real.log p : ℂ) * stdExp (α * ((m : ℝ) * (p : ℝ)))) -
        ((ZMod.intRamanujanSum q ((m * a : ℕ) : ℤ) : ℂ) / (q.totient : ℂ)) * intSum‖ ≤
      ((2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi) * windowWidthA N ε *
        Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  set s : ℝ := Real.sqrt (Real.log N)
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  set τ : ℝ := arcParamTau N ε lam
  have hs_gt4 := scale_hs_gt4 hlam hε0 hc_sw hS_gt
  obtain ⟨hNR_pos, _, _, _, _, _⟩ := scale_log_bounds hs_gt4
  obtain ⟨hA_pos, _, hN_eq_A⟩ := scale_A_eq (ε := ε) hs_gt4
  obtain ⟨_, hQ_pos, hsmall_lin, h1_le_target⟩ := scale_Q_small hlam hε0 hc_sw hc4 hS_gt
  set β : ℝ := α - (a : ℝ) / q
  have hβ_A_le : |β| * A ≤ Q * Real.exp (ε * s) := by
    have hinv_τ_eq : 1 / τ = (N : ℝ) * Q / A ^ 2 := by
      dsimp only [τ, A, Q]
      rw [arcParamTau_def]
      field_simp [hA_pos.ne', hNR_pos.ne', hQ_pos.ne']
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hmul : |β| * A ≤ (1 / τ) * A :=
      mul_le_mul_of_nonneg_right (mem_shiftedMajorArc_iff.mp hα).2 hA_pos.le
    rw [hinv_τ_eq, hN_eq_A] at hmul
    rwa [show A * Real.exp (ε * s) * Q / A ^ 2 * A =
      Q * Real.exp (ε * s) by field_simp [hA_ne]] at hmul
  have hlogq_le : Real.log q ≤ A * Real.exp (-c₄ * s) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    calc Real.log q ≤ Real.log Q := Real.log_le_log hq_pos hqQ
      _ ≤ Q := by linarith [Real.log_le_sub_one_of_pos hQ_pos]
      _ ≤ Q * Real.exp (ε * s) :=
          le_mul_of_one_le_right hQ_pos.le
            (Real.one_le_exp (mul_nonneg hε0.le (by linarith [hs_gt4])))
      _ ≤ A * Real.exp (-c₄ * s) := hsmall_lin
  have htot_le_Q : (q.totient : ℝ) ≤ Q := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqQ
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  set U : Finset ℕ := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hdecomp := sum_prime_log_stdExp_eq_coprime_add_dvd hq1 P
    (fun p hp ↦ (hP p).mp hp |>.1) m a β
  rw [show (a : ℝ) / q + β = α by dsimp only [β]; ring] at hdecomp
  set I_int : ℂ := ∫ t in a_lo..b_hi, stdExp (((m : ℝ) * β) * t)
  set κ : ℂ := (ZMod.intRamanujanSum q ((m * a : ℕ) : ℤ) : ℂ) / (q.totient : ℂ)
  have hκ_le1 : ‖κ‖ ≤ 1 := by
    dsimp only [κ]
    rw [norm_div, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    exact div_le_one_of_le₀ (abs_intRamanujanSum_le_totient hq1 ((m * a : ℕ) : ℤ)) htot_pos.le
  have herr_cop :
      ‖(∑ r ∈ U, stdExp ((((m * a : ℕ) : ℤ) : ℝ) * r / q) *
          ∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
            (Real.log p : ℂ) * stdExp (((m : ℝ) * β) * (p : ℝ))) - κ * I_int‖ ≤
        (2 + 4 * Real.pi) * (C_sw + 2) * A * Real.exp (-c₄ * s) := by
    have hraw := norm_coprimeSum_prime_expSum_sub_integral_le ha2 hab P hP hq1
      ((m * a : ℕ) : ℤ) ((m : ℝ) * β) M hE
    have hterm1 : (q.totient : ℝ) * (2 * M) ≤ 2 * (C_sw + 2) * A * Real.exp (-c₄ * s) :=
      (mul_le_mul_of_nonneg_right htot_le_Q (by linarith)).trans hM_b1
    have hterm2 : (q.totient : ℝ) * (2 * Real.pi * |(m : ℝ) * β| * M * (b_hi - a_lo)) ≤
        4 * Real.pi * (C_sw + 2) * A * Real.exp (-c₄ * s) := by
      have habs_m : |(m : ℝ) * β| * (b_hi - a_lo) ≤ 2 * A * |β| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        calc (m : ℝ) * |β| * (b_hi - a_lo) = ((m : ℝ) * (b_hi - a_lo)) * |β| := by ring
          _ ≤ (2 * A) * |β| := mul_le_mul_of_nonneg_right hm_ba (abs_nonneg β)
          _ = 2 * A * |β| := by ring
      have hprod : (q.totient : ℝ) * (|β| * A) ≤ Q ^ 2 * Real.exp (ε * s) :=
        (mul_le_mul htot_le_Q hβ_A_le (mul_nonneg (abs_nonneg β) hA_pos.le)
          hQ_pos.le).trans_eq (by ring)
      calc (q.totient : ℝ) * (2 * Real.pi * |(m : ℝ) * β| * M * (b_hi - a_lo))
          = (q.totient : ℝ) * (2 * Real.pi * M * (|(m : ℝ) * β| * (b_hi - a_lo))) := by ring
        _ ≤ (q.totient : ℝ) * (2 * Real.pi * M * (2 * A * |β|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_m
              (mul_nonneg (by positivity) hM0)) (Nat.cast_nonneg _)
        _ = (4 * Real.pi * M) * ((q.totient : ℝ) * (|β| * A)) := by ring
        _ ≤ (4 * Real.pi * M) * (Q ^ 2 * Real.exp (ε * s)) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg (by positivity) hM0)
        _ = Q ^ 2 * (4 * Real.pi * M * Real.exp (ε * s)) := by ring
        _ ≤ 4 * Real.pi * (C_sw + 2) * A * Real.exp (-c₄ * s) := hM_b2
    exact hraw.trans (by linarith [show 2 * (C_sw + 2) * A * Real.exp (-c₄ * s) +
      4 * Real.pi * (C_sw + 2) * A * Real.exp (-c₄ * s) =
      (2 + 4 * Real.pi) * (C_sw + 2) * A * Real.exp (-c₄ * s) by ring])
  have herr_int : ‖κ * I_int - κ * intSum‖ ≤ (2 + 4 * Real.pi) * A * Real.exp (-c₄ * s) := by
    rw [← mul_sub, norm_mul]
    calc ‖κ‖ * ‖I_int - intSum‖
        ≤ 1 * (2 + 4 * Real.pi * |β| * A) := mul_le_mul hκ_le1 hEM (norm_nonneg _) zero_le_one
      _ = 2 * 1 + 4 * Real.pi * (|β| * A) := by ring
      _ ≤ 2 * (A * Real.exp (-c₄ * s)) + 4 * Real.pi * (A * Real.exp (-c₄ * s)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_le_target zero_le_two)
            (mul_le_mul_of_nonneg_left (hβ_A_le.trans hsmall_lin) (by positivity))
      _ = (2 + 4 * Real.pi) * A * Real.exp (-c₄ * s) := by ring
  have herr_dvd :
      ‖∑ p ∈ P.filter (· ∣ q),
          (Real.log p : ℂ) * stdExp (α * ((m : ℝ) * (p : ℝ)))‖ ≤ A * Real.exp (-c₄ * s) :=
    (norm_sum_prime_dvd_le_log hq1 P (fun p hp ↦ (hP p).mp hp |>.1)
      (fun p ↦ α * ((m : ℝ) * (p : ℝ)))).trans hlogq_le
  set S_cop : ℂ := ∑ r ∈ U, stdExp ((((m * a : ℕ) : ℤ) : ℝ) * r / q) *
    ∑ p ∈ P.filter (fun p : ℕ ↦ (p : ℤ) ≡ (r : ℤ) [ZMOD q]),
      (Real.log p : ℂ) * stdExp (((m : ℝ) * β) * (p : ℝ))
  set S_dvd : ℂ := ∑ p ∈ P.filter (· ∣ q),
    (Real.log p : ℂ) * stdExp (α * ((m : ℝ) * (p : ℝ)))
  rw [show (∑ p ∈ P, (Real.log p : ℂ) * stdExp (α * ((m : ℝ) * (p : ℝ)))) - κ * intSum =
    (S_cop - κ * I_int) + (κ * I_int - κ * intSum) + S_dvd by rw [hdecomp]; ring]
  have htri : ‖(S_cop - κ * I_int) + (κ * I_int - κ * intSum) + S_dvd‖ ≤
      ‖S_cop - κ * I_int‖ + ‖κ * I_int - κ * intSum‖ + ‖S_dvd‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [show (2 + 4 * Real.pi) * (C_sw + 2) * A * Real.exp (-c₄ * s) +
    (2 + 4 * Real.pi) * A * Real.exp (-c₄ * s) + A * Real.exp (-c₄ * s) =
    ((2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi) * A * Real.exp (-c₄ * s) by ring]

/-! ### 3. Branch helpers and main major-arc exponential-sum approximation theorems -/

private lemma windowPrimeExpSum_majorArc_aux {lam ε c_sw C_sw c₄ cStar : ℝ}
    {N q a : ℕ} {α : ℝ}
    (hlam : 0 < lam) (hε0 : 0 < ε) (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw) (hc4 : c₄ ≤ c_sw)
    (hsw : ∀ {t : ℝ}, 2 ≤ t → ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ (2 * lam) →
      ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
        |progChebyshevTheta t q r - t / q.totient| ≤
          C_sw * t * Real.exp (-c_sw * Real.sqrt (Real.log t)))
    (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ majorCutoffQ N lam) (hcop : a.Coprime q)
    (hα : α ∈ shiftedMajorArc q a (arcParamTau N ε lam))
    (hcStar : cStar = c_sw / 2)
    (hS_gt' : 8 + 4 * ε + c_sw + 4 * lam + 4 / ε < Real.sqrt (Real.log N))
    (hQ_d1 : majorCutoffQ N lam * Real.exp ((ε - cStar) * Real.sqrt (Real.log N)) ≤
      Real.exp (-c₄ * Real.sqrt (Real.log N)))
    (hQ2_d2 : (majorCutoffQ N lam) ^ 2 * Real.exp ((2 * ε - cStar) * Real.sqrt (Real.log N)) ≤
      Real.exp (-c₄ * Real.sqrt (Real.log N))) :
    ‖windowPrimeExpSum N (windowWidthA N ε) α -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          windowIntExpSum N (windowWidthA N ε) (α - (a : ℝ) / q)‖ ≤
      ((2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi) * windowWidthA N ε *
        Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  set s : ℝ := Real.sqrt (Real.log N)
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  have hs_gt4 := scale_hs_gt4 hlam hε0 hc_sw hS_gt'
  obtain ⟨hNR_pos, _, _, _, _, hexp16⟩ := scale_log_bounds hs_gt4
  obtain ⟨hA_pos, _, hN_eq_A⟩ := scale_A_eq (ε := ε) hs_gt4
  have hA_le_quarter : A ≤ (N : ℝ) / 4 := by
    have hexp_q : Real.exp (-ε * s) ≤ 1 / 4 := by
      have h4_lt : 4 < ε * s := by
        have h1 : 4 / ε < s := by
          have : 0 < 8 + 4 * ε + c_sw + 4 * lam := by positivity
          linarith
        linarith [(div_lt_iff₀ hε0).mp h1]
      rw [show -ε * s = -(ε * s) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (ε * s)])
    rw [show A = windowWidthA N ε from rfl, windowWidthA_def]
    exact (mul_le_mul_of_nonneg_left hexp_q hNR_pos.le).trans_eq (by ring)
  set a₁ : ℝ := (N : ℝ) / 2 - A
  set b₁ : ℝ := (N : ℝ) / 2 + A
  have ha₁_ge_sqrtN : Real.sqrt N ≤ a₁ := by
    have h16 : (16 : ℝ) < N := by linarith [Real.add_one_le_exp (16 : ℝ), hexp16]
    have hsq : (Real.sqrt N) ^ 2 ≤ ((N : ℝ) / 4) ^ 2 := by
      rw [Real.sq_sqrt hNR_pos.le]; nlinarith
    have hsqrt_le : Real.sqrt N ≤ (N : ℝ) / 4 := by nlinarith [Real.sqrt_nonneg N]
    exact hsqrt_le.trans (by dsimp only [a₁]; linarith)
  have ha₁_ge2 : 2 ≤ a₁ := by
    have h16 : (16 : ℝ) < N := by linarith [Real.add_one_le_exp (16 : ℝ), hexp16]
    have h2 : (2 : ℝ) ≤ Real.sqrt N := by
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)] using
        Real.sqrt_le_sqrt (by linarith : (4 : ℝ) ≤ N)
    exact h2.trans ha₁_ge_sqrtN
  have hab₁ : a₁ ≤ b₁ := by dsimp only [a₁, b₁]; linarith [hA_pos]
  set M₁ : ℝ := C_sw * A * Real.exp ((ε - cStar) * s)
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (mul_nonneg hC_sw.le hA_pos.le) (Real.exp_pos _).le
  have hE₁ : ∀ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ∀ t : ℝ, a₁ ≤ t → t ≤ b₁ →
      |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤ M₁ := fun r hr t hta htb ↦ by
    have ht_le_N : t ≤ N := by dsimp only [b₁] at htb; linarith
    calc |progChebyshevTheta t q (r : ℤ) - t / q.totient|
        ≤ C_sw * t * Real.exp (-cStar * s) := by
          rw [hcStar]
          exact progChebyshevTheta_sw_on_sqrtN hlam hc_sw hC_sw hsw hexp16 hq1
            hqQ (Finset.mem_filter.mp hr).2 (ha₁_ge_sqrtN.trans hta)
      _ ≤ C_sw * (N : ℝ) * Real.exp (-cStar * s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_N hC_sw.le)
            (Real.exp_pos _).le
      _ = M₁ := by
          dsimp only [M₁]; rw [hN_eq_A]
          calc C_sw * (A * Real.exp (ε * s)) * Real.exp (-cStar * s)
              = C_sw * A * (Real.exp (ε * s) * Real.exp (-cStar * s)) := by ring
            _ = C_sw * A * Real.exp ((ε - cStar) * s) := by
                rw [← Real.exp_add]; congr 2; ring
  have hM₁_b1 : Q * (2 * M₁) ≤ 2 * (C_sw + 2) * A * Real.exp (-c₄ * s) := by
    dsimp only [M₁]
    calc Q * (2 * (C_sw * A * Real.exp ((ε - cStar) * s)))
        = 2 * C_sw * A * (Q * Real.exp ((ε - cStar) * s)) := by ring
      _ ≤ 2 * C_sw * A * Real.exp (-c₄ * s) :=
          mul_le_mul_of_nonneg_left hQ_d1 (by positivity [hA_pos])
      _ ≤ 2 * (C_sw + 2) * A * Real.exp (-c₄ * s) := by
          nlinarith [hA_pos, Real.exp_pos (-c₄ * s)]
  have hM₁_b2 : Q ^ 2 * (4 * Real.pi * M₁ * Real.exp (ε * s)) ≤
      4 * Real.pi * (C_sw + 2) * A * Real.exp (-c₄ * s) := by
    dsimp only [M₁]
    calc Q ^ 2 * (4 * Real.pi * (C_sw * A * Real.exp ((ε - cStar) * s)) *
            Real.exp (ε * s))
        = 4 * Real.pi * C_sw * A *
            (Q ^ 2 * (Real.exp (ε * s) * Real.exp ((ε - cStar) * s))) := by ring
      _ = 4 * Real.pi * C_sw * A * (Q ^ 2 * Real.exp ((2 * ε - cStar) * s)) := by
          rw [← Real.exp_add]; congr 3; ring
      _ ≤ 4 * Real.pi * C_sw * A * Real.exp (-c₄ * s) :=
          mul_le_mul_of_nonneg_left hQ2_d2 (by positivity [hA_pos])
      _ ≤ 4 * Real.pi * (C_sw + 2) * A * Real.exp (-c₄ * s) := by
          have : 0 ≤ Real.pi * A * Real.exp (-c₄ * s) := by positivity [hA_pos]
          nlinarith
  have hres := norm_primeFinset_majorArc_sub_le (m := 1) hlam hε0 hc_sw hc4 hS_gt' hq1 hqQ hα
    ha₁_ge2 hab₁ hM₁_nn (fun _ ↦ mem_windowPrimeFinset_iff) hE₁
    (by simpa only [Nat.cast_one, one_mul] using
      norm_intervalIntegral_stdExp_sub_windowIntExpSum_le N hA_pos.le (α - (a : ℝ) / q))
    (by dsimp only [a₁, b₁]; rw [Nat.cast_one, one_mul]; linarith) hM₁_b1 hM₁_b2
  rw [Nat.cast_one, one_mul, intRamanujanSum_of_coprime_nat hq1 hcop] at hres
  have hsum1 :
      (∑ p ∈ windowPrimeFinset N A, (Real.log p : ℂ) * stdExp (α * ((1 : ℝ) * (p : ℝ)))) =
        windowPrimeExpSum N A α := by
    rw [windowPrimeExpSum_def]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [one_mul]
  rw [hsum1] at hres
  exact hres

private lemma doubledPrimeExpSum_hE2_aux {lam ε c_sw C_sw cStar : ℝ}
    {N q : ℕ} {A₀ s₀ u₀ : ℝ}
    (hlam : 0 < lam) (hε0 : 0 < ε) (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hsw : ∀ {t : ℝ}, 2 ≤ t → ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ (2 * lam) →
      ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
        |progChebyshevTheta t q r - t / q.totient| ≤
          C_sw * t * Real.exp (-c_sw * Real.sqrt (Real.log t)))
    (hS_gt' : 8 + 4 * ε + c_sw + 4 * lam + 4 / ε < Real.sqrt (Real.log N))
    (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ majorCutoffQ N lam)
    (hcStar : cStar = c_sw / 2)
    (hs₀_eq : s₀ = Real.sqrt (Real.log N)) (hA₀_eq : A₀ = windowWidthA N ε)
    (hu₀_eq : u₀ = Real.log N)
    (hsqrtN_le_N : Real.sqrt N ≤ N)
    (hsqrtN_u_le : Real.sqrt N * u₀ ≤ 2 * A₀ * Real.exp (-cStar * s₀)) :
    ∀ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ∀ t : ℝ, (2 : ℝ) ≤ t → t ≤ A₀ →
      |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤
        (C_sw + 2) * A₀ * Real.exp (-cStar * s₀) := by
  have hs_gt4 := scale_hs_gt4 hlam hε0 hc_sw hS_gt'
  obtain ⟨_, _, _, hs_sq, _, hexp16⟩ := scale_log_bounds hs_gt4
  obtain ⟨hA_pos, _, _⟩ := scale_A_eq (ε := ε) hs_gt4
  have hA₀_pos : 0 < A₀ := hA₀_eq ▸ hA_pos
  have hhu1 : 1 ≤ u₀ := by
    have hs₀_gt4 : 4 < s₀ := hs₀_eq ▸ hs_gt4
    have h1 : (1 : ℝ) ≤ s₀ * s₀ := by nlinarith
    rw [hu₀_eq, ← hs_sq, ← hs₀_eq, sq]; exact h1
  have h_sw_r : ∀ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      ∀ t : ℝ, Real.sqrt N ≤ t →
        |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤ C_sw * t * Real.exp (-cStar * s₀) := by
    intro r hr t ht_hi
    rw [hs₀_eq, hcStar]
    exact progChebyshevTheta_sw_on_sqrtN hlam hc_sw hC_sw hsw hexp16 hq1
      hqQ (Finset.mem_filter.mp hr).2 ht_hi
  have hu_eqN : u₀ = Real.log N := hu₀_eq
  intro r hr t ht2 htA
  have hA_exp_nn : 0 ≤ A₀ * Real.exp (-cStar * s₀) :=
    mul_nonneg hA₀_pos.le (Real.exp_pos _).le
  rcases le_or_gt (Real.sqrt N) t with ht_hi | ht_lo
  · have h1 := h_sw_r r hr t ht_hi
    have h2 : C_sw * t * Real.exp (-cStar * s₀) ≤ C_sw * A₀ * Real.exp (-cStar * s₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htA hC_sw.le) (Real.exp_pos _).le
    have h3 : C_sw * A₀ * Real.exp (-cStar * s₀) ≤ (C_sw + 2) * A₀ * Real.exp (-cStar * s₀) := by
      rw [mul_assoc C_sw A₀ _, mul_assoc (C_sw + 2) A₀ _]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) hA_exp_nn
    exact h1.trans (h2.trans h3)
  · have ht_pos : 0 < t := by linarith
    have hlogt_le_u : Real.log t ≤ u₀ :=
      hu_eqN ▸ Real.log_le_log ht_pos (ht_lo.le.trans hsqrtN_le_N)
    have htheta_le : progChebyshevTheta t q (r : ℤ) ≤ Real.sqrt N * u₀ :=
      (progChebyshevTheta_le_self_mul_log ht2 q (r : ℤ)).trans
        (mul_le_mul ht_lo.le hlogt_le_u (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg N))
    have hdiv_le : t / q.totient ≤ Real.sqrt N * u₀ :=
      (div_le_self ht_pos.le (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1))).trans
        (ht_lo.le.trans (le_mul_of_one_le_right (Real.sqrt_nonneg N) hhu1))
    have habs : |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤ Real.sqrt N * u₀ := by
      rw [abs_le]
      exact ⟨by linarith [progChebyshevTheta_nonneg t q (r : ℤ)],
        by linarith [(by positivity : 0 ≤ t / q.totient)]⟩
    refine (habs.trans hsqrtN_u_le).trans ?_
    rw [mul_assoc 2 A₀ _, mul_assoc (C_sw + 2) A₀ _]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC_sw.le) hA_exp_nn

private lemma doubledPrimeExpSum_majorArc_aux {lam ε c_sw C_sw c₄ cStar : ℝ}
    {N q a : ℕ} {α : ℝ}
    (hlam : 0 < lam) (hε0 : 0 < ε) (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw) (hc4 : c₄ ≤ c_sw)
    (hsw : ∀ {t : ℝ}, 2 ≤ t → ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ (2 * lam) →
      ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
        |progChebyshevTheta t q r - t / q.totient| ≤
          C_sw * t * Real.exp (-c_sw * Real.sqrt (Real.log t)))
    (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ majorCutoffQ N lam)
    (hα : α ∈ shiftedMajorArc q a (arcParamTau N ε lam))
    (hcStar : cStar = c_sw / 2)
    (hS_gt' : 8 + 4 * ε + c_sw + 4 * lam + 4 / ε < Real.sqrt (Real.log N))
    (hsqrtN_le_N : Real.sqrt N ≤ N)
    (hQ_d1 : majorCutoffQ N lam * Real.exp ((ε - cStar) * Real.sqrt (Real.log N)) ≤
      Real.exp (-c₄ * Real.sqrt (Real.log N)))
    (hQ2_d2 : (majorCutoffQ N lam) ^ 2 * Real.exp ((2 * ε - cStar) * Real.sqrt (Real.log N)) ≤
      Real.exp (-c₄ * Real.sqrt (Real.log N))) :
    ‖doubledPrimeExpSum (windowWidthA N ε) α -
        ((ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)) *
          doubledIntExpSum (windowWidthA N ε) (α - (a : ℝ) / q)‖ ≤
      ((2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi) * windowWidthA N ε *
        Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  set s₀ : ℝ := Real.sqrt (Real.log N)
  set A₀ : ℝ := windowWidthA N ε
  set Q₀ : ℝ := majorCutoffQ N lam
  set u₀ : ℝ := Real.log N
  have hs_gt4 := scale_hs_gt4 hlam hε0 hc_sw hS_gt'
  obtain ⟨_, _, _, hs_sq, hN_exp, _⟩ := scale_log_bounds hs_gt4
  obtain ⟨hA₀_pos, hA_exp, _⟩ := scale_A_eq (ε := ε) hs_gt4
  obtain ⟨_, hQ_pos, _, _⟩ := scale_Q_small hlam hε0 hc_sw hc4 hS_gt'
  have hA_ge2 : 2 ≤ A₀ := by
    have hexp_arg : 1 ≤ s₀ ^ 2 - ε * s₀ := by
      have hpos_rest : 0 < c_sw + 4 * lam + 4 / ε := by positivity
      have hs₀_gt4 : 4 < s₀ := hs_gt4
      have h4eps : 4 + ε < s₀ := by linarith
      have hmul : (4 + ε) * s₀ ≤ s₀ * s₀ := mul_le_mul_of_nonneg_right h4eps.le (by linarith)
      have h1_4s : 1 ≤ 4 * s₀ := by linarith
      linarith [show s₀ ^ 2 = s₀ * s₀ by ring, show (4 + ε) * s₀ = 4 * s₀ + ε * s₀ by ring]
    rw [show A₀ = Real.exp (s₀ ^ 2 - ε * s₀) from hA_exp]
    linarith [Real.add_one_le_exp (s₀ ^ 2 - ε * s₀)]
  set M₂ : ℝ := (C_sw + 2) * A₀ * Real.exp (-cStar * s₀)
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (mul_nonneg (by linarith) hA₀_pos.le) (Real.exp_pos _).le
  have hsqrtN_u_le : Real.sqrt N * u₀ ≤ 2 * A₀ * Real.exp (-cStar * s₀) := by
    have hsqrtN_exp : Real.sqrt N = Real.exp (s₀ ^ 2 / 2) := by
      have harg : Real.exp (s₀ ^ 2) = (Real.exp (s₀ ^ 2 / 2)) ^ 2 := by
        rw [sq (Real.exp (s₀ ^ 2 / 2)), ← Real.exp_add]; congr 1; ring
      rw [show (N : ℝ) = Real.exp (s₀ ^ 2) from hN_exp, harg,
        Real.sqrt_sq (Real.exp_pos _).le]
    have hu_le_2exp : u₀ ≤ 2 * Real.exp s₀ := by
      have hpow := Real.pow_div_factorial_le_exp s₀ (by linarith [hs_gt4]) 2
      rw [Nat.factorial_two, Nat.cast_ofNat, show s₀ ^ 2 = u₀ from hs_sq] at hpow; linarith
    have harg_le : s₀ ^ 2 / 2 + s₀ ≤ s₀ ^ 2 - (ε + cStar) * s₀ := by
      have hpos_rest : 0 < 4 * lam + 4 / ε := by positivity
      have hs₀_gt4 : 4 < s₀ := hs_gt4
      have h2ec : 2 + 2 * ε + 2 * cStar < s₀ := by rw [hcStar]; linarith
      have hmul : (2 + 2 * ε + 2 * cStar) * s₀ ≤ s₀ * s₀ :=
        mul_le_mul_of_nonneg_right h2ec.le (by linarith)
      have hsq : s₀ ^ 2 = s₀ * s₀ := by ring
      linarith [show (2 + 2 * ε + 2 * cStar) * s₀ = 2 * s₀ + 2 * (ε + cStar) * s₀ by ring]
    calc Real.sqrt N * u₀
        ≤ Real.sqrt N * (2 * Real.exp s₀) :=
          mul_le_mul_of_nonneg_left hu_le_2exp (Real.sqrt_nonneg N)
      _ = 2 * (Real.exp (s₀ ^ 2 / 2) * Real.exp s₀) := by rw [hsqrtN_exp]; ring
      _ = 2 * Real.exp (s₀ ^ 2 / 2 + s₀) := by rw [← Real.exp_add]
      _ ≤ 2 * Real.exp (s₀ ^ 2 - (ε + cStar) * s₀) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) zero_le_two
      _ = 2 * A₀ * Real.exp (-cStar * s₀) := by
          rw [show A₀ = Real.exp (s₀ ^ 2 - ε * s₀) from hA_exp, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hE₂ := doubledPrimeExpSum_hE2_aux hlam hε0 hc_sw hC_sw hsw hS_gt' hq1 hqQ hcStar
    rfl rfl rfl hsqrtN_le_N hsqrtN_u_le
  have hM₂_b1 : Q₀ * (2 * M₂) ≤ 2 * (C_sw + 2) * A₀ * Real.exp (-c₄ * s₀) := by
    have hQd1' : Q₀ * Real.exp (-cStar * s₀) ≤ Real.exp (-c₄ * s₀) := by
      have hcmp : -cStar * s₀ ≤ (ε - cStar) * s₀ :=
        mul_le_mul_of_nonneg_right (by linarith [hε0]) (by linarith [hs_gt4])
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp) hQ_pos.le).trans hQ_d1
    dsimp only [M₂]
    calc Q₀ * (2 * ((C_sw + 2) * A₀ * Real.exp (-cStar * s₀)))
        = 2 * (C_sw + 2) * A₀ * (Q₀ * Real.exp (-cStar * s₀)) := by ring
      _ ≤ 2 * (C_sw + 2) * A₀ * Real.exp (-c₄ * s₀) :=
          mul_le_mul_of_nonneg_left hQd1' (by positivity)
  have hM₂_b2 : Q₀ ^ 2 * (4 * Real.pi * M₂ * Real.exp (ε * s₀)) ≤
      4 * Real.pi * (C_sw + 2) * A₀ * Real.exp (-c₄ * s₀) := by
    have hQ2d2' : Q₀ ^ 2 * Real.exp ((ε - cStar) * s₀) ≤ Real.exp (-c₄ * s₀) := by
      have hcmp : (ε - cStar) * s₀ ≤ (2 * ε - cStar) * s₀ :=
        mul_le_mul_of_nonneg_right (by linarith [hε0]) (by linarith [hs_gt4])
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp) (by positivity)).trans hQ2_d2
    dsimp only [M₂]
    calc Q₀ ^ 2 * (4 * Real.pi * ((C_sw + 2) * A₀ * Real.exp (-cStar * s₀)) *
            Real.exp (ε * s₀))
        = 4 * Real.pi * (C_sw + 2) * A₀ *
            (Q₀ ^ 2 * (Real.exp (ε * s₀) * Real.exp (-cStar * s₀))) := by ring
      _ = 4 * Real.pi * (C_sw + 2) * A₀ * (Q₀ ^ 2 * Real.exp ((ε - cStar) * s₀)) := by
          rw [← Real.exp_add]; congr 3; ring
      _ ≤ 4 * Real.pi * (C_sw + 2) * A₀ * Real.exp (-c₄ * s₀) :=
          mul_le_mul_of_nonneg_left hQ2d2' (by positivity)
  have hEM₂ : ‖(∫ t in (2 : ℝ)..A₀, stdExp (((2 : ℝ) * (α - (a : ℝ) / q)) * t)) -
        doubledIntExpSum A₀ (α - (a : ℝ) / q)‖ ≤
      2 + 4 * Real.pi * |α - (a : ℝ) / q| * A₀ := by
    have hint_eq : (∫ t in (2 : ℝ)..A₀, stdExp (((2 : ℝ) * (α - (a : ℝ) / q)) * t)) =
        ∫ t in (2 : ℝ)..A₀, stdExp ((α - (a : ℝ) / q) * (2 * t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show ((2 : ℝ) * (α - (a : ℝ) / q)) * t = (α - (a : ℝ) / q) * (2 * t) by ring]
    rw [hint_eq]
    exact (norm_intervalIntegral_stdExp_sub_doubledIntExpSum_le hA_ge2 (α - (a : ℝ) / q)).trans
      (by nlinarith [Real.pi_pos, abs_nonneg (α - (a : ℝ) / q)])
  have hres := norm_primeFinset_majorArc_sub_le (m := 2) hlam hε0 hc_sw hc4 hS_gt' hq1 hqQ hα
    le_rfl hA_ge2 hM₂_nn (fun _ ↦ mem_doubledPrimeFinset_iff) hE₂ (by simpa using hEM₂)
    (by norm_num; linarith) hM₂_b1 hM₂_b2
  simpa only [Nat.cast_ofNat, show (((2 * a : ℕ) : ℤ) : ℝ) = ((2 * (a : ℤ) : ℤ) : ℝ) by
    push_cast; rfl, show ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) by push_cast; rfl,
    ← doubledPrimeExpSum_def] using hres

/-- Simultaneous major-arc asymptotic approximations for `windowPrimeExpSum` and
`doubledPrimeExpSum` on shifted Farey arcs: for every $\lambda > 0$, there exists
$\varepsilon_0 \in (0, 1)$ such that for every $0 < \varepsilon < \varepsilon_0$, there exist
$c_4 > \varepsilon$, $C > 0$, and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$, all reduced
fractions $a/q$ with $1 \le q \le (\log N)^\lambda$ and $\gcd(a, q) = 1$, and all
$\alpha \in \mathcal{M}(q, a)$, both $F(\alpha, A)$ and $\tilde{F}(\alpha, A)$ agree with their
singular-series/integer-sum models up to $C\,A\,\exp(-c_4\sqrt{\log N})$. -/
theorem exists_majorArc_expSum_approx {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ c₄ C : ℝ, ε < c₄ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ {q a : ℕ}, 1 ≤ q → (q : ℝ) ≤ majorCutoffQ N lam → a.Coprime q →
            ∀ {α : ℝ}, α ∈ shiftedMajorArc q a (arcParamTau N ε lam) →
              ‖windowPrimeExpSum N (windowWidthA N ε) α -
                  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                    windowIntExpSum N (windowWidthA N ε) (α - (a : ℝ) / q)‖ ≤
                C * windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) ∧
              ‖doubledPrimeExpSum (windowWidthA N ε) α -
                  ((ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)) *
                    doubledIntExpSum (windowWidthA N ε) (α - (a : ℝ) / q)‖ ≤
                C * windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  obtain ⟨c_sw, C_sw, hc_sw, hC_sw, hsw⟩ :=
    exists_progChebyshevTheta_siegelWalfisz (lam := 2 * lam) (by positivity)
  set ε₀ : ℝ := min (1 / 4 : ℝ) (c_sw / 12)
  refine ⟨ε₀, lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num),
    fun {ε} hε0 hε_lt ↦ ?_⟩
  set c₄ : ℝ := c_sw / 6
  have hε_lt_c12 : ε < c_sw / 12 := hε_lt.trans_le (min_le_right _ _)
  have hε_lt_c4 : ε < c₄ := by dsimp only [c₄]; linarith
  have hc4_le : c₄ ≤ c_sw := by dsimp only [c₄]; linarith
  obtain ⟨X₁, _, hX₁⟩ := exists_rpow_log_mul_exp_neg_sqrt_log_le
    (a := c_sw / 2 - ε - c₄) (B := lam) (δ := 1) (by dsimp only [c₄]; linarith) zero_lt_one
  obtain ⟨X₂, _, hX₂⟩ := exists_rpow_log_mul_exp_neg_sqrt_log_le
    (a := c_sw / 2 - 2 * ε - c₄) (B := 2 * lam) (δ := 1) (by dsimp only [c₄]; linarith) zero_lt_one
  set S_min : ℝ := 8 + 4 * ε + c_sw + 4 * lam + 4 / ε
  have hS_pos : 0 < S_min := by dsimp only [S_min]; positivity
  set X₀ : ℝ := max (max X₁ X₂) (Real.exp (S_min ^ 2))
  set C_out : ℝ := (2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi
  refine ⟨c₄, C_out, hε_lt_c4, by dsimp only [C_out]; positivity, ⌊X₀⌋₊ + 1,
    fun N hN₀ {q a} hq1 hqQ hcop {α} hα ↦ ?_⟩
  have hX₀_lt_N : X₀ < (N : ℝ) :=
    (by simpa using Nat.lt_floor_add_one X₀ : X₀ < (⌊X₀⌋₊ + 1 : ℕ)).trans_le
      (by exact_mod_cast hN₀)
  have hX₁_le_N : X₁ ≤ (N : ℝ) :=
    ((le_max_left X₁ X₂).trans (le_max_left _ _)).trans hX₀_lt_N.le
  have hX₂_le_N : X₂ ≤ (N : ℝ) :=
    ((le_max_right X₁ X₂).trans (le_max_left _ _)).trans hX₀_lt_N.le
  have hexp_lt_N : Real.exp (S_min ^ 2) < (N : ℝ) := (le_max_right _ _).trans_lt hX₀_lt_N
  have hu_gt : S_min ^ 2 < Real.log N := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  have hu_pos : 0 < Real.log N := (sq_pos_of_pos hS_pos).trans hu_gt
  have hs_gt : S_min < Real.sqrt (Real.log N) := by
    simpa [Real.sqrt_sq hS_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg S_min) hu_gt
  have hs_gt4 := scale_hs_gt4 hlam hε0 hc_sw hs_gt
  obtain ⟨hNR_pos, _, _, _, _, hexp16⟩ := scale_log_bounds hs_gt4
  have hQ_d1 : majorCutoffQ N lam * Real.exp ((ε - c_sw / 2) * Real.sqrt (Real.log N)) ≤
      Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
    have hd := hX₁ N hX₁_le_N
    rw [majorCutoffQ_def,
      show Real.exp ((ε - c_sw / 2) * Real.sqrt (Real.log N)) =
        Real.exp (-(c_sw / 2 - ε - c₄) * Real.sqrt (Real.log N)) *
          Real.exp (-c₄ * Real.sqrt (Real.log N)) by rw [← Real.exp_add]; congr 1; ring,
      ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hd
  have hQ2_d2 : (majorCutoffQ N lam) ^ 2 * Real.exp ((2 * ε - c_sw / 2) * Real.sqrt (Real.log N)) ≤
      Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
    have hd := hX₂ N hX₂_le_N
    have hQ2_eq : (majorCutoffQ N lam) ^ 2 = (Real.log N) ^ (2 * lam) := by
      rw [majorCutoffQ_def, ← Real.rpow_natCast (_ ^ lam) 2, ← Real.rpow_mul hu_pos.le]
      congr 1; push_cast; ring
    rw [hQ2_eq,
      show Real.exp ((2 * ε - c_sw / 2) * Real.sqrt (Real.log N)) =
        Real.exp (-(c_sw / 2 - 2 * ε - c₄) * Real.sqrt (Real.log N)) *
          Real.exp (-c₄ * Real.sqrt (Real.log N)) by rw [← Real.exp_add]; congr 1; ring,
      ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hd
  have hsqrtN_le_N : Real.sqrt N ≤ N := by
    have h16 : (16 : ℝ) < N := by linarith [Real.add_one_le_exp (16 : ℝ), hexp16]
    have hsq : (Real.sqrt N) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [Real.sq_sqrt hNR_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg N]
  refine ⟨?_, ?_⟩
  · simpa only [show C_out = (2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi from rfl] using
      windowPrimeExpSum_majorArc_aux hlam hε0 hc_sw hC_sw hc4_le hsw hq1 hqQ hcop hα rfl
        hs_gt hQ_d1 hQ2_d2
  · simpa only [show C_out = (2 + 4 * Real.pi) * (C_sw + 2) + 3 + 4 * Real.pi from rfl] using
      doubledPrimeExpSum_majorArc_aux hlam hε0 hc_sw hC_sw hc4_le hsw hq1 hqQ hα rfl
        hs_gt hsqrtN_le_N hQ_d1 hQ2_d2

/-- Major-arc asymptotic approximation for `windowPrimeExpSum`: for every
$\lambda > 0$, there exists $\varepsilon_0 \in (0, 1)$ such that for every
$0 < \varepsilon < \varepsilon_0$, some $c_4 > 0$, $C > 0$, and $N_0 \in \mathbb{N}$ bound
$\|F(\alpha, A) - \frac{\mu(q)}{\varphi(q)} u(\alpha - a/q, A)\| \le
C\,A\,\exp(-c_4\sqrt{\log N})$ across all reduced shifted major arcs up to $(\log N)^\lambda$. -/
theorem exists_windowPrimeExpSum_majorArc_approx {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ {q a : ℕ}, 1 ≤ q → (q : ℝ) ≤ majorCutoffQ N lam → a.Coprime q →
            ∀ {α : ℝ}, α ∈ shiftedMajorArc q a (arcParamTau N ε lam) →
              ‖windowPrimeExpSum N (windowWidthA N ε) α -
                  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                    windowIntExpSum N (windowWidthA N ε) (α - (a : ℝ) / q)‖ ≤
                C * windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, happrox⟩ := exists_majorArc_expSum_approx hlam
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨c₄, C, hc₄, hC, N₀, hbd⟩ := happrox hε0 hε_lt
  exact ⟨c₄, C, hε0.trans hc₄, hC, N₀, fun N hN {_ _} hq1 hqQ hcop {_} hα ↦
    (hbd N hN hq1 hqQ hcop hα).1⟩

/-- Major-arc asymptotic approximation for `doubledPrimeExpSum`: for every
$\lambda > 0$, there exists $\varepsilon_0 \in (0, 1)$ such that for every
$0 < \varepsilon < \varepsilon_0$, some $c_4 > 0$, $C > 0$, and $N_0 \in \mathbb{N}$ bound
$\|\tilde{F}(\alpha, A) - \frac{C_q(2a)}{\varphi(q)} \tilde{u}(\alpha - a/q, A)\| \le
C\,A\,\exp(-c_4\sqrt{\log N})$ across all reduced shifted major arcs up to $(\log N)^\lambda$. -/
theorem exists_doubledPrimeExpSum_majorArc_approx {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ {q a : ℕ}, 1 ≤ q → (q : ℝ) ≤ majorCutoffQ N lam → a.Coprime q →
            ∀ {α : ℝ}, α ∈ shiftedMajorArc q a (arcParamTau N ε lam) →
              ‖doubledPrimeExpSum (windowWidthA N ε) α -
                  ((ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)) *
                    doubledIntExpSum (windowWidthA N ε) (α - (a : ℝ) / q)‖ ≤
                C * windowWidthA N ε * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, happrox⟩ := exists_majorArc_expSum_approx hlam
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨c₄, C, hc₄, hC, N₀, hbd⟩ := happrox hε0 hε_lt
  exact ⟨c₄, C, hε0.trans hc₄, hC, N₀, fun N hN {_ _} hq1 hqQ hcop {_} hα ↦
    (hbd N hN hq1 hqQ hcop hα).2⟩

end Papers.arxiv_1404_3296
