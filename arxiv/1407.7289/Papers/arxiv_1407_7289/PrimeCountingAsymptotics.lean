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

public import PaperLib.NumberTheory.Sieve.LandauPageZeros
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_1407_7289.GoldbachAdditive
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.Sieve.LandauPageProgression

/-!
# Landau–Page Prime Counting in Arithmetic Progressions and Logarithmic Integrals

Formalizes Lemma 3 of `arXiv:1407.7289v2` (`main.tex`), comprising:
1. the Landau–Page asymptotic for `Nat.primeCountingMod x q a` in arithmetic progressions
   `(a, q) = 1` up to `q ≤ exp(c₁ √(log x))`, isolating the secondary term
   `-χ(a) / φ(q) * ∫_2^x u^{β - 1} / log u du` from a possible exceptional real zero `β`;
2. the integration-by-parts asymptotic expansions `Li x = x / log x + O(x / log² x)` and
   `∫_2^x u^{β - 1} / log u du = x^β / (β log x) + O(x^β / log² x)`, together with uniform
   explicit bounds on `β ∈ [3 / 4, 1]` and `x ≥ 4`;
3. the residue-class decomposition of the odd-prime exponential sum `∑_{3 ≤ p ≤ x} e(pk / m)`.

## Main declarations

- `Papers.«arxiv-1407.7289».lemma3_landauPage_primeCountingMod`: Landau–Page asymptotic for
  `Nat.primeCountingMod x q a` in both real and complex forms.
- `Papers.«arxiv-1407.7289».lemma3_logIntegral_asymp`: `Li x - x / log x = O(x / log² x)` and
  uniform bound `|Li x - x / log x| ≤ 100 * (x / log² x)` for `x ≥ 4`.
- `Papers.«arxiv-1407.7289».lemma3_logIntegralPow_asymp`:
  `logIntegralPow β x - x^β / (β log x) = O(x^β / log² x)` and uniform bound for `β ∈ [3/4, 1]`
  and `x ≥ 4`.
- `Papers.«arxiv-1407.7289».primeExpSum` and
  `Papers.«arxiv-1407.7289».primeExpSum_eq_coprime_residue_sum_add`: residue-class decomposition of
  `∑_{3 ≤ p ≤ x} e(pk / m)`.

## Source correspondence

- `main.tex` (`arXiv:1407.7289v2`):
  - Lines 118–134 (`Lemma 3`): `Papers.«arxiv-1407.7289».lemma3_landauPage_primeCountingMod`,
    `Papers.«arxiv-1407.7289».lemma3_logIntegral_asymp`,
    `Papers.«arxiv-1407.7289».lemma3_logIntegralPow_asymp`.
  - Line 205 (`Proof of Theorem`, Second Part, residue-class split of prime exponential sum):
    `Papers.«arxiv-1407.7289».primeExpSum`,
    `Papers.«arxiv-1407.7289».primeExpSum_eq_coprime_residue_sum_add`.
-/

public section

namespace Papers.arxiv_1407_7289

open Asymptotics Complex Filter Finset Real

/-! ### Landau–Page prime counting in APs and logarithmic-integral asymptotics -/

/-- Landau–Page asymptotic for `Nat.primeCountingMod`: there exist absolute constants
`c₀, c₁, C > 0` (`c₀ ≤ 1 / 40`) such that:
1. at most one nonprincipal character `χ` modulo `q` has a real zero
   `β ∈ [1 - c₀ / (log q + 2), 1)`, and any such `χ` is quadratic and `β` is simple and unique;
2. for `(a, q) = 1` and `x ≥ 2` with `q ≤ exp(c₁ √(log x))`, if no nonprincipal character
   modulo `q` has a real zero in `[1 - c₀ / (log q + 2), 1)`, then
   `|π(x; q, a) - Li x / φ(q)| ≤ C x exp(-c₁ √(log x))`;
3. if a nonprincipal character `χ` modulo `q` has a real zero `β ∈ [1 - c₀ / (log q + 2), 1)`,
   then `‖π(x; q, a) - (Li x - χ(a) Li_β(x)) / φ(q)‖ ≤ C x exp(-c₁ √(log x))`. -/
theorem lemma3_landauPage_primeCountingMod :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (a : ℤ), IsCoprime a (q : ℤ) →
        ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          (∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) →
          |(Nat.primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
            C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
      (∀ (q : ℕ) [NeZero q] (a : ℤ), IsCoprime a (q : ℤ) →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              ‖(Nat.primeCountingMod x q a : ℂ) - ((TauCeti.Real.logIntegral x : ℂ) -
                  χ (a : ZMod q) * (Real.logIntegralPow β x : ℂ)) / (q.totient : ℂ)‖ ≤
                C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
  Nat.exists_primeCountingMod_landauPage_complex

/-- Asymptotic expansion `Li x = x / log x + O(x / log² x)` as `x → ∞`, together with the explicit
uniform bound `|Li x - x / log x| ≤ 100 * (x / log² x)` for all `x ≥ 4`. -/
theorem lemma3_logIntegral_asymp :
    ((fun x : ℝ ↦ TauCeti.Real.logIntegral x - x / Real.log x) =O[atTop]
        fun x : ℝ ↦ x / Real.log x ^ 2) ∧
      (∀ {x : ℝ}, 4 ≤ x →
        |TauCeti.Real.logIntegral x - x / Real.log x| ≤ 100 * (x / Real.log x ^ 2)) := by
  refine ⟨Real.logIntegral_sub_div_log_isBigO, fun {x} hx ↦ ?_⟩
  have h := Real.abs_logIntegralPow_sub_div_le_of_mem_Icc (β := 1) (by norm_num) le_rfl hx
  simpa [Real.logIntegralPow_one_eq_logIntegral] using h

/-- For every `β > 0`, `∫_2^x u^{β - 1} / log u du = x^β / (β log x) + O(x^β / log² x)` as
`x → ∞`, and uniformly for `β ∈ [3 / 4, 1]` and `x ≥ 4`,
`|∫_2^x u^{β - 1} / log u du - x^β / (β log x)| ≤ 100 * (x^β / log² x)`. -/
theorem lemma3_logIntegralPow_asymp :
    (∀ {β : ℝ}, 0 < β →
        (fun x : ℝ ↦ Real.logIntegralPow β x - x ^ β / (β * Real.log x)) =O[atTop]
          fun x : ℝ ↦ x ^ β / Real.log x ^ 2) ∧
      (∀ {β x : ℝ}, 3 / 4 ≤ β → β ≤ 1 → 4 ≤ x →
        |Real.logIntegralPow β x - x ^ β / (β * Real.log x)| ≤
          100 * (x ^ β / Real.log x ^ 2)) :=
  ⟨fun hβ ↦ Real.logIntegralPow_sub_div_log_isBigO hβ,
    fun hβ0 hβ1 hx ↦ Real.abs_logIntegralPow_sub_div_le_of_mem_Icc hβ0 hβ1 hx⟩

/-! ### Odd-prime exponential sum and residue-class decomposition -/

/-- The odd-prime exponential sum `E(x, m, k) = ∑_{3 ≤ p ≤ x, p prime} e(pk / m)`. -/
noncomputable def primeExpSum (x : ℝ) (m k : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime, eAdd (((p * k : ℕ) : ℝ) / m)

/-- Definitional unfolding of `primeExpSum`. -/
theorem primeExpSum_def (x : ℝ) (m k : ℕ) :
    primeExpSum x m k =
      ∑ p ∈ (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime, eAdd (((p * k : ℕ) : ℝ) / m) := by
  rfl

/-- Number of odd primes `3 ≤ p ≤ x` congruent to `a (mod m)`. -/
noncomputable def oddPrimeCountingMod (x : ℝ) (m : ℕ) (a : ℤ) : ℕ :=
  ((Finset.Icc 3 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD m])).card

/-- Definitional unfolding of `oddPrimeCountingMod`. -/
theorem oddPrimeCountingMod_def (x : ℝ) (m : ℕ) (a : ℤ) :
    oddPrimeCountingMod x m a =
      ((Finset.Icc 3 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD m])).card := by
  rfl

/-- Comparison between `oddPrimeCountingMod x m a` (primes `3 ≤ p ≤ x`) and
`Nat.primeCountingMod x m a` (primes `2 ≤ p ≤ x`): they differ by at most `1` (from `p = 2`). -/
theorem abs_oddPrimeCountingMod_sub_primeCountingMod_le (x : ℝ) (m : ℕ) (a : ℤ) :
    |(oddPrimeCountingMod x m a : ℝ) - (Nat.primeCountingMod x m a : ℝ)| ≤ 1 := by
  classical
  let P : ℕ → Prop := fun p ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD m]
  have hsub : (Finset.Icc 3 ⌊x⌋₊).filter P ⊆ (Finset.Icc 1 ⌊x⌋₊).filter P := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hP⟩
    rw [Finset.mem_Icc] at hpI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpI.2⟩, hP⟩
  have hsdiff : ((Finset.Icc 1 ⌊x⌋₊).filter P \ (Finset.Icc 3 ⌊x⌋₊).filter P).card ≤ 1 := by
    refine (Finset.card_le_card (t := ({2} : Finset ℕ)) fun p hp ↦ ?_).trans_eq
      (Finset.card_singleton 2)
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Icc] at hp
    rw [Finset.mem_singleton]
    rcases hp with ⟨⟨⟨hp1, hpx⟩, hp_pr, hmod⟩, hnot⟩
    have hp2 : p ≤ 2 := by
      by_contra hgt
      exact hnot ⟨⟨by omega, hpx⟩, hp_pr, hmod⟩
    have hp_ge2 : 2 ≤ p := hp_pr.two_le
    omega
  have hcard_eq : ((Finset.Icc 1 ⌊x⌋₊).filter P).card =
      ((Finset.Icc 3 ⌊x⌋₊).filter P).card +
        ((Finset.Icc 1 ⌊x⌋₊).filter P \ (Finset.Icc 3 ⌊x⌋₊).filter P).card :=
    (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
  have hle1 : (oddPrimeCountingMod x m a : ℝ) ≤ (Nat.primeCountingMod x m a : ℝ) := by
    rw [oddPrimeCountingMod_def, Nat.primeCountingMod_def]
    exact_mod_cast Finset.card_le_card hsub
  have hle2 : (Nat.primeCountingMod x m a : ℝ) ≤ (oddPrimeCountingMod x m a : ℝ) + 1 := by
    rw [oddPrimeCountingMod_def, Nat.primeCountingMod_def]
    have hcard_r : (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) =
        (((Finset.Icc 3 ⌊x⌋₊).filter P).card : ℝ) +
          (((Finset.Icc 1 ⌊x⌋₊).filter P \ (Finset.Icc 3 ⌊x⌋₊).filter P).card : ℝ) := by
      exact_mod_cast hcard_eq
    have hsdiff_real : (((Finset.Icc 1 ⌊x⌋₊).filter P \
        (Finset.Icc 3 ⌊x⌋₊).filter P).card : ℝ) ≤ 1 := by exact_mod_cast hsdiff
    convert (by linarith : (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) ≤
      (((Finset.Icc 3 ⌊x⌋₊).filter P).card : ℝ) + 1)
  rw [abs_le]
  constructor <;> linarith

/-- Residue-class decomposition of `primeExpSum x m k`: for `m ≥ 1`, `primeExpSum x m k` splits
into the coprime residue-class sum `∑_{a=1, (a,m)=1}^m e(ak/m) * oddPrimeCountingMod x m a` plus
the sum over primes `3 ≤ p ≤ x` not coprime to `m`, whose norm is at most `m`. -/
theorem primeExpSum_eq_coprime_residue_sum_add (x : ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∃ err : ℂ,
      primeExpSum x m k =
        (∑ a ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m),
          eAdd (((a * k : ℕ) : ℝ) / m) * (oddPrimeCountingMod x m a : ℂ)) + err ∧
      ‖err‖ ≤ (m : ℝ) := by
  have : NeZero m := ⟨hm.ne'⟩
  let S := (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime
  let Scop := S.filter (fun p ↦ Nat.Coprime p m)
  let Sncop := S.filter (fun p ↦ ¬ Nat.Coprime p m)
  have hsplit : primeExpSum x m k =
      (∑ p ∈ Scop, eAdd (((p * k : ℕ) : ℝ) / m)) +
        ∑ p ∈ Sncop, eAdd (((p * k : ℕ) : ℝ) / m) := by
    rw [primeExpSum_def]
    exact (Finset.sum_filter_add_sum_filter_not S (fun p ↦ Nat.Coprime p m) _).symm
  refine ⟨∑ p ∈ Sncop, eAdd (((p * k : ℕ) : ℝ) / m), ?_, ?_⟩
  · rw [hsplit]
    congr 1
    have hfiber : ∀ a ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m),
        eAdd (((a * k : ℕ) : ℝ) / m) * (oddPrimeCountingMod x m a : ℂ) =
          ∑ p ∈ Scop.filter (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m)),
            eAdd (((p * k : ℕ) : ℝ) / m) := by
      intro a ha
      have ha_cop : Nat.Coprime a m := (Finset.mem_filter.mp ha).2
      have hset : Scop.filter (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m)) =
          (Finset.Icc 3 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD m]) := by
        ext p
        simp only [Scop, S, Finset.mem_filter, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
          and_assoc]
        refine ⟨fun ⟨h1, hp_pr, _, h2⟩ ↦ ⟨h1, hp_pr, h2⟩, fun ⟨h1, hp_pr, hmod⟩ ↦ ?_⟩
        have hu : IsUnit (p : ZMod m) := by
          rw [hmod]
          exact (ZMod.isUnit_iff_coprime a m).mpr ha_cop
        exact ⟨h1, hp_pr, (ZMod.isUnit_iff_coprime p m).mp hu, hmod⟩
      have hconst : ∀ p ∈ Scop.filter (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m)),
          eAdd (((p * k : ℕ) : ℝ) / m) = eAdd (((a * k : ℕ) : ℝ) / m) := by
        intro p hp
        have hpa : (p : ZMod m) = (a : ZMod m) := (Finset.mem_filter.mp hp).2
        rw [eAdd_natCast_div_eq_stdAddChar, eAdd_natCast_div_eq_stdAddChar]
        push_cast
        rw [hpa]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, hset,
        oddPrimeCountingMod]
    let g : ℕ → ℕ := fun p ↦ if p % m = 0 then m else p % m
    have hg_mod : ∀ p : ℕ, (g p : ZMod m) = (p : ZMod m) := by
      intro p
      by_cases h0 : p % m = 0
      · simp [g, h0, (ZMod.natCast_eq_zero_iff p m).mpr (Nat.dvd_of_mod_eq_zero h0)]
      · simp [g, h0]
    have hg_maps : ∀ p ∈ Scop, g p ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m) := by
      intro p hp
      have hp_cop : Nat.Coprime p m := (Finset.mem_filter.mp hp).2
      have hlt : p % m < m := Nat.mod_lt p hm
      have hmem : g p ∈ Finset.Icc 1 m := by
        rw [Finset.mem_Icc]
        by_cases h0 : p % m = 0 <;> simp [g, h0] <;> omega
      have hcop : Nat.Coprime (g p) m := by
        have hu : IsUnit (g p : ZMod m) := by
          rw [hg_mod p]
          exact (ZMod.isUnit_iff_coprime p m).mpr hp_cop
        exact (ZMod.isUnit_iff_coprime (g p) m).mp hu
      exact Finset.mem_filter.mpr ⟨hmem, hcop⟩
    have hfiber_g : ∀ a ∈ (Finset.Icc 1 m).filter (fun a ↦ Nat.Coprime a m),
        eAdd (((a * k : ℕ) : ℝ) / m) * (oddPrimeCountingMod x m a : ℂ) =
          ∑ p ∈ Scop.filter (fun p : ℕ ↦ g p = a), eAdd (((p * k : ℕ) : ℝ) / m) := by
      intro a ha
      rw [hfiber a ha]
      refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have haI := (Finset.mem_filter.mp ha).1
        rw [Finset.mem_Icc] at haI
        have heq : (g p : ZMod m) = (a : ZMod m) := (hg_mod p).trans h
        have hlt_g : g p ≤ m := by
          have hlt : p % m < m := Nat.mod_lt p hm
          dsimp only [g]
          split_ifs
          · exact le_rfl
          · exact hlt.le
        rcases lt_or_eq_of_le hlt_g with h1' | h1' <;>
          rcases lt_or_eq_of_le haI.2 with h2' | rfl
        · have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt h1', ZMod.val_natCast_of_lt h2'] at hv
        · have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1', ZMod.natCast_self, ZMod.val_zero] at hv
          have hg1 : 1 ≤ g p := by
            dsimp only [g]
            split_ifs <;> omega
          omega
        · have hv := congrArg ZMod.val heq
          rw [h1', ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt h2'] at hv
          omega
        · exact h1'
      · rw [← hg_mod p, h]
    rw [Finset.sum_congr rfl hfiber_g]
    exact (Finset.sum_fiberwise_of_maps_to hg_maps _).symm
  · have hsub_pf : Sncop ⊆ m.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hncop⟩
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpS).2
      have hdvd : p ∣ m := by
        by_contra hndvd
        exact hncop (hp_pr.coprime_iff_not_dvd.mpr hndvd)
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hm.ne'⟩
    calc ‖∑ p ∈ Sncop, eAdd (((p * k : ℕ) : ℝ) / m)‖
        ≤ ∑ _p ∈ Sncop, ‖eAdd (((_p * k : ℕ) : ℝ) / m)‖ := norm_sum_le _ _
      _ = (Sncop.card : ℝ) := by simp
      _ ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_pf
      _ ≤ (m : ℝ) := by
          have hpow : m.primeFactors.card < 2 ^ m.primeFactors.card := Nat.lt_two_pow_self
          have hdvd : 2 ^ m.primeFactors.card ≤ m := by
            calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
              _ ≤ ∏ p ∈ m.primeFactors, p :=
                  Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
              _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
          exact_mod_cast (hpow.le.trans hdvd)

end Papers.arxiv_1407_7289
