module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Sadeghi, "Cauchy's Equations and Ulam's
   Problem", arXiv:1406.1979v1, https://arxiv.org/abs/1406.1979v1. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1406_1979.Defs
public import Papers.arxiv_1406_1979.LinearSystems

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 5.1: Common Stability for Systems of Homogeneous Linear Equations

Formalizes Subsection 5.1 (Theorem 5.10, Corollary 5.11, and Theorem 5.12)
of `arXiv:1406.1979v1` (under standard Lean axioms):
common `CHUR`-stability of commuting homogeneous linear systems, the verbatim Corollary 5.11
counterexample and cross-control repair, and semigroup exponential hyperstability counterexamples
and repairs.

## Main declarations

- `thm_6_15_chur_system`: `CHUR`-stability and uniqueness for commuting homogeneous linear systems.
- `cor_6_20_counterexample`, `cor_6_20_repair`: refutation of verbatim Corollary 5.11 and sharp
  cross-control repair.
- `thm_2062_counterexample`, `thm_2062_commMonoid_counterexample`, `thm_2062_repair`,
  `thm_2062_repair_mul`: semigroup exponential hyperstability counterexamples and sharp repairs.

## Source correspondence

- Theorem 5.10: `thm_6_15_chur_system`.
- Corollary 5.11: `cor_6_20_counterexample`, `cor_6_20_repair`.
- Theorem 5.12: `thm_2062_counterexample`, `thm_2062_commMonoid_counterexample`,
  `thm_2062_repair`, `thm_2062_repair_mul`.

## Formalization notes

- In Theorem 5.10, condition (2) prints `ρ_i ρ_j = ρ_i ρ_j` instead of
  `ρ_i ∘ ρ_j = ρ_j ∘ ρ_i`.
- In Corollary 5.11, the statement omits cross-control
  `ψ_i(ρ_j x) ≤ ψ_i x` and prints `c_i` instead of `|c_i|` (`cor_6_20_counterexample`,
  `cor_6_20_repair`).
- In Theorem 5.12, hyperstability of `f(x * y) = g(y) * f(x)` fails on a zero-semigroup
  (`thm_2062_counterexample`) and even on a commutative monoid with `⨅ = 0` unless either
  `φ(x * i, y) ≤ L_i |g i| φ(x, y)` and `⨅ = 0` (`thm_2062_repair`) or `g(y * i) = g y * g i`
  (`thm_2062_repair_mul`).
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Function Set
open scoped NNReal ENNReal Topology

section CommonStabilityCHUR

private lemma commute_iterate {S : Type*} {f g : S → S} (hfg : f ∘ g = g ∘ f) (m n : ℕ) (x : S) :
    f^[m] (g^[n] x) = g^[n] (f^[m] x) := by
  have hstep : ∀ (k : ℕ) (y : S), f^[k] (g y) = g (f^[k] y) := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply f k (g y), ← Function.comp_apply (f := f) (g := g), hfg,
        Function.comp_apply, ih (f y), iterate_succ_apply]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' g n x, hstep m (g^[n] x), ih x, ← iterate_succ_apply' g n (f^[m] x)]

private lemma inv_of_rho_iterate {S F : Type*} {p : S → F} {σ : S → S}
    (hinv : ∀ y : S, p (σ y) = p y) (n : ℕ) (y : S) : p (σ^[n] y) = p y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih (σ y), hinv y]

private lemma iterProd_invariant {S F : Type*} [CommMonoid F]
    {ρ₁ ρ₂ : S → S} {p₁ : S → F}
    (hcomm : ρ₁ ∘ ρ₂ = ρ₂ ∘ ρ₁) (hinv : ∀ y : S, p₁ (ρ₂ y) = p₁ y)
    (n : ℕ) (x : S) : iterProd ρ₁ p₁ n (ρ₂^[n] x) = iterProd ρ₁ p₁ n x := by
  simp only [iterProd_def]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [commute_iterate hcomm k n x, inv_of_rho_iterate hinv n (ρ₁^[k] x)]

/-- **Theorem 6.15** (`\label{6.15,6.17}`): common Hyers–Ulam–Rassias stability (`CHUR`-stability,
with unique common solution) for a commuting system of homogeneous linear equations
`f (ρ i x) = p i x • f x`. -/
theorem thm_6_15_chur_system {S F B I : Type*} [Nonempty I]
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : I → S → S) (p : I → S → F) (hp : ∀ i : I, ∀ x : S, p i x ≠ 0)
    (ψ : I → S → ℝ) (hψ : ∀ i : I, ∀ x : S, 0 ≤ ψ i x)
    (L : I → ℝ) (hL0 : ∀ i : I, 0 < L i) (hL1 : ∀ i : I, L i < 1)
    (hψρ : ∀ i : I, ∀ x : S, ψ i (ρ i x) ≤ L i * ‖p i (ρ i x)‖ * ψ i x)
    (hcomm : ∀ i j : I, ρ i ∘ ρ j = ρ j ∘ ρ i)
    (hp_inv : ∀ i j : I, i ≠ j → ∀ x : S, p i (ρ j x) = p i x)
    (hlim : ∀ i j : I, i ≠ j → ∀ x : S,
      Tendsto (fun n : ℕ ↦
        churTheta (p i) (ψ i) (L i) n ((ρ j)^[n] x) / ‖iterProd (ρ j) (p j) n x‖)
        atTop (𝓝 0)) :
    IsSingleVarCHURStable (fun i ↦ linearSingleVarEq (ρ i) (p i) (0 : S → B)) ψ
      (fun x ↦ ⨅ i : I, ψ i x / ((1 - L i) * ‖p i x‖)) ∧
    ∀ f : S → B,
      (∀ i : I, ∀ x : S, dist ((linearSingleVarEq (ρ i) (p i) (0 : S → B)).lhs f x)
        ((linearSingleVarEq (ρ i) (p i) (0 : S → B)).rhs f x) ≤ ψ i x) →
      ∃! T : S → B, (∀ i : I, (linearSingleVarEq (ρ i) (p i) (0 : S → B)).IsSolution T) ∧
        ∀ x : S, dist (f x) (T x) ≤ ⨅ i : I, ψ i x / ((1 - L i) * ‖p i x‖) := by
  have huniq : ∀ f : S → B,
      (∀ i : I, ∀ x : S, dist ((linearSingleVarEq (ρ i) (p i) (0 : S → B)).lhs f x)
        ((linearSingleVarEq (ρ i) (p i) (0 : S → B)).rhs f x) ≤ ψ i x) →
      ∃! T : S → B, (∀ i : I, (linearSingleVarEq (ρ i) (p i) (0 : S → B)).IsSolution T) ∧
        ∀ x : S, dist (f x) (T x) ≤ ⨅ i : I, ψ i x / ((1 - L i) * ‖p i x‖) := by
    intro f hf
    have hTi : ∀ i : I, ∃ Ti : S → B,
        (∀ x : S, Ti (ρ i x) = p i x • Ti x) ∧
        (∀ x : S, ‖f x - Ti x‖ ≤ ψ i x / ((1 - L i) * ‖p i x‖)) ∧
        (∀ T' : S → B, (∀ x : S, T' (ρ i x) = p i x • T' x) →
          (∃ M : ℝ, 0 ≤ M ∧ ∀ x : S, ‖f x - T' x‖ ≤ M * (ψ i x / ‖p i x‖)) → T' = Ti) ∧
        (∀ x : S, Tendsto (fun n : ℕ ↦ (iterProd (ρ i) (p i) n x)⁻¹ • f ((ρ i)^[n] x))
          atTop (𝓝 (Ti x))) ∧
        (∀ (n : ℕ) (x : S), ‖f ((ρ i)^[n] x) - iterProd (ρ i) (p i) n x • f x‖ ≤
          ‖iterProd (ρ i) (p i) n x‖ * churTheta (p i) (ψ i) (L i) n x) := fun i ↦ by
      have hfi : ∀ x : S, ‖f (ρ i x) - (p i x • f x + 0)‖ ≤ ψ i x := fun x ↦ by
        simpa only [linearSingleVarEq_lhs, linearSingleVarEq_rhs, Pi.zero_apply, add_zero,
          dist_eq_norm] using hf i x
      obtain ⟨Ti, hTi_eq, hTi_bd, hTi_uniq, hTi_lim, hTi_step⟩ :=
        linear_contraction_core (ρ i) (p i) (hp i) 0 (ψ i) (hψ i) (hL0 i) (hL1 i) (hψρ i)
          f hfi
      exact ⟨Ti, fun x ↦ by simpa only [Pi.zero_apply, add_zero] using hTi_eq x,
        hTi_bd, fun T' hT' hbd ↦ hTi_uniq T' (fun x ↦ by simp [hT' x]) hbd,
        hTi_lim rfl, hTi_step rfl⟩
    choose Ti hTi_eq hTi_bd hTi_uniq hTi_lim hTi_step using hTi
    have hagree : ∀ i j : I, Ti i = Ti j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      ext x
      have hbound : ∀ n : ℕ,
          ‖(iterProd (ρ j) (p j) n x)⁻¹ • f ((ρ j)^[n] x) -
            (iterProd (ρ i) (p i) n x)⁻¹ • f ((ρ i)^[n] x)‖ ≤
            churTheta (p i) (ψ i) (L i) n ((ρ j)^[n] x) / ‖iterProd (ρ j) (p j) n x‖ +
            churTheta (p j) (ψ j) (L j) n ((ρ i)^[n] x) / ‖iterProd (ρ i) (p i) n x‖ := fun n ↦ by
        have hPi_ne : iterProd (ρ i) (p i) n x ≠ 0 := iterProd_ne_zero (hp i) n x
        have hPj_ne : iterProd (ρ j) (p j) n x ≠ 0 := iterProd_ne_zero (hp j) n x
        have hi := hTi_step i n ((ρ j)^[n] x)
        have hj := hTi_step j n ((ρ i)^[n] x)
        rw [iterProd_invariant (hcomm i j) (hp_inv i j hij) n x] at hi
        rw [iterProd_invariant (hcomm j i) (hp_inv j i (Ne.symm hij)) n x] at hj
        have hxy : (ρ i)^[n] ((ρ j)^[n] x) = (ρ j)^[n] ((ρ i)^[n] x) :=
          commute_iterate (hcomm i j) n n x
        have hdiff_eq : iterProd (ρ i) (p i) n x • f ((ρ j)^[n] x) -
            iterProd (ρ j) (p j) n x • f ((ρ i)^[n] x) =
            (f ((ρ j)^[n] ((ρ i)^[n] x)) - iterProd (ρ j) (p j) n x • f ((ρ i)^[n] x)) -
            (f ((ρ i)^[n] ((ρ j)^[n] x)) - iterProd (ρ i) (p i) n x • f ((ρ j)^[n] x)) := by
          rw [hxy]; abel
        have hcross : ‖iterProd (ρ i) (p i) n x • f ((ρ j)^[n] x) -
            iterProd (ρ j) (p j) n x • f ((ρ i)^[n] x)‖ ≤
            ‖iterProd (ρ i) (p i) n x‖ * churTheta (p i) (ψ i) (L i) n ((ρ j)^[n] x) +
            ‖iterProd (ρ j) (p j) n x‖ * churTheta (p j) (ψ j) (L j) n ((ρ i)^[n] x) := by
          rw [hdiff_eq]
          exact (norm_sub_le _ _).trans ((add_le_add hj hi).trans_eq (add_comm _ _))
        have hscale : (iterProd (ρ j) (p j) n x)⁻¹ • f ((ρ j)^[n] x) -
            (iterProd (ρ i) (p i) n x)⁻¹ • f ((ρ i)^[n] x) =
            ((iterProd (ρ i) (p i) n x * iterProd (ρ j) (p j) n x)⁻¹) •
              (iterProd (ρ i) (p i) n x • f ((ρ j)^[n] x) -
                iterProd (ρ j) (p j) n x • f ((ρ i)^[n] x)) := by
          rw [smul_sub, ← mul_smul, ← mul_smul, mul_inv_rev]
          congr 1
          · rw [mul_assoc, inv_mul_cancel₀ hPi_ne, mul_one]
          · rw [mul_comm (iterProd (ρ j) (p j) n x)⁻¹ _, mul_assoc, inv_mul_cancel₀ hPj_ne,
              mul_one]
        rw [hscale, norm_smul, norm_inv, norm_mul]
        have hPi_pos : 0 < ‖iterProd (ρ i) (p i) n x‖ := norm_pos_iff.mpr hPi_ne
        have hPj_pos : 0 < ‖iterProd (ρ j) (p j) n x‖ := norm_pos_iff.mpr hPj_ne
        calc
          (‖iterProd (ρ i) (p i) n x‖ * ‖iterProd (ρ j) (p j) n x‖)⁻¹ *
              ‖iterProd (ρ i) (p i) n x • f ((ρ j)^[n] x) -
                iterProd (ρ j) (p j) n x • f ((ρ i)^[n] x)‖
              ≤ (‖iterProd (ρ i) (p i) n x‖ * ‖iterProd (ρ j) (p j) n x‖)⁻¹ *
                (‖iterProd (ρ i) (p i) n x‖ * churTheta (p i) (ψ i) (L i) n ((ρ j)^[n] x) +
                ‖iterProd (ρ j) (p j) n x‖ * churTheta (p j) (ψ j) (L j) n ((ρ i)^[n] x)) :=
            mul_le_mul_of_nonneg_left hcross (by positivity)
          _ = churTheta (p i) (ψ i) (L i) n ((ρ j)^[n] x) / ‖iterProd (ρ j) (p j) n x‖ +
              churTheta (p j) (ψ j) (L j) n ((ρ i)^[n] x) / ‖iterProd (ρ i) (p i) n x‖ := by
            field_simp [hPi_pos.ne', hPj_pos.ne']
      have htend_lhs : Tendsto (fun n : ℕ ↦
          ‖(iterProd (ρ j) (p j) n x)⁻¹ • f ((ρ j)^[n] x) -
            (iterProd (ρ i) (p i) n x)⁻¹ • f ((ρ i)^[n] x)‖)
          atTop (𝓝 ‖Ti j x - Ti i x‖) := ((hTi_lim j x).sub (hTi_lim i x)).norm
      have htend_rhs : Tendsto (fun n : ℕ ↦
          churTheta (p i) (ψ i) (L i) n ((ρ j)^[n] x) / ‖iterProd (ρ j) (p j) n x‖ +
          churTheta (p j) (ψ j) (L j) n ((ρ i)^[n] x) / ‖iterProd (ρ i) (p i) n x‖)
          atTop (𝓝 0) := by
        simpa only [add_zero] using (hlim i j hij x).add (hlim j i (Ne.symm hij) x)
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp
        (le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hbound)))).symm
    obtain ⟨i₀⟩ := ‹Nonempty I›
    refine ⟨Ti i₀, ⟨fun i ↦ ?_, fun x ↦ ?_⟩, ?_⟩
    · rw [linearSingleVarEq_isSolution_iff]
      intro x; rw [hagree i₀ i, Pi.zero_apply, add_zero]; exact hTi_eq i x
    · refine le_ciInf fun i ↦ ?_; rw [hagree i₀ i, dist_eq_norm]; exact hTi_bd i x
    · rintro T' ⟨hT'_sol, hT'_bd⟩
      have hbb : ∀ x : S, BddBelow (Set.range fun i : I ↦ ψ i x / ((1 - L i) * ‖p i x‖)) :=
        fun x ↦ ⟨0, Set.forall_mem_range.mpr fun i ↦
          div_nonneg (hψ i x) (mul_nonneg (sub_pos.mpr (hL1 i)).le (norm_nonneg _))⟩
      refine hTi_uniq i₀ T' (fun x ↦ ?_) ⟨(1 - L i₀)⁻¹, inv_nonneg.mpr (sub_pos.mpr (hL1 i₀)).le,
        fun x ↦ ?_⟩
      · simpa only [Pi.zero_apply, add_zero] using
          (linearSingleVarEq_isSolution_iff (ρ i₀) (p i₀) (0 : S → B) T').mp (hT'_sol i₀) x
      · have hx := (hT'_bd x).trans (ciInf_le (hbb x) i₀)
        rw [dist_eq_norm] at hx
        refine hx.trans_eq ?_
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (ψ i₀ x) (1 - L i₀)⁻¹,
          div_eq_mul_inv, mul_assoc]
  refine ⟨?_, huniq⟩
  rw [isSingleVarCHURStable_iff]
  intro f hf
  obtain ⟨T, hT, -⟩ := huniq f hf
  exact ⟨T, hT⟩

/-- Counterexample refuting verbatim Corollary 6.20 (`\label{6.20,qwe}`): on `S = ℕ × ℕ`,
`I = Fin 2`, `ρ₀ (m, n) = (m + 1, n)`, `ρ₁ (m, n) = (m, n + 1)`, `c₀ = c₁ = 2`,
`L₀ = L₁ = 1 / 2`, `ψ₀ (m, n) = 1`, `ψ₁ (m, n) = 10 ^ m`, all verbatim hypotheses hold yet
`CHUR`-stability fails (`f (m, n) = 2 ^ m` forces `T = 0`, contradicting `|2 - 0| ≤ 1`). -/
theorem cor_6_20_counterexample :
    ∃ (ρ : Fin 2 → ℕ × ℕ → ℕ × ℕ) (c : Fin 2 → ℝ) (L : Fin 2 → ℝ) (ψ : Fin 2 → ℕ × ℕ → ℝ),
      (∀ i j : Fin 2, ρ i ∘ ρ j = ρ j ∘ ρ i) ∧
      (∀ i : Fin 2, 0 < L i ∧ L i < 1 ∧ 1 < ‖c i‖ ∧ L i * ‖c i‖ ≤ 1) ∧
      (∀ i : Fin 2, ∀ x : ℕ × ℕ, 0 ≤ ψ i x) ∧
      (∀ i : Fin 2, ∀ x : ℕ × ℕ, ψ i (ρ i x) ≤ L i * ‖c i‖ * ψ i x) ∧
      ¬ IsSingleVarCHURStable
        (fun i : Fin 2 ↦ linearSingleVarEq (ρ i) (fun _ ↦ c i) (0 : ℕ × ℕ → ℝ)) ψ
        (fun x : ℕ × ℕ ↦ ⨅ i : Fin 2, ψ i x / ((1 - L i) * ‖c i‖)) := by
  let ρ : Fin 2 → ℕ × ℕ → ℕ × ℕ := fun i p ↦ if i = 0 then (p.1 + 1, p.2) else (p.1, p.2 + 1)
  let c : Fin 2 → ℝ := fun _ ↦ 2
  let L : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ψ : Fin 2 → ℕ × ℕ → ℝ := fun i p ↦ if i = 0 then 1 else (10 : ℝ) ^ p.1
  refine ⟨ρ, c, L, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> ext p <;> simp [ρ]
  · intro i; dsimp [c, L]; norm_num
  · intro i p; fin_cases i <;> dsimp [ψ] <;> positivity
  · intro i p; fin_cases i <;> dsimp [ρ, c, L, ψ] <;> norm_num
  · intro hchur
    rw [isSingleVarCHURStable_iff] at hchur
    let f : ℕ × ℕ → ℝ := fun p ↦ (2 : ℝ) ^ p.1
    obtain ⟨T, hT_sol, hT_bd⟩ := hchur f fun i p ↦ by
      rw [linearSingleVarEq_lhs, linearSingleVarEq_rhs, Pi.zero_apply, add_zero, smul_eq_mul,
        Real.dist_eq]
      fin_cases i <;> dsimp [ρ, c, ψ, f]
      · rw [pow_succ', sub_self, abs_zero]; norm_num
      · rw [show (2 : ℝ) ^ p.1 - 2 * (2 : ℝ) ^ p.1 = -((2 : ℝ) ^ p.1) by ring, abs_neg,
          abs_of_pos (pow_pos two_pos p.1)]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) p.1
    have hT0 := (linearSingleVarEq_isSolution_iff _ _ _ T).mp (hT_sol 0)
    have hT1 := (linearSingleVarEq_isSolution_iff _ _ _ T).mp (hT_sol 1)
    have hT_pow1 : ∀ n : ℕ, T (0, n) = (2 : ℝ) ^ n * T (0, 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => have hx := hT1 (0, n); dsimp [ρ, c] at hx; rw [hx, ih]; ring
    have hbb : ∀ p : ℕ × ℕ,
        BddBelow (Set.range fun i : Fin 2 ↦ ψ i p / ((1 - L i) * ‖c i‖)) := fun p ↦
      ⟨0, Set.forall_mem_range.mpr fun i ↦ by fin_cases i <;> dsimp [c, L, ψ] <;> positivity⟩
    have hbd_zero : ∀ p : ℕ × ℕ, |f p - T p| ≤ ψ 0 p / ((1 - L 0) * ‖c 0‖) := fun p ↦ by
      simpa only [Real.dist_eq] using (hT_bd p).trans (ciInf_le (hbb p) 0)
    have hT00 : T (0, 0) = 0 := norm_eq_zero_of_le_mul_pow (C := 2) (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) fun n ↦ by
        have hn := hbd_zero (0, n)
        dsimp [f, ψ, L, c] at hn
        rw [hT_pow1 n] at hn
        norm_num at hn
        have htri : (2 : ℝ) ^ n * |T (0, 0)| ≤ 2 := by
          have h1 := abs_sub_le (0 : ℝ) 1 ((2 : ℝ) ^ n * T (0, 0))
          rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_one, abs_mul,
            abs_of_pos (pow_pos two_pos n)] at h1
          linarith
        rw [Real.norm_eq_abs, inv_pow]
        exact (le_div_iff₀' (pow_pos two_pos n)).mpr htri |>.trans_eq (div_eq_mul_inv _ _)
    have hT10 : T (1, 0) = 0 := by
      have hx := hT0 (0, 0); dsimp [ρ, c] at hx; rw [hx, hT00]; norm_num
    have h10 := hbd_zero (1, 0)
    dsimp [f, ψ, L, c] at h10
    rw [hT10] at h10
    norm_num at h10

/-- **Repaired Corollary 6.20** (`\label{6.20,qwe}`): under cross-control `ψ i (ρ j x) ≤ ψ i x`
for distinct `i, j ∈ J`, `{f (ρ i x) = c i • f x}_{i ∈ J}` is `CHUR`-stable with unique
approximating solution and `‖c i‖` in the denominator. -/
theorem cor_6_20_repair {S F B I : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : I → S → S) (c : I → F) (L : I → ℝ) (ψ : I → S → ℝ)
    (hψ : ∀ i : I, ∀ x : S, 0 ≤ ψ i x)
    (hL0 : ∀ i : I, 0 < L i) (hL1 : ∀ i : I, L i < 1)
    (J : Set I) (hJ_def : J = {i : I | 1 < ‖c i‖ ∧ 0 < L i * ‖c i‖ ∧ L i * ‖c i‖ ≤ 1})
    (hJ_ne : J.Nonempty)
    (hcomm : ∀ i ∈ J, ∀ j ∈ J, ρ i ∘ ρ j = ρ j ∘ ρ i)
    (hψρ : ∀ i ∈ J, ∀ x : S, ψ i (ρ i x) ≤ L i * ‖c i‖ * ψ i x)
    (hψ_cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x : S, ψ i (ρ j x) ≤ ψ i x) :
    IsSingleVarCHURStable
      (fun i : J ↦ linearSingleVarEq (ρ i.1) (fun _ ↦ c i.1) (0 : S → B))
      (fun i : J ↦ ψ i.1)
      (fun x ↦ ⨅ i : J, ψ i.1 x / ((1 - L i.1) * ‖c i.1‖)) ∧
    ∀ f : S → B,
      (∀ i : J, ∀ x : S, dist ((linearSingleVarEq (ρ i.1) (fun _ ↦ c i.1) (0 : S → B)).lhs f x)
        ((linearSingleVarEq (ρ i.1) (fun _ ↦ c i.1) (0 : S → B)).rhs f x) ≤ ψ i.1 x) →
      ∃! T : S → B,
        (∀ i : J, (linearSingleVarEq (ρ i.1) (fun _ ↦ c i.1) (0 : S → B)).IsSolution T) ∧
        ∀ x : S, dist (f x) (T x) ≤ ⨅ i : J, ψ i.1 x / ((1 - L i.1) * ‖c i.1‖) := by
  have : Nonempty J := hJ_ne.to_subtype
  have hmem : ∀ i : J, 1 < ‖c i.1‖ := fun i ↦
    ((Set.ext_iff.mp hJ_def i.1).mp i.2).1
  have hp_ne : ∀ i : J, ∀ _ : S, c i.1 ≠ 0 := fun i _ ↦
    norm_pos_iff.mp (zero_lt_one.trans (hmem i))
  have hlim : ∀ i j : J, i ≠ j → ∀ x : S,
      Tendsto (fun n : ℕ ↦
        churTheta (fun _ ↦ c i.1) (ψ i.1) (L i.1) n ((ρ j.1)^[n] x) /
          ‖iterProd (ρ j.1) (fun _ ↦ c j.1) n x‖) atTop (𝓝 0) := by
    intro i j hij x
    have hij' : i.1 ≠ j.1 := fun heq ↦ hij (Subtype.ext heq)
    have hP_eq : ∀ n : ℕ, iterProd (ρ j.1) (fun _ ↦ c j.1) n x = c j.1 ^ n := fun n ↦ by
      rw [iterProd_def, Finset.prod_const, Finset.card_range]
    have hψ_iter : ∀ n : ℕ, ψ i.1 ((ρ j.1)^[n] x) ≤ ψ i.1 x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        exact (hψ_cross i.1 i.2 j.1 j.2 hij' ((ρ j.1)^[n] x)).trans ih
    have hnn : ∀ n : ℕ,
        0 ≤ churTheta (fun _ ↦ c i.1) (ψ i.1) (L i.1) n ((ρ j.1)^[n] x) /
          ‖iterProd (ρ j.1) (fun _ ↦ c j.1) n x‖ := fun n ↦
      div_nonneg (churTheta_nonneg (hψ i.1) (hL0 i.1).le (hL1 i.1) n _) (norm_nonneg _)
    have hle : ∀ n : ℕ,
        churTheta (fun _ ↦ c i.1) (ψ i.1) (L i.1) n ((ρ j.1)^[n] x) /
          ‖iterProd (ρ j.1) (fun _ ↦ c j.1) n x‖ ≤
          (ψ i.1 x / ((1 - L i.1) * ‖c i.1‖)) * (‖c j.1‖⁻¹) ^ n := fun n ↦ by
      rw [hP_eq n, norm_pow, churTheta_def]
      have hnum : (1 - L i.1 ^ n) * ψ i.1 ((ρ j.1)^[n] x) ≤ ψ i.1 x := by
        have h1 : (1 - L i.1 ^ n) * ψ i.1 ((ρ j.1)^[n] x) ≤ 1 * ψ i.1 ((ρ j.1)^[n] x) :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg (hL0 i.1).le n)) (hψ i.1 _)
        linarith [hψ_iter n]
      have hden_pos : 0 < (1 - L i.1) * ‖c i.1‖ :=
        mul_pos (sub_pos.mpr (hL1 i.1)) (zero_lt_one.trans (hmem i))
      have hpow_pos : 0 < ‖c j.1‖ ^ n := pow_pos (zero_lt_one.trans (hmem j)) n
      rw [inv_pow]
      calc
        (1 - L i.1 ^ n) * ψ i.1 ((ρ j.1)^[n] x) / ((1 - L i.1) * ‖c i.1‖) / ‖c j.1‖ ^ n
            ≤ ψ i.1 x / ((1 - L i.1) * ‖c i.1‖) / ‖c j.1‖ ^ n := by gcongr
        _ = (ψ i.1 x / ((1 - L i.1) * ‖c i.1‖)) * (‖c j.1‖ ^ n)⁻¹ := div_eq_mul_inv _ _
    have htend : Tendsto (fun n : ℕ ↦
        (ψ i.1 x / ((1 - L i.1) * ‖c i.1‖)) * (‖c j.1‖⁻¹) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (hmem j)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hnn hle
  exact thm_6_15_chur_system (fun i : J ↦ ρ i.1) (fun (i : J) (_ : S) ↦ c i.1) hp_ne
    (fun i : J ↦ ψ i.1) (fun i : J ↦ hψ i.1) (fun i : J ↦ L i.1)
    (fun i : J ↦ hL0 i.1) (fun i : J ↦ hL1 i.1) (fun i : J ↦ hψρ i.1 i.2)
    (fun i j ↦ hcomm i.1 i.2 j.1 j.2) (fun _ _ _ _ ↦ rfl) hlim

private structure ZeroNatMul where
  val : ℕ

private instance : CommSemigroup ZeroNatMul where
  mul _ _ := ⟨0⟩
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl

/-- Counterexample refuting verbatim Theorem (`main.tex` L2062-2074): on the zero-semigroup
`(ℕ, *)` (`x * y = 0`), with `g 0 = 0`, `g (n + 1) = n + 2`, `f 0 = 0`, `f (n + 1) = 1`, and
`φ x y = ‖g y‖ * ‖f x‖`, all hypotheses hold yet `f (1 * 1) = 0 ≠ 2 = g 1 * f 1`. -/
theorem thm_2062_counterexample :
    ∃ (S : Type) (_ : CommSemigroup S) (g f : S → ℂ) (φ : S → S → ℝ) (L : S → ℝ),
      let J : Set S := {i : S | 1 < ‖g i‖ ∧ 0 < L i ∧ L i < 1 ∧ L i * ‖g i‖ ≤ 1}
      J.Nonempty ∧
      (∀ C : ℝ, ∃ i ∈ J, C < ‖g i‖) ∧
      (∀ x y : S, 0 ≤ φ x y) ∧
      (∀ x y : S, ‖f (x * y) - g y * f x‖ ≤ φ x y) ∧
      (∀ x y : S, ∀ i ∈ J, φ x (y * i) ≤ L i * ‖g i‖ * φ x y) ∧
      ¬ (∀ x y : S, f (x * y) = g y * f x) := by
  let g : ZeroNatMul → ℂ := fun x ↦ match x.val with
    | 0 => 0
    | n + 1 => ((n + 2 : ℕ) : ℂ)
  let f : ZeroNatMul → ℂ := fun x ↦ match x.val with
    | 0 => 0
    | _ + 1 => 1
  let φ : ZeroNatMul → ZeroNatMul → ℝ := fun x y ↦ ‖g y‖ * ‖f x‖
  let L : ZeroNatMul → ℝ := fun x ↦ (1 : ℝ) / ((x.val + 1 : ℕ) : ℝ)
  have hmem : ∀ n : ℕ, (⟨n + 1⟩ : ZeroNatMul) ∈
      {i : ZeroNatMul | 1 < ‖g i‖ ∧ 0 < L i ∧ L i < 1 ∧ L i * ‖g i‖ ≤ 1} := fun n ↦ by
    dsimp [g, L]
    rw [Complex.norm_natCast]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hL_eq : (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ)) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    have hg_eq : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
    rw [hL_eq, hg_eq]
    refine ⟨by linarith, by positivity, ?_, ?_⟩
    · rw [div_lt_one hpos]; linarith
    · rw [one_div_mul_cancel hpos.ne']
  refine ⟨ZeroNatMul, inferInstance, g, f, φ, L, ⟨⟨1⟩, hmem 0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨⟨n + 1⟩, hmem n, ?_⟩
    dsimp [g]; rw [Complex.norm_natCast]; push_cast; linarith
  · intro x y; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro x y
    have hf0 : f (x * y) = 0 := rfl
    rw [hf0, zero_sub, norm_neg, norm_mul]
  · intro x y i hi
    have hg0 : g (y * i) = 0 := rfl
    have hφ0 : φ x (y * i) = 0 := by simp [φ, hg0]
    rw [hφ0]
    exact mul_nonneg (mul_nonneg hi.2.1.le (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro hsol
    have h11 := hsol ⟨1⟩ ⟨1⟩
    rw [show (⟨1⟩ * ⟨1⟩ : ZeroNatMul) = ⟨0⟩ from rfl] at h11
    dsimp [f, g] at h11; norm_num at h11

/-- Counterexample showing that even on a `CommMonoid` (`Multiplicative ℕ`) with
`⨅ i : J, φ x i / ((1 - L i) * ‖g i‖) = 0` and `φ x (y * i) ≤ L i * ‖g i‖ * φ x y`, the
conclusion `f (x * y) = g y * f x` can still fail when `g` is not multiplicative on `J`. -/
theorem thm_2062_commMonoid_counterexample :
    ∃ (S : Type) (_ : CommMonoid S) (g f : S → ℂ) (φ : S → S → ℝ) (L : S → ℝ),
      let J : Set S := {i : S | 1 < ‖g i‖ ∧ 0 < L i ∧ L i < 1 ∧ L i * ‖g i‖ ≤ 1}
      J.Nonempty ∧
      (∀ C : ℝ, ∃ i ∈ J, C < ‖g i‖) ∧
      (∀ x y : S, 0 ≤ φ x y) ∧
      (∀ x y : S, ‖f (x * y) - g y * f x‖ ≤ φ x y) ∧
      (∀ x y : S, ∀ i ∈ J, φ x (y * i) ≤ L i * ‖g i‖ * φ x y) ∧
      (∀ x : S, (⨅ i : J, φ x i.1 / ((1 - L i.1) * ‖g i.1‖)) = 0) ∧
      ¬ (∀ x y : S, f (x * y) = g y * f x) := by
  let g : Multiplicative ℕ → ℂ :=
    fun n ↦ if n.toAdd = 1 then (1 / 2 : ℂ) else (2 : ℂ) ^ n.toAdd
  let f : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd
  let φ : Multiplicative ℕ → Multiplicative ℕ → ℝ :=
    fun x y ↦ if y.toAdd = 1 then ‖f (x * y) - g y * f x‖ else 0
  let L : Multiplicative ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ n.toAdd
  let J : Set (Multiplicative ℕ) :=
    {i : Multiplicative ℕ | 1 < ‖g i‖ ∧ 0 < L i ∧ L i < 1 ∧ L i * ‖g i‖ ≤ 1}
  have hmem : ∀ n : ℕ, 2 ≤ n → Multiplicative.ofAdd n ∈ J := fun n hn ↦ by
    have hne1 : n ≠ 1 := by omega
    dsimp [J, g, L]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h)), norm_pow, Complex.norm_ofNat]
    refine ⟨one_lt_pow₀ (by norm_num) (by omega), by positivity,
      pow_lt_one₀ (by positivity) (by norm_num) (by omega), ?_⟩
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
  have hJ_ge2 : ∀ i ∈ J, 2 ≤ i.toAdd := fun i hi ↦ by
    by_contra hlt
    have hle : i.toAdd = 0 ∨ i.toAdd = 1 := by omega
    rcases hle with h0 | h1
    · have hg : ‖g i‖ = 1 := by
        dsimp [g]; rw [ite_eq_right_iff.mpr (by omega), h0]; norm_num
      linarith [hi.1]
    · have hg : ‖g i‖ = 1 / 2 := by
        dsimp [g]; rw [ite_eq_left_iff.mpr (by omega)]; norm_num
      linarith [hi.1]
  have : Nonempty J := ⟨⟨Multiplicative.ofAdd 2, hmem 2 le_rfl⟩⟩
  refine ⟨Multiplicative ℕ, inferInstance, g, f, φ, L, ⟨Multiplicative.ofAdd 2, hmem 2 le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨Multiplicative.ofAdd (n + 2), hmem (n + 2) (by omega), ?_⟩
    have hne1 : n + 2 ≠ 1 := by omega
    dsimp [g]
    rw [norm_pow, Complex.norm_ofNat]
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · intro x y; dsimp [φ]; split_ifs <;> positivity
  · intro x y
    dsimp [φ]
    split_ifs with hy
    · exact le_rfl
    · dsimp [f, g]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h)), pow_add,
        mul_comm ((2 : ℂ) ^ x.toAdd) ((2 : ℂ) ^ y.toAdd), sub_self, norm_zero]
  · intro x y i hi
    have hi2 := hJ_ge2 i hi
    have hne1 : y.toAdd + i.toAdd ≠ 1 := by omega
    dsimp [φ]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h))]
    exact mul_nonneg (mul_nonneg hi.2.1.le (norm_nonneg _)) (by split_ifs <;> positivity)
  · intro x
    have hzero : ∀ i : J, φ x i.1 / ((1 - L i.1) * ‖g i.1‖) = 0 := fun i ↦ by
      have hi2 := hJ_ge2 i.1 i.2
      have hne1 : i.1.toAdd ≠ 1 := by omega
      dsimp [φ]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h)), zero_div]
    simp only [hzero]
    exact ciInf_const
  · intro hsol
    have h01 := hsol (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
    have hmul : (Multiplicative.ofAdd 0 * Multiplicative.ofAdd 1 : Multiplicative ℕ) =
        Multiplicative.ofAdd 1 := rfl
    rw [hmul] at h01
    dsimp [f, g] at h01
    norm_num at h01

/-- **Repaired Theorem 2062** (`main.tex` L2062-2074, via `cor_6_20_repair`): if `φ (x * i) y`
contracts along `i ∈ J` and `⨅ i : J, φ x i / ((1 - L i) * ‖g i‖) = 0`, then `f` solves
`f (x * y) = g y * f x`. -/
theorem thm_2062_repair {S : Type*} [CommSemigroup S]
    (g f : S → ℂ) (φ : S → S → ℝ) (L : S → ℝ)
    (hφ : ∀ x y : S, 0 ≤ φ x y)
    (hL0 : ∀ i : S, 0 < L i) (hL1 : ∀ i : S, L i < 1)
    (J : Set S) (hJ_def : J = {i : S | 1 < ‖g i‖ ∧ 0 < L i * ‖g i‖ ∧ L i * ‖g i‖ ≤ 1})
    (hJ_ne : J.Nonempty)
    (hbd : ∀ x y : S, ‖f (x * y) - g y * f x‖ ≤ φ x y)
    (hdec : ∀ x y : S, ∀ i ∈ J, φ (x * i) y ≤ L i * ‖g i‖ * φ x y)
    (hinf : ∀ x : S, (⨅ i : J, φ x i.1 / ((1 - L i.1) * ‖g i.1‖)) = 0) :
    ∀ x y : S, f (x * y) = g y * f x := by
  have hcomm : ∀ i ∈ J, ∀ j ∈ J, (fun x : S ↦ x * i) ∘ (fun x : S ↦ x * j) =
      (fun x : S ↦ x * j) ∘ (fun x : S ↦ x * i) := fun i _ j _ ↦ by
    ext x; simp [mul_right_comm]
  have hψ_cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x : S, φ (x * j) i ≤ φ x i :=
    fun i _ j hj _ x ↦ by
      have hj_le : L j * ‖g j‖ ≤ 1 := (hJ_def ▸ hj).2.2
      exact (hdec x i j hj).trans (by nlinarith [hφ x i])
  obtain ⟨-, huniq⟩ := cor_6_20_repair (B := ℂ) (fun i x ↦ x * i) g L (fun i x ↦ φ x i)
    (fun i x ↦ hφ x i) hL0 hL1 J hJ_def hJ_ne hcomm (fun i hi x ↦ hdec x i i hi) hψ_cross
  obtain ⟨T, ⟨hT_sol, hT_bd⟩, -⟩ := huniq f fun i x ↦ by
    rw [linearSingleVarEq_lhs, linearSingleVarEq_rhs, Pi.zero_apply, add_zero, smul_eq_mul,
      dist_eq_norm]
    exact hbd x i.1
  have hfT : f = T := funext fun x ↦ by
    have hx := hT_bd x
    rw [hinf x, dist_eq_norm] at hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)
  have hf_eq : ∀ i ∈ J, ∀ x : S, f (x * i) = g i * f x := fun i hi x ↦ by
    have hs := (linearSingleVarEq_isSolution_iff _ _ _ T).mp (hT_sol ⟨i, hi⟩) x
    rw [← hfT, Pi.zero_apply, add_zero, smul_eq_mul] at hs; exact hs
  obtain ⟨i₀, hi₀⟩ := hJ_ne
  have hi₀_gt : 1 < ‖g i₀‖ := (hJ_def ▸ hi₀).1
  have hi₀_le : L i₀ * ‖g i₀‖ ≤ 1 := (hJ_def ▸ hi₀).2.2
  have hf_pow : ∀ (n : ℕ) (x : S), f ((fun z : S ↦ z * i₀)^[n] x) = g i₀ ^ n * f x :=
    fun n x ↦ by
      induction n generalizing x with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply', hf_eq i₀ hi₀, ih x, pow_succ', mul_assoc]
  have hφ_pow : ∀ (n : ℕ) (x y : S), φ ((fun z : S ↦ z * i₀)^[n] x) y ≤ φ x y :=
    fun n x y ↦ by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        exact (hdec _ y i₀ hi₀).trans (by nlinarith [ih x, hφ ((fun z : S ↦ z * i₀)^[n] x) y])
  have hiter_assoc : ∀ (n : ℕ) (x y : S),
      (fun z : S ↦ z * i₀)^[n] (x * y) = (fun z : S ↦ z * i₀)^[n] x * y := fun n x y ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, mul_right_comm]
  intro x y
  have hsub : f (x * y) - g y * f x = 0 := norm_eq_zero_of_le_mul_pow
    (C := φ x y) (r := ‖g i₀‖⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hi₀_gt) fun n ↦ by
      have hid : g i₀ ^ n * (f (x * y) - g y * f x) =
          f ((fun z : S ↦ z * i₀)^[n] x * y) - g y * f ((fun z : S ↦ z * i₀)^[n] x) := by
        rw [← hiter_assoc n x y, hf_pow n (x * y), hf_pow n x]; ring
      have hnorm : ‖g i₀‖ ^ n * ‖f (x * y) - g y * f x‖ ≤ φ x y := by
        rw [← norm_pow, ← norm_mul, hid]
        exact (hbd ((fun z : S ↦ z * i₀)^[n] x) y).trans (hφ_pow n x y)
      rw [inv_pow]
      exact (le_div_iff₀' (pow_pos (zero_lt_one.trans hi₀_gt) n)).mpr hnorm |>.trans_eq
        (div_eq_mul_inv _ _)
  exact sub_eq_zero.mp hsub

/-- **Multiplicative-`g` Theorem 2062 repair** (`main.tex` L2062-2074): when `φ x (y * i)`
contracts in the second argument and `g (y * i) = g y * g i` for some `i ∈ J`, `f` solves
`f (x * y) = g y * f x` directly on any semigroup. -/
theorem thm_2062_repair_mul {S : Type*} [Semigroup S]
    (g f : S → ℂ) (φ : S → S → ℝ) (L : S → ℝ)
    (hφ : ∀ x y : S, 0 ≤ φ x y)
    (hbd : ∀ x y : S, ‖f (x * y) - g y * f x‖ ≤ φ x y)
    {i : S} (hi_gt : 1 < ‖g i‖) (hLi0 : 0 < L i) (hLi1 : L i < 1) (hLi_le : L i * ‖g i‖ ≤ 1)
    (hg_mul : ∀ y : S, g (y * i) = g y * g i)
    (hdec : ∀ x y : S, φ x (y * i) ≤ L i * ‖g i‖ * φ x y) :
    ∀ x y : S, f (x * y) = g y * f x := by
  let pPow : ℕ → S := fun n ↦ (fun z : S ↦ z * i)^[n] i
  have hpPow_succ : ∀ n : ℕ, pPow (n + 1) = pPow n * i := fun n ↦ iterate_succ_apply' _ n i
  have hg_pow : ∀ n : ℕ, g (pPow n) = g i ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp [pPow]
    | succ n ih => rw [hpPow_succ n, hg_mul, ih, ← pow_succ]
  have hg_mul_pow : ∀ (y : S) (n : ℕ), g (y * pPow n) = g y * g i ^ (n + 1) := fun y n ↦ by
    induction n with
    | zero => simpa [pPow] using hg_mul y
    | succ n ih => rw [hpPow_succ n, ← mul_assoc, hg_mul, ih, mul_assoc, ← pow_succ]
  have hφ_pow : ∀ (x y : S) (n : ℕ), φ x (y * pPow n) ≤ (L i * ‖g i‖) ^ (n + 1) * φ x y :=
    fun x y n ↦ by
      induction n with
      | zero => simpa [pPow] using hdec x y
      | succ n ih =>
        rw [hpPow_succ n, ← mul_assoc]
        refine (hdec x (y * pPow n)).trans ?_
        calc
          L i * ‖g i‖ * φ x (y * pPow n)
              ≤ L i * ‖g i‖ * ((L i * ‖g i‖) ^ (n + 1) * φ x y) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg hLi0.le (norm_nonneg _))
          _ = (L i * ‖g i‖) ^ (n + 2) * φ x y := by rw [pow_succ']; ring
  have hφ_self : ∀ (x : S) (n : ℕ), φ x (pPow n) ≤ φ x i := fun x n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hpPow_succ n]; exact (hdec x (pPow n)).trans (by nlinarith [hφ x (pPow n)])
  have hg_ne : g i ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hi_gt)
  intro x y
  have hstep : ∀ n : ℕ,
      ‖f (x * y) - g y * f x‖ ≤
        (φ (x * y) i * ‖g i‖⁻¹) * (‖g i‖⁻¹) ^ n + (φ x y * L i) * (L i) ^ n := fun n ↦ by
    have hpow_pos : 0 < ‖g i‖ ^ (n + 1) := pow_pos (zero_lt_one.trans hi_gt) (n + 1)
    have hpow_ne : g i ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hg_ne
    have h1 : ‖f ((x * y) * pPow n) / g i ^ (n + 1) - g y * f x‖ ≤
        (φ x y * L i) * (L i) ^ n := by
      have heq : f ((x * y) * pPow n) / g i ^ (n + 1) - g y * f x =
          (f (x * (y * pPow n)) - g (y * pPow n) * f x) / g i ^ (n + 1) := by
        rw [mul_assoc, hg_mul_pow y n]; field_simp [hpow_ne]
      rw [heq, norm_div, norm_pow]
      have hnum := (hbd x (y * pPow n)).trans (hφ_pow x y n)
      calc
        ‖f (x * (y * pPow n)) - g (y * pPow n) * f x‖ / ‖g i‖ ^ (n + 1)
            ≤ ((L i * ‖g i‖) ^ (n + 1) * φ x y) / ‖g i‖ ^ (n + 1) := by gcongr
        _ = (φ x y * L i) * (L i) ^ n := by
          rw [mul_pow, pow_succ']; field_simp [hpow_pos.ne']
    have h2 : ‖f ((x * y) * pPow n) / g i ^ (n + 1) - f (x * y)‖ ≤
        (φ (x * y) i * ‖g i‖⁻¹) * (‖g i‖⁻¹) ^ n := by
      have heq : f ((x * y) * pPow n) / g i ^ (n + 1) - f (x * y) =
          (f ((x * y) * pPow n) - g (pPow n) * f (x * y)) / g i ^ (n + 1) := by
        rw [hg_pow n]; field_simp [hpow_ne]
      rw [heq, norm_div, norm_pow, inv_pow, div_eq_mul_inv]
      refine ((mul_le_mul_of_nonneg_right ((hbd (x * y) (pPow n)).trans (hφ_self (x * y) n))
        (by positivity))).trans_eq ?_
      rw [pow_succ', mul_inv]; ring
    have htri : f (x * y) - g y * f x =
        (f ((x * y) * pPow n) / g i ^ (n + 1) - g y * f x) -
        (f ((x * y) * pPow n) / g i ^ (n + 1) - f (x * y)) := by abel
    rw [htri]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))
  have htend1 : Tendsto (fun n : ℕ ↦ (φ (x * y) i * ‖g i‖⁻¹) * (‖g i‖⁻¹) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hi_gt))
  have htend2 : Tendsto (fun n : ℕ ↦ (φ x y * L i) * (L i) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hLi0.le hLi1)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [add_zero] using htend1.add htend2) hstep))

end CommonStabilityCHUR

end Papers.arxiv_1406_1979
