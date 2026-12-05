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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_1403_3525.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Linear Dependence of Additive Functions and Iterates of Real Derivations

Formalization of Sections 3 and 4 (and the headline consequences in the Abstract) of Eszter
Gselmann and Zsolt Páles, *Additive solvability and linear independence of the solutions of a
system of functional equations* (`arXiv:1403.3525v1`), under standard Lean axioms:

1. **Locally convex density and separation equivalence**: For an additive map `a : ℝ → X` into a
   locally convex real topological vector space `X`, the existence of a nonzero continuous linear
   functional vanishing on `a`, the existence of an upper semicontinuous function `Φ : X → ℝ` not
   everywhere nonnegative that is nonnegative along `a`, and the non-density of `Set.range a` in
   `X` are equivalent.
2. **Finite-dimensional linear dependence of additive maps**: Specialization to `X = Fin n → ℝ`
   characterizing linear dependence of `a₁, …, aₙ : ℝ → ℝ`, equivalence with
   `¬ LinearIndependent ℝ a`, and the Maksa–Rätz theorem for pairs of additive maps with
   `0 ≤ a x * b x`.
3. **Linear dependence of `Γ`-Leibniz solutions**: Vanishing `d k 1 = 0` for `1 ≤ k`, and the
   four-way equivalence between nontrivial linear dependence of `d₀, d₁, …, dₙ`, upper
   semicontinuous separation, non-density of the joint range in `ℝ^{n + 1}`, and `d₁ = 0` under
   antidiagonal non-vanishing of `Γ`.
4. **Iterates of real derivations and non-vacuity witnesses**: Specialization to `(id, d, …, d^[n])`
   for a derivation `d : ℝ → ℝ`, unconditional linear independence and range density of iterates of
   any nonzero real derivation across all orders `n : ℕ`, and explicit intended-domain witnesses
   (both binomial iterates and a non-binomial `Γ`-Leibniz coboundary family for `2 ≤ n`).

## Main declarations

- `Papers.«arxiv-1403.3525».not_dense_range_iff_closure_ne_univ`,
  `Papers.«arxiv-1403.3525».isAdditive_not_dense_tfae`.
- `Papers.«arxiv-1403.3525».exists_sum_sq_pos_eq_zero_iff_not_linearIndependent`,
  `Papers.«arxiv-1403.3525».isAdditive_fin_linearDependent_tfae`,
  `Papers.«arxiv-1403.3525».exists_linear_comb_of_isAdditive_mul_nonneg`.
- `Papers.«arxiv-1403.3525».apply_one_eq_zero_of_isGammaLeibniz`,
  `Papers.«arxiv-1403.3525».isGammaLeibniz_linearDependent_tfae`.
- `Papers.«arxiv-1403.3525».isDerivation_iterate_linearDependent_tfae`,
  `Papers.«arxiv-1403.3525».IsDerivation.linearIndependent_iterate_of_ne_zero`,
  `Papers.«arxiv-1403.3525».IsDerivation.dense_range_iterate_of_ne_zero`.
- `Papers.«arxiv-1403.3525».exists_nonzero_isDerivation_linearIndependent_and_dense`,
  `Papers.«arxiv-1403.3525».exists_nonbinomial_isGammaLeibniz_witness`.

## Source correspondence

- `GsePal14.tex`:
  - `\label{T1}` (lines 380–401): `not_dense_range_iff_closure_ne_univ`,
    `isAdditive_not_dense_tfae`.
  - `\label{C1}` (lines 406–420): `exists_sum_sq_pos_eq_zero_iff_not_linearIndependent`,
    `isAdditive_fin_linearDependent_tfae`, `exists_linear_comb_of_isAdditive_mul_nonneg`.
  - `\label{T2}`, `\label{Eddd}` (lines 427–483): `apply_one_eq_zero_of_isGammaLeibniz`,
    `isGammaLeibniz_linearDependent_tfae`.
  - `\label{C2}`, `\label{Eddd2}` (lines 485–499) and Abstract (lines 150–152):
    `isDerivation_iterate_linearDependent_tfae`,
    `IsDerivation.linearIndependent_iterate_of_ne_zero`,
    `IsDerivation.dense_range_iterate_of_ne_zero`,
    `exists_nonzero_isDerivation_linearIndependent_and_dense`,
    `exists_nonbinomial_isGammaLeibniz_witness`.
-/

public section

namespace Papers.arxiv_1403_3525

/-! ### 1. Locally convex separation and density of additive maps -/

section LocallyConvex

/-- The range of a map `a : ℝ → X` fails to be dense in `X` if and only if its closure is a proper
subset of `Set.univ`. -/
theorem not_dense_range_iff_closure_ne_univ {X : Type*} [TopologicalSpace X] {a : ℝ → X} :
    ¬ Dense (Set.range a) ↔ closure (Set.range a) ≠ Set.univ :=
  not_congr dense_iff_closure_eq

/-- Closure of the range of an additive map `a : ℝ → X` into a real topological vector space is
closed under addition. -/
private theorem closure_range_add_mem {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [ContinuousAdd X] {a : ℝ → X} (ha : IsAdditive a) {u v : X}
    (hu : u ∈ closure (Set.range a)) (hv : v ∈ closure (Set.range a)) :
    u + v ∈ closure (Set.range a) := by
  have hprod : (u, v) ∈ closure (Set.range a ×ˢ Set.range a) := by
    rw [closure_prod_eq]
    exact ⟨hu, hv⟩
  have hsub : Set.range a ×ˢ Set.range a ⊆
      (fun p : X × X ↦ p.1 + p.2) ⁻¹' closure (Set.range a) := by
    rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact subset_closure ⟨x + y, ha x y⟩
  exact closure_minimal hsub (isClosed_closure.preimage continuous_add) hprod

/-- Closure of the range of an additive map `a : ℝ → X` into a real topological vector space is
closed under real scalar multiplication. -/
private theorem closure_range_smul_mem {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X] {a : ℝ → X} (ha : IsAdditive a)
    (r : ℝ) {u : X} (hu : u ∈ closure (Set.range a)) :
    r • u ∈ closure (Set.range a) := by
  have hrat : ∀ q : ℚ, (q : ℝ) • u ∈ closure (Set.range a) := fun q ↦ by
    have hsub : Set.range a ⊆ (fun z : X ↦ (q : ℝ) • z) ⁻¹' closure (Set.range a) := by
      rintro _ ⟨x, rfl⟩
      exact subset_closure ⟨(q : ℝ) * x, ha.map_ratCast_smul q x⟩
    exact closure_minimal hsub (isClosed_closure.preimage (continuous_const_smul (q : ℝ))) hu
  have hr_mem : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ trivial
  have hsub_r : Set.range ((↑) : ℚ → ℝ) ⊆ (fun t : ℝ ↦ t • u) ⁻¹' closure (Set.range a) := by
    rintro _ ⟨q, rfl⟩
    exact hrat q
  have hcont_smul : Continuous (fun t : ℝ ↦ t • u) :=
    Continuous.smul continuous_id continuous_const
  exact closure_minimal hsub_r (isClosed_closure.preimage hcont_smul) hr_mem

/-- For an additive map `a : ℝ → X` into a locally convex real topological vector space `X`, the
following three conditions are equivalent:
1. There exists a nonzero continuous linear functional `φ : StrongDual ℝ X` with `φ ∘ a = 0`;
2. There exists an upper semicontinuous function `Φ : X → ℝ` with `¬ (0 ≤ Φ)` and `0 ≤ Φ ∘ a`;
3. `Set.range a` is not dense in `X`. -/
theorem isAdditive_not_dense_tfae {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {a : ℝ → X} (ha : IsAdditive a) :
    List.TFAE
      [∃ φ : StrongDual ℝ X, φ ≠ 0 ∧ φ ∘ a = 0,
       ∃ Φ : X → ℝ, UpperSemicontinuous Φ ∧ ¬ (0 ≤ Φ) ∧ 0 ≤ Φ ∘ a,
       ¬ Dense (Set.range a)] := by
  tfae_have 1 → 2 := by
    rintro ⟨φ, hφ_ne, hφ_zero⟩
    refine ⟨φ, φ.continuous.upperSemicontinuous, ?_, ?_⟩
    · intro hnonneg
      apply hφ_ne
      ext x
      have hx1 : 0 ≤ φ x := hnonneg x
      have hx2 : 0 ≤ φ (-x) := hnonneg (-x)
      rw [map_neg] at hx2
      change φ x = 0
      linarith
    · intro x
      have hx : (φ ∘ a) x = 0 := congr_fun hφ_zero x
      simp only [Pi.zero_apply, Function.comp_apply] at hx ⊢
      linarith
  tfae_have 2 → 3 := by
    rintro ⟨Φ, hΦ_usc, hΦ_not_nonneg, hΦ_a⟩ hdense
    have hopen : IsOpen (Φ ⁻¹' Set.Iio (0 : ℝ)) := hΦ_usc.isOpen_preimage 0
    have hne : (Φ ⁻¹' Set.Iio (0 : ℝ)).Nonempty := by
      by_contra hempty
      apply hΦ_not_nonneg
      intro x
      by_contra hx
      exact hempty ⟨x, lt_of_not_ge hx⟩
    obtain ⟨_, hyU, x, rfl⟩ := hdense.inter_open_nonempty _ hopen hne
    have h1 : Φ (a x) < 0 := hyU
    have h2 : 0 ≤ Φ (a x) := hΦ_a x
    linarith
  tfae_have 3 → 1 := by
    intro hnot_dense
    have hcl_ne : closure (Set.range a) ≠ Set.univ :=
      not_dense_range_iff_closure_ne_univ.mp hnot_dense
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ closure (Set.range a) := by
      by_contra hall
      push Not at hall
      exact hcl_ne (Set.eq_univ_of_forall hall)
    let S : Set X := closure (Set.range a)
    have h0S : (0 : X) ∈ S := subset_closure ⟨0, ha.map_zero⟩
    have hconv : Convex ℝ S := fun u hu v hv α β _ _ _ ↦
      closure_range_add_mem ha (closure_range_smul_mem ha α hu) (closure_range_smul_mem ha β hv)
    obtain ⟨φ, u, hφS, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hconv isClosed_closure hx₀
    have hu_pos : 0 < u := by
      have h0 := hφS 0 h0S
      rwa [map_zero] at h0
    have hφ_vanish : ∀ b ∈ S, φ b = 0 := by
      intro b hb
      by_contra hb_ne
      have hb' : (u / φ b) • b ∈ S := closure_range_smul_mem ha (u / φ b) hb
      have hlt := hφS ((u / φ b) • b) hb'
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hb_ne] at hlt
      exact lt_irrefl u hlt
    refine ⟨φ, ?_, ?_⟩
    · intro h0
      subst h0
      have h0_lt : u < 0 := hu_lt
      linarith
    · ext x
      exact hφ_vanish (a x) (subset_closure ⟨x, rfl⟩)
  tfae_finish

end LocallyConvex

/-! ### 2. Finite-dimensional linear dependence of additive maps -/

section FiniteDimensional

/-- For `a : Fin n → ℝ → ℝ`, existence of coefficients `c : Fin n → ℝ` with `0 < ∑ i, (c i) ^ 2`
and `∀ x, ∑ i, c i * a i x = 0` is equivalent to linear dependence `¬ LinearIndependent ℝ a`. -/
theorem exists_sum_sq_pos_eq_zero_iff_not_linearIndependent {n : ℕ} {a : Fin n → ℝ → ℝ} :
    (∃ c : Fin n → ℝ, 0 < ∑ i : Fin n, (c i) ^ 2 ∧ ∀ x : ℝ, ∑ i : Fin n, c i * a i x = 0) ↔
      ¬ LinearIndependent ℝ a := by
  rw [Fintype.linearIndependent_iff]
  push Not
  constructor
  · rintro ⟨c, hc_pos, hc_zero⟩
    refine ⟨c, ?_, ?_⟩
    · ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hc_zero x
    · by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin n, (c i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, sq, mul_zero]
      linarith
  · rintro ⟨c, hc_sum, i₀, hi₀⟩
    refine ⟨c, ?_, fun x ↦ ?_⟩
    · have hterm_pos : 0 < (c i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      have hle : (c i₀) ^ 2 ≤ ∑ i : Fin n, (c i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀)
      linarith
    · have hx := congr_fun hc_sum x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hx

/-- Finite-dimensional characterization of linear dependence for additive functions
`a : Fin n → ℝ → ℝ`: nontrivial real linear dependence, separation by an upper semicontinuous
function `Φ : (Fin n → ℝ) → ℝ` with `¬ (0 ≤ Φ)` and `0 ≤ Φ (fun i ↦ a i x)`, and non-density of the
joint range `Set.range (fun x i ↦ a i x)` in `Fin n → ℝ` are equivalent. -/
theorem isAdditive_fin_linearDependent_tfae {n : ℕ} {a : Fin n → ℝ → ℝ}
    (ha : ∀ i : Fin n, IsAdditive (a i)) :
    List.TFAE
      [∃ c : Fin n → ℝ, 0 < ∑ i : Fin n, (c i) ^ 2 ∧ ∀ x : ℝ, ∑ i : Fin n, c i * a i x = 0,
       ∃ Φ : (Fin n → ℝ) → ℝ,
         UpperSemicontinuous Φ ∧ ¬ (0 ≤ Φ) ∧ ∀ x : ℝ, 0 ≤ Φ (fun i ↦ a i x),
       ¬ Dense (Set.range (fun x (i : Fin n) ↦ a i x))] := by
  let A : ℝ → Fin n → ℝ := fun x i ↦ a i x
  have hA : IsAdditive A := fun x y ↦ funext fun i ↦ ha i x y
  have htfae := isAdditive_not_dense_tfae hA
  have h1 : (∃ φ : StrongDual ℝ (Fin n → ℝ), φ ≠ 0 ∧ φ ∘ A = 0) ↔
      ∃ c : Fin n → ℝ, 0 < ∑ i : Fin n, (c i) ^ 2 ∧ ∀ x : ℝ, ∑ i : Fin n, c i * a i x = 0 := by
    constructor
    · rintro ⟨φ, hφ_ne, hφA⟩
      let c : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
      have hφ_expand : ∀ v : Fin n → ℝ, φ v = ∑ i : Fin n, c i * v i := fun v ↦ by
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
          ext j
          simp [Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hc_ex : ∃ i : Fin n, c i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hφ_ne
        ext v
        rw [hφ_expand v]
        simp [hall]
      obtain ⟨i₀, hi₀⟩ := hc_ex
      refine ⟨c, ?_, fun x ↦ ?_⟩
      · have hle : (c i₀) ^ 2 ≤ ∑ i : Fin n, (c i) ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀)
        linarith [sq_pos_of_ne_zero hi₀]
      · have hx : φ (A x) = 0 := congr_fun hφA x
        rwa [hφ_expand (A x)] at hx
    · rintro ⟨c, hc_pos, hc_zero⟩
      let φ : StrongDual ℝ (Fin n → ℝ) := ∑ i : Fin n, c i • ContinuousLinearMap.proj i
      refine ⟨φ, ?_, ?_⟩
      · intro h0
        have hc0 : ∀ i : Fin n, c i = 0 := fun i ↦ by
          have hi := ContinuousLinearMap.ext_iff.mp h0 (Pi.single i 1)
          simpa [φ, sum_apply, Pi.single_apply] using hi
        have hsq : ∑ i : Fin n, (c i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hc0 i, sq, mul_zero]
        linarith
      · ext x
        change φ (A x) = 0
        simpa [φ, sum_apply, A] using hc_zero x
  have h2 : (∃ Φ : (Fin n → ℝ) → ℝ, UpperSemicontinuous Φ ∧ ¬ (0 ≤ Φ) ∧ 0 ≤ Φ ∘ A) ↔
      ∃ Φ : (Fin n → ℝ) → ℝ,
        UpperSemicontinuous Φ ∧ ¬ (0 ≤ Φ) ∧ ∀ x : ℝ, 0 ≤ Φ (fun i ↦ a i x) := Iff.rfl
  tfae_have 1 ↔ 2 := h1.symm.trans ((htfae.out 1 2).trans h2)
  tfae_have 2 ↔ 3 := h2.symm.trans (htfae.out 2 3)
  tfae_finish

/-- Maksa–Rätz theorem: if two additive functions `a, b : ℝ → ℝ` satisfy `0 ≤ a x * b x` for every
`x : ℝ`, then `![a, b]` is linearly dependent over `ℝ` and admits real scalars `c₁, c₂` with
`0 < c₁ ^ 2 + c₂ ^ 2` and `∀ x, c₁ * a x + c₂ * b x = 0`. -/
theorem exists_linear_comb_of_isAdditive_mul_nonneg {a b : ℝ → ℝ}
    (ha : IsAdditive a) (hb : IsAdditive b) (hab : ∀ x : ℝ, 0 ≤ a x * b x) :
    ¬ LinearIndependent ℝ ![a, b] ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ^ 2 + c₂ ^ 2 ∧ ∀ x : ℝ, c₁ * a x + c₂ * b x = 0 := by
  have hpair : ∀ i : Fin 2, IsAdditive (![a, b] i) := fun i ↦ by fin_cases i <;> assumption
  let Φ : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 * y 1
  have hΦ_cont : Continuous Φ := (continuous_apply 0).mul (continuous_apply 1)
  have hΦ_not_nonneg : ¬ (0 ≤ Φ) := by
    intro h0
    have hval := h0 ![1, -1]
    norm_num [Φ] at hval
  have hΦ_ab : ∀ x : ℝ, 0 ≤ Φ (fun i ↦ ![a, b] i x) := fun x ↦ by
    simpa [Φ] using hab x
  have h21 :
      (∃ Φ' : (Fin 2 → ℝ) → ℝ,
        UpperSemicontinuous Φ' ∧ ¬ (0 ≤ Φ') ∧ ∀ x : ℝ, 0 ≤ Φ' (fun i ↦ ![a, b] i x)) ↔
      (∃ c : Fin 2 → ℝ,
        0 < ∑ i : Fin 2, (c i) ^ 2 ∧ ∀ x : ℝ, ∑ i : Fin 2, c i * ![a, b] i x = 0) :=
    (isAdditive_fin_linearDependent_tfae hpair).out 2 1
  have hc := h21.mp ⟨Φ, hΦ_cont.upperSemicontinuous, hΦ_not_nonneg, hΦ_ab⟩
  have hdep : ¬ LinearIndependent ℝ ![a, b] :=
    exists_sum_sq_pos_eq_zero_iff_not_linearIndependent.mp hc
  obtain ⟨c, hc_pos, hc_eq⟩ := hc
  rw [Fin.sum_univ_two] at hc_pos
  refine ⟨hdep, c 0, c 1, hc_pos, fun x ↦ ?_⟩
  have hx := hc_eq x
  rw [Fin.sum_univ_two] at hx
  simpa using hx

end FiniteDimensional

/-! ### 3. Linear dependence of solutions of the `Γ`-Leibniz system -/

section GammaLeibniz

/-- Zero-extended `ℕ × ℕ` evaluation of `Γ : deltaTriangle n → ℝ`. -/
private noncomputable def gammaNat {n : ℕ} (Γ : deltaTriangle n → ℝ) (i j : ℕ) : ℝ :=
  if h : i + j ≤ n then Γ ⟨((i : ℤ), (j : ℤ)), natPair_mem_deltaTriangle h⟩ else 0

private theorem gammaNat_eq {n : ℕ} (Γ : deltaTriangle n → ℝ) {i j : ℕ}
    (h : ((i : ℤ), (j : ℤ)) ∈ deltaTriangle n) :
    Γ ⟨((i : ℤ), (j : ℤ)), h⟩ = gammaNat Γ i j := by
  have hij : i + j ≤ n := by
    simp only [mem_deltaTriangle_iff] at h
    omega
  simp [gammaNat, hij]

private theorem gammaNat_zero_left {n : ℕ} {Γ : deltaTriangle n → ℝ}
    (hΓ : HasBoundaryOne Γ) {j : ℕ} (hj : j ≤ n) :
    gammaNat Γ 0 j = 1 := by
  have hj' : 0 + j ≤ n := by omega
  simp only [gammaNat, hj', dite_true]
  exact hΓ.apply_zero_left (natPair_mem_deltaTriangle hj')

private theorem gammaNat_zero_right {n : ℕ} {Γ : deltaTriangle n → ℝ}
    (hΓ : HasBoundaryOne Γ) {i : ℕ} (hi : i ≤ n) :
    gammaNat Γ i 0 = 1 := by
  have hi' : i + 0 ≤ n := by omega
  simp only [gammaNat, hi', dite_true]
  exact hΓ.apply_zero_right (natPair_mem_deltaTriangle hi')

/-- Zero-extended `ℕ`-indexed view of `d : Fin (n + 1) → ℝ → ℝ`. -/
private def dNat {n : ℕ} (d : Fin (n + 1) → ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  if hk : k < n + 1 then d ⟨k, hk⟩ else 0

private theorem dNat_eq {n : ℕ} (d : Fin (n + 1) → ℝ → ℝ) {k : ℕ} (hk : k < n + 1) :
    dNat d k = d ⟨k, hk⟩ := by
  simp [dNat, hk]

private theorem dNat_zero_apply {n : ℕ} {d : Fin (n + 1) → ℝ → ℝ} (hd₀ : d 0 = id) (x : ℝ) :
    dNat d 0 x = x := by
  simp [dNat, hd₀]

/-- `Finset.range` form of `IsGammaLeibniz` on `dNat` and `gammaNat` for all `0 ≤ k ≤ n`. -/
private theorem dNat_mul_eq_sum_range {n : ℕ} {Γ : deltaTriangle n → ℝ}
    (hΓ_bdry : HasBoundaryOne Γ) {d : Fin (n + 1) → ℝ → ℝ} (hd₀ : d 0 = id)
    (hd_leib : IsGammaLeibniz Γ d) {k : ℕ} (hkn : k ≤ n) (x y : ℝ) :
    dNat d k (x * y) =
      ∑ i ∈ Finset.range (k + 1), gammaNat Γ i (k - i) * dNat d i x * dNat d (k - i) y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [gammaNat_zero_left hΓ_bdry (Nat.zero_le n), dNat_zero_apply hd₀]
  · have hk_lt : k < n + 1 := Nat.lt_succ_of_le hkn
    rw [dNat_eq d hk_lt, hd_leib ⟨k, hk_lt⟩ hk_pos x y]
    have hcongr : ∀ i : Fin (k + 1),
        Γ ⟨((i.1 : ℤ), ((k - i.1 : ℕ) : ℤ)), antidiag_mem_deltaTriangle i.2 hkn⟩ *
            d ⟨i.1, by omega⟩ x * d ⟨k - i.1, by omega⟩ y =
          gammaNat Γ i.1 (k - i.1) * dNat d i.1 x * dNat d (k - i.1) y := fun i ↦ by
      rw [gammaNat_eq Γ, dNat_eq d (by omega), dNat_eq d (by omega)]
    rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]
    exact Fin.sum_univ_eq_sum_range
      (fun i ↦ gammaNat Γ i (k - i) * dNat d i x * dNat d (k - i) y) (k + 1)

/-- If `Γ` has boundary normalization `HasBoundaryOne Γ` and `d : Fin (n + 1) → ℝ → ℝ` satisfies
`d 0 = id` and `IsGammaLeibniz Γ d`, then `d k 1 = 0` for every `k` with `1 ≤ k.1`. -/
theorem apply_one_eq_zero_of_isGammaLeibniz {n : ℕ} {Γ : deltaTriangle n → ℝ}
    (hΓ_bdry : HasBoundaryOne Γ) {d : Fin (n + 1) → ℝ → ℝ} (hd₀ : d 0 = id)
    (hd_leib : IsGammaLeibniz Γ d) (k : Fin (n + 1)) (hk : 1 ≤ k.1) :
    d k 1 = 0 := by
  have hmain : ∀ m : ℕ, 1 ≤ m → m ≤ n → dNat d m 1 = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have h := dNat_mul_eq_sum_range hΓ_bdry hd₀ hd_leib hmn 1 1
      rw [mul_one, Finset.sum_range_succ, Finset.sum_range_succ'] at h
      have hmid :
          ∑ j ∈ Finset.range r,
            gammaNat Γ (j + 1) (r + 1 - (j + 1)) * dNat d (j + 1) 1 *
              dNat d (r + 1 - (j + 1)) 1 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < r := Finset.mem_range.mp hj
        rw [ih (j + 1) (by omega) (by omega) (by omega), mul_zero, zero_mul]
      rw [hmid, zero_add, Nat.sub_self, Nat.sub_zero,
        gammaNat_zero_left hΓ_bdry hmn, gammaNat_zero_right hΓ_bdry hmn,
        dNat_zero_apply hd₀] at h
      linarith
  have hk_eq := hmain k.1 hk (Nat.le_of_lt_succ k.2)
  rwa [dNat_eq d k.2] at hk_eq

/-- Reindexing an antidiagonal triangular sum `∑_{0 ≤ k ≤ m} ∑_{0 ≤ i ≤ k} T i (k - i)` with
`T 0 0 = 0` into the `j = 0` axis, the `i = 0` axis, and the interior `1 ≤ i, 1 ≤ j, i + j ≤ m`. -/
private theorem sum_triangle_antidiag (T : ℕ → ℕ → ℝ) (h00 : T 0 0 = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), T i (k - i)) =
      (∑ j ∈ Finset.range (m + 1), T 0 j) +
      (∑ i ∈ Finset.range (m + 1), T i 0) +
      ∑ i ∈ Finset.range m,
        if i = 0 then 0 else ∑ j ∈ Finset.range (m - i + 1), if j = 0 then 0 else T i j := by
  induction m with
  | zero => simp [h00]
  | succ m ih =>
    rw [Finset.sum_range_succ (n := m + 1) (f := fun k ↦ ∑ i ∈ Finset.range (k + 1), T i (k - i)),
      ih]
    rw [Finset.sum_range_succ (f := fun j ↦ T 0 j) (n := m + 1)]
    rw [Finset.sum_range_succ (f := fun i ↦ T i 0) (n := m + 1)]
    rw [Finset.sum_range_succ (n := m + 1) (f := fun i ↦ T i (m + 1 - i)), Nat.sub_self]
    rw [Finset.sum_range_succ (n := m)
      (f := fun i ↦ if i = 0 then 0 else ∑ j ∈ Finset.range (m + 1 - i + 1),
        if j = 0 then 0 else T i j)]
    have h_inner_m :
        (if m = 0 then (0 : ℝ)
         else ∑ j ∈ Finset.range (m + 1 - m + 1), if j = 0 then 0 else T m j) =
          if m = 0 then 0 else T m (m + 1 - m) := by
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub]
      split_ifs with hm0
      · rfl
      · simp [Finset.sum_range_succ]
    rw [h_inner_m]
    have h_inner_lt :
        (∑ i ∈ Finset.range m,
          if i = 0 then (0 : ℝ)
          else ∑ j ∈ Finset.range (m + 1 - i + 1), if j = 0 then 0 else T i j) =
        (∑ i ∈ Finset.range m,
          if i = 0 then (0 : ℝ)
          else ∑ j ∈ Finset.range (m - i + 1), if j = 0 then 0 else T i j) +
        ∑ i ∈ Finset.range m, if i = 0 then 0 else T i (m + 1 - i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < m := Finset.mem_range.mp hi
      split_ifs with hi0
      · simp
      · have hstep : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
        have hval : m - i + 1 = m + 1 - i := by omega
        have hne0 : m + 1 - i ≠ 0 := by omega
        rw [hstep, Finset.sum_range_succ, hval, ite_eq_right hne0]
    rw [h_inner_lt]
    have h_anti :
        (∑ i ∈ Finset.range (m + 1), T i (m + 1 - i)) =
          T 0 (m + 1) +
            ((∑ i ∈ Finset.range m, if i = 0 then 0 else T i (m + 1 - i)) +
              if m = 0 then 0 else T m (m + 1 - m)) := by
      rw [← Finset.sum_range_succ (n := m) (f := fun i ↦ if i = 0 then 0 else T i (m + 1 - i))]
      have h0_split :
          (∑ i ∈ Finset.range (m + 1), T i (m + 1 - i)) =
            (∑ i ∈ Finset.range (m + 1), if i = 0 then T 0 (m + 1) else 0) +
              ∑ i ∈ Finset.range (m + 1), if i = 0 then 0 else T i (m + 1 - i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi0
        · subst hi0; simp
        · simp
      rw [h0_split]
      simp
    linarith

/-- Characterization of linear dependence for additive solutions `d₀, d₁, …, dₙ : ℝ → ℝ` of the
`Γ`-Leibniz system when `1 ≤ n`, `Γ` satisfies `HasBoundaryOne Γ`, and every antidiagonal
`2 ≤ k ≤ n` contains at least one interior nonzero entry `Γ(i, k - i) ≠ 0` (`1 ≤ i ≤ k - 1`):
nontrivial real linear dependence, upper semicontinuous separation, non-density of the joint range
in `Fin (n + 1) → ℝ`, and `d₁ = 0` are equivalent. -/
theorem isGammaLeibniz_linearDependent_tfae {n : ℕ} (hn : 1 ≤ n)
    {Γ : deltaTriangle n → ℝ} (hΓ_bdry : HasBoundaryOne Γ)
    (hΓ_nondeg : ∀ k : ℕ, 2 ≤ k → ∀ (hkn : k ≤ n),
      ∃ i : ℕ, 1 ≤ i ∧ ∃ (hik : i ≤ k - 1),
        Γ ⟨((i : ℤ), ((k - i : ℕ) : ℤ)),
          antidiag_mem_deltaTriangle (by omega) hkn⟩ ≠ 0)
    {d : Fin (n + 1) → ℝ → ℝ} (hd₀ : d 0 = id)
    (hd_add : ∀ k : Fin (n + 1), 1 ≤ k.1 → IsAdditive (d k))
    (hd_leib : IsGammaLeibniz Γ d) :
    List.TFAE
      [∃ c : Fin (n + 1) → ℝ,
         0 < ∑ k : Fin (n + 1), (c k) ^ 2 ∧
           ∀ x : ℝ, ∑ k : Fin (n + 1), c k * d k x = 0,
       ∃ Φ : (Fin (n + 1) → ℝ) → ℝ,
         UpperSemicontinuous Φ ∧ ¬ (0 ≤ Φ) ∧
           ∀ x : ℝ, 0 ≤ Φ (fun k ↦ d k x),
       ¬ Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d k x)),
       d ⟨1, Nat.lt_succ_of_le hn⟩ = 0] := by
  have hd_all_add : ∀ k : Fin (n + 1), IsAdditive (d k) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · have hk_eq : k = 0 := Fin.ext hk0
      rw [hk_eq, hd₀]
      exact isAdditive_id
    · exact hd_add k hk_pos
  have hfin := isAdditive_fin_linearDependent_tfae hd_all_add
  tfae_have 1 ↔ 2 := hfin.out 1 2
  tfae_have 2 ↔ 3 := hfin.out 2 3
  tfae_have 4 → 1 := by
    intro hd1
    let idx1 : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn⟩
    let c1 : Fin (n + 1) → ℝ := Pi.single idx1 1
    refine ⟨c1, ?_, fun x ↦ ?_⟩
    · have hle : (c1 idx1) ^ 2 ≤ ∑ k : Fin (n + 1), (c1 k) ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ (c1 k) ^ 2)
          (fun k _ ↦ sq_nonneg (c1 k)) (Finset.mem_univ idx1)
      have hc1_idx : c1 idx1 = 1 := Pi.single_eq_same idx1 1
      rw [hc1_idx, one_pow] at hle
      linarith
    · rw [Finset.sum_eq_single idx1]
      · simp [c1, idx1, hd1]
      · intro k _ hk_ne
        simp [c1, Pi.single_eq_of_ne hk_ne]
      · intro Habs
        exact absurd (Finset.mem_univ idx1) Habs
  tfae_have 1 → 4 := by
    rintro ⟨cFin, hcFin_pos, hcFin_eq⟩
    classical
    let P : ℕ → Prop := fun m ↦
      m ≤ n ∧ ∃ c : ℕ → ℝ, (∃ k ≤ m, c k ≠ 0) ∧
        ∀ x : ℝ, ∑ k ∈ Finset.range (m + 1), c k * dNat d k x = 0
    have hPn : P n := by
      let cExt : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then cFin ⟨k, hk⟩ else 0
      have hcExt_eq : ∀ k : Fin (n + 1), cExt k.1 = cFin k := fun k ↦ dite_eq_left k.2
      have hc_ex : ∃ k : Fin (n + 1), cFin k ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ k : Fin (n + 1), (cFin k) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hall k, sq, mul_zero]
        linarith
      obtain ⟨k₀, hk₀⟩ := hc_ex
      have hk₀_le : k₀.1 ≤ n := Nat.le_of_lt_succ k₀.2
      have hk₀_nz : cExt k₀.1 ≠ 0 := by rw [hcExt_eq k₀]; exact hk₀
      refine ⟨le_rfl, cExt, ⟨k₀.1, hk₀_le, hk₀_nz⟩, fun x ↦ ?_⟩
      rw [← Fin.sum_univ_eq_sum_range]
      have hcongr : ∀ k : Fin (n + 1), cExt k.1 * dNat d k.1 x = cFin k * d k x := fun k ↦ by
        rw [hcExt_eq k, dNat_eq d k.2]
      rw [Finset.sum_congr rfl fun k _ ↦ hcongr k]
      exact hcFin_eq x
    have hexP : ∃ m : ℕ, P m := ⟨n, hPn⟩
    let m : ℕ := Nat.find hexP
    obtain ⟨hmn, c, ⟨k_nz, hk_nz_le, hck_nz⟩, hc_eq⟩ : P m := Nat.find_spec hexP
    have hmin : ∀ m' < m, ∀ γ : ℕ → ℝ,
        (∀ x : ℝ, ∑ k ∈ Finset.range (m' + 1), γ k * dNat d k x = 0) →
        ∀ k ≤ m', γ k = 0 := by
      intro m' hm' γ hγ k hk
      by_contra hγk
      exact Nat.find_min hexP hm' ⟨hm'.le.trans hmn, γ, ⟨k, hk, hγk⟩, hγ⟩
    have hc0 : c 0 = 0 := by
      have h1 := hc_eq 1
      rw [Finset.sum_range_succ'] at h1
      have hpos_zero : ∑ j ∈ Finset.range m, c (j + 1) * dNat d (j + 1) 1 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hlt_n : j + 1 < n + 1 := Nat.succ_lt_succ (lt_of_lt_of_le hj_lt hmn)
        rw [dNat_eq d hlt_n,
          apply_one_eq_zero_of_isGammaLeibniz hΓ_bdry hd₀ hd_leib ⟨j + 1, hlt_n⟩ (Nat.succ_pos j),
          mul_zero]
      rw [hpos_zero, zero_add, dNat_zero_apply hd₀, mul_one] at h1
      exact h1
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have hk_eq : k_nz = 0 := by omega
      exact hck_nz (hk_eq ▸ hc0)
    have hc_higher : ∀ k : ℕ, 2 ≤ k → k ≤ m → c k = 0 := by
      intro k hk2 hkm
      have hm2 : 2 ≤ m := hk2.trans hkm
      have hbilin : ∀ x y : ℝ,
          ∑ i ∈ Finset.range m,
            (if i = 0 then (0 : ℝ)
             else ∑ j ∈ Finset.range (m - i + 1),
               if j = 0 then 0 else c (i + j) * gammaNat Γ i j * dNat d j y) *
              dNat d i x = 0 := by
        intro x y
        let T : ℕ → ℕ → ℝ := fun i j ↦ c (i + j) * gammaNat Γ i j * dNat d i x * dNat d j y
        have hT00 : T 0 0 = 0 := by simp [T, hc0]
        have hxy := hc_eq (x * y)
        have hexp :
            (∑ r ∈ Finset.range (m + 1), c r * dNat d r (x * y)) =
              ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (r + 1), T i (r - i) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_le : r ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hmn
          rw [dNat_mul_eq_sum_range hΓ_bdry hd₀ hd_leib hr_le x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hij : i + (r - i) = r := Nat.add_sub_of_le hi_le
          simp only [T, hij]
          ring
        rw [hexp, sum_triangle_antidiag T hT00 m] at hxy
        have haxis_j : (∑ j ∈ Finset.range (m + 1), T 0 j) = 0 := by
          have hcongr : ∀ j ∈ Finset.range (m + 1), T 0 j = x * (c j * dNat d j y) := by
            intro j hj
            have hj_le : j ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hmn
            simp only [T, zero_add, gammaNat_zero_left hΓ_bdry hj_le, dNat_zero_apply hd₀]
            ring
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hc_eq y, mul_zero]
        have haxis_i : (∑ i ∈ Finset.range (m + 1), T i 0) = 0 := by
          have hcongr : ∀ i ∈ Finset.range (m + 1), T i 0 = y * (c i * dNat d i x) := by
            intro i hi
            have hi_le : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hmn
            simp only [T, add_zero, gammaNat_zero_right hΓ_bdry hi_le, dNat_zero_apply hd₀]
            ring
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hc_eq x, mul_zero]
        rw [haxis_j, haxis_i, add_zero, zero_add] at hxy
        have hcongr_in : ∀ i ∈ Finset.range m,
            (if i = 0 then (0 : ℝ)
             else ∑ j ∈ Finset.range (m - i + 1),
               if j = 0 then 0 else c (i + j) * gammaNat Γ i j * dNat d j y) *
              dNat d i x =
            if i = 0 then (0 : ℝ)
            else ∑ j ∈ Finset.range (m - i + 1), if j = 0 then 0 else T i j := by
          intro i _
          split_ifs with hi0
          · exact zero_mul _
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj0
            · exact zero_mul _
            · simp only [T]
              ring
        rw [Finset.sum_congr rfl hcongr_in]
        exact hxy
      have h_inner_zero : ∀ i : ℕ, 1 ≤ i → i ≤ m - 1 → ∀ y : ℝ,
          ∑ j ∈ Finset.range (m - i + 1),
            (if j = 0 then 0 else c (i + j) * gammaNat Γ i j) * dNat d j y = 0 := by
        intro i hi1 hi_le y
        have hm_sub : m - 1 + 1 = m := by omega
        have h1 := hmin (m - 1) (by omega)
          (fun i' ↦ if i' = 0 then 0
            else ∑ j ∈ Finset.range (m - i' + 1),
              if j = 0 then 0 else c (i' + j) * gammaNat Γ i' j * dNat d j y)
          (fun x ↦ by rw [hm_sub]; exact hbilin x y) i hi_le
        have hi_ne : i ≠ 0 := by omega
        simp only [hi_ne, ite_false] at h1
        have hcongr_j : ∀ j ∈ Finset.range (m - i + 1),
            (if j = 0 then 0 else c (i + j) * gammaNat Γ i j) * dNat d j y =
              if j = 0 then 0 else c (i + j) * gammaNat Γ i j * dNat d j y := by
          intro j _
          split_ifs
          · exact zero_mul _
          · rfl
        rw [Finset.sum_congr rfl hcongr_j]
        exact h1
      obtain ⟨i, hi1, hik, hΓ_ne⟩ := hΓ_nondeg k hk2 (hkm.trans hmn)
      rw [gammaNat_eq Γ] at hΓ_ne
      have hi_le_m : i ≤ m - 1 := by omega
      have h2 := hmin (m - i) (by omega)
        (fun j ↦ if j = 0 then 0 else c (i + j) * gammaNat Γ i j)
        (h_inner_zero i hi1 hi_le_m) (k - i) (by omega)
      have hki_ne : k - i ≠ 0 := by omega
      have hik_add : i + (k - i) = k := by omega
      simp only [hki_ne, ite_false, hik_add] at h2
      exact (mul_eq_zero.mp h2).resolve_right hΓ_ne
    have hc1_ne : c 1 ≠ 0 := by
      intro hc1
      apply hck_nz
      rcases Nat.eq_zero_or_pos k_nz with rfl | hk_pos
      · exact hc0
      · have hk_ge1 : 1 ≤ k_nz := hk_pos
        rcases eq_or_lt_of_le hk_ge1 with hk1 | hk2
        · exact hk1 ▸ hc1
        · exact hc_higher k_nz hk2 hk_nz_le
    ext x
    have hx := hc_eq x
    have h1_mem : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem 1 h1_mem] at hx
    · rw [dNat_eq d (Nat.lt_succ_of_le hn)] at hx
      exact (mul_eq_zero.mp hx).resolve_left hc1_ne
    · intro r hr hr1
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp [hc0]
      · have hr2 : 2 ≤ r := by omega
        simp [hc_higher r hr2 hr_le]
  tfae_finish

end GammaLeibniz

/-! ### 4. Iterates of real derivations and non-vacuity witnesses -/

section DerivationIterates

/-- For any derivation `d : ℝ → ℝ` and `1 ≤ n`, nontrivial real linear dependence of the iterates
`id, d, …, d^[n]`, separation by an upper semicontinuous function `Φ : (Fin (n + 1) → ℝ) → ℝ` with
`¬ (0 ≤ Φ)` and `0 ≤ Φ (fun k ↦ d^[k.1] x)`, non-density of `Set.range (fun x k ↦ d^[k.1] x)` in
`Fin (n + 1) → ℝ`, and `d = 0` are equivalent. -/
theorem isDerivation_iterate_linearDependent_tfae {n : ℕ} (hn : 1 ≤ n)
    {d : ℝ → ℝ} (hd : IsDerivation d) :
    List.TFAE
      [∃ c : Fin (n + 1) → ℝ,
         0 < ∑ k : Fin (n + 1), (c k) ^ 2 ∧
           ∀ x : ℝ, ∑ k : Fin (n + 1), c k * d^[k.1] x = 0,
       ∃ Φ : (Fin (n + 1) → ℝ) → ℝ,
         UpperSemicontinuous Φ ∧ ¬ (0 ≤ Φ) ∧
           ∀ x : ℝ, 0 ≤ Φ (fun k ↦ d^[k.1] x),
       ¬ Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d^[k.1] x)),
       d = 0] := by
  obtain ⟨hd₀, hd_add, hd_leib⟩ :=
    isHigherOrderDerivation_iff_isGammaLeibniz.mp (hd.isHigherOrderDerivation_iterate n)
  have hnondeg : ∀ k : ℕ, 2 ≤ k → ∀ (hkn : k ≤ n),
      ∃ i : ℕ, 1 ≤ i ∧ ∃ (hik : i ≤ k - 1),
        binomialDelta n ⟨((i : ℤ), ((k - i : ℕ) : ℤ)),
          antidiag_mem_deltaTriangle (by omega) hkn⟩ ≠ 0 :=
    fun k hk2 hkn ↦ ⟨1, le_rfl, ⟨by omega, binomialDelta_ne_zero _⟩⟩
  exact isGammaLeibniz_linearDependent_tfae hn (hasBoundaryOne_binomialDelta n) hnondeg
    hd₀ (fun k _ ↦ hd_add k) hd_leib

/-- For every nonzero real derivation `d : ℝ → ℝ` and every `n : ℕ`, the iterates
`d^[0], d^[1], …, d^[n]` are linearly independent over `ℝ`. -/
theorem IsDerivation.linearIndependent_iterate_of_ne_zero (n : ℕ) {d : ℝ → ℝ}
    (hd : IsDerivation d) (hd_ne : d ≠ 0) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ d^[k.1]) := by
  by_contra hdep
  have hc := exists_sum_sq_pos_eq_zero_iff_not_linearIndependent.mpr hdep
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c, hc_pos, hc_eq⟩ := hc
    rw [Fin.sum_univ_one] at hc_pos
    have h1 := hc_eq 1
    rw [Fin.sum_univ_one] at h1
    simp only [Fin.val_zero, Function.iterate_zero_apply, mul_one] at h1
    rw [h1] at hc_pos
    norm_num at hc_pos
  · have h14 :
        (∃ c : Fin (n + 1) → ℝ,
          0 < ∑ k : Fin (n + 1), (c k) ^ 2 ∧
            ∀ x : ℝ, ∑ k : Fin (n + 1), c k * d^[k.1] x = 0) ↔ d = 0 :=
      (isDerivation_iterate_linearDependent_tfae hn hd).out 1 4
    exact hd_ne (h14.mp hc)

/-- For every nonzero real derivation `d : ℝ → ℝ` and every `n : ℕ`, the joint iterate map
`x ↦ (x, d x, …, d^[n] x)` has dense range in `Fin (n + 1) → ℝ`. -/
theorem IsDerivation.dense_range_iterate_of_ne_zero (n : ℕ) {d : ℝ → ℝ}
    (hd : IsDerivation d) (hd_ne : d ≠ 0) :
    Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d^[k.1] x)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro v
    have hv : v ∈ Set.range (fun x (k : Fin 1) ↦ d^[k.1] x) := by
      refine ⟨v 0, ?_⟩
      ext k
      fin_cases k
      rfl
    exact subset_closure hv
  · by_contra hnot_dense
    have h34 :
        ¬ Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d^[k.1] x)) ↔ d = 0 :=
      (isDerivation_iterate_linearDependent_tfae hn hd).out 3 4
    exact hd_ne (h34.mp hnot_dense)

/-- Intended-domain witness: there exists a nonzero real derivation `d : ℝ → ℝ` whose iterates
`d^[0], …, d^[n]` are linearly independent over `ℝ` and have dense range in `Fin (n + 1) → ℝ` for
every `n : ℕ`. -/
theorem exists_nonzero_isDerivation_linearIndependent_and_dense :
    ∃ d : ℝ → ℝ, IsDerivation d ∧ d ≠ 0 ∧
      ∀ n : ℕ,
        LinearIndependent ℝ (fun k : Fin (n + 1) ↦ d^[k.1]) ∧
          Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d^[k.1] x)) := by
  obtain ⟨d, hd, hd_ne, _⟩ := exists_isDerivation_ne_zero
  exact ⟨d, hd, hd_ne, fun n ↦
    ⟨hd.linearIndependent_iterate_of_ne_zero n hd_ne,
     hd.dense_range_iterate_of_ne_zero n hd_ne⟩⟩

/-- Explicit non-binomial `Γ`-Leibniz witness for every `2 ≤ n`: the coboundary weight
`Γ(i, j) = (i + j + 1) / ((i + 1) * (j + 1))` and scaled derivation iterates
`d k x = ((k + 1) / k!) * δ^[k] x` (for a nonzero derivation `δ : ℝ → ℝ`) satisfy symmetry,
boundary normalization, the cocycle identity, everywhere non-vanishing, `Γ ≠ binomialDelta n`,
`IsGammaLeibniz Γ d`, `d₁ ≠ 0`, linear independence over `ℝ`, and range density in
`Fin (n + 1) → ℝ`. -/
theorem exists_nonbinomial_isGammaLeibniz_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Γ : deltaTriangle n → ℝ) (d : Fin (n + 1) → ℝ → ℝ),
      IsSymmetricOnDelta Γ ∧ HasBoundaryOne Γ ∧ IsDeltaCocycle Γ ∧
        (∀ p : deltaTriangle n, Γ p ≠ 0) ∧ Γ ≠ binomialDelta n ∧
        d 0 = id ∧ (∀ k : Fin (n + 1), IsAdditive (d k)) ∧ IsGammaLeibniz Γ d ∧
        d ⟨1, by omega⟩ ≠ 0 ∧ LinearIndependent ℝ d ∧
        Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d k x)) := by
  obtain ⟨δ, hδ, hδ_ne, _⟩ := exists_isDerivation_ne_zero
  let Γ : deltaTriangle n → ℝ := fun p ↦
    (((p.1.1 + p.1.2).natAbs : ℝ) + 1) /
      (((p.1.1.natAbs : ℝ) + 1) * ((p.1.2.natAbs : ℝ) + 1))
  let d : Fin (n + 1) → ℝ → ℝ := fun k x ↦
    (((k.1 + 1 : ℕ) : ℝ) / (k.1.factorial : ℝ)) * δ^[k.1] x
  have hΓ_symm : IsSymmetricOnDelta Γ := by
    intro p
    have h1 : (p.1.1 + p.1.2).natAbs = p.1.1.natAbs + p.1.2.natAbs :=
      Int.natAbs_add_of_nonneg p.2.1 p.2.2.1
    have h2 : (p.1.2 + p.1.1).natAbs = p.1.1.natAbs + p.1.2.natAbs := by
      rw [add_comm]
      exact h1
    simp only [Γ, Prod.fst_swap, Prod.snd_swap, h1, h2]
    ring
  have hΓ_bdry : HasBoundaryOne Γ := by
    intro p hp
    rcases mul_eq_zero.mp hp with h1 | h2
    · simp only [Γ, h1, zero_add, Int.natAbs_zero, Nat.cast_zero]
      have hpos : ((p.1.2.natAbs : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · simp only [Γ, h2, add_zero, Int.natAbs_zero, Nat.cast_zero]
      have hpos : ((p.1.1.natAbs : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
  have hΓ_cocycle : IsDeltaCocycle Γ := by
    intro i j k hi hj hk hijk
    have hij : (i + j).natAbs = i.natAbs + j.natAbs := Int.natAbs_add_of_nonneg hi hj
    have hjk : (j + k).natAbs = j.natAbs + k.natAbs := Int.natAbs_add_of_nonneg hj hk
    have hijk1 : (i + j + k).natAbs = i.natAbs + j.natAbs + k.natAbs := by
      rw [Int.natAbs_add_of_nonneg (add_nonneg hi hj) hk, hij]
    have hijk2 : (i + (j + k)).natAbs = i.natAbs + j.natAbs + k.natAbs := by
      rw [← add_assoc, hijk1]
    simp only [Γ, hij, hjk, hijk1, hijk2, Nat.cast_add]
    have ha : ((i.natAbs : ℝ) + 1) ≠ 0 := by positivity
    have hb : ((j.natAbs : ℝ) + 1) ≠ 0 := by positivity
    have hc : ((k.natAbs : ℝ) + 1) ≠ 0 := by positivity
    have hab : ((i.natAbs : ℝ) + (j.natAbs : ℝ) + 1) ≠ 0 := by positivity
    have hbc : ((j.natAbs : ℝ) + (k.natAbs : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hΓ_nz : ∀ p : deltaTriangle n, Γ p ≠ 0 := fun p ↦ by
    have hpos : 0 < Γ p := by
      dsimp only [Γ]
      positivity
    exact hpos.ne'
  have hΓ_ne_bin : Γ ≠ binomialDelta n := by
    intro heq
    let p11 : deltaTriangle n := ⟨(((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)), natPair_mem_deltaTriangle hn⟩
    have hval : Γ p11 = binomialDelta n p11 := congr_fun heq p11
    have hleft : Γ p11 = 3 / 4 := by
      dsimp only [Γ, p11]
      norm_num
    have hright : binomialDelta n p11 = 2 := by
      change binomialDelta n ⟨(((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ)), natPair_mem_deltaTriangle hn⟩ = 2
      rw [binomialDelta_natPair]
      norm_num
    rw [hleft, hright] at hval
    norm_num at hval
  have hd₀ : d 0 = id := by
    ext x
    simp [d]
  have hd_add : ∀ k : Fin (n + 1), IsAdditive (d k) := fun k ↦
    (hδ.isAdditive.iterate k.1).smul (((k.1 + 1 : ℕ) : ℝ) / (k.1.factorial : ℝ))
  have hd_leib : IsGammaLeibniz Γ d := by
    intro k _ x y
    dsimp only [d]
    rw [hδ.iterate_mul k.1 x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hik : i.1 ≤ k.1 := Nat.le_of_lt_succ i.2
    have hsum_nat :
        (((i.1 : ℤ) + ((k.1 - i.1 : ℕ) : ℤ)).natAbs : ℝ) = (k.1 : ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hik, Int.natAbs_natCast]
    have hΓ_val :
        Γ ⟨((i.1 : ℤ), ((k.1 - i.1 : ℕ) : ℤ)),
            antidiag_mem_deltaTriangle i.2 (Nat.le_of_lt_succ k.2)⟩ =
          ((k.1 : ℝ) + 1) / (((i.1 : ℝ) + 1) * (((k.1 - i.1 : ℕ) : ℝ) + 1)) := by
      simp only [Γ, hsum_nat, Int.natAbs_natCast]
    rw [hΓ_val]
    have hchoose :
        (k.1.choose i.1 : ℝ) * (i.1.factorial : ℝ) * ((k.1 - i.1).factorial : ℝ) =
          (k.1.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hcnz : (k.1.choose i.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
    have hfi : (i.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfki : ((k.1 - i.1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hi1 : ((i.1 : ℝ) + 1) ≠ 0 := by positivity
    have hki1 : (((k.1 - i.1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [← hchoose]
    push_cast
    field_simp
  have hd1_ne : d ⟨1, by omega⟩ ≠ 0 := by
    intro hd1_zero
    apply hδ_ne
    ext x
    have hx := congr_fun hd1_zero x
    dsimp only [d] at hx
    norm_num at hx
    exact hx
  have hn1 : 1 ≤ n := by omega
  have hnondeg : ∀ k : ℕ, 2 ≤ k → ∀ (hkn : k ≤ n),
      ∃ i : ℕ, 1 ≤ i ∧ ∃ (hik : i ≤ k - 1),
        Γ ⟨((i : ℤ), ((k - i : ℕ) : ℤ)),
          antidiag_mem_deltaTriangle (by omega) hkn⟩ ≠ 0 :=
    fun k hk2 hkn ↦ ⟨1, le_rfl, ⟨by omega, hΓ_nz _⟩⟩
  have htfae := isGammaLeibniz_linearDependent_tfae hn1 hΓ_bdry hnondeg
    hd₀ (fun k _ ↦ hd_add k) hd_leib
  have hd_linInd : LinearIndependent ℝ d := by
    by_contra hdep
    have h14 :
        (∃ c : Fin (n + 1) → ℝ,
          0 < ∑ k : Fin (n + 1), (c k) ^ 2 ∧
            ∀ x : ℝ, ∑ k : Fin (n + 1), c k * d k x = 0) ↔
        d ⟨1, Nat.lt_succ_of_le hn1⟩ = 0 := htfae.out 1 4
    exact hd1_ne (h14.mp (exists_sum_sq_pos_eq_zero_iff_not_linearIndependent.mpr hdep))
  have hd_dense : Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d k x)) := by
    by_contra hnot_dense
    have h34 :
        ¬ Dense (Set.range (fun x (k : Fin (n + 1)) ↦ d k x)) ↔
        d ⟨1, Nat.lt_succ_of_le hn1⟩ = 0 := htfae.out 3 4
    exact hd1_ne (h34.mp hnot_dense)
  exact ⟨Γ, d, hΓ_symm, hΓ_bdry, hΓ_cocycle, hΓ_nz, hΓ_ne_bin, hd₀, hd_add, hd_leib,
    hd1_ne, hd_linInd, hd_dense⟩

end DerivationIterates

end Papers.arxiv_1403_3525
