module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2, 2015), https://arxiv.org/abs/1412.5805. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1412_5805.Model

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Basic Properties, Vertex Count Concentration, Special Cases, and Gibbs Formalism

Formalization of Sections 2.1 (Example 2.4), 2.2 (vertex count `f_0(Y)`), 2.3
(special cases: Erdős–Rényi, Linial–Meshulam, Meshulam–Wallach, and Kahle random clique complexes),
and 2.4 (Gibbs formalism) of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015).

## Main declarations

- `Papers.«arxiv-1412.5805».probEvent_eq_bot`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_eq_bot_of_tendsto_zero`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_eq_bot_of_div`: Example 2.4 on the
  probability `(1 - p_0)^n` of the empty complex and its `n → ∞` limits.
- `Papers.«arxiv-1412.5805».expectation`, `Papers.«arxiv-1412.5805».variance`,
  `Papers.«arxiv-1412.5805».probEvent_abs_sub_expectation_ge_le`: expectation, variance, and
  Chebyshev inequality on `SubcomplexSpace r n`.
- `Papers.«arxiv-1412.5805».expectation_faceCount_zero`,
  `Papers.«arxiv-1412.5805».variance_faceCount_zero`,
  `Papers.«arxiv-1412.5805».probEvent_faceCount_zero_concentration`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_faceCount_zero_concentration`: Section 2.2 lemma on
  the mean `\omega = n p_0`, variance `\omega(1 - p_0)`, and Chebyshev concentration of `f_0(Y)`.
- `Papers.«arxiv-1412.5805».erdosRenyiParam`, `Papers.«arxiv-1412.5805».linialMeshulamParam`,
  `Papers.«arxiv-1412.5805».meshulamWallachParam`, `Papers.«arxiv-1412.5805».kahleCliqueParam`:
  Section 2.3 parameter specializations and support/weight characterizations.
- `Papers.«arxiv-1412.5805».gibbsEnergy`, `Papers.«arxiv-1412.5805».gibbsPartition`,
  `Papers.«arxiv-1412.5805».gibbsProb`,
  `Papers.«arxiv-1412.5805».gibbsPartition_eq_one_of_exp_add_exp_eq_one`,
  `Papers.«arxiv-1412.5805».gibbsProb_eq_probWeight_of_exp_add_exp_eq_one`: Section 2.4 Gibbs
  formalism `H_{\beta,\gamma}` and equivalence with `\mathbb{P}_r` when
  `e^{\beta_i} + e^{\gamma_i} = 1`.

## Source correspondence

- `multiparameter2a.tex`:
  - Section 2.1, Example 2.4: `probEvent_eq_bot`,
    `tendsto_probEvent_eq_bot_of_tendsto_zero`, `tendsto_probEvent_eq_bot_of_div`.
  - Section 2.2, Lemma 2.5 (number of vertices of `Y`): `expectation_faceCount_zero`,
    `variance_faceCount_zero`, `probEvent_faceCount_zero_concentration`,
    `tendsto_probEvent_faceCount_zero_concentration`.
  - Section 2.3, Special cases: `probWeight_erdosRenyiParam`, `probWeight_linialMeshulamParam`,
    `probWeight_meshulamWallachParam`, `probWeight_kahleCliqueParam`.
  - Section 2.4, Gibbs formalism: `gibbsEnergy`, `gibbsPartition`, `gibbsProb`,
    `gibbsPartition_eq_one_of_exp_add_exp_eq_one`, `gibbsProb_eq_probWeight_of_exp_add_exp_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5805

open Filter Finset Topology

/-! ### 1. Example 2.4: Empty subcomplex probability and limits -/

section EmptyComplex

private theorem one_sub_mul_le_pow_of_mem_Icc {x : ℝ} (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_mul_le_pow_of_mem_Icc hx1 n
      have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have h2 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1
      have h3 : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
      calc
        1 - ((n + 1 : ℕ) : ℝ) * x = (1 - (n : ℝ) * x) * (1 - x) - (n : ℝ) * x ^ 2 := by
          push_cast; ring
        _ ≤ (1 - x) ^ n * (1 - x) := by linarith
        _ = (1 - x) ^ (n + 1) := (pow_succ (1 - x) n).symm

/-- **Example 2.4**: The probability that `Y` is the empty complex equals
`(1 - p_0)^n`. -/
theorem probEvent_eq_bot (r n : ℕ) (p : Fin (r + 1) → ℝ) :
    probEvent r n p (fun Y ↦ Y = ⊥) = (1 - p 0) ^ n := by
  have heq : probEvent r n p (fun Y ↦ Y = ⊥) =
      probEvent r n p (fun Y ↦ (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y ∧ Y ≤ ⊥) := by
    rw [probEvent_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : Y.1 = ⊥ ↔ (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ⊥ :=
      ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
    by_cases hY : Y.1 = ⊥
    · have hY' : (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ⊥ := hiff.mp hY
      rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n | Y.1 = ⊥} from hY),
        Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ⊥} from hY')]
    · have hY' : ¬ ((⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ⊥) :=
        fun h ↦ hY (hiff.mpr h)
      rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n | Y.1 = ⊥} from hY),
        Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ⊥} from hY')]
  rw [heq, probEvent_Icc_eq le_rfl bot_le]
  · have hf : (∏ i : Fin (r + 1), p i ^ (⊥ : PreAbstractSimplicialComplex (Fin n)).faceCount i) =
        1 := Finset.prod_eq_one fun i _ ↦ by simp [PreAbstractSimplicialComplex.faceCount_bot]
    have he : (∏ i : Fin (r + 1),
        (1 - p i) ^ externalFaceCount (⊥ : PreAbstractSimplicialComplex (Fin n)) i) =
        (1 - p 0) ^ n := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, externalFaceCount_bot, ↓reduceIte,
        Nat.succ_ne_zero, pow_zero, Finset.prod_const_one, mul_one]
    rw [hf, he, one_mul]
  · intro σ hExt _ τ hτσ hτ
    exfalso
    by_cases hc : σ.card ≤ 1
    · have h1 := Finset.card_lt_card hτσ
      have h2 := Finset.card_pos.mpr hτ
      omega
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
      have hss : ({v} : Finset (Fin n)) ⊂ σ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv, fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩
      exact hExt.2.2 {v} hss (Finset.singleton_nonempty v)

/-- If `n * p_0(n) → 0` as `n → ∞`, then `\mathbb{P}_r(Y = \emptyset) → 1`. -/
theorem tendsto_probEvent_eq_bot_of_tendsto_zero (r : ℕ) (p : ℕ → Fin (r + 1) → ℝ)
    (hp : ∀ n, IsProbParam r (p n))
    (h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n 0) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ probEvent r n (p n) (fun Y ↦ Y = ⊥)) atTop (nhds 1) := by
  simp_rw [probEvent_eq_bot]
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) * p n 0) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · exact one_sub_mul_le_pow_of_mem_Icc (hp n 0).2 n
  · exact pow_le_one₀ (sub_nonneg.mpr (hp n 0).2) (sub_le_self 1 (hp n 0).1)

/-- If `p_0(n) = c / n`, then `\mathbb{P}_r(Y = \emptyset) → e^{-c}` as `n → ∞`. -/
theorem tendsto_probEvent_eq_bot_of_div (r : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ probEvent r n (fun _ ↦ c / (n : ℝ)) (fun Y ↦ Y = ⊥))
      atTop (nhds (Real.exp (-c))) := by
  simp_rw [probEvent_eq_bot]
  have hform : (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ n) =
      (fun n : ℕ ↦ (1 + (-c) / (n : ℝ)) ^ n) := by
    ext n; ring
  rw [hform]
  exact Real.tendsto_one_add_div_pow_exp (-c)

end EmptyComplex

/-! ### 2. Expectation, variance, Chebyshev inequality, and vertex count `f_0(Y)` -/

section VertexCount

/-- Expectation `\mathbb{E}[X]` of a real-valued random variable `X` on `Y_r(n; \mathbf{p})`. -/
noncomputable def expectation (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) : ℝ :=
  ∑ Y : SubcomplexSpace r n, probWeight r n p Y.1 * X Y.1

/-- Definitional equation for `expectation`. -/
theorem expectation_def (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) :
    expectation r n p X = ∑ Y : SubcomplexSpace r n, probWeight r n p Y.1 * X Y.1 :=
  rfl

/-- Variance `\mathrm{Var}(X) = \mathbb{E}[(X - \mathbb{E}[X])^2]` on `Y_r(n; \mathbf{p})`. -/
noncomputable def variance (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) : ℝ :=
  expectation r n p (fun Y ↦ (X Y - expectation r n p X) ^ 2)

/-- Definitional equation for `variance`. -/
theorem variance_def (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) :
    variance r n p X = expectation r n p (fun Y ↦ (X Y - expectation r n p X) ^ 2) :=
  rfl

/-- Expectation of a constant random variable equals that constant. -/
theorem expectation_const (r n : ℕ) (p : Fin (r + 1) → ℝ) (c : ℝ) :
    expectation r n p (fun _ ↦ c) = c := by
  rw [expectation_def, ← Finset.sum_mul, sum_probWeight_eq_one, one_mul]

/-- Linearity of `expectation` under addition. -/
theorem expectation_add (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X₁ X₂ : PreAbstractSimplicialComplex (Fin n) → ℝ) :
    expectation r n p (fun Y ↦ X₁ Y + X₂ Y) = expectation r n p X₁ + expectation r n p X₂ := by
  simp only [expectation_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `expectation` under subtraction. -/
theorem expectation_sub (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X₁ X₂ : PreAbstractSimplicialComplex (Fin n) → ℝ) :
    expectation r n p (fun Y ↦ X₁ Y - X₂ Y) = expectation r n p X₁ - expectation r n p X₂ := by
  simp only [expectation_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `expectation` under scalar multiplication on the left. -/
theorem expectation_const_mul (r n : ℕ) (p : Fin (r + 1) → ℝ) (c : ℝ)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) :
    expectation r n p (fun Y ↦ c * X Y) = c * expectation r n p X := by
  rw [expectation_def, expectation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ by ring

/-- Linearity of `expectation` over finite sums. -/
theorem expectation_sum {ι : Type*} (s : Finset ι) (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X : ι → PreAbstractSimplicialComplex (Fin n) → ℝ) :
    expectation r n p (fun Y ↦ ∑ i ∈ s, X i Y) = ∑ i ∈ s, expectation r n p (X i) := by
  simp only [expectation_def, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Standard variance identity `\mathrm{Var}(X) = \mathbb{E}[X^2] - \mathbb{E}[X]^2`. -/
theorem variance_eq_expectation_sq_sub (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) :
    variance r n p X = expectation r n p (fun Y ↦ X Y ^ 2) - expectation r n p X ^ 2 := by
  rw [variance_def]
  have hexp : (fun Y ↦ (X Y - expectation r n p X) ^ 2) =
      (fun Y ↦ X Y ^ 2 - 2 * expectation r n p X * X Y + expectation r n p X ^ 2) := by
    ext Y; ring
  rw [hexp, expectation_add, expectation_sub, expectation_const_mul, expectation_const]
  ring

/-- Chebyshev's inequality `\mathbb{P}_r(|X - \mathbb{E}[X]| \ge a) \le \mathrm{Var}(X) / a^2`. -/
theorem probEvent_abs_sub_expectation_ge_le {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    (X : PreAbstractSimplicialComplex (Fin n) → ℝ) {a : ℝ} (ha : 0 < a) :
    probEvent r n p (fun Y ↦ a ≤ |X Y - expectation r n p X|) ≤ variance r n p X / a ^ 2 := by
  have hmul : a ^ 2 * probEvent r n p (fun Y ↦ a ≤ |X Y - expectation r n p X|) ≤
      variance r n p X := by
    rw [probEvent_def, Finset.mul_sum, variance_def]
    dsimp only [expectation]
    refine Finset.sum_le_sum fun Y _ ↦ ?_
    by_cases hY : a ≤ |X Y.1 - ∑ Z : SubcomplexSpace r n, probWeight r n p Z.1 * X Z.1|
    · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          a ≤ |X Y.1 - ∑ Z : SubcomplexSpace r n, probWeight r n p Z.1 * X Z.1|} from hY)]
      rw [mul_comm (a ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (probWeight_nonneg hp Y.1)
      have hsq : a ^ 2 ≤
          |X Y.1 - ∑ Z : SubcomplexSpace r n, probWeight r n p Z.1 * X Z.1| ^ 2 :=
        pow_le_pow_left₀ ha.le hY 2
      rwa [sq_abs] at hsq
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          a ≤ |X Y.1 - ∑ Z : SubcomplexSpace r n, probWeight r n p Z.1 * X Z.1|} from hY),
        mul_zero]
      exact mul_nonneg (probWeight_nonneg hp Y.1) (sq_nonneg _)
  rw [mul_comm (a ^ 2)] at hmul
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr hmul

/-- Indicator random variable `X_v(Y) \in \{0, 1\}` for vertex `v \in Y`. -/
noncomputable def vertexIndicator {n : ℕ} (v : Fin n)
    (Y : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  let _ := Classical.propDecidable (({v} : Finset (Fin n)) ∈ Y)
  if ({v} : Finset (Fin n)) ∈ Y then 1 else 0

private theorem vertexIndicator_eq_one_of_mem {n : ℕ} {v : Fin n}
    {Y : PreAbstractSimplicialComplex (Fin n)} (hv : ({v} : Finset (Fin n)) ∈ Y) :
    vertexIndicator v Y = 1 :=
  ite_eq_left hv

private theorem vertexIndicator_eq_zero_of_notMem {n : ℕ} {v : Fin n}
    {Y : PreAbstractSimplicialComplex (Fin n)} (hv : ({v} : Finset (Fin n)) ∉ Y) :
    vertexIndicator v Y = 0 :=
  ite_eq_right hv

/-- `f_0(Y) = \sum_{v \in \mathrm{Fin}\, n} X_v(Y)`. -/
theorem faceCount_zero_eq_sum_vertexIndicator {n : ℕ}
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    (Y.faceCount 0 : ℝ) = ∑ v : Fin n, vertexIndicator v Y := by
  classical
  let V : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ Y
  have hcard : Y.faceCount 0 = V.card := by
    rw [PreAbstractSimplicialComplex.faceCount_def]
    have heq : {σ : Finset (Fin n) | σ ∈ Y ∧ σ.card = 1} =
        ((V.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
      ext σ
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_image, V, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨hY, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, hY, rfl⟩
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective]
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ({v} : Finset (Fin n)) ∈ Y
  · rw [ite_eq_left hv, Nat.cast_one, vertexIndicator_eq_one_of_mem hv]
  · rw [ite_eq_right hv, Nat.cast_zero, vertexIndicator_eq_zero_of_notMem hv]

private def vertexSetComplex {n : ℕ} (S : Finset (Fin n)) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := {σ : Finset (Fin n) | ∃ v ∈ S, σ = {v}}
  isRelLowerSet_faces := by
    rintro σ ⟨v, hv, rfl⟩
    refine ⟨Finset.singleton_nonempty v, fun {τ} hτσ hτ ↦ ?_⟩
    cases Finset.subset_singleton_iff.mp hτσ with
    | inl h => exact absurd h hτ.ne_empty
    | inr h => exact ⟨v, hv, h⟩

private theorem vertexSetComplex_le_iff {n : ℕ} (S : Finset (Fin n))
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    vertexSetComplex S ≤ Y ↔ ∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y := by
  refine ⟨fun h v hv ↦ h ⟨v, hv, rfl⟩, fun h σ ⟨v, hv, hσ⟩ ↦ hσ ▸ h v hv⟩

private theorem faceCount_vertexSetComplex {n : ℕ} (S : Finset (Fin n)) (i : ℕ) :
    (vertexSetComplex S).faceCount i = if i = 0 then S.card else 0 := by
  split_ifs with hi
  · subst hi
    rw [PreAbstractSimplicialComplex.faceCount_def]
    have heq : {σ : Finset (Fin n) | σ ∈ vertexSetComplex S ∧ σ.card = 1} =
        ((S.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
      ext σ
      simp only [vertexSetComplex, SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_image]
      exact ⟨fun ⟨⟨v, hv, h⟩, _⟩ ↦ ⟨v, hv, h.symm⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv, h.symm⟩, h ▸ Finset.card_singleton v⟩⟩
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective]
  · rw [PreAbstractSimplicialComplex.faceCount_def]
    have hemp : {σ : Finset (Fin n) | σ ∈ vertexSetComplex S ∧ σ.card = i + 1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun σ ⟨⟨v, _, hσ⟩, hc⟩ ↦ ?_
      rw [hσ, Finset.card_singleton] at hc
      omega
    rw [hemp, Set.ncard_empty]

private theorem probEvent_vertexSetComplex_le (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (S : Finset (Fin n)) :
    probEvent r n p (fun Y ↦ ∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y) = p 0 ^ S.card := by
  have heq : probEvent r n p (fun Y ↦ ∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y) =
      probEvent r n p (fun Y ↦ vertexSetComplex S ≤ Y ∧ Y ≤ ambientSkeleton r n) := by
    rw [probEvent_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hiff : (∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y.1) ↔
        vertexSetComplex S ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n :=
      ⟨fun h ↦ ⟨(vertexSetComplex_le_iff S Y.1).mpr h, Y.2⟩,
        fun ⟨h1, _⟩ ↦ (vertexSetComplex_le_iff S Y.1).mp h1⟩
    by_cases hY : ∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y.1
    · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          ∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y.1} from hY),
        Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          vertexSetComplex S ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from hiff.mp hY)]
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          ∀ v ∈ S, ({v} : Finset (Fin n)) ∈ Y.1} from hY),
        Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          vertexSetComplex S ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from fun h ↦ hY (hiff.mpr h))]
  rw [heq, probEvent_Icc_eq]
  · rw [ambientSkeleton_def]
    have hf : (∏ i : Fin (r + 1), p i ^ (vertexSetComplex S).faceCount i) = p 0 ^ S.card := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, faceCount_vertexSetComplex, ↓reduceIte,
        Nat.succ_ne_zero, pow_zero, Finset.prod_const_one, mul_one]
    have he : (∏ i : Fin (r + 1),
        (1 - p i) ^ externalFaceCount ((⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r) i) =
        1 := Finset.prod_eq_one fun i _ ↦ by
      simp [externalFaceCount_top_skeleton (Nat.le_of_lt_succ i.2)]
    rw [hf, he, mul_one]
  · intro σ ⟨v, _, hσ⟩
    rw [hσ]
    exact mem_ambientSkeleton.mpr ⟨Finset.singleton_nonempty v, by simp⟩
  · exact le_rfl
  · intro σ hExt hc _ _ _
    exact absurd (mem_ambientSkeleton.mpr ⟨hExt.1, hc⟩) hExt.2.1

/-- `\mathbb{E}[X_v] = p_0` for every vertex `v`. -/
theorem expectation_vertexIndicator (r n : ℕ) (p : Fin (r + 1) → ℝ) (v : Fin n) :
    expectation r n p (vertexIndicator v) = p 0 := by
  have h1 : expectation r n p (vertexIndicator v) =
      probEvent r n p (fun Y ↦ ∀ u ∈ ({v} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y) := by
    rw [expectation_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hv : ({v} : Finset (Fin n)) ∈ Y.1
    · have hv' : ∀ u ∈ ({v} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1 := by
        simpa using hv
      rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
        ∀ u ∈ ({v} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1} from hv'),
        vertexIndicator_eq_one_of_mem hv, mul_one]
    · have hv' : ¬ ∀ u ∈ ({v} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1 := by
        simpa using hv
      rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
        ∀ u ∈ ({v} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1} from hv'),
        vertexIndicator_eq_zero_of_notMem hv, mul_zero]
  rw [h1, probEvent_vertexSetComplex_le, Finset.card_singleton, pow_one]

/-- `\mathbb{E}[X_v X_w] = p_0^2` for `v ≠ w`, and `\mathbb{E}[X_v X_w] = p_0` for `v = w`. -/
theorem expectation_vertexIndicator_mul (r n : ℕ) (p : Fin (r + 1) → ℝ) (v w : Fin n) :
    expectation r n p (fun Y ↦ vertexIndicator v Y * vertexIndicator w Y) =
      if v = w then p 0 else p 0 ^ 2 := by
  have h1 : expectation r n p (fun Y ↦ vertexIndicator v Y * vertexIndicator w Y) =
      probEvent r n p (fun Y ↦ ∀ u ∈ ({v, w} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y) := by
    rw [expectation_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hvw : ({v} : Finset (Fin n)) ∈ Y.1 ∧ ({w} : Finset (Fin n)) ∈ Y.1
    · have hvw' : ∀ u ∈ ({v, w} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hvw.1
        · exact (Finset.mem_singleton.mp hu') ▸ hvw.2
      rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
        ∀ u ∈ ({v, w} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1} from hvw'),
        vertexIndicator_eq_one_of_mem hvw.1, vertexIndicator_eq_one_of_mem hvw.2, mul_one, mul_one]
    · have hvw' : ¬ ∀ u ∈ ({v, w} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1 := by
        intro hall
        exact hvw ⟨hall v (Finset.mem_insert_self v _),
          hall w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩
      rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
        ∀ u ∈ ({v, w} : Finset (Fin n)), ({u} : Finset (Fin n)) ∈ Y.1} from hvw')]
      by_cases hv : ({v} : Finset (Fin n)) ∈ Y.1
      · have hw : ({w} : Finset (Fin n)) ∉ Y.1 := fun hw ↦ hvw ⟨hv, hw⟩
        rw [vertexIndicator_eq_zero_of_notMem hw, mul_zero, mul_zero]
      · rw [vertexIndicator_eq_zero_of_notMem hv, zero_mul, mul_zero]
  rw [h1, probEvent_vertexSetComplex_le]
  split_ifs with hvw
  · subst hvw; simp
  · rw [Finset.card_pair hvw]

/-- **Section 2.2**: The expected number of vertices of `Y` is `\mathbb{E}[f_0(Y)] = n p_0`. -/
theorem expectation_faceCount_zero (r n : ℕ) (p : Fin (r + 1) → ℝ) :
    expectation r n p (fun Y ↦ (Y.faceCount 0 : ℝ)) = (n : ℝ) * p 0 := by
  simp_rw [faceCount_zero_eq_sum_vertexIndicator]
  rw [expectation_sum]
  simp [expectation_vertexIndicator]

/-- **Section 2.2**: The variance of `f_0(Y)` is `\mathrm{Var}(f_0(Y)) = n p_0 (1 - p_0)`. -/
theorem variance_faceCount_zero (r n : ℕ) (p : Fin (r + 1) → ℝ) :
    variance r n p (fun Y ↦ (Y.faceCount 0 : ℝ)) = (n : ℝ) * p 0 * (1 - p 0) := by
  rw [variance_eq_expectation_sq_sub, expectation_faceCount_zero]
  have hsq : expectation r n p (fun Y ↦ ((Y.faceCount 0 : ℝ)) ^ 2) =
      ∑ v : Fin n, ∑ w : Fin n,
        expectation r n p (fun Y ↦ vertexIndicator v Y * vertexIndicator w Y) := by
    have hexp : (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ ((Y.faceCount 0 : ℝ)) ^ 2) =
        fun Y ↦ ∑ v : Fin n, ∑ w : Fin n, vertexIndicator v Y * vertexIndicator w Y := by
      ext Y
      rw [faceCount_zero_eq_sum_vertexIndicator, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hexp, expectation_sum]
    refine Finset.sum_congr rfl fun v _ ↦ expectation_sum Finset.univ r n p _
  rw [hsq]
  simp_rw [expectation_vertexIndicator_mul]
  have hinner : ∀ v : Fin n,
      (∑ w : Fin n, if v = w then p 0 else p 0 ^ 2) =
        p 0 + ((n : ℝ) - 1) * p 0 ^ 2 := by
    intro v
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), ite_eq_left rfl]
    have herase : ∀ w ∈ Finset.univ.erase v, (if v = w then p 0 else p 0 ^ 2) = p 0 ^ 2 := by
      intro w hw
      exact ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hw))
    rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_fin, nsmul_eq_mul]
    cases n with
    | zero => exact Fin.elim0 v
    | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Section 2.2 (Lemma on `f_0(Y)`)**: For `\omega = n p_0 > 0` and
`\delta = \omega^{-1/2 + \epsilon}`,
`\mathbb{P}_r((1 - \delta)\omega \le f_0(Y) \le (1 + \delta)\omega) \ge 1 - \omega^{-2\epsilon}`. -/
theorem probEvent_faceCount_zero_concentration {r n : ℕ} {p : Fin (r + 1) → ℝ}
    (hp : IsProbParam r p) (ε : ℝ) (hω : 0 < (n : ℝ) * p 0) :
    let ω := (n : ℝ) * p 0
    let δ := ω ^ (-(1 / 2 : ℝ) + ε)
    1 - ω ^ (-2 * ε) ≤
      probEvent r n p (fun Y ↦ (1 - δ) * ω ≤ (Y.faceCount 0 : ℝ) ∧
        (Y.faceCount 0 : ℝ) ≤ (1 + δ) * ω) := by
  intro ω δ
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hω _
  have ha_pos : 0 < δ * ω := mul_pos hδ_pos hω
  have hcheb := probEvent_abs_sub_expectation_ge_le (n := n) hp
    (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ (Y.faceCount 0 : ℝ)) ha_pos
  rw [expectation_faceCount_zero, variance_faceCount_zero] at hcheb
  have hvar_le : ω * (1 - p 0) / (δ * ω) ^ 2 ≤ ω ^ (-2 * ε) := by
    have h1 : ω * (1 - p 0) ≤ ω := mul_le_of_le_one_right hω.le (sub_le_self 1 (hp 0).1)
    have h2 : ω * (1 - p 0) / (δ * ω) ^ 2 ≤ ω / (δ * ω) ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg _)
    have h3 : ω / (δ * ω) ^ 2 = ω ^ (-2 * ε) := by
      have hδ_sq : δ ^ 2 = ω ^ (-1 + 2 * ε) := by
        dsimp only [δ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hω.le]
        congr 1; ring
      have hω1 : ω = ω ^ (1 : ℝ) := (Real.rpow_one ω).symm
      calc
        ω / (δ * ω) ^ 2 = ω / (δ ^ 2 * (ω * ω)) := by ring
        _ = 1 / (δ ^ 2 * ω) := by field_simp [hω.ne']
        _ = (δ ^ 2 * ω)⁻¹ := one_div _
        _ = (ω ^ (-1 + 2 * ε) * ω ^ (1 : ℝ))⁻¹ := by rw [hδ_sq, ← hω1]
        _ = (ω ^ ((-1 + 2 * ε) + 1))⁻¹ := by rw [← Real.rpow_add hω]
        _ = (ω ^ (2 * ε))⁻¹ := by congr 2; ring
        _ = ω ^ (-(2 * ε)) := (Real.rpow_neg hω.le (2 * ε)).symm
        _ = ω ^ (-2 * ε) := by rw [neg_mul]
    exact h2.trans (le_of_eq h3)
  have hnot_le : probEvent r n p (fun Y ↦ ¬ ((1 - δ) * ω ≤ (Y.faceCount 0 : ℝ) ∧
      (Y.faceCount 0 : ℝ) ≤ (1 + δ) * ω)) ≤
      probEvent r n p (fun Y ↦ δ * ω ≤ |(Y.faceCount 0 : ℝ) - ω|) := by
    refine probEvent_mono hp fun Y _ hY ↦ ?_
    rw [le_abs]
    by_cases hlow : (1 - δ) * ω ≤ (Y.faceCount 0 : ℝ)
    · have hhigh : ¬ (Y.faceCount 0 : ℝ) ≤ (1 + δ) * ω := fun h ↦ hY ⟨hlow, h⟩
      left; linarith
    · right; linarith
  have hcomp := probEvent_not r n p (fun Y ↦ (1 - δ) * ω ≤ (Y.faceCount 0 : ℝ) ∧
    (Y.faceCount 0 : ℝ) ≤ (1 + δ) * ω)
  linarith [hnot_le.trans (hcheb.trans hvar_le)]

/-- Asymptotic form of the Section 2.2 lemma: if `\omega_n = n p_0(n) → +\infty`, then
`f_0(Y)` is concentrated in `[(1 - \delta_n)\omega_n, (1 + \delta_n)\omega_n]` a.a.s. -/
theorem tendsto_probEvent_faceCount_zero_concentration (r : ℕ) (p : ℕ → Fin (r + 1) → ℝ)
    (hp : ∀ n, IsProbParam r (p n)) {ε : ℝ} (hε0 : 0 < ε)
    (hω_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n 0) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      let ω := (n : ℝ) * p n 0
      let δ := ω ^ (-(1 / 2 : ℝ) + ε)
      probEvent r n (p n) (fun Y ↦ (1 - δ) * ω ≤ (Y.faceCount 0 : ℝ) ∧
        (Y.faceCount 0 : ℝ) ≤ (1 + δ) * ω)) atTop (nhds 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) * p n 0) ^ (-2 * ε)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ε)).comp hω_top).congr fun n ↦ by
      dsimp; rw [neg_mul]
  have hlow : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) * p n 0) ^ (-2 * ε)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦ probEvent_le_one (hp n) _)
  filter_upwards [hω_top.eventually (eventually_gt_atTop 0)] with n hω
  exact probEvent_faceCount_zero_concentration (hp n) ε hω

end VertexCount

/-! ### 3. Section 2.3: Classical special cases -/

section SpecialCases

/-- Erdős–Rényi random graph parameters `r = 1`, `\mathbf{p} = (1, p)`. -/
def erdosRenyiParam (p : ℝ) : Fin 2 → ℝ := ![1, p]

/-- Linial–Meshulam random 2-complex parameters `r = 2`, `\mathbf{p} = (1, 1, p)`. -/
def linialMeshulamParam (p : ℝ) : Fin 3 → ℝ := ![1, 1, p]

/-- Meshulam–Wallach random `r`-complex parameters `\mathbf{p} = (1, \dots, 1, p)`. -/
def meshulamWallachParam (r : ℕ) (p : ℝ) : Fin (r + 1) → ℝ :=
  fun i ↦ if i.val < r then 1 else p

/-- Kahle random clique complex parameters `r = n - 1`, `\mathbf{p} = (1, p, 1, \dots, 1)`
on `n = m + 1` vertices. -/
def kahleCliqueParam (m : ℕ) (p : ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ if i.val = 1 then p else 1

/-- **Section 2.3 (Erdős–Rényi)**: For `r = 1` and `\mathbf{p} = (1, p)`, `\mathbb{P}_1(Y)` is
supported on spanning graphs (`f_0(Y) = n`), where it equals
`p^{f_1(Y)}(1 - p)^{\binom{n}{2} - f_1(Y)}`. -/
theorem probWeight_erdosRenyiParam (n : ℕ) (p : ℝ) (Y : PreAbstractSimplicialComplex (Fin n)) :
    probWeight 1 n (erdosRenyiParam p) Y =
      if Y.faceCount 0 = n then p ^ Y.faceCount 1 * (1 - p) ^ (n.choose 2 - Y.faceCount 1)
      else 0 := by
  have he0_iff : externalFaceCount Y 0 = 0 ↔ Y.faceCount 0 = n := by
    have h := externalFaceCount_zero_add_faceCount_zero Y
    omega
  rw [probWeight_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [erdosRenyiParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, one_pow, one_mul, sub_self]
  split_ifs with hf0
  · have he0 : externalFaceCount Y 0 = 0 := he0_iff.mpr hf0
    have he1 : externalFaceCount Y 1 = n.choose 2 - Y.faceCount 1 := by
      have hg : boundaryInCount Y 1 = n.choose 2 := by
        rw [boundaryInCount_def]
        have heq : {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card = 2 ∧
            ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y} =
            ((Finset.univ : Finset (Fin n)).powersetCard 2 : Set (Finset (Fin n))) := by
          ext σ
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          refine ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc, ?_⟩⟩
          intro τ hτσ hτ
          have h1 : τ.card < 2 := hc ▸ Finset.card_lt_card hτσ
          have h2 : 1 ≤ τ.card := Finset.card_pos.mpr hτ
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm (by omega) h2)
          have hall : ∀ u : Fin n, ({u} : Finset (Fin n)) ∈ Y := by
            classical
            by_contra hnot
            push Not at hnot
            obtain ⟨u, hu⟩ := hnot
            let V : Finset (Fin n) := Finset.univ.filter fun w ↦ ({w} : Finset (Fin n)) ∈ Y
            have hVcard : Y.faceCount 0 = V.card := by
              rw [PreAbstractSimplicialComplex.faceCount_def]
              have heqV : {ρ : Finset (Fin n) | ρ ∈ Y ∧ ρ.card = 1} =
                  ((V.image fun w ↦ ({w} : Finset (Fin n))) : Set (Finset (Fin n))) := by
                ext ρ
                simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_image, V,
                  Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun ⟨hY, hcρ⟩ ↦ ?_, fun ⟨w, hw, h⟩ ↦ h ▸ ⟨hw, Finset.card_singleton w⟩⟩
                obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcρ
                exact ⟨w, hY, rfl⟩
              rw [heqV, Set.ncard_coe_finset,
                Finset.card_image_of_injective _ Finset.singleton_injective]
            have hsub : V ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hVuniv ↦ by
              have : u ∈ V := hVuniv ▸ Finset.mem_univ u
              simp [V, hu] at this
            have hlt_univ : V.card < n := by
              simpa using Finset.card_lt_card hsub
            omega
          exact hall v
        rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_fin]
      have hpart := boundaryInCount_eq_faceCount_add_externalFaceCount Y 1
      omega
    rw [he0, pow_zero, one_mul, he1]
  · have he0 : externalFaceCount Y 0 ≠ 0 := fun h ↦ hf0 (he0_iff.mp h)
    rw [zero_pow he0, zero_mul, mul_zero]

/-- **Section 2.3 (Meshulam–Wallach)**: For `\mathbf{p} = (1, \dots, 1, p)`, `\mathbb{P}_r(Y)`
is supported on complexes with complete `(r - 1)`-skeleton (`e_i(Y) = 0` for all `i < r`), where
it equals `p^{f_r(Y)} (1 - p)^{\binom{n}{r + 1} - f_r(Y)}`. -/
theorem probWeight_meshulamWallachParam (r n : ℕ) (p : ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    probWeight r n (meshulamWallachParam r p) Y =
      if ∀ i : Fin (r + 1), i.val < r → externalFaceCount Y i = 0 then
        p ^ Y.faceCount r * (1 - p) ^ (n.choose (r + 1) - Y.faceCount r)
      else 0 := by
  rw [probWeight_def]
  have hf_prod : (∏ i : Fin (r + 1), meshulamWallachParam r p i ^ Y.faceCount i) =
      p ^ Y.faceCount r := by
    rw [Fin.prod_univ_castSucc]
    have hcast : (∏ i : Fin r, meshulamWallachParam r p i.castSucc ^ Y.faceCount i.castSucc) =
        1 := Finset.prod_eq_one fun i _ ↦ by
      simp [meshulamWallachParam, i.2]
    rw [hcast, one_mul]
    simp [meshulamWallachParam]
  rw [hf_prod]
  split_ifs with hExt
  · have he_prod : (∏ i : Fin (r + 1),
        (1 - meshulamWallachParam r p i) ^ externalFaceCount Y i) =
        (1 - p) ^ (n.choose (r + 1) - Y.faceCount r) := by
      rw [Fin.prod_univ_castSucc]
      have hcast : (∏ i : Fin r,
          (1 - meshulamWallachParam r p i.castSucc) ^ externalFaceCount Y i.castSucc) =
          1 := Finset.prod_eq_one fun i _ ↦ by
        rw [hExt i.castSucc i.2]
        simp [meshulamWallachParam, i.2]
      rw [hcast, one_mul]
      simp only [meshulamWallachParam, Fin.val_last, lt_self_iff_false, ↓reduceIte]
      have her : externalFaceCount Y r = n.choose (r + 1) - Y.faceCount r := by
        have hg : boundaryInCount Y r = n.choose (r + 1) := by
          rw [boundaryInCount_def]
          have heq : {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card = r + 1 ∧
              ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y} =
              ((Finset.univ : Finset (Fin n)).powersetCard (r + 1) : Set (Finset (Fin n))) := by
            ext σ
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
              Finset.subset_univ, true_and]
            refine ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc, ?_⟩⟩
            have hall : ∀ (k : ℕ), k < r → ∀ (ρ : Finset (Fin n)),
                ρ.Nonempty → ρ.card = k + 1 → ρ ∈ Y := by
              intro k
              induction k using Nat.strong_induction_on with
              | ind k ih =>
                  intro hk ρ hρ hcρ
                  by_contra hnot
                  have h0 := hExt ⟨k, Nat.lt_succ_of_lt hk⟩ hk
                  simp only at h0
                  have hmem : ρ ∈ {τ : Finset (Fin n) | IsExternalFace Y τ ∧ τ.card = k + 1} := by
                    refine ⟨⟨hρ, hnot, fun τ hτρ hτ ↦ ?_⟩, hcρ⟩
                    have hlt : τ.card < k + 1 := hcρ ▸ Finset.card_lt_card hτρ
                    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ
                    have hτk : τ.card - 1 < k := by omega
                    have hτ_eq : τ.card = τ.card - 1 + 1 := by omega
                    exact ih (τ.card - 1) hτk (hτk.trans hk) τ hτ hτ_eq
                  have hpos : 0 < externalFaceCount Y k := by
                    rw [externalFaceCount_def]
                    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨ρ, hmem⟩
                  omega
            intro τ hτσ hτ
            have hlt : τ.card < r + 1 := hc ▸ Finset.card_lt_card hτσ
            have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ
            exact hall (τ.card - 1) (by omega) τ hτ (by omega)
          rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_fin]
        have hpart := boundaryInCount_eq_faceCount_add_externalFaceCount Y r
        omega
      rw [her]
    rw [he_prod]
  · push Not at hExt
    obtain ⟨i, hir, hne⟩ := hExt
    have h0 : (∏ j : Fin (r + 1), (1 - meshulamWallachParam r p j) ^ externalFaceCount Y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [meshulamWallachParam, hir, zero_pow hne])
    rw [h0, mul_zero]

/-- **Section 2.3 (Linial–Meshulam)**: For `r = 2` and `\mathbf{p} = (1, 1, p)`, `\mathbb{P}_2(Y)`
is supported on complexes with complete 1-skeleton (`e_0(Y) = e_1(Y) = 0`), where it equals
`p^{f_2(Y)} (1 - p)^{\binom{n}{3} - f_2(Y)}`. -/
theorem probWeight_linialMeshulamParam (n : ℕ) (p : ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    probWeight 2 n (linialMeshulamParam p) Y =
      if externalFaceCount Y 0 = 0 ∧ externalFaceCount Y 1 = 0 then
        p ^ Y.faceCount 2 * (1 - p) ^ (n.choose 3 - Y.faceCount 2)
      else 0 := by
  have hparam : linialMeshulamParam p = meshulamWallachParam 2 p := by
    ext i; fin_cases i <;> rfl
  rw [hparam, probWeight_meshulamWallachParam]
  have hiff : (∀ i : Fin 3, i.val < 2 → externalFaceCount Y i = 0) ↔
      externalFaceCount Y 0 = 0 ∧ externalFaceCount Y 1 = 0 := by
    refine ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
    fin_cases i <;> simp_all
  by_cases h : externalFaceCount Y 0 = 0 ∧ externalFaceCount Y 1 = 0
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

/-- **Section 2.3 (Kahle clique complexes)**: For `n = m + 1`, `r = m`, and
`\mathbf{p} = (1, p, 1, \dots, 1)`, `\mathbb{P}_m(Y)` is supported on complexes with
`e_i(Y) = 0` for all `i \ne 1` (i.e. spanning clique complexes), where it equals
`p^{f_1(Y)} (1 - p)^{\binom{m + 1}{2} - f_1(Y)}`. -/
theorem probWeight_kahleCliqueParam (m : ℕ) (p : ℝ)
    (Y : PreAbstractSimplicialComplex (Fin (m + 1))) :
    probWeight m (m + 1) (kahleCliqueParam m p) Y =
      if ∀ i : Fin (m + 1), i.val ≠ 1 → externalFaceCount Y i = 0 then
        p ^ Y.faceCount 1 * (1 - p) ^ ((m + 1).choose 2 - Y.faceCount 1)
      else 0 := by
  rw [probWeight_def]
  have hf_prod : (∏ i : Fin (m + 1), kahleCliqueParam m p i ^ Y.faceCount i) =
      if 1 < m + 1 then p ^ Y.faceCount 1 else 1 := by
    split_ifs with h1
    · rw [Finset.prod_eq_single ⟨1, h1⟩]
      · simp [kahleCliqueParam]
      · intro i _ hne
        have hiv : i.val ≠ 1 := fun h ↦ hne (Fin.ext h)
        simp [kahleCliqueParam, hiv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      have hiv : i.val ≠ 1 := by omega
      simp [kahleCliqueParam, hiv]
  split_ifs with hExt
  · by_cases h1 : 1 < m + 1
    · rw [hf_prod, ite_eq_left h1]
      have he_prod : (∏ i : Fin (m + 1),
          (1 - kahleCliqueParam m p i) ^ externalFaceCount Y i) =
          (1 - p) ^ ((m + 1).choose 2 - Y.faceCount 1) := by
        rw [Finset.prod_eq_single ⟨1, h1⟩]
        · simp only [kahleCliqueParam, ↓reduceIte]
          have he1 : externalFaceCount Y 1 = (m + 1).choose 2 - Y.faceCount 1 := by
            have he0 : externalFaceCount Y 0 = 0 := hExt ⟨0, by omega⟩ (by simp)
            have hg : boundaryInCount Y 1 = (m + 1).choose 2 := by
              rw [boundaryInCount_def]
              have heq : {σ : Finset (Fin (m + 1)) | σ.Nonempty ∧ σ.card = 2 ∧
                  ∀ τ : Finset (Fin (m + 1)), τ ⊂ σ → τ.Nonempty → τ ∈ Y} =
                  ((Finset.univ : Finset (Fin (m + 1))).powersetCard 2 :
                    Set (Finset (Fin (m + 1)))) := by
                ext σ
                simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
                  Finset.subset_univ, true_and]
                refine ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc, ?_⟩⟩
                intro τ hτσ hτ
                have hlt : τ.card < 2 := hc ▸ Finset.card_lt_card hτσ
                have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ
                obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm (by omega) hpos)
                by_contra hnot
                have hmem : ({v} : Finset (Fin (m + 1))) ∈
                    {ρ : Finset (Fin (m + 1)) | IsExternalFace Y ρ ∧ ρ.card = 1} := by
                  refine ⟨⟨Finset.singleton_nonempty v, hnot, fun ρ hρv hρ ↦ ?_⟩,
                    Finset.card_singleton v⟩
                  have hlt' : ρ.card < 1 := Finset.card_lt_card hρv
                  have hpos' : 1 ≤ ρ.card := Finset.card_pos.mpr hρ
                  omega
                have hpos0 : 0 < externalFaceCount Y 0 := by
                  rw [externalFaceCount_def]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨{v}, hmem⟩
                omega
              rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_fin]
            have hpart := boundaryInCount_eq_faceCount_add_externalFaceCount Y 1
            omega
          rw [he1]
        · intro i _ hne
          have hiv : i.val ≠ 1 := fun h ↦ hne (Fin.ext h)
          rw [hExt i hiv]
          simp [kahleCliqueParam, hiv]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [he_prod]
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [hf_prod, ite_eq_right h1]
      have hf1 : Y.faceCount 1 = 0 := by
        rw [PreAbstractSimplicialComplex.faceCount_def]
        have hemp : {σ : Finset (Fin 1) | σ ∈ Y ∧ σ.card = 2} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun σ ⟨_, hc⟩ ↦ ?_
          have hle := σ.card_le_univ
          simp at hle
          omega
        rw [hemp, Set.ncard_empty]
      rw [hf1]
      simp only [pow_zero, one_mul]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hiv : i.val ≠ 1 := by omega
      rw [hExt i hiv]
      simp [kahleCliqueParam]
  · push Not at hExt
    obtain ⟨i, hiv, hne⟩ := hExt
    have h0 : (∏ j : Fin (m + 1),
        (1 - kahleCliqueParam m p j) ^ externalFaceCount Y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [kahleCliqueParam, hiv, zero_pow hne])
    rw [h0, mul_zero]

end SpecialCases

/-! ### 4. Section 2.4: Gibbs formalism -/

section GibbsFormalism

/-- Gibbs energy function
`H_{\beta,\gamma}(Y) = \sum_{i=0}^r (\beta_i f_i(Y) + \gamma_i e_i(Y))`. -/
noncomputable def gibbsEnergy (r n : ℕ) (β γ : Fin (r + 1) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  ∑ i : Fin (r + 1), (β i * Y.faceCount i + γ i * externalFaceCount Y i)

/-- Definitional equation for `gibbsEnergy`. -/
theorem gibbsEnergy_def (r n : ℕ) (β γ : Fin (r + 1) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    gibbsEnergy r n β γ Y =
      ∑ i : Fin (r + 1), (β i * Y.faceCount i + γ i * externalFaceCount Y i) :=
  rfl

/-- Partition function
`Z_{\beta,\gamma} = \sum_{Y \subset \Delta_n^{(r)}} e^{H_{\beta,\gamma}(Y)}`. -/
noncomputable def gibbsPartition (r n : ℕ) (β γ : Fin (r + 1) → ℝ) : ℝ :=
  ∑ Y : SubcomplexSpace r n, Real.exp (gibbsEnergy r n β γ Y.1)

/-- Definitional equation for `gibbsPartition`. -/
theorem gibbsPartition_def (r n : ℕ) (β γ : Fin (r + 1) → ℝ) :
    gibbsPartition r n β γ = ∑ Y : SubcomplexSpace r n, Real.exp (gibbsEnergy r n β γ Y.1) :=
  rfl

/-- Gibbs probability
`\mathbb{P}_{\beta,\gamma}(Y) = Z_{\beta,\gamma}^{-1} e^{H_{\beta,\gamma}(Y)}`. -/
noncomputable def gibbsProb (r n : ℕ) (β γ : Fin (r + 1) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  Real.exp (gibbsEnergy r n β γ Y) / gibbsPartition r n β γ

/-- Definitional equation for `gibbsProb`. -/
theorem gibbsProb_def (r n : ℕ) (β γ : Fin (r + 1) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    gibbsProb r n β γ Y = Real.exp (gibbsEnergy r n β γ Y) / gibbsPartition r n β γ :=
  rfl

/-- Under `e^{\beta_i} + e^{\gamma_i} = 1`, `p_i = e^{\beta_i}` defines valid probability
parameters in `[0, 1]`. -/
theorem isProbParam_exp_of_exp_add_exp_eq_one {r : ℕ} {β γ : Fin (r + 1) → ℝ}
    (h : ∀ i : Fin (r + 1), Real.exp (β i) + Real.exp (γ i) = 1) :
    IsProbParam r (fun i ↦ Real.exp (β i)) := by
  intro i
  refine ⟨(Real.exp_pos (β i)).le, ?_⟩
  linarith [h i, Real.exp_pos (γ i)]

/-- Under `e^{\beta_i} + e^{\gamma_i} = 1`, `e^{H_{\beta,\gamma}(Y)} = \mathbb{P}_r(Y)` with
`p_i = e^{\beta_i}`. -/
theorem exp_gibbsEnergy_eq_probWeight {r n : ℕ} {β γ : Fin (r + 1) → ℝ}
    (h : ∀ i : Fin (r + 1), Real.exp (β i) + Real.exp (γ i) = 1)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    Real.exp (gibbsEnergy r n β γ Y) = probWeight r n (fun i ↦ Real.exp (β i)) Y := by
  rw [gibbsEnergy_def, probWeight_def, Real.exp_sum]
  simp only [Real.exp_add, Finset.prod_mul_distrib]
  refine congr_arg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  · rw [mul_comm (β i), Real.exp_nat_mul]
  · have hγ : Real.exp (γ i) = 1 - Real.exp (β i) := by linarith [h i]
    rw [mul_comm (γ i), Real.exp_nat_mul, hγ]

/-- **Section 2.4**: When `e^{\beta_i} + e^{\gamma_i} = 1` for `i = 0, \dots, r`, the partition
function equals `Z_{\beta,\gamma} = 1`. -/
theorem gibbsPartition_eq_one_of_exp_add_exp_eq_one {r n : ℕ} {β γ : Fin (r + 1) → ℝ}
    (h : ∀ i : Fin (r + 1), Real.exp (β i) + Real.exp (γ i) = 1) :
    gibbsPartition r n β γ = 1 := by
  rw [gibbsPartition_def]
  simp_rw [exp_gibbsEnergy_eq_probWeight h]
  exact sum_probWeight_eq_one r n _

/-- **Section 2.4**: When `e^{\beta_i} + e^{\gamma_i} = 1`, the Gibbs measure
`\mathbb{P}_{\beta,\gamma}` coincides with `\mathbb{P}_r` for `p_i = e^{\beta_i}`. -/
theorem gibbsProb_eq_probWeight_of_exp_add_exp_eq_one {r n : ℕ} {β γ : Fin (r + 1) → ℝ}
    (h : ∀ i : Fin (r + 1), Real.exp (β i) + Real.exp (γ i) = 1)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    gibbsProb r n β γ Y = probWeight r n (fun i ↦ Real.exp (β i)) Y := by
  rw [gibbsProb_def, gibbsPartition_eq_one_of_exp_add_exp_eq_one h, div_one,
    exp_gibbsEnergy_eq_probWeight h]

end GibbsFormalism

end Papers.arxiv_1412_5805
