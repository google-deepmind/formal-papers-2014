module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "Low Rank Matrix
   Approximation in Linear Time", arXiv:1410.8802, https://arxiv.org/abs/1410.8802. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1410_8802.Defs

import Cslib.Probability.PMF
import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1410_8802.JohnEllipsoid

/-!
# The Sampling Lemma (`arXiv:1410.8802`, Section 3)

This module formalizes Section 3 and Lemma 3.1 (`\lemlab{r:sample}`) of Sariel Har-Peled's
*"Low Rank Matrix Approximation in Linear Time"* (`arXiv:1410.8802`):

* **Uniform sampling without replacement** (`uniformSubsetPMF`): picks a subset of `Fin n` of
  size `min m n` uniformly among all subsets of that size.
* **Closest points selection** (`closestPoints`): selects the `min m n` points of `P` minimizing
  squared Euclidean distance to a flat `F`.
* **Combinatorial comparison lemmas**: elementary pure-`ℕ` double-counting proofs of the
  hypergeometric tail bound (when `|B| ≤ n / 8`, fewer than half of the sample hits `B` except
  with probability `≤ 2^(-m / 2)`) and the theorem that uniform sampling without replacement beats
  i.i.d. uniform sampling on antitone failure events (`ε`-net failure).
* **Lemma 3.1 (`sampling_lemma`, `\lemlab{r:sample}`):** for a uniform sample `R` without
  replacement of size `min n (samplingSize k δ)` (`samplingSize k δ = O(k^2 log(k / δ))`),
  `F = span(R)`, and `Q = closestPoints P F (3 * n / 4)`, we have
  `priceOn P Q F ≤ 96 * k^2 * optPrice P k` with probability at least `1 - δ`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_8802

open scoped BigOperators RealInnerProductSpace ENNReal

/-! ### Uniform sampling without replacement and closest points -/

section SubsetSampling

/-- Uniform distribution over all `m`-element subsets of `Fin n` (sampling without replacement,
Section 3). When `n < m`, returns the deterministic full set `Finset.univ`. -/
noncomputable def uniformSubsetPMF (n m : ℕ) : PMF (Finset (Fin n)) :=
  if hmn : m ≤ n then
    Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard m) (by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hmn)
  else PMF.pure Finset.univ

/-- Every subset `R` in the support of `uniformSubsetPMF n m` has cardinality `min m n`. -/
theorem card_eq_min_of_mem_support_uniformSubsetPMF {n m : ℕ} {R : Finset (Fin n)}
    (hR : R ∈ (uniformSubsetPMF n m).support) :
    R.card = min m n := by
  by_cases hmn : m ≤ n
  · simp only [uniformSubsetPMF, hmn, ↓reduceDIte, PMF.mem_support_iff,
      Cslib.Probability.PMF.uniformOfFinset_apply] at hR
    split_ifs at hR with hmem
    · rw [(Finset.mem_powersetCard.1 hmem).2, min_eq_left hmn]
    · exact absurd rfl hR
  · simp only [uniformSubsetPMF, hmn, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hR
    rw [hR, Finset.card_univ, Fintype.card_fin, min_eq_right (le_of_not_ge hmn)]

/-- Every subset `R` in the support of `uniformSubsetPMF n m` has cardinality at most `m`. -/
theorem card_le_of_mem_support_uniformSubsetPMF {n m : ℕ} {R : Finset (Fin n)}
    (hR : R ∈ (uniformSubsetPMF n m).support) :
    R.card ≤ m :=
  (card_eq_min_of_mem_support_uniformSubsetPMF hR).le.trans (min_le_left m n)

/-- Total order relation on `Fin n` sorting indices by squared distance to `F` (breaking ties by
index value). -/
private def distOrder {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (i j : Fin n) : Prop :=
  distSqToFlat (P i) F < distSqToFlat (P j) F ∨
    (distSqToFlat (P i) F = distSqToFlat (P j) F ∧ i.1 ≤ j.1)

private theorem distOrder_trans {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsTrans (Fin n) (distOrder P F) :=
  ⟨fun _ _ _ h1 h2 ↦ by
    rcases h1 with h1 | ⟨he1, hi1⟩ <;> rcases h2 with h2 | ⟨he2, hi2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans hi1 hi2⟩⟩

private theorem distOrder_antisymm {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Std.Antisymm (distOrder P F) :=
  ⟨fun i j h1 h2 ↦ by
    rcases h1 with h1 | ⟨he1, hi1⟩ <;> rcases h2 with h2 | ⟨he2, hi2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (he2 ▸ lt_irrefl _)
    · exact absurd h2 (he1 ▸ lt_irrefl _)
    · exact Fin.ext (le_antisymm hi1 hi2)⟩

private theorem distOrder_total {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Std.Total (distOrder P F) :=
  ⟨fun i j ↦ by
    rcases lt_trichotomy (distSqToFlat (P i) F) (distSqToFlat (P j) F) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i.1 j.1 with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)⟩

private theorem distSqToFlat_le_of_distOrder {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {i j : Fin n} (h : distOrder P F i j) :
    distSqToFlat (P i) F ≤ distSqToFlat (P j) F := by
  rcases h with h | ⟨he, _⟩
  · exact h.le
  · exact he.le

/-- The set of `min m n` points of `P` closest to the flat `F` (breaking ties by index). -/
noncomputable def closestPoints {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Finset (Fin n) := by
  classical
  have : IsTrans (Fin n) (distOrder P F) := distOrder_trans P F
  have : Std.Antisymm (distOrder P F) := distOrder_antisymm P F
  have : Std.Total (distOrder P F) := distOrder_total P F
  exact ((Finset.univ : Finset (Fin n)).sort (distOrder P F) |>.take m).toFinset

/-- `closestPoints P F m` has cardinality `min m n`. -/
theorem card_closestPoints {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    (closestPoints P F m).card = min m n := by
  classical
  have : IsTrans (Fin n) (distOrder P F) := distOrder_trans P F
  have : Std.Antisymm (distOrder P F) := distOrder_antisymm P F
  have : Std.Total (distOrder P F) := distOrder_total P F
  let l := (Finset.univ : Finset (Fin n)).sort (distOrder P F)
  have hnodup : (l.take m).Nodup := (Finset.sort_nodup (Finset.univ : Finset (Fin n))
    (distOrder P F)).take
  have hlen : l.length = n := by
    simp [l, Finset.length_sort]
  change (l.take m).toFinset.card = min m n
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, hlen]

/-- Every point inside `closestPoints P F m` is at least as close to `F` as every point outside. -/
theorem distSqToFlat_le_of_mem_closestPoints {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (m : ℕ) {q y : Fin n}
    (hq : q ∈ closestPoints P F m) (hy : y ∉ closestPoints P F m) :
    distSqToFlat (P q) F ≤ distSqToFlat (P y) F := by
  classical
  have : IsTrans (Fin n) (distOrder P F) := distOrder_trans P F
  have : Std.Antisymm (distOrder P F) := distOrder_antisymm P F
  have : Std.Total (distOrder P F) := distOrder_total P F
  let l := (Finset.univ : Finset (Fin n)).sort (distOrder P F)
  have hpw : l.Pairwise (distOrder P F) :=
    Finset.pairwise_sort (Finset.univ : Finset (Fin n)) (distOrder P F)
  have hq_take : q ∈ l.take m := List.mem_toFinset.1 hq
  have hy_not_take : y ∉ l.take m := fun h ↦ hy (List.mem_toFinset.2 h)
  have hy_l : y ∈ l := (Finset.mem_sort (distOrder P F)).2 (Finset.mem_univ y)
  have hy_drop : y ∈ l.drop m := by
    have hmem : y ∈ l.take m ++ l.drop m := by rwa [List.take_append_drop]
    rcases List.mem_append.1 hmem with h | h
    · exact absurd h hy_not_take
    · exact h
  rw [← List.take_append_drop m l, List.pairwise_append] at hpw
  exact distSqToFlat_le_of_distOrder P F (hpw.2.2 q hq_take y hy_drop)

/-- If some subset `Y` of size at least `m` has every point within squared distance `B` of `F`,
then every point of `closestPoints P F m` also lies within squared distance `B` of `F`. -/
theorem distSqToFlat_le_of_exists_subset_closestPoints {n d : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {m : ℕ} {Y : Finset (Fin n)} {B : ℝ} (hYm : m ≤ Y.card)
    (hYB : ∀ y ∈ Y, distSqToFlat (P y) F ≤ B) {q : Fin n} (hq : q ∈ closestPoints P F m) :
    distSqToFlat (P q) F ≤ B := by
  by_cases hqY : q ∈ Y
  · exact hYB q hqY
  · -- Since `|Y| ≥ m ≥ |closestPoints|`, there must exist `y ∈ Y \ closestPoints`.
    have hex : (Y \ closestPoints P F m).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hssub : Y ⊂ closestPoints P F m :=
        Finset.ssubset_iff_subset_ne.2 ⟨hempty, fun heq ↦ hqY (heq ▸ hq)⟩
      have hlt := Finset.card_lt_card hssub
      have hcard := card_closestPoints P F m
      omega
    obtain ⟨y, hy⟩ := hex
    rw [Finset.mem_sdiff] at hy
    exact (distSqToFlat_le_of_mem_closestPoints P F m hq hy.2).trans (hYB y hy.1)

end SubsetSampling

/-! ### Pure combinatorics: hypergeometric tail and without-replacement vs. i.i.d. -/

section CombinatorialSampling

/-- Elementary binomial ratio bound in `ℕ`: if `8 * b ≤ n`, then `8 ^ t * b.choose t ≤ n.choose t`
for all `t : ℕ`. -/
private theorem eight_pow_mul_choose_le {b n : ℕ} (hbn : 8 * b ≤ n) (t : ℕ) :
    8 ^ t * b.choose t ≤ n.choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : 8 ^ (t + 1) * b.choose (t + 1) * (t + 1) ≤ n.choose (t + 1) * (t + 1) := by
      have hb : b.choose (t + 1) * (t + 1) = b.choose t * (b - t) :=
        Nat.choose_succ_right_eq b t
      have hn : n.choose (t + 1) * (t + 1) = n.choose t * (n - t) :=
        Nat.choose_succ_right_eq n t
      have hsub : 8 * (b - t) ≤ n - t := by omega
      calc 8 ^ (t + 1) * b.choose (t + 1) * (t + 1)
          = 8 ^ (t + 1) * (b.choose (t + 1) * (t + 1)) := by ring
        _ = (8 ^ t * b.choose t) * (8 * (b - t)) := by rw [hb, pow_succ]; ring
        _ ≤ n.choose t * (n - t) := Nat.mul_le_mul ih hsub
        _ = n.choose (t + 1) * (t + 1) := hn.symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos t)

/-- Hypergeometric upper tail without replacement: if `8 * B.card ≤ n` and `m ≤ n`, then at most a
`2 ^ (-(m / 2))` fraction of `m`-subsets of `Fin n` intersect `B` in at least `(m + 1) / 2`
elements. -/
private theorem prob_uniformSubset_inter_bad_le {n m : ℕ} (hmn : m ≤ n) (B : Finset (Fin n))
    (hB : 8 * B.card ≤ n) :
    ((uniformSubsetPMF n m).toOuterMeasure
      {S : Finset (Fin n) | (m + 1) / 2 ≤ (S ∩ B).card}).toReal ≤ (1 / 2 : ℝ) ^ (m / 2) := by
  classical
  set t := (m + 1) / 2
  set Ω := (Finset.univ : Finset (Fin n)).powersetCard m
  set E := Ω.filter (fun S ↦ t ≤ (S ∩ B).card)
  have ht_le_m : t ≤ m := by omega
  have ht_le_n : t ≤ n := ht_le_m.trans hmn
  have hΩ_card : Ω.card = n.choose m := by
    simp [Ω, Finset.card_powersetCard]
  have hΩ_ne : Ω.Nonempty := by
    rw [← Finset.card_pos, hΩ_card]
    exact Nat.choose_pos hmn
  -- Cover `E` by picking a `t`-subset `T ⊆ S ∩ B` and completing with `R = S \ T`.
  have hE_sub : E ⊆ (B.powersetCard t).biUnion fun T ↦
      ((Finset.univ \ T).powersetCard (m - t)).image (fun R ↦ T ∪ R) := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSΩ, hSt⟩
    have hSm : S.card = m := (Finset.mem_powersetCard.1 hSΩ).2
    obtain ⟨T, hTSB, hTt⟩ := Finset.exists_subset_card_eq hSt
    have hTS : T ⊆ S := hTSB.trans Finset.inter_subset_left
    have hTB : T ⊆ B := hTSB.trans Finset.inter_subset_right
    refine Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨hTB, hTt⟩, ?_⟩
    refine Finset.mem_image.2 ⟨S \ T, ?_, Finset.union_sdiff_of_subset hTS⟩
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hx).2⟩
    · rw [Finset.card_sdiff_of_subset hTS, hSm, hTt]
  have hE_card_le : E.card ≤ B.card.choose t * (n - t).choose (m - t) := by
    calc E.card
        ≤ ((B.powersetCard t).biUnion fun T ↦
            ((Finset.univ \ T).powersetCard (m - t)).image (fun R ↦ T ∪ R)).card :=
          Finset.card_le_card hE_sub
      _ ≤ ∑ T ∈ B.powersetCard t,
            (((Finset.univ \ T).powersetCard (m - t)).image (fun R ↦ T ∪ R)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ T ∈ B.powersetCard t, ((Finset.univ \ T).powersetCard (m - t)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ _T ∈ B.powersetCard t, (n - t).choose (m - t) := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hTt : T.card = t := (Finset.mem_powersetCard.1 hT).2
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
            Finset.card_univ, Fintype.card_fin, hTt]
      _ = B.card.choose t * (n - t).choose (m - t) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  -- Cancel `n.choose t > 0` using `Nat.choose_mul` and `eight_pow_mul_choose_le`.
  have hchoose_pos : 0 < n.choose t := Nat.choose_pos ht_le_n
  have hmt_le : m.choose t ≤ 2 ^ m := by
    calc m.choose t ≤ ∑ j ∈ Finset.range (m + 1), m.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le ht_le_m))
      _ = 2 ^ m := Nat.sum_range_choose m
  have h8E : 8 ^ t * E.card ≤ 2 ^ m * n.choose m := by
    have hmul : (8 ^ t * E.card) * n.choose t ≤ (2 ^ m * n.choose m) * n.choose t := by
      calc (8 ^ t * E.card) * n.choose t
          ≤ 8 ^ t * (B.card.choose t * (n - t).choose (m - t)) * n.choose t :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE_card_le)
        _ = (8 ^ t * B.card.choose t) * (n.choose t * (n - t).choose (m - t)) := by ring
        _ = (8 ^ t * B.card.choose t) * (n.choose m * m.choose t) := by
            rw [Nat.choose_mul ht_le_m]
        _ ≤ n.choose t * (n.choose m * 2 ^ m) :=
            Nat.mul_le_mul (eight_pow_mul_choose_le hB t) (Nat.mul_le_mul_left _ hmt_le)
        _ = (2 ^ m * n.choose m) * n.choose t := by ring
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  have hexp_nat : 2 ^ (m / 2) * E.card ≤ n.choose m := by
    have h3t : m + m / 2 ≤ 3 * t := by omega
    have h2pow : 2 ^ m * 2 ^ (m / 2) ≤ 8 ^ t := by
      rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) h3t
    have hmul : 2 ^ m * (2 ^ (m / 2) * E.card) ≤ 2 ^ m * n.choose m := by
      calc 2 ^ m * (2 ^ (m / 2) * E.card)
          = (2 ^ m * 2 ^ (m / 2)) * E.card := by ring
        _ ≤ 8 ^ t * E.card := Nat.mul_le_mul_right _ h2pow
        _ ≤ 2 ^ m * n.choose m := h8E
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by norm_num))
  -- Convert `ℕ` inequality to real probability via `toOuterMeasure_uniformOfFinset_toReal`.
  simp only [uniformSubsetPMF, hmn, ↓reduceDIte]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hfilt : (Ω.filter fun S ↦ S ∈ {S : Finset (Fin n) | t ≤ (S ∩ B).card}) = E := rfl
  rw [hfilt, hΩ_card, one_div, inv_pow, div_le_iff₀ (by exact_mod_cast Nat.choose_pos hmn)]
  have hreal : (2 : ℝ) ^ (m / 2) * (E.card : ℝ) ≤ (n.choose m : ℝ) := by exact_mod_cast hexp_nat
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- Subset-size monotonicity for antitone predicates on subsets of `U`: for `M ≤ j ≤ U.card`, the
fraction of `j`-subsets satisfying an antitone predicate `Bad` is at most the fraction of
`M`-subsets satisfying `Bad`. -/
private theorem card_powersetCard_filter_antitone_le {α : Type*}
    (U : Finset α) {M j : ℕ} (hMj : M ≤ j)
    (Bad : Finset α → Prop) [DecidablePred Bad]
    (hanti : ∀ {A₁ A₂}, A₁ ⊆ A₂ → Bad A₂ → Bad A₁) :
    ((U.powersetCard j).filter Bad).card * U.card.choose M ≤
      ((U.powersetCard M).filter Bad).card * U.card.choose j := by
  classical
  set F_j := (U.powersetCard j).filter Bad
  set F_M := (U.powersetCard M).filter Bad
  -- Double count pairs `(A₀, A) ∈ F_M × F_j` with `A₀ ⊆ A`.
  let P := (F_M ×ˢ F_j).filter fun p ↦ p.1 ⊆ p.2
  have hleft : F_j.card * j.choose M = P.card := by
    have hfiber : ∀ A ∈ F_j, (F_M.filter fun A₀ ↦ A₀ ⊆ A).card = j.choose M := by
      intro A hA
      rcases Finset.mem_filter.1 hA with ⟨hAU, hBadA⟩
      rcases Finset.mem_powersetCard.1 hAU with ⟨hAsub, hAcard⟩
      have heq : F_M.filter (fun A₀ ↦ A₀ ⊆ A) = A.powersetCard M := by
        ext A₀
        simp only [F_M, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨⟨_, hM⟩, _⟩, hsub⟩
          exact ⟨hsub, hM⟩
        · rintro ⟨hsub, hM⟩
          exact ⟨⟨⟨hsub.trans hAsub, hM⟩, hanti hsub hBadA⟩, hsub⟩
      rw [heq, Finset.card_powersetCard, hAcard]
    have hsum : P.card = ∑ A ∈ F_j, (F_M.filter fun A₀ ↦ A₀ ⊆ A).card := by
      have hcard_eq : P.card = ∑ p ∈ F_M ×ˢ F_j, if p.1 ⊆ p.2 then 1 else 0 := by
        simp only [P, Finset.card_filter]
      rw [hcard_eq, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hright : P.card ≤ F_M.card * (U.card - M).choose (j - M) := by
    have hsum : P.card = ∑ A₀ ∈ F_M, (F_j.filter fun A ↦ A₀ ⊆ A).card := by
      have hcard_eq : P.card = ∑ p ∈ F_M ×ˢ F_j, if p.1 ⊆ p.2 then 1 else 0 := by
        simp only [P, Finset.card_filter]
      rw [hcard_eq, Finset.sum_product]
      refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ A₀ ∈ F_M, (F_j.filter fun A ↦ A₀ ⊆ A).card
        ≤ ∑ _A₀ ∈ F_M, (U.card - M).choose (j - M) := by
          refine Finset.sum_le_sum fun A₀ hA₀ ↦ ?_
          rcases Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA₀).1 with ⟨hA₀U, hA₀card⟩
          have hsub : F_j.filter (fun A ↦ A₀ ⊆ A) ⊆
              ((U \ A₀).powersetCard (j - M)).image (fun R ↦ A₀ ∪ R) := by
            intro A hA
            rcases Finset.mem_filter.1 hA with ⟨hAF, hA₀A⟩
            rcases Finset.mem_powersetCard.1 (Finset.mem_filter.1 hAF).1 with ⟨hAU, hAcard⟩
            refine Finset.mem_image.2 ⟨A \ A₀, ?_, Finset.union_sdiff_of_subset hA₀A⟩
            refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
            · exact Finset.sdiff_subset_sdiff hAU le_rfl
            · rw [Finset.card_sdiff_of_subset hA₀A, hAcard, hA₀card]
          calc (F_j.filter fun A ↦ A₀ ⊆ A).card
              ≤ (((U \ A₀).powersetCard (j - M)).image (fun R ↦ A₀ ∪ R)).card :=
                Finset.card_le_card hsub
            _ ≤ ((U \ A₀).powersetCard (j - M)).card := Finset.card_image_le
            _ = (U.card - M).choose (j - M) := by
                rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hA₀U, hA₀card]
      _ = F_M.card * (U.card - M).choose (j - M) := by rw [Finset.sum_const, smul_eq_mul]
  have hstep : F_j.card * j.choose M ≤ F_M.card * (U.card - M).choose (j - M) :=
    hleft.le.trans hright
  have hmul : (F_j.card * U.card.choose M) * j.choose M ≤
      (F_M.card * U.card.choose j) * j.choose M := by
    calc (F_j.card * U.card.choose M) * j.choose M
        = (F_j.card * j.choose M) * U.card.choose M := by ring
      _ ≤ (F_M.card * (U.card - M).choose (j - M)) * U.card.choose M :=
          Nat.mul_le_mul_right _ hstep
      _ = F_M.card * (U.card.choose M * (U.card - M).choose (j - M)) := by ring
      _ = F_M.card * (U.card.choose j * j.choose M) := by rw [Nat.choose_mul hMj]
      _ = (F_M.card * U.card.choose j) * j.choose M := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hMj)

/-- Number of functions `f : Fin M → α` whose image equals a fixed `r`-element finset `A` depends
only on `M` and `r`, equal to the number of surjective functions `Fin M → Fin r`. -/
private theorem card_functions_with_image_eq {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) {M r : ℕ} (hAr : A.card = r) :
    (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
        Finset.univ.image (fun j ↦ (f j).1) = A).card =
      (Finset.univ.filter fun g : Fin M → Fin r ↦ Function.Surjective g).card := by
  classical
  let e : {x // x ∈ A} ≃ Fin r := (Fintype.equivFinOfCardEq (by simp [hAr]))
  refine Finset.card_bij
    (fun f hf ↦ fun j ↦ e ⟨(f j).1, by
      have himg := (Finset.mem_filter.1 hf).2
      rw [← himg]
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩⟩) ?_ ?_ ?_
  · intro f hf
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y ↦ ?_⟩
    have himg := (Finset.mem_filter.1 hf).2
    have hmem : (e.symm y).1 ∈ Finset.univ.image (fun j ↦ (f j).1) := himg.symm ▸ (e.symm y).2
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
    refine ⟨j, ?_⟩
    have hsub : (⟨(f j).1, himg ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩⟩ : {x // x ∈ A}) =
        e.symm y := Subtype.ext hj
    simp [hsub]
  · intro f₁ hf₁ f₂ hf₂ hEq
    funext j
    have h1 := congrFun hEq j
    have h2 := congrArg (fun z ↦ (e.symm z).1) h1
    simp only [Equiv.symm_apply_apply] at h2
    exact Subtype.ext h2
  · intro g hg
    have hsurj : Function.Surjective g := (Finset.mem_filter.1 hg).2
    let f : Fin M → {x // x ∈ U} := fun j ↦ ⟨(e.symm (g j)).1, hAU (e.symm (g j)).2⟩
    refine ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨j, rfl⟩
        exact (e.symm (g j)).2
      · intro hx
        obtain ⟨j, hj⟩ := hsurj (e ⟨x, hx⟩)
        exact ⟨j, by simp [hj]⟩
    · funext j
      simp [f]

/-- **Without-replacement beats i.i.d. for antitone failure events:** for any `M ≤ U.card` and
antitone predicate `Bad` on subsets of `U`, the probability that a uniform `M`-subset of `U`
without replacement satisfies `Bad` is at most the probability that `M` i.i.d. uniform draws from
`U` satisfy `Bad`. -/
private theorem card_powersetCard_filter_le_iid {α : Type*} [DecidableEq α]
    (U : Finset α) (M : ℕ)
    (Bad : Finset α → Prop) [DecidablePred Bad]
    (hanti : ∀ {A₁ A₂}, A₁ ⊆ A₂ → Bad A₂ → Bad A₁) :
    ((U.powersetCard M).filter Bad).card * U.card ^ M ≤
      (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
        Bad (Finset.univ.image fun j ↦ (f j).1)).card * U.card.choose M := by
  classical
  let surj (r : ℕ) : ℕ :=
    (Finset.univ.filter fun g : Fin M → Fin r ↦ Function.Surjective g).card
  -- Every function `f : Fin M → U` has image in `U.powersetCard r` for a unique `r ≤ M`.
  have htot : U.card ^ M = ∑ r ∈ Finset.range (M + 1), U.card.choose r * surj r := by
    have hcard : U.card ^ M = Fintype.card (Fin M → {x // x ∈ U}) := by
      simp [Fintype.card_pi]
    rw [hcard, ← Finset.card_univ]
    have hpart : (Finset.univ : Finset (Fin M → {x // x ∈ U})).card =
        ∑ r ∈ Finset.range (M + 1),
          (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            (Finset.univ.image fun j ↦ (f j).1).card = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          true_and, true_iff]
        refine ⟨(Finset.univ.image fun j ↦ (f j).1).card, ?_, rfl⟩
        have hle : (Finset.univ.image fun j : Fin M ↦ (f j).1).card ≤ M := by
          calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
            _ = M := Fintype.card_fin M
        omega
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfib : (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
          (Finset.univ.image fun j ↦ (f j).1).card = r).card =
        ∑ A ∈ U.powersetCard r,
          (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            Finset.univ.image (fun j ↦ (f j).1) = A).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · intro hr
          refine ⟨Finset.univ.image (fun j ↦ (f j).1), ⟨?_, hr⟩, rfl⟩
          intro x hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
          exact (f j).2
        · rintro ⟨A, ⟨_, hAr⟩, rfl⟩
          exact hAr
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hfib]
    calc ∑ A ∈ U.powersetCard r,
          (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            Finset.univ.image (fun j ↦ (f j).1) = A).card
        = ∑ _A ∈ U.powersetCard r, surj r := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          rcases Finset.mem_powersetCard.1 hA with ⟨hAU, hAr⟩
          exact card_functions_with_image_eq U A hAU hAr
      _ = U.card.choose r * surj r := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hbad_eq : (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
        Bad (Finset.univ.image fun j ↦ (f j).1)).card =
      ∑ r ∈ Finset.range (M + 1), ((U.powersetCard r).filter Bad).card * surj r := by
    have hpart : (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
          Bad (Finset.univ.image fun j ↦ (f j).1)).card =
        ∑ r ∈ Finset.range (M + 1),
          (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            Bad (Finset.univ.image fun j ↦ (f j).1) ∧
              (Finset.univ.image fun j ↦ (f j).1).card = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        constructor
        · intro hB
          refine ⟨(Finset.univ.image fun j ↦ (f j).1).card, ?_, hB, rfl⟩
          have hle : (Finset.univ.image fun j : Fin M ↦ (f j).1).card ≤ M := by
            calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
              _ = M := Fintype.card_fin M
          omega
        · rintro ⟨_, _, hB, _⟩
          exact hB
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfib : (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
          Bad (Finset.univ.image fun j ↦ (f j).1) ∧
            (Finset.univ.image fun j ↦ (f j).1).card = r).card =
        ∑ A ∈ (U.powersetCard r).filter Bad,
          (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            Finset.univ.image (fun j ↦ (f j).1) = A).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hB, hr⟩
          refine ⟨Finset.univ.image (fun j ↦ (f j).1), ⟨⟨?_, hr⟩, hB⟩, rfl⟩
          intro x hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
          exact (f j).2
        · rintro ⟨A, ⟨⟨_, hAr⟩, hBA⟩, rfl⟩
          exact ⟨hBA, hAr⟩
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hfib]
    calc ∑ A ∈ (U.powersetCard r).filter Bad,
          (Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            Finset.univ.image (fun j ↦ (f j).1) = A).card
        = ∑ _A ∈ (U.powersetCard r).filter Bad, surj r := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          rcases Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1 with ⟨hAU, hAr⟩
          exact card_functions_with_image_eq U A hAU hAr
      _ = ((U.powersetCard r).filter Bad).card * surj r := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [htot, hbad_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hrM : r ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  have hmono := card_powersetCard_filter_antitone_le U hrM Bad hanti
  calc ((U.powersetCard M).filter Bad).card * (U.card.choose r * surj r)
      = (((U.powersetCard M).filter Bad).card * U.card.choose r) * surj r := by ring
    _ ≤ (((U.powersetCard r).filter Bad).card * U.card.choose M) * surj r :=
        Nat.mul_le_mul_right _ hmono
    _ = ((U.powersetCard r).filter Bad).card * surj r * U.card.choose M := by ring

/-- Conditioning `S ~ uniformSubsetPMF n m` on `(S ∩ U).card ≥ M`: if `Bad` is antitone on subsets
of `U`, then `Pr[M ≤ (S ∩ U).card ∧ Bad (S ∩ U)]` is at most the probability that a uniform
`M`-subset of `U` satisfies `Bad`. -/
private theorem prob_uniformSubset_inter_bad_net_le {n m M : ℕ} (hmn : m ≤ n)
    (U : Finset (Fin n)) (hMU : M ≤ U.card)
    (Bad : Finset (Fin n) → Prop) [DecidablePred Bad]
    (hanti : ∀ {A₁ A₂}, A₁ ⊆ A₂ → Bad A₂ → Bad A₁) :
    ((uniformSubsetPMF n m).toOuterMeasure
      {S : Finset (Fin n) | M ≤ (S ∩ U).card ∧ Bad (S ∩ U)}).toReal ≤
      (((U.powersetCard M).filter Bad).card : ℝ) / (U.card.choose M : ℝ) := by
  classical
  set B := Finset.univ \ U
  set Ω := (Finset.univ : Finset (Fin n)).powersetCard m
  set E := Ω.filter fun S ↦ M ≤ (S ∩ U).card ∧ Bad (S ∩ U)
  have hΩ_card : Ω.card = n.choose m := by simp [Ω, Finset.card_powersetCard]
  have hdisjUB : Disjoint U B := Finset.disjoint_sdiff
  have hunionUB : U ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
  -- Partition both `E` and `Ω` by `j = (S ∩ U).card`.
  have hfiber_E : ∀ j : ℕ, j ≤ m →
      (Ω.filter fun S ↦ (S ∩ U).card = j ∧ Bad (S ∩ U)).card =
        ((U.powersetCard j).filter Bad).card * B.card.choose (m - j) := by
    intro j hjm
    rw [← Finset.card_powersetCard (m - j) B, ← Finset.card_product]
    refine Finset.card_bij (fun S _ ↦ (S ∩ U, S ∩ B)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.1 hS with ⟨hSΩ, hj, hBad⟩
      have hSm : S.card = m := (Finset.mem_powersetCard.1 hSΩ).2
      have hdisjS : Disjoint (S ∩ U) (S ∩ B) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjUB
      have hunionS : (S ∩ U) ∪ (S ∩ B) = S := by
        rw [← Finset.inter_union_distrib_left, hunionUB, Finset.inter_univ]
      have hcardB : (S ∩ B).card = m - j := by
        have hadd := Finset.card_union_of_disjoint hdisjS
        rw [hunionS, hSm, hj] at hadd
        omega
      exact Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hj⟩, hBad⟩,
         Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hcardB⟩⟩
    · intro S₁ _ S₂ _ hEq
      have h1 : S₁ ∩ U = S₂ ∩ U := congrArg Prod.fst hEq
      have h2 : S₁ ∩ B = S₂ ∩ B := congrArg Prod.snd hEq
      have hu : ∀ S : Finset (Fin n), (S ∩ U) ∪ (S ∩ B) = S := fun S ↦ by
        rw [← Finset.inter_union_distrib_left, hunionUB, Finset.inter_univ]
      rw [← hu S₁, ← hu S₂, h1, h2]
    · rintro ⟨A, C⟩ hAC
      rcases Finset.mem_product.1 hAC with ⟨hA, hC⟩
      dsimp only at hA hC
      rcases Finset.mem_filter.1 hA with ⟨hAU, hBadA⟩
      rcases Finset.mem_powersetCard.1 hAU with ⟨hAsub, hAcard⟩
      rcases Finset.mem_powersetCard.1 hC with ⟨hCsub, hCcard⟩
      have hdisjAC : Disjoint A C := Disjoint.mono hAsub hCsub hdisjUB
      have hAU_eq : (A ∪ C) ∩ U = A := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hAsub,
          Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left hCsub hdisjUB.symm),
          Finset.union_empty]
      have hCB_eq : (A ∪ C) ∩ B = C := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left hAsub hdisjUB),
          Finset.inter_eq_left.2 hCsub, Finset.empty_union]
      refine ⟨A ∪ C, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
        ?_, ?_⟩, Prod.ext hAU_eq hCB_eq⟩
      · rw [Finset.card_union_of_disjoint hdisjAC, hAcard, hCcard]
        omega
      · rw [hAU_eq, hAcard]
      · rwa [hAU_eq]
  -- Cleaner: bound `E.card * U.card.choose M ≤ Ω.card * ((U.powersetCard M).filter Bad).card`
  -- by summing only over `j ∈ Finset.Icc M (min m U.card)`.
  have hfiber_Ω : ∀ j : ℕ, j ≤ m →
      (Ω.filter fun S ↦ (S ∩ U).card = j).card = U.card.choose j * B.card.choose (m - j) := by
    intro j hjm
    rw [← Finset.card_powersetCard j U, ← Finset.card_powersetCard (m - j) B, ← Finset.card_product]
    refine Finset.card_bij (fun S _ ↦ (S ∩ U, S ∩ B)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.1 hS with ⟨hSΩ, hj⟩
      have hSm : S.card = m := (Finset.mem_powersetCard.1 hSΩ).2
      have hdisjS : Disjoint (S ∩ U) (S ∩ B) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjUB
      have hunionS : (S ∩ U) ∪ (S ∩ B) = S := by
        rw [← Finset.inter_union_distrib_left, hunionUB, Finset.inter_univ]
      have hcardB : (S ∩ B).card = m - j := by
        have hadd := Finset.card_union_of_disjoint hdisjS
        rw [hunionS, hSm, hj] at hadd
        omega
      exact Finset.mem_product.2
        ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hj⟩,
         Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hcardB⟩⟩
    · intro S₁ _ S₂ _ hEq
      have h1 : S₁ ∩ U = S₂ ∩ U := congrArg Prod.fst hEq
      have h2 : S₁ ∩ B = S₂ ∩ B := congrArg Prod.snd hEq
      have hu : ∀ S : Finset (Fin n), (S ∩ U) ∪ (S ∩ B) = S := fun S ↦ by
        rw [← Finset.inter_union_distrib_left, hunionUB, Finset.inter_univ]
      rw [← hu S₁, ← hu S₂, h1, h2]
    · rintro ⟨A, C⟩ hAC
      rcases Finset.mem_product.1 hAC with ⟨hA, hC⟩
      dsimp only at hA hC
      rcases Finset.mem_powersetCard.1 hA with ⟨hAsub, hAcard⟩
      rcases Finset.mem_powersetCard.1 hC with ⟨hCsub, hCcard⟩
      have hdisjAC : Disjoint A C := Disjoint.mono hAsub hCsub hdisjUB
      have hAU_eq : (A ∪ C) ∩ U = A := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hAsub,
          Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left hCsub hdisjUB.symm),
          Finset.union_empty]
      have hCB_eq : (A ∪ C) ∩ B = C := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left hAsub hdisjUB),
          Finset.inter_eq_left.2 hCsub, Finset.empty_union]
      refine ⟨A ∪ C, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
        ?_⟩, Prod.ext hAU_eq hCB_eq⟩
      · rw [Finset.card_union_of_disjoint hdisjAC, hAcard, hCcard]
        omega
      · rw [hAU_eq, hAcard]
  have hE_sum : E.card = ∑ j ∈ Finset.Icc M (min m U.card),
      (Ω.filter fun S ↦ (S ∩ U).card = j ∧ Bad (S ∩ U)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [E, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hSΩ, hM, hBad⟩
        have hle_m : (S ∩ U).card ≤ m :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.mem_powersetCard.1 hSΩ).2
        have hle_U : (S ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
        exact ⟨(S ∩ U).card, ⟨hM, le_min hle_m hle_U⟩, hSΩ, rfl, hBad⟩
      · rintro ⟨j, ⟨hMj, _⟩, hSΩ, rfl, hBad⟩
        exact ⟨hSΩ, hMj, hBad⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
  have hΩ_ge : ∑ j ∈ Finset.Icc M (min m U.card), (Ω.filter fun S ↦ (S ∩ U).card = j).card ≤
      Ω.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun S hS ↦ ?_
      rcases Finset.mem_biUnion.1 hS with ⟨_, _, hS'⟩
      exact (Finset.mem_filter.1 hS').1
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hnat : E.card * U.card.choose M ≤ ((U.powersetCard M).filter Bad).card * Ω.card := by
    rw [hE_sum, Finset.sum_mul]
    calc ∑ j ∈ Finset.Icc M (min m U.card),
          (Ω.filter fun S ↦ (S ∩ U).card = j ∧ Bad (S ∩ U)).card * U.card.choose M
        ≤ ∑ j ∈ Finset.Icc M (min m U.card),
            ((U.powersetCard M).filter Bad).card * (Ω.filter fun S ↦ (S ∩ U).card = j).card := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rcases Finset.mem_Icc.1 hj with ⟨hMj, hjmin⟩
          have hjm : j ≤ m := hjmin.trans (min_le_left _ _)
          have hE_j : (Ω.filter fun S ↦ (S ∩ U).card = j ∧ Bad (S ∩ U)).card =
              ((U.powersetCard j).filter Bad).card * B.card.choose (m - j) :=
            hfiber_E j hjm
          rw [hE_j, hfiber_Ω j hjm]
          have hmono := card_powersetCard_filter_antitone_le U hMj Bad hanti
          calc ((U.powersetCard j).filter Bad).card * B.card.choose (m - j) * U.card.choose M
              = (((U.powersetCard j).filter Bad).card * U.card.choose M) *
                  B.card.choose (m - j) := by ring
            _ ≤ (((U.powersetCard M).filter Bad).card * U.card.choose j) * B.card.choose (m - j) :=
                Nat.mul_le_mul_right _ hmono
            _ = ((U.powersetCard M).filter Bad).card *
                  (U.card.choose j * B.card.choose (m - j)) := by ring
      _ = ((U.powersetCard M).filter Bad).card *
            ∑ j ∈ Finset.Icc M (min m U.card), (Ω.filter fun S ↦ (S ∩ U).card = j).card :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((U.powersetCard M).filter Bad).card * Ω.card := Nat.mul_le_mul_left _ hΩ_ge
  simp only [uniformSubsetPMF, hmn, ↓reduceDIte]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hfilt : (Ω.filter fun S ↦ S ∈ {S : Finset (Fin n) | M ≤ (S ∩ U).card ∧ Bad (S ∩ U)}) = E :=
    rfl
  rw [hfilt]
  have hΩ_pos : (0 : ℝ) < Ω.card := by
    rw [hΩ_card]; exact_mod_cast Nat.choose_pos hmn
  have hU_pos : (0 : ℝ) < U.card.choose M := by exact_mod_cast Nat.choose_pos hMU
  rw [div_le_div_iff₀ hΩ_pos hU_pos]
  exact_mod_cast hnat

end CombinatorialSampling

/-! ### Section 3: The Sampling Lemma (`\lemlab{r:sample}`) -/

section SamplingLemmaMain

variable {n d : ℕ}

/-- Explicit sample size `m = 2 * max M_vc M_hyp + 4 = O(k^2 log(k / δ))` for Lemma 3.1
(`\lemlab{r:sample}`). -/
noncomputable def samplingSize (k : ℕ) (δ : ℝ) : ℕ :=
  let mVC := ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊
  let mHyp := ⌈Real.log (4 / δ) / Real.log 2⌉₊
  2 * max mVC mHyp + 4

/-- `samplingSize k δ` is bounded by `O(k^2 log(k / δ))` for `1 ≤ k` and `0 < δ ≤ 1 / 2`. -/
theorem samplingSize_le {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (samplingSize k δ : ℝ) ≤ 20000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkd_ge2 : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((k : ℝ) / δ) :=
    hlog2_gt.le.trans (Real.log_le_log (by norm_num) hkd_ge2)
  have hlog1152 : Real.log 1152 ≤ 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have he4 : (49 : ℝ) < ((Real.exp 1) ^ 2) ^ 2 := by nlinarith
    have he8 : Real.exp 8 = (((Real.exp 1) ^ 2) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; norm_num
    rw [he8]
    nlinarith
  have hlog16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have he3 : Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by
      rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
    rw [he3]
    nlinarith
  have hlog_inv : Real.log (1 / δ) ≤ Real.log ((k : ℝ) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hk1 hδ0.le)
  have hlog16d : Real.log (16 / δ) ≤ 6 * Real.log ((k : ℝ) / δ) := by
    have h1 : 16 / δ = 16 * (1 / δ) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hvc_le : Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4) ≤
      9000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
    simp only [Cslib.MachineLearning.PACLearning.vcSampleSize]
    have h48 : (48 : ℝ) / (1 / 24 : ℝ) = 1152 := by norm_num
    have h4d : (4 : ℝ) / (δ / 4) = 16 / δ := by field_simp; ring
    have h8 : (8 : ℝ) / (1 / 24 : ℝ) = 192 := by norm_num
    rw [h48, h4d, h8]
    have hdim : ((k ^ 2 + k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hterm1 : ((k ^ 2 + k + 1 : ℕ) : ℝ) * Real.log 1152 ≤
        36 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
      have hlog_nn : 0 ≤ Real.log 1152 := Real.log_nonneg (by norm_num)
      have h1 : ((k ^ 2 + k + 1 : ℕ) : ℝ) * Real.log 1152 ≤ 3 * (k : ℝ) ^ 2 * 8 :=
        mul_le_mul hdim hlog1152 hlog_nn (by positivity)
      have h2 : (24 : ℝ) ≤ 36 * Real.log ((k : ℝ) / δ) := by linarith
      nlinarith
    have hterm2 : Real.log (16 / δ) ≤ 6 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
      have hlog_pos : 0 ≤ Real.log ((k : ℝ) / δ) := by linarith
      nlinarith
    nlinarith
  have hmVC_le :
      (⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊ : ℝ) ≤
        9500 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
    have hnn : 0 ≤
        Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4) := by
      simp only [Cslib.MachineLearning.PACLearning.vcSampleSize]
      have h1 : 0 ≤ Real.log (48 / (1 / 24 : ℝ)) := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log (4 / (δ / 4)) := Real.log_nonneg (by
        rw [le_div_iff₀ (by positivity)]; linarith)
      positivity
    have hceil := (Nat.ceil_lt_add_one hnn).le
    have h1 : (1 : ℝ) ≤ 500 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by nlinarith
    linarith
  have hmHyp_le : (⌈Real.log (4 / δ) / Real.log 2⌉₊ : ℝ) ≤
      9500 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
    have h4d_ge : (1 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h4d_le : 4 / δ ≤ 16 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
    have hlog4d : Real.log (4 / δ) ≤ 6 * Real.log ((k : ℝ) / δ) :=
      (Real.log_le_log (by positivity) h4d_le).trans hlog16d
    have hq_nn : 0 ≤ Real.log (4 / δ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg h4d_ge) (by linarith)
    have hceil := (Nat.ceil_lt_add_one hq_nn).le
    have hdiv : Real.log (4 / δ) / Real.log 2 ≤ 1.5 * Real.log (4 / δ) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg h4d_ge
      nlinarith
    have h1 : 1.5 * (6 * Real.log ((k : ℝ) / δ)) + 1 ≤
        9500 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by nlinarith
    linarith
  simp only [samplingSize, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max]
  have hmax : max
      (⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊ : ℝ)
      (⌈Real.log (4 / δ) / Real.log 2⌉₊ : ℝ) ≤
      9500 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := max_le hmVC_le hmHyp_le
  have h4 : (4 : ℝ) ≤ 1000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by nlinarith
  linarith

/-- Pullback of `quadClass m₀` along `π : Z → ℝ^{m₀}` has VC-dimension at most `m₀^2 + m₀ + 1`. -/
private theorem vcDim_pullback_quadClass_le {Z : Type*} {m₀ : ℕ}
    (π : Z → EuclideanSpace ℝ (Fin m₀)) (W : Finset Z)
    (hW : Cslib.MachineLearning.PACLearning.SetShatters
      {h : Z → Bool | ∃ g ∈ quadClass m₀, h = fun z ↦ g (π z)} (W : Set Z)) :
    W.card ≤ m₀ ^ 2 + m₀ + 1 := by
  classical
  -- First, `π` must be injective on `W` (otherwise no pullback concept can separate collisions).
  have hinj : Set.InjOn π (W : Set Z) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_contra hne
    obtain ⟨h, ⟨g, -, rfl⟩, hh⟩ := hW {z₁} (Set.singleton_subset_iff.2 hz₁)
    have h1 : g (π z₁) = true := by
      have : z₁ ∈ {z : Z | g (π z) = true} ∩ (W : Set Z) := hh.symm ▸ Set.mem_singleton z₁
      exact this.1
    have h2 : z₂ ∈ ({z₁} : Set Z) := by
      rw [← hh]
      exact ⟨by simpa [hEq] using h1, hz₂⟩
    exact hne (Set.mem_singleton_iff.1 h2).symm
  -- Push the shattered set forward to `W' = W.image π ⊆ ℝ^{m₀}`.
  let W' : Finset (EuclideanSpace ℝ (Fin m₀)) := W.image π
  have hshat : Cslib.MachineLearning.PACLearning.SetShatters (quadClass m₀) (W' : Set _) := by
    intro S' hS'
    let S : Set Z := {z ∈ (W : Set Z) | π z ∈ S'}
    obtain ⟨h, ⟨g, hg, rfl⟩, hh⟩ := hW S (fun z hz ↦ hz.1)
    refine ⟨g, hg, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, W', Finset.mem_image]
    constructor
    · rintro ⟨hgx, ⟨z, hzW, rfl⟩⟩
      have hzS : z ∈ S := by
        rw [← hh]
        exact ⟨hgx, hzW⟩
      exact hzS.2
    · intro hxS'
      have hxW' : x ∈ (W' : Set _) := hS' hxS'
      obtain ⟨z, hzW, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hxW')
      have hzS : z ∈ S := ⟨hzW, hxS'⟩
      rw [← hh] at hzS
      exact ⟨hzS.1, ⟨z, hzW, rfl⟩⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact vcDim_quadClass_le m₀ W' hshat

/-- Deterministic geometric core of Lemma 3.1 (`\lemlab{r:sample}`): if `R = S ∩ U` is nonempty
and forms a `(1 / 24)`-net for `quadClass` on the projections of `U` onto `Fopt`, where
`7 * n ≤ 8 * U.card` and every `i ∈ U` has `distSqToFlat (P i) Fopt ≤ 8 * r`, then
`priceOn P (closestPoints P (span S) (3 * n / 4)) (span S) ≤ 96 * k^2 * (n * r)`. -/
private theorem sampling_geom_step (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr_nn : 0 ≤ r) (U S : Finset (Fin n)) (hU_card_ge : 7 * n ≤ 8 * U.card)
    (hU_dist : ∀ i ∈ U, distSqToFlat (P i) (optFlat P k) ≤ 8 * r)
    (hRne : (S ∩ U).Nonempty)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (optFlat P k))) ℝ (optFlat P k))
    (hNet : ∀ g ∈ quadClass (Module.finrank ℝ (optFlat P k)),
      (U.card : ℝ) ≤ 24 * ((U.filter fun i ↦
        g (b.repr ((optFlat P k).orthogonalProjectionOnto (P i))) = true).card : ℝ) →
      ∃ i ∈ S ∩ U, g (b.repr ((optFlat P k).orthogonalProjectionOnto (P i))) = true) :
    let F := Submodule.span ℝ (P '' (S : Set (Fin n)))
    priceOn P (closestPoints P F (3 * n / 4)) F ≤ 96 * (k : ℝ) ^ 2 * ((n : ℝ) * r) := by
  classical
  intro F
  let Fopt := optFlat P k
  let m₀ := Module.finrank ℝ Fopt
  have hm₀_le : m₀ ≤ k := finrank_optFlat_le P k
  let π : Fin n → EuclideanSpace ℝ (Fin m₀) :=
    fun i ↦ b.repr (Fopt.orthogonalProjectionOnto (P i))
  let ι : EuclideanSpace ℝ (Fin m₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Fopt.subtype.comp b.repr.symm.toLinearMap
  have hι_π : ∀ i : Fin n, ι (π i) = Fopt.starProjection (P i) := fun i ↦ by
    change ((b.repr.symm (b.repr (Fopt.orthogonalProjectionOnto (P i))) : Fopt) :
      EuclideanSpace ℝ (Fin d)) = Fopt.starProjection (P i)
    simp
  set R := S ∩ U
  let R' := R.image π
  let U' := U.image π
  have hR'ne : R'.Nonempty := hRne.image π
  obtain ⟨Q_mat, v, E', hvE', hE'_hull, hR'_in, hU'_ray⟩ :=
    exists_thickened_john_ellipsoid R' U' hR'ne
  let gEll : EuclideanSpace ℝ (Fin m₀) → Bool :=
    fun x ↦ @decide (1 < quadFormAt Q_mat v x) (Classical.propDecidable _)
  have hgEll_mem : gEll ∈ quadClass m₀ := ellipsoidCompl_mem_quadClass Q_mat v
  have hgEll_false : ∀ i ∈ R, gEll (π i) = false := by
    intro i hi
    have hle1 : quadFormAt Q_mat v (π i) ≤ 1 := hR'_in (π i) (Finset.mem_image.2 ⟨i, hi, rfl⟩)
    simp [gEll, not_lt.2 hle1]
  have houtside_lt : 24 * ((U.filter fun i ↦ gEll (π i) = true).card : ℝ) < (U.card : ℝ) := by
    by_contra hge
    push Not at hge
    obtain ⟨i, hiR, hgi⟩ := hNet gEll hgEll_mem hge
    exact Bool.false_ne_true ((hgEll_false i hiR).symm.trans hgi)
  set Y := U.filter fun i ↦ quadFormAt Q_mat v (π i) ≤ 1
  have hY_card : 3 * n / 4 ≤ Y.card := by
    have hsplit : Y.card + (U.filter fun i ↦ gEll (π i) = true).card = U.card := by
      have hcompl : (U.filter fun i ↦ gEll (π i) = true) =
          U.filter (fun i ↦ ¬ quadFormAt Q_mat v (π i) ≤ 1) := by
        refine Finset.filter_congr fun i _ ↦ ?_
        simp [gEll, not_le]
      rw [hcompl]
      exact Finset.card_filter_add_card_filter_not _
    have hout_nat : 24 * (U.filter fun i ↦ gEll (π i) = true).card < U.card := by
      exact_mod_cast houtside_lt
    omega
  -- Every `x ∈ E'` has `distSqToFlat (ι x) F ≤ 8 * r` by convexity of `distSqToFlat`.
  have hE'_dist : ∀ x ∈ E', distSqToFlat (ι x) F ≤ 8 * r := by
    have hconv_set : Convex ℝ {x : EuclideanSpace ℝ (Fin m₀) | distSqToFlat (ι x) F ≤ 8 * r} := by
      intro x hx y hy a b ha hb hab
      change distSqToFlat (ι x) F ≤ 8 * r at hx
      change distSqToFlat (ι y) F ≤ 8 * r at hy
      change distSqToFlat (ι (a • x + b • y)) F ≤ 8 * r
      rw [map_add, map_smul, map_smul]
      have hc := (convexOn_distSqToFlat F).2 (Set.mem_univ (ι x)) (Set.mem_univ (ι y)) ha hb hab
      simp only [smul_eq_mul] at hc
      have h1 : a * distSqToFlat (ι x) F ≤ a * (8 * r) := mul_le_mul_of_nonneg_left hx ha
      have h2 : b * distSqToFlat (ι y) F ≤ b * (8 * r) := mul_le_mul_of_nonneg_left hy hb
      have h3 : a * (8 * r) + b * (8 * r) = 8 * r := by rw [← add_mul, hab, one_mul]
      linarith only [hc, h1, h2, h3]
    have hR'_sub : (R' : Set (EuclideanSpace ℝ (Fin m₀))) ⊆
        {x | distSqToFlat (ι x) F ≤ 8 * r} := by
      intro x hx
      obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have hiS : i ∈ S := (Finset.mem_inter.1 hiR).1
      have hiU : i ∈ U := (Finset.mem_inter.1 hiR).2
      have hPiF : P i ∈ F := Submodule.subset_span ⟨i, hiS, rfl⟩
      calc distSqToFlat (ι (π i)) F
          ≤ ‖ι (π i) - P i‖ ^ 2 := distSqToFlat_le_norm_sub_sq _ F hPiF
        _ = ‖P i - Fopt.starProjection (P i)‖ ^ 2 := by rw [hι_π, norm_sub_rev]
        _ = distSqToFlat (P i) Fopt := (distSqToFlat_eq_norm_sub_sq _ _).symm
        _ ≤ 8 * r := hU_dist i hiU
    exact fun x hx ↦ convexHull_min hR'_sub hconv_set (hE'_hull hx)
  -- Every `i ∈ Y` has `distSqToFlat (P i) F ≤ 128 * k^2 * r`.
  have hY_dist : ∀ i ∈ Y, distSqToFlat (P i) F ≤ 128 * (k : ℝ) ^ 2 * r := by
    intro i hiY
    rcases Finset.mem_filter.1 hiY with ⟨hiU, hquad⟩
    have hPiU : distSqToFlat (P i) Fopt ≤ 8 * r := hU_dist i hiU
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hproj_dist : distSqToFlat (ι (π i)) F ≤ 72 * (k : ℝ) ^ 2 * r := by
      rcases hU'_ray (π i) (Finset.mem_image.2 ⟨i, hiU, rfl⟩) hquad with heqv |
          ⟨w, hwE', t, ht0, htm₀, hray⟩
      · rw [heqv]
        have hv8 := hE'_dist v hvE'
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
        nlinarith only [hv8, hk2, hr_nn]
      · have htk : t ≤ (k : ℝ) := htm₀.trans (by exact_mod_cast hm₀_le)
        have hline : ∃ s : ℝ, ι (π i) = ι v + s • (ι w - ι v) :=
          ⟨t, by rw [hray, map_add, map_smul, map_sub]⟩
        have hdist_ray : ‖ι v - ι (π i)‖ ≤ (k : ℝ) * ‖ι v - ι w‖ := by
          have hsub : ι v - ι (π i) = (-t) • (ι w - ι v) := by
            rw [hray, map_add, map_smul, map_sub]; module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right htk (norm_nonneg _)
        have hline_bound := distSqToFlat_line_le F hk1 hline hdist_ray
        have hmax : max (distSqToFlat (ι v) F) (distSqToFlat (ι w) F) ≤ 8 * r :=
          max_le (hE'_dist v hvE') (hE'_dist w hwE')
        calc distSqToFlat (ι (π i)) F
            ≤ 9 * (k : ℝ) ^ 2 * max (distSqToFlat (ι v) F) (distSqToFlat (ι w) F) := hline_bound
          _ ≤ 9 * (k : ℝ) ^ 2 * (8 * r) := mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = 72 * (k : ℝ) ^ 2 * r := by ring
    set a := ‖P i - ι (π i)‖
    set c := distToFlat (ι (π i)) F
    have ha_sq : a ^ 2 ≤ 8 * r := by
      simpa only [a, hι_π, distSqToFlat_eq_norm_sub_sq] using hPiU
    have hc_sq : c ^ 2 ≤ 72 * (k : ℝ) ^ 2 * r := by
      simpa only [c, distSqToFlat_eq_sq] using hproj_dist
    have htri : distToFlat (P i) F ≤ a + c := distToFlat_triangle (P i) (ι (π i)) F
    have hsq : distSqToFlat (P i) F ≤ (a + c) ^ 2 := by
      rw [distSqToFlat_eq_sq]
      exact pow_le_pow_left₀ (distToFlat_nonneg _ _) htri 2
    have h3k_pos : 0 < 3 * (k : ℝ) := by linarith only [hk1]
    have hamgm : 2 * a * c ≤ 3 * (k : ℝ) * a ^ 2 + (3 * (k : ℝ))⁻¹ * c ^ 2 := by
      have h0 : 0 ≤ (3 * (k : ℝ) * a - c) ^ 2 := sq_nonneg _
      have h1 : 2 * (3 * (k : ℝ)) * a * c ≤ (3 * (k : ℝ)) ^ 2 * a ^ 2 + c ^ 2 := by
        linarith only [h0, show (3 * (k : ℝ) * a - c) ^ 2 =
          (3 * (k : ℝ)) ^ 2 * a ^ 2 - 2 * (3 * (k : ℝ)) * a * c + c ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h3k_pos.le)
      have hL : (3 * (k : ℝ))⁻¹ * (2 * (3 * (k : ℝ)) * a * c) = 2 * a * c := by field_simp
      have hR : (3 * (k : ℝ))⁻¹ * ((3 * (k : ℝ)) ^ 2 * a ^ 2 + c ^ 2) =
          3 * (k : ℝ) * a ^ 2 + (3 * (k : ℝ))⁻¹ * c ^ 2 := by field_simp
      linarith only [h2, hL, hR]
    have hterm1 : (1 + 3 * (k : ℝ)) * a ^ 2 ≤ (1 + 3 * (k : ℝ)) * (8 * r) :=
      mul_le_mul_of_nonneg_left ha_sq (by linarith only [hk1])
    have hterm2 : (1 + (3 * (k : ℝ))⁻¹) * c ^ 2 ≤
        (1 + (3 * (k : ℝ))⁻¹) * (72 * (k : ℝ) ^ 2 * r) :=
      mul_le_mul_of_nonneg_left hc_sq (by positivity)
    have hterm2_eq : (1 + (3 * (k : ℝ))⁻¹) * (72 * (k : ℝ) ^ 2 * r) =
        (72 * (k : ℝ) ^ 2 + 24 * (k : ℝ)) * r := by
      have hk0 : (k : ℝ) ≠ 0 := by linarith only [hk1]
      field_simp
      ring
    have hcomb : (1 + 3 * (k : ℝ)) * (8 * r) + (72 * (k : ℝ) ^ 2 + 24 * (k : ℝ)) * r ≤
        128 * (k : ℝ) ^ 2 * r := by
      have hpoly : 8 + 48 * (k : ℝ) + 72 * (k : ℝ) ^ 2 ≤ 128 * (k : ℝ) ^ 2 := by
        nlinarith only [hk1]
      have hlhs : (1 + 3 * (k : ℝ)) * (8 * r) + (72 * (k : ℝ) ^ 2 + 24 * (k : ℝ)) * r =
          (8 + 48 * (k : ℝ) + 72 * (k : ℝ) ^ 2) * r := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_right hpoly hr_nn
    have hexpand : (a + c) ^ 2 = a ^ 2 + 2 * a * c + c ^ 2 := by ring
    have hlin : a ^ 2 + (3 * (k : ℝ) * a ^ 2 + (3 * (k : ℝ))⁻¹ * c ^ 2) + c ^ 2 =
        (1 + 3 * (k : ℝ)) * a ^ 2 + (1 + (3 * (k : ℝ))⁻¹) * c ^ 2 := by ring
    linarith only [hsq, hexpand, hamgm, hlin, hterm1, hterm2, hterm2_eq, hcomb]
  -- Sum over `Q = closestPoints P F (3 * n / 4)`.
  set Q := closestPoints P F (3 * n / 4)
  have hQ_card : Q.card = 3 * n / 4 := by
    rw [card_closestPoints, min_eq_left (by omega)]
  rw [priceOn_eq_sum]
  calc ∑ q ∈ Q, distSqToFlat (P q) F
      ≤ ∑ _q ∈ Q, (128 * (k : ℝ) ^ 2 * r) :=
        Finset.sum_le_sum fun q hq ↦
          distSqToFlat_le_of_exists_subset_closestPoints P F hY_card hY_dist hq
    _ = (Q.card : ℝ) * (128 * (k : ℝ) ^ 2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (n : ℝ) / 4) * (128 * (k : ℝ) ^ 2 * r) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hQ_card]
        have hdiv : (3 * n / 4 : ℕ) * 4 ≤ 3 * n := Nat.div_mul_le_self (3 * n) 4
        have hdiv_r : ((3 * n / 4 : ℕ) : ℝ) * 4 ≤ 3 * (n : ℝ) := by exact_mod_cast hdiv
        linarith only [hdiv_r]
    _ = 96 * (k : ℝ) ^ 2 * ((n : ℝ) * r) := by ring

/-- **Lemma 3.1 (`\lemlab{r:sample}`, The Sampling Lemma):** Let `P` be a set of `n` points in
`ℝ^d`, `1 ≤ k`, `0 < δ ≤ 1`, and let `R` be a uniform random subset of `P` without replacement of
size `min n (samplingSize k δ)` (`samplingSize k δ = O(k^2 log(k / δ))`). Let `F = span(R)` and
let `Q` be the `⌊3 n / 4⌋` points of `P` closest to `F`. Then
`priceOn P Q F ≤ 96 * k^2 * optPrice P k` with probability at least `1 - δ`. -/
theorem sampling_lemma (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m := min n (samplingSize k δ)
    1 - δ ≤ ((uniformSubsetPMF n m).toOuterMeasure
      {R : Finset (Fin n) |
        let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
        priceOn P (closestPoints P F (3 * n / 4)) F ≤
          96 * (k : ℝ) ^ 2 * optPrice P k}).toReal := by
  classical
  intro m
  -- Case 1: `n ≤ samplingSize k δ`, so `m = n` and the sample equals all of `P`.
  by_cases hsmall : n ≤ samplingSize k δ
  · have hm : m = n := min_eq_left hsmall
    have hfail0 : (uniformSubsetPMF n m).toOuterMeasure
        {R : Finset (Fin n) |
          let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
          priceOn P (closestPoints P F (3 * n / 4)) F ≤
            96 * (k : ℝ) ^ 2 * optPrice P k}ᶜ = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro R hsupp hbad
      have hcard : R.card = n := by
        rw [card_eq_min_of_mem_support_uniformSubsetPMF hsupp, hm, min_self]
      have hRuniv : R = Finset.univ := Finset.eq_univ_of_card R (by simpa using hcard)
      have hprice0 : priceOn P (closestPoints P (Submodule.span ℝ (P '' (R : Set (Fin n))))
          (3 * n / 4)) (Submodule.span ℝ (P '' (R : Set (Fin n)))) = 0 := by
        rw [priceOn_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [distSqToFlat_eq_zero_iff]
        exact Submodule.subset_span ⟨i, hRuniv ▸ Finset.mem_univ i, rfl⟩
      have hge0 : 0 ≤ 96 * (k : ℝ) ^ 2 * optPrice P k :=
        mul_nonneg (by positivity) (optPrice_nonneg P k)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hbad
      linarith
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformSubsetPMF n m)
      {R : Finset (Fin n) |
        let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
        priceOn P (closestPoints P F (3 * n / 4)) F ≤ 96 * (k : ℝ) ^ 2 * optPrice P k}
    rw [hfail0, ENNReal.toReal_zero, add_zero] at hadd
    linarith
  -- Main case: `samplingSize k δ < n`, so `m = samplingSize k δ < n` and `n ≥ 5`.
  push Not at hsmall
  have hmn : m ≤ n := min_le_left _ _
  have hm_eq : m = samplingSize k δ := min_eq_right hsmall.le
  have hm_ge4 : 4 ≤ m := by rw [hm_eq, samplingSize]; omega
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  -- Step 1: Markov subset `U = {i | d_{F_opt}^2(P i) ≤ 8 r}` has `|U| ≥ (7 / 8) n`.
  set Fopt := optFlat P k
  set r := optPrice P k / (n : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg (optPrice_nonneg P k) hn_real.le
  set U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ distSqToFlat (P i) Fopt ≤ 8 * r
  set B : Finset (Fin n) := Finset.univ \ U
  have hB_card : 8 * B.card ≤ n := by
    by_cases hr0 : r = 0
    · have hopt0 : price P Fopt = 0 := by
        rw [price_optFlat_eq_optPrice]
        have : optPrice P k = r * (n : ℝ) := (div_mul_cancel₀ _ hn_real.ne').symm
        rw [this, hr0, zero_mul]
      have hBempty : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hnotU : i ∉ U := (Finset.mem_sdiff.1 hi).2
        have hgt : 8 * r < distSqToFlat (P i) Fopt := by
          simpa [U, not_le] using hnotU
        have hle : distSqToFlat (P i) Fopt ≤ price P Fopt := by
          rw [price_eq_sum]
          exact Finset.single_le_sum (fun j _ ↦ distSqToFlat_nonneg (P j) Fopt) (Finset.mem_univ i)
        linarith
      simp [hBempty]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have hsum_ge : (B.card : ℝ) * (8 * r) ≤ optPrice P k := by
        calc (B.card : ℝ) * (8 * r)
            = ∑ _i ∈ B, (8 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ B, distSqToFlat (P i) Fopt := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnotU : i ∉ U := (Finset.mem_sdiff.1 hi).2
              have hgt : 8 * r < distSqToFlat (P i) Fopt := by simpa [U, not_le] using hnotU
              exact hgt.le
          _ ≤ ∑ i : Fin n, distSqToFlat (P i) Fopt :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
                (fun _ _ _ ↦ distSqToFlat_nonneg _ _)
          _ = optPrice P k := by rw [← price_eq_sum, price_optFlat_eq_optPrice]
      have hnr : optPrice P k = (n : ℝ) * r := by
        simp only [r]; field_simp
      rw [hnr] at hsum_ge
      have hreal : 8 * (B.card : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast hreal
  have hU_card_ge : 7 * n ≤ 8 * U.card := by
    have hadd : B.card + U.card = n := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) U
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    omega
  have hU_pos : 0 < U.card := by omega
  -- Step 2: Set up `M = m / 2`, isometric coordinates `π : Fin n → ℝ^{m₀}` on `Fopt`, and `BadNet`.
  set M := m / 2
  have hm_even : m = 2 * M := by simp only [M, hm_eq, samplingSize]; omega
  have hM_even : (m + 1) / 2 = M := by omega
  have hM_ge2 : 2 ≤ M := by omega
  have hM_le_U : M ≤ U.card := by omega
  have hM_vc : Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4) ≤
      (M : ℝ) := by
    have hnat : ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24)
        (δ / 4)⌉₊ ≤ M := by
      have h1 : ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24)
          (δ / 4)⌉₊ ≤ max
            ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊
            ⌈Real.log (4 / δ) / Real.log 2⌉₊ := le_max_left _ _
      have h2 : M = max
          ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊
          ⌈Real.log (4 / δ) / Real.log 2⌉₊ + 2 := by
        simp only [M, hm_eq, samplingSize]; omega
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hM_hyp : Real.log (4 / δ) / Real.log 2 ≤ (M : ℝ) := by
    have hnat : ⌈Real.log (4 / δ) / Real.log 2⌉₊ ≤ M := by
      have h1 : ⌈Real.log (4 / δ) / Real.log 2⌉₊ ≤ max
          ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊
          ⌈Real.log (4 / δ) / Real.log 2⌉₊ := le_max_right _ _
      have h2 : M = max
          ⌈Cslib.MachineLearning.PACLearning.vcSampleSize (k ^ 2 + k + 1) (1 / 24) (δ / 4)⌉₊
          ⌈Real.log (4 / δ) / Real.log 2⌉₊ + 2 := by
        simp only [M, hm_eq, samplingSize]; omega
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  -- Isometric coordinates on `Fopt` (`m₀ = finrank ℝ Fopt ≤ k`).
  let b := stdOrthonormalBasis ℝ Fopt
  set m₀ := Module.finrank ℝ Fopt
  have hm₀_le : m₀ ≤ k := finrank_optFlat_le P k
  let π : Fin n → EuclideanSpace ℝ (Fin m₀) :=
    fun i ↦ b.repr (Fopt.orthogonalProjectionOnto (P i))
  let ι : EuclideanSpace ℝ (Fin m₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Fopt.subtype.comp b.repr.symm.toLinearMap
  have hι_π : ∀ i : Fin n, ι (π i) = Fopt.starProjection (P i) := fun i ↦ by
    change ((b.repr.symm (b.repr (Fopt.orthogonalProjectionOnto (P i))) : Fopt) :
      EuclideanSpace ℝ (Fin d)) = Fopt.starProjection (P i)
    simp
  have hι_norm : ∀ x : EuclideanSpace ℝ (Fin m₀), ‖ι x‖ = ‖x‖ := fun x ↦ by
    change ‖(b.repr.symm x : EuclideanSpace ℝ (Fin d))‖ = ‖x‖
    rw [Submodule.norm_coe, b.repr.symm.norm_map]
  -- Define the `(1/24)`-net failure event `BadNet` on subsets of `U`.
  let BadNet : Finset (Fin n) → Prop := fun R ↦
    ∃ g ∈ quadClass m₀,
      (U.card : ℝ) ≤ 24 * ((U.filter fun i ↦ g (π i) = true).card : ℝ) ∧
      ∀ i ∈ R, g (π i) = false
  have hBadNet_anti : ∀ {A₁ A₂ : Finset (Fin n)}, A₁ ⊆ A₂ → BadNet A₂ → BadNet A₁ := by
    intro A₁ A₂ hsub ⟨g, hg, hheavy, hall⟩
    exact ⟨g, hg, hheavy, fun i hi ↦ hall i (hsub hi)⟩
  -- Step 3: Hypergeometric failure bound `Pr[(S ∩ B).card ≥ M] ≤ δ / 4`.
  have hfail_hyp : ((uniformSubsetPMF n m).toOuterMeasure
      {S : Finset (Fin n) | M ≤ (S ∩ B).card}).toReal ≤ δ / 4 := by
    have h1 := prob_uniformSubset_inter_bad_le hmn B hB_card
    rw [hM_even] at h1
    have hpow : (1 / 2 : ℝ) ^ M ≤ δ / 4 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_le_iff₀ hlog2] at hM_hyp
      rw [one_div, inv_pow, inv_le_comm₀ (pow_pos two_pos M) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) M, Real.rpow_def_of_pos two_pos,
        ← Real.exp_log (show 0 < (δ / 4)⁻¹ by positivity), inv_div]
      exact Real.exp_le_exp.2 (by linarith)
    exact h1.trans hpow
  -- Step 4: ε-net failure bound on `{M ≤ (S ∩ U).card ∧ BadNet (S ∩ U)}` is `≤ δ / 4`.
  have hfail_net : ((uniformSubsetPMF n m).toOuterMeasure
      {S : Finset (Fin n) | M ≤ (S ∩ U).card ∧ BadNet (S ∩ U)}).toReal ≤ δ / 4 := by
    have hcond := prob_uniformSubset_inter_bad_net_le hmn U hM_le_U BadNet hBadNet_anti
    have hiid_nat := card_powersetCard_filter_le_iid U M BadNet hBadNet_anti
    have hU_pow_pos : (0 : ℝ) < (U.card : ℝ) ^ M := pow_pos (by exact_mod_cast hU_pos) M
    have hU_ch_pos : (0 : ℝ) < (U.card.choose M : ℝ) := by
      exact_mod_cast Nat.choose_pos hM_le_U
    have hiid_div : (((U.powersetCard M).filter BadNet).card : ℝ) / (U.card.choose M : ℝ) ≤
        ((Finset.univ.filter fun f : Fin M → {x // x ∈ U} ↦
            BadNet (Finset.univ.image fun j ↦ (f j).1)).card : ℝ) / ((U.card : ℝ) ^ M) := by
      rw [div_le_div_iff₀ hU_ch_pos hU_pow_pos]
      exact_mod_cast hiid_nat
    -- Apply `Cslib.MachineLearning.PACLearning.measure_pi_not_isEpsNet_le_of_vcSampleSize_le`.
    let Z := {x : Fin n // x ∈ U}
    have : Nonempty Z := by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hU_pos
      exact ⟨⟨x, hx⟩⟩
    let : MeasurableSpace Z := ⊤
    have : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
    let μZ : MeasureTheory.Measure Z := (Cslib.Probability.PMF.uniformOfFintype Z).toMeasure
    let G_U : Cslib.MachineLearning.PACLearning.ConceptClass Z Bool :=
      {h : Z → Bool | ∃ g ∈ quadClass m₀, h = fun z ↦ g (π z.1)}
    have hG_vc : ∀ W : Finset Z,
        Cslib.MachineLearning.PACLearning.SetShatters G_U (W : Set Z) →
        W.card ≤ k ^ 2 + k + 1 := by
      intro W hW
      have h1 := vcDim_pullback_quadClass_le (fun z : Z ↦ π z.1) W hW
      have h2 : m₀ ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hm₀_le 2
      omega
    have heps := Cslib.MachineLearning.PACLearning.measure_pi_not_isEpsNet_le_of_vcSampleSize_le
      μZ hG_vc (ε := 1 / 24) (δ := δ / 4) (by norm_num) (by norm_num) (by positivity)
      (by linarith) hM_vc
    -- Relate `Measure.pi (fun _ ↦ μZ)` to uniform counting on `Fin M → Z`.
    have hpi_eq : MeasureTheory.Measure.pi (fun _ : Fin M ↦ μZ) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin M → Z)).toMeasure := by
      have h1 : MeasureTheory.Measure.pi (fun _ : Fin M ↦ μZ) =
          (Cslib.Probability.PMF.pi (fun _ : Fin M ↦
            Cslib.Probability.PMF.uniformOfFintype Z)).toMeasure :=
        (Cslib.Probability.PMF.toMeasure_pi _).symm
      rw [h1]
      congr 1
      ext f
      simp only [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
        ← ENNReal.inv_pow, Nat.cast_pow]
    have hset_sub : {f : Fin M → Z | BadNet (Finset.univ.image fun j ↦ (f j).1)} ⊆
        {f : Fin M → Z | ¬ Cslib.MachineLearning.PACLearning.IsEpsNet μZ G_U (1 / 24) f} := by
      intro f ⟨g, hg, hheavy, hall⟩
      rw [Set.mem_ofPred_eq, Cslib.MachineLearning.PACLearning.not_isEpsNet_iff]
      refine ⟨fun z ↦ g (π z.1), ⟨g, hg, rfl⟩, ?_, fun j ↦ hall (f j).1
        (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)⟩
      rw [show μZ {z : Z | g (π z.1) = true} =
          ((Finset.univ.filter fun z : Z ↦ g (π z.1) = true).card : ℝ≥0∞) *
            (Fintype.card Z : ℝ≥0∞)⁻¹ from
        Cslib.Probability.PMF.toMeasure_uniformOfFintype .of_discrete]
      have hcard_eq : (Finset.univ.filter fun z : Z ↦ g (π z.1) = true).card =
          (U.filter fun i ↦ g (π i) = true).card := by
        refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
        · intro z hz
          exact Finset.mem_filter.2 ⟨z.2, (Finset.mem_filter.1 hz).2⟩
        · intro z₁ _ z₂ _ hEq; exact Subtype.ext hEq
        · intro i hi
          rcases Finset.mem_filter.1 hi with ⟨hiU, hgi⟩
          exact ⟨⟨i, hiU⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgi⟩, rfl⟩
      rw [hcard_eq, show Fintype.card Z = U.card from Fintype.card_coe U]
      have hdiv_real : (1 / 24 : ℝ) ≤
          ((U.filter fun i ↦ g (π i) = true).card : ℝ) / (U.card : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hU_pos)]
        linarith
      have hreal_enn := ENNReal.ofReal_le_ofReal hdiv_real
      conv_rhs at hreal_enn =>
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hU_pos), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, div_eq_mul_inv]
      exact hreal_enn
    have hmeas_le : (Cslib.Probability.PMF.uniformOfFintype (Fin M → Z)).toMeasure
        {f : Fin M → Z | BadNet (Finset.univ.image fun j ↦ (f j).1)} ≤ ENNReal.ofReal (δ / 4) := by
      rw [← hpi_eq]
      exact (MeasureTheory.measure_mono hset_sub).trans heps
    rw [Cslib.Probability.PMF.toMeasure_uniformOfFintype .of_discrete] at hmeas_le
    have hcard_Z : Fintype.card (Fin M → Z) = U.card ^ M := by
      simp [Z, Fintype.card_pi]
    rw [hcard_Z] at hmeas_le
    have htoReal : ((Finset.univ.filter fun f : Fin M → Z ↦
          BadNet (Finset.univ.image fun j ↦ (f j).1)).card : ℝ) / ((U.card : ℝ) ^ M) ≤ δ / 4 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow, ← div_eq_mul_inv] at h1
      simpa only [Set.mem_ofPred_eq] using h1
    exact (hcond.trans hiid_div).trans htoReal
  -- Step 5: Deterministic geometric consequence on good samples (via `sampling_geom_step`).
  have hgeom : ∀ S : Finset (Fin n), S ∈ (uniformSubsetPMF n m).support →
      (S ∩ B).card < M → ¬ BadNet (S ∩ U) →
      let F := Submodule.span ℝ (P '' (S : Set (Fin n)))
      priceOn P (closestPoints P F (3 * n / 4)) F ≤ 96 * (k : ℝ) ^ 2 * optPrice P k := by
    intro S hSsupp hSB_lt hNet
    have hScard : S.card = m := by
      rw [card_eq_min_of_mem_support_uniformSubsetPMF hSsupp, min_eq_left hmn]
    have hRcard : M < (S ∩ U).card := by
      have hdisj : Disjoint (S ∩ U) (S ∩ B) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
      have hunion : (S ∩ U) ∪ (S ∩ B) = S := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset (Finset.subset_univ U),
          Finset.inter_univ]
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, hScard] at hadd
      omega
    have hRne : (S ∩ U).Nonempty := Finset.card_pos.1 (by omega)
    have hNet' : ∀ g ∈ quadClass m₀,
        (U.card : ℝ) ≤ 24 * ((U.filter fun i ↦ g (π i) = true).card : ℝ) →
        ∃ i ∈ S ∩ U, g (π i) = true := by
      intro g hg hheavy
      by_contra hno
      push Not at hno
      exact hNet ⟨g, hg, hheavy, fun i hi ↦ Bool.eq_false_iff.2 (hno i hi)⟩
    have hnr : (n : ℝ) * r = optPrice P k := by simp only [r, mul_div_cancel₀ _ hn_real.ne']
    rw [← hnr]
    exact sampling_geom_step P hk hr_nn U S hU_card_ge
      (fun i hi ↦ (Finset.mem_filter.1 hi).2) hRne b hNet'
  -- Step 6: Union bound over the two failure events.
  set Good := {R : Finset (Fin n) |
    let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
    priceOn P (closestPoints P F (3 * n / 4)) F ≤ 96 * (k : ℝ) ^ 2 * optPrice P k}
  have hfail_sub : (uniformSubsetPMF n m).toOuterMeasure Goodᶜ ≤
      (uniformSubsetPMF n m).toOuterMeasure
        ({S | M ≤ (S ∩ B).card} ∪ {S | M ≤ (S ∩ U).card ∧ BadNet (S ∩ U)}) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun S ↦ ?_
    by_cases hbad : S ∈ Goodᶜ
    · by_cases hsupp : S ∈ (uniformSubsetPMF n m).support
      · have hmem_union :
            S ∈ {S | M ≤ (S ∩ B).card} ∪ {S | M ≤ (S ∩ U).card ∧ BadNet (S ∩ U)} := by
          by_cases hSB : M ≤ (S ∩ B).card
          · exact Or.inl hSB
          · right
            push Not at hSB
            have hScard : S.card = m := by
              rw [card_eq_min_of_mem_support_uniformSubsetPMF hsupp, min_eq_left hmn]
            have hdisj : Disjoint (S ∩ U) (S ∩ B) := Disjoint.mono
              Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
            have hunion : (S ∩ U) ∪ (S ∩ B) = S := by
              rw [← Finset.inter_union_distrib_left,
                Finset.union_sdiff_of_subset (Finset.subset_univ U), Finset.inter_univ]
            have hadd := Finset.card_union_of_disjoint hdisj
            rw [hunion, hScard] at hadd
            refine ⟨by omega, ?_⟩
            by_contra hNet
            exact hbad (hgeom S hsupp hSB hNet)
        simp [hbad, hmem_union]
      · have hz : uniformSubsetPMF n m S = 0 := by simpa [PMF.mem_support_iff] using hsupp
        simp [Set.indicator, hz]
    · simp [hbad]
  have hfail_le : ((uniformSubsetPMF n m).toOuterMeasure Goodᶜ).toReal ≤ δ := by
    have h1 := (hfail_sub.trans (MeasureTheory.measure_union_le _ _))
    have h2 := ENNReal.toReal_le_add h1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformSubsetPMF n m) Good
  linarith

end SamplingLemmaMain

end Papers.arxiv_1410_8802
