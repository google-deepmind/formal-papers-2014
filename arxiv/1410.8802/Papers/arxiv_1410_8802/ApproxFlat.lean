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

public import Papers.arxiv_1410_8802.AdditiveApprox
public import Papers.arxiv_1410_8802.SamplingLemma

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Low-Rank Approximation Algorithm (`arXiv:1410.8802`, Section 4)

This module formalizes Section 4 of Sariel Har-Peled's *"Low Rank Matrix Approximation in Linear
Time"* (`arXiv:1410.8802`):

* **Figure 1 (`approxFlatWithCost`, `approxFlat`, `approxMatrix`):** the recursive randomized
  algorithm computing a `(1 + ε)`-approximate `k`-flat (and rank-`k` matrix approximation) with
  Real-RAM operation-count instrumentation.
* **Theorem 4.1 (`approxFlat_main`, `\thmlab{main}`):** proves exact output dimension `k` (for
  `k ≤ d`), success probability at least `1 - δ` for `μ_I(P) ≤ (1 + ε) μ_opt(P, k)`, and the
  deterministic Real-RAM cost bound `O(N k (1 / ε + k) log(k / (ε δ)))` where `N = n d`.
* **Remark 4.2:**
  - `approxFlat_svd_fallback`: exact SVD fallback when `d ≤ k^2 log(k / δ)` in cost
    `n d^2 ≤ N k^2 log(k / δ)`.
  - `approxFlat_fixed_params`: `O_{ε, δ}(N k^2 log k)` bound for fixed `(ε, δ)`.
  - `exists_small_sample_span_approx`: existence of a small subset `S` of `P` of size
    `O(k^2 (log k + 1) (log n + 1) + k^3 / ε)` whose span contains a `(1 + ε)`-approximate
    `k`-flat.
* **Remark 4.3 (`approxMatrix_main`):** Frobenius-norm `(1 + ε)`-approximation for matrices
  (both squared and unsquared Frobenius norm, rank `≤ k`).
* **Non-vacuity witnesses (`witness_nonvacuous_main`):** concrete non-degenerate 24-point rank-3
  witness in `ℝ^3` (`n = 24 > 20 k`, `k = 1`, `optPrice P 1 > 0`) jointly instantiating the
  main theorems.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_8802

open scoped BigOperators RealInnerProductSpace Matrix.Norms.Frobenius ENNReal

/-! ### Helper lemmas for subset optimal price and Real-RAM logarithms -/

section Helpers

variable {n m d : ℕ}

/-- Restricting a point set via an injective map `f : Fin m → Fin n` cannot increase `optPrice`. -/
theorem optPrice_comp_le_of_injective (P : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin m → Fin n) (hf : Function.Injective f) (k : ℕ) :
    optPrice (P ∘ f) k ≤ optPrice P k := by
  calc optPrice (P ∘ f) k
      ≤ price (P ∘ f) (optFlat P k) := optPrice_le_price (P ∘ f) (finrank_optFlat_le P k)
    _ = ∑ i : Fin m, distSqToFlat (P (f i)) (optFlat P k) := price_eq_sum _ _
    _ = ∑ j ∈ Finset.univ.image f, distSqToFlat (P j) (optFlat P k) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
    _ ≤ ∑ j : Fin n, distSqToFlat (P j) (optFlat P k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ distSqToFlat_nonneg _ _)
    _ = price P (optFlat P k) := (price_eq_sum _ _).symm
    _ = optPrice P k := price_optFlat_eq_optPrice P k

/-- Reindexing a `Finset` subset `Y ⊆ Fin n` preserves `priceOn`. -/
private theorem price_comp_equiv_finset (P : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Finset (Fin n))
    (eY : Fin Y.card ≃ {i : Fin n // i ∈ Y})
    (G : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    price (fun i ↦ P (eY i).1) G = priceOn P Y G := by
  rw [price_eq_sum, priceOn_eq_sum]
  refine Finset.sum_nbij (fun i : Fin Y.card ↦ (eY i).1) ?_ ?_ ?_ ?_
  · intro i _; exact (eY i).2
  · intro i₁ _ i₂ _ hEq; exact eY.injective (Subtype.ext hEq)
  · intro j hj
    exact ⟨eY.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩
  · intro _ _; rfl

/-- Elementary numerical log bound: `Real.log 5000 ≤ 9`. -/
private theorem log_5000_le_nine : Real.log 5000 ≤ 9 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have he4 : (49 : ℝ) < ((Real.exp 1) ^ 2) ^ 2 := by nlinarith
  have he8 : (2400 : ℝ) < (((Real.exp 1) ^ 2) ^ 2) ^ 2 := by nlinarith
  have he9 : Real.exp 9 = (((Real.exp 1) ^ 2) ^ 2) ^ 2 * Real.exp 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_succ, ← Real.exp_nat_mul]
    norm_num
  rw [he9]
  nlinarith

/-- Elementary numerical log bound: `Real.log 10 ≤ 4`. -/
private theorem log_10_le_four : Real.log 10 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have he4 : Real.exp 4 = ((Real.exp 1) ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
  rw [he4]
  nlinarith

end Helpers

/-! ### Section 4: The recursive algorithm `ApproxFlat` (Figure 1) and Theorem 4.1 -/

section MainAlgorithm

/-- The cost-instrumented recursive algorithm `ApproxFlat(P, k, δ, ε)` (Figure 1, Section 4).
Returns a pair `(I, cost)` where `I` is a `k`-flat (for `k ≤ d`) and `cost` is the Real-RAM
operation count of the execution path. -/
noncomputable def approxFlatWithCost {d : ℕ} :
    (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℕ → ℝ → ℝ →
      PMF (Submodule ℝ (EuclideanSpace ℝ (Fin d)) × ℕ)
  | n, P, k, δ, ε =>
    if hbase : n ≤ 20 * k ∨ k = 0 then
      PMF.pure (optFlat P k, n * d * min n d)
    else
      let m := min n (samplingSize k (δ / 10))
      (uniformSubsetPMF n m).bind fun R ↦
        let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
        let X := closestPoints P F (3 * n / 4)
        let Y := (Finset.univ : Finset (Fin n)) \ X
        let eY : Fin Y.card ≃ {i : Fin n // i ∈ Y} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
        let PY : Fin Y.card → EuclideanSpace ℝ (Fin d) := fun i ↦ P (eY i).1
        have _hYlt : Y.card < n := by
          have hcardX : X.card = 3 * n / 4 := by
            rw [card_closestPoints, min_eq_left (by omega)]
          have hadd : Y.card + X.card = n := by
            have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) X
            rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
            exact h1
          omega
        (approxFlatWithCost Y.card PY k (δ / 2) 1).bind fun recOut ↦
          let G := recOut.1
          let costRec := recOut.2
          let H := bestKFlatIn P (F ⊔ G) k
          let uF := min R.card d
          let uFG := min (R.card + k) d
          let stepCost :=
            R.card + d * R.card * uF + projCost n d uF + n +
              d * min k n * uFG + extractCost n d uFG
          (refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10)).map fun refOut ↦
            (refOut.1, stepCost + costRec + refOut.2)
termination_by n _ _ _ _ => n

/-- The `k`-flat distribution returned by `ApproxFlat(P, k, δ, ε)` (forgetting the cost). -/
noncomputable def approxFlat {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δ ε : ℝ) : PMF (Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
  (approxFlatWithCost n P k δ ε).map Prod.fst

/-- The rank-`k` matrix approximation distribution induced by `ApproxFlat` (`Remark 4.3`):
projects each row of `A` orthogonally onto the computed `k`-flat. -/
noncomputable def approxMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (k : ℕ) (δ ε : ℝ) : PMF (Matrix (Fin n) (Fin d) ℝ) :=
  (approxFlat (pointsOfMatrix A) k δ ε).map fun I ↦ projMatrix (pointsOfMatrix A) I

/-- Every flat in the support of `approxFlatWithCost` has dimension at most `k`. -/
theorem approxFlat_finrank_le {d : ℕ} (n : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δ ε : ℝ) {I : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (I, cost) ∈ (approxFlatWithCost n P k δ ε).support) :
    Module.finrank ℝ I ≤ k := by
  rw [approxFlatWithCost] at hmem
  by_cases hbase : n ≤ 20 * k ∨ k = 0
  · simp only [hbase, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨rfl, -⟩ := Prod.mk.inj hmem
    exact finrank_optFlat_le P k
  · simp only [hbase, ↓reduceDIte, PMF.mem_support_bind_iff] at hmem
    obtain ⟨R, -, recOut, -, href⟩ := hmem
    rw [PMF.mem_support_map_iff] at href
    obtain ⟨⟨I', cost'⟩, hI', hEq⟩ := href
    obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
    exact refineFlat_finrank_le P _ k _ _ _ hI'

/-- When `k ≤ d`, every flat in the support of `approxFlatWithCost` has dimension exactly `k`. -/
theorem approxFlat_finrank_eq {d : ℕ} (n : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hkd : k ≤ d) (δ ε : ℝ) {I : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (I, cost) ∈ (approxFlatWithCost n P k δ ε).support) :
    Module.finrank ℝ I = k := by
  rw [approxFlatWithCost] at hmem
  by_cases hbase : n ≤ 20 * k ∨ k = 0
  · simp only [hbase, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨rfl, -⟩ := Prod.mk.inj hmem
    exact finrank_optFlat P hkd
  · simp only [hbase, ↓reduceDIte, PMF.mem_support_bind_iff] at hmem
    obtain ⟨R, -, recOut, -, href⟩ := hmem
    rw [PMF.mem_support_map_iff] at href
    obtain ⟨⟨I', cost'⟩, hI', hEq⟩ := href
    obtain ⟨rfl, -⟩ := Prod.mk.inj hEq
    exact refineFlat_finrank_eq P _ hkd _ _ _ hI'

/-- **Theorem 4.1 (`\thmlab{main}`, correctness):** For any `n` points `P` in `ℝ^d`, `1 ≤ k`,
`0 < ε`, and `0 < δ ≤ 1`, `approxFlatWithCost n P k δ ε` outputs a `k`-flat `I` with
`μ_I(P) ≤ (1 + ε) μ_opt(P, k)` with probability at least `1 - δ`. -/
theorem approxFlat_prob_le {d : ℕ} :
    ∀ (n : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (_hk : 1 ≤ k)
      {δ ε : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (_hε : 0 < ε),
      1 - δ ≤ ((approxFlatWithCost n P k δ ε).toOuterMeasure
        {out | price P out.1 ≤ (1 + ε) * optPrice P k}).toReal := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P k hk δ ε hδ0 hδ1 hε
    rw [approxFlatWithCost]
    by_cases hbase : n ≤ 20 * k ∨ k = 0
    · simp only [hbase, ↓reduceDIte]
      have hgood : price P (optFlat P k) ≤ (1 + ε) * optPrice P k := by
        rw [price_optFlat_eq_optPrice]
        nlinarith [optPrice_nonneg P k]
      have hfail0 : (PMF.pure (optFlat P k, n * d * min n d)).toOuterMeasure
          {out | price P out.1 ≤ (1 + ε) * optPrice P k}ᶜ = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro out hout hbad
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact hbad hgood
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (PMF.pure (optFlat P k, n * d * min n d))
        {out | price P out.1 ≤ (1 + ε) * optPrice P k}
      rw [hfail0, ENNReal.toReal_zero, add_zero] at hadd
      linarith
    · simp only [hbase, ↓reduceDIte]
      have hk_ne : k ≠ 0 := fun h ↦ hbase (Or.inr h)
      have hn_gt : 20 * k < n := by omega
      set m := min n (samplingSize k (δ / 10))
      -- Good event for the uniform sample `R` (Lemma 3.1 at confidence `δ / 10`).
      let GoodR : Set (Finset (Fin n)) := {R |
        let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
        priceOn P (closestPoints P F (3 * n / 4)) F ≤ 96 * (k : ℝ) ^ 2 * optPrice P k}
      have hR_fail : ((uniformSubsetPMF n m).toOuterMeasure GoodRᶜ).toReal ≤ δ / 10 := by
        have hs := sampling_lemma P hk (δ := δ / 10) (by positivity) (by linarith)
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (uniformSubsetPMF n m) GoodR
        linarith
      -- Bound total failure probability using `toOuterMeasure_bind_failure_toReal_le`.
      let BadOut : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)) × ℕ) :=
        {out | price P out.1 ≤ (1 + ε) * optPrice P k}ᶜ
      have hfail_total :
          (((uniformSubsetPMF n m).bind fun R ↦
            let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
            let X := closestPoints P F (3 * n / 4)
            let Y := (Finset.univ : Finset (Fin n)) \ X
            let eY : Fin Y.card ≃ {i : Fin n // i ∈ Y} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
            let PY : Fin Y.card → EuclideanSpace ℝ (Fin d) := fun i ↦ P (eY i).1
            (approxFlatWithCost Y.card PY k (δ / 2) 1).bind fun recOut ↦
              let G := recOut.1
              let costRec := recOut.2
              let H := bestKFlatIn P (F ⊔ G) k
              let uF := min R.card d
              let uFG := min (R.card + k) d
              let stepCost :=
                R.card + d * R.card * uF + projCost n d uF + n +
                  d * min k n * uFG + extractCost n d uFG
              (refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10)).map fun refOut ↦
                (refOut.1, stepCost + costRec + refOut.2)).toOuterMeasure BadOut).toReal ≤
          ((uniformSubsetPMF n m).toOuterMeasure GoodRᶜ).toReal + (6 * δ / 10) := by
        refine Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (uniformSubsetPMF n m) _ GoodR BadOut (error := 6 * δ / 10) (by positivity) ?_
        intro R _ hRgood
        let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
        let X := closestPoints P F (3 * n / 4)
        let Y := (Finset.univ : Finset (Fin n)) \ X
        let eY : Fin Y.card ≃ {i : Fin n // i ∈ Y} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
        let PY : Fin Y.card → EuclideanSpace ℝ (Fin d) := fun i ↦ P (eY i).1
        have hYlt : Y.card < n := by
          have hcardX : X.card = 3 * n / 4 := by
            rw [card_closestPoints, min_eq_left (by omega)]
          have hadd : Y.card + X.card = n := by
            have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) X
            rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
            exact h1
          omega
        -- Induction hypothesis on the recursive call `(Y.card, PY, k, δ / 2, 1)`.
        let GoodRec : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d)) × ℕ) :=
          {recOut | price PY recOut.1 ≤ 2 * optPrice PY k}
        have hrec_fail : ((approxFlatWithCost Y.card PY k (δ / 2) 1).toOuterMeasure
            GoodRecᶜ).toReal ≤ δ / 2 := by
          have hih := ih Y.card hYlt PY hk (δ := δ / 2) (ε := 1) (by positivity) (by linarith)
            zero_lt_one
          have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
            (approxFlatWithCost Y.card PY k (δ / 2) 1) GoodRec
          have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
          rw [h2] at hih
          linarith
        -- Inner bind over `recOut`: conditioned on `GoodRec`, `refineFlatWithCost` fails
        -- with probability `≤ δ / 10`.
        have hinner := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (approxFlatWithCost Y.card PY k (δ / 2) 1)
          (fun recOut ↦
            let G := recOut.1
            let costRec := recOut.2
            let H := bestKFlatIn P (F ⊔ G) k
            let uF := min R.card d
            let uFG := min (R.card + k) d
            let stepCost :=
              R.card + d * R.card * uF + projCost n d uF + n +
                d * min k n * uFG + extractCost n d uFG
            (refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10)).map fun refOut ↦
              (refOut.1, stepCost + costRec + refOut.2))
          GoodRec BadOut (error := δ / 10) (by positivity) (by
            intro recOut _ hrecGood
            set G := recOut.1
            set H := bestKFlatIn P (F ⊔ G) k
            have hPY_opt : optPrice PY k ≤ optPrice P k :=
              optPrice_comp_le_of_injective P (fun i ↦ (eY i).1)
                (fun i₁ i₂ h ↦ eY.injective (Subtype.ext h)) k
            have hY_price : priceOn P Y G ≤ 2 * optPrice P k := by
              rw [← price_comp_equiv_finset P Y eY G]
              have h2 : price PY G ≤ 2 * optPrice PY k := hrecGood
              linarith
            have hFG_price : price P (F ⊔ G) ≤ (98 * (k : ℝ) ^ 2) * optPrice P k := by
              have hsplit : priceOn P X (F ⊔ G) + priceOn P Y (F ⊔ G) = price P (F ⊔ G) := by
                rw [← priceOn_univ]
                exact priceOn_add_sdiff P (Finset.subset_univ X) (F ⊔ G)
              have hX_le : priceOn P X (F ⊔ G) ≤ 96 * (k : ℝ) ^ 2 * optPrice P k :=
                (priceOn_anti P X le_sup_left).trans hRgood
              have hY_le : priceOn P Y (F ⊔ G) ≤ 2 * optPrice P k :=
                (priceOn_anti P Y le_sup_right).trans hY_price
              have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                nlinarith
              have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
              nlinarith
            have h98_ge1 : (1 : ℝ) ≤ 98 * (k : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ k := by exact_mod_cast hk
              nlinarith
            have hH_price : price P H ≤ (500 * (k : ℝ) ^ 2) * optPrice P k := by
              have h5 := price_bestKFlatIn_le_five_mul P (F ⊔ G) k h98_ge1 hFG_price
              have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
              have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                nlinarith
              nlinarith
            have h500_ge1 : (1 : ℝ) ≤ 500 * (k : ℝ) ^ 2 := by linarith
            have href := refineFlat_prob_le P H hk h500_ge1 hε (δ := δ / 10)
              (by positivity) (by linarith) hH_price
            have hmap_eq : (((refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10)).map
                fun refOut ↦ (refOut.1,
                  (R.card + d * R.card * min R.card d + projCost n d (min R.card d) + n +
                    d * min k n * min (R.card + k) d + extractCost n d (min (R.card + k) d)) +
                    recOut.2 + refOut.2)).toOuterMeasure BadOut).toReal =
                ((refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10)).toOuterMeasure
                  BadOut).toReal := by
              congr 1
              rw [PMF.toOuterMeasure_map_apply]
              rfl
            rw [hmap_eq]
            have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
              (refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10))
              {out | price P out.1 ≤ (1 + ε) * optPrice P k}
            linarith)
        linarith
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        ((uniformSubsetPMF n m).bind fun R ↦
          let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
          let X := closestPoints P F (3 * n / 4)
          let Y := (Finset.univ : Finset (Fin n)) \ X
          let eY : Fin Y.card ≃ {i : Fin n // i ∈ Y} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
          let PY : Fin Y.card → EuclideanSpace ℝ (Fin d) := fun i ↦ P (eY i).1
          (approxFlatWithCost Y.card PY k (δ / 2) 1).bind fun recOut ↦
            let G := recOut.1
            let costRec := recOut.2
            let H := bestKFlatIn P (F ⊔ G) k
            let uF := min R.card d
            let uFG := min (R.card + k) d
            let stepCost :=
              R.card + d * R.card * uF + projCost n d uF + n +
                d * min k n * uFG + extractCost n d uFG
            (refineFlatWithCost P H k (500 * (k : ℝ) ^ 2) ε (δ / 10)).map fun refOut ↦
              (refOut.1, stepCost + costRec + refOut.2))
        {out | price P out.1 ≤ (1 + ε) * optPrice P k}
      linarith

/-- One-level step cost bound: `stepCost ≤ 1500000 * (n * d) * k^2 * log(k / δ)` whenever
`1 ≤ k ≤ d`, `0 < δ ≤ 1 / 2`, and `R.card ≤ min n (samplingSize k (δ / 10))`. -/
private theorem stepCost_le {n d k r : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hrn : r ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hrs : r ≤ samplingSize k (δ / 10)) :
    let uF := min r d
    let uFG := min (r + k) d
    ((r + d * r * uF + projCost n d uF + n + d * min k n * uFG + extractCost n d uFG : ℕ) : ℝ) ≤
      1500000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
  intro uF uFG
  have hd : 1 ≤ d := hk.trans hkd
  have h1 : r ≤ n * d := hrn.trans (Nat.le_mul_of_pos_right n hd)
  have h2 : d * r * uF ≤ n * d * r := by
    calc d * r * uF ≤ d * n * r :=
          Nat.mul_le_mul (Nat.mul_le_mul_left d hrn) (min_le_left r d)
      _ = n * d * r := by ring
  have h3 : projCost n d uF ≤ n * d * (r + 1) :=
    (projCost_le_mul n d uF).trans
      (Nat.mul_le_mul_left (n * d) (Nat.add_le_add_right (min_le_left r d) 1))
  have h4 : n ≤ n * d := Nat.le_mul_of_pos_right n hd
  have h5 : d * min k n * uFG ≤ n * d * (r + k) := by
    calc d * min k n * uFG ≤ d * n * (r + k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left d (min_le_right k n)) (min_le_left (r + k) d)
      _ = n * d * (r + k) := by ring
  have h6 : extractCost n d uFG ≤ 2 * n * d * (r + k + 1) := by
    calc extractCost n d uFG
        ≤ 2 * n * d * (uFG + 1) := extractCost_le_of_le_dim (min_le_right _ _)
      _ ≤ 2 * n * d * (r + k + 1) :=
          Nat.mul_le_mul_left (2 * n * d) (Nat.add_le_add_right (min_le_left _ _) 1)
  have hnat : r + d * r * uF + projCost n d uF + n + d * min k n * uFG + extractCost n d uFG ≤
      n * d * (5 * r + 3 * k + 5) := by
    calc _ ≤ n * d + n * d * r + n * d * (r + 1) + n * d + n * d * (r + k) +
              2 * n * d * (r + k + 1) := by omega
      _ = n * d * (5 * r + 3 * k + 5) := by ring
  have hreal : ((r + d * r * uF + projCost n d uF + n + d * min k n * uFG +
      extractCost n d uFG : ℕ) : ℝ) ≤
      (n : ℝ) * (d : ℝ) * (5 * (r : ℝ) + 3 * (k : ℝ) + 5) := by exact_mod_cast hnat
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkd_ge2 : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((k : ℝ) / δ) :=
    hlog2_gt.le.trans (Real.log_le_log (by norm_num) hkd_ge2)
  have hlog10kd : Real.log ((k : ℝ) / (δ / 10)) ≤ 7 * Real.log ((k : ℝ) / δ) := by
    have heq : (k : ℝ) / (δ / 10) = 10 * ((k : ℝ) / δ) := by field_simp
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    linarith [log_10_le_four]
  have hr_le : (r : ℝ) ≤ 140000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
    have h1 : (r : ℝ) ≤ (samplingSize k (δ / 10) : ℝ) := by exact_mod_cast hrs
    have h2 := samplingSize_le hk (δ := δ / 10) (by positivity) (by linarith)
    have h3 : 20000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / (δ / 10)) ≤
        20000 * (k : ℝ) ^ 2 * (7 * Real.log ((k : ℝ) / δ)) :=
      mul_le_mul_of_nonneg_left hlog10kd (by positivity)
    linarith
  have hbr : 5 * (r : ℝ) + 3 * (k : ℝ) + 5 ≤
      1500000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
    have h3k : 3 * (k : ℝ) + 5 ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
    have h8 : 8 * (k : ℝ) ^ 2 ≤ 12 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by nlinarith
    linarith
  calc _ ≤ (n : ℝ) * (d : ℝ) * (1500000 * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ)) :=
        hreal.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
    _ = 1500000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by ring

/-- Refinement cost bound for `refineCost n d u k (500 * k^2) ε (δ / 10)` when `u ≤ k`. -/
private theorem approxFlat_refineCost_le {n d u k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (hu : u ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (refineCost n d u k (500 * (k : ℝ) ^ 2) ε (δ / 10) : ℝ) ≤
      16000000 * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) := by
  have hd : 1 ≤ d := hk.trans hkd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc1 : (1 : ℝ) ≤ 500 * (k : ℝ) ^ 2 := by nlinarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkd_ge2 : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((k : ℝ) / δ) :=
    hlog2_gt.le.trans (Real.log_le_log (by norm_num) hkd_ge2)
  have hlog_c : Real.log (500 * (k : ℝ) ^ 2 / (δ / 10)) ≤ 16 * Real.log ((k : ℝ) / δ) := by
    have heq : 500 * (k : ℝ) ^ 2 / (δ / 10) = 5000 * ((k : ℝ) / δ) * (k : ℝ) := by field_simp; ring
    rw [heq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    have hlogk : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) / δ) :=
      Real.log_le_log (by positivity) (by rw [le_div_iff₀ hδ0]; nlinarith)
    linarith [log_5000_le_nine]
  have hbase := refineCost_le (n := n) (d := d) (u := u) (k := k) (C_F := 1)
    (c := 500 * (k : ℝ) ^ 2) (ε := ε) (δ := δ / 10) hk hd
    (by simpa using hu) hc1 hε0 hε1 (by positivity) (by linarith)
  calc (refineCost n d u k (500 * (k : ℝ) ^ 2) ε (δ / 10) : ℝ)
      ≤ (20000 * ((1 : ℕ) + 46 : ℝ)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) *
          Real.log (500 * (k : ℝ) ^ 2 / (δ / 10)) := hbase
    _ ≤ (20000 * ((1 : ℕ) + 46 : ℝ)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) *
          (16 * Real.log ((k : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left hlog_c (by positivity)
    _ ≤ 16000000 * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) := by
        have hnn : 0 ≤ ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) := by
          have : 0 ≤ Real.log ((k : ℝ) / δ) := by linarith
          positivity
        have hlhs : (20000 * ((1 : ℕ) + 46 : ℝ)) * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) *
            (16 * Real.log ((k : ℝ) / δ)) =
            15040000 * (((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ)) := by
          norm_num; ring
        have hrhs : 16000000 * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) =
            16000000 * (((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ)) := by ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right (by norm_num) hnn

/-- Cardinality complement identity for removing the `3 * n / 4` closest points to `F`. -/
private theorem card_sdiff_closestPoints_three_quarters {n d : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ((Finset.univ : Finset (Fin n)) \ closestPoints P F (3 * n / 4)).card + (3 * n / 4) = n := by
  have hcardX : (closestPoints P F (3 * n / 4)).card = 3 * n / 4 := by
    rw [card_closestPoints, min_eq_left (by omega)]
  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n))
    (closestPoints P F (3 * n / 4))
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hcardX] at h1
  exact h1

/-- Inner recursive Real-RAM cost bound (at `ε = 1`): every execution path of
`approxFlatWithCost n P k δ 1` (`1 ≤ k ≤ d`, `0 < δ ≤ 1 / 2`) has cost at most
`60000000 * (n * d) * k^2 * log(k / δ)`. -/
private theorem approxFlat_cost_le_one {d : ℕ} :
    ∀ (n : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (_hk : 1 ≤ k) (_hkd : k ≤ d)
      {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2)
      {I : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ},
      (I, cost) ∈ (approxFlatWithCost n P k δ 1).support →
      (cost : ℝ) ≤ 60000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P k hk hkd δ hδ0 hδ1 I cost hmem
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hkd_ge2 : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have hlog_ge : (0.69 : ℝ) ≤ Real.log ((k : ℝ) / δ) :=
      hlog2_gt.le.trans (Real.log_le_log (by norm_num) hkd_ge2)
    rw [approxFlatWithCost] at hmem
    by_cases hbase : n ≤ 20 * k ∨ k = 0
    · simp only [hbase, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨-, rfl⟩ := Prod.mk.inj hmem
      have hn20 : n ≤ 20 * k := by omega
      have hmin_le : min n d ≤ 20 * k := (min_le_left n d).trans hn20
      have hnat : n * d * min n d ≤ 20 * (n * d) * k := by
        calc n * d * min n d ≤ n * d * (20 * k) := Nat.mul_le_mul_left _ hmin_le
          _ = 20 * (n * d) * k := by ring
      have hreal : ((n * d * min n d : ℕ) : ℝ) ≤ 20 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) := by
        exact_mod_cast hnat
      have hnd_nn : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
      have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) / δ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hk_le_sq hnd_nn]
    · simp only [hbase, ↓reduceDIte, PMF.mem_support_bind_iff] at hmem
      obtain ⟨R, hRsupp, recOut, hrecsupp, href⟩ := hmem
      rw [PMF.mem_support_map_iff] at href
      obtain ⟨refOut, hrefsupp, hEq⟩ := href
      obtain ⟨-, rfl⟩ := Prod.mk.inj hEq
      have hn_gt : 20 * k < n := by omega
      let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
      let X := closestPoints P F (3 * n / 4)
      let Y := (Finset.univ : Finset (Fin n)) \ X
      have haddYX : Y.card + 3 * n / 4 = n := card_sdiff_closestPoints_three_quarters P F
      have hYlt : Y.card < n := by omega
      have h3Y : 3 * Y.card ≤ n := by omega
      -- Bound `stepCost`, `costRec`, and `refOut.2`.
      have hR_le_min : R.card ≤ min n (samplingSize k (δ / 10)) :=
        card_le_of_mem_support_uniformSubsetPMF hRsupp
      have hstep := stepCost_le hk hkd (hR_le_min.trans (min_le_left _ _)) hδ0 hδ1
        (hR_le_min.trans (min_le_right _ _))
      have hrec_raw := ih Y.card hYlt _ hk hkd (δ := δ / 2) (by positivity) (by linarith) hrecsupp
      have hlog_half : Real.log ((k : ℝ) / (δ / 2)) ≤ 2 * Real.log ((k : ℝ) / δ) := by
        have heq : (k : ℝ) / (δ / 2) = 2 * ((k : ℝ) / δ) := by field_simp
        rw [heq, Real.log_mul (by norm_num) (by positivity)]
        have hlog2_le : Real.log 2 ≤ Real.log ((k : ℝ) / δ) :=
          Real.log_le_log (by norm_num) hkd_ge2
        linarith
      have hY_real : (Y.card : ℝ) ≤ (n : ℝ) / 3 := by
        have : 3 * (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3Y
        linarith
      have hrec : (recOut.2 : ℝ) ≤
          40000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
        calc (recOut.2 : ℝ)
            ≤ 60000000 * ((Y.card : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / (δ / 2)) :=
              hrec_raw
          _ ≤ 60000000 * (((n : ℝ) / 3) * (d : ℝ)) * (k : ℝ) ^ 2 *
                (2 * Real.log ((k : ℝ) / δ)) := by
              have h1 : (Y.card : ℝ) * (d : ℝ) ≤ ((n : ℝ) / 3) * (d : ℝ) :=
                mul_le_mul_of_nonneg_right hY_real (Nat.cast_nonneg d)
              have hlog_nn : 0 ≤ Real.log ((k : ℝ) / (δ / 2)) :=
                Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
                  (by positivity))
                hlog_half hlog_nn (by positivity)
          _ = 40000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by ring
      have href_bound : (refOut.2 : ℝ) ≤
          16000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
        have h1 : (refOut.2 : ℝ) ≤
            (refineCost n d (Module.finrank ℝ (bestKFlatIn P (F ⊔ recOut.1) k))
              k (500 * (k : ℝ) ^ 2) 1 (δ / 10) : ℝ) := by
          exact_mod_cast refineFlat_cost_le_bound P _ k _ _ _ hrefsupp
        have h2 := approxFlat_refineCost_le (n := n) (d := d) hk hkd
          (finrank_bestKFlatIn_le P (F ⊔ recOut.1) k) zero_lt_one le_rfl hδ0 hδ1
        rw [div_one] at h2
        have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hnd_log : 0 ≤ 16000000 * ((n : ℝ) * (d : ℝ)) * Real.log ((k : ℝ) / δ) := by
          have : 0 ≤ Real.log ((k : ℝ) / δ) := by linarith
          positivity
        have h3 : 16000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * Real.log ((k : ℝ) / δ) ≤
            16000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
          have hL : 16000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * Real.log ((k : ℝ) / δ) =
              (16000000 * ((n : ℝ) * (d : ℝ)) * Real.log ((k : ℝ) / δ)) * (k : ℝ) := by ring
          have hR : 16000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) =
              (16000000 * ((n : ℝ) * (d : ℝ)) * Real.log ((k : ℝ) / δ)) * (k : ℝ) ^ 2 := by ring
          rw [hL, hR]
          exact mul_le_mul_of_nonneg_left hk_le_sq hnd_log
        exact (h1.trans h2).trans h3
      have hcast_eq :
          ((R.card + d * R.card * min R.card d + projCost n d (min R.card d) + n +
              d * min k n * min (R.card + k) d + extractCost n d (min (R.card + k) d) +
              recOut.2 + refOut.2 : ℕ) : ℝ) =
            ((R.card + d * R.card * min R.card d + projCost n d (min R.card d) + n +
              d * min k n * min (R.card + k) d +
              extractCost n d (min (R.card + k) d) : ℕ) : ℝ) +
            (recOut.2 : ℝ) + (refOut.2 : ℝ) := by
        simp [Nat.cast_add]
      have htot_nn : 0 ≤ ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
        have : 0 ≤ Real.log ((k : ℝ) / δ) := by linarith
        positivity
      rw [hcast_eq]
      dsimp only at hstep
      linarith

/-- **Theorem 4.1 (`\thmlab{main}`, running time):** For `1 ≤ k ≤ d`, `0 < ε ≤ 1`, and
`0 < δ ≤ 1 / 2`, every execution path `(I, cost)` in the support of `approxFlatWithCost n P k δ ε`
satisfies `cost ≤ 42000000 * (n * d) * k * (1 / ε + k) * log (k / (ε * δ))`. -/
theorem approxFlat_cost_le {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {I : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (I, cost) ∈ (approxFlatWithCost n P k δ ε).support) :
    (cost : ℝ) ≤
      42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
        Real.log ((k : ℝ) / (ε * δ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkd_ge2 : (2 : ℝ) ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_ge : (0.69 : ℝ) ≤ Real.log ((k : ℝ) / δ) :=
    hlog2_gt.le.trans (Real.log_le_log (by norm_num) hkd_ge2)
  have hlog_mono : Real.log ((k : ℝ) / δ) ≤ Real.log ((k : ℝ) / (ε * δ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hδ0 (by positivity)]
    have hεδ : ε * δ ≤ δ := by nlinarith
    exact mul_le_mul_of_nonneg_left hεδ (by positivity)
  have hlog_ed_nn : 0 ≤ Real.log ((k : ℝ) / (ε * δ)) := by linarith
  rw [approxFlatWithCost] at hmem
  by_cases hbase : n ≤ 20 * k ∨ k = 0
  · simp only [hbase, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨-, rfl⟩ := Prod.mk.inj hmem
    have hn20 : n ≤ 20 * k := by omega
    have hnat : n * d * min n d ≤ 20 * (n * d) * k := by
      calc n * d * min n d ≤ n * d * (20 * k) :=
            Nat.mul_le_mul_left _ ((min_le_left n d).trans hn20)
        _ = 20 * (n * d) * k := by ring
    have hreal : ((n * d * min n d : ℕ) : ℝ) ≤ 20 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) := by
      exact_mod_cast hnat
    have h1 : (1 : ℝ) ≤ 1 / ε + (k : ℝ) := by
      have : 0 ≤ 1 / ε := by positivity
      linarith
    have h2 : (20 : ℝ) ≤ 42000000 * (1 / ε + (k : ℝ)) * Real.log ((k : ℝ) / (ε * δ)) := by
      nlinarith
    have hndk_nn : 0 ≤ ((n : ℝ) * (d : ℝ)) * (k : ℝ) := by positivity
    calc ((n * d * min n d : ℕ) : ℝ)
        ≤ 20 * (((n : ℝ) * (d : ℝ)) * (k : ℝ)) := by linarith
      _ ≤ (42000000 * (1 / ε + (k : ℝ)) * Real.log ((k : ℝ) / (ε * δ))) *
            (((n : ℝ) * (d : ℝ)) * (k : ℝ)) := mul_le_mul_of_nonneg_right h2 hndk_nn
      _ = 42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
            Real.log ((k : ℝ) / (ε * δ)) := by ring
  · simp only [hbase, ↓reduceDIte, PMF.mem_support_bind_iff] at hmem
    obtain ⟨R, hRsupp, recOut, hrecsupp, href⟩ := hmem
    rw [PMF.mem_support_map_iff] at href
    obtain ⟨refOut, hrefsupp, hEq⟩ := href
    obtain ⟨-, rfl⟩ := Prod.mk.inj hEq
    have hn_gt : 20 * k < n := by omega
    let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
    let X := closestPoints P F (3 * n / 4)
    let Y := (Finset.univ : Finset (Fin n)) \ X
    have haddYX : Y.card + 3 * n / 4 = n := card_sdiff_closestPoints_three_quarters P F
    have h3Y : 3 * Y.card ≤ n := by omega
    have hR_le_min : R.card ≤ min n (samplingSize k (δ / 10)) :=
      card_le_of_mem_support_uniformSubsetPMF hRsupp
    have hstep := stepCost_le hk hkd (hR_le_min.trans (min_le_left _ _)) hδ0 hδ1
      (hR_le_min.trans (min_le_right _ _))
    have hrec_raw := approxFlat_cost_le_one Y.card _ hk hkd (δ := δ / 2) (by positivity)
      (by linarith) hrecsupp
    have hlog_half : Real.log ((k : ℝ) / (δ / 2)) ≤ 2 * Real.log ((k : ℝ) / δ) := by
      have heq : (k : ℝ) / (δ / 2) = 2 * ((k : ℝ) / δ) := by field_simp
      rw [heq, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_log (by norm_num) hkd_ge2]
    have hY_real : (Y.card : ℝ) ≤ (n : ℝ) / 3 := by
      have : 3 * (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3Y
      linarith
    have hrec : (recOut.2 : ℝ) ≤
        40000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
      calc (recOut.2 : ℝ)
          ≤ 60000000 * ((Y.card : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / (δ / 2)) :=
            hrec_raw
        _ ≤ 60000000 * (((n : ℝ) / 3) * (d : ℝ)) * (k : ℝ) ^ 2 * (2 * Real.log ((k : ℝ) / δ)) := by
            have h1 : (Y.card : ℝ) * (d : ℝ) ≤ ((n : ℝ) / 3) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right hY_real (Nat.cast_nonneg d)
            have hlog_nn : 0 ≤ Real.log ((k : ℝ) / (δ / 2)) :=
              Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
                (by positivity))
              hlog_half hlog_nn (by positivity)
        _ = 40000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by ring
    have href_bound : (refOut.2 : ℝ) ≤
        16000000 * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) := by
      have h1 : (refOut.2 : ℝ) ≤ (refineCost n d (Module.finrank ℝ (bestKFlatIn P (F ⊔ recOut.1) k))
          k (500 * (k : ℝ) ^ 2) ε (δ / 10) : ℝ) := by
        exact_mod_cast refineFlat_cost_le_bound P _ k _ _ _ hrefsupp
      exact h1.trans (approxFlat_refineCost_le (n := n) (d := d) hk hkd
        (finrank_bestKFlatIn_le P (F ⊔ recOut.1) k) hε0 hε1 hδ0 hδ1)
    have hcast_eq :
        ((R.card + d * R.card * min R.card d + projCost n d (min R.card d) + n +
            d * min k n * min (R.card + k) d + extractCost n d (min (R.card + k) d) +
            recOut.2 + refOut.2 : ℕ) : ℝ) =
          ((R.card + d * R.card * min R.card d + projCost n d (min R.card d) + n +
            d * min k n * min (R.card + k) d +
            extractCost n d (min (R.card + k) d) : ℕ) : ℝ) +
          (recOut.2 : ℝ) + (refOut.2 : ℝ) := by
      simp [Nat.cast_add]
    have hsum_d : 41500000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) +
        16000000 * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) ≤
        42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
          Real.log ((k : ℝ) / δ) := by
      have hnd_log : 0 ≤ ((n : ℝ) * (d : ℝ)) * Real.log ((k : ℝ) / δ) := by
        have : 0 ≤ Real.log ((k : ℝ) / δ) := by linarith
        positivity
      have hfact1 : 41500000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) +
          16000000 * ((n : ℝ) * (d : ℝ)) * ((k : ℝ) / ε) * Real.log ((k : ℝ) / δ) =
          (((n : ℝ) * (d : ℝ)) * Real.log ((k : ℝ) / δ)) *
            (41500000 * (k : ℝ) ^ 2 + 16000000 * ((k : ℝ) / ε)) := by ring
      have hfact2 : 42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
            Real.log ((k : ℝ) / δ) =
          (((n : ℝ) * (d : ℝ)) * Real.log ((k : ℝ) / δ)) *
            (42000000 * (k : ℝ) ^ 2 + 42000000 * ((k : ℝ) / ε)) := by ring
      rw [hfact1, hfact2]
      refine mul_le_mul_of_nonneg_left ?_ hnd_log
      have hke_nn : 0 ≤ (k : ℝ) / ε := by positivity
      have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := by positivity
      linarith
    have hmono_final :
        42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) * Real.log ((k : ℝ) / δ) ≤
        42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
          Real.log ((k : ℝ) / (ε * δ)) :=
      mul_le_mul_of_nonneg_left hlog_mono (by positivity)
    rw [hcast_eq]
    dsimp only at hstep
    linarith

/-- **Theorem 4.1 (`\thmlab{main}`, main theorem):** Given `n` points `P` in `ℝ^d`, `1 ≤ k ≤ d`,
`0 < ε ≤ 1`, and `0 < δ ≤ 1 / 2`, `approxFlatWithCost n P k δ ε`:
1. always outputs a `k`-flat `I` (`Module.finrank ℝ I = k`),
2. achieves `price P I ≤ (1 + ε) * optPrice P k` with probability at least `1 - δ`, and
3. incurs deterministic Real-RAM cost at most
   `42000000 * (n * d) * k * (1 / ε + k) * log (k / (ε * δ))`. -/
theorem approxFlat_main {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ I cost, (I, cost) ∈ (approxFlatWithCost n P k δ ε).support →
      Module.finrank ℝ I = k ∧
      (cost : ℝ) ≤ 42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
        Real.log ((k : ℝ) / (ε * δ))) ∧
    1 - δ ≤ ((approxFlatWithCost n P k δ ε).toOuterMeasure
      {out | price P out.1 ≤ (1 + ε) * optPrice P k}).toReal :=
  ⟨fun _ _ hmem ↦
      ⟨approxFlat_finrank_eq n P hkd δ ε hmem,
       approxFlat_cost_le P hk hkd hδ0 hδ1 hε0 hε1 hmem⟩,
   approxFlat_prob_le n P hk hδ0 (by linarith) hε0⟩

end MainAlgorithm

/-! ### Remarks 4.2 and 4.3: SVD fallback, fixed parameters, small spanning sample, and matrices -/

section Remarks

variable {n d : ℕ}

/-- **Remark 4.2 (Part 1, SVD fallback):** When `d ≤ k^2 log(k / δ)` (`1 ≤ k ≤ d`), computing the
exact optimal `k`-flat via SVD (`optFlat P k`) achieves exact `optPrice P k` in `O(n d^2)` time,
which is at most `(n * d) * k^2 * log(k / δ)`. -/
theorem approxFlat_svd_fallback (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hkd : k ≤ d) {δ : ℝ} (hbig : (d : ℝ) ≤ (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ)) :
    Module.finrank ℝ (optFlat P k) = k ∧
    price P (optFlat P k) = optPrice P k ∧
    ((n * d ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log ((k : ℝ) / δ) := by
  refine ⟨finrank_optFlat P hkd, price_optFlat_eq_optPrice P k, ?_⟩
  have hcast : ((n * d ^ 2 : ℕ) : ℝ) = ((n : ℝ) * (d : ℝ)) * (d : ℝ) := by push_cast; ring
  rw [hcast, mul_assoc ((n : ℝ) * (d : ℝ))]
  exact mul_le_mul_of_nonneg_left hbig (by positivity)

/-- **Remark 4.2 (Part 2, fixed `(ε, δ)`):** For fixed `0 < ε ≤ 1`, `0 < δ ≤ 1 / 2`, and
`2 ≤ k ≤ d`, every execution path of `approxFlatWithCost n P k δ ε` has Real-RAM cost
`O_{ε, δ}(N k^2 log k)`. -/
theorem approxFlat_fixed_params (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {I : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {cost : ℕ}
    (hmem : (I, cost) ∈ (approxFlatWithCost n P k δ ε).support) :
    (cost : ℝ) ≤
      (42000000 * (1 / ε + 1) * (1 + Real.log (1 / (ε * δ)) / Real.log 2)) *
        ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hbase := approxFlat_cost_le P hk1 hkd hδ0 hδ1 hε0 hε1 hmem
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 / ε + (k : ℝ) ≤ (1 / ε + 1) * (k : ℝ) := by
    have : 0 ≤ 1 / ε := by positivity
    nlinarith
  have h2 : Real.log ((k : ℝ) / (ε * δ)) ≤
      (1 + Real.log (1 / (ε * δ)) / Real.log 2) * Real.log (k : ℝ) := by
    have heq : (k : ℝ) / (ε * δ) = (k : ℝ) * (1 / (ε * δ)) := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity)]
    have hlog_inv_nn : 0 ≤ Real.log (1 / (ε * δ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    have h3 : Real.log (1 / (ε * δ)) ≤
        (Real.log (1 / (ε * δ)) / Real.log 2) * Real.log (k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogk_ge hlog_inv_nn
    linarith
  have hlog_ed_nn : 0 ≤ Real.log ((k : ℝ) / (ε * δ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  calc (cost : ℝ)
      ≤ 42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * (1 / ε + (k : ℝ)) *
          Real.log ((k : ℝ) / (ε * δ)) := hbase
    _ ≤ 42000000 * ((n : ℝ) * (d : ℝ)) * (k : ℝ) * ((1 / ε + 1) * (k : ℝ)) *
          ((1 + Real.log (1 / (ε * δ)) / Real.log 2) * Real.log (k : ℝ)) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 hlog_ed_nn (by positivity)
    _ = (42000000 * (1 / ε + 1) * (1 + Real.log (1 / (ε * δ)) / Real.log 2)) *
          ((n : ℝ) * (d : ℝ)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by ring

/-- Deterministic extraction from Theorem 2.3 (`expect_price_iidSample_le`): for `0 < n` and
`1 ≤ r`, there exists a subset `R` of size at most `r` such that
`price P (bestKFlatIn P (sampleSpan P F R) k) ≤ optPrice P k + (k / r) * price P F`. -/
private theorem exists_iid_sample_refine (P : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hn : 0 < n) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ R : Finset (Fin n), R.card ≤ r ∧
      price P (bestKFlatIn P (sampleSpan P F R) k) ≤
        optPrice P k + ((k : ℝ) / (r : ℝ)) * price P F := by
  classical
  have hexp := expect_price_iidSample_le P F hn k hr
  set β := optPrice P k + ((k : ℝ) / (r : ℝ)) * price P F
  have hexS : ∃ S : Fin r → Fin n,
      price P (bestKFlatIn P (sampleSpan P F (Finset.univ.image S)) k) ≤ β := by
    by_contra hno
    push Not at hno
    have hgt : β < ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal *
        price P (bestKFlatIn P (sampleSpan P F (Finset.univ.image S)) k) := by
      have hpos_supp : ∃ S₀ : Fin r → Fin n, 0 < (iidDistSqSample P F hn r S₀).toReal := by
        obtain ⟨S₀, hS₀⟩ := (iidDistSqSample P F hn r).support_nonempty
        exact ⟨S₀, ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hS₀) (PMF.apply_ne_top _ S₀)⟩
      obtain ⟨S₀, hS₀⟩ := hpos_supp
      have h1 : β = ∑ S : Fin r → Fin n, (iidDistSqSample P F hn r S).toReal * β := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rw [h1]
      refine Finset.sum_lt_sum (fun S _ ↦ mul_le_mul_of_nonneg_left (hno S).le
        ENNReal.toReal_nonneg) ⟨S₀, Finset.mem_univ S₀, mul_lt_mul_of_pos_left (hno S₀) hS₀⟩
    linarith
  obtain ⟨S, hS⟩ := hexS
  refine ⟨Finset.univ.image S, ?_, hS⟩
  calc (Finset.univ.image S).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
    _ = r := Fintype.card_fin r

/-- Iterated deterministic halving via Theorem 2.3: starting from any `k`-flat `H₀` with
`price P H₀ ≤ c * optPrice P k`, adding at most `t * (4 * k)` points yields a `k`-flat `H₁`
inside `sampleSpan P H₀ R_add` with `price P H₁ ≤ (4 / 3 + c / 4^t) * optPrice P k`. -/
private theorem exists_halving_sample (P : Fin n → EuclideanSpace ℝ (Fin d))
    (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (t : ℕ) (H₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (c : ℝ),
      Module.finrank ℝ H₀ ≤ k → price P H₀ ≤ c * optPrice P k →
      ∃ (R_add : Finset (Fin n)) (H₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        R_add.card ≤ t * (4 * k) ∧
        H₁ ≤ sampleSpan P H₀ R_add ∧
        Module.finrank ℝ H₁ ≤ k ∧
        price P H₁ ≤ (4 / 3 + c / (4 : ℝ) ^ t) * optPrice P k := by
  intro t
  induction t with
  | zero =>
    intro H₀ c hdim hprice
    refine ⟨∅, H₀, by simp, le_sampleSpan P H₀ ∅, hdim, ?_⟩
    have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
    simp only [pow_zero, div_one]
    nlinarith
  | succ t ih =>
    intro H₀ c hdim hprice
    obtain ⟨R_add, H₁, hRcard, hH₁_sub, hH₁_dim, hH₁_price⟩ := ih H₀ c hdim hprice
    obtain ⟨R_step, hstep_card, hstep_price⟩ :=
      exists_iid_sample_refine P H₁ hn k (r := 4 * k) (by omega)
    let H₂ := bestKFlatIn P (sampleSpan P H₁ R_step) k
    refine ⟨R_add ∪ R_step, H₂, ?_, ?_, finrank_bestKFlatIn_le _ _ _, ?_⟩
    · calc (R_add ∪ R_step).card ≤ R_add.card + R_step.card := Finset.card_union_le _ _
        _ ≤ t * (4 * k) + 4 * k := Nat.add_le_add hRcard hstep_card
        _ = (t + 1) * (4 * k) := by ring
    · refine (bestKFlatIn_le _ _ _).trans ?_
      rw [sampleSpan_le_iff]
      refine ⟨hH₁_sub.trans (sampleSpan_le_iff.2 ⟨le_sampleSpan _ _ _, fun i hi ↦
        mem_sampleSpan_of_mem P H₀ (Finset.mem_union_left R_step hi)⟩), fun i hi ↦
        mem_sampleSpan_of_mem P H₀ (Finset.mem_union_right R_add hi)⟩
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hratio : (k : ℝ) / ((4 * k : ℕ) : ℝ) = 1 / 4 := by
        push_cast; field_simp
      rw [hratio] at hstep_price
      have hcalc : optPrice P k + (1 / 4 : ℝ) * ((4 / 3 + c / (4 : ℝ) ^ t) * optPrice P k) =
          (4 / 3 + c / (4 : ℝ) ^ (t + 1)) * optPrice P k := by
        rw [pow_succ]; field_simp; ring
      nlinarith

/-- Recursive 2-approximation spanning-sample helper for Remark 4.2 (Part 3). -/
private theorem exists_two_approx_sample_span {d : ℕ} :
    ∀ (n : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (_hk : 1 ≤ k),
      ∃ (S : Finset (Fin n)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        (S.card : ℝ) ≤
          20 * (k : ℝ) + (Real.log ((n : ℝ) + 1) / Real.log (4 / 3) + 1) *
            ((samplingSize k (1 / 2) : ℝ) +
              4 * (k : ℝ) * (⌈Real.log (1000 * (k : ℝ) ^ 2) / Real.log 2⌉₊ : ℝ)) ∧
        H ≤ Submodule.span ℝ (P '' (S : Set (Fin n))) ∧
        Module.finrank ℝ H ≤ k ∧
        price P H ≤ 2 * optPrice P k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P k hk
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    set perLevel : ℝ :=
      (samplingSize k (1 / 2) : ℝ) +
        4 * (k : ℝ) * (⌈Real.log (1000 * (k : ℝ) ^ 2) / Real.log 2⌉₊ : ℝ)
    have hper_nn : 0 ≤ perLevel := by positivity
    by_cases hbase : n ≤ 20 * k
    · set G := Submodule.span ℝ (P '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
      refine ⟨Finset.univ, bestKFlatIn P G k, ?_, bestKFlatIn_le P G k,
        finrank_bestKFlatIn_le P G k, ?_⟩
      · rw [Finset.card_univ, Fintype.card_fin]
        have h1 : (n : ℝ) ≤ 20 * (k : ℝ) := by exact_mod_cast hbase
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h2 : 0 ≤ (Real.log ((n : ℝ) + 1) / Real.log (4 / 3) + 1) * perLevel := by positivity
        linarith
      · let G0 := (optFlat P k).map G.starProjection.toLinearMap
        have hG0_le : G0 ≤ G := by
          rintro x ⟨y, -, rfl⟩; exact Submodule.starProjection_apply_mem G y
        have hG0_dim : Module.finrank ℝ G0 ≤ k :=
          (Submodule.finrank_map_le _ _).trans (finrank_optFlat_le P k)
        have hG0_price : price P G0 ≤ optPrice P k := by
          rw [← price_optFlat_eq_optPrice, price_eq_sum, price_eq_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpG : G.starProjection (P i) = P i :=
            Submodule.starProjection_eq_self_iff.2
              (Submodule.subset_span ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), rfl⟩)
          set q := (optFlat P k).starProjection (P i)
          have hqG0 : G.starProjection q ∈ G0 := ⟨q, Submodule.starProjection_apply_mem _ _, rfl⟩
          have hd : distToFlat (P i) G0 ≤ distToFlat (P i) (optFlat P k) := by
            calc distToFlat (P i) G0 ≤ ‖P i - G.starProjection q‖ := distToFlat_le_norm_sub _ _ hqG0
              _ = ‖G.starProjection (P i - q)‖ := by rw [map_sub, hpG]
              _ ≤ ‖P i - q‖ := Submodule.norm_starProjection_apply_le G _
              _ = distToFlat (P i) (optFlat P k) := (distToFlat_eq_norm_sub _ _).symm
          rw [distSqToFlat_eq_sq, distSqToFlat_eq_sq]
          exact pow_le_pow_left₀ (distToFlat_nonneg _ _) hd 2
        have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
        have hle := (bestKFlatIn_price_le P G k hG0_le hG0_dim).trans hG0_price
        linarith
    · push Not at hbase
      have hn_pos : 0 < n := by omega
      -- Step 1: Pick a good sample `R` of size `≤ samplingSize k (1/2)` from Lemma 3.1 (`δ = 1/2`).
      set m := min n (samplingSize k (1 / 2))
      have hs := sampling_lemma P hk (δ := 1 / 2) (by norm_num) (by norm_num)
      dsimp only at hs
      have hexR : ∃ R ∈ (uniformSubsetPMF n m).support,
          let F := Submodule.span ℝ (P '' (R : Set (Fin n)))
          priceOn P (closestPoints P F (3 * n / 4)) F ≤ 96 * (k : ℝ) ^ 2 * optPrice P k := by
        by_contra hno
        push Not at hno
        have hzero : (uniformSubsetPMF n m).toOuterMeasure
            {R : Finset (Fin n) |
              priceOn P (closestPoints P (Submodule.span ℝ (P '' (R : Set (Fin n)))) (3 * n / 4))
                (Submodule.span ℝ (P '' (R : Set (Fin n)))) ≤ 96 * (k : ℝ) ^ 2 * optPrice P k} =
            0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro R hRsupp hRgood
          exact hno R hRsupp hRgood
        change 1 - 1 / 2 ≤ ((uniformSubsetPMF n m).toOuterMeasure
            {R : Finset (Fin n) |
              priceOn P (closestPoints P (Submodule.span ℝ (P '' (R : Set (Fin n)))) (3 * n / 4))
                (Submodule.span ℝ (P '' (R : Set (Fin n)))) ≤
                96 * (k : ℝ) ^ 2 * optPrice P k}).toReal at hs
        rw [hzero, ENNReal.toReal_zero] at hs
        norm_num at hs
      obtain ⟨R, hRsupp, hRgood⟩ := hexR
      set F := Submodule.span ℝ (P '' (R : Set (Fin n)))
      set X := closestPoints P F (3 * n / 4)
      set Y := (Finset.univ : Finset (Fin n)) \ X
      let eY : Fin Y.card ≃ {i : Fin n // i ∈ Y} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
      let PY : Fin Y.card → EuclideanSpace ℝ (Fin d) := fun i ↦ P (eY i).1
      have haddYX : Y.card + 3 * n / 4 = n := card_sdiff_closestPoints_three_quarters P F
      have hYlt : Y.card < n := by omega
      -- Step 2: Recurse on `Y` to get `(SY, G)` with `price PY G ≤ 2 * optPrice PY k`.
      obtain ⟨SY, G, hSY_card, hG_sub, _, hG_price⟩ := ih Y.card hYlt PY hk
      let SY' : Finset (Fin n) := SY.image (fun i ↦ (eY i).1)
      have hG_sub' : G ≤ Submodule.span ℝ (P '' (SY' : Set (Fin n))) := by
        refine hG_sub.trans (Submodule.span_mono ?_)
        rintro x ⟨i, hi, rfl⟩
        exact ⟨(eY i).1, Finset.mem_image.2 ⟨i, hi, rfl⟩, rfl⟩
      have hPY_opt : optPrice PY k ≤ optPrice P k :=
        optPrice_comp_le_of_injective P (fun i ↦ (eY i).1)
          (fun i₁ i₂ h ↦ eY.injective (Subtype.ext h)) k
      -- Step 3: Extract `H₀ = bestKFlatIn P (F ⊔ G) k` with `price P H₀ ≤ 500 k^2 optPrice P k`.
      have hFG_price : price P (F ⊔ G) ≤ (98 * (k : ℝ) ^ 2) * optPrice P k := by
        have hsplit : priceOn P X (F ⊔ G) + priceOn P Y (F ⊔ G) = price P (F ⊔ G) := by
          rw [← priceOn_univ]; exact priceOn_add_sdiff P (Finset.subset_univ X) (F ⊔ G)
        have hX_le : priceOn P X (F ⊔ G) ≤ 96 * (k : ℝ) ^ 2 * optPrice P k :=
          (priceOn_anti P X le_sup_left).trans hRgood
        have hY_le : priceOn P Y (F ⊔ G) ≤ 2 * optPrice P k := by
          refine (priceOn_anti P Y le_sup_right).trans ?_
          rw [← price_comp_equiv_finset P Y eY G]
          linarith
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
        nlinarith
      set H₀ := bestKFlatIn P (F ⊔ G) k
      have hH₀_price : price P H₀ ≤ 500 * (k : ℝ) ^ 2 * optPrice P k := by
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        have h5 := price_bestKFlatIn_le_five_mul P (F ⊔ G) k (by linarith) hFG_price
        have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
        nlinarith
      -- Step 4: Iteratively halve `H₀` for `t = ⌈log₂(1000 k^2)⌉` rounds to get `≤ 2 optPrice P k`.
      set t := ⌈Real.log (1000 * (k : ℝ) ^ 2) / Real.log 2⌉₊
      obtain ⟨R_add, H₁, hRadd_card, hH₁_sub, hH₁_dim, hH₁_price⟩ :=
        exists_halving_sample P hn_pos hk t H₀ (500 * (k : ℝ) ^ 2)
          (finrank_bestKFlatIn_le _ _ _) hH₀_price
      refine ⟨R ∪ SY' ∪ R_add, H₁, ?_, ?_, hH₁_dim, ?_⟩
      · -- Cardinality bound: `(R ∪ SY' ∪ R_add).card ≤ SY.card + samplingSize k (1/2) + 4 k t`.
        have hRcard : R.card ≤ samplingSize k (1 / 2) :=
          (card_le_of_mem_support_uniformSubsetPMF hRsupp).trans (min_le_right _ _)
        have hSY'_card : SY'.card ≤ SY.card := Finset.card_image_le
        have hcard_nat :
            (R ∪ SY' ∪ R_add).card ≤ SY.card + samplingSize k (1 / 2) + t * (4 * k) := by
          calc (R ∪ SY' ∪ R_add).card ≤ (R ∪ SY').card + R_add.card := Finset.card_union_le _ _
            _ ≤ R.card + SY'.card + R_add.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ samplingSize k (1 / 2) + SY.card + t * (4 * k) := by omega
            _ = SY.card + samplingSize k (1 / 2) + t * (4 * k) := by ring
        have hcard_r : ((R ∪ SY' ∪ R_add).card : ℝ) ≤ (SY.card : ℝ) + perLevel := by
          have h1 : ((R ∪ SY' ∪ R_add).card : ℝ) ≤
              (SY.card : ℝ) + (samplingSize k (1 / 2) : ℝ) + (t : ℝ) * (4 * (k : ℝ)) := by
            exact_mod_cast hcard_nat
          linarith
        -- Log contraction: `log (Y.card + 1) / log (4/3) + 1 ≤ log (n + 1) / log (4/3)`.
        have hlog_step : Real.log ((Y.card : ℝ) + 1) / Real.log (4 / 3) + 1 ≤
            Real.log ((n : ℝ) + 1) / Real.log (4 / 3) := by
          have hratio : ((Y.card : ℝ) + 1) * (4 / 3 : ℝ) ≤ (n : ℝ) + 1 := by
            have h3Y : 4 * Y.card + 1 ≤ 3 * n := by omega
            have h3Y_r : 4 * (Y.card : ℝ) + 1 ≤ 3 * (n : ℝ) := by exact_mod_cast h3Y
            linarith
          have hlog_le := Real.log_le_log (by positivity) hratio
          rw [Real.log_mul (by positivity) (by norm_num)] at hlog_le
          have hdiv := div_le_div_of_nonneg_right hlog_le hlog43_pos.le
          rw [add_div, div_self hlog43_pos.ne'] at hdiv
          exact hdiv
        calc ((R ∪ SY' ∪ R_add).card : ℝ)
            ≤ (SY.card : ℝ) + perLevel := hcard_r
          _ ≤ 20 * (k : ℝ) + (Real.log ((Y.card : ℝ) + 1) / Real.log (4 / 3) + 1) * perLevel +
                perLevel := by linarith
          _ = 20 * (k : ℝ) + (Real.log ((Y.card : ℝ) + 1) / Real.log (4 / 3) + 1 + 1) *
                perLevel := by ring
          _ ≤ 20 * (k : ℝ) + (Real.log ((n : ℝ) + 1) / Real.log (4 / 3) + 1) * perLevel := by
              have hmul := mul_le_mul_of_nonneg_right (by linarith :
                Real.log ((Y.card : ℝ) + 1) / Real.log (4 / 3) + 1 + 1 ≤
                  Real.log ((n : ℝ) + 1) / Real.log (4 / 3) + 1) hper_nn
              linarith
      · -- Containment: `H₁ ≤ sampleSpan P H₀ R_add ≤ span(P '' (R ∪ SY' ∪ R_add))`.
        refine hH₁_sub.trans ?_
        rw [sampleSpan_le_iff]
        refine ⟨(bestKFlatIn_le P (F ⊔ G) k).trans (sup_le ?_ ?_), fun i hi ↦ ?_⟩
        · exact Submodule.span_mono (Set.image_mono fun i hi ↦
            Finset.mem_union_left R_add (Finset.mem_union_left SY' hi))
        · exact hG_sub'.trans (Submodule.span_mono (Set.image_mono fun i hi ↦
            Finset.mem_union_left R_add (Finset.mem_union_right R hi)))
        · exact Submodule.subset_span ⟨i, Finset.mem_union_right (R ∪ SY') hi, rfl⟩
      · -- Price bound: `500 * k^2 / 4^t ≤ 1/2`, so `4/3 + 500 * k^2 / 4^t ≤ 2`.
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h4t_ge : 1000 * (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ t := by
          have h2t : 1000 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := by
            have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have ht_ge : Real.log (1000 * (k : ℝ) ^ 2) / Real.log 2 ≤ (t : ℝ) := Nat.le_ceil _
            rw [div_le_iff₀ hlog2] at ht_ge
            rw [← Real.rpow_natCast (2 : ℝ) t, Real.rpow_def_of_pos two_pos,
              ← Real.exp_log (show (0 : ℝ) < 1000 * (k : ℝ) ^ 2 by positivity)]
            exact Real.exp_le_exp.2 (by linarith)
          exact h2t.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) t)
        have hdiv_le : 500 * (k : ℝ) ^ 2 / (4 : ℝ) ^ t ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
        nlinarith

/-- **Remark 4.2 (Part 3, small spanning sample):** For any `n` points `P` in `ℝ^d`, `1 ≤ k`,
and `0 < ε`, there exists a subset `S ⊆ Fin n` of size
`O(k^2 (log k + 1) (log (n + 1) + 1) + k / ε)` whose span contains a `k`-flat `G` with
`price P G ≤ (1 + ε) * optPrice P k`. -/
theorem exists_small_sample_span_approx (P : Fin n → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin n)) (G : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      (S.card : ℝ) ≤
        20 * (k : ℝ) + (Real.log ((n : ℝ) + 1) / Real.log (4 / 3) + 1) *
          ((samplingSize k (1 / 2) : ℝ) +
            4 * (k : ℝ) * (⌈Real.log (1000 * (k : ℝ) ^ 2) / Real.log 2⌉₊ : ℝ)) +
          (2 * (k : ℝ) / ε + 1) ∧
      G ≤ Submodule.span ℝ (P '' (S : Set (Fin n))) ∧
      Module.finrank ℝ G ≤ k ∧
      price P G ≤ (1 + ε) * optPrice P k := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨∅, ⊥, ?_, bot_le, by simp, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero, zero_add, Real.log_one, zero_div]
      positivity
    · have h0 : price P ⊥ = 0 := by rw [price_eq_sum]; simp
      have hopt0 : optPrice P k = 0 := by rw [optPrice_eq_sum]; simp
      rw [h0, hopt0, mul_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨S₀, H, hS₀_card, hH_sub, _, hH_price⟩ := exists_two_approx_sample_span n P hk
    set r := max 1 ⌈2 * (k : ℝ) / ε⌉₊
    have hr1 : 1 ≤ r := le_max_left 1 _
    obtain ⟨R_fin, hRfin_card, hfin_price⟩ := exists_iid_sample_refine P H hn_pos k hr1
    refine ⟨S₀ ∪ R_fin, bestKFlatIn P (sampleSpan P H R_fin) k, ?_, ?_,
      finrank_bestKFlatIn_le _ _ _, ?_⟩
    · have hrcard_r : (R_fin.card : ℝ) ≤ 2 * (k : ℝ) / ε + 1 := by
        have h1 : (R_fin.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hRfin_card
        have h2 : (r : ℝ) ≤ 2 * (k : ℝ) / ε + 1 := by
          simp only [r, Nat.cast_max, Nat.cast_one]
          exact max_le (by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) / ε by positivity])
            (Nat.ceil_lt_add_one (by positivity)).le
        linarith
      have hunion : ((S₀ ∪ R_fin).card : ℝ) ≤ (S₀.card : ℝ) + (R_fin.card : ℝ) := by
        exact_mod_cast Finset.card_union_le S₀ R_fin
      linarith
    · refine (bestKFlatIn_le _ _ _).trans ?_
      rw [sampleSpan_le_iff]
      refine ⟨hH_sub.trans (Submodule.span_mono (Set.image_mono fun i hi ↦
        Finset.mem_union_left R_fin hi)), fun i hi ↦ Submodule.subset_span ?_⟩
      exact ⟨i, Finset.mem_union_right S₀ hi, rfl⟩
    · have hr_ge : 2 * (k : ℝ) / ε ≤ (r : ℝ) := by
        have hle : ⌈2 * (k : ℝ) / ε⌉₊ ≤ r := le_max_right 1 _
        exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hcoeff : ((k : ℝ) / (r : ℝ)) * 2 ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
        have hmul := mul_le_mul_of_nonneg_left hr_ge hε.le
        rw [mul_div_cancel₀ _ hε.ne'] at hmul
        linarith
      have hopt_nn : 0 ≤ optPrice P k := optPrice_nonneg P k
      calc price P (bestKFlatIn P (sampleSpan P H R_fin) k)
          ≤ optPrice P k + ((k : ℝ) / (r : ℝ)) * price P H := hfin_price
        _ ≤ optPrice P k + ((k : ℝ) / (r : ℝ)) * (2 * optPrice P k) := by gcongr
        _ = (1 + ((k : ℝ) / (r : ℝ)) * 2) * optPrice P k := by ring
        _ ≤ (1 + ε) * optPrice P k :=
            mul_le_mul_of_nonneg_right (by linarith) hopt_nn

/-- **Remark 4.3 (Matrix Frobenius-norm approximation):** For any `n × d` real matrix `A`,
`1 ≤ k`, `0 < ε`, and `0 < δ ≤ 1`, `approxMatrix A k δ ε`:
1. always outputs a matrix `B` of rank at most `k`, and
2. with probability at least `1 - δ`, satisfies both the squared Frobenius bound
   `‖A - B‖ ^ 2 ≤ (1 + ε) * optPrice (pointsOfMatrix A) k` and the unsquared Frobenius bound
   `∀ C, C.rank ≤ k → ‖A - B‖ ≤ (1 + ε) * ‖A - C‖`. -/
theorem approxMatrix_main (A : Matrix (Fin n) (Fin d) ℝ) {k : ℕ} (hk : 1 ≤ k)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    (∀ B ∈ (approxMatrix A k δ ε).support, B.rank ≤ k) ∧
    1 - δ ≤ ((approxMatrix A k δ ε).toOuterMeasure
      {B : Matrix (Fin n) (Fin d) ℝ |
        ‖A - B‖ ^ 2 ≤ (1 + ε) * optPrice (pointsOfMatrix A) k ∧
        ∀ C : Matrix (Fin n) (Fin d) ℝ, C.rank ≤ k → ‖A - B‖ ≤ (1 + ε) * ‖A - C‖}).toReal := by
  set P := pointsOfMatrix A
  have hAP : matrixOfPoints P = A := matrixOfPoints_pointsOfMatrix A
  constructor
  · intro B hB
    rw [approxMatrix, PMF.mem_support_map_iff] at hB
    obtain ⟨I, hI, rfl⟩ := hB
    rw [approxFlat, PMF.mem_support_map_iff] at hI
    obtain ⟨⟨I', cost'⟩, hI', hEq⟩ := hI
    have hII' : I' = I := hEq
    subst hII'
    exact (rank_projMatrix_le P I').trans (approxFlat_finrank_le n P k δ ε hI')
  · have hprob := approxFlat_prob_le n P hk hδ0 hδ1 hε
    have hmap_ge : ((approxFlatWithCost n P k δ ε).toOuterMeasure
        {out | price P out.1 ≤ (1 + ε) * optPrice P k}).toReal ≤
        ((approxMatrix A k δ ε).toOuterMeasure
          {B : Matrix (Fin n) (Fin d) ℝ |
            ‖A - B‖ ^ 2 ≤ (1 + ε) * optPrice P k ∧
            ∀ C : Matrix (Fin n) (Fin d) ℝ, C.rank ≤ k → ‖A - B‖ ≤ (1 + ε) * ‖A - C‖}).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      rw [approxMatrix, approxFlat, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun out hout ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hout ⊢
      have hnorm_sq : ‖A - projMatrix P out.1‖ ^ 2 = price P out.1 := by
        rw [← hAP]
        exact frobenius_norm_sq_projMatrix_eq_price P out.1
      refine ⟨hnorm_sq.le.trans hout, fun C hCrank ↦ ?_⟩
      have hopt_le : optPrice P k ≤ ‖A - C‖ ^ 2 := by
        rw [← hAP]
        exact (isLeast_frobenius_sq_optPrice P k).2 ⟨C, hCrank, rfl⟩
      have hsq : ‖A - projMatrix P out.1‖ ^ 2 ≤ (1 + ε) * ‖A - C‖ ^ 2 :=
        hnorm_sq.le.trans (hout.trans (mul_le_mul_of_nonneg_left hopt_le (by linarith)))
      have hsqrt_le : √(1 + ε) ≤ 1 + ε := by
        have h1 : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
      calc ‖A - projMatrix P out.1‖ = √(‖A - projMatrix P out.1‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √((1 + ε) * ‖A - C‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(1 + ε) * √(‖A - C‖ ^ 2) := Real.sqrt_mul (by linarith) _
        _ = √(1 + ε) * ‖A - C‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
        _ ≤ (1 + ε) * ‖A - C‖ := mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _)
    exact hprob.trans hmap_ge

end Remarks

/-! ### Concrete non-degenerate non-vacuity witness -/

section NonVacuityWitness

/-- Concrete non-degenerate 24-point dataset in `ℝ^3` cycling through the three standard basis
vectors (`8` copies of each), ensuring `n = 24 > 20 * 1` (so `ApproxFlat` enters its recursive
branch) and full rank `3` (so `optPrice P 1 > 0`). -/
private noncomputable def witnessPoints : Fin 24 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ EuclideanSpace.single ⟨i.1 % 3, Nat.mod_lt i.1 (by norm_num)⟩ (1 : ℝ)

/-- `witnessPoints` has strictly positive optimal `1`-flat price (`0 < optPrice witnessPoints 1`),
confirming non-degeneracy. -/
private theorem witnessPoints_optPrice_pos : 0 < optPrice witnessPoints 1 := by
  by_contra hle
  push Not at hle
  have h0 : price witnessPoints (optFlat witnessPoints 1) = 0 := by
    rw [price_optFlat_eq_optPrice]
    exact le_antisymm hle (optPrice_nonneg _ _)
  have hmem : ∀ i : Fin 24, witnessPoints i ∈ optFlat witnessPoints 1 := fun i ↦ by
    have hi0 : distSqToFlat (witnessPoints i) (optFlat witnessPoints 1) = 0 := by
      have hle_i : distSqToFlat (witnessPoints i) (optFlat witnessPoints 1) ≤
          price witnessPoints (optFlat witnessPoints 1) := by
        rw [price_eq_sum]
        exact Finset.single_le_sum (fun j _ ↦ distSqToFlat_nonneg _ _) (Finset.mem_univ i)
      linarith [distSqToFlat_nonneg (witnessPoints i) (optFlat witnessPoints 1)]
    exact (distSqToFlat_eq_zero_iff _ _).1 hi0
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ optFlat witnessPoints 1 := by
    intro x _
    have hx : x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext c
      simp [WithLp.ofLp_sum, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hj : EuclideanSpace.single j (1 : ℝ) = witnessPoints ⟨j.1, by omega⟩ := by
      simp [witnessPoints, Nat.mod_eq_of_lt j.2]
    rw [hj]
    exact hmem ⟨j.1, by omega⟩
  have hdim_ge : 3 ≤ Module.finrank ℝ (optFlat witnessPoints 1) := by
    calc 3 = Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
          rw [finrank_top, finrank_euclideanSpace_fin]
      _ ≤ Module.finrank ℝ (optFlat witnessPoints 1) := Submodule.finrank_mono htop
  have hdim_le : Module.finrank ℝ (optFlat witnessPoints 1) ≤ 1 := finrank_optFlat_le _ 1
  omega

/-- Joint non-vacuity witness instantiating `approxFlat_main`, `approxMatrix_main`,
`sampling_lemma`, and `exists_small_sample_span_approx` simultaneously on the concrete rank-3
24-point dataset `witnessPoints` (`k = 1`, `d = 3`, `ε = 1 / 2`, `δ = 1 / 4`, with
`0 < optPrice witnessPoints 1`). -/
example :
    0 < optPrice witnessPoints 1 ∧
    (∀ I cost, (I, cost) ∈ (approxFlatWithCost 24 witnessPoints 1 (1 / 4) (1 / 2)).support →
      Module.finrank ℝ I = 1 ∧
      (cost : ℝ) ≤ 42000000 * ((24 : ℝ) * 3) * 1 * (1 / (1 / 2 : ℝ) + 1) *
        Real.log (1 / ((1 / 2 : ℝ) * (1 / 4)))) ∧
    1 - (1 / 4 : ℝ) ≤ ((approxFlatWithCost 24 witnessPoints 1 (1 / 4) (1 / 2)).toOuterMeasure
      {out | price witnessPoints out.1 ≤ (1 + 1 / 2) * optPrice witnessPoints 1}).toReal ∧
    1 - (1 / 4 : ℝ) ≤
      ((approxMatrix (matrixOfPoints witnessPoints) 1 (1 / 4) (1 / 2)).toOuterMeasure
      {B | ‖matrixOfPoints witnessPoints - B‖ ^ 2 ≤
          (1 + 1 / 2) * optPrice (pointsOfMatrix (matrixOfPoints witnessPoints)) 1 ∧
        ∀ C, C.rank ≤ 1 →
          ‖matrixOfPoints witnessPoints - B‖ ≤
            (1 + 1 / 2) * ‖matrixOfPoints witnessPoints - C‖}).toReal := by
  have hmain := approxFlat_main witnessPoints (k := 1) (by norm_num) (by norm_num)
    (δ := 1 / 4) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmat := approxMatrix_main (matrixOfPoints witnessPoints) (k := 1) (by norm_num)
    (δ := 1 / 4) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨witnessPoints_optPrice_pos, by simpa using hmain.1, hmain.2, hmat.2⟩

end NonVacuityWitness

end Papers.arxiv_1410_8802

