module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.LyapunovStability
public import Papers.arxiv_1407_0662.ConvexCheckingAndAlg
public import Papers.arxiv_1407_0662.NecessaryConditions
public import Papers.arxiv_1407_0662.LaSalleProposition
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section I & Section VI.B--C: Illustrative CRN Examples and Double Futile Cycle

Formalizes the introductory network (`\eqref{crn_intro}`, `\eqref{e.lyap_eg}`), Examples 1--6 of
Section VI.B, and the Double Futile Cycle biochemical network of Section VI.C of M. A. Al-Radhawi
and D. Angeli (`arXiv:1407.0662v2`) under standard Lean axioms.

Includes a general weighted-$\ell^1$ convex PWLR Lyapunov criterion
`l1_weighted_stoich_isCvxPWLRLyapunov` that verifies $V(x) = \|\mathrm{diag}(w) \Gamma R(x)\|_1$
directly for parametric and high-dimensional networks (Example 3 for arbitrary $n \ge 1$ and the
11-species, 12-reaction Double Futile Cycle) without enumerating $2^{|S|}$ sign chambers.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## 1. Weighted-$\ell^1$ Convex PWLR Criterion and Reusable Helpers -/

/-- Matrix whose rows are $\sum_{i \in S} \sigma_i w_i \gamma_i$ over all sign patterns
$\sigma \in \{\pm 1\}^S$, representing $\tilde{V}(r) = \sum_{i \in S} w_i |(\Gamma r)_i|$ as a
convex PWLR function $\|C r\|_\infty$. -/
def weightedL1Matrix {S R : Type*} [Fintype S] (N : ReactionNetwork S R) (w : S → ℝ) :
    Matrix (S → Bool) R ℝ :=
  Matrix.of fun s j ↦ ∑ i : S, (if s i then (1 : ℝ) else -1) * w i * N.stoichMatrix i j

lemma weightedL1Matrix_def {S R : Type*} [Fintype S] (N : ReactionNetwork S R) (w : S → ℝ) :
    weightedL1Matrix N w =
      Matrix.of fun s j ↦ ∑ i : S, (if s i then (1 : ℝ) else -1) * w i * N.stoichMatrix i j := by
  rfl

@[simp]
lemma weightedL1Matrix_apply {S R : Type*} [Fintype S] (N : ReactionNetwork S R) (w : S → ℝ)
    (s : S → Bool) (j : R) :
    weightedL1Matrix N w s j =
      ∑ i : S, (if s i then (1 : ℝ) else -1) * w i * N.stoichMatrix i j := by rfl

lemma weightedL1Matrix_mulVec_apply {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (w : S → ℝ) (r : R → ℝ) (s : S → Bool) :
    (weightedL1Matrix N w *ᵥ r) s =
      ∑ i : S, (if s i then (1 : ℝ) else -1) * w i * (N.stoichMatrix *ᵥ r) i := by
  simp only [Matrix.mulVec, dotProduct, weightedL1Matrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- When $w \ge 0$, the convex PWL function of `weightedL1Matrix N w` equals the weighted $\ell^1$
norm $\sum_{i \in S} w_i |(\Gamma r)_i|$. -/
theorem cvxPWL_weightedL1Matrix {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {w : S → ℝ} (hw : ∀ i, 0 ≤ w i) (r : R → ℝ) :
    cvxPWL (weightedL1Matrix N w) r = ∑ i : S, w i * |(N.stoichMatrix *ᵥ r) i| := by
  classical
  rw [cvxPWL_def]
  have hsum_nn : 0 ≤ ∑ i : S, w i * |(N.stoichMatrix *ᵥ r) i| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hsum_nn]; intro s
    rw [Real.norm_eq_abs, weightedL1Matrix_mulVec_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hw i)]
    have h1 : |(if s i then (1 : ℝ) else -1)| = 1 := by cases s i <;> norm_num
    rw [h1, one_mul]
  · let s₀ : S → Bool := fun i ↦ decide (0 ≤ (N.stoichMatrix *ᵥ r) i)
    have hval : (weightedL1Matrix N w *ᵥ r) s₀ = ∑ i : S, w i * |(N.stoichMatrix *ᵥ r) i| := by
      rw [weightedL1Matrix_mulVec_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [s₀]
      by_cases h : 0 ≤ (N.stoichMatrix *ᵥ r) i
      · simp [h, abs_of_nonneg h]
      · push Not at h; simp [not_le.mpr h, abs_of_neg h]
    calc ∑ i : S, w i * |(N.stoichMatrix *ᵥ r) i|
        = |(weightedL1Matrix N w *ᵥ r) s₀| := by rw [hval, abs_of_nonneg hsum_nn]
      _ = ‖(weightedL1Matrix N w *ᵥ r) s₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖weightedL1Matrix N w *ᵥ r‖ := norm_le_pi_norm _ s₀

/-- General weighted-$\ell^1$ convex PWLR Lyapunov criterion: for any network $N$ satisfying
**AG2** and weights $w \ge 0$, if vanishing of the $w$-weighted drift coordinates forces
$\Gamma r = 0$ and every reactant-reaction pair $(k, j)$ satisfies
$(\sum_i \sigma_i w_i \Gamma_{ij}) (\Gamma r)_k \le 0$ for all active sign vectors $\sigma$, then
$V(x) = \|\mathrm{diag}(w) \Gamma R(x)\|_1$ is a convex PWLR Lyapunov function for
$\mathscr{N}_\Gamma$. -/
theorem l1_weighted_stoich_isCvxPWLRLyapunov {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) (hAG2 : N.HasPositiveFluxInKer)
    {w : S → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hker : ∀ r : R → ℝ, (∀ i, 0 < w i → (N.stoichMatrix *ᵥ r) i = 0) → N.stoichMatrix *ᵥ r = 0)
    (hsign : ∀ (r : R → ℝ) (σ : S → ℝ),
      (∀ i, σ i = 1 ∨ σ i = -1) →
      (∀ i, 0 < w i → σ i * (N.stoichMatrix *ᵥ r) i = |(N.stoichMatrix *ᵥ r) i|) →
      ∀ (k : S) (j : R), 0 < N.alpha k j →
        (∑ i : S, σ i * w i * N.stoichMatrix i j) * (N.stoichMatrix *ᵥ r) k ≤ 0) :
    IsCvxPWLRLyapunovForFamily N (weightedL1Matrix N w) := by
  obtain ⟨v, hv_pos, hΓv⟩ := N.hasPositiveFluxInKer_def.mp hAG2
  have hCv : weightedL1Matrix N w *ᵥ v = 0 := by
    ext s; rw [weightedL1Matrix_mulVec_apply, hΓv]; simp
  have hne : Nonempty (S → Bool) := ⟨fun _ ↦ true⟩
  rw [isCvxPWLRLyapunovForFamily_def]
  refine ⟨hne, ⟨v, hv_pos, hCv⟩, fun R_rate hAdm ↦
    ⟨hne, ⟨v, hv_pos, hCv⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [cvxPWL_weightedL1Matrix N hw]
    refine ⟨fun hsum ↦ hker _ fun i hwi ↦ ?_, fun h0 ↦ by simp [h0]⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      mul_nonneg (hw i') (abs_nonneg _)).mp hsum i (Finset.mem_univ i)
    exact abs_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hwi.ne')
  · rw [cvxPwlrDot_le_iff]; intro q hq
    let r : R → ℝ := R_rate x; let f : S → ℝ := N.stoichMatrix *ᵥ r
    let σ : S → ℝ := match q with
      | Sum.inl s => fun i ↦ if s i then 1 else -1
      | Sum.inr s => fun i ↦ if s i then -1 else 1
    have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := by
      cases q with
      | inl s => intro i; dsimp only [σ]; split_ifs <;> simp
      | inr s => intro i; dsimp only [σ]; split_ifs <;> simp
    have hfull : ∀ j : R, fullCoeff (weightedL1Matrix N w) q j =
        ∑ i : S, σ i * w i * N.stoichMatrix i j := by
      cases q with
      | inl s => intro j; simp [σ, weightedL1Matrix_apply]
      | inr s =>
          intro j
          simp only [fullCoeff_inr, Pi.neg_apply, weightedL1Matrix_apply, σ,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp
    have hdot_r : fullCoeff (weightedL1Matrix N w) q ⬝ᵥ r = ∑ i : S, w i * (σ i * f i) := by
      simp only [dotProduct, hfull, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ j : R, σ i * w i * N.stoichMatrix i j * r j =
        w i * (σ i * (N.stoichMatrix *ᵥ r) i)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hactive : ∀ i : S, 0 < w i → σ i * f i = |f i| := by
      have hsum_eq : ∑ i : S, w i * (σ i * f i) = ∑ i : S, w i * |f i| := by
        rw [← hdot_r, hq, cvxPWL_weightedL1Matrix N hw]
      have hle : ∀ i ∈ (Finset.univ : Finset S), w i * (σ i * f i) ≤ w i * |f i| := fun i _ ↦
        mul_le_mul_of_nonneg_left
          (by rcases hσ i with hi | hi <;> simp [hi, le_abs_self, neg_le_abs]) (hw i)
      intro i hwi
      have heq_i : w i * (σ i * f i) = w i * |f i| := by
        by_contra hne_i
        linarith [Finset.sum_lt_sum hle
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i (Finset.mem_univ i)) hne_i⟩]
      exact mul_left_cancel₀ hwi.ne' heq_i
    have hdot_deriv : fullCoeff (weightedL1Matrix N w) q ⬝ᵥ rateTimeDeriv N R_rate x =
        ∑ k : S, ∑ j : R, rateJacobian R_rate x j k *
          ((∑ i : S, σ i * w i * N.stoichMatrix i j) * f k) := by
      rw [rateTimeDeriv_def, N.drift_def]
      calc ∑ j : R, fullCoeff (weightedL1Matrix N w) q j *
              (rateJacobian R_rate x *ᵥ (N.stoichMatrix *ᵥ r)) j
          = ∑ j : R, ∑ k : S, (∑ i : S, σ i * w i * N.stoichMatrix i j) *
              (rateJacobian R_rate x j k * f k) := Finset.sum_congr rfl fun j _ ↦ by
            rw [hfull j, Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ k : S, ∑ j : R, rateJacobian R_rate x j k *
              ((∑ i : S, σ i * w i * N.stoichMatrix i j) * f k) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot_deriv]
    refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hal : 0 < N.alpha k j
    · exact mul_nonpos_of_nonneg_of_nonpos ((hAdm.monotone_reactants x hx k j).1 hal)
        (hsign r σ hσ hactive k j hal)
    · rw [(hAdm.monotone_reactants x hx k j).2 (Nat.eq_zero_of_not_pos hal), zero_mul]

private lemma hasConsistentReactantSigns_of_unique_output {S R : Type*}
    {N : ReactionNetwork S R} (huniq : ∀ i : S, ∃! j : R, 0 < N.alpha i j) (c : R → ℝ) :
    HasConsistentReactantSigns N c := by
  rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
  obtain ⟨j₀, -, honly⟩ := huniq i
  have h1 := honly j₁ (mem_activeReactantReactions_iff.mp hj₁).2
  have h2 := honly j₂ (mem_activeReactantReactions_iff.mp hj₂).2
  subst h1; subst h2; exact mul_self_nonneg _

private lemma exists_c4Prime_single {R K : Type*} [Fintype K]
    (C : Matrix K R ℝ) (k : K) (v : R → ℝ) (ℓ : K ⊕ K) (a : ℝ) (ha : 0 ≤ a)
    (hv : v = a • (C k - fullCoeff C ℓ)) :
    ∃ lam : K ⊕ K → ℝ, (∀ q, 0 ≤ lam q) ∧ v = ∑ q : K ⊕ K, lam q • (C k - fullCoeff C q) := by
  classical
  refine ⟨fun q ↦ if q = ℓ then a else 0, fun q ↦ by dsimp only; split_ifs <;> linarith, ?_⟩
  rw [hv, Finset.sum_eq_single ℓ]
  · simp
  · intro q _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

private lemma exists_c4Prime_pair {R K : Type*} [Fintype K]
    (C : Matrix K R ℝ) (k : K) (v : R → ℝ) (ℓ₁ ℓ₂ : K ⊕ K) (hne : ℓ₁ ≠ ℓ₂)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : v = a • (C k - fullCoeff C ℓ₁) + b • (C k - fullCoeff C ℓ₂)) :
    ∃ lam : K ⊕ K → ℝ, (∀ q, 0 ≤ lam q) ∧ v = ∑ q : K ⊕ K, lam q • (C k - fullCoeff C q) := by
  classical
  refine ⟨fun q ↦ if q = ℓ₁ then a else if q = ℓ₂ then b else 0,
    fun q ↦ by dsimp only; split_ifs <;> linarith, ?_⟩
  rw [hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ℓ₂⟩)]
  have hrest : ∑ q ∈ (Finset.univ.erase ℓ₁).erase ℓ₂,
      (if q = ℓ₁ then a else if q = ℓ₂ then b else 0) • (C k - fullCoeff C q) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, (Finset.mem_erase.mp hq).1]
  rw [hrest, add_zero]; simp [hne.symm]

private lemma c4_pos {S R K : Type*} [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {k : K} {i : S} (hcons : HasConsistentReactantSigns N (C k))
    (j : R) (hc : 0 < C k j) (hal : 0 < N.alpha i j) (ℓ : K ⊕ K) (a : ℝ) (ha : 0 ≤ a)
    (heq : -N.stoichMatrix i = a • (C k - fullCoeff C ℓ)) :
    ∃ lam : K ⊕ K → ℝ, (∀ q, 0 ≤ lam q) ∧
      (-commonReactantSign N (C k) i) • N.stoichMatrix i =
        ∑ q : K ⊕ K, lam q • (C k - fullCoeff C q) := by
  rw [commonReactantSign_eq_realSign hcons
    (mem_activeReactantReactions_iff.mpr ⟨hc.ne', hal⟩), realSign_of_pos hc, neg_smul, one_smul]
  exact exists_c4Prime_single C k _ ℓ a ha heq

private lemma c4_neg {S R K : Type*} [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {k : K} {i : S} (hcons : HasConsistentReactantSigns N (C k))
    (j : R) (hc : C k j < 0) (hal : 0 < N.alpha i j) (ℓ : K ⊕ K) (a : ℝ) (ha : 0 ≤ a)
    (heq : N.stoichMatrix i = a • (C k - fullCoeff C ℓ)) :
    ∃ lam : K ⊕ K → ℝ, (∀ q, 0 ≤ lam q) ∧
      (-commonReactantSign N (C k) i) • N.stoichMatrix i =
        ∑ q : K ⊕ K, lam q • (C k - fullCoeff C q) := by
  rw [commonReactantSign_eq_realSign hcons
    (mem_activeReactantReactions_iff.mpr ⟨hc.ne, hal⟩), realSign_of_neg hc, neg_neg, one_smul]
  exact exists_c4Prime_single C k _ ℓ a ha heq

private lemma c4_pair_pos {S R K : Type*} [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {k : K} {i : S} (hcons : HasConsistentReactantSigns N (C k))
    (j : R) (hc : 0 < C k j) (hal : 0 < N.alpha i j) (ℓ₁ ℓ₂ : K ⊕ K) (hne : ℓ₁ ≠ ℓ₂)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : -N.stoichMatrix i = a • (C k - fullCoeff C ℓ₁) + b • (C k - fullCoeff C ℓ₂)) :
    ∃ lam : K ⊕ K → ℝ, (∀ q, 0 ≤ lam q) ∧
      (-commonReactantSign N (C k) i) • N.stoichMatrix i =
        ∑ q : K ⊕ K, lam q • (C k - fullCoeff C q) := by
  rw [commonReactantSign_eq_realSign hcons
    (mem_activeReactantReactions_iff.mpr ⟨hc.ne', hal⟩), realSign_of_pos hc, neg_smul, one_smul]
  exact exists_c4Prime_pair C k _ ℓ₁ ℓ₂ hne a b ha hb heq

private lemma c4_pair_neg {S R K : Type*} [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    {k : K} {i : S} (hcons : HasConsistentReactantSigns N (C k))
    (j : R) (hc : C k j < 0) (hal : 0 < N.alpha i j) (ℓ₁ ℓ₂ : K ⊕ K) (hne : ℓ₁ ≠ ℓ₂)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : N.stoichMatrix i = a • (C k - fullCoeff C ℓ₁) + b • (C k - fullCoeff C ℓ₂)) :
    ∃ lam : K ⊕ K → ℝ, (∀ q, 0 ≤ lam q) ∧
      (-commonReactantSign N (C k) i) • N.stoichMatrix i =
        ∑ q : K ⊕ K, lam q • (C k - fullCoeff C q) := by
  rw [commonReactantSign_eq_realSign hcons
    (mem_activeReactantReactions_iff.mpr ⟨hc.ne, hal⟩), realSign_of_neg hc, neg_neg, one_smul]
  exact exists_c4Prime_pair C k _ ℓ₁ ℓ₂ hne a b ha hb heq

private lemma c4_inact {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ} {i : S} {P : Prop}
    (hi : i ∈ activeReactantSpecies N c) (h : ∀ j, c j ≠ 0 → ¬ 0 < N.alpha i j) : P := by
  obtain ⟨j, h1, h2⟩ := mem_activeReactantSpecies_iff.mp hi; exact absurd h2 (h j h1)

private lemma finrank_ker_eq_one_of_span {S R : Type*} [Fintype R]
    (A : Matrix S R ℝ) (v : R → ℝ) (hv : v ≠ 0)
    (hker : ∀ r : R → ℝ, A *ᵥ r = 0 ↔ ∃ t : ℝ, r = t • v) :
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {v} ∧
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
  have hspan : LinearMap.ker A.mulVecLin = Submodule.span ℝ {v} := by
    ext r; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    exact (hker r).trans ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩
  exact ⟨hspan, by rw [hspan, finrank_span_singleton hv]⟩

private lemma sign_pair_le_zero {s₁ s₂ s₃ f g : ℝ} (h1 : s₁ = 1 ∨ s₁ = -1)
    (hfg : g = -f) (hf : s₂ * f = |f|) (hg : s₃ * g = |g|) :
    (2 * s₁ - s₂ + s₃) * f ≤ 0 := by
  have habs : |g| = |f| := by rw [hfg, abs_neg]
  have hrew : (2 * s₁ - s₂ + s₃) * f = 2 * (s₁ * f) - s₂ * f - s₃ * g := by rw [hfg]; ring
  rw [hrew, hf, hg, habs]; rcases h1 with rfl | rfl <;> linarith [le_abs_self f, neg_le_abs f]

private lemma sign_two_le_zero {s₁ s₂ s₃ f : ℝ}
    (h2 : s₂ = 1 ∨ s₂ = -1) (h3 : s₃ = 1 ∨ s₃ = -1) (hf : s₁ * f = |f|) :
    (-2 * s₁ - s₂ + s₃) * f ≤ 0 := by
  have hrew : (-2 * s₁ - s₂ + s₃) * f = -2 * (s₁ * f) + (-s₂) * f + s₃ * f := by ring
  rw [hrew, hf]
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> linarith [le_abs_self f, neg_le_abs f]

private lemma sign_one_le_zero {s₁ s₂ f : ℝ} (h2 : s₂ = 1 ∨ s₂ = -1) (hf : s₁ * f = |f|) :
    (-s₁ + s₂) * f ≤ 0 := by
  have hrew : (-s₁ + s₂) * f = -(s₁ * f) + s₂ * f := by ring
  rw [hrew, hf]; rcases h2 with rfl | rfl <;> linarith [le_abs_self f, neg_le_abs f]

/-! ## 2. Section I & Section VI.B Example 1 (`\eqref{crn_intro}`, `\eqref{e.lyap_eg}`) -/

/-- Introductory CRN and Section VI.B Example 1 (`\eqref{crn_intro}`, `\eqref{e.crn_intro}`):
$X_1 \to X_2 + X_3$, $2 X_2 \to X_4$, $X_3 + X_4 \to X_1 + X_2$. -/
def example1CRN : ReactionNetwork (Fin 4) (Fin 3) where
  alpha := !![1, 0, 0; 0, 2, 0; 0, 0, 1; 0, 0, 1]
  beta := !![0, 0, 1; 1, 0, 1; 1, 0, 0; 0, 1, 0]

lemma example1CRN_stoichMatrix :
    example1CRN.stoichMatrix = !![-1, 0, 1; 1, -2, 1; 1, 0, -1; 0, 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example1CRN]

lemma example1CRN_isWellPosed : example1CRN.IsWellPosedNetwork := by
  rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
    ReactionNetwork.hasPositiveFluxInKer_def]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    ![1, 1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  ext i; rw [example1CRN_stoichMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num

lemma example1CRN_conservationLaw₁ : example1CRN.IsConservationLaw ![1, 0, 1, 0] := by
  rw [ReactionNetwork.isConservationLaw_def, isSemipositive_def]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, ⟨0, by norm_num⟩⟩, ?_⟩
  ext j; rw [example1CRN_stoichMatrix]
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma example1CRN_conservationLaw₂ : example1CRN.IsConservationLaw ![1, 1, 0, 2] := by
  rw [ReactionNetwork.isConservationLaw_def, isSemipositive_def]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, ⟨0, by norm_num⟩⟩, ?_⟩
  ext j; rw [example1CRN_stoichMatrix]
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; norm_num

lemma example1CRN_isConservative : example1CRN.IsConservative := by
  rw [ReactionNetwork.isConservative_def]
  refine ⟨![2, 1, 1, 2], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  ext j; rw [example1CRN_stoichMatrix]
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; norm_num

lemma example1CRN_unique_output : ∀ i : Fin 4, ∃! j : Fin 3, 0 < example1CRN.alpha i j := by
  intro i; fin_cases i
  · exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example1CRN]⟩
  · exact ⟨1, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example1CRN]⟩
  · exact ⟨2, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example1CRN]⟩
  · exact ⟨2, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example1CRN]⟩

lemma example1CRN_mulVec_eq_zero_iff (r : Fin 3 → ℝ) :
    example1CRN.stoichMatrix *ᵥ r = 0 ↔ r 0 = r 2 ∧ r 1 = r 2 := by
  rw [example1CRN_stoichMatrix]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩
  have h0 := congrFun h 0; have h3 := congrFun h 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h3; exact ⟨by linarith, by linarith⟩

theorem example1CRN_ker_eq_span_and_finrank :
    LinearMap.ker example1CRN.stoichMatrix.mulVecLin = Submodule.span ℝ {![1, 1, 1]} ∧
      Module.finrank ℝ (LinearMap.ker example1CRN.stoichMatrix.mulVecLin) = 1 :=
  finrank_ker_eq_one_of_span example1CRN.stoichMatrix ![1, 1, 1]
    (fun h ↦ by have := congrFun h 0; norm_num at this) fun r ↦ by
      rw [example1CRN_mulVec_eq_zero_iff]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨r 2, by ext j; fin_cases j <;> simp [h0, h1]⟩,
        fun ⟨_, hr⟩ ↦ by subst hr; simp⟩

/-- Max-min convex PWLR matrix (`\eqref{e.lyap_eg}`) for Example 1:
$\tilde{V}(r) = \max\{|r_1 - r_2|, |r_2 - r_3|, |r_3 - r_1|\}$. -/
def example1C_maxmin : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0; 0, 1, -1; -1, 0, 1]

/-- Convex PWLR Lyapunov verification of `\eqref{e.lyap_eg}` for Example 1 via Theorem 5. -/
theorem example1C_maxmin_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily example1CRN example1C_maxmin := by
  refine theorem5_cvx_sufficiency
    (example1CRN.isWellPosedNetwork_def.mp example1CRN_isWellPosed).2 ?_ ?_
  · rw [satisfiesC2_def]; intro r; rw [example1CRN_mulVec_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
      ext k; fin_cases k <;>
        simp [example1C_maxmin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [example1C_maxmin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rw [satisfiesC4Prime_def]
    have hcons : ∀ k, HasConsistentReactantSigns example1CRN (example1C_maxmin k) :=
      fun k ↦ hasConsistentReactantSigns_of_unique_output example1CRN_unique_output _
    refine ⟨hcons, fun k i hi ↦ ?_⟩
    fin_cases k <;> fin_cases i <;> dsimp only
    · exact c4_pos (hcons 0) 0 (by simp [example1C_maxmin]) (by decide) (Sum.inr 1) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin])
    · exact c4_neg (hcons 0) 1 (by simp [example1C_maxmin]) (by decide) (Sum.inl 1) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin]; norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example1CRN] at hj ⊢
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example1CRN] at hj ⊢
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example1CRN] at hj ⊢
    · exact c4_pos (hcons 1) 1 (by simp [example1C_maxmin]) (by decide) (Sum.inl 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin]; norm_num)
    · exact c4_neg (hcons 1) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin])
    · exact c4_neg (hcons 1) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 1) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin] <;> norm_num)
    · exact c4_neg (hcons 2) 0 (by simp [example1C_maxmin]) (by decide) (Sum.inr 2) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin] <;> norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example1CRN] at hj ⊢
    · exact c4_pos (hcons 2) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 2) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin] <;> norm_num)
    · exact c4_pos (hcons 2) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_maxmin])

/-- Fixed-partition LP convex PWLR matrix for Example 1 (Section VI.B, Item 1):
$\tilde{V}(r) = \max\{|r_1 + 3 r_2 - 4 r_3|, 3|r_1 - r_2|, |3 r_1 - r_2 - 2 r_3|\}$. -/
def example1C_lp : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 3, -4; 3, -3, 0; 3, -1, -2]

/-- Convex PWLR Lyapunov verification of the LP solution for Example 1 via Theorem 5. -/
theorem example1C_lp_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily example1CRN example1C_lp := by
  refine theorem5_cvx_sufficiency
    (example1CRN.isWellPosedNetwork_def.mp example1CRN_isWellPosed).2 ?_ ?_
  · rw [satisfiesC2_def]; intro r; rw [example1CRN_mulVec_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
      ext k; fin_cases k <;>
        simp [example1C_lp, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [example1C_lp, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rw [satisfiesC4Prime_def]
    have hcons : ∀ k, HasConsistentReactantSigns example1CRN (example1C_lp k) :=
      fun k ↦ hasConsistentReactantSigns_of_unique_output example1CRN_unique_output _
    refine ⟨hcons, fun k i hi ↦ ?_⟩
    fin_cases k <;> fin_cases i <;> dsimp only
    · exact c4_pos (hcons 0) 0 (by simp [example1C_lp]) (by decide) (Sum.inr 1) (1 / 4)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp]; norm_num)
    · exact c4_pos (hcons 0) 1 (by simp [example1C_lp]) (by decide) (Sum.inl 2) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp] <;> norm_num)
    · exact c4_neg (hcons 0) 2 (by simp [example1C_lp]) (by decide) (Sum.inr 1) (1 / 4)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp]; norm_num)
    · exact c4_pair_neg (hcons 0) 2 (by simp [example1C_lp]) (by decide) (Sum.inl 2) (Sum.inr 1)
        (by decide) (1 / 4) (1 / 8) (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp] <;> norm_num)
    · exact c4_pos (hcons 1) 0 (by simp [example1C_lp]) (by decide) (Sum.inr 0) (1 / 4)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp]; norm_num)
    · exact c4_pair_neg (hcons 1) 1 (by simp [example1C_lp]) (by decide) (Sum.inl 2) (Sum.inr 0)
        (by decide) 1 (1 / 4) (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp] <;> norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_lp, example1CRN] at hj ⊢
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_lp, example1CRN] at hj ⊢
    · exact c4_pair_pos (hcons 2) 0 (by simp [example1C_lp]) (by decide) (Sum.inl 0) (Sum.inl 1)
        (by decide) (1 / 2) 1 (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp] <;> norm_num)
    · exact c4_neg (hcons 2) 1 (by simp [example1C_lp]) (by decide) (Sum.inl 0) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp] <;> norm_num)
    · exact c4_pair_neg (hcons 2) 2 (by simp [example1C_lp]) (by decide) (Sum.inl 0) (Sum.inl 1)
        (by decide) (1 / 2) 1 (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp] <;> norm_num)
    · exact c4_neg (hcons 2) 2 (by simp [example1C_lp]) (by decide) (Sum.inl 1) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_lp]; norm_num)

/-- Algorithm 1 convex PWLR matrix for Example 1 (Section VI.B, Item 1):
$\tilde{V}(r) = \max\{|r_1 - r_3|, |r_1 - 2 r_2 + r_3|, 2|r_2 - r_3|, 2|r_2 - r_1|\}$. -/
def example1C_alg1 : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 0, -1; 1, -2, 1; 0, 2, -2; 2, -2, 0]

/-- Convex PWLR Lyapunov verification of the Algorithm 1 output for Example 1 via Theorem 5. -/
theorem example1C_alg1_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily example1CRN example1C_alg1 := by
  refine theorem5_cvx_sufficiency
    (example1CRN.isWellPosedNetwork_def.mp example1CRN_isWellPosed).2 ?_ ?_
  · rw [satisfiesC2_def]; intro r; rw [example1CRN_mulVec_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
      ext k; fin_cases k <;>
        simp [example1C_alg1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩
    have h0 := congrFun h 0; have h3 := congrFun h 3
    simp [example1C_alg1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h3
    exact ⟨by linarith, by linarith⟩
  · rw [satisfiesC4Prime_def]
    have hcons : ∀ k, HasConsistentReactantSigns example1CRN (example1C_alg1 k) :=
      fun k ↦ hasConsistentReactantSigns_of_unique_output example1CRN_unique_output _
    refine ⟨hcons, fun k i hi ↦ ?_⟩
    fin_cases k <;> fin_cases i <;> dsimp only
    · exact c4_pos (hcons 0) 0 (by simp [example1C_alg1]) (by decide) (Sum.inr 0) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1] <;> norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_alg1, example1CRN] at hj ⊢
    · exact c4_neg (hcons 0) 2 (by simp [example1C_alg1]) (by decide) (Sum.inr 0) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1] <;> norm_num)
    · exact c4_neg (hcons 0) 2 (by simp [example1C_alg1]) (by decide) (Sum.inl 1) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_pos (hcons 1) 0 (by simp [example1C_alg1]) (by decide) (Sum.inr 2) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_neg (hcons 1) 1 (by simp [example1C_alg1]) (by decide) (Sum.inr 1) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1] <;> norm_num)
    · exact c4_pos (hcons 1) 2 (by simp [example1C_alg1]) (by decide) (Sum.inl 3) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_pos (hcons 1) 2 (by simp [example1C_alg1]) (by decide) (Sum.inl 0) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_alg1, example1CRN] at hj ⊢
    · exact c4_pos (hcons 2) 1 (by simp [example1C_alg1]) (by decide) (Sum.inl 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_neg (hcons 2) 2 (by simp [example1C_alg1]) (by decide) (Sum.inr 1) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_neg (hcons 2) 2 (by simp [example1C_alg1]) (by decide) (Sum.inr 2) (1 / 4)
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1] <;> norm_num)
    · exact c4_pos (hcons 3) 0 (by simp [example1C_alg1]) (by decide) (Sum.inl 1) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_neg (hcons 3) 1 (by simp [example1C_alg1]) (by decide) (Sum.inl 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example1CRN, example1C_alg1]; norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_alg1, example1CRN] at hj ⊢
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_alg1, example1CRN] at hj ⊢

/-- Example 1 has no critical siphons: every nonempty siphon contains the support of either
$X_1 + X_3$ or $X_1 + X_2 + 2 X_4$. -/
theorem example1_noCriticalSiphons : ∀ P : Set (Fin 4), ¬ example1CRN.IsCriticalSiphon P := by
  intro P hcrit
  obtain ⟨hsiph, hnc⟩ := (example1CRN.isCriticalSiphon_def P).mp hcrit
  obtain ⟨⟨i₀, hi₀⟩, hio⟩ := (example1CRN.isSiphon_def P).mp hsiph
  have hstep : ∀ (j : Fin 3) (i : Fin 4), i ∈ P → 0 < example1CRN.beta i j →
      ∃ i' ∈ P, 0 < example1CRN.alpha i' j := fun j i hi hβ ↦
    example1CRN.mem_outputReactions_iff.mp
      (hio (example1CRN.mem_inputReactions_iff.mpr ⟨i, hi, hβ⟩))
  have h1_0 : (1 : Fin 4) ∈ P → (0 : Fin 4) ∈ P := fun h1 ↦ by
    obtain ⟨i, hiP, hal⟩ := hstep 0 1 h1 (by decide)
    fin_cases i; · exact hiP
    all_goals simp [example1CRN] at hal
  have h2_0 : (2 : Fin 4) ∈ P → (0 : Fin 4) ∈ P := fun h2 ↦ by
    obtain ⟨i, hiP, hal⟩ := hstep 0 2 h2 (by decide)
    fin_cases i; · exact hiP
    all_goals simp [example1CRN] at hal
  have h3_1 : (3 : Fin 4) ∈ P → (1 : Fin 4) ∈ P := fun h3 ↦ by
    obtain ⟨i, hiP, hal⟩ := hstep 1 3 h3 (by decide)
    fin_cases i
    · simp [example1CRN] at hal
    · exact hiP
    all_goals simp [example1CRN] at hal
  have h0_mem : (0 : Fin 4) ∈ P := by
    fin_cases i₀
    · exact hi₀
    · exact h1_0 hi₀
    · exact h2_0 hi₀
    · exact h1_0 (h3_1 hi₀)
  obtain ⟨i, hiP, hal⟩ := hstep 2 0 h0_mem (by decide)
  rw [example1CRN.isCriticalSpeciesSet_def] at hnc
  fin_cases i
  · simp [example1CRN] at hal
  · simp [example1CRN] at hal
  · refine hnc ⟨![1, 0, 1, 0], example1CRN_conservationLaw₁, fun s hs ↦ ?_⟩
    rw [mem_vecSupport_iff] at hs; fin_cases s <;> simp_all
  · have h1_mem := h3_1 hiP
    refine hnc ⟨![1, 1, 0, 2], example1CRN_conservationLaw₂, fun s hs ↦ ?_⟩
    rw [mem_vecSupport_iff] at hs; fin_cases s <;> simp_all

/-! ## 3. Section VI.B Example 2 (Feinberg's Zero-Deficiency Network) -/

/-- Section VI.B Example 2 (Feinberg 1995):
$X_1 \rightleftharpoons 2 X_2$, $X_1 + X_3 \rightleftharpoons X_3 \to X_2 + X_5 \to X_1 + X_3$,
with species indexed as $(X_1, X_2, X_3, X_5)$. -/
def example2CRN : ReactionNetwork (Fin 4) (Fin 6) where
  alpha := !![1, 0, 1, 0, 0, 0; 0, 2, 0, 0, 0, 1; 0, 0, 1, 1, 1, 0; 0, 0, 0, 0, 0, 1]
  beta := !![0, 1, 0, 1, 0, 1; 2, 0, 0, 0, 1, 0; 0, 0, 1, 1, 0, 1; 0, 0, 0, 0, 1, 0]

lemma example2CRN_stoichMatrix :
    example2CRN.stoichMatrix =
      !![-1, 1, -1, 1, 0, 1; 2, -2, 0, 0, 1, -1; 0, 0, 0, 0, -1, 1; 0, 0, 0, 0, 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example2CRN]

lemma example2CRN_hasPositiveFluxInKer : example2CRN.HasPositiveFluxInKer := by
  rw [ReactionNetwork.hasPositiveFluxInKer_def]
  refine ⟨![1, 1, 2, 1, 1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  ext i; rw [example2CRN_stoichMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; norm_num

lemma example2CRN_not_noAutocatalysis : ¬ example2CRN.NoAutocatalysis := by
  rw [ReactionNetwork.noAutocatalysis_def]; intro h; have h22 := h 2 2; simp [example2CRN] at h22

/-- For every strictly positive mass-action rate vector $k \gg 0$, the negative Jacobian
$-\Gamma \frac{\partial R}{\partial x}(x)$ of Example 2 fails to be a $P_0$-matrix at some
interior state $x \gg 0$ (violating Theorem 8). -/
theorem example2CRN_jacobian_not_isP0Matrix {k : Fin 6 → ℝ} (hk : k ∈ posOrthant (Fin 6)) :
    ∃ x ∈ posOrthant (Fin 4),
      ¬ (-(example2CRN.stoichMatrix *
        rateJacobian (example2CRN.massActionKinetics k) x)).IsP0Matrix := by
  have hk0 : 0 < k 0 := hk 0; have hk1 : 0 < k 1 := hk 1; have hk2 : 0 < k 2 := hk 2
  have hk3 : 0 < k 3 := hk 3; have hk4 : 0 < k 4 := hk 4; have hk5 : 0 < k 5 := hk 5
  let x : Fin 4 → ℝ :=
    ![k 3 / (2 * k 2), 1, 1, (4 * k 1 * k 2 * k 4 + 1) / (k 0 * k 5 * (k 3 + 2 * k 4))]
  have hx_pos : x ∈ posOrthant (Fin 4) := by
    intro i; fin_cases i
    · exact div_pos hk3 (by positivity)
    · norm_num [x]
    · norm_num [x]
    · exact div_pos (by positivity) (by positivity)
  refine ⟨x, hx_pos, fun hP0 ↦ ?_⟩
  have hx_nn := posOrthant_subset_nonnegOrthant _ hx_pos
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    -(example2CRN.stoichMatrix * rateJacobian (example2CRN.massActionKinetics k) x)
  have hdet_nn : 0 ≤ (M.submatrix Fin.castSucc Fin.castSucc).det :=
    (hP0.submatrix_injective (Fin.castSucc_injective 3)).det_nonneg
  have hJ : ∀ j : Fin 6, ∀ i : Fin 4,
      rateJacobian (example2CRN.massActionKinetics k) x j i =
        if example2CRN.alpha i j = 0 then 0
        else k j * (example2CRN.alpha i j : ℝ) * x i ^ (example2CRN.alpha i j - 1) *
          ∏ i' ∈ Finset.univ.erase i, x i' ^ example2CRN.alpha i' j :=
    fun j i ↦ rateJacobian_massActionKinetics_apply example2CRN k hx_nn j i
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have hdet_val : (M.submatrix Fin.castSucc Fin.castSucc).det =
      4 * k 1 * k 2 * k 4 * x 1 * x 2 + 2 * k 0 * k 5 * x 3 * (k 2 * x 0 - k 3 - k 4) := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.submatrix_apply, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_six, example2CRN_stoichMatrix, hJ]
    simp [example2CRN, he0, he1, he2]; ring
  have hneg : 4 * k 1 * k 2 * k 4 * x 1 * x 2 +
      2 * k 0 * k 5 * x 3 * (k 2 * x 0 - k 3 - k 4) = -1 := by
    have hx0 : x 0 = k 3 / (2 * k 2) := rfl; have hx1 : x 1 = 1 := rfl; have hx2 : x 2 = 1 := rfl
    have hx3 : x 3 = (4 * k 1 * k 2 * k 4 + 1) / (k 0 * k 5 * (k 3 + 2 * k 4)) := rfl
    rw [hx0, hx1, hx2, hx3]
    have hd1 : (2 * k 2) ≠ 0 := by positivity
    have hd2 : k 0 * k 5 * (k 3 + 2 * k 4) ≠ 0 := by positivity
    field_simp; ring
  linarith

/-- Example 2 admits the critical deadlock $\{X_1, X_2, X_3\}$ (only $X_3 + X_5$ is conserved). -/
theorem example2CRN_has_criticalDeadlock :
    example2CRN.IsCriticalDeadlock ({0, 1, 2} : Set (Fin 4)) := by
  rw [ReactionNetwork.isCriticalDeadlock_def, ReactionNetwork.isDeadlock_def,
    ReactionNetwork.isSiphon_def, ReactionNetwork.isCriticalSpeciesSet_def]
  have hout : example2CRN.outputReactions ({0, 1, 2} : Set (Fin 4)) = Set.univ := by
    ext j; simp only [ReactionNetwork.mem_outputReactions_iff, Set.mem_univ, iff_true]
    exact ⟨![0, 1, 0, 2, 2, 1] j, by fin_cases j <;> simp, by fin_cases j <;> decide⟩
  refine ⟨⟨⟨⟨0, by simp⟩, by rw [hout]; exact Set.subset_univ _⟩, hout⟩, ?_⟩
  rintro ⟨d, hcons, hsupp⟩
  obtain ⟨hsemi, hd_vec⟩ := (example2CRN.isConservationLaw_def d).mp hcons
  obtain ⟨_, i₀, hi₀⟩ := (isSemipositive_def d).mp hsemi
  have hc2 : -d 0 = 0 := by
    have h := congrFun hd_vec 2; rw [example2CRN_stoichMatrix] at h
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h; linarith
  have hc0 : -d 0 + 2 * d 1 = 0 := by
    have h := congrFun hd_vec 0; rw [example2CRN_stoichMatrix] at h
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h; linarith
  have hc4 : d 1 - d 2 + d 3 = 0 := by
    have h := congrFun hd_vec 4; rw [example2CRN_stoichMatrix] at h
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h; linarith
  have hd3_pos : 0 < d 3 := by
    fin_cases i₀
    · exact absurd hi₀ (by change ¬ 0 < d 0; linarith)
    · exact absurd hi₀ (by change ¬ 0 < d 1; linarith)
    · change 0 < d 2 at hi₀; linarith
    · exact hi₀
  have hmem : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) :=
    hsupp (mem_vecSupport_iff.mpr (ne_of_gt hd3_pos))
  simp at hmem

/-- Example 2 possesses both a positive interior equilibrium and a boundary equilibrium within the
same stoichiometric compatibility class under mass-action kinetics. -/
theorem example2CRN_interior_and_boundary_equilibria :
    let k : Fin 6 → ℝ := ![1, 1, 2, 1, 1, 1]
    let x₀ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let x_bdry : Fin 4 → ℝ := ![0, 0, 0, 2]
    x₀ ∈ posOrthant (Fin 4) ∧
      x₀ ∈ example2CRN.equilibriumSet (example2CRN.massActionKinetics k) x₀ ∧
      x_bdry ∈ example2CRN.equilibriumSet (example2CRN.massActionKinetics k) x₀ := by
  intro k x₀ x_bdry
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ?_, ?_⟩
  · rw [ReactionNetwork.mem_equilibriumSet_iff, ReactionNetwork.mem_stoichClass_iff,
      ReactionNetwork.drift_def]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ⟨0, by simp⟩⟩, ?_⟩
    ext i; rw [example2CRN_stoichMatrix]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.prod_univ_four,
        example2CRN, k, x₀]; norm_num
  · rw [ReactionNetwork.mem_equilibriumSet_iff, ReactionNetwork.mem_stoichClass_iff,
      ReactionNetwork.drift_def]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x_bdry],
      ⟨![-1, 0, 2, 0, 1, 0], ?_⟩⟩, ?_⟩
    · ext i; rw [example2CRN_stoichMatrix]
      fin_cases i <;> simp [x₀, x_bdry] <;> norm_num
    · ext i; rw [example2CRN_stoichMatrix]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.prod_univ_four,
          example2CRN, k, x_bdry]

/-! ## 4. Section VI.B Example 3 (Parametric Family of Deficiency $n \ge 1$) -/

/-- Species index type for Example 3: $X_0, \dots, X_n$ (`Sum.inl`),
complexes $E_1 X_1, \dots, E_n X_n$ (`Sum.inr (Sum.inl _)`), and free enzymes
$E_1, \dots, E_n$ (`Sum.inr (Sum.inr _)`). Total cardinality: $3n + 1$. -/
abbrev Example3Species (n : ℕ) := Fin (n + 1) ⊕ Fin n ⊕ Fin n

/-- Reaction index type for Example 3: for each stage $k \in \{0, \dots, n-1\}$,
`(k, 0)` is $X_k + E_k \to E_k X_k$, `(k, 1)` is $E_k X_k \to X_{k+1} + E_k$,
and `(k, 2)` is $X_{k+1} \to X_k$. Total cardinality: $3n$. -/
abbrev Example3Reaction (n : ℕ) := Fin n × Fin 3

/-- Section VI.B Example 3 parametric CRN family (arbitrary $n \ge 1$): $3n+1$ species and $3n$
reactions forming $n$ sequential enzymatic steps with reverse conversions $X_{k+1} \to X_k$. -/
def example3CRN (n : ℕ) : ReactionNetwork (Example3Species n) (Example3Reaction n) where
  alpha s r :=
    match s, r.2.val with
    | Sum.inl i, 0 => if i = r.1.castSucc then 1 else 0
    | Sum.inl i, 2 => if i = r.1.succ then 1 else 0
    | Sum.inr (Sum.inl m), 1 => if m = r.1 then 1 else 0
    | Sum.inr (Sum.inr m), 0 => if m = r.1 then 1 else 0
    | _, _ => 0
  beta s r :=
    match s, r.2.val with
    | Sum.inl i, 1 => if i = r.1.succ then 1 else 0
    | Sum.inl i, 2 => if i = r.1.castSucc then 1 else 0
    | Sum.inr (Sum.inl m), 0 => if m = r.1 then 1 else 0
    | Sum.inr (Sum.inr m), 1 => if m = r.1 then 1 else 0
    | _, _ => 0

lemma example3CRN_card_species (n : ℕ) : Fintype.card (Example3Species n) = 3 * n + 1 := by
  simp [Example3Species]; omega

lemma example3CRN_card_reactions (n : ℕ) : Fintype.card (Example3Reaction n) = 3 * n := by
  simp [Example3Reaction]; omega

private lemma example3CRN_stoich_enzyme_add_complex (n : ℕ) (m : Fin n) (r : Example3Reaction n) :
    (example3CRN n).stoichMatrix (Sum.inr (Sum.inr m)) r +
      (example3CRN n).stoichMatrix (Sum.inr (Sum.inl m)) r = 0 := by
  rcases r with ⟨k, t⟩; fin_cases t <;> by_cases h : m = k <;> simp [example3CRN, h]

lemma example3CRN_isWellPosed (n : ℕ) : (example3CRN n).IsWellPosedNetwork := by
  rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
    ReactionNetwork.hasPositiveFluxInKer_def]
  refine ⟨?_, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  · intro s ⟨k, t⟩
    rcases s with i | m | m
    · fin_cases t
      · simp [example3CRN]
      · simp [example3CRN]
      · by_cases h1 : i = k.succ
        · subst h1
          have hne : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
          simp [example3CRN, hne]
        · simp [example3CRN, h1]
    · fin_cases t <;> simp [example3CRN]
    · fin_cases t <;> simp [example3CRN]
  · ext s
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, Fintype.sum_prod_type]
    rcases s with i | m | m
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Fin.sum_univ_three]
      by_cases h1 : i = k.castSucc <;> by_cases h2 : i = k.succ
      · exact absurd (congrArg Fin.val (h1.symm.trans h2)) (by simp)
      all_goals simp [example3CRN, h1, h2]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Fin.sum_univ_three]; by_cases h : m = k <;> simp [example3CRN, h]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Fin.sum_univ_three]; by_cases h : m = k <;> simp [example3CRN, h]

lemma example3CRN_isConservative (n : ℕ) : (example3CRN n).IsConservative := by
  rw [ReactionNetwork.isConservative_def]
  let d : Example3Species n → ℝ := fun s ↦ match s with
    | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => 1
  refine ⟨d, fun s ↦ by rcases s with _ | _ | _ <;> norm_num [d], ?_⟩
  ext ⟨k, t⟩; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fintype.sum_sum_type, d]
  fin_cases t <;> simp [example3CRN] <;> norm_num

/-- Diagonal weight vector $D = \mathrm{diag}(I_{2n+1}, 0_n)$ for Example 3: weight $1$ on
$X_0, \dots, X_n$ and $E_1 X_1, \dots, E_n X_n$, and $0$ on free enzymes $E_1, \dots, E_n$. -/
def example3Weights (n : ℕ) : Example3Species n → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

/-- Convex PWLR matrix for Example 3 representing $V(x) = \|D \dot{x}\|_1$. -/
def example3C (n : ℕ) : Matrix (Example3Species n → Bool) (Example3Reaction n) ℝ :=
  weightedL1Matrix (example3CRN n) (example3Weights n)

lemma example3C_cvxPWL_eq (n : ℕ) (r : Example3Reaction n → ℝ) :
    cvxPWL (example3C n) r =
      ∑ i : Example3Species n, example3Weights n i * |((example3CRN n).stoichMatrix *ᵥ r) i| :=
  cvxPWL_weightedL1Matrix (example3CRN n)
    (fun s ↦ by rcases s with _ | _ | _ <;> simp [example3Weights]) r

/-- For every $n \in \mathbb{N}$, $V(x) = \|D \Gamma R(x)\|_1$ with
$D = \mathrm{diag}(I_{2n+1}, 0_n)$ is a convex PWLR Lyapunov function for Example 3. -/
theorem example3CRN_isCvxPWLRLyapunov (n : ℕ) :
    IsCvxPWLRLyapunovForFamily (example3CRN n) (example3C n) := by
  have hw : ∀ i, 0 ≤ example3Weights n i := fun s ↦ by
    rcases s with _ | _ | _ <;> simp [example3Weights]
  have hdrift_rel : ∀ (r : Example3Reaction n → ℝ) (m : Fin n),
      ((example3CRN n).stoichMatrix *ᵥ r) (Sum.inr (Sum.inr m)) =
        -((example3CRN n).stoichMatrix *ᵥ r) (Sum.inr (Sum.inl m)) := fun r m ↦ by
    have hsum : ((example3CRN n).stoichMatrix *ᵥ r) (Sum.inr (Sum.inr m)) +
        ((example3CRN n).stoichMatrix *ᵥ r) (Sum.inr (Sum.inl m)) = 0 := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ by
        rw [← add_mul, example3CRN_stoich_enzyme_add_complex, zero_mul]
    linarith
  refine l1_weighted_stoich_isCvxPWLRLyapunov (example3CRN n)
    ((example3CRN n).isWellPosedNetwork_def.mp (example3CRN_isWellPosed n)).2 hw ?_ ?_
  · intro r hr; ext s
    rcases s with i | m | m
    · exact hr (Sum.inl i) (by simp [example3Weights])
    · exact hr (Sum.inr (Sum.inl m)) (by simp [example3Weights])
    · rw [hdrift_rel r m, hr (Sum.inr (Sum.inl m)) (by simp [example3Weights]), neg_zero]; rfl
  · intro r σ hσ hact s ⟨k, t⟩ hal
    have hsum_eq : ∑ i : Example3Species n, σ i * example3Weights n i *
        (example3CRN n).stoichMatrix i (k, t) =
        ![-σ (Sum.inl k.castSucc) + σ (Sum.inr (Sum.inl k)),
          -σ (Sum.inr (Sum.inl k)) + σ (Sum.inl k.succ),
          -σ (Sum.inl k.succ) + σ (Sum.inl k.castSucc)] t := by
      fin_cases t
      · simp [Fintype.sum_sum_type, example3Weights, example3CRN]
      · simp [Fintype.sum_sum_type, example3Weights, example3CRN]; ring
      · simp [Fintype.sum_sum_type, example3Weights, example3CRN, mul_sub,
          Finset.sum_sub_distrib]
        ring
    rw [hsum_eq]
    fin_cases t
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rcases s with i | m | m
      · have hi : i = k.castSucc := by
          by_contra hne; simp [example3CRN, hne] at hal
        subst hi
        exact sign_one_le_zero (hσ _) (hact (Sum.inl k.castSucc) (by simp [example3Weights]))
      · simp [example3CRN] at hal
      · have hm : m = k := by by_contra hne; simp [example3CRN, hne] at hal
        subst hm; rw [hdrift_rel r m]
        have hrew : (-σ (Sum.inl m.castSucc) + σ (Sum.inr (Sum.inl m))) *
            -((example3CRN n).stoichMatrix *ᵥ r) (Sum.inr (Sum.inl m)) =
            (-σ (Sum.inr (Sum.inl m)) + σ (Sum.inl m.castSucc)) *
              ((example3CRN n).stoichMatrix *ᵥ r) (Sum.inr (Sum.inl m)) := by ring
        rw [hrew]
        exact sign_one_le_zero (hσ _) (hact (Sum.inr (Sum.inl m)) (by simp [example3Weights]))
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rcases s with i | m | m
      · simp [example3CRN] at hal
      · have hm : m = k := by by_contra hne; simp [example3CRN, hne] at hal
        subst hm
        exact sign_one_le_zero (hσ _) (hact (Sum.inr (Sum.inl m)) (by simp [example3Weights]))
      · simp [example3CRN] at hal
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two]
      rcases s with i | m | m
      · have hi : i = k.succ := by by_contra hne; simp [example3CRN, hne] at hal
        subst hi
        exact sign_one_le_zero (hσ _) (hact (Sum.inl k.succ) (by simp [example3Weights]))
      · simp [example3CRN] at hal
      · simp [example3CRN] at hal

/-! ## 5. Section VI.B Example 4 (PWLR Lyapunov Function with Unbounded Trajectories) -/

/-- Section VI.B Example 4: $X_3 \xrightarrow{k_1} X_1$, $0 \xrightarrow{k_2} X_2$,
$X_1 + X_2 \xrightarrow{k_3} X_3$. -/
def example4CRN : ReactionNetwork (Fin 3) (Fin 3) where
  alpha := !![0, 0, 1; 0, 0, 1; 1, 0, 0]
  beta := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

lemma example4CRN_stoichMatrix :
    example4CRN.stoichMatrix = !![1, 0, -1; 0, 1, -1; -1, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example4CRN]

lemma example4CRN_isWellPosed : example4CRN.IsWellPosedNetwork := by
  rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
    ReactionNetwork.hasPositiveFluxInKer_def]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    ![1, 1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  ext i; rw [example4CRN_stoichMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma example4CRN_unique_output : ∀ i : Fin 3, ∃! j : Fin 3, 0 < example4CRN.alpha i j := by
  intro i; fin_cases i
  · exact ⟨2, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example4CRN]⟩
  · exact ⟨2, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example4CRN]⟩
  · exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> simp_all [example4CRN]⟩

lemma example4CRN_mulVec_eq_zero_iff (r : Fin 3 → ℝ) :
    example4CRN.stoichMatrix *ᵥ r = 0 ↔ r 0 = r 2 ∧ r 1 = r 2 := by
  rw [example4CRN_stoichMatrix]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1; exact ⟨by linarith, by linarith⟩

theorem example4CRN_ker_eq_span_and_finrank :
    LinearMap.ker example4CRN.stoichMatrix.mulVecLin = Submodule.span ℝ {![1, 1, 1]} ∧
      Module.finrank ℝ (LinearMap.ker example4CRN.stoichMatrix.mulVecLin) = 1 :=
  finrank_ker_eq_one_of_span example4CRN.stoichMatrix ![1, 1, 1]
    (fun h ↦ by have := congrFun h 0; norm_num at this) fun r ↦ by
      rw [example4CRN_mulVec_eq_zero_iff]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨r 2, by ext j; fin_cases j <;> simp [h0, h1]⟩,
        fun ⟨_, hr⟩ ↦ by subst hr; simp⟩

/-- The max-min matrix `example1C_maxmin` defines a valid convex PWLR Lyapunov function for
Example 4 via Theorem 5. -/
theorem example4CRN_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily example4CRN example1C_maxmin := by
  refine theorem5_cvx_sufficiency
    (example4CRN.isWellPosedNetwork_def.mp example4CRN_isWellPosed).2 ?_ ?_
  · rw [satisfiesC2_def]; intro r; rw [example4CRN_mulVec_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
      ext k; fin_cases k <;>
        simp [example1C_maxmin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith⟩
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [example1C_maxmin, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rw [satisfiesC4Prime_def]
    have hcons : ∀ k, HasConsistentReactantSigns example4CRN (example1C_maxmin k) :=
      fun k ↦ hasConsistentReactantSigns_of_unique_output example4CRN_unique_output _
    refine ⟨hcons, fun k i hi ↦ ?_⟩
    fin_cases k <;> fin_cases i <;> dsimp only
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example4CRN] at hj ⊢
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example4CRN] at hj ⊢
    · exact c4_pos (hcons 0) 0 (by simp [example1C_maxmin]) (by decide) (Sum.inr 1) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example4CRN, example1C_maxmin])
    · exact c4_neg (hcons 1) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example4CRN, example1C_maxmin])
    · exact c4_neg (hcons 1) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 1) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example4CRN, example1C_maxmin] <;> norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example1C_maxmin, example4CRN] at hj ⊢
    · exact c4_pos (hcons 2) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 2) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example4CRN, example1C_maxmin] <;> norm_num)
    · exact c4_pos (hcons 2) 2 (by simp [example1C_maxmin]) (by decide) (Sum.inr 0) 1
        (by norm_num) (by ext j; fin_cases j <;> simp [example4CRN, example1C_maxmin])
    · exact c4_neg (hcons 2) 0 (by simp [example1C_maxmin]) (by decide) (Sum.inr 2) (1 / 2)
        (by norm_num) (by ext j; fin_cases j <;> simp [example4CRN, example1C_maxmin] <;> norm_num)

lemma example4CRN_mem_stoichClass_iff (x₀ x : Fin 3 → ℝ) :
    x ∈ example4CRN.stoichClass x₀ ↔ x ∈ nonnegOrthant (Fin 3) ∧ x 0 + x 2 = x₀ 0 + x₀ 2 := by
  rw [ReactionNetwork.mem_stoichClass_iff]
  constructor
  · rintro ⟨hx, w, rfl⟩; refine ⟨hx, ?_⟩
    rw [example4CRN_stoichMatrix]; simp [dotProduct, Fin.sum_univ_three]; ring
  · rintro ⟨hx, hsum⟩; refine ⟨hx, ![x 0 - x₀ 0, x 1 - x₀ 1, 0], ?_⟩
    ext i; rw [example4CRN_stoichMatrix]
    fin_cases i <;> simp; linarith

private lemma example4CRN_massAction_eq (k x : Fin 3 → ℝ) :
    example4CRN.massActionKinetics k x 0 = k 0 * x 2 ∧
    example4CRN.massActionKinetics k x 1 = k 1 ∧
    example4CRN.massActionKinetics k x 2 = k 2 * x 0 * x 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.prod_univ_three, example4CRN]
  · simp [Fin.prod_univ_three, example4CRN]
  · simp [Fin.prod_univ_three, example4CRN]; ring

/-- Under mass-action kinetics with $k_1, k_2, k_3 > 0$, when $A = x_{0,1} + x_{0,3} > k_2 / k_1$,
the unique equilibrium in $\mathscr{C}_{x_0}$ is the positive state
$(A - k_2 / k_1, \; k_1 k_2 / (k_3 (k_1 A - k_2)), \; k_2 / k_1)$. -/
theorem example4CRN_equilibriumSet_gt {k x₀ : Fin 3 → ℝ} (hk : k ∈ posOrthant (Fin 3))
    (hA : k 1 / k 0 < x₀ 0 + x₀ 2) :
    let A := x₀ 0 + x₀ 2
    let xStar : Fin 3 → ℝ :=
      ![A - k 1 / k 0, k 0 * k 1 / (k 2 * (k 0 * A - k 1)), k 1 / k 0]
    xStar ∈ posOrthant (Fin 3) ∧
      example4CRN.equilibriumSet (example4CRN.massActionKinetics k) x₀ = {xStar} := by
  intro A xStar
  have hk0 : 0 < k 0 := hk 0; have hk1 : 0 < k 1 := hk 1; have hk2 : 0 < k 2 := hk 2
  have hden : 0 < k 0 * A - k 1 := by linarith [(div_lt_iff₀ hk0).mp hA]
  have hxStar_pos : xStar ∈ posOrthant (Fin 3) := by
    intro i; fin_cases i
    · change 0 < A - k 1 / k 0; linarith
    · exact div_pos (mul_pos hk0 hk1) (mul_pos hk2 hden)
    · exact div_pos hk1 hk0
  refine ⟨hxStar_pos, ?_⟩; ext x
  rw [ReactionNetwork.mem_equilibriumSet_iff, example4CRN_mem_stoichClass_iff,
    ReactionNetwork.drift_def, example4CRN_mulVec_eq_zero_iff, Set.mem_singleton_iff]
  obtain ⟨hR0, hR1, hR2⟩ := example4CRN_massAction_eq k x; rw [hR0, hR1, hR2]
  constructor
  · rintro ⟨⟨_, hsum⟩, h0, h1⟩
    have hx2 : x 2 = k 1 / k 0 := by rw [eq_div_iff hk0.ne']; linarith
    have hx0 : x 0 = A - k 1 / k 0 := by dsimp only [A]; linarith
    have hx1 : x 1 = k 0 * k 1 / (k 2 * (k 0 * A - k 1)) := by
      have h21 : k 2 * (A - k 1 / k 0) * x 1 = k 1 := by rw [← hx0]; linarith
      rw [eq_div_iff (mul_pos hk2 hden).ne']
      have hk0_ne : k 0 ≠ 0 := hk0.ne'
      have hmul : (A - k 1 / k 0) * k 0 = k 0 * A - k 1 := by field_simp
      nlinarith
    ext i; fin_cases i <;> simpa [xStar]
  · rintro rfl
    have h0 : xStar 0 = A - k 1 / k 0 := rfl
    have h1 : xStar 1 = k 0 * k 1 / (k 2 * (k 0 * A - k 1)) := rfl
    have h2 : xStar 2 = k 1 / k 0 := rfl
    have hk0_ne : k 0 ≠ 0 := hk0.ne'; have hk2_ne : k 2 ≠ 0 := hk2.ne'
    have hden_ne : k 0 * A - k 1 ≠ 0 := hden.ne'
    have hA' : A - k 1 / k 0 = (k 0 * A - k 1) / k 0 := by field_simp
    rw [h0, h1, h2]
    refine ⟨⟨posOrthant_subset_nonnegOrthant _ hxStar_pos, by dsimp only [A]; ring⟩,
      by rw [hA']; field_simp, by rw [hA']; field_simp⟩

/-- Under mass-action kinetics with $k_1, k_2, k_3 > 0$, when $x_{0,1} + x_{0,3} \le k_2 / k_1$,
the stoichiometric compatibility class $\mathscr{C}_{x_0}$ contains no equilibrium. -/
theorem example4CRN_equilibriumSet_le_empty {k x₀ : Fin 3 → ℝ} (hk : k ∈ posOrthant (Fin 3))
    (hA : x₀ 0 + x₀ 2 ≤ k 1 / k 0) :
    example4CRN.equilibriumSet (example4CRN.massActionKinetics k) x₀ = ∅ := by
  ext x
  rw [ReactionNetwork.mem_equilibriumSet_iff, example4CRN_mem_stoichClass_iff,
    ReactionNetwork.drift_def, example4CRN_mulVec_eq_zero_iff]
  obtain ⟨hR0, hR1, hR2⟩ := example4CRN_massAction_eq k x
  rw [hR0, hR1, hR2, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hx_nn, hsum⟩, h0, h1⟩
  have hk0 : 0 < k 0 := hk 0; have hk1 : 0 < k 1 := hk 1
  have hx2 : x 2 = k 1 / k 0 := by rw [eq_div_iff hk0.ne']; linarith
  have hx0_eq : x 0 = 0 := le_antisymm (by linarith) (hx_nn 0)
  rw [hx0_eq, mul_zero, zero_mul] at h1; linarith

/-- Under mass-action kinetics with $k_1, k_2, k_3 > 0$, when $x_{0,1} + x_{0,3} \le k_2 / k_1$,
every forward CRN solution starting at $x_0$ has unbounded $X_2$-coordinate on $[0, \infty)$. -/
theorem example4CRN_solution_unbounded_le {k x₀ : Fin 3 → ℝ} (hk : k ∈ posOrthant (Fin 3))
    (hx₀ : x₀ ∈ nonnegOrthant (Fin 3)) (hA : x₀ 0 + x₀ 2 ≤ k 1 / k 0)
    {x : ℝ → Fin 3 → ℝ}
    (hsol : example4CRN.IsCRNSolution (example4CRN.massActionKinetics k) x) (hinit : x 0 = x₀) :
    ¬ ∃ M : ℝ, ∀ t ≥ 0, x t 1 ≤ M := by
  have hk0 : 0 < k 0 := hk 0; have hk1 : 0 < k 1 := hk 1; have hk2 : 0 < k 2 := hk 2
  have hinv : ∀ t ≥ 0, x t ∈ example4CRN.stoichClass x₀ :=
    stoichClass_invariant example4CRN hsol
      (example4CRN.mem_stoichClass_iff.mpr ⟨by rwa [hinit], 0, by simp [hinit]⟩)
  have hcons : ∀ t ≥ 0, x t 0 + x t 2 = x₀ 0 + x₀ 2 := fun t ht ↦
    ((example4CRN_mem_stoichClass_iff x₀ (x t)).mp (hinv t ht)).2
  have hcoord : ∀ t ≥ 0, ∀ i : Fin 3,
      HasDerivWithinAt (fun s ↦ x s i)
        (example4CRN.drift (example4CRN.massActionKinetics k) (x t) i) (Ici 0) t := fun t ht i ↦
    hasDerivWithinAt_pi.mp (((example4CRN.isCRNSolution_def _ _).mp hsol).2 t ht) i
  have hdrift : ∀ y : Fin 3 → ℝ,
      example4CRN.drift (example4CRN.massActionKinetics k) y 0 = k 0 * y 2 - k 2 * y 0 * y 1 ∧
      example4CRN.drift (example4CRN.massActionKinetics k) y 1 = k 1 - k 2 * y 0 * y 1 ∧
      example4CRN.drift (example4CRN.massActionKinetics k) y 2 = -k 0 * y 2 + k 2 * y 0 * y 1 := by
    intro y; obtain ⟨hR0, hR1, hR2⟩ := example4CRN_massAction_eq k y
    rw [ReactionNetwork.drift_def, example4CRN_stoichMatrix]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hR0, hR1, hR2]; simp; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hR0, hR1, hR2]; simp; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hR0, hR1, hR2]; simp
  rintro ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans ((((example4CRN.isCRNSolution_def _ _).mp hsol).1 0 le_rfl) 1)
    (hM 0 le_rfl)
  let A : ℝ := x₀ 0 + x₀ 2
  have hderiv_sum : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ x s 1 + x s 2) (k 1 - k 0 * x t 2) (Ici 0) t := fun t ht ↦ by
    have h1 := hcoord t ht 1; rw [(hdrift (x t)).2.1] at h1
    have h2 := hcoord t ht 2; rw [(hdrift (x t)).2.2] at h2
    convert h1.add h2 using 1; ring
  have hblow : ∀ (t₀ c : ℝ), 0 ≤ t₀ → 0 < c → (∀ s ≥ t₀, c ≤ k 1 - k 0 * x s 2) → False := by
    intro t₀ c ht₀ hc hlb
    have hmono : MonotoneOn (fun s ↦ x s 1 + x s 2 - c * s) (Ici t₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
        (fun s hs ↦ (((hderiv_sum s (le_trans ht₀ hs)).sub
          ((hasDerivWithinAt_id s (Ici 0)).const_mul c)).mono
          (Ici_subset_Ici.mpr ht₀)).continuousWithinAt)
        (fun s hs ↦ (((hderiv_sum s (le_trans ht₀ (interior_subset hs))).sub
          (by simpa using (hasDerivWithinAt_id s (Ici 0)).const_mul c)).mono
          (interior_subset.trans (Ici_subset_Ici.mpr ht₀))))
        (fun s hs ↦ by linarith [hlb s (interior_subset hs)])
    let T : ℝ := max t₀ (t₀ + (M + A - (x t₀ 1 + x t₀ 2) + 1) / c)
    have hTt₀ : t₀ ≤ T := le_max_left _ _; have hT0 : 0 ≤ T := le_trans ht₀ hTt₀
    have hle := hmono (le_rfl : t₀ ∈ Ici t₀) hTt₀ hTt₀
    have hx1_le := hM T hT0
    have hx2_le : x T 2 ≤ A := by
      linarith [hcons T hT0, (((example4CRN.isCRNSolution_def _ _).mp hsol).1 T hT0) 0]
    have hcT : M + A - (x t₀ 1 + x t₀ 2) + 1 ≤ c * (T - t₀) := by
      have h1 := mul_div_cancel₀ (M + A - (x t₀ 1 + x t₀ 2) + 1) hc.ne'
      have h2 := le_max_right t₀ (t₀ + (M + A - (x t₀ 1 + x t₀ 2) + 1) / c)
      nlinarith
    linarith
  rcases hA.lt_or_eq with hlt | heq
  · refine hblow 0 (k 1 - k 0 * A) le_rfl (by linarith [(lt_div_iff₀ hk0).mp hlt]) fun s hs ↦ ?_
    have hx2_le : x s 2 ≤ A := by
      linarith [hcons s hs, (((example4CRN.isCRNSolution_def _ _).mp hsol).1 s hs) 0]
    nlinarith
  · let L : ℝ := k 0 + k 2 * M
    have hL_pos : 0 < L := by positivity
    let u : ℝ → ℝ := fun s ↦ Real.exp (L * s) * (x s 0 - k 1 / L)
    have hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u
        (Real.exp (L * t) * (L * (x t 0 - k 1 / L) + (k 0 * x t 2 - k 2 * x t 0 * x t 1)))
        (Ici 0) t := fun t ht ↦ by
      have hexp : HasDerivWithinAt (fun s ↦ Real.exp (L * s)) (Real.exp (L * t) * L) (Ici 0) t :=
        ((Real.hasDerivAt_exp (L * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul L)).hasDerivWithinAt
      have h0 := hcoord t ht 0; rw [(hdrift (x t)).1] at h0
      convert hexp.mul (h0.sub_const (k 1 / L)) using 1; ring
    have hu_mono : MonotoneOn u (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s hs ↦ (hu_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hu_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := interior_subset hs
          refine mul_nonneg (Real.exp_pos _).le ?_
          have hA_eq : k 0 * A = k 1 := by linarith [(eq_div_iff hk0.ne').mp heq]
          have hx0_nn := (((example4CRN.isCRNSolution_def _ _).mp hsol).1 s hs0) 0
          have hx1_le := hM s hs0
          have hL_mul : L * (k 1 / L) = k 1 := mul_div_cancel₀ _ hL_pos.ne'
          have hx2_eq : x s 2 = A - x s 0 := by linarith [hcons s hs0]
          rw [hx2_eq]; dsimp only [L]
          nlinarith [mul_nonneg hk2.le (mul_nonneg hx0_nn (sub_nonneg.mpr hx1_le))])
    let δ : ℝ := (k 1 / L) * (1 - Real.exp (-L))
    have hδ_pos : 0 < δ := mul_pos (div_pos hk1 hL_pos)
      (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL_pos)])
    refine hblow 1 (k 0 * δ) zero_le_one (mul_pos hk0 hδ_pos) fun s hs1 ↦ ?_
    have hs0 : 0 ≤ s := le_trans zero_le_one hs1
    have hle := hu_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs0 hs0
    dsimp only [u] at hle; rw [mul_zero, Real.exp_zero, one_mul] at hle
    have hx00_nn := (((example4CRN.isCRNSolution_def _ _).mp hsol).1 0 le_rfl) 0
    have h1 : -(k 1 / L) ≤ Real.exp (L * s) * (x s 0 - k 1 / L) := by linarith
    have hcancel : Real.exp (-(L * s)) * Real.exp (L * s) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : -(k 1 / L) * Real.exp (-(L * s)) ≤ x s 0 - k 1 / L := by
      calc -(k 1 / L) * Real.exp (-(L * s))
          = Real.exp (-(L * s)) * (-(k 1 / L)) := by ring
        _ ≤ Real.exp (-(L * s)) * (Real.exp (L * s) * (x s 0 - k 1 / L)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (Real.exp (-(L * s)) * Real.exp (L * s)) * (x s 0 - k 1 / L) := by ring
        _ = x s 0 - k 1 / L := by rw [hcancel, one_mul]
    have h3 : (k 1 / L) * Real.exp (-(L * s)) ≤ (k 1 / L) * Real.exp (-L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (div_pos hk1 hL_pos).le
    have hA_eq : k 0 * A = k 1 := by linarith [(eq_div_iff hk0.ne').mp heq]
    have hx2_eq : x s 2 = A - x s 0 := by linarith [hcons s hs0]
    rw [hx2_eq]; dsimp only [δ]; nlinarith

/-! ## 6. Section VI.B Example 5 (Max-Min Function on a 5-Species, 4-Reaction Network) -/

/-- Section VI.B Example 5:
$X_1 \to X_2$, $X_2 + X_4 \to X_3$, $X_3 \to X_1 + X_5$, $X_5 \to X_4$. -/
def example5CRN : ReactionNetwork (Fin 5) (Fin 4) where
  alpha := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  beta := !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

lemma example5CRN_stoichMatrix :
    example5CRN.stoichMatrix =
      !![-1, 0, 1, 0; 1, -1, 0, 0; 0, 1, -1, 0; 0, -1, 0, 1; 0, 0, 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example5CRN]

lemma example5CRN_isWellPosed : example5CRN.IsWellPosedNetwork := by
  rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
    ReactionNetwork.hasPositiveFluxInKer_def]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    ![1, 1, 1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  ext i; rw [example5CRN_stoichMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma example5CRN_isConservative : example5CRN.IsConservative := by
  rw [ReactionNetwork.isConservative_def]
  refine ⟨![1, 1, 2, 1, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  ext j; rw [example5CRN_stoichMatrix]
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> norm_num

lemma example5CRN_unique_output : ∀ i : Fin 5, ∃! j : Fin 4, 0 < example5CRN.alpha i j := by
  intro i
  exact ⟨![0, 1, 2, 1, 3] i, by fin_cases i <;> decide,
    fun j hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [example5CRN]⟩

lemma example5CRN_mulVec_eq_zero_iff (r : Fin 4 → ℝ) :
    example5CRN.stoichMatrix *ᵥ r = 0 ↔ r 0 = r 3 ∧ r 1 = r 3 ∧ r 2 = r 3 := by
  rw [example5CRN_stoichMatrix]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h4 := congrFun h 4
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h4
  exact ⟨by linarith, by linarith, by linarith⟩

theorem example5CRN_ker_eq_span_and_finrank :
    LinearMap.ker example5CRN.stoichMatrix.mulVecLin = Submodule.span ℝ {![1, 1, 1, 1]} ∧
      Module.finrank ℝ (LinearMap.ker example5CRN.stoichMatrix.mulVecLin) = 1 :=
  finrank_ker_eq_one_of_span example5CRN.stoichMatrix ![1, 1, 1, 1]
    (fun h ↦ by have := congrFun h 0; norm_num at this) fun r ↦ by
      rw [example5CRN_mulVec_eq_zero_iff]
      exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨r 3, by ext j; fin_cases j <;> simp [h0, h1, h2]⟩,
        fun ⟨_, hr⟩ ↦ by subst hr; simp⟩

/-- Pairwise difference matrix for $\tilde{V}(r) = \max_j r_j - \min_j r_j$ on $\mathbb{R}^4$
(Section VI.B, Example 5). -/
def example5C : Matrix (Fin 6) (Fin 4) ℝ :=
  !![1, -1, 0, 0; 1, 0, -1, 0; 1, 0, 0, -1; 0, 1, -1, 0; 0, 1, 0, -1; 0, 0, 1, -1]

private lemma example5C_row_eq_basis_sub (k : Fin 6) :
    ∃ p q : Fin 4, p ≠ q ∧ example5C k = Pi.single p (1 : ℝ) - Pi.single q (1 : ℝ) :=
  ⟨![0, 0, 0, 1, 1, 2] k, ![1, 2, 3, 2, 3, 3] k, by fin_cases k <;> decide,
    by ext j; fin_cases k <;> fin_cases j <;> simp [example5C]⟩

private lemma example5C_exists_fullCoeff_basis_sub {a b : Fin 4} (hab : a ≠ b) :
    ∃ ℓ : Fin 6 ⊕ Fin 6, fullCoeff example5C ℓ = Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) := by
  let idx : Matrix (Fin 4) (Fin 4) (Fin 6 ⊕ Fin 6) :=
    !![Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inl 2;
       Sum.inr 0, Sum.inl 0, Sum.inl 3, Sum.inl 4;
       Sum.inr 1, Sum.inr 3, Sum.inl 0, Sum.inl 5;
       Sum.inr 2, Sum.inr 4, Sum.inr 5, Sum.inl 0]
  refine ⟨idx a b, by
    ext j
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (fin_cases j <;> simp [idx, example5C])⟩

private lemma example5CRN_stoich_row_eq_basis_sub (i : Fin 5) :
    ∃ a b : Fin 4, a ≠ b ∧ (∀ j : Fin 4, 0 < example5CRN.alpha i j ↔ j = a) ∧
      example5CRN.stoichMatrix i = Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ) :=
  ⟨![0, 1, 2, 1, 3] i, ![2, 0, 1, 3, 2] i, by fin_cases i <;> decide,
    fun j ↦ by fin_cases i <;> fin_cases j <;> simp [example5CRN],
    by ext j; rw [example5CRN_stoichMatrix]; fin_cases i <;> fin_cases j <;> simp⟩

/-- The max-min pairwise-difference matrix `example5C` is a valid convex PWLR Lyapunov function
for Example 5 via Theorem 5. -/
theorem example5CRN_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily example5CRN example5C := by
  refine theorem5_cvx_sufficiency
    (example5CRN.isWellPosedNetwork_def.mp example5CRN_isWellPosed).2 ?_ ?_
  · rw [satisfiesC2_def]; intro r; rw [example5CRN_mulVec_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by
      ext k; fin_cases k <;>
        simp [example5C, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith⟩
    have h2 := congrFun h 2; have h4 := congrFun h 4; have h5 := congrFun h 5
    simp [example5C, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2 h4 h5
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [satisfiesC4Prime_def]
    have hcons : ∀ k, HasConsistentReactantSigns example5CRN (example5C k) :=
      fun k ↦ hasConsistentReactantSigns_of_unique_output example5CRN_unique_output _
    refine ⟨hcons, fun k i hi ↦ ?_⟩
    obtain ⟨p, q, hpq, hck⟩ := example5C_row_eq_basis_sub k
    obtain ⟨a, b, _, halpha, hrow⟩ := example5CRN_stoich_row_eq_basis_sub i
    obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := mem_activeReactantSpecies_iff.mp hi
    have hja : j₀ = a := (halpha j₀).mp hj₀_pos
    subst j₀
    have ha_pq : a = p ∨ a = q := by
      by_contra hno; push Not at hno; exact hj₀_ne (by rw [hck]; simp [hno.1, hno.2])
    rcases ha_pq with rfl | rfl
    · have hval : 0 < example5C k a := by rw [hck]; simp [hpq.symm]
      by_cases hbq : b = q
      · subst hbq
        exact c4_pos (hcons k) a hval hj₀_pos (Sum.inr k) (1 / 2) (by norm_num)
          (by ext j; simp only [fullCoeff_inr]; rw [hrow, hck]
              simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
      · obtain ⟨ℓ, hℓ⟩ := example5C_exists_fullCoeff_basis_sub hbq
        exact c4_pos (hcons k) a hval hj₀_pos ℓ 1 (by norm_num)
          (by ext j; rw [hrow, hck, hℓ]
              simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    · have hval : example5C k a < 0 := by rw [hck]; simp [hpq]
      by_cases hbp : b = p
      · subst hbp
        exact c4_neg (hcons k) a hval hj₀_pos (Sum.inr k) (1 / 2) (by norm_num)
          (by ext j; simp only [fullCoeff_inr]; rw [hrow, hck]
              simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
      · obtain ⟨ℓ, hℓ⟩ := example5C_exists_fullCoeff_basis_sub (Ne.symm hbp)
        exact c4_neg (hcons k) a hval hj₀_pos ℓ 1 (by norm_num)
          (by ext j; rw [hrow, hck, hℓ]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-! ## 7. Section VI.B Example 6 (Non-Unique Output Reaction Network) -/

/-- Section VI.B Example 6:
$2 X_1 + 3 X_3 \xrightarrow{k_1} 0 \xrightarrow{k_3} 3 X_1 + X_2 + 2 X_3$,
$X_1 + X_2 \xrightarrow{k_2} X_3$. -/
def example6CRN : ReactionNetwork (Fin 3) (Fin 3) where
  alpha := !![2, 1, 0; 0, 1, 0; 3, 0, 0]
  beta := !![0, 0, 3; 0, 0, 1; 0, 1, 2]

lemma example6CRN_stoichMatrix :
    example6CRN.stoichMatrix = !![-2, -1, 3; 0, -1, 1; -3, 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example6CRN]

lemma example6CRN_isWellPosed : example6CRN.IsWellPosedNetwork := by
  rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
    ReactionNetwork.hasPositiveFluxInKer_def]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    ![1, 1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  ext i; rw [example6CRN_stoichMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Example 6 does not have a unique output reaction per species ($X_1$ participates as a
reactant in both $R_1$ and $R_2$), so the max-min construction does not apply. -/
lemma example6CRN_not_unique_output : ¬ ∀ i : Fin 3, ∃! j : Fin 3, 0 < example6CRN.alpha i j := by
  intro h; obtain ⟨j₀, -, huniq⟩ := h 0
  exact absurd ((huniq 0 (by decide)).trans (huniq 1 (by decide)).symm) (by decide)

/-- Fixed-partition LP convex PWLR matrix for Example 6 (Section VI.B, Item 6):
$\tilde{V}(r) = \max\{|6 r_1 + r_2 - 7 r_3|, |3 r_2 - 3 r_3|, |6 r_1 - 6 r_3|\}$. -/
def example6C : Matrix (Fin 3) (Fin 3) ℝ :=
  !![6, 1, -7; 0, 3, -3; 6, 0, -6]

/-- Convex PWLR Lyapunov verification of `example6C` for Example 6 via Theorem 5. -/
theorem example6CRN_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily example6CRN example6C := by
  have hcons : ∀ k : Fin 3, HasConsistentReactantSigns example6CRN (example6C k) := by
    intro k; rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
    obtain ⟨hj1_ne, hj1_pos⟩ := mem_activeReactantReactions_iff.mp hj₁
    obtain ⟨hj2_ne, hj2_pos⟩ := mem_activeReactantReactions_iff.mp hj₂
    fin_cases k <;> fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [example6C, example6CRN, realSign_def] at hj1_ne hj1_pos hj2_ne hj2_pos ⊢
  refine theorem5_cvx_sufficiency
    (example6CRN.isWellPosedNetwork_def.mp example6CRN_isWellPosed).2 ?_ ?_
  · rw [satisfiesC2_def]; intro r
    constructor
    · intro h; have h1 := congrFun h 1; have h2 := congrFun h 2
      simp [example6C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
      ext i; rw [example6CRN_stoichMatrix]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
    · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
      rw [example6CRN_stoichMatrix] at h0 h1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      ext k; fin_cases k <;>
        simp [example6C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  · rw [satisfiesC4Prime_def]; refine ⟨hcons, fun k i hi ↦ ?_⟩
    fin_cases k <;> fin_cases i <;> dsimp only
    · exact c4_pair_pos (hcons 0) 0 (by simp [example6C]) (by decide) (Sum.inr 0) (Sum.inl 2)
        (by decide) (1 / 6) (2 / 3) (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C] <;> norm_num)
    · exact c4_pos (hcons 0) 1 (by simp [example6C]) (by decide) (Sum.inl 2) 1 (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C]; norm_num)
    · exact c4_pos (hcons 0) 0 (by simp [example6C]) (by decide) (Sum.inl 1) (1 / 2) (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C] <;> norm_num)
    · exact c4_pos (hcons 1) 1 (by simp [example6C]) (by decide) (Sum.inr 2) (1 / 3) (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C] <;> norm_num)
    · exact c4_pos (hcons 1) 1 (by simp [example6C]) (by decide) (Sum.inr 1) (1 / 6) (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C] <;> norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example6C, example6CRN] at hj ⊢
    · exact c4_pos (hcons 2) 0 (by simp [example6C]) (by decide) (Sum.inr 1) (1 / 3) (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C] <;> norm_num)
    · exact c4_inact hi fun j hj ↦ by fin_cases j <;> simp [example6C, example6CRN] at hj ⊢
    · exact c4_pair_pos (hcons 2) 0 (by simp [example6C]) (by decide) (Sum.inr 2) (Sum.inl 0)
        (by decide) (1 / 4) 1 (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp [example6CRN, example6C] <;> norm_num)

/-! ## 8. Section VI.C: Biochemical Example — Double Futile Cycle -/

/-- Section VI.C Biochemical Example: Double Futile Cycle with distinct enzymes (11 species
$X_0, X_1, X_2, E_0, E_1, F_0, F_1, E_0 X_0, E_1 X_1, F_0 X_1, F_1 X_2$ and 12 reactions). -/
def doubleFutileCycleCRN : ReactionNetwork (Fin 11) (Fin 12) where
  alpha i j :=
    match j.val with
    | 0 => if i = 0 ∨ i = 3 then 1 else 0
    | 1 | 2 => if i = 7 then 1 else 0
    | 3 => if i = 1 ∨ i = 4 then 1 else 0
    | 4 | 5 => if i = 8 then 1 else 0
    | 6 => if i = 1 ∨ i = 5 then 1 else 0
    | 7 | 8 => if i = 9 then 1 else 0
    | 9 => if i = 2 ∨ i = 6 then 1 else 0
    | _ => if i = 10 then 1 else 0
  beta i j :=
    match j.val with
    | 0 => if i = 7 then 1 else 0
    | 1 => if i = 0 ∨ i = 3 then 1 else 0
    | 2 => if i = 1 ∨ i = 3 then 1 else 0
    | 3 => if i = 8 then 1 else 0
    | 4 => if i = 1 ∨ i = 4 then 1 else 0
    | 5 => if i = 0 ∨ i = 4 then 1 else 0
    | 6 => if i = 9 then 1 else 0
    | 7 => if i = 1 ∨ i = 5 then 1 else 0
    | 8 => if i = 2 ∨ i = 5 then 1 else 0
    | 9 => if i = 10 then 1 else 0
    | 10 => if i = 2 ∨ i = 6 then 1 else 0
    | _ => if i = 1 ∨ i = 6 then 1 else 0

private lemma fin11_sum (f : Fin 11 → ℝ) :
    ∑ i : Fin 11, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ]; ring

private lemma fin12_sum (f : Fin 12 → ℝ) :
    ∑ j : Fin 12, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ]; ring

lemma doubleFutileCycleCRN_isWellPosed : doubleFutileCycleCRN.IsWellPosedNetwork := by
  rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
    ReactionNetwork.hasPositiveFluxInKer_def]
  let v : Fin 12 → ℝ := fun j ↦ if j.val % 3 = 0 then 2 else 1
  refine ⟨fun i j ↦ by fin_cases j <;> (revert i; decide),
    v, fun j ↦ by dsimp only [v]; split_ifs <;> norm_num, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, fin12_sum, ReactionNetwork.stoichMatrix_apply,
    Pi.zero_apply, v]
  fin_cases i <;> simp [doubleFutileCycleCRN] <;> norm_num

/-- Five linearly independent conservation laws of the Double Futile Cycle: total substrate and
each of the four enzyme totals ($E_0, E_1, F_0, F_1$). -/
def doubleFutileCycleConservationLaws : Fin 5 → Fin 11 → ℝ
  | 0, i => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 then 1 else 0
  | 1, i => if i = 3 ∨ i = 7 then 1 else 0
  | 2, i => if i = 4 ∨ i = 8 then 1 else 0
  | 3, i => if i = 5 ∨ i = 9 then 1 else 0
  | 4, i => if i = 6 ∨ i = 10 then 1 else 0

lemma doubleFutileCycleCRN_conservationLaws (m : Fin 5) :
    doubleFutileCycleCRN.IsConservationLaw (doubleFutileCycleConservationLaws m) := by
  rw [ReactionNetwork.isConservationLaw_def, isSemipositive_def]
  have hnn : ∀ i, 0 ≤ doubleFutileCycleConservationLaws m i := fun i ↦ by
    fin_cases m <;> (simp only [doubleFutileCycleConservationLaws]; split_ifs <;> norm_num)
  refine ⟨⟨hnn, ⟨![0, 3, 4, 5, 6] m, by fin_cases m <;> simp [doubleFutileCycleConservationLaws]⟩⟩,
    ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, fin11_sum, ReactionNetwork.stoichMatrix_apply,
    Pi.zero_apply]
  fin_cases m <;>
    (simp only [doubleFutileCycleConservationLaws]; norm_num;
     fin_cases j <;> simp [doubleFutileCycleCRN])

lemma doubleFutileCycleCRN_conservationLaws_linearIndependent :
    LinearIndependent ℝ doubleFutileCycleConservationLaws := by
  rw [Fintype.linearIndependent_iff]; intro g hg m
  have h0 := congrFun hg 0; have h3 := congrFun hg 3; have h4 := congrFun hg 4
  have h5 := congrFun hg 5; have h6 := congrFun hg 6
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Fin.sum_univ_five, doubleFutileCycleConservationLaws] at h0 h3 h4 h5 h6
  norm_num at h0 h3 h4 h5 h6
  fin_cases m <;> simp_all

lemma doubleFutileCycleCRN_isConservative : doubleFutileCycleCRN.IsConservative := by
  rw [ReactionNetwork.isConservative_def]
  let d : Fin 11 → ℝ := fun i ↦ if i.val < 7 then 1 else 2
  refine ⟨d, fun i ↦ by dsimp only [d]; split_ifs <;> norm_num, ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, fin11_sum, ReactionNetwork.stoichMatrix_apply,
    Pi.zero_apply, d]
  fin_cases j <;> simp [doubleFutileCycleCRN] <;> norm_num

/-- Weight vector $\xi = [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]$ for the Double Futile Cycle Lyapunov
function $V(x) = \|\mathrm{diag}(\xi) \dot{x}\|_1$ (Section VI.C). -/
def doubleFutileCycleWeights : Fin 11 → ℝ :=
  ![2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Convex PWLR matrix for the Double Futile Cycle representing
$V(x) = \|\mathrm{diag}(\xi) \Gamma R(x)\|_1$. -/
def doubleFutileCycleC : Matrix (Fin 11 → Bool) (Fin 12) ℝ :=
  weightedL1Matrix doubleFutileCycleCRN doubleFutileCycleWeights

lemma doubleFutileCycleC_cvxPWL_eq (r : Fin 12 → ℝ) :
    cvxPWL doubleFutileCycleC r =
      ∑ i : Fin 11, doubleFutileCycleWeights i * |(doubleFutileCycleCRN.stoichMatrix *ᵥ r) i| :=
  cvxPWL_weightedL1Matrix doubleFutileCycleCRN
    (fun i ↦ by fin_cases i <;> norm_num [doubleFutileCycleWeights]) r

private lemma doubleFutileCycle_colSum (σ : Fin 11 → ℝ) (j : Fin 12) :
    ∑ i : Fin 11, σ i * doubleFutileCycleWeights i * doubleFutileCycleCRN.stoichMatrix i j =
      ![-2 * σ 0 - σ 3 + σ 7, 2 * σ 0 + σ 3 - σ 7, 2 * σ 1 + σ 3 - σ 7,
        -2 * σ 1 - σ 4 + σ 8, 2 * σ 1 + σ 4 - σ 8, 2 * σ 0 + σ 4 - σ 8,
        -2 * σ 1 - σ 5 + σ 9, 2 * σ 1 + σ 5 - σ 9, 2 * σ 2 + σ 5 - σ 9,
        -2 * σ 2 - σ 6 + σ 10, 2 * σ 2 + σ 6 - σ 10, 2 * σ 1 + σ 6 - σ 10] j := by
  have hws : ∀ i : Fin 11, doubleFutileCycleWeights i = if i.val < 3 then 2 else 1 := fun i ↦ by
    fin_cases i <;> norm_num [doubleFutileCycleWeights]
  rw [fin11_sum]
  simp only [hws, ReactionNetwork.stoichMatrix_apply]
  fin_cases j <;> (simp [doubleFutileCycleCRN]; ring)

/-- Section VI.C: $V(x) = \|\mathrm{diag}(\xi) \Gamma R(x)\|_1$ with
$\xi = [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]$ is a valid convex PWLR Lyapunov function for the
Double Futile Cycle across all admissible monotone kinetics $\mathscr{K}_\Gamma$. -/
theorem doubleFutileCycleCRN_isCvxPWLRLyapunov :
    IsCvxPWLRLyapunovForFamily doubleFutileCycleCRN doubleFutileCycleC := by
  have hw_pos : ∀ i : Fin 11, 0 < doubleFutileCycleWeights i := fun i ↦ by
    fin_cases i <;> norm_num [doubleFutileCycleWeights]
  have hrow : ∀ (r : Fin 12 → ℝ) (a b : Fin 11),
      (∀ j : Fin 12,
        doubleFutileCycleCRN.stoichMatrix a j = -doubleFutileCycleCRN.stoichMatrix b j) →
      (doubleFutileCycleCRN.stoichMatrix *ᵥ r) a =
        -(doubleFutileCycleCRN.stoichMatrix *ᵥ r) b := fun r a b hab ↦ by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hab j]; ring
  refine l1_weighted_stoich_isCvxPWLRLyapunov doubleFutileCycleCRN
    (doubleFutileCycleCRN.isWellPosedNetwork_def.mp doubleFutileCycleCRN_isWellPosed).2
    (fun i ↦ (hw_pos i).le) (fun r hr ↦ by ext i; exact hr i (hw_pos i)) ?_
  intro r σ hσ hact k j hal
  have hact' : ∀ i : Fin 11, σ i * (doubleFutileCycleCRN.stoichMatrix *ᵥ r) i =
      |(doubleFutileCycleCRN.stoichMatrix *ᵥ r) i| := fun i ↦ hact i (hw_pos i)
  have hneg_σ : ∀ i : Fin 11, -σ i = 1 ∨ -σ i = -1 := fun i ↦ by
    rcases hσ i with h | h <;> simp [h]
  have flip : ∀ {a b : ℝ}, a = -b → b = -a := fun h ↦ by linarith
  have h73 := hrow r 7 3 fun j ↦ by fin_cases j <;> simp [doubleFutileCycleCRN]
  have h84 := hrow r 8 4 fun j ↦ by fin_cases j <;> simp [doubleFutileCycleCRN]
  have h95 := hrow r 9 5 fun j ↦ by fin_cases j <;> simp [doubleFutileCycleCRN]
  have h106 := hrow r 10 6 fun j ↦ by fin_cases j <;> simp [doubleFutileCycleCRN]
  have h37 := flip h73; have h48 := flip h84; have h59 := flip h95; have h610 := flip h106
  have hite : ∀ {P : Prop} [Decidable P], 0 < (if P then (1 : ℕ) else 0) → P :=
    fun h ↦ by by_contra hP; simp [hP] at h
  rw [doubleFutileCycle_colSum]
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
     simp only [doubleFutileCycleCRN] at hal)
  · rcases hite hal with rfl | rfl
    · exact sign_two_le_zero (hσ 3) (hσ 7) (hact' 0)
    · convert sign_pair_le_zero (hneg_σ 0) h73 (hact' 3) (hact' 7) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 0) h37 (hact' 7) (hact' 3) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 1) h37 (hact' 7) (hact' 3) using 2; ring
  · rcases hite hal with rfl | rfl
    · exact sign_two_le_zero (hσ 4) (hσ 8) (hact' 1)
    · convert sign_pair_le_zero (hneg_σ 1) h84 (hact' 4) (hact' 8) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 1) h48 (hact' 8) (hact' 4) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 0) h48 (hact' 8) (hact' 4) using 2; ring
  · rcases hite hal with rfl | rfl
    · exact sign_two_le_zero (hσ 5) (hσ 9) (hact' 1)
    · convert sign_pair_le_zero (hneg_σ 1) h95 (hact' 5) (hact' 9) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 1) h59 (hact' 9) (hact' 5) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 2) h59 (hact' 9) (hact' 5) using 2; ring
  · rcases hite hal with rfl | rfl
    · exact sign_two_le_zero (hσ 6) (hσ 10) (hact' 2)
    · convert sign_pair_le_zero (hneg_σ 2) h106 (hact' 6) (hact' 10) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 2) h610 (hact' 10) (hact' 6) using 2; ring
  · obtain rfl := hite hal
    convert sign_pair_le_zero (hσ 1) h610 (hact' 10) (hact' 6) using 2; ring

end Papers.arxiv_1407_0662
