module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_1402_0946.Defs
public import Papers.arxiv_1402_0946.IdempotentCollineation

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Papers.arxiv_1402_0946.IdempotentOrthogonality

/-!
# Infinite-Dimensional Automatic Continuity for Rank-One Idempotent Bijections

This module establishes the concluding infinite-dimensional automatic-continuity assertion of
Lemma 3.6 in `arXiv:1402.0946v1`, proved under standard Lean axioms. For any bi-orthogonality-
preserving bijection `Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂` between rank-one
idempotents on complex Banach spaces with `X₁` infinite-dimensional, the field automorphism `τ`
arising from the Fundamental Theorem of Projective Geometry is automatically continuous (hence the
identity or complex conjugation), and the implementing semilinear equivalence `T` is automatically a
bounded linear or conjugate-linear isomorphism.

## Main declarations

* `continuous_of_infiniteDimensional_semilinearEquiv_rankOneIdempotents`,
  `continuous_of_infiniteDimensional_dual_semilinearEquiv_rankOneIdempotents`:
  automatic continuity of `τ`, `T`, and `T.symm` (with `τ` equal to the identity or complex
  conjugation) whenever `X₁` is infinite-dimensional.
* `exists_continuous_linear_or_conjLinear_of_rankOneIdempotent_ortho_bijection`:
  complete infinite-dimensional Lemma 3.6 returning a bundled bounded linear or conjugate-linear
  isomorphism `X₁ ≃L[ℂ] X₂`, `X₁ ≃SL[starRingEnd ℂ] X₂`, `StrongDual ℂ X₁ ≃L[ℂ] X₂`, or
  `StrongDual ℂ X₁ ≃SL[starRingEnd ℂ] X₂` conjugating `Φ`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 3, Lemma 3.6
  (lines 806–823): `exists_continuous_linear_or_conjLinear_of_rankOneIdempotent_ortho_bijection`,
  `continuous_of_infiniteDimensional_semilinearEquiv_rankOneIdempotents`,
  `continuous_of_infiniteDimensional_dual_semilinearEquiv_rankOneIdempotents`.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization Projectivization

namespace Papers.arxiv_1402_0946

/-! ### 1. Biorthogonal Sequences in Infinite-Dimensional Normed Spaces -/

private structure BiorthTuple (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (n : ℕ) where
  vec : Fin n → X
  dual : Fin n → StrongDual ℂ X
  biorth : ∀ i j : Fin n, dual i (vec j) = if i = j then 1 else 0

private lemma exists_biorthTuple_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hinf : ¬ FiniteDimensional ℂ X) {n : ℕ} (t : BiorthTuple X n) :
    ∃ t' : BiorthTuple X (n + 1),
      ∀ i : Fin n, t'.vec i.castSucc = t.vec i ∧ t'.dual i.castSucc = t.dual i := by
  let L : X →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun z i ↦ t.dual i z
      map_add' := fun z₁ z₂ ↦ by ext i; exact map_add (t.dual i) z₁ z₂
      map_smul' := fun c z ↦ by ext i; exact map_smul (t.dual i) c z }
  have hnotinj : ¬ Function.Injective L := fun hinj ↦
    hinf (FiniteDimensional.of_injective L hinj)
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦
    hnotinj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hfz : ∀ i : Fin n, t.dual i z = 0 := fun i ↦
    congrFun (LinearMap.mem_ker.mp hz_mem) i
  let v' : Fin (n + 1) → X := Fin.snoc t.vec z
  have hv'_li : LinearIndependent ℂ v' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_cast : ∀ i : Fin n, c i.castSucc = 0 := by
      intro i
      have hval := congrArg (t.dual i) hc
      rw [map_sum, map_zero, Fin.sum_univ_castSucc] at hval
      simp only [map_smul, smul_eq_mul, v', Fin.snoc_castSucc, Fin.snoc_last, hfz i, mul_zero,
        add_zero, t.biorth, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hval
      exact hval
    have hc_last : c (Fin.last n) = 0 := by
      rw [Fin.sum_univ_castSucc] at hc
      simp only [hc_cast, zero_smul, Finset.sum_const_zero, zero_add, v', Fin.snoc_last] at hc
      exact (smul_eq_zero.mp hc).resolve_right hz_ne
    intro j
    refine Fin.lastCases hc_last hc_cast j
  obtain ⟨f_new, hf_new⟩ := exists_strongDual_apply_eq_of_linearIndependent hv'_li
    (Fin.snoc (fun _ : Fin n ↦ (0 : ℂ)) 1)
  let f' : Fin (n + 1) → StrongDual ℂ X := Fin.snoc t.dual f_new
  refine ⟨⟨v', f', fun i j ↦ ?_⟩, fun i ↦ ⟨by simp [v'], by simp [f']⟩⟩
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa [f', v'] using hf_new (Fin.last n)
    · have hne : Fin.last n ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simpa [f', v', hne] using hf_new j'.castSucc
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hne : i'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i').ne
      simp [f', v', hfz i', hne]
    · simp [f', v', t.biorth i' j']

private lemma exists_biorthogonal_seq_of_not_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (hinf : ¬ FiniteDimensional ℂ X) :
    ∃ (x : ℕ → X) (f : ℕ → StrongDual ℂ X),
      ∀ m n : ℕ, f m (x n) = if m = n then 1 else 0 := by
  classical
  let step : ∀ n : ℕ, BiorthTuple X n → BiorthTuple X (n + 1) :=
    fun _ t ↦ (exists_biorthTuple_succ hinf t).choose
  have hstep : ∀ (n : ℕ) (t : BiorthTuple X n) (i : Fin n),
      (step n t).vec i.castSucc = t.vec i ∧ (step n t).dual i.castSucc = t.dual i :=
    fun n t ↦ (exists_biorthTuple_succ hinf t).choose_spec
  let tower : ∀ n : ℕ, BiorthTuple X n :=
    Nat.rec ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i⟩ step
  have htower_ext : ∀ (n d : ℕ) (i : Fin n),
      (tower (n + d)).vec (Fin.castLE (Nat.le_add_right n d) i) = (tower n).vec i ∧
      (tower (n + d)).dual (Fin.castLE (Nat.le_add_right n d) i) = (tower n).dual i := by
    intro n d
    induction d with
    | zero => intro i; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro i
      have h1 := hstep (n + d) (tower (n + d)) (Fin.castLE (Nat.le_add_right n d) i)
      exact ⟨h1.1.trans (ih i).1, h1.2.trans (ih i).2⟩
  have htower_le : ∀ {a b : ℕ} (hab : a ≤ b) (i : Fin a),
      (tower b).vec (Fin.castLE hab i) = (tower a).vec i ∧
      (tower b).dual (Fin.castLE hab i) = (tower a).dual i := by
    intro a b hab i
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact htower_ext a d i
  let x : ℕ → X := fun n ↦ (tower (n + 1)).vec (Fin.last n)
  let f : ℕ → StrongDual ℂ X := fun n ↦ (tower (n + 1)).dual (Fin.last n)
  refine ⟨x, f, fun m n ↦ ?_⟩
  let N : ℕ := max m n + 1
  have hm_le : m + 1 ≤ N := Nat.add_le_add_right (le_max_left m n) 1
  have hn_le : n + 1 ≤ N := Nat.add_le_add_right (le_max_right m n) 1
  have hf_eq : f m = (tower N).dual (Fin.castLE hm_le (Fin.last m)) :=
    (htower_le hm_le (Fin.last m)).2.symm
  have hx_eq : x n = (tower N).vec (Fin.castLE hn_le (Fin.last n)) :=
    (htower_le hn_le (Fin.last n)).1.symm
  rw [hf_eq, hx_eq, (tower N).biorth]
  simp [Fin.ext_iff]

/-! ### 2. Continuity and Classification of Bounded-on-a-Ball Automorphisms of `ℂ` -/

private lemma continuous_ringEquiv_complex_of_bounded_ball {τ : ℂ ≃+* ℂ}
    {ε M : ℝ} (hε : 0 < ε) (hbound : ∀ z : ℂ, ‖z‖ < ε → ‖τ z‖ ≤ M) :
    Continuous τ := by
  have hM : 0 ≤ M := by
    have h0 := hbound 0 (by simpa using hε)
    simpa using h0
  have hcont0 : ContinuousAt τ 0 := by
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (M / η)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (div_nonneg hM hη.le) hN
    refine ⟨ε / (N : ℝ), div_pos hε hN_pos, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz
    rw [map_zero, dist_zero_right]
    have hNz : ‖((N : ℕ) : ℂ) * z‖ < ε := by
      rw [norm_mul, Complex.norm_natCast]
      exact (lt_div_iff₀' hN_pos).mp hz
    have hτN : ‖τ (((N : ℕ) : ℂ) * z)‖ ≤ M := hbound _ hNz
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hτN
    have hle : ‖τ z‖ ≤ M / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hτN
    have hlt : M / (N : ℝ) < η := (div_lt_iff₀ hN_pos).mpr (by
      have hMlt : M < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
      linarith)
    exact lt_of_le_of_lt hle hlt
  exact continuous_of_continuousAt_zero τ.toAddMonoidHom hcont0

private lemma ringEquiv_complex_eq_refl_or_conj {τ : ℂ ≃+* ℂ} (hτ : Continuous τ) :
    τ.toRingHom = RingHom.id ℂ ∨ τ.toRingHom = starRingEnd ℂ := by
  have hreal : ∀ r : ℝ, τ (r : ℂ) = (r : ℂ) := by
    have hfun : (fun t : ℝ ↦ τ (t : ℂ)) = (fun t : ℝ ↦ (t : ℂ)) := by
      refine Rat.denseRange_cast.equalizer (hτ.comp Complex.continuous_ofReal)
        Complex.continuous_ofReal (funext fun q ↦ ?_)
      simp [map_ratCast]
    exact fun r ↦ congrFun hfun r
  have hI_sq : τ Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hI_cases : τ Complex.I = Complex.I ∨ τ Complex.I = -Complex.I := by
    have hfac : (τ Complex.I - Complex.I) * (τ Complex.I + Complex.I) = 0 := by
      linear_combination hI_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hI_cases with hI | hI
  · left
    ext z
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    change τ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z
    rw [map_add, map_mul, hreal, hreal, hI, ← hz]
  · right
    ext z
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    change τ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = starRingEnd ℂ z
    rw [map_add, map_mul, hreal, hreal, hI]
    apply Complex.ext <;> simp

private lemma exists_strongDual_apply_eq_one_ic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {x : X} (hx : x ≠ 0) :
    ∃ f : StrongDual ℂ X, f x = 1 := by
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ x) := linearIndependent_unique_iff.mpr hx
  obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1]
  exact ⟨f, hf 0⟩

private lemma exists_vec_apply_eq_one_ic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f : StrongDual ℂ X} (hf : f ≠ 0) :
    ∃ x : X, f x = 1 := by
  have hne : ∃ z : X, f z ≠ 0 := by
    by_contra! hall
    exact hf (ContinuousLinearMap.ext hall)
  obtain ⟨z, hz⟩ := hne
  exact ⟨(f z)⁻¹ • z, by simp [hz]⟩

/-! ### 3. Automatic Continuity of `τ` and `T` in Infinite Dimensions -/

private lemma continuous_ringEquiv_of_infiniteDimensional_semilinearEquiv {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hinf : ¬ FiniteDimensional ℂ X₁)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    {τ : ℂ ≃+* ℂ} (T : X₁ ≃ₛₗ[τ.toRingHom] X₂)
    (hconj : ∀ (P : rankOneIdempotents X₁) (z : X₂),
      (Φ P : X₂ →L[ℂ] X₂) z = T ((P : X₁ →L[ℂ] X₁) (T.symm z))) :
    Continuous τ := by
  by_contra hnotcont
  have hunb : ∀ (ε : ℝ), 0 < ε → ∀ (M : ℝ), ∃ c : ℂ, ‖c‖ < ε ∧ M < ‖τ c‖ := by
    intro ε hε M
    by_contra! hle
    exact hnotcont (continuous_ringEquiv_complex_of_bounded_ball hε hle)
  obtain ⟨x, f, hbf⟩ := exists_biorthogonal_seq_of_not_finiteDimensional hinf
  have hx_ne : ∀ k : ℕ, x k ≠ 0 := fun k hk ↦ by
    have h1 := hbf k k
    simp [hk] at h1
  have hTx_pos : ∀ k : ℕ, 0 < ‖T (x k)‖ := fun k ↦
    norm_pos_iff.mpr fun h0 ↦ hx_ne k (T.injective (h0.trans (map_zero T).symm))
  have hc_ex : ∀ k : ℕ, ∃ c : ℂ,
      ‖c‖ < 1 / ((2 : ℝ) ^ k * (‖f k‖ + 1)) ∧ (k : ℝ) * ‖T (x k)‖ < ‖τ c‖ := fun k ↦
    hunb _ (by positivity) ((k : ℝ) * ‖T (x k)‖)
  choose c hc_small hc_large using hc_ex
  have hnorm_le : ∀ k : ℕ, ‖c k • f k‖ ≤ ((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [norm_smul]
    have h1 : ‖c k‖ * ‖f k‖ ≤ (1 / ((2 : ℝ) ^ k * (‖f k‖ + 1))) * ‖f k‖ :=
      mul_le_mul_of_nonneg_right (hc_small k).le (norm_nonneg _)
    have h2 : (1 / ((2 : ℝ) ^ k * (‖f k‖ + 1))) * ‖f k‖ ≤ (1 / 2 : ℝ) ^ k := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (‖f k‖ + 1) := by positivity
      rw [one_div_pow, one_div, inv_mul_eq_div, div_le_iff₀ hpos]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hrhs : (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (‖f k‖ + 1)) = ‖f k‖ + 1 := by
        field_simp
      linarith
    exact h1.trans h2
  have hs : Summable (fun k : ℕ ↦ c k • f k) :=
    Summable.of_norm_bounded (summable_geometric_two) hnorm_le
  let F : StrongDual ℂ X₁ := ∑' k : ℕ, c k • f k
  have hF_eval : ∀ n : ℕ, F (x n) = c n := by
    intro n
    have hmap := ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℂ ℂ (x n)) hs
    change F (x n) = c n
    calc
      F (x n) = ∑' k : ℕ, (c k • f k) (x n) := hmap
      _ = ∑' k : ℕ, (if k = n then c k else 0) := by
        congr 1; ext k
        by_cases hkn : k = n
        · subst hkn; simp [hbf k k]
        · simp [hbf k n, hkn]
      _ = c n := tsum_ite_eq n c
  have hg_ex : ∃ g : StrongDual ℂ X₂, ∀ z : X₂, g z = τ (F (T.symm z)) := by
    by_cases hF0 : F = 0
    · exact ⟨0, fun z ↦ by simp [hF0]⟩
    · obtain ⟨x₀, hx₀⟩ := exists_vec_apply_eq_one_ic hF0
      let P : rankOneIdempotents X₁ :=
        ⟨rankOneOp x₀ F, rankOneOp_mem_rankOneIdempotents_iff.mpr hx₀⟩
      have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
      have hTx₀_ne : T x₀ ≠ 0 := fun h0 ↦ hx₀_ne (T.injective (h0.trans (map_zero T).symm))
      obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_one_ic hTx₀_ne
      refine ⟨h.comp (Φ P : X₂ →L[ℂ] X₂), fun z ↦ ?_⟩
      simp only [ContinuousLinearMap.comp_apply, hconj P z, P, rankOneOp_apply, map_smulₛₗ T,
        map_smul, smul_eq_mul, hh, mul_one]
      rfl
  obtain ⟨g, hg⟩ := hg_ex
  obtain ⟨K, hK⟩ := exists_nat_gt ‖g‖
  have hboundK : ‖τ (c K)‖ ≤ ‖g‖ * ‖T (x K)‖ := by
    have heq : g (T (x K)) = τ (c K) := by
      rw [hg (T (x K)), T.symm_apply_apply, hF_eval K]
    rw [← heq]
    exact g.le_opNorm (T (x K))
  have hltK : (K : ℝ) * ‖T (x K)‖ < ‖g‖ * ‖T (x K)‖ := (hc_large K).trans_le hboundK
  have hK_lt : (K : ℝ) < ‖g‖ := lt_of_mul_lt_mul_right hltK (hTx_pos K).le
  linarith

private lemma continuous_ringEquiv_of_infiniteDimensional_dual_semilinearEquiv {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hinf : ¬ FiniteDimensional ℂ X₁)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    {τ : ℂ ≃+* ℂ} (T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂)
    (hconj : ∀ (P : rankOneIdempotents X₁) (z : X₂),
      (Φ P : X₂ →L[ℂ] X₂) z =
        T (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (T.symm z))) :
    Continuous τ := by
  by_contra hnotcont
  have hunb : ∀ (ε : ℝ), 0 < ε → ∀ (M : ℝ), ∃ c : ℂ, ‖c‖ < ε ∧ M < ‖τ c‖ := by
    intro ε hε M
    by_contra! hle
    exact hnotcont (continuous_ringEquiv_complex_of_bounded_ball hε hle)
  obtain ⟨x, f, hbf⟩ := exists_biorthogonal_seq_of_not_finiteDimensional hinf
  have hf_ne : ∀ k : ℕ, f k ≠ 0 := fun k hk ↦ by
    have h1 := hbf k k
    simp [hk] at h1
  have hTf_pos : ∀ k : ℕ, 0 < ‖T (f k)‖ := fun k ↦
    norm_pos_iff.mpr fun h0 ↦ hf_ne k (T.injective (h0.trans (map_zero T).symm))
  have hc_ex : ∀ k : ℕ, ∃ c : ℂ,
      ‖c‖ < 1 / ((2 : ℝ) ^ k * (‖x k‖ + 1)) ∧ (k : ℝ) * ‖T (f k)‖ < ‖τ c‖ := fun k ↦
    hunb _ (by positivity) ((k : ℝ) * ‖T (f k)‖)
  choose c hc_small hc_large using hc_ex
  have hnorm_le : ∀ k : ℕ, ‖c k • x k‖ ≤ ((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [norm_smul]
    have h1 : ‖c k‖ * ‖x k‖ ≤ (1 / ((2 : ℝ) ^ k * (‖x k‖ + 1))) * ‖x k‖ :=
      mul_le_mul_of_nonneg_right (hc_small k).le (norm_nonneg _)
    have h2 : (1 / ((2 : ℝ) ^ k * (‖x k‖ + 1))) * ‖x k‖ ≤ (1 / 2 : ℝ) ^ k := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (‖x k‖ + 1) := by positivity
      rw [one_div_pow, one_div, inv_mul_eq_div, div_le_iff₀ hpos]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hrhs : (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (‖x k‖ + 1)) = ‖x k‖ + 1 := by
        field_simp
      linarith
    exact h1.trans h2
  have hs : Summable (fun k : ℕ ↦ c k • x k) :=
    Summable.of_norm_bounded (summable_geometric_two) hnorm_le
  let u : X₁ := ∑' k : ℕ, c k • x k
  have hu_eval : ∀ n : ℕ, f n u = c n := by
    intro n
    have hmap := ContinuousLinearMap.map_tsum (f n) hs
    calc
      f n u = ∑' k : ℕ, f n (c k • x k) := hmap
      _ = ∑' k : ℕ, (if k = n then c k else 0) := by
        congr 1; ext k
        by_cases hkn : k = n
        · subst hkn; simp [hbf k k]
        · simp [hbf n k, hkn, Ne.symm hkn]
      _ = c n := tsum_ite_eq n c
  have hg_ex : ∃ g : StrongDual ℂ X₂, ∀ z : X₂, g z = τ ((T.symm z) u) := by
    by_cases hu0 : u = 0
    · exact ⟨0, fun z ↦ by simp [hu0]⟩
    · obtain ⟨f₀, hf₀⟩ := exists_strongDual_apply_eq_one_ic hu0
      let P : rankOneIdempotents X₁ :=
        ⟨rankOneOp u f₀, rankOneOp_mem_rankOneIdempotents_iff.mpr hf₀⟩
      have hf₀_ne : f₀ ≠ 0 := by rintro rfl; simp at hf₀
      have hTf₀_ne : T f₀ ≠ 0 := fun h0 ↦ hf₀_ne (T.injective (h0.trans (map_zero T).symm))
      obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_one_ic hTf₀_ne
      refine ⟨h.comp (Φ P : X₂ →L[ℂ] X₂), fun z ↦ ?_⟩
      have hpre : ContinuousLinearMap.precomp ℂ (rankOneOp u f₀) (T.symm z) =
          (T.symm z) u • f₀ := by
        ext w; simp [mul_comm]
      simp only [ContinuousLinearMap.comp_apply, hconj P z, P, hpre, map_smulₛₗ T,
        map_smul, smul_eq_mul, hh, mul_one]
      rfl
  obtain ⟨g, hg⟩ := hg_ex
  obtain ⟨K, hK⟩ := exists_nat_gt ‖g‖
  have hboundK : ‖τ (c K)‖ ≤ ‖g‖ * ‖T (f K)‖ := by
    have heq : g (T (f K)) = τ (c K) := by
      rw [hg (T (f K)), T.symm_apply_apply, hu_eval K]
    rw [← heq]
    exact g.le_opNorm (T (f K))
  have hltK : (K : ℝ) * ‖T (f K)‖ < ‖g‖ * ‖T (f K)‖ := (hc_large K).trans_le hboundK
  have hK_lt : (K : ℝ) < ‖g‖ := lt_of_mul_lt_mul_right hltK (hTf_pos K).le
  linarith

private lemma ringHomIsometric_of_eq_id_or_conj {τ : ℂ ≃+* ℂ}
    (h : τ.toRingHom = RingHom.id ℂ ∨ τ.toRingHom = starRingEnd ℂ) :
    RingHomIsometric τ.toRingHom ∧ RingHomIsometric τ.symm.toRingHom := by
  have hnorm : ∀ z : ℂ, ‖τ z‖ = ‖z‖ := fun z ↦ by
    rcases h with hid | hconj
    · have hz : τ z = z := RingHom.congr_fun hid z
      rw [hz]
    · have hz : τ z = starRingEnd ℂ z := RingHom.congr_fun hconj z
      rw [hz, RCLike.norm_conj]
  refine ⟨⟨fun {z} ↦ hnorm z⟩, ⟨fun {z} ↦ ?_⟩⟩
  have h1 := hnorm (τ.symm z)
  rw [τ.apply_symm_apply] at h1
  exact h1.symm

/-- Automatic continuity in infinite dimensions for a semilinear equivalence
`T : X₁ ≃ₛₗ[τ.toRingHom] X₂` conjugating a bijection of rank-one idempotents (Lemma 3.6):
without any prior continuity hypothesis on `τ`, `¬ FiniteDimensional ℂ X₁` implies that `τ` is
either the identity or complex conjugation and both `T` and `T.symm` are continuous. -/
theorem continuous_of_infiniteDimensional_semilinearEquiv_rankOneIdempotents {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (hinf : ¬ FiniteDimensional ℂ X₁)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    {τ : ℂ ≃+* ℂ} (T : X₁ ≃ₛₗ[τ.toRingHom] X₂)
    (hconj : ∀ (P : rankOneIdempotents X₁) (z : X₂),
      (Φ P : X₂ →L[ℂ] X₂) z = T ((P : X₁ →L[ℂ] X₁) (T.symm z))) :
    (τ.toRingHom = RingHom.id ℂ ∨ τ.toRingHom = starRingEnd ℂ) ∧
      Continuous T ∧ Continuous T.symm := by
  have hτ : Continuous τ :=
    continuous_ringEquiv_of_infiniteDimensional_semilinearEquiv hinf Φ T hconj
  have hτ_cases := ringEquiv_complex_eq_refl_or_conj hτ
  obtain ⟨hiso, hiso_symm⟩ := ringHomIsometric_of_eq_id_or_conj hτ_cases
  have := hiso
  have := hiso_symm
  exact ⟨hτ_cases, continuous_of_semilinearEquiv_rankOneIdempotents hX₁ hX₂ Φ hτ T hconj⟩

/-- Dual-space counterpart of
`continuous_of_infiniteDimensional_semilinearEquiv_rankOneIdempotents` for a semilinear
equivalence `T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂` conjugating a bijection of rank-one
idempotents on infinite-dimensional complex Banach spaces. -/
theorem continuous_of_infiniteDimensional_dual_semilinearEquiv_rankOneIdempotents {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (hinf : ¬ FiniteDimensional ℂ X₁)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    {τ : ℂ ≃+* ℂ} (T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂)
    (hconj : ∀ (P : rankOneIdempotents X₁) (z : X₂),
      (Φ P : X₂ →L[ℂ] X₂) z =
        T (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (T.symm z))) :
    (τ.toRingHom = RingHom.id ℂ ∨ τ.toRingHom = starRingEnd ℂ) ∧
      Continuous T ∧ Continuous T.symm := by
  have hτ : Continuous τ :=
    continuous_ringEquiv_of_infiniteDimensional_dual_semilinearEquiv hinf Φ T hconj
  have hτ_cases := ringEquiv_complex_eq_refl_or_conj hτ
  obtain ⟨hiso, hiso_symm⟩ := ringHomIsometric_of_eq_id_or_conj hτ_cases
  have := hiso
  have := hiso_symm
  exact ⟨hτ_cases, continuous_of_dual_semilinearEquiv_rankOneIdempotents hX₁ hX₂ Φ hτ T hconj⟩

/-- **Lemma 3.6 (infinite-dimensional automatic-continuity refinement)**: Let `X₁` and `X₂` be
complex Banach spaces with `3 ≤ Module.rank ℂ X₁`, `3 ≤ Module.rank ℂ X₂`, and
`¬ FiniteDimensional ℂ X₁`. If `Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂` preserves
bi-orthogonality `P * Q = 0 ∧ Q * P = 0` in both directions, then `Φ` is implemented by an
invertible bounded linear or conjugate-linear isomorphism `X₁ ≃SL[...] X₂` or
`StrongDual ℂ X₁ ≃SL[...] X₂`. -/
theorem exists_continuous_linear_or_conjLinear_of_rankOneIdempotent_ortho_bijection
    {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    (hinf : ¬ FiniteDimensional ℂ X₁)
    (Φ : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂)
    (hortho : ∀ P Q : rankOneIdempotents X₁,
      ((P : X₁ →L[ℂ] X₁) * Q = 0 ∧ (Q : X₁ →L[ℂ] X₁) * P = 0) ↔
        ((Φ P : X₂ →L[ℂ] X₂) * Φ Q = 0 ∧ (Φ Q : X₂ →L[ℂ] X₂) * Φ P = 0)) :
    (∃ e : X₁ ≃L[ℂ] X₂,
      ∀ (P : rankOneIdempotents X₁) (z : X₂),
        (Φ P : X₂ →L[ℂ] X₂) z = e ((P : X₁ →L[ℂ] X₁) (e.symm z))) ∨
    (∃ e : X₁ ≃SL[starRingEnd ℂ] X₂,
      ∀ (P : rankOneIdempotents X₁) (z : X₂),
        (Φ P : X₂ →L[ℂ] X₂) z = e ((P : X₁ →L[ℂ] X₁) (e.symm z))) ∨
    (∃ e : StrongDual ℂ X₁ ≃L[ℂ] X₂,
      ∀ (P : rankOneIdempotents X₁) (z : X₂),
        (Φ P : X₂ →L[ℂ] X₂) z =
          e (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (e.symm z))) ∨
    (∃ e : StrongDual ℂ X₁ ≃SL[starRingEnd ℂ] X₂,
      ∀ (P : rankOneIdempotents X₁) (z : X₂),
        (Φ P : X₂ →L[ℂ] X₂) z =
          e (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (e.symm z))) := by
  rcases exists_semilinearEquiv_of_rankOneIdempotent_ortho_bijection hX₁ hX₂ Φ hortho with
    ⟨τ, T, hconj⟩ | ⟨τ, T, hconj⟩
  · obtain ⟨hτ_cases, hT_cont, hTsymm_cont⟩ :=
      continuous_of_infiniteDimensional_semilinearEquiv_rankOneIdempotents hX₁ hX₂ hinf Φ T hconj
    rcases hτ_cases with hid | hconj_ring
    · left
      let eLin : X₁ ≃ₗ[ℂ] X₂ :=
        { toFun := T
          invFun := T.symm
          left_inv := T.left_inv
          right_inv := T.right_inv
          map_add' := map_add T
          map_smul' := fun c x ↦ by
            have hc : τ c = c := RingHom.congr_fun hid c
            simpa [hc] using map_smulₛₗ T c x }
      exact ⟨{ eLin with
        continuous_toFun := hT_cont
        continuous_invFun := hTsymm_cont }, hconj⟩
    · right; left
      let eConj : X₁ ≃ₛₗ[starRingEnd ℂ] X₂ :=
        { toFun := T
          invFun := T.symm
          left_inv := T.left_inv
          right_inv := T.right_inv
          map_add' := map_add T
          map_smul' := fun c x ↦ by
            have hc : τ c = starRingEnd ℂ c := RingHom.congr_fun hconj_ring c
            simpa [hc] using map_smulₛₗ T c x }
      exact ⟨{ eConj with
        continuous_toFun := hT_cont
        continuous_invFun := hTsymm_cont }, hconj⟩
  · obtain ⟨hτ_cases, hT_cont, hTsymm_cont⟩ :=
      continuous_of_infiniteDimensional_dual_semilinearEquiv_rankOneIdempotents
        hX₁ hX₂ hinf Φ T hconj
    rcases hτ_cases with hid | hconj_ring
    · right; right; left
      let eLin : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂ :=
        { toFun := T
          invFun := T.symm
          left_inv := T.left_inv
          right_inv := T.right_inv
          map_add' := map_add T
          map_smul' := fun c f ↦ by
            have hc : τ c = c := RingHom.congr_fun hid c
            simpa [hc] using map_smulₛₗ T c f }
      exact ⟨{ eLin with
        continuous_toFun := hT_cont
        continuous_invFun := hTsymm_cont }, hconj⟩
    · right; right; right
      let eConj : StrongDual ℂ X₁ ≃ₛₗ[starRingEnd ℂ] X₂ :=
        { toFun := T
          invFun := T.symm
          left_inv := T.left_inv
          right_inv := T.right_inv
          map_add' := map_add T
          map_smul' := fun c f ↦ by
            have hc : τ c = starRingEnd ℂ c := RingHom.congr_fun hconj_ring c
            simpa [hc] using map_smulₛₗ T c f }
      exact ⟨{ eConj with
        continuous_toFun := hT_cont
        continuous_invFun := hTsymm_cont }, hconj⟩

end Papers.arxiv_1402_0946
