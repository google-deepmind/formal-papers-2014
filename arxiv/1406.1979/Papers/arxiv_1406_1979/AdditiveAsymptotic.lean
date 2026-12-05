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
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 4: Asymptotic Behavior of Cauchy Additive Functional Equations

Formalizes all Section 4 results of `arXiv:1406.1979v1`,
together with counterexamples and sharp repairs for the verbatim flaws in Corollary 4.2, the
asymptotic radius family `\mathfrak{S}`, and Theorem 4.5.

## Main declarations

- `addRepeat`: iterated semigroup translate `x + n • x₀` on an additive semigroup without `0`.
- `thm_5_1_additive_hyperstable`, `thm_5_1_additive_hyperstable_monoid`: Cesàro-type
  hyperstability criterion for the Cauchy additive equation on commutative semigroups and monoids.
- `cor_2r_counterexample_zero`, `cor_2r_not_hyperstable_zero`, `cor_2r_counterexample_pos`,
  `cor_2r_not_hyperstable_pos`: counterexamples refuting Corollary 4.2 for `q = 0` and all
  `0 < q ≤ 1`.
- `cor_2r_hyperstable_neg_nonzero`, `cor_2r_hyperstable_neg`: sharp repair proving hyperstability
  when both exponents satisfy `p < 0` and `q < 0`.
- `asympRho1`, `asympRho2`, `asympRho3`, `asympRadiusSetVerbatim_empty`,
  `rho1_mem_asympRadiusSet`, `rho3_mem_asympRadiusSet`, `rho2_not_mem_asympRadiusSet`:
  properties of `\mathfrak{S}`.
- `cor_1491_asymp_additive_iff`, `skof_complex_additive_iff`, `rho2_asymp_additive_iff`:
  asymptotic additivity equivalences for `ρ ∈ asympRadiusSet E₁`, `‖x‖ + ‖y‖`, and `‖x + y‖`.
- `thm_5_5_counterexample`, `thm_5_5_pexider_asymptotic_repair_of_left_zero`,
  `thm_5_5_pexider_asymptotic_repair`: refutation of verbatim Theorem 4.5 and sharp repairs.
- `thm_5_7_pexider_asymp_iff`, `thm_5_7_eq_and_additive`, `thm_5_8_joung_jensen_iff`: asymptotic
  Pexider and Joung–Jensen equivalences.

## Source correspondence

- Theorem 4.1: `thm_5_1_additive_hyperstable`.
- Corollary 4.2: `cor_2r_counterexample_zero`,
  `cor_2r_counterexample_pos`, `cor_2r_hyperstable_neg`.
- Theorem 4.3: `skof_complex_additive_iff`.
- Section 4 (`\mathfrak{S}`): `asympRadiusSetVerbatim_empty`, `rho1_mem_asympRadiusSet`,
  `rho3_mem_asympRadiusSet`, `rho2_not_mem_asympRadiusSet`.
- Corollary 4.4: `cor_1491_asymp_additive_iff`, `rho2_asymp_additive_iff`.
- Theorem 4.5: `thm_5_5_counterexample`,
  `thm_5_5_pexider_asymptotic_repair`.
- Theorem 4.6: `thm_5_7_pexider_asymp_iff`.
- Theorem 4.7: `thm_5_8_joung_jensen_iff`.

## Formalization notes

- Corollary 4.2 asserts hyperstability for `p < 0` and all `q ≤ 1`, but
  the proof overlooks that `(1/n) ∑_{i=0}^{n-1} ‖x₀‖^q = ‖x₀‖^q ≠ 0`. In fact hyperstability
  fails for `q = 0` (constant maps) and every `0 < q ≤ 1` (`x ↦ (ε / 2) • (‖x‖^q • e)`), and
  holds sharply when both `p < 0` and `q < 0` via the 5-term telescoping identity.
- Both `asympRadiusSetVerbatim` (Section 4) and the proof of Theorem 4.3
  omit `(x₀, y₀) ≠ (0, 0)`, making the verbatim set empty; moreover,
  `ρ₂(x, y) = ‖x + y‖` fails even on `(v, -v)` (`v ≠ 0`) and is not in `asympRadiusSet E₁`,
  though the asymptotic additivity conclusion for `ρ₂` still holds directly by a 3-term identity.
- Theorem 4.5 is false as stated because its first Cesàro hypothesis at
  `x₀ = e` forces `ψ(x, e) = 0` but leaves `ψ(e, y)` unconstrained for `y ≠ e` (`S = ℕ`, `e = 0`,
  `f 0 = g 0 = 0`, `f(n+1) = g(n+1) = n+2`, `h n = n`). Adding `ψ(e, y) = 0` or the symmetric
  Cesàro condition `(1/n) ∑_{i=0}^{n-1} ψ(y₀, y + i • y₀) → 0` yields the sharp repair.
- Theorem 4.6 cannot follow from verbatim Theorem 4.5, yet holds
  directly for nontrivial `E₁` (`[Nontrivial E₁]`) via a 7-term identity proving `f 0 = 0` and a
  6-term identity.
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Topology

section SemigroupTranslates

/-- Iterated additive semigroup translate `x + n • x₀` defined for `n : ℕ` without requiring an
identity element `0 : S`: `addRepeat x 0 x₀ = x` and
`addRepeat x (n + 1) x₀ = addRepeat x n x₀ + x₀`. -/
def addRepeat {S : Type*} [Add S] (x : S) (n : ℕ) (x₀ : S) : S :=
  match n with
  | 0 => x
  | k + 1 => addRepeat x k x₀ + x₀

@[simp]
theorem addRepeat_zero {S : Type*} [Add S] (x x₀ : S) : addRepeat x 0 x₀ = x := by
  simp [addRepeat]

@[simp]
theorem addRepeat_succ {S : Type*} [Add S] (x : S) (n : ℕ) (x₀ : S) :
    addRepeat x (n + 1) x₀ = addRepeat x n x₀ + x₀ := by
  simp [addRepeat]

/-- Compatibility of `addRepeat` with addition in a commutative semigroup. -/
theorem addRepeat_add {S : Type*} [AddCommSemigroup S] (x y x₀ y₀ : S) (n : ℕ) :
    addRepeat x n x₀ + addRepeat y n y₀ = addRepeat (x + y) n (x₀ + y₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [addRepeat_succ, addRepeat_succ, addRepeat_succ, ← ih]
    exact add_add_add_comm _ _ _ _

/-- On an additive commutative monoid, `addRepeat x n x₀` agrees with `x + n • x₀`. -/
@[simp]
theorem addRepeat_eq_add_nsmul {S : Type*} [AddCommMonoid S] (x x₀ : S) (n : ℕ) :
    addRepeat x n x₀ = x + n • x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [addRepeat_succ, ih, succ_nsmul, add_assoc]

end SemigroupTranslates

section HyperstabilityTheorem51

private lemma cauchy_addRepeat_norm_sub_le {S E₁ : Type*} [AddCommSemigroup S]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] (f : S → E₁) (ψ : S → S → ℝ)
    (hψ : ∀ x y : S, ‖f (x + y) - (f x + f y)‖ ≤ ψ x y) (x x₀ : S) (n : ℕ) :
    ‖f (addRepeat x n x₀) - ((n : ℂ) • f x₀ + f x)‖ ≤
      ∑ i ∈ Finset.range n, ψ (addRepeat x i x₀) x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : f (addRepeat x (n + 1) x₀) - (((n + 1 : ℕ) : ℂ) • f x₀ + f x) =
        (f (addRepeat x n x₀ + x₀) - (f (addRepeat x n x₀) + f x₀)) +
          (f (addRepeat x n x₀) - ((n : ℂ) • f x₀ + f x)) := by
      rw [addRepeat_succ, Nat.cast_succ, add_smul, one_smul]
      abel
    rw [hstep, Finset.sum_range_succ]
    exact (norm_add_le _ _).trans
      ((add_le_add (hψ (addRepeat x n x₀) x₀) ih).trans_eq (add_comm _ _))

private lemma tendsto_inv_smul_addRepeat {S E₁ : Type*} [AddCommSemigroup S]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] (f : S → E₁) (ψ : S → S → ℝ)
    (hψ : ∀ x y : S, ‖f (x + y) - (f x + f y)‖ ≤ ψ x y)
    {x₀ x : S}
    (havg : Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (addRepeat x i x₀) x₀)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • f (addRepeat x n x₀)) atTop (𝓝 (f x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ)⁻¹ • f (addRepeat x n x₀) - f x₀‖ ≤
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (addRepeat x i x₀) x₀ +
          (n : ℝ)⁻¹ * ‖f x‖ := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hid : (n : ℂ)⁻¹ • f (addRepeat x n x₀) - f x₀ =
        (n : ℂ)⁻¹ • (f (addRepeat x n x₀) - ((n : ℂ) • f x₀ + f x)) +
          (n : ℂ)⁻¹ • f x := by
      rw [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
      abel
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_inv, Complex.norm_natCast, ← one_div]
      exact mul_le_mul_of_nonneg_left (cauchy_addRepeat_norm_sub_le f ψ hψ x x₀ n)
        (by positivity)
    · rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hsum_tend : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (addRepeat x i x₀) x₀ + (n : ℝ)⁻¹ * ‖f x‖)
      atTop (𝓝 0) := by
    have hfx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ‖f x‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ‖f x‖
    simpa using havg.add hfx
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hsum_tend

/-- Hyperstability of the Cauchy additive functional equation on a commutative semigroup `S`
with values in a complex normed space `E₁` under Cesàro-average decay along translates
`addRepeat x i x₀` and asymptotic decay of `n⁻¹ • ψ(addRepeat x n x₀, addRepeat y n y₀)`. -/
theorem thm_5_1_additive_hyperstable {S E₁ : Type*} [AddCommSemigroup S]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] (ψ : S → S → ℝ)
    (havg : ∀ x₀ x : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (addRepeat x i x₀) x₀)
        atTop (𝓝 0))
    (hlim : ∀ x₀ y₀ x y : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ψ (addRepeat x n x₀) (addRepeat y n y₀))
        atTop (𝓝 0)) :
    IsHyperstable (cauchyAdditiveEq S E₁) ψ := by
  rw [isHyperstable_iff]
  intro f hf
  have hψ : ∀ x y : S, ‖f (x + y) - (f x + f y)‖ ≤ ψ x y := fun x y ↦ by
    simpa only [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm] using hf x y
  rw [cauchyAdditiveEq_isSolution_iff]
  intro x₀ y₀
  have h1 := tendsto_inv_smul_addRepeat f ψ hψ (havg (x₀ + y₀) (x₀ + y₀))
  have h2 := tendsto_inv_smul_addRepeat f ψ hψ (havg x₀ x₀)
  have h3 := tendsto_inv_smul_addRepeat f ψ hψ (havg y₀ y₀)
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      (n : ℂ)⁻¹ • f (addRepeat (x₀ + y₀) n (x₀ + y₀)) -
        ((n : ℂ)⁻¹ • f (addRepeat x₀ n x₀) + (n : ℂ)⁻¹ • f (addRepeat y₀ n y₀)))
      atTop (𝓝 (f (x₀ + y₀) - (f x₀ + f y₀))) :=
    h1.sub (h2.add h3)
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (n : ℂ)⁻¹ • f (addRepeat (x₀ + y₀) n (x₀ + y₀)) -
        ((n : ℂ)⁻¹ • f (addRepeat x₀ n x₀) + (n : ℂ)⁻¹ • f (addRepeat y₀ n y₀)))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hlim x₀ y₀ x₀ y₀)
    rw [sub_zero, ← addRepeat_add, ← smul_add, ← smul_sub, norm_smul, norm_inv,
      Complex.norm_natCast, ← one_div]
    exact mul_le_mul_of_nonneg_left (hψ (addRepeat x₀ n x₀) (addRepeat y₀ n y₀)) (by positivity)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)

/-- Monoid specialization of hyperstability for the Cauchy additive equation using
`x + n • x₀`. -/
theorem thm_5_1_additive_hyperstable_monoid {S E₁ : Type*} [AddCommMonoid S]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] (ψ : S → S → ℝ)
    (havg : ∀ x₀ x : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (x + i • x₀) x₀)
        atTop (𝓝 0))
    (hlim : ∀ x₀ y₀ x y : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ψ (x + n • x₀) (y + n • y₀))
        atTop (𝓝 0)) :
    IsHyperstable (cauchyAdditiveEq S E₁) ψ :=
  thm_5_1_additive_hyperstable ψ
    (fun x₀ x ↦ by simpa only [addRepeat_eq_add_nsmul] using havg x₀ x)
    (fun x₀ y₀ x y ↦ by simpa only [addRepeat_eq_add_nsmul] using hlim x₀ y₀ x y)

end HyperstabilityTheorem51

section Corollary2rCounterexamplesAndRepair

private lemma exists_unit_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Counterexample for `q = 0` showing that `ε (‖x‖^p + ‖y‖^0)` hyperstability fails on every
nontrivial complex normed target space `E₂`, for any `ε > 0` and `p : ℝ`. -/
theorem cor_2r_counterexample_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [Nontrivial E₂]
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    ∃ f : E₁ → E₂,
      (∀ x y : E₁, dist ((cauchyAdditiveEq E₁ E₂).lhs f x y)
        ((cauchyAdditiveEq E₁ E₂).rhs f x y) ≤ ε * (‖x‖ ^ p + ‖y‖ ^ (0 : ℝ))) ∧
        ¬ (cauchyAdditiveEq E₁ E₂).IsSolution f := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E₂)
  let f : E₁ → E₂ := fun _ ↦ (ε : ℂ) • e
  refine ⟨f, fun x y ↦ ?_, fun hsol ↦ ?_⟩
  · rw [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm]
    have hid : f (x + y) - (f x + f y) = -((ε : ℂ) • e) := by
      dsimp [f]
      abel
    rw [hid, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, he, mul_one,
      Real.rpow_zero]
    have hnn : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg x) p
    nlinarith
  · rw [cauchyAdditiveEq_isSolution_iff] at hsol
    have h0 := hsol 0 0
    have hne : (ε : ℂ) • e ≠ 0 := by
      intro hz
      have hnorm := congr_arg norm hz
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, he, mul_one,
        norm_zero] at hnorm
      exact hε.ne' hnorm
    have heq : f (0 + 0) = (ε : ℂ) • e := rfl
    have hadd : f 0 + f 0 = (ε : ℂ) • e + (ε : ℂ) • e := rfl
    rw [heq, hadd] at h0
    exact hne (add_eq_left.mp h0.symm)

/-- Non-hyperstability of the Cauchy additive equation for `q = 0` (`ε (‖x‖^p + ‖y‖^0)`). -/
theorem cor_2r_not_hyperstable_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [Nontrivial E₂]
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    ¬ IsHyperstable (cauchyAdditiveEq E₁ E₂) (fun x y ↦ ε * (‖x‖ ^ p + ‖y‖ ^ (0 : ℝ))) := by
  rw [isHyperstable_iff]
  intro hhyp
  obtain ⟨f, hf, hns⟩ := cor_2r_counterexample_zero (E₁ := E₁) (E₂ := E₂) hε p
  exact hns (hhyp f hf)

/-- Counterexample for every `0 < q ≤ 1` showing that `ε (‖x‖^p + ‖y‖^q)` hyperstability fails
whenever `E₁` is a nontrivial normed group and `E₂` a nontrivial complex normed space, for any
`ε > 0` and `p : ℝ`. -/
theorem cor_2r_counterexample_pos {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [Nontrivial E₂]
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ f : E₁ → E₂,
      (∀ x y : E₁, dist ((cauchyAdditiveEq E₁ E₂).lhs f x y)
        ((cauchyAdditiveEq E₁ E₂).rhs f x y) ≤ ε * (‖x‖ ^ p + ‖y‖ ^ q)) ∧
        ¬ (cauchyAdditiveEq E₁ E₂).IsSolution f := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E₂)
  let f : E₁ → E₂ := fun x ↦ (((ε / 2) * ‖x‖ ^ q : ℝ) : ℂ) • e
  refine ⟨f, fun x y ↦ ?_, fun hsol ↦ ?_⟩
  · rw [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm]
    have hid : f (x + y) - (f x + f y) =
        (((ε / 2) * (‖x + y‖ ^ q - ‖x‖ ^ q - ‖y‖ ^ q) : ℝ) : ℂ) • e := by
      dsimp [f]
      rw [← add_smul, ← sub_smul]
      congr 1
      ring
    rw [hid, norm_smul, Complex.norm_real, Real.norm_eq_abs, he, mul_one, abs_mul,
      abs_of_pos (half_pos hε)]
    have hup : ‖x + y‖ ^ q ≤ ‖x‖ ^ q + ‖y‖ ^ q := by
      refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hq0.le).trans ?_
      exact Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg y) hq0.le hq1
    have hlow : ‖x‖ ^ q ≤ ‖x + y‖ ^ q + ‖y‖ ^ q := by
      have hnx : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
        simpa [add_sub_cancel_right, norm_neg] using norm_add_le (x + y) (-y)
      refine (Real.rpow_le_rpow (norm_nonneg _) hnx hq0.le).trans ?_
      exact Real.rpow_add_le_add_rpow (norm_nonneg (x + y)) (norm_nonneg y) hq0.le hq1
    have habs : |‖x + y‖ ^ q - ‖x‖ ^ q - ‖y‖ ^ q| ≤ 2 * ‖y‖ ^ q := by
      have hy_nn : 0 ≤ ‖y‖ ^ q := Real.rpow_nonneg (norm_nonneg y) q
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hp_nn : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg x) p
    calc (ε / 2) * |‖x + y‖ ^ q - ‖x‖ ^ q - ‖y‖ ^ q|
        ≤ (ε / 2) * (2 * ‖y‖ ^ q) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ε * ‖y‖ ^ q := by ring
      _ ≤ ε * (‖x‖ ^ p + ‖y‖ ^ q) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp_nn) hε.le
  · rw [cauchyAdditiveEq_isSolution_iff] at hsol
    obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hvq_pos : 0 < ‖v‖ ^ q := Real.rpow_pos_of_pos hv_pos q
    have h0 := hsol v (-v)
    have hf0 : f (v + -v) = 0 := by
      rw [add_neg_cancel]
      simp [f, hq0.ne']
    have hfn : f v + f (-v) = ((ε * ‖v‖ ^ q : ℝ) : ℂ) • e := by
      dsimp [f]
      rw [norm_neg, ← add_smul]
      congr 1
      ring
    rw [hf0, hfn] at h0
    have hnorm := congr_arg norm h0
    rw [norm_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hε hvq_pos), he, mul_one] at hnorm
    exact (mul_pos hε hvq_pos).ne hnorm

/-- Non-hyperstability of the Cauchy additive equation for every `0 < q ≤ 1`. -/
theorem cor_2r_not_hyperstable_pos {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [Nontrivial E₂]
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ¬ IsHyperstable (cauchyAdditiveEq E₁ E₂) (fun x y ↦ ε * (‖x‖ ^ p + ‖y‖ ^ q)) := by
  rw [isHyperstable_iff]
  intro hhyp
  obtain ⟨f, hf, hns⟩ := cor_2r_counterexample_pos (E₁ := E₁) (E₂ := E₂) hε p hq0 hq1
  exact hns (hhyp f hf)

private lemma tendsto_norm_add_nsmul_atTop {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] (x v : E₁) (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ ‖x + n • v‖) atTop atTop := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖v‖ - ‖x‖) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hv_pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun n ↦ ?_) hlin
  have hle : ‖n • v‖ ≤ ‖x + n • v‖ + ‖x‖ := by
    simpa [add_sub_cancel_left, norm_neg] using norm_add_le (x + n • v) (-x)
  conv_lhs at hle => rw [← Nat.cast_smul_eq_nsmul ℂ n v, norm_smul, Complex.norm_natCast]
  linarith

private lemma tendsto_rpow_norm_add_nsmul_zero {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] (x v : E₁) (hv : v ≠ 0) {r : ℝ} (hr : r < 0) :
    Tendsto (fun n : ℕ ↦ ‖x + n • v‖ ^ r) atTop (𝓝 0) := by
  have hr' : 0 < -r := neg_pos.mpr hr
  simpa [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop hr').comp (tendsto_norm_add_nsmul_atTop x v hv)

private lemma two_nsmul_ne_zero_of_ne_zero {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] {v : E₁} (hv : v ≠ 0) : (2 : ℕ) • v ≠ 0 := by
  intro hz
  have hnorm := congr_arg norm hz
  rw [← Nat.cast_smul_eq_nsmul ℂ 2 v, norm_smul, Complex.norm_natCast, norm_zero] at hnorm
  norm_num at hnorm
  exact hv hnorm

/-- Sharp repair for negative exponents `p < 0` and `q < 0` on nontrivial `E₁`, assuming the
power bound only on nonzero inputs `x ≠ 0` and `y ≠ 0`. -/
theorem cor_2r_hyperstable_neg_nonzero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂]
    {ε p q : ℝ} (hp : p < 0) (hq : q < 0) (f : E₁ → E₂)
    (hf : ∀ x y : E₁, x ≠ 0 → y ≠ 0 →
      ‖f (x + y) - (f x + f y)‖ ≤ ε * (‖x‖ ^ p + ‖y‖ ^ q)) :
    ∀ x y : E₁, f (x + y) = f x + f y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have h2v : (2 : ℕ) • v ≠ 0 := two_nsmul_ne_zero_of_ne_zero hv
  intro x y
  let z : ℕ → E₁ := fun n ↦ n • v
  have h2z : ∀ n : ℕ, z n + z n = n • ((2 : ℕ) • v) := fun n ↦ by
    dsimp [z]; rw [two_smul, smul_add]
  have hz_ne : ∀ᶠ n : ℕ in atTop,
      x + y + (z n + z n) ≠ 0 ∧ -(z n + z n) ≠ 0 ∧ x + z n ≠ 0 ∧ y + z n ≠ 0 ∧ -z n ≠ 0 := by
    have hne : ∀ a w : E₁, w ≠ 0 → ∀ᶠ n : ℕ in atTop, a + n • w ≠ 0 := fun a w hw ↦
      ((tendsto_norm_add_nsmul_atTop a w hw).eventually (eventually_gt_atTop 0)).mono
        fun _ hn ↦ norm_pos_iff.mp hn
    filter_upwards [hne (x + y) ((2 : ℕ) • v) h2v, hne 0 ((2 : ℕ) • v) h2v,
      hne x v hv, hne y v hv, hne 0 v hv] with n hn1 hn2 hn3 hn4 hn5
    refine ⟨?_, ?_, hn3, hn4, ?_⟩
    · simpa [h2z] using hn1
    · simpa [h2z, zero_add, neg_eq_zero] using hn2
    · simpa [z, zero_add, neg_eq_zero] using hn5
  have hbound : ∀ᶠ n : ℕ in atTop, ‖f (x + y) - (f x + f y)‖ ≤
      ε * (‖x + y + (z n + z n)‖ ^ p + ‖-(z n + z n)‖ ^ q) +
      ε * (‖x + z n‖ ^ p + ‖y + z n‖ ^ q) +
      ε * (‖-z n‖ ^ p + ‖-z n‖ ^ q) +
      ε * (‖x + z n‖ ^ p + ‖-z n‖ ^ q) +
      ε * (‖y + z n‖ ^ p + ‖-z n‖ ^ q) := by
    filter_upwards [hz_ne] with n ⟨hn1, hn2, hn3, hn4, hn5⟩
    have hid : f (x + y) - (f x + f y) =
        (f ((x + y + (z n + z n)) + (-(z n + z n))) -
          (f (x + y + (z n + z n)) + f (-(z n + z n)))) +
        (f ((x + z n) + (y + z n)) - (f (x + z n) + f (y + z n))) +
        (f ((-z n) + (-z n)) - (f (-z n) + f (-z n))) -
        (f ((x + z n) + (-z n)) - (f (x + z n) + f (-z n))) -
        (f ((y + z n) + (-z n)) - (f (y + z n) + f (-z n))) := by
      have ha1 : (x + y + (z n + z n)) + (-(z n + z n)) = x + y := add_neg_cancel_right _ _
      have ha2 : (x + z n) + (y + z n) = x + y + (z n + z n) := by abel
      have ha3 : (-z n) + (-z n) = -(z n + z n) := by abel
      have ha4 : (x + z n) + (-z n) = x := add_neg_cancel_right _ _
      have ha5 : (y + z n) + (-z n) = y := add_neg_cancel_right _ _
      rw [ha1, ha2, ha3, ha4, ha5]
      abel
    rw [hid]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (add_le_add
      (hf _ _ hn1 hn2) (hf _ _ hn3 hn4)) (hf _ _ hn5 hn5)) (hf _ _ hn3 hn5)) (hf _ _ hn4 hn5))
  have htend : Tendsto (fun n : ℕ ↦
      ε * (‖x + y + (z n + z n)‖ ^ p + ‖-(z n + z n)‖ ^ q) +
      ε * (‖x + z n‖ ^ p + ‖y + z n‖ ^ q) +
      ε * (‖-z n‖ ^ p + ‖-z n‖ ^ q) +
      ε * (‖x + z n‖ ^ p + ‖-z n‖ ^ q) +
      ε * (‖y + z n‖ ^ p + ‖-z n‖ ^ q)) atTop (𝓝 0) := by
    have hmul : ∀ {a b : ℕ → ℝ}, Tendsto a atTop (𝓝 0) → Tendsto b atTop (𝓝 0) →
        Tendsto (fun n ↦ ε * (a n + b n)) atTop (𝓝 0) := fun ha hb ↦ by
      simpa using tendsto_const_nhds.mul (ha.add hb)
    have ht1 : Tendsto (fun n : ℕ ↦ ‖x + y + (z n + z n)‖ ^ p) atTop (𝓝 0) := by
      simpa only [h2z] using tendsto_rpow_norm_add_nsmul_zero (x + y) ((2 : ℕ) • v) h2v hp
    have ht2 : Tendsto (fun n : ℕ ↦ ‖-(z n + z n)‖ ^ q) atTop (𝓝 0) := by
      simpa only [norm_neg, h2z, zero_add] using
        tendsto_rpow_norm_add_nsmul_zero 0 ((2 : ℕ) • v) h2v hq
    have ht5 : Tendsto (fun n : ℕ ↦ ‖-z n‖ ^ p) atTop (𝓝 0) := by
      simpa only [norm_neg, zero_add] using tendsto_rpow_norm_add_nsmul_zero 0 v hv hp
    have ht6 : Tendsto (fun n : ℕ ↦ ‖-z n‖ ^ q) atTop (𝓝 0) := by
      simpa only [norm_neg, zero_add] using tendsto_rpow_norm_add_nsmul_zero 0 v hv hq
    simpa using (((((hmul ht1 ht2).add
      (hmul (tendsto_rpow_norm_add_nsmul_zero x v hv hp)
        (tendsto_rpow_norm_add_nsmul_zero y v hv hq))).add
      (hmul ht5 ht6)).add
      (hmul (tendsto_rpow_norm_add_nsmul_zero x v hv hp) ht6)).add
      (hmul (tendsto_rpow_norm_add_nsmul_zero y v hv hp) ht6))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    htend hbound))

/-- Sharp repair for negative exponents `p < 0` and `q < 0`: `cauchyAdditiveEq E₁ E₂` is
hyperstable with control `ε * (‖x‖^p + ‖y‖^q)` for any nontrivial complex normed space `E₁` and
normed additive commutative group `E₂`. -/
theorem cor_2r_hyperstable_neg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂]
    (ε : ℝ) {p q : ℝ} (hp : p < 0) (hq : q < 0) :
    IsHyperstable (cauchyAdditiveEq E₁ E₂) (fun x y ↦ ε * (‖x‖ ^ p + ‖y‖ ^ q)) := by
  rw [isHyperstable_iff]
  intro f hf
  rw [cauchyAdditiveEq_isSolution_iff]
  exact cor_2r_hyperstable_neg_nonzero hp hq f
    (fun x y _ _ ↦ by
      simpa only [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm] using hf x y)

end Corollary2rCounterexamplesAndRepair

section AsymptoticRadiusFamilyAndSkof

/-- Sum-of-norms asymptotic radius function `ρ₁(x, y) = ‖x‖ + ‖y‖`. -/
def asympRho1 (E₁ : Type*) [Norm E₁] (x y : E₁) : ℝ :=
  ‖x‖ + ‖y‖

theorem asympRho1_def (E₁ : Type*) [Norm E₁] :
    asympRho1 E₁ = fun x y ↦ ‖x‖ + ‖y‖ := by rfl

@[simp]
theorem asympRho1_apply {E₁ : Type*} [Norm E₁] (x y : E₁) :
    asympRho1 E₁ x y = ‖x‖ + ‖y‖ := by rfl

/-- Sum-argument norm function `ρ₂(x, y) = ‖x + y‖`. -/
def asympRho2 (E₁ : Type*) [Add E₁] [Norm E₁] (x y : E₁) : ℝ :=
  ‖x + y‖

theorem asympRho2_def (E₁ : Type*) [Add E₁] [Norm E₁] :
    asympRho2 E₁ = fun x y ↦ ‖x + y‖ := by rfl

@[simp]
theorem asympRho2_apply {E₁ : Type*} [Add E₁] [Norm E₁] (x y : E₁) :
    asympRho2 E₁ x y = ‖x + y‖ := by rfl

/-- Maximum-of-norms asymptotic radius function `ρ₃(x, y) = max ‖x‖ ‖y‖`. -/
def asympRho3 (E₁ : Type*) [Norm E₁] (x y : E₁) : ℝ :=
  max ‖x‖ ‖y‖

theorem asympRho3_def (E₁ : Type*) [Norm E₁] :
    asympRho3 E₁ = fun x y ↦ max ‖x‖ ‖y‖ := by rfl

@[simp]
theorem asympRho3_apply {E₁ : Type*} [Norm E₁] (x y : E₁) :
    asympRho3 E₁ x y = max ‖x‖ ‖y‖ := by rfl

/-- The verbatim asymptotic radius family `asympRadiusSetVerbatim E₁` is empty for every
additive commutative monoid `E₁` because taking `x₀ = y₀ = 0` yields a constant sequence. -/
theorem asympRadiusSetVerbatim_empty (E₁ : Type*) [AddCommMonoid E₁] :
    asympRadiusSetVerbatim E₁ = ∅ := by
  ext ρ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hρ
  rw [mem_asympRadiusSetVerbatim_iff] at hρ
  rcases hρ with ⟨_, h⟩
  have h0 : Tendsto (fun _ : ℕ ↦ ρ 0 0) atTop atTop := by
    simpa only [smul_zero, add_zero] using h 0 0 0 0
  obtain ⟨_, hn⟩ := (tendsto_atTop.mp h0 (ρ 0 0 + 1)).exists
  linarith

/-- `ρ₁(x, y) = ‖x‖ + ‖y‖` belongs to the repaired asymptotic radius family
`asympRadiusSet E₁`. -/
theorem rho1_mem_asympRadiusSet {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] :
    asympRho1 E₁ ∈ asympRadiusSet E₁ := by
  rw [mem_asympRadiusSet_iff]
  refine ⟨fun x y ↦ add_nonneg (norm_nonneg x) (norm_nonneg y), fun x₀ y₀ x y hdir ↦ ?_⟩
  rcases hdir with hx₀ | hy₀
  · refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_norm_add_nsmul_atTop x x₀ hx₀)
    exact le_add_of_nonneg_right (norm_nonneg _)
  · refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_norm_add_nsmul_atTop y y₀ hy₀)
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- `ρ₃(x, y) = max ‖x‖ ‖y‖` belongs to the repaired asymptotic radius family
`asympRadiusSet E₁`. -/
theorem rho3_mem_asympRadiusSet {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] :
    asympRho3 E₁ ∈ asympRadiusSet E₁ := by
  rw [mem_asympRadiusSet_iff]
  refine ⟨fun x y ↦ le_max_of_le_left (norm_nonneg x), fun x₀ y₀ x y hdir ↦ ?_⟩
  rcases hdir with hx₀ | hy₀
  · refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_norm_add_nsmul_atTop x x₀ hx₀)
    exact le_max_left _ _
  · refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_norm_add_nsmul_atTop y y₀ hy₀)
    exact le_max_right _ _

/-- `ρ₂(x, y) = ‖x + y‖` does not belong to `asympRadiusSet E₁` when `E₁` is nontrivial,
because `(x₀, y₀) = (v, -v)` with `v ≠ 0` keeps `(0 + n • v) + (0 + n • (-v)) = 0`. -/
theorem rho2_not_mem_asympRadiusSet {E₁ : Type*} [NormedAddCommGroup E₁]
    [Nontrivial E₁] : asympRho2 E₁ ∉ asympRadiusSet E₁ := by
  rw [mem_asympRadiusSet_iff]
  rintro ⟨_, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop atTop := by
    have hv_dir := h v (-v) 0 0 (Or.inl hv)
    simpa only [asympRho2_apply, zero_add, smul_neg, add_neg_cancel, norm_zero] using hv_dir
  obtain ⟨_, hn⟩ := (tendsto_atTop.mp h0 1).exists
  linarith

private lemma tendsto_of_tendsto_comap_prod {E₁ : Type*} (ρ g : E₁ → E₁ → ℝ)
    (u v : ℕ → E₁)
    (hg : Tendsto (fun p : E₁ × E₁ ↦ g p.1 p.2)
      (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0))
    (hρ : Tendsto (fun n : ℕ ↦ ρ (u n) (v n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ g (u n) (v n)) atTop (𝓝 0) :=
  hg.comp ((tendsto_comap_iff (f := fun n : ℕ ↦ (u n, v n))).mpr hρ)

/-- Generalized Skof asymptotic characterization: on a nontrivial normed additive group `E₁`, a
function `f : E₁ → E₂` satisfies `‖f (x + y) - f x - f y‖ → 0` as `ρ x y → ∞` for some
`ρ ∈ asympRadiusSet E₁` if and only if `f` is additive. -/
theorem cor_1491_asymp_additive_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {ρ : E₁ → E₁ → ℝ} (hρ : ρ ∈ asympRadiusSet E₁) (f : E₁ → E₂) :
    Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0) ↔
      ∀ x y : E₁, f (x + y) = f x + f y := by
  constructor
  · intro hasymp
    have hdir := ((mem_asympRadiusSet_iff ρ).mp hρ).2
    obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
    let ψ₀ : E₁ → E₁ → ℝ := fun a b ↦ ‖f (a + b) - f a - f b‖
    have hasymp0 : Tendsto (fun p : E₁ × E₁ ↦ ψ₀ p.1 p.2)
        (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0) := hasymp
    have hf0 : f 0 = 0 := by
      have hρ0 : Tendsto (fun n : ℕ ↦ ρ (0 + n • v) (0 + n • 0)) atTop atTop :=
        hdir v 0 0 0 (Or.inl hv)
      have hfn0 : Tendsto (fun n : ℕ ↦ ‖f 0‖) atTop (𝓝 0) := by
        simpa only [ψ₀, smul_zero, add_zero, sub_self, zero_sub, norm_neg] using
          tendsto_of_tendsto_comap_prod ρ ψ₀ (fun n ↦ 0 + n • v) (fun n ↦ 0 + n • 0) hasymp0 hρ0
      exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hfn0)
    let ψ : E₁ → E₁ → ℝ := fun x y ↦ ‖f (x + y) - (f x + f y)‖
    have hasymp' : Tendsto (fun p : E₁ × E₁ ↦ ψ p.1 p.2)
        (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0) := by
      simpa only [ψ, sub_sub] using hasymp
    have havg : ∀ x₀ x : E₁,
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (addRepeat x i x₀) x₀)
          atTop (𝓝 0) := by
      intro x₀ x
      simp only [addRepeat_eq_add_nsmul]
      by_cases hx₀ : x₀ = 0
      · have hzero : ∀ i : ℕ, ψ (x + i • x₀) x₀ = 0 := fun i ↦ by
          simp [ψ, hx₀, hf0]
        simp [hzero]
      · have hρx : Tendsto (fun i : ℕ ↦ ρ (x + i • x₀) x₀) atTop atTop := by
          simpa only [smul_zero, add_zero] using hdir x₀ 0 x x₀ (Or.inl hx₀)
        have hψx : Tendsto (fun i : ℕ ↦ ψ (x + i • x₀) x₀) atTop (𝓝 0) :=
          tendsto_of_tendsto_comap_prod ρ ψ (fun i ↦ x + i • x₀) (fun _ ↦ x₀) hasymp' hρx
        simpa only [one_div] using hψx.cesaro
    have hlim : ∀ x₀ y₀ x y : E₁,
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ψ (addRepeat x n x₀) (addRepeat y n y₀))
          atTop (𝓝 0) := by
      intro x₀ y₀ x y
      simp only [addRepeat_eq_add_nsmul]
      have hinv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      by_cases hd : x₀ ≠ 0 ∨ y₀ ≠ 0
      · have hψxy : Tendsto (fun n : ℕ ↦ ψ (x + n • x₀) (y + n • y₀)) atTop (𝓝 0) :=
          tendsto_of_tendsto_comap_prod ρ ψ
            (fun n ↦ x + n • x₀) (fun n ↦ y + n • y₀) hasymp' (hdir x₀ y₀ x y hd)
        simpa using hinv.mul hψxy
      · push Not at hd
        rcases hd with ⟨rfl, rfl⟩
        simpa only [smul_zero, add_zero, zero_mul] using hinv.mul_const (ψ x y)
    have hsol := (isHyperstable_iff (cauchyAdditiveEq E₁ E₂) ψ).mp
      (thm_5_1_additive_hyperstable ψ havg hlim) f (fun x y ↦ by
      rw [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm])
    exact (cauchyAdditiveEq_isSolution_iff f).mp hsol
  · intro hadd
    have hzero : (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖) = fun _ ↦ (0 : ℝ) := by
      ext p
      rw [hadd p.1 p.2, add_sub_cancel_left, sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds

/-- Skof's asymptotic additivity theorem for functions between complex normed spaces with
nontrivial domain `E₁`. -/
theorem skof_complex_additive_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (f : E₁ → E₂) :
    Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ‖p.1‖ + ‖p.2‖) atTop) (𝓝 0) ↔
      ∀ x y : E₁, f (x + y) = f x + f y := by
  simpa only [asympRho1_apply] using
    cor_1491_asymp_additive_iff (rho1_mem_asympRadiusSet (E₁ := E₁)) f

/-- Direct asymptotic additivity equivalence for `ρ₂(x, y) = ‖x + y‖` (which does not lie in
`asympRadiusSet E₁`, yet satisfies the equivalence via a 3-term telescoping identity). -/
theorem rho2_asymp_additive_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂]
    (f : E₁ → E₂) :
    Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ‖p.1 + p.2‖) atTop) (𝓝 0) ↔
      ∀ x y : E₁, f (x + y) = f x + f y := by
  constructor
  · intro hasymp x y
    obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
    let z : ℕ → E₁ := fun n ↦ n • v
    let D : E₁ → E₁ → E₂ := fun a b ↦ f (a + b) - f a - f b
    let Dnorm : E₁ → E₁ → ℝ := fun a b ↦ ‖D a b‖
    let ρ₂ : E₁ → E₁ → ℝ := fun a b ↦ ‖a + b‖
    have hasymp' : Tendsto (fun p : E₁ × E₁ ↦ Dnorm p.1 p.2)
        (comap (fun p : E₁ × E₁ ↦ ρ₂ p.1 p.2) atTop) (𝓝 0) := hasymp
    have hD1 : Tendsto (fun n : ℕ ↦ Dnorm x (y + z n)) atTop (𝓝 0) := by
      have hρ : Tendsto (fun n : ℕ ↦ ρ₂ x (y + z n)) atTop atTop := by
        simpa only [ρ₂, ← add_assoc] using tendsto_norm_add_nsmul_atTop (x + y) v hv
      exact tendsto_of_tendsto_comap_prod ρ₂ Dnorm (fun _ ↦ x) (fun n ↦ y + z n) hasymp' hρ
    have hD2 : Tendsto (fun n : ℕ ↦ Dnorm y (z n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_comap_prod ρ₂ Dnorm (fun _ ↦ y) z hasymp'
        (tendsto_norm_add_nsmul_atTop y v hv)
    have hD3 : Tendsto (fun n : ℕ ↦ Dnorm (x + y) (z n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_comap_prod ρ₂ Dnorm (fun _ ↦ x + y) z hasymp'
        (tendsto_norm_add_nsmul_atTop (x + y) v hv)
    have hbound : ∀ n : ℕ, ‖f (x + y) - f x - f y‖ ≤
        Dnorm x (y + z n) + Dnorm y (z n) + Dnorm (x + y) (z n) := fun n ↦ by
      have hid : f (x + y) - f x - f y =
          D x (y + z n) + D y (z n) - D (x + y) (z n) := by
        dsimp [D]
        rw [add_assoc x y (z n)]
        abel
      rw [hid]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have htend : Tendsto (fun n : ℕ ↦ Dnorm x (y + z n) + Dnorm y (z n) + Dnorm (x + y) (z n))
        atTop (𝓝 0) := by
      simpa using (hD1.add hD2).add hD3
    have hle0 : ‖f (x + y) - f x - f y‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
    rw [sub_sub] at hle0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  · intro hadd
    have hzero : (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖) = fun _ ↦ (0 : ℝ) := by
      ext p
      rw [hadd p.1 p.2, add_sub_cancel_left, sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds

end AsymptoticRadiusFamilyAndSkof

section PexiderAsymptoticAndJoung

/-- Counterexample on `S = ℕ` (`e = 0`) and `E₁ = ℂ` showing that the verbatim asymmetric
Cesàro hypotheses for Pexiderized asymptotic hyperstability do not force `f`, `g`, `h` to be
additive or satisfy `f (x + y) = g x + h y`. -/
theorem thm_5_5_counterexample :
    ∃ (f g h : ℕ → ℂ) (ψ : ℕ → ℕ → ℝ),
      (∀ x y : ℕ, 0 ≤ ψ x y) ∧
      g 0 = 0 ∧ h 0 = 0 ∧
      (∀ x y : ℕ, ‖f (x + y) - g x - h y‖ ≤ ψ x y) ∧
      (∀ x₀ x : ℕ, Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (x + i • x₀) x₀)
        atTop (𝓝 0)) ∧
      (∀ x₀ y₀ x y : ℕ, Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) * ψ (x + n • x₀) (y + n • y₀))
        atTop (𝓝 0)) ∧
      ¬ (∀ x y : ℕ, f (x + y) = f x + f y) ∧
      ¬ (∀ x y : ℕ, g (x + y) = g x + g y) ∧
      ¬ (∀ x y : ℕ, f (x + y) = g x + h y) := by
  let f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((n + 1 : ℕ) : ℂ)
  let g : ℕ → ℂ := f
  let h : ℕ → ℂ := fun n ↦ (n : ℂ)
  let ψ : ℕ → ℕ → ℝ := fun x y ↦ if x = 0 ∧ 1 ≤ y then 1 else 0
  refine ⟨f, g, h, ψ, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp [ψ]
    split_ifs <;> norm_num
  · simp [h]
  · intro x y
    cases x with
    | zero =>
      cases y with
      | zero => simp [f, g, h, ψ]
      | succ m =>
        dsimp [f, g, h, ψ]
        have hdiff : ((0 + (m + 1) + 1 : ℕ) : ℂ) - 0 - ((m + 1 : ℕ) : ℂ) = 1 := by
          push_cast; ring
        rw [hdiff, norm_one]
    | succ k =>
      cases y with
      | zero => simp [f, g, h, ψ]
      | succ m =>
        dsimp [f, g, h, ψ]
        have hdiff : ((k + 1 + (m + 1) + 1 : ℕ) : ℂ) -
            ((k + 1 + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ) = 0 := by
          push_cast; ring
        rw [hdiff, norm_zero]
  · intro x₀ x
    have hsum_le : ∀ n : ℕ, ∑ i ∈ Finset.range n, ψ (x + i • x₀) x₀ ≤ 1 := fun n ↦ by
      by_cases hx₀ : x₀ = 0
      · simp [ψ, hx₀]
      · have hle : ∀ i : ℕ, ψ (x + i • x₀) x₀ ≤ if i = 0 then (1 : ℝ) else 0 := fun i ↦ by
          cases i with
          | zero =>
            dsimp [ψ]
            split_ifs <;> norm_num
          | succ k =>
            have hpos : x + (k + 1) • x₀ ≠ 0 := by
              rw [smul_eq_mul]
              have hk : 0 < (k + 1) * x₀ :=
                Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_ne_zero hx₀)
              omega
            have hz : ψ (x + (k + 1) • x₀) x₀ = 0 := by
              dsimp [ψ]
              split_ifs with hpair
              · exact False.elim (hpos hpair.1)
              · rfl
            rw [hz]
            split_ifs <;> norm_num
        calc ∑ i ∈ Finset.range n, ψ (x + i • x₀) x₀
            ≤ ∑ i ∈ Finset.range n, (if i = 0 then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun i _ ↦ hle i
          _ ≤ 1 := by
            cases n with
            | zero => simp
            | succ m =>
              rw [Finset.sum_range_succ']
              simp
    have hinv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * 1) atTop (𝓝 0) := by
      simpa only [one_div, mul_one, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by
      dsimp [ψ]; split_ifs <;> norm_num)) (fun n ↦ ?_) hinv
    exact mul_le_mul_of_nonneg_left (hsum_le n) (by positivity)
  · intro x₀ y₀ x y
    have hle : ∀ n : ℕ, ψ (x + n • x₀) (y + n • y₀) ≤ 1 := fun n ↦ by
      dsimp [ψ]; split_ifs <;> norm_num
    have hinv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * 1) atTop (𝓝 0) := by
      simpa only [one_div, mul_one, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (by
      dsimp [ψ]; split_ifs <;> norm_num)) (fun n ↦ ?_) hinv
    exact mul_le_mul_of_nonneg_left (hle n) (by positivity)
  · intro hadd
    have h11 := hadd 1 1
    dsimp [f] at h11
    norm_num at h11
  · intro hadd
    have h11 := hadd 1 1
    dsimp [g, f] at h11
    norm_num at h11
  · intro heq
    have h01 := heq 0 1
    dsimp [f, g, h] at h01
    norm_num at h01

private lemma eq_zero_of_cesaro_const {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ _i ∈ Finset.range n, c) atTop (𝓝 0)) :
    c = 0 := by
  have hconst : ∀ᶠ n : ℕ in atTop,
      c = (1 / (n : ℝ)) * ∑ _i ∈ Finset.range n, c := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_ne]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) h

/-- Sharp minimal repair for Pexiderized asymptotic hyperstability: adding `∀ y : S, ψ 0 y = 0`
(while `∀ x : S, ψ x 0 = 0` already follows from `havg` at `x₀ = 0`) forces `f = g = h` and
additivity. -/
theorem thm_5_5_pexider_asymptotic_repair_of_left_zero {S E₁ : Type*} [AddCommMonoid S]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    (f g h : S → E₁) (ψ : S → S → ℝ)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hbound : ∀ x y : S, ‖f (x + y) - g x - h y‖ ≤ ψ x y)
    (havg : ∀ x₀ x : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (x + i • x₀) x₀)
        atTop (𝓝 0))
    (hlim : ∀ x₀ y₀ x y : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ψ (x + n • x₀) (y + n • y₀))
        atTop (𝓝 0))
    (hleft : ∀ y : S, ψ 0 y = 0) :
    (∀ x y : S, f (x + y) = f x + f y) ∧
    (∀ x y : S, g (x + y) = g x + g y) ∧
    (∀ x y : S, h (x + y) = h x + h y) ∧
    (∀ x y : S, f (x + y) = g x + h y) := by
  have hright : ∀ x : S, ψ x 0 = 0 := fun x ↦
    eq_zero_of_cesaro_const (by simpa only [smul_zero, add_zero] using havg 0 x)
  have hfg : ∀ x : S, g x = f x := fun x ↦ by
    have hb := hbound x 0
    rw [add_zero, hh0, sub_zero, hright x] at hb
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hb)).symm
  have hfh : ∀ y : S, h y = f y := fun y ↦ by
    have hb := hbound 0 y
    rw [zero_add, hg0, sub_zero, hleft y] at hb
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hb)).symm
  have hf_bound : ∀ x y : S,
      dist ((cauchyAdditiveEq S E₁).lhs f x y) ((cauchyAdditiveEq S E₁).rhs f x y) ≤ ψ x y :=
    fun x y ↦ by
      rw [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm, ← hfg x, ← hfh y, ← sub_sub]
      exact hbound x y
  have hf_add : ∀ x y : S, f (x + y) = f x + f y :=
    (cauchyAdditiveEq_isSolution_iff f).mp
      ((isHyperstable_iff (cauchyAdditiveEq S E₁) ψ).mp
        (thm_5_1_additive_hyperstable_monoid ψ havg hlim) f hf_bound)
  refine ⟨hf_add, ?_, ?_, ?_⟩
  · intro x y; simp only [hfg, hf_add]
  · intro x y; simp only [hfh, hf_add]
  · intro x y; simp only [hfg, hfh, hf_add]

/-- Symmetric Cesàro repair for Pexiderized asymptotic hyperstability: adding the symmetric
Cesàro condition `(1/n) ∑_{i=0}^{n-1} ψ(y₀, y + i • y₀) → 0` yields additivity of `f`, `g`, `h`
and `f (x + y) = g x + h y`. -/
theorem thm_5_5_pexider_asymptotic_repair {S E₁ : Type*} [AddCommMonoid S]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    (f g h : S → E₁) (ψ : S → S → ℝ)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hbound : ∀ x y : S, ‖f (x + y) - g x - h y‖ ≤ ψ x y)
    (havg : ∀ x₀ x : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ (x + i • x₀) x₀)
        atTop (𝓝 0))
    (havg_symm : ∀ y₀ y : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ψ y₀ (y + i • y₀))
        atTop (𝓝 0))
    (hlim : ∀ x₀ y₀ x y : S,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ψ (x + n • x₀) (y + n • y₀))
        atTop (𝓝 0)) :
    (∀ x y : S, f (x + y) = f x + f y) ∧
    (∀ x y : S, g (x + y) = g x + g y) ∧
    (∀ x y : S, h (x + y) = h x + h y) ∧
    (∀ x y : S, f (x + y) = g x + h y) :=
  thm_5_5_pexider_asymptotic_repair_of_left_zero f g h ψ hg0 hh0 hbound havg hlim fun y ↦
    eq_zero_of_cesaro_const (by simpa only [smul_zero, add_zero] using havg_symm 0 y)

private lemma pexider_eval_zero_eq_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂]
    {ρ : E₁ → E₁ → ℝ} (hρ : ρ ∈ asympRadiusSet E₁)
    {f g h : E₁ → E₂} (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hasymp : Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - g p.1 - h p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0)) :
    f 0 = 0 := by
  have hdir := ((mem_asympRadiusSet_iff ρ).mp hρ).2
  let D : E₁ → E₁ → E₂ := fun u v ↦ f (u + v) - g u - h v
  let Dnorm : E₁ → E₁ → ℝ := fun u v ↦ ‖D u v‖
  have hasymp' : Tendsto (fun p : E₁ × E₁ ↦ Dnorm p.1 p.2)
      (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0) := hasymp
  have hD_tend : ∀ x₀ y₀ : E₁, (x₀ ≠ 0 ∨ y₀ ≠ 0) →
      Tendsto (fun n : ℕ ↦ Dnorm (n • x₀) (n • y₀)) atTop (𝓝 0) := fun x₀ y₀ hd ↦ by
    simpa only [zero_add] using tendsto_of_tendsto_comap_prod ρ Dnorm
      (fun n ↦ 0 + n • x₀) (fun n ↦ 0 + n • y₀) hasymp' (hdir x₀ y₀ 0 0 hd)
  obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have h2v : (2 : ℕ) • v ≠ 0 := two_nsmul_ne_zero_of_ne_zero hv
  let z : ℕ → E₁ := fun n ↦ n • v
  have h2z : ∀ n : ℕ, z n + z n = n • ((2 : ℕ) • v) := fun n ↦ by
    dsimp [z]; rw [two_smul, smul_add]
  have hid : ∀ n : ℕ, f 0 =
      D (-z n) (z n) + D (z n) (-z n) - D (z n) (z n) - D (-z n) (-z n) +
      D (z n + z n) 0 + D 0 (-(z n + z n)) - D (z n + z n) (-(z n + z n)) := fun n ↦ by
    dsimp [D]
    have ha1 : -z n + z n = 0 := neg_add_cancel _
    have ha2 : z n + -z n = 0 := add_neg_cancel _
    have ha3 : -z n + -z n = -(z n + z n) := by abel
    have ha4 : z n + z n + -(z n + z n) = 0 := add_neg_cancel _
    rw [ha1, ha2, ha3, ha4, add_zero, zero_add, hg0, hh0]
    abel
  have ht1 : Tendsto (fun n : ℕ ↦ Dnorm (-z n) (z n)) atTop (𝓝 0) := by
    simpa only [smul_neg, z] using hD_tend (-v) v (Or.inr hv)
  have ht2 : Tendsto (fun n : ℕ ↦ Dnorm (z n) (-z n)) atTop (𝓝 0) := by
    simpa only [smul_neg, z] using hD_tend v (-v) (Or.inl hv)
  have ht3 : Tendsto (fun n : ℕ ↦ Dnorm (z n) (z n)) atTop (𝓝 0) :=
    hD_tend v v (Or.inl hv)
  have ht4 : Tendsto (fun n : ℕ ↦ Dnorm (-z n) (-z n)) atTop (𝓝 0) := by
    simpa only [smul_neg, z] using hD_tend (-v) (-v) (Or.inl (neg_ne_zero.mpr hv))
  have ht5 : Tendsto (fun n : ℕ ↦ Dnorm (z n + z n) 0) atTop (𝓝 0) := by
    simpa only [smul_zero, h2z] using hD_tend ((2 : ℕ) • v) 0 (Or.inl h2v)
  have ht6 : Tendsto (fun n : ℕ ↦ Dnorm 0 (-(z n + z n))) atTop (𝓝 0) := by
    simpa only [smul_zero, smul_neg, h2z] using
      hD_tend 0 (-((2 : ℕ) • v)) (Or.inr (neg_ne_zero.mpr h2v))
  have ht7 : Tendsto (fun n : ℕ ↦ Dnorm (z n + z n) (-(z n + z n))) atTop (𝓝 0) := by
    simpa only [smul_neg, h2z] using hD_tend ((2 : ℕ) • v) (-((2 : ℕ) • v)) (Or.inl h2v)
  have hbound : ∀ n : ℕ, ‖f 0‖ ≤
      Dnorm (-z n) (z n) + Dnorm (z n) (-z n) + Dnorm (z n) (z n) + Dnorm (-z n) (-z n) +
      Dnorm (z n + z n) 0 + Dnorm 0 (-(z n + z n)) + Dnorm (z n + z n) (-(z n + z n)) :=
    fun n ↦ by
      rw [hid n]
      dsimp [Dnorm]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
          le_rfl)) le_rfl)) le_rfl)) le_rfl)
  have htend : Tendsto (fun n : ℕ ↦
      Dnorm (-z n) (z n) + Dnorm (z n) (-z n) + Dnorm (z n) (z n) + Dnorm (-z n) (-z n) +
      Dnorm (z n + z n) 0 + Dnorm 0 (-(z n + z n)) + Dnorm (z n + z n) (-(z n + z n)))
      atTop (𝓝 0) := by
    simpa using (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)

/-- Asymptotic Pexider characterization: on a nontrivial complex normed space `E₁` into a normed
additive commutative group `E₂` (generalizing complex normed space `E₂` in `main.tex`),
functions `f, g, h : E₁ → E₂` with `g 0 = h 0 = 0` satisfy `‖f (x + y) - g x - h y‖ → 0` as
`ρ x y → ∞` for `ρ ∈ asympRadiusSet E₁` if and only if `f (x + y) = g x + h y` for all
`x, y : E₁`. -/
theorem thm_5_7_pexider_asymp_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂]
    {ρ : E₁ → E₁ → ℝ} (hρ : ρ ∈ asympRadiusSet E₁)
    (f g h : E₁ → E₂) (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - g p.1 - h p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0) ↔
      ∀ x y : E₁, f (x + y) = g x + h y := by
  constructor
  · intro hasymp
    have hf0 : f 0 = 0 := pexider_eval_zero_eq_zero hρ hg0 hh0 hasymp
    have hdir := ((mem_asympRadiusSet_iff ρ).mp hρ).2
    let D : E₁ → E₁ → E₂ := fun u v ↦ f (u + v) - g u - h v
    let Dnorm : E₁ → E₁ → ℝ := fun u v ↦ ‖D u v‖
    have hasymp' : Tendsto (fun p : E₁ × E₁ ↦ Dnorm p.1 p.2)
        (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0) := hasymp
    have hD_tend : ∀ a b x₀ y₀ : E₁, (x₀ ≠ 0 ∨ y₀ ≠ 0) →
        Tendsto (fun n : ℕ ↦ Dnorm (a + n • x₀) (b + n • y₀)) atTop (𝓝 0) :=
      fun a b x₀ y₀ hd ↦ tendsto_of_tendsto_comap_prod ρ Dnorm
        (fun n ↦ a + n • x₀) (fun n ↦ b + n • y₀) hasymp' (hdir x₀ y₀ a b hd)
    obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
    let z : ℕ → E₁ := fun n ↦ n • v
    intro x y
    have hid : ∀ n : ℕ, f (x + y) - g x - h y =
        D (x + z n) (y - z n) - D (x + z n) 0 + D x (z n) -
        D 0 (y - z n) + D (-z n) y - D (-z n) (z n) := fun n ↦ by
      dsimp [D]
      have ha1 : (x + z n) + (y - z n) = x + y := by abel
      have ha2 : -z n + y = y - z n := by abel
      have ha3 : -z n + z n = 0 := neg_add_cancel _
      rw [ha1, ha2, ha3, add_zero, zero_add, hg0, hh0, hf0]
      abel
    have ht1 : Tendsto (fun n : ℕ ↦ Dnorm (x + z n) (y - z n)) atTop (𝓝 0) := by
      simpa only [sub_eq_add_neg, smul_neg, z] using hD_tend x y v (-v) (Or.inl hv)
    have ht2 : Tendsto (fun n : ℕ ↦ Dnorm (x + z n) 0) atTop (𝓝 0) := by
      simpa only [smul_zero, add_zero, z] using hD_tend x 0 v 0 (Or.inl hv)
    have ht3 : Tendsto (fun n : ℕ ↦ Dnorm x (z n)) atTop (𝓝 0) := by
      simpa only [smul_zero, add_zero, zero_add, z] using hD_tend x 0 0 v (Or.inr hv)
    have ht4 : Tendsto (fun n : ℕ ↦ Dnorm 0 (y - z n)) atTop (𝓝 0) := by
      simpa only [smul_zero, add_zero, sub_eq_add_neg, smul_neg, z] using
        hD_tend 0 y 0 (-v) (Or.inr (neg_ne_zero.mpr hv))
    have ht5 : Tendsto (fun n : ℕ ↦ Dnorm (-z n) y) atTop (𝓝 0) := by
      simpa only [zero_add, smul_zero, add_zero, smul_neg, z] using
        hD_tend 0 y (-v) 0 (Or.inl (neg_ne_zero.mpr hv))
    have ht6 : Tendsto (fun n : ℕ ↦ Dnorm (-z n) (z n)) atTop (𝓝 0) := by
      simpa only [zero_add, smul_neg, z] using hD_tend 0 0 (-v) v (Or.inr hv)
    have hbound : ∀ n : ℕ, ‖f (x + y) - g x - h y‖ ≤
        Dnorm (x + z n) (y - z n) + Dnorm (x + z n) 0 + Dnorm x (z n) +
        Dnorm 0 (y - z n) + Dnorm (-z n) y + Dnorm (-z n) (z n) := fun n ↦ by
      rw [hid n]
      dsimp [Dnorm]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have htend : Tendsto (fun n : ℕ ↦
        Dnorm (x + z n) (y - z n) + Dnorm (x + z n) 0 + Dnorm x (z n) +
        Dnorm 0 (y - z n) + Dnorm (-z n) y + Dnorm (-z n) (z n)) atTop (𝓝 0) := by
      simpa using ((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6
    have hle0 : ‖f (x + y) - g x - h y‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
    rw [sub_sub] at hle0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  · intro hpex
    have hzero : (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - g p.1 - h p.2‖) = fun _ ↦ (0 : ℝ) := by
      ext p
      rw [hpex p.1 p.2, add_sub_cancel_left, sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds

/-- Asymptotic Pexider decay for normalized `g 0 = h 0 = 0` also forces `f = g = h` and
additivity. -/
theorem thm_5_7_eq_and_additive {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂]
    {ρ : E₁ → E₁ → ℝ} (hρ : ρ ∈ asympRadiusSet E₁)
    (f g h : E₁ → E₂) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hasymp : Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - g p.1 - h p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ρ p.1 p.2) atTop) (𝓝 0)) :
    f = g ∧ g = h ∧ ∀ x y : E₁, f (x + y) = f x + f y := by
  have hpex := (thm_5_7_pexider_asymp_iff hρ f g h hg0 hh0).mp hasymp
  have hfg : f = g := funext fun x ↦ by simpa [add_zero, hh0] using hpex x 0
  have hfh : f = h := funext fun y ↦ by simpa [zero_add, hg0] using hpex 0 y
  refine ⟨hfg, hfg.symm.trans hfh, fun x y ↦ ?_⟩
  simpa [← hfg, ← hfh] using hpex x y

/-- Joung's asymptotic Jensen characterization: for `J : E₁ → E₂` with `J 0 = 0` from a complex
normed space `E₁` into a normed additive commutative group `E₂` (generalizing complex normed
space `E₂` in `main.tex`, and valid whether `E₁` is nontrivial or subsingleton),
`‖2 • J ((2 : ℂ)⁻¹ • (x + y)) - J x - J y‖ → 0` as `‖x‖ + ‖y‖ → ∞` if and only if
`2 • J ((2 : ℂ)⁻¹ • (x + y)) = J x + J y` for all `x, y : E₁`. -/
theorem thm_5_8_joung_jensen_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂]
    (J : E₁ → E₂) (hJ0 : J 0 = 0) :
    Tendsto (fun p : E₁ × E₁ ↦ ‖2 • J ((2 : ℂ)⁻¹ • (p.1 + p.2)) - J p.1 - J p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ‖p.1‖ + ‖p.2‖) atTop) (𝓝 0) ↔
      ∀ x y : E₁, 2 • J ((2 : ℂ)⁻¹ • (x + y)) = J x + J y := by
  rcases subsingleton_or_nontrivial E₁ with hsub | hnt
  · have hjensen : ∀ x y : E₁, 2 • J ((2 : ℂ)⁻¹ • (x + y)) = J x + J y := fun x y ↦ by
      have hx : x = 0 := Subsingleton.elim x 0
      have hy : y = 0 := Subsingleton.elim y 0
      simp [hx, hy, hJ0]
    refine ⟨fun _ ↦ hjensen, fun _ ↦ ?_⟩
    have hzero : (fun p : E₁ × E₁ ↦
        ‖2 • J ((2 : ℂ)⁻¹ • (p.1 + p.2)) - J p.1 - J p.2‖) = fun _ ↦ (0 : ℝ) := by
      ext p
      rw [hjensen p.1 p.2, add_sub_cancel_left, sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds
  · let f : E₁ → E₂ := fun x ↦ 2 • J ((2 : ℂ)⁻¹ • x)
    simpa only [f, asympRho1_apply] using
      thm_5_7_pexider_asymp_iff (rho1_mem_asympRadiusSet (E₁ := E₁)) f J J hJ0 hJ0

end PexiderAsymptoticAndJoung

end Papers.arxiv_1406_1979
