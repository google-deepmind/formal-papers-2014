module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_0142.Norms
public import Papers.arxiv_1406_0142.Influence
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Orthogonal basis for the slice, slice-to-cube lifting, and Johnson scheme idempotents

This module formalizes Sections 3.2 and 4 of Filmus (arXiv:1406.0142v2):

* **Theorem 3.5 (`slice_chiB_basis`, `slice_chiB_norm_eq`, `slice_chiB_norm_estimate`)**:
  For `2k ≤ n`, the harmonic polynomials `{χ_B : B ∈ B_{n,d}, d ≤ k}` restrict to an orthogonal
  basis for functions `slice n k → ℝ`, with squared norm
  `c_B * 2^d * k^{d̲} * (n - k)^{d̲} / n^{(2d)̲} = c_B * (2p(1-p))^d * (1 ± O_p(d^2/n))`.
* **Theorem 3.6 (`slice_cube_lift_expectation`, `slice_cube_lift_norm`)**:
  Lifting a degree-`d` harmonic polynomial from `slice n k` to `{0, 1}^n` under `μ_p` (`p = k/n`)
  preserves expectation exactly and preserves `L^2` norm and variance up to `1 ± O_p(d^2/n)`.
* **Definition 4.1 & Lemma 4.2 (`IsInBoseMesnerAlgebra`, `boseMesner_eigenspace`)**:
  Every matrix in the Bose–Mesner algebra of the `(n, k)` Johnson association scheme acts as a
  scalar on each harmonic level `Y_{n, d}` (`d ≤ k`), so `Y_{n, 0}, …, Y_{n, k}` span its
  eigenspaces.
-/

public section

open MvPolynomial Finset
open scoped Matrix

namespace Papers.arxiv_1406_0142

/-! ## Evaluation and inner product on the `(n, k)` slice -/

/-- Restrict a multilinear polynomial to a function on the `(n, k)` slice. -/
@[expose] noncomputable def evalOnSlice (n k : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (↥(slice n k) → ℝ) where
  toFun P S := aeval (fun i ↦ if i ∈ S.1 then (1 : ℝ) else 0) P
  map_add' P Q := by ext S; simp [map_add]
  map_smul' c P := by ext S; simp [Algebra.smul_def]

@[simp] theorem evalOnSlice_apply (n k : ℕ) (P : MvPolynomial (Fin n) ℝ) (S : ↥(slice n k)) :
    evalOnSlice n k P S = aeval (fun i ↦ if i ∈ S.1 then (1 : ℝ) else 0) P := rfl

/-- Uniform inner product on functions `slice n k → ℝ`. -/
noncomputable def sliceInner (n k : ℕ) (f g : ↥(slice n k) → ℝ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ * ∑ S : ↥(slice n k), f S * g S

theorem sliceInner_evalOnSlice (n k : ℕ) (P Q : MvPolynomial (Fin n) ℝ) :
    sliceInner n k (evalOnSlice n k P) (evalOnSlice n k Q) = sliceExpectation n k (P * Q) := by
  rw [sliceInner, sliceExpectation_apply]
  congr 1
  simp only [evalOnSlice_apply, map_mul]
  exact Finset.sum_coe_sort (slice n k)
    (fun S ↦ aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) P *
      aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) Q)

theorem sliceInner_add_left (n k : ℕ) (f₁ f₂ g : ↥(slice n k) → ℝ) :
    sliceInner n k (f₁ + f₂) g = sliceInner n k f₁ g + sliceInner n k f₂ g := by
  simp only [sliceInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem sliceInner_smul_left (n k : ℕ) (c : ℝ) (f g : ↥(slice n k) → ℝ) :
    sliceInner n k (c • f) g = c * sliceInner n k f g := by
  simp only [sliceInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem sliceInner_symm (n k : ℕ) (f g : ↥(slice n k) → ℝ) :
    sliceInner n k f g = sliceInner n k g f := by
  simp only [sliceInner, mul_comm]

theorem sliceInner_self_nonneg (n k : ℕ) (f : ↥(slice n k) → ℝ) :
    0 ≤ sliceInner n k f f := by
  rw [sliceInner]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ ↦ mul_self_nonneg _)

theorem sliceInner_self_eq_zero {n k : ℕ} (hk : k ≤ n) {f : ↥(slice n k) → ℝ}
    (hf : sliceInner n k f f = 0) : f = 0 := by
  rw [sliceInner] at hf
  have hpos : (0 : ℝ) < (Nat.choose n k : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have hsum : ∑ S : ↥(slice n k), f S * f S = 0 := by nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ mul_self_nonneg _)] at hsum
  ext S
  exact mul_self_eq_zero.mp (hsum S (Finset.mem_univ S))

/-! ## Counting top sets of degree `≤ k` -/

theorem sum_natCard_topSets {n k : ℕ} (hk : 2 * k ≤ n) :
    ∑ d ∈ Finset.range (k + 1), Nat.card {B : Fin d → Fin n // IsTopSet B} = n.choose k := by
  zify
  have hterm : ∀ d ∈ Finset.range (k + 1),
      (Nat.card {B : Fin d → Fin n // IsTopSet B} : ℤ) =
        (n.choose d : ℤ) - if d = 0 then 0 else (n.choose (d - 1) : ℤ) :=
    fun d hd ↦ by
      have hct := card_topSets (n := n) (d := d) (by have := Finset.mem_range.mp hd; omega)
      split_ifs with h0
      · simp only [h0, ↓reduceIte, Nat.cast_zero] at hct ⊢; exact hct
      · simp only [h0, ↓reduceIte] at hct ⊢; exact hct
  rw [Finset.sum_congr rfl hterm]
  clear hterm hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-! ## Theorem 3.5: Orthogonal basis for the `(n, k)` slice -/

/-- Index type for top sets of degree at most `k`. -/
abbrev TopSetIdx (n k : ℕ) := Σ d : Fin (k + 1), {B : Fin d.1 → Fin n // IsTopSet B}

/-- Basis vector on the slice indexed by `TopSetIdx n k`. -/
noncomputable def sliceChiB (n k : ℕ) (idx : TopSetIdx n k) : ↥(slice n k) → ℝ :=
  evalOnSlice n k (chiB idx.2.1)

theorem sliceInner_sliceChiB_self {n k : ℕ} (hk : 2 * k ≤ n) (idx : TopSetIdx n k) :
    sliceInner n k (sliceChiB n k idx) (sliceChiB n k idx) =
      (cB idx.2.1 : ℝ) * (2 : ℝ) ^ idx.1.1 *
        ((k.descFactorial idx.1.1 : ℝ) * ((n - k).descFactorial idx.1.1 : ℝ)) /
        (n.descFactorial (2 * idx.1.1) : ℝ) := by
  rw [sliceChiB, sliceInner_evalOnSlice, ← sq]
  exact sliceExpectation_chiB_sq_norm idx.2.2 (Nat.lt_succ_iff.mp idx.1.2) hk

theorem sliceInner_sliceChiB_self_pos {n k : ℕ} (hk : 2 * k ≤ n) (idx : TopSetIdx n k) :
    0 < sliceInner n k (sliceChiB n k idx) (sliceChiB n k idx) := by
  rw [sliceInner_sliceChiB_self hk idx]
  have hcB : (0 : ℝ) < (cB idx.2.1 : ℝ) :=
    Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB idx.2.2))
  have h1 : (0 : ℝ) < (k.descFactorial idx.1.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp idx.1.2))
  have h2 : (0 : ℝ) < ((n - k).descFactorial idx.1.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := idx.1.2; omega))
  have h3 : (0 : ℝ) < (n.descFactorial (2 * idx.1.1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := idx.1.2; omega))
  positivity

theorem sliceInner_sliceChiB_orthogonal {n k : ℕ} (hk : 2 * k ≤ n)
    {idx₁ idx₂ : TopSetIdx n k} (hne : idx₁ ≠ idx₂) :
    sliceInner n k (sliceChiB n k idx₁) (sliceChiB n k idx₂) = 0 := by
  rw [sliceChiB, sliceChiB, sliceInner_evalOnSlice]
  by_cases hdeg : idx₁.1 = idx₂.1
  · rcases idx₁ with ⟨d₁, B₁, hB₁⟩
    rcases idx₂ with ⟨d₂, B₂, hB₂⟩
    dsimp only at hdeg
    subst hdeg
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (by subst h; rfl)
    exact (isExchangeable_sliceExpectation (by omega)).chiB_orthogonal hB₁ hB₂ hBne
  · have hdeg' : idx₁.1.1 ≠ idx₂.1.1 := fun h ↦ hdeg (Fin.ext h)
    exact (isExchangeable_sliceExpectation (by omega)).chiB_orthogonal_of_ne_deg
      idx₁.2.2 idx₂.2.2 hdeg'

theorem linearIndependent_sliceChiB {n k : ℕ} (hk : 2 * k ≤ n) :
    LinearIndependent ℝ (sliceChiB n k) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hinner : sliceInner n k (∑ j ∈ s, g j • sliceChiB n k j) (sliceChiB n k i) = 0 := by
    rw [hg]
    simp [sliceInner]
  have hsum : sliceInner n k (∑ j ∈ s, g j • sliceChiB n k j) (sliceChiB n k i) =
      g i * sliceInner n k (sliceChiB n k i) (sliceChiB n k i) := by
    have hlin : ∀ t : Finset (TopSetIdx n k),
        sliceInner n k (∑ j ∈ t, g j • sliceChiB n k j) (sliceChiB n k i) =
          ∑ j ∈ t, g j * sliceInner n k (sliceChiB n k j) (sliceChiB n k i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [sliceInner]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceInner_add_left,
          sliceInner_smul_left, ih]
    rw [hlin, Finset.sum_eq_single i]
    · intro j _ hji
      rw [sliceInner_sliceChiB_orthogonal hk hji, mul_zero]
    · intro hi'; exact absurd hi hi'
  rw [hsum] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (sliceInner_sliceChiB_self_pos hk i).ne'

theorem card_topSetIdx {n k : ℕ} (hk : 2 * k ≤ n) :
    Nat.card (TopSetIdx n k) = n.choose k := by
  rw [Nat.card_sigma, ← sum_natCard_topSets hk, ← Fin.sum_univ_eq_sum_range]

/-- **Theorem 3.5 (basis part).** For `2k ≤ n`, `{χ_B : B ∈ B_{n,d}, d ≤ k}` is an orthogonal
basis for the space of functions `slice n k → ℝ`. -/
noncomputable def sliceChiBBasis {n k : ℕ} (hk : 2 * k ≤ n) :
    Module.Basis (TopSetIdx n k) ℝ (↥(slice n k) → ℝ) :=
  letI : Nonempty (TopSetIdx n k) :=
    ⟨⟨⟨0, Nat.zero_lt_succ k⟩, stdTop (show 2 * 0 ≤ n by omega),
      isTopSet_stdTop (show 2 * 0 ≤ n by omega)⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_sliceChiB hk) (by
    have hfin : Module.finrank ℝ (↥(slice n k) → ℝ) = n.choose k := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_slice]
    rw [hfin, ← card_topSetIdx hk, Nat.card_eq_fintype_card])

@[simp] theorem sliceChiBBasis_apply {n k : ℕ} (hk : 2 * k ≤ n) (idx : TopSetIdx n k) :
    sliceChiBBasis hk idx = sliceChiB n k idx := by
  simp [sliceChiBBasis]

/-- Every function on `slice n k` (`2k ≤ n`) is represented by a harmonic multilinear polynomial
of degree at most `k` (via its `sliceChiBBasis` coordinates). -/
theorem slice_harmonic_representation {n k : ℕ} (hk : 2 * k ≤ n) (f : ↥(slice n k) → ℝ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      IsHarmonic P ∧ IsMultilinear P ∧ P.totalDegree ≤ k ∧
      evalOnSlice n k P = f ∧
      P = ∑ idx : TopSetIdx n k, (sliceChiBBasis hk).repr f idx • chiB idx.2.1 := by
  let c := (sliceChiBBasis hk).repr f
  let P : MvPolynomial (Fin n) ℝ := ∑ idx : TopSetIdx n k, c idx • chiB idx.2.1
  refine ⟨P, ?_, ?_, ?_, ?_, rfl⟩
  · have hmem : P ∈ harmonicSubspace n :=
      Submodule.sum_mem (harmonicSubspace n) fun idx _ ↦
        Submodule.smul_mem _ _ (mem_harmonicSubspace.mpr (isHarmonic_chiB idx.2.2).1)
    exact mem_harmonicSubspace.mp hmem
  · have hmem : P ∈ harmonicSubspace n :=
      Submodule.sum_mem (harmonicSubspace n) fun idx _ ↦
        Submodule.smul_mem _ _ (mem_harmonicSubspace.mpr (isHarmonic_chiB idx.2.2).1)
    exact ((isHarmonic_def P).mp (mem_harmonicSubspace.mp hmem)).1
  · refine Finset.sum_induction _ (fun (Q : MvPolynomial (Fin n) ℝ) ↦ Q.totalDegree ≤ k)
      (fun _ _ ha hb ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb))
      (by simp) (fun idx _ ↦ ?_)
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((isHarmonic_chiB idx.2.2).2.totalDegree_le.trans (Nat.lt_succ_iff.mp idx.1.2))
  · rw [map_sum]
    simp_rw [map_smul]
    have h : ∀ idx : TopSetIdx n k, evalOnSlice n k (chiB idx.2.1) = sliceChiBBasis hk idx :=
      fun idx ↦ by rw [sliceChiBBasis_apply]; rfl
    simp_rw [h]
    exact (sliceChiBBasis hk).sum_repr f

/-! ## Theorem 3.5 (norm estimate) & Theorem 3.6 (slice-to-cube lifting) -/

private lemma descFactorial_div_pow_lower (a d : ℕ) (ha : 0 < a) (hd : d ≤ a) :
    (1 - (d : ℝ) ^ 2 / (a : ℝ)) ≤ (a.descFactorial d : ℝ) / (a : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hda : d ≤ a := Nat.le_of_succ_le hd
    have ih' := ih hda
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hfactor_nonneg : 0 ≤ 1 - (d : ℝ) / a := by
      rw [sub_nonneg, div_le_one ha_pos]
      exact_mod_cast hda
    have hdesc : ((a.descFactorial (d + 1) : ℝ) / (a : ℝ) ^ (d + 1)) =
        ((a.descFactorial d : ℝ) / (a : ℝ) ^ d) * (1 - (d : ℝ) / a) := by
      rw [Nat.descFactorial_succ, pow_succ]
      push_cast
      have hcast : ((a - d : ℕ) : ℝ) = (a : ℝ) - d := by rw [Nat.cast_sub hda]
      rw [hcast]
      field_simp
    rw [hdesc]
    have hstep : (1 - (d : ℝ) ^ 2 / a) * (1 - (d : ℝ) / a) ≤
        ((a.descFactorial d : ℝ) / (a : ℝ) ^ d) * (1 - (d : ℝ) / a) :=
      mul_le_mul_of_nonneg_right ih' hfactor_nonneg
    have hbound : 1 - ((d + 1 : ℕ) : ℝ) ^ 2 / a ≤ (1 - (d : ℝ) ^ 2 / a) * (1 - (d : ℝ) / a) := by
      have hnonneg : 0 ≤ (d : ℝ) ^ 2 * d / (a : ℝ) ^ 2 := by positivity
      have h1 : (1 - (d : ℝ) ^ 2 / a) * (1 - (d : ℝ) / a) =
          1 - ((d : ℝ) ^ 2 + d) / a + (d : ℝ) ^ 2 * d / (a : ℝ) ^ 2 := by
        field_simp; ring
      have h2 : (1 - ((d + 1 : ℕ) : ℝ) ^ 2 / a) = 1 - ((d : ℝ) ^ 2 + 2 * d + 1) / a := by
        push_cast; ring_nf
      rw [h1, h2]
      have hle : ((d : ℝ) ^ 2 + d) / a ≤ ((d : ℝ) ^ 2 + 2 * d + 1) / a :=
        div_le_div_of_nonneg_right (by linarith) ha_pos.le
      linarith
    exact hbound.trans hstep

private lemma descFactorial_div_pow_upper (n m : ℕ) (hm : m ≤ n) (hn : 0 < n) :
    (1 - (m : ℝ) ^ 2 / n) ≤ (n.descFactorial m : ℝ) / (n : ℝ) ^ m ∧
      (n.descFactorial m : ℝ) / (n : ℝ) ^ m ≤ 1 := by
  refine ⟨descFactorial_div_pow_lower n m hn hm, ?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.descFactorial_le_pow n m

/-- **Theorem 3.5 (norm estimate).** On `slice n k` (`0 < k`, `2k ≤ n`, `d ≤ k`, `p = k/n`), the
ratio `ratio = ‖χ_B‖²_{slice} / (c_B * (2p(1-p))^d)` satisfies explicit `1 ± O_p(d^2/n)` bounds. -/
theorem slice_chiB_norm_ratio_bounds {n k d : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n) (hd : d ≤ k)
    (h2dn : 4 * d ^ 2 < n) :
    let p : ℝ := (k : ℝ) / n
    let ratio : ℝ :=
      ((2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ)) / (2 * p * (1 - p)) ^ d
    1 - (d : ℝ) ^ 2 / k - (d : ℝ) ^ 2 / (n - k) ≤ ratio ∧
      ratio * (1 - 4 * (d : ℝ) ^ 2 / n) ≤ 1 := by
  intro p ratio
  have hn0 : 0 < n := by omega
  have hnk0 : 0 < n - k := by omega
  have h2d_le : 2 * d ≤ n := by omega
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by
    dsimp only [p]
    rw [div_lt_one (Nat.cast_pos.mpr hn0)]
    exact_mod_cast (by omega : k < n)
  have h2p_pos : 0 < (2 * p * (1 - p)) ^ d := pow_pos (by nlinarith) d
  have hdesc_pos : (0 : ℝ) < n.descFactorial (2 * d) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h2d_le)
  have hratio_eq : ratio =
      (((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
        (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d)) /
        ((n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d)) := by
    dsimp only [ratio, p]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    have h1mp : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
      field_simp
    rw [h1mp]
    have hpow : (2 * ((k : ℝ) / n) * (((n - k : ℕ) : ℝ) / n)) ^ d =
        (2 : ℝ) ^ d * ((k : ℝ) ^ d * ((n - k : ℕ) : ℝ) ^ d) / (n : ℝ) ^ (2 * d) := by
      rw [show 2 * d = d + d by omega, pow_add]
      ring
    rw [hpow]
    field_simp
  have hk_b := descFactorial_div_pow_upper k d hd hk0
  have hnk_b := descFactorial_div_pow_upper (n - k) d (by omega) hnk0
  have hn_b := descFactorial_div_pow_upper n (2 * d) h2d_le hn0
  have hnum_nonneg : 0 ≤ ((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
      (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d) := by positivity
  have hden_pos : 0 < (n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d) := by positivity
  rw [hratio_eq]
  constructor
  · have h1 : 1 - (d : ℝ) ^ 2 / k - (d : ℝ) ^ 2 / (n - k) ≤
        ((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
          (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d) := by
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub (by omega : k ≤ n)]
      have hnk_real_pos : (0 : ℝ) < (n : ℝ) - k := by rw [← hnk_cast]; positivity
      have hnk_b1 : 1 - (d : ℝ) ^ 2 / (n - k) ≤
          ((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d := by
        rw [← hnk_cast]; exact hnk_b.1
      by_cases h1_nn : 0 ≤ 1 - (d : ℝ) ^ 2 / k
      · by_cases h2_nn : 0 ≤ 1 - (d : ℝ) ^ 2 / (n - k)
        · have hprod_le : 1 - (d : ℝ) ^ 2 / k - (d : ℝ) ^ 2 / (n - k) ≤
              (1 - (d : ℝ) ^ 2 / k) * (1 - (d : ℝ) ^ 2 / (n - k)) := by
            have : 0 ≤ ((d : ℝ) ^ 2 / k) * ((d : ℝ) ^ 2 / ((n : ℝ) - k)) := by positivity
            linarith
          exact hprod_le.trans (mul_le_mul hk_b.1 hnk_b1 h2_nn (by positivity))
        · push Not at h2_nn
          have hlhs : 1 - (d : ℝ) ^ 2 / k - (d : ℝ) ^ 2 / (n - k) ≤ 0 := by
            have : 0 ≤ (d : ℝ) ^ 2 / k := by positivity
            linarith
          exact hlhs.trans hnum_nonneg
      · push Not at h1_nn
        have hlhs : 1 - (d : ℝ) ^ 2 / k - (d : ℝ) ^ 2 / (n - k) ≤ 0 := by
          have : 0 ≤ (d : ℝ) ^ 2 / ((n : ℝ) - k) := by positivity
          linarith
        exact hlhs.trans hnum_nonneg
    have h2 : ((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
          (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d) ≤
        (((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
          (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d)) /
          ((n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d)) :=
      le_div_self hnum_nonneg hden_pos hn_b.2
    exact h1.trans h2
  · have hnum_le : ((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
        (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d) ≤ 1 :=
      (mul_le_mul hk_b.2 hnk_b.2 (by positivity) zero_le_one).trans_eq (mul_one 1)
    have h4d : (1 - 4 * (d : ℝ) ^ 2 / n) ≤ (n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d) := by
      have := hn_b.1
      push_cast at this
      have hpow4 : (2 * (d : ℝ)) ^ 2 = 4 * (d : ℝ) ^ 2 := by ring
      rw [hpow4] at this
      exact this
    have h4d_pos : 0 < 1 - 4 * (d : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hn0)]
      exact_mod_cast h2dn
    rw [div_mul_eq_mul_div, div_le_one hden_pos]
    calc
      ((k.descFactorial d : ℝ) / (k : ℝ) ^ d) *
          (((n - k).descFactorial d : ℝ) / ((n - k : ℕ) : ℝ) ^ d) *
          (1 - 4 * (d : ℝ) ^ 2 / n)
        ≤ 1 * (1 - 4 * (d : ℝ) ^ 2 / n) := mul_le_mul_of_nonneg_right hnum_le h4d_pos.le
      _ ≤ (n.descFactorial (2 * d) : ℝ) / (n : ℝ) ^ (2 * d) := by linarith

/-- **Theorem 3.6 (expectation part).** Lifting a harmonic polynomial `P` from `slice n k` to
`{0, 1}^n` under `μ_p` (`p = k/n`) preserves expectation exactly. -/
theorem slice_cube_lift_expectation {n k : ℕ} (hk : k ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubspace n) :
    bernoulliExpectation n ((k : ℝ) / n) P = sliceExpectation n k P := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have hk1 : (k : ℝ) / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast hk
  rw [(isExchangeable_bernoulliExpectation n hk0 hk1).expectation_eq_youngFourierCoeff_empty hP,
    (isExchangeable_sliceExpectation hk).expectation_eq_youngFourierCoeff_empty hP]

/-- **Theorem 3.6 (norm and variance part).** Lifting a degree-`≤ d₀` harmonic polynomial `P`
from `slice n k` to `{0, 1}^n` under `μ_p` (`p = k/n`) preserves `L^2` norm and variance
within `1 ± O_p(d₀^2/n)`. -/
theorem slice_cube_lift_norm_and_variance {n k d₀ : ℕ} (hk0 : 0 < k) (hk : 2 * k ≤ n)
    (hd₀ : d₀ ≤ k) (h4dn : 4 * d₀ ^ 2 < n)
    (c : TopSetIdx n d₀ → ℝ) :
    let P : MvPolynomial (Fin n) ℝ := ∑ idx : TopSetIdx n d₀, c idx • chiB idx.2.1
    let p : ℝ := (k : ℝ) / n
    ((1 - (d₀ : ℝ) ^ 2 / k - (d₀ : ℝ) ^ 2 / (n - k)) * bernoulliExpectation n p (P ^ 2) ≤
        sliceExpectation n k (P ^ 2) ∧
      sliceExpectation n k (P ^ 2) * (1 - 4 * (d₀ : ℝ) ^ 2 / n) ≤
        bernoulliExpectation n p (P ^ 2)) ∧
    ((1 - (d₀ : ℝ) ^ 2 / k - (d₀ : ℝ) ^ 2 / (n - k)) *
        (bernoulliExpectation n p (P ^ 2) - (bernoulliExpectation n p P) ^ 2) ≤
        sliceExpectation n k (P ^ 2) - (sliceExpectation n k P) ^ 2 ∧
      (sliceExpectation n k (P ^ 2) - (sliceExpectation n k P) ^ 2) *
        (1 - 4 * (d₀ : ℝ) ^ 2 / n) ≤
        bernoulliExpectation n p (P ^ 2) - (bernoulliExpectation n p P) ^ 2) := by
  intro P p
  have hk_le : k ≤ n := by omega
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hk_le
  have hP_mem : P ∈ harmonicSubspace n :=
    Submodule.sum_mem (harmonicSubspace n) fun idx _ ↦
      Submodule.smul_mem _ _ (mem_harmonicSubspace.mpr (isHarmonic_chiB idx.2.2).1)
  have hP_deg : P.totalDegree ≤ d₀ := by
    refine Finset.sum_induction _ (fun (Q : MvPolynomial (Fin n) ℝ) ↦ Q.totalDegree ≤ d₀)
      (fun _ _ ha hb ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb))
      (by simp) (fun idx _ ↦ ?_)
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((isHarmonic_chiB idx.2.2).2.totalDegree_le.trans (Nat.lt_succ_iff.mp idx.1.2))
  have hdeg_zero : ∀ {d : ℕ} (hd : 2 * d ≤ n) {B : Fin d → Fin n} (hB : IsTopSet B),
      d₀ < d → youngFourierCoeff P ⟨B, hB⟩ = 0 := by
    intro d hd B hB hdgt
    have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr (by omega))
    have hp_lt : p < 1 := by
      dsimp only [p]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (by omega : k < n)
    have hEbern := isExchangeable_bernoulliExpectation n hp0 hp1
    have hpos : 0 < bernoulliExpectation n p ((chiB B) ^ 2) := by
      rw [bernoulliExpectation_chiB_sq hB p]
      have hcB : (0 : ℝ) < (cB B : ℝ) :=
        Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB hB))
      have h2p : 0 < (2 * p * (1 - p)) ^ d := pow_pos (by nlinarith) d
      positivity
    have hcoeff : ∀ idx : TopSetIdx n d₀,
        youngFourierCoeff (chiB idx.2.1) ⟨B, hB⟩ = 0 := fun idx ↦ by
      have hne : idx.1.1 ≠ d := by have := idx.1.2; omega
      have hc_orth := hEbern.chiB_orthogonal_of_ne_deg idx.2.2 hB hne
      have hmul := hEbern.mul_chiB_eq
        (mem_harmonicSubspace.mpr (isHarmonic_chiB idx.2.2).1) ⟨B, hB⟩ hd
      rw [hc_orth] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_right hpos.ne'
    have hlin : youngFourierCoeff P ⟨B, hB⟩ =
        ∑ idx : TopSetIdx n d₀, c idx * youngFourierCoeff (chiB idx.2.1) ⟨B, hB⟩ := by
      have hPmul := hEbern.mul_chiB_eq hP_mem ⟨B, hB⟩ hd
      have hsum : bernoulliExpectation n p (P * chiB B) =
          (∑ idx : TopSetIdx n d₀, c idx * youngFourierCoeff (chiB idx.2.1) ⟨B, hB⟩) *
            bernoulliExpectation n p ((chiB B) ^ 2) := by
        dsimp only [P]
        rw [Finset.sum_mul, map_sum]
        simp_rw [smul_mul_assoc, map_smul, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have h1 := hEbern.mul_chiB_eq
          (mem_harmonicSubspace.mpr (isHarmonic_chiB idx.2.2).1) ⟨B, hB⟩ hd
        rw [h1]; ring
      rw [hsum] at hPmul
      exact mul_right_cancel₀ hpos.ne' hPmul.symm
    rw [hlin]
    exact Finset.sum_eq_zero fun idx _ ↦ by rw [hcoeff idx, mul_zero]
  have hE_bern := (isExchangeable_bernoulliExpectation n hp0 hp1).norm_sq_eq_sum_youngFourierCoeff
    hP_mem
  have hE_slice := (isExchangeable_sliceExpectation hk_le).norm_sq_eq_sum_youngFourierCoeff hP_mem
  have hV_bern := (isExchangeable_bernoulliExpectation n hp0 hp1).variance_eq_sum_youngFourierCoeff
    hP_mem
  have hV_slice := (isExchangeable_sliceExpectation hk_le).variance_eq_sum_youngFourierCoeff hP_mem
  have hterm_bounds : ∀ d : ℕ, (hd : d ∈ Finset.range (n / 2 + 1)) →
      let hd_le : 2 * d ≤ n := by have := Finset.mem_range.mp hd; omega
      let coeffSum : ℝ := ∑ B : {B : Fin d → Fin n // IsTopSet B},
        (youngFourierCoeff P B) ^ 2 * (cB B.1 : ℝ)
      (1 - (d₀ : ℝ) ^ 2 / k - (d₀ : ℝ) ^ 2 / (n - k)) *
          (coeffSum * bernoulliExpectation n p ((chiB (stdTop hd_le)) ^ 2)) ≤
        coeffSum * sliceExpectation n k ((chiB (stdTop hd_le)) ^ 2) ∧
      (coeffSum * sliceExpectation n k ((chiB (stdTop hd_le)) ^ 2)) *
          (1 - 4 * (d₀ : ℝ) ^ 2 / n) ≤
        coeffSum * bernoulliExpectation n p ((chiB (stdTop hd_le)) ^ 2) := by
    intro d hd hd_le coeffSum
    by_cases hd_gt : d₀ < d
    · have hcz : coeffSum = 0 := Finset.sum_eq_zero fun B _ ↦ by
        simp [hdeg_zero hd_le B.2 hd_gt]
      simp [hcz]
    · have hdd₀ : d ≤ d₀ := Nat.le_of_not_lt hd_gt
      have hdk : d ≤ k := hdd₀.trans hd₀
      have h4dn_d : 4 * d ^ 2 < n := lt_of_le_of_lt (by nlinarith) h4dn
      have hbounds := slice_chiB_norm_ratio_bounds hk0 hk hdk h4dn_d
      have hbern : bernoulliExpectation n p ((chiB (stdTop hd_le)) ^ 2) =
          (2 * p * (1 - p)) ^ d := by
        rw [bernoulliExpectation_chiB_sq (isTopSet_stdTop hd_le) p, cB_stdTop]
        simp
      have hslice : sliceExpectation n k ((chiB (stdTop hd_le)) ^ 2) =
          (2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
            (n.descFactorial (2 * d) : ℝ) :=
        sliceExpectation_stdTop_sq hdk hk
      have hc_nn : 0 ≤ coeffSum := Finset.sum_nonneg fun B _ ↦ by
        have hcB_nn : (0 : ℝ) ≤ cB B.1 :=
          Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
        positivity
      have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr (by omega))
      have hp_lt : p < 1 := by
        dsimp only [p]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : k < n)
      have h2p_pos : 0 < (2 * p * (1 - p)) ^ d := pow_pos (by nlinarith) d
      have hy_nn : 0 ≤ coeffSum * (2 * p * (1 - p)) ^ d := mul_nonneg hc_nn h2p_pos.le
      have hd_mono_k : (d : ℝ) ^ 2 / k ≤ (d₀ : ℝ) ^ 2 / k := by
        gcongr
      have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
        have : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
        linarith
      have hd_mono_nk : (d : ℝ) ^ 2 / ((n : ℝ) - k) ≤ (d₀ : ℝ) ^ 2 / ((n : ℝ) - k) := by
        gcongr
      have hd_mono_n : 4 * (d : ℝ) ^ 2 / n ≤ 4 * (d₀ : ℝ) ^ 2 / n := by
        gcongr
      rw [hbern, hslice]
      constructor
      · calc
          (1 - (d₀ : ℝ) ^ 2 / k - (d₀ : ℝ) ^ 2 / (n - k)) *
              (coeffSum * (2 * p * (1 - p)) ^ d)
            ≤ (1 - (d : ℝ) ^ 2 / k - (d : ℝ) ^ 2 / (n - k)) *
                (coeffSum * (2 * p * (1 - p)) ^ d) :=
              mul_le_mul_of_nonneg_right (by linarith) hy_nn
          _ ≤ ((((2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
                (n.descFactorial (2 * d) : ℝ)) / (2 * p * (1 - p)) ^ d) *
                (coeffSum * (2 * p * (1 - p)) ^ d)) :=
              mul_le_mul_of_nonneg_right hbounds.1 hy_nn
          _ = coeffSum * ((2 : ℝ) ^ d *
                ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
                (n.descFactorial (2 * d) : ℝ)) := by
              have hne : (2 * p * (1 - p)) ^ d ≠ 0 := h2p_pos.ne'
              field_simp
      · have hslice_nn : 0 ≤ coeffSum *
            ((2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
              (n.descFactorial (2 * d) : ℝ)) := by
          have : 0 ≤ (2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
              (n.descFactorial (2 * d) : ℝ) := by positivity
          exact mul_nonneg hc_nn this
        calc
          (coeffSum * ((2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
              (n.descFactorial (2 * d) : ℝ))) * (1 - 4 * (d₀ : ℝ) ^ 2 / n)
            ≤ (coeffSum * ((2 : ℝ) ^ d *
                ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
                (n.descFactorial (2 * d) : ℝ))) * (1 - 4 * (d : ℝ) ^ 2 / n) :=
              mul_le_mul_of_nonneg_left (by linarith) hslice_nn
          _ = ((((2 : ℝ) ^ d * ((k.descFactorial d : ℝ) * ((n - k).descFactorial d : ℝ)) /
                (n.descFactorial (2 * d) : ℝ)) / (2 * p * (1 - p)) ^ d) *
                (1 - 4 * (d : ℝ) ^ 2 / n)) * (coeffSum * (2 * p * (1 - p)) ^ d) := by
              have hne : (2 * p * (1 - p)) ^ d ≠ 0 := h2p_pos.ne'
              field_simp
          _ ≤ 1 * (coeffSum * (2 * p * (1 - p)) ^ d) :=
              mul_le_mul_of_nonneg_right hbounds.2 hy_nn
          _ = coeffSum * (2 * p * (1 - p)) ^ d := one_mul _
  constructor
  · rw [hE_bern, hE_slice, Finset.mul_sum, Finset.sum_mul]
    exact ⟨Finset.sum_le_sum fun d _ ↦ (hterm_bounds d.1 (Finset.mem_range.mpr d.2)).1,
      Finset.sum_le_sum fun d _ ↦ (hterm_bounds d.1 (Finset.mem_range.mpr d.2)).2⟩
  · have hvar_eq : ∀ {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}, IsExchangeable E →
        E (P ^ 2) - (E P) ^ 2 = E ((P - C (E P)) ^ 2) := by
      intro E hE
      have hsub : (P - C (E P)) ^ 2 = P ^ 2 - (2 * E P) • P + (E P ^ 2) • 1 := by
        rw [sub_sq]
        have h1 : (2 : MvPolynomial (Fin n) ℝ) * P * C (E P) = (2 * E P) • P := by
          rw [C_eq_smul_one, mul_smul_comm, mul_one, mul_comm (2 : MvPolynomial (Fin n) ℝ),
            mul_comm P, two_mul, ← two_smul ℝ, smul_smul, mul_comm]
        have h2 : C (E P) ^ 2 = (E P ^ 2) • (1 : MvPolynomial (Fin n) ℝ) := by
          rw [← map_pow, C_eq_smul_one]
        rw [h1, h2]
      rw [hsub, map_add, map_sub, map_smul, map_smul, hE.map_one, smul_eq_mul, smul_eq_mul]
      ring
    rw [hvar_eq (isExchangeable_bernoulliExpectation n hp0 hp1),
      hvar_eq (isExchangeable_sliceExpectation hk_le), hV_bern, hV_slice,
      Finset.mul_sum, Finset.sum_mul]
    refine ⟨Finset.sum_le_sum fun d _ ↦ ?_, Finset.sum_le_sum fun d _ ↦ ?_⟩
    · split_ifs with h0
      · simp
      · exact (hterm_bounds d.1 (Finset.mem_range.mpr d.2)).1
    · split_ifs with h0
      · simp
      · exact (hterm_bounds d.1 (Finset.mem_range.mpr d.2)).2

/-! ## Section 4: Johnson association scheme & Bose–Mesner eigenspaces (Lemma 4.2) -/

/-- **Definition 4.1.** A square matrix `M` indexed by `slice n k` belongs to the Bose–Mesner
algebra of the `(n, k)` Johnson association scheme if `M S T` depends only on `|(S ∩ T)|`. -/
def IsInBoseMesnerAlgebra {n k : ℕ}
    (M : Matrix (↥(slice n k)) (↥(slice n k)) ℝ) : Prop :=
  ∃ φ : ℕ → ℝ, ∀ S T : ↥(slice n k), M S T = φ (S.1 ∩ T.1).card

/-- Permutation action of `S_n` on functions `slice n k → ℝ`. -/
noncomputable def slicePermOp (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    (↥(slice n k) → ℝ) →ₗ[ℝ] (↥(slice n k) → ℝ) where
  toFun f S := f ⟨S.1.map π.symm.toEmbedding, by simp [mem_slice.mp S.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalOnSlice_rename (n k : ℕ) (π : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ) :
    evalOnSlice n k (rename π P) = slicePermOp n k π (evalOnSlice n k P) := by
  ext S
  simp only [evalOnSlice_apply, slicePermOp, LinearMap.coe_mk, AddHom.coe_mk, aeval_rename]
  congr 1
  ext i
  simp

/-- Symmetrized transposition operator on `slice n k → ℝ`: `∑_{i < j} f^{(i j)}`. -/
noncomputable def sliceTranspositionOp (n k : ℕ) :
    (↥(slice n k) → ℝ) →ₗ[ℝ] (↥(slice n k) → ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then slicePermOp n k (Equiv.swap i j) else 0

theorem sliceTranspositionOp_evalOnSlice (n k : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    sliceTranspositionOp n k (evalOnSlice n k P) = evalOnSlice n k (transpositionOp P) := by
  simp only [sliceTranspositionOp, transpositionOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact (evalOnSlice_rename n k (Equiv.swap i j) P).symm
  · simp

theorem sliceTranspositionOp_sliceChiB {n k d : ℕ} (hd : d ≤ k) (_hk : 2 * k ≤ n)
    {B : Fin d → Fin n} (hB : IsTopSet B) :
    sliceTranspositionOp n k (sliceChiB n k ⟨⟨d, Nat.lt_succ_of_le hd⟩, B, hB⟩) =
      (((n.choose 2 : ℤ) - d * (n + 1 - d)) : ℝ) •
        sliceChiB n k ⟨⟨d, Nat.lt_succ_of_le hd⟩, B, hB⟩ := by
  rw [sliceChiB, sliceTranspositionOp_evalOnSlice]
  rw [transpositionOp_of_isHarmonic (mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB hB)),
    map_smul]

/-- The matrix representing `sliceTranspositionOp n k`:
`(S, S)` has entry `k.choose 2 + (n - k).choose 2`, `(S, T)` with `|S ∩ T| = k - 1` has `1`,
and all other entries are `0`. -/
noncomputable def sliceTranspositionMat (n k : ℕ) :
    Matrix (↥(slice n k)) (↥(slice n k)) ℝ :=
  Matrix.of fun S T ↦
    if S = T then (k.choose 2 + (n - k).choose 2 : ℝ)
    else if (S.1 ∩ T.1).card = k - 1 then 1 else 0

theorem isInBoseMesnerAlgebra_sliceTranspositionMat (n k : ℕ) :
    IsInBoseMesnerAlgebra (sliceTranspositionMat n k) := by
  refine ⟨fun r ↦ if r = k then (k.choose 2 + (n - k).choose 2 : ℝ)
    else if r = k - 1 then 1 else 0, fun S T ↦ ?_⟩
  simp only [sliceTranspositionMat, Matrix.of_apply]
  by_cases hST : S = T
  · subst hST
    simp [mem_slice.mp S.2]
  · have hne_card : (S.1 ∩ T.1).card ≠ k := by
      intro hcard
      apply hST
      apply Subtype.ext
      have hS_eq : S.1 ∩ T.1 = S.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, mem_slice.mp S.2])
      have hT_eq : S.1 ∩ T.1 = T.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, mem_slice.mp T.2])
      exact hS_eq.symm.trans hT_eq
    simp [hST, hne_card]

theorem toLin'_sliceTranspositionMat (n k : ℕ) :
    Matrix.toLin' (sliceTranspositionMat n k) = sliceTranspositionOp n k := by
  refine LinearMap.ext fun f ↦ funext fun S ↦ ?_
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, sliceTranspositionMat, Matrix.of_apply]
  -- Group pairs `i < j` into: (1) fixing S, (2) moving S to T with `|S ∩ T| = k - 1`.
  have hS_card : S.1.card = k := mem_slice.mp S.2
  have hSc_card : (Finset.univ \ S.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS_card]
  -- Count pairs `i < j` fixing `S`:
  let pairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2
  have hsum_pairs :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then f ⟨S.1.map (Equiv.swap i j).symm.toEmbedding,
          by simp [mem_slice.mp S.2]⟩ else 0) =
      ∑ p ∈ pairs, f ⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
        by simp [mem_slice.mp S.2]⟩ := by
    rw [← Finset.sum_product']
    refine (Finset.sum_filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
      (fun p ↦ f ⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
        by simp [mem_slice.mp S.2]⟩)).symm
  have hrhs : sliceTranspositionOp n k f S =
      ∑ p ∈ pairs, f ⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
        by simp [mem_slice.mp S.2]⟩ := by
    rw [sliceTranspositionOp]
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    trans ∑ i : Fin n, ∑ j : Fin n,
        if i < j then f ⟨S.1.map (Equiv.swap i j).symm.toEmbedding,
          by simp [mem_slice.mp S.2]⟩ else 0
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [slicePermOp]
    · exact hsum_pairs
  rw [hrhs]
  have hswap_self : ∀ p ∈ pairs,
      (⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
        by simp [mem_slice.mp S.2]⟩ : ↥(slice n k)) = S ↔
        (p.1 ∈ S.1 ∧ p.2 ∈ S.1) ∨ (p.1 ∉ S.1 ∧ p.2 ∉ S.1) := by
    intro ⟨i, j⟩ hp
    have hij : i < j := (Finset.mem_filter.mp hp).2
    rw [Subtype.ext_iff]
    constructor
    · intro h
      dsimp only at h
      by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1
      · exact Or.inl ⟨hi, hj⟩
      · exfalso
        have hmem : j ∈ S.1.map (Equiv.swap i j).symm.toEmbedding := by
          rw [Finset.mem_map]
          exact ⟨i, hi, by simp⟩
        rw [h] at hmem
        exact hj hmem
      · exfalso
        have hmem : i ∈ S.1.map (Equiv.swap i j).symm.toEmbedding := by
          rw [Finset.mem_map]
          exact ⟨j, hj, by simp⟩
        rw [h] at hmem
        exact hi hmem
      · exact Or.inr ⟨hi, hj⟩
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> ext x <;>
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_swap]
      · constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases h1 : y = i
          · subst h1; simpa
          · by_cases h2 : y = j
            · subst h2; simpa
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro hx
          refine ⟨Equiv.swap i j x, ?_, by simp⟩
          by_cases h1 : x = i
          · subst h1; simpa
          · by_cases h2 : x = j
            · subst h2; simpa
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases h1 : y = i
          · subst h1; exact absurd hy hi
          · by_cases h2 : y = j
            · subst h2; exact absurd hy hj
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro hx
          refine ⟨x, hx, ?_⟩
          have h1 : x ≠ i := fun h ↦ hi (h ▸ hx)
          have h2 : x ≠ j := fun h ↦ hj (h ▸ hx)
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- Actually, compute directly via fiberwise sum over `T : ↥(slice n k)`!
  have hfiber :
      (∑ p ∈ pairs, f ⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
        by simp [mem_slice.mp S.2]⟩) =
      ∑ T : ↥(slice n k),
        ((pairs.filter fun p ↦
          (⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
            by simp [mem_slice.mp S.2]⟩ : ↥(slice n k)) = T).card : ℝ) * f T := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := pairs) (t := (Finset.univ : Finset (↥(slice n k))))
      (g := fun p ↦ (⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
        by simp [mem_slice.mp S.2]⟩ : ↥(slice n k)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hfilt : (pairs.filter fun p ↦
        (⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
          by simp [mem_slice.mp S.2]⟩ : ↥(slice n k)) = S) =
        (pairs.filter fun p ↦ p.1 ∈ S.1 ∧ p.2 ∈ S.1) ∪
          (pairs.filter fun p ↦ p.1 ∉ S.1 ∧ p.2 ∉ S.1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, heq⟩
        rcases (hswap_self p hp).mp heq with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
      · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, (hswap_self p hp).mpr (by tauto)⟩
    rw [hfilt, Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2.1)]
    have hcard_in : ∀ (A : Finset (Fin n)),
        (pairs.filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A).card = A.card.choose 2 := by
      intro A
      rw [← Finset.card_powersetCard 2 A]
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        rw [Finset.mem_filter] at hp
        have hij : i < j := (Finset.mem_filter.mp hp.1).2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hij.ne⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp.2.1
        · rw [Finset.mem_singleton.mp hx']; exact hp.2.2
      · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
        have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hm1 : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
        have hm2 : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
        have hm3 : i₂ ∈ ({i₁, j₁} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self i₂ {j₂}
        rcases Finset.mem_insert.mp hm1 with rfl | h1 <;>
          rcases Finset.mem_insert.mp hm2 with h2 | h2
        · exfalso; rw [h2] at hij₁; exact lt_irrefl _ hij₁
        · rw [Finset.mem_singleton.mp h2]
        · exfalso
          have hlt : j₂ < i₂ := by rw [← Finset.mem_singleton.mp h1, ← h2]; exact hij₁
          exact lt_irrefl _ (lt_trans hij₂ hlt)
        · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hij₁
          exact absurd hij₁ (lt_irrefl _)
      · intro u hu
        rw [Finset.mem_powersetCard] at hu
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hu.2
        have ha : a ∈ A := hu.1 (Finset.mem_insert_self a {b})
        have hb : b ∈ A := hu.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ha, hb⟩, rfl⟩
        · exact ⟨(b, a),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hb, ha⟩,
            Finset.pair_comm b a⟩
    have h1 := hcard_in S.1
    have h2 := hcard_in (Finset.univ \ S.1)
    have hfilt2 : (pairs.filter fun p ↦ p.1 ∉ S.1 ∧ p.2 ∉ S.1) =
        pairs.filter fun p ↦ p.1 ∈ Finset.univ \ S.1 ∧ p.2 ∈ Finset.univ \ S.1 := by
      ext p; simp [Finset.mem_sdiff]
    rw [hfilt2, h1, h2, hS_card, hSc_card]
    push_cast; rfl
  · simp only [hST, ↓reduceIte]
    by_cases hcard : (S.1 ∩ T.1).card = k - 1
    · simp only [hcard, ↓reduceIte]
      have hS_sdiff : (S.1 \ T.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter S.1 T.1
        rw [hS_card, hcard] at this
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp hS_card
          have hT0 : T.1 = ∅ := Finset.card_eq_zero.mp (mem_slice.mp T.2)
          exact hST (Subtype.ext (hS0.trans hT0.symm))
        omega
      have hT_sdiff : (T.1 \ S.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter T.1 S.1
        rw [Finset.inter_comm, mem_slice.mp T.2, hcard] at this
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          exact hST (Subtype.ext ((Finset.card_eq_zero.mp hS_card).trans
            (Finset.card_eq_zero.mp (mem_slice.mp T.2)).symm))
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS_sdiff
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hT_sdiff
      have haS : a ∈ S.1 := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
      have haT : a ∉ T.1 := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
      have hbT : b ∈ T.1 := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).1
      have hbS : b ∉ S.1 := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).2
      have hab : a ≠ b := fun h ↦ hbS (h ▸ haS)
      have hfilt_eq : (pairs.filter fun p ↦
          (⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
            by simp [mem_slice.mp S.2]⟩ : ↥(slice n k)) = T) =
          {if a < b then (a, b) else (b, a)} := by
        have hS_inter : S.1 \ {a} = S.1 ∩ T.1 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
          constructor
          · rintro ⟨hxS, hxa⟩
            refine ⟨hxS, ?_⟩
            by_contra hxT
            have : x ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
            rw [ha, Finset.mem_singleton] at this
            exact hxa this
          · rintro ⟨hxS, hxT⟩
            exact ⟨hxS, fun h ↦ haT (h ▸ hxT)⟩
        have hT_inter : T.1 \ {b} = S.1 ∩ T.1 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
          constructor
          · rintro ⟨hxT, hxb⟩
            refine ⟨?_, hxT⟩
            by_contra hxS
            have : x ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
            rw [hb, Finset.mem_singleton] at this
            exact hxb this
          · rintro ⟨hxS, hxT⟩
            exact ⟨hxT, fun h ↦ hbS (h ▸ hxS)⟩
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
        constructor
        · rintro ⟨hp, heq⟩
          have hij : i < j := (Finset.mem_filter.mp hp).2
          have hne_ST : ¬((i ∈ S.1 ∧ j ∈ S.1) ∨ (i ∉ S.1 ∧ j ∉ S.1)) := by
            intro h
            exact hST ((hswap_self (i, j) hp).mpr h ▸ Subtype.ext heq)
          by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1
          · exact absurd (Or.inl ⟨hi, hj⟩) hne_ST
          · have hiT : i ∉ T.1 := by
              rw [← heq, Finset.mem_map]
              rintro ⟨x, hx, hxi⟩
              simp only [Equiv.coe_toEmbedding, Equiv.symm_swap] at hxi
              have : x = j := by
                by_cases h1 : x = i
                · subst h1; simp at hxi; exact absurd hxi.symm hij.ne
                · by_cases h2 : x = j
                  · exact h2
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hxi; exact absurd hxi h1
              exact hj (this ▸ hx)
            have hjT : j ∈ T.1 := by
              rw [← heq, Finset.mem_map]
              exact ⟨i, hi, by simp⟩
            have hia : i = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hi, hiT⟩)
            have hjb : j = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hjT, hj⟩)
            subst hia hjb
            simp [hij]
          · have hiT : i ∈ T.1 := by
              rw [← heq, Finset.mem_map]
              exact ⟨j, hj, by simp⟩
            have hjT : j ∉ T.1 := by
              rw [← heq, Finset.mem_map]
              rintro ⟨x, hx, hxj⟩
              simp only [Equiv.coe_toEmbedding, Equiv.symm_swap] at hxj
              have : x = i := by
                by_cases h1 : x = i
                · exact h1
                · by_cases h2 : x = j
                  · subst h2; simp only [Equiv.swap_apply_right] at hxj; exact absurd hxj hij.ne
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hxj; exact absurd hxj h2
              exact hi (this ▸ hx)
            have hja : j = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hj, hjT⟩)
            have hib : i = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hiT, hi⟩)
            subst hja hib
            simp [not_lt.mpr hij.le]
          · exact absurd (Or.inr ⟨hi, hj⟩) hne_ST
        · intro hij_eq
          have hpair : (i, j) ∈ pairs := by
            rw [hij_eq]
            split_ifs with hlt
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩
          refine ⟨hpair, ?_⟩
          have hswap_eq : Equiv.swap i j = Equiv.swap a b := by
            split_ifs at hij_eq with hlt
            · rcases Prod.ext_iff.mp hij_eq with ⟨rfl, rfl⟩; rfl
            · rcases Prod.ext_iff.mp hij_eq with ⟨rfl, rfl⟩; exact Equiv.swap_comm _ _
          rw [hswap_eq]
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_swap]
          constructor
          · rintro ⟨y, hy, rfl⟩
            by_cases hya : y = a
            · subst hya; simpa using hbT
            · by_cases hyb : y = b
              · exact absurd (hyb ▸ hy) hbS
              · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
                have hy_int : y ∈ S.1 ∩ T.1 :=
                  hS_inter ▸ Finset.mem_sdiff.mpr ⟨hy, Finset.notMem_singleton.mpr hya⟩
                exact (Finset.mem_inter.mp hy_int).2
          · intro hxT
            by_cases hxb : x = b
            · subst hxb; exact ⟨a, haS, by simp⟩
            · have hx_int : x ∈ S.1 ∩ T.1 :=
                hT_inter ▸ Finset.mem_sdiff.mpr ⟨hxT, Finset.notMem_singleton.mpr hxb⟩
              have hxa : x ≠ a := fun h ↦ haT (h ▸ hxT)
              exact ⟨x, (Finset.mem_inter.mp hx_int).1,
                Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
      rw [hfilt_eq, Finset.card_singleton]; norm_num
    · simp only [hcard, ↓reduceIte]
      have hfilt_empty : (pairs.filter fun p ↦
          (⟨S.1.map (Equiv.swap p.1 p.2).symm.toEmbedding,
            by simp [mem_slice.mp S.2]⟩ : ↥(slice n k)) = T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨i, j⟩ hp heq
        have hij : i < j := (Finset.mem_filter.mp hp).2
        rw [Subtype.ext_iff] at heq
        apply hcard
        have hsub : (S.1.erase i).erase j ⊆ S.1 ∩ T.1 := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          refine Finset.mem_inter.mpr ⟨hx2.2, ?_⟩
          rw [← heq, Finset.mem_map]
          exact ⟨x, hx2.2, by simp [Equiv.swap_apply_of_ne_of_ne hx2.1 hx1.1]⟩
        have hcard_ge : k - 1 ≤ (S.1 ∩ T.1).card := by
          by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1
          · exfalso; exact hST (Subtype.ext ((hswap_self (i, j) hp).mpr (Or.inl ⟨hi, hj⟩) ▸ heq))
          · have : (S.1.erase i).erase j = S.1.erase i :=
              Finset.erase_eq_of_notMem (fun h ↦ hj (Finset.mem_erase.mp h).2)
            rw [this] at hsub
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hi, hS_card] at hc
            exact hc
          · have : S.1.erase i = S.1 := Finset.erase_eq_of_notMem hi
            rw [this] at hsub
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hj, hS_card] at hc
            exact hc
          · exfalso; exact hST (Subtype.ext ((hswap_self (i, j) hp).mpr (Or.inr ⟨hi, hj⟩) ▸ heq))
        have hcard_le : (S.1 ∩ T.1).card ≤ k := by
          calc (S.1 ∩ T.1).card ≤ S.1.card := Finset.card_le_card Finset.inter_subset_left
            _ = k := hS_card
        have hne_k : (S.1 ∩ T.1).card ≠ k := by
          intro hk_eq
          apply hST
          apply Subtype.ext
          have h1 := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_left : S.1 ∩ T.1 ⊆ S.1) (by rw [hk_eq, hS_card])
          have h2 := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_right : S.1 ∩ T.1 ⊆ T.1) (by rw [hk_eq, mem_slice.mp T.2])
          exact h1.symm.trans h2
        omega
      rw [hfilt_empty, Finset.card_empty]; norm_num

/-- The Bose–Mesner algebra as a `Submodule ℝ` of matrices indexed by `slice n k`. -/
noncomputable def boseMesnerSubmodule (n k : ℕ) :
    Submodule ℝ (Matrix (↥(slice n k)) (↥(slice n k)) ℝ) where
  carrier := {M | IsInBoseMesnerAlgebra M}
  add_mem' := by
    rintro A B ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    exact ⟨fun r ↦ φ₁ r + φ₂ r, fun S T ↦ by simp [h₁ S T, h₂ S T]⟩
  zero_mem' := ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c A ⟨φ, h⟩
    exact ⟨fun r ↦ c * φ r, fun S T ↦ by simp [h S T]⟩

theorem one_mem_boseMesnerSubmodule (n k : ℕ) :
    (1 : Matrix (↥(slice n k)) (↥(slice n k)) ℝ) ∈ boseMesnerSubmodule n k := by
  refine ⟨fun r ↦ if r = k then 1 else 0, fun S T ↦ ?_⟩
  simp only [Matrix.one_apply]
  by_cases hST : S = T
  · subst hST; simp [mem_slice.mp S.2]
  · have hne : (S.1 ∩ T.1).card ≠ k := by
      intro hcard
      apply hST
      apply Subtype.ext
      have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S.1 ∩ T.1 ⊆ S.1)
        (by rw [hcard, mem_slice.mp S.2])
      have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S.1 ∩ T.1 ⊆ T.1)
        (by rw [hcard, mem_slice.mp T.2])
      exact h1.symm.trans h2
    simp [hST, hne]

private lemma perm_exists_of_inter_card_eq {n k : ℕ} (S T S' T' : ↥(slice n k))
    (hcard : (S.1 ∩ T.1).card = (S'.1 ∩ T'.1).card) :
    ∃ π : Equiv.Perm (Fin n),
      S.1.map π.toEmbedding = S'.1 ∧ T.1.map π.toEmbedding = T'.1 := by
  have hS : S.1.card = k := mem_slice.mp S.2
  have hT : T.1.card = k := mem_slice.mp T.2
  have hS' : S'.1.card = k := mem_slice.mp S'.2
  have hT' : T'.1.card = k := mem_slice.mp T'.2
  have hST_card : (S.1 \ T.1).card = (S'.1 \ T'.1).card := by
    have h1 := Finset.card_sdiff_add_card_inter S.1 T.1
    have h2 := Finset.card_sdiff_add_card_inter S'.1 T'.1
    omega
  have hTS_card : (T.1 \ S.1).card = (T'.1 \ S'.1).card := by
    have h1 := Finset.card_sdiff_add_card_inter T.1 S.1
    have h2 := Finset.card_sdiff_add_card_inter T'.1 S'.1
    rw [Finset.inter_comm] at h1 h2
    omega
  have hU_card : (S.1 ∪ T.1).card = (S'.1 ∪ T'.1).card := by
    have h1 := Finset.card_union_add_card_inter S.1 T.1
    have h2 := Finset.card_union_add_card_inter S'.1 T'.1
    omega
  have hC_card : (Finset.univ \ (S.1 ∪ T.1)).card = (Finset.univ \ (S'.1 ∪ T'.1)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hU_card]
  let e1 := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard :
    Fintype.card ↥(S.1 ∩ T.1) = Fintype.card ↥(S'.1 ∩ T'.1))
  let e2 := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hST_card :
    Fintype.card ↥(S.1 \ T.1) = Fintype.card ↥(S'.1 \ T'.1))
  let e3 := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hTS_card :
    Fintype.card ↥(T.1 \ S.1) = Fintype.card ↥(T'.1 \ S'.1))
  let e4 := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hC_card :
    Fintype.card ↥(Finset.univ \ (S.1 ∪ T.1)) = Fintype.card ↥(Finset.univ \ (S'.1 ∪ T'.1)))
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦
        if h1 : x ∈ S.1 ∩ T.1 then (e1 ⟨x, h1⟩).1
        else if h2 : x ∈ S.1 \ T.1 then (e2 ⟨x, h2⟩).1
        else if h3 : x ∈ T.1 \ S.1 then (e3 ⟨x, h3⟩).1
        else (e4 ⟨x, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
          simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2 h3
          tauto⟩).1
      invFun := fun y ↦
        if h1 : y ∈ S'.1 ∩ T'.1 then (e1.symm ⟨y, h1⟩).1
        else if h2 : y ∈ S'.1 \ T'.1 then (e2.symm ⟨y, h2⟩).1
        else if h3 : y ∈ T'.1 \ S'.1 then (e3.symm ⟨y, h3⟩).1
        else (e4.symm ⟨y, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
          simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2 h3
          tauto⟩).1
      left_inv := fun x ↦ by
        by_cases h1 : x ∈ S.1 ∩ T.1
        · have h1' := (e1 ⟨x, h1⟩).2; simp [h1, h1']
        · by_cases h2 : x ∈ S.1 \ T.1
          · have h2' := (e2 ⟨x, h2⟩).2
            have hnot1 : (e2 ⟨x, h2⟩).1 ∉ S'.1 ∩ T'.1 := by
              intro h; exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h).2
            simp [h1, h2, hnot1, h2']
          · by_cases h3 : x ∈ T.1 \ S.1
            · have h3' := (e3 ⟨x, h3⟩).2
              have hnot1 : (e3 ⟨x, h3⟩).1 ∉ S'.1 ∩ T'.1 := by
                intro h; exact (Finset.mem_sdiff.mp h3').2 (Finset.mem_inter.mp h).1
              have hnot2 : (e3 ⟨x, h3⟩).1 ∉ S'.1 \ T'.1 := by
                intro h; exact (Finset.mem_sdiff.mp h3').2 (Finset.mem_sdiff.mp h).1
              simp [h1, h2, h3, hnot1, hnot2, h3']
            · have h4' := (e4 ⟨x, by
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
                simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2 h3; tauto⟩).2
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
                not_or] at h4'
              have hn1 : _ ∉ S'.1 ∩ T'.1 := fun h ↦ h4'.1 (Finset.mem_inter.mp h).1
              have hn2 : _ ∉ S'.1 \ T'.1 := fun h ↦ h4'.1 (Finset.mem_sdiff.mp h).1
              have hn3 : _ ∉ T'.1 \ S'.1 := fun h ↦ h4'.2 (Finset.mem_sdiff.mp h).1
              simp [h1, h2, h3, hn1, hn2, hn3]
      right_inv := fun y ↦ by
        by_cases h1 : y ∈ S'.1 ∩ T'.1
        · have h1' := (e1.symm ⟨y, h1⟩).2; simp [h1, h1']
        · by_cases h2 : y ∈ S'.1 \ T'.1
          · have h2' := (e2.symm ⟨y, h2⟩).2
            have hnot1 : (e2.symm ⟨y, h2⟩).1 ∉ S.1 ∩ T.1 := by
              intro h; exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h).2
            simp [h1, h2, hnot1, h2']
          · by_cases h3 : y ∈ T'.1 \ S'.1
            · have h3' := (e3.symm ⟨y, h3⟩).2
              have hnot1 : (e3.symm ⟨y, h3⟩).1 ∉ S.1 ∩ T.1 := by
                intro h; exact (Finset.mem_sdiff.mp h3').2 (Finset.mem_inter.mp h).1
              have hnot2 : (e3.symm ⟨y, h3⟩).1 ∉ S.1 \ T.1 := by
                intro h; exact (Finset.mem_sdiff.mp h3').2 (Finset.mem_sdiff.mp h).1
              simp [h1, h2, h3, hnot1, hnot2, h3']
            · have h4' := (e4.symm ⟨y, by
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
                simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2 h3; tauto⟩).2
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
                not_or] at h4'
              have hn1 : _ ∉ S.1 ∩ T.1 := fun h ↦ h4'.1 (Finset.mem_inter.mp h).1
              have hn2 : _ ∉ S.1 \ T.1 := fun h ↦ h4'.1 (Finset.mem_sdiff.mp h).1
              have hn3 : _ ∉ T.1 \ S.1 := fun h ↦ h4'.2 (Finset.mem_sdiff.mp h).1
              simp [h1, h2, h3, hn1, hn2, hn3] }
  refine ⟨π, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxT : x ∈ T.1
      · have h1 : x ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨hx, hxT⟩
        have hmem := (e1 ⟨x, h1⟩).2
        change π.toFun x ∈ S'.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_inter.mp hmem).1
      · have h1 : x ∉ S.1 ∩ T.1 := fun h ↦ hxT (Finset.mem_inter.mp h).2
        have h2 : x ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
        have hmem := (e2 ⟨x, h2⟩).2
        change π.toFun x ∈ S'.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_sdiff.mp hmem).1
    · intro hy
      refine ⟨π.symm y, ?_, π.apply_symm_apply y⟩
      by_cases hyT : y ∈ T'.1
      · have h1 : y ∈ S'.1 ∩ T'.1 := Finset.mem_inter.mpr ⟨hy, hyT⟩
        have hmem := (e1.symm ⟨y, h1⟩).2
        change π.invFun y ∈ S.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_inter.mp hmem).1
      · have h1 : y ∉ S'.1 ∩ T'.1 := fun h ↦ hyT (Finset.mem_inter.mp h).2
        have h2 : y ∈ S'.1 \ T'.1 := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
        have hmem := (e2.symm ⟨y, h2⟩).2
        change π.invFun y ∈ S.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_sdiff.mp hmem).1
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxS : x ∈ S.1
      · have h1 : x ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨hxS, hx⟩
        have hmem := (e1 ⟨x, h1⟩).2
        change π.toFun x ∈ T'.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_inter.mp hmem).2
      · have h1 : x ∉ S.1 ∩ T.1 := fun h ↦ hxS (Finset.mem_inter.mp h).1
        have h2 : x ∉ S.1 \ T.1 := fun h ↦ hxS (Finset.mem_sdiff.mp h).1
        have h3 : x ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        have hmem := (e3 ⟨x, h3⟩).2
        change π.toFun x ∈ T'.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_sdiff.mp hmem).1
    · intro hy
      refine ⟨π.symm y, ?_, π.apply_symm_apply y⟩
      by_cases hyS : y ∈ S'.1
      · have h1 : y ∈ S'.1 ∩ T'.1 := Finset.mem_inter.mpr ⟨hyS, hy⟩
        have hmem := (e1.symm ⟨y, h1⟩).2
        change π.invFun y ∈ T.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_inter.mp hmem).2
      · have h1 : y ∉ S'.1 ∩ T'.1 := fun h ↦ hyS (Finset.mem_inter.mp h).1
        have h2 : y ∉ S'.1 \ T'.1 := fun h ↦ hyS (Finset.mem_sdiff.mp h).1
        have h3 : y ∈ T'.1 \ S'.1 := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
        have hmem := (e3.symm ⟨y, h3⟩).2
        change π.invFun y ∈ T.1; dsimp only [π]
        split_ifs
        exact (Finset.mem_sdiff.mp hmem).1

theorem mul_mem_boseMesnerSubmodule {n k : ℕ}
    {A B : Matrix (↥(slice n k)) (↥(slice n k)) ℝ}
    (hA : A ∈ boseMesnerSubmodule n k) (hB : B ∈ boseMesnerSubmodule n k) :
    A * B ∈ boseMesnerSubmodule n k := by
  obtain ⟨φ₁, h₁⟩ := hA
  obtain ⟨φ₂, h₂⟩ := hB
  -- Define φ r by picking any pair (S₀, T₀) with |S₀ ∩ T₀| = r, or 0 if none exists.
  classical
  let φ : ℕ → ℝ := fun r ↦
    if h : ∃ p : ↥(slice n k) × ↥(slice n k), (p.1.1 ∩ p.2.1).card = r then
      (A * B) h.choose.1 h.choose.2
    else 0
  refine ⟨φ, fun S T ↦ ?_⟩
  have hex : ∃ p : ↥(slice n k) × ↥(slice n k), (p.1.1 ∩ p.2.1).card = (S.1 ∩ T.1).card :=
    ⟨(S, T), rfl⟩
  dsimp only [φ]
  simp only [hex, ↓reduceDIte]
  obtain ⟨π, hSπ, hTπ⟩ := perm_exists_of_inter_card_eq hex.choose.1 hex.choose.2 S T hex.choose_spec
  simp only [Matrix.mul_apply, h₁, h₂]
  refine Finset.sum_bij (fun U _ ↦ ⟨U.1.map π.symm.toEmbedding, by simp [mem_slice.mp U.2]⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun U₁ _ U₂ _ hU ↦ by
      apply Subtype.ext
      rw [Subtype.ext_iff] at hU
      exact Finset.map_injective π.symm.toEmbedding hU)
    (fun V _ ↦ ⟨⟨V.1.map π.toEmbedding, by simp [mem_slice.mp V.2]⟩, Finset.mem_univ _, by
      apply Subtype.ext; ext x; simp⟩)
    (fun U _ ↦ ?_)
  have hcard1 :
      (S.1 ∩ U.1).card = (hex.choose.1.1 ∩ (U.1.map π.symm.toEmbedding)).card := by
    conv_lhs => rw [← hSπ]
    rw [← Finset.card_map π.symm.toEmbedding, Finset.map_inter]
    refine congrArg Finset.card (by ext x; simp)
  have hcard2 :
      (U.1 ∩ T.1).card = ((U.1.map π.symm.toEmbedding) ∩ hex.choose.2.1).card := by
    conv_lhs => rw [← hTπ]
    rw [← Finset.card_map π.symm.toEmbedding, Finset.map_inter]
    refine congrArg Finset.card (by ext x; simp)
  rw [hcard1, hcard2]

/-- **Lemma 4.2.** For `2k ≤ n`, every matrix `M` in the Bose–Mesner algebra of the `(n, k)`
Johnson association scheme has `Y_{n, 0}, …, Y_{n, k}` as its eigenspaces: for each `d ≤ k`,
there is a scalar `μ` such that `M *ᵥ v = μ • v` for all `v` in the `d`-th harmonic level
`{evalOnSlice n k (chiB B) | B ∈ B_{n, d}}`. -/
theorem boseMesner_eigenspace {n k : ℕ} (hk : 2 * k ≤ n)
    {M : Matrix (↥(slice n k)) (↥(slice n k)) ℝ} (hM : IsInBoseMesnerAlgebra M)
    {d : ℕ} (hd : d ≤ k) :
    ∃ μ : ℝ, ∀ {B : Fin d → Fin n} (_ : IsTopSet B),
      Matrix.toLin' M (evalOnSlice n k (chiB B)) = μ • evalOnSlice n k (chiB B) := by
  let M_T := sliceTranspositionMat n k
  have hMT_mem : M_T ∈ boseMesnerSubmodule n k := isInBoseMesnerAlgebra_sliceTranspositionMat n k
  have hpow_mem : ∀ r : ℕ, M_T ^ r ∈ boseMesnerSubmodule n k := by
    intro r
    induction r with
    | zero => exact one_mem_boseMesnerSubmodule n k
    | succ r ih => rw [pow_succ]; exact mul_mem_boseMesnerSubmodule ih hMT_mem
  let lam : ℕ → ℝ := fun j ↦ (((n.choose 2 : ℤ) - (j : ℤ) * ((n + 1 : ℤ) - j)) : ℝ)
  have hMT_eig : ∀ {j : ℕ} (hj : j ≤ k) {B : Fin j → Fin n} (hB : IsTopSet B) (r : ℕ),
      Matrix.toLin' (M_T ^ r) (evalOnSlice n k (chiB B)) =
        (lam j) ^ r • evalOnSlice n k (chiB B) := by
    intro j hj B hB r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply, ih, map_smul,
        toLin'_sliceTranspositionMat]
      have h1 := sliceTranspositionOp_sliceChiB hj hk hB
      rw [sliceChiB] at h1
      have hlam_eq : (((n.choose 2 : ℤ) - j * (n + 1 - j)) : ℝ) = lam j := by
        dsimp only [lam]
        have hjn : j ≤ n + 1 := by omega
        push_cast [hjn]
        ring
      rw [hlam_eq] at h1
      dsimp only at h1
      rw [h1, smul_smul, ← pow_succ]
  -- `1, M_T, …, M_T^k` are linearly independent in `boseMesnerSubmodule n k`:
  let v : Fin (k + 1) → boseMesnerSubmodule n k := fun r ↦ ⟨M_T ^ r.1, hpow_mem r.1⟩
  have hv_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- `P(X) = ∑ r, c r * X^r` of degree ≤ k has `k + 1` distinct roots `lam j`.
    let P : Polynomial ℝ := ∑ r : Fin (k + 1), Polynomial.C (c r) * Polynomial.X ^ r.1
    have hP_zero_at : ∀ j : Fin (k + 1), P.eval (lam j.1) = 0 := by
      intro j
      have hc0 : (∑ r : Fin (k + 1), c r • M_T ^ r.1) = 0 := by
        have := congrArg Subtype.val hc
        simpa [v] using this
      have hlin := congrArg (fun A ↦ Matrix.toLin' A
        (evalOnSlice n k (chiB (stdTop (show 2 * j.1 ≤ n by have := j.2; omega))))) hc0
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply] at hlin
      have heval_sum :
          (∑ r : Fin (k + 1), c r • Matrix.toLin' (M_T ^ r.1)
            (evalOnSlice n k (chiB (stdTop (show 2 * j.1 ≤ n by have := j.2; omega))))) =
          P.eval (lam j.1) •
            evalOnSlice n k (chiB (stdTop (show 2 * j.1 ≤ n by have := j.2; omega))) := by
        have hterm : ∀ r : Fin (k + 1),
            c r • Matrix.toLin' (M_T ^ r.1)
              (evalOnSlice n k (chiB (stdTop (show 2 * j.1 ≤ n by have := j.2; omega)))) =
            (c r * (lam j.1) ^ r.1) •
              evalOnSlice n k (chiB (stdTop (show 2 * j.1 ≤ n by have := j.2; omega))) :=
          fun r ↦ by
            rw [hMT_eig (Nat.lt_succ_iff.mp j.2) (isTopSet_stdTop _) r.1, smul_smul]
        rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_smul]
        congr 1
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
        simp
      rw [heval_sum] at hlin
      have hne0 : evalOnSlice n k
          (chiB (stdTop (show 2 * j.1 ≤ n by have := j.2; omega))) ≠ 0 := by
        intro h0
        have hpos := sliceInner_sliceChiB_self_pos hk
          ⟨j, stdTop (show 2 * j.1 ≤ n by have := j.2; omega), isTopSet_stdTop _⟩
        rw [sliceChiB, h0] at hpos
        simp [sliceInner] at hpos
      exact (smul_eq_zero.mp hlin).resolve_right hne0
    have hP_eq0 : P = 0 := by
      by_contra hP0
      have hdeg : P.natDegree ≤ k :=
        (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le (c r) r.1).trans (Nat.lt_succ_iff.mp r.2))
      have hroots_sub : Finset.univ.image (fun j : Fin (k + 1) ↦ lam j.1) ⊆ P.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hP_zero_at j))
      have hcard_roots :
          (Finset.univ.image (fun j : Fin (k + 1) ↦ lam j.1)).card ≤ P.roots.card :=
        (Finset.card_le_card hroots_sub).trans (Multiset.toFinset_card_le P.roots)
      have hinj_lam : Function.Injective (fun j : Fin (k + 1) ↦ lam j.1) := by
        intro j₁ j₂ heq
        apply Fin.ext
        dsimp only [lam] at heq
        have h1 : (((n.choose 2 : ℤ) - (j₁.1 : ℤ) * (n + 1 - j₁.1)) : ℝ) =
            (((n.choose 2 : ℤ) - (j₂.1 : ℤ) * (n + 1 - j₂.1)) : ℝ) := by
          have hj1 : j₁.1 ≤ n + 1 := by have := j₁.2; omega
          have hj2 : j₂.1 ≤ n + 1 := by have := j₂.2; omega
          push_cast [hj1, hj2] at heq ⊢
          exact heq
        exact johnson_eigenvalue_injective (n := n)
          (by have := j₁.2; omega) (by have := j₂.2; omega) (by exact_mod_cast h1)
      rw [Finset.card_image_of_injective _ hinj_lam, Finset.card_univ,
        Fintype.card_fin] at hcard_roots
      have := Polynomial.card_roots' P
      omega
    intro r
    have hcoeff : P.coeff r.1 = c r := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [show r.1 ≠ s.1 from fun h ↦ hs (Fin.ext h.symm)]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [← hcoeff, hP_eq0, Polynomial.coeff_zero]
  -- `boseMesnerSubmodule n k` is spanned by the `k + 1` matrices `J_r`, so `finrank ≤ k + 1`:
  let J : Fin (k + 1) → Matrix (↥(slice n k)) (↥(slice n k)) ℝ :=
    fun r ↦ Matrix.of fun S T ↦ if (S.1 ∩ T.1).card = r.1 then 1 else 0
  have hspan_J : boseMesnerSubmodule n k ≤ Submodule.span ℝ (Set.range J) := by
    rintro A ⟨φ, hA⟩
    have hA_eq : A = ∑ r : Fin (k + 1), φ r.1 • J r := by
      ext S T
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, hA S T]
      have hle : (S.1 ∩ T.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans (mem_slice.mp S.2).le
      let r₀ : Fin (k + 1) := ⟨(S.1 ∩ T.1).card, Nat.lt_succ_of_le hle⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀]
      · intro r _ hr
        have hne : (S.1 ∩ T.1).card ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · intro hr; exact absurd (Finset.mem_univ r₀) hr
    rw [hA_eq]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hfinrank_le : Module.finrank ℝ (boseMesnerSubmodule n k) ≤ k + 1 := by
    calc Module.finrank ℝ (boseMesnerSubmodule n k)
        ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range J)) := Submodule.finrank_mono hspan_J
      _ ≤ (Set.range J).toFinset.card := finrank_span_le_card (Set.range J)
      _ ≤ Fintype.card (Fin (k + 1)) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = k + 1 := Fintype.card_fin (k + 1)
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv_indep.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin]
      exact le_antisymm (by
        have := hv_indep.fintype_card_le_finrank
        rw [Fintype.card_fin] at this
        exact this) hfinrank_le)
  have hM_mem : (⟨M, hM⟩ : boseMesnerSubmodule n k) ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan_v]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hM_mem
  obtain ⟨c, hc⟩ := hM_mem
  have hM_eq : M = ∑ r : Fin (k + 1), c r • M_T ^ r.1 := by
    have := congrArg Subtype.val hc
    simpa [v] using this.symm
  refine ⟨∑ r : Fin (k + 1), c r * (lam d) ^ r.1, fun {B} hB ↦ ?_⟩
  rw [hM_eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hMT_eig hd hB r.1, smul_smul]

end Papers.arxiv_1406_0142
