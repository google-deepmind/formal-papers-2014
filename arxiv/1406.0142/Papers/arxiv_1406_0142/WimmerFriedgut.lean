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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
public import Papers.arxiv_1406_0142.Influence
public import Papers.arxiv_1406_0142.InfluenceBounds
public import Papers.arxiv_1406_0142.NonVacuity
public import Papers.arxiv_1406_0142.Norms
public import Papers.arxiv_1406_0142.Slice
public import Papers.arxiv_1406_0142.TotalInfluence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Algebra.MvPolynomial.HomogeneousRename
import Papers.arxiv_1406_0142.Orthogonal
import Papers.arxiv_1406_0142.TopSets

/-!
# The Wimmer–Friedgut Junta Theorem (§6)

This module formalizes Section 6 of Filmus (2014):

* `sliceLaplacian` (`Lf`) and `noiseOperator` (`H_t f`) (Definition 6.1);
* **Lemma 6.1** (`sliceLaplacian_eq`, `noiseOperator_mem_harmonicSubspace`,
  `partialTotalInfluence_noiseOperator`): spectral action of `L` and `H_t` in the Young–Fourier
  basis;
* `LeeYauHypercontractivityHyp`: explicit `Prop` hypothesis for the Lee–Yau (1998) / Gross
  hypercontractivity inequality on the slice (Proposition 6.2);
* `DependsOnSlice`: dependence of a slice function on a coordinate subset (Definition 6.2);
* **Theorem 6.3** (`wimmer_friedgut_theorem`): every Boolean function `f` on `slice n k` (`k ≤ n/2`)
  is `ε`-close to a Boolean function `g` depending on `O(p^{-O(Inf[f]/ε)})` coordinates.
-/

public section

open MvPolynomial Equiv Finset

namespace Papers.arxiv_1406_0142

variable {n : ℕ}

/-! ## Definition 6.1 & Lemma 6.1: Laplacian and noise operator -/

/-- The Laplacian `Lf = f - (1 / C(n, 2)) ∑_{i < j} f^{(i j)}` on polynomials (Definition 6.1). -/
noncomputable def sliceLaplacian (n : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  f - (1 / (n.choose 2 : ℝ)) • transpositionOp f

/-- The eigenvalue `2 d (n + 1 - d) / (n (n - 1))` of the Laplacian `L` on degree-`d` harmonic
polynomials (Lemma 6.1). -/
@[expose] noncomputable def laplacianEigenvalue (n d : ℕ) : ℝ :=
  2 * (d : ℝ) * ((n : ℝ) + 1 - (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))

/-- The noise operator `H_t = exp(-t L)` on `harmonicSubspace n`, defined spectrally in the
Young–Fourier basis (Definition 6.1 & Lemma 6.1). -/
noncomputable def noiseOperator (n : ℕ) (t : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ Finset.range (n / 2 + 1),
    ∑ B : {B : Fin d → Fin n // IsTopSet B},
      (Real.exp (-t * laplacianEigenvalue n d) * youngFourierCoeff f B) •
        (chiB B.1 : MvPolynomial (Fin n) ℝ)

/-- **Lemma 6.1 (Laplacian formula).** For `f ∈ harmonicSubspace n` and `n ≥ 2`,
`Lf = ∑_B (2 |B| (n + 1 - |B|) / (n (n - 1))) \hat{f}(B) χ_B`. -/
theorem sliceLaplacian_eq (hn : 2 ≤ n) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) :
    sliceLaplacian n f =
      ∑ d ∈ Finset.range (n / 2 + 1),
        ∑ B : {B : Fin d → Fin n // IsTopSet B},
          (laplacianEigenvalue n d * youngFourierCoeff f B) •
            (chiB B.1 : MvPolynomial (Fin n) ℝ) := by
  have hL_chiB : ∀ {d : ℕ} (B : Fin d → Fin n) (hB : IsTopSet B) (hd : 2 * d ≤ n),
      sliceLaplacian n (chiB B : MvPolynomial (Fin n) ℝ) =
        laplacianEigenvalue n d • (chiB B : MvPolynomial (Fin n) ℝ) := by
    intro d B hB hd
    rw [sliceLaplacian, transpositionOp_chiB B hB, smul_smul]
    conv_lhs => arg 1; rw [← one_smul ℝ (chiB B : MvPolynomial (Fin n) ℝ)]
    rw [← sub_smul]
    congr 1
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub hn1]
      norm_num
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hch0 : (n.choose 2 : ℝ) ≠ 0 := by
      rw [hchoose]; positivity
    rw [laplacianEigenvalue]
    push_cast [Nat.cast_sub (by omega : d ≤ n + 1)]
    simp only [hchoose]
    field_simp
    ring
  have hL_lin : ∀ {ι : Type} (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℝ),
      sliceLaplacian n (∑ i ∈ s, g i) = ∑ i ∈ s, sliceLaplacian n (g i) := by
    intro ι s g
    induction s using Finset.cons_induction with
    | empty => simp [sliceLaplacian, transpositionOp]
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      rw [← ih]
      simp only [sliceLaplacian, transpositionOp, map_add]
      have hadd : (∑ i : Fin n, ∑ j : Fin n,
            if i < j then rename (swap i j) (g a) + rename (swap i j) (∑ x ∈ s, g x) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) (g a) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) (∑ x ∈ s, g x) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hadd, smul_add]
      abel
  have hL_smul : ∀ (c : ℝ) (g : MvPolynomial (Fin n) ℝ),
      sliceLaplacian n (c • g) = c • sliceLaplacian n g := by
    intro c g
    simp only [sliceLaplacian, transpositionOp, map_smul]
    have hsm : (∑ i : Fin n, ∑ j : Fin n, if i < j then c • rename (swap i j) g else 0) =
        c • ∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) g else 0 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsm, smul_comm, smul_sub]
  conv_lhs => rw [youngFourier_expansion hf]
  rw [hL_lin (Finset.range (n / 2 + 1))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hL_lin Finset.univ]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hd_le : 2 * d ≤ n := by have := Finset.mem_range.mp hd; omega
  rw [hL_smul, hL_chiB B.1 B.2 hd_le, smul_smul, mul_comm]

theorem noiseOperator_mem_harmonicSubspace (n : ℕ) (t : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    noiseOperator n t f ∈ harmonicSubspace n := by
  rw [noiseOperator]
  refine Submodule.sum_mem _ fun d hd ↦ Submodule.sum_mem _ fun B _ ↦ ?_
  refine Submodule.smul_mem _ _ ?_
  have hmem : (chiB B.1 : MvPolynomial (Fin n) ℝ) ∈ harmonicHomogeneousSubspace n d :=
    mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB B.2)
  exact mem_harmonicSubspace.mpr (mem_harmonicHomogeneousSubspace.mp hmem).1

theorem youngFourierCoeff_noiseOperator {n d : ℕ} (t : ℝ) (hd : 2 * d ≤ n)
    (f : MvPolynomial (Fin n) ℝ) (B : {B : Fin d → Fin n // IsTopSet B}) :
    youngFourierCoeff (noiseOperator n t f) B =
      Real.exp (-t * laplacianEigenvalue n d) * youngFourierCoeff f B := by
  let E := bernoulliExpectation n (1 / 2)
  have hE : IsExchangeable E := isExchangeable_bernoulliExpectation n (by norm_num) (by norm_num)
  have hE_pos : E ((chiB B.1 : MvPolynomial (Fin n) ℝ) ^ 2) ≠ 0 := by
    rw [bernoulliExpectation_chiB_sq B.2 (1 / 2)]
    have hcB : (0 : ℝ) < (cB B.1 : ℝ) :=
      Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB B.2))
    positivity
  have h1 := hE.youngFourierCoeff_eq (noiseOperator_mem_harmonicSubspace n t f) B hd hE_pos
  rw [h1, noiseOperator, Finset.sum_mul, map_sum]
  have hd_mem : d ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_mul, map_sum, Finset.sum_eq_single B]
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, ← sq, mul_div_cancel_right₀ _ hE_pos]
    · intro B' _ hB'ne
      rw [smul_mul_assoc, map_smul, smul_eq_mul,
        hE.chiB_orthogonal B'.2 B.2 (fun h ↦ hB'ne (Subtype.ext h)), mul_zero]
    · intro hB'; exact absurd (Finset.mem_univ B) hB'
  · intro d' _ hd'ne
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul,
      hE.chiB_orthogonal_of_ne_deg B'.2 B.2 hd'ne, mul_zero]
  · intro hd'; exact absurd hd_mem hd'

/-- **Lemma 6.1 (`Inf^M[H_t f]`).** Spectral formula for the `M`-th total influence of
`noiseOperator n t f`. -/
theorem partialTotalInfluence_noiseOperator {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) {M : ℕ} (hM : M ≤ n) (hM0 : 0 < M) (t : ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    partialTotalInfluence E M (noiseOperator n t f) =
      ∑ d : Fin (n / 2 + 1),
        ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
          Real.exp (-2 * t * laplacianEigenvalue n d.1) *
          ((#(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) : ℝ) *
            ((M : ℝ) + 1 - (#(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) : ℝ)) /
            (M : ℝ)) *
          (youngFourierCoeff f B) ^ 2 * (cB B.1 : ℝ) *
          E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
  rw [partialTotalInfluence_eq hE hM hM0 (noiseOperator_mem_harmonicSubspace n t f)]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  rw [youngFourierCoeff_noiseOperator t (by omega) f B, mul_pow, ← Real.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℝ) * (-t * laplacianEigenvalue n d.1) =
      -2 * t * laplacianEigenvalue n d.1 := by norm_num; ring
  rw [hexp]
  ring

private theorem rename_mem_harmonicHomogeneousSubspace (π : Equiv.Perm (Fin n)) {d : ℕ}
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ harmonicHomogeneousSubspace n d) :
    rename π P ∈ harmonicHomogeneousSubspace n d := by
  rw [mem_harmonicHomogeneousSubspace, isHarmonic_def, isMultilinear_def] at hP ⊢
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · have := hP.1.1 (π.symm i)
    calc degreeOf i (rename π P)
        ≤ degreeOf (π.symm i) P := by
          simp only [degreeOf_eq_sup]
          refine Finset.sup_le fun (m : Fin n →₀ ℕ) hm ↦ ?_
          rw [mem_support_iff] at hm
          let m' : Fin n →₀ ℕ := Finsupp.mapDomain π.symm m
          have hmap_inv : Finsupp.mapDomain π m' = m := by
            dsimp [m']
            rw [← Finsupp.mapDomain_comp]
            simp
          have hm' : P.coeff m' ≠ 0 := by
            rw [← coeff_rename_mapDomain (π : Fin n → Fin n) π.injective P m', hmap_inv]
            exact hm
          have hle : m' (π.symm i) ≤ P.support.sup fun m₀ ↦ m₀ (π.symm i) :=
            Finset.le_sup (f := fun m₀ : Fin n →₀ ℕ ↦ m₀ (π.symm i)) (mem_support_iff.mpr hm')
          have hval : m' (π.symm i) = m i := by
            dsimp [m']
            rw [Finsupp.mapDomain_apply, Finsupp.sum]
            simp only [Finsupp.single_apply, π.symm.injective.eq_iff, Finset.sum_ite_eq',
              Finsupp.mem_support_iff, ne_eq]
            split_ifs with h <;> simp_all
          omega
      _ ≤ 1 := this
  · rw [laplacian_def]
    have hlap : ∀ i : Fin n, pderiv i (rename π P) = rename π (pderiv (π.symm i) P) := by
      intro i
      ext m
      let m' : Fin n →₀ ℕ := Finsupp.mapDomain π.symm m
      have hmap_inv : Finsupp.mapDomain π m' = m := by
        dsimp [m']
        rw [← Finsupp.mapDomain_comp]
        simp
      conv_lhs => rw [← hmap_inv]
      conv_rhs => rw [← hmap_inv]
      rw [coeff_pderiv, coeff_rename_mapDomain (π : Fin n → Fin n) π.injective, coeff_pderiv]
      have hadd : Finsupp.mapDomain π m' + Finsupp.single i 1 =
          Finsupp.mapDomain π (m' + Finsupp.single (π.symm i) 1) := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, π.apply_symm_apply]
      rw [hadd, coeff_rename_mapDomain (π : Fin n → Fin n) π.injective]
      have hval : (Finsupp.mapDomain π m') i = m' (π.symm i) := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum]
        simp only [Finsupp.single_apply, ← Equiv.eq_symm_apply, Finset.sum_ite_eq',
          Finsupp.mem_support_iff, ne_eq]
        split_ifs with h <;> simp_all
      rw [hval]
    simp_rw [hlap, ← map_sum]
    have hsum : ∑ i : Fin n, pderiv (π.symm i) P = ∑ j : Fin n, pderiv j P :=
      Equiv.sum_comp π.symm (fun j ↦ pderiv j P)
    rw [hsum, ← laplacian_def, hP.1.2, map_zero]
  · exact PaperLib.MvPolynomial.isHomogeneous_rename π hP.2

theorem rename_mem_harmonicSubspace (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) : rename π f ∈ harmonicSubspace n := by
  rw [youngFourier_expansion hf, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun B _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hmem := rename_mem_harmonicHomogeneousSubspace π
    (mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB B.2))
  exact mem_harmonicSubspace.mpr (mem_harmonicHomogeneousSubspace.mp hmem).1

theorem noiseOperator_of_isHomogeneous (t : ℝ) {d : ℕ} (hd : 2 * d ≤ n)
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ harmonicHomogeneousSubspace n d) :
    noiseOperator n t P = Real.exp (-t * laplacianEigenvalue n d) • P := by
  have hP_sub : P ∈ harmonicSubspace n :=
    mem_harmonicSubspace.mpr (mem_harmonicHomogeneousSubspace.mp hP).1
  let E := bernoulliExpectation n (1 / 2)
  have hE : IsExchangeable E := isExchangeable_bernoulliExpectation n (by norm_num) (by norm_num)
  have hzero : ∀ {d' : ℕ} (hd' : 2 * d' ≤ n) (B : {B : Fin d' → Fin n // IsTopSet B}),
      d' ≠ d → youngFourierCoeff P B = 0 := by
    intro d' hd' B hne
    have hE_pos : E ((chiB B.1 : MvPolynomial (Fin n) ℝ) ^ 2) ≠ 0 := by
      rw [bernoulliExpectation_chiB_sq B.2 (1 / 2)]
      have hcB : (0 : ℝ) < (cB B.1 : ℝ) :=
        Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB B.2))
      positivity
    have hcoeff := hE.youngFourierCoeff_eq hP_sub B hd' hE_pos
    have hB_mem : (chiB B.1 : MvPolynomial (Fin n) ℝ) ∈ harmonicHomogeneousSubspace n d' :=
      mem_harmonicHomogeneousSubspace.mpr (isHarmonic_chiB B.2)
    rw [hE.harmonic_orthogonal_of_ne_deg hP hB_mem hne.symm, zero_div] at hcoeff
    exact hcoeff
  rw [noiseOperator]
  have hd_mem : d ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single d]
  · simp only [mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    symm
    conv_lhs => rw [youngFourier_expansion hP_sub]
    rw [Finset.sum_eq_single d]
    · intro d' hd' hd'ne
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      rw [hzero (by have := Finset.mem_range.mp hd'; omega) B hd'ne, zero_smul]
    · intro h; exact absurd hd_mem h
  · intro d' hd' hd'ne
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    rw [hzero (by have := Finset.mem_range.mp hd'; omega) B hd'ne, mul_zero, zero_smul]
  · intro h; exact absurd hd_mem h

theorem youngFourierCoeff_add {n d : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) (hg : g ∈ harmonicSubspace n)
    (B : {B : Fin d → Fin n // IsTopSet B}) :
    youngFourierCoeff (f + g) B = youngFourierCoeff f B + youngFourierCoeff g B := by
  classical
  dsimp only [youngFourierCoeff]
  rw [dite_eq_left_of_eq_true (eq_true (Submodule.add_mem _ hf hg)),
    dite_eq_left_of_eq_true (eq_true hf), dite_eq_left_of_eq_true (eq_true hg)]
  by_cases hd : 2 * d ≤ n
  · simp only [dite_eq_left_of_eq_true (eq_true hd)]
    have hcomp : (⟨homogeneousComponent d (f + g),
        homogeneousComponent_mem_harmonicHomogeneousSubspace (Submodule.add_mem _ hf hg) d⟩ :
        ↥(harmonicHomogeneousSubspace n d)) =
        ⟨homogeneousComponent d f, homogeneousComponent_mem_harmonicHomogeneousSubspace hf d⟩ +
        ⟨homogeneousComponent d g, homogeneousComponent_mem_harmonicHomogeneousSubspace hg d⟩ := by
      ext1; simp [map_add]
    rw [hcomp, map_add, Finsupp.add_apply]
  · simp [hd]

theorem youngFourierCoeff_sub {n d : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) (hg : g ∈ harmonicSubspace n)
    (B : {B : Fin d → Fin n // IsTopSet B}) :
    youngFourierCoeff (f - g) B = youngFourierCoeff f B - youngFourierCoeff g B := by
  classical
  dsimp only [youngFourierCoeff]
  rw [dite_eq_left_of_eq_true (eq_true (Submodule.sub_mem _ hf hg)),
    dite_eq_left_of_eq_true (eq_true hf), dite_eq_left_of_eq_true (eq_true hg)]
  by_cases hd : 2 * d ≤ n
  · simp only [dite_eq_left_of_eq_true (eq_true hd)]
    have hcomp : (⟨homogeneousComponent d (f - g),
        homogeneousComponent_mem_harmonicHomogeneousSubspace (Submodule.sub_mem _ hf hg) d⟩ :
        ↥(harmonicHomogeneousSubspace n d)) =
        ⟨homogeneousComponent d f, homogeneousComponent_mem_harmonicHomogeneousSubspace hf d⟩ -
        ⟨homogeneousComponent d g, homogeneousComponent_mem_harmonicHomogeneousSubspace hg d⟩ := by
      ext1; simp [map_sub]
    rw [hcomp, map_sub, Finsupp.sub_apply]
  · simp [hd]

theorem noiseOperator_add (t : ℝ) {f g : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) (hg : g ∈ harmonicSubspace n) :
    noiseOperator n t (f + g) = noiseOperator n t f + noiseOperator n t g := by
  rw [noiseOperator, noiseOperator, noiseOperator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [youngFourierCoeff_add hf hg B, mul_add, add_smul]

theorem noiseOperator_sub (t : ℝ) {f g : MvPolynomial (Fin n) ℝ}
    (hf : f ∈ harmonicSubspace n) (hg : g ∈ harmonicSubspace n) :
    noiseOperator n t (f - g) = noiseOperator n t f - noiseOperator n t g := by
  rw [noiseOperator, noiseOperator, noiseOperator, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [youngFourierCoeff_sub hf hg B, mul_sub, sub_smul]

theorem noiseOperator_sum {ι : Type*} (t : ℝ) (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℝ)
    (hg : ∀ i ∈ s, g i ∈ harmonicSubspace n) :
    noiseOperator n t (∑ i ∈ s, g i) = ∑ i ∈ s, noiseOperator n t (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, noiseOperator]
    refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun B _ ↦ ?_
    have hcoeff0 : youngFourierCoeff (0 : MvPolynomial (Fin n) ℝ) B = 0 := by
      let E := bernoulliExpectation n (1 / 2)
      have hE : IsExchangeable E :=
        isExchangeable_bernoulliExpectation n (by norm_num) (by norm_num)
      have hE_pos : E ((chiB B.1 : MvPolynomial (Fin n) ℝ) ^ 2) ≠ 0 := by
        rw [bernoulliExpectation_chiB_sq B.2 (1 / 2)]
        have hcB : (0 : ℝ) < (cB B.1 : ℝ) :=
          Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB B.2))
        positivity
      have h1 := hE.youngFourierCoeff_eq (Submodule.zero_mem _) B
        (by have := Finset.mem_range.mp hd; omega) hE_pos
      rw [h1, zero_mul, map_zero, zero_div]
    rw [hcoeff0, mul_zero, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem : g a ∈ harmonicSubspace n := hg a (Finset.mem_insert_self a s)
    have hs_mem : ∑ i ∈ s, g i ∈ harmonicSubspace n :=
      Submodule.sum_mem _ fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [noiseOperator_add t ha_mem hs_mem, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

theorem noiseOperator_rename_comm (t : ℝ) (π : Equiv.Perm (Fin n))
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) :
    noiseOperator n t (rename π f) = rename π (noiseOperator n t f) := by
  have hzero : ∀ d, n / 2 + 1 ≤ d → homogeneousComponent d f = 0 := by
    intro d hd
    by_contra hne
    have hmem := homogeneousComponent_mem_harmonicHomogeneousSubspace hf d
    have := IsHarmonic.two_mul_le_of_isHomogeneous hmem hne
    omega
  have hcomp : f = ∑ d ∈ Finset.range (n / 2 + 1), homogeneousComponent d f := by
    let M := max (f.totalDegree + 1) (n / 2 + 1)
    have h1 : f = ∑ d ∈ Finset.range M, homogeneousComponent d f := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun d hd hd_not ↦ ?_
      rw [Finset.mem_range] at hd_not
      exact homogeneousComponent_eq_zero _ _ (by omega)
    have h2 : ∑ d ∈ Finset.range M, homogeneousComponent d f =
        ∑ d ∈ Finset.range (n / 2 + 1), homogeneousComponent d f := by
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hd_not ↦ ?_
      rw [Finset.mem_range] at hd_not
      exact hzero d (by omega)
    exact h1.trans h2
  have hcomp_ren : rename π f =
      ∑ d ∈ Finset.range (n / 2 + 1), rename π (homogeneousComponent d f) := by
    conv_lhs => rw [hcomp]
    rw [map_sum]
  rw [hcomp_ren, noiseOperator_sum t _ _ (fun d _ ↦
    mem_harmonicSubspace.mpr (mem_harmonicHomogeneousSubspace.mp
      (rename_mem_harmonicHomogeneousSubspace π
        (homogeneousComponent_mem_harmonicHomogeneousSubspace hf d))).1)]
  conv_rhs =>
    rw [hcomp, noiseOperator_sum t _ _ (fun d _ ↦
      mem_harmonicSubspace.mpr (mem_harmonicHomogeneousSubspace.mp
        (homogeneousComponent_mem_harmonicHomogeneousSubspace hf d)).1), map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : 2 * d ≤ n := by have := Finset.mem_range.mp hd; omega
  have hmem := homogeneousComponent_mem_harmonicHomogeneousSubspace hf d
  rw [noiseOperator_of_isHomogeneous t hd_le (rename_mem_harmonicHomogeneousSubspace π hmem),
    noiseOperator_of_isHomogeneous t hd_le hmem, map_smul]

/-! ## Proposition 6.2 & Definition 6.2 -/

/-- **Proposition 6.2 (`pro:lee-yau`).** Explicit `Prop` hypothesis for the Lee–Yau (1998) / Gross
hypercontractivity inequality on the slice: there exists `C_LY > 0` such that for `1 ≤ k ≤ n/2`,
`t = C_LY * n * log(n / k)`, and any harmonic polynomial `F` taking values in `{-1, 0, 1}` on
`slice n k`, `E[(H_t F)^2] ≤ (E[F^2])^{3/2}`. -/
def LeeYauHypercontractivityHyp : Prop :=
  ∃ C_LY : ℝ, 0 < C_LY ∧
    ∀ (n k : ℕ), 0 < k → 2 * k ≤ n →
      ∀ (F : MvPolynomial (Fin n) ℝ), F ∈ harmonicSubspace n →
        (∀ S : ↥(slice n k), eval (fun i ↦ if i ∈ S.1 then (1 : ℝ) else 0) F ∈
          ({(-1 : ℝ), 0, 1} : Set ℝ)) →
        let t := C_LY * (n : ℝ) * Real.log ((n : ℝ) / k)
        sliceExpectation n k ((noiseOperator n t F) ^ 2) ≤
          (sliceExpectation n k (F ^ 2)) ^ (3 / 2 : ℝ)

/-- **Definition 6.2 (`def:depends`).** A function `g` on `slice n k` depends only on `S ⊆ Fin n`
if it is invariant under swapping any two coordinates outside `S`. -/
def DependsOnSlice (n k : ℕ) (g : ↥(slice n k) → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ (i j : Fin n), i ∉ S → j ∉ S → ∀ T : ↥(slice n k),
    g ⟨T.1.map (Equiv.swap i j).toEmbedding, by
      rw [mem_slice, Finset.card_map]; exact mem_slice.mp T.2⟩ = g T

/-! ## Theorem 6.3 (Wimmer–Friedgut Theorem) -/

private theorem permAvoidFinset {n : ℕ} (S : Finset (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, i ∉ S ↔ (π i : ℕ) < n - S.card := by
  have hm : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  have hcard_compl : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcard_mem : Fintype.card {x : Fin n // x ∈ S} = S.card := by simp
  let e1 : {x : Fin n // x ∉ S} ≃ Fin (n - S.card) := Fintype.equivFinOfCardEq hcard_compl
  let e2 : {x : Fin n // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq hcard_mem
  let eSum : {x : Fin n // x ∈ S} ⊕ {x : Fin n // x ∉ S} ≃ Fin n :=
    Equiv.sumCompl (fun x ↦ x ∈ S)
  let eFin : Fin (n - S.card) ⊕ Fin S.card ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))
  let π : Equiv.Perm (Fin n) :=
    eSum.symm.trans ((Equiv.sumComm _ _).trans ((Equiv.sumCongr e1 e2).trans eFin))
  refine ⟨π, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · have hsum_eq : eSum.symm i = Sum.inl ⟨i, hi⟩ := eSum.symm_apply_eq.mpr rfl
    have hpi : π i = eFin (Sum.inr (e2 ⟨i, hi⟩)) := by
      simp [π, hsum_eq]
    have hle : n - S.card ≤ (π i : ℕ) := by
      rw [hpi]
      change n - S.card ≤ (n - S.card) + (e2 ⟨i, hi⟩ : ℕ)
      omega
    exact ⟨fun h ↦ absurd hi h, fun h ↦ absurd h (not_lt.mpr hle)⟩
  · have hsum_eq : eSum.symm i = Sum.inr ⟨i, hi⟩ := eSum.symm_apply_eq.mpr rfl
    have hpi : π i = eFin (Sum.inl (e1 ⟨i, hi⟩)) := by
      simp [π, hsum_eq]
    rw [hpi]
    simp only [eFin, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
    exact ⟨fun _ ↦ (e1 ⟨i, hi⟩).isLt, fun _ ↦ hi⟩

private theorem rename_swap_conj (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (f : MvPolynomial (Fin n) ℝ) :
    rename (Equiv.swap a b) (rename π f) =
      rename π (rename (Equiv.swap (π.symm a) (π.symm b)) f) := by
  rw [rename_rename, rename_rename]
  refine congrArg (fun g ↦ rename g f) (funext fun x ↦ ?_)
  by_cases hx : x = π.symm a
  · subst hx; simp
  · by_cases hxb : x = π.symm b
    · subst hxb; simp
    · have h1 : π x ≠ a := fun h ↦ hx (π.eq_symm_apply.mpr h)
      have h2 : π x ≠ b := fun h ↦ hxb (π.eq_symm_apply.mpr h)
      exact (Equiv.swap_apply_of_ne_of_ne h1 h2).trans
        (congrArg π (Equiv.swap_apply_of_ne_of_ne hx hxb)).symm

private theorem isExchangeable_influence_rename {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (f : MvPolynomial (Fin n) ℝ) :
    influence E a b (rename π f) = influence E (π.symm a) (π.symm b) f := by
  rw [influence_def, influence_def, rename_swap_conj, ← map_sub, ← map_pow]
  congr 1
  exact hE.map_rename π ((rename (Equiv.swap (π.symm a) (π.symm b)) f - f) ^ 2)

private theorem isExchangeable_totalInfluence_rename {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    totalInfluence E (rename π f) = totalInfluence E f := by
  rw [totalInfluence, totalInfluence, partialTotalInfluence, partialTotalInfluence]
  by_cases hn0 : n = 0
  · simp [hn0]
  simp only [hn0, ↓reduceIte]
  congr 1
  have hhalf : ∀ g : MvPolynomial (Fin n) ℝ,
      (∑ i : Fin n, ∑ j : Fin n,
        if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < n then influence E i j g else 0) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, influence E i j g := by
    intro g
    have hfin : (∑ i : Fin n, ∑ j : Fin n,
        if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < n then influence E i j g else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then influence E i j g else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.isLt, and_true]; rfl
    have hdiag : ∀ i : Fin n, influence E i i g = 0 := by
      intro i; rw [influence_def, Equiv.swap_self]; simp
    have hsum : ∑ i : Fin n, ∑ j : Fin n, influence E i j g =
        2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then influence E i j g else 0 := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, influence E i j g =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then influence E i j g else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then influence E i j g else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij, hij.not_gt]
        · simp [hdiag i]
        · simp [hij, hij.not_gt]
      rw [hsplit, two_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · exact influence_comm E i j g
      · rfl
    rw [hfin]; linarith
  rw [hhalf (rename π f), hhalf f]
  congr 1
  simp_rw [isExchangeable_influence_rename hE π]
  rw [Equiv.sum_comp π.symm (fun i ↦ ∑ x_1, influence E i (π.symm x_1) f)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Equiv.sum_comp π.symm (fun j ↦ influence E i j f)

private theorem youngFourierCoeff_sub_avgOverFirst {n M : ℕ} (hM : M ≤ n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubspace n) {d : ℕ} (hd : 2 * d ≤ n)
    (B : {B : Fin d → Fin n // IsTopSet B}) :
    youngFourierCoeff (f - avgOverFirst M hM f) B =
      if ∀ i : Fin d, M ≤ (B.1 i : ℕ) then 0 else youngFourierCoeff f B := by
  let E := bernoulliExpectation n (1 / 2)
  have hE : IsExchangeable E := isExchangeable_bernoulliExpectation n (by norm_num) (by norm_num)
  have hE_pos : E ((chiB B.1 : MvPolynomial (Fin n) ℝ) ^ 2) ≠ 0 := by
    rw [bernoulliExpectation_chiB_sq B.2 (1 / 2)]
    have hcB : (0 : ℝ) < (cB B.1 : ℝ) :=
      Rat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_cB B.2))
    positivity
  have havg_mem : avgOverFirst M hM f ∈ harmonicSubspace n :=
    avgOverFirst_mem_harmonicSubspace hM hf
  rw [hE.youngFourierCoeff_eq ((harmonicSubspace n).sub_mem hf havg_mem) B hd hE_pos]
  rw [sub_mul, map_sub, sub_div]
  rw [← hE.youngFourierCoeff_eq hf B hd hE_pos]
  have havg_coeff : E (avgOverFirst M hM f * chiB B.1) / E ((chiB B.1) ^ 2) =
      if ∀ i : Fin d, M ≤ (B.1 i : ℕ) then youngFourierCoeff f B else 0 := by
    rw [avgOverFirst_harmonic hM hf, Finset.sum_mul, map_sum]
    have hd_mem : d ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_mul, map_sum, Finset.sum_eq_single B]
      · split_ifs with hB
        · rw [smul_mul_assoc, map_smul, smul_eq_mul, ← sq, mul_div_cancel_right₀ _ hE_pos]
        · simp [zero_div]
      · intro B' _ hB'ne
        split_ifs
        · rw [smul_mul_assoc, map_smul, smul_eq_mul,
            hE.chiB_orthogonal B'.2 B.2 (fun h ↦ hB'ne (Subtype.ext h)), mul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ B) h
    · intro d' _ hd'ne
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun B' _ ↦ ?_
      split_ifs
      · rw [smul_mul_assoc, map_smul, smul_eq_mul,
          hE.chiB_orthogonal_of_ne_deg B'.2 B.2 hd'ne, mul_zero]
      · simp
    · intro h; exact absurd hd_mem h
  rw [havg_coeff]
  split_ifs <;> ring

private theorem prob_ne_le_four_mul_sq {n k : ℕ} (hk : k ≤ n)
    (f h : MvPolynomial (Fin n) ℝ)
    (hf : ∀ T : ↥(slice n k), eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ∈ ({0, 1} : Set ℝ)) :
    let g : ↥(slice n k) → ℝ := fun T ↦
      if (1 / 2 : ℝ) ≤ eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) h then 1 else 0
    ((#(Finset.univ.filter fun T : ↥(slice n k) ↦
      eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ≠ g T) : ℝ) / (slice n k).card) ≤
      4 * sliceExpectation n k ((f - h) ^ 2) := by
  intro g
  have hcard_pos' : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  rw [sliceExpectation_apply, card_slice, ← div_eq_inv_mul, mul_div_assoc',
    div_le_div_iff_of_pos_right hcard_pos']
  have hsum_eq : (#(Finset.univ.filter fun T : ↥(slice n k) ↦
      eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ≠ g T) : ℝ) =
      ∑ T : ↥(slice n k),
        if eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ≠ g T then (1 : ℝ) else 0 := by
    simp [Finset.card_filter]
  have hsum_slice : ∑ x ∈ (slice n k).attach,
      aeval (fun i ↦ if i ∈ x.1 then (1 : ℝ) else 0) ((f - h) ^ 2) =
      ∑ T : ↥(slice n k), eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) ((f - h) ^ 2) := rfl
  rw [hsum_eq, ← Finset.sum_attach (slice n k), hsum_slice, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  rw [map_pow, map_sub]
  split_ifs with hne
  · rcases hf T with h0 | h1
    · rw [h0] at hne ⊢
      have hg1 : g T = 1 := by
        dsimp [g] at hne ⊢
        split_ifs at hne ⊢ with hc
        · rfl
        · exact absurd rfl hne
      have hc : (1 / 2 : ℝ) ≤ eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) h := by
        dsimp [g] at hg1
        split_ifs at hg1 with hc
        · exact hc
        · norm_num at hg1
      nlinarith
    · simp only [Set.mem_singleton_iff] at h1
      rw [h1] at hne ⊢
      have hg0 : g T = 0 := by
        dsimp [g] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact absurd rfl hne
        · rfl
      have hc : eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) h < 1 / 2 := by
        dsimp [g] at hg0
        split_ifs at hg0 with hc
        · norm_num at hg0
        · exact not_le.mp hc
      nlinarith
  · positivity

private theorem wimmer_friedgut_small_deg_bound {C_LY : ℝ} (hC_LY : 0 < C_LY)
    (hLY_spec : ∀ (n k : ℕ), 0 < k → 2 * k ≤ n →
      ∀ (F : MvPolynomial (Fin n) ℝ), F ∈ harmonicSubspace n →
        (∀ S : ↥(slice n k), eval (fun i ↦ if i ∈ S.1 then (1 : ℝ) else 0) F ∈
          ({(-1 : ℝ), 0, 1} : Set ℝ)) →
        let t := C_LY * (n : ℝ) * Real.log ((n : ℝ) / k)
        sliceExpectation n k ((noiseOperator n t F) ^ 2) ≤
          (sliceExpectation n k (F ^ 2)) ^ (3 / 2 : ℝ))
    {n k : ℕ} (hk0 : 0 < k) (hk2 : 2 * k ≤ n)
    {f' : MvPolynomial (Fin n) ℝ} (hf' : f' ∈ harmonicSubspace n)
    (hf'_bool : ∀ T : ↥(slice n k),
      eval (fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0) f' ∈ ({0, 1} : Set ℝ))
    {ε : ℝ} (hε : 0 < ε) {d₀ : ℕ} (hd₀_ge4 : 4 ≤ d₀) (hd₀_big : d₀ ≤ n / 2)
    {M : ℕ} (hM_le : M ≤ n) (hM_ge : n ≤ 2 * M) (hM0 : 0 < M)
    (hd₀_ge_val : 16 * totalInfluence (sliceExpectation n k) f' / ε ≤ (d₀ : ℝ))
    (hinf_lt : ∀ i j : Fin n, (i : ℕ) < M → (j : ℕ) < M →
      influence (sliceExpectation n k) i j f' < ((k : ℝ) / n) ^ ((16 * C_LY + 4) * (d₀ : ℝ))) :
    (∑ d : Fin (n / 2 + 1), if d.1 < d₀ then
      ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
        (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
          (cB B.1 : ℝ) *
          sliceExpectation n k ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) ≤
      ε / 8 := by
  let E := sliceExpectation n k
  have hE : IsExchangeable E := isExchangeable_sliceExpectation (by omega : k ≤ n)
  let I := totalInfluence E f'
  let p : ℝ := (k : ℝ) / n
  have hn0 : 0 < n := by omega
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hn0)
  have hp_le : p ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn0)]
    have : (2 : ℝ) * k ≤ n := by exact_mod_cast hk2
    linarith
  have hI_nn : 0 ≤ I := by
    dsimp [I]
    rw [totalInfluence, partialTotalInfluence]
    simp only [hn0.ne', ↓reduceIte]
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      (Nat.cast_nonneg n)
    split_ifs
    · rw [influence_def]
      exact div_nonneg (hE.sq_nonneg _) (by norm_num)
    · exact le_rfl
  have htwo_le_rpow : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * p ^ (-x) := by
    intro x hx
    have hexp : x * Real.log 2 + 1 ≤ Real.exp (x * Real.log 2) := by
      linarith [Real.add_one_le_exp (x * Real.log 2)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hlog4 : 1 < Real.log (2 ^ 2 : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        norm_num
        exact hexp1
      rw [Real.log_pow] at hlog4
      norm_num at hlog4
      linarith
    have hx_le : x ≤ 2 * (2 : ℝ) ^ x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) x]
      nlinarith
    have h2p : (2 : ℝ) ^ x ≤ p ^ (-x) := by
      rw [Real.rpow_neg hp_pos.le, ← Real.inv_rpow hp_pos.le]
      refine Real.rpow_le_rpow (by norm_num) ?_ hx
      rw [le_inv_comm₀ (by norm_num) hp_pos]
      simpa using hp_le
    linarith
  let τ : ℝ := p ^ ((16 * C_LY + 4) * (d₀ : ℝ))
  let t : ℝ := C_LY * (n : ℝ) * Real.log ((n : ℝ) / k)
  have hinf_Ht : ∀ i j : Fin n, (i : ℕ) < M → (j : ℕ) < M →
      influence E i j (noiseOperator n t f') ≤
        Real.sqrt 2 * Real.sqrt τ * influence E i j f' := by
    intro i j hi hj
    let F := f' - rename (Equiv.swap i j) f'
    have hF_mem : F ∈ harmonicSubspace n :=
      (harmonicSubspace n).sub_mem hf' (rename_mem_harmonicSubspace _ hf')
    have hF_vals : ∀ T : ↥(slice n k),
        eval (fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0) F ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
      intro T
      have hev_swap : eval (fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0)
          (rename (Equiv.swap i j) f') ∈ ({0, 1} : Set ℝ) := by
        rw [eval_rename]
        have hmem_T : T.1.map (Equiv.swap i j).toEmbedding ∈ slice n k := by
          rw [mem_slice, Finset.card_map]; exact mem_slice.mp T.2
        have hfun : eval ((fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0) ∘ ⇑(Equiv.swap i j)) f' =
            eval (fun l ↦ if l ∈ T.1.map (Equiv.swap i j).toEmbedding then (1 : ℝ) else 0)
              f' := by
          refine congrArg (fun x ↦ eval x f') (funext fun l ↦ ?_)
          simp only [Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
          congr 1
          exact propext ⟨fun hl ↦ ⟨Equiv.swap i j l, hl, Equiv.swap_apply_self _ _ _⟩,
            fun ⟨a, ha, haeq⟩ ↦ (haeq ▸ Equiv.swap_apply_self i j a) ▸ ha⟩
        rw [hfun]
        exact hf'_bool ⟨T.1.map (Equiv.swap i j).toEmbedding, hmem_T⟩
      dsimp [F]
      rw [map_sub]
      rcases hf'_bool T with h0 | h1 <;> rcases hev_swap with s0 | s1
      · simp [h0, s0]
      · simp only [Set.mem_singleton_iff] at s1; simp [h0, s1]
      · simp only [Set.mem_singleton_iff] at h1; simp [h1, s0]
      · simp only [Set.mem_singleton_iff] at h1 s1; simp [h1, s1]
    have hLY_F := hLY_spec n k hk0 hk2 F hF_mem hF_vals
    dsimp only at hLY_F
    have hnoise_F : noiseOperator n t F =
        noiseOperator n t f' - rename (Equiv.swap i j) (noiseOperator n t f') := by
      dsimp [F]
      rw [noiseOperator_sub t hf' (rename_mem_harmonicSubspace _ hf'),
        noiseOperator_rename_comm t (Equiv.swap i j) hf']
    rw [hnoise_F] at hLY_F
    have hLHS : sliceExpectation n k
        ((noiseOperator n t f' - rename (Equiv.swap i j) (noiseOperator n t f')) ^ 2) =
        2 * influence E i j (noiseOperator n t f') := by
      dsimp [E]; rw [influence_def]
      have hsq : (noiseOperator n t f' - rename (Equiv.swap i j) (noiseOperator n t f')) ^ 2 =
          (rename (Equiv.swap i j) (noiseOperator n t f') - noiseOperator n t f') ^ 2 := by ring
      rw [hsq]; ring
    have hRHS : sliceExpectation n k (F ^ 2) = 2 * influence E i j f' := by
      dsimp [E, F]; rw [influence_def]
      have hsq : (f' - rename (Equiv.swap i j) f') ^ 2 =
          (rename (Equiv.swap i j) f' - f') ^ 2 := by ring
      rw [hsq]; ring
    rw [hLHS, hRHS] at hLY_F
    have hinf_nn : 0 ≤ influence E i j f' := by
      rw [influence_def]; exact div_nonneg (hE.sq_nonneg _) (by norm_num)
    have hinf_lt_ij := hinf_lt i j hi hj
    have hrpow_32 : (2 * influence E i j f') ^ (3 / 2 : ℝ) =
        2 * Real.sqrt 2 * (Real.sqrt (influence E i j f') * influence E i j f') := by
      have h2inf_nn : 0 ≤ 2 * influence E i j f' := by positivity
      have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hexp, Real.rpow_add' h2inf_nn (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by norm_num)]
      ring
    rw [hrpow_32] at hLY_F
    have hsqrt_le : Real.sqrt (influence E i j f') ≤ Real.sqrt τ :=
      Real.sqrt_le_sqrt hinf_lt_ij.le
    have hbound : 2 * influence E i j (noiseOperator n t f') ≤
        2 * (Real.sqrt 2 * Real.sqrt τ * influence E i j f') := by
      calc 2 * influence E i j (noiseOperator n t f')
          ≤ 2 * Real.sqrt 2 * (Real.sqrt (influence E i j f') * influence E i j f') := hLY_F
        _ ≤ 2 * Real.sqrt 2 * (Real.sqrt τ * influence E i j f') := by gcongr
        _ = 2 * (Real.sqrt 2 * Real.sqrt τ * influence E i j f') := by ring
    linarith
  have hpt_bound : partialTotalInfluence E M (noiseOperator n t f') ≤
      2 * Real.sqrt 2 * Real.sqrt τ * I := by
    rw [partialTotalInfluence]
    simp only [hM0.ne', ↓reduceIte]
    have hsum_le : ∑ i : Fin n, ∑ j : Fin n,
          (if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < M then
            influence E i j (noiseOperator n t f') else 0) ≤
        Real.sqrt 2 * Real.sqrt τ * ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < n then influence E i j f' else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hij hj
      · exact hinf_Ht i j (lt_trans hij.1 hij.2) hij.2
      · exfalso; exact hj ⟨hij.1, lt_of_lt_of_le hij.2 hM_le⟩
      · have : 0 ≤ influence E i j f' := by
          rw [influence_def]; exact div_nonneg (hE.sq_nonneg _) (by norm_num)
        positivity
      · simp
    have hI_sum : ∑ i : Fin n, ∑ j : Fin n,
        (if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < n then influence E i j f' else 0) =
        (n : ℝ) * I := by
      dsimp [I]
      rw [totalInfluence, partialTotalInfluence]
      simp only [hn0.ne', ↓reduceIte]
      rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn0).ne']
    have hM_ge_half : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hM_ge
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
    calc (∑ i : Fin n, ∑ j : Fin n,
            (if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < M then
              influence E i j (noiseOperator n t f') else 0)) / (M : ℝ)
        ≤ (Real.sqrt 2 * Real.sqrt τ * ((n : ℝ) * I)) / (M : ℝ) := by
            rw [← hI_sum]
            exact div_le_div_of_nonneg_right hsum_le hM_pos.le
      _ = ((n : ℝ) / (M : ℝ)) * (Real.sqrt 2 * Real.sqrt τ * I) := by ring
      _ ≤ 2 * (Real.sqrt 2 * Real.sqrt τ * I) := by
          have hdiv : (n : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hM_pos).mpr hM_ge_half
          gcongr
      _ = 2 * Real.sqrt 2 * Real.sqrt τ * I := by ring
  have hexp_ge : ∀ d : Fin (n / 2 + 1), d.1 < d₀ →
      p ^ (8 * C_LY * (d₀ : ℝ)) ≤ Real.exp (-2 * t * laplacianEigenvalue n d.1) := by
    intro d hd
    have hn3 : 3 ≤ n := by omega
    have hn_sub : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) - 1) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub hn1]
      norm_num
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hlam_le : laplacianEigenvalue n d.1 ≤ 4 * (d₀ : ℝ) / (n : ℝ) := by
      rw [laplacianEigenvalue]
      have h1 : (d.1 : ℝ) ≤ d₀ := by exact_mod_cast hd.le
      have h2 : ((n + 1 - d.1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        have : n + 1 - d.1 ≤ n + 1 := Nat.sub_le _ _
        exact_mod_cast this
      have hnum : (d.1 : ℝ) * ((n + 1 - d.1 : ℕ) : ℝ) ≤ (d₀ : ℝ) * (2 * ((n : ℝ) - 1)) := by
        have hn_nn : (0 : ℝ) ≤ ((n + 1 - d.1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (d.1 : ℝ) * ((n + 1 - d.1 : ℕ) : ℝ)
            ≤ (d₀ : ℝ) * ((n : ℝ) + 1) := mul_le_mul h1 h2 hn_nn (Nat.cast_nonneg _)
          _ ≤ (d₀ : ℝ) * (2 * ((n : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hn_sub (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) hn0']
      push_cast [Nat.cast_sub (by have := d.2; omega : d.1 ≤ n + 1)] at hnum ⊢
      nlinarith
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / k) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (Nat.cast_pos.mpr hk0)]
      exact_mod_cast (by omega : k ≤ n)
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have hexp_le : 2 * t * laplacianEigenvalue n d.1 ≤
        8 * C_LY * (d₀ : ℝ) * Real.log ((n : ℝ) / k) := by
      calc 2 * t * laplacianEigenvalue n d.1
          ≤ 2 * t * (4 * (d₀ : ℝ) / (n : ℝ)) := by gcongr
        _ = 8 * C_LY * (d₀ : ℝ) * Real.log ((n : ℝ) / k) := by
            dsimp [t]; field_simp [hn0'.ne']; ring
    have hp_eq : p ^ (8 * C_LY * (d₀ : ℝ)) =
        Real.exp (-(8 * C_LY * (d₀ : ℝ) * Real.log ((n : ℝ) / k))) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have hlog_inv : Real.log p = -Real.log ((n : ℝ) / k) := by
        dsimp [p]
        rw [Real.log_div (Nat.cast_pos.mpr hk0).ne' hn0'.ne',
          Real.log_div hn0'.ne' (Nat.cast_pos.mpr hk0).ne']
        ring
      rw [hlog_inv]
      ring_nf
    rw [hp_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hterm_le : (∑ d : Fin (n / 2 + 1), if d.1 < d₀ then
      ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
        (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
          (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) ≤
      p ^ (-8 * C_LY * (d₀ : ℝ)) * partialTotalInfluence E M (noiseOperator n t f') := by
    rw [partialTotalInfluence_noiseOperator hE hM_le hM0 t f', Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    by_cases hd : d.1 < d₀
    · simp only [hd, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      have hcB : (0 : ℝ) ≤ cB B.1 :=
        Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
      have hEsq := hE.sq_nonneg (chiB (stdTop (show 2 * d.1 ≤ n by omega)))
      by_cases hB : ∀ i : Fin d.1, M ≤ (B.1 i : ℕ)
      · have hite : (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then (0 : ℝ) else
            (youngFourierCoeff f' B) ^ 2) = 0 := by split_ifs; rfl
        have hcnt0 : #(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; exact Nat.not_lt.mpr (hB i)
        rw [hite, zero_mul, zero_mul, hcnt0]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div]
        exact le_rfl
      · simp only [hB, ↓reduceIte]
        push Not at hB
        obtain ⟨i₀, hi₀⟩ := hB
        let r := #(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M)
        have hr_pos : 0 < r :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
        have hr_le : r ≤ M := by
          have hle1 : r ≤ d.1 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d.1)
          omega
        have hfac_ge : (1 : ℝ) ≤ (r : ℝ) * ((M : ℝ) + 1 - r) / M := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hM0), one_mul]
          have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
          have hrM : (r : ℝ) ≤ M := by exact_mod_cast hr_le
          nlinarith
        have hexp_inv : (1 : ℝ) ≤ p ^ (-8 * C_LY * (d₀ : ℝ)) *
            Real.exp (-2 * t * laplacianEigenvalue n d.1) := by
          have hinv_eq : p ^ (-8 * C_LY * (d₀ : ℝ)) = (p ^ (8 * C_LY * (d₀ : ℝ)))⁻¹ := by
            rw [← Real.rpow_neg hp_pos.le]; ring_nf
          rw [hinv_eq, ← div_eq_inv_mul,
            one_le_div (Real.rpow_pos_of_pos hp_pos _)]
          exact hexp_ge d hd
        have hprod_ge : (1 : ℝ) ≤ (p ^ (-8 * C_LY * (d₀ : ℝ)) *
            Real.exp (-2 * t * laplacianEigenvalue n d.1)) *
            ((r : ℝ) * ((M : ℝ) + 1 - r) / M) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (p ^ (-8 * C_LY * (d₀ : ℝ)) *
                Real.exp (-2 * t * laplacianEigenvalue n d.1)) *
                ((r : ℝ) * ((M : ℝ) + 1 - r) / M) := by gcongr
        calc (youngFourierCoeff f' B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)
            = 1 * ((youngFourierCoeff f' B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := (one_mul _).symm
          _ ≤ ((p ^ (-8 * C_LY * (d₀ : ℝ)) *
                Real.exp (-2 * t * laplacianEigenvalue n d.1)) *
                ((r : ℝ) * ((M : ℝ) + 1 - r) / M)) *
                ((youngFourierCoeff f' B) ^ 2 * (cB B.1 : ℝ) *
                  E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by
              gcongr
          _ = _ := by dsimp [r]; ring
    · simp only [hd, ↓reduceIte]
      have hp_nn : 0 ≤ p ^ (-8 * C_LY * (d₀ : ℝ)) := (Real.rpow_pos_of_pos hp_pos _).le
      refine mul_nonneg hp_nn (Finset.sum_nonneg fun B _ ↦ ?_)
      have hcB : (0 : ℝ) ≤ cB B.1 :=
        Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
      have hEsq := hE.sq_nonneg (chiB (stdTop (show 2 * d.1 ≤ n by omega)))
      have hexp_nn : 0 ≤ Real.exp (-2 * t * laplacianEigenvalue n d.1) := (Real.exp_pos _).le
      have hr_le : #(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) ≤ M := by
        have hle1 : #(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) ≤ d.1 :=
          (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d.1)
        omega
      have hr_nn : (0 : ℝ) ≤ (M : ℝ) + 1 -
          (#(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) : ℝ) := by
        have : (#(Finset.univ.filter fun i : Fin d.1 ↦ (B.1 i : ℕ) < M) : ℝ) ≤ M := by
          exact_mod_cast hr_le
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hexp_nn
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr_nn) (Nat.cast_nonneg _)))
        (sq_nonneg _)) hcB) hEsq
  have hsqrt_τ : Real.sqrt τ = p ^ ((8 * C_LY + 2) * (d₀ : ℝ)) := by
    dsimp [τ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]
    ring_nf
  have hp_comb : p ^ (-8 * C_LY * (d₀ : ℝ)) * Real.sqrt τ = p ^ (2 * (d₀ : ℝ)) := by
    rw [hsqrt_τ, ← Real.rpow_add hp_pos]
    ring_nf
  have hI_le_d₀ : I ≤ (d₀ : ℝ) * ε / 16 := by
    have h1 : 16 * I ≤ (d₀ : ℝ) * ε := (div_le_iff₀ hε).mp hd₀_ge_val
    linarith
  have hd₀_rpow : (d₀ : ℝ) ≤ 2 * p ^ (-(d₀ : ℝ)) :=
    htwo_le_rpow (d₀ : ℝ) (Nat.cast_nonneg d₀)
  have hp_final : p ^ (2 * (d₀ : ℝ)) * (d₀ : ℝ) ≤ 2 * p ^ (d₀ : ℝ) := by
    calc p ^ (2 * (d₀ : ℝ)) * (d₀ : ℝ)
        ≤ p ^ (2 * (d₀ : ℝ)) * (2 * p ^ (-(d₀ : ℝ))) := by gcongr
      _ = 2 * (p ^ (2 * (d₀ : ℝ)) * p ^ (-(d₀ : ℝ))) := by ring
      _ = 2 * p ^ (d₀ : ℝ) := by rw [← Real.rpow_add hp_pos]; ring_nf
  have hp_d₀_le : p ^ (d₀ : ℝ) ≤ (1 / 2 : ℝ) ^ 4 := by
    have h1 : p ^ (d₀ : ℝ) ≤ (1 / 2 : ℝ) ^ (d₀ : ℝ) :=
      Real.rpow_le_rpow hp_pos.le hp_le (Nat.cast_nonneg d₀)
    have h2 : (1 / 2 : ℝ) ^ (d₀ : ℝ) ≤ (1 / 2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast hd₀_ge4)
    have h3 : (1 / 2 : ℝ) ^ (4 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
    linarith
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp_nn : 0 ≤ p ^ (-8 * C_LY * (d₀ : ℝ)) := (Real.rpow_pos_of_pos hp_pos _).le
  calc (∑ d : Fin (n / 2 + 1), if d.1 < d₀ then
          ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
            (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
              (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0)
      ≤ p ^ (-8 * C_LY * (d₀ : ℝ)) * partialTotalInfluence E M (noiseOperator n t f') := hterm_le
    _ ≤ p ^ (-8 * C_LY * (d₀ : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt τ * I) :=
        mul_le_mul_of_nonneg_left hpt_bound hp_nn
    _ = 2 * Real.sqrt 2 * (p ^ (-8 * C_LY * (d₀ : ℝ)) * Real.sqrt τ) * I := by ring
    _ = 2 * Real.sqrt 2 * p ^ (2 * (d₀ : ℝ)) * I := by rw [hp_comb]
    _ ≤ 2 * 2 * p ^ (2 * (d₀ : ℝ)) * ((d₀ : ℝ) * ε / 16) := by gcongr
    _ = (p ^ (2 * (d₀ : ℝ)) * (d₀ : ℝ)) * (ε / 4) := by ring
    _ ≤ (2 * p ^ (d₀ : ℝ)) * (ε / 4) := by gcongr
    _ ≤ (2 * (1 / 2 : ℝ) ^ 4) * (ε / 4) := by gcongr
    _ = ε / 32 := by ring
    _ ≤ ε / 8 := by linarith

private theorem wimmer_friedgut_large_deg_bound
    {n k : ℕ} (hn0 : 0 < n) (hk : k ≤ n) {f' : MvPolynomial (Fin n) ℝ}
    (hf' : f' ∈ harmonicSubspace n)
    {ε : ℝ} (hε : 0 < ε) {d₀ : ℕ} (hd₀_pos : 0 < d₀) (hd₀_big : d₀ ≤ n / 2) (M : ℕ)
    (hd₀_ge_val : 16 * totalInfluence (sliceExpectation n k) f' / ε ≤ (d₀ : ℝ)) :
    (∑ d : Fin (n / 2 + 1), if d₀ ≤ d.1 then
      ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
        (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
          (cB B.1 : ℝ) *
          sliceExpectation n k ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) ≤
      ε / 8 := by
  let E := sliceExpectation n k
  have hE : IsExchangeable E := isExchangeable_sliceExpectation hk
  let I := totalInfluence E f'
  have hI_nn : 0 ≤ I := by
    dsimp [I]
    rw [totalInfluence, partialTotalInfluence]
    simp only [hn0.ne', ↓reduceIte]
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      (Nat.cast_nonneg n)
    split_ifs
    · rw [influence_def]; exact div_nonneg (hE.sq_nonneg _) (by norm_num)
    · exact le_rfl
  have hsub : (∑ d : Fin (n / 2 + 1), if d₀ ≤ d.1 then
      ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
        (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
          (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) ≤
      ((n : ℝ) / ((d₀ : ℝ) * ((n : ℝ) + 1 - d₀))) * I := by
    dsimp [I]
    rw [totalInfluence_eq hE hn0 hf', Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    by_cases hd : d₀ ≤ d.1
    · simp only [hd, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      have hcB : (0 : ℝ) ≤ cB B.1 :=
        Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
      have hEsq := hE.sq_nonneg (chiB (stdTop (show 2 * d.1 ≤ n by omega)))
      have hterm_le : (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
          (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) ≤
          (youngFourierCoeff f' B) ^ 2 * (cB B.1 : ℝ) *
            E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
        split_ifs
        · rw [zero_mul, zero_mul]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) hcB) hEsq
        · exact le_rfl
      have hden_pos : (0 : ℝ) < (d₀ : ℝ) * ((n : ℝ) + 1 - d₀) := by
        have h1 : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀_pos
        have h2 : (d₀ : ℝ) ≤ n := by exact_mod_cast (by omega : d₀ ≤ n)
        nlinarith
      have hfac : (1 : ℝ) ≤ ((n : ℝ) / ((d₀ : ℝ) * ((n : ℝ) + 1 - d₀))) *
          ((d.1 : ℝ) * ((n : ℝ) + 1 - d.1) / n) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
        have hsimp : ((n : ℝ) / ((d₀ : ℝ) * ((n : ℝ) + 1 - d₀))) *
            ((d.1 : ℝ) * ((n : ℝ) + 1 - d.1) / n) =
            ((d.1 : ℝ) * ((n : ℝ) + 1 - d.1)) / ((d₀ : ℝ) * ((n : ℝ) + 1 - d₀)) := by
          field_simp [hn_pos.ne']
        rw [hsimp, one_le_div hden_pos]
        have hdd : (d₀ : ℝ) ≤ d.1 := by exact_mod_cast hd
        have h2d : (d.1 : ℝ) + d₀ ≤ n := by exact_mod_cast (by have := d.2; omega : d.1 + d₀ ≤ n)
        nlinarith
      calc (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
            (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)
          ≤ 1 * ((youngFourierCoeff f' B) ^ 2 * (cB B.1 : ℝ) *
              E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by linarith
        _ ≤ ((n : ℝ) / ((d₀ : ℝ) * ((n : ℝ) + 1 - d₀))) *
              ((d.1 : ℝ) * ((n : ℝ) + 1 - d.1) / n) *
              ((youngFourierCoeff f' B) ^ 2 * (cB B.1 : ℝ) *
                E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2)) := by
            gcongr
        _ = _ := by ring
    · simp only [hd, ↓reduceIte]
      have hden_pos : (0 : ℝ) < (d₀ : ℝ) * ((n : ℝ) + 1 - d₀) := by
        have h1 : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀_pos
        have h2 : (d₀ : ℝ) ≤ n := by exact_mod_cast (by omega : d₀ ≤ n)
        nlinarith
      refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
        (Finset.sum_nonneg fun B _ ↦ ?_)
      have hcB : (0 : ℝ) ≤ cB B.1 :=
        Rat.cast_nonneg.mpr (le_trans zero_le_one (one_le_cB B.2))
      have hEsq := hE.sq_nonneg (chiB (stdTop (show 2 * d.1 ≤ n by omega)))
      have hsub_nn : (0 : ℝ) ≤ (n : ℝ) + 1 - d.1 := by
        have : (d.1 : ℝ) ≤ n := by exact_mod_cast (by have := d.2; omega : d.1 ≤ n)
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        hsub_nn) (Nat.cast_nonneg _)) (sq_nonneg _)) hcB) hEsq
  have hfac2 : (n : ℝ) / ((d₀ : ℝ) * ((n : ℝ) + 1 - d₀)) ≤ 2 / d₀ := by
    have hd_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀_pos
    have h2d : 2 * (d₀ : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * d₀ ≤ n)
    have hden_pos : (0 : ℝ) < (d₀ : ℝ) * ((n : ℝ) + 1 - d₀) := by nlinarith
    rw [div_le_div_iff₀ hden_pos hd_pos]
    nlinarith
  have h2I : 2 / (d₀ : ℝ) * I ≤ ε / 8 := by
    have hd_pos : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀_pos
    have h1 : 16 * I ≤ (d₀ : ℝ) * ε := (div_le_iff₀ hε).mp hd₀_ge_val
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  exact hsub.trans ((mul_le_mul_of_nonneg_right hfac2 hI_nn).trans h2I)

/-- **Theorem 6.3 (`thm:wimmer`, Wimmer–Friedgut theorem).** For `1 ≤ k ≤ n/2` with `p = k/n`,
under `LeeYauHypercontractivityHyp`, there exist universal constants `C₁, C₂ > 0` (depending only
on `C_LY`, independent of `n, k, f, ε`) such that for every Boolean harmonic polynomial `f` on
`slice n k` and every `ε > 0`, there exist a set `S : Finset (Fin n)` of size
`S.card ≤ C₁ * (k / n) ^ (-C₂ * totalInfluence (sliceExpectation n k) f / ε)` and a Boolean
function `g : ↥(slice n k) → ℝ` depending only on `S` (`DependsOnSlice n k g S`) that is
`ε`-close to `f` on `slice n k`. -/
theorem wimmer_friedgut_theorem (hLY : LeeYauHypercontractivityHyp) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n k : ℕ), 0 < k → 2 * k ≤ n →
        ∀ (f : MvPolynomial (Fin n) ℝ), f ∈ harmonicSubspace n →
          (∀ T : ↥(slice n k), eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ∈
            ({0, 1} : Set ℝ)) →
          ∀ ε : ℝ, 0 < ε →
            ∃ (S : Finset (Fin n)) (g : ↥(slice n k) → ℝ),
              (∀ T : ↥(slice n k), g T ∈ ({0, 1} : Set ℝ)) ∧
              DependsOnSlice n k g S ∧
              (S.card : ℝ) ≤
                C₁ * ((k : ℝ) / n) ^ (-C₂ * totalInfluence (sliceExpectation n k) f / ε) ∧
              ((#(Finset.univ.filter fun T : ↥(slice n k) ↦
                eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ≠ g T) : ℝ) /
                  (slice n k).card) ≤ ε := by
  obtain ⟨C_LY, hC_LY, hLY_spec⟩ := hLY
  refine ⟨80, 20 * (16 * C_LY + 5), by norm_num, by positivity, ?_⟩
  intro n k hk0 hk2 f hf hf_bool ε hε
  let E := sliceExpectation n k
  have hE : IsExchangeable E := isExchangeable_sliceExpectation (by omega : k ≤ n)
  let I := totalInfluence E f
  let p : ℝ := (k : ℝ) / n
  have hn0 : 0 < n := by omega
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hn0)
  have hp_le : p ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn0)]
    have : (2 : ℝ) * k ≤ n := by exact_mod_cast hk2
    linarith
  have hI_nn : 0 ≤ I := by
    dsimp [I]
    rw [totalInfluence, partialTotalInfluence]
    simp only [hn0.ne', ↓reduceIte]
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      (Nat.cast_nonneg n)
    split_ifs
    · rw [influence_def]
      exact div_nonneg (hE.sq_nonneg _) (by norm_num)
    · exact le_rfl
  have hpow_ge_one : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ p ^ (-x) := by
    intro x hx
    rw [Real.rpow_neg hp_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hp_pos x)]
    exact Real.rpow_le_one hp_pos.le (by linarith) hx
  have htwo_le_rpow : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * p ^ (-x) := by
    intro x hx
    have hexp : x * Real.log 2 + 1 ≤ Real.exp (x * Real.log 2) := by
      linarith [Real.add_one_le_exp (x * Real.log 2)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hlog4 : 1 < Real.log (2 ^ 2 : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        norm_num
        exact hexp1
      rw [Real.log_pow] at hlog4
      norm_num at hlog4
      linarith
    have hx_le : x ≤ 2 * (2 : ℝ) ^ x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) x]
      nlinarith
    have h2p : (2 : ℝ) ^ x ≤ p ^ (-x) := by
      rw [Real.rpow_neg hp_pos.le, ← Real.inv_rpow hp_pos.le]
      refine Real.rpow_le_rpow (by norm_num) ?_ hx
      rw [le_inv_comm₀ (by norm_num) hp_pos]
      simpa using hp_le
    linarith
  -- Case 1: 1 ≤ ε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, fun _ ↦ 0, fun _ ↦ Or.inl rfl, fun _ _ _ _ _ ↦ rfl, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hle : (#(Finset.univ.filter fun T : ↥(slice n k) ↦
          eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ≠ 0) : ℝ) ≤ (slice n k).card := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      have hcard_pos : (0 : ℝ) < (slice n k).card := by
        rw [card_slice]; exact_mod_cast Nat.choose_pos (by omega)
      rw [div_le_iff₀ hcard_pos]
      nlinarith
  push Not at hε1
  -- Case 2: I < ε / 4 (Poincaré inequality)
  by_cases hI_small : I < ε / 4
  · let g : ↥(slice n k) → ℝ := fun _ ↦ if (1 / 2 : ℝ) ≤ E f then 1 else 0
    refine ⟨∅, g, fun _ ↦ by dsimp [g]; split_ifs <;> simp, fun _ _ _ _ _ ↦ rfl, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · have hprob := prob_ne_le_four_mul_sq (by omega : k ≤ n) f (C (E f)) hf_bool
      simp only [eval_C] at hprob
      have hPoin := (poincare_inequality hE hn0 hf le_rfl).1
      exact hprob.trans (by linarith)
  push Not at hI_small
  -- Case 3: d₀ > n / 2
  let d₀ : ℕ := Nat.ceil (16 * I / ε)
  have hd₀_ge_val : 16 * I / ε ≤ (d₀ : ℝ) := Nat.le_ceil _
  have hd₀_lt_val : (d₀ : ℝ) < 16 * I / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hI_div_ge : (1 / 4 : ℝ) ≤ I / ε := by rw [le_div_iff₀ hε]; linarith
  have hd₀_ge4 : 4 ≤ d₀ := by
    have : (4 : ℝ) ≤ 16 * I / ε := by rw [le_div_iff₀ hε]; linarith
    exact_mod_cast this.trans hd₀_ge_val
  have hd₀_le_20 : (d₀ : ℝ) ≤ 20 * I / ε := by
    have h1 : 16 * I / ε + 1 ≤ 20 * I / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  by_cases hd₀_big : n / 2 < d₀
  · refine ⟨Finset.univ, fun T ↦ eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f, hf_bool,
      fun i _ hi ↦ absurd (Finset.mem_univ i) hi, ?_, ?_⟩
    · have hn_lt : (n : ℝ) < 2 * (d₀ : ℝ) := by exact_mod_cast (by omega : n < 2 * d₀)
      have hn_le : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ 40 * (I / ε) := by
        rw [Finset.card_fin]
        have h20 : (d₀ : ℝ) ≤ 20 * (I / ε) := by rw [← mul_div_assoc]; exact hd₀_le_20
        linarith
      have hrpow_mono : p ^ (-(I / ε)) ≤ p ^ (-(20 * (16 * C_LY + 5) * I / ε)) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hp_pos.le,
          inv_le_inv₀ (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hp_pos _)]
        refine Real.rpow_le_rpow_of_exponent_ge hp_pos (by linarith) ?_
        have hC2_ge1 : (1 : ℝ) ≤ 20 * (16 * C_LY + 5) := by linarith
        rw [mul_div_assoc]
        nlinarith [div_nonneg hI_nn hε.le]
      have h1 := htwo_le_rpow (I / ε) (div_nonneg hI_nn hε.le)
      have hmul : 40 * (I / ε) ≤ 80 * p ^ (-(20 * (16 * C_LY + 5) * I / ε)) := by linarith
      calc (Finset.univ.card : ℝ) ≤ 40 * (I / ε) := hn_le
        _ ≤ 80 * p ^ (-(20 * (16 * C_LY + 5) * I / ε)) := hmul
        _ = 80 * p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by ring_nf
    · simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      exact hε.le
  push Not at hd₀_big
  -- Now 2 * d₀ ≤ n and 8 ≤ n
  let τ : ℝ := p ^ ((16 * C_LY + 4) * (d₀ : ℝ))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hp_pos _
  obtain ⟨S, hS_card, hS_inf⟩ := influence_important_coords hE f hτ_pos
  -- Case 4: S.card > n / 2
  by_cases hm_big : n / 2 < S.card
  · refine ⟨Finset.univ, fun T ↦ eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f, hf_bool,
      fun i _ hi ↦ absurd (Finset.mem_univ i) hi, ?_, ?_⟩
    · have hn_lt : (n : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast (by omega : n < 2 * S.card)
      have hI_le_d₀ : I ≤ (d₀ : ℝ) := by
        have h1 : 16 * I ≤ (d₀ : ℝ) * ε := (div_le_iff₀ hε).mp hd₀_ge_val
        nlinarith
      have hI_le_rpow : I ≤ 2 * p ^ (-(d₀ : ℝ)) :=
        hI_le_d₀.trans (htwo_le_rpow (d₀ : ℝ) (Nat.cast_nonneg d₀))
      have hτ_inv : (1 : ℝ) / τ = p ^ (-(16 * C_LY + 4) * (d₀ : ℝ)) := by
        dsimp [τ]
        rw [one_div, ← Real.rpow_neg hp_pos.le]
        ring_nf
      have hprod : p ^ (-(d₀ : ℝ)) * p ^ (-(16 * C_LY + 4) * (d₀ : ℝ)) =
          p ^ (-(16 * C_LY + 5) * (d₀ : ℝ)) := by
        rw [← Real.rpow_add hp_pos]
        ring_nf
      have hrpow_mono : p ^ (-(16 * C_LY + 5) * (d₀ : ℝ)) ≤
          p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by
        have hneg_eq : -(16 * C_LY + 5) * (d₀ : ℝ) = -((16 * C_LY + 5) * (d₀ : ℝ)) := by ring
        have hneg_eq2 : -(20 * (16 * C_LY + 5)) * I / ε =
            -(20 * (16 * C_LY + 5) * I / ε) := by ring
        rw [hneg_eq, hneg_eq2, Real.rpow_neg hp_pos.le, Real.rpow_neg hp_pos.le,
          inv_le_inv₀ (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hp_pos _)]
        refine Real.rpow_le_rpow_of_exponent_ge hp_pos (by linarith) ?_
        have : (16 * C_LY + 5) * (d₀ : ℝ) ≤ 20 * (16 * C_LY + 5) * I / ε := by
          have hc : 0 ≤ 16 * C_LY + 5 := by linarith
          calc (16 * C_LY + 5) * (d₀ : ℝ)
              ≤ (16 * C_LY + 5) * (20 * I / ε) := mul_le_mul_of_nonneg_left hd₀_le_20 hc
            _ = 20 * (16 * C_LY + 5) * I / ε := by ring
        exact this
      have hn_le : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤
          72 * p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by
        rw [Finset.card_fin]
        calc (n : ℝ) ≤ 2 * (S.card : ℝ) := hn_lt.le
          _ ≤ 2 * (18 * I / τ) := by linarith
          _ = 36 * I * (1 / τ) := by ring
          _ ≤ 36 * (2 * p ^ (-(d₀ : ℝ))) * p ^ (-(16 * C_LY + 4) * (d₀ : ℝ)) := by
              rw [hτ_inv]
              gcongr
          _ = 72 * (p ^ (-(d₀ : ℝ)) * p ^ (-(16 * C_LY + 4) * (d₀ : ℝ))) := by ring
          _ = 72 * p ^ (-(16 * C_LY + 5) * (d₀ : ℝ)) := by rw [hprod]
          _ ≤ 72 * p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by gcongr
      exact hn_le.trans (by gcongr; norm_num)
    · simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      exact hε.le
  push Not at hm_big
  -- Case 5: m ≤ n / 2 and d₀ ≤ n / 2
  let m := S.card
  let M := n - m
  have hM_le : M ≤ n := Nat.sub_le n m
  have hM_ge : n ≤ 2 * M := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨π, hπ⟩ := permAvoidFinset S
  let f' : MvPolynomial (Fin n) ℝ := rename π f
  have hf' : f' ∈ harmonicSubspace n := rename_mem_harmonicSubspace π hf
  let h' : MvPolynomial (Fin n) ℝ := avgOverFirst M hM_le f'
  have hh' : h' ∈ harmonicSubspace n := avgOverFirst_mem_harmonicSubspace hM_le hf'
  let h : MvPolynomial (Fin n) ℝ := rename π.symm h'
  let g : ↥(slice n k) → ℝ := fun T ↦
    if (1 / 2 : ℝ) ≤ eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) h then 1 else 0
  refine ⟨S, g, fun _ ↦ by dsimp [g]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · -- DependsOnSlice n k g S
    intro i j hi hj T
    dsimp [g]
    have hhi : (π i : ℕ) < M := (hπ i).mp hi
    have hhj : (π j : ℕ) < M := (hπ j).mp hj
    have hren : rename (Equiv.swap i j) h = h := by
      dsimp [h, h']
      have hconj : (Equiv.swap i j : Fin n → Fin n) ∘ ⇑π.symm =
          ⇑π.symm ∘ ⇑(Equiv.swap (π i) (π j)) := by
        ext x
        dsimp only [Function.comp_apply]
        by_cases hx : x = π i
        · subst hx; simp
        · by_cases hxj : x = π j
          · subst hxj; simp
          · have h1 : π.symm x ≠ i := fun h ↦ hx (by rw [← h, π.apply_symm_apply])
            have h2 : π.symm x ≠ j := fun h ↦ hxj (by rw [← h, π.apply_symm_apply])
            exact congrArg Fin.val (by
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx hxj])
      rw [rename_rename, hconj, ← rename_rename, avgOverFirst_rename_swap hM_le f' hhi hhj]
    have heval : eval (fun l ↦ if l ∈ T.1.map (Equiv.swap i j).toEmbedding then (1 : ℝ) else 0) h =
        eval (fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0) h := by
      conv_rhs => rw [← hren, eval_rename]
      refine congrArg (fun x ↦ eval x h) (funext fun l ↦ ?_)
      simp only [Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
      congr 1
      exact propext ⟨fun ⟨a, ha, haeq⟩ ↦ (haeq ▸ Equiv.swap_apply_self i j a) ▸ ha,
        fun hl ↦ ⟨Equiv.swap i j l, hl, Equiv.swap_apply_self _ _ _⟩⟩
    rw [heval]
  · -- S.card bound
    have hI_le_d₀ : I ≤ (d₀ : ℝ) := by
      have h1 : 16 * I ≤ (d₀ : ℝ) * ε := (div_le_iff₀ hε).mp hd₀_ge_val
      nlinarith
    have hτ_inv : (1 : ℝ) / τ = p ^ (-(16 * C_LY + 4) * (d₀ : ℝ)) := by
      dsimp [τ]
      rw [one_div, ← Real.rpow_neg hp_pos.le]
      ring_nf
    have hprod : p ^ (-(d₀ : ℝ)) * p ^ (-(16 * C_LY + 4) * (d₀ : ℝ)) =
        p ^ (-(16 * C_LY + 5) * (d₀ : ℝ)) := by
      rw [← Real.rpow_add hp_pos]
      ring_nf
    have hrpow_mono : p ^ (-(16 * C_LY + 5) * (d₀ : ℝ)) ≤
        p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by
      have hneg_eq : -(16 * C_LY + 5) * (d₀ : ℝ) = -((16 * C_LY + 5) * (d₀ : ℝ)) := by ring
      have hneg_eq2 : -(20 * (16 * C_LY + 5)) * I / ε =
          -(20 * (16 * C_LY + 5) * I / ε) := by ring
      rw [hneg_eq, hneg_eq2, Real.rpow_neg hp_pos.le, Real.rpow_neg hp_pos.le,
        inv_le_inv₀ (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hp_pos _)]
      refine Real.rpow_le_rpow_of_exponent_ge hp_pos (by linarith) ?_
      have hc : 0 ≤ 16 * C_LY + 5 := by linarith
      calc (16 * C_LY + 5) * (d₀ : ℝ)
          ≤ (16 * C_LY + 5) * (20 * I / ε) := mul_le_mul_of_nonneg_left hd₀_le_20 hc
        _ = 20 * (16 * C_LY + 5) * I / ε := by ring
    calc (S.card : ℝ) ≤ 18 * I / τ := hS_card
      _ = 18 * I * (1 / τ) := by ring
      _ ≤ 18 * (2 * p ^ (-(d₀ : ℝ))) * p ^ (-(16 * C_LY + 4) * (d₀ : ℝ)) := by
          rw [hτ_inv]
          have hI_rpow : I ≤ 2 * p ^ (-(d₀ : ℝ)) :=
            hI_le_d₀.trans (htwo_le_rpow (d₀ : ℝ) (Nat.cast_nonneg d₀))
          gcongr
      _ = 36 * p ^ (-(16 * C_LY + 5) * (d₀ : ℝ)) := by rw [← hprod]; ring
      _ ≤ 80 * p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by
          calc 36 * p ^ (-(16 * C_LY + 5) * (d₀ : ℝ))
              ≤ 36 * p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by gcongr
            _ ≤ 80 * p ^ (-(20 * (16 * C_LY + 5)) * I / ε) := by gcongr; norm_num
  · -- Closeness bound: Pr[f ≠ g] ≤ ε
    have hprob := prob_ne_le_four_mul_sq (by omega : k ≤ n) f h hf_bool
    have hE_eq : E ((f - h) ^ 2) = E ((f' - h') ^ 2) := by
      have hfh : (f - h) ^ 2 = rename π.symm ((f' - h') ^ 2) := by
        dsimp [f', h]
        rw [map_pow, map_sub, rename_rename]
        have hid : (⇑π.symm ∘ ⇑π : Fin n → Fin n) = id := funext π.symm_apply_apply
        simp [hid]
      rw [hfh]
      exact hE.map_rename π.symm ((f' - h') ^ 2)
    have hL2 : E ((f' - h') ^ 2) =
        ∑ d : Fin (n / 2 + 1), ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
          (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
            (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) := by
      rw [hE.norm_sq_eq_sum_youngFourierCoeff ((harmonicSubspace n).sub_mem hf' hh')]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [youngFourierCoeff_sub_avgOverFirst hM_le hf' (by omega) B]
      split_ifs <;> ring
    -- Split into large degrees (d₀ ≤ d.1) and small degrees (d.1 < d₀)
    have hsplit : E ((f' - h') ^ 2) =
        (∑ d : Fin (n / 2 + 1), if d₀ ≤ d.1 then
          ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
            (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
              (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) +
        (∑ d : Fin (n / 2 + 1), if d.1 < d₀ then
          ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
            (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
              (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) := by
      rw [hL2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : d₀ ≤ d.1
      · simp [hd, Nat.not_lt.mpr hd]
      · simp [hd, Nat.lt_of_not_le hd]
    -- Bound 1: large degrees ≤ ε / 8
    have hI'_eq : totalInfluence E f' = I := isExchangeable_totalInfluence_rename hE π f
    have hlarge : (∑ d : Fin (n / 2 + 1), if d₀ ≤ d.1 then
        ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
          (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
            (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) ≤
        ε / 8 :=
      wimmer_friedgut_large_deg_bound hn0 (by omega) hf' hε (by omega : 0 < d₀) hd₀_big M
        (by rw [hI'_eq]; exact hd₀_ge_val)
    -- Bound 2: small degrees ≤ ε / 8 via Lee–Yau
    have hinf_lt : ∀ i j : Fin n, (i : ℕ) < M → (j : ℕ) < M → influence E i j f' < τ := by
      intro i j hi hj
      dsimp [f']
      rw [isExchangeable_influence_rename hE π]
      have hiS : π.symm i ∉ S := by
        rw [hπ, π.apply_symm_apply]
        exact hi
      have hjS : π.symm j ∉ S := by
        rw [hπ, π.apply_symm_apply]
        exact hj
      exact hS_inf (π.symm i) hiS (π.symm j) hjS
    have hf'_bool : ∀ T : ↥(slice n k),
        eval (fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0) f' ∈ ({0, 1} : Set ℝ) := by
      intro T
      have hmem_T : T.1.map π.symm.toEmbedding ∈ slice n k := by
        rw [mem_slice, Finset.card_map]; exact mem_slice.mp T.2
      have hev : eval (fun l ↦ if l ∈ T.1 then (1 : ℝ) else 0) f' =
          eval (fun l ↦ if l ∈ (T.1.map π.symm.toEmbedding) then (1 : ℝ) else 0) f := by
        dsimp [f']
        rw [eval_rename]
        refine congrArg (fun x ↦ eval x f) (funext fun l ↦ ?_)
        simp only [Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
        congr 1
        exact propext ⟨fun hl ↦ ⟨π l, hl, π.symm_apply_apply l⟩,
          fun ⟨a, ha, haeq⟩ ↦ (π.eq_symm_apply.mp haeq.symm) ▸ ha⟩
      rw [hev]
      exact hf_bool ⟨T.1.map π.symm.toEmbedding, hmem_T⟩
    have hsmall : (∑ d : Fin (n / 2 + 1), if d.1 < d₀ then
        ∑ B : {B : Fin d.1 → Fin n // IsTopSet B},
          (if ∀ i : Fin d.1, M ≤ (B.1 i : ℕ) then 0 else (youngFourierCoeff f' B) ^ 2) *
            (cB B.1 : ℝ) * E ((chiB (stdTop (show 2 * d.1 ≤ n by omega))) ^ 2) else 0) ≤
        ε / 8 :=
      wimmer_friedgut_small_deg_bound hC_LY hLY_spec hk0 hk2 hf' hf'_bool hε hd₀_ge4
        hd₀_big hM_le hM_ge hM0 (by rw [hI'_eq]; exact hd₀_ge_val) hinf_lt
    calc (#(Finset.univ.filter fun T : ↥(slice n k) ↦
            eval (fun i ↦ if i ∈ T.1 then (1 : ℝ) else 0) f ≠ g T) : ℝ) / (slice n k).card
        ≤ 4 * E ((f - h) ^ 2) := hprob
      _ = 4 * E ((f' - h') ^ 2) := by rw [hE_eq]
      _ ≤ 4 * (ε / 8 + ε / 8) := by rw [hsplit]; linarith
      _ = ε := by ring

end Papers.arxiv_1406_0142
