module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021). Original
paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1404_3044.PseudoDiffOp

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# $\Delta$-Wronskian Determinants, Difference-to-Shift Equivalence, and Sylvester-Wronskian Identity

This module establishes the foundational determinantal calculus for the forward-difference
$\Delta$-Wronskian
$$W_m^\Delta(q_1, \dots, q_m) = \det \big(\Delta^{i-1} q_j\big)_{1 \le i, j \le m}$$
over a commutative ring $R$ (and over a difference field $(K, \sigma)$) with shift automorphism
$\sigma : R \simeq+* R$ and forward-difference operator $\Delta(a) = \sigma(a) - a$.

## Main declarations

* `Papers.«arxiv-1404.3044».casoratiMatrix`, `Papers.«arxiv-1404.3044».casorati`,
  `Papers.«arxiv-1404.3044».casorati_ne_zero_iff`: shift Casorati matrix, determinant, and
  fixed-field linear independence criterion.
* `Papers.«arxiv-1404.3044».wronskianMatrix`, `Papers.«arxiv-1404.3044».wronskian`: the $m \times m$
  $\Delta$-Wronskian matrix and determinant.
* `Papers.«arxiv-1404.3044».wronskian_eq_casorati`: identity showing that the $\Delta$-Wronskian
  equals the Casorati determinant $\det(\sigma^{i-1} q_j)$ identically over every commutative ring
  $R$ (via the lower-triangular unit-diagonal binomial row transformation).
* `Papers.«arxiv-1404.3044».wronskian_empty`, `Papers.«arxiv-1404.3044».wronskian_singleton`,
  `Papers.«arxiv-1404.3044».wronskian_fin_two`: low-order evaluations including
  $W_2^\Delta(f_1, f_2) = f_1 \Delta f_2 - f_2 \Delta f_1$.
* `Papers.«arxiv-1404.3044».wronskian_ne_zero_iff_linearIndependent`: over a difference field
  $(K, \sigma)$, $W_m^\Delta(f_1, \dots, f_m) \neq 0$ if and only if $f_1, \dots, f_m$ are
  linearly independent over the fixed subfield $K^\sigma$.
* `Papers.«arxiv-1404.3044».gaugeEval`: the Wronskian ratio
  $T_m(h) = W_{m+1}^\Delta(q_1, \dots, q_m, h) / W_m^\Delta(q_1, \dots, q_m)$.
* `Papers.«arxiv-1404.3044».wronskian_gaugeEval_eq_div`: the exact discrete Sylvester-Wronskian
  identity
  $$W_r^\Delta(T_m(g_1), \dots, T_m(g_r)) =
    \frac{W_{m+r}^\Delta(q_1, \dots, q_m, g_1, \dots, g_r)}{W_m^\Delta(q_1, \dots, q_m)}$$
  over any difference field $(K, \sigma)$ whenever $W_m^\Delta(q_1, \dots, q_m) \neq 0$,
  establishing the equivalence between equations (3.3) and (3.4) in Theorem 3.1.
* `Papers.«arxiv-1404.3044».wronskian_gaugeEval_ne_unscaled`,
  `Papers.«arxiv-1404.3044».wronskian_gaugeEval_ne_unscaled_witness`: general sharpness theorem and
  concrete inhabited witness showing that the factor $1 / W_m^\Delta(q_1, \dots, q_m)$ in the
  Sylvester-Wronskian identity cannot be omitted as printed in equation (3.6) of the proof of
  Theorem 3.1.

## Source correspondence

* Section 2 (eq. (2.15)) and Section 3 (Theorem 3.1, eqs. (3.3)–(3.4), (3.6)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`):
  - eq. (2.15): `Papers.«arxiv-1404.3044».wronskianMatrix`,
    `Papers.«arxiv-1404.3044».wronskian`, `Papers.«arxiv-1404.3044».wronskian_fin_two`.
  - eq. (3.3) $\iff$ eq. (3.4):
    `Papers.«arxiv-1404.3044».wronskian_gaugeEval_eq_div`,
    `Papers.«arxiv-1404.3044».wronskian_append_eq_zero_iff`.

## Formalization notes

In the proof of Theorem 3.1 (eq. (3.6), lines 296–300 of the compiled source), the Wronskian
identity is printed without the dividing factor $W_m^\Delta(f_1, \dots, f_m)$ on the right-hand
side (and with index typos $W_{m+M+1}^\Delta$ on the left and $W_m$ on the right). The exact
identity is
$$W_{M+1}^\Delta\left(\frac{W_{m+1}^\Delta(f_1, \dots, f_m, g_1)}{W_m^\Delta(f_1, \dots, f_m)},
  \dots, \frac{W_{m+1}^\Delta(f_1, \dots, f_m, g_{M+1})}{W_m^\Delta(f_1, \dots, f_m)}\right)
  = \frac{W_{m+M+1}^\Delta(f_1, \dots, f_m, g_1, \dots, g_{M+1})}{W_m^\Delta(f_1, \dots, f_m)},$$
which still gives the stated zero-equivalence `wronskian_append_eq_zero_iff` whenever
$W_m^\Delta(f_1, \dots, f_m) \neq 0$. The discrepancy in the unscaled identity is witnessed by
`Papers.«arxiv-1404.3044».wronskian_gaugeEval_ne_unscaled` and concretely inhabited by
`Papers.«arxiv-1404.3044».wronskian_gaugeEval_ne_unscaled_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset Matrix

section CasoratiCore

/-- The $m \times m$ Casorati shift matrix $(\sigma^i(f_j))_{0 \le i, j < m}$ for a ring
endomorphism $\sigma : R \to+* R$. -/
def casoratiMatrix {R : Type*} [Semiring R] (σ : R →+* R) {m : ℕ} (f : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ (σ^[i.val]) (f j)

@[simp, grind =]
theorem casoratiMatrix_apply {R : Type*} [Semiring R] (σ : R →+* R) {m : ℕ} (f : Fin m → R)
    (i j : Fin m) :
    casoratiMatrix σ f i j = (σ^[i.val]) (f j) := rfl

/-- The Casorati determinant $\det(\sigma^i(f_j))_{0 \le i, j < m}$. -/
def casorati {R : Type*} [CommRing R] (σ : R →+* R) {m : ℕ} (f : Fin m → R) : R :=
  (casoratiMatrix σ f).det

/-- Definitional equation for `casorati`. -/
theorem casorati_def {R : Type*} [CommRing R] (σ : R →+* R) {m : ℕ} (f : Fin m → R) :
    casorati σ f = (casoratiMatrix σ f).det := rfl

@[simp]
theorem casorati_empty {R : Type*} [CommRing R] (σ : R →+* R) (f : Fin 0 → R) :
    casorati σ f = 1 :=
  Matrix.det_fin_zero

private lemma iterate_sum_smul_of_fix {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (σ : R →+* R) (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {ι : Type*} (s : Finset ι) (c : ι → k) (f : ι → R) (m : ℕ) :
    (σ^[m]) (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • (σ^[m]) (f i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hfix, ← Function.iterate_succ_apply' (f := σ),
      ← Algebra.smul_def]

private theorem linearIndependent_of_casorati_ne_zero {F₀ K : Type*} [Field F₀] [Field K]
    [Algebra F₀ K] (σ : K →+* K)
    (hfix : ∀ c : F₀, σ (algebraMap F₀ K c) = algebraMap F₀ K c)
    {m : ℕ} {f : Fin m → K} (hc : casorati σ f ≠ 0) :
    LinearIndependent F₀ f := by
  classical
  rw [casorati_def] at hc
  apply Fintype.linearIndependent_iff.mpr
  intro a hab j
  apply FaithfulSMul.algebraMap_injective F₀ K
  have hjets : casoratiMatrix σ f *ᵥ (fun l ↦ algebraMap F₀ K (a l)) = 0 := by
    ext i
    have h := congrArg (σ^[i.val]) hab
    rw [iterate_sum_smul_of_fix σ hfix, iterate_map_zero] at h
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm] using h
  simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hc hjets) j

private theorem exists_smul_eq_zero_of_casorati_eq_zero {F₀ K : Type*} [Field F₀] [Field K]
    [Algebra F₀ K] (σ : K →+* K)
    (hconst : ∀ x : K, σ x = x → ∃ c : F₀, algebraMap F₀ K c = x) {m : ℕ}
    {f : Fin (m + 1) → K}
    (hN : (casoratiMatrix σ (fun j : Fin m ↦ f j.castSucc)).det ≠ 0)
    (hdet : (casoratiMatrix σ f).det = 0) :
    ∃ a : Fin (m + 1) → F₀, ∑ j, a j • f j = 0 ∧ algebraMap F₀ K (a (Fin.last m)) = 1 := by
  classical
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := casoratiMatrix σ f
  let N : Matrix (Fin m) (Fin m) K := casoratiMatrix σ (fun j : Fin m ↦ f j.castSucc)
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (i : Fin (m + 1)) : ∑ j, M i j * c j = 0 := congrFun hMc i
  have hlast : c (Fin.last m) ≠ 0 := by
    intro hz
    have hNc : N *ᵥ (fun j ↦ c j.castSucc) = 0 := by
      ext i
      have h := hrow i.castSucc
      simpa [Fin.sum_univ_castSucc, hz, M, N, Matrix.mulVec, dotProduct] using h
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hN hNc
    apply hc
    ext j
    exact Fin.lastCases hz (fun i ↦ congrFun hzero i) j
  let b : Fin (m + 1) → K := fun j ↦ c j / c (Fin.last m)
  have hb : b (Fin.last m) = 1 := div_self hlast
  have hMb (i : Fin (m + 1)) : ∑ j, M i j * b j = 0 := by
    simp_rw [b, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hrow, zero_mul]
  have hNσdet : (σ.mapMatrix N).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h0 ↦ hN (σ.injective (by simpa using h0))
  have hdiff : σ.mapMatrix N *ᵥ (fun j : Fin m ↦ σ (b j.castSucc) - b j.castSucc) = 0 := by
    ext i
    have hσ := congrArg σ (hMb i.castSucc)
    have hnext := hMb i.succ
    have hshift (j : Fin (m + 1)) : σ (M i.castSucc j) = M i.succ j := by
      simp [M, Function.iterate_succ_apply']
    have hσ' : ∑ j, M i.succ j * σ (b j) = 0 := by
      simpa only [map_sum, map_mul, hshift, map_zero] using hσ
    have hsub : ∑ j : Fin (m + 1), M i.succ j * (σ (b j) - b j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hσ', hnext, sub_self]
    rw [Fin.sum_univ_castSucc, hb, map_one, sub_self, mul_zero, add_zero] at hsub
    have hNentry (j : Fin m) : (σ.mapMatrix N) i j = M i.succ j.castSucc := by
      simp [M, N, Function.iterate_succ_apply']
    simpa [Matrix.mulVec, dotProduct, hNentry] using hsub
  have hdiff_zero := Matrix.eq_zero_of_mulVec_eq_zero hNσdet hdiff
  have hfix_b (j : Fin (m + 1)) : σ (b j) = b j := by
    refine Fin.lastCases ?_ (fun i ↦ sub_eq_zero.mp (congrFun hdiff_zero i)) j
    rw [hb, map_one]
  choose a ha using fun j ↦ hconst (b j) (hfix_b j)
  have hrel : ∑ j, a j • f j = 0 := by
    simpa [M, ← ha, Algebra.smul_def, mul_comm] using hMb 0
  exact ⟨a, hrel, by rw [ha, hb]⟩

private theorem casorati_ne_zero_of_linearIndependent {F₀ K : Type*} [Field F₀] [Field K]
    [Algebra F₀ K] (σ : K →+* K)
    (hconst : ∀ x : K, σ x = x → ∃ c : F₀, algebraMap F₀ K c = x)
    {m : ℕ} {f : Fin m → K} (hf : LinearIndependent F₀ f) :
    casorati σ f ≠ 0 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    intro hdet
    rw [casorati_def] at hdet
    have hN : (casoratiMatrix σ (fun j : Fin m ↦ f j.castSucc)).det ≠ 0 := by
      simpa only [casorati_def, Function.comp_def] using
        ih (hf.comp Fin.castSucc (Fin.castSucc_injective m))
    obtain ⟨a, hrel, hlast⟩ := exists_smul_eq_zero_of_casorati_eq_zero σ hconst hN hdet
    have hazero := Fintype.linearIndependent_iff.mp hf a hrel (Fin.last m)
    simp [hazero] at hlast

/-- Field-level Casorati criterion: if the image of a field $F_0$ in $K$ equals the fixed locus of
$\sigma : K \to+* K$, then `casorati σ f ≠ 0` if and only if $f$ is linearly independent over
$F_0$. -/
theorem casorati_ne_zero_iff {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K] (σ : K →+* K)
    (hfix : ∀ x : K, σ x = x ↔ ∃ c : F₀, algebraMap F₀ K c = x)
    {m : ℕ} (f : Fin m → K) :
    casorati σ f ≠ 0 ↔ LinearIndependent F₀ f :=
  ⟨linearIndependent_of_casorati_ne_zero σ (fun c ↦ (hfix (algebraMap F₀ K c)).mpr ⟨c, rfl⟩),
    casorati_ne_zero_of_linearIndependent σ fun x hx ↦ (hfix x).mp hx⟩

end CasoratiCore

section WronskianRing

variable {R : Type*} [CommRing R] (σ : R ≃+* R)

/-- The $m \times m$ $\Delta$-Wronskian matrix whose $(i, j)$ entry is $\Delta^i(f_j)$. -/
def wronskianMatrix {m : ℕ} (f : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ (fwdDiff σ)^[i.val] (f j)

/-- Definitional equation for `wronskianMatrix`. -/
theorem wronskianMatrix_def {m : ℕ} (f : Fin m → R) :
    wronskianMatrix σ f = Matrix.of fun i j ↦ (fwdDiff σ)^[i.val] (f j) := rfl

@[simp, grind =]
theorem wronskianMatrix_apply {m : ℕ} (f : Fin m → R) (i j : Fin m) :
    wronskianMatrix σ f i j = (fwdDiff σ)^[i.val] (f j) := rfl

/-- The $\Delta$-Wronskian determinant $W_m^\Delta(f_1, \dots, f_m) = \det(\Delta^i f_j)$. -/
def wronskian {m : ℕ} (f : Fin m → R) : R :=
  (wronskianMatrix σ f).det

/-- Definitional equation for `wronskian`. -/
theorem wronskian_def {m : ℕ} (f : Fin m → R) :
    wronskian σ f = (wronskianMatrix σ f).det := rfl

@[simp]
theorem wronskian_empty (f : Fin 0 → R) : wronskian σ f = 1 :=
  Matrix.det_fin_zero

@[simp]
theorem wronskian_singleton (f : Fin 1 → R) : wronskian σ f = f 0 := by
  rw [wronskian_def, Matrix.det_fin_one, wronskianMatrix_apply]
  rfl

/-- Explicit $2 \times 2$ $\Delta$-Wronskian:
$W_2^\Delta(f_1, f_2) = f_1 \Delta f_2 - f_2 \Delta f_1$. -/
theorem wronskian_fin_two (f : Fin 2 → R) :
    wronskian σ f = f 0 * fwdDiff σ (f 1) - f 1 * fwdDiff σ (f 0) := by
  rw [wronskian_def, Matrix.det_fin_two]
  simp only [wronskianMatrix_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero_apply,
    Function.iterate_one]

/-- The lower-triangular unit-diagonal alternating binomial matrix relating the $\Delta$-Wronskian
matrix to the $\sigma$-Casorati matrix: $W_m^\Delta(f) = L_m \cdot C_m^\sigma(f)$. -/
def diffToShiftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then (-1 : R) ^ (i.val - j.val) * (i.val.choose j.val : R) else 0

@[simp, grind =]
theorem diffToShiftMatrix_apply (m : ℕ) (i j : Fin m) :
    diffToShiftMatrix (R := R) m i j =
      if j.val ≤ i.val then (-1 : R) ^ (i.val - j.val) * (i.val.choose j.val : R) else 0 := rfl

private lemma det_diffToShiftMatrix (m : ℕ) : (diffToShiftMatrix (R := R) m).det = 1 := by
  rw [← Matrix.det_transpose]
  have htri :
      (diffToShiftMatrix (R := R) m)ᵀ.BlockTriangular (fun i : Fin m ↦ (i.val : ℕ)) := by
    intro i j hij
    change j.val < i.val at hij
    have hnot : ¬ i.val ≤ j.val := Nat.not_le.mpr hij
    simp only [Matrix.transpose_apply, diffToShiftMatrix_apply, hnot, ↓reduceIte]
  rw [htri.det]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hdiag : (diffToShiftMatrix (R := R) m)ᵀ.toSquareBlock (fun k : Fin m ↦ k.val) i =
      Matrix.of fun (_ _ : {k : Fin m // k.val = i}) ↦ (1 : R) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have hab : a = b := Fin.ext (ha.trans hb.symm)
    subst hab
    simp [Matrix.toSquareBlock_def, Matrix.transpose_apply, diffToShiftMatrix_apply]
  rw [hdiag]
  by_cases hne : Nonempty {k : Fin m // k.val = i}
  · obtain ⟨k₀⟩ := hne
    have huniq : ∀ x : {k : Fin m // k.val = i}, x = k₀ := fun ⟨a, ha⟩ ↦
      Subtype.ext (Fin.ext (ha.trans k₀.2.symm))
    let e : {k : Fin m // k.val = i} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ k₀,
        left_inv := fun x ↦ (huniq x).symm, right_inv := fun y ↦ (Fin.fin_one_eq_zero y).symm }
    rw [← Matrix.det_reindex_self e]
    simp
  · have : IsEmpty {k : Fin m // k.val = i} := not_nonempty_iff.mp hne
    exact Matrix.det_isEmpty

private lemma ringHom_iterate_eq_ringEquiv_pow (k : ℕ) (a : R) :
    ((σ : R →+* R)^[k]) a = ((σ : RingAut R) ^ k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RingAut.coe_pow, RingAut.coe_pow,
      Function.iterate_succ_apply']
    rfl

/-- Matrix factorization relating the $\Delta$-Wronskian matrix to the $\sigma$-Casorati matrix:
`wronskianMatrix σ f = diffToShiftMatrix m * casoratiMatrix (σ : R →+* R) f`. -/
theorem wronskianMatrix_eq_diffToShiftMatrix_mul_casoratiMatrix {m : ℕ} (f : Fin m → R) :
    wronskianMatrix σ f =
      diffToShiftMatrix (R := R) m * casoratiMatrix (σ : R →+* R) f := by
  ext i j
  rw [wronskianMatrix_apply, fwdDiff_iterate_eq_sum, Matrix.mul_apply]
  have hsum :
      ∑ k : Fin m, diffToShiftMatrix (R := R) m i k * casoratiMatrix (σ : R →+* R) f k j =
      ∑ k ∈ Finset.range (i.val + 1),
        ((-1 : R) ^ (i.val - k) * (i.val.choose k : R)) * ((σ : RingAut R) ^ k) (f j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.val ≤ i.val)]
    have hzero :
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val ≤ i.val),
          diffToShiftMatrix (R := R) m i k * casoratiMatrix (σ : R →+* R) f k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [diffToShiftMatrix_apply, hk]
    rw [hzero, add_zero]
    refine Finset.sum_nbij (fun k : Fin m ↦ k.val) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩), rfl⟩
    · intro k hk
      have hk' : k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val ≤ i.val) := hk
      have hki : k.val ≤ i.val := (Finset.mem_filter.mp hk').2
      simp only [diffToShiftMatrix_apply, hki, ↓reduceIte, casoratiMatrix_apply,
        ringHom_iterate_eq_ringEquiv_pow]
  exact hsum.symm

/-- Fundamental identity: the $\Delta$-Wronskian determinant equals the $\sigma$-Casorati
determinant identically over any commutative ring $R$. -/
theorem wronskian_eq_casorati {m : ℕ} (f : Fin m → R) :
    wronskian σ f = casorati (σ : R →+* R) f := by
  rw [wronskian_def, wronskianMatrix_eq_diffToShiftMatrix_mul_casoratiMatrix, Matrix.det_mul,
    det_diffToShiftMatrix, one_mul, casorati_def]

/-- Shifting the $\Delta$-Wronskian by $\sigma$ applies $\sigma$ to every function. -/
theorem map_wronskian {m : ℕ} (f : Fin m → R) :
    σ (wronskian σ f) = wronskian σ (fun j ↦ σ (f j)) := by
  rw [wronskian_eq_casorati, wronskian_eq_casorati, casorati_def, casorati_def]
  change (σ : R →+* R) (casoratiMatrix (σ : R →+* R) f).det =
    (casoratiMatrix (σ : R →+* R) fun j ↦ σ (f j)).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, casoratiMatrix_apply,
    RingEquiv.coe_toRingHom]
  exact (Function.iterate_succ_apply' (f := ⇑σ) i.val (f j)).symm.trans
    (Function.iterate_succ_apply (f := ⇑σ) i.val (f j))

/-- Applying $\sigma^k$ to the $\Delta$-Wronskian shifts every argument by $\sigma^k$. -/
theorem shift_pow_wronskian {m : ℕ} (k : ℕ) (f : Fin m → R) :
    ((σ : RingAut R) ^ k) (wronskian σ f) = wronskian σ (fun j ↦ ((σ : RingAut R) ^ k) (f j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow, ih, map_wronskian]
    congr 1; ext j
    rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow]

/-- If two columns of $f$ coincide, the $\Delta$-Wronskian vanishes. -/
theorem wronskian_eq_zero_of_eq {m : ℕ} {f : Fin m → R} {i j : Fin m}
    (hij : i ≠ j) (h : f i = f j) : wronskian σ f = 0 := by
  rw [wronskian_def]
  exact Matrix.det_zero_of_column_eq hij (fun r ↦ by simp [wronskianMatrix_apply, h])

/-- If one column of $f$ is zero, the $\Delta$-Wronskian vanishes. -/
theorem wronskian_eq_zero_of_apply_eq_zero {m : ℕ} {f : Fin m → R} {j : Fin m}
    (h : f j = 0) : wronskian σ f = 0 := by
  rw [wronskian_eq_casorati, casorati_def]
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun r ↦ by
    simp [casoratiMatrix_apply, h])

/-- The $(m + 1) \times (m + 1)$ $\Delta$-Wronskian of $(f_1, \dots, f_m, h)$ is additive in $h$. -/
theorem wronskian_snoc_add {m : ℕ} (f : Fin m → R) (h₁ h₂ : R) :
    wronskian σ (Fin.snoc f (h₁ + h₂)) =
      wronskian σ (Fin.snoc f h₁) + wronskian σ (Fin.snoc f h₂) := by
  rw [wronskian_eq_casorati, wronskian_eq_casorati, wronskian_eq_casorati,
    casorati_def, casorati_def, casorati_def]
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    casoratiMatrix (σ : R →+* R) (Fin.snoc f h₁)
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    casoratiMatrix (σ : R →+* R) (Fin.snoc f h₂)
  let u : Fin (m + 1) → R := fun i ↦ M₁ i (Fin.last m)
  let v : Fin (m + 1) → R := fun i ↦ M₂ i (Fin.last m)
  have hcol :
      casoratiMatrix (σ : R →+* R) (Fin.snoc f (h₁ + h₂)) =
      Matrix.updateCol M₁ (Fin.last m) (u + v) := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [u, v, M₁, M₂, Pi.add_apply, casoratiMatrix_apply, Fin.snoc_last,
        Matrix.updateCol_self, ringHom_iterate_eq_ringEquiv_pow, map_add]
    · simp only [M₁, casoratiMatrix_apply, Fin.snoc_castSucc,
        Matrix.updateCol_ne (Fin.castSucc_ne_last k)]
  have hM₁ : Matrix.updateCol M₁ (Fin.last m) u = M₁ := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [u]
    · simp only [Matrix.updateCol_ne (Fin.castSucc_ne_last k)]
  have hM₂ : Matrix.updateCol M₁ (Fin.last m) v = M₂ := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [v]
    · simp only [M₁, M₂, Matrix.updateCol_ne (Fin.castSucc_ne_last k),
        casoratiMatrix_apply, Fin.snoc_castSucc]
  rw [hcol, Matrix.det_updateCol_add M₁ (Fin.last m) u v, hM₁, hM₂]

/-- Scaling the last entry by a $\sigma$-constant scales the $\Delta$-Wronskian. -/
theorem wronskian_snoc_const_mul {m : ℕ} (f : Fin m → R) {c : R} (hc : σ c = c) (h : R) :
    wronskian σ (Fin.snoc f (c * h)) = c * wronskian σ (Fin.snoc f h) := by
  have hiter : ∀ k : ℕ, ((σ : RingAut R) ^ k) c = c := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow, ih, hc]
  rw [wronskian_eq_casorati, wronskian_eq_casorati, casorati_def, casorati_def]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    casoratiMatrix (σ : R →+* R) (Fin.snoc f h)
  let u : Fin (m + 1) → R := fun i ↦ M i (Fin.last m)
  have hcol :
      casoratiMatrix (σ : R →+* R) (Fin.snoc f (c * h)) =
      Matrix.updateCol M (Fin.last m) (c • u) := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [u, M, casoratiMatrix_apply, Fin.snoc_last, Matrix.updateCol_self,
        Pi.smul_apply, smul_eq_mul, ringHom_iterate_eq_ringEquiv_pow, map_mul, hiter]
    · simp only [M, casoratiMatrix_apply, Fin.snoc_castSucc,
        Matrix.updateCol_ne (Fin.castSucc_ne_last k)]
  have hM : M.updateCol (Fin.last m) u = M := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [u]
    · simp only [Matrix.updateCol_ne (Fin.castSucc_ne_last k)]
  rw [hcol, Matrix.det_updateCol_smul M (Fin.last m) c u, hM]

/-- Adding any tuple entry $f_j$ to the last slot vanishes: $W_{m+1}^\Delta(f, f_j) = 0$. -/
theorem wronskian_snoc_mem {m : ℕ} (f : Fin m → R) (j : Fin m) :
    wronskian σ (Fin.snoc f (f j)) = 0 :=
  wronskian_eq_zero_of_eq σ (Fin.castSucc_ne_last j) (by simp)

end WronskianRing

/-! ### Difference-field Wronskian criterion and Sylvester-Wronskian identity -/

section WronskianField

variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- Over a difference field $(K, \sigma)$, a tuple has nonzero $\Delta$-Wronskian if and only if
it is linearly independent over the fixed subfield $K^\sigma$. -/
theorem wronskian_ne_zero_iff_linearIndependent {m : ℕ} (f : Fin m → K) :
    wronskian σ f ≠ 0 ↔
      LinearIndependent ((σ : K →+* K).eqLocusField (RingHom.id K)) f := by
  rw [wronskian_eq_casorati]
  refine casorati_ne_zero_iff (σ : K →+* K) (fun x ↦ ?_) f
  refine ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rintro ⟨⟨c, hc⟩, rfl⟩
  exact hc

/-- The Wronskian gauge-transformation evaluation
$T_m[q_1, \dots, q_m](h) = W_{m+1}^\Delta(q_1, \dots, q_m, h) / W_m^\Delta(q_1, \dots, q_m)$. -/
noncomputable def gaugeEval {m : ℕ} (q : Fin m → K) (h : K) : K :=
  wronskian σ (Fin.snoc q h) / wronskian σ q

/-- Definitional equation for `gaugeEval`. -/
theorem gaugeEval_def {m : ℕ} (q : Fin m → K) (h : K) :
    gaugeEval σ q h = wronskian σ (Fin.snoc q h) / wronskian σ q := rfl

@[simp]
theorem gaugeEval_zero_len (q : Fin 0 → K) (h : K) : gaugeEval σ q h = h := by
  rw [gaugeEval_def, wronskian_empty, div_one, wronskian_singleton]
  exact Fin.snoc_last h (α := fun _ ↦ K) q

/-- `gaugeEval` annihilates every generator $q_j$. -/
theorem gaugeEval_self {m : ℕ} (q : Fin m → K) (j : Fin m) :
    gaugeEval σ q (q j) = 0 := by
  rw [gaugeEval_def, wronskian_snoc_mem, zero_div]

theorem gaugeEval_add {m : ℕ} (q : Fin m → K) (h₁ h₂ : K) :
    gaugeEval σ q (h₁ + h₂) = gaugeEval σ q h₁ + gaugeEval σ q h₂ := by
  rw [gaugeEval_def, gaugeEval_def, gaugeEval_def, wronskian_snoc_add, add_div]

theorem gaugeEval_const_mul {m : ℕ} (q : Fin m → K) {c : K} (hc : σ c = c) (h : K) :
    gaugeEval σ q (c * h) = c * gaugeEval σ q h := by
  rw [gaugeEval_def, gaugeEval_def, wronskian_snoc_const_mul σ q hc, mul_div_assoc]

/-- The $m = 1$ case of `gaugeEval`:
$T_1[q_1](h) = \Delta h - (\Delta q_1 / q_1) h = \sigma(q_1) \Delta(h / q_1)$. -/
theorem gaugeEval_one (q₁ h : K) (hq₁ : q₁ ≠ 0) :
    gaugeEval σ ![q₁] h = σ q₁ * fwdDiff σ (h / q₁) := by
  rw [gaugeEval_def, wronskian_singleton, wronskian_fin_two]
  have h0 : Fin.snoc (α := fun _ ↦ K) ![q₁] h 0 = q₁ := by
    change Fin.snoc (α := fun _ ↦ K) ![q₁] h (0 : Fin 1).castSucc = q₁
    rw [Fin.snoc_castSucc]; rfl
  have h1 : Fin.snoc (α := fun _ ↦ K) ![q₁] h 1 = h :=
    Fin.snoc_last h (α := fun _ ↦ K) ![q₁]
  have hcons : (![q₁] : Fin 1 → K) 0 = q₁ := rfl
  rw [h0, h1, hcons, fwdDiff_def, fwdDiff_def, fwdDiff_def, map_div₀]
  have hsq : σ q₁ ≠ 0 := fun hz ↦ hq₁ (σ.injective (by simpa using hz))
  field_simp [hq₁, hsq]
  ring

private lemma shift_pow_ne_zero {q : K} (hq : q ≠ 0) (k : ℕ) :
    ((σ : RingAut K) ^ k) q ≠ 0 := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    rw [RingAut.coe_pow, Function.iterate_succ_apply', ← RingAut.coe_pow]
    intro hz
    exact ih (σ.injective (by simpa using hz))

/-- Elementary formula for $T_1[q_1](h)$ in shift form:
$T_1[q_1](h) = \sigma(h) - (\sigma(q_1) / q_1) h$. -/
theorem gaugeEval_one_eq_shift (q₁ h : K) (hq₁ : q₁ ≠ 0) :
    gaugeEval σ ![q₁] h = σ h - (σ q₁ / q₁) * h := by
  rw [gaugeEval_one σ q₁ h hq₁, fwdDiff_def, map_div₀]
  have hsq : σ q₁ ≠ 0 := shift_pow_ne_zero σ hq₁ 1
  field_simp [hq₁, hsq]

/-- Lower-bidiagonal elimination matrix reducing the $(r + 1) \times (r + 1)$ Casorati matrix
of $(q_1, g_1, \dots, g_r)$ to block-upper-triangular form. -/
private noncomputable def elimBidiag (q₁ : K) (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val = j.val + 1 then
      -(((σ : RingAut K) ^ (j.val + 1)) q₁ / ((σ : RingAut K) ^ j.val) q₁)
    else 0

private lemma det_elimBidiag (q₁ : K) (r : ℕ) : (elimBidiag σ q₁ r).det = 1 := by
  rw [← Matrix.det_transpose]
  have htri : (elimBidiag σ q₁ r)ᵀ.BlockTriangular (fun i : Fin (r + 1) ↦ i.val) := by
    intro i j hij
    change j.val < i.val at hij
    have h1 : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hij
    have h2 : j.val ≠ i.val + 1 := by omega
    simp [Matrix.transpose_apply, elimBidiag, h1, h2]
  rw [htri.det]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hdiag : (elimBidiag σ q₁ r)ᵀ.toSquareBlock (fun k : Fin (r + 1) ↦ k.val) i =
      Matrix.of fun (_ _ : {k : Fin (r + 1) // k.val = i}) ↦ (1 : K) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have hab : b = a := Fin.ext (hb.trans ha.symm)
    simp [Matrix.toSquareBlock_def, elimBidiag, hab]
  rw [hdiag]
  by_cases hne : Nonempty {k : Fin (r + 1) // k.val = i}
  · obtain ⟨k₀⟩ := hne
    have huniq : ∀ x : {k : Fin (r + 1) // k.val = i}, x = k₀ := fun ⟨a, ha⟩ ↦
      Subtype.ext (Fin.ext (ha.trans k₀.2.symm))
    let e : {k : Fin (r + 1) // k.val = i} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ k₀,
        left_inv := fun x ↦ (huniq x).symm, right_inv := fun y ↦ (Fin.fin_one_eq_zero y).symm }
    rw [← Matrix.det_reindex_self e]
    simp
  · have : IsEmpty {k : Fin (r + 1) // k.val = i} := not_nonempty_iff.mp hne
    exact Matrix.det_isEmpty

/-- Base case $m = 1$ of the Sylvester-Wronskian identity:
$$q_1 \cdot W_r^\Delta(T_1[q_1](g_1), \dots, T_1[q_1](g_r)) =
  W_{r+1}^\Delta(q_1, g_1, \dots, g_r).$$ -/
theorem mul_wronskian_gaugeEval_one {r : ℕ} (q₁ : K) (hq₁ : q₁ ≠ 0) (g : Fin r → K) :
    q₁ * wronskian σ (fun j ↦ gaugeEval σ ![q₁] (g j)) =
      wronskian σ (Fin.cons q₁ g) := by
  rw [wronskian_eq_casorati, wronskian_eq_casorati, casorati_def, casorati_def]
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) K := casoratiMatrix (σ : K →+* K) (Fin.cons q₁ g)
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) K := elimBidiag σ q₁ r
  let D : Matrix (Fin r) (Fin r) K :=
    casoratiMatrix (σ : K →+* K) (fun j ↦ gaugeEval σ ![q₁] (g j))
  have hprod : (E * C).det = C.det := by
    rw [Matrix.det_mul, det_elimBidiag, one_mul]
  have hEC00 : (E * C) 0 0 = q₁ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp [E, C, elimBidiag, casoratiMatrix_apply]
    · intro k _ hk
      have hne : (0 : Fin (r + 1)) ≠ k := hk.symm
      simp [E, elimBidiag, hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hEC_row : ∀ (i : Fin r) (col : Fin (r + 1)),
      (E * C) i.succ col =
        E i.succ i.castSucc * C i.castSucc col + E i.succ i.succ * C i.succ col := by
    intro i col
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
    congr 1
    rw [Finset.sum_eq_single i.succ]
    · intro k hk hks
      have hk1 : k ≠ i.castSucc := (Finset.mem_erase.mp hk).1
      have h1 : i.succ ≠ k := hks.symm
      have h2 : i.succ.val ≠ k.val + 1 := by
        intro heq
        apply hk1
        exact Fin.ext (by rw [Fin.val_castSucc]; rw [Fin.val_succ] at heq; omega)
      have h0 : E i.succ k = 0 := by
        simp only [E, elimBidiag, Matrix.of_apply]
        rw [ite_eq_right (fun h ↦ h1 h)]
        rw [ite_eq_right (fun h ↦ h2 h)]
      rw [h0, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne', Finset.mem_univ _⟩) hmem
  have hECs0 : ∀ i : Fin r, (E * C) i.succ 0 = 0 := by
    intro i
    rw [hEC_row i 0]
    have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    have hsq : ((σ : RingAut K) ^ i.val) q₁ ≠ 0 := shift_pow_ne_zero σ hq₁ i.val
    simp only [E, C, elimBidiag, Matrix.of_apply, hne, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
      casoratiMatrix_apply, Fin.cons_zero, ringHom_iterate_eq_ringEquiv_pow, one_mul]
    field_simp [hsq]
    ring
  have hECss : ∀ i j : Fin r, (E * C) i.succ j.succ = D i j := by
    intro i j
    rw [hEC_row i j.succ]
    have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    simp only [E, C, D, elimBidiag, Matrix.of_apply, hne, ↓reduceIte, Fin.val_succ,
      Fin.val_castSucc, casoratiMatrix_apply, Fin.cons_succ,
      ringHom_iterate_eq_ringEquiv_pow, one_mul, gaugeEval_one_eq_shift σ q₁ (g j) hq₁,
      map_sub, map_mul, map_div₀]
    have hpow : ∀ x : K, ((σ : RingAut K) ^ i.val) (σ x) =
        ((σ : RingAut K) ^ (i.val + 1)) x := fun x ↦ by
      rw [RingAut.coe_pow, RingAut.coe_pow, Function.iterate_succ_apply]
    rw [hpow (g j), hpow q₁]
    ring
  rw [← hprod, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, hEC00]
    have hsub : (E * C).submatrix (Fin.succAbove 0) Fin.succ = D := by
      ext i j
      simp [Matrix.submatrix_apply, Fin.succAbove_zero, hECss]
    rw [hsub]
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp [hECs0 k]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Divided $m = 1$ Sylvester-Wronskian identity:
$W_r^\Delta(T_1[q_1](g_1), \dots, T_1[q_1](g_r)) = W_{r+1}^\Delta(q_1, g_1, \dots, g_r) / q_1$. -/
theorem wronskian_gaugeEval_one {r : ℕ} (q₁ : K) (hq₁ : q₁ ≠ 0) (g : Fin r → K) :
    wronskian σ (fun j ↦ gaugeEval σ ![q₁] (g j)) =
      wronskian σ (Fin.cons q₁ g) / q₁ :=
  eq_div_of_mul_eq hq₁ (by rw [mul_comm]; exact mul_wronskian_gaugeEval_one σ q₁ hq₁ g)

omit [Field K] in
private lemma fin_append_cons {m r : ℕ} (q₀ : K) (q : Fin m → K) (g : Fin r → K) :
    Fin.append (Fin.cons q₀ q) g =
      fun k : Fin (m + 1 + r) ↦
        Fin.cons (α := fun _ ↦ K) q₀ (Fin.append q g) (finCongr (Nat.succ_add m r) k) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.append_left]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have h0 : finCongr (Nat.succ_add m r) (Fin.castAdd r (0 : Fin (m + 1))) = 0 := by
        ext; simp
      rw [h0, Fin.cons_zero, Fin.cons_zero]
    · have hs : finCongr (Nat.succ_add m r) (Fin.castAdd r i'.succ) =
          (Fin.castAdd r i').succ := by
        ext; simp
      rw [hs, Fin.cons_succ, Fin.cons_succ, Fin.append_left]
  · rw [Fin.append_right]
    have hs : finCongr (Nat.succ_add m r) (Fin.natAdd (m + 1) j) = (Fin.natAdd m j).succ := by
      ext; simp; omega
    rw [hs, Fin.cons_succ, Fin.append_right]

private lemma wronskian_finCongr {m n : ℕ} (h : m = n) (f : Fin n → K) :
    wronskian σ (fun i : Fin m ↦ f (finCongr h i)) = wronskian σ f := by
  subst h
  rfl

omit [Field K] in
private lemma fin_snoc_cons {m : ℕ} (q₀ : K) (q : Fin m → K) (h : K) :
    Fin.snoc (α := fun _ ↦ K) (Fin.cons (α := fun _ ↦ K) q₀ q) h =
      Fin.cons (α := fun _ ↦ K) q₀ (Fin.snoc (α := fun _ ↦ K) q h) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero]
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, Fin.cons_zero]
  · rw [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.snoc_last]
      have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hl, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      have hc : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hc, Fin.snoc_castSucc, Fin.cons_succ]

/-- One-step reduction of `gaugeEval`: peeling off the first entry $q_0$ yields
$T_{m+1}[q_0, q_1, \dots, q_m](h) = T_m[T_1[q_0](q_1), \dots, T_1[q_0](q_m)](T_1[q_0](h))$
whenever $q_0 \neq 0$. -/
theorem gaugeEval_cons {m : ℕ} (q₀ : K) (q : Fin m → K) (h : K) (hq₀ : q₀ ≠ 0) :
    gaugeEval σ (Fin.cons q₀ q) h =
      gaugeEval σ (fun j ↦ gaugeEval σ ![q₀] (q j)) (gaugeEval σ ![q₀] h) := by
  rw [gaugeEval_def, gaugeEval_def, fin_snoc_cons]
  have h1 :
      wronskian σ (Fin.snoc (fun j ↦ gaugeEval σ ![q₀] (q j)) (gaugeEval σ ![q₀] h)) =
        wronskian σ (Fin.cons q₀ (Fin.snoc q h)) / q₀ := by
    have hfn :
        Fin.snoc (α := fun _ ↦ K) (fun j ↦ gaugeEval σ ![q₀] (q j)) (gaugeEval σ ![q₀] h) =
          fun j ↦ gaugeEval σ ![q₀] (Fin.snoc (α := fun _ ↦ K) q h j) := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    rw [hfn, wronskian_gaugeEval_one σ q₀ hq₀]
  have h2 :
      wronskian σ (fun j ↦ gaugeEval σ ![q₀] (q j)) = wronskian σ (Fin.cons q₀ q) / q₀ :=
    wronskian_gaugeEval_one σ q₀ hq₀ q
  rw [h1, h2, div_div_div_cancel_right₀ hq₀]

/-- Nonvanishing of $W_{m+1}^\Delta(q)$ implies $q_0 \neq 0$. -/
theorem wronskian_ne_zero_of_prefix {m : ℕ} {q : Fin (m + 1) → K}
    (hq : wronskian σ q ≠ 0) : q 0 ≠ 0 := by
  have hli := (wronskian_ne_zero_iff_linearIndependent σ q).mp hq
  exact hli.ne_zero 0

/-- **Sylvester-Wronskian Identity**: Over any difference field $(K, \sigma)$, if
$W_m^\Delta(q_1, \dots, q_m) \neq 0$, then for every $r \in \mathbb{N}$ and
$g : \mathrm{Fin}\, r \to K$,
$$W_r^\Delta(T_m[q](g_1), \dots, T_m[q](g_r)) =
  \frac{W_{m+r}^\Delta(q_1, \dots, q_m, g_1, \dots, g_r)}{W_m^\Delta(q_1, \dots, q_m)}.$$ -/
theorem wronskian_gaugeEval_eq_div {m r : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    (g : Fin r → K) :
    wronskian σ (fun j ↦ gaugeEval σ q (g j)) =
      wronskian σ (Fin.append q g) / wronskian σ q := by
  induction m generalizing r with
  | zero =>
    simp only [gaugeEval_zero_len, wronskian_empty, div_one]
    have happeq : Fin.append q g = fun j : Fin (0 + r) ↦ g (finCongr (zero_add r) j) := by
      ext j
      refine Fin.addCases (fun i ↦ Fin.elim0 i) (fun i ↦ ?_) j
      rw [Fin.append_right]
      congr 1
      ext
      simp
    rw [happeq, wronskian_finCongr]
  | succ m ih =>
    let q₀ : K := q 0
    let q' : Fin m → K := fun j ↦ q j.succ
    have hqeq : q = Fin.cons q₀ q' := (Fin.cons_self_tail q).symm
    have hq₀ : q₀ ≠ 0 := wronskian_ne_zero_of_prefix σ hq
    let q1 : Fin m → K := fun j ↦ gaugeEval σ ![q₀] (q' j)
    let g1 : Fin r → K := fun j ↦ gaugeEval σ ![q₀] (g j)
    have hq1_w : wronskian σ q1 = wronskian σ q / q₀ := by
      rw [hqeq]
      exact wronskian_gaugeEval_one σ q₀ hq₀ q'
    have hq1_ne : wronskian σ q1 ≠ 0 := by
      rw [hq1_w]
      exact div_ne_zero hq hq₀
    have hgauge_eq : (fun j ↦ gaugeEval σ q (g j)) = (fun j ↦ gaugeEval σ q1 (g1 j)) := by
      ext j
      rw [hqeq, gaugeEval_cons σ q₀ q' (g j) hq₀]
    rw [hgauge_eq, ih q1 hq1_ne g1, hq1_w]
    have happ1 : Fin.append q1 g1 = fun k ↦ gaugeEval σ ![q₀] (Fin.append q' g k) := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [q1]
      · simp [g1]
    rw [happ1, wronskian_gaugeEval_one σ q₀ hq₀ (Fin.append q' g),
      div_div_div_cancel_right₀ hq₀]
    congr 1
    rw [hqeq, fin_append_cons, wronskian_finCongr]

/-- Cleared-denominator Sylvester-Wronskian identity:
$W_m^\Delta(q) \cdot W_r^\Delta(T_m[q](g_1), \dots, T_m[q](g_r)) = W_{m+r}^\Delta(q, g)$. -/
theorem mul_wronskian_gaugeEval {m r : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    (g : Fin r → K) :
    wronskian σ q * wronskian σ (fun j ↦ gaugeEval σ q (g j)) =
      wronskian σ (Fin.append q g) := by
  rw [wronskian_gaugeEval_eq_div σ q hq g, mul_div_cancel₀ _ hq]

/-- Zero-equivalence of the discrete Sylvester-Wronskian identity:
whenever $W_m^\Delta(f) \neq 0$,
$$W_{m+r}^\Delta(f_1, \dots, f_m, g_1, \dots, g_r) = 0 \iff
  W_r^\Delta\left(\frac{W_{m+1}^\Delta(f, g_1)}{W_m^\Delta(f)}, \dots,
    \frac{W_{m+1}^\Delta(f, g_r)}{W_m^\Delta(f)}\right) = 0.$$ -/
theorem wronskian_append_eq_zero_iff {m r : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0)
    (g : Fin r → K) :
    wronskian σ (Fin.append f g) = 0 ↔
      wronskian σ (fun j ↦ gaugeEval σ f (g j)) = 0 := by
  rw [wronskian_gaugeEval_eq_div σ f hf g, div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right hf⟩

/-- **Gauge factorization identity**:
appending one more generator $q_{m+1}$ composes `gaugeEval σ q` with the one-step gauge evaluation:
$$T_{m+1}[q_1, \dots, q_m, q_{m+1}](h) = T_1[T_m[q](q_{m+1})](T_m[q](h)).$$ -/
theorem gaugeEval_snoc {m : ℕ} (q : Fin m → K) (hq : wronskian σ q ≠ 0)
    (q_next h : K) :
    gaugeEval σ (Fin.snoc q q_next) h =
      gaugeEval σ ![gaugeEval σ q q_next] (gaugeEval σ q h) := by
  rw [gaugeEval_def, gaugeEval_def, wronskian_singleton]
  have h2 := wronskian_gaugeEval_eq_div σ q hq ![q_next, h]
  have hfn2 : (fun j : Fin 2 ↦ gaugeEval σ q (![q_next, h] j)) =
      Fin.snoc ![gaugeEval σ q q_next] (gaugeEval σ q h) := by
    ext j
    fin_cases j <;> simp
  rw [hfn2] at h2
  have happ2 : Fin.append q ![q_next, h] =
      Fin.snoc (α := fun _ ↦ K) (Fin.snoc (α := fun _ ↦ K) q q_next) h := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]
      have hcast : Fin.castAdd 2 i = i.castSucc.castSucc := by ext; simp
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · rw [Fin.append_right]
      fin_cases j
      · change ![q_next, h] 0 =
          Fin.snoc (α := fun _ ↦ K) (Fin.snoc (α := fun _ ↦ K) q q_next) h
            (Fin.natAdd m (0 : Fin 2))
        have hcast : Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc := by ext; simp
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_last]
        rfl
      · change ![q_next, h] 1 =
          Fin.snoc (α := fun _ ↦ K) (Fin.snoc (α := fun _ ↦ K) q q_next) h
            (Fin.natAdd m (1 : Fin 2))
        have hcast : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := by ext; simp
        rw [hcast, Fin.snoc_last]
        rfl
  rw [happ2] at h2
  rw [h2, gaugeEval_def]
  change wronskian σ (Fin.snoc (Fin.snoc q q_next) h) / wronskian σ (Fin.snoc q q_next) =
    (wronskian σ (Fin.snoc (Fin.snoc q q_next) h) / wronskian σ q) /
      (wronskian σ (Fin.snoc q q_next) / wronskian σ q)
  rw [div_div_div_cancel_right₀ hq]

/-- Sharpness theorem for the Sylvester-Wronskian denominator:
any difference field $(K, \sigma)$ with $q_1, \dots, q_m, g_1, \dots, g_r \in K$ satisfying
$W_m^\Delta(q) \notin \{0, 1\}$ and $W_{m+r}^\Delta(q, g) \neq 0$ witnesses
$W_r^\Delta(T_m[q](g)) \neq W_{m+r}^\Delta(q, g)$. -/
theorem wronskian_gaugeEval_ne_unscaled {m r : ℕ} (q : Fin m → K)
    (hq : wronskian σ q ≠ 0) (hq1 : wronskian σ q ≠ 1)
    (g : Fin r → K) (hfg : wronskian σ (Fin.append q g) ≠ 0) :
    wronskian σ (fun j ↦ gaugeEval σ q (g j)) ≠ wronskian σ (Fin.append q g) := by
  rw [wronskian_gaugeEval_eq_div σ q hq g]
  intro heq
  have h1 : wronskian σ (Fin.append q g) = wronskian σ (Fin.append q g) * wronskian σ q :=
    (div_eq_iff hq).mp heq
  have h2 : wronskian σ (Fin.append q g) * (1 - wronskian σ q) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    exact h1
  rcases mul_eq_zero.mp h2 with hzero | hsub
  · exact hfg hzero
  · exact hq1 (sub_eq_zero.mp hsub).symm

end WronskianField

/-- Concrete inhabited witness on $\mathrm{Frac}(\mathbb{Q}[X])$ with shift $\sigma(X) = 2 X$
showing that the unscaled Sylvester-Wronskian identity fails (here $q = (X)$,
$W_1^\Delta(X) = X \notin \{0, 1\}$, $g = (X^2)$, and
$W_1^\Delta(T_1[X](X^2)) = 2 X^2 \neq 2 X^3 = W_2^\Delta(X, X^2)$). -/
theorem wronskian_gaugeEval_ne_unscaled_witness :
    ∃ (K : Type) (_ : Field K) (σ : K ≃+* K) (q : Fin 1 → K) (g : Fin 1 → K),
      wronskian σ q ≠ 0 ∧ wronskian σ q ≠ 1 ∧ wronskian σ (Fin.append q g) ≠ 0 ∧
      wronskian σ (fun j ↦ gaugeEval σ q (g j)) ≠ wronskian σ (Fin.append q g) := by
  let fwd : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (2 : ℚ) * Polynomial.X)
  let bwd : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)
  have hcomp_l (p : Polynomial ℚ) : bwd (fwd p) = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n a =>
      dsimp only [fwd, bwd]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        ← mul_assoc (Polynomial.C (2 : ℚ)), ← Polynomial.C_mul,
        show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, map_one, one_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
  have hcomp_r (p : Polynomial ℚ) : fwd (bwd p) = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n a =>
      dsimp only [fwd, bwd]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        ← mul_assoc (Polynomial.C (1 / 2 : ℚ)), ← Polynomial.C_mul,
        show (1 / 2 : ℚ) * (2 : ℚ) = 1 by norm_num, map_one, one_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
  let σR : Polynomial ℚ ≃+* Polynomial ℚ :=
    { toFun := fwd
      invFun := bwd
      left_inv := hcomp_l
      right_inv := hcomp_r
      map_mul' := map_mul fwd
      map_add' := map_add fwd }
  let K := FractionRing (Polynomial ℚ)
  let σ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) σR
  let ι : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  let x : K := ι Polynomial.X
  have hσx : σ x = 2 * x := by
    change IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) σR (ι Polynomial.X) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    have hact : σR Polynomial.X = Polynomial.C (2 : ℚ) * Polynomial.X := by
      change fwd Polynomial.X = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hact, map_mul,
      show Polynomial.C (2 : ℚ) = (2 : Polynomial ℚ) from map_ofNat Polynomial.C 2, map_ofNat]
  let q : Fin 1 → K := ![x]
  let g : Fin 1 → K := ![x ^ 2]
  have hwq : wronskian σ q = x := by rw [wronskian_singleton]; rfl
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) K
  have hq0 : wronskian σ q ≠ 0 := by
    rw [hwq]
    intro h0
    simp [ι, x] at h0
  have hq1 : wronskian σ q ≠ 1 := by
    rw [hwq]
    intro h1
    have hX : (Polynomial.X : Polynomial ℚ) = 1 := hinj (by simpa [ι, x] using h1)
    have hdeg := congrArg Polynomial.natDegree hX
    simp at hdeg
  have hfg : wronskian σ (Fin.append q g) ≠ 0 := by
    have happ : Fin.append q g = ![x, x ^ 2] := by
      ext j; fin_cases j <;> rfl
    rw [happ, wronskian_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fwdDiff_def, map_pow, hσx]
    have hval : x * ((2 * x) ^ 2 - x ^ 2) - x ^ 2 * (2 * x - x) = 2 * x ^ 3 := by ring
    rw [hval]
    intro h0
    have hX : (2 * Polynomial.X ^ 3 : Polynomial ℚ) = 0 :=
      hinj (by simpa [ι, x, map_mul, map_pow, map_ofNat] using h0)
    rcases mul_eq_zero.mp hX with h2 | hpow
    · have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h2
      norm_num at hc
    · exact Polynomial.X_ne_zero ((pow_eq_zero_iff (by decide)).mp hpow)
  exact ⟨K, inferInstance, σ, q, g, hq0, hq1, hfg,
    wronskian_gaugeEval_ne_unscaled σ q hq0 hq1 g hfg⟩

end Papers.arxiv_1404_3044
