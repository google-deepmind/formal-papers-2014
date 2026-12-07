module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyi Zhu, Yonghui Kuang, "Cusp solitons to
   the long-short waves equation and the $\bar\partial$-dressing method", arXiv:1406.6749,
   https://arxiv.org/abs/1406.6749, DOI: https://doi.org/10.1016/S0034-4877(15)30003-3. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import PaperLib.LinearAlgebra.Determinant.Cauchy
import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Principal-Minor Expansions, Cauchy–Binet Splitting, and Soliton Cauchy Minor Products

Formalization of the finite-dimensional determinant, Cauchy–Binet, rank-one trace-determinant,
bordered Cauchy determinant, and Cauchy-type soliton minor product identities from Section 4 of
Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves equation and the
$\bar\partial$-dressing method* (`arXiv:1406.6749`, `cusp_LSW.tex`, lines 275–479):

1. **Principal-minor expansion, Cauchy–Binet minors, and rank-one trace-determinant**:
   expanding `(1 + A).det` as a sum over increasing order embeddings `Fin ν ↪o Fin N` via
   `(-A).charpolyRev.eval 1`, extracting `(A * B).submatrix J J` minors by Cauchy–Binet, and
   evaluating `v ⬝ᵥ (A⁻¹ *ᵥ u)` and `(A⁻¹ * Matrix.vecMulVec u v).trace` via the rank-one matrix
   determinant lemma.
2. **Prepended-border Cauchy–Binet factorization and minor split**:
   defining `prependCol` and `prependRow`, proving
   `prependCol g A * prependRow e B = A * B + Matrix.vecMulVec g e`, splitting the Cauchy–Binet sum
   over `Fin (μ + 1) ↪o Fin (N + 1)` into `R_emb 0 = 0` and `0 < R_emb 0`, and deducing the exact
   difference `(1 + A * B + Matrix.vecMulVec g e).det - (1 + A * B).det` without truncated natural
   subtraction.
3. **Bordered Cauchy matrix determinants and concrete rational witnesses**:
   defining `borderedCauchySubMatrix` with leading column of ones, reducing its determinant
   to `Matrix.cauchySubMatrix` via row subtraction (`det_borderedCauchySubMatrix`), and
   checking the formula at `m = 0, 1, 2` over `ℚ`.
4. **Soliton Cauchy minor products**:
   defining `solitonG`, `solitonGtilde`, `solitonH`, and `solitonHtilde`, proving Sylvester's
   determinant swap `det_one_add_solitonHtilde_mul_solitonH`, and establishing the three exact
   closed forms for the soliton Cauchy–Binet minor products.

## Main declarations

All declarations reside in `Papers.arxiv_1406_6749`:

* `det_one_add_eq_sum_range_principalMinor_orderEmb`, `det_one_add_eq_sum_principalMinor_orderEmb`
* `det_submatrix_mul_eq_sum_fin_orderEmb`
* `prependCol`, `prependCol_def`, `prependCol_apply`, `prependCol_submatrix_succ`,
  `prependRow`, `prependRow_def`, `prependRow_apply`, `prependRow_submatrix_succ`,
  `prependCol_mul_prependRow`, `det_submatrix_prependCol_mul_prependRow_split`,
  `det_one_add_mul_add_vecMulVec_sub`
* `dotProduct_inv_mulVec_eq_det_sub_div`, `trace_inv_mul_vecMulVec_eq_det_sub_div`
* `borderedCauchySubMatrix`, `borderedCauchySubMatrix_def`, `borderedCauchySubMatrix_apply`,
  `det_borderedCauchySubMatrix`
* `det_borderedCauchySubMatrix_rat_zero_witness`,
  `det_borderedCauchySubMatrix_rat_one_witness`,
  `det_borderedCauchySubMatrix_rat_two_witness`
* `solitonG`, `solitonG_def`, `solitonG_apply`, `solitonGtilde`, `solitonGtilde_def`,
  `solitonGtilde_apply`, `solitonH`, `solitonH_def`, `solitonH_apply`,
  `solitonHtilde`, `solitonHtilde_def`, `solitonHtilde_apply`, `solitonHtilde_apply_eq`,
  `det_one_add_solitonHtilde_mul_solitonH`,
  `det_submatrix_solitonHtilde_mul_det_submatrix_solitonH`,
  `det_one_add_solitonHtilde_mul_solitonH_eq`,
  `det_submatrix_prependCol_solitonHtilde_mul_det_submatrix_prependRow_solitonH`,
  `det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub`,
  `det_submatrix_prependCol_solitonH_mul_det_solitonHtilde_row`,
  `det_one_add_solitonH_mul_solitonHtilde_add_vecMulVec_sub`

## Source correspondence

* `cusp_LSW.tex` (Section 4, lines 275–479):
  - Eq. (4.7) context (`cusp_LSW.tex:277-283`) -> `solitonG`, `solitonGtilde`, `solitonH`,
    `solitonHtilde`
  - Eq. (4.12) (`cusp_LSW.tex:324-332`) -> `dotProduct_inv_mulVec_eq_det_sub_div`,
    `trace_inv_mul_vecMulVec_eq_det_sub_div`
  - Eq. (4.15) (`cusp_LSW.tex:367-369`) -> `det_one_add_eq_sum_principalMinor_orderEmb`,
    `det_one_add_eq_sum_range_principalMinor_orderEmb`
  - Eq. (4.16) (`cusp_LSW.tex:372-375`) -> `det_submatrix_mul_eq_sum_fin_orderEmb`
  - Eq. (4.17) (`cusp_LSW.tex:381-389`) ->
    `det_submatrix_solitonHtilde_mul_det_submatrix_solitonH`,
    `det_one_add_solitonHtilde_mul_solitonH_eq`
  - Eq. (4.18) (`cusp_LSW.tex:391-393`) -> `det_one_add_solitonHtilde_mul_solitonH`
  - Eq. (4.19) (`cusp_LSW.tex:395-400`) -> `prependCol`, `prependRow`, `prependCol_mul_prependRow`
  - Eq. (4.20) (`cusp_LSW.tex:401-404`) -> `det_submatrix_prependCol_mul_prependRow_split`
  - Eq. (4.21) (`cusp_LSW.tex:405-418`) -> `det_one_add_mul_add_vecMulVec_sub`,
    `det_submatrix_prependCol_solitonHtilde_mul_det_submatrix_prependRow_solitonH`,
    `det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub`
  - Eq. (4.23) (`cusp_LSW.tex:424-433`) ->
    `det_submatrix_prependCol_solitonH_mul_det_solitonHtilde_row`,
    `det_one_add_solitonH_mul_solitonHtilde_add_vecMulVec_sub`

## Formalization Notes

* In `cusp_LSW.tex:376`, `\tilde{H}` is printed as `(\tilde{G} - G) H`, whereas Eq. (4.8)
  (`cusp_LSW.tex:287`) and Eq. (4.16) (`cusp_LSW.tex:373`) use `\tilde{H} = \tilde{G} - G`
  (distinct from `\tilde{M} = (\tilde{G} - G) H` at `cusp_LSW.tex:301`).
* In Eq. (4.17) (`cusp_LSW.tex:384`) and Eq. (4.21) (`cusp_LSW.tex:413`), the printed prefactors
  are `(-2)^\nu` and `(-2)^{\nu - 1}` respectively; evaluating the Cauchy–Binet minor products
  directly gives `+2^\nu` and `+2^{\nu - 1}` (matching the paper's `N = 1` and `N = 2` formulas
  in Eq. (4.13) and `cusp_LSW.tex:449-455`).
* In Eq. (4.23) (`cusp_LSW.tex:427-431`), the printed minor-product factors repeat the
  `(k_l - k_{l'})(\bar{k}_m - \bar{k}_{m'}) / (k_l - \bar{k}_m)` product structure from
  Eq. (4.21) with sign `(-1)^{\nu - 1} 2^\nu`, whereas the bordered `H`-minor has dimensions
  `\nu \times (\nu - 1)` and the `\tilde{H}`-minor uses the `(k_{n_0}, k_{r_2}, \dots, k_{r_\nu})`
  row tuple, yielding `det_submatrix_prependCol_solitonH_mul_det_solitonHtilde_row`
  with prefactor `+2^\nu`.
-/

public section

namespace Papers.arxiv_1406_6749

open Matrix

/-! ### 1. Principal-minor expansion, Cauchy–Binet submatrix minors, and rank-one trace -/

section PrincipalMinorAndCauchyBinet

variable {N : ℕ} {R : Type*} [CommRing R]

private lemma sum_orderEmb_det_submatrix_eq_principalMinorSum (A : Matrix (Fin N) (Fin N) R)
    (ν : ℕ) :
    (∑ J : Fin ν ↪o Fin N, (A.submatrix J J).det) = A.principalMinorSum ν := by
  rw [principalMinorSum_def]
  have hbij :
      (∑ J : Fin ν ↪o Fin N, (A.submatrix J J).det) =
        ∑ s : Set.powersetCard (Fin N) ν, A.principalMinor s.1 := by
    refine Fintype.sum_equiv Set.powersetCard.ofFinEmbEquiv
      (fun J ↦ (A.submatrix J J).det) (fun s ↦ A.principalMinor s.1) fun J ↦ ?_
    rw [principalMinor_def]
    let s : Set.powersetCard (Fin N) ν := Set.powersetCard.ofFinEmbEquiv J
    have hs : s.1.orderEmbOfFin s.2 = J :=
      Set.powersetCard.ofFinEmbEquiv.symm_apply_apply J
    let e : Fin ν ≃ (s.1 : Finset (Fin N)) := (s.1.orderIsoOfFin s.2).toEquiv
    have hsub :
        ((A.submatrix (Subtype.val : s.1 → Fin N) Subtype.val).submatrix e e) =
          A.submatrix J J := by
      ext a b
      have ha : (e a : Fin N) = J a := congrFun (congrArg DFunLike.coe hs) a
      have hb : (e b : Fin N) = J b := congrFun (congrArg DFunLike.coe hs) b
      simp [Matrix.submatrix_apply, ha, hb]
    rw [← det_submatrix_equiv_self e, hsub]
  rw [hbij]
  symm
  refine Finset.sum_bij
    (fun s hs ↦ (⟨s, (Finset.mem_powersetCard.mp hs).2⟩ : Set.powersetCard (Fin N) ν))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun s _ ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Principal-minor expansion (`Finset.range` form)**: over any commutative ring `R`,
`(1 + A).det` equals the sum over `ν ∈ Finset.range (N + 1)` and order embeddings
`J : Fin ν ↪o Fin N` of the principal minor `(A.submatrix J J).det`. -/
theorem det_one_add_eq_sum_range_principalMinor_orderEmb (A : Matrix (Fin N) (Fin N) R) :
    (1 + A).det =
      ∑ ν ∈ Finset.range (N + 1), ∑ J : Fin ν ↪o Fin N, (A.submatrix J J).det := by
  have heval : (-A).charpolyRev.eval 1 = (1 + A).det := by
    rw [eval_one_charpolyRev, sub_neg_eq_add]
  have hdeg : (-A).charpolyRev.natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_charpolyRev_le (-A)).trans (Fintype.card_fin N).le)
  rw [← heval, Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [one_pow, mul_one, coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum,
    sum_orderEmb_det_submatrix_eq_principalMinorSum]
  have hneg : (-A).principalMinorSum ν = (-1 : R) ^ ν * A.principalMinorSum ν := by
    rw [principalMinorSum_def, principalMinorSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = ν := (Finset.mem_powersetCard.mp hs).2
    have hsub :
        (-A).submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N) =
          -(A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)) := rfl
    rw [principalMinor_def, principalMinor_def, hsub, Matrix.det_neg, Fintype.card_coe, hcard]
  rw [hneg, ← mul_assoc, ← mul_pow]
  simp

/-- **Principal-minor expansion (`1 + ...` form)**: over any commutative ring `R`,
`(1 + A).det = 1 + ∑ ν ∈ Finset.Icc 1 N, ∑ J : Fin ν ↪o Fin N, (A.submatrix J J).det`. -/
theorem det_one_add_eq_sum_principalMinor_orderEmb (A : Matrix (Fin N) (Fin N) R) :
    (1 + A).det =
      1 + ∑ ν ∈ Finset.Icc 1 N, ∑ J : Fin ν ↪o Fin N, (A.submatrix J J).det := by
  rw [det_one_add_eq_sum_range_principalMinor_orderEmb,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
  have hzero : (∑ J : Fin 0 ↪o Fin N, (A.submatrix J J).det) = 1 := by
    rw [sum_orderEmb_det_submatrix_eq_principalMinorSum, principalMinorSum_zero]
  have hico : Finset.Ico 1 N.succ = Finset.Icc 1 N := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hzero, hico]

/-- **Cauchy–Binet formula for rectangular submatrices**: for `A : Matrix (Fin N) (Fin P) R`,
`B : Matrix (Fin P) (Fin N) R`, and `J : Fin ν ↪o Fin N`,
`((A * B).submatrix J J).det` equals the sum over `R_emb : Fin ν ↪o Fin P` of
`(A.submatrix J R_emb).det * (B.submatrix R_emb J).det`. -/
theorem det_submatrix_mul_eq_sum_fin_orderEmb {P ν : ℕ} (A : Matrix (Fin N) (Fin P) R)
    (B : Matrix (Fin P) (Fin N) R) (J : Fin ν ↪o Fin N) :
    ((A * B).submatrix J J).det =
      ∑ R_emb : Fin ν ↪o Fin P, (A.submatrix J R_emb).det * (B.submatrix R_emb J).det := by
  have hmul : (A * B).submatrix J J = A.submatrix J id * B.submatrix id J := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, det_mul_eq_sum_fin_orderEmb]
  rfl

end PrincipalMinorAndCauchyBinet

/-! ### 2. Prepended-border matrices and rank-one minor splitting -/

section PrependBorder

/-- Matrix obtained by prepending column vector `g : Fin N → R` on the left of
`A : Matrix (Fin N) (Fin N) R`. -/
def prependCol {N : ℕ} {R : Type*} (g : Fin N → R) (A : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Fin (N + 1)) R :=
  Matrix.of fun i ↦ Fin.cons (g i) (fun j ↦ A i j)

/-- Definitional expansion of `prependCol`. -/
theorem prependCol_def {N : ℕ} {R : Type*} (g : Fin N → R) (A : Matrix (Fin N) (Fin N) R) :
    prependCol g A = Matrix.of fun i ↦ Fin.cons (g i) (fun j ↦ A i j) := by
  rfl

@[simp, grind =]
theorem prependCol_apply {N : ℕ} {R : Type*} (g : Fin N → R) (A : Matrix (Fin N) (Fin N) R)
    (i : Fin N) (k : Fin (N + 1)) :
    prependCol g A i k = (Fin.cons (g i) (fun j ↦ A i j) : Fin (N + 1) → R) k := by
  rfl

@[simp]
theorem prependCol_submatrix_succ {N μ : ℕ} {R : Type*} (g : Fin N → R)
    (A : Matrix (Fin N) (Fin N) R) (f : Fin μ → Fin N) (h : Fin μ → Fin N) :
    (prependCol g A).submatrix f (Fin.succ ∘ h) = A.submatrix f h := by
  rfl

/-- Matrix obtained by prepending row vector `e : Fin N → R` on top of
`B : Matrix (Fin N) (Fin N) R`. -/
def prependRow {N : ℕ} {R : Type*} (e : Fin N → R) (B : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin (N + 1)) (Fin N) R :=
  Matrix.of (Fin.cons e (fun i j ↦ B i j))

/-- Definitional expansion of `prependRow`. -/
theorem prependRow_def {N : ℕ} {R : Type*} (e : Fin N → R) (B : Matrix (Fin N) (Fin N) R) :
    prependRow e B = Matrix.of (Fin.cons e (fun i j ↦ B i j)) := by
  rfl

@[simp, grind =]
theorem prependRow_apply {N : ℕ} {R : Type*} (e : Fin N → R) (B : Matrix (Fin N) (Fin N) R)
    (k : Fin (N + 1)) (j : Fin N) :
    prependRow e B k j = (Fin.cons e (fun i r ↦ B i r) : Fin (N + 1) → Fin N → R) k j := by
  rfl

@[simp]
theorem prependRow_submatrix_succ {N μ : ℕ} {R : Type*} (e : Fin N → R)
    (B : Matrix (Fin N) (Fin N) R) (f : Fin μ → Fin N) (h : Fin μ → Fin N) :
    (prependRow e B).submatrix (Fin.succ ∘ f) h = B.submatrix f h := by
  rfl

/-- **Prepended-border factorization**: multiplying `prependCol g A` by `prependRow e B` equals
`A * B + vecMulVec g e`. -/
theorem prependCol_mul_prependRow {N : ℕ} {R : Type*} [Semiring R] (g e : Fin N → R)
    (A B : Matrix (Fin N) (Fin N) R) :
    prependCol g A * prependRow e B = A * B + vecMulVec g e := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply]
  simp [add_comm]

private def consZeroOrderEmb {N μ : ℕ} (R' : Fin μ ↪o Fin N) :
    Fin (μ + 1) ↪o Fin (N + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (Fin.succ ∘ R')) (by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (lt_irrefl 0 hab).elim
      | succ b' => simp [Fin.succ_pos]
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hab).elim
      | succ b' =>
        simp only [Fin.cons_succ, Function.comp_apply, Fin.succ_lt_succ_iff]
        exact R'.strictMono (Fin.succ_lt_succ_iff.mp hab))

private lemma consZeroOrderEmb_apply {N μ : ℕ} (R' : Fin μ ↪o Fin N) (i : Fin (μ + 1)) :
    consZeroOrderEmb R' i = (Fin.cons 0 (Fin.succ ∘ R') : Fin (μ + 1) → Fin (N + 1)) i :=
  rfl

private def succOrderEmb (N : ℕ) : Fin N ↪o Fin (N + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)

private lemma succOrderEmb_apply (N : ℕ) (i : Fin N) : succOrderEmb N i = i.succ :=
  rfl

private def splitZeroTail {N μ : ℕ} (e : Fin (μ + 1) ↪o Fin (N + 1)) (h0 : e 0 = 0) :
    Fin μ ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ (e a.succ).pred (by
      intro hzero
      have hlt : e 0 < e a.succ := e.strictMono (Fin.succ_pos a)
      rw [h0, hzero] at hlt
      exact lt_irrefl 0 hlt))
    (fun a b hab ↦ by
      have hlt : e a.succ < e b.succ := e.strictMono (Fin.succ_lt_succ_iff.mpr hab)
      rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred])

private lemma splitZeroTail_apply {N μ : ℕ} (e : Fin (μ + 1) ↪o Fin (N + 1)) (h0 : e 0 = 0)
    (a : Fin μ) :
    (splitZeroTail e h0 a).succ = e a.succ :=
  Fin.succ_pred (e a.succ) (ne_of_gt (by rw [← h0]; exact e.strictMono (Fin.succ_pos a)))

private def splitSuccTail {N μ : ℕ} (e : Fin (μ + 1) ↪o Fin (N + 1)) (h0 : e 0 ≠ 0) :
    Fin (μ + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ (e a).pred (by
      intro hzero
      have hle : e 0 ≤ e a := e.monotone (Fin.zero_le a)
      rw [hzero] at hle
      exact h0 (Fin.le_zero_iff.mp hle)))
    (fun a b hab ↦ by
      have hlt : e a < e b := e.strictMono hab
      rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred])

private lemma splitSuccTail_apply {N μ : ℕ} (e : Fin (μ + 1) ↪o Fin (N + 1)) (h0 : e 0 ≠ 0)
    (a : Fin (μ + 1)) :
    (splitSuccTail e h0 a).succ = e a :=
  Fin.succ_pred (e a) (fun hz ↦ h0 (Fin.le_zero_iff.mp (hz ▸ e.monotone (Fin.zero_le a))))

private def orderEmbSuccSplitEquiv (N μ : ℕ) :
    ((Fin μ ↪o Fin N) ⊕ (Fin (μ + 1) ↪o Fin N)) ≃ (Fin (μ + 1) ↪o Fin (N + 1)) where
  toFun
    | Sum.inl R' => consZeroOrderEmb R'
    | Sum.inr R'' => R''.trans (succOrderEmb N)
  invFun e :=
    if h0 : e 0 = 0 then Sum.inl (splitZeroTail e h0) else Sum.inr (splitSuccTail e h0)
  left_inv x := by
    rcases x with R' | R''
    · dsimp only
      split_ifs with h0
      · congr 1
      · exact (h0 rfl).elim
    · dsimp only
      split_ifs with h0
      · exact (Fin.succ_ne_zero _ h0).elim
      · congr 1
  right_inv e := by
    dsimp only
    split_ifs with h0
    · refine RelEmbedding.ext fun a ↦ ?_
      cases a using Fin.cases with
      | zero => exact h0.symm
      | succ a' =>
        change consZeroOrderEmb (splitZeroTail e h0) a'.succ = e a'.succ
        rw [consZeroOrderEmb_apply, Fin.cons_succ, Function.comp_apply, splitZeroTail_apply]
    · refine RelEmbedding.ext fun a ↦ ?_
      change (splitSuccTail e h0).trans (succOrderEmb N) a = e a
      rw [RelEmbedding.trans_apply, succOrderEmb_apply, splitSuccTail_apply]

/-- **Minor split for prepended-border products**: for `J : Fin (μ + 1) ↪o Fin N`, the `(J, J)`
minor of `prependCol g A * prependRow e B` splits into the `(J, J)` minor of `A * B` plus the sum
over `R' : Fin μ ↪o Fin N` of the minors selecting column/row `0` together with `Fin.succ ∘ R'`. -/
theorem det_submatrix_prependCol_mul_prependRow_split {N μ : ℕ} {R : Type*} [CommRing R]
    (g e : Fin N → R) (A B : Matrix (Fin N) (Fin N) R) (J : Fin (μ + 1) ↪o Fin N) :
    ((prependCol g A * prependRow e B).submatrix J J).det =
      ((A * B).submatrix J J).det +
        ∑ R' : Fin μ ↪o Fin N,
          ((prependCol g A).submatrix J (Fin.cons 0 (Fin.succ ∘ R'))).det *
            ((prependRow e B).submatrix (Fin.cons 0 (Fin.succ ∘ R')) J).det := by
  rw [det_submatrix_mul_eq_sum_fin_orderEmb,
    ← (orderEmbSuccSplitEquiv N μ).sum_comp, Fintype.sum_sum_type, add_comm]
  congr 1
  rw [det_submatrix_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun R'' _ ↦ ?_
  have h1 : (prependCol g A).submatrix J (orderEmbSuccSplitEquiv N μ (Sum.inr R'')) =
      A.submatrix J R'' := by
    ext a b
    change prependCol g A (J a) (succOrderEmb N (R'' b)) = A (J a) (R'' b)
    rw [succOrderEmb_apply, prependCol_apply, Fin.cons_succ]
  have h2 : (prependRow e B).submatrix (orderEmbSuccSplitEquiv N μ (Sum.inr R'')) J =
      B.submatrix R'' J := by
    ext a b
    change prependRow e B (succOrderEmb N (R'' a)) (J b) = B (R'' a) (J b)
    rw [succOrderEmb_apply, prependRow_apply, Fin.cons_succ]
  rw [h1, h2]

/-- **Rank-one bordered determinant difference**: over any commutative ring `R`,
`(1 + A * B + vecMulVec g e).det - (1 + A * B).det` equals the triple sum over `μ < N`,
`J : Fin (μ + 1) ↪o Fin N`, and `R' : Fin μ ↪o Fin N` of the `0`-augmented Cauchy–Binet minor
products. -/
theorem det_one_add_mul_add_vecMulVec_sub {N : ℕ} {R : Type*} [CommRing R]
    (g e : Fin N → R) (A B : Matrix (Fin N) (Fin N) R) :
    (1 + A * B + vecMulVec g e).det - (1 + A * B).det =
      ∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ∑ R' : Fin μ ↪o Fin N,
        ((prependCol g A).submatrix J (Fin.cons 0 (Fin.succ ∘ R'))).det *
          ((prependRow e B).submatrix (Fin.cons 0 (Fin.succ ∘ R')) J).det := by
  have hadd : 1 + A * B + vecMulVec g e = 1 + prependCol g A * prependRow e B := by
    rw [add_assoc, prependCol_mul_prependRow]
  rw [hadd, det_one_add_eq_sum_principalMinor_orderEmb,
    det_one_add_eq_sum_principalMinor_orderEmb]
  have hico : Finset.Icc 1 N = Finset.Ico 1 N.succ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hIcc :
      ∀ f : ℕ → R,
        (∑ ν ∈ Finset.Icc 1 N, f ν) = ∑ μ ∈ Finset.range N, f (μ + 1) := by
    intro f
    rw [hico, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [add_comm 1 μ]
  rw [hIcc, hIcc]
  have hsplit :
      (∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N,
          ((prependCol g A * prependRow e B).submatrix J J).det) =
        (∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ((A * B).submatrix J J).det) +
          ∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ∑ R' : Fin μ ↪o Fin N,
            ((prependCol g A).submatrix J (Fin.cons 0 (Fin.succ ∘ R'))).det *
              ((prependRow e B).submatrix (Fin.cons 0 (Fin.succ ∘ R')) J).det := by
    simp_rw [det_submatrix_prependCol_mul_prependRow_split, Finset.sum_add_distrib]
  rw [hsplit]
  ring

end PrependBorder

/-! ### 3. Rank-one trace-determinant lemma -/

section RankOneTrace

/-- **Rank-one dot product determinant formula**: over a field `K`, if `A.det ≠ 0`, then
`v ⬝ᵥ (A⁻¹ *ᵥ u) = ((A + vecMulVec u v).det - A.det) / A.det`. -/
theorem dotProduct_inv_mulVec_eq_det_sub_div {N : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin N) (Fin N) K} (hA : A.det ≠ 0) (u v : Fin N → K) :
    v ⬝ᵥ (A⁻¹ *ᵥ u) = ((A + vecMulVec u v).det - A.det) / A.det := by
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  rw [Matrix.det_add_vecMulVec hAu u v]
  have hnum : A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) - A.det = A.det * (v ⬝ᵥ (A⁻¹ *ᵥ u)) := by ring
  rw [hnum, mul_div_cancel_left₀ _ hA]

/-- **Rank-one trace-determinant formula**: over a field `K`, if `A.det ≠ 0`, then
`(A⁻¹ * vecMulVec u v).trace = ((A + vecMulVec u v).det - A.det) / A.det`. -/
theorem trace_inv_mul_vecMulVec_eq_det_sub_div {N : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin N) (Fin N) K} (hA : A.det ≠ 0) (u v : Fin N → K) :
    (A⁻¹ * vecMulVec u v).trace = ((A + vecMulVec u v).det - A.det) / A.det := by
  have hmul : A⁻¹ * vecMulVec u v = vecMulVec (A⁻¹ *ᵥ u) v := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hmul, Matrix.trace_vecMulVec, dotProduct_comm,
    dotProduct_inv_mulVec_eq_det_sub_div hA u v]

end RankOneTrace

/-! ### 4. Bordered Cauchy matrix determinant and rational witnesses -/

section BorderedCauchy

variable {K : Type*} [Field K]

/-- The `(m + 1) × (m + 1)` bordered Cauchy matrix associated with `x : Fin (m + 1) → K` and
`y : Fin m → K`, whose column `0` is identically `1` and whose `(a, b.succ)`-entry is
`(x a - y b)⁻¹`. -/
def borderedCauchySubMatrix {m : ℕ} (x : Fin (m + 1) → K) (y : Fin m → K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun a ↦ Fin.cons 1 (fun b ↦ (x a - y b)⁻¹)

/-- Definitional expansion of `borderedCauchySubMatrix`. -/
theorem borderedCauchySubMatrix_def {m : ℕ} (x : Fin (m + 1) → K) (y : Fin m → K) :
    borderedCauchySubMatrix x y = Matrix.of fun a ↦ Fin.cons 1 (fun b ↦ (x a - y b)⁻¹) := by
  rfl

@[simp, grind =]
theorem borderedCauchySubMatrix_apply {m : ℕ} (x : Fin (m + 1) → K) (y : Fin m → K)
    (a c : Fin (m + 1)) :
    borderedCauchySubMatrix x y a c = (Fin.cons 1 (fun b ↦ (x a - y b)⁻¹) : Fin (m + 1) → K) c := by
  rfl

/-- **Bordered Cauchy determinant formula**: whenever `x a - y b ≠ 0` for all `a : Fin (m + 1)`
and `b : Fin m`, the determinant of `borderedCauchySubMatrix x y` equals
`((∏ a, ∏ a' ∈ Ioi a, (x a - x a')) * (∏ b, ∏ b' ∈ Ioi b, (y b' - y b))) / ∏ a, ∏ b, (x a - y b)`.
-/
theorem det_borderedCauchySubMatrix {m : ℕ} {x : Fin (m + 1) → K} {y : Fin m → K}
    (hxy : ∀ a b, x a - y b ≠ 0) :
    (borderedCauchySubMatrix x y).det =
      ((∏ a : Fin (m + 1), ∏ a' ∈ Finset.Ioi a, (x a - x a')) *
          (∏ b : Fin m, ∏ b' ∈ Finset.Ioi b, (y b' - y b))) /
        (∏ a : Fin (m + 1), ∏ b : Fin m, (x a - y b)) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := borderedCauchySubMatrix x y
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K := L * M
  have hA_det : A.det = M.det := by
    simp [A, Matrix.det_mul, hL_det]
  have hA_zero_zero : A 0 0 = 1 := by
    dsimp only [A]
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [L, M]
    · intro k _ hk
      simp [L, hk, hk.symm]
    · simp
  have hA_succ_zero : ∀ r : Fin m, A r.succ 0 = 0 := by
    intro r
    dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single r (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
    simp [L, M, Fin.succ_ne_zero]
  have hA_succ_succ : ∀ r b : Fin m,
      A r.succ b.succ =
        (x 0 - x r.succ) * ((x 0 - y b)⁻¹ * cauchySubMatrix (x ∘ Fin.succ) y r b) := by
    intro r b
    dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single r (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
    simp only [L, M, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, borderedCauchySubMatrix_apply,
      Fin.cons_succ, cauchySubMatrix_apply, Function.comp_apply]
    have h0b : x 0 - y b ≠ 0 := hxy 0 b
    have hrb : x r.succ - y b ≠ 0 := hxy r.succ b
    field_simp
    ring
  have hA_col0 : A.det = (A.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [hA_zero_zero, Fin.succAbove_zero]
    · intro i _ hi
      obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hi
      simp [hA_succ_zero r]
    · simp
  have hsub : A.submatrix Fin.succ Fin.succ =
      Matrix.of fun r b : Fin m ↦
        (x 0 - x r.succ) *
          ((Matrix.of fun r b : Fin m ↦
            (x 0 - y b)⁻¹ * cauchySubMatrix (x ∘ Fin.succ) y r b) r b) := by
    ext r b
    exact hA_succ_succ r b
  have hdet_mul :
      M.det =
        (∏ r : Fin m, (x 0 - x r.succ)) *
          (∏ b : Fin m, (x 0 - y b)⁻¹) *
          (cauchySubMatrix (x ∘ Fin.succ) y).det := by
    rw [← hA_det, hA_col0, hsub, Matrix.det_mul_column, Matrix.det_mul_row]
    ring
  rw [hdet_mul, det_cauchySubMatrix (x := x ∘ Fin.succ) (y := y) (fun r b ↦ hxy r.succ b)]
  have hx_prod :
      (∏ a : Fin (m + 1), ∏ a' ∈ Finset.Ioi a, (x a - x a')) =
        (∏ r : Fin m, (x 0 - x r.succ)) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i.succ - x j.succ)) := by
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
  have hcauchy_num :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j.succ - x i.succ) * (y i - y j)) =
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i.succ - x j.succ)) *
          (∏ b : Fin m, ∏ b' ∈ Finset.Ioi b, (y b' - y b)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  have hden :
      (∏ a : Fin (m + 1), ∏ b : Fin m, (x a - y b)) =
        (∏ b : Fin m, (x 0 - y b)) * (∏ r : Fin m, ∏ b : Fin m, (x r.succ - y b)) := by
    rw [Fin.prod_univ_succ]
  simp only [Function.comp_apply] at hcauchy_num ⊢
  rw [hx_prod, hcauchy_num, hden, Finset.prod_inv_distrib]
  have h0_ne : (∏ b : Fin m, (x 0 - y b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ hxy 0 b
  have hs_ne : (∏ r : Fin m, ∏ b : Fin m, (x r.succ - y b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun b _ ↦ hxy r.succ b
  field_simp

end BorderedCauchy

section BorderedCauchyWitnesses

/-- Concrete rational `1 × 1` witness (`m = 0`) for `Matrix.borderedCauchySubMatrix`. -/
theorem det_borderedCauchySubMatrix_rat_zero_witness :
    let x : Fin 1 → ℚ := ![3]
    let y : Fin 0 → ℚ := Fin.elim0
    (borderedCauchySubMatrix x y).det = 1 ∧
      (borderedCauchySubMatrix x y).det =
        ((∏ a : Fin 1, ∏ a' ∈ Finset.Ioi a, (x a - x a')) *
            (∏ b : Fin 0, ∏ b' ∈ Finset.Ioi b, (y b' - y b))) /
          (∏ a : Fin 1, ∏ b : Fin 0, (x a - y b)) := by
  dsimp only
  have hxy : ∀ (a : Fin 1) (b : Fin 0), ![3] a - (Fin.elim0 b : ℚ) ≠ 0 := fun _ b ↦ b.elim0
  have hdet : (borderedCauchySubMatrix (![3] : Fin 1 → ℚ) Fin.elim0).det = 1 := by
    rw [Matrix.det_fin_one]
    simp [borderedCauchySubMatrix_apply]
  exact ⟨hdet, det_borderedCauchySubMatrix hxy⟩

/-- Concrete rational `2 × 2` witness (`m = 1`) for `Matrix.borderedCauchySubMatrix`:
`x = ![1, 2]`, `y = ![0]` gives determinant `-1 / 2`. -/
theorem det_borderedCauchySubMatrix_rat_one_witness :
    let x : Fin 2 → ℚ := ![1, 2]
    let y : Fin 1 → ℚ := ![0]
    (∀ a b, x a - y b ≠ 0) ∧
      (borderedCauchySubMatrix x y).det = -1 / 2 ∧
      (borderedCauchySubMatrix x y).det =
        ((∏ a : Fin 2, ∏ a' ∈ Finset.Ioi a, (x a - x a')) *
            (∏ b : Fin 1, ∏ b' ∈ Finset.Ioi b, (y b' - y b))) /
          (∏ a : Fin 2, ∏ b : Fin 1, (x a - y b)) := by
  dsimp only
  have hxy : ∀ (a : Fin 2) (b : Fin 1), (![1, 2] : Fin 2 → ℚ) a - (![0] : Fin 1 → ℚ) b ≠ 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num
  have hdet : (borderedCauchySubMatrix (![1, 2] : Fin 2 → ℚ) (![0] : Fin 1 → ℚ)).det = -1 / 2 := by
    rw [Matrix.det_fin_two]
    norm_num [borderedCauchySubMatrix_apply]
  exact ⟨hxy, hdet, det_borderedCauchySubMatrix hxy⟩

/-- Concrete rational `3 × 3` witness (`m = 2`) for `Matrix.borderedCauchySubMatrix`:
`x = ![1, 2, 4]`, `y = ![0, 3]` gives determinant `-9 / 8`. -/
theorem det_borderedCauchySubMatrix_rat_two_witness :
    let x : Fin 3 → ℚ := ![1, 2, 4]
    let y : Fin 2 → ℚ := ![0, 3]
    (∀ a b, x a - y b ≠ 0) ∧
      (borderedCauchySubMatrix x y).det = -9 / 8 ∧
      (borderedCauchySubMatrix x y).det =
        ((∏ a : Fin 3, ∏ a' ∈ Finset.Ioi a, (x a - x a')) *
            (∏ b : Fin 2, ∏ b' ∈ Finset.Ioi b, (y b' - y b))) /
          (∏ a : Fin 3, ∏ b : Fin 2, (x a - y b)) := by
  dsimp only
  have hxy :
      ∀ (a : Fin 3) (b : Fin 2), (![1, 2, 4] : Fin 3 → ℚ) a - (![0, 3] : Fin 2 → ℚ) b ≠ 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num
  have hdet :
      (borderedCauchySubMatrix (![1, 2, 4] : Fin 3 → ℚ) (![0, 3] : Fin 2 → ℚ)).det = -9 / 8 := by
    rw [Matrix.det_fin_three]
    have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
    have h1' : (1 : Fin 2) = Fin.succ 0 := rfl
    simp only [borderedCauchySubMatrix_apply, h1, h2, h1', Fin.cons_zero, Fin.cons_succ]
    norm_num
  exact ⟨hxy, hdet, det_borderedCauchySubMatrix hxy⟩

end BorderedCauchyWitnesses

/-! ### 5. Soliton Cauchy-type matrices and minor product identities -/

section SolitonMatrices

variable {N : ℕ}

/-- The `N × N` soliton Cauchy matrix `G` with `(n, j)`-entry `g n / (k n - l j)`. -/
noncomputable def solitonG (k l g : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n j ↦ g n / (k n - l j)

/-- Definitional expansion of `solitonG`. -/
theorem solitonG_def (k l g : Fin N → ℂ) :
    solitonG k l g = Matrix.of fun n j ↦ g n / (k n - l j) := by
  rfl

@[simp, grind =]
theorem solitonG_apply (k l g : Fin N → ℂ) (n j : Fin N) :
    solitonG k l g n j = g n / (k n - l j) := by
  rfl

/-- The `N × N` soliton Cauchy matrix `\tilde{G}` with `(n, j)`-entry `g n / (k n + l j)`. -/
noncomputable def solitonGtilde (k l g : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n j ↦ g n / (k n + l j)

/-- Definitional expansion of `solitonGtilde`. -/
theorem solitonGtilde_def (k l g : Fin N → ℂ) :
    solitonGtilde k l g = Matrix.of fun n j ↦ g n / (k n + l j) := by
  rfl

@[simp, grind =]
theorem solitonGtilde_apply (k l g : Fin N → ℂ) (n j : Fin N) :
    solitonGtilde k l g n j = g n / (k n + l j) := by
  rfl

/-- The `N × N` soliton Cauchy matrix `H` with `(m, n)`-entry `h m / (l m - k n)`. -/
noncomputable def solitonH (k l h : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ h m / (l m - k n)

/-- Definitional expansion of `solitonH`. -/
theorem solitonH_def (k l h : Fin N → ℂ) :
    solitonH k l h = Matrix.of fun m n ↦ h m / (l m - k n) := by
  rfl

@[simp, grind =]
theorem solitonH_apply (k l h : Fin N → ℂ) (m n : Fin N) :
    solitonH k l h m n = h m / (l m - k n) := by
  rfl

/-- The `N × N` difference matrix `\tilde{H} = \tilde{G} - G`. -/
noncomputable def solitonHtilde (k l g : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  solitonGtilde k l g - solitonG k l g

/-- Definitional expansion of `solitonHtilde`. -/
theorem solitonHtilde_def (k l g : Fin N → ℂ) :
    solitonHtilde k l g = solitonGtilde k l g - solitonG k l g := by
  rfl

@[simp, grind =]
theorem solitonHtilde_apply (k l g : Fin N → ℂ) (n j : Fin N) :
    solitonHtilde k l g n j = g n / (k n + l j) - g n / (k n - l j) := by
  rfl

/-- Entrywise closed form of `solitonHtilde`: when `k n - l j ≠ 0` and
`k n + l j ≠ 0`, `solitonHtilde k l g n j = -2 * l j * g n / (k n ^ 2 - l j ^ 2)`. -/
theorem solitonHtilde_apply_eq {k l : Fin N → ℂ} (g : Fin N → ℂ) {n j : Fin N}
    (hsub : k n - l j ≠ 0) (hadd : k n + l j ≠ 0) :
    solitonHtilde k l g n j = -2 * l j * g n / (k n ^ 2 - l j ^ 2) := by
  rw [solitonHtilde_apply]
  have hsq : k n ^ 2 - l j ^ 2 ≠ 0 := by
    have hfac : k n ^ 2 - l j ^ 2 = (k n - l j) * (k n + l j) := by ring
    rw [hfac]
    exact mul_ne_zero hsub hadd
  field_simp
  ring

/-- **Sylvester–Weinstein–Aronszajn symmetry**:
`(1 + solitonHtilde k l g * solitonH k l h).det = (1 + solitonH k l h * solitonHtilde k l g).det`.
-/
theorem det_one_add_solitonHtilde_mul_solitonH (k l g h : Fin N → ℂ) :
    (1 + solitonHtilde k l g * solitonH k l h).det =
      (1 + solitonH k l h * solitonHtilde k l g).det :=
  Matrix.det_one_add_mul_comm _ _

end SolitonMatrices

section SolitonCauchyMinorProducts

private lemma sq_sub_sq_ne_zero {x y : ℂ} (hsub : x - y ≠ 0) (hadd : x + y ≠ 0) :
    x ^ 2 - y ^ 2 ≠ 0 := by
  have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [hfac]
  exact mul_ne_zero hsub hadd

private lemma prod_neg_eq {m : ℕ} (f : Fin m → ℂ) :
    (∏ i : Fin m, -f i) = (-1 : ℂ) ^ m * ∏ i : Fin m, f i := by
  calc
    (∏ i : Fin m, -f i) = ∏ i : Fin m, ((-1 : ℂ) * f i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    _ = (-1 : ℂ) ^ m * ∏ i : Fin m, f i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma prod_Ioi_sub_swap {m : ℕ} (f : Fin m → ℂ) :
    (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, (f b - f a)) =
      (-1 : ℂ) ^ (m * (m - 1) / 2) * ∏ a : Fin m, ∏ b ∈ Finset.Ioi a, (f a - f b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.Ioi_zero_eq_map, Finset.prod_map, Fin.coe_succEmb, Fin.prod_Ioi_succ]
    rw [ih (fun i ↦ f i.succ)]
    have hfirst :
        (∏ b : Fin m, (f b.succ - f 0)) = (-1 : ℂ) ^ m * ∏ b : Fin m, (f 0 - f b.succ) := by
      rw [← prod_neg_eq]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      ring
    rw [hfirst, Nat.add_sub_cancel]
    have hexp : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
      cases m with
      | zero => simp
      | succ k =>
        have hmul : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
        rw [Nat.add_sub_cancel, hmul, Nat.mul_add_div (by decide)]
    rw [hexp, pow_add]
    ring

private lemma det_updateRow_sum_finset {m ι : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) (s : Finset (Fin ι)) (v : Fin ι → Fin m → ℂ) :
    (M.updateRow i (∑ k ∈ s, v k)).det = ∑ k ∈ s, (M.updateRow i (v k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Matrix.det_updateRow_add, ih, Finset.sum_insert has]

private lemma det_submatrix_solitonHtilde_eq {N ν : ℕ} {k l : Fin N → ℂ} (g : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0)
    (J R_emb : Fin ν ↪o Fin N) :
    ((solitonHtilde k l g).submatrix J R_emb).det =
      (∏ a : Fin ν, g (J a)) *
        ((-2 : ℂ) ^ ν * ∏ b : Fin ν, l (R_emb b)) *
        ((∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J b) ^ 2 - k (J a) ^ 2) * (l (R_emb a) ^ 2 - l (R_emb b) ^ 2)) /
          (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) ^ 2 - l (R_emb b) ^ 2))) := by
  let C : Matrix (Fin ν) (Fin ν) ℂ :=
    Matrix.cauchySubMatrix (fun a ↦ k (J a) ^ 2) (fun b ↦ l (R_emb b) ^ 2)
  let B : Matrix (Fin ν) (Fin ν) ℂ := Matrix.of fun a b ↦ (-2 * l (R_emb b)) * C a b
  have hmat : (solitonHtilde k l g).submatrix J R_emb = Matrix.of fun a b ↦ g (J a) * B a b := by
    ext a b
    simp only [B, C, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cauchySubMatrix_apply]
    rw [solitonHtilde_apply_eq g (hsub (J a) (R_emb b)) (hadd (J a) (R_emb b))]
    ring
  rw [hmat, Matrix.det_mul_column]
  have hB : B.det =
      ((-2 : ℂ) ^ ν * ∏ b : Fin ν, l (R_emb b)) *
        ((∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J b) ^ 2 - k (J a) ^ 2) * (l (R_emb a) ^ 2 - l (R_emb b) ^ 2)) /
          (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) ^ 2 - l (R_emb b) ^ 2))) := by
    have hB_mat : B = Matrix.of fun a b ↦ (-2 * l (R_emb b)) * C a b := rfl
    rw [hB_mat, Matrix.det_mul_row,
      Matrix.det_cauchySubMatrix (x := fun a ↦ k (J a) ^ 2) (y := fun b ↦ l (R_emb b) ^ 2)
        (fun a b ↦ sq_sub_sq_ne_zero (hsub _ _) (hadd _ _))]
    have hscale :
        (∏ b : Fin ν, -2 * l (R_emb b)) = (-2 : ℂ) ^ ν * ∏ b : Fin ν, l (R_emb b) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hscale]
  rw [hB]
  ring

private lemma det_submatrix_solitonH_eq {N ν : ℕ} {k l : Fin N → ℂ} (h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (J R_emb : Fin ν ↪o Fin N) :
    ((solitonH k l h).submatrix R_emb J).det =
      ((-1 : ℂ) ^ ν * ∏ b : Fin ν, h (R_emb b)) *
        ((∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J b) - k (J a)) * (l (R_emb a) - l (R_emb b))) /
          (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) - l (R_emb b)))) := by
  let C : Matrix (Fin ν) (Fin ν) ℂ :=
    Matrix.cauchySubMatrix (fun a ↦ k (J a)) (fun b ↦ l (R_emb b))
  have hmat :
      Matrix.transpose ((solitonH k l h).submatrix R_emb J) =
        Matrix.of fun a b : Fin ν ↦ (-h (R_emb b)) * C a b := by
    ext a b
    simp only [C, Matrix.transpose_apply, Matrix.submatrix_apply, solitonH_apply, Matrix.of_apply,
      Matrix.cauchySubMatrix_apply]
    have hs : k (J a) - l (R_emb b) ≠ 0 := hsub (J a) (R_emb b)
    have hl : l (R_emb b) - k (J a) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs).symm
    field_simp
    ring
  rw [← Matrix.det_transpose, hmat, Matrix.det_mul_row,
    Matrix.det_cauchySubMatrix (x := fun a ↦ k (J a)) (y := fun b ↦ l (R_emb b))
      (fun a b ↦ hsub (J a) (R_emb b)), prod_neg_eq]

/-- **Soliton Cauchy minor product for Eq. (4.17)**: for order embeddings
`J R_emb : Fin ν ↪o Fin N`, under nonvanishing denominator guards `k n - l j ≠ 0` and
`k n + l j ≠ 0`, the product of the `(J, R_emb)` minor of `solitonHtilde k l g` and the
`(R_emb, J)` minor of `solitonH k l h` equals the closed-form rational product. -/
theorem det_submatrix_solitonHtilde_mul_det_submatrix_solitonH {N ν : ℕ}
    {k l : Fin N → ℂ} (g h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0)
    (J R_emb : Fin ν ↪o Fin N) :
    ((solitonHtilde k l g).submatrix J R_emb).det * ((solitonH k l h).submatrix R_emb J).det =
      (2 : ℂ) ^ ν * (∏ a : Fin ν, g (J a)) * (∏ b : Fin ν, l (R_emb b) * h (R_emb b)) *
        (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
          (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b)) *
            (l (R_emb a) ^ 2 - l (R_emb b) ^ 2) * (l (R_emb a) - l (R_emb b))) /
        (∏ a : Fin ν, ∏ b : Fin ν,
          (k (J a) ^ 2 - l (R_emb b) ^ 2) * (k (J a) - l (R_emb b))) := by
  rw [det_submatrix_solitonHtilde_eq g hsub hadd J R_emb,
    det_submatrix_solitonH_eq h hsub J R_emb]
  have hnum_eq :
      (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
          (k (J b) ^ 2 - k (J a) ^ 2) * (l (R_emb a) ^ 2 - l (R_emb b) ^ 2)) *
          (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J b) - k (J a)) * (l (R_emb a) - l (R_emb b))) =
        ∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
          (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b)) *
            (l (R_emb a) ^ 2 - l (R_emb b) ^ 2) * (l (R_emb a) - l (R_emb b)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    ring
  have hden_eq :
      (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) ^ 2 - l (R_emb b) ^ 2)) *
          (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) - l (R_emb b))) =
        ∏ a : Fin ν, ∏ b : Fin ν,
          (k (J a) ^ 2 - l (R_emb b) ^ 2) * (k (J a) - l (R_emb b)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hpow : (-2 : ℂ) ^ ν * (-1 : ℂ) ^ ν = (2 : ℂ) ^ ν := by
    rw [← mul_pow]
    norm_num
  calc
    ((∏ a : Fin ν, g (J a)) * ((-2 : ℂ) ^ ν * ∏ b : Fin ν, l (R_emb b)) *
        ((∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J b) ^ 2 - k (J a) ^ 2) * (l (R_emb a) ^ 2 - l (R_emb b) ^ 2)) /
          (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) ^ 2 - l (R_emb b) ^ 2)))) *
      (((-1 : ℂ) ^ ν * ∏ b : Fin ν, h (R_emb b)) *
        ((∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J b) - k (J a)) * (l (R_emb a) - l (R_emb b))) /
          (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) - l (R_emb b)))))
        = (((-2 : ℂ) ^ ν * (-1 : ℂ) ^ ν) * (∏ a : Fin ν, g (J a)) *
            ((∏ b : Fin ν, l (R_emb b)) * (∏ b : Fin ν, h (R_emb b))) *
            ((∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
                (k (J b) ^ 2 - k (J a) ^ 2) * (l (R_emb a) ^ 2 - l (R_emb b) ^ 2)) *
              (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
                (k (J b) - k (J a)) * (l (R_emb a) - l (R_emb b))))) /
            ((∏ a : Fin ν, ∏ b : Fin ν, (k (J a) ^ 2 - l (R_emb b) ^ 2)) *
              (∏ a : Fin ν, ∏ b : Fin ν, (k (J a) - l (R_emb b)))) := by ring
    _ = (2 : ℂ) ^ ν * (∏ a : Fin ν, g (J a)) * (∏ b : Fin ν, l (R_emb b) * h (R_emb b)) *
          (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b)) *
              (l (R_emb a) ^ 2 - l (R_emb b) ^ 2) * (l (R_emb a) - l (R_emb b))) /
          (∏ a : Fin ν, ∏ b : Fin ν,
            (k (J a) ^ 2 - l (R_emb b) ^ 2) * (k (J a) - l (R_emb b))) := by
        rw [hpow, Finset.prod_mul_distrib, hnum_eq, hden_eq]

/-- **Full determinant expansion for Eq. (4.17)**:
`(1 + solitonHtilde k l g * solitonH k l h).det` in terms of Cauchy minor products over
`1 ≤ ν ≤ N` and order embeddings `J R_emb : Fin ν ↪o Fin N`. -/
theorem det_one_add_solitonHtilde_mul_solitonH_eq {N : ℕ} {k l : Fin N → ℂ} (g h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0) :
    (1 + solitonHtilde k l g * solitonH k l h).det =
      1 + ∑ ν ∈ Finset.Icc 1 N, ∑ J : Fin ν ↪o Fin N, ∑ R_emb : Fin ν ↪o Fin N,
        (2 : ℂ) ^ ν * (∏ a : Fin ν, g (J a)) * (∏ b : Fin ν, l (R_emb b) * h (R_emb b)) *
          (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
            (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b)) *
              (l (R_emb a) ^ 2 - l (R_emb b) ^ 2) * (l (R_emb a) - l (R_emb b))) /
          (∏ a : Fin ν, ∏ b : Fin ν,
            (k (J a) ^ 2 - l (R_emb b) ^ 2) * (k (J a) - l (R_emb b))) := by
  rw [det_one_add_eq_sum_principalMinor_orderEmb]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [det_submatrix_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun R_emb _ ↦ ?_
  exact det_submatrix_solitonHtilde_mul_det_submatrix_solitonH g h hsub hadd J R_emb

private lemma det_submatrix_prependCol_solitonHtilde_eq {N μ : ℕ} {k l : Fin N → ℂ}
    (g : Fin N → ℂ) (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0)
    (J : Fin (μ + 1) ↪o Fin N) (R' : Fin μ ↪o Fin N) :
    ((prependCol g (solitonHtilde k l g)).submatrix
        J (Fin.cons 0 (Fin.succ ∘ R'))).det =
      (∏ a : Fin (μ + 1), g (J a)) *
        ((-2 : ℂ) ^ μ * ∏ b : Fin μ, l (R' b)) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2)) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) ^ 2 - l (R' a) ^ 2))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) ^ 2 - l (R' b) ^ 2))) := by
  let C : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    borderedCauchySubMatrix (fun a ↦ k (J a) ^ 2) (fun b ↦ l (R' b) ^ 2)
  let B : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    Matrix.of fun a c ↦ (Fin.cons (1 : ℂ) (fun b ↦ -2 * l (R' b)) : Fin (μ + 1) → ℂ) c * C a c
  have hmat :
      (prependCol g (solitonHtilde k l g)).submatrix J (Fin.cons 0 (Fin.succ ∘ R')) =
        Matrix.of fun a c ↦ g (J a) * B a c := by
    ext a c
    cases c using Fin.cases with
    | zero => simp [B, C]
    | succ b =>
      simp only [B, C, Matrix.submatrix_apply, Fin.cons_succ, Function.comp_apply,
        prependCol_apply, Matrix.of_apply, borderedCauchySubMatrix_apply]
      rw [solitonHtilde_apply_eq g (hsub (J a) (R' b)) (hadd (J a) (R' b))]
      ring
  rw [hmat, Matrix.det_mul_column]
  have hB : B.det =
      ((-2 : ℂ) ^ μ * ∏ b : Fin μ, l (R' b)) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2)) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) ^ 2 - l (R' a) ^ 2))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) ^ 2 - l (R' b) ^ 2))) := by
    have hB_mat :
        B = Matrix.of fun a c ↦
          (Fin.cons (1 : ℂ) (fun b ↦ -2 * l (R' b)) : Fin (μ + 1) → ℂ) c * C a c := rfl
    rw [hB_mat, Matrix.det_mul_row,
      det_borderedCauchySubMatrix (x := fun a ↦ k (J a) ^ 2) (y := fun b ↦ l (R' b) ^ 2)
        (fun a b ↦ sq_sub_sq_ne_zero (hsub _ _) (hadd _ _))]
    have hscale :
        (∏ c : Fin (μ + 1), (Fin.cons (1 : ℂ) (fun b ↦ -2 * l (R' b)) : Fin (μ + 1) → ℂ) c) =
          (-2 : ℂ) ^ μ * ∏ b : Fin μ, l (R' b) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, one_mul, Fin.cons_succ]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hscale]
  rw [hB]
  ring

private lemma det_submatrix_prependRow_solitonH_eq {N μ : ℕ} {k l : Fin N → ℂ} (h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (J : Fin (μ + 1) ↪o Fin N) (R' : Fin μ ↪o Fin N) :
    ((prependRow (fun _ ↦ 1) (solitonH k l h)).submatrix
        (Fin.cons 0 (Fin.succ ∘ R')) J).det =
      ((-1 : ℂ) ^ μ * ∏ b : Fin μ, h (R' b)) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) - k (J b))) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) - l (R' a)))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) - l (R' b)))) := by
  let C : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    borderedCauchySubMatrix (fun a ↦ k (J a)) (fun b ↦ l (R' b))
  have hmat :
      Matrix.transpose
          ((prependRow (fun _ ↦ 1) (solitonH k l h)).submatrix
            (Fin.cons 0 (Fin.succ ∘ R')) J) =
        Matrix.of fun a c : Fin (μ + 1) ↦
          (Fin.cons (1 : ℂ) (fun b ↦ -h (R' b)) : Fin (μ + 1) → ℂ) c * C a c := by
    ext a c
    cases c using Fin.cases with
    | zero => simp [C]
    | succ b =>
      simp only [C, Matrix.transpose_apply, Matrix.submatrix_apply, Fin.cons_succ,
        Function.comp_apply, prependRow_apply, solitonH_apply, Matrix.of_apply,
        borderedCauchySubMatrix_apply]
      have hs : k (J a) - l (R' b) ≠ 0 := hsub (J a) (R' b)
      have hl : l (R' b) - k (J a) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs).symm
      field_simp
      ring
  rw [← Matrix.det_transpose, hmat, Matrix.det_mul_row,
    det_borderedCauchySubMatrix (x := fun a ↦ k (J a)) (y := fun b ↦ l (R' b))
      (fun a b ↦ hsub (J a) (R' b))]
  have hscale :
      (∏ c : Fin (μ + 1), (Fin.cons (1 : ℂ) (fun b ↦ -h (R' b)) : Fin (μ + 1) → ℂ) c) =
        (-1 : ℂ) ^ μ * ∏ b : Fin μ, h (R' b) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, one_mul, Fin.cons_succ, prod_neg_eq]
  rw [hscale]

/-- **Soliton Cauchy minor product for Eq. (4.21)**: for `J : Fin (μ + 1) ↪o Fin N` and
`R' : Fin μ ↪o Fin N`, under `k n - l j ≠ 0` and `k n + l j ≠ 0`, the `0`-augmented minor product
of `prependCol g (solitonHtilde k l g)` and `prependRow (fun _ ↦ 1) (solitonH k l h)`
equals the closed-form rational product. -/
theorem det_submatrix_prependCol_solitonHtilde_mul_det_submatrix_prependRow_solitonH {N μ : ℕ}
    {k l : Fin N → ℂ} (g h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0)
    (J : Fin (μ + 1) ↪o Fin N) (R' : Fin μ ↪o Fin N) :
    ((prependCol g (solitonHtilde k l g)).submatrix
          J (Fin.cons 0 (Fin.succ ∘ R'))).det *
        ((prependRow (fun _ ↦ 1) (solitonH k l h)).submatrix
          (Fin.cons 0 (Fin.succ ∘ R')) J).det =
      (2 : ℂ) ^ μ * (∏ a : Fin (μ + 1), g (J a)) * (∏ b : Fin μ, l (R' b) * h (R' b)) *
        ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
            (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b))) *
          (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a,
            (l (R' a) ^ 2 - l (R' b) ^ 2) * (l (R' a) - l (R' b)))) /
        (∏ a : Fin (μ + 1), ∏ b : Fin μ,
          (k (J a) ^ 2 - l (R' b) ^ 2) * (k (J a) - l (R' b))) := by
  rw [det_submatrix_prependCol_solitonHtilde_eq g hsub hadd J R',
    det_submatrix_prependRow_solitonH_eq h hsub J R']
  have hk_num :
      (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2)) *
          (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) - k (J b))) =
        ∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
          (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hl_num :
      (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) ^ 2 - l (R' a) ^ 2)) *
          (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) - l (R' a))) =
        ∏ a : Fin μ, ∏ b ∈ Finset.Ioi a,
          (l (R' a) ^ 2 - l (R' b) ^ 2) * (l (R' a) - l (R' b)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    ring
  have hden_eq :
      (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) ^ 2 - l (R' b) ^ 2)) *
          (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) - l (R' b))) =
        ∏ a : Fin (μ + 1), ∏ b : Fin μ,
          (k (J a) ^ 2 - l (R' b) ^ 2) * (k (J a) - l (R' b)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hpow : (-2 : ℂ) ^ μ * (-1 : ℂ) ^ μ = (2 : ℂ) ^ μ := by
    rw [← mul_pow]
    norm_num
  calc
    ((∏ a : Fin (μ + 1), g (J a)) * ((-2 : ℂ) ^ μ * ∏ b : Fin μ, l (R' b)) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2)) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) ^ 2 - l (R' a) ^ 2))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) ^ 2 - l (R' b) ^ 2)))) *
      (((-1 : ℂ) ^ μ * ∏ b : Fin μ, h (R' b)) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) - k (J b))) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) - l (R' a)))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) - l (R' b)))))
        = (((-2 : ℂ) ^ μ * (-1 : ℂ) ^ μ) * (∏ a : Fin (μ + 1), g (J a)) *
            ((∏ b : Fin μ, l (R' b)) * (∏ b : Fin μ, h (R' b))) *
            (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) ^ 2 - k (J b) ^ 2)) *
                (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (k (J a) - k (J b)))) *
              ((∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) ^ 2 - l (R' a) ^ 2)) *
                (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (l (R' b) - l (R' a)))))) /
            ((∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) ^ 2 - l (R' b) ^ 2)) *
              (∏ a : Fin (μ + 1), ∏ b : Fin μ, (k (J a) - l (R' b)))) := by ring
    _ = (2 : ℂ) ^ μ * (∏ a : Fin (μ + 1), g (J a)) * (∏ b : Fin μ, l (R' b) * h (R' b)) *
          ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
              (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b))) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a,
              (l (R' a) ^ 2 - l (R' b) ^ 2) * (l (R' a) - l (R' b)))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ,
            (k (J a) ^ 2 - l (R' b) ^ 2) * (k (J a) - l (R' b))) := by
        rw [hpow, Finset.prod_mul_distrib, hk_num, hl_num, hden_eq]

/-- **Full bordered numerator expansion for Eq. (4.21)**:
`(1 + solitonHtilde k l g * solitonH k l h + Matrix.vecMulVec g (fun _ ↦ 1)).det - (1 + ...).det`
in terms of Cauchy minor products over `μ < N`, `J : Fin (μ + 1) ↪o Fin N`, and
`R' : Fin μ ↪o Fin N`. -/
theorem det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub {N : ℕ} {k l : Fin N → ℂ}
    (g h : Fin N → ℂ) (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0) :
    (1 + solitonHtilde k l g * solitonH k l h + Matrix.vecMulVec g (fun _ ↦ 1)).det -
        (1 + solitonHtilde k l g * solitonH k l h).det =
      ∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ∑ R' : Fin μ ↪o Fin N,
        (2 : ℂ) ^ μ * (∏ a : Fin (μ + 1), g (J a)) * (∏ b : Fin μ, l (R' b) * h (R' b)) *
          ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
              (k (J a) ^ 2 - k (J b) ^ 2) * (k (J a) - k (J b))) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a,
              (l (R' a) ^ 2 - l (R' b) ^ 2) * (l (R' a) - l (R' b)))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin μ,
            (k (J a) ^ 2 - l (R' b) ^ 2) * (k (J a) - l (R' b))) := by
  rw [det_one_add_mul_add_vecMulVec_sub]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun J _ ↦
    Finset.sum_congr rfl fun R' _ ↦ ?_
  exact det_submatrix_prependCol_solitonHtilde_mul_det_submatrix_prependRow_solitonH
    g h hsub hadd J R'

private lemma det_submatrix_prependCol_solitonH_eq {N μ : ℕ} {k l : Fin N → ℂ} (h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (J : Fin (μ + 1) ↪o Fin N) (R' : Fin μ ↪o Fin N) :
    ((prependCol h (solitonH k l h)).submatrix J (Fin.cons 0 (Fin.succ ∘ R'))).det =
      (∏ b : Fin (μ + 1), h (J b)) *
        ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) - l (J b))) *
          ((-1 : ℂ) ^ (μ * (μ - 1) / 2) *
            ∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (k (R' a) - k (R' b)))) /
        (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b))) := by
  let C : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    borderedCauchySubMatrix (fun b ↦ l (J b)) (fun a ↦ k (R' a))
  have hmat :
      (prependCol h (solitonH k l h)).submatrix J (Fin.cons 0 (Fin.succ ∘ R')) =
        Matrix.of fun b c : Fin (μ + 1) ↦ h (J b) * C b c := by
    ext b c
    cases c using Fin.cases with
    | zero => simp [C]
    | succ a =>
      simp only [C, Matrix.submatrix_apply, Fin.cons_succ, Function.comp_apply,
        prependCol_apply, solitonH_apply, Matrix.of_apply, borderedCauchySubMatrix_apply]
      ring
  have h1_sub : ∀ b a, l (J b) - k (R' a) ≠ 0 :=
    fun b a ↦ sub_ne_zero.mpr (sub_ne_zero.mp (hsub (R' a) (J b))).symm
  rw [hmat, Matrix.det_mul_column,
    det_borderedCauchySubMatrix (x := fun b ↦ l (J b)) (y := fun a ↦ k (R' a)) h1_sub,
    prod_Ioi_sub_swap (fun a ↦ k (R' a))]
  have hden_swap :
      (∏ b : Fin (μ + 1), ∏ a : Fin μ, (l (J b) - k (R' a))) =
        (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b))) := by
    have hneg :
        (∏ b : Fin (μ + 1), ∏ a : Fin μ, (l (J b) - k (R' a))) =
          (-1 : ℂ) ^ ((μ + 1) * μ) *
            (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b))) := by
      calc
        (∏ b : Fin (μ + 1), ∏ a : Fin μ, (l (J b) - k (R' a)))
            = ∏ b : Fin (μ + 1), ∏ a : Fin μ, ((-1 : ℂ) * (k (R' a) - l (J b))) := by
              refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
              ring
        _ = (-1 : ℂ) ^ ((μ + 1) * μ) *
              (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b))) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← pow_mul, mul_comm μ (μ + 1)]
    have heven : (-1 : ℂ) ^ ((μ + 1) * μ) = 1 := by
      obtain ⟨t, ht⟩ := Nat.even_mul_pred_self (μ + 1)
      have hmul : (μ + 1) * μ = 2 * t := by
        rw [Nat.add_sub_cancel] at ht
        omega
      rw [hmul, pow_mul]
      norm_num
    rw [hneg, heven, one_mul]
  rw [hden_swap]
  ring

private lemma det_solitonHtilde_row_eq {N μ : ℕ} {k l : Fin N → ℂ} (g : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0)
    (J : Fin (μ + 1) ↪o Fin N) (n₀ : Fin N) (R' : Fin μ ↪o Fin N) :
    (Matrix.of (Fin.cons (fun b ↦ 2 * l (J b) * g n₀ / (k n₀ ^ 2 - l (J b) ^ 2))
        (fun a b ↦ solitonHtilde k l g (R' a) (J b)))).det =
      ((-1 : ℂ) ^ μ * (g n₀ * ∏ a : Fin μ, g (R' a))) *
        ((2 : ℂ) ^ (μ + 1) * ∏ b : Fin (μ + 1), l (J b)) *
        (((-1 : ℂ) ^ ((μ + 1) * μ / 2) *
          (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
            ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 -
              (Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) b ^ 2)) *
          (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1),
            ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 - l (J b) ^ 2))) := by
  let x : Fin (μ + 1) → ℂ := Fin.cons (k n₀) (k ∘ R')
  have hx_sub : ∀ a b : Fin (μ + 1), x a - l (J b) ≠ 0 := by
    intro a b
    cases a using Fin.cases with
    | zero => exact hsub n₀ (J b)
    | succ a' => exact hsub (R' a') (J b)
  have hx_add : ∀ a b : Fin (μ + 1), x a + l (J b) ≠ 0 := by
    intro a b
    cases a using Fin.cases with
    | zero => exact hadd n₀ (J b)
    | succ a' => exact hadd (R' a') (J b)
  let C : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    Matrix.cauchySubMatrix (fun a ↦ x a ^ 2) (fun b ↦ l (J b) ^ 2)
  let B : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    Matrix.of fun a b ↦ (2 * l (J b)) * C a b
  have hmat :
      Matrix.of (Fin.cons (fun b ↦ 2 * l (J b) * g n₀ / (k n₀ ^ 2 - l (J b) ^ 2))
          (fun a b ↦ solitonHtilde k l g (R' a) (J b))) =
        Matrix.of fun a b : Fin (μ + 1) ↦
          (Fin.cons (g n₀) (fun a' ↦ -g (R' a')) : Fin (μ + 1) → ℂ) a * B a b := by
    ext a b
    cases a using Fin.cases with
    | zero =>
      simp only [B, C, Matrix.of_apply, Fin.cons_zero, Matrix.cauchySubMatrix_apply, x]
      ring
    | succ a' =>
      simp only [B, C, Matrix.of_apply, Fin.cons_succ, Matrix.cauchySubMatrix_apply, x,
        Function.comp_apply]
      rw [solitonHtilde_apply_eq g (hsub (R' a') (J b)) (hadd (R' a') (J b))]
      ring
  rw [hmat, Matrix.det_mul_column]
  have hB :
      B.det =
        ((2 : ℂ) ^ (μ + 1) * ∏ b : Fin (μ + 1), l (J b)) *
          (((-1 : ℂ) ^ ((μ + 1) * μ / 2) *
            (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (x a ^ 2 - x b ^ 2)) *
            (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2))) /
            (∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1), (x a ^ 2 - l (J b) ^ 2))) := by
    have hB_mat : B = Matrix.of fun a b ↦ (2 * l (J b)) * C a b := rfl
    rw [hB_mat, Matrix.det_mul_row,
      Matrix.det_cauchySubMatrix (x := fun a ↦ x a ^ 2) (y := fun b ↦ l (J b) ^ 2)
        (fun a b ↦ sq_sub_sq_ne_zero (hx_sub a b) (hx_add a b))]
    have hcol :
        (∏ b : Fin (μ + 1), 2 * l (J b)) = (2 : ℂ) ^ (μ + 1) * ∏ b : Fin (μ + 1), l (J b) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnum_split :
        (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
            (x b ^ 2 - x a ^ 2) * (l (J a) ^ 2 - l (J b) ^ 2)) =
          (-1 : ℂ) ^ ((μ + 1) * μ / 2) *
            (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (x a ^ 2 - x b ^ 2)) *
            (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2)) := by
      have hsplit :
          (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
              (x b ^ 2 - x a ^ 2) * (l (J a) ^ 2 - l (J b) ^ 2)) =
            (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (x b ^ 2 - x a ^ 2)) *
              (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
      rw [hsplit, prod_Ioi_sub_swap (fun a ↦ x a ^ 2), Nat.add_sub_cancel, mul_assoc]
    rw [hcol, hnum_split]
  have hrow :
      (∏ a : Fin (μ + 1), (Fin.cons (g n₀) (fun a' ↦ -g (R' a')) : Fin (μ + 1) → ℂ) a) =
        (-1 : ℂ) ^ μ * (g n₀ * ∏ a : Fin μ, g (R' a)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, prod_neg_eq]
    ring
  rw [hrow, hB]
  ring

/-- **Soliton Cauchy minor product for Eq. (4.23)**: for `J : Fin (μ + 1) ↪o Fin N`,
`n₀ : Fin N`, and `R' : Fin μ ↪o Fin N`, under `k n - l j ≠ 0` and `k n + l j ≠ 0`, the product
of the `0`-augmented `solitonH` minor `M₁` and the `(n₀, R')`-row `solitonHtilde` minor `M₂`
equals the closed-form rational product. -/
theorem det_submatrix_prependCol_solitonH_mul_det_solitonHtilde_row {N μ : ℕ}
    {k l : Fin N → ℂ} (g h : Fin N → ℂ)
    (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0)
    (J : Fin (μ + 1) ↪o Fin N) (n₀ : Fin N) (R' : Fin μ ↪o Fin N) :
    let M₁ : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
      (prependCol h (solitonH k l h)).submatrix J (Fin.cons 0 (Fin.succ ∘ R'))
    let M₂ : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
      Matrix.of (Fin.cons (fun b ↦ 2 * l (J b) * g n₀ / (k n₀ ^ 2 - l (J b) ^ 2))
        (fun a b ↦ solitonHtilde k l g (R' a) (J b)))
    M₁.det * M₂.det =
      (2 : ℂ) ^ (μ + 1) * (∏ b : Fin (μ + 1), h (J b) * l (J b)) *
        (g n₀ * ∏ a : Fin μ, g (R' a)) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) - l (J b))) *
            (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (k (R' a) - k (R' b)))) /
          (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b)))) *
        (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
            ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 -
              (Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) b ^ 2)) *
            (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2))) /
          (∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1),
            ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 - l (J b) ^ 2))) := by
  dsimp only
  rw [det_submatrix_prependCol_solitonH_eq h hsub J R',
    det_solitonHtilde_row_eq g hsub hadd J n₀ R']
  have hsign :
      (-1 : ℂ) ^ (μ * (μ - 1) / 2) * (-1 : ℂ) ^ μ * (-1 : ℂ) ^ ((μ + 1) * μ / 2) = 1 := by
    have hexp : (μ + 1) * μ / 2 = μ * (μ - 1) / 2 + μ := by
      cases μ with
      | zero => simp
      | succ m =>
        have hmul : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        rw [Nat.add_sub_cancel, hmul, Nat.mul_add_div (by decide)]
        omega
    rw [← pow_add, ← pow_add, hexp]
    have h2 : μ * (μ - 1) / 2 + μ + (μ * (μ - 1) / 2 + μ) = 2 * (μ * (μ - 1) / 2 + μ) := by ring
    rw [h2, pow_mul]
    norm_num
  have hprod_hl :
      (∏ b : Fin (μ + 1), h (J b)) * (∏ b : Fin (μ + 1), l (J b)) =
        ∏ b : Fin (μ + 1), h (J b) * l (J b) := by
    rw [Finset.prod_mul_distrib]
  set x : Fin (μ + 1) → ℂ := Fin.cons (k n₀) (k ∘ R')
  set pH : ℂ := ∏ b : Fin (μ + 1), h (J b)
  set pL : ℂ := ∏ b : Fin (μ + 1), l (J b)
  set pG : ℂ := g n₀ * ∏ a : Fin μ, g (R' a)
  set numL : ℂ := ∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) - l (J b))
  set numK : ℂ := ∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (k (R' a) - k (R' b))
  set den₁ : ℂ := ∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b))
  set numX₂ : ℂ := ∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (x a ^ 2 - x b ^ 2)
  set numL₂ : ℂ := ∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2)
  set den₂ : ℂ := ∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1), (x a ^ 2 - l (J b) ^ 2)
  calc
    (pH * (numL * ((-1 : ℂ) ^ (μ * (μ - 1) / 2) * numK)) / den₁) *
        ((-1 : ℂ) ^ μ * pG * ((2 : ℂ) ^ (μ + 1) * pL) *
          (((-1 : ℂ) ^ ((μ + 1) * μ / 2) * numX₂ * numL₂) / den₂))
        = ((-1 : ℂ) ^ (μ * (μ - 1) / 2) * (-1 : ℂ) ^ μ * (-1 : ℂ) ^ ((μ + 1) * μ / 2)) *
            ((2 : ℂ) ^ (μ + 1) * (pH * pL) * pG *
              ((numL * numK) / den₁) * ((numX₂ * numL₂) / den₂)) := by ring
    _ = (2 : ℂ) ^ (μ + 1) * (∏ b : Fin (μ + 1), h (J b) * l (J b)) * pG *
          ((numL * numK) / den₁) * ((numX₂ * numL₂) / den₂) := by
        rw [hsign, one_mul, hprod_hl]

/-- **Full bordered numerator expansion for Eq. (4.23)**:
`(1 + solitonH k l h * solitonHtilde k l g + Matrix.vecMulVec h e).det - (1 + ...).det`
with `e j = (∑ n, g n / (k n - l j)) - ∑ n, g n / (k n + l j)` in terms of Cauchy minor products
over `μ < N`, `J : Fin (μ + 1) ↪o Fin N`, `n₀ : Fin N`, and `R' : Fin μ ↪o Fin N`. -/
theorem det_one_add_solitonH_mul_solitonHtilde_add_vecMulVec_sub {N : ℕ} {k l : Fin N → ℂ}
    (g h : Fin N → ℂ) (hsub : ∀ n j, k n - l j ≠ 0) (hadd : ∀ n j, k n + l j ≠ 0) :
    let e : Fin N → ℂ := fun j ↦ (∑ n : Fin N, g n / (k n - l j)) - ∑ n : Fin N, g n / (k n + l j)
    (1 + solitonH k l h * solitonHtilde k l g + Matrix.vecMulVec h e).det -
        (1 + solitonH k l h * solitonHtilde k l g).det =
      ∑ μ ∈ Finset.range N, ∑ J : Fin (μ + 1) ↪o Fin N, ∑ n₀ : Fin N, ∑ R' : Fin μ ↪o Fin N,
        (2 : ℂ) ^ (μ + 1) * (∏ b : Fin (μ + 1), h (J b) * l (J b)) *
          (g n₀ * ∏ a : Fin μ, g (R' a)) *
          (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) - l (J b))) *
              (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a, (k (R' a) - k (R' b)))) /
            (∏ b : Fin (μ + 1), ∏ a : Fin μ, (k (R' a) - l (J b)))) *
          (((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
              ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 -
                (Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) b ^ 2)) *
              (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a, (l (J a) ^ 2 - l (J b) ^ 2))) /
            (∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1),
              ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 - l (J b) ^ 2))) := by
  dsimp only
  let e : Fin N → ℂ := fun j ↦ (∑ n : Fin N, g n / (k n - l j)) - ∑ n : Fin N, g n / (k n + l j)
  rw [det_one_add_mul_add_vecMulVec_sub]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R' _ ↦ ?_
  let B : Matrix (Fin (μ + 1)) (Fin (μ + 1)) ℂ :=
    (prependRow e (solitonHtilde k l g)).submatrix (Fin.cons 0 (Fin.succ ∘ R')) J
  have he_row :
      B.row 0 = ∑ n₀ : Fin N, fun b ↦ 2 * l (J b) * g n₀ / (k n₀ ^ 2 - l (J b) ^ 2) := by
    ext b
    simp only [B, Matrix.row_apply, Matrix.submatrix_apply, Fin.cons_zero,
      prependRow_apply, Finset.sum_apply, e]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
    have hs : k n₀ - l (J b) ≠ 0 := hsub n₀ (J b)
    have ha : k n₀ + l (J b) ≠ 0 := hadd n₀ (J b)
    have hsq : k n₀ ^ 2 - l (J b) ^ 2 ≠ 0 := sq_sub_sq_ne_zero hs ha
    field_simp
    ring
  have hB_det :
      B.det =
        ∑ n₀ : Fin N,
          (Matrix.of (Fin.cons (fun b ↦ 2 * l (J b) * g n₀ / (k n₀ ^ 2 - l (J b) ^ 2))
            (fun a b ↦ solitonHtilde k l g (R' a) (J b)))).det := by
    let row0 : Fin (μ + 1) → ℂ :=
      ∑ n₀ : Fin N, fun b ↦ 2 * l (J b) * g n₀ / (k n₀ ^ 2 - l (J b) ^ 2)
    have hupd : B = B.updateRow 0 row0 := by
      ext i b
      cases i using Fin.cases with
      | zero => simpa [Matrix.updateRow_self, row0] using congrFun he_row b
      | succ a => simp
    conv_lhs => rw [hupd, det_updateRow_sum_finset]
    refine Finset.sum_congr rfl fun n₀ _ ↦ congrArg Matrix.det ?_
    ext i b
    cases i using Fin.cases with
    | zero => simp [Matrix.updateRow_self]
    | succ a => simp [B]
  rw [hB_det, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  exact det_submatrix_prependCol_solitonH_mul_det_solitonHtilde_row g h hsub hadd J n₀ R'

end SolitonCauchyMinorProducts

end Papers.arxiv_1406_6749
