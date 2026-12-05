module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v1, https://arxiv.org/abs/1407.3343v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Hom.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Generalized Weight-Function Stirling Arrays

This module formalizes the two-weight generalized Stirling array
$A^{\mathbf{v}, \mathbf{w}}_{n, k}$ indexed by weight sequences
$\mathbf{v}, \mathbf{w} : \mathbb{N} \to K$ over a semiring or commutative ring $K$, as
introduced in Section 2 of Roberto B. Corcino, Richell O. Celeste, and Ken Joffaniel M. Gonzales,
*Generalized $q$-Stirling numbers and normal ordering* (`arXiv:1407.3343v1`). Matrix
factorization, orthogonality, inverse relations, convolution, recurrences, and Carlitz identities
for $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ live in `Papers.arxiv_1407_3343.WeightedStirlingMatrix`.

## Main declarations

- `Papers.arxiv_1407_3343.genStirlingA`, `Papers.arxiv_1407_3343.shiftWeight`:
  the weight-function Stirling array $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ and shifted weight
  sequence $\mathbf{v}_{+m}(i) = v_{i + m}$.
- `Papers.arxiv_1407_3343.genStirlingA_zero_col`,
  `Papers.arxiv_1407_3343.map_genStirlingA`,
  `Papers.arxiv_1407_3343.genStirlingA_smul_left`,
  `Papers.arxiv_1407_3343.genStirlingA_smul_right`,
  `Papers.arxiv_1407_3343.genStirlingA_smul`:
  zeroth-column product formula, ring-homomorphism functoriality, and homogeneity under weight
  scaling.
- `Papers.arxiv_1407_3343.genStirlingA_eq_sum_strictMono`,
  `Papers.arxiv_1407_3343.genStirlingA_eq_sum_monotone`,
  `Papers.arxiv_1407_3343.genStirlingA_eq_sum_composition`,
  `Papers.arxiv_1407_3343.genStirlingA_zero_right_eq_esymm`,
  `Papers.arxiv_1407_3343.genStirlingA_zero_left_eq_hsymm`:
  symmetric-function representations over strictly increasing tuples, nondecreasing tuples, weak
  compositions, and specializations to elementary and complete homogeneous symmetric polynomials.
  Matrix factorization, orthogonality, inverse relations, convolution, recurrences, and Carlitz
  identities are provided in `Papers.arxiv_1407_3343.WeightedStirlingMatrix`.

## Source correspondence

Formalizes the recursive definition, homogeneity properties, and symmetric-function
representations (Theorem 1, Eqs. (3)--(6)) in Section 2 of
`main.tex`; the remaining Section 2 identities (Theorem 2,
Theorem 5, Carlitz's Eq. (19), and Theorem 7) live in
`Papers.arxiv_1407_3343.WeightedStirlingMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_1407_3343

section Basic

variable {K L : Type*} [Semiring K] [Semiring L]

/-- The generalized weight-function Stirling array $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ over a
semiring `K` for weight functions `v w : ℕ → K`, defined by $A^{\mathbf{v}, \mathbf{w}}_{0, 0} = 1$,
$A^{\mathbf{v}, \mathbf{w}}_{0, k + 1} = 0$,
$A^{\mathbf{v}, \mathbf{w}}_{n + 1, 0} = (v_n + w_0) A^{\mathbf{v}, \mathbf{w}}_{n, 0}$, and
$A^{\mathbf{v}, \mathbf{w}}_{n + 1, k + 1} = A^{\mathbf{v}, \mathbf{w}}_{n, k} +
(v_n + w_{k + 1}) A^{\mathbf{v}, \mathbf{w}}_{n, k + 1}$. -/
def genStirlingA (v w : ℕ → K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (v n + w 0) * genStirlingA v w n 0
  | n + 1, k + 1 =>
      genStirlingA v w n k + (v n + w (k + 1)) * genStirlingA v w n (k + 1)

/-- The shifted weight function $\mathbf{v}_{+m}(i) = v_{i + m}$. -/
def shiftWeight {K : Type*} (v : ℕ → K) (m : ℕ) : ℕ → K := fun i ↦ v (i + m)

/-- Unfolding of `shiftWeight` at an index `i`. -/
@[simp, grind =] lemma shiftWeight_apply {K : Type*} (v : ℕ → K) (m i : ℕ) :
    shiftWeight v m i = v (i + m) := rfl

/-- Explicit match unfolding of `genStirlingA` in a semiring `K`. -/
lemma genStirlingA_def (v w : ℕ → K) (n k : ℕ) :
    genStirlingA v w n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (v n + w 0) * genStirlingA v w n 0
      | n + 1, k + 1 =>
          genStirlingA v w n k + (v n + w (k + 1)) * genStirlingA v w n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Origin evaluation $A^{\mathbf{v}, \mathbf{w}}_{0, 0} = 1$ in a semiring `K`. -/
@[simp, grind =] lemma genStirlingA_zero_zero (v w : ℕ → K) :
    genStirlingA v w 0 0 = 1 := rfl

/-- Top-row vanishing $A^{\mathbf{v}, \mathbf{w}}_{0, k + 1} = 0$ in a semiring `K`. -/
@[simp, grind =] lemma genStirlingA_zero_succ (v w : ℕ → K) (k : ℕ) :
    genStirlingA v w 0 (k + 1) = 0 := rfl

/-- Left-column recurrence
$A^{\mathbf{v}, \mathbf{w}}_{n + 1, 0} = (v_n + w_0) A^{\mathbf{v}, \mathbf{w}}_{n, 0}$ in a
semiring `K`. -/
@[simp, grind =] lemma genStirlingA_succ_zero (v w : ℕ → K) (n : ℕ) :
    genStirlingA v w (n + 1) 0 = (v n + w 0) * genStirlingA v w n 0 := rfl

/-- Triangular recurrence
$A^{\mathbf{v}, \mathbf{w}}_{n + 1, k + 1} = A^{\mathbf{v}, \mathbf{w}}_{n, k} +
(v_n + w_{k + 1}) A^{\mathbf{v}, \mathbf{w}}_{n, k + 1}$ in a semiring `K`. -/
@[simp, grind =] lemma genStirlingA_succ_succ (v w : ℕ → K) (n k : ℕ) :
    genStirlingA v w (n + 1) (k + 1) =
      genStirlingA v w n k + (v n + w (k + 1)) * genStirlingA v w n (k + 1) := rfl

/-- Vanishing of $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ above the diagonal ($n < k$) in a semiring
`K`. -/
@[simp, grind =] lemma genStirlingA_of_lt (v w : ℕ → K) {n k : ℕ} (h : n < k) :
    genStirlingA v w n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h); rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [genStirlingA_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, add_zero]

/-- Diagonal evaluation $A^{\mathbf{v}, \mathbf{w}}_{n, n} = 1$ in a semiring `K`. -/
@[simp, grind =] lemma genStirlingA_self (v w : ℕ → K) (n : ℕ) :
    genStirlingA v w n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genStirlingA_succ_succ, ih, genStirlingA_of_lt v w (Nat.lt_succ_self n), mul_zero,
      add_zero]

/-- Every semiring homomorphism preserves `genStirlingA`. -/
lemma map_genStirlingA (f : K →+* L) (v w : ℕ → K) (n k : ℕ) :
    f (genStirlingA v w n k) = genStirlingA (f ∘ v) (f ∘ w) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih]

end Basic

section Homogeneity

variable {K : Type*} [CommSemiring K]

/-- Zeroth-column product formula
$A^{\mathbf{v}, \mathbf{w}}_{n, 0} = \prod_{i = 0}^{n - 1} (v_i + w_0)$ over a commutative
semiring `K`. -/
lemma genStirlingA_zero_col (v w : ℕ → K) (n : ℕ) :
    genStirlingA v w n 0 = ∏ i ∈ Finset.range n, (v i + w 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [genStirlingA_succ_zero, ih, Finset.prod_range_succ, mul_comm]

/-- Homogeneity of $A^{a \mathbf{v}, a \mathbf{w}}_{n, k} = a^{n - k}
A^{\mathbf{v}, \mathbf{w}}_{n, k}$ under simultaneous scaling of both weight functions in a
commutative semiring `K`. -/
lemma genStirlingA_smul (a : K) (v w : ℕ → K) (n k : ℕ) :
    genStirlingA (fun i ↦ a * v i) (fun i ↦ a * w i) n k = a ^ (n - k) * genStirlingA v w n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [genStirlingA_succ_zero, ih 0, Nat.sub_zero, pow_succ']
      ring
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · have h1 : n + 1 < k + 1 := Nat.succ_lt_succ hlt
        rw [genStirlingA_of_lt _ _ h1, genStirlingA_of_lt _ _ h1, mul_zero]
      · simp
      · have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [genStirlingA_succ_succ, ih k, ih (k + 1), genStirlingA_succ_succ, hsub1, hsub2,
          pow_succ']
        ring

/-- Left homogeneity $A^{a \mathbf{v}, \mathbf{0}}_{n, k} = a^{n - k}
A^{\mathbf{v}, \mathbf{0}}_{n, k}$ in a commutative semiring `K`. -/
lemma genStirlingA_smul_left (a : K) (v : ℕ → K) (n k : ℕ) :
    genStirlingA (fun i ↦ a * v i) 0 n k = a ^ (n - k) * genStirlingA v 0 n k := by
  have h0 : (fun i : ℕ ↦ a * (0 : ℕ → K) i) = 0 := funext fun _ ↦ mul_zero a
  have h := genStirlingA_smul a v 0 n k
  rwa [h0] at h

/-- Right homogeneity
$A^{\mathbf{0}, a \mathbf{w}}_{n, k} = a^{n - k} A^{\mathbf{0}, \mathbf{w}}_{n, k}$ in a
commutative semiring `K`. -/
lemma genStirlingA_smul_right (a : K) (w : ℕ → K) (n k : ℕ) :
    genStirlingA 0 (fun i ↦ a * w i) n k = a ^ (n - k) * genStirlingA 0 w n k := by
  have h0 : (fun i : ℕ ↦ a * (0 : ℕ → K) i) = 0 := funext fun _ ↦ mul_zero a
  have h := genStirlingA_smul a 0 w n k
  rwa [h0] at h

end Homogeneity

section SymmetricRepresentations

/-- `Fintype` instance for bundled monotone maps `α →o β` between finite preorders with
decidable equality and decidable order. -/
scoped instance instFintypeOrderHom {α β : Type*} [Preorder α] [Preorder β]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableRel ((· ≤ ·) : α → α → Prop)]
    [DecidableRel ((· ≤ ·) : β → β → Prop)] : Fintype (α →o β) :=
  Fintype.ofEquiv (@RelHom α β (· ≤ ·) (· ≤ ·))
    (Equiv.symm (@OrderHom.equivRelHom α β _ _))

variable {K : Type*} [CommSemiring K]

private lemma orderEmbedding_fin_self_le {m n : ℕ} (f : Fin m ↪o Fin n) (j : Fin m) :
    (j : ℕ) ≤ f j := by
  rcases j with ⟨j, hj⟩
  dsimp only
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_lt hj
    have hlt : f ⟨j, hj'⟩ < f ⟨j + 1, hj⟩ :=
      f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hj') hlt)

private lemma orderEmbedding_fin_sub_le {m k : ℕ} (f : Fin m ↪o Fin (m + k)) (j : Fin m) :
    (f j : ℕ) - j ≤ k := by
  suffices h : ∀ d : ℕ, ∀ i : Fin m, m - 1 - i = d → (f i : ℕ) ≤ i + k by
    have := h (m - 1 - j) j rfl
    omega
  intro d
  induction d with
  | zero =>
    intro i hi
    have hlt : (f i : ℕ) < m + k := (f i).isLt
    have him : (i : ℕ) < m := i.isLt
    omega
  | succ d ih =>
    intro i hi
    have him : (i : ℕ) < m := i.isLt
    have hi1 : (i : ℕ) + 1 < m := by omega
    have hlt : f i < f ⟨(i : ℕ) + 1, hi1⟩ :=
      f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hle := ih ⟨(i : ℕ) + 1, hi1⟩ (by dsimp only; omega)
    dsimp only at hle
    omega

private def orderEmbeddingFinZeroEquiv (n : ℕ) : (Fin 0 ↪o Fin n) ≃ Unit where
  toFun _ := ()
  invFun _ := OrderEmbedding.ofIsEmpty
  left_inv f := by apply RelEmbedding.ext; intro j; exact j.elim0
  right_inv _ := rfl

private def orderEmbeddingFinSelfEquiv (n : ℕ) : (Fin n ↪o Fin n) ≃ Unit where
  toFun _ := ()
  invFun _ := RelEmbedding.refl (· ≤ ·)
  left_inv f := by
    apply RelEmbedding.ext
    intro j
    apply Fin.ext
    have h1 : (j : ℕ) ≤ f j := orderEmbedding_fin_self_le f j
    have h2 : (f j : ℕ) - j ≤ 0 := orderEmbedding_fin_sub_le (k := 0) f j
    dsimp only
    change (j : ℕ) = f j
    omega
  right_inv _ := rfl

private def lastAttachFun {m n : ℕ} (g : Fin m ↪o Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun j ↦ (g j).castSucc)

private lemma strictMono_lastAttachFun {m n : ℕ} (g : Fin m ↪o Fin n) :
    StrictMono (lastAttachFun g) := by
  intro a b hab
  refine Fin.lastCases (fun b hab ↦ ?_) (fun i b hab ↦ ?_) a b hab
  · exact absurd hab (Fin.le_last b).not_gt
  · refine Fin.lastCases (fun _ ↦ ?_) (fun j hab ↦ ?_) b hab
    · simp [lastAttachFun, Fin.castSucc_lt_last]
    · simp only [lastAttachFun, Fin.lastCases_castSucc, Fin.castSucc_lt_castSucc_iff]
      exact g.lt_iff_lt.mpr (Fin.castSucc_lt_castSucc_iff.mp hab)

private def orderEmbeddingFinSuccEquiv (m n : ℕ) :
    (Fin (m + 1) ↪o Fin (n + 1)) ≃ (Fin (m + 1) ↪o Fin n) ⊕ (Fin m ↪o Fin n) where
  toFun f :=
    if h : f (Fin.last m) = Fin.last n then
      Sum.inr
        { toFun := fun j ↦ ⟨(f j.castSucc : ℕ), by
            have hlt : f j.castSucc < f (Fin.last m) :=
              f.lt_iff_lt.mpr (Fin.castSucc_lt_last j)
            rw [h] at hlt
            exact hlt⟩
          inj' := @fun a b hab ↦
            Fin.castSucc_injective m (f.injective (Fin.ext (Fin.mk.inj hab)))
          map_rel_iff' :=
            Fin.mk_le_mk.trans (f.le_iff_le.trans Fin.castSucc_le_castSucc_iff) }
    else
      Sum.inl
        { toFun := fun j ↦ ⟨(f j : ℕ), by
            have hle : f j ≤ f (Fin.last m) := f.monotone (Fin.le_last j)
            have hlt : f (Fin.last m) < Fin.last n := lt_of_le_of_ne (Fin.le_last _) h
            exact lt_of_le_of_lt hle hlt⟩
          inj' := @fun a b hab ↦
            f.injective (Fin.ext (Fin.mk.inj hab))
          map_rel_iff' := Fin.mk_le_mk.trans f.le_iff_le }
  invFun
    | Sum.inl g => g.trans Fin.castSuccOrderEmb
    | Sum.inr g => OrderEmbedding.ofStrictMono (lastAttachFun g) (strictMono_lastAttachFun g)
  left_inv f := by
    dsimp only
    split_ifs with h
    · apply RelEmbedding.ext
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · apply Fin.ext; simp [lastAttachFun, h]
      · apply Fin.ext; simp [lastAttachFun]; rfl
    · apply RelEmbedding.ext; intro i; apply Fin.ext; rfl
  right_inv
    | Sum.inl g => by
      have hne : (g.trans Fin.castSuccOrderEmb) (Fin.last m) ≠ Fin.last n :=
        ne_of_lt (Fin.castSucc_lt_last _)
      dsimp only
      split_ifs with h
      · exact absurd h hne
      · exact congrArg Sum.inl (RelEmbedding.ext fun j ↦ Fin.ext rfl)
    | Sum.inr g => by
      have heq : (OrderEmbedding.ofStrictMono (lastAttachFun g)
          (strictMono_lastAttachFun g)) (Fin.last m) = Fin.last n := by
        simp [lastAttachFun]
      dsimp only
      split_ifs with h
      · exact congrArg Sum.inr (RelEmbedding.ext fun j ↦ Fin.ext (by simp [lastAttachFun]))
      · exact absurd heq h

private lemma sum_strictMono_zero_right (v w : ℕ → K) (n : ℕ) :
    (∑ f : Fin (n - 0) ↪o Fin n,
        ∏ j : Fin (n - 0), (v (f j) + w ((f j : ℕ) - j))) =
      genStirlingA v w n 0 := by
  have hsub : n - 0 = n := Nat.sub_zero n
  rw [hsub]
  refine (Fintype.sum_equiv (orderEmbeddingFinSelfEquiv n) _
    (fun _ ↦ ∏ j : Fin n, (v j + w 0)) (fun f ↦ ?_)).trans ?_
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : (j : ℕ) ≤ f j := orderEmbedding_fin_self_le f j
    have h2 : (f j : ℕ) - j ≤ 0 := orderEmbedding_fin_sub_le (k := 0) f j
    have heq : (f j : ℕ) = j := by omega
    simp [heq]
  · simp only [Fintype.univ_punit, Finset.sum_singleton]
    rw [genStirlingA_zero_col, Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ v i + w 0) n]

private lemma sum_strictMono_zero_left (v w : ℕ → K) (n : ℕ) :
    (∑ f : Fin 0 ↪o Fin n, ∏ j : Fin 0, (v (f j) + w ((f j : ℕ) - j))) = 1 := by
  refine (Fintype.sum_equiv (orderEmbeddingFinZeroEquiv n) _ (fun _ ↦ (1 : K))
    fun _ ↦ by simp).trans ?_
  simp

private lemma sum_strictMono_diag (v w : ℕ → K) (n : ℕ) :
    (∑ f : Fin (n - n) ↪o Fin n,
        ∏ j : Fin (n - n), (v (f j) + w ((f j : ℕ) - j))) =
      genStirlingA v w n n := by
  have h0 : n - n = 0 := Nat.sub_self n
  rw [h0, genStirlingA_self]
  exact sum_strictMono_zero_left v w n

/-- Symmetric-function representation of $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ over strictly
increasing tuples: for $k \le n$ in a commutative semiring `K`,
$$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{0 \le i_1 < \dots < i_{n - k} \le n - 1}
\prod_{j = 1}^{n - k} (v_{i_j} + w_{i_j - j + 1}).$$ -/
theorem genStirlingA_eq_sum_strictMono (v w : ℕ → K) {n k : ℕ} (h : k ≤ n) :
    genStirlingA v w n k =
      ∑ f : Fin (n - k) ↪o Fin n,
        ∏ j : Fin (n - k), (v (f j) + w ((f j : ℕ) - j)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    exact (sum_strictMono_diag v w 0).symm
  | succ n ih =>
    cases k with
    | zero => exact (sum_strictMono_zero_right v w (n + 1)).symm
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · cases Nat.succ.inj heq
        exact (sum_strictMono_diag v w (n + 1)).symm
      · have hrn : r ≤ n := by omega
        have hr1n : r + 1 ≤ n := by omega
        set m := n - (r + 1)
        have hnr : n - r = m + 1 := by omega
        have hn1r1 : n + 1 - (r + 1) = m + 1 := by omega
        rw [genStirlingA_succ_succ, ih hrn, ih hr1n, hn1r1, hnr]
        rw [Fintype.sum_equiv (orderEmbeddingFinSuccEquiv m n) _
          (Sum.elim
            (fun g : Fin (m + 1) ↪o Fin n ↦
              ∏ j : Fin (m + 1), (v (g j) + w ((g j : ℕ) - j)))
            (fun g : Fin m ↪o Fin n ↦
              (v n + w (r + 1)) * ∏ j : Fin m, (v (g j) + w ((g j : ℕ) - j))))
          (fun f ↦ ?_)]
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
          rfl
        · dsimp only [orderEmbeddingFinSuccEquiv, Equiv.coe_fn_mk]
          split_ifs with heq'
          · simp only [Sum.elim_inr]
            rw [Fin.prod_univ_castSucc]
            have hlast : (f (Fin.last m) : ℕ) = n := congrArg Fin.val heq'
            have hsub : (f (Fin.last m) : ℕ) - (Fin.last m : ℕ) = r + 1 := by
              simp [hlast, m]; omega
            rw [hlast] at hsub
            rw [hlast, hsub, mul_comm]
            rfl
          · rfl

private def orderHomEquivOrderEmbedding (m k : ℕ) :
    (Fin m →o Fin (k + 1)) ≃ (Fin m ↪o Fin (m + k)) where
  toFun g :=
    { toFun := fun j ↦ ⟨(g j : ℕ) + j, by omega⟩
      inj' := @fun a b hab ↦ by
        have hval : (g a : ℕ) + a = (g b : ℕ) + b := Fin.mk.inj hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hle : (g a : ℕ) ≤ (g b : ℕ) := Fin.le_def.mp (g.monotone (le_of_lt hlt))
          omega
        · rfl
        · have hle : (g b : ℕ) ≤ (g a : ℕ) := Fin.le_def.mp (g.monotone (le_of_lt hgt))
          omega
      map_rel_iff' := fun {a b} ↦ by
        change (g a : ℕ) + a ≤ (g b : ℕ) + b ↔ (a : ℕ) ≤ (b : ℕ)
        constructor
        · intro hab
          by_contra hlt
          have hba : b < a := lt_of_not_ge hlt
          have hle : (g b : ℕ) ≤ (g a : ℕ) := Fin.le_def.mp (g.monotone (le_of_lt hba))
          omega
        · intro hab
          have hle : (g a : ℕ) ≤ (g b : ℕ) := Fin.le_def.mp (g.monotone (Fin.le_def.mpr hab))
          omega }
  invFun f :=
    { toFun := fun j ↦ ⟨(f j : ℕ) - j, by
        have hsub := orderEmbedding_fin_sub_le f j
        omega⟩
      monotone' := fun a b hab ↦ by
        rw [Fin.mk_le_mk]
        have ha : (a : ℕ) ≤ f a := orderEmbedding_fin_self_le f a
        have hb : (b : ℕ) ≤ f b := orderEmbedding_fin_self_le f b
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · suffices hstep : ∀ d : ℕ, ∀ i : Fin m, (hi : (i : ℕ) + d < m) →
              (f i : ℕ) - i ≤ (f ⟨(i : ℕ) + d, hi⟩ : ℕ) - ((i : ℕ) + d) by
            have h1 := hstep ((b : ℕ) - a) a (by omega)
            have hfin : (⟨(a : ℕ) + ((b : ℕ) - a), by omega⟩ : Fin m) = b :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at h1
            exact le_trans h1 (Nat.sub_le_sub_left (by omega) _)
          intro d
          induction d with
          | zero => intro i hi; simp
          | succ d ih =>
            intro i hi
            have hi' : (i : ℕ) + d < m := by omega
            have h1 : (f i : ℕ) - i ≤ (f ⟨(i : ℕ) + d, hi'⟩ : ℕ) - ((i : ℕ) + d) := ih i hi'
            have hlt' : (f ⟨(i : ℕ) + d, hi'⟩ : ℕ) < (f ⟨(i : ℕ) + (d + 1), hi⟩ : ℕ) :=
              Fin.lt_def.mp (f.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega)))
            have hle' : (i : ℕ) + d ≤ f ⟨(i : ℕ) + d, hi'⟩ :=
              orderEmbedding_fin_self_le f ⟨(i : ℕ) + d, hi'⟩
            omega }
  left_inv g := by apply OrderHom.ext; ext j; exact Nat.add_sub_cancel (g j : ℕ) j
  right_inv f := by
    apply RelEmbedding.ext; intro j; apply Fin.ext
    exact Nat.sub_add_cancel (orderEmbedding_fin_self_le f j)

private def orderEmbeddingCongrLeft {a b c : ℕ} (h : a = b) :
    (Fin a ↪o Fin c) ≃ (Fin b ↪o Fin c) where
  toFun f := (Fin.castOrderIso h.symm).toOrderEmbedding.trans f
  invFun f := (Fin.castOrderIso h).toOrderEmbedding.trans f
  left_inv f := by apply RelEmbedding.ext; intro j; cases h; rfl
  right_inv f := by apply RelEmbedding.ext; intro j; cases h; rfl

private lemma genStirlingA_eq_sum_monotone_aux (v w : ℕ → K) (m k : ℕ) :
    genStirlingA v w (m + k) k =
      ∑ f : Fin m →o Fin (k + 1), ∏ j : Fin m, (v ((f j : ℕ) + j) + w (f j)) := by
  rw [genStirlingA_eq_sum_strictMono v w (Nat.le_add_left k m)]
  have hsub : m + k - k = m := Nat.add_sub_cancel m k
  refine (Fintype.sum_equiv (M := K)
    ((orderHomEquivOrderEmbedding m k).trans (orderEmbeddingCongrLeft hsub.symm)) _ _
    fun g ↦ ?_).symm
  refine (Fintype.prod_equiv (Fin.castOrderIso hsub).toEquiv _ _ fun j ↦ ?_).symm
  let x := g ((Fin.castOrderIso hsub).toEquiv j)
  have h1 : (x : ℕ) + (j : ℕ) - (j : ℕ) = x := Nat.add_sub_cancel _ _
  have h2 : ((Fin.castOrderIso hsub).toEquiv j : ℕ) = (j : ℕ) := rfl
  change v ((x : ℕ) + (j : ℕ)) + w ((x : ℕ) + (j : ℕ) - (j : ℕ)) =
    v ((x : ℕ) + ((Fin.castOrderIso hsub).toEquiv j : ℕ)) + w x
  rw [h1, h2]

/-- Symmetric-function representation of $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ over nondecreasing
tuples: for $k \le n$ in a commutative semiring `K`,
$$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{0 \le i_1 \le \dots \le i_{n - k} \le k}
\prod_{j = 1}^{n - k} (v_{i_j + j - 1} + w_{i_j}).$$ -/
theorem genStirlingA_eq_sum_monotone (v w : ℕ → K) {n k : ℕ} (h : k ≤ n) :
    genStirlingA v w n k =
      ∑ f : Fin (n - k) →o Fin (k + 1),
        ∏ j : Fin (n - k), (v ((f j : ℕ) + j) + w (f j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]; exact genStirlingA_eq_sum_monotone_aux v w m k

private lemma sum_Iio_add_eq_sum_Iic {k : ℕ} (c : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    (∑ a ∈ Finset.Iio j, c a) + c j = ∑ a ∈ Finset.Iic j, c a := by
  rw [← Finset.insert_Iio j, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

private lemma sum_Iic_lt_of_sum_univ {m k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc : ∑ a : Fin (k + 1), c a = m) (j : Fin (k + 1)) (r : Fin m) :
    (∀ j' : Fin (k + 1), j < j' → (r : ℕ) < ∑ a ∈ Finset.Iio j', c a) ↔
      (r : ℕ) < ∑ a ∈ Finset.Iic j, c a := by
  rcases eq_or_ne j (Fin.last k) with rfl | hne
  · constructor
    · intro _
      have hIic : (Finset.Iic (Fin.last k) : Finset (Fin (k + 1))) = Finset.univ := by
        ext a; simp [Fin.le_last]
      rw [hIic, hc]; exact r.isLt
    · intro _ j' hj'; exact absurd hj' (Fin.le_last j').not_gt
  · have hlt : (j : ℕ) < k := lt_of_le_of_ne (Fin.is_le j) (Fin.val_ne_of_ne hne)
    let j1 : Fin (k + 1) := ⟨(j : ℕ) + 1, by omega⟩
    have hj1 : j < j1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    have hIic : Finset.Iic j = Finset.Iio j1 := by
      ext a; simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, j1]; omega
    rw [hIic]
    refine ⟨fun h ↦ h j1 hj1, fun hr j' hj' ↦ ?_⟩
    have hj1j' : j1 ≤ j' := Fin.le_def.mpr (by have := Fin.lt_def.mp hj'; dsimp only [j1]; omega)
    exact lt_of_lt_of_le hr (Finset.sum_le_sum_of_subset
      fun a ha ↦ Finset.mem_Iio.mpr (lt_of_lt_of_le (Finset.mem_Iio.mp ha) hj1j'))

private lemma filter_Iio_nonempty {m k : ℕ} (c : Fin (k + 1) → ℕ) (r : Fin m) :
    (Finset.univ.filter fun j : Fin (k + 1) ↦ ∑ a ∈ Finset.Iio j, c a ≤ r).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
    rw [Finset.sum_eq_zero (fun a ha ↦ absurd (Finset.mem_Iio.mp ha) (Fin.not_lt_zero a))]
    exact Nat.zero_le _⟩⟩

private lemma monotone_max'_filter_Iio {m k : ℕ} (c : Fin (k + 1) → ℕ) :
    Monotone (fun r : Fin m ↦
      (Finset.univ.filter fun j : Fin (k + 1) ↦ ∑ a ∈ Finset.Iio j, c a ≤ r).max'
        (filter_Iio_nonempty c r)) := by
  intro r₁ r₂ hr
  refine Finset.max'_subset _ fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans hj hr

private def orderHomOfAntidiag {m k : ℕ} (c : Fin (k + 1) → ℕ) : Fin m →o Fin (k + 1) where
  toFun r :=
    (Finset.univ.filter fun j : Fin (k + 1) ↦ ∑ a ∈ Finset.Iio j, c a ≤ r).max'
      (filter_Iio_nonempty c r)
  monotone' := monotone_max'_filter_Iio c

private lemma orderHomOfAntidiag_eq_iff {m k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc : ∑ a : Fin (k + 1), c a = m) (r : Fin m) (j : Fin (k + 1)) :
    orderHomOfAntidiag c r = j ↔
      ∑ a ∈ Finset.Iio j, c a ≤ r ∧ (r : ℕ) < ∑ a ∈ Finset.Iic j, c a := by
  change (Finset.univ.filter fun j' : Fin (k + 1) ↦ ∑ a ∈ Finset.Iio j', c a ≤ r).max'
    (filter_Iio_nonempty c r) = j ↔ _
  rw [Finset.max'_eq_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [and_congr_right fun _ ↦ ?_, ← sum_Iic_lt_of_sum_univ c hc j r]
  refine ⟨fun h j' hj' ↦ lt_of_not_ge fun hle ↦ (h j' hle).not_gt hj',
    fun h j' hle ↦ not_lt.mp fun hj' ↦ (h j' hj').not_ge hle⟩

private lemma card_fiber_orderHomOfAntidiag {m k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc : ∑ a : Fin (k + 1), c a = m) (j : Fin (k + 1)) :
    (Finset.univ.filter fun r : Fin m ↦ orderHomOfAntidiag c r = j).card = c j := by
  have hIic : ∑ a ∈ Finset.Iic j, c a ≤ m := by
    rw [← hc]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum := sum_Iio_add_eq_sum_Iic c j
  rw [← Finset.card_range (c j)]
  refine (Finset.card_bij
    (fun l hl ↦ (⟨(∑ a ∈ Finset.Iio j, c a) + l, by
      have hl' : l < c j := Finset.mem_range.mp hl; omega⟩ : Fin m))
    ?_ ?_ ?_).symm
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (orderHomOfAntidiag_eq_iff c hc _ j).mpr ⟨Nat.le_add_right _ _,
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Finset.mem_range.mp hl) _) hsum⟩
  · intro l₁ _ l₂ _ heq
    have hval : (∑ a ∈ Finset.Iio j, c a) + l₁ = (∑ a ∈ Finset.Iio j, c a) + l₂ := Fin.mk.inj heq
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [orderHomOfAntidiag_eq_iff c hc] at hr
    have hl' : (r : ℕ) - ∑ a ∈ Finset.Iio j, c a < c j := by omega
    refine ⟨(r : ℕ) - ∑ a ∈ Finset.Iio j, c a, Finset.mem_range.mpr hl', ?_⟩
    apply Fin.ext; dsimp only; omega

private lemma card_fin_lt (m : ℕ) (r : Fin m) :
    (Finset.univ.filter fun r' : Fin m ↦ (r' : ℕ) < r).card = r := by
  conv_rhs => rw [← Finset.card_range (r : ℕ)]
  refine (Finset.card_bij
    (fun l hl ↦ (⟨l, Nat.lt_trans (Finset.mem_range.mp hl) r.isLt⟩ : Fin m))
    ?_ ?_ ?_).symm
  · intro l hl; rw [Finset.mem_range] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hl
  · intro l₁ _ l₂ _ heq; exact Fin.mk.inj heq
  · intro r' hr'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    exact ⟨r', Finset.mem_range.mpr hr', rfl⟩

private lemma card_fin_le (m : ℕ) (r : Fin m) :
    (Finset.univ.filter fun r' : Fin m ↦ (r' : ℕ) ≤ r).card = (r : ℕ) + 1 := by
  conv_rhs => rw [← Finset.card_range ((r : ℕ) + 1)]
  refine (Finset.card_bij
    (fun l hl ↦ (⟨l, by have := Finset.mem_range.mp hl; omega⟩ : Fin m))
    ?_ ?_ ?_).symm
  · intro l hl; rw [Finset.mem_range] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.lt_succ_iff.mp hl
  · intro l₁ _ l₂ _ heq; exact Fin.mk.inj heq
  · intro r' hr'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    exact ⟨r', Finset.mem_range.mpr (Nat.lt_succ_of_le hr'), rfl⟩

private lemma sum_card_fiber_eq (m k : ℕ) (f : Fin m → Fin (k + 1)) :
    ∑ j : Fin (k + 1), (Finset.univ.filter fun r : Fin m ↦ f r = j).card = m := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

private def orderHomEquivPiAntidiag (m k : ℕ) :
    (Fin m →o Fin (k + 1)) ≃
      {c : Fin (k + 1) → ℕ // c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) m} where
  toFun f :=
    ⟨fun j ↦ (Finset.univ.filter fun r : Fin m ↦ f r = j).card,
      Finset.mem_piAntidiag.mpr ⟨sum_card_fiber_eq m k f, fun _ _ ↦ Finset.mem_univ _⟩⟩
  invFun c := orderHomOfAntidiag c.1
  left_inv f := by
    ext r; dsimp only
    set c : Fin (k + 1) → ℕ := fun j ↦ (Finset.univ.filter fun r' : Fin m ↦ f r' = j).card
    have hc : ∑ a : Fin (k + 1), c a = m := sum_card_fiber_eq m k f
    change (orderHomOfAntidiag c r : ℕ) = f r
    rw [Fin.ext_iff.symm, orderHomOfAntidiag_eq_iff c hc r (f r)]
    have hdisj : ∀ s : Finset (Fin (k + 1)),
        (s : Set (Fin (k + 1))).PairwiseDisjoint
          (fun a ↦ Finset.univ.filter fun r' : Fin m ↦ f r' = a) := by
      intro s a _ b _ hab
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro r' hr'a hr'b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'a hr'b
      exact hab (hr'a.symm.trans hr'b)
    have hlt_eq :
        (Finset.Iio (f r)).biUnion (fun a ↦ Finset.univ.filter fun r' : Fin m ↦ f r' = a) =
          Finset.univ.filter fun r' : Fin m ↦ f r' < f r := by
      ext r'; simp [Finset.mem_biUnion, Finset.mem_Iio]
    have hle_eq :
        (Finset.Iic (f r)).biUnion (fun a ↦ Finset.univ.filter fun r' : Fin m ↦ f r' = a) =
          Finset.univ.filter fun r' : Fin m ↦ f r' ≤ f r := by
      ext r'; simp [Finset.mem_biUnion, Finset.mem_Iic]
    have hsub1 : (Finset.univ.filter fun r' : Fin m ↦ f r' < f r) ⊆
        Finset.univ.filter fun r' : Fin m ↦ (r' : ℕ) < r := by
      intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      by_contra hge
      have hle : r ≤ r' := Fin.le_def.mpr (not_lt.mp hge)
      exact (f.monotone hle).not_gt hr'
    have hsub2 : (Finset.univ.filter fun r' : Fin m ↦ (r' : ℕ) ≤ r) ⊆
        Finset.univ.filter fun r' : Fin m ↦ f r' ≤ f r := by
      intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      exact f.monotone (Fin.le_def.mpr hr')
    have h1 : ∑ a ∈ Finset.Iio (f r), c a ≤ r := by
      rw [← Finset.card_biUnion (hdisj _), hlt_eq, ← card_fin_lt m r]
      exact Finset.card_le_card hsub1
    have h2 : (r : ℕ) < ∑ a ∈ Finset.Iic (f r), c a := by
      rw [← Finset.card_biUnion (hdisj _), hle_eq, ← Nat.succ_le_iff, Nat.succ_eq_add_one,
        ← card_fin_le m r]
      exact Finset.card_le_card hsub2
    exact ⟨h1, h2⟩
  right_inv c := by
    ext j
    exact card_fiber_orderHomOfAntidiag c.1 (Finset.mem_piAntidiag.mp c.2).1 j

private lemma fiber_prod_eq_range {m k : ℕ} (f : Fin m →o Fin (k + 1))
    (c : Fin (k + 1) → ℕ)
    (hc : ∑ a : Fin (k + 1), c a = m) (hf_eq : f = orderHomOfAntidiag c)
    (v w : ℕ → K) (j : Fin (k + 1)) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ f r = j), (v ((f r : ℕ) + r) + w (f r))) =
      ∏ l ∈ Finset.range (c j), (v ((j : ℕ) + l + ∑ a ∈ Finset.Iio j, c a) + w j) := by
  have hIic : ∑ a ∈ Finset.Iic j, c a ≤ m := by
    rw [← hc]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum := sum_Iio_add_eq_sum_Iic c j
  refine (Finset.prod_bij
    (fun l hl ↦ (⟨(∑ a ∈ Finset.Iio j, c a) + l, by
      have hlc : l < c j := Finset.mem_range.mp hl; omega⟩ : Fin m))
    ?_ ?_ ?_ ?_).symm
  · intro l hl
    have hlc : l < c j := Finset.mem_range.mp hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfr : orderHomOfAntidiag c
        (⟨(∑ a ∈ Finset.Iio j, c a) + l, by omega⟩ : Fin m) = j :=
      (orderHomOfAntidiag_eq_iff c hc _ j).mpr
        ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlc _) hsum⟩
    rw [← hf_eq] at hfr; exact hfr
  · intro l₁ _ l₂ _ heq
    have hval : (∑ a ∈ Finset.Iio j, c a) + l₁ = (∑ a ∈ Finset.Iio j, c a) + l₂ := Fin.mk.inj heq
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hf_eq, orderHomOfAntidiag_eq_iff c hc] at hr
    have hl' : (r : ℕ) - ∑ a ∈ Finset.Iio j, c a < c j := by omega
    refine ⟨(r : ℕ) - ∑ a ∈ Finset.Iio j, c a, Finset.mem_range.mpr hl', ?_⟩
    apply Fin.ext; dsimp only; omega
  · intro l hl
    have hlc : l < c j := Finset.mem_range.mp hl
    have hfr : orderHomOfAntidiag c
        (⟨(∑ a ∈ Finset.Iio j, c a) + l, by omega⟩ : Fin m) = j :=
      (orderHomOfAntidiag_eq_iff c hc _ j).mpr
        ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlc _) hsum⟩
    rw [← hf_eq] at hfr
    rw [hfr]; dsimp only; rw [add_assoc (j : ℕ) l _, add_comm l (∑ a ∈ Finset.Iio j, c a)]

private lemma genStirlingA_eq_sum_composition_aux (v w : ℕ → K) (m k : ℕ) :
    genStirlingA v w (m + k) k =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) m,
        ∏ j : Fin (k + 1), ∏ l ∈ Finset.range (c j),
          (v ((j : ℕ) + l + ∑ a ∈ Finset.Iio j, c a) + w j) := by
  rw [genStirlingA_eq_sum_monotone_aux v w m k]
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv (M := K) (orderHomEquivPiAntidiag m k) _ _ fun f ↦ ?_
  dsimp only [orderHomEquivPiAntidiag, Equiv.coe_fn_mk]
  set c : Fin (k + 1) → ℕ := fun j ↦ (Finset.univ.filter fun r : Fin m ↦ f r = j).card
  have hc : ∑ a : Fin (k + 1), c a = m := sum_card_fiber_eq m k f
  have hf_eq : f = orderHomOfAntidiag c :=
    ((orderHomEquivPiAntidiag m k).left_inv f).symm
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin (k + 1)))) (g := f) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun j _ ↦ fiber_prod_eq_range f c hc hf_eq v w j

/-- Composition-sum representation of $A^{\mathbf{v}, \mathbf{w}}_{n, k}$: for $k \le n$ in a
commutative semiring `K`,
$$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{i_0 + i_1 + \dots + i_k = n - k}
\prod_{j = 0}^k \prod_{l = 0}^{i_j - 1} (v_{j + l + i_0 + \dots + i_{j - 1}} + w_j).$$ -/
theorem genStirlingA_eq_sum_composition (v w : ℕ → K) {n k : ℕ} (h : k ≤ n) :
    genStirlingA v w n k =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (n - k),
        ∏ j : Fin (k + 1), ∏ l ∈ Finset.range (c j),
          (v ((j : ℕ) + l + ∑ a ∈ Finset.Iio j, c a) + w j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]; exact genStirlingA_eq_sum_composition_aux v w m k

/-- Specialization $A^{\mathbf{v}, \mathbf{0}}_{n, k} = e_{n - k}(v_0, \dots, v_{n - 1})$ to the
elementary symmetric polynomial for $k \le n$ in a commutative semiring `K`. -/
theorem genStirlingA_zero_right_eq_esymm (v : ℕ → K) {n k : ℕ} (h : k ≤ n) :
    genStirlingA v 0 n k =
      MvPolynomial.eval (fun i : Fin n ↦ v i) (MvPolynomial.esymm (Fin n) K (n - k)) := by
  rw [genStirlingA_eq_sum_strictMono v 0 h, MvPolynomial.esymm, map_sum]
  let e : (Fin (n - k) ↪o Fin n) ≃
      {s : Finset (Fin n) // s ∈ Finset.powersetCard (n - k) Finset.univ} :=
    (Set.powersetCard.ofFinEmbEquiv (n := n - k) (I := Fin n)).trans
      (Equiv.subtypeEquivRight fun s ↦ by simp)
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv (M := K) e _ _ fun f ↦ ?_
  rw [map_prod]
  change (∏ j : Fin (n - k), (v (f j) + 0)) =
    ∏ i ∈ Subtype.val (Set.powersetCard.ofFinEmb (n - k) (Fin n) f.toEmbedding),
      MvPolynomial.eval (fun i : Fin n ↦ v i) (MvPolynomial.X i)
  rw [Set.powersetCard.val_ofFinEmb, Finset.prod_map]
  simp

private lemma prod_list_ofFn {m : ℕ} (g : Fin m → K) :
    (List.ofFn g).prod = ∏ i : Fin m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private def orderHomEquivSym (m k : ℕ) :
    (Fin m →o Fin (k + 1)) ≃ Sym (Fin (k + 1)) m where
  toFun f := ⟨Multiset.ofList (List.ofFn f), by simp⟩
  invFun s :=
    { toFun := fun i ↦
        (s.1.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort, s.2]; exact i.isLt)
      monotone' := fun a b hab ↦ by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s.1 (· ≤ ·))
            a.1 b.1 (by rw [Multiset.length_sort, s.2]; exact a.isLt)
            (by rw [Multiset.length_sort, s.2]; exact b.isLt) hlt }
  left_inv f := by
    apply OrderHom.ext
    ext i
    have hp : (List.ofFn f).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun a b hab ↦ f.monotone (le_of_lt hab)
    have hsort : (Multiset.ofList (List.ofFn f)).sort (· ≤ ·) = List.ofFn f :=
      List.mergeSort_eq_self _ hp
    have hlen : ((Multiset.ofList (List.ofFn f)).sort (· ≤ ·)).length = m := by
      rw [hsort, List.length_ofFn]
    change (((Multiset.ofList (List.ofFn f)).sort (· ≤ ·))[i.1]'(by rw [hlen]; exact i.isLt) : ℕ) =
      (f i : ℕ)
    rw [List.getElem_of_eq hsort (by rw [hlen]; exact i.isLt), List.getElem_ofFn]
  right_inv s := by
    apply Subtype.ext
    let l := s.1.sort (· ≤ ·)
    have hlen : l.length = m := by rw [Multiset.length_sort, s.2]
    have hfn : List.ofFn (fun i : Fin m ↦ l[i.1]'(by rw [hlen]; exact i.isLt)) = l :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp
    change Multiset.ofList (List.ofFn (fun i : Fin m ↦ l[i.1]'(by rw [hlen]; exact i.isLt))) = s.1
    rw [hfn]
    exact Multiset.sort_eq s.1 (· ≤ ·)

private lemma orderHomEquivSym_val (m k : ℕ) (f : Fin m →o Fin (k + 1)) :
    (orderHomEquivSym m k f).val = Multiset.ofList (List.ofFn f) := rfl

/-- Specialization $A^{\mathbf{0}, \mathbf{w}}_{n, k} = h_{n - k}(w_0, \dots, w_k)$ to the
complete homogeneous symmetric polynomial for $k \le n$ in a commutative semiring `K`. -/
theorem genStirlingA_zero_left_eq_hsymm (w : ℕ → K) {n k : ℕ} (h : k ≤ n) :
    genStirlingA 0 w n k =
      MvPolynomial.eval (fun i : Fin (k + 1) ↦ w i)
        (MvPolynomial.hsymm (Fin (k + 1)) K (n - k)) := by
  rw [genStirlingA_eq_sum_monotone 0 w h, MvPolynomial.hsymm, map_sum]
  refine Fintype.sum_equiv (M := K) (orderHomEquivSym (n - k) k) _ _ fun f ↦ ?_
  rw [← Multiset.prod_hom' _ (MvPolynomial.eval (fun i : Fin (k + 1) ↦ w i))]
  change (∏ j : Fin (n - k), (0 + w (f j))) =
    (Multiset.map (fun i ↦ MvPolynomial.eval (fun i : Fin (k + 1) ↦ w i) (MvPolynomial.X i))
      (orderHomEquivSym (n - k) k f).val).prod
  rw [orderHomEquivSym_val, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, prod_list_ofFn]
  simp

end SymmetricRepresentations

end Papers.arxiv_1407_3343

end
