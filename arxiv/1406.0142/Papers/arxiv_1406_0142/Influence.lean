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

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
import Papers.arxiv_1406_0142.TopSets
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Influences (§5)

An exchangeable probability distribution on the variables `x_1, …, x_n` enters the paper only
through the expectation functional `P ↦ E[P]` on polynomials. We therefore model an
exchangeable measure by a linear functional `E` on `ℝ[x_1, …, x_n]` with `E[1] = 1`,
`E[P^π] = E[P]` for every permutation `π` of the variables, and `E[P²] ≥ 0`
(`IsExchangeable`).

* `influence E i j f = ½ E[(f^{(i j)} - f)²]` (Definition 5.1);
* `IsExchangeable.influence_eq`: `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩`;
* `influence_le_six_three` and **Lemma 5.1** (`influence_triangle`):
  `Inf_{ij}[f] ≤ 9/2 (Inf_{ik}[f] + Inf_{jk}[f])`;
* `tau_eq`: the closing algebraic identity for `τ_m(B)` in Lemma 5.5;
* `johnson_eigenvalue_injective`: the eigenvalues `C(n,2) - d(n+1-d)`, `0 ≤ d ≤ n/2`, are
  distinct (proof of Lemma 4.3).
-/

public section

open MvPolynomial Equiv

namespace Papers.arxiv_1406_0142

variable {n : ℕ}

/-- An *exchangeable expectation* on polynomials in `x_1, …, x_n` (Definition 3.1):
a normalized, positive linear functional invariant under permutations of the variables. -/
structure IsExchangeable (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop where
  map_one : E 1 = 1
  map_rename : ∀ (π : Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ), E (rename π P) = E P
  sq_nonneg : ∀ P : MvPolynomial (Fin n) ℝ, 0 ≤ E (P ^ 2)

/-- The influence `Inf_{ij}[f] = ½ ‖f^{(i j)} - f‖²` of the pair `(i, j)`, where `f^{(i j)}` is
obtained from `f` by switching `x_i` and `x_j` (Definition 5.1). -/
noncomputable def influence (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  E ((rename (swap i j) f - f) ^ 2) / 2

theorem influence_def (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) :
    influence E i j f = E ((rename (swap i j) f - f) ^ 2) / 2 := by
  rw [influence]

theorem influence_comm (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) : influence E j i f = influence E i j f := by
  rw [influence_def, influence_def, swap_comm]

/-- `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩` (proof of Lemma 5.5). -/
theorem IsExchangeable.influence_eq {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    influence E i j f = E (f ^ 2) - E (f * rename (swap i j) f) := by
  have h : (rename (swap i j) f - f) ^ 2 =
      rename (swap i j) (f ^ 2) + f ^ 2 - 2 • (f * rename (swap i j) f) := by
    rw [map_pow, two_nsmul]
    ring
  rw [influence_def, h, map_sub, map_add, hE.map_rename, map_nsmul, two_nsmul]
  ring

/-- `E[(a + b + c)²] ≤ 3 (E[a²] + E[b²] + E[c²])`. -/
theorem IsExchangeable.sq_add_add_le {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (a b c : MvPolynomial (Fin n) ℝ) :
    E ((a + b + c) ^ 2) ≤ 3 * (E (a ^ 2) + E (b ^ 2) + E (c ^ 2)) := by
  have hid : (a ^ 2 + b ^ 2 + c ^ 2) + (a ^ 2 + b ^ 2 + c ^ 2) + (a ^ 2 + b ^ 2 + c ^ 2) -
      (a + b + c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 := by ring
  have h := congrArg E hid
  simp only [map_add, map_sub] at h
  have := hE.sq_nonneg (a - b)
  have := hE.sq_nonneg (b - c)
  have := hE.sq_nonneg (a - c)
  linarith

/-- `Inf_{ij}[f] ≤ 6 Inf_{ik}[f] + 3 Inf_{jk}[f]`, from `(i j) = (i k)(j k)(i k)`
(proof of Lemma 5.1). -/
theorem influence_le_six_three {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (f : MvPolynomial (Fin n) ℝ) {i j k : Fin n} (hji : j ≠ i) (hjk : j ≠ k) :
    influence E i j f ≤ 6 * influence E i k f + 3 * influence E j k f := by
  have hsw : (swap i j : Fin n → Fin n) = swap k i ∘ swap j k ∘ swap k i := by
    rw [← swap_mul_swap_mul_swap hjk hji]
    rfl
  set a := f - rename (swap k i) f
  set b := rename (swap k i) (f - rename (swap j k) f)
  set c := rename (swap k i) (rename (swap j k) (f - rename (swap k i) f))
  have hsum : rename (swap i j) f - f = -(a + b + c) := by
    simp only [a, b, c, hsw, map_sub, rename_rename, Function.comp_assoc]
    ring
  have ha : E (a ^ 2) = 2 * influence E i k f := by
    rw [influence_def, swap_comm i k, show a ^ 2 = (rename (swap k i) f - f) ^ 2 by ring]
    ring
  have hb : E (b ^ 2) = 2 * influence E j k f := by
    rw [influence_def, ← map_pow, hE.map_rename,
      show (f - rename (swap j k) f) ^ 2 = (rename (swap j k) f - f) ^ 2 by ring]
    ring
  have hc : E (c ^ 2) = 2 * influence E i k f := by
    rw [influence_def, ← map_pow, hE.map_rename, ← map_pow, hE.map_rename, swap_comm i k,
      show (f - rename (swap k i) f) ^ 2 = (rename (swap k i) f - f) ^ 2 by ring]
    ring
  have h3 := hE.sq_add_add_le a b c
  rw [influence_def, hsum, neg_sq]
  linarith

/-- **Lemma 5.1.** For distinct `i, j, k`,
`Inf_{ij}[f] ≤ 9/2 (Inf_{ik}[f] + Inf_{jk}[f])`. -/
theorem influence_triangle {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (f : MvPolynomial (Fin n) ℝ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    influence E i j f ≤ 9 / 2 * (influence E i k f + influence E j k f) := by
  have h1 := influence_le_six_three hE f hij.symm hjk
  have h2 := influence_le_six_three hE f hij hik
  rw [influence_comm] at h2
  linarith

/-! ### Algebraic identities -/

/-- The symmetrized transposition operator `T f = ∑_{i < j} f^{(i j)}` (Section 4). -/
@[expose] noncomputable def transpositionOp (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) f else 0

/-- Under an exchangeable expectation, `transpositionOp` is self-adjoint:
`E[f * T g] = E[T f * g]`. -/
theorem IsExchangeable.transpositionOp_selfAdjoint {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (f g : MvPolynomial (Fin n) ℝ) :
    E (f * transpositionOp g) = E (transpositionOp f * g) := by
  simp only [transpositionOp, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · have h := hE.map_rename (swap i j) (f * rename (swap i j) g)
    rw [map_mul, rename_rename,
      show (swap i j : Fin n → Fin n) ∘ swap i j = id by funext k; simp,
      rename_id, AlgHom.id_apply] at h
    rw [← h, mul_comm]
  · simp

/-- The closing identity of the proof of Lemma 5.5: with `t = |B ∩ [m]|`,
`(t(t - 3) + (m - t)(m - t - 1))/2 = m(m - 1)/2 - t(m + 1 - t)`. -/
theorem tau_eq (m t : ℚ) :
    (t * (t - 3) + (m - t) * (m - t - 1)) / 2 = m * (m - 1) / 2 - t * (m + 1 - t) := by
  ring

/-- The eigenvalues `C(n, 2) - d(n + 1 - d)` of the operator `f ↦ ∑_{i<j} f^{(i j)}` on the
`d`-th level are distinct for `0 ≤ d ≤ n/2` (proof of Lemma 4.3). -/
theorem johnson_eigenvalue_injective {d₁ d₂ : ℕ} (h₁ : 2 * d₁ ≤ n) (h₂ : 2 * d₂ ≤ n)
    (h : ((n.choose 2 : ℤ) - d₁ * (n + 1 - d₁)) = (n.choose 2 : ℤ) - d₂ * (n + 1 - d₂)) :
    d₁ = d₂ := by
  have h' : ((d₁ : ℤ) - d₂) * ((n : ℤ) + 1 - d₁ - d₂) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h' with h0 | h0
  · omega
  · omega

/-! ### Eigenvalues of `transpositionOp` on harmonic polynomials (Lemma 4.3) -/

section TranspositionEigenvalue

open MvPolynomial Finset Equiv

private theorem transpositionOp_add (f g : MvPolynomial (Fin n) ℝ) :
    transpositionOp (f + g) = transpositionOp f + transpositionOp g := by
  simp only [transpositionOp, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem transpositionOp_smul (c : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    transpositionOp (c • f) = c • transpositionOp f := by
  simp only [transpositionOp, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem transpositionOp_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    transpositionOp (∑ x ∈ s, f x) = ∑ x ∈ s, transpositionOp (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp [transpositionOp]
  | cons a s ha ih => simp [Finset.sum_cons, transpositionOp_add, ih]

private theorem two_smul_transpositionOp_sub (f : MvPolynomial (Fin n) ℝ) :
    (2 : ℝ) • (transpositionOp f - (n.choose 2 : ℝ) • f) =
      ∑ i : Fin n, ∑ j : Fin n, (rename (swap i j) f - f) := by
  have hcard : #{p : Fin n × Fin n | p.1 < p.2} = n.choose 2 := by
    have hbij : #{p : Fin n × Fin n | p.1 < p.2} =
        #((univ : Finset (Fin n)).powersetCard 2) := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_powersetCard, subset_univ, true_and]
        exact card_pair hp.ne
      · intro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq heq
        simp only [mem_filter, mem_univ, true_and] at hp hq
        have hp1 : p₁ ∈ ({q₁, q₂} : Finset (Fin n)) := heq ▸ mem_insert_self p₁ {p₂}
        have hp2 : p₂ ∈ ({q₁, q₂} : Finset (Fin n)) :=
          heq ▸ mem_insert_of_mem (mem_singleton_self p₂)
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exfalso; rw [h1, h2] at hp; exact lt_irrefl _ hp
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hp; exact lt_asymm hp hq
        · exfalso; rw [h1, h2] at hp; exact lt_irrefl _ hp
      · intro S hS
        simp only [mem_powersetCard, subset_univ, true_and] at hS
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [h], rfl⟩
        · exact ⟨(b, a), by simp [h], pair_comm b a⟩
    rw [hbij, card_powersetCard, card_fin]
  have hlt : transpositionOp f - (n.choose 2 : ℝ) • f =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) f - f else 0 := by
    rw [← hcard]
    simp only [transpositionOp]
    have hsum_card : (#(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) : ℝ) • f =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then f else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_card, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hlt, two_smul]
  have hgt : (∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) f - f else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then rename (swap i j) f - f else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [swap_comm]
  conv_lhs => rhs; rw [hgt]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, lt_asymm hij]
  · simp
  · simp [hij, lt_asymm hij]

private theorem rename_swap_chiAB_same {d : ℕ} (A B : Fin d → Fin n) (hA : Function.Injective A)
    (hB : Function.Injective B) (hdisj : ∀ r s, A r ≠ B s) (r : Fin d) :
    rename (swap (A r) (B r)) (chiAB A B : MvPolynomial (Fin n) ℝ) - chiAB A B =
      (-2 : ℝ) • chiAB A B := by
  have hsplit_prod : ∀ f : Fin d → MvPolynomial (Fin n) ℝ,
      (∏ t : Fin d, f t) = (∏ t ∈ univ.erase r, f t) * f r :=
    fun f ↦ (Finset.prod_erase_mul univ f (mem_univ r)).symm
  rw [chiAB_def, map_prod, hsplit_prod, hsplit_prod]
  have hrest : (∏ t ∈ univ.erase r, rename (swap (A r) (B r))
      (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ)) =
      ∏ t ∈ univ.erase r, (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ) := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have htr : t ≠ r := (mem_erase.mp ht).1
    rw [map_sub, rename_X, rename_X,
      swap_apply_of_ne_of_ne (hA.ne htr) (hdisj t r),
      swap_apply_of_ne_of_ne (hdisj r t).symm (hB.ne htr)]
  rw [hrest, map_sub, rename_X, rename_X, swap_apply_left, swap_apply_right]
  simp only [Algebra.smul_def, map_neg, map_ofNat]
  ring

private theorem rename_swap_chiAB_outside {d : ℕ} (A B : Fin d → Fin n) (hA : Function.Injective A)
    (hB : Function.Injective B) (hdisj : ∀ r s, A r ≠ B s)
    (r : Fin d) {k : Fin n} (hkA : ∀ t, A t ≠ k) (hkB : ∀ t, B t ≠ k) :
    (rename (swap (A r) k) (chiAB A B : MvPolynomial (Fin n) ℝ) - chiAB A B) +
      (rename (swap (B r) k) (chiAB A B) - chiAB A B) = -chiAB A B := by
  have hsplit_prod : ∀ f : Fin d → MvPolynomial (Fin n) ℝ,
      (∏ t : Fin d, f t) = (∏ t ∈ univ.erase r, f t) * f r :=
    fun f ↦ (Finset.prod_erase_mul univ f (mem_univ r)).symm
  rw [chiAB_def, map_prod, map_prod, hsplit_prod, hsplit_prod, hsplit_prod]
  have h1 : (∏ t ∈ univ.erase r, rename (swap (A r) k)
      (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ)) =
      ∏ t ∈ univ.erase r, (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ) := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have htr : t ≠ r := (mem_erase.mp ht).1
    rw [map_sub, rename_X, rename_X,
      swap_apply_of_ne_of_ne (hA.ne htr) (hkA t),
      swap_apply_of_ne_of_ne (hdisj r t).symm (hkB t)]
  have h2 : (∏ t ∈ univ.erase r, rename (swap (B r) k)
      (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ)) =
      ∏ t ∈ univ.erase r, (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ) := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have htr : t ≠ r := (mem_erase.mp ht).1
    rw [map_sub, rename_X, rename_X,
      swap_apply_of_ne_of_ne (hdisj t r) (hkA t),
      swap_apply_of_ne_of_ne (hB.ne htr) (hkB t)]
  rw [h1, h2, map_sub, rename_X, rename_X, swap_apply_left,
    swap_apply_of_ne_of_ne (hdisj r r).symm (hkB r),
    map_sub, rename_X, rename_X,
    swap_apply_of_ne_of_ne (hdisj r r) (hkA r), swap_apply_left]
  ring

private theorem rename_swap_chiAB_pair {d : ℕ} (A B : Fin d → Fin n) (hA : Function.Injective A)
    (hB : Function.Injective B) (hdisj : ∀ r s, A r ≠ B s) {r s : Fin d} (hrs : r ≠ s) :
    (rename (swap (A r) (A s)) (chiAB A B : MvPolynomial (Fin n) ℝ) - chiAB A B) +
      (rename (swap (B r) (B s)) (chiAB A B) - chiAB A B) +
      (rename (swap (A r) (B s)) (chiAB A B) - chiAB A B) +
      (rename (swap (B r) (A s)) (chiAB A B) - chiAB A B) = (-2 : ℝ) • chiAB A B := by
  let rest := ∏ t ∈ (univ.erase r).erase s, (X (A t) - X (B t) : MvPolynomial (Fin n) ℝ)
  have her : (univ.erase s).erase r = (univ.erase r).erase s := by
    ext t; simp only [mem_erase, mem_univ, and_true]; tauto
  have hprod : chiAB A B = rest * (X (A r) - X (B r)) * (X (A s) - X (B s)) := by
    rw [chiAB_def, ← Finset.prod_erase_mul _ _ (mem_univ s),
      ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hrs, mem_univ r⟩), her]
  have hfix : ∀ u v : Fin n, (∀ t, t ≠ r → t ≠ s → A t ≠ u ∧ A t ≠ v ∧ B t ≠ u ∧ B t ≠ v) →
      rename (swap u v) (chiAB A B) =
        rest * rename (swap u v) (X (A r) - X (B r)) * rename (swap u v) (X (A s) - X (B s)) := by
    intro u v huv
    rw [chiAB_def, map_prod, ← Finset.prod_erase_mul _ _ (mem_univ s),
      ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hrs, mem_univ r⟩)]
    have hrest : (∏ t ∈ (univ.erase s).erase r, rename (swap u v) (X (A t) - X (B t))) = rest := by
      rw [her]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hts : t ≠ s := (mem_erase.mp ht).1
      have htr : t ≠ r := (mem_erase.mp (mem_erase.mp ht).2).1
      obtain ⟨h1, h2, h3, h4⟩ := huv t htr hts
      rw [map_sub, rename_X, rename_X, swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4]
    rw [hrest]
  have hAA := hfix (A r) (A s) fun t htr hts ↦
    ⟨hA.ne htr, hA.ne hts, (hdisj r t).symm, (hdisj s t).symm⟩
  have hBB := hfix (B r) (B s) fun t htr hts ↦
    ⟨hdisj t r, hdisj t s, hB.ne htr, hB.ne hts⟩
  have hAB := hfix (A r) (B s) fun t htr hts ↦
    ⟨hA.ne htr, hdisj t s, (hdisj r t).symm, hB.ne hts⟩
  have hBA := hfix (B r) (A s) fun t htr hts ↦
    ⟨hdisj t r, hA.ne hts, hB.ne htr, (hdisj s t).symm⟩
  rw [hAA, hBB, hAB, hBA, hprod]
  simp only [map_sub, rename_X, swap_apply_left, swap_apply_right,
    swap_apply_of_ne_of_ne (hB.ne hrs.symm) (hdisj s s).symm,
    swap_apply_of_ne_of_ne (hdisj r r).symm (hB.ne hrs),
    swap_apply_of_ne_of_ne (hdisj r r) (hA.ne hrs),
    swap_apply_of_ne_of_ne (hA.ne hrs.symm) (hdisj s s),
    swap_apply_of_ne_of_ne (hdisj r r).symm (hdisj s r).symm,
    swap_apply_of_ne_of_ne (hdisj r s).symm (hdisj s s).symm,
    swap_apply_of_ne_of_ne (hdisj r r) (hdisj r s),
    swap_apply_of_ne_of_ne (hdisj s r) (hdisj s s)]
  simp only [Algebra.smul_def, map_neg, map_ofNat]
  ring

/-- `transpositionOp` acts on any `chiAB A B` (with `A, B : Fin d → Fin n` injective and disjoint)
as scalar multiplication by `C(n, 2) - d * (n + 1 - d)`. -/
theorem transpositionOp_chiAB {d : ℕ} (h2d : 2 * d ≤ n) (A B : Fin d → Fin n)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ r s, A r ≠ B s) :
    transpositionOp (chiAB A B) =
      (((n.choose 2 : ℤ) - d * (n + 1 - d)) : ℝ) • chiAB A B := by
  let SA : Finset (Fin n) := univ.image A
  let SB : Finset (Fin n) := univ.image B
  let C : Finset (Fin n) := (SA ∪ SB)ᶜ
  have hSAB : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨r, _, rfl⟩ := mem_image.mp hxA
    obtain ⟨s, _, hrs⟩ := mem_image.mp hxB
    exact hdisj r s hrs.symm
  have hSAC : Disjoint SA C := disjoint_compl_right.mono_left subset_union_left
  have hSBC : Disjoint SB C := disjoint_compl_right.mono_left subset_union_right
  have huniv : SA ∪ SB ∪ C = univ := by ext x; simp [C]; tauto
  let F : Fin n → Fin n → MvPolynomial (Fin n) ℝ :=
    fun i j ↦ rename (swap i j) (chiAB A B) - chiAB A B
  have hsplit : ∀ g : Fin n → MvPolynomial (Fin n) ℝ,
      (∑ i : Fin n, g i) = (∑ i ∈ SA, g i) + (∑ i ∈ SB, g i) + (∑ i ∈ C, g i) := by
    intro g
    rw [← sum_union hSAB, ← sum_union (disjoint_union_left.mpr ⟨hSAC, hSBC⟩), huniv]
  have hsum_F : (∑ i : Fin n, ∑ j : Fin n, F i j) =
      ((-2 * d * (n + 1 - d) : ℤ) : ℝ) • chiAB A B := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, F i j) =
        (∑ j ∈ SA, F i j) + (∑ j ∈ SB, F i j) + (∑ j ∈ C, F i j) := fun i ↦ hsplit (F i)
    simp_rw [hrow, sum_add_distrib]
    rw [hsplit, hsplit, hsplit]
    have hCC : (∑ i ∈ C, ∑ j ∈ C, F i j) = 0 := by
      refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
      have hi' : i ∉ SA ∧ i ∉ SB := by simpa [C] using hi
      have hj' : j ∉ SA ∧ j ∉ SB := by simpa [C] using hj
      have hren : rename (swap i j) (chiAB A B : MvPolynomial (Fin n) ℝ) = chiAB A B := by
        rw [chiAB_def, map_prod]
        refine prod_congr rfl fun t _ ↦ ?_
        have hAti : A t ≠ i := fun h ↦ hi'.1 (mem_image.mpr ⟨t, mem_univ t, h⟩)
        have hAtj : A t ≠ j := fun h ↦ hj'.1 (mem_image.mpr ⟨t, mem_univ t, h⟩)
        have hBti : B t ≠ i := fun h ↦ hi'.2 (mem_image.mpr ⟨t, mem_univ t, h⟩)
        have hBtj : B t ≠ j := fun h ↦ hj'.2 (mem_image.mpr ⟨t, mem_univ t, h⟩)
        rw [map_sub, rename_X, rename_X, swap_apply_of_ne_of_ne hAti hAtj,
          swap_apply_of_ne_of_ne hBti hBtj]
      simp [F, hren]
    have hC_card : #C = n - 2 * d := by
      have hSAc : #SA = d := by rw [card_image_of_injective _ hA, card_fin]
      have hSBc : #SB = d := by rw [card_image_of_injective _ hB, card_fin]
      rw [show C = (SA ∪ SB)ᶜ from rfl, card_compl, card_union_of_disjoint hSAB, hSAc, hSBc,
        Fintype.card_fin]
      omega
    have hAC_BC : (∑ i ∈ SA, ∑ j ∈ C, F i j) + (∑ i ∈ SB, ∑ j ∈ C, F i j) =
        (-(d * (n - 2 * d) : ℤ) : ℝ) • chiAB A B := by
      rw [sum_image (fun r _ s _ h ↦ hA h), sum_image (fun r _ s _ h ↦ hB h),
        ← sum_add_distrib]
      have hinner : ∀ r : Fin d, (∑ j ∈ C, F (A r) j) + (∑ j ∈ C, F (B r) j) =
          (-((n - 2 * d : ℕ) : ℝ)) • chiAB A B := by
        intro r
        rw [← sum_add_distrib]
        have hterm : ∀ j ∈ C, F (A r) j + F (B r) j = -chiAB A B := by
          intro j hj
          have hj' : j ∉ SA ∧ j ∉ SB := by simpa [C] using hj
          exact rename_swap_chiAB_outside A B hA hB hdisj r
            (fun t h ↦ hj'.1 (mem_image.mpr ⟨t, mem_univ t, h⟩))
            (fun t h ↦ hj'.2 (mem_image.mpr ⟨t, mem_univ t, h⟩))
        rw [sum_congr rfl hterm, sum_const, hC_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg,
          ← neg_smul]
      rw [sum_congr rfl (fun r _ ↦ hinner r), sum_const, card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; rw [Nat.cast_sub h2d]; push_cast; ring
    have hCA_CB : (∑ i ∈ C, ∑ j ∈ SA, F i j) + (∑ i ∈ C, ∑ j ∈ SB, F i j) =
        (-(d * (n - 2 * d) : ℤ) : ℝ) • chiAB A B := by
      have hsym : ∀ i j, F i j = F j i := fun i j ↦ by simp [F, swap_comm]
      calc (∑ i ∈ C, ∑ j ∈ SA, F i j) + (∑ i ∈ C, ∑ j ∈ SB, F i j)
          = (∑ j ∈ SA, ∑ i ∈ C, F j i) + (∑ j ∈ SB, ∑ i ∈ C, F j i) := by
              congr 1 <;> rw [sum_comm] <;>
                exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ hsym _ _
        _ = (-(d * (n - 2 * d) : ℤ) : ℝ) • chiAB A B := hAC_BC
    have hcore : (∑ i ∈ SA, ∑ j ∈ SA, F i j) + (∑ i ∈ SB, ∑ j ∈ SB, F i j) +
        ((∑ i ∈ SA, ∑ j ∈ SB, F i j) + (∑ i ∈ SB, ∑ j ∈ SA, F i j)) =
        ((-(4 * d + 2 * d * (d - 1)) : ℤ) : ℝ) • chiAB A B := by
      rw [sum_image (fun r _ s _ h ↦ hA h), sum_image (fun r _ s _ h ↦ hB h),
        sum_image (fun r _ s _ h ↦ hA h), sum_image (fun r _ s _ h ↦ hB h)]
      rw [sum_congr rfl (fun r _ ↦ sum_image (fun s _ t _ h ↦ hA h)),
        sum_congr rfl (fun r _ ↦ sum_image (fun s _ t _ h ↦ hB h)),
        sum_congr rfl (fun r _ ↦ sum_image (fun s _ t _ h ↦ hB h)),
        sum_congr rfl (fun r _ ↦ sum_image (fun s _ t _ h ↦ hA h))]
      have hcomb : (∑ r : Fin d, ∑ s : Fin d, F (A r) (A s)) +
          (∑ r : Fin d, ∑ s : Fin d, F (B r) (B s)) +
          ((∑ r : Fin d, ∑ s : Fin d, F (A r) (B s)) +
            (∑ r : Fin d, ∑ s : Fin d, F (B r) (A s))) =
          ∑ r : Fin d, ∑ s : Fin d,
            (F (A r) (A s) + F (B r) (B s) + F (A r) (B s) + F (B r) (A s)) := by
        simp_rw [← sum_add_distrib]
        refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
        abel
      rw [hcomb]
      have hdiag_off : ∀ r : Fin d, ∑ s : Fin d,
          (F (A r) (A s) + F (B r) (B s) + F (A r) (B s) + F (B r) (A s)) =
          ((-4 - 2 * ((d : ℤ) - 1)) : ℝ) • chiAB A B := by
        intro r
        rw [← Finset.add_sum_erase _ _ (mem_univ r)]
        have hdiag : F (A r) (A r) + F (B r) (B r) + F (A r) (B r) + F (B r) (A r) =
            (-4 : ℝ) • chiAB A B := by
          have h1 : F (A r) (A r) = 0 := by simp [F]
          have h2 : F (B r) (B r) = 0 := by simp [F]
          have h3 := rename_swap_chiAB_same A B hA hB hdisj r
          have h4 : F (B r) (A r) = F (A r) (B r) := by simp [F, swap_comm]
          rw [h1, h2, h4, show F (A r) (B r) = (-2 : ℝ) • chiAB A B from h3]
          rw [zero_add, zero_add, ← add_smul]
          norm_num
        have hoff : ∑ s ∈ univ.erase r,
            (F (A r) (A s) + F (B r) (B s) + F (A r) (B s) + F (B r) (A s)) =
            (-2 * ((d : ℤ) - 1) : ℝ) • chiAB A B := by
          have hterm : ∀ s ∈ univ.erase r,
              F (A r) (A s) + F (B r) (B s) + F (A r) (B s) + F (B r) (A s) =
                (-2 : ℝ) • chiAB A B := by
            intro s hs
            exact rename_swap_chiAB_pair A B hA hB hdisj (mem_erase.mp hs).1.symm
          rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ r), card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          congr 1
          have hdpos : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos r)
          rw [Nat.cast_sub hdpos]
          push_cast; ring
        rw [hdiag, hoff, ← add_smul]
        congr 1; push_cast; ring
      rw [sum_congr rfl (fun r _ ↦ hdiag_off r), sum_const, card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      rcases d with _ | d'
      · simp
      · push_cast; ring
    have hrearr : ((∑ i ∈ SA, ∑ j ∈ SA, F i j) + (∑ i ∈ SB, ∑ j ∈ SA, F i j) +
          ∑ i ∈ C, ∑ j ∈ SA, F i j) +
        ((∑ i ∈ SA, ∑ j ∈ SB, F i j) + (∑ i ∈ SB, ∑ j ∈ SB, F i j) +
          ∑ i ∈ C, ∑ j ∈ SB, F i j) +
        ((∑ i ∈ SA, ∑ j ∈ C, F i j) + (∑ i ∈ SB, ∑ j ∈ C, F i j) +
          ∑ i ∈ C, ∑ j ∈ C, F i j) =
        ((∑ i ∈ SA, ∑ j ∈ SA, F i j) + (∑ i ∈ SB, ∑ j ∈ SB, F i j) +
          ((∑ i ∈ SA, ∑ j ∈ SB, F i j) + (∑ i ∈ SB, ∑ j ∈ SA, F i j))) +
        ((∑ i ∈ SA, ∑ j ∈ C, F i j) + (∑ i ∈ SB, ∑ j ∈ C, F i j)) +
        ((∑ i ∈ C, ∑ j ∈ SA, F i j) + (∑ i ∈ C, ∑ j ∈ SB, F i j)) +
        ∑ i ∈ C, ∑ j ∈ C, F i j := by abel
    rw [hrearr, hcore, hAC_BC, hCA_CB, hCC, add_zero, ← add_smul, ← add_smul]
    congr 1
    rcases d with _ | d'
    · simp
    · push_cast; ring
  have h2 := two_smul_transpositionOp_sub (chiAB A B)
  change (2 : ℝ) • (transpositionOp (chiAB A B) - (n.choose 2 : ℝ) • chiAB A B) =
    ∑ i : Fin n, ∑ j : Fin n, F i j at h2
  rw [hsum_F] at h2
  have hsub : transpositionOp (chiAB A B) - (n.choose 2 : ℝ) • chiAB A B =
      ((-(d * (n + 1 - d) : ℤ)) : ℝ) • chiAB A B := by
    apply smul_right_injective (MvPolynomial (Fin n) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    rw [h2, smul_smul]
    congr 1; push_cast; ring
  have heq : transpositionOp (chiAB A B) =
      ((n.choose 2 : ℝ) + ((-(d * (n + 1 - d) : ℤ)) : ℝ)) • chiAB A B := by
    rw [add_smul, ← hsub]
    abel
  rw [heq]
  congr 1
  push_cast
  ring

/-- `transpositionOp` acts on `chiB B` (for `B : Fin d → Fin n` with `IsTopSet B`)
as scalar multiplication by `C(n, 2) - d * (n + 1 - d)`. -/
theorem transpositionOp_chiB {d : ℕ} (B : Fin d → Fin n) (hB : IsTopSet B) :
    transpositionOp (chiB B) =
      (((n.choose 2 : ℤ) - d * (n + 1 - d)) : ℝ) • chiB B := by
  have h2d : 2 * d ≤ n := by
    rcases d with _ | d'
    · omega
    · have h1 := hB.two_mul_add_one_le ⟨d', Nat.lt_succ_self d'⟩
      dsimp at h1
      have h2 := (B ⟨d', Nat.lt_succ_self d'⟩).isLt
      omega
  have hBmono : StrictMono B := (isTopSet_iff.mp hB).1
  rw [chiB_def, transpositionOp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA' := mem_lowerSeqs.mp hA
  exact transpositionOp_chiAB h2d A B hA'.1 hBmono.injective
    (seqDisjoint_iff.mp hA'.2.1)

/-- **Lemma 4.3 (eigenvalue property).** Every harmonic multilinear homogeneous polynomial `P`
of degree `d` satisfies `T P = (C(n, 2) - d * (n + 1 - d)) • P`. -/
theorem transpositionOp_of_isHarmonic {d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicHomogeneousSubspace n d) :
    transpositionOp P = (((n.choose 2 : ℤ) - d * (n + 1 - d)) : ℝ) • P := by
  by_cases hP0 : P = 0
  · subst hP0; simp [transpositionOp]
  have h2d : 2 * d ≤ n := IsHarmonic.two_mul_le_of_isHomogeneous hP hP0
  have hspan : P ∈ Submodule.span ℝ (Set.range fun B : {B : Fin d → Fin n // IsTopSet B} ↦
      (chiB B.1 : MvPolynomial (Fin n) ℝ)) := by
    rw [span_chiB_topSets h2d]; exact hP
  clear hP hP0
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B, rfl⟩ := hy
    exact transpositionOp_chiB B.1 B.2
  | zero => simp [transpositionOp]
  | add x y _ _ ihx ihy => simp [transpositionOp_add, ihx, ihy, smul_add]
  | smul c x _ ihx => simp [transpositionOp_smul, ihx, smul_comm c]

/-- **Lemma 4.3 (degree orthogonality).** Under any exchangeable expectation `E`, harmonic
multilinear homogeneous polynomials of distinct degrees `d₁ ≠ d₂` are orthogonal:
`E (P * Q) = 0`. -/
theorem IsExchangeable.harmonic_orthogonal_of_ne_deg {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) {d₁ d₂ : ℕ} {P Q : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicHomogeneousSubspace n d₁)
    (hQ : Q ∈ harmonicHomogeneousSubspace n d₂) (hne : d₁ ≠ d₂) :
    E (P * Q) = 0 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have h1 : 2 * d₁ ≤ n := IsHarmonic.two_mul_le_of_isHomogeneous hP hP0
  have h2 : 2 * d₂ ≤ n := IsHarmonic.two_mul_le_of_isHomogeneous hQ hQ0
  let lam₁ : ℝ := (((n.choose 2 : ℤ) - d₁ * (n + 1 - d₁)) : ℝ)
  let lam₂ : ℝ := (((n.choose 2 : ℤ) - d₂ * (n + 1 - d₂)) : ℝ)
  have hsa := hE.transpositionOp_selfAdjoint P Q
  rw [transpositionOp_of_isHarmonic hP, transpositionOp_of_isHarmonic hQ,
    smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hsa
  have hdiff : (lam₁ - lam₂) * E (P * Q) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hlam | hEPQ
  · exfalso
    apply hne
    apply johnson_eigenvalue_injective h1 h2
    have hlam_eq : (((n.choose 2 : ℤ) - d₁ * (n + 1 - d₁)) : ℝ) =
        (((n.choose 2 : ℤ) - d₂ * (n + 1 - d₂)) : ℝ) := by
      dsimp only [lam₁, lam₂] at hlam
      linarith
    exact_mod_cast hlam_eq
  · exact hEPQ

end TranspositionEigenvalue

end Papers.arxiv_1406_0142
