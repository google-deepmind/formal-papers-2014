module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Inequalities for Lorentz
   Polynomials", arXiv:1406.2843 (v1), https://arxiv.org/abs/1406.2843. Original paper copyright
   (c) 2014 Tamás Erdélyi, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic

/-!
# Lorentz Polynomial Cones, Zero-Free Classes, and Endpoint Integral Inequalities

This module formalizes the Lorentz (Bernstein) polynomial cone $\mathcal{B}_d(a, b)$, the Lorentz
degree $d(f)$ on $[-1, 1]$, the class $\mathcal{P}_{n, 0}$ of real polynomials of degree at most
$n$ having no zeros in the open complex unit disk, and the fundamental algebraic and integral
lemmas of Tamás Erdélyi, *Inequalities for Lorentz Polynomials* (`arXiv:1406.2843v1`, Section 3),
together with sharp equality characterizations.

## Main declarations

* `Papers.«arxiv-1406.2843».lorentzCone`: the Lorentz cone $\mathcal{B}_d(a, b)$ of real
  polynomials of the form $\sum_{j=0}^d c_j (b - X)^j (X - a)^{d - j}$ with $c_j \ge 0$.
* `Papers.«arxiv-1406.2843».lorentzDegree`: the Lorentz degree $d(f) \in \mathbb{N}_\infty$,
  defined as the infimum of $d \in \mathbb{N}$ such that $f \in \mathcal{B}_d(-1, 1)$.
* `Papers.«arxiv-1406.2843».lorentzCone_subset_lorentzCone`,
  `Papers.«arxiv-1406.2843».lorentzCone_subset_lorentzCone_iff`,
  `Papers.«arxiv-1406.2843».not_lorentzCone_subset_singleton`: subinterval monotonicity
  $\mathcal{B}_d(a, b) \subseteq \mathcal{B}_d(c, u)$ for $a \le c < u \le b$ and exact boundary
  characterization when $c = u$.
* `Papers.«arxiv-1406.2843».unitDiskZeroFree`: the class $\mathcal{P}_{n, 0}$ of real polynomials
  of degree at most $n$ with no roots in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$.
* `Papers.«arxiv-1406.2843».mem_lorentzCone_or_neg_mem`,
  `Papers.«arxiv-1406.2843».mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree`: Lorentz's
  sign-dichotomy placement $f \in \mathcal{B}_n(-1, 1) \lor -f \in \mathcal{B}_n(-1, 1)$ for
  $f \in \mathcal{P}_{n, 0}$.
* `Papers.«arxiv-1406.2843».rpow_max_eval_le_integral_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».rpow_eval_right_eq_integral_iff_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».rpow_eval_left_eq_integral_iff_of_mem_lorentzCone`: endpoint $L^q$
  bound on $[a, b]$ and sharp equality characterizations.
* `Papers.«arxiv-1406.2843».rpow_sSup_abs_eval_le_integral_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».rpow_sSup_abs_eval_eq_integral_iff_of_mem_lorentzCone`:
  uniform-to-$L^q$ bound on $[-1, 1]$ and sharp equality characterization.

## Source correspondence

* Section 1 & Section 2 definitions (`main.tex` lines 156, 181–182, 201–203):
  `Papers.«arxiv-1406.2843».lorentzCone`, `Papers.«arxiv-1406.2843».lorentzDegree`,
  `Papers.«arxiv-1406.2843».unitDiskZeroFree`.
* Lemma 3.1 (`main.tex` lines 261–272): `Papers.«arxiv-1406.2843».lorentzCone_subset_lorentzCone`,
  `Papers.«arxiv-1406.2843».lorentzCone_subset_lorentzCone_iff`,
  `Papers.«arxiv-1406.2843».not_lorentzCone_subset_singleton`.
* Lemma 3.2 (`main.tex` lines 274–285): `Papers.«arxiv-1406.2843».quadratic_lorentz_identity`,
  `Papers.«arxiv-1406.2843».quadratic_mem_lorentzCone_two`,
  `Papers.«arxiv-1406.2843».mem_lorentzCone_or_neg_mem`,
  `Papers.«arxiv-1406.2843».mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree`.
* Lemma 3.3 (`main.tex` lines 287–303):
  `Papers.«arxiv-1406.2843».rpow_max_eval_le_integral_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».rpow_eval_right_eq_integral_iff_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».rpow_eval_left_eq_integral_iff_of_mem_lorentzCone`.
* Lemma 3.4 (`main.tex` lines 305–320):
  `Papers.«arxiv-1406.2843».rpow_sSup_abs_eval_le_integral_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».rpow_sSup_abs_eval_eq_integral_iff_of_mem_lorentzCone`.

## Formalization notes

* In Lemma 3.1 (`arXiv:1406.2843v1`, `main.tex` lines 261–272), the subinterval endpoints are
  written with weak inequalities $a \le c \le u \le b$ (denoted $a \le c \le d \le b$ in the
  source, reusing the degree symbol $d$), while the proof divides by $u - c$. When $c = u$,
  $d \ge 1$, and $a < b$, the inclusion $\mathcal{B}_d(a, b) \subseteq \mathcal{B}_d(c, c)$ does
  not hold because every polynomial in $\mathcal{B}_d(c, c)$ vanishes at $c$
  (`Papers.«arxiv-1406.2843».not_lorentzCone_subset_singleton`,
  `Papers.«arxiv-1406.2843».lorentzCone_subset_lorentzCone_iff`).
* Four minor typographical slips appear in intermediate proof displays in `arXiv:1406.2843v1`
  without affecting the theorem statements: in the proof of Lemma 3.1 (lines 268 and 270), the
  factors $(x - c)$ and $(u - x)$ are transposed; in the proof of Lemma 3.2 (line 283), the
  coefficients $\frac{1}{2}|1 \pm \alpha|^2$ should read $\frac{1}{4}|1 \pm \alpha|^2$
  (`Papers.«arxiv-1406.2843».quadratic_lorentz_identity`); in the proof of Lemma 3.3 (lines 296
  and 300), $(a_0(b - a))^{dq}$ and $(a_0(b - x))^{dq}$ should read $(a_0(b - a)^d)^q$ and
  $(a_0(x - a)^d)^q$ (and analogously for $a_d$ with $(b - x)^d$); and in the proof of Lemma 3.4
  (line 314), the reference to Lemma 3.2 refers to Lemma 3.3.
-/

public section

open ComplexConjugate Polynomial

namespace Papers.arxiv_1406_2843

/-! ### Section 1: Lorentz cone and Lorentz degree -/

/-- The Lorentz (or Bernstein) polynomial cone $\mathcal{B}_d(a, b)$ of degree $d$ on $[a, b]$,
consisting of all real polynomials representable as
$\sum_{j=0}^d c_j (b - X)^j (X - a)^{d - j}$ with nonnegative coefficients $c_j \ge 0$. -/
def lorentzCone (d : ℕ) (a b : ℝ) : Set ℝ[X] :=
  {f : ℝ[X] | ∃ c : ℕ → ℝ, (∀ j ≤ d, 0 ≤ c j) ∧
    f = ∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)}

/-- Definitional unfolding of `Papers.«arxiv-1406.2843».lorentzCone`. -/
theorem lorentzCone_def (d : ℕ) (a b : ℝ) :
    lorentzCone d a b =
      {f : ℝ[X] | ∃ c : ℕ → ℝ, (∀ j ≤ d, 0 ≤ c j) ∧
        f = ∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)} := by
  rw [lorentzCone]

/-- Membership characterization for the Lorentz cone $\mathcal{B}_d(a, b)$. -/
theorem mem_lorentzCone_iff {d : ℕ} {a b : ℝ} {f : ℝ[X]} :
    f ∈ lorentzCone d a b ↔
      ∃ c : ℕ → ℝ, (∀ j ≤ d, 0 ≤ c j) ∧
        f = ∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j) := by
  rw [lorentzCone]
  rfl

/-- The zero polynomial belongs to every Lorentz cone $\mathcal{B}_d(a, b)$. -/
theorem zero_mem_lorentzCone {d : ℕ} {a b : ℝ} : (0 : ℝ[X]) ∈ lorentzCone d a b := by
  exact ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩

/-- The Lorentz cone $\mathcal{B}_d(a, b)$ is closed under addition. -/
theorem add_mem_lorentzCone {d : ℕ} {a b : ℝ} {f g : ℝ[X]} (hf : f ∈ lorentzCone d a b)
    (hg : g ∈ lorentzCone d a b) : f + g ∈ lorentzCone d a b := by
  rcases hf with ⟨cf, hcf, rfl⟩
  rcases hg with ⟨cg, hcg, rfl⟩
  refine ⟨fun j ↦ cf j + cg j, fun j hj ↦ add_nonneg (hcf j hj) (hcg j hj), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add]
  ring

private lemma sum_mem_lorentzCone {ι : Type*} {d : ℕ} {a b : ℝ} {s : Finset ι} {F : ι → ℝ[X]}
    (hF : ∀ i ∈ s, F i ∈ lorentzCone d a b) : (∑ i ∈ s, F i) ∈ lorentzCone d a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_mem_lorentzCone
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_lorentzCone (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma single_basis_mem_lorentzCone {d k : ℕ} {a b c : ℝ} (hk : k ≤ d) (hc : 0 ≤ c) :
    C c * (C b - X) ^ k * (X - C a) ^ (d - k) ∈ lorentzCone d a b := by
  refine ⟨fun j ↦ if j = k then c else 0, fun j _ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hc
    · exact le_rfl
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_mem

/-- The Lorentz cone $\mathcal{B}_d(a, b)$ is closed under nonnegative scalar multiplication. -/
theorem C_mul_mem_lorentzCone {d : ℕ} {a b c : ℝ} (hc : 0 ≤ c) {f : ℝ[X]}
    (hf : f ∈ lorentzCone d a b) : C c * f ∈ lorentzCone d a b := by
  rcases hf with ⟨cf, hcf, rfl⟩
  refine ⟨fun j ↦ c * cf j, fun j hj ↦ mul_nonneg hc (hcf j hj), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

/-- Multiplying polynomials in $\mathcal{B}_{d_1}(a, b)$ and $\mathcal{B}_{d_2}(a, b)$ lands in
$\mathcal{B}_{d_1 + d_2}(a, b)$. -/
theorem mul_mem_lorentzCone {d₁ d₂ : ℕ} {a b : ℝ} {f g : ℝ[X]} (hf : f ∈ lorentzCone d₁ a b)
    (hg : g ∈ lorentzCone d₂ a b) : f * g ∈ lorentzCone (d₁ + d₂) a b := by
  rcases hf with ⟨cf, hcf, rfl⟩
  rcases hg with ⟨cg, hcg, rfl⟩
  rw [Finset.sum_mul_sum]
  refine sum_mem_lorentzCone fun i hi ↦ sum_mem_lorentzCone fun j hj ↦ ?_
  have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d₁ - i + (d₂ - j) = d₁ + d₂ - (i + j) := by omega
  have hprod :
      C (cf i) * (C b - X) ^ i * (X - C a) ^ (d₁ - i) *
        (C (cg j) * (C b - X) ^ j * (X - C a) ^ (d₂ - j)) =
        C (cf i * cg j) * (C b - X) ^ (i + j) * (X - C a) ^ (d₁ + d₂ - (i + j)) := by
    rw [← hsub, map_mul, pow_add, pow_add]
    ring
  rw [hprod]
  exact single_basis_mem_lorentzCone (Nat.add_le_add hi' hj')
    (mul_nonneg (hcf i hi') (hcg j hj'))

/-- The pure endpoint power $(X - a)^d$ belongs to $\mathcal{B}_d(a, b)$. -/
theorem pow_X_sub_C_mem_lorentzCone {d : ℕ} {a b : ℝ} :
    (X - C a) ^ d ∈ lorentzCone d a b := by
  simpa using single_basis_mem_lorentzCone (Nat.zero_le d) zero_le_one (a := a) (b := b)

/-- The pure endpoint power $(b - X)^d$ belongs to $\mathcal{B}_d(a, b)$. -/
theorem pow_C_sub_X_mem_lorentzCone {d : ℕ} {a b : ℝ} :
    (C b - X) ^ d ∈ lorentzCone d a b := by
  simpa using single_basis_mem_lorentzCone (le_refl d) zero_le_one (a := a) (b := b)

/-- Every nonnegative multiple $c (X - a)^d$ belongs to $\mathcal{B}_d(a, b)$. -/
theorem C_mul_pow_X_sub_C_mem_lorentzCone {d : ℕ} {a b c : ℝ} (hc : 0 ≤ c) :
    C c * (X - C a) ^ d ∈ lorentzCone d a b :=
  C_mul_mem_lorentzCone hc pow_X_sub_C_mem_lorentzCone

/-- Every nonnegative multiple $c (b - X)^d$ belongs to $\mathcal{B}_d(a, b)$. -/
theorem C_mul_pow_C_sub_X_mem_lorentzCone {d : ℕ} {a b c : ℝ} (hc : 0 ≤ c) :
    C c * (C b - X) ^ d ∈ lorentzCone d a b :=
  C_mul_mem_lorentzCone hc pow_C_sub_X_mem_lorentzCone

/-- The constant polynomial $1$ belongs to the degree-zero Lorentz cone $\mathcal{B}_0(a, b)$. -/
theorem one_mem_lorentzCone_zero {a b : ℝ} : (1 : ℝ[X]) ∈ lorentzCone 0 a b := by
  simpa using (pow_X_sub_C_mem_lorentzCone (d := 0) (a := a) (b := b))

/-- Raising $f \in \mathcal{B}_d(a, b)$ to the $k$-th power gives an element of
$\mathcal{B}_{kd}(a, b)$. -/
theorem pow_mem_lorentzCone {d : ℕ} {a b : ℝ} {f : ℝ[X]} (hf : f ∈ lorentzCone d a b) (k : ℕ) :
    f ^ k ∈ lorentzCone (k * d) a b := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact one_mem_lorentzCone_zero
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_lorentzCone ih hf

/-- A polynomial lies in $\mathcal{B}_0(a, b)$ if and only if it is a nonnegative constant. -/
theorem mem_lorentzCone_zero_iff {a b : ℝ} {f : ℝ[X]} :
    f ∈ lorentzCone 0 a b ↔ ∃ c ≥ 0, f = C c := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c 0, hc 0 le_rfl, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun _ ↦ c, fun _ _ ↦ hc, by simp⟩

/-- On a nondegenerate interval $a < b$, the constant polynomial $1$ belongs to
$\mathcal{B}_d(a, b)$ for every degree $d$. -/
theorem one_mem_lorentzCone {d : ℕ} {a b : ℝ} (hab : a < b) : (1 : ℝ[X]) ∈ lorentzCone d a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (1 : ℝ[X]) ∈ lorentzCone 1 a b := by
    have hsum : (C b - X) + (X - C a) ∈ lorentzCone 1 a b :=
      add_mem_lorentzCone (by simpa using pow_C_sub_X_mem_lorentzCone (d := 1))
        (by simpa using pow_X_sub_C_mem_lorentzCone (d := 1))
    have hmul : C ((b - a)⁻¹) * ((C b - X) + (X - C a)) ∈ lorentzCone 1 a b :=
      C_mul_mem_lorentzCone (inv_nonneg.mpr hba.le) hsum
    have hid : C ((b - a)⁻¹) * ((C b - X) + (X - C a)) = 1 := by
      have : (C b - X) + (X - C a) = C (b - a) := by
        rw [map_sub]
        ring
      rw [this, ← map_mul, inv_mul_cancel₀ hba.ne', map_one]
    rwa [hid] at hmul
  simpa using pow_mem_lorentzCone h1 d

/-- On a nondegenerate interval $a < b$, the Lorentz cones $\mathcal{B}_m(a, b)$ are monotone in
the degree $m$. -/
theorem lorentzCone_mono_degree {m d : ℕ} {a b : ℝ} (hab : a < b) (hmd : m ≤ d) :
    lorentzCone m a b ⊆ lorentzCone d a b := by
  intro f hf
  have hprod := mul_mem_lorentzCone hf (one_mem_lorentzCone (d := d - m) hab)
  rwa [mul_one, Nat.add_sub_of_le hmd] at hprod

/-- Reflection $X \mapsto -X$ preserves the symmetric Lorentz cone $\mathcal{B}_d(-1, 1)$. -/
theorem comp_neg_X_mem_lorentzCone {d : ℕ} {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    f.comp (-X) ∈ lorentzCone d (-1) 1 := by
  rcases hf with ⟨c, hc, rfl⟩
  rw [sum_comp]
  refine sum_mem_lorentzCone fun j hj ↦ ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcomp :
      (C (c j) * (C 1 - X) ^ j * (X - C (-1)) ^ (d - j)).comp (-X) =
        C (c j) * (C 1 - X) ^ (d - j) * (X - C (-1)) ^ (d - (d - j)) := by
    rw [Nat.sub_sub_self hj']
    simp only [mul_comp, pow_comp, sub_comp, C_comp, X_comp, map_one, map_neg, one_comp, neg_comp]
    ring
  rw [hcomp]
  exact single_basis_mem_lorentzCone (Nat.sub_le d j) (hc j hj')

/-- Reflection $X \mapsto -X$ preserves membership in $\mathcal{B}_d(-1, 1)$. -/
theorem comp_neg_X_mem_lorentzCone_iff {d : ℕ} {f : ℝ[X]} :
    f.comp (-X) ∈ lorentzCone d (-1) 1 ↔ f ∈ lorentzCone d (-1) 1 := by
  refine ⟨fun h ↦ ?_, comp_neg_X_mem_lorentzCone⟩
  have h' := comp_neg_X_mem_lorentzCone h
  have hinv : (f.comp (-X)).comp (-X) = f := by
    rw [comp_assoc]
    simp
  rwa [hinv] at h'

/-- Every polynomial in $\mathcal{B}_d(a, b)$ has degree at most $d$. -/
theorem natDegree_le_of_mem_lorentzCone {d : ℕ} {a b : ℝ} {f : ℝ[X]} (hf : f ∈ lorentzCone d a b) :
    f.natDegree ≤ d := by
  rcases hf with ⟨c, -, rfl⟩
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (C b - X).natDegree ≤ 1 := by
    have : C b - X = -(X - C b) := by ring
    rw [this, natDegree_neg, natDegree_X_sub_C]
  have h2 : (X - C a).natDegree ≤ 1 := le_of_eq (natDegree_X_sub_C a)
  calc
    (C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)).natDegree
      ≤ (C (c j) * (C b - X) ^ j).natDegree + ((X - C a) ^ (d - j)).natDegree := natDegree_mul_le
    _ ≤ (C (c j)).natDegree + ((C b - X) ^ j).natDegree + ((X - C a) ^ (d - j)).natDegree :=
        Nat.add_le_add_right natDegree_mul_le _
    _ ≤ 0 + j * 1 + (d - j) * 1 := by
        gcongr
        · exact le_of_eq (natDegree_C _)
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left j h1)
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left (d - j) h2)
    _ = d := by omega

/-- Every polynomial in $\mathcal{B}_d(a, b)$ is nonnegative at every point of $[a, b]$. -/
theorem eval_nonneg_of_mem_lorentzCone {d : ℕ} {a b : ℝ} {f : ℝ[X]} (hf : f ∈ lorentzCone d a b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 ≤ f.eval x := by
  rcases hf with ⟨c, hc, rfl⟩
  rw [eval_finsetSum]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  exact mul_nonneg (mul_nonneg (hc j hj') (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (pow_nonneg (sub_nonneg.mpr hx.1) _)

/-- The Lorentz degree $d(f) \in \mathbb{N}_\infty$ of a real polynomial $f$ on $[-1, 1]$, defined
as the infimum of all $d \in \mathbb{N}$ such that $f \in \mathcal{B}_d(-1, 1)$ (and $\top$ if no
such $d$ exists). -/
noncomputable def lorentzDegree (f : ℝ[X]) : ℕ∞ :=
  ⨅ d : {d : ℕ // f ∈ lorentzCone d (-1) 1}, (d.1 : ℕ∞)

/-- Definitional unfolding of `Papers.«arxiv-1406.2843».lorentzDegree`. -/
theorem lorentzDegree_def (f : ℝ[X]) :
    lorentzDegree f = ⨅ d : {d : ℕ // f ∈ lorentzCone d (-1) 1}, (d.1 : ℕ∞) := by
  rw [lorentzDegree]

/-- Membership $f \in \mathcal{B}_d(-1, 1)$ bounds the Lorentz degree by $d$. -/
theorem lorentzDegree_le_of_mem {d : ℕ} {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    lorentzDegree f ≤ d := by
  rw [lorentzDegree_def]
  exact iInf_le (fun d : {d : ℕ // f ∈ lorentzCone d (-1) 1} ↦ (d.1 : ℕ∞)) ⟨d, hf⟩

/-- A real polynomial has finite Lorentz degree if and only if it belongs to $\mathcal{B}_d(-1, 1)$
for some $d \in \mathbb{N}$. -/
theorem lorentzDegree_lt_top_iff {f : ℝ[X]} :
    lorentzDegree f < ⊤ ↔ ∃ d : ℕ, f ∈ lorentzCone d (-1) 1 := by
  rw [lorentzDegree_def, iInf_lt_top]
  constructor
  · rintro ⟨⟨d, hd⟩, -⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨⟨d, hd⟩, WithTop.coe_lt_top d⟩

/-! ### Section 2: Subinterval monotonicity of Lorentz cones -/

/-- Restriction from $[a, b]$ to any nondegenerate subinterval $[c, u] \subseteq [a, b]$ with
$c < u$ maps $\mathcal{B}_d(a, b)$ into $\mathcal{B}_d(c, u)$. -/
theorem lorentzCone_subset_lorentzCone {d : ℕ} {a c u b : ℝ} (hac : a ≤ c) (hcu : c < u)
    (hub : u ≤ b) : lorentzCone d a b ⊆ lorentzCone d c u := by
  have huc : 0 < u - c := sub_pos.mpr hcu
  have hXa : X - C a ∈ lorentzCone 1 c u := by
    have h1 : C ((u - a) / (u - c)) * (X - C c) ∈ lorentzCone 1 c u := by
      simpa using C_mul_pow_X_sub_C_mem_lorentzCone (d := 1) (a := c) (b := u)
        (div_nonneg (sub_nonneg.mpr (hac.trans hcu.le)) huc.le)
    have h2 : C ((c - a) / (u - c)) * (C u - X) ∈ lorentzCone 1 c u := by
      simpa using C_mul_pow_C_sub_X_mem_lorentzCone (d := 1) (a := c) (b := u)
        (div_nonneg (sub_nonneg.mpr hac) huc.le)
    have hid : C ((u - a) / (u - c)) * (X - C c) + C ((c - a) / (u - c)) * (C u - X) = X - C a := by
      have hX_coeff : (u - a) / (u - c) - (c - a) / (u - c) = 1 := by
        field_simp [huc.ne']
        ring
      have hC_coeff : (c - a) / (u - c) * u - (u - a) / (u - c) * c = -a := by
        field_simp [huc.ne']
        ring
      calc
        C ((u - a) / (u - c)) * (X - C c) + C ((c - a) / (u - c)) * (C u - X)
          = (C ((u - a) / (u - c)) - C ((c - a) / (u - c))) * X +
              (C ((c - a) / (u - c)) * C u - C ((u - a) / (u - c)) * C c) := by ring
        _ = C ((u - a) / (u - c) - (c - a) / (u - c)) * X +
              C ((c - a) / (u - c) * u - (u - a) / (u - c) * c) := by
            simp only [← map_mul, ← map_sub]
        _ = X - C a := by
            rw [hX_coeff, hC_coeff, map_one, map_neg]
            ring
    rw [← hid]
    exact add_mem_lorentzCone h1 h2
  have hbX : C b - X ∈ lorentzCone 1 c u := by
    have h1 : C ((b - u) / (u - c)) * (X - C c) ∈ lorentzCone 1 c u := by
      simpa using C_mul_pow_X_sub_C_mem_lorentzCone (d := 1) (a := c) (b := u)
        (div_nonneg (sub_nonneg.mpr hub) huc.le)
    have h2 : C ((b - c) / (u - c)) * (C u - X) ∈ lorentzCone 1 c u := by
      simpa using C_mul_pow_C_sub_X_mem_lorentzCone (d := 1) (a := c) (b := u)
        (div_nonneg (sub_nonneg.mpr (hcu.le.trans hub)) huc.le)
    have hid : C ((b - u) / (u - c)) * (X - C c) + C ((b - c) / (u - c)) * (C u - X) = C b - X := by
      have hX_coeff : (b - u) / (u - c) - (b - c) / (u - c) = -1 := by
        field_simp [huc.ne']
        ring
      have hC_coeff : (b - c) / (u - c) * u - (b - u) / (u - c) * c = b := by
        field_simp [huc.ne']
        ring
      calc
        C ((b - u) / (u - c)) * (X - C c) + C ((b - c) / (u - c)) * (C u - X)
          = (C ((b - u) / (u - c)) - C ((b - c) / (u - c))) * X +
              (C ((b - c) / (u - c)) * C u - C ((b - u) / (u - c)) * C c) := by ring
        _ = C ((b - u) / (u - c) - (b - c) / (u - c)) * X +
              C ((b - c) / (u - c) * u - (b - u) / (u - c) * c) := by
            simp only [← map_mul, ← map_sub]
        _ = C b - X := by
            rw [hX_coeff, hC_coeff, map_neg, map_one]
            ring
    rw [← hid]
    exact add_mem_lorentzCone h1 h2
  rintro f ⟨cf, hcf, rfl⟩
  refine sum_mem_lorentzCone fun j hj ↦ ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow1 : (C b - X) ^ j ∈ lorentzCone j c u := by
    simpa using pow_mem_lorentzCone hbX j
  have hpow2 : (X - C a) ^ (d - j) ∈ lorentzCone (d - j) c u := by
    simpa using pow_mem_lorentzCone hXa (d - j)
  have hmul := C_mul_mem_lorentzCone (hcf j hj') (mul_mem_lorentzCone hpow1 hpow2)
  rwa [← mul_assoc, Nat.add_sub_of_le hj'] at hmul

private lemma eval_eq_zero_of_mem_lorentzCone_singleton {d : ℕ} (hd : d ≠ 0) {c : ℝ} {f : ℝ[X]}
    (hf : f ∈ lorentzCone d c c) : f.eval c = 0 := by
  rcases hf with ⟨cf, -, rfl⟩
  rw [eval_finsetSum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X, sub_self]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [zero_pow hd]
  · simp [zero_pow hj0]

/-- Concrete witness showing that $\mathcal{B}_1(-1, 1) \not\subseteq \mathcal{B}_1(0, 0)$ at a
degenerate singleton subinterval: $X + 1 \in \mathcal{B}_1(-1, 1)$, whereas
$X + 1 \notin \mathcal{B}_1(0, 0)$. -/
theorem not_lorentzCone_subset_singleton :
    (X + 1 : ℝ[X]) ∈ lorentzCone 1 (-1) 1 ∧ (X + 1 : ℝ[X]) ∉ lorentzCone 1 0 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have hmem := pow_X_sub_C_mem_lorentzCone (d := 1) (a := -1) (b := 1)
    have hid : (X - C (-1) : ℝ[X]) ^ 1 = X + 1 := by
      rw [pow_one, map_neg, map_one, sub_neg_eq_add]
    rwa [hid] at hmem
  · have heval := eval_eq_zero_of_mem_lorentzCone_singleton one_ne_zero h
    simp at heval

/-- Exact boundary characterization of subinterval inclusion $\mathcal{B}_d(a, b) \subseteq
\mathcal{B}_d(c, u)$ for $a \le c \le u \le b$: the inclusion holds if and only if $c < u$,
$d = 0$, or $a = b$. -/
theorem lorentzCone_subset_lorentzCone_iff {d : ℕ} {a c u b : ℝ} (hac : a ≤ c) (hcu : c ≤ u)
    (hub : u ≤ b) : lorentzCone d a b ⊆ lorentzCone d c u ↔ c < u ∨ d = 0 ∨ a = b := by
  constructor
  · intro hsub
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨huc_not_lt, hd_ne, hab_ne⟩
    have hcu_eq : c = u := le_antisymm hcu huc_not_lt
    subst hcu_eq
    have hab_lt : a < b := lt_of_le_of_ne (hac.trans hub) hab_ne
    have h1_mem : (1 : ℝ[X]) ∈ lorentzCone d c c := hsub (one_mem_lorentzCone hab_lt)
    have h1_eval := eval_eq_zero_of_mem_lorentzCone_singleton hd_ne h1_mem
    simp at h1_eval
  · rintro (hcu_lt | rfl | rfl)
    · exact lorentzCone_subset_lorentzCone hac hcu_lt hub
    · intro f hf
      rw [mem_lorentzCone_zero_iff] at hf ⊢
      exact hf
    · have hac_eq : a = c := le_antisymm hac (hcu.trans hub)
      have hcu_eq : c = u := le_antisymm hcu (hub.trans hac_eq.le)
      subst hac_eq hcu_eq
      exact Set.Subset.rfl

/-! ### Section 3: Unit-disk zero-free polynomials and Lorentz placement -/

/-- The class $\mathcal{P}_{n, 0}$ of real polynomials of degree at most $n$ having no complex
roots in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$. -/
def unitDiskZeroFree (n : ℕ) : Set ℝ[X] :=
  {f : ℝ[X] | f.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ < 1 → aeval z f ≠ 0}

/-- Definitional unfolding of `Papers.«arxiv-1406.2843».unitDiskZeroFree`. -/
theorem unitDiskZeroFree_def (n : ℕ) :
    unitDiskZeroFree n = {f : ℝ[X] | f.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ < 1 → aeval z f ≠ 0} := by
  rw [unitDiskZeroFree]

/-- Membership characterization for $\mathcal{P}_{n, 0}$. -/
theorem mem_unitDiskZeroFree_iff {n : ℕ} {f : ℝ[X]} :
    f ∈ unitDiskZeroFree n ↔ f.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ < 1 → aeval z f ≠ 0 := by
  rw [unitDiskZeroFree]
  rfl

/-- Every polynomial in $\mathcal{P}_{n, 0}$ is nonzero. -/
theorem ne_zero_of_mem_unitDiskZeroFree {n : ℕ} {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n) :
    f ≠ 0 := by
  rintro rfl
  exact hf.2 0 (by simp) (by simp)

/-- Negation preserves membership in $\mathcal{P}_{n, 0}$. -/
theorem neg_mem_unitDiskZeroFree_iff {n : ℕ} {f : ℝ[X]} :
    -f ∈ unitDiskZeroFree n ↔ f ∈ unitDiskZeroFree n := by
  simp [mem_unitDiskZeroFree_iff]

/-- Nonzero real scalar multiples preserve $\mathcal{P}_{n, 0}$. -/
theorem C_mul_mem_unitDiskZeroFree {n : ℕ} {c : ℝ} (hc : c ≠ 0) {f : ℝ[X]}
    (hf : f ∈ unitDiskZeroFree n) : C c * f ∈ unitDiskZeroFree n := by
  refine ⟨natDegree_C_mul_le c f |>.trans hf.1, fun z hz ↦ ?_⟩
  rw [map_mul, aeval_C, Complex.coe_algebraMap]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (hf.2 z hz)

/-- Reflection $X \mapsto -X$ preserves $\mathcal{P}_{n, 0}$. -/
theorem comp_neg_X_mem_unitDiskZeroFree {n : ℕ} {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n) :
    f.comp (-X) ∈ unitDiskZeroFree n := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · calc
      (f.comp (-X)).natDegree ≤ f.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
      _ = f.natDegree := by simp
      _ ≤ n := hf.1
  · rw [aeval_comp]
    simp only [map_neg, aeval_X]
    exact hf.2 (-z) (by simpa using hz)

/-- For $m \le n$, the boundary power $(X + 1)^m$ belongs to $\mathcal{P}_{n, 0}$. -/
theorem pow_X_add_one_mem_unitDiskZeroFree {m n : ℕ} (hmn : m ≤ n) :
    (X + 1 : ℝ[X]) ^ m ∈ unitDiskZeroFree n := by
  refine ⟨?_, fun z hz hroot ↦ ?_⟩
  · have hdeg : (X + 1 : ℝ[X]).natDegree = 1 := by
      have := natDegree_X_sub_C (-1 : ℝ)
      rwa [map_neg, map_one, sub_neg_eq_add] at this
    exact natDegree_pow_le.trans (by simp [hdeg, hmn])
  · rw [map_pow, map_add, aeval_X, map_one] at hroot
    rcases eq_or_ne m 0 with rfl | hm
    · simp at hroot
    · have hz1 : z + 1 = 0 := (pow_eq_zero_iff hm).mp hroot
      have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz1
      rw [hz_eq, norm_neg, norm_one] at hz
      exact lt_irrefl _ hz

/-- For $m \le n$, the boundary power $(X - 1)^m$ belongs to $\mathcal{P}_{n, 0}$. -/
theorem pow_X_sub_one_mem_unitDiskZeroFree {m n : ℕ} (hmn : m ≤ n) :
    (X - 1 : ℝ[X]) ^ m ∈ unitDiskZeroFree n := by
  refine ⟨?_, fun z hz hroot ↦ ?_⟩
  · have hdeg : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
    exact natDegree_pow_le.trans (by simp [hdeg, hmn])
  · rw [map_pow, map_sub, aeval_X, map_one] at hroot
    rcases eq_or_ne m 0 with rfl | hm
    · simp at hroot
    · have hz1 : z - 1 = 0 := (pow_eq_zero_iff hm).mp hroot
      have hz_eq : z = 1 := sub_eq_zero.mp hz1
      rw [hz_eq, norm_one] at hz
      exact lt_irrefl _ hz

/-- Nonzero multiples $c (X + 1)^m$ with $m \le n$ belong to $\mathcal{P}_{n, 0}$. -/
theorem C_mul_pow_X_add_one_mem_unitDiskZeroFree {c : ℝ} {m n : ℕ} (hc : c ≠ 0) (hmn : m ≤ n) :
    C c * (X + 1) ^ m ∈ unitDiskZeroFree n :=
  C_mul_mem_unitDiskZeroFree hc (pow_X_add_one_mem_unitDiskZeroFree hmn)

/-- Nonzero multiples $c (X - 1)^m$ with $m \le n$ belong to $\mathcal{P}_{n, 0}$. -/
theorem C_mul_pow_X_sub_one_mem_unitDiskZeroFree {c : ℝ} {m n : ℕ} (hc : c ≠ 0) (hmn : m ≤ n) :
    C c * (X - 1) ^ m ∈ unitDiskZeroFree n :=
  C_mul_mem_unitDiskZeroFree hc (pow_X_sub_one_mem_unitDiskZeroFree hmn)

/-- Exact Lorentz decomposition of the monic real quadratic $(X - \alpha)(X - \overline{\alpha}) =
X^2 - 2(\mathrm{Re}\,\alpha) X + \|\alpha\|^2$ in the Bernstein basis on $[-1, 1]$. -/
theorem quadratic_lorentz_identity (α : ℂ) :
    (X ^ 2 - C (2 * α.re) * X + C (‖α‖ ^ 2) : ℝ[X]) =
      C (‖1 + α‖ ^ 2 / 4) * (1 - X) ^ 2 +
        C ((‖α‖ ^ 2 - 1) / 2) * ((1 - X) * (X + 1)) +
        C (‖1 - α‖ ^ 2 / 4) * (X + 1) ^ 2 := by
  have h_norm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h1 : ‖1 + α‖ ^ 2 = 1 + 2 * α.re + ‖α‖ ^ 2 := by
    rw [h_norm (1 + α), h_norm α]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    ring
  have h2 : ‖1 - α‖ ^ 2 = 1 - 2 * α.re + ‖α‖ ^ 2 := by
    rw [h_norm (1 - α), h_norm α]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have hC1 : C (‖1 + α‖ ^ 2 / 4) = C (1 / 4 : ℝ) * (1 + C (2 * α.re) + C (‖α‖ ^ 2)) := by
    rw [h1]
    simp only [← map_one (f := C), ← map_add, ← map_mul]
    congr 1
    ring
  have hC2 : C ((‖α‖ ^ 2 - 1) / 2) = C (1 / 2 : ℝ) * (C (‖α‖ ^ 2) - 1) := by
    simp only [← map_one (f := C), ← map_sub, ← map_mul]
    congr 1
    ring
  have hC3 : C (‖1 - α‖ ^ 2 / 4) = C (1 / 4 : ℝ) * (1 - C (2 * α.re) + C (‖α‖ ^ 2)) := by
    rw [h2]
    simp only [← map_one (f := C), ← map_sub, ← map_add, ← map_mul]
    congr 1
    ring
  have hhalf : C (1 / 2 : ℝ) = 2 * C (1 / 4 : ℝ) := by
    rw [← map_ofNat (f := C) 2, ← map_mul]
    norm_num
  have hfour : (4 : ℝ[X]) * C (1 / 4 : ℝ) = 1 := by
    rw [← map_ofNat (f := C) 4, ← map_mul]
    norm_num
  rw [hC1, hC2, hC3, hhalf]
  linear_combination -(X ^ 2 - C (2 * α.re) * X + C (‖α‖ ^ 2)) * hfour

/-- For every complex number $\alpha$ outside the open unit disk ($\|\alpha\| \ge 1$), the real
quadratic $X^2 - 2(\mathrm{Re}\,\alpha) X + \|\alpha\|^2$ belongs to $\mathcal{B}_2(-1, 1)$. -/
theorem quadratic_mem_lorentzCone_two {α : ℂ} (hα : 1 ≤ ‖α‖) :
    (X ^ 2 - C (2 * α.re) * X + C (‖α‖ ^ 2) : ℝ[X]) ∈ lorentzCone 2 (-1) 1 := by
  let c : ℕ → ℝ := fun j ↦
    if j = 0 then ‖1 - α‖ ^ 2 / 4
    else if j = 1 then (‖α‖ ^ 2 - 1) / 2
    else ‖1 + α‖ ^ 2 / 4
  refine ⟨c, fun j _ ↦ ?_, ?_⟩
  · dsimp only [c]
    split_ifs
    · positivity
    · have hsq : 1 ≤ ‖α‖ ^ 2 := by nlinarith
      linarith
    · positivity
  · rw [quadratic_lorentz_identity α]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c,
       Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, map_one, map_neg,
      sub_neg_eq_add]
    ring

private lemma linear_mem_lorentzCone_one_or_neg {r : ℝ} (hr : 1 ≤ |r|) :
    (X - C r : ℝ[X]) ∈ lorentzCone 1 (-1) 1 ∨ -(X - C r : ℝ[X]) ∈ lorentzCone 1 (-1) 1 := by
  rcases le_abs.mp hr with hr1 | hr1
  · right
    have h1 : C ((r - 1) / 2) * (X - C (-1)) ∈ lorentzCone 1 (-1) 1 := by
      simpa using C_mul_pow_X_sub_C_mem_lorentzCone (d := 1) (a := -1) (b := 1)
        (by linarith : 0 ≤ (r - 1) / 2)
    have h2 : C ((r + 1) / 2) * (C 1 - X) ∈ lorentzCone 1 (-1) 1 := by
      simpa using C_mul_pow_C_sub_X_mem_lorentzCone (d := 1) (a := -1) (b := 1)
        (by linarith : 0 ≤ (r + 1) / 2)
    have hid : C ((r - 1) / 2) * (X - C (-1)) + C ((r + 1) / 2) * (C 1 - X) = -(X - C r) := by
      have : C ((r - 1) / 2) = C (1 / 2 : ℝ) * (C r - 1) := by
        simp only [← map_one (f := C), ← map_sub, ← map_mul]; congr 1; ring
      have : C ((r + 1) / 2) = C (1 / 2 : ℝ) * (C r + 1) := by
        simp only [← map_one (f := C), ← map_add, ← map_mul]; congr 1; ring
      have htwo : (2 : ℝ[X]) * C (1 / 2 : ℝ) = 1 := by
        rw [← map_ofNat (f := C) 2, ← map_mul]; norm_num
      simp only [‹C ((r - 1) / 2) = _›, ‹C ((r + 1) / 2) = _›, map_neg, map_one]
      linear_combination (C r - X) * htwo
    rw [← hid]
    exact add_mem_lorentzCone h1 h2
  · left
    have h1 : C ((1 - r) / 2) * (X - C (-1)) ∈ lorentzCone 1 (-1) 1 := by
      simpa using C_mul_pow_X_sub_C_mem_lorentzCone (d := 1) (a := -1) (b := 1)
        (by linarith : 0 ≤ (1 - r) / 2)
    have h2 : C ((-1 - r) / 2) * (C 1 - X) ∈ lorentzCone 1 (-1) 1 := by
      simpa using C_mul_pow_C_sub_X_mem_lorentzCone (d := 1) (a := -1) (b := 1)
        (by linarith : 0 ≤ (-1 - r) / 2)
    have hid : C ((1 - r) / 2) * (X - C (-1)) + C ((-1 - r) / 2) * (C 1 - X) = X - C r := by
      have : C ((1 - r) / 2) = C (1 / 2 : ℝ) * (1 - C r) := by
        simp only [← map_one (f := C), ← map_sub, ← map_mul]; congr 1; ring
      have : C ((-1 - r) / 2) = C (1 / 2 : ℝ) * (-1 - C r) := by
        simp only [← map_one (f := C), ← map_neg, ← map_sub, ← map_mul]; congr 1; ring
      have htwo : (2 : ℝ[X]) * C (1 / 2 : ℝ) = 1 := by
        rw [← map_ofNat (f := C) 2, ← map_mul]; norm_num
      simp only [‹C ((1 - r) / 2) = _›, ‹C ((-1 - r) / 2) = _›, map_neg, map_one]
      linear_combination (X - C r) * htwo
    rw [← hid]
    exact add_mem_lorentzCone h1 h2

private lemma mem_lorentzCone_natDegree_or_neg_mem {f : ℝ[X]}
    (hf_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z f ≠ 0) :
    f ∈ lorentzCone f.natDegree (-1) 1 ∨ -f ∈ lorentzCone f.natDegree (-1) 1 := by
  induction hn : (f.aroots ℂ).card using Nat.strong_induction_on generalizing f with
  | _ k ih =>
  rcases eq_or_ne f 0 with rfl | hf0
  · exact Or.inl zero_mem_lorentzCone
  by_cases hr : ∃ r : ℝ, f.IsRoot r
  · obtain ⟨r, hr⟩ := hr
    have hr_norm : 1 ≤ |r| := by
      by_contra hlt
      push Not at hlt
      refine hf_roots r (by simpa [Complex.norm_real] using hlt) ?_
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
      simp [hr.eq_zero]
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
    have hroots := aroots_mul (S := ℂ) hf0
    rw [aroots_X_sub_C] at hroots
    have hq_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z q ≠ 0 := fun z hz hqz ↦
      hf_roots z hz (by simp [hqz])
    have hdeg : ((X - C r) * q).natDegree = 1 + q.natDegree := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hq0, natDegree_X_sub_C]
    rw [hdeg]
    rcases linear_mem_lorentzCone_one_or_neg hr_norm with hlin | hlin <;>
      rcases ih _ (by simp [← hn, hroots]) hq_roots rfl with hq | hq
    · exact Or.inl (mul_mem_lorentzCone hlin hq)
    · right
      have hmul := mul_mem_lorentzCone hlin hq
      rwa [mul_neg] at hmul
    · right
      have hmul := mul_mem_lorentzCone hlin hq
      rwa [neg_mul] at hmul
    · left
      have hmul := mul_mem_lorentzCone hlin hq
      rwa [neg_mul_neg] at hmul
  by_cases hz : ∃ z : ℂ, aeval z f = 0
  · obtain ⟨z, hz⟩ := hz
    have him : z.im ≠ 0 := by
      intro him
      refine hr ⟨z.re, ?_⟩
      have hre : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      rw [← hre, ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      simpa using hz
    have hz_norm : 1 ≤ ‖z‖ := by
      by_contra hlt
      push Not at hlt
      exact hf_roots z hlt hz
    obtain ⟨q, rfl⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero f hz him
    set Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    have hQ0 : Q ≠ 0 := left_ne_zero_of_mul hf0
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
    have hQ_deg : Q.natDegree = 2 := by
      dsimp [Q]
      compute_degree!
    have hroots := aroots_mul (S := ℂ) hf0
    rw [aroots_quadratic_eq_conj_pair z] at hroots
    have hq_roots : ∀ w : ℂ, ‖w‖ < 1 → aeval w q ≠ 0 := fun w hw hqw ↦
      hf_roots w hw (by simp [hqw])
    have hdeg : (Q * q).natDegree = 2 + q.natDegree := by
      rw [natDegree_mul hQ0 hq0, hQ_deg]
    rw [hdeg]
    have hQ_mem : Q ∈ lorentzCone 2 (-1) 1 := quadratic_mem_lorentzCone_two hz_norm
    rcases ih _ (by simp [← hn, hroots]) hq_roots rfl with hq | hq
    · exact Or.inl (mul_mem_lorentzCone hQ_mem hq)
    · right
      simpa [mul_neg] using mul_mem_lorentzCone hQ_mem hq
  · have hdeg0 : f.natDegree = 0 := by
      by_contra hpos
      have hdeg_pos : 0 < (f.map (algebraMap ℝ ℂ)).degree := by
        rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective f]
        exact natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hpos)
      obtain ⟨z, hz_root⟩ := Complex.exists_root hdeg_pos
      refine hz ⟨z, ?_⟩
      rwa [IsRoot.def, eval_map, ← aeval_def] at hz_root
    rw [hdeg0]
    rw [eq_C_of_natDegree_eq_zero hdeg0]
    rcases le_total 0 (f.coeff 0) with hc0 | hc0
    · exact Or.inl (mem_lorentzCone_zero_iff.mpr ⟨f.coeff 0, hc0, rfl⟩)
    · right
      rw [← map_neg]
      exact mem_lorentzCone_zero_iff.mpr ⟨-f.coeff 0, neg_nonneg.mpr hc0, rfl⟩

/-- Every real polynomial of degree at most $n$ having no complex zeros in the open unit disk
satisfies either $f \in \mathcal{B}_n(-1, 1)$ or $-f \in \mathcal{B}_n(-1, 1)$. -/
theorem mem_lorentzCone_or_neg_mem {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z f ≠ 0) :
    f ∈ lorentzCone n (-1) 1 ∨ -f ∈ lorentzCone n (-1) 1 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  rcases mem_lorentzCone_natDegree_or_neg_mem hf_roots with hf | hf
  · exact Or.inl (lorentzCone_mono_degree hab hf_deg hf)
  · exact Or.inr (lorentzCone_mono_degree hab (by simpa using hf_deg) hf)

/-- Every polynomial in $\mathcal{P}_{n, 0}$ belongs to $\mathcal{B}_n(-1, 1)$ up to sign. -/
theorem mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree {n : ℕ} {f : ℝ[X]}
    (hf : f ∈ unitDiskZeroFree n) :
    f ∈ lorentzCone n (-1) 1 ∨ -f ∈ lorentzCone n (-1) 1 := by
  exact mem_lorentzCone_or_neg_mem (mem_unitDiskZeroFree_iff.mp hf).1
    (mem_unitDiskZeroFree_iff.mp hf).2

/-! ### Section 4: Endpoint and uniform-norm $L^q$ bounds with equality characterizations -/

/-- A continuous nonnegative real function on a nondegenerate closed interval $[a, b]$ whose
interval integral vanishes is identically zero on $[a, b]$. -/
theorem eq_zero_of_continuousOn_nonneg_integral_eq_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_nn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) : ∀ x ∈ Set.Icc a b, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hg_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousOn_iff.mp hg_cont x₀ hx₀ (g x₀ / 2) (half_pos hpos)
  let u := max a (x₀ - δ / 2)
  let v := min b (x₀ + δ / 2)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have hint_au : IntervalIntegrable g MeasureTheory.volume a u :=
    (hg_cont.mono (Set.Icc_subset_Icc_right (huv.le.trans hvb))).intervalIntegrable_of_Icc hau
  have hint_uv : IntervalIntegrable g MeasureTheory.volume u v :=
    (hg_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv.le
  have hint_vb : IntervalIntegrable g MeasureTheory.volume v b :=
    (hg_cont.mono (Set.Icc_subset_Icc_left (hau.trans huv.le))).intervalIntegrable_of_Icc hvb
  have hsplit :
      ∫ x in a..b, g x = (∫ x in a..u, g x) + (∫ x in u..v, g x) + ∫ x in v..b, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb,
      ← intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv]
  have h_au_nn : 0 ≤ ∫ x in a..u, g x :=
    intervalIntegral.integral_nonneg hau fun x hx ↦
      hg_nn x ⟨hx.1, hx.2.trans (huv.le.trans hvb)⟩
  have h_vb_nn : 0 ≤ ∫ x in v..b, g x :=
    intervalIntegral.integral_nonneg hvb fun x hx ↦
      hg_nn x ⟨(hau.trans huv.le).trans hx.1, hx.2⟩
  have h_uv_ge : (v - u) * (g x₀ / 2) ≤ ∫ x in u..v, g x := by
    have hconst : (v - u) * (g x₀ / 2) = ∫ _ in u..v, g x₀ / 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hint_uv fun y hy ↦ ?_
    have hy_Icc : y ∈ Set.Icc a b := ⟨hau.trans hy.1, hy.2.trans hvb⟩
    have hy_dist : dist y x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 ≤ u := le_max_right _ _
      have h2 : v ≤ x₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlt := hclose y hy_Icc hy_dist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have h_uv_pos : 0 < (v - u) * (g x₀ / 2) := mul_pos (sub_pos.mpr huv) (half_pos hpos)
  linarith

private lemma integral_rpow_eval_X_sub_C_pow {d : ℕ} {a b q : ℝ} (hab : a < b) (hq : 0 < q)
    {c : ℝ} (hc : 0 ≤ c) :
    (q * (d : ℝ) + 1) / (b - a) * (∫ x in a..b, ((C c * (X - C a) ^ d).eval x) ^ q) =
      (c * (b - a) ^ d) ^ q := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hqd_pos : 0 < q * (d : ℝ) + 1 := by positivity
  have hcongr :
      (∫ x in a..b, ((C c * (X - C a) ^ d).eval x) ^ q) =
        c ^ q * ∫ x in a..b, (x - a) ^ (q * (d : ℝ)) := by
    have heq : Set.EqOn (fun x ↦ ((C c * (X - C a) ^ d).eval x) ^ q)
        (fun x ↦ c ^ q * (x - a) ^ (q * (d : ℝ))) (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      rw [Real.mul_rpow hc (pow_nonneg hxa d), ← Real.rpow_natCast (x - a) d,
        ← Real.rpow_mul hxa, mul_comm (d : ℝ) q]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (q * (d : ℝ))) a, sub_self,
    integral_rpow (Or.inl (by linarith : -1 < q * (d : ℝ))),
    Real.zero_rpow hqd_pos.ne', sub_zero, Real.mul_rpow hc (pow_nonneg hba.le d),
    ← Real.rpow_natCast (b - a) d, ← Real.rpow_mul hba.le, mul_comm (d : ℝ) q,
    Real.rpow_add_one hba.ne' (q * (d : ℝ))]
  field_simp [hba.ne', hqd_pos.ne']

private lemma integral_rpow_eval_C_sub_X_pow {d : ℕ} {a b q : ℝ} (hab : a < b) (hq : 0 < q)
    {c : ℝ} (hc : 0 ≤ c) :
    (q * (d : ℝ) + 1) / (b - a) * (∫ x in a..b, ((C c * (C b - X) ^ d).eval x) ^ q) =
      (c * (b - a) ^ d) ^ q := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hqd_pos : 0 < q * (d : ℝ) + 1 := by positivity
  have hcongr :
      (∫ x in a..b, ((C c * (C b - X) ^ d).eval x) ^ q) =
        c ^ q * ∫ x in a..b, (b - x) ^ (q * (d : ℝ)) := by
    have heq : Set.EqOn (fun x ↦ ((C c * (C b - X) ^ d).eval x) ^ q)
        (fun x ↦ c ^ q * (b - x) ^ (q * (d : ℝ))) (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      rw [Real.mul_rpow hc (pow_nonneg hbx d), ← Real.rpow_natCast (b - x) d,
        ← Real.rpow_mul hbx, mul_comm (d : ℝ) q]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (q * (d : ℝ))) b, sub_self,
    integral_rpow (Or.inl (by linarith : -1 < q * (d : ℝ))),
    Real.zero_rpow hqd_pos.ne', sub_zero, Real.mul_rpow hc (pow_nonneg hba.le d),
    ← Real.rpow_natCast (b - a) d, ← Real.rpow_mul hba.le, mul_comm (d : ℝ) q,
    Real.rpow_add_one hba.ne' (q * (d : ℝ))]
  field_simp [hba.ne', hqd_pos.ne']

private lemma eval_right_eq_lead_term {d : ℕ} {a b : ℝ} (c : ℕ → ℝ) :
    (∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)).eval b =
      c 0 * (b - a) ^ d := by
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp [zero_pow hj0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h0

private lemma eval_left_eq_last_term {d : ℕ} {a b : ℝ} (c : ℕ → ℝ) :
    (∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)).eval a =
      c d * (b - a) ^ d := by
  rw [eval_finsetSum, Finset.sum_eq_single d]
  · simp
  · intro j hj hjd
    have hj_lt : j < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjd
    have hsub_ne : d - j ≠ 0 := Nat.sub_ne_zero_of_lt hj_lt
    simp [zero_pow hsub_ne]
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

private lemma single_term_eval_le_sum {d k : ℕ} (hk : k ≤ d) {a b : ℝ} {c : ℕ → ℝ}
    (hc : ∀ j ≤ d, 0 ≤ c j) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (C (c k) * (C b - X) ^ k * (X - C a) ^ (d - k)).eval x ≤
      (∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)).eval x := by
  rw [eval_finsetSum]
  refine Finset.single_le_sum
    (f := fun j ↦ (C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)).eval x)
    (fun j hj ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  exact mul_nonneg (mul_nonneg (hc j hj') (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (pow_nonneg (sub_nonneg.mpr hx.1) _)

private lemma continuous_rpow_eval (f : ℝ[X]) {q : ℝ} (hq : 0 < q) :
    Continuous fun x : ℝ ↦ (f.eval x) ^ q :=
  (Real.continuous_rpow_const hq.le).comp f.continuous

/-- For every polynomial $f \in \mathcal{B}_d(a, b)$ on $a < b$ and every exponent $q > 0$,
$(\max(f(a), f(b)))^q \le \frac{qd + 1}{b - a} \int_a^b f(x)^q \, dx$. -/
theorem rpow_max_eval_le_integral_of_mem_lorentzCone {d : ℕ} {a b q : ℝ} (hab : a < b)
    (hq : 0 < q) {f : ℝ[X]} (hf : f ∈ lorentzCone d a b) :
    (max (f.eval a) (f.eval b)) ^ q ≤
      (q * (d : ℝ) + 1) / (b - a) * ∫ x in a..b, (f.eval x) ^ q := by
  rcases hf with ⟨c, hc, rfl⟩
  set P : ℝ[X] := ∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)
  have hba_pos : 0 < (q * (d : ℝ) + 1) / (b - a) :=
    div_pos (by positivity) (sub_pos.mpr hab)
  have hintP : IntervalIntegrable (fun x ↦ (P.eval x) ^ q) MeasureTheory.volume a b :=
    (continuous_rpow_eval P hq).intervalIntegrable a b
  have hright : (P.eval b) ^ q ≤ (q * (d : ℝ) + 1) / (b - a) * ∫ x in a..b, (P.eval x) ^ q := by
    rw [eval_right_eq_lead_term c, ← integral_rpow_eval_X_sub_C_pow hab hq (hc 0 (Nat.zero_le d))]
    refine mul_le_mul_of_nonneg_left ?_ hba_pos.le
    refine intervalIntegral.integral_mono_on hab.le
      ((continuous_rpow_eval _ hq).intervalIntegrable a b) hintP fun x hx ↦ ?_
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have h0_nn : 0 ≤ c 0 * (x - a) ^ d := mul_nonneg (hc 0 (Nat.zero_le d)) (pow_nonneg hxa d)
    have hle : (C (c 0) * (X - C a) ^ d).eval x ≤ P.eval x := by
      simpa using single_term_eval_le_sum (Nat.zero_le d) hc hx
    exact Real.rpow_le_rpow (by simpa using h0_nn) hle hq.le
  have hleft : (P.eval a) ^ q ≤ (q * (d : ℝ) + 1) / (b - a) * ∫ x in a..b, (P.eval x) ^ q := by
    rw [eval_left_eq_last_term c, ← integral_rpow_eval_C_sub_X_pow hab hq (hc d le_rfl)]
    refine mul_le_mul_of_nonneg_left ?_ hba_pos.le
    refine intervalIntegral.integral_mono_on hab.le
      ((continuous_rpow_eval _ hq).intervalIntegrable a b) hintP fun x hx ↦ ?_
    have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hd_nn : 0 ≤ c d * (b - x) ^ d := mul_nonneg (hc d le_rfl) (pow_nonneg hbx d)
    have hle : (C (c d) * (C b - X) ^ d).eval x ≤ P.eval x := by
      simpa using single_term_eval_le_sum (le_refl d) hc hx
    exact Real.rpow_le_rpow (by simpa using hd_nn) hle hq.le
  rcases le_total (P.eval a) (P.eval b) with hab_eval | hab_eval
  · rwa [max_eq_right hab_eval]
  · rwa [max_eq_left hab_eval]

/-- For $f \in \mathcal{B}_d(a, b)$ on $a < b$ and $q > 0$, equality holds in the right-endpoint
$L^q$ estimate $f(b)^q = \frac{qd + 1}{b - a} \int_a^b f(x)^q \, dx$ if and only if
$f = c (X - a)^d$ for some $c \ge 0$. -/
theorem rpow_eval_right_eq_integral_iff_of_mem_lorentzCone {d : ℕ} {a b q : ℝ} (hab : a < b)
    (hq : 0 < q) {f : ℝ[X]} (hf : f ∈ lorentzCone d a b) :
    (f.eval b) ^ q = (q * (d : ℝ) + 1) / (b - a) * (∫ x in a..b, (f.eval x) ^ q) ↔
      ∃ c ≥ 0, f = C c * (X - C a) ^ d := by
  constructor
  · intro heq
    rcases hf with ⟨c, hc, rfl⟩
    set P : ℝ[X] := ∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)
    set g₀ : ℝ[X] := C (c 0) * (X - C a) ^ d
    have hc0 : 0 ≤ c 0 := hc 0 (Nat.zero_le d)
    refine ⟨c 0, hc0, ?_⟩
    have hk_pos : 0 < (q * (d : ℝ) + 1) / (b - a) :=
      div_pos (by positivity) (sub_pos.mpr hab)
    have hg₀_int := integral_rpow_eval_X_sub_C_pow (d := d) hab hq hc0
    rw [← eval_right_eq_lead_term c] at hg₀_int
    have hint_eq : (∫ x in a..b, (P.eval x) ^ q) = ∫ x in a..b, (g₀.eval x) ^ q :=
      mul_left_cancel₀ hk_pos.ne' (heq.symm.trans hg₀_int.symm)
    have hintP : IntervalIntegrable (fun x ↦ (P.eval x) ^ q) MeasureTheory.volume a b :=
      (continuous_rpow_eval P hq).intervalIntegrable a b
    have hintg : IntervalIntegrable (fun x ↦ (g₀.eval x) ^ q) MeasureTheory.volume a b :=
      (continuous_rpow_eval g₀ hq).intervalIntegrable a b
    have hdiff_int : ∫ x in a..b, ((P.eval x) ^ q - (g₀.eval x) ^ q) = 0 := by
      rw [intervalIntegral.integral_sub hintP hintg, hint_eq, sub_self]
    have hle_on : ∀ x ∈ Set.Icc a b, 0 ≤ g₀.eval x ∧ g₀.eval x ≤ P.eval x := by
      intro x hx
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
      refine ⟨by simp [g₀, mul_nonneg hc0 (pow_nonneg hxa d)], ?_⟩
      simpa [g₀] using single_term_eval_le_sum (Nat.zero_le d) hc hx
    have hzero := eq_zero_of_continuousOn_nonneg_integral_eq_zero hab
      (((continuous_rpow_eval P hq).sub (continuous_rpow_eval g₀ hq)).continuousOn)
      (fun x hx ↦ sub_nonneg.mpr (Real.rpow_le_rpow (hle_on x hx).1 (hle_on x hx).2 hq.le))
      hdiff_int
    refine P.eq_of_infinite_eval_eq g₀ ((Set.Icc_infinite hab).mono fun x hx ↦ ?_)
    have hrpow_eq : (P.eval x) ^ q = (g₀.eval x) ^ q := sub_eq_zero.mp (hzero x hx)
    have hP_nn : 0 ≤ P.eval x := (hle_on x hx).1.trans (hle_on x hx).2
    have hg_nn : 0 ≤ g₀.eval x := (hle_on x hx).1
    calc
      P.eval x = ((P.eval x) ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv hP_nn hq.ne').symm
      _ = ((g₀.eval x) ^ q) ^ q⁻¹ := by rw [hrpow_eq]
      _ = g₀.eval x := Real.rpow_rpow_inv hg_nn hq.ne'
  · rintro ⟨c, hc, rfl⟩
    have heval : (C c * (X - C a) ^ d).eval b = c * (b - a) ^ d := by simp
    rw [heval, integral_rpow_eval_X_sub_C_pow hab hq hc]

/-- For $f \in \mathcal{B}_d(a, b)$ on $a < b$ and $q > 0$, equality holds in the left-endpoint
$L^q$ estimate $f(a)^q = \frac{qd + 1}{b - a} \int_a^b f(x)^q \, dx$ if and only if
$f = c (b - X)^d$ for some $c \ge 0$. -/
theorem rpow_eval_left_eq_integral_iff_of_mem_lorentzCone {d : ℕ} {a b q : ℝ} (hab : a < b)
    (hq : 0 < q) {f : ℝ[X]} (hf : f ∈ lorentzCone d a b) :
    (f.eval a) ^ q = (q * (d : ℝ) + 1) / (b - a) * (∫ x in a..b, (f.eval x) ^ q) ↔
      ∃ c ≥ 0, f = C c * (C b - X) ^ d := by
  constructor
  · intro heq
    rcases hf with ⟨c, hc, rfl⟩
    set P : ℝ[X] := ∑ j ∈ Finset.range (d + 1), C (c j) * (C b - X) ^ j * (X - C a) ^ (d - j)
    set gd : ℝ[X] := C (c d) * (C b - X) ^ d
    have hcd : 0 ≤ c d := hc d le_rfl
    refine ⟨c d, hcd, ?_⟩
    have hk_pos : 0 < (q * (d : ℝ) + 1) / (b - a) :=
      div_pos (by positivity) (sub_pos.mpr hab)
    have hgd_int := integral_rpow_eval_C_sub_X_pow (d := d) hab hq hcd
    rw [← eval_left_eq_last_term c] at hgd_int
    have hint_eq : (∫ x in a..b, (P.eval x) ^ q) = ∫ x in a..b, (gd.eval x) ^ q :=
      mul_left_cancel₀ hk_pos.ne' (heq.symm.trans hgd_int.symm)
    have hintP : IntervalIntegrable (fun x ↦ (P.eval x) ^ q) MeasureTheory.volume a b :=
      (continuous_rpow_eval P hq).intervalIntegrable a b
    have hintg : IntervalIntegrable (fun x ↦ (gd.eval x) ^ q) MeasureTheory.volume a b :=
      (continuous_rpow_eval gd hq).intervalIntegrable a b
    have hdiff_int : ∫ x in a..b, ((P.eval x) ^ q - (gd.eval x) ^ q) = 0 := by
      rw [intervalIntegral.integral_sub hintP hintg, hint_eq, sub_self]
    have hle_on : ∀ x ∈ Set.Icc a b, 0 ≤ gd.eval x ∧ gd.eval x ≤ P.eval x := by
      intro x hx
      have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
      refine ⟨by simp [gd, mul_nonneg hcd (pow_nonneg hbx d)], ?_⟩
      simpa [gd] using single_term_eval_le_sum (le_refl d) hc hx
    have hzero := eq_zero_of_continuousOn_nonneg_integral_eq_zero hab
      (((continuous_rpow_eval P hq).sub (continuous_rpow_eval gd hq)).continuousOn)
      (fun x hx ↦ sub_nonneg.mpr (Real.rpow_le_rpow (hle_on x hx).1 (hle_on x hx).2 hq.le))
      hdiff_int
    refine P.eq_of_infinite_eval_eq gd ((Set.Icc_infinite hab).mono fun x hx ↦ ?_)
    have hrpow_eq : (P.eval x) ^ q = (gd.eval x) ^ q := sub_eq_zero.mp (hzero x hx)
    have hP_nn : 0 ≤ P.eval x := (hle_on x hx).1.trans (hle_on x hx).2
    have hg_nn : 0 ≤ gd.eval x := (hle_on x hx).1
    calc
      P.eval x = ((P.eval x) ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv hP_nn hq.ne').symm
      _ = ((gd.eval x) ^ q) ^ q⁻¹ := by rw [hrpow_eq]
      _ = gd.eval x := Real.rpow_rpow_inv hg_nn hq.ne'
  · rintro ⟨c, hc, rfl⟩
    have heval : (C c * (C b - X) ^ d).eval a = c * (b - a) ^ d := by simp
    rw [heval, integral_rpow_eval_C_sub_X_pow hab hq hc]

private lemma exists_mem_Icc_eval_eq_sSup_abs {d : ℕ} {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    ∃ y ∈ Set.Icc (-1 : ℝ) 1,
      f.eval y = sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1) := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hcomp : IsCompact ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1) :=
    isCompact_Icc.image f.continuous.abs
  obtain ⟨y, hy_mem, hy_eq⟩ := hcomp.sSup_mem (hne.image _)
  dsimp only at hy_eq
  rw [abs_of_nonneg (eval_nonneg_of_mem_lorentzCone hf hy_mem)] at hy_eq
  exact ⟨y, hy_mem, hy_eq⟩

/-- For every polynomial $f \in \mathcal{B}_d(-1, 1)$ and every exponent $q > 0$,
$\left(\sup_{x \in [-1, 1]} |f(x)|\right)^q \le \frac{qd + 1}{2} \int_{-1}^1 f(x)^q \, dx$. -/
theorem rpow_sSup_abs_eval_le_integral_of_mem_lorentzCone {d : ℕ} {q : ℝ} (hq : 0 < q)
    {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    (sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1)) ^ q ≤
      (q * (d : ℝ) + 1) / 2 * ∫ x in (-1 : ℝ)..1, (f.eval x) ^ q := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_Icc_eval_eq_sSup_abs hf
  rw [← hy_eq]
  have hy_nn : 0 ≤ f.eval y := eval_nonneg_of_mem_lorentzCone hf hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
  · have hmax := rpow_max_eval_le_integral_of_mem_lorentzCone (by norm_num : (-1 : ℝ) < 1) hq hf
    have hle : (f.eval (-1)) ^ q ≤ (max (f.eval (-1)) (f.eval 1)) ^ q :=
      Real.rpow_le_rpow hy_nn (le_max_left _ _) hq.le
    have h11 : (1 : ℝ) - -1 = 2 := by norm_num
    rw [h11] at hmax
    exact hle.trans hmax
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · have hmax := rpow_max_eval_le_integral_of_mem_lorentzCone (by norm_num : (-1 : ℝ) < 1) hq hf
    have hle : (f.eval 1) ^ q ≤ (max (f.eval (-1)) (f.eval 1)) ^ q :=
      Real.rpow_le_rpow hy_nn (le_max_right _ _) hq.le
    have h11 : (1 : ℝ) - -1 = 2 := by norm_num
    rw [h11] at hmax
    exact hle.trans hmax
  · have hf_left : f ∈ lorentzCone d (-1) y :=
      lorentzCone_subset_lorentzCone le_rfl hy_gt hy.2 hf
    have hf_right : f ∈ lorentzCone d y 1 :=
      lorentzCone_subset_lorentzCone hy.1 hy_lt le_rfl hf
    have hL0 := rpow_max_eval_le_integral_of_mem_lorentzCone hy_gt hq hf_left
    have hR0 := rpow_max_eval_le_integral_of_mem_lorentzCone hy_lt hq hf_right
    have hL1 : (f.eval y) ^ q ≤
        (q * (d : ℝ) + 1) / (y - -1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q :=
      (Real.rpow_le_rpow hy_nn (le_max_right _ _) hq.le).trans hL0
    have hR1 : (f.eval y) ^ q ≤
        (q * (d : ℝ) + 1) / (1 - y) * ∫ x in y..1, (f.eval x) ^ q :=
      (Real.rpow_le_rpow hy_nn (le_max_left _ _) hq.le).trans hR0
    have hL : (y + 1) * (f.eval y) ^ q ≤
        (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q := by
      have hy1 : 0 < y - -1 := sub_pos.mpr hy_gt
      have hmul := mul_le_mul_of_nonneg_left hL1 hy1.le
      have hrhs : (y - -1) * ((q * (d : ℝ) + 1) / (y - -1) *
          ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q) =
          (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q := by
        field_simp [hy1.ne']
      linarith
    have hR : (1 - y) * (f.eval y) ^ q ≤
        (q * (d : ℝ) + 1) * ∫ x in y..1, (f.eval x) ^ q := by
      have hy2 : 0 < 1 - y := sub_pos.mpr hy_lt
      have hmul := mul_le_mul_of_nonneg_left hR1 hy2.le
      have hrhs : (1 - y) * ((q * (d : ℝ) + 1) / (1 - y) *
          ∫ x in y..1, (f.eval x) ^ q) =
          (q * (d : ℝ) + 1) * ∫ x in y..1, (f.eval x) ^ q := by
        field_simp [hy2.ne']
      linarith
    have hsplit : (q * (d : ℝ) + 1) * (∫ x in (-1 : ℝ)..y, (f.eval x) ^ q) +
        (q * (d : ℝ) + 1) * (∫ x in y..1, (f.eval x) ^ q) =
        (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, (f.eval x) ^ q := by
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
        ((continuous_rpow_eval f hq).intervalIntegrable (-1) y)
        ((continuous_rpow_eval f hq).intervalIntegrable y 1)]
    linarith

/-- For $f \in \mathcal{B}_d(-1, 1)$ and $q > 0$, equality holds in
$\left(\sup_{x \in [-1, 1]} |f(x)|\right)^q = \frac{qd + 1}{2} \int_{-1}^1 f(x)^q \, dx$
if and only if $f = c (X + 1)^d$ or $f = c (1 - X)^d$ for some $c \ge 0$. -/
theorem rpow_sSup_abs_eval_eq_integral_iff_of_mem_lorentzCone {d : ℕ} {q : ℝ} (hq : 0 < q)
    {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    (sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1)) ^ q =
      (q * (d : ℝ) + 1) / 2 * (∫ x in (-1 : ℝ)..1, (f.eval x) ^ q) ↔
      ∃ c ≥ 0, f = C c * (X + 1) ^ d ∨ f = C c * (1 - X) ^ d := by
  have h11 : (1 : ℝ) - -1 = 2 := by norm_num
  constructor
  · intro heq
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_Icc_eval_eq_sSup_abs hf
    rw [← hy_eq] at heq
    have hy_nn : 0 ≤ f.eval y := eval_nonneg_of_mem_lorentzCone hf hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · have heq' : (f.eval (-1)) ^ q =
          (q * (d : ℝ) + 1) / (1 - -1) * ∫ x in (-1 : ℝ)..1, (f.eval x) ^ q := by
        rwa [h11]
      obtain ⟨c, hc, hfc⟩ :=
        (rpow_eval_left_eq_integral_iff_of_mem_lorentzCone (by norm_num : (-1 : ℝ) < 1) hq hf).mp
          heq'
      refine ⟨c, hc, Or.inr ?_⟩
      simpa using hfc
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · have heq' : (f.eval 1) ^ q =
          (q * (d : ℝ) + 1) / (1 - -1) * ∫ x in (-1 : ℝ)..1, (f.eval x) ^ q := by
        rwa [h11]
      obtain ⟨c, hc, hfc⟩ :=
        (rpow_eval_right_eq_integral_iff_of_mem_lorentzCone (by norm_num : (-1 : ℝ) < 1) hq hf).mp
          heq'
      refine ⟨c, hc, Or.inl ?_⟩
      simpa [sub_neg_eq_add] using hfc
    · have hf_left : f ∈ lorentzCone d (-1) y :=
        lorentzCone_subset_lorentzCone le_rfl hy_gt hy.2 hf
      have hf_right : f ∈ lorentzCone d y 1 :=
        lorentzCone_subset_lorentzCone hy.1 hy_lt le_rfl hf
      have hL1 : (f.eval y) ^ q ≤
          (q * (d : ℝ) + 1) / (y - -1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q :=
        (Real.rpow_le_rpow hy_nn (le_max_right _ _) hq.le).trans
          (rpow_max_eval_le_integral_of_mem_lorentzCone hy_gt hq hf_left)
      have hR1 : (f.eval y) ^ q ≤
          (q * (d : ℝ) + 1) / (1 - y) * ∫ x in y..1, (f.eval x) ^ q :=
        (Real.rpow_le_rpow hy_nn (le_max_left _ _) hq.le).trans
          (rpow_max_eval_le_integral_of_mem_lorentzCone hy_lt hq hf_right)
      have hy1 : 0 < y - -1 := sub_pos.mpr hy_gt
      have hy2 : 0 < 1 - y := sub_pos.mpr hy_lt
      have hL : (y + 1) * (f.eval y) ^ q ≤
          (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q := by
        have hmul := mul_le_mul_of_nonneg_left hL1 hy1.le
        have hrhs : (y - -1) * ((q * (d : ℝ) + 1) / (y - -1) *
            ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q) =
            (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q := by
          field_simp [hy1.ne']
        linarith
      have hR : (1 - y) * (f.eval y) ^ q ≤
          (q * (d : ℝ) + 1) * ∫ x in y..1, (f.eval x) ^ q := by
        have hmul := mul_le_mul_of_nonneg_left hR1 hy2.le
        have hrhs : (1 - y) * ((q * (d : ℝ) + 1) / (1 - y) *
            ∫ x in y..1, (f.eval x) ^ q) =
            (q * (d : ℝ) + 1) * ∫ x in y..1, (f.eval x) ^ q := by
          field_simp [hy2.ne']
        linarith
      have hsplit : (q * (d : ℝ) + 1) * (∫ x in (-1 : ℝ)..y, (f.eval x) ^ q) +
          (q * (d : ℝ) + 1) * (∫ x in y..1, (f.eval x) ^ q) =
          (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, (f.eval x) ^ q := by
        rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
          ((continuous_rpow_eval f hq).intervalIntegrable (-1) y)
          ((continuous_rpow_eval f hq).intervalIntegrable y 1)]
      have hL_eq : (y - -1) * (f.eval y) ^ q =
          (q * (d : ℝ) + 1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q := by linarith
      have hL1_eq : (f.eval y) ^ q =
          (q * (d : ℝ) + 1) / (y - -1) * ∫ x in (-1 : ℝ)..y, (f.eval x) ^ q := by
        field_simp [hy1.ne']
        linarith
      obtain ⟨c, hc, hfc⟩ :=
        (rpow_eval_right_eq_integral_iff_of_mem_lorentzCone hy_gt hq hf_left).mp hL1_eq
      refine ⟨c, hc, Or.inl ?_⟩
      simpa [sub_neg_eq_add] using hfc
  · rintro ⟨c, hc, rfl | rfl⟩
    · have hsSup : sSup ((fun x : ℝ ↦ |(C c * (X + 1) ^ d).eval x|) '' Set.Icc (-1) 1) =
          (C c * (X + 1) ^ d).eval 1 := by
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
          ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_ fun w hw ↦ ?_
        · rintro _ ⟨x, hx, rfl⟩
          have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
          have hx2 : x + 1 ≤ 1 + 1 := by linarith [hx.2]
          simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one,
            abs_of_nonneg (mul_nonneg hc (pow_nonneg hx1 d))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx1 hx2 d) hc
        · refine ⟨|(C c * (X + 1) ^ d).eval 1|, ⟨1, by norm_num, rfl⟩, ?_⟩
          have hnn : 0 ≤ (C c * (X + 1) ^ d).eval 1 := by
            simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
            positivity
          rwa [abs_of_nonneg hnn]
      rw [hsSup]
      have hform : (C c * (X + 1) ^ d : ℝ[X]) = C c * (X - C (-1)) ^ d := by
        simp [sub_neg_eq_add]
      have hrhs :=
        (rpow_eval_right_eq_integral_iff_of_mem_lorentzCone (by norm_num : (-1 : ℝ) < 1) hq hf).mpr
          ⟨c, hc, hform⟩
      rwa [h11] at hrhs
    · have hsSup : sSup ((fun x : ℝ ↦ |(C c * (1 - X) ^ d).eval x|) '' Set.Icc (-1) 1) =
          (C c * (1 - X) ^ d).eval (-1) := by
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
          ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_ fun w hw ↦ ?_
        · rintro _ ⟨x, hx, rfl⟩
          have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
          have hx2 : 1 - x ≤ 1 - -1 := by linarith [hx.1]
          simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X,
            abs_of_nonneg (mul_nonneg hc (pow_nonneg hx1 d))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx1 hx2 d) hc
        · refine ⟨|(C c * (1 - X) ^ d).eval (-1)|, ⟨-1, by norm_num, rfl⟩, ?_⟩
          have hnn : 0 ≤ (C c * (1 - X) ^ d).eval (-1) := by
            simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
            positivity
          rwa [abs_of_nonneg hnn]
      rw [hsSup]
      have hform : (C c * (1 - X) ^ d : ℝ[X]) = C c * (C 1 - X) ^ d := by simp
      have hrhs :=
        (rpow_eval_left_eq_integral_iff_of_mem_lorentzCone (by norm_num : (-1 : ℝ) < 1) hq hf).mpr
          ⟨c, hc, hform⟩
      rwa [h11] at hrhs

end Papers.arxiv_1406_2843

end
