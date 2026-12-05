module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Felipe Gonçalves Fonseca, "Graded
   polynomial identities and central polynomials of matrices over an infinite integral domain",
   arXiv:1403.4201, https://arxiv.org/abs/1403.4201, DOI:
   https://doi.org/10.1007/s12215-014-0174-6. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1403_4201.MainResult
public import Papers.arxiv_1403_4201.ZpCentralBasic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 8 (Part 2): $\mathbb{Z}_p$-Graded Central Polynomials of $M_p(K)$ (`arXiv:1403.4201v1`)

This module formalizes the second part of Section 8 (`main.tex:1066-1324`) of Luís Felipe
Gonçalves Fonseca, *Graded polynomial identities and central polynomials of matrices over an
infinite integral domain* (`arXiv:1403.4201v1`):

1. **Lemma 8.7 (`\label{felipe16.5}`, `main.tex:1066-1094`)**:
   Commutation and fusing congruences $(u v)^p \equiv v^p u^p \equiv u^p v^p \pmod{
   T_{\mathbb{Z}_p}(M_p(K))}$ (`mul_pow_prime_sub_pow_prime_mul_mem_gradedTIdeal`,
   `pow_prime_mul_sub_mul_pow_prime_mem_gradedTIdeal`).
2. **Lemma 8.10 (`\label{luis2}`, `main.tex:1131-1137`)**:
   Reduction of products $\prod_{i=1}^m z_i^{2 k_i}$ ($z_i \in K\langle X \rangle_1$, $k_i > 0$)
   modulo $T_{\mathbb{Z}_2}(M_2(K))$ to `zpSpaceV1 K X 2`.
3. **Lemma 8.11 (`\label{luis3}`, `main.tex:1139-1146`)**:
   Reduction of products $\prod_{j=1}^m x_j^{p k_j}$ ($x_j \in K\langle X \rangle_i$, $i \neq 0$,
   $p > 2$, $k_j > 0$) modulo $T_{\mathbb{Z}_p}(M_p(K))$ to `zpSpaceV1 K X p`.
4. **Lemma 8.12 (`\label{felipe22}`, `main.tex:1148-1197`)**:
   Reduction of every $\mathbb{Z}_p$-graded central monomial $w \neq 1$ modulo
   $T_{\mathbb{Z}_p}(M_p(K))$ to `zpSpaceV1 K X p`.

(Lemma 8.13 and the Theorem 8.14 generators/disproof are
formalized in `ZpCentralDiagonal.lean`, and repaired Theorem 8.14 is proved in
`ZpCentralTheorem.lean`.)
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Lemma 8.7 and $p$-th power fusing congruences -/

section Lemma87AndFusing

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma additive_ofMul_ofAdd_ne_zero {p : ℕ} {d : ZMod p} (hd : d ≠ 0) :
    Additive.ofMul (Multiplicative.ofAdd d) ≠ 0 := fun h ↦
  hd (Multiplicative.toAdd.injective (Additive.toMul.injective h))

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → (β →₀ M)) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp

private lemma eq_zero_of_isEmpty_of_mem_gradedGrading_ne_zero {K X : Type*} [CommRing K] {p : ℕ}
    (hX : ¬ Nonempty X) {d : ZMod p} (hd : d ≠ 0)
    {u : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d))) :
    u = 0 := by
  apply FreeAlgebra.ext
  intro w
  rw [wordCoeff_zero]
  cases h : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext h
    rw [hw1, ← evalZeroAlgHom_eq_wordCoeff_one]
    exact evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero
      (additive_ofMul_ofAdd_ne_zero hd) hu
  | cons q _ => exact absurd ⟨q.1⟩ hX

private lemma wordToPoly_pow {R X : Type*} [CommSemiring R] (w : FreeMonoid X) (k : ℕ) :
    wordToPoly R (w ^ k) = (wordToPoly R w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, wordToPoly_mul, ih, pow_succ]

private lemma zmodTwo_ne_zero_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

private lemma exists_augmentedGradedEndo_of_fin {K X : Type*} [CommRing K] {p m : ℕ}
    (q : Fin m → X × Multiplicative (ZMod p)) (hq : Function.Injective q)
    (u : Fin m → FreeAlgebra K (X × Multiplicative (ZMod p)))
    (hu_deg : ∀ i, u i ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (q i).2))
    (hu_zero : ∀ i, evalZeroAlgHom K (u i) = 0) :
    ∃ φ : FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p)) →ₐᵍ[K]
        FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p)),
      IsAugmentedGradedEndo φ ∧ ∀ i, φ (FreeAlgebra.ι K (q i)) = u i := by
  classical
  let v : X × Multiplicative (ZMod p) → FreeAlgebra K (X × Multiplicative (ZMod p)) :=
    fun r ↦ if h : ∃ i : Fin m, q i = r then u h.choose else FreeAlgebra.ι K r
  have hv : IsGradedValuation (FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))) v := by
    intro x g; dsimp [v]; split_ifs with h
    · convert hu_deg h.choose
      exact (congr_arg Prod.snd h.choose_spec).symm
    · exact FreeAlgebra.ι_mem_gradedGrading x g
  let φ := FreeAlgebra.liftGradedAlgHom
    (FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))) v hv
  refine ⟨φ, ?_, fun i ↦ ?_⟩
  · rw [isAugmentedGradedEndo_iff]; intro r
    change evalZeroAlgHom K (FreeAlgebra.lift K v (FreeAlgebra.ι K r)) = 0
    rw [FreeAlgebra.lift_ι_apply]; dsimp [v]; split_ifs with h
    · exact hu_zero h.choose
    · exact evalZeroAlgHom_ι r
  · change FreeAlgebra.lift K v (FreeAlgebra.ι K (q i)) = u i
    rw [FreeAlgebra.lift_ι_apply]; dsimp [v]
    have hex : ∃ j : Fin m, q j = q i := ⟨i, rfl⟩
    rw [dite_eq_left hex, hq hex.choose_spec]

private lemma zmod_mul_add_bijective {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    (c : ZMod p) : Function.Bijective (fun t : Fin p ↦ c + (t.1 : ZMod p) * d) := by
  have hinj : Function.Injective (fun t : Fin p ↦ c + (t.1 : ZMod p) * d) := by
    intro t₁ t₂ ht
    have hmul : ((t₁.1 : ZMod p) - (t₂.1 : ZMod p)) * d = 0 := by
      rw [sub_mul, sub_eq_zero]; exact add_left_cancel ht
    exact (fin_eq_iff_natCast_zmod_eq t₁ t₂).mpr
      (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd))
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [ZMod.card]⟩

private lemma matrix_pow_prime_diag {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {d : ZMod p} (hd : d ≠ 0) {M : Matrix (Fin p) (Fin p) K}
    (hM : M ∈ zmodCanonicalGrading K K p (Additive.ofMul (Multiplicative.ofAdd d))) :
    (∀ i j : Fin p, i ≠ j → (M ^ p) i j = 0) ∧
      ∀ a : Fin p, (M ^ p) a a = ∏ z : ZMod p, M (zmodFin z) (zmodFin (z + d)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let l : List (Matrix (Fin p) (Fin p) K × ZMod p) := List.replicate p (M, d)
  have hl : ∀ q ∈ l, q.1 ∈ zmodCanonicalGrading K K p
      (Additive.ofMul (Multiplicative.ofAdd q.2)) := by
    rintro q hq; rcases List.mem_replicate.mp hq with ⟨_, rfl⟩; exact hM
  have hpow : M ^ p = (l.map Prod.fst).prod := by simp [l, List.map_replicate, List.prod_replicate]
  have hsum : (l.map Prod.snd).sum = 0 := by simp [l, List.map_replicate, List.sum_replicate]
  refine ⟨fun i j hij ↦ ?_, fun a ↦ ?_⟩
  · have hzij : (j.1 : ZMod p) ≠ (i.1 : ZMod p) := fun h ↦
      hij ((fin_eq_iff_natCast_zmod_eq i j).mpr h.symm)
    rw [hpow, zmodCanonicalGrading_list_prod_apply l hl i j, hsum, add_zero, ite_eq_right hzij]
  · rw [hpow, zmodCanonicalGrading_list_prod_apply l hl a a, hsum, add_zero, ite_eq_left rfl]
    let φ : Fin p → ZMod p := fun r ↦ (a.1 : ZMod p) + (r.1 : ZMod p) * d
    calc
      (∏ r : Fin l.length,
          (l.get r).1
            (zmodFin ((a.1 : ZMod p) + ((l.take r.1).map Prod.snd).sum))
            (zmodFin ((a.1 : ZMod p) + ((l.take (r.1 + 1)).map Prod.snd).sum))) =
        ∏ r : Fin p, M (zmodFin (φ r)) (zmodFin (φ r + d)) := by
          refine Fintype.prod_equiv (finCongr List.length_replicate) _ _ fun r ↦ ?_
          have hr_lt : r.1 < p := Nat.lt_of_lt_of_eq r.2 List.length_replicate
          have htake1 : ((l.take r.1).map Prod.snd).sum = (r.1 : ZMod p) * d := by
            simp [l, List.take_replicate, Nat.min_eq_left hr_lt.le, List.map_replicate,
              List.sum_replicate]
          have htake2 : ((l.take (r.1 + 1)).map Prod.snd).sum = (r.1 : ZMod p) * d + d := by
            simp [l, List.take_replicate, Nat.min_eq_left hr_lt, List.map_replicate,
              List.sum_replicate]
            ring
          rw [show (l.get r).1 = M by simp [l], htake1, htake2]
          exact congr_arg₂ M (congr_arg zmodFin rfl) (congr_arg zmodFin (by dsimp [φ]; ring))
      _ = ∏ z : ZMod p, M (zmodFin z) (zmodFin (z + d)) :=
        Fintype.prod_equiv (Equiv.ofBijective φ (zmod_mul_add_bijective hd (a.1 : ZMod p))) _ _
          fun _ ↦ rfl

private lemma matrix_mul_apply_zmodCanonicalGrading {K : Type*} [CommRing K] {n : ℕ} [NeZero n]
    {d₁ d₂ : ZMod n} {A B : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ zmodCanonicalGrading K K n (Additive.ofMul (Multiplicative.ofAdd d₁)))
    (c : ZMod n) :
    (A * B) (zmodFin c) (zmodFin (c + (d₁ + d₂))) =
      A (zmodFin c) (zmodFin (c + d₁)) * B (zmodFin (c + d₁)) (zmodFin (c + (d₁ + d₂))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (zmodFin (c + d₁))]
  · intro j _ hne
    have hA0 : A (zmodFin c) j = 0 := by
      rw [mem_elementaryGrading_iff] at hA
      apply hA (zmodFin c) j
      intro hdeg; apply hne
      apply (fin_eq_iff_natCast_zmod_eq j (zmodFin (c + d₁))).mpr
      have h1 := congr_arg Multiplicative.toAdd hdeg
      simp only [zmodCanonicalTuple_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toMul_ofMul,
        zmodFin_coe] at h1 ⊢
      rw [← h1]; ring
    rw [hA0, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma matrix_pow_prime_mul_eq {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₁₂ : d₁ + d₂ ≠ 0)
    {A B : Matrix (Fin p) (Fin p) K}
    (hA : A ∈ zmodCanonicalGrading K K p (Additive.ofMul (Multiplicative.ofAdd d₁)))
    (hB : B ∈ zmodCanonicalGrading K K p (Additive.ofMul (Multiplicative.ofAdd d₂))) :
    (A * B) ^ p = A ^ p * B ^ p ∧ A ^ p * B ^ p = B ^ p * A ^ p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hAB_mem : A * B ∈ zmodCanonicalGrading K K p
      (Additive.ofMul (Multiplicative.ofAdd (d₁ + d₂))) := by
    rw [ofAdd_add, ofMul_mul]; exact SetLike.GradedMul.mul_mem hA hB
  obtain ⟨hAB_off, hAB_diag⟩ := matrix_pow_prime_diag hd₁₂ hAB_mem
  obtain ⟨hA_off, hA_diag⟩ := matrix_pow_prime_diag hd₁ hA
  obtain ⟨hB_off, hB_diag⟩ := matrix_pow_prime_diag hd₂ hB
  have hA_eq : A ^ p = (∏ z : ZMod p, A (zmodFin z) (zmodFin (z + d₁))) • (1 : Matrix _ _ K) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hA_diag i]
    · simp [hA_off i j hij, hij]
  have hB_eq : B ^ p = (∏ z : ZMod p, B (zmodFin z) (zmodFin (z + d₂))) • (1 : Matrix _ _ K) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hB_diag i]
    · simp [hB_off i j hij, hij]
  have hAB_eq : (A * B) ^ p =
      ((∏ z : ZMod p, A (zmodFin z) (zmodFin (z + d₁))) *
        (∏ z : ZMod p, B (zmodFin z) (zmodFin (z + d₂)))) • (1 : Matrix _ _ K) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hAB_diag i]
      have hstep : ∀ z : ZMod p, (A * B) (zmodFin z) (zmodFin (z + (d₁ + d₂))) =
          A (zmodFin z) (zmodFin (z + d₁)) * B (zmodFin (z + d₁)) (zmodFin (z + d₁ + d₂)) := by
        intro z; simpa [add_assoc] using matrix_mul_apply_zmodCanonicalGrading hA z
      simp_rw [hstep, Finset.prod_mul_distrib]
      congr 1; exact Fintype.prod_equiv (Equiv.addRight d₁) _ _ fun _ ↦ rfl
    · simp [hAB_off i j hij, hij]
  rw [hAB_eq, hA_eq, hB_eq, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_comm]
  exact ⟨rfl, rfl⟩

/-- Congruence `(u * v)^p - v^p * u^p ∈ T_{ℤ_p}(M_p(K))` for any homogeneous `u ∈ K⟨X⟩_{d₁}`,
`v ∈ K⟨X⟩_{d₂}` with `d₁ ≠ 0`, `d₂ ≠ 0`, and `d₁ + d₂ ≠ 0`. -/
theorem mul_pow_prime_sub_pow_prime_mul_mem_gradedTIdeal {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₁₂ : d₁ + d₂ ≠ 0)
    {u v : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d₁)))
    (hv : v ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d₂))) :
    (u * v) ^ p - v ^ p * u ^ p ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  intro val hval
  simp only [map_sub, map_mul, map_pow, sub_eq_zero]
  have h := matrix_pow_prime_mul_eq hd₁ hd₂ hd₁₂
    (GradedAlgebra.lift_mem_of_mem_gradedGrading hval hu)
    (GradedAlgebra.lift_mem_of_mem_gradedGrading hval hv)
  exact h.1.trans h.2

/-- Fusing congruence `u^p * v^p - (u * v)^p ∈ T_{ℤ_p}(M_p(K))` for any homogeneous
`u ∈ K⟨X⟩_{d₁}`, `v ∈ K⟨X⟩_{d₂}` with `d₁ ≠ 0`, `d₂ ≠ 0`, and `d₁ + d₂ ≠ 0`. -/
theorem pow_prime_mul_sub_mul_pow_prime_mem_gradedTIdeal {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₁₂ : d₁ + d₂ ≠ 0)
    {u v : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d₁)))
    (hv : v ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d₂))) :
    u ^ p * v ^ p - (u * v) ^ p ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  intro val hval
  simp only [map_sub, map_mul, map_pow, sub_eq_zero]
  exact (matrix_pow_prime_mul_eq hd₁ hd₂ hd₁₂
    (GradedAlgebra.lift_mem_of_mem_gradedGrading hval hu)
    (GradedAlgebra.lift_mem_of_mem_gradedGrading hval hv)).1.symm

/-- **Lemma 8.7 (`\label{felipe16.5}`, `main.tex:1066-1094`) — Homogeneous polynomial form**:
For prime `p > 2`, `g ≠ 0 : ZMod p`, and `u, v ∈ K⟨X⟩_g`,
`(u * v)^p - v^p * u^p ∈ T_{ℤ_p}(M_p(K))`. -/
theorem mul_pow_prime_sub_rev_of_same_deg_mem_gradedTIdeal {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] (hp : 2 < p) {g : ZMod p} (hg : g ≠ 0)
    {u v : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd g)))
    (hv : v ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd g))) :
    (u * v) ^ p - v ^ p * u ^ p ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) :=
  mul_pow_prime_sub_pow_prime_mul_mem_gradedTIdeal hg hg
    (by rw [← two_mul]; exact mul_ne_zero (two_ne_zero_zmod hp) hg) hu hv

/-- **Lemma 8.7 (`\label{felipe16.5}`, `main.tex:1066-1094`) — Variable form**:
For prime `p > 2` and `x₁, x₂` of equal non-zero degree `h ≠ 1 : Multiplicative (ZMod p)`,
`(ι K (x₁, h) * ι K (x₂, h))^p - ι K (x₂, h)^p * ι K (x₁, h)^p ∈ T_{ℤ_p}(M_p(K))`. -/
theorem ι_mul_ι_pow_prime_sub_mem_gradedTIdeal {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] (hp : 2 < p) (x₁ x₂ : X) {h : Multiplicative (ZMod p)} (hh : h ≠ 1) :
    (FreeAlgebra.ι K (x₁, h) * FreeAlgebra.ι K (x₂, h)) ^ p -
        FreeAlgebra.ι K (x₂, h) ^ p * FreeAlgebra.ι K (x₁, h) ^ p ∈
      gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  have hto : Multiplicative.toAdd h ≠ 0 := fun h0 ↦ hh (Multiplicative.toAdd.injective h0)
  have hu := FreeAlgebra.ι_mem_gradedGrading (R := K) x₁ h
  have hv := FreeAlgebra.ι_mem_gradedGrading (R := K) x₂ h
  rw [show h = Multiplicative.ofAdd (Multiplicative.toAdd h) from (ofAdd_toAdd h).symm] at hu hv
  exact mul_pow_prime_sub_rev_of_same_deg_mem_gradedTIdeal hp hto hu hv

/-- For any `[Fact p.Prime]`, `g ≠ 0 : ZMod p`, and homogeneous `u ∈ K⟨X⟩_g`,
`u ^ p ∈ C_{ℤ_p}(M_p(K))`. -/
theorem homog_pow_prime_mem_gradedCentralSpace {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {g : ZMod p} (hg : g ≠ 0) {u : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd g))) :
    u ^ p ∈ gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  refine ⟨by rw [map_pow, evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero
    (additive_ofMul_ofAdd_ne_zero hg) hu, zero_pow (Fact.out : p.Prime).ne_zero],
    fun val hval ↦ ?_⟩
  rw [mem_center_matrix_iff_isScalarDiagMatrix, map_pow, isScalarDiagMatrix_def]
  obtain ⟨hoff, hdiag⟩ := matrix_pow_prime_diag hg
    (GradedAlgebra.lift_mem_of_mem_gradedGrading hval hu)
  exact ⟨hoff, fun i j ↦ by rw [hdiag i, hdiag j]⟩

/-- For any `[Fact p.Prime]`, `2 < p`, `g ≠ 0 : ZMod p`, and `u ∈ K⟨X⟩_g`,
`u ^ p ∈ zpSpaceV1 K X p`. -/
theorem homog_pow_prime_mem_zpSpaceV1 {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {g : ZMod p} (hg : g ≠ 0)
    {u : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd g))) :
    u ^ p ∈ zpSpaceV1 K X p := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let q : Fin 1 → X × Multiplicative (ZMod p) := fun _ ↦ (x₀, Multiplicative.ofAdd g)
    have hgen : FreeAlgebra.ι K (q 0) ^ p ∈ zpCentralMonomialGenSet K X p := by
      rw [mem_zpCentralMonomialGenSet_of_gt_two_iff hp]
      refine ⟨1, q, le_rfl, by omega, fun _ h1 ↦ hg (Multiplicative.toAdd.injective h1),
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      rw [show List.finRange 1 = [0] from rfl]; simp
    obtain ⟨φ, hφ, hφ_eq⟩ := exists_augmentedGradedEndo_of_fin q
      (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ u) (fun _ ↦ hu)
      (fun _ ↦ evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero
        (additive_ofMul_ofAdd_ne_zero hg) hu)
    have himg := apply_mem_gradedTSpaceSpan hgen φ hφ
    rw [map_pow, hφ_eq 0] at himg
    rwa [zpSpaceV1_def]
  · rw [eq_zero_of_isEmpty_of_mem_gradedGrading_ne_zero hX hg hu,
      zero_pow (Fact.out : p.Prime).ne_zero]
    exact Submodule.zero_mem _

end Lemma87AndFusing

/-! ### 2. Lemma 8.10: Reduction in $M_2(K)$ to `zpSpaceV1 K X 2` -/

section Lemma810

private lemma gradedTIdeal_zmodTwo_cube_sq {K X : Type*} [CommRing K]
    {z₁ z₂ z₃ : FreeAlgebra K (X × Multiplicative (ZMod 2))}
    (hz₁ : z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))))
    (hz₂ : z₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))))
    (hz₃ : z₃ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) :
    z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 2 - (z₁ * z₂ * z₃) ^ 2 ∈
      gradedTIdeal K X (zmodCanonicalGrading K K 2) := by
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  intro val hval
  simp only [map_sub, map_mul, map_pow, sub_eq_zero]
  have hdiag0 : ∀ {z : FreeAlgebra K (X × Multiplicative (ZMod 2))},
      z ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) →
      FreeAlgebra.lift K val z 0 0 = 0 ∧ FreeAlgebra.lift K val z 1 1 = 0 := by
    intro z hz
    have hM := (mem_elementaryGrading_iff.mp
      (GradedAlgebra.lift_mem_of_mem_gradedGrading hval hz))
    refine ⟨hM 0 0 ?_, hM 1 1 ?_⟩ <;>
      · intro h; have := congr_arg Multiplicative.toAdd h; simp [zmodCanonicalTuple_def] at this
  obtain ⟨hA0, hA1⟩ := hdiag0 hz₁
  obtain ⟨hB0, hB1⟩ := hdiag0 hz₂
  obtain ⟨hC0, hC1⟩ := hdiag0 hz₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1, hB0, hB1, hC0, hC1] <;> ring

private lemma list_sq_mem_zpSpaceV1_mod_gradedTIdeal {K X : Type*} [CommRing K] :
    ∀ (L : List (FreeAlgebra K (X × Multiplicative (ZMod 2)))),
      L ≠ [] →
      (∀ z ∈ L, z ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) →
      ∃ m₁ ∈ zpSpaceV1 K X 2,
        (L.map (· ^ 2)).prod - m₁ ∈ gradedTIdeal K X (zmodCanonicalGrading K K 2)
  | [], hne, _ => absurd rfl hne
  | [z₁], _, hz => by
    refine ⟨z₁ ^ 2, ?_, by simp⟩
    rw [zpSpaceV1_def]
    exact subset_gradedTSpaceSpan
      (mem_zpCentralMonomialGenSet_two_iff.mpr (Or.inl ⟨z₁, hz z₁ (by simp), rfl⟩))
  | [z₁, z₂], _, hz => by
    refine ⟨z₁ ^ 2 * z₂ ^ 2, ?_, by simp⟩
    rw [zpSpaceV1_def]
    exact subset_gradedTSpaceSpan (mem_zpCentralMonomialGenSet_two_iff.mpr
      (Or.inr ⟨z₁, hz z₁ (by simp), z₂, hz z₂ (by simp), rfl⟩))
  | z₁ :: z₂ :: z₃ :: rest, _, hz => by
    have hz₁ := hz z₁ (by simp)
    have hz₂ := hz z₂ (by simp)
    have hz₃ := hz z₃ (by simp)
    have hdeg3 : Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) =
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) := by
      apply Additive.toMul.injective; apply Multiplicative.toAdd.injective
      simp only [toMul_add, toAdd_mul, toMul_ofMul, toAdd_ofAdd]; rfl
    have hz123 : z₁ * z₂ * z₃ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) := by
      rw [← hdeg3]; exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hz₁ hz₂) hz₃
    have hz' : ∀ z ∈ (z₁ * z₂ * z₃ :: rest), z ∈ FreeAlgebra.gradedGrading K X
        (Multiplicative (ZMod 2)) (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) := by
      intro z hzmem
      rcases List.mem_cons.mp hzmem with rfl | hzrest
      · exact hz123
      · exact hz z (by simp [hzrest])
    obtain ⟨m₁, hm₁_mem, hm₁_id⟩ :=
      list_sq_mem_zpSpaceV1_mod_gradedTIdeal (z₁ * z₂ * z₃ :: rest) (List.cons_ne_nil _ _) hz'
    refine ⟨m₁, hm₁_mem, ?_⟩
    have hmul := (gradedTIdeal K X (zmodCanonicalGrading K K 2)).mul_mem_right _
      (rest.map (· ^ 2)).prod (gradedTIdeal_zmodTwo_cube_sq hz₁ hz₂ hz₃)
    have hsum := (gradedTIdeal K X (zmodCanonicalGrading K K 2)).add_mem hmul hm₁_id
    rw [show ((z₁ :: z₂ :: z₃ :: rest).map (· ^ 2)).prod - m₁ =
        (z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 2 - (z₁ * z₂ * z₃) ^ 2) * (rest.map (· ^ 2)).prod +
          (((z₁ * z₂ * z₃ :: rest).map (· ^ 2)).prod - m₁) by
      simp only [List.map_cons, List.prod_cons]; noncomm_ring]
    exact hsum
termination_by L => L.length

/-- **Lemma 8.10 (`\label{luis2}`, `main.tex:1131-1137`)**:
For `m ≥ 1`, `z₁, ..., z_m ∈ K⟨X⟩_1` (in the $\mathbb{Z}_2$-grading), and positive integers
`k₁, ..., k_m > 0`, there exists `m₁ ∈ zpSpaceV1 K X 2` such that
`∏ i, (z i) ^ (2 * k i) - m₁ ∈ T_{ℤ_2}(M_2(K))`. -/
theorem prod_pow_two_mul_mem_zpSpaceV1_mod_gradedTIdeal {K X : Type*} [CommRing K] {m : ℕ}
    (hm : 1 ≤ m) (z : Fin m → FreeAlgebra K (X × Multiplicative (ZMod 2)))
    (hz : ∀ i : Fin m, z i ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))))
    (k : Fin m → ℕ) (hk : ∀ i : Fin m, 0 < k i) :
    ∃ m₁ ∈ zpSpaceV1 K X 2,
      ((List.finRange m).map fun i ↦ z i ^ (2 * k i)).prod - m₁ ∈
        gradedTIdeal K X (zmodCanonicalGrading K K 2) := by
  let L : List (FreeAlgebra K (X × Multiplicative (ZMod 2))) :=
    ((List.finRange m).map fun i ↦ List.replicate (k i) (z i)).flatten
  have hL_ne : L ≠ [] := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    intro hnil
    have h0 : z 0 ∈ L := by
      simp only [L, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
      exact ⟨List.replicate (k 0) (z 0), ⟨0, rfl⟩, List.mem_replicate.mpr ⟨(hk 0).ne', rfl⟩⟩
    rw [hnil] at h0; simp at h0
  have hL_mem : ∀ w ∈ L, w ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) := by
    intro w hw
    simp only [L, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with ⟨l, ⟨i, rfl⟩, hwl⟩
    rcases List.mem_replicate.mp hwl with ⟨_, rfl⟩
    exact hz i
  have hprod : (L.map (· ^ 2)).prod = ((List.finRange m).map fun i ↦ z i ^ (2 * k i)).prod := by
    simp only [L, List.map_flatten, List.prod_flatten, List.map_map]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    simp [Function.comp_def, List.map_replicate, List.prod_replicate, pow_mul]
  rw [← hprod]
  exact list_sq_mem_zpSpaceV1_mod_gradedTIdeal L hL_ne hL_mem

end Lemma810

/-! ### 3. Lemma 8.11: Reduction in $M_p(K)$ ($p > 2$) to `zpSpaceV1 K X p` -/

section Lemma811

private lemma list_prod_mem_gradedGrading_nsmul {K X : Type*} [CommRing K] {p : ℕ} {i : ZMod p}
    (R : List (FreeAlgebra K (X × Multiplicative (ZMod p))))
    (hR : ∀ w ∈ R, w ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd i))) :
    R.prod ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd ((R.length : ZMod p) * i))) := by
  induction R with
  | nil =>
    rw [List.prod_nil]
    simpa using SetLike.one_mem_graded (FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p)))
  | cons a R ihR =>
    have hdeg : Additive.ofMul (Multiplicative.ofAdd (((a :: R).length : ZMod p) * i)) =
        Additive.ofMul (Multiplicative.ofAdd i) +
          Additive.ofMul (Multiplicative.ofAdd ((R.length : ZMod p) * i)) := by
      apply Additive.toMul.injective; apply Multiplicative.toAdd.injective
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, toMul_add, toAdd_mul,
        toMul_ofMul, toAdd_ofAdd]; ring
    rw [List.prod_cons, hdeg]
    exact SetLike.GradedMul.mul_mem (hR a List.mem_cons_self)
      (ihR fun b hb ↦ hR b (List.mem_cons_of_mem a hb))

private lemma matrix_prod_pow_prime_eq_list_pow_prime {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) (M : List (Matrix (Fin p) (Fin p) K))
    (hM : ∀ A ∈ M, A ∈ zmodCanonicalGrading K K p (Additive.ofMul (Multiplicative.ofAdd d)))
    (hndvd : ¬ p ∣ M.length) :
    M.prod ^ p = (M.map (· ^ p)).prod := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdeg_sum : (M.length : ZMod p) * d ≠ 0 :=
    mul_ne_zero (fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff M.length p).mp h0)) hd
  have hMprod_mem : M.prod ∈ zmodCanonicalGrading K K p
      (Additive.ofMul (Multiplicative.ofAdd ((M.length : ZMod p) * d))) := by
    clear hndvd hdeg_sum
    induction M with
    | nil =>
      rw [List.prod_nil]; simpa using SetLike.one_mem_graded (zmodCanonicalGrading K K p)
    | cons A M ih =>
      have hdeg : Additive.ofMul (Multiplicative.ofAdd (((A :: M).length : ZMod p) * d)) =
          Additive.ofMul (Multiplicative.ofAdd d) +
            Additive.ofMul (Multiplicative.ofAdd ((M.length : ZMod p) * d)) := by
        apply Additive.toMul.injective; apply Multiplicative.toAdd.injective
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, toMul_add, toAdd_mul,
          toMul_ofMul, toAdd_ofAdd]; ring
      rw [List.prod_cons, hdeg]
      exact SetLike.GradedMul.mul_mem (hM A List.mem_cons_self)
        (ih fun B hB ↦ hM B (List.mem_cons_of_mem A hB))
  obtain ⟨hL_off, hL_diag⟩ := matrix_pow_prime_diag hdeg_sum hMprod_mem
  let L : List (Matrix (Fin p) (Fin p) K × ZMod p) := M.map fun A ↦ (A, d)
  have hL_mem : ∀ q ∈ L, q.1 ∈ zmodCanonicalGrading K K p
      (Additive.ofMul (Multiplicative.ofAdd q.2)) := by
    rintro q hq; simp only [L, List.mem_map] at hq; rcases hq with ⟨A, hAM, rfl⟩; exact hM A hAM
  have hL_sum : (L.map Prod.snd).sum = (M.length : ZMod p) * d := by
    simp [L, List.map_map, Function.comp_def]
  have hL_fst : (L.map Prod.fst).prod = M.prod := by simp [L, List.map_map, Function.comp_def]
  have hMprod_entry : ∀ c : ZMod p,
      M.prod (zmodFin c) (zmodFin (c + (M.length : ZMod p) * d)) =
        ∏ t : Fin M.length, M[t.1] (zmodFin (c + (t.1 : ZMod p) * d))
          (zmodFin (c + ((t.1 + 1 : ℕ) : ZMod p) * d)) := by
    intro c
    rw [← hL_fst, zmodCanonicalGrading_list_prod_apply L hL_mem (zmodFin c)
      (zmodFin (c + (M.length : ZMod p) * d)), hL_sum, zmodFin_coe, zmodFin_coe, ite_eq_left rfl]
    have hlen : L.length = M.length := by simp [L]
    refine Fintype.prod_equiv (finCongr hlen) _ _ fun r ↦ ?_
    have hr_lt : r.1 < M.length := Nat.lt_of_lt_of_eq r.2 hlen
    have htake1 : ((L.take r.1).map Prod.snd).sum = (r.1 : ZMod p) * d := by
      have h1 : (L.take r.1).map Prod.snd = List.replicate (min r.1 M.length) d := by
        simp [L, List.map_take, List.map_map, Function.comp_def]
      rw [h1, Nat.min_eq_left hr_lt.le, List.sum_replicate, nsmul_eq_mul]
    have htake2 : ((L.take (r.1 + 1)).map Prod.snd).sum = ((r.1 + 1 : ℕ) : ZMod p) * d := by
      have h1 : (L.take (r.1 + 1)).map Prod.snd = List.replicate (min (r.1 + 1) M.length) d := by
        simp [L, List.map_take, List.map_map, Function.comp_def]
      rw [h1, Nat.min_eq_left hr_lt, List.sum_replicate, nsmul_eq_mul]
    rw [show (L.get r).1 = M[r.1] by simp [L], htake1, htake2]; rfl
  have hLHS : M.prod ^ p =
      (∏ t : Fin M.length, ∏ z : ZMod p, M[t.1] (zmodFin z) (zmodFin (z + d))) • 1 := by
    ext a b; by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hL_diag a]
      simp_rw [hMprod_entry]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      refine Fintype.prod_equiv (Equiv.addRight ((t.1 : ZMod p) * d)) _ _ fun z ↦ ?_
      rw [show (Equiv.addRight ((t.1 : ZMod p) * d)) z = z + (t.1 : ZMod p) * d from rfl,
        show ((t.1 + 1 : ℕ) : ZMod p) * d = (t.1 : ZMod p) * d + d by push_cast; ring, ← add_assoc]
    · simp [hL_off a b hab, hab]
  have hRHS : (M.map (· ^ p)).prod =
      (∏ t : Fin M.length, ∏ z : ZMod p, M[t.1] (zmodFin z) (zmodFin (z + d))) • 1 := by
    clear hndvd hdeg_sum hMprod_mem hL_off hL_diag hMprod_entry hLHS L hL_mem hL_sum hL_fst
    induction M with
    | nil => simp
    | cons A M ih =>
      have hA := matrix_pow_prime_diag hd (hM A List.mem_cons_self)
      have hA_sc : A ^ p =
          (∏ z : ZMod p, A (zmodFin z) (zmodFin (z + d))) • (1 : Matrix _ _ K) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [hA.2 i]
        · simp [hA.1 i j hij, hij]
      have hlen_prod :
          (∏ t : Fin (A :: M).length,
              ∏ z : ZMod p, (A :: M)[t.1] (zmodFin z) (zmodFin (z + d))) =
            (∏ z : ZMod p, A (zmodFin z) (zmodFin (z + d))) *
              ∏ t : Fin M.length, ∏ z : ZMod p, M[t.1] (zmodFin z) (zmodFin (z + d)) :=
        (Fintype.prod_equiv (finCongr List.length_cons) _
          (fun t : Fin (M.length + 1) ↦
            ∏ z : ZMod p, (A :: M)[t.1] (zmodFin z) (zmodFin (z + d))) (fun _ ↦ rfl)).trans
          (Fin.prod_univ_succ _)
      rw [List.map_cons, List.prod_cons, ih fun B hB ↦ hM B (List.mem_cons_of_mem A hB),
        hA_sc, smul_mul_smul_comm, one_mul, hlen_prod]
  exact hLHS.trans hRHS.symm

private lemma lift_list_pow_prime_eq {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    {d : ZMod p} (hd : d ≠ 0) (L : List (FreeAlgebra K (X × Multiplicative (ZMod p))))
    (hL : ∀ w ∈ L, w ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d)))
    (hndvd : ¬ p ∣ L.length) {val : X × Multiplicative (ZMod p) → Matrix (Fin p) (Fin p) K}
    (hval : IsGradedValuation (zmodCanonicalGrading K K p) val) :
    FreeAlgebra.lift K val (L.map (· ^ p)).prod = (FreeAlgebra.lift K val L.prod) ^ p := by
  have hM_mem : ∀ A ∈ L.map (FreeAlgebra.lift K val),
      A ∈ zmodCanonicalGrading K K p (Additive.ofMul (Multiplicative.ofAdd d)) := by
    intro A hA; rcases List.mem_map.mp hA with ⟨w, hw, rfl⟩
    exact GradedAlgebra.lift_mem_of_mem_gradedGrading hval (hL w hw)
  have hmap : (L.map fun w ↦ FreeAlgebra.lift K val w).map (· ^ p) =
      (L.map (· ^ p)).map (FreeAlgebra.lift K val) := by
    simp [List.map_map, Function.comp_def]
  rw [map_list_prod, ← hmap, map_list_prod,
    ← matrix_prod_pow_prime_eq_list_pow_prime hd _ hM_mem (by simpa using hndvd)]

private lemma mul_pow_prime_mem_zpSpaceV1_of_ne {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hne : d₁ ≠ d₂)
    {u₁ u₂ : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (hu₁ : u₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d₁)))
    (hu₂ : u₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d₂))) :
    u₁ ^ p * u₂ ^ p ∈ zpSpaceV1 K X p := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let xpair : Fin 2 → X × Multiplicative (ZMod p) :=
      ![(x₀, Multiplicative.ofAdd d₁), (x₀, Multiplicative.ofAdd d₂)]
    have hgen : ((List.finRange 2).map fun r ↦ FreeAlgebra.ι K (xpair r) ^ p).prod ∈
        zpCentralMonomialGenSet K X p := by
      rw [mem_zpCentralMonomialGenSet_of_gt_two_iff hp]
      refine ⟨2, xpair, by omega, by omega, ?_, ?_, rfl⟩
      · intro r; fin_cases r <;> intro heq
        · exact hd₁ (Multiplicative.ofAdd.injective heq)
        · exact hd₂ (Multiplicative.ofAdd.injective heq)
      · intro r s hrs heq; fin_cases r <;> fin_cases s
        · exact hrs rfl
        · exact hne (Multiplicative.ofAdd.injective heq)
        · exact hne.symm (Multiplicative.ofAdd.injective heq)
        · exact hrs rfl
    have hinj : Function.Injective xpair := fun r s hrs ↦ by
      fin_cases r <;> fin_cases s
      · rfl
      · exact absurd (Multiplicative.ofAdd.injective (congr_arg Prod.snd hrs)) hne
      · exact absurd (Multiplicative.ofAdd.injective (congr_arg Prod.snd hrs)).symm hne
      · rfl
    let u : Fin 2 → FreeAlgebra K (X × Multiplicative (ZMod p)) := ![u₁, u₂]
    obtain ⟨φ, hφ, hφ_eq⟩ := exists_augmentedGradedEndo_of_fin xpair hinj u
      (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by
        fin_cases i
        · exact evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero
            (additive_ofMul_ofAdd_ne_zero hd₁) hu₁
        · exact evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero
            (additive_ofMul_ofAdd_ne_zero hd₂) hu₂)
    have himg := apply_mem_gradedTSpaceSpan hgen φ hφ
    have heq : φ (((List.finRange 2).map fun r ↦ FreeAlgebra.ι K (xpair r) ^ p).prod) =
        u₁ ^ p * u₂ ^ p := by
      rw [show (List.finRange 2) = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one, map_mul, map_pow, map_pow,
        hφ_eq 0, hφ_eq 1]
      simp [u]
    rw [heq] at himg; rwa [zpSpaceV1_def]
  · rw [eq_zero_of_isEmpty_of_mem_gradedGrading_ne_zero hX hd₂ hu₂,
      zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
    exact Submodule.zero_mem _

/-- **Lemma 8.11 (`\label{luis3}`, `main.tex:1139-1146`)**:
For prime `p > 2`, `i ≠ 0 : ZMod p`, `m ≥ 1`, `x₁, ..., x_m ∈ K⟨X⟩_i`, and `k₁, ..., k_m > 0`,
there exists `m₁ ∈ zpSpaceV1 K X p` such that
`∏ j, (x j) ^ (p * k j) - m₁ ∈ T_{ℤ_p}(M_p(K))`. -/
theorem prod_pow_prime_mul_mem_zpSpaceV1_mod_gradedTIdeal {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] (hp : 2 < p) {i : ZMod p} (hi : i ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → FreeAlgebra K (X × Multiplicative (ZMod p)))
    (hx : ∀ j : Fin m, x j ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd i)))
    (k : Fin m → ℕ) (hk : ∀ j : Fin m, 0 < k j) :
    ∃ m₁ ∈ zpSpaceV1 K X p,
      ((List.finRange m).map fun j ↦ x j ^ (p * k j)).prod - m₁ ∈
        gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  let L : List (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
    ((List.finRange m).map fun j ↦ List.replicate (k j) (x j)).flatten
  have hL_ne : L ≠ [] := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    intro hnil
    have h0 : x 0 ∈ L := by
      simp only [L, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
      exact ⟨List.replicate (k 0) (x 0), ⟨0, rfl⟩, List.mem_replicate.mpr ⟨(hk 0).ne', rfl⟩⟩
    rw [hnil] at h0; simp at h0
  have hL_mem : ∀ u ∈ L, u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd i)) := by
    intro u hu
    simp only [L, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hu
    rcases hu with ⟨l, ⟨j, rfl⟩, hul⟩; rcases List.mem_replicate.mp hul with ⟨_, rfl⟩; exact hx j
  have hprod : (L.map (· ^ p)).prod = ((List.finRange m).map fun j ↦ x j ^ (p * k j)).prod := by
    simp only [L, List.map_flatten, List.prod_flatten, List.map_map]
    congr 1; refine List.map_congr_left fun j _ ↦ ?_
    simp [Function.comp_def, List.map_replicate, List.prod_replicate, pow_mul]
  rw [← hprod]
  have hL_len : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  by_cases hdvd : p ∣ L.length
  · let L' := L.dropLast
    let u := L.getLast hL_ne
    have hL'_eq : L = L' ++ [u] := (List.dropLast_append_getLast hL_ne).symm
    have hL'_len : L'.length = L.length - 1 := List.length_dropLast
    have hndvd' : ¬ p ∣ L'.length := by
      intro hdvd'
      have h1 : p ∣ L.length - L'.length := Nat.dvd_sub hdvd hdvd'
      rw [hL'_len, show L.length - (L.length - 1) = 1 by omega] at h1
      exact (Fact.out : p.Prime).not_dvd_one h1
    have hL'_mem : ∀ w ∈ L', w ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
        (Additive.ofMul (Multiplicative.ofAdd i)) := fun w hw ↦ hL_mem w (List.dropLast_subset L hw)
    have hu_mem := hL_mem u (List.getLast_mem hL_ne)
    have hL'prod_mem : L'.prod ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
        (Additive.ofMul (Multiplicative.ofAdd (-i))) := by
      have hp_cast : ((L'.length : ZMod p) * i) = -i := by
        have hsum_len : (L'.length + 1 : ZMod p) = 0 := by
          rw [← Nat.cast_add_one, hL'_len, Nat.sub_add_cancel hL_len, ZMod.natCast_eq_zero_iff]
          exact hdvd
        rw [eq_neg_of_add_eq_zero_left hsum_len, neg_one_mul]
      simpa [hp_cast] using list_prod_mem_gradedGrading_nsmul L' hL'_mem
    have hne_neg : (-i : ZMod p) ≠ i := by
      intro heq
      have h2 : (2 : ZMod p) * i = 0 := by
        calc (2 : ZMod p) * i = i + i := by ring
          _ = (-i) + i := by rw [heq]
          _ = 0 := neg_add_cancel i
      exact hi ((mul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hp))
    refine ⟨L'.prod ^ p * u ^ p,
      mul_pow_prime_mem_zpSpaceV1_of_ne hp (neg_ne_zero.mpr hi) hi hne_neg hL'prod_mem hu_mem, ?_⟩
    rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
    intro val hval
    conv_lhs => rw [hL'_eq, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    simp only [map_sub, map_mul, map_pow,
      lift_list_pow_prime_eq hi L' hL'_mem hndvd' hval, sub_self]
  · have hdeg_ne : (L.length : ZMod p) * i ≠ 0 :=
      mul_ne_zero (fun h0 ↦ hdvd ((ZMod.natCast_eq_zero_iff L.length p).mp h0)) hi
    refine ⟨L.prod ^ p, homog_pow_prime_mem_zpSpaceV1 hp hdeg_ne
      (list_prod_mem_gradedGrading_nsmul L hL_mem), ?_⟩
    rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
    intro val hval
    rw [map_sub, map_pow, lift_list_pow_prime_eq hi L hL_mem hdvd hval, sub_self]

end Lemma811

/-! ### 4. Lemma 8.12: Reduction of central monomials to `zpSpaceV1` -/

section Lemma812

private lemma evalGenericMatrix_wordToPoly_diag_of_deg_one {K X : Type*} [CommRing K] {n : ℕ}
    [NeZero n] {w : FreeMonoid (X × Multiplicative (ZMod n))}
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod n)) w = 1) :
    (∀ a b : Fin n, a ≠ b →
      evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K w) a b = 0) ∧
    ∀ a : Fin n,
      evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K w) a a =
        genericWordEntryMonomial K (zmodCanonicalTuple n) w.toList a := by
  have hseq : ∀ a : Fin n,
      tupleIndexSeq (zmodCanonicalTuple n) (wordDegTuple w) a w.toList.length = a := by
    intro a
    rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
    have htake : (wordDegTuple w).take w.toList.length = wordDegTuple w := by
      rw [← length_wordDegTuple w]; exact List.take_length
    rw [htake, prod_wordDegTuple, hwdeg, toAdd_one, add_zero]
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple n), ite_eq_right]
    rintro ⟨_, h⟩; exact hab ((hseq a).symm.trans h)
  · rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple n), ite_eq_left]
    exact ⟨mem_tupleIndexFinset_iff.mpr (by rw [tupleIndexSet_zmodCanonicalTuple]; trivial), hseq a⟩

private lemma sum_fin_ite_get_eq_count {α : Type*} [DecidableEq α] (l : List α) (q : α) :
    (∑ r : Fin l.length, if l.get r = q then 1 else 0) = l.count q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons]
    have hsum :
        (∑ r : Fin (a :: l).length, if (a :: l).get r = q then 1 else 0) =
          (if a = q then 1 else 0) + ∑ r : Fin l.length, if l.get r = q then 1 else 0 := by
      refine (Fintype.sum_equiv (finCongr List.length_cons) _
        (fun r : Fin (l.length + 1) ↦
          if (a :: l).get ⟨r.1, Nat.lt_of_lt_of_eq r.2 List.length_cons.symm⟩ = q then 1 else 0)
        fun _ ↦ rfl).trans ?_
      rw [Fin.sum_univ_succ]; rfl
    rw [hsum, ih, add_comm]; simp [beq_iff_eq]

private lemma sum_genericWordEntryDeg_zmodCanonicalTuple {X : Type*} [DecidableEq X] {p : ℕ}
    [Fact p.Prime] (l : List (X × Multiplicative (ZMod p))) (q : X × Multiplicative (ZMod p))
    (c : Fin p) :
    (∑ a : Fin p, genericWordEntryDeg (zmodCanonicalTuple p) l a (q.2, q.1, c)) = l.count q := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hterm : ∀ a : Fin p, genericWordEntryDeg (zmodCanonicalTuple p) l a (q.2, q.1, c) =
      ∑ r : Fin l.length,
        (Finsupp.single ((l.get r).2, (l.get r).1,
          tupleIndexSeq (zmodCanonicalTuple p) (l.map Prod.snd) a r.1) 1) (q.2, q.1, c) := by
    intro a; rw [genericWordEntryDeg_def, finsupp_sum_apply]
  simp_rw [hterm]
  rw [Finset.sum_comm, ← sum_fin_ite_get_eq_count l q]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrq : l.get r = q
  · rw [ite_eq_left hrq, hrq]
    let d : ZMod p := Multiplicative.toAdd ((l.map Prod.snd).take r.1).prod
    let a₀ : Fin p := zmodFin ((c.1 : ZMod p) - d)
    rw [Finset.sum_eq_single a₀]
    · have ha₀ : tupleIndexSeq (zmodCanonicalTuple p) (l.map Prod.snd) a₀ r.1 = c := by
        rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
        dsimp [a₀, d]; rw [zmodFin_coe, sub_add_cancel]
      simp [ha₀]
    · intro a _ hne
      have hne_seq : tupleIndexSeq (zmodCanonicalTuple p) (l.map Prod.snd) a r.1 ≠ c := by
        intro heq; apply hne; rw [fin_eq_iff_natCast_zmod_eq]
        rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe] at heq
        dsimp [a₀, d]; rw [zmodFin_coe]; exact eq_sub_of_add_eq heq
      simp [hne_seq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hrq, Finset.sum_eq_zero]
    intro a _
    have hne : ((l.get r).2, (l.get r).1,
        tupleIndexSeq (zmodCanonicalTuple p) (l.map Prod.snd) a r.1) ≠ (q.2, q.1, c) := by
      intro h; exact hrq (Prod.ext (congr_arg (fun t ↦ t.2.1) h) (congr_arg Prod.fst h))
    exact Finsupp.single_apply_eq_zero.mpr fun heq ↦ absurd heq.symm hne

private lemma evalGenericMatrix_neutral_list {K X : Type*} [CommRing K] {n : ℕ}
    (R : List (X × Multiplicative (ZMod n))) (hR : ∀ q ∈ R, q.2 = 1) :
    (∀ i j : Fin n, i ≠ j →
      evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K (FreeMonoid.ofList R)) i j = 0) ∧
    ∀ b : Fin n,
      evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K (FreeMonoid.ofList R)) b b =
        (R.map fun q ↦ MvPolynomial.X ((1 : Multiplicative (ZMod n)), q.1, b)).prod := by
  induction R with
  | nil =>
    simp only [FreeMonoid.ofList_nil, wordToPoly_one, map_one, List.map_nil, List.prod_nil]
    exact ⟨fun _ _ hij ↦ Matrix.one_apply_ne hij, fun b ↦ Matrix.one_apply_eq b⟩
  | cons q R ih =>
    have hq : q.2 = 1 := hR q List.mem_cons_self
    obtain ⟨ih_off, ih_diag⟩ := ih fun r hr ↦ hR r (List.mem_cons_of_mem q hr)
    have hstep :
        evalGenericMatrix K X (zmodCanonicalTuple n) (wordToPoly K (FreeMonoid.ofList (q :: R))) =
          genericMatrix K (zmodCanonicalTuple n) 1 q.1 *
            evalGenericMatrix K X (zmodCanonicalTuple n)
              (wordToPoly K (FreeMonoid.ofList R)) := by
      rw [FreeMonoid.ofList_cons, wordToPoly_mul, map_mul, wordToPoly_of, evalGenericMatrix_ι, hq]
    have hgen_diag : ∀ i j : Fin n, i ≠ j →
        genericMatrix K (zmodCanonicalTuple n) 1 q.1 i j = 0 := by
      intro i j hij
      rw [genericMatrix_apply (injective_zmodCanonicalTuple n), mul_one, ite_eq_right]
      intro heq; exact hij ((injective_zmodCanonicalTuple n) heq).symm
    have hgen_self : ∀ b : Fin n,
        genericMatrix K (zmodCanonicalTuple n) 1 q.1 b b =
          MvPolynomial.X ((1 : Multiplicative (ZMod n)), q.1, b) := by
      intro b; rw [genericMatrix_apply (injective_zmodCanonicalTuple n), mul_one, ite_eq_left rfl]
    refine ⟨fun i j hij ↦ ?_, fun b ↦ ?_⟩
    · rw [hstep, Matrix.mul_apply, Finset.sum_eq_zero]
      intro k _; by_cases hik : i = k
      · subst hik; rw [ih_off i j hij, mul_zero]
      · rw [hgen_diag i k hik, zero_mul]
    · rw [hstep, Matrix.mul_apply, Finset.sum_eq_single b]
      · rw [hgen_self b, ih_diag b, List.map_cons, List.prod_cons]
      · intro k _ hkb; rw [hgen_diag b k hkb.symm, zero_mul]
      · intro hb; exact absurd (Finset.mem_univ _) hb

private lemma prod_zmod_eq_prod_fin {M : Type*} [CommMonoid M] {p : ℕ} [Fact p.Prime]
    (f : Fin p → M) : (∏ z : ZMod p, f (zmodFin z)) = ∏ a : Fin p, f a := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : ZMod p ≃ Fin p :=
    { toFun := zmodFin, invFun := fun a ↦ (a.1 : ZMod p),
      left_inv := zmodFin_coe, right_inv := zmodFin_natCast_coe }
  exact Fintype.prod_equiv e (fun z ↦ f (zmodFin z)) f fun _ ↦ rfl

private lemma evalGenericMatrix_u0_pow_prime {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    (q₀ : X × Multiplicative (ZMod p)) (hq₀ : q₀.2 ≠ 1)
    (R₀ : List (X × Multiplicative (ZMod p))) (hR₀ : ∀ q ∈ R₀, q.2 = 1) :
    evalGenericMatrix K X (zmodCanonicalTuple p)
        (wordToPoly K ((FreeMonoid.of q₀ * FreeMonoid.ofList R₀) ^ p)) =
      ((∏ a : Fin p, (MvPolynomial.X (q₀.2, q₀.1, a) : Omega K X (Multiplicative (ZMod p)) p)) *
        (R₀.map fun q ↦ ∏ a : Fin p,
          (MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)).prod) • 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let u₀ := FreeMonoid.of q₀ * FreeMonoid.ofList R₀
  let d₀ : ZMod p := Multiplicative.toAdd q₀.2
  have hd₀ : d₀ ≠ 0 := fun h ↦ hq₀ (Multiplicative.toAdd.injective h)
  have hu₀_deg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) u₀ =
      Multiplicative.ofAdd d₀ := by
    have hR₀_deg :
        FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (FreeMonoid.ofList R₀) = 1 := by
      rw [FreeMonoid.gradedWordDeg_ofList]
      exact List.prod_eq_one fun g hg ↦ by
        rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩; exact hR₀ q hq
    rw [FreeMonoid.gradedWordDeg_mul, FreeMonoid.gradedWordDeg_of, hR₀_deg, mul_one]
    exact (ofAdd_toAdd q₀.2).symm
  let M := evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K u₀)
  have hM : M ∈ zmodCanonicalGrading (Omega K X (Multiplicative (ZMod p)) p)
      (Omega K X (Multiplicative (ZMod p)) p) p
      (Additive.ofMul (Multiplicative.ofAdd d₀)) := by
    have hu₀_mem := wordToPoly_mem_gradedGrading (R := K) u₀
    rw [hu₀_deg] at hu₀_mem
    have h1 := GradedAlgebra.lift_mem_of_mem_gradedGrading
      (isGradedValuation_genericMatrixValuation (K := K) (X := X) (zmodCanonicalTuple p))
      hu₀_mem
    rw [← evalGenericMatrix_def] at h1
    exact mem_elementaryGrading_iff.mpr (mem_elementaryGrading_iff.mp h1)
  obtain ⟨hoff, hdiag⟩ := matrix_pow_prime_diag hd₀ hM
  obtain ⟨hR₀_off, hR₀_diag⟩ := evalGenericMatrix_neutral_list (K := K) R₀ hR₀
  have hM_entry : ∀ z : ZMod p, M (zmodFin z) (zmodFin (z + d₀)) =
      MvPolynomial.X (q₀.2, q₀.1, zmodFin z) *
        (R₀.map fun q ↦
          MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, zmodFin (z + d₀))).prod := by
    intro z
    have hM_mul : M = genericMatrix K (zmodCanonicalTuple p) q₀.2 q₀.1 *
        evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K (FreeMonoid.ofList R₀)) := by
      dsimp [M, u₀]; rw [wordToPoly_mul, map_mul, wordToPoly_of, evalGenericMatrix_ι]
    rw [hM_mul, Matrix.mul_apply, Finset.sum_eq_single (zmodFin (z + d₀))]
    · rw [hR₀_diag, genericMatrix_apply (injective_zmodCanonicalTuple p), ite_eq_left]
      apply Multiplicative.toAdd.injective; simp [zmodCanonicalTuple_def, d₀]
    · intro k _ hne; rw [hR₀_off k (zmodFin (z + d₀)) hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdiag_val : ∀ a : Fin p, (M ^ p) a a =
      (∏ b : Fin p, MvPolynomial.X (q₀.2, q₀.1, b)) *
        (R₀.map fun q ↦
          ∏ b : Fin p, MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, b)).prod := by
    intro a; rw [hdiag a]; simp_rw [hM_entry]; rw [Finset.prod_mul_distrib]; congr 1
    · exact prod_zmod_eq_prod_fin fun b ↦ MvPolynomial.X (q₀.2, q₀.1, b)
    · clear hoff hdiag hM_entry hM hu₀_deg u₀ M hR₀_off hR₀_diag
      induction R₀ with
      | nil => simp
      | cons q R₀ ih =>
        have ih' := ih fun r hr ↦ hR₀ r (List.mem_cons_of_mem q hr)
        simp_rw [List.map_cons, List.prod_cons, Finset.prod_mul_distrib]
        rw [ih']
        congr 1
        refine (Fintype.prod_equiv (Equiv.addRight d₀)
          (fun z ↦ (MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, zmodFin (z + d₀)) :
            Omega K X (Multiplicative (ZMod p)) p))
          (fun z ↦ (MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, zmodFin z) :
            Omega K X (Multiplicative (ZMod p)) p))
          fun _ ↦ rfl).trans ?_
        exact prod_zmod_eq_prod_fin (M := Omega K X (Multiplicative (ZMod p)) p)
          fun b ↦ MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, b)
  rw [wordToPoly_pow, map_pow]
  change M ^ p = _
  ext i j; by_cases hij : i = j
  · subst hij; simp [hdiag_val i]
  · simp [hoff i j hij, hij]

private lemma evalGenericMatrix_ι_pow_prime_mul {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    (q : X × Multiplicative (ZMod p)) (hq : q.2 ≠ 1) (k : ℕ) :
    evalGenericMatrix K X (zmodCanonicalTuple p) (FreeAlgebra.ι K q ^ (p * k)) =
      ((∏ a : Fin p,
        (MvPolynomial.X (q.2, q.1, a) : Omega K X (Multiplicative (ZMod p)) p)) ^ k) • 1 := by
  have hbase :=
    evalGenericMatrix_u0_pow_prime (K := K) q hq [] (fun _ h ↦ absurd h List.not_mem_nil)
  simp only [FreeMonoid.ofList_nil, mul_one, wordToPoly_pow, wordToPoly_of, List.map_nil,
    List.prod_nil] at hbase
  rw [pow_mul, map_pow, hbase, smul_pow, one_pow]

private lemma evalGenericMatrix_list_ι_pow_prime_mul {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] (c : X × Multiplicative (ZMod p) → ℕ)
    (L : List (X × Multiplicative (ZMod p))) (hL : ∀ q ∈ L, q.2 ≠ 1) :
    evalGenericMatrix K X (zmodCanonicalTuple p)
        (wordToPoly K ((L.map fun q ↦ FreeMonoid.of q ^ (p * c q)).prod)) =
      (L.map fun q ↦ (∏ a : Fin p,
        (MvPolynomial.X (q.2, q.1, a) : Omega K X (Multiplicative (ZMod p)) p)) ^ c q).prod •
          1 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := hL q List.mem_cons_self
    have ih' := ih fun r hr ↦ hL r (List.mem_cons_of_mem q hr)
    rw [List.map_cons, List.prod_cons, wordToPoly_mul, map_mul, wordToPoly_pow, wordToPoly_of,
      evalGenericMatrix_ι_pow_prime_mul q hq (c q), ih', smul_mul_smul_comm, one_mul,
      List.map_cons, List.prod_cons]

private lemma homog_pow_prime_comm_mem_gradedTIdeal {K X : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {u : FreeAlgebra K (X × Multiplicative (ZMod p))}
    (v : FreeAlgebra K (X × Multiplicative (ZMod p)))
    (hu : u ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul (Multiplicative.ofAdd d))) :
    u ^ p * v - v * u ^ p ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  intro val hval; simp only [map_sub, map_mul, sub_eq_zero]
  have hcent := (satisfiesGradedCentralPoly_iff.mp
    (mem_gradedCentralSpace_iff.mp (homog_pow_prime_mem_gradedCentralSpace hd hu))).2 val hval
  exact (Subalgebra.mem_center_iff.mp hcent (FreeAlgebra.lift K val v)).symm

private lemma list_homog_pow_prime_mem_zpSpaceV1_mod_gradedTIdeal {K X : Type*} [CommRing K]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    ∀ F : List (FreeAlgebra K (X × Multiplicative (ZMod p)) × ZMod p),
      F.length ≤ n → F ≠ [] →
      (∀ e ∈ F, e.2 ≠ 0 ∧ e.1 ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
        (Additive.ofMul (Multiplicative.ofAdd e.2))) →
      ∃ m₁ ∈ zpSpaceV1 K X p,
        (F.map fun e ↦ e.1 ^ p).prod - m₁ ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro F hlen hne hF
  match F with
  | [] => exact absurd rfl hne
  | [(u, d)] =>
    rcases hF (u, d) (by simp) with ⟨hd, hu⟩
    exact ⟨u ^ p, homog_pow_prime_mem_zpSpaceV1 hp hd hu, by simp⟩
  | [(u₁, d₁), (u₂, d₂)] =>
    rcases hF (u₁, d₁) (by simp) with ⟨hd₁, hu₁⟩
    rcases hF (u₂, d₂) (by simp) with ⟨hd₂, hu₂⟩
    by_cases h12 : d₁ + d₂ = 0
    · have hne12 : d₁ ≠ d₂ := by
        intro heq
        have h2 : (2 : ZMod p) * d₁ = 0 := by rw [two_mul]; nth_rw 2 [heq]; exact h12
        exact hd₁ ((mul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hp))
      exact ⟨u₁ ^ p * u₂ ^ p, mul_pow_prime_mem_zpSpaceV1_of_ne hp hd₁ hd₂ hne12 hu₁ hu₂, by simp⟩
    · have hdeg12 : u₁ * u₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
          (Additive.ofMul (Multiplicative.ofAdd (d₁ + d₂))) := by
        rw [ofAdd_add, ofMul_mul]; exact SetLike.GradedMul.mul_mem hu₁ hu₂
      refine ⟨(u₁ * u₂) ^ p, homog_pow_prime_mem_zpSpaceV1 hp h12 hdeg12, ?_⟩
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
        pow_prime_mul_sub_mul_pow_prime_mem_gradedTIdeal hd₁ hd₂ h12 hu₁ hu₂
  | (u₁, d₁) :: (u₂, d₂) :: (u₃, d₃) :: rest =>
    rcases hF (u₁, d₁) (by simp) with ⟨hd₁, hu₁⟩
    rcases hF (u₂, d₂) (by simp) with ⟨hd₂, hu₂⟩
    rcases hF (u₃, d₃) (by simp) with ⟨hd₃, hu₃⟩
    have hrest : ∀ e ∈ rest, e.2 ≠ 0 ∧ e.1 ∈ FreeAlgebra.gradedGrading K X
        (Multiplicative (ZMod p)) (Additive.ofMul (Multiplicative.ofAdd e.2)) := fun e he ↦
      hF e (by simp [he])
    let T := gradedTIdeal K X (zmodCanonicalGrading K K p)
    have hred : ∀ (a : FreeAlgebra K (X × Multiplicative (ZMod p))) (da : ZMod p)
        (b : FreeAlgebra K (X × Multiplicative (ZMod p))) (db : ZMod p),
        da ≠ 0 → db ≠ 0 →
        a ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
          (Additive.ofMul (Multiplicative.ofAdd da)) →
        b ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
          (Additive.ofMul (Multiplicative.ofAdd db)) →
        (((u₁, d₁) :: (u₂, d₂) :: (u₃, d₃) :: rest).map fun e ↦ e.1 ^ p).prod -
          a ^ p * (b ^ p * (rest.map fun e ↦ e.1 ^ p).prod) ∈ T →
        ∃ m₁ ∈ zpSpaceV1 K X p,
          (((u₁, d₁) :: (u₂, d₂) :: (u₃, d₃) :: rest).map fun e ↦ e.1 ^ p).prod - m₁ ∈ T := by
      intro a da b db hda hdb ha hb hdiff
      let F' := (a, da) :: (b, db) :: rest
      have hlen' : F'.length < n := by
        dsimp [F']; simp only [List.length_cons] at hlen ⊢; omega
      have hF' : ∀ e ∈ F', e.2 ≠ 0 ∧ e.1 ∈ FreeAlgebra.gradedGrading K X
          (Multiplicative (ZMod p)) (Additive.ofMul (Multiplicative.ofAdd e.2)) := by
        intro e he; rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hda, ha⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨hdb, hb⟩
          · exact hrest e he
      obtain ⟨m₁, hm₁_mem, hm₁_id⟩ := ih F'.length hlen' F' le_rfl (List.cons_ne_nil _ _) hF'
      refine ⟨m₁, hm₁_mem, ?_⟩
      have hm₁_id' : a ^ p * (b ^ p * (rest.map fun e ↦ e.1 ^ p).prod) - m₁ ∈ T := by
        dsimp [F'] at hm₁_id
        simpa only [List.map_cons, List.prod_cons] using hm₁_id
      have hsum := T.add_mem hdiff hm₁_id'
      rwa [sub_add_sub_cancel] at hsum
    by_cases h12 : d₁ + d₂ ≠ 0
    · refine hred (u₁ * u₂) (d₁ + d₂) u₃ d₃ h12 hd₃
        (by rw [ofAdd_add, ofMul_mul]; exact SetLike.GradedMul.mul_mem hu₁ hu₂) hu₃ ?_
      have hfuse := T.mul_mem_right _ (u₃ ^ p * (rest.map fun e ↦ e.1 ^ p).prod)
        (pow_prime_mul_sub_mul_pow_prime_mem_gradedTIdeal hd₁ hd₂ h12 hu₁ hu₂)
      rwa [show (((u₁, d₁) :: (u₂, d₂) :: (u₃, d₃) :: rest).map fun e ↦ e.1 ^ p).prod -
          (u₁ * u₂) ^ p * (u₃ ^ p * (rest.map fun e ↦ e.1 ^ p).prod) =
          (u₁ ^ p * u₂ ^ p - (u₁ * u₂) ^ p) * (u₃ ^ p * (rest.map fun e ↦ e.1 ^ p).prod) by
        simp only [List.map_cons, List.prod_cons]; noncomm_ring]
    · push Not at h12
      by_cases h23 : d₂ + d₃ ≠ 0
      · refine hred u₁ d₁ (u₂ * u₃) (d₂ + d₃) hd₁ h23 hu₁
          (by rw [ofAdd_add, ofMul_mul]; exact SetLike.GradedMul.mul_mem hu₂ hu₃) ?_
        have hfuse := T.mul_mem_left (u₁ ^ p) _ (T.mul_mem_right _ (rest.map fun e ↦ e.1 ^ p).prod
          (pow_prime_mul_sub_mul_pow_prime_mem_gradedTIdeal hd₂ hd₃ h23 hu₂ hu₃))
        rwa [show (((u₁, d₁) :: (u₂, d₂) :: (u₃, d₃) :: rest).map fun e ↦ e.1 ^ p).prod -
            u₁ ^ p * ((u₂ * u₃) ^ p * (rest.map fun e ↦ e.1 ^ p).prod) =
            u₁ ^ p * ((u₂ ^ p * u₃ ^ p - (u₂ * u₃) ^ p) * (rest.map fun e ↦ e.1 ^ p).prod) by
          simp only [List.map_cons, List.prod_cons]; noncomm_ring]
      · push Not at h23
        have hd13_eq : d₁ = d₃ :=
          (eq_neg_of_add_eq_zero_left h12).trans (eq_neg_of_add_eq_zero_right h23).symm
        have h13 : d₁ + d₃ ≠ 0 := by
          rw [← hd13_eq, ← two_mul]; exact mul_ne_zero (two_ne_zero_zmod hp) hd₁
        refine hred (u₁ * u₃) (d₁ + d₃) u₂ d₂ h13 hd₂
          (by rw [ofAdd_add, ofMul_mul]; exact SetLike.GradedMul.mul_mem hu₁ hu₃) hu₂ ?_
        have hcomm := T.mul_mem_left (u₁ ^ p) _ (T.mul_mem_right _ (rest.map fun e ↦ e.1 ^ p).prod
          (homog_pow_prime_comm_mem_gradedTIdeal hd₂ (u₃ ^ p) hu₂))
        have hfuse := T.mul_mem_right _ (u₂ ^ p * (rest.map fun e ↦ e.1 ^ p).prod)
          (pow_prime_mul_sub_mul_pow_prime_mem_gradedTIdeal hd₁ hd₃ h13 hu₁ hu₃)
        have htot := T.add_mem hcomm hfuse
        rwa [show (((u₁, d₁) :: (u₂, d₂) :: (u₃, d₃) :: rest).map fun e ↦ e.1 ^ p).prod -
            (u₁ * u₃) ^ p * (u₂ ^ p * (rest.map fun e ↦ e.1 ^ p).prod) =
            u₁ ^ p * ((u₂ ^ p * u₃ ^ p - u₃ ^ p * u₂ ^ p) * (rest.map fun e ↦ e.1 ^ p).prod) +
              (u₁ ^ p * u₃ ^ p - (u₁ * u₃) ^ p) * (u₂ ^ p * (rest.map fun e ↦ e.1 ^ p).prod) by
          simp only [List.map_cons, List.prod_cons]; noncomm_ring]

private lemma exists_deg_ne_one_of_central {X : Type*} {p : ℕ}
    [Fact p.Prime] {w : FreeMonoid (X × Multiplicative (ZMod p))} (hw : w ≠ 1)
    (hdeg_eq : ∀ a b : Fin p,
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList a =
        genericWordEntryDeg (zmodCanonicalTuple p) w.toList b) :
    ∃ q₀ ∈ w.toList, q₀.2 ≠ 1 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_contra hnone; push Not at hnone
  have hw_ne_nil : w.toList ≠ [] := fun h ↦ hw (FreeMonoid.ext h)
  rcases List.exists_cons_of_ne_nil hw_ne_nil with ⟨q₀, qs, hlist⟩
  have h0_at_0 : genericWordEntryDeg (zmodCanonicalTuple p) w.toList 0 (q₀.2, q₀.1, 0) ≠ 0 := by
    rw [genericWordEntryDeg_def, finsupp_sum_apply]
    let r0 : Fin w.toList.length := ⟨0, by simp [hlist]⟩
    have hterm0 : (Finsupp.single ((w.toList.get r0).2, (w.toList.get r0).1,
        tupleIndexSeq (zmodCanonicalTuple p) (w.toList.map Prod.snd) 0 r0.1) 1)
        (q₀.2, q₀.1, 0) = 1 := by
      simp [r0, hlist, tupleIndexSeq_zero (injective_zmodCanonicalTuple p)]
    have hle := Finset.single_le_sum (f := fun r : Fin w.toList.length ↦
        (Finsupp.single ((w.toList.get r).2, (w.toList.get r).1,
          tupleIndexSeq (zmodCanonicalTuple p) (w.toList.map Prod.snd) 0 r.1) 1)
          (q₀.2, q₀.1, 0))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r0)
    rw [hterm0] at hle
    exact Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos hle)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let oneFin : Fin p := ⟨1, by omega⟩
  have h1_at_0 :
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList oneFin (q₀.2, q₀.1, 0) = 0 := by
    rw [genericWordEntryDeg_def, finsupp_sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hseq1 : tupleIndexSeq (zmodCanonicalTuple p) (w.toList.map Prod.snd) oneFin r.1 =
        oneFin := by
      rw [fin_eq_iff_natCast_zmod_eq, tupleIndexSeq_zmodCanonicalTuple_coe]
      have hprod1 : ((w.toList.map Prod.snd).take r.1).prod = 1 := by
        rw [← List.map_take]
        exact List.prod_eq_one fun g hg ↦ by
          rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩; exact hnone q (List.mem_of_mem_take hq)
      rw [hprod1, toAdd_one, add_zero]
    have hne01 : oneFin ≠ (0 : Fin p) := by simp [oneFin, Fin.ext_iff]
    simp [hseq1, hne01]
  rw [hdeg_eq 0 oneFin, h1_at_0] at h0_at_0
  exact h0_at_0 rfl

private lemma prod_X_fin_pow {K X : Type*} [CommRing K] {p : ℕ}
    (S : Finset (X × Multiplicative (ZMod p))) (c : X × Multiplicative (ZMod p) → ℕ) :
    (∏ q ∈ S, (∏ a : Fin p, MvPolynomial.X (q.2, q.1, a) :
        Omega K X (Multiplicative (ZMod p)) p) ^ c q) =
      MvPolynomial.monomial
        (∑ q ∈ S, ∑ a : Fin p, Finsupp.single (q.2, q.1, a) (c q)) (1 : K) := by
  classical
  have hX_mon : ∀ v : GenericVar (Multiplicative (ZMod p)) X p,
      (MvPolynomial.X v : Omega K X (Multiplicative (ZMod p)) p) =
        MvPolynomial.monomial (Finsupp.single v 1) 1 := by
    intro v; ext d; simp [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, eq_comm]
  have hX_mono : ∀ (q : X × Multiplicative (ZMod p)) (k : ℕ),
      (∏ a : Fin p, MvPolynomial.X (q.2, q.1, a) : Omega K X (Multiplicative (ZMod p)) p) ^ k =
        MvPolynomial.monomial (∑ a : Fin p, Finsupp.single (q.2, q.1, a) k) 1 := by
    intro q k
    have h1 : (∏ a : Fin p, MvPolynomial.X (q.2, q.1, a) :
        Omega K X (Multiplicative (ZMod p)) p) =
        MvPolynomial.monomial (∑ a : Fin p, Finsupp.single (q.2, q.1, a) 1) 1 := by
      induction (Finset.univ : Finset (Fin p)) using Finset.induction with
      | empty => simp
      | @insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs,
          hX_mon, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [h1, MvPolynomial.monomial_pow, one_pow, Finset.smul_sum]
    simp [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hX_mono]
  induction S using Finset.induction with
  | empty => simp
  | @insert q s hqs ihs =>
    rw [Finset.prod_insert hqs, Finset.sum_insert hqs, ihs,
      MvPolynomial.monomial_mul_monomial, mul_one]

/-- **Lemma 8.12 (`\label{felipe22}`, `main.tex:1148-1197`)**:
Over an infinite integral domain `K` with infinite alphabet `X` and prime `p`, every non-empty
$\mathbb{Z}_p$-graded central monomial `w ≠ 1` is congruent modulo $T_{\mathbb{Z}_p}(M_p(K))$ to
some element `m₁ ∈ zpSpaceV1 K X p`. -/
theorem wordToPoly_mem_zpSpaceV1_mod_gradedTIdeal_of_mem_gradedCentralSpace
    {K X : Type*} [CommRing K] [IsDomain K] [Infinite K] [Infinite X] {p : ℕ} [Fact p.Prime]
    {w : FreeMonoid (X × Multiplicative (ZMod p))} (hw : w ≠ 1)
    (hwC : wordToPoly K w ∈ gradedCentralSpace K X (zmodCanonicalGrading K K p)) :
    ∃ m₁ ∈ zpSpaceV1 K X p,
      wordToPoly K w - m₁ ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hwG := hwC
  rw [gradedCentralSpace_matrix_eq_generic (injective_zmodCanonicalTuple p),
    mem_gradedCentralSpace_generic_iff (injective_zmodCanonicalTuple p)] at hwG
  have hscal := hwG.2
  rw [isScalarDiagMatrix_def] at hscal
  have hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) w = 1 := by
    have h0b : evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w) 0
        (tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple w) 0 w.toList.length) ≠ 0 := by
      rw [evalGenericMatrix_wordToPoly_apply (injective_zmodCanonicalTuple p), ite_eq_left]
      · exact genericWordEntryMonomial_ne_zero _ _ _
      · exact ⟨mem_tupleIndexFinset_iff.mpr
          (by rw [tupleIndexSet_zmodCanonicalTuple]; trivial), rfl⟩
    have hb0 : tupleIndexSeq (zmodCanonicalTuple p) (wordDegTuple w) 0 w.toList.length = 0 := by
      by_contra hne; exact h0b (hscal.1 0 _ (Ne.symm hne))
    have hcoe := tupleIndexSeq_zmodCanonicalTuple_coe (n := p) (wordDegTuple w) 0 w.toList.length
    rw [hb0] at hcoe
    have htake : (wordDegTuple w).take w.toList.length = wordDegTuple w := by
      rw [← length_wordDegTuple w]; exact List.take_length
    rw [htake, prod_wordDegTuple] at hcoe
    exact Multiplicative.toAdd.injective (by simpa using hcoe.symm)
  obtain ⟨_, hw_diag⟩ := evalGenericMatrix_wordToPoly_diag_of_deg_one (K := K) hwdeg
  have hdeg_eq : ∀ a b : Fin p,
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList a =
        genericWordEntryDeg (zmodCanonicalTuple p) w.toList b := by
    intro a b
    have heq := hscal.2 a b
    rw [hw_diag a, hw_diag b, genericWordEntryMonomial_def, genericWordEntryMonomial_def] at heq
    have hc := congr_arg (fun P : Omega K X (Multiplicative (ZMod p)) p ↦
      P.coeff (genericWordEntryDeg (zmodCanonicalTuple p) w.toList a)) heq
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hc; exact one_ne_zero hc
  rcases exists_deg_ne_one_of_central hw hdeg_eq with ⟨q₀, hq₀_mem, hq₀_ne⟩
  have hdvd_cnt : ∀ (q : X × Multiplicative (ZMod p)) (a : Fin p),
      w.toList.count q =
        p * genericWordEntryDeg (zmodCanonicalTuple p) w.toList 0 (q.2, q.1, a) := by
    intro q a
    have hsum := sum_genericWordEntryDeg_zmodCanonicalTuple w.toList q a
    have hconst :
        (∑ b : Fin p, genericWordEntryDeg (zmodCanonicalTuple p) w.toList b (q.2, q.1, a)) =
          p * genericWordEntryDeg (zmodCanonicalTuple p) w.toList 0 (q.2, q.1, a) := by
      rw [Finset.sum_congr rfl fun b _ ↦ by rw [hdeg_eq b 0], Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    exact hsum.symm.trans hconst
  let c : X × Multiplicative (ZMod p) → ℕ := fun q ↦ w.toList.count q / p
  have hc_deg : ∀ q a,
      genericWordEntryDeg (zmodCanonicalTuple p) w.toList 0 (q.2, q.1, a) = c q := by
    intro q a; dsimp [c]; rw [hdvd_cnt q a, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have hc_pos : ∀ q ∈ w.toList, 0 < c q := fun q hq ↦ by
    have h1 : 0 < p * c q := by
      rw [← hc_deg q 0, ← hdvd_cnt q 0]; exact List.count_pos_iff.mpr hq
    exact Nat.pos_of_mul_pos_left h1
  let S : Finset (X × Multiplicative (ZMod p)) := w.toList.toFinset
  let S₀ : Finset (X × Multiplicative (ZMod p)) := S.filter (fun q ↦ q.2 = 1)
  let S₁ : Finset (X × Multiplicative (ZMod p)) := (S.erase q₀).filter (fun q ↦ q.2 ≠ 1)
  let L₀ := S₀.toList
  let L₁ := S₁.toList
  let R₀ : List (X × Multiplicative (ZMod p)) := (L₀.map fun q ↦ List.replicate (c q) q).flatten
  have hR₀_one : ∀ q ∈ R₀, q.2 = 1 := by
    intro q hq; simp only [R₀, List.mem_flatten, List.mem_map] at hq
    rcases hq with ⟨_, ⟨r, hr, rfl⟩, hqr⟩; rcases List.mem_replicate.mp hqr with ⟨_, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2
  let u₀ := FreeMonoid.of q₀ * FreeMonoid.ofList R₀
  let w' := u₀ ^ p * FreeMonoid.of q₀ ^ (p * (c q₀ - 1)) *
    (L₁.map fun q ↦ FreeMonoid.of q ^ (p * c q)).prod
  have hL₁_ne : ∀ q ∈ L₁, q.2 ≠ 1 := fun q hq ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
  have hprod_L₁ := evalGenericMatrix_list_ι_pow_prime_mul (K := K) c L₁ hL₁_ne
  have hw'_00 : evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w') 0 0 =
      ∏ q ∈ S, (∏ a : Fin p, MvPolynomial.X (q.2, q.1, a)) ^ c q := by
    have hM₁ := evalGenericMatrix_u0_pow_prime (K := K) q₀ hq₀_ne R₀ hR₀_one
    have hM₂ := evalGenericMatrix_ι_pow_prime_mul (K := K) q₀ hq₀_ne (c q₀ - 1)
    have hw'_mul : evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w') =
        evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K (u₀ ^ p)) *
          evalGenericMatrix K X (zmodCanonicalTuple p)
            (wordToPoly K (FreeMonoid.of q₀ ^ (p * (c q₀ - 1)))) *
          evalGenericMatrix K X (zmodCanonicalTuple p)
            (wordToPoly K ((L₁.map fun q ↦ FreeMonoid.of q ^ (p * c q)).prod)) := by
      dsimp [w']; simp [wordToPoly_mul, map_mul]
    rw [hw'_mul, show u₀ ^ p = (FreeMonoid.of q₀ * FreeMonoid.ofList R₀) ^ p from rfl, hM₁,
      wordToPoly_pow, wordToPoly_of, hM₂, hprod_L₁, smul_mul_smul_comm, smul_mul_smul_comm,
      one_mul, one_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hR₀_prod : (R₀.map fun q ↦
        ∏ a : Fin p, (MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, a) :
          Omega K X (Multiplicative (ZMod p)) p)).prod =
        ∏ q ∈ S₀, (∏ a : Fin p, (MvPolynomial.X (q.2, q.1, a) :
          Omega K X (Multiplicative (ZMod p)) p)) ^ c q := by
      have h1 : (R₀.map fun q ↦
          ∏ a : Fin p, (MvPolynomial.X ((1 : Multiplicative (ZMod p)), q.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)).prod =
          (L₀.map fun q ↦ (∏ a : Fin p, (MvPolynomial.X (q.2, q.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)) ^ c q).prod := by
        simp only [R₀, List.map_flatten, List.prod_flatten, List.map_map]
        congr 1; refine List.map_congr_left fun q hq ↦ ?_
        have hq1 : q.2 = 1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
        simp [Function.comp_def, List.map_replicate, List.prod_replicate, hq1]
      rw [h1, ← List.prod_toFinset _ S₀.nodup_toList]; simp
    have hL₁_prod :
        (L₁.map fun q ↦ (∏ a : Fin p, (MvPolynomial.X (q.2, q.1, a) :
          Omega K X (Multiplicative (ZMod p)) p)) ^ c q).prod =
          ∏ q ∈ S₁, (∏ a : Fin p, (MvPolynomial.X (q.2, q.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)) ^ c q := by
      rw [← List.prod_toFinset _ S₁.nodup_toList]; simp
    rw [hR₀_prod, hL₁_prod]
    have hc₀ := hc_pos q₀ hq₀_mem
    have hpow_q₀ :
        (∏ a : Fin p, (MvPolynomial.X (q₀.2, q₀.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)) *
          (∏ a : Fin p, (MvPolynomial.X (q₀.2, q₀.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)) ^ (c q₀ - 1) =
          (∏ a : Fin p, (MvPolynomial.X (q₀.2, q₀.1, a) :
            Omega K X (Multiplicative (ZMod p)) p)) ^ c q₀ := by
      nth_rw 1 [← pow_one (∏ a : Fin p, (MvPolynomial.X (q₀.2, q₀.1, a) :
        Omega K X (Multiplicative (ZMod p)) p))]
      rw [← pow_add, Nat.add_sub_of_le hc₀]
    have hS_part : S = insert q₀ (S₀ ∪ S₁) := by
      ext q; simp only [S, S₀, S₁, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, List.mem_toFinset]
      by_cases hq : q = q₀
      · subst hq; simp [hq₀_mem]
      · by_cases hq1 : q.2 = 1 <;> simp [hq, hq1]
    have hq₀_not : q₀ ∉ S₀ ∪ S₁ := by
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, ne_eq, not_or]
      exact ⟨fun h ↦ hq₀_ne h.2, fun h ↦ h.1.1 trivial⟩
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun q hq0 hq1 ↦
      (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq0).2
    rw [hS_part, Finset.prod_insert hq₀_not, Finset.prod_union hdisj, ← hpow_q₀]; ring
  have hw_00_eq : evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w) 0 0 =
      evalGenericMatrix K X (zmodCanonicalTuple p) (wordToPoly K w') 0 0 := by
    rw [hw_diag 0, hw'_00, genericWordEntryMonomial_def, prod_X_fin_pow]
    refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : K)) ?_
    ext ⟨g, x, a⟩
    rw [finsupp_sum_apply, hc_deg (x, g) a]
    by_cases hmem : (x, g) ∈ S
    · rw [Finset.sum_eq_single (x, g)]
      · rw [finsupp_sum_apply, Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          exact Finsupp.single_apply_eq_zero.mpr
            fun heq ↦ absurd (congr_arg Prod.snd (congr_arg Prod.snd heq)).symm hba
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · intro q _ hq; rw [finsupp_sum_apply, Finset.sum_eq_zero]; intro b _
        have hne : (q.2, q.1, b) ≠ (g, x, a) := fun heq ↦
          hq (Prod.ext (congr_arg (fun t ↦ t.2.1) heq) (congr_arg Prod.fst heq))
        exact Finsupp.single_apply_eq_zero.mpr fun heq ↦ absurd heq.symm hne
      · intro hnot; exact absurd hmem hnot
    · have hcnt0 : w.toList.count (x, g) = 0 :=
        List.count_eq_zero.mpr (by simpa [S] using hmem)
      simp only [c, hcnt0, Nat.zero_div]
      rw [Finset.sum_eq_zero]; intro q _; rw [finsupp_sum_apply, Finset.sum_eq_zero]; intro b _
      have hne : (q.2, q.1, b) ≠ (g, x, a) := fun heq ↦ hmem <| by
        have : q = (x, g) := Prod.ext (congr_arg (fun t ↦ t.2.1) heq) (congr_arg Prod.fst heq)
        rwa [← this]
      exact Finsupp.single_apply_eq_zero.mpr fun heq ↦ absurd heq.symm hne
  have hw_sub_w' : wordToPoly K w - wordToPoly K w' ∈
      gradedTIdeal K X (zmodCanonicalGrading K K p) :=
    idealJ1_le_gradedTIdeal_elementary (injective_zmodCanonicalTuple p)
      (wordToPoly_sub_mem_idealJ1_of_evalGenericMatrix_eq (injective_zmodCanonicalTuple p)
        hw_00_eq (by rw [hw_diag 0]; exact genericWordEntryMonomial_ne_zero _ _ _))
  have hu₀_deg : wordToPoly K u₀ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
      (Additive.ofMul q₀.2) := by
    have hR₀_deg :
        FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) (FreeMonoid.ofList R₀) = 1 := by
      rw [FreeMonoid.gradedWordDeg_ofList]
      exact List.prod_eq_one fun g hg ↦ by
        rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩; exact hR₀_one q hq
    have hu₀_word : FreeMonoid.gradedWordDeg (Multiplicative (ZMod p)) u₀ = q₀.2 := by
      rw [FreeMonoid.gradedWordDeg_mul, FreeMonoid.gradedWordDeg_of, hR₀_deg, mul_one]
    simpa [hu₀_word] using wordToPoly_mem_gradedGrading (R := K) u₀
  let F : List (FreeAlgebra K (X × Multiplicative (ZMod p)) × ZMod p) :=
    (wordToPoly K u₀, Multiplicative.toAdd q₀.2) ::
      List.replicate (c q₀ - 1) (FreeAlgebra.ι K q₀, Multiplicative.toAdd q₀.2) ++
      (L₁.map fun q ↦
        List.replicate (c q) (FreeAlgebra.ι K q, Multiplicative.toAdd q.2)).flatten
  have hF_ne : F ≠ [] := by simp [F]
  have hF_mem : ∀ e ∈ F, e.2 ≠ 0 ∧ e.1 ∈ FreeAlgebra.gradedGrading K X
      (Multiplicative (ZMod p)) (Additive.ofMul (Multiplicative.ofAdd e.2)) := by
    intro e he
    simp only [F, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate,
      List.mem_flatten, List.mem_map] at he
    rcases he with rfl | ⟨_, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, hrep⟩
    · exact ⟨fun h0 ↦ hq₀_ne (Multiplicative.toAdd.injective h0), by simpa using hu₀_deg⟩
    · exact ⟨fun h0 ↦ hq₀_ne (Multiplicative.toAdd.injective h0),
        by simpa using FreeAlgebra.ι_mem_gradedGrading (R := K) q₀.1 q₀.2⟩
    · rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
      exact ⟨fun h0 ↦ hL₁_ne q hq (Multiplicative.toAdd.injective h0),
        by simpa using FreeAlgebra.ι_mem_gradedGrading (R := K) q.1 q.2⟩
  have hF_prod : wordToPoly K w' = (F.map fun e ↦ e.1 ^ p).prod := by
    dsimp [F, w']
    rw [wordToPoly_mul, wordToPoly_mul, wordToPoly_pow, wordToPoly_pow, wordToPoly_of]
    simp only [List.map_cons, List.map_append, List.map_replicate,
      List.map_flatten, List.map_map, List.prod_cons, List.prod_append, List.prod_replicate,
      List.prod_flatten, Function.comp_def, ← pow_mul, mul_assoc]
    congr 2
    have hword_L₁ : wordToPoly K ((L₁.map fun q ↦ FreeMonoid.of q ^ (p * c q)).prod) =
        (L₁.map fun q ↦ FreeAlgebra.ι K q ^ (p * c q)).prod := by
      clear hF_ne hF_mem hL₁_ne hprod_L₁
      induction L₁ with
      | nil => simp
      | cons q L₁ ih =>
        simp only [List.map_cons, List.prod_cons, wordToPoly_mul, wordToPoly_pow,
          wordToPoly_of, ih]
    rw [hword_L₁]
  have hw'_zp : ∃ m₁ ∈ zpSpaceV1 K X p,
      wordToPoly K w' - m₁ ∈ gradedTIdeal K X (zmodCanonicalGrading K K p) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hF_prod2 : wordToPoly K w' =
          ((List.finRange F.length).map fun i ↦ (F.get i).1 ^ (2 * 1)).prod := by
        rw [hF_prod]
        conv_lhs => rw [← List.map_get_finRange (l := F), List.map_map]
        simp [Function.comp_def]
      rw [hF_prod2]
      refine prod_pow_two_mul_mem_zpSpaceV1_mod_gradedTIdeal
        (List.length_pos_of_ne_nil hF_ne) (fun i ↦ (F.get i).1) (fun i ↦ ?_) (fun _ ↦ 1)
        (fun _ ↦ Nat.one_pos)
      have hmem := hF_mem _ (List.get_mem F i)
      rw [zmodTwo_ne_zero_eq_one _ hmem.1] at hmem
      exact hmem.2
    · rw [hF_prod]
      exact list_homog_pow_prime_mem_zpSpaceV1_mod_gradedTIdeal
        (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)) F.length F le_rfl hF_ne hF_mem
  rcases hw'_zp with ⟨m₁, hm₁_mem, hm₁_id⟩
  refine ⟨m₁, hm₁_mem, ?_⟩
  have hsum := (gradedTIdeal K X (zmodCanonicalGrading K K p)).add_mem hw_sub_w' hm₁_id
  rwa [sub_add_sub_cancel] at hsum

end Lemma812

end Papers.arxiv_1403_4201
