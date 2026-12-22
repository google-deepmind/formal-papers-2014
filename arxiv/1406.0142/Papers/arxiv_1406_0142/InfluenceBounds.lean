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
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1406_0142.Basic
public import Papers.arxiv_1406_0142.Dimension
public import Papers.arxiv_1406_0142.Influence
public import Papers.arxiv_1406_0142.Norms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1406_0142.Orthogonal
import Papers.arxiv_1406_0142.TopSets

/-!
# Total Influence, Transposition Formulae, and Poincaré Inequality (§5)

This module completes Section 5 of Filmus (2014):

* `partialTotalInfluence` (`Inf^m[f]`) and `totalInfluence` (`Inf[f]`) (Definition 5.1);
* **Lemma 5.2** (`influence_important_coords`): existence of `O(Inf[f]/τ)` important coordinates;
* **Lemma 5.3** (`rename_swap_chiB_of_not_mem`, `rename_swap_chiB_of_mem_both`,
  `rename_swap_chiB_of_mem_left`, `rename_swap_chiB_of_mem_right`, `rename_swap_harmonic`):
  explicit formula for `f^{(m m+1)}` in the Young–Fourier basis;
* **Lemma 5.4** (`sum_transpositions_lt`): `∑_{i < m} f^{(i m)}` diagonalized in the basis;
* **Lemma 5.5** (`sum_transpositions_le`, `partialTotalInfluence_eq`, `totalInfluence_eq`):
  explicit formula for `Inf^m[f]` and `Inf[f]`;
* **Lemma 5.6** (`poincare_inequality`): `Var[f] ≤ Inf[f] ≤ d · Var[f]`.
-/

public section

open MvPolynomial Equiv Finset

namespace Papers.arxiv_1406_0142

variable {n : ℕ}

/-! ## Total influence (Definition 5.1) -/

/-- The `m`-th total influence `Inf^m[f] = (1/m) ∑_{0 ≤ i < j < m} Inf_{ij}[f]`
(Definition 5.1). For `m = 0`, returns `0`. -/
@[expose] noncomputable def partialTotalInfluence (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (m : ℕ)
    (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  if m = 0 then 0 else
    (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) < m then influence E i j f else 0) / m

/-- The total influence `Inf[f] = Inf^n[f] = (1/n) ∑_{i < j} Inf_{ij}[f]` (Definition 5.1). -/
@[expose] noncomputable def totalInfluence (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  partialTotalInfluence E n f

theorem influence_nonneg {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) : 0 ≤ influence E i j f := by
  rw [influence_def]
  exact div_nonneg (hE.sq_nonneg _) (by norm_num)

theorem partialTotalInfluence_nonneg {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (m : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    0 ≤ partialTotalInfluence E m f := by
  rw [partialTotalInfluence]
  split_ifs with hm
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      (Nat.cast_nonneg m)
    split_ifs
    · exact influence_nonneg hE i j f
    · exact le_rfl

theorem totalInfluence_nonneg {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (f : MvPolynomial (Fin n) ℝ) :
    0 ≤ totalInfluence E f :=
  partialTotalInfluence_nonneg hE n f

/-! ## Lemma 5.2: Important coordinates -/

private theorem influence_self {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (i : Fin n)
    (f : MvPolynomial (Fin n) ℝ) : influence E i i f = 0 := by
  simp [influence_def]

private theorem two_mul_n_mul_totalInfluence {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (f : MvPolynomial (Fin n) ℝ) :
    2 * (n : ℝ) * totalInfluence E f =
      ∑ i : Fin n, ∑ j : Fin n, influence E i j f := by
  rw [totalInfluence, partialTotalInfluence]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [hn.ne', ↓reduceIte, Fin.isLt, and_true]
  rw [mul_assoc, mul_div_cancel₀ _ hn0]
  have hlt : ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) < (j : ℕ) then influence E i j f else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if (j : ℕ) < (i : ℕ) then influence E i j f else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [influence_comm]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, influence E i j f =
      (∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) < (j : ℕ) then influence E i j f else 0)) +
      (∑ i : Fin n, ∑ j : Fin n, (if (j : ℕ) < (i : ℕ) then influence E i j f else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · simp [h, not_lt.mpr h.le]
    · have hij : i = j := Fin.ext h
      subst hij
      simp [influence_self]
    · simp [h, not_lt.mpr h.le]
  linarith

private def IsMatching (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (f : MvPolynomial (Fin n) ℝ)
    (τ : ℝ) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ M, p.1 < p.2 ∧ τ ≤ influence E p.1 p.2 f) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

private noncomputable instance (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (f : MvPolynomial (Fin n) ℝ) (τ : ℝ) :
    DecidablePred (IsMatching E f τ) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- **Lemma 5.2** (`lem:important`). For every `f` and `τ > 0`, there exists a set `S ⊆ Fin n`
of size at most `18 * Inf[f] / τ` such that `Inf_{ij}[f] < τ` whenever `i, j ∉ S`. -/
theorem influence_important_coords {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (f : MvPolynomial (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ S : Finset (Fin n),
      (S.card : ℝ) ≤ 18 * totalInfluence E f / τ ∧
      ∀ i ∉ S, ∀ j ∉ S, influence E i j f < τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, ?_, fun i ↦ Fin.elim0 i⟩
    simp [totalInfluence, partialTotalInfluence]
  let cands : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.powerset.filter (IsMatching E f τ)
  have hne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M, hMcands, hMmax⟩ := Finset.exists_max_image cands Finset.card hne
  have hM : IsMatching E f τ M := (Finset.mem_filter.mp hMcands).2
  let S : Finset (Fin n) := M.biUnion fun p ↦ {p.1, p.2}
  refine ⟨S, ?_, ?_⟩
  · have hScard : S.card ≤ 2 * M.card := by
      calc S.card
          ≤ ∑ p ∈ M, ({p.1, p.2} : Finset (Fin n)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ M, 2 := Finset.sum_le_sum fun p _ ↦ Finset.card_le_two
        _ = 2 * M.card := by simp [mul_comm]
    have hdisj_S : ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
        Disjoint ({p.1, p.2} : Finset (Fin n)) {q.1, q.2} := by
      intro p hp q hq hpq
      have h := hM.2 p hp q hq hpq
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h1 | h1 <;> simp_all
    let rowSum : Fin n → ℝ := fun u ↦ ∑ v : Fin n, influence E u v f
    have hrow_nn : ∀ u : Fin n, 0 ≤ rowSum u := fun u ↦
      Finset.sum_nonneg fun v _ ↦ influence_nonneg hE u v f
    have hpair_lb : ∀ p ∈ M, (2 / 9 : ℝ) * n * τ ≤ rowSum p.1 + rowSum p.2 := by
      intro p hp
      have hp12 : p.1 < p.2 := (hM.1 p hp).1
      have hpτ : τ ≤ influence E p.1 p.2 f := (hM.1 p hp).2
      have htri : ∀ k : Fin n, k ∉ ({p.1, p.2} : Finset (Fin n)) →
          (2 / 9 : ℝ) * τ ≤ influence E p.1 k f + influence E p.2 k f := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h := influence_triangle hE f hp12.ne (Ne.symm hk.1) (Ne.symm hk.2)
        linarith
      have hsum_diff : (∑ k ∈ Finset.univ \ ({p.1, p.2} : Finset (Fin n)),
          (influence E p.1 k f + influence E p.2 k f)) ≥
          ((n - 2 : ℕ) : ℝ) * ((2 / 9 : ℝ) * τ) := by
        calc ((n - 2 : ℕ) : ℝ) * ((2 / 9 : ℝ) * τ)
            ≤ ((Finset.univ \ ({p.1, p.2} : Finset (Fin n))).card : ℝ) * ((2 / 9 : ℝ) * τ) := by
              gcongr
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                Finset.card_pair hp12.ne]
          _ = ∑ _ ∈ Finset.univ \ ({p.1, p.2} : Finset (Fin n)), ((2 / 9 : ℝ) * τ) := by
              simp [mul_comm]
          _ ≤ ∑ k ∈ Finset.univ \ ({p.1, p.2} : Finset (Fin n)),
                (influence E p.1 k f + influence E p.2 k f) :=
              Finset.sum_le_sum fun k hk ↦ htri k (Finset.mem_sdiff.mp hk).2
      have hsplit_row : rowSum p.1 + rowSum p.2 =
          (influence E p.1 p.2 f + influence E p.2 p.1 f) +
          ∑ k ∈ Finset.univ \ ({p.1, p.2} : Finset (Fin n)),
            (influence E p.1 k f + influence E p.2 k f) := by
        have huniv : Finset.univ =
            ({p.1, p.2} : Finset (Fin n)) ∪ (Finset.univ \ {p.1, p.2}) := by
          ext x; simp
        have hdisj : Disjoint ({p.1, p.2} : Finset (Fin n)) (Finset.univ \ {p.1, p.2}) :=
          disjoint_sdiff_self_right
        rw [← Finset.sum_add_distrib]
        conv_lhs => rw [huniv, Finset.sum_union hdisj]
        rw [Finset.sum_pair hp12.ne, influence_self, influence_self, zero_add, add_zero]
        ring
      rw [hsplit_row, influence_comm E p.1 p.2]
      rcases le_or_gt n 2 with hn2 | hn2
      · have hn_le : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
        have hnn : 0 ≤ ∑ k ∈ Finset.univ \ ({p.1, p.2} : Finset (Fin n)),
            (influence E p.1 k f + influence E p.2 k f) :=
          Finset.sum_nonneg fun k _ ↦
            add_nonneg (influence_nonneg hE p.1 k f) (influence_nonneg hE p.2 k f)
        nlinarith
      · have hn_sub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hn_sub] at hsum_diff
        linarith
    have hsum_M : (M.card : ℝ) * ((2 / 9 : ℝ) * n * τ) ≤ ∑ u ∈ S, rowSum u := by
      calc (M.card : ℝ) * ((2 / 9 : ℝ) * n * τ)
          = ∑ _ ∈ M, ((2 / 9 : ℝ) * n * τ) := by simp [mul_comm]
        _ ≤ ∑ p ∈ M, (rowSum p.1 + rowSum p.2) := Finset.sum_le_sum fun p hp ↦ hpair_lb p hp
        _ = ∑ p ∈ M, ∑ u ∈ ({p.1, p.2} : Finset (Fin n)), rowSum u := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [Finset.sum_pair (hM.1 p hp).1.ne]
        _ = ∑ u ∈ S, rowSum u := by
            symm
            exact Finset.sum_biUnion (fun p hp q hq hpq ↦ hdisj_S p hp q hq hpq)
    have hsum_all : ∑ u ∈ S, rowSum u ≤ 2 * (n : ℝ) * totalInfluence E f := by
      rw [two_mul_n_mul_totalInfluence]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun u _ _ ↦ hrow_nn u)
    have hM_bound : (M.card : ℝ) * ((2 / 9 : ℝ) * n * τ) ≤ 2 * (n : ℝ) * totalInfluence E f :=
      hsum_M.trans hsum_all
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM_le : (M.card : ℝ) ≤ 9 * totalInfluence E f / τ := by
      rw [le_div_iff₀ hτ]
      have : (n : ℝ) * ((M.card : ℝ) * (2 / 9) * τ) ≤ (n : ℝ) * (2 * totalInfluence E f) := by
        linarith
      have h1 : (M.card : ℝ) * (2 / 9) * τ ≤ 2 * totalInfluence E f :=
        le_of_mul_le_mul_left this hn_pos
      linarith
    have hScard_real : (S.card : ℝ) ≤ 2 * (M.card : ℝ) := by exact_mod_cast hScard
    calc (S.card : ℝ)
        ≤ 2 * (M.card : ℝ) := hScard_real
      _ ≤ 2 * (9 * totalInfluence E f / τ) := by linarith
      _ = 18 * totalInfluence E f / τ := by ring
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [influence_self]; exact hτ
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · by_contra hge
      push Not at hge
      have hins : insert (i, j) M ∈ cands := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpM
          · exact ⟨hlt, hge⟩
          · exact hM.1 p hpM
        · intro p hp q hq hpq
          have hdisj_p : ∀ r ∈ M, i ≠ r.1 ∧ i ≠ r.2 ∧ j ≠ r.1 ∧ j ≠ r.2 := by
            intro r hr
            have hi' : i ∉ ({r.1, r.2} : Finset (Fin n)) := fun h ↦
              hi (Finset.mem_biUnion.mpr ⟨r, hr, h⟩)
            have hj' : j ∉ ({r.1, r.2} : Finset (Fin n)) := fun h ↦
              hj (Finset.mem_biUnion.mpr ⟨r, hr, h⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi' hj'
            exact ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩
          rcases Finset.mem_insert.mp hp with rfl | hpM <;>
            rcases Finset.mem_insert.mp hq with rfl | hqM
          · exact absurd rfl hpq
          · exact hdisj_p q hqM
          · obtain ⟨a, b, c, d⟩ := hdisj_p p hpM
            exact ⟨a.symm, c.symm, b.symm, d.symm⟩
          · exact hM.2 p hpM q hqM hpq
      have hnot : (i, j) ∉ M := fun h ↦
        hi (Finset.mem_biUnion.mpr ⟨(i, j), h, Finset.mem_insert_self _ _⟩)
      have hle := hMmax (insert (i, j) M) hins
      rw [Finset.card_insert_of_notMem hnot] at hle
      omega
    · by_contra hge
      push Not at hge
      rw [influence_comm] at hge
      have hins : insert (j, i) M ∈ cands := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpM
          · exact ⟨hgt, hge⟩
          · exact hM.1 p hpM
        · intro p hp q hq hpq
          have hdisj_p : ∀ r ∈ M, j ≠ r.1 ∧ j ≠ r.2 ∧ i ≠ r.1 ∧ i ≠ r.2 := by
            intro r hr
            have hj' : j ∉ ({r.1, r.2} : Finset (Fin n)) := fun h ↦
              hj (Finset.mem_biUnion.mpr ⟨r, hr, h⟩)
            have hi' : i ∉ ({r.1, r.2} : Finset (Fin n)) := fun h ↦
              hi (Finset.mem_biUnion.mpr ⟨r, hr, h⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj' hi'
            exact ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩
          rcases Finset.mem_insert.mp hp with rfl | hpM <;>
            rcases Finset.mem_insert.mp hq with rfl | hqM
          · exact absurd rfl hpq
          · exact hdisj_p q hqM
          · obtain ⟨a, b, c, d⟩ := hdisj_p p hpM
            exact ⟨a.symm, c.symm, b.symm, d.symm⟩
          · exact hM.2 p hpM q hqM hpq
      have hnot : (j, i) ∉ M := fun h ↦
        hj (Finset.mem_biUnion.mpr ⟨(j, i), h, Finset.mem_insert_self _ _⟩)
      have hle := hMmax (insert (j, i) M) hins
      rw [Finset.card_insert_of_notMem hnot] at hle
      omega

/-! ## Lemma 5.3: Action of an adjacent transposition on `χ_B` and `f ∈ H_n` -/

theorem rename_chiAB {d : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Fin d → Fin n) :
    rename σ (chiAB A B : MvPolynomial (Fin n) ℝ) = chiAB (σ ∘ A) (σ ∘ B) := by
  simp [chiAB_def, map_prod, map_sub, rename_X]

theorem chiB_eq_zero_of_not_isTopSet {d : ℕ} {B : Fin d → Fin n}
    (hBmono : StrictMono B) (hnot : ¬ IsTopSet B) :
    (chiB B : MvPolynomial (Fin n) ℝ) = 0 := by
  have hempty : lowerSeqs B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨hAi, hAB, hAlt⟩ := mem_lowerSeqs.mp hA
    have hAlt' := seqLT_iff.mp hAlt
    have hfail : ∃ k : Fin d, (B k : ℕ) < 2 * k.1 + 1 := by
      by_contra hall
      push Not at hall
      exact hnot (isTopSet_iff.mpr ⟨hBmono, hall⟩)
    obtain ⟨k, hk⟩ := hfail
    let S_A : Finset (Fin n) := (Finset.univ.filter fun j : Fin d ↦ j ≤ k).image A
    let S_B : Finset (Fin n) := (Finset.univ.filter fun j : Fin d ↦ j < k).image B
    let U : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < (B k : ℕ)
    have hSA_sub : S_A ⊆ U := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h1 : A j < B j := hAlt' j
      have h2 : B j ≤ B k := hBmono.monotone hj
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h1 h2
    have hSB_sub : S_B ⊆ U := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hBmono hj
    have hdisj : Disjoint S_A S_B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hxB
      exact seqDisjoint_iff.mp hAB j₁ j₂ h.symm
    have hcard_union : (S_A ∪ S_B).card ≤ U.card :=
      Finset.card_le_card (Finset.union_subset hSA_sub hSB_sub)
    rw [Finset.card_union_of_disjoint hdisj] at hcard_union
    have hcard_A : S_A.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective _ hAi]
      have : Finset.univ.filter (fun j : Fin d ↦ j ≤ k) = Finset.Iic k := by ext j; simp
      rw [this, Fin.card_Iic]
    have hcard_B : S_B.card = k.1 := by
      rw [Finset.card_image_of_injective _ hBmono.injective]
      have : Finset.univ.filter (fun j : Fin d ↦ j < k) = Finset.Iio k := by ext j; simp
      rw [this, Fin.card_Iio]
    have hcard_U : U.card ≤ (B k : ℕ) := by
      calc U.card
          ≤ (Finset.Iio (B k)).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hx ⊢
            exact hx
        _ = (B k : ℕ) := Fin.card_Iio (B k)
    omega
  rw [chiB_def, hempty, Finset.sum_empty]

theorem swap_lt_iff_of_ne {m : ℕ} (hm : m + 1 < n) {a b : Fin n}
    (_hb1 : (b : ℕ) ≠ m) (_hb2 : (b : ℕ) ≠ m + 1) :
    Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ a < b ↔ a < b := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  by_cases ha1 : a = xm
  · subst ha1
    simp only [xm, Equiv.swap_apply_left, Fin.lt_def]
    omega
  · by_cases ha2 : a = xm1
    · subst ha2
      simp only [xm1, Equiv.swap_apply_right, Fin.lt_def]
      omega
    · simp only [xm, xm1, Equiv.swap_apply_of_ne_of_ne ha1 ha2]

theorem rename_swap_chiB_of_not_mem {d m : ℕ} (hm : m + 1 < n)
    {B : Fin d → Fin n}
    (h1 : (⟨m, by omega⟩ : Fin n) ∉ Set.range B)
    (h2 : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) :
    rename (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩) (chiB B : MvPolynomial (Fin n) ℝ) =
      chiB B := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  have hBπ : π ∘ B = B := by
    funext i
    have hi1 : B i ≠ xm := fun h ↦ h1 ⟨i, h⟩
    have hi2 : B i ≠ xm1 := fun h ↦ h2 ⟨i, h⟩
    exact Equiv.swap_apply_of_ne_of_ne hi1 hi2
  rw [chiB_def, map_sum]
  refine Finset.sum_bij (fun A _ ↦ π ∘ A) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAi, hAB, hAlt⟩ := mem_lowerSeqs.mp hA
    have hAlt' := seqLT_iff.mp hAlt
    rw [mem_lowerSeqs]
    refine ⟨π.injective.comp hAi, ?_, seqLT_iff.mpr fun i ↦ ?_⟩
    · rw [seqDisjoint_iff]
      intro i j hij
      dsimp only [Function.comp_apply] at hij
      have hij' : π (A i) = π (B j) := by rw [← congrFun hBπ j] at hij; exact hij
      exact seqDisjoint_iff.mp hAB i j (π.injective hij')
    · have hb1 : (B i : ℕ) ≠ m := fun h ↦ h1 ⟨i, Fin.ext h⟩
      have hb2 : (B i : ℕ) ≠ m + 1 := fun h ↦ h2 ⟨i, Fin.ext h⟩
      exact (swap_lt_iff_of_ne hm hb1 hb2).mpr (hAlt' i)
  · intro A₁ _ A₂ _ h
    funext i
    exact π.injective (congrFun h i)
  · intro A' hA'
    obtain ⟨hA'i, hA'B, hA'lt⟩ := mem_lowerSeqs.mp hA'
    refine ⟨π ∘ A', mem_lowerSeqs.mpr ⟨π.injective.comp hA'i, ?_, seqLT_iff.mpr fun i ↦ ?_⟩, ?_⟩
    · rw [seqDisjoint_iff]
      intro i j hij
      dsimp only [Function.comp_apply] at hij
      have hij' : A' i = π (B j) := by
        have := congrArg π hij
        simpa [π] using this
      change A' i = (π ∘ B) j at hij'
      rw [hBπ] at hij'
      exact seqDisjoint_iff.mp hA'B i j hij'
    · have hb1 : (B i : ℕ) ≠ m := fun h ↦ h1 ⟨i, Fin.ext h⟩
      have hb2 : (B i : ℕ) ≠ m + 1 := fun h ↦ h2 ⟨i, Fin.ext h⟩
      exact (swap_lt_iff_of_ne hm hb1 hb2).mpr ((seqLT_iff.mp hA'lt) i)
    · funext i; simp [π]
  · intro A _
    rw [rename_chiAB, hBπ]

theorem rename_swap_chiB_of_mem_both {d m : ℕ} (hm : m + 1 < n)
    {B : Fin d → Fin n} (hBmono : StrictMono B)
    (h1 : (⟨m, by omega⟩ : Fin n) ∈ Set.range B)
    (h2 : (⟨m + 1, hm⟩ : Fin n) ∈ Set.range B) :
    rename (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩) (chiB B : MvPolynomial (Fin n) ℝ) =
      chiB B := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hi' : B i = xm := hi
  have hj' : B j = xm1 := hj
  have hij_ne : i ≠ j := by
    intro h; subst h
    have heq : (xm : ℕ) = (xm1 : ℕ) := congrArg Fin.val (hi'.symm.trans hj')
    simp only [xm, xm1] at heq; omega
  let σ := Equiv.swap i j
  have hBσ : π ∘ B = B ∘ σ := by
    ext k
    by_cases hki : k = i
    · dsimp only [Function.comp_apply]; rw [hki, hi']; simp [π, σ, hj']
    · by_cases hkj : k = j
      · dsimp only [Function.comp_apply]; rw [hkj, hj']; simp [π, σ, hi']
      · have hk1 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi.symm))
        have hk2 : B k ≠ xm1 := fun h ↦ hkj (hBmono.injective (h.trans hj.symm))
        simp [π, σ, Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hlt_iff : ∀ (A : Fin d → Fin n), SeqDisjoint A B →
      (∀ k, A k < B k) → ∀ k, (π ∘ A ∘ σ) k < B k := by
    intro A hAB hAlt k
    have hk_disj := fun r ↦ seqDisjoint_iff.mp hAB (σ k) r
    by_cases hki : k = i
    · have hAj_lt : A j < xm1 := by rw [← hj']; exact hAlt j
      have hAj_ne : A j ≠ xm := fun h ↦ by
        have := hk_disj i
        rw [hki] at this
        simp only [σ, Equiv.swap_apply_left, hi] at this
        exact this h
      have hAj_lt_m : A j < xm := lt_of_le_of_ne (Fin.lt_def.mp hAj_lt |> Nat.le_of_lt_succ) hAj_ne
      have hpi : π (A j) < xm := by
        by_cases h : A j = xm1
        · rw [h] at hAj_lt_m; simp only [xm, xm1, Fin.lt_def] at hAj_lt_m; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hAj_ne h]; exact hAj_lt_m
      dsimp only [Function.comp_apply]
      rw [hki]
      simpa [σ, hi] using hpi
    · by_cases hkj : k = j
      · have hAi_lt : A i < xm := by rw [← hi']; exact hAlt i
        have hAi_ne1 : A i ≠ xm1 := fun h ↦ by
          have := hk_disj j
          rw [hkj] at this
          simp only [σ, Equiv.swap_apply_right, hj] at this
          exact this h
        have hAi_ne0 : A i ≠ xm := hAi_lt.ne
        have hpi : π (A i) < xm1 := by
          rw [Equiv.swap_apply_of_ne_of_ne hAi_ne0 hAi_ne1]
          exact lt_trans hAi_lt (by simp [xm, xm1])
        dsimp only [Function.comp_apply]
        rw [hkj]
        simpa [σ, hj] using hpi
      · have hAk_lt : A k < B k := hAlt k
        have hBk1 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi.symm))
        have hBk2 : B k ≠ xm1 := fun h ↦ hkj (hBmono.injective (h.trans hj.symm))
        simpa [σ, Equiv.swap_apply_of_ne_of_ne hki hkj] using
          (swap_lt_iff_of_ne hm (fun h ↦ hBk1 (Fin.ext h)) (fun h ↦ hBk2 (Fin.ext h))).mpr hAk_lt
  rw [chiB_def, map_sum]
  refine Finset.sum_bij (fun A _ ↦ π ∘ A ∘ σ) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAi, hAB, hAlt⟩ := mem_lowerSeqs.mp hA
    have hAlt' := seqLT_iff.mp hAlt
    rw [mem_lowerSeqs]
    refine ⟨π.injective.comp (hAi.comp σ.injective), ?_, seqLT_iff.mpr (hlt_iff A hAB hAlt')⟩
    rw [seqDisjoint_iff]
    intro a b hab
    dsimp only [Function.comp_apply] at hab
    have hBb : B b = π (B (σ b)) := by change B b = (π ∘ B) (σ b); rw [hBσ]; simp [σ]
    rw [hBb] at hab
    exact seqDisjoint_iff.mp hAB (σ a) (σ b) (π.injective hab)
  · intro A₁ _ A₂ _ h
    funext k
    have := congrFun h (σ.symm k)
    simpa [π, σ] using this
  · intro A' hA'
    obtain ⟨hA'i, hA'B, hA'lt⟩ := mem_lowerSeqs.mp hA'
    refine ⟨π ∘ A' ∘ σ, mem_lowerSeqs.mpr ⟨π.injective.comp (hA'i.comp σ.injective), ?_, ?_⟩, ?_⟩
    · rw [seqDisjoint_iff]
      intro a b hab
      dsimp only [Function.comp_apply] at hab
      have hBb : B b = π (B (σ b)) := by change B b = (π ∘ B) (σ b); rw [hBσ]; simp [σ]
      rw [hBb] at hab
      exact seqDisjoint_iff.mp hA'B (σ a) (σ b) (π.injective hab)
    · exact seqLT_iff.mpr (hlt_iff A' hA'B (seqLT_iff.mp hA'lt))
    · funext k; simp [π, σ]
  · intro A _
    rw [rename_chiAB, hBσ]
    simp only [chiAB_def]
    change ∏ k, (X (π (A k)) - X (B (σ k)) : MvPolynomial (Fin n) ℝ) =
      ∏ i, (X (π (A (σ i))) - X (B i))
    symm
    rw [← Equiv.prod_comp σ (fun i ↦ (X (π (A (σ i))) - X (B i) : MvPolynomial (Fin n) ℝ))]
    refine Finset.prod_congr rfl fun k _ ↦ by simp [σ]

theorem isTopSet_swap_of_mem_left {d m : ℕ} (hm : m + 1 < n)
    {B : Fin d → Fin n} (hB : IsTopSet B) (i : Fin d)
    (hi : B i = ⟨m, by omega⟩) (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) :
    IsTopSet (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ ∘ B) := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  have hi' : B i = xm := hi
  obtain ⟨hBmono, hBtop⟩ := isTopSet_iff.mp hB
  rw [isTopSet_iff]
  refine ⟨fun j k hjk ↦ ?_, fun k ↦ ?_⟩
  · have hBjk : B j < B k := hBmono hjk
    dsimp only [Function.comp_apply]
    by_cases hji : j = i
    · have hBk_ne : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      have hBk_gt : xm1 < B k := lt_of_le_of_ne (by
        have hlt : (xm : ℕ) < (B k : ℕ) := by rw [← hi', ← hji]; exact hBjk
        exact Fin.le_def.mpr (by simp [xm1]; omega)) hBk_ne.symm
      have hk_ne : B k ≠ xm := by rw [← hi', ← hji]; exact hBjk.ne'
      rw [hji, hi', Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hk_ne hBk_ne]
      exact hBk_gt
    · by_cases hki : k = i
      · have hBj_ne0 : B j ≠ xm := by rw [← hi', ← hki]; exact hBjk.ne
        have hBj_ne1 : B j ≠ xm1 := fun h ↦ hnot ⟨j, h⟩
        rw [hki, hi', Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hBj_ne0 hBj_ne1]
        have hBj_lt : B j < xm := by rw [← hi', ← hki]; exact hBjk
        exact lt_trans hBj_lt (by simp [xm])
      · have hBj0 : B j ≠ xm := fun h ↦ hji (hBmono.injective (h.trans hi'.symm))
        have hBj1 : B j ≠ xm1 := fun h ↦ hnot ⟨j, h⟩
        have hBk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi'.symm))
        have hBk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
        rw [Equiv.swap_apply_of_ne_of_ne hBj0 hBj1, Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
        exact hBjk
  · have hBk := hBtop k
    dsimp only [Function.comp_apply]
    by_cases hki : k = i
    · rw [hki, hi', Equiv.swap_apply_left]
      have hBi_top : 2 * i.1 + 1 ≤ m := by have := hBtop i; rw [hi'] at this; exact this
      dsimp only [xm1]; omega
    · have hBk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi.symm))
      have hBk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      rw [Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
      exact hBk


end Papers.arxiv_1406_0142
