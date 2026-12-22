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
public import Papers.arxiv_1406_0142.InfluenceBounds
public import Papers.arxiv_1406_0142.Norms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1406_0142.Orthogonal
import Papers.arxiv_1406_0142.TopSets

/-!
# Adjacent Transposition Formulae (Lemma 5.3)

This module proves **Lemma 5.3** (`lem:transposition`) of Filmus (2014), giving the explicit
expansion of `f^{(m m+1)}` in the Young–Fourier basis `{χ_B}`.
-/

public section

open MvPolynomial Equiv Finset

namespace Papers.arxiv_1406_0142

variable {n : ℕ}

section SwapDiff

private noncomputable def phiMap {d m : ℕ} (hm : m + 1 < n) (i : Fin d)
    (A : Fin d → Fin n) : Fin d → Fin n :=
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  if h : ∃ j : Fin d, A j = xm1 then
    let j₀ := Classical.choose h
    fun k ↦ if k = i then xm else if k = j₀ then A i else A k
  else
    fun k ↦ if k = i then xm else A k

private theorem phiMap_mem_lowerSeqs {d m : ℕ} (hm : m + 1 < n) {B : Fin d → Fin n}
    (hBmono : StrictMono B) (i : Fin d) (hi : B i = ⟨m, by omega⟩)
    (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) {A : Fin d → Fin n} (hA : A ∈ lowerSeqs B) :
    phiMap hm i A ∈ lowerSeqs (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ ∘ B) ∧
      phiMap hm i A i = ⟨m, by omega⟩ := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  let B' := π ∘ B
  have hi' : B i = xm := hi
  obtain ⟨hAi, hAB, hAlt⟩ := mem_lowerSeqs.mp hA
  have hAlt' := seqLT_iff.mp hAlt
  have hB' : ∀ k, B' k = if k = i then xm1 else B k := by
    intro k
    by_cases hki : k = i
    · dsimp only [B', π, Function.comp_apply]; rw [hki, hi']; simp
    · have hk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi'.symm))
      have hk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      simp [B', π, hki, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hAi_lt : A i < xm := by rw [← hi']; exact hAlt' i
  have hA_ne_m : ∀ k, A k ≠ xm := fun k h ↦ seqDisjoint_iff.mp hAB k i (h.trans hi.symm)
  by_cases hex : ∃ j : Fin d, A j = xm1
  · let j₀ := Classical.choose hex
    have hj₀ : A j₀ = xm1 := Classical.choose_spec hex
    have hij₀ : i < j₀ := by
      by_contra hle
      push Not at hle
      have h1 : A j₀ < B j₀ := hAlt' j₀
      have h2 : B j₀ ≤ B i := hBmono.monotone hle
      rw [hj₀] at h1
      have : (xm1 : ℕ) < (xm : ℕ) := by
        have hlt := lt_of_lt_of_le h1 h2
        rw [hi] at hlt
        exact hlt
      simp only [xm, xm1] at this; omega
    have hphi : phiMap hm i A =
        fun k ↦ if k = i then xm else if k = j₀ then A i else A k := by
      dsimp only [phiMap]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    refine ⟨mem_lowerSeqs.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k₁ k₂ heq
      rw [hphi] at heq
      dsimp only at heq
      by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at heq
        by_cases h4 : k₂ = j₀
        · simp only [h4, ↓reduceIte] at heq; exact absurd heq.symm (hA_ne_m i)
        · simp only [h4, ↓reduceIte] at heq; exact absurd heq.symm (hA_ne_m k₂)
      · simp only [h1, h2, ↓reduceIte] at heq
        by_cases h3 : k₁ = j₀
        · simp only [h3, ↓reduceIte] at heq; exact absurd heq (hA_ne_m i)
        · simp only [h3, ↓reduceIte] at heq; exact absurd heq (hA_ne_m k₁)
      · simp only [h1, h2, ↓reduceIte] at heq
        by_cases h3 : k₁ = j₀ <;> by_cases h4 : k₂ = j₀
        · exact h3.trans h4.symm
        · simp only [h3, h4, ↓reduceIte] at heq
          exact absurd (hAi heq) (fun h ↦ h2 h.symm)
        · simp only [h3, h4, ↓reduceIte] at heq
          exact absurd (hAi heq) (fun h ↦ h1 h)
        · simp only [h3, h4, ↓reduceIte] at heq; exact hAi heq
    · rw [seqDisjoint_iff]
      intro a b hab
      change _ = B' b at hab
      rw [hphi, hB' b] at hab
      dsimp only at hab
      by_cases ha1 : a = i <;> by_cases hb : b = i
      · simp only [ha1, hb, ↓reduceIte] at hab
        have : (xm : ℕ) = (xm1 : ℕ) := congrArg Fin.val hab
        simp only [xm, xm1] at this; omega
      · simp only [ha1, hb, ↓reduceIte] at hab
        exact absurd (hBmono.injective (hi.trans hab)) (Ne.symm hb)
      · simp only [ha1, hb, ↓reduceIte] at hab
        by_cases ha2 : a = j₀
        · simp only [ha2, ↓reduceIte] at hab
          rw [hab] at hAi_lt; simp only [xm, xm1, Fin.lt_def] at hAi_lt; omega
        · simp only [ha2, ↓reduceIte] at hab
          exact absurd (hAi (hab.trans hj₀.symm)) ha2
      · simp only [ha1, hb, ↓reduceIte] at hab
        by_cases ha2 : a = j₀
        · simp only [ha2, ↓reduceIte] at hab; exact seqDisjoint_iff.mp hAB i b hab
        · simp only [ha2, ↓reduceIte] at hab; exact seqDisjoint_iff.mp hAB a b hab
    · rw [seqLT_iff]
      intro k
      change _ < B' k
      rw [hphi, hB' k]
      dsimp only
      by_cases h1 : k = i
      · simp only [h1, ↓reduceIte, xm, xm1, Fin.lt_def]; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k = j₀
        · simp only [h2, ↓reduceIte]
          have hBk_gt : B i < B k := hBmono (h2 ▸ hij₀)
          have hxm_lt : xm < B j₀ := by rw [← hi', ← h2]; exact hBk_gt
          exact lt_trans hAi_lt hxm_lt
        · simp only [h2, ↓reduceIte]; exact hAlt' k
    · simp [hphi]; rfl
  · have hphi : phiMap hm i A = fun k ↦ if k = i then xm else A k := by
      dsimp only [phiMap]; rw [dite_eq_right_of_eq_false (eq_false hex)]
    refine ⟨mem_lowerSeqs.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k₁ k₂ heq
      rw [hphi] at heq
      dsimp only at heq
      split_ifs at heq with h1 h2
      · exact h1.trans h2.symm
      · exfalso; exact (hA_ne_m k₂).symm heq
      · exfalso; exact hA_ne_m k₁ heq
      · exact hAi heq
    · rw [seqDisjoint_iff]
      intro a b hab
      change _ = B' b at hab
      rw [hphi, hB' b] at hab
      dsimp only at hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · simp only [ha, hb, ↓reduceIte] at hab
        have : (xm : ℕ) = (xm1 : ℕ) := congrArg Fin.val hab
        simp only [xm, xm1] at this; omega
      · simp only [ha, hb, ↓reduceIte] at hab
        exact absurd (hBmono.injective (hi.trans hab)) (Ne.symm hb)
      · simp only [ha, hb, ↓reduceIte] at hab
        exact hex ⟨a, hab⟩
      · simp only [ha, hb, ↓reduceIte] at hab
        exact seqDisjoint_iff.mp hAB a b hab
    · rw [seqLT_iff]
      intro k
      change _ < B' k
      rw [hphi, hB' k]
      dsimp only
      split_ifs with h1
      · simp [xm, xm1]
      · exact (seqLT_iff.mp hAlt) k
    · simp [hphi]; rfl

private theorem rename_swap_chiAB_sub {d m : ℕ} (hm : m + 1 < n) {B : Fin d → Fin n}
    (hBmono : StrictMono B) (i : Fin d) (hi : B i = ⟨m, by omega⟩)
    (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) {A : Fin d → Fin n} (hA : A ∈ lowerSeqs B) :
    rename (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩)
        (chiAB A B : MvPolynomial (Fin n) ℝ) - chiAB A B =
      chiAB (phiMap hm i A) (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ ∘ B) := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  let B' := π ∘ B
  have hi' : B i = xm := hi
  obtain ⟨hAi, hAB, hAlt⟩ := mem_lowerSeqs.mp hA
  have hAlt' := seqLT_iff.mp hAlt
  have hA_ne_m : ∀ k, A k ≠ xm := fun k h ↦ seqDisjoint_iff.mp hAB k i (h.trans hi'.symm)
  have hB' : ∀ k, B' k = if k = i then xm1 else B k := by
    intro k
    by_cases hki : k = i
    · change π (B k) = if k = i then xm1 else B k
      rw [hki, hi']; simp [π]
    · have hk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi.symm))
      have hk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      simp [B', π, hki, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  rw [rename_chiAB]
  simp only [chiAB_def]
  by_cases hex : ∃ j : Fin d, A j = xm1
  · let j₀ := Classical.choose hex
    have hj₀ : A j₀ = xm1 := Classical.choose_spec hex
    have hij₀ : i ≠ j₀ := by
      intro h; have h1 := hAlt' i; rw [h, hj₀] at h1; rw [← h, hi] at h1
      simp only [xm1, Fin.lt_def] at h1; omega
    have hphi : phiMap hm i A =
        fun k ↦ if k = i then xm else if k = j₀ then A i else A k := by
      dsimp only [phiMap]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    let s := (Finset.univ.erase i).erase j₀
    have hj₀_in : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ _⟩
    have hi_in : i ∈ Finset.univ := Finset.mem_univ i
    have hrest : ∀ k ∈ s,
        (X (π (A k)) - X (B' k) : MvPolynomial (Fin n) ℝ) = X (A k) - X (B k) := by
      intro k hk
      have hkj₀ : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hAk1 : A k ≠ xm1 := fun h ↦ hkj₀ (hAi (h.trans hj₀.symm))
      have hBk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi.symm))
      have hBk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      simp [π, hB' k, hki, Equiv.swap_apply_of_ne_of_ne (hA_ne_m k) hAk1]
    have hrest_phi : ∀ k ∈ s,
        (X (phiMap hm i A k) - X (B' k) : MvPolynomial (Fin n) ℝ) = X (A k) - X (B k) := by
      intro k hk
      have hkj₀ : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hphi, hB' k, hki, hkj₀]
    rw [← Finset.mul_prod_erase Finset.univ _ hi_in,
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj₀_in]
    conv_lhs =>
      arg 2
      rw [← Finset.mul_prod_erase Finset.univ _ hi_in,
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj₀_in]
    conv_rhs =>
      rw [← Finset.mul_prod_erase Finset.univ _ hi_in,
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj₀_in]
    change (X (π (A i)) - X (B' i)) * ((X (π (A j₀)) - X (B' j₀)) *
        ∏ k ∈ s, (X (π (A k)) - X (B' k))) -
      (X (A i) - X (B i)) * ((X (A j₀) - X (B j₀)) *
        ∏ k ∈ s, (X (A k) - X (B k))) =
      (X (phiMap hm i A i) - X (B' i)) * ((X (phiMap hm i A j₀) - X (B' j₀)) *
        ∏ k ∈ s, (X (phiMap hm i A k) - X (B' k)))
    rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest_phi]
    have hAi1 : A i ≠ xm1 := by
      have := hAlt' i; rw [hi] at this
      intro h; rw [h] at this; simp only [xm1, Fin.lt_def] at this; omega
    have hpi_Ai : π (A i) = A i := Equiv.swap_apply_of_ne_of_ne (hA_ne_m i) hAi1
    have hpi_Aj₀ : π (A j₀) = xm := by rw [hj₀]; simp [π]
    have hB'i : B' i = xm1 := by simp [hB' i]
    have hB'j₀ : B' j₀ = B j₀ := by simp [hB' j₀, hij₀.symm]
    have hphi_i : phiMap hm i A i = xm := by simp [hphi]
    have hphi_j₀ : phiMap hm i A j₀ = A i := by simp [hphi, hij₀.symm]
    rw [hpi_Ai, hpi_Aj₀, hB'i, hB'j₀, hi, hphi_i, hphi_j₀, hj₀]
    change (X (A i) - X xm1) * ((X xm - X (B j₀)) * ∏ k ∈ s, (X (A k) - X (B k))) -
      (X (A i) - X xm) * ((X xm1 - X (B j₀)) * ∏ k ∈ s, (X (A k) - X (B k))) =
      (X xm - X xm1) * ((X (A i) - X (B j₀)) * ∏ k ∈ s, (X (A k) - X (B k)))
    ring
  · have hphi : phiMap hm i A = fun k ↦ if k = i then xm else A k := by
      dsimp only [phiMap]; rw [dite_eq_right_of_eq_false (eq_false hex)]
    have hi_in : i ∈ Finset.univ := Finset.mem_univ i
    have hrest : ∀ k ∈ Finset.univ.erase i,
        (X (π (A k)) - X (B' k) : MvPolynomial (Fin n) ℝ) = X (A k) - X (B k) := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hAk1 : A k ≠ xm1 := fun h ↦ hex ⟨k, h⟩
      simp [π, hB' k, hki, Equiv.swap_apply_of_ne_of_ne (hA_ne_m k) hAk1]
    have hrest_phi : ∀ k ∈ Finset.univ.erase i,
        (X (phiMap hm i A k) - X (B' k) : MvPolynomial (Fin n) ℝ) = X (A k) - X (B k) := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hphi, hB' k, hki]
    rw [← Finset.mul_prod_erase Finset.univ _ hi_in]
    conv_lhs => arg 2; rw [← Finset.mul_prod_erase Finset.univ _ hi_in]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ hi_in]
    change (X (π (A i)) - X (B' i)) * ∏ k ∈ Finset.univ.erase i, (X (π (A k)) - X (B' k)) -
      (X (A i) - X (B i)) * ∏ k ∈ Finset.univ.erase i, (X (A k) - X (B k)) =
      (X (phiMap hm i A i) - X (B' i)) *
        ∏ k ∈ Finset.univ.erase i, (X (phiMap hm i A k) - X (B' k))
    rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest_phi]
    have hAi1 : A i ≠ xm1 := fun h ↦ hex ⟨i, h⟩
    have hpi_Ai : π (A i) = A i := Equiv.swap_apply_of_ne_of_ne (hA_ne_m i) hAi1
    have hB'i : B' i = xm1 := by simp [hB' i]
    have hphi_i : phiMap hm i A i = xm := by simp [hphi]
    rw [hpi_Ai, hB'i, hi, hphi_i]
    change (X (A i) - X xm1) * ∏ k ∈ Finset.univ.erase i, (X (A k) - X (B k)) -
      (X (A i) - X xm) * ∏ k ∈ Finset.univ.erase i, (X (A k) - X (B k)) =
      (X xm - X xm1) * ∏ k ∈ Finset.univ.erase i, (X (A k) - X (B k))
    ring

private noncomputable def psiMap {d m : ℕ} (hm : m + 1 < n) (i : Fin d)
    (A' : Fin d → Fin n) (t : Fin n) : Fin d → Fin n :=
  let xm1 : Fin n := ⟨m + 1, hm⟩
  if h : ∃ j : Fin d, A' j = t then
    let j₀ := Classical.choose h
    fun k ↦ if k = i then t else if k = j₀ then xm1 else A' k
  else
    fun k ↦ if k = i then t else A' k

private theorem card_phiMap_fiber {d m : ℕ} (hm : m + 1 < n) {B : Fin d → Fin n}
    (hBmono : StrictMono B) (i : Fin d) (hi : B i = ⟨m, by omega⟩)
    (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) (hge : 2 * i.1 ≤ m)
    {A' : Fin d → Fin n}
    (hA' : A' ∈ (lowerSeqs (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ ∘ B)).filter
      (fun A' ↦ A' i = ⟨m, by omega⟩)) :
    ((lowerSeqs B).filter (fun A ↦ phiMap hm i A = A')).card = m - 2 * i.1 := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  let B' := π ∘ B
  have hi' : B i = xm := hi
  obtain ⟨hA'mem, hA'i_eq⟩ := Finset.mem_filter.mp hA'
  have hA'i_eq' : A' i = xm := hA'i_eq
  obtain ⟨hA'inj, hA'B', hA'lt⟩ := mem_lowerSeqs.mp hA'mem
  have hA'lt' := seqLT_iff.mp hA'lt
  have hB' : ∀ k, B' k = if k = i then xm1 else B k := by
    intro k
    by_cases hki : k = i
    · change π (B k) = if k = i then xm1 else B k
      rw [hki, hi']; simp [π]
    · have hk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi'.symm))
      have hk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      simp [B', π, hki, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hA'_ne_xm1 : ∀ k, A' k ≠ xm1 := fun k h ↦ by
    have hBi' : B' i = xm1 := by rw [hB' i]; simp
    exact seqDisjoint_iff.mp hA'B' k i (h.trans hBi'.symm)
  let U : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) < m)
  let B_lt : Finset (Fin n) := (Finset.univ.filter (fun k : Fin d ↦ k < i)).image B
  let A'_lt : Finset (Fin n) := (Finset.univ.filter (fun k : Fin d ↦ k < i)).image A'
  let T : Finset (Fin n) := U \ (B_lt ∪ A'_lt)
  have hU_card : U.card = m := by
    have hU_eq : U = Finset.Iio xm := by
      ext x; simp [U, xm, Fin.lt_def]
    rw [hU_eq, Fin.card_Iio]
  have hBlt_sub : B_lt ⊆ U := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : B k < B i := hBmono hk
    rw [hi'] at h1
    exact h1
  have hA'lt_sub : A'_lt ⊆ U := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : A' k < B' k := hA'lt' k
    rw [hB' k] at h1; simp only [hk.ne, ↓reduceIte] at h1
    have h2 : B k < B i := hBmono hk
    rw [hi'] at h2
    exact lt_trans h1 h2
  have hdisj_lt : Disjoint B_lt A'_lt := by
    rw [Finset.disjoint_left]
    intro x hxB hxA'
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨k₂, hk₂, h⟩ := Finset.mem_image.mp hxA'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have hB'k₁ : B' k₁ = B k₁ := by rw [hB' k₁]; simp only [hk₁.ne, ↓reduceIte]
    exact seqDisjoint_iff.mp hA'B' k₂ k₁ (h.trans hB'k₁.symm)
  have hBlt_card : B_lt.card = i.1 := by
    rw [Finset.card_image_of_injective _ hBmono.injective]
    have : Finset.univ.filter (fun k : Fin d ↦ k < i) = Finset.Iio i := by ext k; simp
    rw [this, Fin.card_Iio]
  have hA'lt_card : A'_lt.card = i.1 := by
    rw [Finset.card_image_of_injective _ hA'inj]
    have : Finset.univ.filter (fun k : Fin d ↦ k < i) = Finset.Iio i := by ext k; simp
    rw [this, Fin.card_Iio]
  have hT_card : T.card = m - 2 * i.1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset hBlt_sub hA'lt_sub),
      Finset.card_union_of_disjoint hdisj_lt, hU_card, hBlt_card, hA'lt_card]
    omega
  rw [← hT_card]
  symm
  refine Finset.card_bij (fun t _ ↦ psiMap hm i A' t) ?_ ?_ ?_
  · intro t ht
    have htU : t ∈ U := (Finset.mem_sdiff.mp ht).1
    have ht_not_BA : t ∉ B_lt ∪ A'_lt := (Finset.mem_sdiff.mp ht).2
    have ht_not_B : t ∉ B_lt := fun h ↦ ht_not_BA (Finset.mem_union_left _ h)
    have ht_not_A' : t ∉ A'_lt := fun h ↦ ht_not_BA (Finset.mem_union_right _ h)
    have ht_lt_m : (t : ℕ) < m := (Finset.mem_filter.mp htU).2
    have ht_ne_xm : t ≠ xm := fun h ↦ by rw [h] at ht_lt_m; simp only [xm] at ht_lt_m; omega
    have ht_ne_xm1 : t ≠ xm1 := fun h ↦ by rw [h] at ht_lt_m; simp only [xm1] at ht_lt_m; omega
    have ht_notin_B : ∀ k, B k ≠ t := by
      intro k hk
      by_cases hki : k < i
      · exact ht_not_B
          (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, hk⟩)
      · have hle : B i ≤ B k := hBmono.monotone (not_lt.mp hki)
        rw [hi', hk] at hle
        exact absurd (lt_of_lt_of_le ht_lt_m hle) (lt_irrefl _)
    rw [Finset.mem_filter]
    by_cases hex : ∃ j : Fin d, A' j = t
    · let j₀ := Classical.choose hex
      have hj₀ : A' j₀ = t := Classical.choose_spec hex
      have hij₀ : i < j₀ := by
        rcases lt_trichotomy i j₀ with h | rfl | h
        · exact h
        · rw [hA'i_eq'] at hj₀; exact absurd hj₀.symm ht_ne_xm
        · exfalso
          exact ht_not_A' (Finset.mem_image.mpr ⟨j₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hj₀⟩)
      have hpsi : psiMap hm i A' t =
          fun k ↦ if k = i then t else if k = j₀ then xm1 else A' k := by
        dsimp only [psiMap]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      refine ⟨mem_lowerSeqs.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro k₁ k₂ heq
        rw [hpsi] at heq
        dsimp only at heq
        by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at heq
          by_cases h4 : k₂ = j₀
          · simp only [h4, ↓reduceIte] at heq; exact absurd heq ht_ne_xm1
          · simp only [h4, ↓reduceIte] at heq; exact absurd (hA'inj (hj₀.trans heq)) (by
              intro h; rw [h] at h4; exact h4 rfl)
        · simp only [h1, h2, ↓reduceIte] at heq
          by_cases h3 : k₁ = j₀
          · simp only [h3, ↓reduceIte] at heq; exact absurd heq.symm ht_ne_xm1
          · simp only [h3, ↓reduceIte] at heq; exact absurd (hA'inj (heq.trans hj₀.symm)) (by
              intro h; rw [h] at h3; exact h3 rfl)
        · simp only [h1, h2, ↓reduceIte] at heq
          by_cases h3 : k₁ = j₀ <;> by_cases h4 : k₂ = j₀
          · exact h3.trans h4.symm
          · simp only [h3, h4, ↓reduceIte] at heq; exact absurd heq.symm (hA'_ne_xm1 k₂)
          · simp only [h3, h4, ↓reduceIte] at heq; exact absurd heq (hA'_ne_xm1 k₁)
          · simp only [h3, h4, ↓reduceIte] at heq; exact hA'inj heq
      · rw [seqDisjoint_iff]
        intro a b hab
        rw [hpsi] at hab
        dsimp only at hab
        by_cases ha1 : a = i
        · simp only [ha1, ↓reduceIte] at hab; exact ht_notin_B b hab.symm
        · by_cases ha2 : a = j₀
          · simp only [ha2, hij₀.ne', ↓reduceIte] at hab
            by_cases hb : b = i
            · rw [hb, hi'] at hab; exact absurd (congrArg Fin.val hab) (by simp [xm, xm1])
            · exact hnot ⟨b, hab.symm⟩
          · simp only [ha1, ha2, ↓reduceIte] at hab
            by_cases hb : b = i
            · rw [hb, hi'] at hab; exact absurd (hA'inj (hab.trans hA'i_eq'.symm)) ha1
            · have hB'b : B' b = B b := by rw [hB' b]; simp only [hb, ↓reduceIte]
              exact seqDisjoint_iff.mp hA'B' a b (hab.trans hB'b.symm)
      · rw [seqLT_iff]
        intro k
        rw [hpsi]
        dsimp only
        by_cases h1 : k = i
        · simp only [h1, ↓reduceIte]; rw [hi']; exact ht_lt_m
        · by_cases h2 : k = j₀
          · simp only [h2, hij₀.ne', ↓reduceIte]
            have hBk_gt : B i < B k := hBmono (h2 ▸ hij₀)
            have hxm_lt : xm < B k := by rw [← hi']; exact hBk_gt
            have hBk_ne : B j₀ ≠ xm1 := fun h ↦ hnot ⟨j₀, h⟩
            have hxm_lt' : (xm : ℕ) < (B j₀ : ℕ) := by rw [← h2]; exact hxm_lt
            exact lt_of_le_of_ne (Fin.le_def.mpr (by simp [xm1]; omega)) hBk_ne.symm
          · simp only [h1, h2, ↓reduceIte]
            have this : A' k < B' k := hA'lt' k
            rw [hB' k] at this; simp only [h1, ↓reduceIte] at this
            exact this
      · have hex' : ∃ j : Fin d, psiMap hm i A' t j = xm1 := ⟨j₀, by simp [hpsi, hij₀.ne']⟩
        let j₁ := Classical.choose hex'
        have hj₁ : psiMap hm i A' t j₁ = xm1 := Classical.choose_spec hex'
        have hj₁_eq : j₁ = j₀ := by
          rw [hpsi] at hj₁
          dsimp only at hj₁
          by_cases h1 : j₁ = i
          · simp only [h1, ↓reduceIte] at hj₁; exact absurd hj₁ ht_ne_xm1
          · by_cases h2 : j₁ = j₀
            · exact h2
            · simp only [h1, h2, ↓reduceIte] at hj₁; exact absurd hj₁ (hA'_ne_xm1 j₁)
        funext k
        dsimp only [phiMap]
        rw [dite_eq_left_of_eq_true (eq_true hex'),
          show Classical.choose hex' = j₀ from hj₁_eq, hpsi]
        dsimp only
        by_cases h1 : k = i
        · simp only [h1, ↓reduceIte]; rw [hA'i_eq']
        · by_cases h2 : k = j₀
          · simp only [h2, ↓reduceIte, hij₀.ne']; rw [hj₀]
          · simp only [h1, h2, ↓reduceIte]
    · have hpsi : psiMap hm i A' t = fun k ↦ if k = i then t else A' k := by
        dsimp only [psiMap]; rw [dite_eq_right_of_eq_false (eq_false hex)]
      refine ⟨mem_lowerSeqs.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro k₁ k₂ heq
        rw [hpsi] at heq
        dsimp only at heq
        by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at heq; exact absurd ⟨k₂, heq.symm⟩ hex
        · simp only [h1, h2, ↓reduceIte] at heq; exact absurd ⟨k₁, heq⟩ hex
        · simp only [h1, h2, ↓reduceIte] at heq; exact hA'inj heq
      · rw [seqDisjoint_iff]
        intro a b hab
        rw [hpsi] at hab
        dsimp only at hab
        by_cases ha : a = i
        · simp only [ha, ↓reduceIte] at hab; exact ht_notin_B b hab.symm
        · simp only [ha, ↓reduceIte] at hab
          by_cases hb : b = i
          · rw [hb, hi'] at hab; exact absurd (hA'inj (hab.trans hA'i_eq'.symm)) ha
          · have hB'b : B' b = B b := by rw [hB' b]; simp only [hb, ↓reduceIte]
            exact seqDisjoint_iff.mp hA'B' a b (hab.trans hB'b.symm)
      · rw [seqLT_iff]
        intro k
        rw [hpsi]
        dsimp only
        by_cases h1 : k = i
        · simp only [h1, ↓reduceIte]; rw [hi']; exact ht_lt_m
        · simp only [h1, ↓reduceIte]
          have this : A' k < B' k := hA'lt' k
          rw [hB' k] at this; simp only [h1, ↓reduceIte] at this
          exact this
      · have hex' : ¬∃ j : Fin d, psiMap hm i A' t j = xm1 := by
          rintro ⟨j, hj⟩
          rw [hpsi] at hj
          dsimp only at hj
          split_ifs at hj with h
          · exact ht_ne_xm1 hj
          · exact hA'_ne_xm1 j hj
        funext k
        dsimp only [phiMap]
        rw [dite_eq_right_of_eq_false (eq_false hex'), hpsi]
        dsimp only
        by_cases h1 : k = i
        · simp only [h1, ↓reduceIte]; rw [hA'i_eq']
        · simp only [h1, ↓reduceIte]
  · intro t₁ _ t₂ _ heq
    have h1 : psiMap hm i A' t₁ i = t₁ := by
      dsimp only [psiMap]
      split_ifs with h <;> simp
    have h2 : psiMap hm i A' t₂ i = t₂ := by
      dsimp only [psiMap]
      split_ifs with h <;> simp
    rw [← h1, ← h2, heq]
  · intro A hA
    obtain ⟨hAmem, hAphi⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAinj, hAB, hAlt⟩ := mem_lowerSeqs.mp hAmem
    have hAlt' := seqLT_iff.mp hAlt
    have hAi_lt : A i < xm := by rw [← hi']; exact hAlt' i
    have hAi_in_U : A i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAi_lt⟩
    have hAi_notin_B : A i ∉ B_lt := by
      intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact seqDisjoint_iff.mp hAB i k hk.symm
    have hAi_notin_A' : A i ∉ A'_lt := by
      intro h
      obtain ⟨k, hk, hk_eq⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hA'k : A' k = A k := by
        rw [← hAphi]
        dsimp only [phiMap]
        split_ifs with hex
        · have hij₀ : i < Classical.choose hex := by
            by_contra hle
            push Not at hle
            have h1 := hAlt' (Classical.choose hex)
            have h2 := hBmono.monotone hle
            rw [Classical.choose_spec hex] at h1
            have := lt_of_lt_of_le h1 h2
            rw [hi'] at this
            simp only [xm, Fin.lt_def] at this; omega
          simp [hk.ne, (lt_trans hk hij₀).ne]
        · simp [hk.ne]
      rw [hA'k] at hk_eq
      exact hk.ne (hAinj hk_eq)
    refine ⟨A i, Finset.mem_sdiff.mpr ⟨hAi_in_U, fun h ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp h with h | h
      · exact hAi_notin_B h
      · exact hAi_notin_A' h
    · funext k
      by_cases hexA : ∃ j : Fin d, A j = xm1
      · let j₀ := Classical.choose hexA
        have hj₀ : A j₀ = xm1 := Classical.choose_spec hexA
        have hij₀ : i < j₀ := by
          by_contra hle
          push Not at hle
          have h1 := hAlt' j₀
          have h2 := hBmono.monotone hle
          rw [hj₀] at h1
          have := lt_of_lt_of_le h1 h2
          rw [hi'] at this
          simp only [xm, xm1, Fin.lt_def] at this; omega
        have hA'j₀ : A' j₀ = A i := by
          rw [← hAphi]
          dsimp only [phiMap]
          rw [dite_eq_left_of_eq_true (eq_true hexA)]
          change (if j₀ = i then xm else if j₀ = j₀ then A i else A j₀) = A i
          simp only [hij₀.ne', ↓reduceIte]
        have hexA' : ∃ j : Fin d, A' j = A i := ⟨j₀, hA'j₀⟩
        have hch : Classical.choose hexA' = j₀ :=
          hA'inj ((Classical.choose_spec hexA').trans hA'j₀.symm)
        dsimp only [psiMap]
        rw [dite_eq_left_of_eq_true (eq_true hexA'), hch]
        by_cases h1 : k = i
        · simp [h1]
        · by_cases h2 : k = j₀
          · simp [h2, hij₀.ne', hj₀]; rfl
          · simp only [h1, h2, ↓reduceIte]
            rw [← hAphi]
            dsimp only [phiMap]
            rw [dite_eq_left_of_eq_true (eq_true hexA)]
            simp [h1, show k ≠ Classical.choose hexA from h2]
      · have hexA' : ¬∃ j : Fin d, A' j = A i := by
          rintro ⟨j, hj⟩
          rw [← hAphi] at hj
          dsimp only [phiMap] at hj
          rw [dite_eq_right_of_eq_false (eq_false hexA)] at hj
          split_ifs at hj with hji
          · have hj' : xm = A i := hj
            rw [← hj'] at hAi_lt; exact lt_irrefl _ hAi_lt
          · exact hji (hAinj hj)
        dsimp only [psiMap]
        rw [dite_eq_right_of_eq_false (eq_false hexA')]
        by_cases h1 : k = i
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          rw [← hAphi]
          dsimp only [phiMap]
          rw [dite_eq_right_of_eq_false (eq_false hexA)]
          simp [h1]

private noncomputable def phiSum {d m : ℕ} (hm : m + 1 < n) (i : Fin d)
    (B : Fin d → Fin n) : MvPolynomial (Fin n) ℝ :=
  let π := Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩
  ∑ A' ∈ (lowerSeqs (π ∘ B)).filter (fun A' ↦ A' i = ⟨m, by omega⟩),
    (chiAB A' (π ∘ B) : MvPolynomial (Fin n) ℝ)

private theorem rename_swap_chiB_sub {d m : ℕ} (hm : m + 1 < n) {B : Fin d → Fin n}
    (hBmono : StrictMono B) (i : Fin d) (hi : B i = ⟨m, by omega⟩)
    (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) (hge : 2 * i.1 ≤ m) :
    rename (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩) (chiB B : MvPolynomial (Fin n) ℝ) -
        chiB B =
      ((m - 2 * i.1 : ℕ) : ℝ) • phiSum hm i B := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  let B' := π ∘ B
  rw [chiB_def, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∑ A ∈ lowerSeqs B,
      (rename π (chiAB A B : MvPolynomial (Fin n) ℝ) - chiAB A B) =
      ∑ A ∈ lowerSeqs B, (chiAB (phiMap hm i A) B' : MvPolynomial (Fin n) ℝ) := by
    refine Finset.sum_congr rfl fun A hA ↦ rename_swap_chiAB_sub hm hBmono i hi hnot hA
  rw [hterm]
  have hmaps : ∀ A ∈ lowerSeqs B,
      phiMap hm i A ∈ (lowerSeqs B').filter (fun A' ↦ A' i = xm) := fun A hA ↦
    Finset.mem_filter.mpr (phiMap_mem_lowerSeqs hm hBmono i hi hnot hA)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [phiSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A' hA' ↦ ?_
  have hfib : ∑ i_1 ∈ (lowerSeqs B).filter (fun A ↦ phiMap hm i A = A'),
      (chiAB (phiMap hm i i_1) B' : MvPolynomial (Fin n) ℝ) =
      ∑ _ ∈ (lowerSeqs B).filter (fun A ↦ phiMap hm i A = A'),
        (chiAB A' B' : MvPolynomial (Fin n) ℝ) :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [hfib, Finset.sum_const, card_phiMap_fiber hm hBmono i hi hnot hge hA',
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hge]

private theorem chiB_swap_sub_rename_swap_chiB {d m : ℕ} (hm : m + 1 < n) {B : Fin d → Fin n}
    (hBmono : StrictMono B) (i : Fin d) (hi : B i = ⟨m, by omega⟩)
    (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) :
    (chiB (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ ∘ B) : MvPolynomial (Fin n) ℝ) -
        rename (Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩) (chiB B) =
      phiSum hm i B := by
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let π := Equiv.swap xm xm1
  let B' := π ∘ B
  have hi' : B i = xm := hi
  have hB' : ∀ k, B' k = if k = i then xm1 else B k := by
    intro k
    by_cases hki : k = i
    · change π (B k) = if k = i then xm1 else B k
      rw [hki, hi']; simp [π]
    · have hk0 : B k ≠ xm := fun h ↦ hki (hBmono.injective (h.trans hi'.symm))
      have hk1 : B k ≠ xm1 := fun h ↦ hnot ⟨k, h⟩
      simp [B', π, hki, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  rw [chiB_def, chiB_def, map_sum, phiSum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (lowerSeqs B') (fun A' ↦ A' i = xm)
    (fun A' ↦ (chiAB A' B' : MvPolynomial (Fin n) ℝ))
  have hrest : ∑ A' ∈ (lowerSeqs B').filter (fun A' ↦ ¬A' i = xm),
      (chiAB A' B' : MvPolynomial (Fin n) ℝ) =
      ∑ A ∈ lowerSeqs B, rename π (chiAB A B : MvPolynomial (Fin n) ℝ) := by
    symm
    refine Finset.sum_bij (fun A _ ↦ π ∘ A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAi, hAB, hAlt⟩ := mem_lowerSeqs.mp hA
      have hAlt' := seqLT_iff.mp hAlt
      have hA_ne_m : ∀ k, A k ≠ xm := fun k h ↦ seqDisjoint_iff.mp hAB k i (h.trans hi'.symm)
      rw [Finset.mem_filter]
      refine ⟨mem_lowerSeqs.mpr ⟨π.injective.comp hAi, ?_, seqLT_iff.mpr fun k ↦ ?_⟩, ?_⟩
      · rw [seqDisjoint_iff]
        intro a b hab
        dsimp only [Function.comp_apply] at hab
        exact seqDisjoint_iff.mp hAB a b (π.injective hab)
      · change π (A k) < B' k
        rw [hB' k]
        by_cases hki : k = i
        · simp only [hki, ↓reduceIte]
          have hAi_lt : A i < xm := by rw [← hi']; exact hAlt' i
          have hAi_ne1 : A i ≠ xm1 := fun h ↦ by
            rw [h] at hAi_lt; simp only [xm, xm1, Fin.lt_def] at hAi_lt; omega
          rw [Equiv.swap_apply_of_ne_of_ne (hA_ne_m i) hAi_ne1]
          exact lt_trans hAi_lt (by simp [xm, xm1])
        · simp only [hki, ↓reduceIte]
          have hBk0 : (B k : ℕ) ≠ m := fun h ↦ hki (hBmono.injective ((Fin.ext h).trans hi'.symm))
          have hBk1 : (B k : ℕ) ≠ m + 1 := fun h ↦ hnot ⟨k, Fin.ext h⟩
          exact (swap_lt_iff_of_ne hm hBk0 hBk1).mpr (hAlt' k)
      · change π (A i) ≠ xm
        intro h
        have hAi_eq : A i = xm1 := by
          have := congrArg π h
          simpa [π] using this
        have hAi_lt : A i < xm := by rw [← hi']; exact hAlt' i
        rw [hAi_eq] at hAi_lt
        simp only [xm, xm1, Fin.lt_def] at hAi_lt; omega
    · intro A₁ _ A₂ _ h
      funext k
      exact π.injective (congrFun h k)
    · intro A' hA'
      obtain ⟨hA'mem, hA'ne⟩ := Finset.mem_filter.mp hA'
      obtain ⟨hA'inj, hA'B', hA'lt⟩ := mem_lowerSeqs.mp hA'mem
      have hA'lt' := seqLT_iff.mp hA'lt
      have hA'_ne1 : ∀ k, A' k ≠ xm1 := fun k h ↦ by
        have hBi' : B' i = xm1 := by rw [hB' i]; simp
        exact seqDisjoint_iff.mp hA'B' k i (h.trans hBi'.symm)
      refine ⟨π ∘ A', mem_lowerSeqs.mpr ⟨π.injective.comp hA'inj, ?_, seqLT_iff.mpr fun k ↦ ?_⟩, ?_⟩
      · rw [seqDisjoint_iff]
        intro a b hab
        dsimp only [Function.comp_apply] at hab
        have hab' : A' a = B' b := by
          have := congrArg π hab
          simpa [π, B'] using this
        exact seqDisjoint_iff.mp hA'B' a b hab'
      · by_cases hki : k = i
        · have hA'i_lt : A' i < xm1 := by
            have := hA'lt' i; rw [hB' i] at this; simp only [↓reduceIte] at this; exact this
          have hA'i_ne0 : A' i ≠ xm := hA'ne
          have hA'i_lt_m : A' i < xm :=
            lt_of_le_of_ne (Nat.le_of_lt_succ (Fin.lt_def.mp hA'i_lt)) hA'i_ne0
          dsimp only [Function.comp_apply]
          rw [hki, Equiv.swap_apply_of_ne_of_ne hA'i_ne0 (hA'_ne1 i), hi']
          exact hA'i_lt_m
        · have hBk0 : (B k : ℕ) ≠ m := fun h ↦ hki (hBmono.injective ((Fin.ext h).trans hi'.symm))
          have hBk1 : (B k : ℕ) ≠ m + 1 := fun h ↦ hnot ⟨k, Fin.ext h⟩
          have hB'k : B' k = B k := by rw [hB' k]; simp only [hki, ↓reduceIte]
          have hlt := hA'lt' k
          change A' k < B' k at hlt
          rw [hB'k] at hlt
          exact (swap_lt_iff_of_ne hm hBk0 hBk1).mpr hlt
      · funext k; simp [π]
    · intro A _; rw [rename_chiAB]
  change ∑ A ∈ lowerSeqs B', (chiAB A B' : MvPolynomial (Fin n) ℝ) -
      ∑ A ∈ lowerSeqs B, rename π (chiAB A B : MvPolynomial (Fin n) ℝ) =
      ∑ A' ∈ (lowerSeqs B').filter (fun A' ↦ A' i = xm),
        (chiAB A' B' : MvPolynomial (Fin n) ℝ)
  rw [← hsplit, hrest]
  ring

theorem rename_swap_chiB_of_mem_left {d m : ℕ} (hm : m + 1 < n) {B : Fin d → Fin n}
    (hB : IsTopSet B) (i : Fin d) (hi : B i = ⟨m, by omega⟩)
    (hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B) :
    let π := Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩
    rename π (chiB B : MvPolynomial (Fin n) ℝ) =
      (1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) +
      (((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
        (chiB (π ∘ B) : MvPolynomial (Fin n) ℝ) := by
  intro π
  have hBmono : StrictMono B := (isTopSet_iff.mp hB).1
  have hBtop : 2 * i.1 + 1 ≤ m := by
    have := (isTopSet_iff.mp hB).2 i
    rw [hi] at this
    exact this
  have hge : 2 * i.1 ≤ m := by omega
  have h1 := rename_swap_chiB_sub hm hBmono i hi hnot hge
  have h2 := chiB_swap_sub_rename_swap_chiB hm hBmono i hi hnot
  have hden : ((m + 1 - 2 * i.1 : ℤ) : ℝ) ≠ 0 := by
    have : (0 : ℤ) < m + 1 - 2 * i.1 := by omega
    exact_mod_cast this.ne'
  have hlin : ((m + 1 - 2 * i.1 : ℤ) : ℝ) • rename π (chiB B : MvPolynomial (Fin n) ℝ) =
      (chiB B : MvPolynomial (Fin n) ℝ) +
      ((m - 2 * i.1 : ℤ) : ℝ) • (chiB (π ∘ B) : MvPolynomial (Fin n) ℝ) := by
    have h1' : rename π (chiB B : MvPolynomial (Fin n) ℝ) - chiB B =
        ((m - 2 * i.1 : ℤ) : ℝ) • (chiB (π ∘ B) - rename π (chiB B)) := by
      rw [h1, h2]
      congr 1
      push_cast [Nat.cast_sub hge]
      ring
    rw [smul_sub] at h1'
    have hadd : (((m - 2 * i.1 : ℤ) : ℝ) + 1) • rename π (chiB B : MvPolynomial (Fin n) ℝ) =
        (chiB B : MvPolynomial (Fin n) ℝ) +
        ((m - 2 * i.1 : ℤ) : ℝ) • (chiB (π ∘ B) : MvPolynomial (Fin n) ℝ) := by
      rw [add_smul, one_smul]
      calc (((m - 2 * i.1 : ℤ) : ℝ) • rename π (chiB B : MvPolynomial (Fin n) ℝ)) +
            rename π (chiB B : MvPolynomial (Fin n) ℝ)
          = (chiB B : MvPolynomial (Fin n) ℝ) +
              (((m - 2 * i.1 : ℤ) : ℝ) • rename π (chiB B : MvPolynomial (Fin n) ℝ) +
                (rename π (chiB B : MvPolynomial (Fin n) ℝ) - chiB B)) := by abel
        _ = (chiB B : MvPolynomial (Fin n) ℝ) +
              (((m - 2 * i.1 : ℤ) : ℝ) • rename π (chiB B : MvPolynomial (Fin n) ℝ) +
                (((m - 2 * i.1 : ℤ) : ℝ) • chiB (π ∘ B) -
                  ((m - 2 * i.1 : ℤ) : ℝ) • rename π (chiB B))) := by rw [h1']
        _ = _ := by abel
    rw [show (((m - 2 * i.1 : ℤ) : ℝ) + 1) = ((m + 1 - 2 * i.1 : ℤ) : ℝ) by push_cast; ring]
      at hadd
    exact hadd
  exact smul_right_injective (MvPolynomial (Fin n) ℝ) hden (by
    dsimp only
    rw [hlin, smul_add, smul_smul, smul_smul, mul_one_div_cancel hden, mul_div_cancel₀ _ hden,
      one_smul])

theorem rename_swap_chiB_of_mem_right {d m : ℕ} (hm : m + 1 < n) {B' : Fin d → Fin n}
    (hB' : IsTopSet B') (i : Fin d) (hi' : B' i = ⟨m + 1, hm⟩)
    (hnot : (⟨m, by omega⟩ : Fin n) ∉ Set.range B') :
    let π := Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩
    rename π (chiB B' : MvPolynomial (Fin n) ℝ) =
      -(1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B' : MvPolynomial (Fin n) ℝ) +
      (((m + 2 - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
        (chiB (π ∘ B') : MvPolynomial (Fin n) ℝ) := by
  intro π
  let xm : Fin n := ⟨m, by omega⟩
  let xm1 : Fin n := ⟨m + 1, hm⟩
  let B := π ∘ B'
  have hi'_eq : B' i = xm1 := hi'
  have hB'mono : StrictMono B' := (isTopSet_iff.mp hB').1
  have hB'top : 2 * i.1 + 1 ≤ m + 1 := by
    have := (isTopSet_iff.mp hB').2 i
    rw [hi'] at this
    exact this
  have hge : 2 * i.1 ≤ m := by omega
  have hBmono : StrictMono B := by
    intro j k hjk
    have hlt := hB'mono hjk
    by_cases hji : j = i
    · have hBk0 : B' k ≠ xm := fun h ↦ hnot ⟨k, h⟩
      have hBk1 : B' k ≠ xm1 := fun h ↦ by
        have : B' j < B' k := hlt
        rw [hji, hi'_eq, h] at this; exact lt_irrefl _ this
      dsimp only [B, Function.comp_apply]
      rw [hji, hi'_eq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
      have : xm1 < B' k := by rw [← hi'_eq, ← hji]; exact hlt
      exact lt_trans (by simp [xm1]) this
    · by_cases hki : k = i
      · have hBj0 : B' j ≠ xm := fun h ↦ hnot ⟨j, h⟩
        have hBj1 : B' j ≠ xm1 := fun h ↦ by
          have : B' j < B' k := hlt
          rw [hki, hi'_eq, h] at this; exact lt_irrefl _ this
        dsimp only [B, Function.comp_apply]
        rw [hki, hi'_eq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hBj0 hBj1]
        have hBj_lt : B' j < xm1 := by rw [← hi'_eq, ← hki]; exact hlt
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (Fin.lt_def.mp hBj_lt)) hBj0
      · have hBj0 : B' j ≠ xm := fun h ↦ hnot ⟨j, h⟩
        have hBj1 : B' j ≠ xm1 := fun h ↦ hji (hB'mono.injective (h.trans hi'_eq.symm))
        have hBk0 : B' k ≠ xm := fun h ↦ hnot ⟨k, h⟩
        have hBk1 : B' k ≠ xm1 := fun h ↦ hki (hB'mono.injective (h.trans hi'_eq.symm))
        dsimp only [B, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hBj0 hBj1, Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
        exact hlt
  have hi : B i = ⟨m, by omega⟩ := by
    dsimp only [B, Function.comp_apply, π]; rw [hi'_eq, Equiv.swap_apply_right]
  have hnot_B : (⟨m + 1, hm⟩ : Fin n) ∉ Set.range B := by
    rintro ⟨k, hk⟩
    dsimp only [B] at hk
    have hk' : B' k = xm := by have := congrArg π hk; simpa [π] using this
    exact hnot ⟨k, hk'⟩
  have hB'eq : Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨m + 1, hm⟩ ∘ B = B' := by
    funext k; simp [B, π]
  have h1 := rename_swap_chiB_sub hm hBmono i hi hnot_B hge
  have h2 := chiB_swap_sub_rename_swap_chiB hm hBmono i hi hnot_B
  rw [hB'eq] at h2
  have hden : ((m + 1 - 2 * i.1 : ℤ) : ℝ) ≠ 0 := by
    have : (0 : ℤ) < m + 1 - 2 * i.1 := by omega
    exact_mod_cast this.ne'
  by_cases hm_eq : m = 2 * i.1
  · have hnot_top : ¬ IsTopSet B := by
      intro htop
      have := (isTopSet_iff.mp htop).2 i
      rw [hi] at this
      dsimp only at this
      omega
    have hchiB0 : (chiB B : MvPolynomial (Fin n) ℝ) = 0 :=
      chiB_eq_zero_of_not_isTopSet hBmono hnot_top
    have hS : (chiB B' : MvPolynomial (Fin n) ℝ) = phiSum hm i B := by
      have := h2
      rw [hchiB0, map_zero, sub_zero] at this
      exact this
    have hren_S : rename π (phiSum hm i B) = -phiSum hm i B := by
      rw [phiSum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A' hA' ↦ ?_
      obtain ⟨hA'mem, hA'i⟩ := Finset.mem_filter.mp hA'
      obtain ⟨hA'inj, hA'B', hA'lt⟩ := mem_lowerSeqs.mp hA'mem
      have hA'lt' := seqLT_iff.mp hA'lt
      have hA'i' : A' i = xm := hA'i
      have hB'i' : (π ∘ B) i = xm1 := by rw [hB'eq]; exact hi'_eq
      have h_ne_m1 : ∀ k, k ≠ i → A' k ≠ xm ∧ A' k ≠ xm1 ∧ (π ∘ B) k ≠ xm ∧ (π ∘ B) k ≠ xm1 := by
        intro k hki
        have hk_A'm : A' k ≠ xm := fun h ↦ hki (hA'inj (h.trans hA'i'.symm))
        have hk_A'm1 : A' k ≠ xm1 := fun h ↦
          seqDisjoint_iff.mp hA'B' k i (h.trans hB'i'.symm)
        have hk_Bm : (π ∘ B) k ≠ xm := by rw [hB'eq]; exact fun h ↦ hnot ⟨k, h⟩
        have hk_Bm1 : (π ∘ B) k ≠ xm1 := by
          rw [hB'eq]; exact fun h ↦ hki (hB'mono.injective (h.trans hi'_eq.symm))
        exact ⟨hk_A'm, hk_A'm1, hk_Bm, hk_Bm1⟩
      rw [rename_chiAB]
      simp only [chiAB_def]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← neg_mul]
      congr 1
      · change -(X (A' i) - X ((π ∘ B) i) : MvPolynomial (Fin n) ℝ) =
          X (π (A' i)) - X (π ((π ∘ B) i))
        rw [hA'i', hB'i']
        dsimp only [π]
        simp [xm, xm1]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        obtain ⟨h1, h2, h3, h4⟩ := h_ne_m1 k hki
        change (X (A' k) - X ((π ∘ B) k) : MvPolynomial (Fin n) ℝ) =
          X (π (A' k)) - X (π ((π ∘ B) k))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    rw [hchiB0, smul_zero, add_zero, hS, hren_S]
    have hcoeff : -((1 : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) = -1 := by
      have : ((m + 1 - 2 * i.1 : ℤ) : ℝ) = 1 := by
        have : (m : ℤ) + 1 - 2 * i.1 = 1 := by omega
        exact_mod_cast this
      rw [this, div_one]
    rw [hcoeff, neg_one_smul]
  · have hnum : ((m - 2 * i.1 : ℤ) : ℝ) ≠ 0 := by
      have : (0 : ℤ) < m - 2 * i.1 := by omega
      exact_mod_cast this.ne'
    have h1' : rename π (rename π (chiB B : MvPolynomial (Fin n) ℝ) - chiB B) =
        rename π (((m - 2 * i.1 : ℕ) : ℝ) • phiSum hm i B) := congrArg (rename π) h1
    have h2' : rename π ((chiB B' : MvPolynomial (Fin n) ℝ) - rename π (chiB B)) =
        rename π (phiSum hm i B) := congrArg (rename π) h2
    have hrr : ∀ P : MvPolynomial (Fin n) ℝ, rename π (rename π P) = P := by
      intro P; rw [rename_rename]
      have hcomp : (π ∘ π : Fin n → Fin n) = id := funext fun x ↦ Equiv.swap_apply_self _ _ x
      rw [hcomp, rename_id]; rfl
    rw [map_sub, hrr] at h1' h2'
    rw [map_smul] at h1'
    have hlin1 : ((m - 2 * i.1 : ℤ) : ℝ) • (rename π (chiB B' : MvPolynomial (Fin n) ℝ) -
        chiB B) = (chiB B : MvPolynomial (Fin n) ℝ) - rename π (chiB B) := by
      have hnat : ((m - 2 * i.1 : ℕ) : ℝ) = ((m - 2 * i.1 : ℤ) : ℝ) := by
        push_cast [Nat.cast_sub hge]; ring
      rw [h2', h1', hnat]
    have hBtop : IsTopSet B := isTopSet_iff.mpr ⟨hBmono, fun k ↦ by
      by_cases hki : k = i
      · rw [hki, hi]; dsimp only; omega
      · have hBk0 : B' k ≠ xm := fun h ↦ hnot ⟨k, h⟩
        have hBk1 : B' k ≠ xm1 := fun h ↦ hki (hB'mono.injective (h.trans hi'_eq.symm))
        dsimp only [B, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hBk0 hBk1]
        exact (isTopSet_iff.mp hB').2 k⟩
    have hB_eq := rename_swap_chiB_of_mem_left hm hBtop i hi hnot_B
    dsimp only at hB_eq
    rw [hB'eq] at hB_eq
    have hlin2 : ((m - 2 * i.1 : ℤ) : ℝ) • (rename π (chiB B' : MvPolynomial (Fin n) ℝ) -
        chiB B) = ((m - 2 * i.1 : ℤ) : ℝ) •
          ((1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) -
           (1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B' : MvPolynomial (Fin n) ℝ)) := by
      rw [hlin1, hB_eq]
      rw [smul_sub, smul_smul, smul_smul]
      have hsub1 : (chiB B : MvPolynomial (Fin n) ℝ) -
          ((1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) +
          (((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
            (chiB B' : MvPolynomial (Fin n) ℝ)) =
          (((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
            (chiB B : MvPolynomial (Fin n) ℝ) -
          (((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
            (chiB B' : MvPolynomial (Fin n) ℝ) := by
        have h1d : (1 : ℝ) - 1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ) =
            ((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ) := by
          rw [one_sub_div hden]; push_cast; ring
        calc (chiB B : MvPolynomial (Fin n) ℝ) -
              ((1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) +
              (((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
                (chiB B' : MvPolynomial (Fin n) ℝ))
            = (1 - 1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) -
                (((m - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) •
                  (chiB B' : MvPolynomial (Fin n) ℝ) := by
              rw [sub_smul, one_smul]; abel
          _ = _ := by rw [h1d]
      rw [hsub1]
      simp only [mul_one_div]
    have hdiff := smul_right_injective (MvPolynomial (Fin n) ℝ) hnum hlin2
    have h1d : (1 : ℝ) + 1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ) =
        ((m + 2 - 2 * i.1 : ℤ) : ℝ) / ((m + 1 - 2 * i.1 : ℤ) : ℝ) := by
      rw [one_add_div hden]; push_cast; ring
    calc rename π (chiB B' : MvPolynomial (Fin n) ℝ)
        = (rename π (chiB B' : MvPolynomial (Fin n) ℝ) - chiB B) + chiB B := by abel
      _ = ((1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) -
            (1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B' : MvPolynomial (Fin n) ℝ)) +
            chiB B := by rw [hdiff]
      _ = -(1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B' : MvPolynomial (Fin n) ℝ) +
            (1 + 1 / ((m + 1 - 2 * i.1 : ℤ) : ℝ)) • (chiB B : MvPolynomial (Fin n) ℝ) := by
          rw [add_smul, one_smul, neg_smul]; abel
      _ = _ := by rw [h1d]

end SwapDiff

end Papers.arxiv_1406_0142

