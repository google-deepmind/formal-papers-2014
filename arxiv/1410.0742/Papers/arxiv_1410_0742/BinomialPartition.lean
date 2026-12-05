module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Joffaniel M. Gonzales, Roberto B.
   Corcino, Richell O. Celeste, "Rook theoretic proofs of some identities related to Spivey's
   Bell number formula", arXiv:1410.0742, https://arxiv.org/abs/1410.0742. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_0742.Defs
public import PaperLib.Combinatorics.Enumerative.QBinomialPartition

/-!
# Médicis-Leroux $q$-Binomial Partition Identities

Formalizes the two rectangular-partition expansions of $q$-binomial coefficients stated in
`arXiv:1410.0742v1`, Section 3 (`main.tex:188-190`), via `QAnalogue.rectBox`.

## Main declarations

- `qBinom_eq_sum_nondecreasing`: expansion over nondecreasing sequences
  $0 \le t_1 \le \dots \le t_{n-k} \le k$.
- `qBinom_eq_sum_weakComp`: expansion over weak compositions $t_0 + \dots + t_k = n - k$.

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 3 (`L188-190`), citing Médicis and Leroux (1995),
  under standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset

public section

/-- Médicis-Leroux nondecreasing sequence identity for $q$-binomial coefficients: for $k \le n$,
$\binom{n}{k}_q = \sum_{0 \le t_1 \le \dots \le t_{n-k} \le k} q^{\sum t_i}$ (`main.tex:188`). -/
theorem qBinom_eq_sum_nondecreasing {R : Type*} [Semiring R] (q : R) {n k : ℕ}
    (hkn : k ≤ n) :
    QAnalogue.qBinom q n k =
      ∑ t ∈ (Fintype.piFinset fun _ : Fin (n - k) ↦ Finset.Iic k).filter Monotone,
        q ^ (∑ i, t i) := by
  rw [← QAnalogue.qBinom_sub_self q hkn, QAnalogue.qBinom_eq_sum_rectBox_of_le q (Nat.sub_le n k),
    Nat.sub_sub_self hkn]
  refine Finset.sum_bij (fun lam _ i ↦ lam i.rev) ?_ ?_ ?_ ?_
  · intro lam hlam
    obtain ⟨hanti, hle⟩ := QAnalogue.mem_rectBox_iff.mp hlam
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨fun i ↦ hle i.rev, fun i j hij ↦ hanti (Fin.rev_le_rev.mpr hij)⟩
  · intro lam₁ _ lam₂ _ h
    ext i
    have := congrFun h i.rev
    simpa using this
  · intro t ht
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at ht
    refine ⟨fun i ↦ t i.rev, QAnalogue.mem_rectBox_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact ht.2 (Fin.rev_le_rev.mpr hij)
    · intro i
      exact ht.1 i.rev
    · ext i
      simp
  · intro lam _
    congr 1
    exact (Equiv.sum_comp Fin.revPerm lam).symm

private def padLam (k a : ℕ) (lam : Fin k → ℕ) (m : ℕ) : ℕ :=
  if hm0 : m = 0 then a else if hm : m ≤ k then lam ⟨m - 1, by omega⟩ else 0

private theorem padLam_zero (k a : ℕ) (lam : Fin k → ℕ) : padLam k a lam 0 = a := by
  simp [padLam]

private theorem padLam_of_pos_le {k a : ℕ} (lam : Fin k → ℕ) {m : ℕ}
    (hm0 : m ≠ 0) (hmk : m ≤ k) :
    padLam k a lam m = lam ⟨m - 1, by omega⟩ := by
  simp [padLam, hm0, hmk]

private theorem padLam_of_lt {k a : ℕ} (lam : Fin k → ℕ) {m : ℕ} (hkm : k < m) :
    padLam k a lam m = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hmk : ¬ m ≤ k := by omega
  simp [padLam, hm0, hmk]

private def toWeakComp (k a : ℕ) (lam : Fin k → ℕ) (i : Fin (k + 1)) : ℕ :=
  padLam k a lam i.1 - padLam k a lam (i.1 + 1)

private def fromWeakComp (k : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ i.1 < j.1), t j

private theorem padLam_antitone {k a : ℕ} {lam : Fin k → ℕ}
    (hlam : lam ∈ QAnalogue.rectBox k a) {m : ℕ} (hm : m ≤ k) :
    padLam k a lam (m + 1) ≤ padLam k a lam m := by
  obtain ⟨hanti, hle⟩ := QAnalogue.mem_rectBox_iff.mp hlam
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hk : k = 0
    · simp [padLam, hk]
    · have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [Nat.zero_add, padLam_zero, padLam_of_pos_le lam one_ne_zero h1]
      exact hle ⟨0, h1⟩
  · by_cases hm1 : m + 1 ≤ k
    · rw [padLam_of_pos_le lam (Nat.succ_ne_zero m) hm1,
        padLam_of_pos_le lam hm0 (le_trans (Nat.le_succ m) hm1)]
      exact hanti (Fin.mk_le_mk.mpr (by omega))
    · rw [padLam_of_lt lam (lt_of_not_ge hm1)]
      exact Nat.zero_le _

private theorem sum_filter_toWeakComp {k a : ℕ} {lam : Fin k → ℕ}
    (hlam : lam ∈ QAnalogue.rectBox k a) :
    ∀ t d : ℕ, k + 1 - d = t → d ≤ k + 1 →
      (∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ d ≤ j.1),
        toWeakComp k a lam j) = padLam k a lam d := by
  intro t
  induction t with
  | zero =>
      intro d hd hdk
      have hdeq : d = k + 1 := by omega
      subst hdeq
      have hempty :
          (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ k + 1 ≤ j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact Nat.not_le_of_gt j.2
      rw [hempty, Finset.sum_empty, padLam_of_lt lam (Nat.lt_succ_self k)]
  | succ t' ih =>
      intro d hd hdk
      have hdk_lt : d < k + 1 := by omega
      let j₀ : Fin (k + 1) := ⟨d, hdk_lt⟩
      have hpart :
          (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ d ≤ j.1) =
            insert j₀ ((Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ d + 1 ≤ j.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        dsimp [j₀]
        omega
      have hnot :
          j₀ ∉ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ d + 1 ≤ j.1) := by
        simp [j₀]
      rw [hpart, Finset.sum_insert hnot, ih (d + 1) (by omega) (by omega)]
      simp only [toWeakComp, j₀]
      exact Nat.sub_add_cancel (padLam_antitone hlam (by omega))

private theorem padLam_fromWeakComp {k a : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : ∑ j : Fin (k + 1), t j = a) {m : ℕ} (hm : m ≤ k + 1) :
    padLam k a (fromWeakComp k t) m =
      ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ m ≤ j.1), t j := by
  by_cases hm0 : m = 0
  · subst hm0
    have huniv :
        (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ 0 ≤ j.1) = Finset.univ := by
      ext j; simp
    rw [padLam_zero, huniv, ht]
  · by_cases hmk : m ≤ k
    · have hfilter :
          (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ m ≤ j.1) =
            (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ m - 1 < j.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [padLam_of_pos_le (fromWeakComp k t) hm0 hmk, fromWeakComp, hfilter]
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      have hempty :
          (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ k + 1 ≤ j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact Nat.not_le_of_gt j.2
      rw [padLam_of_lt (fromWeakComp k t) (Nat.lt_succ_self k), hempty, Finset.sum_empty]

/-- Médicis-Leroux weak composition identity for $q$-binomial coefficients: for $k \le n$,
$\binom{n}{k}_q = \sum_{t_0 + t_1 + \dots + t_k = n - k} q^{\sum_{i=0}^k i t_i}$
(`main.tex:189`). -/
theorem qBinom_eq_sum_weakComp {R : Type*} [Semiring R] (q : R) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q n k =
      ∑ t ∈ (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Iic (n - k)).filter
          (fun t ↦ ∑ i, t i = n - k),
        q ^ (∑ i : Fin (k + 1), i.1 * t i) := by
  rw [QAnalogue.qBinom_eq_sum_rectBox_of_le q hkn]
  refine Finset.sum_bij (fun lam _ ↦ toWeakComp k (n - k) lam) ?_ ?_ ?_ ?_
  · intro lam hlam
    have hsum : ∑ i : Fin (k + 1), toWeakComp k (n - k) lam i = n - k := by
      have huniv :
          (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ 0 ≤ j.1) = Finset.univ := by
        ext j; simp
      have h := sum_filter_toWeakComp hlam (k + 1) 0 (by omega) (by omega)
      rw [huniv] at h
      simpa [padLam] using h
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨fun i ↦ ?_, hsum⟩
    calc
      toWeakComp k (n - k) lam i ≤ ∑ j : Fin (k + 1), toWeakComp k (n - k) lam j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n - k := hsum
  · intro lam₁ hlam₁ lam₂ hlam₂ heq
    ext i
    have h1 := sum_filter_toWeakComp hlam₁ (k - i.1) (i.1 + 1) (by omega) (by omega)
    have h2 := sum_filter_toWeakComp hlam₂ (k - i.1) (i.1 + 1) (by omega) (by omega)
    have hp1 : padLam k (n - k) lam₁ (i.1 + 1) = lam₁ i := by
      simp [padLam, Nat.le_of_lt_succ (Nat.succ_lt_succ i.2)]
    have hp2 : padLam k (n - k) lam₂ (i.1 + 1) = lam₂ i := by
      simp [padLam, Nat.le_of_lt_succ (Nat.succ_lt_succ i.2)]
    rw [← hp1, ← hp2, ← h1, ← h2]
    exact Finset.sum_congr rfl fun j _ ↦ congrFun heq j
  · intro t ht
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at ht
    refine ⟨fromWeakComp k t, QAnalogue.mem_rectBox_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i₁ i₂ hij
      refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hij hj
    · intro i
      calc
        fromWeakComp k t i ≤ ∑ j : Fin (k + 1), t j :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = n - k := ht.2
    · ext i
      rw [toWeakComp, padLam_fromWeakComp ht.2 (Nat.le_of_lt i.2),
        padLam_fromWeakComp ht.2 i.2]
      have hpart :
          (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ i.1 ≤ j.1) =
            insert i ((Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ i.1 + 1 ≤ j.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot :
          i ∉ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ i.1 + 1 ≤ j.1) := by
        simp
      rw [hpart, Finset.sum_insert hnot, Nat.add_sub_cancel]
  · intro lam hlam
    congr 1
    symm
    have hcard_lt : ∀ i : Fin (k + 1),
        #((Finset.univ : Finset (Fin k)).filter fun d ↦ d.1 < i.1) = i.1 := by
      intro i
      rw [← Finset.card_range i.1]
      refine Finset.card_bij (fun d _ ↦ d.1) (fun d hd ↦ by simpa using hd)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
    calc
      (∑ i : Fin (k + 1), i.1 * toWeakComp k (n - k) lam i)
          = ∑ i : Fin (k + 1),
              ∑ d : Fin k, if d.1 < i.1 then toWeakComp k (n - k) lam i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [← hcard_lt i]
            rw [Finset.card_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ d : Fin k,
            ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun i ↦ d.1 + 1 ≤ i.1),
              toWeakComp k (n - k) lam i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hlt : d.1 < i.1
            · simp [hlt, show d.1 + 1 ≤ i.1 by omega]
            · simp [hlt, show ¬ d.1 + 1 ≤ i.1 by omega]
      _ = ∑ d : Fin k, lam d := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            have h := sum_filter_toWeakComp hlam (k - d.1) (d.1 + 1) (by omega) (by omega)
            have hp : padLam k (n - k) lam (d.1 + 1) = lam d := by
              simp [padLam, Nat.le_of_lt_succ (Nat.succ_lt_succ d.2)]
            rw [h, hp]

end

end Papers.arxiv_1410_0742
