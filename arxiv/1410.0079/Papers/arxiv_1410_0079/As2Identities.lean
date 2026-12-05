module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Dual immaculate creation
   operators and a dendriform algebra structure on the quasisymmetric functions",
   arXiv:1410.0079v10, https://arxiv.org/abs/1410.0079, DOI:
   https://doi.org/10.4153/CJM-2016-018-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_0079.WQSymOperations

/-!
# Epilogue $As^{\langle 2 \rangle}$ Identities on `TauCeti.WordSeries` and `WQSym`

Formalizes the Section 7 (`sect.epilogue`) $As^{\langle 2 \rangle}$ identities for the
non-overlapping restricted products `ncBelgthor` (`⧴`), `ncTvimadur` (`⧵`), `wqsymBelgthor`, and
`wqsymTvimadur` from Darij Grinberg, *"Dual immaculate creation operators and a dendriform algebra
structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`) under standard Lean axioms:

- Associativity and two-sided unitality of `ncBelgthor`, `ncTvimadur`, `wqsymBelgthor`, and
  `wqsymTvimadur`.
- Constant-term association-difference identities `ncBelgthor_ncTvimadur_assoc_add`,
  `ncTvimadur_ncBelgthor_assoc_add`, `ncBelgthor_ncTvimadur_assoc_diff`, and
  `ncTvimadur_ncBelgthor_assoc_diff`.
- Equation `eq.epilogue.bel-tvi` (`ncBelgthor_ncTvimadur_eq` and `wqsymBelgthor_wqsymTvimadur_eq`).
-/

public section

namespace Papers.arxiv_1410_0079

open Finset WordQuasisymmetric

section EpilogueIdentities

private def tripleSumL {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F : List ℕ+ → List ℕ+ → List ℕ+ → R) : R :=
  ∑ i : Fin (q.length + 1), ∑ j : Fin ((q.take i.1).length + 1),
    F (q.take j.1) ((q.take i.1).drop j.1) (q.drop i.1)

private def tripleSumR {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F : List ℕ+ → List ℕ+ → List ℕ+ → R) : R :=
  ∑ k : Fin (q.length + 1), ∑ m : Fin ((q.drop k.1).length + 1),
    F (q.take k.1) ((q.drop k.1).take m.1) (q.drop (k.1 + m.1))

private lemma tripleSumL_eq_tripleSumR {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F : List ℕ+ → List ℕ+ → List ℕ+ → R) :
    tripleSumL q F = tripleSumR q F := by
  rw [tripleSumL, tripleSumR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨⟨p.2.1, by
        have := p.1.2; have := p.2.2; simp only [List.length_take] at *; omega⟩,
      ⟨p.1.1 - p.2.1, by
        have := p.1.2; have := p.2.2
        simp only [List.length_take, List.length_drop] at *; omega⟩⟩)
    (fun r ↦ ⟨⟨r.1.1 + r.2.1, by
        have := r.2.2; simp only [List.length_drop] at this; omega⟩,
      ⟨r.1.1, by
        have := r.2.2; simp only [List.length_take, List.length_drop] at *; omega⟩⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun ⟨i, j⟩ _ ↦ by
      have hij : j.1 ≤ i.1 := by
        have := j.2; have := i.2; simp only [List.length_take] at *; omega
      refine Sigma.ext (Fin.ext (Nat.add_sub_of_le hij)) ((Fin.heq_ext_iff ?_).mpr rfl)
      simp [Nat.add_sub_of_le hij])
    (fun ⟨k, m⟩ _ ↦
      Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (Nat.add_sub_cancel_left k.1 m.1))))
    (fun ⟨i, j⟩ _ ↦ by
      dsimp only
      have hij : j.1 ≤ i.1 := by
        have := j.2; have := i.2; simp only [List.length_take] at *; omega
      have h1 : (q.drop j.1).take (i.1 - j.1) = (q.take i.1).drop j.1 := by
        rw [List.take_drop, Nat.add_comm j.1 (i.1 - j.1), Nat.sub_add_cancel hij]
      have h2 : j.1 + (i.1 - j.1) = i.1 := Nat.add_sub_of_le hij
      rw [h1, h2])

private lemma coeff_ncRestrictMul_left {R : Type*} [CommSemiring R]
    (P Q : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] [DecidableRel Q]
    (a b c : TauCeti.WordSeries ℕ+ R) (q : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList q)
        (ncRestrictMul R P (ncRestrictMul R Q a b) c) =
      tripleSumL q (fun u v w ↦ if Q u v ∧ P (u ++ v) w then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c else 0) := by
  rw [coeff_ncRestrictMul_ofList, tripleSumL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_ncRestrictMul_ofList]
  by_cases hP : P (q.take i.1) (q.drop i.1)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j.1 ≤ i.1 := by
      have hj := j.2; have hlen := List.length_take_le i.1 q; omega
    have htt : (q.take i.1).take j.1 = q.take j.1 := by
      rw [List.take_take]; congr 1; omega
    have htd : q.take j.1 ++ (q.take i.1).drop j.1 = q.take i.1 := by
      rw [← htt, List.take_append_drop]
    rw [htt, htd]
    by_cases hQ : Q (q.take j.1) ((q.take i.1).drop j.1) <;> simp [hQ, hP]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
    refine (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_).symm
    have hj_le : j.1 ≤ i.1 := by
      have hj := j.2; have hlen := List.length_take_le i.1 q; omega
    have htt : (q.take i.1).take j.1 = q.take j.1 := by
      rw [List.take_take]; congr 1; omega
    have hP' := h.2; rw [← htt, List.take_append_drop] at hP'; exact absurd hP' hP

private lemma coeff_ncRestrictMul_right {R : Type*} [CommSemiring R]
    (P Q : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] [DecidableRel Q]
    (a b c : TauCeti.WordSeries ℕ+ R) (q : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList q)
        (ncRestrictMul R P a (ncRestrictMul R Q b c)) =
      tripleSumR q (fun u v w ↦ if Q v w ∧ P u (v ++ w) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c else 0) := by
  rw [coeff_ncRestrictMul_ofList, tripleSumR]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_ncRestrictMul_ofList]
  by_cases hP : P (q.take k.1) (q.drop k.1)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have htd : (q.drop k.1).take m.1 ++ q.drop (k.1 + m.1) = q.drop k.1 := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [htd]
    by_cases hQ : Q ((q.drop k.1).take m.1) (q.drop (k.1 + m.1)) <;>
      simp [hQ, hP, mul_assoc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
    refine (Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_).symm
    have hP' := h.2
    rw [← List.drop_drop, List.take_append_drop] at hP'
    exact absurd hP' hP

private lemma ncRestrictMul_left_right_eq {R : Type*} [CommSemiring R]
    (P₁ Q₁ P₂ Q₂ : List ℕ+ → List ℕ+ → Prop)
    [DecidableRel P₁] [DecidableRel Q₁] [DecidableRel P₂] [DecidableRel Q₂]
    (hcond : ∀ u v w : List ℕ+, (Q₁ u v ∧ P₁ (u ++ v) w) ↔ (Q₂ v w ∧ P₂ u (v ++ w)))
    (a b c : TauCeti.WordSeries ℕ+ R) :
    ncRestrictMul R P₁ (ncRestrictMul R Q₁ a b) c =
      ncRestrictMul R P₂ a (ncRestrictMul R Q₂ b c) := by
  refine TauCeti.WordSeries.ext fun q ↦ ?_
  rw [← FreeMonoid.ofList_toList q, coeff_ncRestrictMul_left, coeff_ncRestrictMul_right,
    tripleSumL_eq_tripleSumR]
  simp only [hcond]

private lemma ncRestrictMul_one_left {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] (h0 : ∀ w : List ℕ+, P [] w)
    (a : TauCeti.WordSeries ℕ+ R) : ncRestrictMul R P 1 a = a := by
  classical refine TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncRestrictMul, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
  · simp [h0 w.toList]
  · intro i _ hne
    have hne0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    have hw : FreeMonoid.ofList (w.toList.take i.1) ≠ 1 := fun h ↦ by
      have hlen := congrArg (fun x : FreeMonoid ℕ+ ↦ x.toList.length) h
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_one, List.length_take,
        List.length_nil] at hlen
      have := i.2; omega
    simp [TauCeti.WordSeries.coeff_one, hw]
  · intro h; exact absurd (mem_univ _) h

private lemma ncRestrictMul_one_right {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] (h0 : ∀ w : List ℕ+, P w [])
    (a : TauCeti.WordSeries ℕ+ R) : ncRestrictMul R P a 1 = a := by
  classical refine TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncRestrictMul, Finset.sum_eq_single ⟨w.toList.length, Nat.lt_succ_self _⟩]
  · simp [h0 w.toList]
  · intro i _ hne
    have hne_len : i.1 ≠ w.toList.length := fun h ↦ hne (Fin.ext h)
    have hw : FreeMonoid.ofList (w.toList.drop i.1) ≠ 1 := fun h ↦ by
      have hlen := congrArg (fun x : FreeMonoid ℕ+ ↦ x.toList.length) h
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_one, List.length_drop,
        List.length_nil] at hlen
      have := i.2; omega
    simp [TauCeti.WordSeries.coeff_one, hw]
  · intro h; exact absurd (mem_univ _) h

/-- Associativity of `ncBelgthor` on `TauCeti.WordSeries ℕ+ R`. -/
theorem ncBelgthor_assoc {R : Type*} [CommSemiring R] (a b c : TauCeti.WordSeries ℕ+ R) :
    ncBelgthor R (ncBelgthor R a b) c = ncBelgthor R a (ncBelgthor R b c) := by
  classical
  simp only [ncBelgthor_eq_ncRestrictMul]
  refine ncRestrictMul_left_right_eq _ _ _ _ (fun u v w ↦ ?_) a b c
  simp only [maxWordSupp_append, minWordSupp_append, max_le_iff, le_min_iff]; tauto

@[simp] theorem one_ncBelgthor {R : Type*} [CommSemiring R] (a : TauCeti.WordSeries ℕ+ R) :
    ncBelgthor R 1 a = a := by
  classical
  rw [ncBelgthor_eq_ncRestrictMul]
  exact ncRestrictMul_one_left (fun u v ↦ maxWordSupp u ≤ minWordSupp v)
    (fun _ ↦ by simp) a

@[simp] theorem ncBelgthor_one {R : Type*} [CommSemiring R] (a : TauCeti.WordSeries ℕ+ R) :
    ncBelgthor R a 1 = a := by
  classical
  rw [ncBelgthor_eq_ncRestrictMul]
  exact ncRestrictMul_one_right (fun u v ↦ maxWordSupp u ≤ minWordSupp v)
    (fun _ ↦ by simp) a

/-- Associativity of `ncTvimadur` on `TauCeti.WordSeries ℕ+ R`. -/
theorem ncTvimadur_assoc {R : Type*} [CommSemiring R] (a b c : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R (ncTvimadur R a b) c = ncTvimadur R a (ncTvimadur R b c) := by
  classical
  simp only [ncTvimadur_eq_ncRestrictMul]
  refine ncRestrictMul_left_right_eq _ _ _ _ (fun u v w ↦ ?_) a b c
  simp only [maxWordSupp_append, minWordSupp_append, max_lt_iff, lt_min_iff]; tauto

@[simp] theorem one_ncTvimadur {R : Type*} [CommSemiring R] (a : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R 1 a = a := by
  classical
  rw [ncTvimadur_eq_ncRestrictMul]
  exact ncRestrictMul_one_left (fun u v ↦ maxWordSupp u < minWordSupp v)
    (fun w ↦ by simp [pos_minWordSupp]) a

@[simp] theorem ncTvimadur_one {R : Type*} [CommSemiring R] (a : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R a 1 = a := by
  classical
  rw [ncTvimadur_eq_ncRestrictMul]
  exact ncRestrictMul_one_right (fun u v ↦ maxWordSupp u < minWordSupp v)
    (fun _ ↦ by simp [maxWordSupp_lt_top]) a

/-- Associativity of `wqsymBelgthor` on `WQSym R`. -/
theorem wqsymBelgthor_assoc {R : Type*} [CommSemiring R] (a b c : WQSym R) :
    wqsymBelgthor R (wqsymBelgthor R a b) c = wqsymBelgthor R a (wqsymBelgthor R b c) :=
  Subtype.ext (by simpa using ncBelgthor_assoc a.1 b.1 c.1)

@[simp] theorem one_wqsymBelgthor {R : Type*} [CommSemiring R] (a : WQSym R) :
    wqsymBelgthor R 1 a = a := Subtype.ext (by simp)

@[simp] theorem wqsymBelgthor_one {R : Type*} [CommSemiring R] (a : WQSym R) :
    wqsymBelgthor R a 1 = a := Subtype.ext (by simp)

/-- Associativity of `wqsymTvimadur` on `WQSym R`. -/
theorem wqsymTvimadur_assoc {R : Type*} [CommSemiring R] (a b c : WQSym R) :
    wqsymTvimadur R (wqsymTvimadur R a b) c = wqsymTvimadur R a (wqsymTvimadur R b c) :=
  Subtype.ext (by simpa using ncTvimadur_assoc a.1 b.1 c.1)

@[simp] theorem one_wqsymTvimadur {R : Type*} [CommSemiring R] (a : WQSym R) :
    wqsymTvimadur R 1 a = a := Subtype.ext (by simp)

@[simp] theorem wqsymTvimadur_one {R : Type*} [CommSemiring R] (a : WQSym R) :
    wqsymTvimadur R a 1 = a := Subtype.ext (by simp)

private lemma tripleSumL_nil_part {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F : List ℕ+ → List ℕ+ → List ℕ+ → R) :
    tripleSumL q (fun u v w ↦ if v = [] then F u [] w else 0) =
      ∑ i : Fin (q.length + 1), F (q.take i.1) [] (q.drop i.1) := by
  rw [tripleSumL]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.last (q.take i.1).length)]
  · simp [Nat.min_eq_left (Nat.le_of_lt_succ i.2)]
  · intro j _ hjne
    have hne : (q.take i.1).drop j.1 ≠ [] := fun h ↦ hjne (Fin.ext (by
      have hlen := congrArg List.length h
      rw [List.length_drop, List.length_nil] at hlen
      rw [Fin.val_last]
      have := j.2; omega))
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro h; exact absurd (mem_univ _) h

private lemma tripleSumR_nil_part {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F : List ℕ+ → List ℕ+ → List ℕ+ → R) :
    tripleSumR q (fun u v w ↦ if v = [] then F u [] w else 0) =
      ∑ k : Fin (q.length + 1), F (q.take k.1) [] (q.drop k.1) := by
  rw [tripleSumR]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
  · simp
  · intro m _ hmne
    have hm0 : m.1 ≠ 0 := fun h ↦ hmne (Fin.ext h)
    have hne : (q.drop k.1).take m.1 ≠ [] := fun h ↦ by
      have hlen := congrArg List.length h
      rw [List.length_take, List.length_nil] at hlen; have := m.2; omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro h; exact absurd (mem_univ _) h

private lemma tripleSumL_add {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F G : List ℕ+ → List ℕ+ → List ℕ+ → R) :
    tripleSumL q (fun u v w ↦ F u v w + G u v w) = tripleSumL q F + tripleSumL q G := by
  simp only [tripleSumL, Finset.sum_add_distrib]

private lemma tripleSumR_add {R : Type*} [CommSemiring R] (q : List ℕ+)
    (F G : List ℕ+ → List ℕ+ → List ℕ+ → R) :
    tripleSumR q (fun u v w ↦ F u v w + G u v w) = tripleSumR q F + tripleSumR q G := by
  simp only [tripleSumR, Finset.sum_add_distrib]

private lemma ncRestrictMul_assoc_split_add {R : Type*} [CommSemiring R]
    (P₁ Q₁ P₂ Q₂ R₁ R₂ : List ℕ+ → List ℕ+ → Prop)
    [DecidableRel P₁] [DecidableRel Q₁] [DecidableRel P₂] [DecidableRel Q₂]
    [DecidableRel R₁] [DecidableRel R₂]
    (hnonempty : ∀ u v w : List ℕ+, v ≠ [] →
      ((Q₁ u v ∧ P₁ (u ++ v) w) ↔ (Q₂ v w ∧ P₂ u (v ++ w))))
    (hnilL : ∀ u w : List ℕ+, (Q₁ u [] ∧ P₁ (u ++ []) w) ↔ R₁ u w)
    (hnilR : ∀ u w : List ℕ+, (Q₂ [] w ∧ P₂ u ([] ++ w)) ↔ R₂ u w)
    (a b c : TauCeti.WordSeries ℕ+ R) :
    ncRestrictMul R P₁ (ncRestrictMul R Q₁ a b) c +
        TauCeti.WordSeries.constantCoeff b • ncRestrictMul R R₂ a c =
      ncRestrictMul R P₂ a (ncRestrictMul R Q₂ b c) +
        TauCeti.WordSeries.constantCoeff b • ncRestrictMul R R₁ a c := by
  classical
  refine TauCeti.WordSeries.ext fun q ↦ ?_
  let F₁ (u v w : List ℕ+) : R :=
    if Q₁ u v ∧ P₁ (u ++ v) w then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c
    else 0
  let F₂ (u v w : List ℕ+) : R :=
    if Q₂ v w ∧ P₂ u (v ++ w) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c
    else 0
  have hF₁ : F₁ = fun u v w ↦
      (if v = [] then F₁ u [] w else 0) + (if v ≠ [] then F₁ u v w else 0) := by
    funext u v w; by_cases hv : v = [] <;> simp [hv]
  have hF₂ : F₂ = fun u v w ↦
      (if v = [] then F₂ u [] w else 0) + (if v ≠ [] then F₂ u v w else 0) := by
    funext u v w; by_cases hv : v = [] <;> simp [hv]
  have hne_eq : (fun u v w ↦ if v ≠ [] then F₁ u v w else 0) =
      fun u v w ↦ if v ≠ [] then F₂ u v w else 0 := by
    funext u v w; by_cases hv : v = []
    · simp [hv]
    · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, F₁, F₂, hnonempty u v w hv]
  have hL_nil : (∑ i : Fin (q.toList.length + 1), F₁ (q.toList.take i.1) [] (q.toList.drop i.1)) =
      TauCeti.WordSeries.constantCoeff b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList q.toList) (ncRestrictMul R R₁ a c) := by
    rw [coeff_ncRestrictMul_ofList, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [F₁, hnilL, TauCeti.WordSeries.constantCoeff_apply]
    change (if R₁ _ _ then _ * TauCeti.WordSeries.coeff 1 b * _ else 0) = _
    by_cases hR : R₁ (q.toList.take i.1) (q.toList.drop i.1) <;> simp [hR]; ring
  have hR_nil : (∑ k : Fin (q.toList.length + 1), F₂ (q.toList.take k.1) [] (q.toList.drop k.1)) =
      TauCeti.WordSeries.constantCoeff b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList q.toList) (ncRestrictMul R R₂ a c) := by
    rw [coeff_ncRestrictMul_ofList, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F₂, hnilR, TauCeti.WordSeries.constantCoeff_apply]
    change (if R₂ _ _ then _ * TauCeti.WordSeries.coeff 1 b * _ else 0) = _
    by_cases hR : R₂ (q.toList.take k.1) (q.toList.drop k.1) <;> simp [hR]; ring
  rw [← FreeMonoid.ofList_toList q, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add,
    TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
    coeff_ncRestrictMul_left, coeff_ncRestrictMul_right]
  change tripleSumL q.toList F₁ + _ = tripleSumR q.toList F₂ + _
  rw [hF₁, hF₂, tripleSumL_add, tripleSumR_add, tripleSumL_nil_part, tripleSumR_nil_part,
    hL_nil, hR_nil, ← hne_eq, tripleSumL_eq_tripleSumR]
  ac_rfl

private lemma belgthor_tvimadur_nonempty_iff (u v w : List ℕ+) (hv : v ≠ []) :
    (maxWordSupp u ≤ minWordSupp v ∧ maxWordSupp (u ++ v) < minWordSupp w) ↔
      (maxWordSupp v < minWordSupp w ∧ maxWordSupp u ≤ minWordSupp (v ++ w)) := by
  have hmv : minWordSupp v ≤ maxWordSupp v := minWordSupp_le_maxWordSupp hv
  simp only [maxWordSupp_append, minWordSupp_append, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨huv, huw, hvw⟩; exact ⟨hvw, huv, le_trans huv (le_trans hmv hvw.le)⟩
  · rintro ⟨hvw, huv, _⟩; exact ⟨huv, lt_of_le_of_lt huv (lt_of_le_of_lt hmv hvw), hvw⟩

private lemma tvimadur_belgthor_nonempty_iff (u v w : List ℕ+) (hv : v ≠ []) :
    (maxWordSupp u < minWordSupp v ∧ maxWordSupp (u ++ v) ≤ minWordSupp w) ↔
      (maxWordSupp v ≤ minWordSupp w ∧ maxWordSupp u < minWordSupp (v ++ w)) := by
  have hmv : minWordSupp v ≤ maxWordSupp v := minWordSupp_le_maxWordSupp hv
  simp only [maxWordSupp_append, minWordSupp_append, max_le_iff, lt_min_iff]
  constructor
  · rintro ⟨huv, huw, hvw⟩; exact ⟨hvw, huv, lt_of_lt_of_le huv (le_trans hmv hvw)⟩
  · rintro ⟨hvw, huv, _⟩; exact ⟨huv, lt_of_lt_of_le huv (le_trans hmv hvw) |>.le, hvw⟩

/-- Semiring form of the first Epilogue association-difference identity (Section 7):
`(a ⧴ b) ⧵ c + ε(b) • (a ⧴ c) = a ⧴ (b ⧵ c) + ε(b) • (a ⧵ c)`. -/
theorem ncBelgthor_ncTvimadur_assoc_add {R : Type*} [CommSemiring R]
    (a b c : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R (ncBelgthor R a b) c + TauCeti.WordSeries.constantCoeff b • ncBelgthor R a c =
      ncBelgthor R a (ncTvimadur R b c) +
        TauCeti.WordSeries.constantCoeff b • ncTvimadur R a c := by
  classical
  simp only [ncBelgthor_eq_ncRestrictMul, ncTvimadur_eq_ncRestrictMul]
  exact ncRestrictMul_assoc_split_add
    (fun u v ↦ maxWordSupp u < minWordSupp v) (fun u v ↦ maxWordSupp u ≤ minWordSupp v)
    (fun u v ↦ maxWordSupp u ≤ minWordSupp v) (fun u v ↦ maxWordSupp u < minWordSupp v)
    (fun u w ↦ maxWordSupp u < minWordSupp w) (fun u w ↦ maxWordSupp u ≤ minWordSupp w)
    belgthor_tvimadur_nonempty_iff
    (fun u w ↦ by simp) (fun u w ↦ by simp [pos_minWordSupp]) a b c

/-- Semiring form of the second Epilogue association-difference identity (Section 7):
`(a ⧵ b) ⧴ c + ε(b) • (a ⧵ c) = a ⧵ (b ⧴ c) + ε(b) • (a ⧴ c)`. -/
theorem ncTvimadur_ncBelgthor_assoc_add {R : Type*} [CommSemiring R]
    (a b c : TauCeti.WordSeries ℕ+ R) :
    ncBelgthor R (ncTvimadur R a b) c + TauCeti.WordSeries.constantCoeff b • ncTvimadur R a c =
      ncTvimadur R a (ncBelgthor R b c) +
        TauCeti.WordSeries.constantCoeff b • ncBelgthor R a c := by
  classical
  simp only [ncBelgthor_eq_ncRestrictMul, ncTvimadur_eq_ncRestrictMul]
  exact ncRestrictMul_assoc_split_add
    (fun u v ↦ maxWordSupp u ≤ minWordSupp v) (fun u v ↦ maxWordSupp u < minWordSupp v)
    (fun u v ↦ maxWordSupp u < minWordSupp v) (fun u v ↦ maxWordSupp u ≤ minWordSupp v)
    (fun u w ↦ maxWordSupp u ≤ minWordSupp w) (fun u w ↦ maxWordSupp u < minWordSupp w)
    tvimadur_belgthor_nonempty_iff
    (fun u w ↦ by simp [maxWordSupp_lt_top]) (fun u w ↦ by simp) a b c

/-- First Epilogue association-difference identity (Section 7):
`(a ⧴ b) ⧵ c - a ⧴ (b ⧵ c) = ε(b) • (a ⧵ c - a ⧴ c)`. -/
theorem ncBelgthor_ncTvimadur_assoc_diff {R : Type*} [CommRing R]
    (a b c : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R (ncBelgthor R a b) c - ncBelgthor R a (ncTvimadur R b c) =
      TauCeti.WordSeries.constantCoeff b • (ncTvimadur R a c - ncBelgthor R a c) := by
  have h := ncBelgthor_ncTvimadur_assoc_add a b c
  rw [smul_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)

/-- Second Epilogue association-difference identity (Section 7):
`(a ⧵ b) ⧴ c - a ⧵ (b ⧴ c) = ε(b) • (a ⧴ c - a ⧵ c)`. -/
theorem ncTvimadur_ncBelgthor_assoc_diff {R : Type*} [CommRing R]
    (a b c : TauCeti.WordSeries ℕ+ R) :
    ncBelgthor R (ncTvimadur R a b) c - ncTvimadur R a (ncBelgthor R b c) =
      TauCeti.WordSeries.constantCoeff b • (ncBelgthor R a c - ncTvimadur R a c) := by
  have h := ncTvimadur_ncBelgthor_assoc_add a b c
  rw [smul_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)

/-- Epilogue $As^{\langle 2 \rangle}$ identity (`eq.epilogue.bel-tvi`):
`(a ⧴ b) ⧵ c + (a ⧵ b) ⧴ c = a ⧴ (b ⧵ c) + a ⧵ (b ⧴ c)`. -/
theorem ncBelgthor_ncTvimadur_eq {R : Type*} [CommSemiring R] (a b c : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R (ncBelgthor R a b) c + ncBelgthor R (ncTvimadur R a b) c =
      ncBelgthor R a (ncTvimadur R b c) + ncTvimadur R a (ncBelgthor R b c) := by
  classical
  refine TauCeti.WordSeries.ext fun q ↦ ?_
  let FL1 (u v w : List ℕ+) : R :=
    if maxWordSupp u ≤ minWordSupp v ∧ maxWordSupp (u ++ v) < minWordSupp w then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c
    else 0
  let FL2 (u v w : List ℕ+) : R :=
    if maxWordSupp u < minWordSupp v ∧ maxWordSupp (u ++ v) ≤ minWordSupp w then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c
    else 0
  let FR1 (u v w : List ℕ+) : R :=
    if maxWordSupp v < minWordSupp w ∧ maxWordSupp u ≤ minWordSupp (v ++ w) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c
    else 0
  let FR2 (u v w : List ℕ+) : R :=
    if maxWordSupp v ≤ minWordSupp w ∧ maxWordSupp u < minWordSupp (v ++ w) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList w) c
    else 0
  have heq : (fun u v w ↦ FL1 u v w + FL2 u v w) = fun u v w ↦ FR1 u v w + FR2 u v w := by
    funext u v w; by_cases hv : v = []
    · subst hv; simp only [FL1, FL2, FR1, FR2, maxWordSupp_nil, minWordSupp_nil,
        List.append_nil, List.nil_append, le_top, true_and, maxWordSupp_lt_top, pos_minWordSupp,
        zero_le, add_comm]
    · simp only [FL1, FL2, FR1, FR2, belgthor_tvimadur_nonempty_iff u v w hv,
        tvimadur_belgthor_nonempty_iff u v w hv]
  rw [← FreeMonoid.ofList_toList q, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add]
  simp only [ncBelgthor_eq_ncRestrictMul, ncTvimadur_eq_ncRestrictMul]
  rw [coeff_ncRestrictMul_left, coeff_ncRestrictMul_left, coeff_ncRestrictMul_right,
    coeff_ncRestrictMul_right, ← tripleSumL_add, ← tripleSumR_add, heq, tripleSumL_eq_tripleSumR]

/-- Epilogue $As^{\langle 2 \rangle}$ identity restricted to `WQSym R`. -/
theorem wqsymBelgthor_wqsymTvimadur_eq {R : Type*} [CommSemiring R] (a b c : WQSym R) :
    wqsymTvimadur R (wqsymBelgthor R a b) c + wqsymBelgthor R (wqsymTvimadur R a b) c =
      wqsymBelgthor R a (wqsymTvimadur R b c) + wqsymTvimadur R a (wqsymBelgthor R b c) :=
  Subtype.ext (by simpa using ncBelgthor_ncTvimadur_eq a.1 b.1 c.1)

end EpilogueIdentities

end Papers.arxiv_1410_0079
