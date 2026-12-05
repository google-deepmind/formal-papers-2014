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
import Papers.arxiv_1410_0079.As2Identities

/-!
# Lifts of Restricted Products to `FQSym` and Epilogue Non-Closure

Formalizes the `FQSym` results from Section 6 (`sect.WQSym`, Proposition `prop.FQSym.closed` and
Remark `rmk.FQSym.closed` (a)–(b)) and the Epilogue non-closure remark from Section 7
(`sect.epilogue`) of Darij Grinberg, *"Dual immaculate creation operators and a dendriform algebra
structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`) under standard Lean axioms:

1. **Standardization cut invariances**: proves invariance of `minWordSupp (w.drop ℓ) <
   minWordSupp (w.take ℓ)` and `maxWordSupp (w.take ℓ) ≤ minWordSupp (w.drop ℓ)` under `stdWord`,
   together with the sharpness counterexample `w = [1, 2, 1]`, `ℓ = 2` for the reversed strict
   inequality.
2. **Closure of `FQSym R` under `≻` and `⧴` (`prop.FQSym.closed`)**: proves
   `wqsymSucc_mem_fqsymSubalgebra` and `wqsymBelgthor_mem_fqsymSubalgebra`, constructs `fqsymSucc`
   and `fqsymBelgthor`, establishes associativity and two-sided unitality of `fqsymBelgthor`, and
   proves non-closure of `FQSym R` under `≺`, `∘`, and `⧵` over `[Nontrivial R]`.
3. **Explicit formulas on the `G_σ` basis (`rmk.FQSym.closed` (a)–(b))**: proves the filter
   expansion `fqsymG_fqsymSucc` and the one-term shifted concatenation formula
   `fqsymG_fqsymBelgthor` (`G_σ ⧴ G_τ = G_{σ τ^{+ℓ}}`).
4. **Epilogue $H_2 H_1$ non-membership**: defines `fqsymH R m = fqsymG R ⟨m, 1⟩`, bridges it under
   `abelianizeWQSym` to `NSym.completeHomogQSym R m`, and proves that `fqsymH R 2 * fqsymH R 1`
   does not lie in the `R`-linear span of `{H_3, H_1 ≻ (H_1 ≻ H_1), (H_1 ≻ H_1) ≻ H_1,
   H_1 ≻ H_2, H_2 ≻ H_1}` over `[Nontrivial R]`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset WordQuasisymmetric

/-! ### 1. Standardization Cut Invariances -/

section StandardizationCuts

private lemma mem_take_iff_getElem {α : Type*} (w : List α) (ℓ : ℕ) (a : α) :
    a ∈ w.take ℓ ↔ ∃ (i : ℕ) (hi : i < w.length), i < ℓ ∧ w[i] = a := by
  refine ⟨fun ha ↦ ?_, fun ⟨i, hi, hiℓ, ha⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
    have hkℓ : k < ℓ := lt_of_lt_of_le hk (List.length_take_le ℓ w)
    have hkw : k < w.length := lt_of_lt_of_le hk (List.length_take_le' ℓ w)
    exact ⟨k, hkw, hkℓ, by simpa using hka⟩
  · rw [← ha]
    have hk : i < (w.take ℓ).length := by rw [List.length_take]; exact lt_min hiℓ hi
    exact List.getElem_take ▸ List.getElem_mem hk

private lemma mem_drop_iff_getElem {α : Type*} (w : List α) (ℓ : ℕ) (b : α) :
    b ∈ w.drop ℓ ↔ ∃ (j : ℕ) (hj : j < w.length), ℓ ≤ j ∧ w[j] = b := by
  refine ⟨fun hb ↦ ?_, fun ⟨j, hj, hℓj, hb⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
    have hkw : ℓ + k < w.length := by rw [List.length_drop] at hk; omega
    exact ⟨ℓ + k, hkw, Nat.le_add_right ℓ k, by simpa using hkb⟩
  · rw [← hb]
    have hk : j - ℓ < (w.drop ℓ).length := by rw [List.length_drop]; omega
    have hsub : ℓ + (j - ℓ) = j := Nat.add_sub_of_le hℓj
    simpa [hsub] using List.getElem_mem hk

private lemma getElem_stdWord_eq (w : List ℕ+) (k : ℕ) (hk : k < w.length)
    (hk' : k < (stdWord w).length) :
    (stdWord w)[k]'hk' = Nat.succPNat (w.stdPerm ⟨k, hk⟩).val := by
  simp only [stdWord_def, List.getElem_ofFn]

/-- Standardization preserves the cut comparison `min Supp (w[ℓ:]) < min Supp (w[:ℓ])`
(Section 6, after Remark `rmk.FQSym.closed`). -/
theorem minWordSupp_drop_lt_take_iff_stdWord (w : List ℕ+) (ℓ : ℕ) :
    minWordSupp ((stdWord w).drop ℓ) < minWordSupp ((stdWord w).take ℓ) ↔
      minWordSupp (w.drop ℓ) < minWordSupp (w.take ℓ) := by
  simp only [minWordSupp_lt_minWordSupp_iff, mem_take_iff_getElem, mem_drop_iff_getElem,
    length_stdWord]
  constructor
  · rintro ⟨_, ⟨j, hj, hℓj, rfl⟩, hlt⟩
    refine ⟨w[j]'hj, ⟨j, hj, hℓj, rfl⟩, ?_⟩
    rintro _ ⟨i, hi, hiℓ, rfl⟩
    have h1 := hlt ((stdWord w)[i]'(by rw [length_stdWord]; exact hi)) ⟨i, hi, hiℓ, rfl⟩
    rw [getElem_stdWord_eq w j hj _, getElem_stdWord_eq w i hi _,
      Nat.succPNat_lt_succPNat, ← Fin.lt_def, List.stdPerm_lt_iff] at h1
    rcases h1 with hlt_ji | ⟨_, hji⟩
    · simpa [List.get_eq_getElem] using hlt_ji
    · have hji' : j < i := Fin.lt_def.mp hji; omega
  · rintro ⟨_, ⟨j, hj, hℓj, rfl⟩, hlt⟩
    refine ⟨(stdWord w)[j]'(by rw [length_stdWord]; exact hj), ⟨j, hj, hℓj, rfl⟩, ?_⟩
    rintro _ ⟨i, hi, hiℓ, rfl⟩
    rw [getElem_stdWord_eq w j hj _, getElem_stdWord_eq w i hi _,
      Nat.succPNat_lt_succPNat, ← Fin.lt_def, List.stdPerm_lt_iff]
    exact Or.inl (by simpa [List.get_eq_getElem] using hlt (w[i]'hi) ⟨i, hi, hiℓ, rfl⟩)

/-- Standardization preserves the cut comparison `max Supp (w[:ℓ]) ≤ min Supp (w[ℓ:])`. -/
theorem maxWordSupp_take_le_drop_iff_stdWord (w : List ℕ+) (ℓ : ℕ) :
    maxWordSupp ((stdWord w).take ℓ) ≤ minWordSupp ((stdWord w).drop ℓ) ↔
      maxWordSupp (w.take ℓ) ≤ minWordSupp (w.drop ℓ) := by
  simp only [maxWordSupp_le_minWordSupp_iff, mem_take_iff_getElem, mem_drop_iff_getElem,
    length_stdWord]
  constructor
  · rintro h _ ⟨i, hi, hiℓ, rfl⟩ _ ⟨j, hj, hℓj, rfl⟩
    have h1 := h ((stdWord w)[i]'(by rw [length_stdWord]; exact hi)) ⟨i, hi, hiℓ, rfl⟩
      ((stdWord w)[j]'(by rw [length_stdWord]; exact hj)) ⟨j, hj, hℓj, rfl⟩
    rw [getElem_stdWord_eq w i hi _, getElem_stdWord_eq w j hj _, ← PNat.coe_le_coe,
      Nat.succPNat_coe, Nat.succPNat_coe, Nat.succ_le_succ_iff] at h1
    change w.stdPerm ⟨i, hi⟩ ≤ w.stdPerm ⟨j, hj⟩ at h1
    rw [List.stdPerm_le_iff] at h1
    rcases h1 with hlt_ij | ⟨heq_ij, _⟩
    · exact le_of_lt (by simpa [List.get_eq_getElem] using hlt_ij)
    · exact le_of_eq (by simpa [List.get_eq_getElem] using heq_ij)
  · rintro h _ ⟨i, hi, hiℓ, rfl⟩ _ ⟨j, hj, hℓj, rfl⟩
    rw [getElem_stdWord_eq w i hi _, getElem_stdWord_eq w j hj _, ← PNat.coe_le_coe,
      Nat.succPNat_coe, Nat.succPNat_coe, Nat.succ_le_succ_iff]
    change w.stdPerm ⟨i, hi⟩ ≤ w.stdPerm ⟨j, hj⟩
    rw [List.stdPerm_le_iff]
    have hij_le := h (w[i]'hi) ⟨i, hi, hiℓ, rfl⟩ (w[j]'hj) ⟨j, hj, hℓj, rfl⟩
    rcases lt_or_eq_of_le hij_le with hlt_ij | heq_ij
    · exact Or.inl (by simpa [List.get_eq_getElem] using hlt_ij)
    · exact Or.inr ⟨by simpa [List.get_eq_getElem] using heq_ij,
        Fin.le_def.mpr (by dsimp; omega)⟩

private lemma stdPerm_one_two_one :
    ([1, 2, 1] : List ℕ+).stdPerm = Equiv.swap (1 : Fin 3) 2 :=
  (List.eq_stdPerm_iff.mpr (by decide)).symm

private lemma stdWord_one_two_one : stdWord [1, 2, 1] = [1, 3, 2] := by
  rw [stdWord_def, stdPerm_one_two_one, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  decide

/-- Sharpness counterexample (Section 6, after Remark `rmk.FQSym.closed`): the reversed strict
cut inequality `min Supp (w[:ℓ]) < min Supp (w[ℓ:])` is not invariant under `stdWord`, as shown
by `w = [1, 2, 1]` and `ℓ = 2` (`stdWord [1, 2, 1] = [1, 3, 2]`). -/
theorem exists_not_minWordSupp_take_lt_drop_iff_stdWord :
    ∃ (w : List ℕ+) (ℓ : ℕ),
      ¬ (minWordSupp ((stdWord w).take ℓ) < minWordSupp ((stdWord w).drop ℓ) ↔
        minWordSupp (w.take ℓ) < minWordSupp (w.drop ℓ)) := by
  refine ⟨[1, 2, 1], 2, fun hiff ↦ ?_⟩
  rw [stdWord_one_two_one] at hiff
  have h1 : minWordSupp ([1, 3, 2].take 2) < minWordSupp ([1, 3, 2].drop 2) := by
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      minWordSupp_def]
    decide
  have h2 : ¬ (minWordSupp ([1, 2, 1].take 2) < minWordSupp ([1, 2, 1].drop 2)) := by
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      minWordSupp_def]
    decide
  exact h2 (hiff.mp h1)

end StandardizationCuts

/-! ### 2. Closure of `FQSym R` under `≻` and `⧴`, and Non-Closure under `≺`, `∘`, `⧵` -/

section FQSymClosure

private lemma wordSeries_coeff_sum {ι α S : Type*} [AddCommMonoid S] (w : FreeMonoid ι)
    (s : Finset α) (f : α → TauCeti.WordSeries ι S) :
    TauCeti.WordSeries.coeff w (∑ i ∈ s, f i) =
      ∑ i ∈ s, TauCeti.WordSeries.coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, TauCeti.WordSeries.coeff_add]

/-- `FQSym R` is closed under `wqsymSucc` (Proposition `prop.FQSym.closed`). -/
theorem wqsymSucc_mem_fqsymSubalgebra {R : Type*} [CommSemiring R] {f g : WQSym R}
    (hf : f ∈ fqsymSubalgebra R) (hg : g ∈ fqsymSubalgebra R) :
    wqsymSucc R f g ∈ fqsymSubalgebra R := by
  rw [mem_fqsymSubalgebra_iff] at hf hg ⊢
  intro u v huv
  have hlen : u.toList.length = v.toList.length := by
    simpa [length_stdWord] using congrArg List.length huv
  rw [coe_wqsymSucc, coeff_ncSucc, coeff_ncSucc]
  refine Finset.sum_equiv (finCongr (congrArg (· + 1) hlen)) (fun _ ↦ by simp) fun i _ ↦ ?_
  have htake : stdWord (FreeMonoid.ofList (u.toList.take i.1)).toList =
      stdWord (FreeMonoid.ofList (v.toList.take i.1)).toList := by
    change stdWord (u.toList.take i.1) = stdWord (v.toList.take i.1)
    rw [← stdWord_take, huv, stdWord_take]
  have hdrop : stdWord (FreeMonoid.ofList (u.toList.drop i.1)).toList =
      stdWord (FreeMonoid.ofList (v.toList.drop i.1)).toList := by
    change stdWord (u.toList.drop i.1) = stdWord (v.toList.drop i.1)
    rw [← stdWord_drop, huv, stdWord_drop]
  have hcmp : minWordSupp (u.toList.drop i.1) < minWordSupp (u.toList.take i.1) ↔
      minWordSupp (v.toList.drop i.1) < minWordSupp (v.toList.take i.1) := by
    rw [← minWordSupp_drop_lt_take_iff_stdWord u.toList i.1,
      ← minWordSupp_drop_lt_take_iff_stdWord v.toList i.1, huv]
  change (if minWordSupp (u.toList.drop i.1) < minWordSupp (u.toList.take i.1) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (u.toList.take i.1)) f.1 *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (u.toList.drop i.1)) g.1
    else 0) =
    if minWordSupp (v.toList.drop i.1) < minWordSupp (v.toList.take i.1) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (v.toList.take i.1)) f.1 *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (v.toList.drop i.1)) g.1
    else 0
  rw [hf _ _ htake, hg _ _ hdrop, if_congr hcmp rfl rfl]

/-- `FQSym R` is closed under `wqsymBelgthor` (Proposition `prop.FQSym.closed`). -/
theorem wqsymBelgthor_mem_fqsymSubalgebra {R : Type*} [CommSemiring R] {f g : WQSym R}
    (hf : f ∈ fqsymSubalgebra R) (hg : g ∈ fqsymSubalgebra R) :
    wqsymBelgthor R f g ∈ fqsymSubalgebra R := by
  rw [mem_fqsymSubalgebra_iff] at hf hg ⊢
  intro u v huv
  have hlen : u.toList.length = v.toList.length := by
    simpa [length_stdWord] using congrArg List.length huv
  rw [coe_wqsymBelgthor, coeff_ncBelgthor, coeff_ncBelgthor]
  refine Finset.sum_equiv (finCongr (congrArg (· + 1) hlen)) (fun _ ↦ by simp) fun i _ ↦ ?_
  have htake : stdWord (FreeMonoid.ofList (u.toList.take i.1)).toList =
      stdWord (FreeMonoid.ofList (v.toList.take i.1)).toList := by
    change stdWord (u.toList.take i.1) = stdWord (v.toList.take i.1)
    rw [← stdWord_take, huv, stdWord_take]
  have hdrop : stdWord (FreeMonoid.ofList (u.toList.drop i.1)).toList =
      stdWord (FreeMonoid.ofList (v.toList.drop i.1)).toList := by
    change stdWord (u.toList.drop i.1) = stdWord (v.toList.drop i.1)
    rw [← stdWord_drop, huv, stdWord_drop]
  have hcmp : maxWordSupp (u.toList.take i.1) ≤ minWordSupp (u.toList.drop i.1) ↔
      maxWordSupp (v.toList.take i.1) ≤ minWordSupp (v.toList.drop i.1) := by
    rw [← maxWordSupp_take_le_drop_iff_stdWord u.toList i.1,
      ← maxWordSupp_take_le_drop_iff_stdWord v.toList i.1, huv]
  change (if maxWordSupp (u.toList.take i.1) ≤ minWordSupp (u.toList.drop i.1) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (u.toList.take i.1)) f.1 *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (u.toList.drop i.1)) g.1
    else 0) =
    if maxWordSupp (v.toList.take i.1) ≤ minWordSupp (v.toList.drop i.1) then
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (v.toList.take i.1)) f.1 *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (v.toList.drop i.1)) g.1
    else 0
  rw [hf _ _ htake, hg _ _ hdrop, if_congr hcmp rfl rfl]

section FQSymOperations

variable (R : Type*) [CommSemiring R]

/-- Restricted product `≻` restricted to `FQSym R`. -/
noncomputable def fqsymSucc : FQSym R →ₗ[R] FQSym R →ₗ[R] FQSym R :=
  LinearMap.mk₂ R (fun f g ↦ ⟨wqsymSucc R f.1 g.1, wqsymSucc_mem_fqsymSubalgebra f.2 g.2⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ (wqsymSucc R) _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ (wqsymSucc R) _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add (wqsymSucc R _) _ _))
    (fun _ _ _ ↦ Subtype.ext (map_smul (wqsymSucc R _) _ _))

/-- Non-overlapping weak restricted product `belgthor` restricted to `FQSym R`. -/
noncomputable def fqsymBelgthor : FQSym R →ₗ[R] FQSym R →ₗ[R] FQSym R :=
  LinearMap.mk₂ R
    (fun f g ↦ ⟨wqsymBelgthor R f.1 g.1, wqsymBelgthor_mem_fqsymSubalgebra f.2 g.2⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ (wqsymBelgthor R) _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ (wqsymBelgthor R) _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add (wqsymBelgthor R _) _ _))
    (fun _ _ _ ↦ Subtype.ext (map_smul (wqsymBelgthor R _) _ _))

variable {R}

/-- Definitional unfolding of `fqsymSucc`. -/
theorem fqsymSucc_def (f g : FQSym R) :
    fqsymSucc R f g = ⟨wqsymSucc R f.1 g.1, wqsymSucc_mem_fqsymSubalgebra f.2 g.2⟩ := by
  rw [fqsymSucc]; rfl

/-- Definitional unfolding of `fqsymBelgthor`. -/
theorem fqsymBelgthor_def (f g : FQSym R) :
    fqsymBelgthor R f g =
      ⟨wqsymBelgthor R f.1 g.1, wqsymBelgthor_mem_fqsymSubalgebra f.2 g.2⟩ := by
  rw [fqsymBelgthor]; rfl

@[simp, grind =] theorem coe_fqsymSucc (f g : FQSym R) :
    (fqsymSucc R f g : WQSym R) = wqsymSucc R f.1 g.1 := by
  rw [fqsymSucc_def]

@[simp, grind =] theorem coe_fqsymBelgthor (f g : FQSym R) :
    (fqsymBelgthor R f g : WQSym R) = wqsymBelgthor R f.1 g.1 := by
  rw [fqsymBelgthor_def]

/-- Associativity of `fqsymBelgthor` on `FQSym R`. -/
theorem fqsymBelgthor_assoc (a b c : FQSym R) :
    fqsymBelgthor R (fqsymBelgthor R a b) c = fqsymBelgthor R a (fqsymBelgthor R b c) :=
  Subtype.ext (by simpa using wqsymBelgthor_assoc a.1 b.1 c.1)

@[simp] theorem one_fqsymBelgthor (a : FQSym R) : fqsymBelgthor R 1 a = a :=
  Subtype.ext (by simp)

@[simp] theorem fqsymBelgthor_one (a : FQSym R) : fqsymBelgthor R a 1 = a :=
  Subtype.ext (by simp)

end FQSymOperations

private lemma stdWord_one_one_eq_one_two : stdWord [1, 1] = stdWord [1, 2] := by
  have h1 : ([1, 1] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  have h2 : ([1, 2] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  rw [stdWord_def, stdWord_def, h1, h2]; rfl

private lemma coeff_fqsymG_one_len_ne {R : Type*} [CommSemiring R] {w : List ℕ+}
    (hw : w.length ≠ 1) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w)
        ((fqsymG R ⟨1, 1⟩ : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 := by
  rw [coeff_fqsymG]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (by
    simpa [length_stdWord, length_permToPackedWord] using congrArg List.length h) hw

private lemma coeff_fqsymG_one_singleton {R : Type*} [CommSemiring R] (a : ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList [a])
        ((fqsymG R ⟨1, 1⟩ : WQSym R) : TauCeti.WordSeries ℕ+ R) = 1 := by
  rw [coeff_fqsymG]
  have h1 : (permToPackedWord ⟨1, 1⟩).1 = [1] := by
    rw [permToPackedWord_def, List.ofFn_succ, List.ofFn_zero]; rfl
  simp [h1]

private lemma coeff_two_letter_ncRestrictMul_g1 {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] (a b : ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList [a, b])
      (ncRestrictMul R P (fqsymG R ⟨1, 1⟩).1 (fqsymG R ⟨1, 1⟩).1) =
      if P [a] [b] then 1 else 0 := by
  rw [coeff_ncRestrictMul_ofList]
  change (∑ i : Fin 3, _) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, List.take_zero, List.drop_zero,
    List.take_succ_cons, List.drop_succ_cons, coeff_fqsymG_one_singleton,
    coeff_fqsymG_one_len_ne (by decide : ([] : List ℕ+).length ≠ 1),
    coeff_fqsymG_one_len_ne (by simp : ([a, b] : List ℕ+).length ≠ 1),
    mul_zero, ite_self, one_mul, zero_add, add_zero]

private lemma not_closed_fqsym_of_ncRestrictMul {R : Type*} [CommSemiring R]
    (op : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R) (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (hcoe : ∀ f g : WQSym R, (op f g : TauCeti.WordSeries ℕ+ R) = ncRestrictMul R P f.1 g.1)
    (hne : (if P [1] [1] then (1 : R) else 0) ≠ (if P [1] [2] then 1 else 0)) :
    ¬ (∀ f g : WQSym R, f ∈ fqsymSubalgebra R → g ∈ fqsymSubalgebra R →
      op f g ∈ fqsymSubalgebra R) := by
  intro hclosed
  let g₁ : FQSym R := fqsymG R ⟨1, 1⟩
  have hmem := hclosed g₁.1 g₁.1 g₁.2 g₁.2
  rw [mem_fqsymSubalgebra_iff] at hmem
  have hc := hmem (FreeMonoid.ofList [1, 1]) (FreeMonoid.ofList [1, 2]) stdWord_one_one_eq_one_two
  rw [hcoe, coeff_two_letter_ncRestrictMul_g1, coeff_two_letter_ncRestrictMul_g1] at hc
  exact hne hc

/-- Over any nontrivial commutative semiring `R`, `FQSym R` is not closed under `wqsymPrec`,
witnessed by `G_{(1)} ≺ G_{(1)}` having distinct coefficients at `[1, 1]` and `[1, 2]`. -/
theorem wqsymPrec_not_closed_fqsym (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ (∀ f g : WQSym R, f ∈ fqsymSubalgebra R → g ∈ fqsymSubalgebra R →
      wqsymPrec R f g ∈ fqsymSubalgebra R) := by
  classical
  refine not_closed_fqsym_of_ncRestrictMul (wqsymPrec R)
    (fun u v ↦ minWordSupp u < minWordSupp v)
    (fun f g ↦ by rw [coe_wqsymPrec, ncPrec_eq_ncRestrictMul]) ?_
  simp [minWordSupp_singleton]

/-- Over any nontrivial commutative semiring `R`, `FQSym R` is not closed under `wqsymCirc`,
witnessed by `G_{(1)} ∘ G_{(1)}` having distinct coefficients at `[1, 1]` and `[1, 2]`. -/
theorem wqsymCirc_not_closed_fqsym (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ (∀ f g : WQSym R, f ∈ fqsymSubalgebra R → g ∈ fqsymSubalgebra R →
      wqsymCirc R f g ∈ fqsymSubalgebra R) := by
  classical
  refine not_closed_fqsym_of_ncRestrictMul (wqsymCirc R)
    (fun u v ↦ minWordSupp u = minWordSupp v)
    (fun f g ↦ by rw [coe_wqsymCirc, ncCirc_eq_ncRestrictMul]) ?_
  simp [minWordSupp_singleton]

/-- Over any nontrivial commutative semiring `R`, `FQSym R` is not closed under `wqsymTvimadur`,
witnessed by `G_{(1)} ⧵ G_{(1)}` having distinct coefficients at `[1, 1]` and `[1, 2]`. -/
theorem wqsymTvimadur_not_closed_fqsym (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ (∀ f g : WQSym R, f ∈ fqsymSubalgebra R → g ∈ fqsymSubalgebra R →
      wqsymTvimadur R f g ∈ fqsymSubalgebra R) := by
  classical
  refine not_closed_fqsym_of_ncRestrictMul (wqsymTvimadur R)
    (fun u v ↦ maxWordSupp u < minWordSupp v)
    (fun f g ↦ by rw [coe_wqsymTvimadur, ncTvimadur_eq_ncRestrictMul]) ?_
  simp [maxWordSupp_singleton, minWordSupp_singleton]

end FQSymClosure

/-! ### 3. Explicit Formulas on the `G_σ` Basis (`rmk.FQSym.closed` (a)–(b)) -/

section BasisFormulas

private lemma sum_ite_one_zero {α R : Type*} [DecidableEq α] [AddCommMonoidWithOne R]
    (S : Finset α) (x : α) :
    (∑ a ∈ S, if x = a then (1 : R) else 0) = if x ∈ S then 1 else 0 := by
  by_cases hx : x ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Finset.sum_eq_single x
      (fun a _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm ha) (fun h ↦ absurd hx h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ ha) hx

/-- Explicit formula for `G_σ ≻ G_τ` in `FQSym R` (Remark `rmk.FQSym.closed` (a)). -/
theorem fqsymG_fqsymSucc (R : Type*) [CommSemiring R] (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    fqsymSucc R (fqsymG R σ) (fqsymG R τ) =
      ∑ π ∈ (permsOfLength (σ.1 + τ.1)).filter
        (fun π ↦ stdPermSigma ((permToPackedWord π).1.take σ.1) = σ ∧
          stdPermSigma ((permToPackedWord π).1.drop σ.1) = τ ∧
          minWordSupp ((permToPackedWord π).1.drop σ.1) <
            minWordSupp ((permToPackedWord π).1.take σ.1)),
        fqsymG R π := by
  classical
  refine Subtype.ext (Subtype.ext (TauCeti.WordSeries.ext fun z ↦ ?_))
  rw [coe_fqsymSucc, coe_wqsymSucc, coeff_ncSucc,
    AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum]
  simp_rw [coeff_fqsymG_stdPermSigma]
  set S := (permsOfLength (σ.1 + τ.1)).filter
    fun π ↦ stdPermSigma ((permToPackedWord π).1.take σ.1) = σ ∧
      stdPermSigma ((permToPackedWord π).1.drop σ.1) = τ ∧
      minWordSupp ((permToPackedWord π).1.drop σ.1) <
        minWordSupp ((permToPackedWord π).1.take σ.1)
  have hπz_iff : stdPermSigma z.toList ∈ S ↔
      z.toList.length = σ.1 + τ.1 ∧ stdPermSigma (z.toList.take σ.1) = σ ∧
        stdPermSigma (z.toList.drop σ.1) = τ ∧
        minWordSupp (z.toList.drop σ.1) < minWordSupp (z.toList.take σ.1) := by
    simp only [S, Finset.mem_filter, mem_permsOfLength_iff]
    have hfst : (stdPermSigma z.toList).1 = z.toList.length := by rw [stdPermSigma_def]
    rw [hfst]
    refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
    · rw [← stdWord_eq_permToPackedWord z.toList,
        stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_take z.toList σ.1)]
    · rw [← stdWord_eq_permToPackedWord z.toList,
        stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_drop z.toList σ.1)]
    · rw [← stdWord_eq_permToPackedWord z.toList, minWordSupp_drop_lt_take_iff_stdWord]
  rw [sum_ite_one_zero S (stdPermSigma z.toList), if_congr hπz_iff rfl rfl]
  by_cases hcond : z.toList.length = σ.1 + τ.1 ∧ stdPermSigma (z.toList.take σ.1) = σ ∧
      stdPermSigma (z.toList.drop σ.1) = τ ∧
      minWordSupp (z.toList.drop σ.1) < minWordSupp (z.toList.take σ.1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
      Finset.sum_eq_single ⟨σ.1, by omega⟩]
    · simp [hcond.2.1, hcond.2.2.1, hcond.2.2.2]
    · intro i _ hne
      by_cases hcmp : minWordSupp (z.toList.drop i.1) < minWordSupp (z.toList.take i.1)
      · by_cases ht : stdPermSigma (z.toList.take i.1) = σ
        · have h1 := congrArg Sigma.fst ht
          simp only [stdPermSigma_def, List.length_take] at h1
          have hi : i.1 < z.toList.length + 1 := i.2; have hz := hcond.1
          exact absurd (Fin.ext (by change i.1 = σ.1; omega)) hne
        · simp [hcmp, ht]
      · simp [hcmp]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hcmp : minWordSupp (z.toList.drop i.1) < minWordSupp (z.toList.take i.1)
    · by_cases ht : stdPermSigma (z.toList.take i.1) = σ
      · by_cases hd : stdPermSigma (z.toList.drop i.1) = τ
        · have h1 := congrArg Sigma.fst ht; have h2 := congrArg Sigma.fst hd
          simp only [stdPermSigma_def, List.length_take, List.length_drop] at h1 h2
          have hi_lt := i.2; have hi : i.1 = σ.1 := by omega
          exact absurd ⟨by omega, hi ▸ ht, hi ▸ hd, hi ▸ hcmp⟩ hcond
        · simp [hcmp, hd]
      · simp [hcmp, ht]
    · simp [hcmp]

private lemma stdWord_shiftWord (j : ℕ) (v : List ℕ+) : stdWord (shiftWord j v) = stdWord v := by
  have hlen : (shiftWord j v).length = v.length := length_shiftWord j v
  have hperm : (shiftWord j v).stdPerm = (finCongr hlen.symm).permCongr v.stdPerm := by
    symm; rw [List.eq_stdPerm_iff]; intro i k
    simp only [Equiv.permCongr_apply, finCongr_apply]
    change v.stdPerm (i.cast hlen) < v.stdPerm (k.cast hlen) ↔ _
    rw [List.stdPerm_lt_iff]
    simp only [List.get_eq_getElem, Fin.val_cast, shiftWord_def, List.getElem_map,
      Nat.succPNat_lt_succPNat, Nat.succPNat_inj]
    rw [← PNat.coe_lt_coe, ← PNat.coe_inj]
    have hi := (v[i.1]'(hlen ▸ i.2)).pos; have hk := (v[k.1]'(hlen ▸ k.2)).pos
    have hlt_iff : (v[i.1]'(hlen ▸ i.2)).val < (v[k.1]'(hlen ▸ k.2)).val ↔
        (v[i.1]'(hlen ▸ i.2)).val + j - 1 < (v[k.1]'(hlen ▸ k.2)).val + j - 1 :=
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have heq_iff : (v[i.1]'(hlen ▸ i.2)).val = (v[k.1]'(hlen ▸ k.2)).val ↔
        (v[i.1]'(hlen ▸ i.2)).val + j - 1 = (v[k.1]'(hlen ▸ k.2)).val + j - 1 :=
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hfin_lt : Fin.cast hlen i < Fin.cast hlen k ↔ i < k := Iff.rfl
    rw [hlt_iff, heq_iff, hfin_lt]
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_stdWord_eq (shiftWord j v) k (length_stdWord _ ▸ hk₁) hk₁,
    getElem_stdWord_eq v k (length_stdWord _ ▸ hk₂) hk₂, hperm]
  rfl

private lemma stdWord_eq_append_shiftWord_iff (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) (z : List ℕ+) :
    stdWord z = (permToPackedWord σ).1 ++ shiftWord σ.1 (permToPackedWord τ).1 ↔
      z.length = σ.1 + τ.1 ∧
        stdPermSigma (z.take σ.1) = σ ∧
        stdPermSigma (z.drop σ.1) = τ ∧
        maxWordSupp (z.take σ.1) ≤ minWordSupp (z.drop σ.1) := by
  let u := (permToPackedWord σ).1
  let v := (permToPackedWord τ).1
  let w₀ := u ++ shiftWord σ.1 v
  have hu_len : u.length = σ.1 := length_permToPackedWord σ
  have hv_len : v.length = τ.1 := length_permToPackedWord τ
  have hu_card : (wordSupport u).card = σ.1 := by
    rw [wordSupport_def, List.toFinset_card_of_nodup (nodup_permToPackedWord σ), hu_len]
  have hw₀_len : w₀.length = σ.1 + τ.1 := by simp [w₀, hu_len, hv_len, length_shiftWord]
  have hw₀_take : w₀.take σ.1 = u := by simp [w₀, hu_len]
  have hw₀_drop : w₀.drop σ.1 = shiftWord σ.1 v := by simp [w₀, hu_len]
  have hu_le : ∀ a ∈ u, a.val ≤ σ.1 := fun a ha ↦
    hu_card ▸ le_card_wordSupport_of_isPackedWord (permToPackedWord σ).2 ha
  have hv_gt : ∀ b ∈ shiftWord σ.1 v, σ.1 < b.val := fun b hb ↦ by
    obtain ⟨x, _, hxb⟩ := mem_shiftWord_iff.mp hb; have := x.pos; omega
  have hw₀_cmp : maxWordSupp (w₀.take σ.1) ≤ minWordSupp (w₀.drop σ.1) := by
    rw [hw₀_take, hw₀_drop, maxWordSupp_le_minWordSupp_iff]
    intro a ha b hb
    have hlt : a < b := by rw [← PNat.coe_lt_coe]; exact lt_of_le_of_lt (hu_le a ha) (hv_gt b hb)
    exact le_of_lt hlt
  have hw₀_pack : IsPackedWord w₀ := by
    have h := isPackedWord_append_shiftWord (permToPackedWord σ).2 (permToPackedWord τ).2
    change IsPackedWord (u ++ shiftWord (wordSupport u).card v) at h
    rwa [hu_card] at h
  have hw₀_nd : w₀.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_permToPackedWord σ, nodup_shiftWord (nodup_permToPackedWord τ), ?_⟩
    intro a ha b hb hab; subst hab; exact absurd (hu_le a ha) (not_le_of_gt (hv_gt a hb))
  have hw₀_std : stdWord w₀ = w₀ := by
    obtain ⟨π₀, hπ₀⟩ := mem_range_permToPackedWord_iff.mpr
      (show (⟨w₀, hw₀_pack⟩ : PackedWord).1.Nodup from hw₀_nd)
    have hval : (permToPackedWord π₀).1 = w₀ := congrArg Subtype.val hπ₀
    rw [← hval, stdWord_permToPackedWord]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg List.length h; rwa [length_stdWord, hw₀_len] at this
    · refine (stdWord_eq_iff_stdPermSigma_eq.mp ?_).trans (stdPermSigma_permToPackedWord σ)
      rw [← stdWord_take, h, hw₀_take, stdWord_permToPackedWord]
    · refine (stdWord_eq_iff_stdPermSigma_eq.mp ?_).trans (stdPermSigma_permToPackedWord τ)
      rw [← stdWord_drop, h, hw₀_drop, stdWord_shiftWord, stdWord_permToPackedWord]
    · rw [← maxWordSupp_take_le_drop_iff_stdWord, h]; exact hw₀_cmp
  · rintro ⟨hz_len, hσ, hτ, hle⟩
    have hlen_zw : z.length = w₀.length := hz_len.trans hw₀_len.symm
    have htake_std : stdWord (z.take σ.1) = u := by
      rw [stdWord_eq_permToPackedWord, hσ]
    have hdrop_std : stdWord (z.drop σ.1) = v := by
      rw [stdWord_eq_permToPackedWord, hτ]
    have hzw_perm : z.stdPerm = (finCongr hlen_zw.symm).permCongr w₀.stdPerm := by
      symm; rw [List.eq_stdPerm_iff]; intro i j
      simp only [Equiv.permCongr_apply, finCongr_apply]
      change w₀.stdPerm (i.cast hlen_zw) < w₀.stdPerm (j.cast hlen_zw) ↔ _
      have hi_w : (i.cast hlen_zw).1 < (stdWord w₀).length := by
        rw [length_stdWord]; exact (i.cast hlen_zw).2
      have hj_w : (j.cast hlen_zw).1 < (stdWord w₀).length := by
        rw [length_stdWord]; exact (j.cast hlen_zw).2
      have hstd_lt : w₀.stdPerm (i.cast hlen_zw) < w₀.stdPerm (j.cast hlen_zw) ↔
          w₀[i.1]'(hlen_zw ▸ i.2) < w₀[j.1]'(hlen_zw ▸ j.2) := by
        have h1 := getElem_stdWord_eq w₀ i.1 (hlen_zw ▸ i.2) hi_w
        have h2 := getElem_stdWord_eq w₀ j.1 (hlen_zw ▸ j.2) hj_w
        simp only [hw₀_std] at h1 h2
        rw [h1, h2, Nat.succPNat_lt_succPNat]; rfl
      rw [hstd_lt]
      by_cases hi_lt : i.1 < σ.1 <;> by_cases hj_lt : j.1 < σ.1
      · have hi_u : i.1 < u.length := hu_len.symm ▸ hi_lt
        have hj_u : j.1 < u.length := hu_len.symm ▸ hj_lt
        have hwi : w₀[i.1]'(hlen_zw ▸ i.2) = u[i.1]'hi_u := List.getElem_append_left hi_u
        have hwj : w₀[j.1]'(hlen_zw ▸ j.2) = u[j.1]'hj_u := List.getElem_append_left hj_u
        have hti : i.1 < (z.take σ.1).length := by rw [List.length_take]; omega
        have htj : j.1 < (z.take σ.1).length := by rw [List.length_take]; omega
        have hui : u[i.1]'hi_u = Nat.succPNat ((z.take σ.1).stdPerm ⟨i.1, hti⟩).val := by
          have := getElem_stdWord_eq (z.take σ.1) i.1 hti (htake_std.symm ▸ hi_u)
          simpa [htake_std] using this
        have huj : u[j.1]'hj_u = Nat.succPNat ((z.take σ.1).stdPerm ⟨j.1, htj⟩).val := by
          have := getElem_stdWord_eq (z.take σ.1) j.1 htj (htake_std.symm ▸ hj_u)
          simpa [htake_std] using this
        rw [hwi, hwj, hui, huj, Nat.succPNat_lt_succPNat, ← Fin.lt_def, List.stdPerm_lt_iff]
        simp only [List.get_eq_getElem, List.getElem_take]; rfl
      · have hi_u : i.1 < u.length := hu_len.symm ▸ hi_lt
        have hwi : w₀[i.1]'(hlen_zw ▸ i.2) = u[i.1]'hi_u := List.getElem_append_left hi_u
        have hwj_mem : w₀[j.1]'(hlen_zw ▸ j.2) ∈ shiftWord σ.1 v := by
          have hge : u.length ≤ j.1 := by omega
          rw [List.getElem_append_right hge]; exact List.getElem_mem _
        have hlt_lhs : w₀[i.1]'(hlen_zw ▸ i.2) < w₀[j.1]'(hlen_zw ▸ j.2) := by
          rw [← PNat.coe_lt_coe]
          exact lt_of_le_of_lt (hu_le _ (hwi ▸ List.getElem_mem hi_u)) (hv_gt _ hwj_mem)
        have hle_z : z.get i ≤ z.get j := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          exact (maxWordSupp_le_minWordSupp_iff _ _).mp hle
            (z[i.1]'i.2) (mem_take_iff_getElem z σ.1 _ |>.mpr ⟨i.1, i.2, hi_lt, rfl⟩)
            (z[j.1]'j.2) (mem_drop_iff_getElem z σ.1 _ |>.mpr ⟨j.1, j.2, by omega, rfl⟩)
        refine ⟨fun _ ↦ ?_, fun _ ↦ hlt_lhs⟩
        rcases lt_or_eq_of_le hle_z with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, Fin.lt_def.mpr (by omega)⟩
      · have hj_u : j.1 < u.length := hu_len.symm ▸ hj_lt
        have hwj : w₀[j.1]'(hlen_zw ▸ j.2) = u[j.1]'hj_u := List.getElem_append_left hj_u
        have hwi_mem : w₀[i.1]'(hlen_zw ▸ i.2) ∈ shiftWord σ.1 v := by
          have hge : u.length ≤ i.1 := by omega
          rw [List.getElem_append_right hge]; exact List.getElem_mem _
        have hnot_lhs : ¬ (w₀[i.1]'(hlen_zw ▸ i.2) < w₀[j.1]'(hlen_zw ▸ j.2)) := by
          rw [← PNat.coe_lt_coe]
          exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt (hu_le _ (hwj ▸ List.getElem_mem hj_u))
            (hv_gt _ hwi_mem)))
        have hle_z : z.get j ≤ z.get i := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          exact (maxWordSupp_le_minWordSupp_iff _ _).mp hle
            (z[j.1]'j.2) (mem_take_iff_getElem z σ.1 _ |>.mpr ⟨j.1, j.2, hj_lt, rfl⟩)
            (z[i.1]'i.2) (mem_drop_iff_getElem z σ.1 _ |>.mpr ⟨i.1, i.2, by omega, rfl⟩)
        refine ⟨fun h ↦ absurd h hnot_lhs, ?_⟩
        rintro (h1 | ⟨_, h2⟩)
        · exact absurd h1 (not_lt_of_ge hle_z)
        · exact absurd (Fin.lt_def.mp h2) (by omega)
      · have hge_i : u.length ≤ i.1 := by omega
        have hge_j : u.length ≤ j.1 := by omega
        have hwi : w₀[i.1]'(hlen_zw ▸ i.2) = (shiftWord σ.1 v)[i.1 - u.length]'(by
            rw [length_shiftWord, hv_len, hu_len]; omega) :=
          List.getElem_append_right hge_i
        have hwj : w₀[j.1]'(hlen_zw ▸ j.2) = (shiftWord σ.1 v)[j.1 - u.length]'(by
            rw [length_shiftWord, hv_len, hu_len]; omega) :=
          List.getElem_append_right hge_j
        have hdi : i.1 - u.length < (z.drop σ.1).length := by rw [List.length_drop]; omega
        have hdj : j.1 - u.length < (z.drop σ.1).length := by rw [List.length_drop]; omega
        have hvi : v[i.1 - u.length]'(by omega) =
            Nat.succPNat ((z.drop σ.1).stdPerm ⟨i.1 - u.length, hdi⟩).val := by
          have := getElem_stdWord_eq (z.drop σ.1) (i.1 - u.length) hdi
            (hdrop_std.symm ▸ (by omega))
          simpa [hdrop_std] using this
        have hvj : v[j.1 - u.length]'(by omega) =
            Nat.succPNat ((z.drop σ.1).stdPerm ⟨j.1 - u.length, hdj⟩).val := by
          have := getElem_stdWord_eq (z.drop σ.1) (j.1 - u.length) hdj
            (hdrop_std.symm ▸ (by omega))
          simpa [hdrop_std] using this
        rw [hwi, hwj]
        simp only [shiftWord_def, List.getElem_map, hvi, hvj, ← PNat.coe_lt_coe,
          Nat.succPNat_coe]
        have harith :
            ((z.drop σ.1).stdPerm ⟨i.1 - u.length, hdi⟩).val + 1 + σ.1 - 1 + 1 <
              ((z.drop σ.1).stdPerm ⟨j.1 - u.length, hdj⟩).val + 1 + σ.1 - 1 + 1 ↔
              (z.drop σ.1).stdPerm ⟨i.1 - u.length, hdi⟩ <
                (z.drop σ.1).stdPerm ⟨j.1 - u.length, hdj⟩ := by
          rw [Fin.lt_def]; omega
        rw [harith, List.stdPerm_lt_iff]
        have hget_i : (z.drop σ.1).get ⟨i.1 - u.length, hdi⟩ = z[i.1]'i.2 := by
          rw [List.get_eq_getElem, List.getElem_drop]; congr 1; dsimp; omega
        have hget_j : (z.drop σ.1).get ⟨j.1 - u.length, hdj⟩ = z[j.1]'j.2 := by
          rw [List.get_eq_getElem, List.getElem_drop]; congr 1; dsimp; omega
        have hfin_lt : (⟨i.1 - u.length, hdi⟩ : Fin (z.drop σ.1).length) <
            ⟨j.1 - u.length, hdj⟩ ↔ i < j := by
          simp only [Fin.lt_def]; omega
        rw [hget_i, hget_j, hfin_lt, List.get_eq_getElem, List.get_eq_getElem, PNat.coe_lt_coe]
    change stdWord z = w₀
    rw [← hw₀_std]
    refine List.ext_getElem (by simp [hlen_zw]) fun k hk₁ hk₂ ↦ ?_
    rw [getElem_stdWord_eq z k (length_stdWord _ ▸ hk₁) hk₁,
      getElem_stdWord_eq w₀ k (length_stdWord _ ▸ hk₂) hk₂, hzw_perm]
    rfl

/-- Shifted concatenation `σ τ^{+ℓ}` of two finite permutations `σ ∈ \mathfrak{S}_ℓ` and
`τ ∈ \mathfrak{S}_m`, defined as the standardization permutation of
`(permToPackedWord σ).1 ++ shiftWord σ.1 (permToPackedWord τ).1`. -/
def shiftedPermConcat (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    Σ n : ℕ, Equiv.Perm (Fin n) :=
  stdPermSigma ((permToPackedWord σ).1 ++ shiftWord σ.1 (permToPackedWord τ).1)

/-- Definitional unfolding of `shiftedPermConcat`. -/
theorem shiftedPermConcat_def (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    shiftedPermConcat σ τ =
      stdPermSigma ((permToPackedWord σ).1 ++ shiftWord σ.1 (permToPackedWord τ).1) := by
  rw [shiftedPermConcat]

@[simp, grind =] theorem permToPackedWord_shiftedPermConcat
    (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (permToPackedWord (shiftedPermConcat σ τ)).1 =
      (permToPackedWord σ).1 ++ shiftWord σ.1 (permToPackedWord τ).1 := by
  rw [shiftedPermConcat_def, ← stdWord_eq_permToPackedWord]
  exact (stdWord_eq_append_shiftWord_iff σ τ _).mpr
    ⟨by simp [length_permToPackedWord, length_shiftWord],
      by simp [length_permToPackedWord],
      by simp [length_permToPackedWord, stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_shiftWord _ _)],
      by
        have hu_len : (permToPackedWord σ).1.length = σ.1 := length_permToPackedWord σ
        have hu_card : (wordSupport (permToPackedWord σ).1).card = σ.1 := by
          rw [wordSupport_def, List.toFinset_card_of_nodup (nodup_permToPackedWord σ), hu_len]
        rw [← hu_len, List.take_left, List.drop_left, maxWordSupp_le_minWordSupp_iff]
        intro a ha b hb
        have ha_le : a.val ≤ σ.1 :=
          hu_card ▸ le_card_wordSupport_of_isPackedWord (permToPackedWord σ).2 ha
        obtain ⟨x, _, hxb⟩ := mem_shiftWord_iff.mp hb
        have := x.pos
        have hlt : a < b := by rw [← PNat.coe_lt_coe]; omega
        exact le_of_lt hlt⟩

@[simp, grind =] theorem fst_shiftedPermConcat (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (shiftedPermConcat σ τ).1 = σ.1 + τ.1 := by
  have h := congrArg List.length (permToPackedWord_shiftedPermConcat σ τ)
  rw [length_permToPackedWord, List.length_append, length_permToPackedWord,
    length_shiftWord, length_permToPackedWord] at h
  exact h

/-- One-term shifted concatenation formula `G_σ ⧴ G_τ = G_{σ τ^{+ℓ}}` in `FQSym R`
(Remark `rmk.FQSym.closed` (b)). -/
theorem fqsymG_fqsymBelgthor (R : Type*) [CommSemiring R] (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    fqsymBelgthor R (fqsymG R σ) (fqsymG R τ) = fqsymG R (shiftedPermConcat σ τ) := by
  classical
  refine Subtype.ext (Subtype.ext (TauCeti.WordSeries.ext fun z ↦ ?_))
  rw [coe_fqsymBelgthor, coe_wqsymBelgthor, coeff_ncBelgthor, coeff_fqsymG,
    permToPackedWord_shiftedPermConcat,
    if_congr (stdWord_eq_append_shiftWord_iff σ τ z.toList) rfl rfl]
  simp_rw [coeff_fqsymG_stdPermSigma]
  by_cases hcond : z.toList.length = σ.1 + τ.1 ∧ stdPermSigma (z.toList.take σ.1) = σ ∧
      stdPermSigma (z.toList.drop σ.1) = τ ∧
      maxWordSupp (z.toList.take σ.1) ≤ minWordSupp (z.toList.drop σ.1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
      Finset.sum_eq_single ⟨σ.1, by omega⟩]
    · simp [hcond.2.1, hcond.2.2.1, hcond.2.2.2]
    · intro i _ hne
      by_cases hcmp : maxWordSupp (z.toList.take i.1) ≤ minWordSupp (z.toList.drop i.1)
      · by_cases ht : stdPermSigma (z.toList.take i.1) = σ
        · have h1 := congrArg Sigma.fst ht
          simp only [stdPermSigma_def, List.length_take] at h1
          have hi : i.1 < z.toList.length + 1 := i.2; have hz := hcond.1
          exact absurd (Fin.ext (by change i.1 = σ.1; omega)) hne
        · simp [hcmp, ht]
      · simp [hcmp]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hcmp : maxWordSupp (z.toList.take i.1) ≤ minWordSupp (z.toList.drop i.1)
    · by_cases ht : stdPermSigma (z.toList.take i.1) = σ
      · by_cases hd : stdPermSigma (z.toList.drop i.1) = τ
        · have h1 := congrArg Sigma.fst ht; have h2 := congrArg Sigma.fst hd
          simp only [stdPermSigma_def, List.length_take, List.length_drop] at h1 h2
          have hi_lt := i.2; have hi : i.1 = σ.1 := by omega
          exact absurd ⟨by omega, hi ▸ ht, hi ▸ hd, hi ▸ hcmp⟩ hcond
        · simp [hcmp, hd]
      · simp [hcmp, ht]
    · simp [hcmp]

/-- Filter expansion for `G_σ ⧴ G_τ` in `FQSym R` (Remark `rmk.FQSym.closed` (b)). -/
theorem fqsymG_fqsymBelgthor_filter (R : Type*) [CommSemiring R]
    (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    fqsymBelgthor R (fqsymG R σ) (fqsymG R τ) =
      ∑ π ∈ (permsOfLength (σ.1 + τ.1)).filter
        (fun π ↦ stdPermSigma ((permToPackedWord π).1.take σ.1) = σ ∧
          stdPermSigma ((permToPackedWord π).1.drop σ.1) = τ ∧
          maxWordSupp ((permToPackedWord π).1.take σ.1) ≤
            minWordSupp ((permToPackedWord π).1.drop σ.1)),
        fqsymG R π := by
  rw [fqsymG_fqsymBelgthor]
  set S := (permsOfLength (σ.1 + τ.1)).filter
    fun π ↦ stdPermSigma ((permToPackedWord π).1.take σ.1) = σ ∧
      stdPermSigma ((permToPackedWord π).1.drop σ.1) = τ ∧
      maxWordSupp ((permToPackedWord π).1.take σ.1) ≤
        minWordSupp ((permToPackedWord π).1.drop σ.1)
  have hS : S = {shiftedPermConcat σ τ} := by
    ext π
    simp only [S, Finset.mem_filter, mem_permsOfLength_iff, Finset.mem_singleton]
    have hlen : (permToPackedWord π).1.length = π.1 := length_permToPackedWord π
    have hstd : stdWord (permToPackedWord π).1 = (permToPackedWord π).1 :=
      stdWord_permToPackedWord π
    rw [← hlen, ← stdWord_eq_append_shiftWord_iff σ τ (permToPackedWord π).1, hstd,
      ← permToPackedWord_shiftedPermConcat σ τ, Subtype.val_inj, permToPackedWord_injective.eq_iff]
  rw [hS, Finset.sum_singleton]

end BasisFormulas

/-! ### 4. Epilogue $H_2 H_1$ Non-Membership in the `≻`-Closure Span of `{H_m}` -/

section EpilogueNonMembership

/-- Complete homogeneous element $H_m = \mathbf{G}_{(1,2,\dots,m)} \in \mathrm{FQSym}(R)$
(Section 7). -/
noncomputable def fqsymH (R : Type*) [CommSemiring R] (m : ℕ) : FQSym R :=
  fqsymG R ⟨m, 1⟩

/-- Definitional unfolding of `fqsymH`. -/
theorem fqsymH_def (R : Type*) [CommSemiring R] (m : ℕ) :
    fqsymH R m = fqsymG R ⟨m, 1⟩ := by rw [fqsymH]

@[simp, grind =] theorem coeff_fqsymH (R : Type*) [CommSemiring R] (m : ℕ) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w)
        ((fqsymH R m : WQSym R) : TauCeti.WordSeries ℕ+ R) =
      if stdPermSigma w = ⟨m, 1⟩ then 1 else 0 := by
  rw [fqsymH_def]; exact coeff_fqsymG_stdPermSigma R ⟨m, 1⟩ (FreeMonoid.ofList w)

/-- Under abelianization `WQSym R →ₐ[R] NSym.QSymSeries R`, `fqsymH R m` maps to the `m`-th
complete homogeneous quasisymmetric series `NSym.completeHomogQSym R m`. -/
theorem abelianizeWQSym_fqsymH (R : Type*) [CommSemiring R] (m : ℕ) :
    abelianizeWQSym R (fqsymH R m : WQSym R) = NSym.completeHomogQSym R m := by
  classical
  refine Subtype.ext (MvPowerSeries.ext fun q ↦ ?_)
  rw [abelianizeWQSym_apply, NSym.coeff_completeHomogQSym]
  simp_rw [coeff_fqsymH]
  by_cases hm : NSym.monomialDeg q = m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    let w₀ : List ℕ+ := q.toMultiset.sort (· ≤ ·)
    have hw₀_ab : w₀.abelianVector = q := by
      rw [List.abelianVector_def]
      change Multiset.toFinsupp (↑(q.toMultiset.sort (· ≤ ·)) : Multiset ℕ+) = q
      rw [Multiset.sort_eq]
      exact Multiset.toFinsupp.apply_symm_apply q
    have hw₀_len : w₀.length = m := by
      rw [← List.sum_abelianVector_eq_length, hw₀_ab, ← hm, NSym.monomialDeg_def]
    have hw₀_pw : w₀.Pairwise (· ≤ ·) := Multiset.pairwise_sort q.toMultiset (· ≤ ·)
    have hw₀_std : stdPermSigma w₀ = ⟨m, 1⟩ := by
      have h1 : w₀.stdPerm = 1 := List.stdPerm_eq_one_iff.mpr hw₀_pw
      rw [stdPermSigma_def]
      have hlen := hw₀_len; subst hlen
      exact Sigma.ext rfl (heq_of_eq h1)
    rw [Finset.sum_eq_single w₀]
    · simp [hw₀_std]
    · intro w hw hne
      refine ite_eq_right_iff.mpr fun hstd ↦ absurd ?_ hne
      have hw_len : w.length = m := by
        simpa [stdPermSigma_def] using congrArg Sigma.fst hstd
      have hw_perm1 : w.stdPerm = 1 := by
        rw [stdPermSigma_def] at hstd
        have hlen := hw_len; subst hlen
        exact eq_of_heq (Sigma.ext_iff.mp hstd).2
      have hw_pw : w.Pairwise (· ≤ ·) := List.stdPerm_eq_one_iff.mp hw_perm1
      have hw_perm : w.Perm w₀ :=
        List.abelianVector_eq_iff_perm.mp ((mem_wordsWithAbelianVector.mp hw).trans hw₀_ab.symm)
      exact hw_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hw_pw hw₀_pw
    · intro hnot; exact absurd (mem_wordsWithAbelianVector.mpr hw₀_ab) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun hstd ↦ absurd ?_ hm
    have hw_len : w.length = m := by
      simpa [stdPermSigma_def] using congrArg Sigma.fst hstd
    rw [NSym.monomialDeg_def, ← mem_wordsWithAbelianVector.mp hw,
      List.sum_abelianVector_eq_length, hw_len]

private lemma permToPackedWord_swap_one_two :
    (permToPackedWord ⟨3, Equiv.swap (1 : Fin 3) 2⟩).1 = [1, 3, 2] := by
  rw [permToPackedWord_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  decide

private lemma coeff_nil_fqsymH {R : Type*} [CommSemiring R] {m : ℕ} (hm : m ≠ 0) :
    TauCeti.WordSeries.coeff (1 : FreeMonoid ℕ+)
        ((fqsymH R m : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 := by
  change TauCeti.WordSeries.coeff (FreeMonoid.ofList [])
      ((fqsymH R m : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0
  rw [coeff_fqsymH]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (by
    simpa [stdPermSigma_def] using congrArg Sigma.fst h) hm.symm

private lemma coeff_nil_fqsymSucc {R : Type*} [CommSemiring R] (a b : FQSym R) :
    TauCeti.WordSeries.coeff (1 : FreeMonoid ℕ+)
        ((fqsymSucc R a b : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 := by
  change TauCeti.WordSeries.coeff (FreeMonoid.ofList [])
      ((fqsymSucc R a b : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0
  rw [coe_fqsymSucc, coe_wqsymSucc, coeff_ncSucc_ofList]
  simp

private lemma coeff_one_three_two_fqsymSucc {R : Type*} [CommSemiring R] (a b : FQSym R)
    (ha0 : TauCeti.WordSeries.coeff (1 : FreeMonoid ℕ+)
      (a.1 : TauCeti.WordSeries ℕ+ R) = 0) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList [1, 3, 2])
      ((fqsymSucc R a b : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 := by
  rw [coe_fqsymSucc, coe_wqsymSucc, coeff_ncSucc_ofList]
  change (∑ i : Fin 4, _) = 0
  rw [Fin.sum_univ_four]
  have h1 : minWordSupp ([3, 2] : List ℕ+) = 2 := by simp only [minWordSupp_def]; decide
  have h2 : minWordSupp ([1, 3] : List ℕ+) = 1 := by simp only [minWordSupp_def]; decide
  simp [ha0, h1, h2]

/-- Epilogue non-membership remark (Section 7): over any nontrivial commutative semiring `R`,
$H_2 H_1$ does not lie in the `R`-linear span of $\{H_3,\; H_1 \succ (H_1 \succ H_1),\;
(H_1 \succ H_1) \succ H_1,\; H_1 \succ H_2,\; H_2 \succ H_1\}$ in `FQSym R`. -/
theorem fqsymH_two_mul_one_notMem_succSpan (R : Type*) [CommSemiring R] [Nontrivial R] :
    fqsymH R 2 * fqsymH R 1 ∉
      Submodule.span R
        ({fqsymH R 3,
          fqsymSucc R (fqsymH R 1) (fqsymSucc R (fqsymH R 1) (fqsymH R 1)),
          fqsymSucc R (fqsymSucc R (fqsymH R 1) (fqsymH R 1)) (fqsymH R 1),
          fqsymSucc R (fqsymH R 1) (fqsymH R 2),
          fqsymSucc R (fqsymH R 2) (fqsymH R 1)} : Set (FQSym R)) := by
  let π₀ : Σ n : ℕ, Equiv.Perm (Fin n) := ⟨3, Equiv.swap (1 : Fin 3) 2⟩
  let φ : FQSym R →ₗ[R] R := (basisFQSymG R).coord π₀
  have hφ_apply (x : FQSym R) :
      φ x = TauCeti.WordSeries.coeff (FreeMonoid.ofList [1, 3, 2])
        ((x : WQSym R) : TauCeti.WordSeries ℕ+ R) := by
    change (basisFQSymG R).repr x π₀ = _
    rw [basisFQSymG_repr_apply, permToPackedWord_swap_one_two]
  have hφ_prod : φ (fqsymH R 2 * fqsymH R 1) = 1 := by
    rw [hφ_apply, Subalgebra.coe_mul, Subalgebra.coe_mul, TauCeti.WordSeries.coeff_mul_ofList]
    change (∑ i : Fin 4, _) = 1
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, List.take_zero, List.drop_zero,
      List.take_succ_cons, List.drop_succ_cons, coeff_fqsymH]
    have hn0 : stdPermSigma ([] : List ℕ+) ≠ ⟨2, 1⟩ := fun h ↦ by
      simpa [stdPermSigma_def] using congrArg Sigma.fst h
    have hn1 : stdPermSigma ([1] : List ℕ+) ≠ ⟨2, 1⟩ := fun h ↦ by
      simpa [stdPermSigma_def] using congrArg Sigma.fst h
    have hn3 : stdPermSigma ([1, 3, 2] : List ℕ+) ≠ ⟨2, 1⟩ := fun h ↦ by
      simpa [stdPermSigma_def] using congrArg Sigma.fst h
    have hp13 : stdPermSigma ([1, 3] : List ℕ+) = ⟨2, 1⟩ := by
      have hpw : ([1, 3] : List ℕ+).Pairwise (· ≤ ·) := by decide
      rw [stdPermSigma_def]
      exact Sigma.ext rfl (heq_of_eq (List.stdPerm_eq_one_iff.mpr hpw))
    have hp2 : stdPermSigma ([2] : List ℕ+) = ⟨1, 1⟩ := by
      have hpw : ([2] : List ℕ+).Pairwise (· ≤ ·) := by decide
      rw [stdPermSigma_def]
      exact Sigma.ext rfl (heq_of_eq (List.stdPerm_eq_one_iff.mpr hpw))
    simp [hn0, hn1, hn3, hp13, hp2]
  have hφ_H3 : φ (fqsymH R 3) = 0 := by
    rw [fqsymH_def, ← basisFQSymG_apply]
    change (basisFQSymG R).repr (basisFQSymG R ⟨3, 1⟩) π₀ = 0
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ (by decide : (1 : Fin 3) ≠ 2)
    have hperm : (1 : Equiv.Perm (Fin 3)) = Equiv.swap (1 : Fin 3) 2 :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    exact congrFun (congrArg DFunLike.coe hperm) 1
  have h10 :
      TauCeti.WordSeries.coeff (1 : FreeMonoid ℕ+)
        ((fqsymH R 1 : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 :=
    coeff_nil_fqsymH (by decide)
  have h20 :
      TauCeti.WordSeries.coeff (1 : FreeMonoid ℕ+)
        ((fqsymH R 2 : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 :=
    coeff_nil_fqsymH (by decide)
  have h110 : TauCeti.WordSeries.coeff (1 : FreeMonoid ℕ+)
      ((fqsymSucc R (fqsymH R 1) (fqsymH R 1) : WQSym R) : TauCeti.WordSeries ℕ+ R) = 0 :=
    coeff_nil_fqsymSucc _ _
  have hspan : Submodule.span R
      ({fqsymH R 3,
        fqsymSucc R (fqsymH R 1) (fqsymSucc R (fqsymH R 1) (fqsymH R 1)),
        fqsymSucc R (fqsymSucc R (fqsymH R 1) (fqsymH R 1)) (fqsymH R 1),
        fqsymSucc R (fqsymH R 1) (fqsymH R 2),
        fqsymSucc R (fqsymH R 2) (fqsymH R 1)} : Set (FQSym R)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact hφ_H3
    · change φ _ = 0; rw [hφ_apply]; exact coeff_one_three_two_fqsymSucc _ _ h10
    · change φ _ = 0; rw [hφ_apply]; exact coeff_one_three_two_fqsymSucc _ _ h110
    · change φ _ = 0; rw [hφ_apply]; exact coeff_one_three_two_fqsymSucc _ _ h10
    · change φ _ = 0; rw [hφ_apply]; exact coeff_one_three_two_fqsymSucc _ _ h20
  intro hmem
  have h0 : φ (fqsymH R 2 * fqsymH R 1) = 0 := LinearMap.mem_ker.mp (hspan hmem)
  rw [hφ_prod] at h0
  exact one_ne_zero h0

end EpilogueNonMembership

end Papers.arxiv_1410_0079
