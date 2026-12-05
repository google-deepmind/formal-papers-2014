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

public import Papers.arxiv_1410_0079.QSymClosure
public import PaperLib.Combinatorics.Words.WordQuasisymmetric

/-!
# Word Lifts of Restricted-Product Operations to `TauCeti.WordSeries`

Formalizes the word-support extrema and noncommutative restricted-product operations from
Section 6 (`sect.WQSym`, Definition `def.five-ops` (a)–(e)) of Darij Grinberg, *"Dual immaculate
creation operators and a dendriform algebra structure on the quasisymmetric functions"*
(`arXiv:1410.0079v10`) under standard Lean axioms:

1. **Word support extrema (`minWordSupp`, `maxWordSupp`)**: bridges word support extrema on
   `List ℕ+` to `minSupp` and `maxSupp` on `w.abelianVector` and establishes packing invariance of
   prefix–suffix cut comparisons.
2. **Five restricted-product operations on `TauCeti.WordSeries ℕ+ R`**:
   constructs `ncRestrictMul` and the five operations `ncPrec`, `ncCirc`, `ncSucc`, `ncBelgthor`,
   and `ncTvimadur` (`def.five-ops` (a)–(e)), proves monomial evaluations, continuity, uniqueness,
   the trichotomy decomposition `ncPrec_add_ncCirc_add_ncSucc`, and abelianization intertwining
   onto `prec`, `succeq`, `belgthor`, and `tvimadur`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset
open scoped MvPowerSeries.WithPiTopology WordQuasisymmetric.PiTopology

/-! ### 1. Word Support Extrema on `List ℕ+` -/

section WordSupportExtrema

/-- Minimum letter in `w : List ℕ+`, with `minWordSupp [] = ⊤`. -/
noncomputable def minWordSupp (w : List ℕ+) : ℕ∞ := w.toFinset.inf fun i ↦ (i.val : ℕ∞)

/-- Definitional unfolding of `minWordSupp`. -/
theorem minWordSupp_def (w : List ℕ+) :
    minWordSupp w = w.toFinset.inf fun i ↦ (i.val : ℕ∞) := by rw [minWordSupp]

/-- Maximum letter in `w : List ℕ+`, with `maxWordSupp [] = 0`. -/
def maxWordSupp (w : List ℕ+) : ℕ∞ := ((w.toFinset.sup PNat.val : ℕ) : ℕ∞)

/-- Definitional unfolding of `maxWordSupp`. -/
theorem maxWordSupp_def (w : List ℕ+) :
    maxWordSupp w = ((w.toFinset.sup PNat.val : ℕ) : ℕ∞) := by rw [maxWordSupp]

/-- `minWordSupp w` equals `minSupp w.abelianVector`. -/
theorem minWordSupp_eq_minSupp_abelianVector (w : List ℕ+) :
    minWordSupp w = minSupp w.abelianVector := by
  rw [minWordSupp_def, minSupp_def, List.support_abelianVector]

/-- `maxWordSupp w` equals `maxSupp w.abelianVector`. -/
theorem maxWordSupp_eq_maxSupp_abelianVector (w : List ℕ+) :
    maxWordSupp w = maxSupp w.abelianVector := by
  rw [maxWordSupp_def, maxSupp_def, List.support_abelianVector]

private lemma abelianVector_eq_zero_iff {w : List ℕ+} : w.abelianVector = 0 ↔ w = [] := by
  rw [← List.abelianVector_nil, List.abelianVector_eq_iff_perm, List.perm_nil]

@[simp, grind =] theorem minWordSupp_nil : minWordSupp [] = ⊤ := by simp [minWordSupp_def]

@[simp, grind =] theorem minWordSupp_eq_top_iff {w : List ℕ+} : minWordSupp w = ⊤ ↔ w = [] := by
  rw [minWordSupp_eq_minSupp_abelianVector, minSupp_eq_top_iff, abelianVector_eq_zero_iff]

@[simp, grind =] theorem minWordSupp_singleton (a : ℕ+) : minWordSupp [a] = a.val := by
  simp [minWordSupp_def]

@[simp, grind =] theorem minWordSupp_append (u v : List ℕ+) :
    minWordSupp (u ++ v) = min (minWordSupp u) (minWordSupp v) := by
  simp only [minWordSupp_eq_minSupp_abelianVector, List.abelianVector_append, minSupp_add]

theorem one_le_minWordSupp (w : List ℕ+) : (1 : ℕ∞) ≤ minWordSupp w := by
  rw [minWordSupp_eq_minSupp_abelianVector]; exact one_le_minSupp w.abelianVector

theorem pos_minWordSupp (w : List ℕ+) : 0 < minWordSupp w := by
  rw [minWordSupp_eq_minSupp_abelianVector]; exact pos_minSupp w.abelianVector

theorem minWordSupp_lt_minWordSupp_iff (u v : List ℕ+) :
    minWordSupp u < minWordSupp v ↔ ∃ a ∈ u, ∀ b ∈ v, a < b := by
  rw [minWordSupp_eq_minSupp_abelianVector, minWordSupp_eq_minSupp_abelianVector,
    minSupp_lt_minSupp_iff]
  simp_rw [List.support_abelianVector, List.mem_toFinset]

@[simp, grind =] theorem maxWordSupp_nil : maxWordSupp [] = 0 := by simp [maxWordSupp_def]

@[simp, grind =] theorem maxWordSupp_eq_zero_iff {w : List ℕ+} : maxWordSupp w = 0 ↔ w = [] := by
  rw [maxWordSupp_eq_maxSupp_abelianVector, maxSupp_eq_zero_iff, abelianVector_eq_zero_iff]

theorem maxWordSupp_lt_top (w : List ℕ+) : maxWordSupp w < ⊤ := by
  rw [maxWordSupp_eq_maxSupp_abelianVector]; exact maxSupp_lt_top w.abelianVector

@[simp, grind =] theorem maxWordSupp_singleton (a : ℕ+) : maxWordSupp [a] = a.val := by
  simp [maxWordSupp_def]

@[simp, grind =] theorem maxWordSupp_append (u v : List ℕ+) :
    maxWordSupp (u ++ v) = max (maxWordSupp u) (maxWordSupp v) := by
  simp only [maxWordSupp_eq_maxSupp_abelianVector, List.abelianVector_append, maxSupp_add]

theorem maxWordSupp_le_iff {w : List ℕ+} {a : ℕ∞} :
    maxWordSupp w ≤ a ↔ ∀ i ∈ w, (i.val : ℕ∞) ≤ a := by
  rw [maxWordSupp_eq_maxSupp_abelianVector, maxSupp_le_iff]
  simp_rw [List.support_abelianVector, List.mem_toFinset]

theorem maxWordSupp_le_minWordSupp_iff (u v : List ℕ+) :
    maxWordSupp u ≤ minWordSupp v ↔ ∀ a ∈ u, ∀ b ∈ v, a ≤ b := by
  rw [maxWordSupp_eq_maxSupp_abelianVector, minWordSupp_eq_minSupp_abelianVector,
    maxSupp_le_minSupp_iff]
  simp_rw [List.support_abelianVector, List.mem_toFinset]

theorem maxWordSupp_lt_minWordSupp_iff (u v : List ℕ+) :
    maxWordSupp u < minWordSupp v ↔ ∀ a ∈ u, ∀ b ∈ v, a < b := by
  rw [maxWordSupp_eq_maxSupp_abelianVector, minWordSupp_eq_minSupp_abelianVector,
    maxSupp_lt_minSupp_iff]
  simp_rw [List.support_abelianVector, List.mem_toFinset]

theorem minWordSupp_le_maxWordSupp {w : List ℕ+} (hw : w ≠ []) :
    minWordSupp w ≤ maxWordSupp w := by
  rcases List.exists_mem_of_ne_nil w hw with ⟨a, ha⟩
  have h1 : minWordSupp w ≤ (a.val : ℕ∞) := by
    rw [minWordSupp_def]; exact Finset.inf_le (List.mem_toFinset.mpr ha)
  have h2 : (a.val : ℕ∞) ≤ maxWordSupp w := maxWordSupp_le_iff.mp le_rfl a ha
  exact le_trans h1 h2

/-- Packing invariance of prefix–suffix support-extremum comparisons at cut position `ℓ`. -/
theorem exists_take_forall_drop_lt_iff_of_packWord_eq {u v : List ℕ+}
    (hp : WordQuasisymmetric.packWord u = WordQuasisymmetric.packWord v) (ℓ : ℕ) :
    (minWordSupp (u.take ℓ) < minWordSupp (u.drop ℓ) ↔
      minWordSupp (v.take ℓ) < minWordSupp (v.drop ℓ)) ∧
    (minWordSupp (u.drop ℓ) < minWordSupp (u.take ℓ) ↔
      minWordSupp (v.drop ℓ) < minWordSupp (v.take ℓ)) ∧
    (maxWordSupp (u.take ℓ) ≤ minWordSupp (u.drop ℓ) ↔
      maxWordSupp (v.take ℓ) ≤ minWordSupp (v.drop ℓ)) ∧
    (maxWordSupp (u.take ℓ) < minWordSupp (u.drop ℓ) ↔
      maxWordSupp (v.take ℓ) < minWordSupp (v.drop ℓ)) := by
  obtain ⟨hlen, hlt⟩ := WordQuasisymmetric.packWord_eq_iff_lt_iff.mp hp
  have hmem_take (w : List ℕ+) (a : ℕ+) :
      a ∈ w.take ℓ ↔ ∃ i : Fin w.length, i.1 < ℓ ∧ w.get i = a := by
    refine ⟨fun ha ↦ ?_, fun ⟨i, hi, ha⟩ ↦ ?_⟩
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      have hkℓ : k < ℓ := lt_of_lt_of_le hk (List.length_take_le ℓ w)
      have hkw : k < w.length := lt_of_lt_of_le hk (List.length_take_le' ℓ w)
      exact ⟨⟨k, hkw⟩, hkℓ, by simpa [List.get_eq_getElem] using hka⟩
    · rw [← ha, List.get_eq_getElem]
      have hk : i.1 < (w.take ℓ).length := by rw [List.length_take]; exact lt_min hi i.2
      exact List.getElem_take ▸ List.getElem_mem hk
  have hmem_drop (w : List ℕ+) (b : ℕ+) :
      b ∈ w.drop ℓ ↔ ∃ j : Fin w.length, ℓ ≤ j.1 ∧ w.get j = b := by
    refine ⟨fun hb ↦ ?_, fun ⟨j, hj, hb⟩ ↦ ?_⟩
    · obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
      have hkw : ℓ + k < w.length := by rw [List.length_drop] at hk; omega
      exact ⟨⟨ℓ + k, hkw⟩, Nat.le_add_right ℓ k, by simpa [List.get_eq_getElem] using hkb⟩
    · rw [← hb, List.get_eq_getElem]
      have hk : j.1 - ℓ < (w.drop ℓ).length := by rw [List.length_drop]; omega
      have hsub : ℓ + (j.1 - ℓ) = j.1 := Nat.add_sub_of_le hj
      simpa [hsub] using List.getElem_mem hk
  have h_ex : minWordSupp (u.take ℓ) < minWordSupp (u.drop ℓ) ↔
      minWordSupp (v.take ℓ) < minWordSupp (v.drop ℓ) := by
    simp only [minWordSupp_lt_minWordSupp_iff, hmem_take, hmem_drop]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hij⟩
      refine ⟨v.get (i.cast hlen), ⟨i.cast hlen, hi, rfl⟩, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      exact (hlt i (j.cast hlen.symm)).mp (hij _ ⟨j.cast hlen.symm, hj, rfl⟩)
    · rintro ⟨_, ⟨i, hi, rfl⟩, hij⟩
      refine ⟨u.get (i.cast hlen.symm), ⟨i.cast hlen.symm, hi, rfl⟩, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      exact (hlt (i.cast hlen.symm) j).mpr (hij _ ⟨j.cast hlen, hj, rfl⟩)
  have h_ex' : minWordSupp (u.drop ℓ) < minWordSupp (u.take ℓ) ↔
      minWordSupp (v.drop ℓ) < minWordSupp (v.take ℓ) := by
    simp only [minWordSupp_lt_minWordSupp_iff, hmem_take, hmem_drop]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hji⟩
      refine ⟨v.get (j.cast hlen), ⟨j.cast hlen, hj, rfl⟩, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact (hlt j (i.cast hlen.symm)).mp (hji _ ⟨i.cast hlen.symm, hi, rfl⟩)
    · rintro ⟨_, ⟨j, hj, rfl⟩, hji⟩
      refine ⟨u.get (j.cast hlen.symm), ⟨j.cast hlen.symm, hj, rfl⟩, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact (hlt (j.cast hlen.symm) i).mpr (hji _ ⟨i.cast hlen, hi, rfl⟩)
  have h_all : maxWordSupp (u.take ℓ) < minWordSupp (u.drop ℓ) ↔
      maxWordSupp (v.take ℓ) < minWordSupp (v.drop ℓ) := by
    simp only [maxWordSupp_lt_minWordSupp_iff, hmem_take, hmem_drop]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (hlt (i.cast hlen.symm) (j.cast hlen.symm)).mp
        (h _ ⟨i.cast hlen.symm, hi, rfl⟩ _ ⟨j.cast hlen.symm, hj, rfl⟩)
    · rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (hlt i j).mpr (h _ ⟨i.cast hlen, hi, rfl⟩ _ ⟨j.cast hlen, hj, rfl⟩)
  have h_le : maxWordSupp (u.take ℓ) ≤ minWordSupp (u.drop ℓ) ↔
      maxWordSupp (v.take ℓ) ≤ minWordSupp (v.drop ℓ) := by
    simp only [maxWordSupp_le_minWordSupp_iff, hmem_take, hmem_drop]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact not_lt.mp fun hlt_ji ↦
        not_lt.mpr (h _ ⟨i.cast hlen.symm, hi, rfl⟩ _ ⟨j.cast hlen.symm, hj, rfl⟩)
          ((hlt (j.cast hlen.symm) (i.cast hlen.symm)).mpr hlt_ji)
    · rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact not_lt.mp fun hlt_ji ↦
        not_lt.mpr (h _ ⟨i.cast hlen, hi, rfl⟩ _ ⟨j.cast hlen, hj, rfl⟩)
          ((hlt j i).mp hlt_ji)
  exact ⟨h_ex, h_ex', h_le, h_all⟩

theorem minWordSupp_take_lt_drop_iff_packWord (w : List ℕ+) (ℓ : ℕ) :
    minWordSupp ((WordQuasisymmetric.packWord w).take ℓ) <
        minWordSupp ((WordQuasisymmetric.packWord w).drop ℓ) ↔
      minWordSupp (w.take ℓ) < minWordSupp (w.drop ℓ) :=
  (exists_take_forall_drop_lt_iff_of_packWord_eq (WordQuasisymmetric.packWord_packWord w) ℓ).1

theorem minWordSupp_take_eq_drop_iff_packWord (w : List ℕ+) (ℓ : ℕ) :
    minWordSupp ((WordQuasisymmetric.packWord w).take ℓ) =
        minWordSupp ((WordQuasisymmetric.packWord w).drop ℓ) ↔
      minWordSupp (w.take ℓ) = minWordSupp (w.drop ℓ) := by
  have h := exists_take_forall_drop_lt_iff_of_packWord_eq
    (WordQuasisymmetric.packWord_packWord w) ℓ
  simp only [le_antisymm_iff, ← not_lt, h.1, h.2.1]

theorem minWordSupp_drop_lt_take_iff_packWord (w : List ℕ+) (ℓ : ℕ) :
    minWordSupp ((WordQuasisymmetric.packWord w).drop ℓ) <
        minWordSupp ((WordQuasisymmetric.packWord w).take ℓ) ↔
      minWordSupp (w.drop ℓ) < minWordSupp (w.take ℓ) :=
  (exists_take_forall_drop_lt_iff_of_packWord_eq (WordQuasisymmetric.packWord_packWord w) ℓ).2.1

theorem maxWordSupp_take_le_drop_iff_packWord (w : List ℕ+) (ℓ : ℕ) :
    maxWordSupp ((WordQuasisymmetric.packWord w).take ℓ) ≤
        minWordSupp ((WordQuasisymmetric.packWord w).drop ℓ) ↔
      maxWordSupp (w.take ℓ) ≤ minWordSupp (w.drop ℓ) :=
  (exists_take_forall_drop_lt_iff_of_packWord_eq (WordQuasisymmetric.packWord_packWord w) ℓ).2.2.1

theorem maxWordSupp_take_lt_drop_iff_packWord (w : List ℕ+) (ℓ : ℕ) :
    maxWordSupp ((WordQuasisymmetric.packWord w).take ℓ) <
        minWordSupp ((WordQuasisymmetric.packWord w).drop ℓ) ↔
      maxWordSupp (w.take ℓ) < minWordSupp (w.drop ℓ) :=
  (exists_take_forall_drop_lt_iff_of_packWord_eq (WordQuasisymmetric.packWord_packWord w) ℓ).2.2.2

end WordSupportExtrema

/-! ### 2. Five Restricted-Product Operations on `TauCeti.WordSeries ℕ+ R` -/

section NoncommRestricted

open WordQuasisymmetric

private lemma wordSeries_coeff_sum {ι α S : Type*} [AddCommMonoid S] (w : FreeMonoid ι)
    (s : Finset α) (f : α → TauCeti.WordSeries ι S) :
    TauCeti.WordSeries.coeff w (∑ i ∈ s, f i) =
      ∑ i ∈ s, TauCeti.WordSeries.coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, TauCeti.WordSeries.coeff_add]

/-- General restricted concatenation product on `TauCeti.WordSeries ℕ+ R` filtered by a
decidable predicate `P` on prefix–suffix pairs `(u, v)`. -/
noncomputable def ncRestrictMul (R : Type*) [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] :
    TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R :=
  LinearMap.mk₂ R
    (fun f g ↦ TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦ ∑ i : Fin (w.toList.length + 1),
      if P (w.toList.take i.1) (w.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0)
    (fun f₁ f₂ g ↦ TauCeti.WordSeries.ext fun w ↦ by
      simp only [TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_add,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [add_mul])
    (fun c f g ↦ TauCeti.WordSeries.ext fun w ↦ by
      simp only [TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [mul_assoc])
    (fun f g₁ g₂ ↦ TauCeti.WordSeries.ext fun w ↦ by
      simp only [TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_add,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [mul_add])
    (fun c f g ↦ TauCeti.WordSeries.ext fun w ↦ by
      simp only [TauCeti.WordSeries.coeff_mk, TauCeti.WordSeries.coeff_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [mul_left_comm])

/-- Definitional unfolding of `ncRestrictMul`. -/
theorem ncRestrictMul_def {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (f g : TauCeti.WordSeries ℕ+ R) :
    ncRestrictMul R P f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        if P (w.toList.take i.1) (w.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
        else 0 := by rw [ncRestrictMul]; rfl

@[simp, grind =] theorem coeff_ncRestrictMul {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (f g : TauCeti.WordSeries ℕ+ R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (ncRestrictMul R P f g) = ∑ i : Fin (w.toList.length + 1),
      if P (w.toList.take i.1) (w.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0 := by rw [ncRestrictMul_def, TauCeti.WordSeries.coeff_mk]

/-- List-word coefficient form of `ncRestrictMul`. -/
theorem coeff_ncRestrictMul_ofList {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (f g : TauCeti.WordSeries ℕ+ R) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (ncRestrictMul R P f g) =
      ∑ i : Fin (w.length + 1),
        if P (w.take i.1) (w.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.drop i.1)) g
        else 0 := coeff_ncRestrictMul P f g (FreeMonoid.ofList w)

private lemma monomial_ncRestrictMul_monomial {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] (u v : FreeMonoid ℕ+) (a b : R) :
    ncRestrictMul R P (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      if P u.toList v.toList then TauCeti.WordSeries.monomial (u * v) (a * b) else 0 := by
  classical refine TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncRestrictMul]
  by_cases hw : w = u * v
  · subst hw
    have hmul_list : (u * v).toList = u.toList ++ v.toList := FreeMonoid.toList_mul u v
    rw [Finset.sum_eq_single ⟨u.toList.length, by rw [hmul_list, List.length_append]; omega⟩]
    · simp only [hmul_list, List.take_left, List.drop_left, FreeMonoid.ofList_toList,
        TauCeti.WordSeries.coeff_monomial, ↓reduceIte]
      split_ifs <;> simp
    · intro i _ hne
      have hne' : FreeMonoid.ofList ((u * v).toList.take i.1) ≠ u := fun h ↦ hne (Fin.ext (by
        have hlen := congrArg (fun x : FreeMonoid ℕ+ ↦ x.toList.length) h
        have hi_le : i.1 ≤ (u * v).toList.length := Nat.le_of_lt_succ i.2
        rw [FreeMonoid.toList_ofList, List.length_take, Nat.min_eq_left hi_le] at hlen
        exact hlen))
      simp only [TauCeti.WordSeries.coeff_monomial, hne', ↓reduceIte, zero_mul, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hzero : (∑ i : Fin (w.toList.length + 1),
        if P (w.toList.take i.1) (w.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1))
              (TauCeti.WordSeries.monomial u a) *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1))
              (TauCeti.WordSeries.monomial v b)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : FreeMonoid.ofList (w.toList.take i.1) = u
      · have h2 : FreeMonoid.ofList (w.toList.drop i.1) ≠ v := fun h ↦ hw (by
          rw [← FreeMonoid.ofList_toList w, ← List.take_append_drop i.1 w.toList]
          have h1' : w.toList.take i.1 = u.toList := congrArg FreeMonoid.toList h1
          have h2' : w.toList.drop i.1 = v.toList := congrArg FreeMonoid.toList h
          rw [h1', h2', ← FreeMonoid.toList_mul, FreeMonoid.ofList_toList])
        simp [TauCeti.WordSeries.coeff_monomial, h2]
      · simp [TauCeti.WordSeries.coeff_monomial, h1]
    rw [hzero]
    by_cases hP : P u.toList v.toList <;> simp [hP, TauCeti.WordSeries.coeff_monomial, hw]

private lemma continuous_ncRestrictMul {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousMul R] (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] :
    Continuous (fun p : TauCeti.WordSeries ℕ+ R × TauCeti.WordSeries ℕ+ R ↦
      ncRestrictMul R P p.1 p.2) :=
  PiTopology.continuous_iff.mpr fun w ↦ by
    simp only [coeff_ncRestrictMul]
    exact continuous_finsetSum (Finset.univ : Finset (Fin (w.toList.length + 1))) fun i _ ↦ by
      by_cases hi : P (w.toList.take i.1) (w.toList.drop i.1)
      · simp only [hi, ↓reduceIte]
        exact ((PiTopology.continuous_coeff
            (FreeMonoid.ofList (w.toList.take i.1))).comp continuous_fst).mul
          ((PiTopology.continuous_coeff
            (FreeMonoid.ofList (w.toList.drop i.1))).comp continuous_snd)
      · simp only [hi, ↓reduceIte]; exact continuous_const

private lemma hasSum_ncRestrictMul_left {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] (f g : TauCeti.WordSeries ℕ+ R) :
    HasSum (fun u : FreeMonoid ℕ+ ↦
      ncRestrictMul R P (TauCeti.WordSeries.monomial u (TauCeti.WordSeries.coeff u f)) g)
      (ncRestrictMul R P f g) := by
  classical
  rw [PiTopology.hasSum_iff_hasSum_coeff]; intro w
  have hsum : (∑ u ∈ (Finset.univ : Finset (Fin (w.toList.length + 1))).image
        (fun i ↦ FreeMonoid.ofList (w.toList.take i.1)),
      TauCeti.WordSeries.coeff w
        (ncRestrictMul R P (TauCeti.WordSeries.monomial u (TauCeti.WordSeries.coeff u f)) g)) =
      TauCeti.WordSeries.coeff w (ncRestrictMul R P f g) := by
    simp_rw [coeff_ncRestrictMul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_eq_single
      (FreeMonoid.ofList (w.toList.take i.1))
      (fun u _ hu ↦ by simp [TauCeti.WordSeries.coeff_monomial, hu.symm])
      (fun h ↦ absurd (mem_image_of_mem _ (mem_univ i)) h)).trans
      (by simp [TauCeti.WordSeries.coeff_monomial])
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun u hu ↦ ?_; rw [coeff_ncRestrictMul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : FreeMonoid.ofList (w.toList.take i.1) ≠ u :=
    fun h ↦ hu (h ▸ mem_image_of_mem _ (mem_univ i))
  simp [TauCeti.WordSeries.coeff_monomial, hne]

private lemma hasSum_ncRestrictMul_right {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P] (f g : TauCeti.WordSeries ℕ+ R) :
    HasSum (fun v : FreeMonoid ℕ+ ↦
      ncRestrictMul R P f (TauCeti.WordSeries.monomial v (TauCeti.WordSeries.coeff v g)))
      (ncRestrictMul R P f g) := by
  classical
  rw [PiTopology.hasSum_iff_hasSum_coeff]; intro w
  have hsum : (∑ v ∈ (Finset.univ : Finset (Fin (w.toList.length + 1))).image
        (fun i ↦ FreeMonoid.ofList (w.toList.drop i.1)),
      TauCeti.WordSeries.coeff w
        (ncRestrictMul R P f (TauCeti.WordSeries.monomial v (TauCeti.WordSeries.coeff v g)))) =
      TauCeti.WordSeries.coeff w (ncRestrictMul R P f g) := by
    simp_rw [coeff_ncRestrictMul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_eq_single
      (FreeMonoid.ofList (w.toList.drop i.1))
      (fun v _ hv ↦ by simp [TauCeti.WordSeries.coeff_monomial, hv.symm])
      (fun h ↦ absurd (mem_image_of_mem _ (mem_univ i)) h)).trans
      (by simp [TauCeti.WordSeries.coeff_monomial])
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun v hv ↦ ?_; rw [coeff_ncRestrictMul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : FreeMonoid.ofList (w.toList.drop i.1) ≠ v :=
    fun h ↦ hv (h ▸ mem_image_of_mem _ (mem_univ i))
  simp [TauCeti.WordSeries.coeff_monomial, hne]

private lemma eq_ncRestrictMul_of_continuous_of_monomial {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ u v : FreeMonoid ℕ+,
      op (TauCeti.WordSeries.monomial u 1) (TauCeti.WordSeries.monomial v 1) =
        if P u.toList v.toList then TauCeti.WordSeries.monomial (u * v) 1 else 0) :
    op = ncRestrictMul R P := by
  classical
  refine LinearMap.ext₂ fun f g ↦ ?_
  have hmon_gen (u v : FreeMonoid ℕ+) (a b : R) :
      op (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      ncRestrictMul R P (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) := by
    have hsm (w : FreeMonoid ℕ+) (c : R) :
        TauCeti.WordSeries.monomial w c = c • TauCeti.WordSeries.monomial (R := R) w 1 := by
      refine TauCeti.WordSeries.ext fun z ↦ ?_
      rw [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_monomial,
        TauCeti.WordSeries.coeff_monomial, smul_eq_mul]
      split_ifs <;> simp
    rw [hsm u a, hsm v b]; simp only [map_smul, LinearMap.smul_apply]
    rw [hmon u v, monomial_ncRestrictMul_monomial]
    by_cases hP : P u.toList v.toList
    · simp only [hP, ↓reduceIte, smul_smul, mul_one]
    · simp [hP]
  have hleft (u : FreeMonoid ℕ+) (a : R) (q : TauCeti.WordSeries ℕ+ R) :
      op (TauCeti.WordSeries.monomial u a) q =
        ncRestrictMul R P (TauCeti.WordSeries.monomial u a) q := by
    have h1 := (PiTopology.hasSum_monomials_self q).map
      (op (TauCeti.WordSeries.monomial u a)).toAddMonoidHom (hcontR _)
    simp_rw [Function.comp_def, LinearMap.toAddMonoidHom_coe, hmon_gen] at h1
    exact h1.unique (hasSum_ncRestrictMul_right P _ q)
  have h1 := (PiTopology.hasSum_monomials_self f).map
    (op.flip g).toAddMonoidHom (hcontL g)
  simp_rw [Function.comp_def, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, hleft] at h1
  exact h1.unique (hasSum_ncRestrictMul_left P f g)

section FiveOperations

variable (R : Type*) [CommSemiring R]

/-- Restricted product `f ≺ g` on `TauCeti.WordSeries ℕ+ R` (`minWordSupp u < minWordSupp v`). -/
noncomputable def ncPrec :
    TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R := by
  classical exact ncRestrictMul R fun u v ↦ minWordSupp u < minWordSupp v

/-- Restricted product `f ∘ g` on `TauCeti.WordSeries ℕ+ R` (`minWordSupp u = minWordSupp v`). -/
noncomputable def ncCirc :
    TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R := by
  classical exact ncRestrictMul R fun u v ↦ minWordSupp u = minWordSupp v

/-- Restricted product `f ≻ g` on `TauCeti.WordSeries ℕ+ R` (`minWordSupp v < minWordSupp u`). -/
noncomputable def ncSucc :
    TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R := by
  classical exact ncRestrictMul R fun u v ↦ minWordSupp v < minWordSupp u

/-- Non-overlapping weak restricted product `belgthor` on `TauCeti.WordSeries ℕ+ R`
(`maxWordSupp u ≤ minWordSupp v`). -/
noncomputable def ncBelgthor :
    TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R := by
  classical exact ncRestrictMul R fun u v ↦ maxWordSupp u ≤ minWordSupp v

/-- Non-overlapping strict restricted product `tvimadur` on `TauCeti.WordSeries ℕ+ R`
(`maxWordSupp u < minWordSupp v`). -/
noncomputable def ncTvimadur :
    TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R := by
  classical exact ncRestrictMul R fun u v ↦ maxWordSupp u < minWordSupp v

variable {R}

private lemma ncRestrictMul_ext_eq {P : List ℕ+ → List ℕ+ → Prop} (d₁ d₂ : DecidableRel P)
    (f g : TauCeti.WordSeries ℕ+ R) :
    @ncRestrictMul R _ P d₁ f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        @ite R (P (w.toList.take i.1) (w.toList.drop i.1))
          (d₂ (w.toList.take i.1) (w.toList.drop i.1))
          (TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g)
          0 := by
  refine TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncRestrictMul, TauCeti.WordSeries.coeff_mk]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : P (w.toList.take i.1) (w.toList.drop i.1) <;> simp [hi]

theorem ncPrec_def (f g : TauCeti.WordSeries ℕ+ R) :
    ncPrec R f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        if minWordSupp (w.toList.take i.1) < minWordSupp (w.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
        else 0 := ncRestrictMul_ext_eq _ _ f g

theorem ncCirc_def (f g : TauCeti.WordSeries ℕ+ R) :
    ncCirc R f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        if minWordSupp (w.toList.take i.1) = minWordSupp (w.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
        else 0 := ncRestrictMul_ext_eq _ _ f g

theorem ncSucc_def (f g : TauCeti.WordSeries ℕ+ R) :
    ncSucc R f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        if minWordSupp (w.toList.drop i.1) < minWordSupp (w.toList.take i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
        else 0 := ncRestrictMul_ext_eq _ _ f g

theorem ncBelgthor_def (f g : TauCeti.WordSeries ℕ+ R) :
    ncBelgthor R f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        if maxWordSupp (w.toList.take i.1) ≤ minWordSupp (w.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
        else 0 := ncRestrictMul_ext_eq _ _ f g

theorem ncTvimadur_def (f g : TauCeti.WordSeries ℕ+ R) :
    ncTvimadur R f g = TauCeti.WordSeries.mk fun w : FreeMonoid ℕ+ ↦
      ∑ i : Fin (w.toList.length + 1),
        if maxWordSupp (w.toList.take i.1) < minWordSupp (w.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
        else 0 := ncRestrictMul_ext_eq _ _ f g

@[simp, grind =] theorem coeff_ncPrec (f g : TauCeti.WordSeries ℕ+ R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (ncPrec R f g) = ∑ i : Fin (w.toList.length + 1),
      if minWordSupp (w.toList.take i.1) < minWordSupp (w.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0 := by rw [ncPrec_def, TauCeti.WordSeries.coeff_mk]

@[simp, grind =] theorem coeff_ncCirc (f g : TauCeti.WordSeries ℕ+ R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (ncCirc R f g) = ∑ i : Fin (w.toList.length + 1),
      if minWordSupp (w.toList.take i.1) = minWordSupp (w.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0 := by rw [ncCirc_def, TauCeti.WordSeries.coeff_mk]

@[simp, grind =] theorem coeff_ncSucc (f g : TauCeti.WordSeries ℕ+ R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (ncSucc R f g) = ∑ i : Fin (w.toList.length + 1),
      if minWordSupp (w.toList.drop i.1) < minWordSupp (w.toList.take i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0 := by rw [ncSucc_def, TauCeti.WordSeries.coeff_mk]

@[simp, grind =] theorem coeff_ncBelgthor (f g : TauCeti.WordSeries ℕ+ R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (ncBelgthor R f g) = ∑ i : Fin (w.toList.length + 1),
      if maxWordSupp (w.toList.take i.1) ≤ minWordSupp (w.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0 := by rw [ncBelgthor_def, TauCeti.WordSeries.coeff_mk]

@[simp, grind =] theorem coeff_ncTvimadur (f g : TauCeti.WordSeries ℕ+ R) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (ncTvimadur R f g) = ∑ i : Fin (w.toList.length + 1),
      if maxWordSupp (w.toList.take i.1) < minWordSupp (w.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.drop i.1)) g
      else 0 := by rw [ncTvimadur_def, TauCeti.WordSeries.coeff_mk]

theorem coeff_ncPrec_ofList (f g : TauCeti.WordSeries ℕ+ R) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (ncPrec R f g) = ∑ i : Fin (w.length + 1),
      if minWordSupp (w.take i.1) < minWordSupp (w.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.drop i.1)) g
      else 0 := coeff_ncPrec f g (FreeMonoid.ofList w)

theorem coeff_ncCirc_ofList (f g : TauCeti.WordSeries ℕ+ R) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (ncCirc R f g) = ∑ i : Fin (w.length + 1),
      if minWordSupp (w.take i.1) = minWordSupp (w.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.drop i.1)) g
      else 0 := coeff_ncCirc f g (FreeMonoid.ofList w)

theorem coeff_ncSucc_ofList (f g : TauCeti.WordSeries ℕ+ R) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (ncSucc R f g) = ∑ i : Fin (w.length + 1),
      if minWordSupp (w.drop i.1) < minWordSupp (w.take i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.drop i.1)) g
      else 0 := coeff_ncSucc f g (FreeMonoid.ofList w)

theorem coeff_ncBelgthor_ofList (f g : TauCeti.WordSeries ℕ+ R) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (ncBelgthor R f g) = ∑ i : Fin (w.length + 1),
      if maxWordSupp (w.take i.1) ≤ minWordSupp (w.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.drop i.1)) g
      else 0 := coeff_ncBelgthor f g (FreeMonoid.ofList w)

theorem coeff_ncTvimadur_ofList (f g : TauCeti.WordSeries ℕ+ R) (w : List ℕ+) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (ncTvimadur R f g) = ∑ i : Fin (w.length + 1),
      if maxWordSupp (w.take i.1) < minWordSupp (w.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.drop i.1)) g
      else 0 := coeff_ncTvimadur f g (FreeMonoid.ofList w)

theorem ncPrec_eq_ncRestrictMul
    [DecidableRel (fun u v : List ℕ+ ↦ minWordSupp u < minWordSupp v)] :
    ncPrec R = ncRestrictMul R (fun u v ↦ minWordSupp u < minWordSupp v) := by
  refine LinearMap.ext₂ fun f g ↦ TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncPrec, coeff_ncRestrictMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : minWordSupp (w.toList.take i.1) < minWordSupp (w.toList.drop i.1) <;> simp [h]

theorem ncCirc_eq_ncRestrictMul
    [DecidableRel (fun u v : List ℕ+ ↦ minWordSupp u = minWordSupp v)] :
    ncCirc R = ncRestrictMul R (fun u v ↦ minWordSupp u = minWordSupp v) := by
  refine LinearMap.ext₂ fun f g ↦ TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncCirc, coeff_ncRestrictMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : minWordSupp (w.toList.take i.1) = minWordSupp (w.toList.drop i.1) <;> simp [h]

theorem ncSucc_eq_ncRestrictMul
    [DecidableRel (fun u v : List ℕ+ ↦ minWordSupp v < minWordSupp u)] :
    ncSucc R = ncRestrictMul R (fun u v ↦ minWordSupp v < minWordSupp u) := by
  refine LinearMap.ext₂ fun f g ↦ TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncSucc, coeff_ncRestrictMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : minWordSupp (w.toList.drop i.1) < minWordSupp (w.toList.take i.1) <;> simp [h]

theorem ncBelgthor_eq_ncRestrictMul
    [DecidableRel (fun u v : List ℕ+ ↦ maxWordSupp u ≤ minWordSupp v)] :
    ncBelgthor R = ncRestrictMul R (fun u v ↦ maxWordSupp u ≤ minWordSupp v) := by
  refine LinearMap.ext₂ fun f g ↦ TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncBelgthor, coeff_ncRestrictMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : maxWordSupp (w.toList.take i.1) ≤ minWordSupp (w.toList.drop i.1) <;> simp [h]

theorem ncTvimadur_eq_ncRestrictMul
    [DecidableRel (fun u v : List ℕ+ ↦ maxWordSupp u < minWordSupp v)] :
    ncTvimadur R = ncRestrictMul R (fun u v ↦ maxWordSupp u < minWordSupp v) := by
  refine LinearMap.ext₂ fun f g ↦ TauCeti.WordSeries.ext fun w ↦ ?_
  rw [coeff_ncTvimadur, coeff_ncRestrictMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : maxWordSupp (w.toList.take i.1) < minWordSupp (w.toList.drop i.1) <;> simp [h]

theorem monomial_ncPrec_monomial (u v : FreeMonoid ℕ+) (a b : R) :
    ncPrec R (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      if minWordSupp u.toList < minWordSupp v.toList then
        TauCeti.WordSeries.monomial (u * v) (a * b)
      else 0 := by
  classical simpa [ncPrec] using monomial_ncRestrictMul_monomial (R := R) _ u v a b

theorem monomial_ncCirc_monomial (u v : FreeMonoid ℕ+) (a b : R) :
    ncCirc R (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      if minWordSupp u.toList = minWordSupp v.toList then
        TauCeti.WordSeries.monomial (u * v) (a * b)
      else 0 := by
  classical simpa [ncCirc] using monomial_ncRestrictMul_monomial (R := R) _ u v a b

theorem monomial_ncSucc_monomial (u v : FreeMonoid ℕ+) (a b : R) :
    ncSucc R (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      if minWordSupp v.toList < minWordSupp u.toList then
        TauCeti.WordSeries.monomial (u * v) (a * b)
      else 0 := by
  classical simpa [ncSucc] using monomial_ncRestrictMul_monomial (R := R) _ u v a b

theorem monomial_ncBelgthor_monomial (u v : FreeMonoid ℕ+) (a b : R) :
    ncBelgthor R (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      if maxWordSupp u.toList ≤ minWordSupp v.toList then
        TauCeti.WordSeries.monomial (u * v) (a * b)
      else 0 := by
  classical simpa [ncBelgthor] using monomial_ncRestrictMul_monomial (R := R) _ u v a b

theorem monomial_ncTvimadur_monomial (u v : FreeMonoid ℕ+) (a b : R) :
    ncTvimadur R (TauCeti.WordSeries.monomial u a) (TauCeti.WordSeries.monomial v b) =
      if maxWordSupp u.toList < minWordSupp v.toList then
        TauCeti.WordSeries.monomial (u * v) (a * b)
      else 0 := by
  classical simpa [ncTvimadur] using monomial_ncRestrictMul_monomial (R := R) _ u v a b

theorem continuous_ncPrec [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : TauCeti.WordSeries ℕ+ R × TauCeti.WordSeries ℕ+ R ↦
      ncPrec R p.1 p.2) := by
  classical exact continuous_ncRestrictMul _

theorem continuous_ncCirc [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : TauCeti.WordSeries ℕ+ R × TauCeti.WordSeries ℕ+ R ↦
      ncCirc R p.1 p.2) := by
  classical exact continuous_ncRestrictMul _

theorem continuous_ncSucc [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : TauCeti.WordSeries ℕ+ R × TauCeti.WordSeries ℕ+ R ↦
      ncSucc R p.1 p.2) := by
  classical exact continuous_ncRestrictMul _

theorem continuous_ncBelgthor [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : TauCeti.WordSeries ℕ+ R × TauCeti.WordSeries ℕ+ R ↦
      ncBelgthor R p.1 p.2) := by
  classical exact continuous_ncRestrictMul _

theorem continuous_ncTvimadur [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : TauCeti.WordSeries ℕ+ R × TauCeti.WordSeries ℕ+ R ↦
      ncTvimadur R p.1 p.2) := by
  classical exact continuous_ncRestrictMul _

theorem eq_ncPrec_of_continuous [TopologicalSpace R] [T2Space R]
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ u v : FreeMonoid ℕ+,
      op (TauCeti.WordSeries.monomial u 1) (TauCeti.WordSeries.monomial v 1) =
        if minWordSupp u.toList < minWordSupp v.toList then
          TauCeti.WordSeries.monomial (u * v) 1
        else 0) :
    op = ncPrec R := by
  classical exact eq_ncRestrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon

theorem eq_ncCirc_of_continuous [TopologicalSpace R] [T2Space R]
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ u v : FreeMonoid ℕ+,
      op (TauCeti.WordSeries.monomial u 1) (TauCeti.WordSeries.monomial v 1) =
        if minWordSupp u.toList = minWordSupp v.toList then
          TauCeti.WordSeries.monomial (u * v) 1
        else 0) :
    op = ncCirc R := by
  classical exact eq_ncRestrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon

theorem eq_ncSucc_of_continuous [TopologicalSpace R] [T2Space R]
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ u v : FreeMonoid ℕ+,
      op (TauCeti.WordSeries.monomial u 1) (TauCeti.WordSeries.monomial v 1) =
        if minWordSupp v.toList < minWordSupp u.toList then
          TauCeti.WordSeries.monomial (u * v) 1
        else 0) :
    op = ncSucc R := by
  classical exact eq_ncRestrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon

theorem eq_ncBelgthor_of_continuous [TopologicalSpace R] [T2Space R]
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ u v : FreeMonoid ℕ+,
      op (TauCeti.WordSeries.monomial u 1) (TauCeti.WordSeries.monomial v 1) =
        if maxWordSupp u.toList ≤ minWordSupp v.toList then
          TauCeti.WordSeries.monomial (u * v) 1
        else 0) :
    op = ncBelgthor R := by
  classical exact eq_ncRestrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon

theorem eq_ncTvimadur_of_continuous [TopologicalSpace R] [T2Space R]
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ u v : FreeMonoid ℕ+,
      op (TauCeti.WordSeries.monomial u 1) (TauCeti.WordSeries.monomial v 1) =
        if maxWordSupp u.toList < minWordSupp v.toList then
          TauCeti.WordSeries.monomial (u * v) 1
        else 0) :
    op = ncTvimadur R := by
  classical exact eq_ncRestrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon

/-- Trichotomy decomposition `a ≺ b + a ∘ b + a ≻ b = a * b` on `TauCeti.WordSeries ℕ+ R`. -/
theorem ncPrec_add_ncCirc_add_ncSucc (a b : TauCeti.WordSeries ℕ+ R) :
    ncPrec R a b + ncCirc R a b + ncSucc R a b = a * b := by
  refine TauCeti.WordSeries.ext fun w ↦ ?_
  rw [TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add, coeff_ncPrec, coeff_ncCirc,
    coeff_ncSucc, TauCeti.WordSeries.coeff_mul_eq_sum_fin, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (minWordSupp (w.toList.take i.1))
      (minWordSupp (w.toList.drop i.1)) with h | h | h <;>
    simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]

end FiveOperations

private lemma coeff_abelianize_ncRestrictMul {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (Q : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel Q]
    (hPQ : ∀ u v : List ℕ+, P u v ↔ Q u.abelianVector v.abelianVector)
    (a b : TauCeti.WordSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (R := R) q (abelianize R (ncRestrictMul R P a b)) =
      ∑ p ∈ antidiagonal q, if Q p.1 p.2 then
        MvPowerSeries.coeff (R := R) p.1 (abelianize R a) *
          MvPowerSeries.coeff (R := R) p.2 (abelianize R b)
      else 0 := by
  rw [coeff_abelianize]
  simp_rw [coeff_ncRestrictMul_ofList, coeff_abelianize]
  have hsum : ∀ p ∈ antidiagonal q,
      (if Q p.1 p.2 then
        (∑ u ∈ wordsWithAbelianVector p.1,
            TauCeti.WordSeries.coeff (FreeMonoid.ofList u) a) *
          (∑ v ∈ wordsWithAbelianVector p.2,
            TauCeti.WordSeries.coeff (FreeMonoid.ofList v) b)
      else 0) =
      ∑ uv ∈ wordsWithAbelianVector p.1 ×ˢ wordsWithAbelianVector p.2,
        if Q p.1 p.2 then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList uv.1) a *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList uv.2) b
        else 0 := fun p _ ↦ by
    by_cases hQ : Q p.1 p.2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hQ h, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun _ _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hQ h).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hQ]
      exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hQ).symm
  rw [Finset.sum_congr rfl hsum, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ ⟨((p.1.take p.2.1).abelianVector, (p.1.drop p.2.1).abelianVector),
      (p.1.take p.2.1, p.1.drop p.2.1)⟩)
    (fun ⟨w, i⟩ hp ↦ by
      simp only [Finset.mem_sigma, mem_wordsWithAbelianVector, Finset.mem_univ, and_true] at hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_wordsWithAbelianVector, and_true, ← List.abelianVector_append,
        List.take_append_drop, hp])
    (fun ⟨w₁, i₁⟩ _ ⟨w₂, i₂⟩ _ heq ↦ by
      simp only [Sigma.ext_iff, Prod.ext_iff, heq_eq_eq] at heq
      rcases heq with ⟨_, htake, hdrop⟩
      have hw : w₁ = w₂ := by
        rw [← List.take_append_drop i₁.1 w₁, htake, hdrop, List.take_append_drop]
      subst hw
      have hlen := congrArg List.length htake
      simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ i₁.2),
        Nat.min_eq_left (Nat.le_of_lt_succ i₂.2)] at hlen
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hlen)))
    (fun ⟨pq, uv⟩ hpquv ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_wordsWithAbelianVector] at hpquv
      rcases hpquv with ⟨hpq, hu, hv⟩
      exact ⟨⟨uv.1 ++ uv.2, ⟨uv.1.length, by simp⟩⟩, by
        simp [List.abelianVector_append, hu, hv, hpq], by simp [hu, hv]⟩)
    (fun ⟨w, i⟩ _ ↦ by
      dsimp only
      have hiff : P (w.take i.1) (w.drop i.1) ↔
          Q (w.take i.1).abelianVector (w.drop i.1).abelianVector := hPQ _ _
      by_cases hP : P (w.take i.1) (w.drop i.1)
      · simp [hP, hiff.mp hP]
      · simp [hP, mt hiff.mpr hP])

theorem abelianize_ncPrec {R : Type*} [CommSemiring R] (a b : TauCeti.WordSeries ℕ+ R) :
    abelianize R (ncPrec R a b) = prec R (abelianize R a) (abelianize R b) := by
  classical ext q; rw [coeff_prec, ncPrec_eq_ncRestrictMul]
  exact coeff_abelianize_ncRestrictMul
    (fun u v ↦ minWordSupp u < minWordSupp v)
    (fun m n ↦ minSupp m < minSupp n)
    (fun u v ↦ by simp only [minWordSupp_eq_minSupp_abelianVector]) a b q

theorem abelianize_ncSucc {R : Type*} [CommSemiring R] (a b : TauCeti.WordSeries ℕ+ R) :
    abelianize R (ncSucc R a b) = prec R (abelianize R b) (abelianize R a) := by
  classical ext q; rw [← succ_eq_flip_prec, coeff_succ, ncSucc_eq_ncRestrictMul]
  exact coeff_abelianize_ncRestrictMul
    (fun u v ↦ minWordSupp v < minWordSupp u)
    (fun m n ↦ minSupp n < minSupp m)
    (fun u v ↦ by simp only [minWordSupp_eq_minSupp_abelianVector]) a b q

theorem abelianize_ncSucc_eq_succ {R : Type*} [CommSemiring R] (a b : TauCeti.WordSeries ℕ+ R) :
    abelianize R (ncSucc R a b) = succ R (abelianize R a) (abelianize R b) := by
  rw [abelianize_ncSucc, succ_eq_flip_prec]

theorem abelianize_ncCirc_add_ncSucc {R : Type*} [CommSemiring R]
    (a b : TauCeti.WordSeries ℕ+ R) :
    abelianize R (ncSucc R a b + ncCirc R a b) = succeq R (abelianize R a) (abelianize R b) := by
  classical ext q; rw [map_add, map_add, coeff_succeq]
  have hs := coeff_abelianize_ncRestrictMul (fun u v ↦ minWordSupp v < minWordSupp u)
    (fun m n ↦ minSupp n < minSupp m) (fun u v ↦ by
      simp only [minWordSupp_eq_minSupp_abelianVector]) a b q
  have hc := coeff_abelianize_ncRestrictMul (fun u v ↦ minWordSupp u = minWordSupp v)
    (fun m n ↦ minSupp m = minSupp n) (fun u v ↦ by
      simp only [minWordSupp_eq_minSupp_abelianVector]) a b q
  rw [ncSucc_eq_ncRestrictMul, ncCirc_eq_ncRestrictMul]
  change MvPowerSeries.coeff q
      (abelianize R (ncRestrictMul R (fun u v ↦ minWordSupp v < minWordSupp u) a b)) +
    MvPowerSeries.coeff q
      (abelianize R (ncRestrictMul R (fun u v ↦ minWordSupp u = minWordSupp v) a b)) = _
  rw [hs, hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases lt_trichotomy (minSupp p.2) (minSupp p.1) with h | h | h <;>
    simp [h, le_of_lt, not_le_of_gt, ne_of_lt, ne_of_gt]

theorem abelianize_ncBelgthor {R : Type*} [CommSemiring R] (a b : TauCeti.WordSeries ℕ+ R) :
    abelianize R (ncBelgthor R a b) = belgthor R (abelianize R a) (abelianize R b) := by
  classical ext q; rw [coeff_belgthor, ncBelgthor_eq_ncRestrictMul]
  exact coeff_abelianize_ncRestrictMul
    (fun u v ↦ maxWordSupp u ≤ minWordSupp v)
    (fun m n ↦ maxSupp m ≤ minSupp n)
    (fun u v ↦ by
      simp only [maxWordSupp_eq_maxSupp_abelianVector, minWordSupp_eq_minSupp_abelianVector]) a b q

theorem abelianize_ncTvimadur {R : Type*} [CommSemiring R] (a b : TauCeti.WordSeries ℕ+ R) :
    abelianize R (ncTvimadur R a b) = tvimadur R (abelianize R a) (abelianize R b) := by
  classical ext q; rw [coeff_tvimadur, ncTvimadur_eq_ncRestrictMul]
  exact coeff_abelianize_ncRestrictMul
    (fun u v ↦ maxWordSupp u < minWordSupp v)
    (fun m n ↦ maxSupp m < minSupp n)
    (fun u v ↦ by
      simp only [maxWordSupp_eq_maxSupp_abelianVector, minWordSupp_eq_minSupp_abelianVector]) a b q

end NoncommRestricted

end Papers.arxiv_1410_0079
