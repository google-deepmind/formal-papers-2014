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

public import Papers.arxiv_1410_0079.WordLifts

/-!
# Closure of `WQSym` under Restricted Products and Explicit Monomial Formulas

Formalizes the closure of `WordQuasisymmetric.WQSym R` under all five noncommutative
restricted-product operations (`prop.WQSym.closed`), the induced operations `wqsymPrec`,
`wqsymCirc`, `wqsymSucc`, `wqsymBelgthor`, and `wqsymTvimadur`, abelianization intertwining onto
`QSymSeries R`, and all five explicit `wqsymMonomial` basis expansion formulas (`rmk.WQSym.closed`
(a)–(e)) from Section 6 (`sect.WQSym`) of Darij Grinberg, *"Dual immaculate creation operators and
a dendriform algebra structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset WordQuasisymmetric

/-! ### 1. Closure of `WQSym R` under the Five Restricted Products -/

section WQSymClosure

private lemma wordSeries_coeff_sum {ι α S : Type*} [AddCommMonoid S] (w : FreeMonoid ι)
    (s : Finset α) (f : α → TauCeti.WordSeries ι S) :
    TauCeti.WordSeries.coeff w (∑ i ∈ s, f i) =
      ∑ i ∈ s, TauCeti.WordSeries.coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, TauCeti.WordSeries.coeff_add]

private lemma ncRestrictMul_mem_wqsymSubalgebra {R : Type*} [CommSemiring R]
    (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (hP : ∀ u v : List ℕ+, packWord u = packWord v → ∀ i : Fin (u.length + 1),
      P (u.take i.1) (u.drop i.1) ↔ P (v.take i.1) (v.drop i.1))
    {f g : TauCeti.WordSeries ℕ+ R}
    (hf : f ∈ wqsymSubalgebra R) (hg : g ∈ wqsymSubalgebra R) :
    ncRestrictMul R P f g ∈ wqsymSubalgebra R := by
  rw [mem_wqsymSubalgebra_iff, mem_bddSubalgebra_iff, isWordQuasisymmetric_def] at hf hg ⊢
  obtain ⟨⟨Nf, hNf⟩, hqf⟩ := hf; obtain ⟨⟨Ng, hNg⟩, hqg⟩ := hg
  refine ⟨⟨Nf + Ng, fun w hw ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · rw [coeff_ncRestrictMul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : Nf < i.1
    · have hlen : Nf < (FreeMonoid.ofList (w.toList.take i.1)).toList.length := by
        rw [FreeMonoid.toList_ofList, List.length_take]; have := i.2; omega
      rw [hNf _ hlen, zero_mul, ite_self]
    · have hlen : Ng < (FreeMonoid.ofList (w.toList.drop i.1)).toList.length := by
        rw [FreeMonoid.toList_ofList, List.length_drop]; omega
      rw [hNg _ hlen, mul_zero, ite_self]
  · have hlen : u.toList.length = v.toList.length := by
      simpa [length_packWord] using congrArg List.length huv
    rw [coeff_ncRestrictMul, coeff_ncRestrictMul]
    refine Finset.sum_equiv (finCongr (congrArg (· + 1) hlen)) (fun _ ↦ by simp) fun i _ ↦ ?_
    have htake : packWord (FreeMonoid.ofList (u.toList.take i.1)).toList =
        packWord (FreeMonoid.ofList (v.toList.take i.1)).toList := by
      change packWord (u.toList.take i.1) = packWord (v.toList.take i.1)
      rw [← packWord_take, huv, packWord_take]
    have hdrop : packWord (FreeMonoid.ofList (u.toList.drop i.1)).toList =
        packWord (FreeMonoid.ofList (v.toList.drop i.1)).toList := by
      change packWord (u.toList.drop i.1) = packWord (v.toList.drop i.1)
      rw [← packWord_drop, huv, packWord_drop]
    change (if P (u.toList.take i.1) (u.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (u.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (u.toList.drop i.1)) g
      else 0) =
      if P (v.toList.take i.1) (v.toList.drop i.1) then
        TauCeti.WordSeries.coeff (FreeMonoid.ofList (v.toList.take i.1)) f *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (v.toList.drop i.1)) g
      else 0
    rw [hqf _ _ htake, hqg _ _ hdrop, if_congr (hP u.toList v.toList huv i) rfl rfl]

/-- `WQSym R` is closed under `ncPrec` (Proposition `prop.WQSym.closed`). -/
theorem ncPrec_mem_wqsymSubalgebra {R : Type*} [CommSemiring R] {f g : TauCeti.WordSeries ℕ+ R}
    (hf : f ∈ wqsymSubalgebra R) (hg : g ∈ wqsymSubalgebra R) :
    ncPrec R f g ∈ wqsymSubalgebra R := by
  classical
  rw [ncPrec_eq_ncRestrictMul]
  exact ncRestrictMul_mem_wqsymSubalgebra _ (fun u v huv i ↦
    (exists_take_forall_drop_lt_iff_of_packWord_eq huv i.1).1) hf hg

/-- `WQSym R` is closed under `ncCirc` (Proposition `prop.WQSym.closed`). -/
theorem ncCirc_mem_wqsymSubalgebra {R : Type*} [CommSemiring R] {f g : TauCeti.WordSeries ℕ+ R}
    (hf : f ∈ wqsymSubalgebra R) (hg : g ∈ wqsymSubalgebra R) :
    ncCirc R f g ∈ wqsymSubalgebra R := by
  classical
  rw [ncCirc_eq_ncRestrictMul]
  exact ncRestrictMul_mem_wqsymSubalgebra _ (fun u v huv i ↦ by
    have h := exists_take_forall_drop_lt_iff_of_packWord_eq huv i.1
    simp only [le_antisymm_iff, ← not_lt, h.1, h.2.1]) hf hg

/-- `WQSym R` is closed under `ncSucc` (Proposition `prop.WQSym.closed`). -/
theorem ncSucc_mem_wqsymSubalgebra {R : Type*} [CommSemiring R] {f g : TauCeti.WordSeries ℕ+ R}
    (hf : f ∈ wqsymSubalgebra R) (hg : g ∈ wqsymSubalgebra R) :
    ncSucc R f g ∈ wqsymSubalgebra R := by
  classical
  rw [ncSucc_eq_ncRestrictMul]
  exact ncRestrictMul_mem_wqsymSubalgebra _ (fun u v huv i ↦
    (exists_take_forall_drop_lt_iff_of_packWord_eq huv i.1).2.1) hf hg

/-- `WQSym R` is closed under `ncBelgthor` (Proposition `prop.WQSym.closed`). -/
theorem ncBelgthor_mem_wqsymSubalgebra {R : Type*} [CommSemiring R]
    {f g : TauCeti.WordSeries ℕ+ R}
    (hf : f ∈ wqsymSubalgebra R) (hg : g ∈ wqsymSubalgebra R) :
    ncBelgthor R f g ∈ wqsymSubalgebra R := by
  classical
  rw [ncBelgthor_eq_ncRestrictMul]
  exact ncRestrictMul_mem_wqsymSubalgebra _ (fun u v huv i ↦
    (exists_take_forall_drop_lt_iff_of_packWord_eq huv i.1).2.2.1) hf hg

/-- `WQSym R` is closed under `ncTvimadur` (Proposition `prop.WQSym.closed`). -/
theorem ncTvimadur_mem_wqsymSubalgebra {R : Type*} [CommSemiring R]
    {f g : TauCeti.WordSeries ℕ+ R}
    (hf : f ∈ wqsymSubalgebra R) (hg : g ∈ wqsymSubalgebra R) :
    ncTvimadur R f g ∈ wqsymSubalgebra R := by
  classical
  rw [ncTvimadur_eq_ncRestrictMul]
  exact ncRestrictMul_mem_wqsymSubalgebra _ (fun u v huv i ↦
    (exists_take_forall_drop_lt_iff_of_packWord_eq huv i.1).2.2.2) hf hg

section WQSymOperations

variable (R : Type*) [CommSemiring R]

private noncomputable def wqsymRestrictMul
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hop : ∀ {f g : TauCeti.WordSeries ℕ+ R}, f ∈ wqsymSubalgebra R → g ∈ wqsymSubalgebra R →
      op f g ∈ wqsymSubalgebra R) :
    WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R :=
  LinearMap.mk₂ R (fun f g ↦ ⟨op f.1 g.1, hop f.2 g.2⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ op _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ op _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add (op _) _ _))
    (fun _ _ _ ↦ Subtype.ext (map_smul (op _) _ _))

private lemma coe_wqsymRestrictMul
    (op : TauCeti.WordSeries ℕ+ R →ₗ[R] TauCeti.WordSeries ℕ+ R →ₗ[R]
      TauCeti.WordSeries ℕ+ R)
    (hop : ∀ {f g : TauCeti.WordSeries ℕ+ R}, f ∈ wqsymSubalgebra R → g ∈ wqsymSubalgebra R →
      op f g ∈ wqsymSubalgebra R)
    (f g : WQSym R) : (wqsymRestrictMul R op hop f g : TauCeti.WordSeries ℕ+ R) = op f.1 g.1 := rfl

/-- Restricted product `≺` restricted to `WQSym R`. -/
noncomputable def wqsymPrec : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R :=
  wqsymRestrictMul R (ncPrec R) ncPrec_mem_wqsymSubalgebra

/-- Restricted product `∘` restricted to `WQSym R`. -/
noncomputable def wqsymCirc : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R :=
  wqsymRestrictMul R (ncCirc R) ncCirc_mem_wqsymSubalgebra

/-- Restricted product `≻` restricted to `WQSym R`. -/
noncomputable def wqsymSucc : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R :=
  wqsymRestrictMul R (ncSucc R) ncSucc_mem_wqsymSubalgebra

/-- Non-overlapping weak restricted product `belgthor` restricted to `WQSym R`. -/
noncomputable def wqsymBelgthor : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R :=
  wqsymRestrictMul R (ncBelgthor R) ncBelgthor_mem_wqsymSubalgebra

/-- Non-overlapping strict restricted product `tvimadur` restricted to `WQSym R`. -/
noncomputable def wqsymTvimadur : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R :=
  wqsymRestrictMul R (ncTvimadur R) ncTvimadur_mem_wqsymSubalgebra

variable {R}

/-- Definitional unfolding of `wqsymPrec`. -/
theorem wqsymPrec_def (f g : WQSym R) :
    wqsymPrec R f g = ⟨ncPrec R f.1 g.1, ncPrec_mem_wqsymSubalgebra f.2 g.2⟩ := by
  rw [wqsymPrec]; rfl

/-- Definitional unfolding of `wqsymCirc`. -/
theorem wqsymCirc_def (f g : WQSym R) :
    wqsymCirc R f g = ⟨ncCirc R f.1 g.1, ncCirc_mem_wqsymSubalgebra f.2 g.2⟩ := by
  rw [wqsymCirc]; rfl

/-- Definitional unfolding of `wqsymSucc`. -/
theorem wqsymSucc_def (f g : WQSym R) :
    wqsymSucc R f g = ⟨ncSucc R f.1 g.1, ncSucc_mem_wqsymSubalgebra f.2 g.2⟩ := by
  rw [wqsymSucc]; rfl

/-- Definitional unfolding of `wqsymBelgthor`. -/
theorem wqsymBelgthor_def (f g : WQSym R) :
    wqsymBelgthor R f g = ⟨ncBelgthor R f.1 g.1, ncBelgthor_mem_wqsymSubalgebra f.2 g.2⟩ := by
  rw [wqsymBelgthor]; rfl

/-- Definitional unfolding of `wqsymTvimadur`. -/
theorem wqsymTvimadur_def (f g : WQSym R) :
    wqsymTvimadur R f g = ⟨ncTvimadur R f.1 g.1, ncTvimadur_mem_wqsymSubalgebra f.2 g.2⟩ := by
  rw [wqsymTvimadur]; rfl

@[simp, grind =] theorem coe_wqsymPrec (f g : WQSym R) :
    (wqsymPrec R f g : TauCeti.WordSeries ℕ+ R) = ncPrec R f.1 g.1 := by
  rw [wqsymPrec, coe_wqsymRestrictMul]

@[simp, grind =] theorem coe_wqsymCirc (f g : WQSym R) :
    (wqsymCirc R f g : TauCeti.WordSeries ℕ+ R) = ncCirc R f.1 g.1 := by
  rw [wqsymCirc, coe_wqsymRestrictMul]

@[simp, grind =] theorem coe_wqsymSucc (f g : WQSym R) :
    (wqsymSucc R f g : TauCeti.WordSeries ℕ+ R) = ncSucc R f.1 g.1 := by
  rw [wqsymSucc, coe_wqsymRestrictMul]

@[simp, grind =] theorem coe_wqsymBelgthor (f g : WQSym R) :
    (wqsymBelgthor R f g : TauCeti.WordSeries ℕ+ R) = ncBelgthor R f.1 g.1 := by
  rw [wqsymBelgthor, coe_wqsymRestrictMul]

@[simp, grind =] theorem coe_wqsymTvimadur (f g : WQSym R) :
    (wqsymTvimadur R f g : TauCeti.WordSeries ℕ+ R) = ncTvimadur R f.1 g.1 := by
  rw [wqsymTvimadur, coe_wqsymRestrictMul]

theorem wqsymPrec_add_wqsymCirc_add_wqsymSucc (a b : WQSym R) :
    wqsymPrec R a b + wqsymCirc R a b + wqsymSucc R a b = a * b :=
  Subtype.ext (by simp [ncPrec_add_ncCirc_add_ncSucc])

theorem abelianizeWQSym_wqsymPrec (a b : WQSym R) :
    abelianizeWQSym R (wqsymPrec R a b) = qsymPrec R (abelianizeWQSym R a) (abelianizeWQSym R b) :=
  Subtype.ext (by simpa [coe_abelianizeWQSym] using abelianize_ncPrec a.1 b.1)

theorem abelianizeWQSym_wqsymSucc (a b : WQSym R) :
    abelianizeWQSym R (wqsymSucc R a b) = qsymPrec R (abelianizeWQSym R b) (abelianizeWQSym R a) :=
  Subtype.ext (by simpa [coe_abelianizeWQSym] using abelianize_ncSucc a.1 b.1)

theorem abelianizeWQSym_wqsymSucc_eq_qsymSucc (a b : WQSym R) :
    abelianizeWQSym R (wqsymSucc R a b) = qsymSucc R (abelianizeWQSym R a) (abelianizeWQSym R b) :=
  Subtype.ext (by simpa [coe_abelianizeWQSym] using abelianize_ncSucc_eq_succ a.1 b.1)

theorem abelianizeWQSym_wqsymSucc_add_circ (a b : WQSym R) :
    abelianizeWQSym R (wqsymSucc R a b + wqsymCirc R a b) =
      qsymSucceq R (abelianizeWQSym R a) (abelianizeWQSym R b) :=
  Subtype.ext (by
    simpa [coe_abelianizeWQSym, map_add] using abelianize_ncCirc_add_ncSucc a.1 b.1)

theorem abelianizeWQSym_wqsymBelgthor (a b : WQSym R) :
    abelianizeWQSym R (wqsymBelgthor R a b) =
      qsymBelgthor R (abelianizeWQSym R a) (abelianizeWQSym R b) :=
  Subtype.ext (by simpa [coe_abelianizeWQSym] using abelianize_ncBelgthor a.1 b.1)

theorem abelianizeWQSym_wqsymTvimadur (a b : WQSym R) :
    abelianizeWQSym R (wqsymTvimadur R a b) =
      qsymTvimadur R (abelianizeWQSym R a) (abelianizeWQSym R b) :=
  Subtype.ext (by simpa [coe_abelianizeWQSym] using abelianize_ncTvimadur a.1 b.1)

end WQSymOperations

end WQSymClosure

/-! ### 2. Explicit `wqsymMonomial` Expansion Formulas -/

section MonomialFormulas

variable {R : Type*} [CommSemiring R]

private lemma wqsymMonomial_ncRestrictMul_aux
    (op : WQSym R →ₗ[R] WQSym R →ₗ[R] WQSym R) (P : List ℕ+ → List ℕ+ → Prop) [DecidableRel P]
    (hcoeff : ∀ f g (z : FreeMonoid ℕ+), TauCeti.WordSeries.coeff z (op f g).1 =
      ∑ i : Fin (z.toList.length + 1),
        if P (z.toList.take i.1) (z.toList.drop i.1) then
          TauCeti.WordSeries.coeff (FreeMonoid.ofList (z.toList.take i.1)) f.1 *
            TauCeti.WordSeries.coeff (FreeMonoid.ofList (z.toList.drop i.1)) g.1
        else 0)
    (hP : ∀ z : List ℕ+, ∀ ℓ : ℕ, P ((packWord z).take ℓ) ((packWord z).drop ℓ) ↔
      P (z.take ℓ) (z.drop ℓ))
    (u v : PackedWord) :
    op (wqsymMonomial R u) (wqsymMonomial R v) =
      ∑ w ∈ (packedWordsOfLength (u.1.length + v.1.length)).filter
        (fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧
          packWord (w.1.drop u.1.length) = v.1 ∧
          P (w.1.take u.1.length) (w.1.drop u.1.length)),
        wqsymMonomial R w := by
  classical
  refine Subtype.ext (TauCeti.WordSeries.ext fun z ↦ ?_)
  rw [hcoeff, AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum]
  simp_rw [coeff_wqsymMonomial]
  set S := (packedWordsOfLength (u.1.length + v.1.length)).filter
    fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧ packWord (w.1.drop u.1.length) = v.1 ∧
      P (w.1.take u.1.length) (w.1.drop u.1.length)
  let pz : PackedWord := ⟨packWord z.toList, isPackedWord_packWord z.toList⟩
  have hrhs : (∑ w ∈ S, if packWord z.toList = w.1 then (1 : R) else 0) =
      if pz ∈ S then 1 else 0 := by
    have h1 : (∑ w ∈ S, if packWord z.toList = w.1 then (1 : R) else 0) =
        ∑ w ∈ S, if pz = w then (1 : R) else 0 :=
      Finset.sum_congr rfl fun w _ ↦ if_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩ rfl rfl
    rw [h1]
    by_cases hpz : pz ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpz h, Finset.sum_eq_single pz
        (fun w _ hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hw) (fun h ↦ absurd hpz h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpz]
      exact Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hw) hpz
  have hpz_iff : pz ∈ S ↔
      z.toList.length = u.1.length + v.1.length ∧
        packWord (z.toList.take u.1.length) = u.1 ∧
        packWord (z.toList.drop u.1.length) = v.1 ∧
        P (z.toList.take u.1.length) (z.toList.drop u.1.length) := by
    simp only [S, Finset.mem_filter, mem_packedWordsOfLength_iff, pz, length_packWord,
      packWord_take, packWord_drop, hP]
  rw [hrhs, if_congr hpz_iff rfl rfl]
  by_cases hcond : z.toList.length = u.1.length + v.1.length ∧
      packWord (z.toList.take u.1.length) = u.1 ∧ packWord (z.toList.drop u.1.length) = v.1 ∧
      P (z.toList.take u.1.length) (z.toList.drop u.1.length)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
      Finset.sum_eq_single ⟨u.1.length, by omega⟩]
    · simp [hcond.2.1, hcond.2.2.1, hcond.2.2.2]
    · intro i _ hne
      by_cases hP_i : P (z.toList.take i.1) (z.toList.drop i.1)
      · by_cases ht : packWord (z.toList.take i.1) = u.1
        · have h1 := congrArg List.length ht; rw [length_packWord, List.length_take] at h1
          have hi : i.1 < z.toList.length + 1 := i.2; have hz := hcond.1
          exact absurd (Fin.ext (by change i.1 = u.1.length; omega)) hne
        · simp [hP_i, ht]
      · simp [hP_i]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hP_i : P (z.toList.take i.1) (z.toList.drop i.1)
    · by_cases ht : packWord (z.toList.take i.1) = u.1
      · by_cases hd : packWord (z.toList.drop i.1) = v.1
        · have h1 := congrArg List.length ht; have h2 := congrArg List.length hd
          rw [length_packWord, List.length_take] at h1
          rw [length_packWord, List.length_drop] at h2
          have hi_lt := i.2; have hi : i.1 = u.1.length := by omega
          exact absurd ⟨by omega, hi ▸ ht, hi ▸ hd, hi ▸ hP_i⟩ hcond
        · simp [hP_i, hd]
      · simp [hP_i, ht]
    · simp [hP_i]

/-- Explicit formula for `M_u ≺ M_v` in `WQSym R` (Remark `rmk.WQSym.closed` (a)). -/
theorem wqsymMonomial_wqsymPrec (u v : PackedWord) :
    wqsymPrec R (wqsymMonomial R u) (wqsymMonomial R v) =
      ∑ w ∈ (packedWordsOfLength (u.1.length + v.1.length)).filter
        (fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧
          packWord (w.1.drop u.1.length) = v.1 ∧
          minWordSupp (w.1.take u.1.length) < minWordSupp (w.1.drop u.1.length)),
        wqsymMonomial R w := by
  classical
  exact wqsymMonomial_ncRestrictMul_aux (wqsymPrec R)
    (fun a b ↦ minWordSupp a < minWordSupp b)
    (fun f g z ↦ by rw [coe_wqsymPrec, coeff_ncPrec]) minWordSupp_take_lt_drop_iff_packWord u v

/-- Explicit formula for `M_u ∘ M_v` in `WQSym R` (Remark `rmk.WQSym.closed` (b)). -/
theorem wqsymMonomial_wqsymCirc (u v : PackedWord) :
    wqsymCirc R (wqsymMonomial R u) (wqsymMonomial R v) =
      ∑ w ∈ (packedWordsOfLength (u.1.length + v.1.length)).filter
        (fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧
          packWord (w.1.drop u.1.length) = v.1 ∧
          minWordSupp (w.1.take u.1.length) = minWordSupp (w.1.drop u.1.length)),
        wqsymMonomial R w := by
  classical
  exact wqsymMonomial_ncRestrictMul_aux (wqsymCirc R)
    (fun a b ↦ minWordSupp a = minWordSupp b)
    (fun f g z ↦ by rw [coe_wqsymCirc, coeff_ncCirc]) minWordSupp_take_eq_drop_iff_packWord u v

/-- Explicit formula for `M_u ≻ M_v` in `WQSym R` (Remark `rmk.WQSym.closed` (c)). -/
theorem wqsymMonomial_wqsymSucc (u v : PackedWord) :
    wqsymSucc R (wqsymMonomial R u) (wqsymMonomial R v) =
      ∑ w ∈ (packedWordsOfLength (u.1.length + v.1.length)).filter
        (fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧
          packWord (w.1.drop u.1.length) = v.1 ∧
          minWordSupp (w.1.drop u.1.length) < minWordSupp (w.1.take u.1.length)),
        wqsymMonomial R w := by
  classical
  exact wqsymMonomial_ncRestrictMul_aux (wqsymSucc R)
    (fun a b ↦ minWordSupp b < minWordSupp a)
    (fun f g z ↦ by rw [coe_wqsymSucc, coeff_ncSucc]) minWordSupp_drop_lt_take_iff_packWord u v

/-- Explicit filter formula for `M_u ⧴ M_v` in `WQSym R` (Remark `rmk.WQSym.closed` (d)). -/
theorem wqsymMonomial_wqsymBelgthor (u v : PackedWord) :
    wqsymBelgthor R (wqsymMonomial R u) (wqsymMonomial R v) =
      ∑ w ∈ (packedWordsOfLength (u.1.length + v.1.length)).filter
        (fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧
          packWord (w.1.drop u.1.length) = v.1 ∧
          maxWordSupp (w.1.take u.1.length) ≤ minWordSupp (w.1.drop u.1.length)),
        wqsymMonomial R w := by
  classical
  exact wqsymMonomial_ncRestrictMul_aux (wqsymBelgthor R)
    (fun a b ↦ maxWordSupp a ≤ minWordSupp b)
    (fun f g z ↦ by rw [coe_wqsymBelgthor, coeff_ncBelgthor])
    maxWordSupp_take_le_drop_iff_packWord u v

/-- Explicit filter formula for `M_u ⧵ M_v` in `WQSym R` (Remark `rmk.WQSym.closed` (e)). -/
theorem wqsymMonomial_wqsymTvimadur (u v : PackedWord) :
    wqsymTvimadur R (wqsymMonomial R u) (wqsymMonomial R v) =
      ∑ w ∈ (packedWordsOfLength (u.1.length + v.1.length)).filter
        (fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧
          packWord (w.1.drop u.1.length) = v.1 ∧
          maxWordSupp (w.1.take u.1.length) < minWordSupp (w.1.drop u.1.length)),
        wqsymMonomial R w := by
  classical
  exact wqsymMonomial_ncRestrictMul_aux (wqsymTvimadur R)
    (fun a b ↦ maxWordSupp a < minWordSupp b)
    (fun f g z ↦ by rw [coe_wqsymTvimadur, coeff_ncTvimadur])
    maxWordSupp_take_lt_drop_iff_packWord u v

/-- Letterwise upward shift `v^{+j}` replacing each letter `k` in `v : List ℕ+` by `k + j`. -/
def shiftWord (j : ℕ) (v : List ℕ+) : List ℕ+ :=
  v.map fun x ↦ Nat.succPNat (x.val + j - 1)

/-- Definitional unfolding of `shiftWord`. -/
theorem shiftWord_def (j : ℕ) (v : List ℕ+) :
    shiftWord j v = v.map fun x ↦ Nat.succPNat (x.val + j - 1) := by
  rw [shiftWord]

@[simp, grind =] theorem length_shiftWord (j : ℕ) (v : List ℕ+) :
    (shiftWord j v).length = v.length := by rw [shiftWord_def, List.length_map]

@[simp, grind =] theorem shiftWord_zero (v : List ℕ+) : shiftWord 0 v = v := by
  rw [shiftWord_def]
  refine (List.map_congr_left fun x _ ↦ PNat.eq ?_).trans (List.map_id _)
  dsimp only [id_eq]; rw [Nat.succPNat_coe]; have := x.pos; omega

@[simp, grind =] theorem shiftWord_nil (j : ℕ) : shiftWord j [] = [] := by
  rw [shiftWord_def, List.map_nil]

@[simp, grind =] theorem mem_shiftWord_iff {j : ℕ} {v : List ℕ+} {y : ℕ+} :
    y ∈ shiftWord j v ↔ ∃ x ∈ v, x.val + j = y.val := by
  simp only [shiftWord_def, List.mem_map]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, PNat.eq ?_⟩⟩
  · rw [← hxy, Nat.succPNat_coe]; have := x.pos; omega
  · rw [Nat.succPNat_coe]; have := x.pos; omega

@[simp, grind =] theorem packWord_shiftWord (j : ℕ) (v : List ℕ+) :
    packWord (shiftWord j v) = packWord v :=
  packWord_map_of_strictMono (fun a b h ↦ Nat.succPNat_lt_succPNat.mpr (by
    have := a.pos; have : a.val < b.val := h; omega)) v

theorem nodup_shiftWord {j : ℕ} {v : List ℕ+} (hv : v.Nodup) : (shiftWord j v).Nodup :=
  hv.map fun a b h ↦ PNat.eq (by
    have hval := congrArg PNat.val h
    rw [Nat.succPNat_coe, Nat.succPNat_coe] at hval
    have := a.pos; have := b.pos; omega)

private lemma isPackedWord_of_downward_closed {w : List ℕ+}
    (hd : ∀ a ∈ w, ∀ b : ℕ+, b.val ≤ a.val → b ∈ w) : IsPackedWord w := by
  by_cases hw : w = []
  · subst hw; exact isPackedWord_nil
  · rw [isPackedWord_def]
    refine ⟨w.toFinset.sup PNat.val, fun i ↦ ?_⟩
    rw [mem_wordSupport_iff]
    refine ⟨fun hi ↦ Finset.le_sup (f := PNat.val) (List.mem_toFinset.mpr hi), fun hi ↦ ?_⟩
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup w.toFinset
      (Finset.nonempty_iff_ne_empty.mpr (by simpa using hw)) PNat.val
    rw [hsup] at hi
    exact hd a (List.mem_toFinset.mp ha) i hi

theorem isPackedWord_append_shiftWord {u v : List ℕ+} (hu : IsPackedWord u)
    (hv : IsPackedWord v) :
    IsPackedWord (u ++ shiftWord (wordSupport u).card v) := by
  rw [isPackedWord_def]
  refine ⟨(wordSupport u).card + (wordSupport v).card, fun i ↦ ?_⟩
  rw [wordSupport_append, Finset.mem_union, mem_wordSupport_iff, mem_wordSupport_iff,
    mem_shiftWord_iff]
  constructor
  · rintro (hi | ⟨x, hx, hxy⟩)
    · exact Nat.le_trans (le_card_wordSupport_of_isPackedWord hu hi) (Nat.le_add_right _ _)
    · have h1 := le_card_wordSupport_of_isPackedWord hv hx; omega
  · intro hi
    by_cases hle : i.val ≤ (wordSupport u).card
    · exact Or.inl (mem_wordSupport_iff.mp (((isPackedWord_card_iff u).mp hu i).mpr hle))
    · have hpos : 0 < i.val - (wordSupport u).card := by omega
      let x : ℕ+ := ⟨i.val - (wordSupport u).card, hpos⟩
      have hx_le : x.val ≤ (wordSupport v).card := by change i.val - _ ≤ _; omega
      have hx : x ∈ v := mem_wordSupport_iff.mp (((isPackedWord_card_iff v).mp hv x).mpr hx_le)
      exact Or.inr ⟨x, hx, by change i.val - _ + _ = i.val; omega⟩

theorem isPackedWord_append_shiftWord_sub_one {u v : List ℕ+} (hu : IsPackedWord u)
    (hv : IsPackedWord v) (hne_u : u ≠ []) (hne_v : v ≠ []) :
    IsPackedWord (u ++ shiftWord ((wordSupport u).card - 1) v) := by
  have hpos_u : 0 < (wordSupport u).card :=
    Finset.card_pos.mpr (by simpa [wordSupport_def] using hne_u)
  have hpos_v : 0 < (wordSupport v).card :=
    Finset.card_pos.mpr (by simpa [wordSupport_def] using hne_v)
  rw [isPackedWord_def]
  refine ⟨(wordSupport u).card - 1 + (wordSupport v).card, fun i ↦ ?_⟩
  rw [wordSupport_append, Finset.mem_union, mem_wordSupport_iff, mem_wordSupport_iff,
    mem_shiftWord_iff]
  constructor
  · rintro (hi | ⟨x, hx, hxy⟩)
    · have h1 := le_card_wordSupport_of_isPackedWord hu hi; omega
    · rw [← hxy]; have h1 := le_card_wordSupport_of_isPackedWord hv hx; omega
  · intro hi
    by_cases hle : i.val ≤ (wordSupport u).card
    · exact Or.inl (mem_wordSupport_iff.mp (((isPackedWord_card_iff u).mp hu i).mpr hle))
    · have hpos : 0 < i.val - ((wordSupport u).card - 1) := by omega
      let x : ℕ+ := ⟨i.val - ((wordSupport u).card - 1), hpos⟩
      have hx_le : x.val ≤ (wordSupport v).card := by change i.val - _ ≤ _; omega
      have hx : x ∈ v := mem_wordSupport_iff.mp (((isPackedWord_card_iff v).mp hv x).mpr hx_le)
      exact Or.inr ⟨x, hx, by change i.val - _ + _ = i.val; omega⟩

private lemma maxWordSupp_packed_eq_card {u : List ℕ+} (hu : IsPackedWord u) (hne : u ≠ []) :
    maxWordSupp u = ((wordSupport u).card : ℕ∞) := by
  have hpos : 0 < (wordSupport u).card :=
    Finset.card_pos.mpr (by simpa [wordSupport_def] using hne)
  let m : ℕ+ := ⟨(wordSupport u).card, hpos⟩
  have hm : m ∈ u := mem_wordSupport_iff.mp (((isPackedWord_card_iff u).mp hu m).mpr le_rfl)
  refine le_antisymm (maxWordSupp_le_iff.mpr fun i hi ↦
    ENat.natCast_le_natCast.mpr (le_card_wordSupport_of_isPackedWord hu hi)) ?_
  exact maxWordSupp_le_iff.mp le_rfl m hm

private lemma shiftWord_minWordSupp_ge {j : ℕ} {v : List ℕ+} :
    ((j + 1 : ℕ) : ℕ∞) ≤ minWordSupp (shiftWord j v) := by
  by_cases hv : v = []
  · subst hv; simp
  · rw [minWordSupp_def]; refine Finset.le_inf fun y hy ↦ ?_
    obtain ⟨x, _, hxy⟩ := mem_shiftWord_iff.mp (List.mem_toFinset.mp hy)
    have hxy_le : j + 1 ≤ y.val := by have hx := x.pos; omega
    exact ENat.natCast_le_natCast.mpr hxy_le

private lemma packed_split_le_dichotomy {u v w : PackedWord}
    (htake : packWord (w.1.take u.1.length) = u.1)
    (hdrop : packWord (w.1.drop u.1.length) = v.1)
    (hle : maxWordSupp (w.1.take u.1.length) ≤ minWordSupp (w.1.drop u.1.length)) :
    (w.1 = u.1 ++ shiftWord (wordSupport u.1).card v.1 ∧
      maxWordSupp (w.1.take u.1.length) < minWordSupp (w.1.drop u.1.length)) ∨
    (u.1 ≠ [] ∧ v.1 ≠ [] ∧
      w.1 = u.1 ++ shiftWord ((wordSupport u.1).card - 1) v.1 ∧
      maxWordSupp (w.1.take u.1.length) = minWordSupp (w.1.drop u.1.length)) := by
  set ℓ := u.1.length
  set h := (wordSupport u.1).card
  have hle_el : ∀ a ∈ w.1.take ℓ, ∀ b ∈ w.1.drop ℓ, a ≤ b :=
    (maxWordSupp_le_minWordSupp_iff _ _).mp hle
  have htake_pack : IsPackedWord (w.1.take ℓ) := by
    refine isPackedWord_of_downward_closed fun a ha b hba ↦ ?_
    have haw : a ∈ w.1 := List.mem_of_mem_take ha
    have hbw : b ∈ w.1 := mem_wordSupport_iff.mp (((isPackedWord_card_iff w.1).mp w.2 b).mpr
      (le_trans hba (le_card_wordSupport_of_isPackedWord w.2 haw)))
    rw [← List.take_append_drop ℓ w.1, List.mem_append] at hbw
    rcases hbw with hb | hb
    · exact hb
    · have hab := hle_el a ha b hb
      obtain rfl : a = b := le_antisymm hab hba
      exact ha
  have htake_eq : w.1.take ℓ = u.1 := by
    rw [← packWord_eq_self_of_isPackedWord htake_pack, htake]
  have hu_mem : ∀ x : ℕ+, x ∈ w.1.take ℓ ↔ x.val ≤ h := by
    rw [htake_eq]; intro x; rw [← mem_wordSupport_iff, (isPackedWord_card_iff u.1).mp u.2 x]
  by_cases hu0 : u.1 = []
  · refine Or.inl ⟨?_, ?_⟩
    · have hℓ0 : ℓ = 0 := by simp [ℓ, hu0]
      have hcard0 : h = 0 := by simp [h, hu0]
      rw [hcard0, hu0, List.nil_append, shiftWord_zero, ← hdrop]
      have hw_eq : w.1.drop ℓ = w.1 := by simp [hℓ0]
      rw [hw_eq, packWord_eq_self_of_isPackedWord w.2]
    · rw [htake_eq, hu0, maxWordSupp_nil]; exact pos_minWordSupp _
  · by_cases hv0 : v.1 = []
    · have hdrop_nil : w.1.drop ℓ = [] := List.length_eq_zero_iff.mp (by
        have := congrArg List.length hdrop; rw [length_packWord, hv0] at this; exact this)
      refine Or.inl ⟨?_, ?_⟩
      · rw [← List.take_append_drop ℓ w.1, htake_eq, hdrop_nil, hv0, shiftWord_nil]
      · rw [hdrop_nil, minWordSupp_nil]; exact maxWordSupp_lt_top _
    · have hpos_u : 0 < h := Finset.card_pos.mpr (by simpa [h, wordSupport_def] using hu0)
      let hm_pnat : ℕ+ := ⟨h, hpos_u⟩
      have hm_take : hm_pnat ∈ w.1.take ℓ := (hu_mem hm_pnat).mpr le_rfl
      have hge_h : ∀ b ∈ w.1.drop ℓ, h ≤ b.val := fun b hb ↦ hle_el hm_pnat hm_take b hb
      by_cases hmem_h : hm_pnat ∈ w.1.drop ℓ
      · let unShift1 (b : ℕ+) : ℕ+ := Nat.succPNat (b.val - h)
        have hv'_pack : IsPackedWord ((w.1.drop ℓ).map unShift1) := by
          refine isPackedWord_of_downward_closed fun a ha b hba ↦ ?_
          rw [List.mem_map] at ha ⊢
          rcases ha with ⟨x, hx, rfl⟩
          have hx_ge := hge_h x hx
          have hxb : b.val + (h - 1) ≤ x.val := by
            change b.val ≤ (x.val - h) + 1 at hba; omega
          let c : ℕ+ := ⟨b.val + (h - 1), Nat.add_pos_left b.pos _⟩
          have hcw : c ∈ w.1 := mem_wordSupport_iff.mp
            (((isPackedWord_card_iff w.1).mp w.2 c).mpr
              (le_trans hxb (le_card_wordSupport_of_isPackedWord w.2 (List.mem_of_mem_drop hx))))
          have huc : unShift1 c = b := PNat.eq (by
            change (b.val + (h - 1) - h) + 1 = b.val; have := b.pos; omega)
          by_cases hch : c.val = h
          · exact ⟨hm_pnat, hmem_h, (Subtype.ext hch : c = hm_pnat) ▸ huc⟩
          · rw [← List.take_append_drop ℓ w.1, List.mem_append] at hcw
            have hc_drop : c ∈ w.1.drop ℓ := hcw.resolve_left fun hct ↦ by
              have hc_le := (hu_mem c).mp hct
              have hb_pos := b.pos
              have : c.val = b.val + (h - 1) := rfl
              omega
            exact ⟨c, hc_drop, huc⟩
        have hv'_eq : (w.1.drop ℓ).map unShift1 = v.1 := by
          have hs : packWord ((w.1.drop ℓ).map unShift1) = packWord (w.1.drop ℓ) := by
            refine packWord_map_of_strictMonoOn fun a ha b hb hab ↦ ?_
            have ha' := hge_h a ha; have hb' := hge_h b hb
            rw [← PNat.coe_lt_coe]; change (a.val - h) + 1 < (b.val - h) + 1
            have : a.val < b.val := hab; omega
          rw [← packWord_eq_self_of_isPackedWord hv'_pack, hs, hdrop]
        have hdrop_eq : w.1.drop ℓ = shiftWord (h - 1) v.1 := by
          rw [← hv'_eq, shiftWord_def, List.map_map]
          refine ((List.map_congr_left fun b hb ↦ PNat.eq ?_).trans (List.map_id _)).symm
          have := hge_h b hb
          dsimp only [Function.comp_apply, id_eq, unShift1]
          simp only [Nat.succPNat_coe]
          omega
        have hmin_eq : minWordSupp (w.1.drop ℓ) = (h : ℕ∞) := by
          refine le_antisymm ?_ (by
            rw [minWordSupp_def]; exact Finset.le_inf fun b hb ↦
              ENat.natCast_le_natCast.mpr (hge_h b (List.mem_toFinset.mp hb)))
          rw [minWordSupp_def]; exact Finset.inf_le (f := fun i : ℕ+ ↦ (i.val : ℕ∞))
            (List.mem_toFinset.mpr hmem_h)
        refine Or.inr ⟨hu0, hv0, ?_, ?_⟩
        · rw [← List.take_append_drop ℓ w.1, htake_eq, hdrop_eq]
        · rw [htake_eq, maxWordSupp_packed_eq_card u.2 hu0, hmin_eq]
      · have hgt_h : ∀ b ∈ w.1.drop ℓ, h < b.val := fun b hb ↦
          lt_of_le_of_ne (hge_h b hb) fun e ↦ hmem_h ((Subtype.ext e.symm : b = hm_pnat) ▸ hb)
        let unShift2 (b : ℕ+) : ℕ+ := Nat.succPNat (b.val - (h + 1))
        have hv'_pack : IsPackedWord ((w.1.drop ℓ).map unShift2) := by
          refine isPackedWord_of_downward_closed fun a ha b hba ↦ ?_
          rw [List.mem_map] at ha ⊢
          rcases ha with ⟨x, hx, rfl⟩
          have hx_gt := hgt_h x hx
          have hxb : b.val + h ≤ x.val := by
            change b.val ≤ (x.val - (h + 1)) + 1 at hba; omega
          let c : ℕ+ := ⟨b.val + h, Nat.add_pos_left b.pos h⟩
          have hcw : c ∈ w.1 := mem_wordSupport_iff.mp
            (((isPackedWord_card_iff w.1).mp w.2 c).mpr
              (le_trans hxb (le_card_wordSupport_of_isPackedWord w.2 (List.mem_of_mem_drop hx))))
          rw [← List.take_append_drop ℓ w.1, List.mem_append] at hcw
          have hc_drop : c ∈ w.1.drop ℓ := hcw.resolve_left fun hct ↦ by
            have hc_le := (hu_mem c).mp hct; have hb_pos := b.pos
            have : c.val = b.val + h := rfl; omega
          exact ⟨c, hc_drop, PNat.eq (by
            change (b.val + h - (h + 1)) + 1 = b.val; have := b.pos; omega)⟩
        have hv'_eq : (w.1.drop ℓ).map unShift2 = v.1 := by
          have hs : packWord ((w.1.drop ℓ).map unShift2) = packWord (w.1.drop ℓ) := by
            refine packWord_map_of_strictMonoOn fun a ha b hb hab ↦ ?_
            have ha' := hgt_h a ha; have hb' := hgt_h b hb
            rw [← PNat.coe_lt_coe]; change (a.val - (h + 1)) + 1 < (b.val - (h + 1)) + 1
            have : a.val < b.val := hab; omega
          rw [← packWord_eq_self_of_isPackedWord hv'_pack, hs, hdrop]
        have hdrop_eq : w.1.drop ℓ = shiftWord h v.1 := by
          rw [← hv'_eq, shiftWord_def, List.map_map]
          refine ((List.map_congr_left fun b hb ↦ PNat.eq ?_).trans (List.map_id _)).symm
          have := hgt_h b hb
          dsimp only [Function.comp_apply, id_eq, unShift2]
          simp only [Nat.succPNat_coe]
          omega
        have hmin_gt : (h : ℕ∞) < minWordSupp (w.1.drop ℓ) := by
          rw [htake_eq, maxWordSupp_packed_eq_card u.2 hu0] at hle
          rw [minWordSupp_def, Finset.lt_inf_iff (ENat.natCast_lt_top h)]
          intro b hb; exact ENat.natCast_lt_natCast.mpr (hgt_h b (List.mem_toFinset.mp hb))
        refine Or.inl ⟨?_, ?_⟩
        · rw [← List.take_append_drop ℓ w.1, htake_eq, hdrop_eq]
        · rwa [htake_eq, maxWordSupp_packed_eq_card u.2 hu0]

/-- Explicit two-term formula for `M_u ⧴ M_v` (Remark `rmk.WQSym.closed` (d)):
`M_{u ++ v^{+h-1}} + M_{u ++ v^{+h}}` when `u ≠ []` and `v ≠ []`, and `M_{u ++ v^{+h}}`
otherwise, where `h = (wordSupport u).card = max (Supp u)`. -/
theorem wqsymMonomial_wqsymBelgthor_explicit (u v : PackedWord) :
    wqsymBelgthor R (wqsymMonomial R u) (wqsymMonomial R v) =
      if hne : u.1 ≠ [] ∧ v.1 ≠ [] then
        wqsymMonomial R ⟨u.1 ++ shiftWord ((wordSupport u.1).card - 1) v.1,
            isPackedWord_append_shiftWord_sub_one u.2 v.2 hne.1 hne.2⟩ +
          wqsymMonomial R ⟨u.1 ++ shiftWord (wordSupport u.1).card v.1,
            isPackedWord_append_shiftWord u.2 v.2⟩
      else
        wqsymMonomial R ⟨u.1 ++ shiftWord (wordSupport u.1).card v.1,
          isPackedWord_append_shiftWord u.2 v.2⟩ := by
  classical
  rw [wqsymMonomial_wqsymBelgthor]
  set S := (packedWordsOfLength (u.1.length + v.1.length)).filter
    fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧ packWord (w.1.drop u.1.length) = v.1 ∧
      maxWordSupp (w.1.take u.1.length) ≤ minWordSupp (w.1.drop u.1.length)
  let w2 : PackedWord := ⟨u.1 ++ shiftWord (wordSupport u.1).card v.1,
    isPackedWord_append_shiftWord u.2 v.2⟩
  have hw2_mem : w2 ∈ S := by
    simp only [S, Finset.mem_filter, mem_packedWordsOfLength_iff, w2, List.length_append,
      length_shiftWord, List.take_left, List.drop_left, packWord_eq_self_of_isPackedWord u.2,
      packWord_shiftWord, packWord_eq_self_of_isPackedWord v.2, true_and]
    by_cases hu0 : u.1 = []
    · simp [hu0]
    · rw [maxWordSupp_packed_eq_card u.2 hu0]
      exact le_trans (ENat.natCast_le_natCast.mpr (Nat.le_succ _)) shiftWord_minWordSupp_ge
  split_ifs with hne
  · let w1 : PackedWord := ⟨u.1 ++ shiftWord ((wordSupport u.1).card - 1) v.1,
      isPackedWord_append_shiftWord_sub_one u.2 v.2 hne.1 hne.2⟩
    have hw1_mem : w1 ∈ S := by
      simp only [S, Finset.mem_filter, mem_packedWordsOfLength_iff, w1, List.length_append,
        length_shiftWord, List.take_left, List.drop_left, packWord_eq_self_of_isPackedWord u.2,
        packWord_shiftWord, packWord_eq_self_of_isPackedWord v.2, true_and]
      rw [maxWordSupp_packed_eq_card u.2 hne.1]
      have hpos : 0 < (wordSupport u.1).card :=
        Finset.card_pos.mpr (by simpa [wordSupport_def] using hne.1)
      have heq : (wordSupport u.1).card - 1 + 1 = (wordSupport u.1).card := Nat.sub_add_cancel hpos
      exact le_trans (ENat.natCast_le_natCast.mpr heq.symm.le) shiftWord_minWordSupp_ge
    have hne12 : w1 ≠ w2 := fun heq ↦ by
      have hdrop := congrArg (fun x : PackedWord ↦ minWordSupp (x.1.drop u.1.length)) heq
      simp only [w1, w2, List.drop_left] at hdrop
      have hpos_u : 0 < (wordSupport u.1).card :=
        Finset.card_pos.mpr (by simpa [wordSupport_def] using hne.1)
      have hmin1 : minWordSupp (shiftWord ((wordSupport u.1).card - 1) v.1) =
          ((wordSupport u.1).card : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · let one_v : ℕ+ := 1
          have h1v : one_v ∈ v.1 := mem_wordSupport_iff.mp
            (((isPackedWord_card_iff v.1).mp v.2 one_v).mpr (Finset.card_pos.mpr
              (by simpa [wordSupport_def] using hne.2)))
          have hm : (⟨(wordSupport u.1).card, hpos_u⟩ : ℕ+) ∈
              shiftWord ((wordSupport u.1).card - 1) v.1 := mem_shiftWord_iff.mpr
            ⟨one_v, h1v, by change 1 + ((wordSupport u.1).card - 1) = (wordSupport u.1).card; omega⟩
          rw [minWordSupp_def]
          exact Finset.inf_le (f := fun i : ℕ+ ↦ (i.val : ℕ∞)) (List.mem_toFinset.mpr hm)
        · have heq : (wordSupport u.1).card - 1 + 1 = (wordSupport u.1).card :=
            Nat.sub_add_cancel hpos_u
          exact le_trans (ENat.natCast_le_natCast.mpr heq.symm.le) shiftWord_minWordSupp_ge
      have hmin2 : (((wordSupport u.1).card + 1 : ℕ) : ℕ∞) ≤
          minWordSupp (shiftWord (wordSupport u.1).card v.1) := shiftWord_minWordSupp_ge
      rw [hmin1] at hdrop
      have hlt : ((wordSupport u.1).card : ℕ∞) < (((wordSupport u.1).card + 1 : ℕ) : ℕ∞) :=
        ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)
      exact absurd (hdrop ▸ hlt) (not_lt_of_ge hmin2)
    have hS : S = {w1, w2} := by
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hw1_mem
        · rw [Finset.mem_singleton.mp hw]; exact hw2_mem⟩
      obtain ⟨_, ht, hd, hle⟩ := Finset.mem_filter.mp hw
      rcases packed_split_le_dichotomy ht hd hle with ⟨hw, _⟩ | ⟨_, _, hw, _⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hw))
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hw))
    rw [hS, Finset.sum_pair hne12]
  · have hS : S = {w2} := by
      ext w; refine ⟨fun hw ↦ Finset.mem_singleton.mpr ?_, fun hw ↦
        (Finset.mem_singleton.mp hw) ▸ hw2_mem⟩
      obtain ⟨_, ht, hd, hle⟩ := Finset.mem_filter.mp hw
      rcases packed_split_le_dichotomy ht hd hle with ⟨hw, _⟩ | ⟨hu0, hv0, _⟩
      · exact Subtype.ext hw
      · exact absurd ⟨hu0, hv0⟩ hne
    rw [hS, Finset.sum_singleton]

/-- Explicit one-term formula for `M_u ⧵ M_v` in `WQSym R` (Remark `rmk.WQSym.closed` (e)):
`M_u ⧵ M_v = M_{u ++ v^{+h}}` for `h = (wordSupport u).card = max (Supp u)`. -/
theorem wqsymMonomial_wqsymTvimadur_explicit (u v : PackedWord) :
    wqsymTvimadur R (wqsymMonomial R u) (wqsymMonomial R v) =
      wqsymMonomial R ⟨u.1 ++ shiftWord (wordSupport u.1).card v.1,
        isPackedWord_append_shiftWord u.2 v.2⟩ := by
  classical
  rw [wqsymMonomial_wqsymTvimadur]
  set S := (packedWordsOfLength (u.1.length + v.1.length)).filter
    fun w ↦ packWord (w.1.take u.1.length) = u.1 ∧ packWord (w.1.drop u.1.length) = v.1 ∧
      maxWordSupp (w.1.take u.1.length) < minWordSupp (w.1.drop u.1.length)
  let w2 : PackedWord := ⟨u.1 ++ shiftWord (wordSupport u.1).card v.1,
    isPackedWord_append_shiftWord u.2 v.2⟩
  have hw2_mem : w2 ∈ S := by
    simp only [S, Finset.mem_filter, mem_packedWordsOfLength_iff, w2, List.length_append,
      length_shiftWord, List.take_left, List.drop_left, packWord_eq_self_of_isPackedWord u.2,
      packWord_shiftWord, packWord_eq_self_of_isPackedWord v.2, true_and]
    by_cases hu0 : u.1 = []
    · simp [hu0, pos_minWordSupp]
    · rw [maxWordSupp_packed_eq_card u.2 hu0]
      exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
        shiftWord_minWordSupp_ge
  have hS : S = {w2} := by
    ext w; refine ⟨fun hw ↦ Finset.mem_singleton.mpr ?_, fun hw ↦
      (Finset.mem_singleton.mp hw) ▸ hw2_mem⟩
    obtain ⟨_, ht, hd, hlt⟩ := Finset.mem_filter.mp hw
    rcases packed_split_le_dichotomy ht hd hlt.le with ⟨hw, _⟩ | ⟨_, _, _, heq⟩
    · exact Subtype.ext hw
    · exact absurd heq (ne_of_lt hlt)
  rw [hS, Finset.sum_singleton]

end MonomialFormulas

end Papers.arxiv_1410_0079
